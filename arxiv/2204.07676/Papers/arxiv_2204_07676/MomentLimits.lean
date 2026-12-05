module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Distributions.PoissonGaussianLimit
import PaperLib.Probability.Moments.Isserlis
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Varying-Space Moment-to-Distribution Bridges and Gaussian/Poisson Limit Laws

This module develops the probabilistic convergence bridges on varying probability spaces indexed by
`NatGe2 := {n : ℕ // 2 ≤ n}` and `ℕ` underlying the weak-limit arguments for fringe pattern counts
in random ranked tree-child networks under standard Lean axioms:

1. **Index type `NatGe2`, `L¹`/`L²` convergence in probability, `L¹` Slutsky perturbation, and
   deterministic mean-shift**: `natGe2OrderIso`, `tendsto_measure_ge_of_tendsto_l1`,
   `tendsto_measure_ge_of_tendsto_l2`, `tendstoInDistribution_of_tendsto_integral_norm_sub_zero`,
   `tendstoInDistribution_shift_mean_real`, and `tendstoInDistribution_shift_mean_real_nat`.
2. **Standard normal moments, univariate central-moment CLT, and Poisson falling-factorial limits**:
   `stdNormalMoment` with even/odd formulas and two-step recurrence, univariate CLT from central
   moments, univariate and bivariate independent Poisson limits from falling-factorial moments, and
   product-measure marginal projection `tendstoInDistribution_fst_of_prod`.
3. **Centered trivariate Gaussian moments, Isserlis coordinate recurrences, and Cramér–Wold method
   of moments**: `trivariateGaussianMoment`, its three coordinate recurrences, trivariate Gaussian
   method of moments on `ℕ` and `NatGe2`, and coordinate standardization
   `tendstoInDistribution_coord1_of_multivariateGaussian_fin3`.

## Main declarations

* `Papers.arxiv_2204_07676.NatGe2`, `Papers.arxiv_2204_07676.natGe2OrderIso`,
  `Papers.arxiv_2204_07676.tendsto_measure_ge_of_tendsto_l1`,
  `Papers.arxiv_2204_07676.tendsto_measure_ge_of_tendsto_l2`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_of_tendsto_integral_norm_sub_zero`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_shift_mean_real`.
* `Papers.arxiv_2204_07676.stdNormalMoment`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_gaussian_of_centralMoments`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_poissonMeasure_of_descFactorial`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_prod_poissonMeasure_of_descFactorial`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_fst_of_prod`.
* `Papers.arxiv_2204_07676.trivariateGaussianMoment`,
  `Papers.arxiv_2204_07676.trivariateGaussianMoment_succ_first`,
  `Papers.arxiv_2204_07676.trivariateGaussianMoment_succ_second`,
  `Papers.arxiv_2204_07676.trivariateGaussianMoment_succ_third`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_multivariateGaussian_fin3`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_coord1_of_multivariateGaussian_fin3`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`):
* Section 1: `tendsto_measure_ge_of_tendsto_l1`,
  `tendsto_measure_ge_of_tendsto_l2`, `tendstoInDistribution_fst_of_prod`,
  `tendstoInDistribution_coord1_of_multivariateGaussian_fin3`.
* Section 2 (, shifting-the-mean, method of moments):
  `stdNormalMoment`, `tendstoInDistribution_gaussian_of_centralMoments`,
  `tendstoInDistribution_shift_mean_real`.
* Section 3: `tendstoInDistribution_of_tendsto_integral_norm_sub_zero`,
  `tendstoInDistribution_poissonMeasure_of_descFactorial`,
  `tendstoInDistribution_prod_poissonMeasure_of_descFactorial`,
  `trivariateGaussianMoment_succ_first`, `trivariateGaussianMoment_succ_second`,
  `trivariateGaussianMoment_succ_third`, `tendstoInDistribution_multivariateGaussian_fin3`.

## Formalization Notes

Formalization note on Section 3 (unnumbered display between  and
, line 784 of `pattern-RTCN-sub.tex`): the displayed expansion of
`c_{r-1, s, t+1}` prints `(s - 1) Σ_{3,2} c_{r-1, s-1, t} + r Σ_{3,2} c_{r-2, s, t}` in place of
`s Σ_{3,2} c_{r-1, s-1, t} + (r - 1) Σ_{3,1} c_{r-2, s, t}`; the general Isserlis recurrences
immediately following (lines 793–795) and  use the true coefficients, matching
`trivariateGaussianMoment_succ_third`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_07676

/-! ### 1. Index Type `NatGe2`, Convergence in Probability, and `L¹`-Slutsky Perturbation -/

/-- The index type `{n : ℕ // 2 ≤ n}` of leaf counts for ranked tree-child networks. -/
abbrev NatGe2 : Type := {n : ℕ // 2 ≤ n}

/-- Order isomorphism `ℕ ≃o NatGe2` given by `m ↦ ⟨m + 2, _⟩` and `n ↦ n.1 - 2`. -/
def natGe2OrderIso : ℕ ≃o NatGe2 where
  toFun m := ⟨m + 2, by omega⟩
  invFun n := n.1 - 2
  left_inv _ := by simp
  right_inv n := by rcases n with ⟨v, hv⟩; ext; dsimp only; omega
  map_rel_iff' := by intro _ _; simp [Subtype.mk_le_mk]

@[simp, grind =]
theorem natGe2OrderIso_apply (m : ℕ) : natGe2OrderIso m = ⟨m + 2, by omega⟩ := by rfl

@[simp, grind =]
theorem natGe2OrderIso_symm_apply (n : NatGe2) : natGe2OrderIso.symm n = n.1 - 2 := by rfl

@[simp]
theorem tendsto_natGe2_atTop_iff {α : Type*} {f : ℕ → α} {l : Filter α} :
    Tendsto (fun n : NatGe2 ↦ f n.1) atTop l ↔ Tendsto f atTop l := by
  rw [← natGe2OrderIso.map_atTop, tendsto_map'_iff]
  exact tendsto_add_atTop_iff_nat 2

/-- Eventual properties on `NatGe2` along `atTop` coincide with eventual properties on `ℕ`. -/
theorem eventually_natGe2_atTop_iff {p : ℕ → Prop} :
    (∀ᶠ n : NatGe2 in atTop, p n.1) ↔ ∀ᶠ n : ℕ in atTop, p n := by
  simp only [eventually_atTop]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, fun m hm ↦ ha ⟨m, le_trans a.2 hm⟩ hm⟩,
    fun ⟨N, hN⟩ ↦ ⟨⟨max N 2, le_max_right _ _⟩, fun n hn ↦ hN n.1 ((le_max_left _ _).trans hn)⟩⟩

/-- **Weak law of large numbers from `L¹` convergence on varying spaces**: if `|X i ω - c|` is
eventually integrable along `l` and `∫ ω, |X i ω - c| ∂(μ i) → 0`, then for every `ε > 0`,
`(μ i).real {ω | ε ≤ |X i ω - c|} → 0`. -/
theorem tendsto_measure_ge_of_tendsto_l1
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} {X : (i : ι) → Ω i → ℝ} {c : ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ |X i ω - c|) (μ i))
    (hl1 : Tendsto (fun i ↦ ∫ ω, |X i ω - c| ∂(μ i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0) := by
  have hup : Tendsto (fun i ↦ (∫ ω, |X i ω - c| ∂(μ i)) / ε) l (𝓝 0) := by
    simpa only [zero_div] using hl1.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (hint.mono fun i hi ↦ ?_)
  exact (le_div_iff₀' hε).mpr
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ abs_nonneg (X i ω - c)) hi ε)

/-- **Weak law of large numbers from `L²` convergence on varying spaces**: if `(X i ω - c) ^ 2` is
eventually integrable along `l` and `∫ ω, (X i ω - c) ^ 2 ∂(μ i) → 0`, then for every `ε > 0`,
`(μ i).real {ω | ε ≤ |X i ω - c|} → 0`. -/
theorem tendsto_measure_ge_of_tendsto_l2
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} {X : (i : ι) → Ω i → ℝ} {c : ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ (X i ω - c) ^ 2) (μ i))
    (hl2 : Tendsto (fun i ↦ ∫ ω, (X i ω - c) ^ 2 ∂(μ i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0) := by
  have hset (i : ι) : {ω | ε ≤ |X i ω - c|} = {ω | ε ^ 2 ≤ |(X i ω - c) ^ 2 - 0|} := by
    ext ω
    have h1 : |(X i ω - c) ^ 2 - 0| = |X i ω - c| ^ 2 := by
      rw [sub_zero, ← sq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1]
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
      fun h ↦ le_of_pow_le_pow_left₀ (by norm_num) (abs_nonneg _) h⟩
  simp_rw [hset]
  refine tendsto_measure_ge_of_tendsto_l1 (c := 0) ?_ ?_ (sq_pos_of_pos hε)
  · exact hint.mono fun i hi ↦
      hi.congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [sub_zero, abs_of_nonneg (sq_nonneg (X i ω - c))])
  · exact hl2.congr fun i ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [sub_zero, abs_of_nonneg (sq_nonneg (X i ω - c))])

private lemma tendstoInDistribution_of_natGe2
    {E Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : NatGe2 → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : NatGe2) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : NatGe2) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution (fun m : ℕ ↦ X (natGe2OrderIso m)) atTop Z
      (fun m : ℕ ↦ μ (natGe2OrderIso m)) μ') :
    TendstoInDistribution X atTop Z μ μ' where
  forall_aemeasurable n := by
    have hk : natGe2OrderIso (natGe2OrderIso.symm n) = n := natGe2OrderIso.apply_symm_apply n
    exact hk ▸ h.forall_aemeasurable (natGe2OrderIso.symm n)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    let f : ℕ → ProbabilityMeasure E := fun m ↦
      ⟨(μ (natGe2OrderIso m)).map (X (natGe2OrderIso m)),
        (Measure.isProbabilityMeasure_map_iff (h.forall_aemeasurable m)).mpr inferInstance⟩
    have hf : Tendsto f atTop
        (𝓝 ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).mpr
          inferInstance⟩) := h.tendsto
    refine (hf.comp natGe2OrderIso.symm.tendsto_atTop).congr fun n ↦
      ProbabilityMeasure.toMeasure_injective ?_
    change (μ (natGe2OrderIso (natGe2OrderIso.symm n))).map
      (X (natGe2OrderIso (natGe2OrderIso.symm n))) = (μ n).map (X n)
    rw [natGe2OrderIso.apply_symm_apply]

/-- **Varying-space `L¹` Slutsky perturbation**: on varying probability spaces `(Ω i, μ i)` along
any filter `l`, if `X i` converges in distribution to `Z`, each `Y i` is a.e. measurable, and
`∫ ‖Y i ω - X i ω‖ ∂(μ i) → 0`, then `Y i` converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_tendsto_integral_norm_sub_zero
    {ι E Ω' : Type*} [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z μ μ') (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ ‖Y i ω - X i ω‖) (μ i))
    (hl1 : Tendsto (fun i ↦ ∫ ω, ‖Y i ω - X i ω‖ ∂(μ i)) l (𝓝 0)) :
    TendstoInDistribution Y l Z μ μ' where
  forall_aemeasurable := hY
  aemeasurable_limit := hXZ.aemeasurable_limit
  tendsto := by
    let homeo := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
    let pmX (i : ι) : ProbabilityMeasure E :=
      ⟨(μ i).map (X i), (Measure.isProbabilityMeasure_map_iff
        (hXZ.forall_aemeasurable i)).mpr inferInstance⟩
    let pmY (i : ι) : ProbabilityMeasure E :=
      ⟨(μ i).map (Y i), (Measure.isProbabilityMeasure_map_iff (hY i)).mpr inferInstance⟩
    let pmZ : ProbabilityMeasure E :=
      ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff hXZ.aemeasurable_limit).mpr inferInstance⟩
    have hX_lp : Tendsto (fun i ↦ homeo (pmX i)) l (𝓝 (homeo pmZ)) :=
      (homeo.continuous.tendsto pmZ).comp hXZ.tendsto
    have hdist_zero : Tendsto (fun i ↦ dist (homeo (pmY i)) (homeo (pmX i))) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      let δ : ℝ := r / 2
      have hδ : 0 < δ := half_pos hr
      filter_upwards [hint,
        (Metric.tendsto_nhds.mp hl1) (δ ^ 2) (sq_pos_of_pos hδ)] with i hi_int hi_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hi_lt
      let X' : Ω i → E := (hXZ.forall_aemeasurable i).mk (X i)
      let Y' : Ω i → E := (hY i).mk (Y i)
      have hX'_meas : Measurable X' := (hXZ.forall_aemeasurable i).measurable_mk
      have hY'_meas : Measurable Y' := (hY i).measurable_mk
      have hae_norm : (fun ω ↦ ‖Y i ω - X i ω‖) =ᵐ[μ i] fun ω ↦ ‖Y' ω - X' ω‖ := by
        filter_upwards [(hY i).ae_eq_mk, (hXZ.forall_aemeasurable i).ae_eq_mk] with _ h1 h2
        rw [h1, h2]
      have hi'_int : Integrable (fun ω ↦ ‖Y' ω - X' ω‖) (μ i) := hi_int.congr hae_norm
      have hi'_lt : ∫ ω, ‖Y' ω - X' ω‖ ∂(μ i) < δ ^ 2 := by rwa [← integral_congr_ae hae_norm]
      have _ : IsProbabilityMeasure ((μ i).map X') :=
        (Measure.isProbabilityMeasure_map_iff hX'_meas.aemeasurable).mpr inferInstance
      have _ : IsProbabilityMeasure ((μ i).map Y') :=
        (Measure.isProbabilityMeasure_map_iff hY'_meas.aemeasurable).mpr inferInstance
      have hlp_le : levyProkhorovDist ((μ i).map Y') ((μ i).map X') ≤ δ := by
        refine levyProkhorovDist_le_of_forall_le ((μ i).map Y') ((μ i).map X') hδ.le
          fun ε B hδε hB ↦ ?_
        have hε_pos : 0 < ε := hδ.trans hδε
        rw [Measure.map_apply hY'_meas hB,
          Measure.map_apply hX'_meas Metric.isOpen_thickening.measurableSet]
        have hcov : Y' ⁻¹' B ⊆ X' ⁻¹' Metric.thickening ε B ∪ {ω | ε ≤ ‖Y' ω - X' ω‖} := fun ω hω ↦
          if hlt : ‖Y' ω - X' ω‖ < ε then
            Or.inl (Metric.mem_thickening_iff.mpr ⟨Y' ω, hω, by rwa [dist_eq_norm, norm_sub_rev]⟩)
          else Or.inr (le_of_not_gt hlt)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ norm_nonneg (Y' ω - X' ω)) hi'_int ε
        have hprob_le : (μ i).real {ω | ε ≤ ‖Y' ω - X' ω‖} ≤ ε :=
          le_of_mul_le_mul_left (hmarkov.trans (hi'_lt.le.trans (by nlinarith))) hε_pos
        calc μ i (Y' ⁻¹' B)
          _ ≤ μ i (X' ⁻¹' Metric.thickening ε B) + μ i {ω | ε ≤ ‖Y' ω - X' ω‖} :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ = μ i (X' ⁻¹' Metric.thickening ε B) +
                ENNReal.ofReal ((μ i).real {ω | ε ≤ ‖Y' ω - X' ω‖}) := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ ≤ μ i (X' ⁻¹' Metric.thickening ε B) + ENNReal.ofReal ε :=
              add_le_add le_rfl (ENNReal.ofReal_le_ofReal hprob_le)
      have hdist_eq : dist (homeo (pmY i)) (homeo (pmX i)) =
          levyProkhorovDist ((μ i).map Y') ((μ i).map X') := by
        change levyProkhorovDist ((μ i).map (Y i)) ((μ i).map (X i)) = _
        rw [Measure.map_congr (hY i).ae_eq_mk,
          Measure.map_congr (hXZ.forall_aemeasurable i).ae_eq_mk]
      have hlp_nn : 0 ≤ levyProkhorovDist ((μ i).map Y') ((μ i).map X') := ENNReal.toReal_nonneg
      rw [Real.dist_eq, sub_zero, hdist_eq, abs_of_nonneg hlp_nn]
      exact hlp_le.trans_lt (half_lt_self hr)
    have hY_lp : Tendsto (fun i ↦ homeo (pmY i)) l (𝓝 (homeo pmZ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hdist_zero) (ε / 2) (half_pos hε),
        (Metric.tendsto_nhds.mp hX_lp) (ε / 2) (half_pos hε)] with i hd1 hd2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hd1
      exact (dist_triangle (homeo (pmY i)) (homeo (pmX i)) (homeo pmZ)).trans_lt
        ((add_lt_add hd1 hd2).trans_eq (add_halves ε))
    exact (homeo.symm.continuous.tendsto _).comp hY_lp

private lemma tendstoInDistribution_shift_div_scale
    {ι Ω' : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    {m a r : ι → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hXZ : TendstoInDistribution (fun i ω ↦ (X i ω - m i) / (σ * r i)) l Z μ μ')
    (hshift : Tendsto (fun i ↦ (m i - a i) / r i) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ (X i ω - a i) / (σ * r i)) l Z μ μ' := by
  let c (i : ι) : ℝ := ((m i - a i) / r i) / σ
  have hdiff (i : ι) (ω : Ω i) :
      (X i ω - a i) / (σ * r i) - (X i ω - m i) / (σ * r i) = c i := by
    dsimp only [c]; rw [div_div, mul_comm (r i) σ, ← sub_div]; congr 1; ring
  have hY_meas (i : ι) : AEMeasurable (fun ω ↦ (X i ω - a i) / (σ * r i)) (μ i) := by
    have hadd : (fun ω ↦ (X i ω - a i) / (σ * r i)) =
        (fun y : ℝ ↦ y + c i) ∘ (fun ω ↦ (X i ω - m i) / (σ * r i)) := by
      ext ω; dsimp only [Function.comp_def]; linarith [hdiff i ω]
    rw [hadd]
    exact (continuous_id.add continuous_const).measurable.comp_aemeasurable
      (hXZ.forall_aemeasurable i)
  refine tendstoInDistribution_of_tendsto_integral_norm_sub_zero hXZ hY_meas
    (Eventually.of_forall fun i ↦ by simp_rw [hdiff i]; exact integrable_const _) ?_
  have hc0 : Tendsto (fun i : ι ↦ |c i|) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hshift) (ε * σ) (mul_pos hε hσ)] with i hi
    rw [Real.dist_eq, sub_zero] at hi ⊢
    rw [abs_of_nonneg (abs_nonneg _)]
    dsimp only [c]
    rwa [abs_div, abs_of_pos hσ, div_lt_iff₀ hσ]
  exact hc0.congr fun i ↦ by simp [hdiff i]

/-- **Deterministic mean-shift on `NatGe2`**: if `(X n - m n) / (σ √n.1)` converges in distribution
to `Z` and `(m n - a n) / √n.1 → 0` (`σ > 0`), then `(X n - a n) / (σ √n.1)` converges in
distribution to `Z`. -/
theorem tendstoInDistribution_shift_mean_real
    {Ω : NatGe2 → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : NatGe2) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : NatGe2) → Ω n → ℝ} {Z : Ω' → ℝ}
    {m a : NatGe2 → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hXZ : TendstoInDistribution
      (fun n ω ↦ (X n ω - m n) / (σ * Real.sqrt (n.1 : ℝ))) atTop Z μ μ')
    (hshift : Tendsto (fun n : NatGe2 ↦ (m n - a n) / Real.sqrt (n.1 : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ (X n ω - a n) / (σ * Real.sqrt (n.1 : ℝ))) atTop Z μ μ' :=
  tendstoInDistribution_shift_div_scale hσ hXZ hshift

/-- **Deterministic mean-shift on `ℕ`**: if `(X n - m n) / (σ √n)` converges in distribution to `Z`
and `(m n - a n) / √n → 0` (`σ > 0`), then `(X n - a n) / (σ √n)` converges in distribution to `Z`.
-/
theorem tendstoInDistribution_shift_mean_real_nat
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    {m a : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hXZ : TendstoInDistribution
      (fun n ω ↦ (X n ω - m n) / (σ * Real.sqrt (n : ℝ))) atTop Z μ μ')
    (hshift : Tendsto (fun n : ℕ ↦ (m n - a n) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ (X n ω - a n) / (σ * Real.sqrt (n : ℝ))) atTop Z μ μ' :=
  tendstoInDistribution_shift_div_scale hσ hXZ hshift

/-! ### 2. Standard Normal Moments, Univariate CLT, and Poisson Falling-Factorial Limits -/

/-- The `m`-th raw moment `∫ x, x ^ m ∂(gaussianReal 0 1)` of `N(0, 1)`. -/
noncomputable def stdNormalMoment (m : ℕ) : ℝ :=
  ∫ x, x ^ m ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding characterization of `stdNormalMoment`. -/
theorem stdNormalMoment_def (m : ℕ) :
    stdNormalMoment m = ∫ x, x ^ m ∂(ProbabilityTheory.gaussianReal 0 1) := by rfl

@[simp, grind =]
theorem stdNormalMoment_zero : stdNormalMoment 0 = 1 := by simp [stdNormalMoment_def]

/-- Even moments of `N(0, 1)`: `stdNormalMoment (2 * k) = (2 * k)! / (2 ^ k * k!)`. -/
theorem stdNormalMoment_even (k : ℕ) :
    stdNormalMoment (2 * k) = ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) :=
  ProbabilityTheory.integral_pow_gaussianReal_zero_one_even k

/-- Odd moments of `N(0, 1)` vanish: `stdNormalMoment (2 * k + 1) = 0`. -/
theorem stdNormalMoment_odd (k : ℕ) : stdNormalMoment (2 * k + 1) = 0 :=
  ProbabilityTheory.integral_pow_gaussianReal_zero_one_odd k

@[simp, grind =]
theorem stdNormalMoment_one : stdNormalMoment 1 = 0 := by simpa using stdNormalMoment_odd 0

/-- Two-step recurrence `g_{m + 2} = (m + 1) g_m` for the moments of `N(0, 1)`. -/
theorem stdNormalMoment_add_two (m : ℕ) :
    stdNormalMoment (m + 2) = (m + 1 : ℝ) * stdNormalMoment m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + 2 = 2 * (k + 1) by omega, show k + k = 2 * k by omega,
      stdNormalMoment_even (k + 1), stdNormalMoment_even k]
    have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ]
    have hd1 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hd2 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hd3 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hd1, hd2, hd3]
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, stdNormalMoment_odd, stdNormalMoment_odd,
      mul_zero]

private lemma integrable_exp_abs_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) (ProbabilityTheory.gaussianReal m v) := by
  have hdom := (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := m) (v := v) 1).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := m) (v := v) (-1))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-1 * x)]
  · rw [abs_of_nonpos hx, show 1 * -x = -1 * x by ring]
    linarith [Real.exp_pos (1 * x)]

/-- **Univariate Gaussian central limit theorem from central moments on `ℕ`**: if all normalized
central moments `(∫ (X n - m n) ^ k) / (s n) ^ k` converge to `stdNormalMoment k`, then
`(X n - m n) / s n` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_gaussian_of_centralMoments_nat
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (μ n))
    {m s : ℕ → ℝ}
    (hint : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ (X n ω - m n) ^ k) (μ n))
    (hmom : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω - m n) ^ k ∂(μ n)) / s n ^ k)
      atTop (𝓝 (stdNormalMoment k))) :
    TendstoInDistribution (fun n ω ↦ (X n ω - m n) / s n) atTop id μ
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ (X n ω - m n) / s n) (μ n) :=
    ((continuous_id.sub continuous_const).div_const _).measurable.comp_aemeasurable (hX n)
  refine ProbabilityTheory.tendstoInDistribution_of_forall_tendsto_integral_pow hmeas
    ⟨1, zero_lt_one, integrable_exp_abs_gaussianReal 0 1⟩
    (fun k ↦ (hint k).mono fun _ hn ↦ by simp_rw [div_pow]; exact hn.div_const _) fun k ↦ ?_
  rw [← stdNormalMoment_def]
  exact (hmom k).congr fun _ ↦ by simp_rw [div_pow]; exact (integral_div _ _).symm

/-- **Univariate Gaussian central limit theorem from central moments on `NatGe2`**: if all
normalized central moments `(∫ (X n - m n) ^ k) / (s n) ^ k` converge to `stdNormalMoment k`, then
`(X n - m n) / s n` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_gaussian_of_centralMoments
    {Ω : NatGe2 → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : NatGe2) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : NatGe2) → Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (μ n))
    {m s : NatGe2 → ℝ}
    (hint : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ (X n ω - m n) ^ k) (μ n))
    (hmom : ∀ k : ℕ, Tendsto (fun n : NatGe2 ↦ (∫ ω, (X n ω - m n) ^ k ∂(μ n)) / s n ^ k)
      atTop (𝓝 (stdNormalMoment k))) :
    TendstoInDistribution (fun n ω ↦ (X n ω - m n) / s n) atTop id μ
      (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_of_natGe2 <|
    tendstoInDistribution_gaussian_of_centralMoments_nat
      (fun k ↦ hX (natGe2OrderIso k))
      (fun r ↦ natGe2OrderIso.tendsto_atTop.eventually (hint r))
      (fun r ↦ (hmom r).comp natGe2OrderIso.tendsto_atTop)

private lemma tendstoInDistribution_id_of_map_eq
    {ι E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {ν : Measure F} [IsProbabilityMeasure ν]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {g : E → F}
    (hg : Continuous g) (hX : TendstoInDistribution X l id μ ρ) (hmap : ρ.map g = ν) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l id μ ν := by
  have hcomp := hX.continuous_comp hg
  exact
    { forall_aemeasurable := hcomp.forall_aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        have hlim : (ρ.map (g ∘ id)).toProbabilityMeasure = (ν.map id).toProbabilityMeasure :=
          ProbabilityMeasure.toMeasure_injective (by simp [hmap])
        have ht := hcomp.tendsto
        change Tendsto (fun i ↦ ((μ i).map (g ∘ X i)).toProbabilityMeasure) l
          (𝓝 (ρ.map (g ∘ id)).toProbabilityMeasure) at ht
        rwa [hlim] at ht }

/-- **First-coordinate marginal limit in distribution**: if `(X i, Y i)` converges in distribution
along `l` to the product probability measure `ν₁.prod ν₂`, then `X i` converges in distribution
along `l` to `ν₁`. -/
theorem tendstoInDistribution_fst_of_prod
    {ι E₁ E₂ : Type*} [TopologicalSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [TopologicalSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν₁ : Measure E₁} [IsProbabilityMeasure ν₁]
    {ν₂ : Measure E₂} [IsProbabilityMeasure ν₂]
    {l : Filter ι} {X : (i : ι) → Ω i → E₁} {Y : (i : ι) → Ω i → E₂}
    (hXY : TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l id μ (ν₁.prod ν₂)) :
    TendstoInDistribution X l id μ ν₁ :=
  tendstoInDistribution_id_of_map_eq continuous_fst hXY Measure.fst_prod

/-- **Univariate Poisson limit from falling-factorial moments**: if `Q n : Ω n → ℕ` has eventually
integrable falling-factorial moments converging along `l` to `lam ^ r` for every `r : ℕ`, then
`(Q n ω : ℝ)` converges in distribution to `(poissonMeasure lam).map Nat.cast`. -/
theorem tendstoInDistribution_poissonMeasure_of_descFactorial
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Q : (n : ι) → Ω n → ℕ} (hQ : ∀ n, AEMeasurable (Q n) (μ n)) (lam : ℝ≥0)
    (hint : ∀ r : ℕ, ∀ᶠ n in l, Integrable (fun ω ↦ ((Q n ω).descFactorial r : ℝ)) (μ n))
    (hfac : ∀ r : ℕ,
      Tendsto (fun n ↦ ∫ ω, ((Q n ω).descFactorial r : ℝ) ∂(μ n)) l (𝓝 ((lam : ℝ) ^ r))) :
    TendstoInDistribution (fun n ω ↦ (Q n ω : ℝ)) l id μ
      ((ProbabilityTheory.poissonMeasure lam).map Nat.cast) := by
  let Q₁ (n : ι) (ω : Ω n) : Fin 1 → ℕ := fun _ ↦ Q n ω
  have hQ₁ (n : ι) : AEMeasurable (Q₁ n) (μ n) := aemeasurable_pi_iff.mpr fun _ ↦ hQ n
  have hpi :=
    ProbabilityTheory.tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment
      (l := l) (lam := fun _ : Fin 1 ↦ lam) hQ₁
      (fun r ↦ (hint (r 0)).mono fun _ hn ↦ hn.congr (ae_of_all _ fun _ ↦ by
        simp [Q₁, descPochhammer_eval_eq_descFactorial]))
      (fun r ↦ by
        simpa only [Fin.prod_univ_one] using (hfac (r 0)).congr fun _ ↦
          integral_congr_ae (ae_of_all _ fun _ ↦ by
            simp [Q₁, descPochhammer_eval_eq_descFactorial]))
  let ν : Measure ℝ := (ProbabilityTheory.poissonMeasure lam).map Nat.cast
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr inferInstance
  exact tendstoInDistribution_id_of_map_eq (g := fun x : Fin 1 → ℝ ↦ x 0)
    (continuous_apply (0 : Fin 1)) hpi
    (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin 1 ↦ ν) 0).map_eq

/-- **Bivariate independent Poisson limit from joint falling-factorial moments**: if
`Q₁ n, Q₂ n : Ω n → ℕ` have eventually integrable joint falling-factorial moments converging along
`l` to `lam₁ ^ r * lam₂ ^ s` for all `r, s : ℕ`, then `((Q₁ n ω : ℝ), (Q₂ n ω : ℝ))` converges in
distribution to `((poissonMeasure lam₁).map Nat.cast).prod ((poissonMeasure lam₂).map Nat.cast)`. -/
theorem tendstoInDistribution_prod_poissonMeasure_of_descFactorial
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Q₁ Q₂ : (n : ι) → Ω n → ℕ}
    (hQ₁ : ∀ n, AEMeasurable (Q₁ n) (μ n)) (hQ₂ : ∀ n, AEMeasurable (Q₂ n) (μ n))
    (lam₁ lam₂ : ℝ≥0)
    (hint : ∀ r s : ℕ, ∀ᶠ n in l,
      Integrable (fun ω ↦ ((Q₁ n ω).descFactorial r : ℝ) * ((Q₂ n ω).descFactorial s : ℝ)) (μ n))
    (hfac : ∀ r s : ℕ,
      Tendsto (fun n ↦ ∫ ω, ((Q₁ n ω).descFactorial r : ℝ) * ((Q₂ n ω).descFactorial s : ℝ) ∂(μ n))
        l (𝓝 ((lam₁ : ℝ) ^ r * (lam₂ : ℝ) ^ s))) :
    TendstoInDistribution (fun n ω ↦ ((Q₁ n ω : ℝ), (Q₂ n ω : ℝ))) l id μ
      (((ProbabilityTheory.poissonMeasure lam₁).map Nat.cast).prod
        ((ProbabilityTheory.poissonMeasure lam₂).map Nat.cast)) := by
  let Q (n : ι) (ω : Ω n) : Fin 2 → ℕ := ![Q₁ n ω, Q₂ n ω]
  let lam : Fin 2 → ℝ≥0 := ![lam₁, lam₂]
  have hQ (n : ι) : AEMeasurable (Q n) (μ n) :=
    aemeasurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨hQ₁ n, hQ₂ n⟩)
  have hpt (n : ι) (ω : Ω n) (r : Fin 2 → ℕ) :
      ∏ i : Fin 2, (descPochhammer ℝ (r i)).eval (Q n ω i : ℝ) =
        ((Q₁ n ω).descFactorial (r 0) : ℝ) * ((Q₂ n ω).descFactorial (r 1) : ℝ) := by
    rw [Fin.prod_univ_two]; simp [Q, descPochhammer_eval_eq_descFactorial]
  have hpi :=
    ProbabilityTheory.tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment
      (l := l) (lam := lam) hQ
      (fun r ↦ (hint (r 0) (r 1)).mono fun n hn ↦ hn.congr (ae_of_all _ fun ω ↦ (hpt n ω r).symm))
      (fun r ↦ by
        rw [show ∏ i : Fin 2, (lam i : ℝ) ^ r i = (lam₁ : ℝ) ^ r 0 * (lam₂ : ℝ) ^ r 1 by
          rw [Fin.prod_univ_two]; simp [lam]]
        exact (hfac (r 0) (r 1)).congr fun n ↦
          integral_congr_ae (ae_of_all _ fun ω ↦ (hpt n ω r).symm))
  let ν₁ : Measure ℝ := (ProbabilityTheory.poissonMeasure lam₁).map Nat.cast
  let ν₂ : Measure ℝ := (ProbabilityTheory.poissonMeasure lam₂).map Nat.cast
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr inferInstance
  have hvec_eq :
      (fun i : Fin 2 ↦ (ProbabilityTheory.poissonMeasure (lam i)).map (Nat.cast : ℕ → ℝ)) =
        ![ν₁, ν₂] := by ext i; fin_cases i <;> rfl
  have hmap : (Measure.pi fun i : Fin 2 ↦
        (ProbabilityTheory.poissonMeasure (lam i)).map (Nat.cast : ℕ → ℝ)).map
        (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) = ν₁.prod ν₂ := by
    rw [hvec_eq]; exact (measurePreserving_finTwoArrow_vec ν₁ ν₂).map_eq
  exact tendstoInDistribution_id_of_map_eq (g := fun x : Fin 2 → ℝ ↦ (x 0, x 1))
    ((continuous_apply 0).prodMk (continuous_apply 1)) hpi hmap

/-! ### 3. Trivariate Gaussian Moments, Isserlis Recurrences, and Method of Moments -/

/-- Mixed moment `E[N_0^r N_1^s N_2^t]` of the centered trivariate Gaussian distribution
`multivariateGaussian 0 S` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def trivariateGaussianMoment (S : Matrix (Fin 3) (Fin 3) ℝ) (r s t : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), x 0 ^ r * x 1 ^ s * x 2 ^ t
    ∂(ProbabilityTheory.multivariateGaussian 0 S)

/-- Unfolding characterization of `trivariateGaussianMoment`. -/
theorem trivariateGaussianMoment_def (S : Matrix (Fin 3) (Fin 3) ℝ) (r s t : ℕ) :
    trivariateGaussianMoment S r s t =
      ∫ x : EuclideanSpace ℝ (Fin 3), x 0 ^ r * x 1 ^ s * x 2 ^ t
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by rfl

@[simp, grind =]
theorem trivariateGaussianMoment_zero (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivariateGaussianMoment S 0 0 0 = 1 := by simp [trivariateGaussianMoment_def]

/-- Marginal evaluation of `trivariateGaussianMoment S 0 0 t` for positive-semidefinite `S`. -/
theorem trivariateGaussianMoment_zero_zero {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (t : ℕ) :
    trivariateGaussianMoment S 0 0 t = stdNormalMoment t * (S 2 2) ^ ((t : ℝ) / 2) := by
  have hS22 : 0 ≤ S 2 2 := hS.diag_nonneg
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 3))) hS (i := (2 : Fin 3))
  have hint_eq : trivariateGaussianMoment S 0 0 t =
      ∫ y : ℝ, y ^ t ∂(ProbabilityTheory.gaussianReal 0 (S 2 2).toNNReal) := by
    rw [trivariateGaussianMoment_def]; simp only [pow_zero, one_mul]
    rw [← integral_map (f := fun y : ℝ ↦ y ^ t) (by fun_prop) (by fun_prop), hmp.map_eq,
      PiLp.zero_apply]
  rw [hint_eq]
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]
    have h1 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (S 2 2).toNNReal k
    have h2 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h1 h2
    rw [h1, stdNormalMoment_def, h2, Real.coe_toNNReal _ hS22,
      show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast, mul_comm]
  · have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal
      0 (S 2 2).toNNReal k
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at hodd
    rw [hodd, stdNormalMoment_odd, zero_mul]

private def multiIdxFiber (k : Fin 3 → ℕ) (i : Fin 3) : Finset (Fin 3 × ℕ) :=
  (Finset.range (k i)).image (fun m ↦ (i, m))

private lemma multiIdxFiber_pairwiseDisjoint (k : Fin 3 → ℕ) :
    (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (multiIdxFiber k) := by
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [multiIdxFiber, Finset.mem_image, Finset.mem_range] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁
  obtain ⟨_, _, heq⟩ := hp₂
  exact hne (Prod.mk.inj heq).1.symm

private def multiIdxFinset (k : Fin 3 → ℕ) : Finset (Fin 3 × ℕ) :=
  Finset.univ.biUnion (multiIdxFiber k)

private lemma mem_multiIdxFinset {k : Fin 3 → ℕ} {p : Fin 3 × ℕ} :
    p ∈ multiIdxFinset k ↔ p.2 < k p.1 := by
  simp only [multiIdxFinset, multiIdxFiber, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨_, _, hm, heq⟩ ↦ by cases heq; exact hm, fun hp ↦ ⟨p.1, p.2, hp, Prod.eta p⟩⟩

private lemma prod_multiIdxFinset_eq (k : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∏ p ∈ multiIdxFinset k, x p.1) = x 0 ^ k 0 * x 1 ^ k 1 * x 2 ^ k 2 := by
  rw [multiIdxFinset, Finset.prod_biUnion (multiIdxFiber_pairwiseDisjoint k)]
  have hprod : (∏ i : Fin 3, ∏ p ∈ multiIdxFiber k i, x p.1) = ∏ i : Fin 3, x i ^ k i :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [multiIdxFiber, Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      simp
  rw [hprod, Fin.prod_univ_three]

private lemma trivariateGaussianMoment_vec_eq_sum_isPairing {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (k : Fin 3 → ℕ) :
    trivariateGaussianMoment S (k 0) (k 1) (k 2) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (multiIdxFinset k) ↦ P.IsPairing),
        ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight (fun u v : Fin 3 × ℕ ↦ S u.1 v.1) B := by
  rw [trivariateGaussianMoment_def,
    ← integral_congr_ae (ae_of_all _ fun x ↦ prod_multiIdxFinset_eq k x),
    ProbabilityTheory.integral_prod_eval_multivariateGaussian_zero hS (multiIdxFinset k) Prod.fst]

private lemma multiIdxFinset_erase_top (k : Fin 3 → ℕ) (i₀ : Fin 3) :
    (multiIdxFinset (Function.update k i₀ (k i₀ + 1))).erase (i₀, k i₀) = multiIdxFinset k := by
  ext ⟨i, m⟩
  simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, not_and, mem_multiIdxFinset]
  by_cases hi : i = i₀
  · subst hi; simp only [Function.update_self, true_implies]; omega
  · simp [hi]

private def multiIdxEraseEquiv (k : Fin 3 → ℕ) (j : Fin 3) (a : ℕ) (ha : a < k j) :
    ((multiIdxFinset k).erase (j, a)) ≃ multiIdxFinset (Function.update k j (k j - 1)) where
  toFun u :=
    ⟨(u.1.1, if u.1.1 = j ∧ a < u.1.2 then u.1.2 - 1 else u.1.2), by
      have hu := Finset.mem_erase.mp u.2
      have hmem := mem_multiIdxFinset.mp hu.2
      rw [mem_multiIdxFinset]
      by_cases hij : u.1.1 = j
      · have hne : u.1.2 ≠ a := fun h ↦ hu.1 (Prod.ext hij h)
        rw [hij] at hmem ⊢; simp only [true_and, Function.update_self]; split_ifs <;> omega
      · simp [hij, hmem]⟩
  invFun v :=
    ⟨(v.1.1, if v.1.1 = j ∧ a ≤ v.1.2 then v.1.2 + 1 else v.1.2), by
      have hmem := mem_multiIdxFinset.mp v.2
      rw [Finset.mem_erase, mem_multiIdxFinset]
      by_cases hij : v.1.1 = j
      · rw [hij, Function.update_self] at hmem
        simp only [hij, true_and, ne_eq, Prod.mk.injEq]; split_ifs <;> omega
      · rw [Function.update_of_ne hij] at hmem
        simp only [hij, false_and, ↓reduceIte, ne_eq, Prod.mk.injEq, false_and, not_false_eq_true,
          true_and]
        exact hmem⟩
  left_inv u := by
    rcases u with ⟨⟨i, m⟩, hu⟩
    have hne := (Finset.mem_erase.mp hu).1
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only
    by_cases hij : i = j
    · subst hij; have hma : m ≠ a := fun h ↦ hne (Prod.ext rfl h)
      split_ifs <;> omega
    · simp [hij]
  right_inv v := by
    rcases v with ⟨⟨i, m⟩, _⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only
    by_cases hij : i = j
    · subst hij; split_ifs <;> omega
    · simp [hij]

private lemma trivariateGaussianMoment_succ_coord {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (k : Fin 3 → ℕ) (i₀ : Fin 3) :
    trivariateGaussianMoment S
        (Function.update k i₀ (k i₀ + 1) 0)
        (Function.update k i₀ (k i₀ + 1) 1)
        (Function.update k i₀ (k i₀ + 1) 2) =
      ∑ j : Fin 3, (k j : ℝ) * S i₀ j *
        trivariateGaussianMoment S
          (Function.update k j (k j - 1) 0)
          (Function.update k j (k j - 1) 1)
          (Function.update k j (k j - 1) 2) := by
  let K : (Fin 3 × ℕ) → (Fin 3 × ℕ) → ℝ := fun u v ↦ S u.1 v.1
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hK_symm (u v : Fin 3 × ℕ) : K u v = K v u := (hS_symm.apply u.1 v.1).symm
  let k' := Function.update k i₀ (k i₀ + 1)
  let x₀ : Fin 3 × ℕ := (i₀, k i₀)
  have hx₀ : x₀ ∈ multiIdxFinset k' := by rw [mem_multiIdxFinset]; simp [x₀, k']
  rw [trivariateGaussianMoment_vec_eq_sum_isPairing hS k',
    Finpartition.sum_filter_isPairing_eq_sum_erase hx₀ (ProbabilityTheory.pairBlockWeight K),
    multiIdxFinset_erase_top k i₀]
  have hterm (y : Fin 3 × ℕ) (hy : y ∈ multiIdxFinset k) :
      ProbabilityTheory.pairBlockWeight K {x₀, y} *
          (∑ Q ∈ Finset.univ.filter
              (fun Q : Finpartition ((multiIdxFinset k).erase y) ↦ Q.IsPairing),
            ∏ B ∈ Q.parts, ProbabilityTheory.pairBlockWeight K B) =
        S i₀ y.1 *
          trivariateGaussianMoment S
            (Function.update k y.1 (k y.1 - 1) 0)
            (Function.update k y.1 (k y.1 - 1) 1)
            (Function.update k y.1 (k y.1 - 1) 2) := by
    have hy_lt : y.2 < k y.1 := mem_multiIdxFinset.mp hy
    have hxy_ne : x₀ ≠ y := fun heq ↦ by
      have h1 : i₀ = y.1 := (Prod.mk.inj heq).1
      have h2 : k i₀ = y.2 := (Prod.mk.inj heq).2
      subst h1; omega
    rw [ProbabilityTheory.pairBlockWeight_pair hxy_ne (hK_symm x₀ y)]
    congr 1
    rw [← Prod.eta y,
      ProbabilityTheory.sum_isPairing_pairBlockWeight_equiv
        (multiIdxEraseEquiv k y.1 y.2 hy_lt) hK_symm hK_symm (fun _ _ _ ↦ rfl),
      ← trivariateGaussianMoment_vec_eq_sum_isPairing hS (Function.update k y.1 (k y.1 - 1))]
  rw [Finset.sum_congr rfl fun y hy ↦ hterm y hy, multiIdxFinset,
    Finset.sum_biUnion (multiIdxFiber_pairwiseDisjoint k)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [multiIdxFiber, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    simp [mul_assoc]

/-- Odd-order trivariate centered Gaussian moments vanish. -/
theorem trivariateGaussianMoment_of_odd {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) {r s t : ℕ} (hodd : Odd (r + s + t)) :
    trivariateGaussianMoment S r s t = 0 := by
  let k : Fin 3 → ℕ := ![r, s, t]
  have hcard : #(multiIdxFinset k) = r + s + t := by
    rw [multiIdxFinset, Finset.card_biUnion (multiIdxFiber_pairwiseDisjoint k)]
    have hfib (i : Fin 3) : #(multiIdxFiber k i) = k i := by
      rw [multiIdxFiber, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_range]
    simp [hfib, Fin.sum_univ_three, k, Nat.add_assoc]
  have hprod_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∏ p ∈ multiIdxFinset k, x p.1) = x 0 ^ r * x 1 ^ s * x 2 ^ t :=
    fun x ↦ prod_multiIdxFinset_eq k x
  rw [trivariateGaussianMoment_def, ← integral_congr_ae (ae_of_all _ hprod_eq)]
  exact ProbabilityTheory.integral_prod_eval_multivariateGaussian_zero_of_odd hS
    (hcard ▸ hodd) Prod.fst

/-- **First coordinate Isserlis recurrence** for `trivariateGaussianMoment`:
`c(r + 1, s, t) = r S_{0,0} c(r - 1, s, t) + s S_{0,1} c(r, s - 1, t) + t S_{0,2} c(r, s, t - 1)`.
-/
theorem trivariateGaussianMoment_succ_first {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (r s t : ℕ) :
    trivariateGaussianMoment S (r + 1) s t =
      (r : ℝ) * S 0 0 * trivariateGaussianMoment S (r - 1) s t +
      (s : ℝ) * S 0 1 * trivariateGaussianMoment S r (s - 1) t +
      (t : ℝ) * S 0 2 * trivariateGaussianMoment S r s (t - 1) := by
  have h := trivariateGaussianMoment_succ_coord hS ![r, s, t] 0
  rw [Fin.sum_univ_three] at h
  simpa [Function.update] using h

/-- **Second coordinate Isserlis recurrence** for `trivariateGaussianMoment`:
`c(r, s + 1, t) = r S_{1,0} c(r - 1, s, t) + s S_{1,1} c(r, s - 1, t) + t S_{1,2} c(r, s, t - 1)`.
-/
theorem trivariateGaussianMoment_succ_second {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (r s t : ℕ) :
    trivariateGaussianMoment S r (s + 1) t =
      (r : ℝ) * S 1 0 * trivariateGaussianMoment S (r - 1) s t +
      (s : ℝ) * S 1 1 * trivariateGaussianMoment S r (s - 1) t +
      (t : ℝ) * S 1 2 * trivariateGaussianMoment S r s (t - 1) := by
  have h := trivariateGaussianMoment_succ_coord hS ![r, s, t] 1
  rw [Fin.sum_univ_three] at h
  simpa [Function.update] using h

/-- **Third coordinate Isserlis recurrence** for `trivariateGaussianMoment`:
`c(r, s, t + 1) = r S_{2,0} c(r - 1, s, t) + s S_{2,1} c(r, s - 1, t) + t S_{2,2} c(r, s, t - 1)`.
-/
theorem trivariateGaussianMoment_succ_third {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (r s t : ℕ) :
    trivariateGaussianMoment S r s (t + 1) =
      (r : ℝ) * S 2 0 * trivariateGaussianMoment S (r - 1) s t +
      (s : ℝ) * S 2 1 * trivariateGaussianMoment S r (s - 1) t +
      (t : ℝ) * S 2 2 * trivariateGaussianMoment S r s (t - 1) := by
  have h := trivariateGaussianMoment_succ_coord hS ![r, s, t] 2
  rw [Fin.sum_univ_three] at h
  simpa [Function.update] using h

/-- **Trivariate Gaussian method of moments on `ℕ`**: if random vectors
`Z n : Ω n → EuclideanSpace ℝ (Fin 3)` have eventually integrable mixed moments of all orders
`(r, s, t)` converging to `trivariateGaussianMoment S r s t`, then `Z n` converges in distribution
to `multivariateGaussian 0 S`. -/
theorem tendstoInDistribution_multivariateGaussian_fin3_nat
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 3)} (hZ : ∀ n, AEMeasurable (Z n) (μ n))
    (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hint : ∀ r s t : ℕ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ Z n ω 0 ^ r * Z n ω 1 ^ s * Z n ω 2 ^ t) (μ n))
    (hmom : ∀ r s t : ℕ,
      Tendsto (fun n : ℕ ↦ ∫ ω, Z n ω 0 ^ r * Z n ω 1 ^ s * Z n ω 2 ^ t ∂(μ n))
        atTop (𝓝 (trivariateGaussianMoment S r s t))) :
    TendstoInDistribution Z atTop id μ (ProbabilityTheory.multivariateGaussian 0 S) := by
  let γ : Measure (EuclideanSpace ℝ (Fin 3)) := ProbabilityTheory.multivariateGaussian 0 S
  refine TendstoInDistribution.of_tendsto_charFun hZ aemeasurable_id fun v ↦ ?_
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := innerSL ℝ v
  have hL_apply (x : EuclideanSpace ℝ (Fin 3)) : L x = ⟪x, v⟫ := real_inner_comm x v
  let ν : Measure ℝ := γ.map L
  have hν_gauss : ν = ProbabilityTheory.gaussianReal (γ[L]) (Var[L; γ].toNNReal) :=
    IsGaussian.map_eq_gaussianReal L
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).mpr inferInstance
  have hν_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|)) ν :=
    ⟨1, zero_lt_one, hν_gauss ▸ integrable_exp_abs_gaussianReal (γ[L]) (Var[L; γ].toNNReal)⟩
  have hexpand (x : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
      L x ^ m = ∑ k ∈ Finset.piAntidiag Finset.univ m,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin 3, v i ^ k i) *
          (x 0 ^ k 0 * x 1 ^ k 1 * x 2 ^ k 2) := by
    have hlin : L x = ∑ i : Fin 3, v i * x i := by
      rw [hL_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
    rw [hlin, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Fin.prod_univ_three (fun i ↦ x i ^ k i)]
    ring
  have hint_L (m : ℕ) : ∀ᶠ n in atTop, Integrable (fun ω ↦ L (Z n ω) ^ m) (μ n) := by
    filter_upwards [(Filter.eventually_all_finset
      (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m)).mpr
      fun k _ ↦ hint (k 0) (k 1) (k 2)] with n hn
    simp_rw [hexpand (Z n _)]
    exact integrable_finsetSum _ fun k hk ↦ (hn k hk).const_mul _
  have hγ_mon (r s t : ℕ) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ r * x 1 ^ s * x 2 ^ t) γ :=
    (ProbabilityTheory.integrable_prod_eval_multivariateGaussian_zero S
      (multiIdxFinset ![r, s, t]) Prod.fst).congr
      (ae_of_all _ fun x ↦ by simpa using prod_multiIdxFinset_eq ![r, s, t] x)
  have hmom_L (m : ℕ) :
      Tendsto (fun n : ℕ ↦ ∫ ω, L (Z n ω) ^ m ∂(μ n)) atTop (𝓝 (∫ y, y ^ m ∂ν)) := by
    have hν_eq : ∫ y, y ^ m ∂ν = ∑ k ∈ Finset.piAntidiag Finset.univ m,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin 3, v i ^ k i) *
          trivariateGaussianMoment S (k 0) (k 1) (k 2) := by
      rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
      simp_rw [hexpand]
      rw [integral_finsetSum _ fun k _ ↦ (hγ_mon (k 0) (k 1) (k 2)).const_mul _]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [integral_const_mul, ← trivariateGaussianMoment_def]
    rw [hν_eq]
    have hlim := tendsto_finsetSum (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m)
      fun k _ ↦ (hmom (k 0) (k 1) (k 2)).const_mul
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin 3, v i ^ k i)
    refine hlim.congr' <| ((Filter.eventually_all_finset
      (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m)).mpr
      fun k _ ↦ hint (k 0) (k 1) (k 2)).mono fun n hn ↦ ?_
    dsimp only; simp_rw [hexpand (Z n _)]
    rw [integral_finsetSum _ fun k hk ↦ (hn k hk).const_mul _]
    exact (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _).symm
  have hdist_L := ProbabilityTheory.tendstoInDistribution_of_forall_tendsto_integral_pow
    (fun n ↦ L.continuous.measurable.comp_aemeasurable (hZ n)) hν_exp hint_L hmom_L
  have hchar := hdist_L.tendsto_charFun 1
  have hlim_eq : charFun (ν.map id) 1 = charFun (γ.map id) v := by
    rw [Measure.map_id, charFun_map_eq_charFun_map_inner_one aemeasurable_id]
    exact congrArg (charFun · 1) (congrArg (γ.map ·) (funext fun x ↦ hL_apply x))
  rw [hlim_eq] at hchar
  refine hchar.congr fun n ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one (hZ n)]
  exact congrArg (charFun · 1) (congrArg ((μ n).map ·) (funext fun ω ↦ hL_apply (Z n ω)))

/-- **Trivariate Gaussian method of moments on `NatGe2`**: if random vectors
`Z n : Ω n → EuclideanSpace ℝ (Fin 3)` have eventually integrable mixed moments of all orders
`(r, s, t)` converging to `trivariateGaussianMoment S r s t`, then `Z n` converges in distribution
to `multivariateGaussian 0 S`. -/
theorem tendstoInDistribution_multivariateGaussian_fin3
    {Ω : NatGe2 → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : NatGe2) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : (n : NatGe2) → Ω n → EuclideanSpace ℝ (Fin 3)} (hZ : ∀ n, AEMeasurable (Z n) (μ n))
    (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hint : ∀ r s t : ℕ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ Z n ω 0 ^ r * Z n ω 1 ^ s * Z n ω 2 ^ t) (μ n))
    (hmom : ∀ r s t : ℕ,
      Tendsto (fun n : NatGe2 ↦ ∫ ω, Z n ω 0 ^ r * Z n ω 1 ^ s * Z n ω 2 ^ t ∂(μ n))
        atTop (𝓝 (trivariateGaussianMoment S r s t))) :
    TendstoInDistribution Z atTop id μ (ProbabilityTheory.multivariateGaussian 0 S) :=
  tendstoInDistribution_of_natGe2 <|
    tendstoInDistribution_multivariateGaussian_fin3_nat
      (fun m ↦ hZ (natGe2OrderIso m)) S
      (fun r s t ↦ natGe2OrderIso.tendsto_atTop.eventually (hint r s t))
      (fun r s t ↦ (hmom r s t).comp natGe2OrderIso.tendsto_atTop)

/-- **Coordinate projection and standardization of a trivariate centered Gaussian limit**: if
`Z n : Ω n → EuclideanSpace ℝ (Fin 3)` converges in distribution along `l` to
`multivariateGaussian 0 S` with `S.PosSemidef` and `0 < S i i`, then
`fun n ω ↦ Z n ω i / Real.sqrt (S i i)` converges in distribution along `l` to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_coord_of_multivariateGaussian_fin3
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : (n : ι) → Ω n → EuclideanSpace ℝ (Fin 3)}
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (i : Fin 3) (hSii : 0 < S i i)
    (hZ : TendstoInDistribution Z l id μ (ProbabilityTheory.multivariateGaussian 0 S)) :
    TendstoInDistribution (fun n ω ↦ Z n ω i / Real.sqrt (S i i)) l id μ
      (ProbabilityTheory.gaussianReal 0 1) := by
  let c : ℝ := (Real.sqrt (S i i))⁻¹
  let ev : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x i
  have hev : Continuous ev := by fun_prop
  have hg : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i / Real.sqrt (S i i)) :=
    hev.div_const (Real.sqrt (S i i))
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 3))) hS (i := i)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i / Real.sqrt (S i i)) =
      (fun y : ℝ ↦ c * y) ∘ ev := by
    ext x; simp [c, ev, div_eq_inv_mul]
  have hmap : (ProbabilityTheory.multivariateGaussian 0 S).map
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i / Real.sqrt (S i i)) =
      ProbabilityTheory.gaussianReal 0 1 := by
    rw [hcomp, ← Measure.map_map (continuous_const_mul c).measurable hev.measurable, hmp.map_eq,
      PiLp.zero_apply, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp [c, inv_pow, Real.sq_sqrt hSii.le, Real.coe_toNNReal _ hSii.le, inv_mul_cancel₀ hSii.ne']
  exact tendstoInDistribution_id_of_map_eq hg hZ hmap

/-- **Middle-coordinate standardization of a trivariate centered Gaussian limit**: if
`Z n : Ω n → EuclideanSpace ℝ (Fin 3)` converges in distribution along `l` to
`multivariateGaussian 0 S` with `S.PosSemidef` and `0 < S 1 1`, then
`fun n ω ↦ Z n ω 1 / Real.sqrt (S 1 1)` converges in distribution along `l` to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_coord1_of_multivariateGaussian_fin3
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : (n : ι) → Ω n → EuclideanSpace ℝ (Fin 3)}
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (hS11 : 0 < S 1 1)
    (hZ : TendstoInDistribution Z l id μ (ProbabilityTheory.multivariateGaussian 0 S)) :
    TendstoInDistribution (fun n ω ↦ Z n ω 1 / Real.sqrt (S 1 1)) l id μ
      (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_coord_of_multivariateGaussian_fin3 hS 1 hS11 hZ

end Papers.arxiv_2204_07676
