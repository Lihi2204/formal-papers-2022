module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abdullah Naeem, Miroslav Pajic,
   "Transportation-Inequalities, Lyapunov Stability and Sampling for Dynamical Systems on
   Continuous State Space", arXiv:2205.12448 (v2), https://arxiv.org/abs/2205.12448. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.InformationTheory.KullbackLeibler.MarkovContraction
import PaperLib.InformationTheory.KullbackLeibler.MarkovTensorization
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Preliminaries, Tensorization, and Trajectory Concentration

This module formalizes Section 2.1, Section 2.2, and Section 2.3 of Muhammad Abdullah Naeem and
Miroslav Pajic, *Transportation-Inequalities, Lyapunov Stability and Sampling for Dynamical Systems
on Continuous State Space* (`arXiv:2205.12448v2`), establishing the `T₁^d(C)` transportation–entropy
inequality, Bobkov–Götze duality, single-sample and `ℓ¹`-trajectory Lipschitz deviation bounds,
Djellout–Guillin–Wu trajectory tensorization for contracting Markov chains, empirical-average
concentration around the stationary mean, and exponential correlation decay under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2205_12448.wassersteinEDist_le_sqrt_two_mul_klDiv`,
  `Papers.arxiv_2205_12448.wassersteinDist_le_sqrt_two_mul_toReal_klDiv`,
  `Papers.arxiv_2205_12448.hasTransportEntropy_iff_forall_wassersteinDist_le_sqrt`:
  square-root `ENNReal` and `ℝ` characterizations of `InformationTheory.HasTransportEntropy`.
* `Papers.arxiv_2205_12448.bobkovGotze_iff`,
  `Papers.arxiv_2205_12448.bobkovGotze_integral_exp_le`: Bobkov–Götze equivalence between `T₁`
  and sub-Gaussian moment-generating function bounds for centered Lipschitz functions.
* `Papers.arxiv_2205_12448.lipschitz_deviation_le`: single-sample exponential deviation bound for
  Lipschitz observables under `HasTransportEntropy`.
* `Papers.arxiv_2205_12448.lipschitzWith_empiricalAverage`,
  `Papers.arxiv_2205_12448.empirical_average_deviation_of_piLp_transportEntropy`,
  `Papers.arxiv_2205_12448.piLp_two_dist_eq`,
  `Papers.arxiv_2205_12448.lipschitzWith_empiricalAverage_l2`,
  `Papers.arxiv_2205_12448.empirical_average_deviation_of_piLp_two_transportEntropy`: `1/N`- and
  `1/√N`-Lipschitz empirical-average deviation bounds on `PiLp 1` and `PiLp 2`.
* `Papers.arxiv_2205_12448.markovChainLaw_prefix_hasTransportEntropy`: Djellout–Guillin–Wu
  trajectory `T₁` bound for `N`-step Markov chain laws.
* `Papers.arxiv_2205_12448.wassersteinEDist_pow_invariant_le`,
  `Papers.arxiv_2205_12448.markovChainLaw_empirical_average_deviation_stationary`: geometric
  `1`-Wasserstein contraction toward an invariant probability measure and empirical-average
  concentration around the stationary expectation.
* `Papers.arxiv_2205_12448.markovChainLaw_covariance_decay`: exponential decay of covariance for
  Lipschitz observables along a contracting Markov chain.

## Source correspondence

Formalizes `l4dc2023-sample.tex` (`arXiv:2205.12448v2`, Section 2.1,
Section 2.2, and Section 2.3):
* Definition 1: `wassersteinEDist_le_sqrt_two_mul_klDiv`,
  `wassersteinDist_le_sqrt_two_mul_toReal_klDiv`,
  `hasTransportEntropy_iff_forall_wassersteinDist_le_sqrt`.
* Lemma 1: `bobkovGotze_iff`, `bobkovGotze_integral_exp_le`.
* Remark 1: `lipschitz_deviation_le`.
* Equation: `lipschitzWith_empiricalAverage`,
  `empirical_average_deviation_of_piLp_transportEntropy`.
* Lemma 2: `markovChainLaw_prefix_hasTransportEntropy`.
* Theorem 1:
  `wassersteinEDist_pow_invariant_le`, `markovChainLaw_empirical_average_deviation_stationary`.
* Section 2.3 Remark 2: `piLp_two_dist_eq`,
  `lipschitzWith_empiricalAverage_l2`, `empirical_average_deviation_of_piLp_two_transportEntropy`.
* Decay of correlation: `markovChainLaw_covariance_decay`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_12448

/-! ### Section 2.1: Transportation–Entropy Inequalities and Bobkov–Götze Duality -/

section DefinitionOne

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Definition 1 (`ENNReal` square-root form)**: if `μ` satisfies `HasTransportEntropy μ C`,
then for every probability measure `ν` with finite KL divergence `klDiv ν μ ≠ ∞`,
`W₁(μ, ν) ≤ (2 * C * klDiv ν μ) ^ (1 / 2)`. -/
theorem wassersteinEDist_le_sqrt_two_mul_klDiv
    {μ ν : Measure X} [IsProbabilityMeasure ν] {C : ℝ≥0}
    (hT : InformationTheory.HasTransportEntropy μ C)
    (hkl : InformationTheory.klDiv ν μ ≠ ∞) :
    TauCeti.wassersteinEDist 1 μ ν ≤
      (2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ) ^ (1 / 2 : ℝ) := by
  have hsq : TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤
      2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 μ ν]
    exact hT.wassersteinEDist_sq_le ν hkl
  have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrpow
  exact hrpow

/-- **Definition 1 (`ℝ` square-root form)**: if `μ` satisfies `HasTransportEntropy μ C`, then for
every probability measure `ν` with `klDiv ν μ ≠ ∞`,
`(W₁(μ, ν)).toReal ≤ Real.sqrt (2 * C * (klDiv ν μ).toReal)`. -/
theorem wassersteinDist_le_sqrt_two_mul_toReal_klDiv
    {μ ν : Measure X} [IsProbabilityMeasure ν] {C : ℝ≥0}
    (hT : InformationTheory.HasTransportEntropy μ C)
    (hkl : InformationTheory.klDiv ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal) := by
  have hsq : TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤
      2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 μ ν]
    exact hT.wassersteinEDist_sq_le ν hkl
  have hrhs_ne : 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl
  have hreal : (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2 ≤
      2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := by
    have h1 := ENNReal.toReal_mono hrhs_ne hsq
    simpa [ENNReal.toReal_pow, ENNReal.toReal_mul] using h1
  exact Real.le_sqrt_of_sq_le hreal

private lemma hasFiniteMoment_one_of_forall_wassersteinDist_le_sqrt
    {μ : Measure X} [IsProbabilityMeasure μ] {C : ℝ≥0}
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → InformationTheory.klDiv ν μ ≠ ∞ →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal)) :
    TauCeti.HasFiniteMoment 1 μ := by
  by_contra hnot
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have huniv : (⋃ R : ℕ, Metric.closedBall x₀ (R : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    obtain ⟨R, hR⟩ := exists_nat_ge (dist x₀ x)
    exact ⟨R, by rw [dist_comm]; exact hR⟩
  have htend : Tendsto (fun R : ℕ ↦ μ (Metric.closedBall x₀ (R : ℝ))) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun m : ℕ ↦ Metric.closedBall x₀ (m : ℝ))
      (fun m n hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
    rwa [huniv, measure_univ] at ht
  have hev : ∀ᶠ R : ℕ in atTop, (1 / 2 : ℝ≥0∞) < μ (Metric.closedBall x₀ (R : ℝ)) :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
  obtain ⟨R, hR1, hRhalf⟩ := (eventually_ge_atTop 1 |>.and hev).exists
  let A : Set X := Metric.closedBall x₀ (R : ℝ)
  have hA_meas : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  let p : ℝ := μ.real A
  have hp_ge : 1 / 2 ≤ p := by
    have h1 : (1 / 2 : ℝ≥0∞) ≤ μ A := hRhalf.le
    have h2 := ENNReal.toReal_mono (measure_ne_top μ A) h1
    simpa [p, Measure.real] using h2
  have hp_le : p ≤ 1 := by
    simpa [p, Measure.real, probReal_univ] using measureReal_mono (subset_univ A) (μ := μ)
  let B : ℕ → Set X := fun k ↦ {x | (2 : ℝ) ^ k ≤ dist x₀ x ∧ dist x₀ x < (2 : ℝ) ^ (k + 1)}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    (measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_lt (continuous_const.dist continuous_id).measurable measurable_const)
  let k₀ : ℕ := R + 1
  have hk₀_bound : 2 * (R : ℝ) ≤ (2 : ℝ) ^ k₀ := by
    have hpow : ∀ n : ℕ, 2 * (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
          simpa using this
        linarith
    exact hpow R
  have hex_k : ∃ k : ℕ, k₀ ≤ k ∧ 32 * (C : ℝ) + 1 < μ.real (B k) * (4 : ℝ) ^ k := by
    by_contra! hle
    have hlin : ∫⁻ x, edist x₀ x ^ (1 : ℝ≥0∞).toReal ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ k₀) +
          ∑' k : ℕ, if k₀ ≤ k then ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μ (B k) else 0 := by
      have hpt : ∀ x : X, edist x₀ x ^ (1 : ℝ≥0∞).toReal ≤
          ENNReal.ofReal ((2 : ℝ) ^ k₀) +
            ∑' k : ℕ, if k₀ ≤ k then
              (B k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) x else 0 := by
        intro x
        rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist]
        by_cases hx : dist x₀ x < (2 : ℝ) ^ k₀
        · exact (ENNReal.ofReal_le_ofReal hx.le).trans le_self_add
        · push Not at hx
          have hex_m : ∃ m : ℕ, dist x₀ x < (2 : ℝ) ^ (m + 1) := by
            obtain ⟨m, hm⟩ := exists_nat_gt (dist x₀ x)
            refine ⟨m, hm.trans_le ?_⟩
            have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
              have : (m + 1 : ℕ) ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
              exact_mod_cast this
            linarith
          classical
          let m := Nat.find hex_m
          have hm_lt : dist x₀ x < (2 : ℝ) ^ (m + 1) := Nat.find_spec hex_m
          have hm_ge : (2 : ℝ) ^ m ≤ dist x₀ x := by
            cases hm_eq : Nat.find hex_m with
            | zero =>
              change (2 : ℝ) ^ (Nat.find hex_m) ≤ dist x₀ x
              rw [hm_eq]
              have : (2 : ℝ) ^ 0 ≤ (2 : ℝ) ^ k₀ :=
                pow_le_pow_right₀ (by norm_num) (Nat.zero_le k₀)
              exact this.trans hx
            | succ m' =>
              have hm_lt' : m' < Nat.find hex_m := by omega
              have hnot := Nat.find_min hex_m hm_lt'
              change (2 : ℝ) ^ (Nat.find hex_m) ≤ dist x₀ x
              rw [hm_eq]
              exact not_lt.mp hnot
          have hkm : k₀ ≤ m := by
            by_contra hlt
            push Not at hlt
            have hpow_lt : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k₀ :=
              pow_le_pow_right₀ (by norm_num) hlt
            linarith
          have hxB : x ∈ B m := ⟨hm_ge, hm_lt⟩
          refine le_add_of_le_right ?_
          refine (ENNReal.ofReal_le_ofReal hm_lt.le).trans ?_
          have hterm : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) =
              if k₀ ≤ m then (B m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (m + 1))) x
              else 0 := by
            simp [hkm, hxB]
          rw [hterm]
          exact le_tsum (f := fun k ↦ if k₀ ≤ k then
            (B k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) x else 0) m
      refine (lintegral_mono hpt).trans ?_
      have hmeas_term : ∀ k : ℕ, Measurable (fun x : X ↦ if k₀ ≤ k then
          (B k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) x else 0) := fun k ↦ by
        by_cases hk : k₀ ≤ k
        · simp only [hk, ite_true]
          exact measurable_const.indicator (hB_meas k)
        · simp only [hk, ite_false]
          exact measurable_const
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun k ↦ (hmeas_term k).aemeasurable)]
      refine add_le_add le_rfl ?_
      gcongr with k
      by_cases hk : k₀ ≤ k
      · simp only [hk, ite_true, lintegral_indicator (hB_meas k), setLIntegral_const]
        exact le_rfl
      · simp [hk]
    let K : ℝ := 32 * (C : ℝ) + 1
    have hK0 : 0 ≤ K := by positivity
    have hsum_fin : (∑' k : ℕ, if k₀ ≤ k then
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μ (B k) else 0) < ∞ := by
      have hbound : ∀ k : ℕ, (if k₀ ≤ k then ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μ (B k) else 0) ≤
          ENNReal.ofReal (2 * K * (1 / 2 : ℝ) ^ k) := fun k ↦ by
        by_cases hk : k₀ ≤ k
        · simp only [hk, ite_true]
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B k)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hk_le := hle k hk
          have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
          calc (2 : ℝ) ^ (k + 1) * μ.real (B k)
              = 2 * ((2 : ℝ) ^ k / (4 : ℝ) ^ k) * (μ.real (B k) * (4 : ℝ) ^ k) := by
                rw [pow_succ]; field_simp
            _ = 2 * ((1 / 2 : ℝ) ^ k) * (μ.real (B k) * (4 : ℝ) ^ k) := by
                have h24 : (2 : ℝ) ^ k / (4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
                  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, one_div, inv_pow]; field_simp
                rw [h24]
            _ ≤ 2 * ((1 / 2 : ℝ) ^ k) * K := by gcongr
            _ = 2 * K * (1 / 2 : ℝ) ^ k := by ring
        · simp [hk]
      refine (?_ : _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * K * (1 / 2 : ℝ) ^ k)).trans_lt ?_
      · gcongr with k
        exact hbound k
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          ((summable_geometric_two).mul_left (2 * K))]
        exact ENNReal.ofReal_lt_top
    have hfin : ∫⁻ x, edist x₀ x ^ (1 : ℝ≥0∞).toReal ∂μ ≠ ∞ :=
      (hlin.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hsum_fin⟩)).ne
    exact hnot ((TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top x₀ μ).mpr hfin)
  obtain ⟨k, hk_ge, hk_gt⟩ := hex_k
  let Bk : Set X := B k
  have hBk_meas : MeasurableSet Bk := hB_meas k
  let q : ℝ := μ.real Bk
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := le_antisymm (not_lt.mp hq0) measureReal_nonneg
    rw [show μ.real (B k) = q from rfl, hq_eq, zero_mul] at hk_gt
    linarith [show (0 : ℝ) < 32 * (C : ℝ) + 1 by positivity]
  have h2R_le : 2 * (R : ℝ) ≤ (2 : ℝ) ^ k :=
    hk₀_bound.trans (pow_le_pow_right₀ (by norm_num) hk_ge)
  have hR_lt : (R : ℝ) < (2 : ℝ) ^ k := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    linarith
  have hdisj : Disjoint A Bk := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have h1 : dist x₀ x ≤ (R : ℝ) := by rw [dist_comm]; exact Metric.mem_closedBall.mp hxA
    have h2 : (2 : ℝ) ^ k ≤ dist x₀ x := hxB.1
    linarith
  have hpq_le : p + q ≤ 1 := by
    calc p + q = μ.real (A ∪ Bk) := (measureReal_union hdisj hBk_meas).symm
      _ ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hq_le : q ≤ 1 / 2 := by linarith
  have hq_le_p : q ≤ p := hq_le.trans hp_ge
  let δ : ℝ := q / 2
  have hδ_pos : 0 < δ := by positivity
  have hδq : δ / q = 1 / 2 := by dsimp [δ]; field_simp
  have hδp : δ / p ≤ 1 / 2 := by
    calc δ / p = (q / 2) / p := rfl
      _ ≤ (p / 2) / p := by gcongr
      _ = 1 / 2 := by field_simp
  classical
  let w : X → ℝ≥0∞ := fun x ↦
    if x ∈ A then ENNReal.ofReal (1 - δ / p)
    else if x ∈ Bk then ENNReal.ofReal (1 + δ / q)
    else 1
  have hw_meas : Measurable w :=
    Measurable.ite hA_meas measurable_const
      (Measurable.ite hBk_meas measurable_const measurable_const)
  let ν : Measure X := μ.withDensity w
  have hw_univ : ∫⁻ x, w x ∂μ = 1 := by
    let f1 : X → ℝ≥0∞ := A.indicator (fun _ ↦ ENNReal.ofReal (1 - δ / p))
    let f2 : X → ℝ≥0∞ := Bk.indicator (fun _ ↦ ENNReal.ofReal (1 + δ / q))
    let f3 : X → ℝ≥0∞ := (A ∪ Bk)ᶜ.indicator (fun _ ↦ 1)
    have hsplit : w = f1 + f2 + f3 := by
      ext x
      by_cases hxA : x ∈ A
      · have hxB : x ∉ Bk := fun hxB ↦ Set.disjoint_left.mp hdisj hxA hxB
        simp [w, f1, f2, f3, hxA, hxB]
      · by_cases hxB : x ∈ Bk
        · simp [w, f1, f2, f3, hxA, hxB]
        · simp [w, f1, f2, f3, hxA, hxB]
    have hf1_m : Measurable f1 := measurable_const.indicator hA_meas
    have hf2_m : Measurable f2 := measurable_const.indicator hBk_meas
    rw [hsplit]
    simp only [Pi.add_apply]
    rw [lintegral_add_left (show Measurable (fun x ↦ f1 x + f2 x) from hf1_m.add hf2_m),
      lintegral_add_left hf1_m]
    simp only [f1, f2, f3, lintegral_indicator hA_meas, lintegral_indicator hBk_meas,
      lintegral_indicator (hA_meas.union hBk_meas).compl, setLIntegral_const, one_mul]
    have hμA : μ A = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
    have hμB : μ Bk = ENNReal.ofReal q := (ENNReal.ofReal_toReal (measure_ne_top μ Bk)).symm
    have hμC : μ (A ∪ Bk)ᶜ = ENNReal.ofReal (1 - p - q) := by
      have hc : μ (A ∪ Bk)ᶜ = 1 - μ (A ∪ Bk) := by
        simpa [measure_univ] using measure_compl (hA_meas.union hBk_meas) (measure_ne_top μ _)
      rw [hc, measure_union hdisj hBk_meas, hμA, hμB, ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      ring_nf
    rw [hμA, hμB, hμC, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) (by positivity),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by linarith) (by positivity))
        (by positivity)) (by linarith)]
    have hsum1 : (1 - δ / p) * p + (1 + δ / q) * q + (1 - p - q) = 1 := by
      field_simp; ring
    rw [hsum1, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν :=
    { measure_univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact hw_univ }
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ w
  have hw_bounds : ∀ x, (2⁻¹ : ℝ) ≤ (w x).toReal ∧ (w x).toReal ≤ 3 / 2 := fun x ↦ by
    by_cases hxA : x ∈ A
    · simp only [w, hxA, ite_true, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ / p)]
      constructor
      · linarith [hδp]
      · have hnonneg : 0 ≤ δ / p := by positivity
        linarith
    · by_cases hxB : x ∈ Bk
      · simp only [w, hxA, hxB, ite_false, ite_true, hδq,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2)]
        norm_num
      · simp [w, hxA, hxB]; norm_num
  have hllr_ae : llr ν μ =ᵐ[ν] fun x ↦ Real.log (w x).toReal := by
    have hrn : ν.rnDeriv μ =ᵐ[ν] w := hν_ac.ae_le (Measure.rnDeriv_withDensity μ hw_meas)
    filter_upwards [hrn] with x hx
    simp [llr, hx]
  have hllr_int : Integrable (llr ν μ) ν := by
    have hlog_meas : Measurable (fun x ↦ Real.log (w x).toReal) :=
      Real.measurable_log.comp (ENNReal.measurable_toReal.comp hw_meas)
    refine (Integrable.of_bound hlog_meas.aestronglyMeasurable (Real.log 2) (.of_forall fun x ↦ ?_))
      |>.congr hllr_ae.symm
    rw [Real.norm_eq_abs, abs_le]
    have hb := hw_bounds x
    refine ⟨?_, ?_⟩
    · calc -Real.log 2 = Real.log (2⁻¹) := (Real.log_inv 2).symm
        _ ≤ Real.log (w x).toReal := Real.log_le_log (by norm_num) hb.1
    · calc Real.log (w x).toReal ≤ Real.log (3 / 2) :=
            Real.log_le_log (by linarith [hb.1]) hb.2
        _ ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  have hkl_ne_top : InformationTheory.klDiv ν μ ≠ ∞ :=
    InformationTheory.klDiv_ne_top hν_ac hllr_int
  have hkl_le : (InformationTheory.klDiv ν μ).toReal ≤ q / 2 := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq hν_ac (by simp),
      integral_congr_ae hllr_ae]
    have hlog_int : Integrable (fun x ↦ (w x).toReal * Real.log (w x).toReal) μ := by
      have hm : Measurable (fun x ↦ (w x).toReal * Real.log (w x).toReal) :=
        (ENNReal.measurable_toReal.comp hw_meas).mul
          (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hw_meas))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (3 / 2 * Real.log 2) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb := hw_bounds x
      have hlog_abs : |Real.log (w x).toReal| ≤ Real.log 2 := abs_le.mpr
        ⟨(Real.log_inv 2).symm ▸ Real.log_le_log (by norm_num) hb.1,
          (Real.log_le_log (by linarith [hb.1]) hb.2).trans (Real.log_le_log (by norm_num)
            (by norm_num))⟩
      rw [abs_of_nonneg (by linarith [hb.1])]
      exact mul_le_mul hb.2 hlog_abs (abs_nonneg _) (by norm_num)
    have hwd : ∫ x, Real.log (w x).toReal ∂ν =
        ∫ x, (w x).toReal * Real.log (w x).toReal ∂μ := by
      have hw_ne_top : ∀ᵐ x ∂μ, w x < ∞ := .of_forall fun x ↦ by
        by_cases hxA : x ∈ A
        · simp [w, hxA]
        · by_cases hxB : x ∈ Bk <;> simp [w, hxA, hxB]
      have h := integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable hw_ne_top
        (fun x ↦ Real.log (w x).toReal)
      simpa [ν, smul_eq_mul] using h
    rw [hwd]
    have hpt_le : ∀ x : X, (w x).toReal * Real.log (w x).toReal ≤
        A.indicator (fun _ ↦ (-δ / p + (δ / p) ^ 2)) x +
          Bk.indicator (fun _ ↦ (δ / q + (δ / q) ^ 2)) x := fun x ↦ by
      by_cases hxA : x ∈ A
      · have hxB : x ∉ Bk := fun hxB ↦ Set.disjoint_left.mp hdisj hxA hxB
        rw [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, add_zero]
        have hwA : (w x).toReal = 1 - δ / p := by
          simp [w, hxA, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ / p)]
        rw [hwA]
        have hlog1 : Real.log (1 - δ / p) ≤ -(δ / p) :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
        calc (1 - δ / p) * Real.log (1 - δ / p)
            ≤ (1 - δ / p) * (-(δ / p)) :=
              mul_le_mul_of_nonneg_left hlog1 (by linarith)
          _ = -δ / p + (δ / p) ^ 2 := by ring
      · by_cases hxB : x ∈ Bk
        · rw [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB, zero_add]
          have hwB : (w x).toReal = 1 + δ / q := by
            simp [w, hxA, hxB, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + δ / q)]
          rw [hwB]
          have hlog2 : Real.log (1 + δ / q) ≤ δ / q :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
          calc (1 + δ / q) * Real.log (1 + δ / q)
              ≤ (1 + δ / q) * (δ / q) :=
                mul_le_mul_of_nonneg_left hlog2 (by positivity)
            _ = δ / q + (δ / q) ^ 2 := by ring
        · simp [w, hxA, hxB]
    have hrhs_int : Integrable (fun x : X ↦
        A.indicator (fun _ ↦ (-δ / p + (δ / p) ^ 2)) x +
          Bk.indicator (fun _ ↦ (δ / q + (δ / q) ^ 2)) x) μ :=
      (integrable_const _ |>.indicator hA_meas).add (integrable_const _ |>.indicator hBk_meas)
    refine (integral_mono hlog_int hrhs_int hpt_le).trans ?_
    rw [integral_add (integrable_const _ |>.indicator hA_meas)
        (integrable_const _ |>.indicator hBk_meas),
      integral_indicator hA_meas, integral_indicator hBk_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    have hcalc : p * (-δ / p + (δ / p) ^ 2) + q * (δ / q + (δ / q) ^ 2) =
        δ ^ 2 / p + δ ^ 2 / q := by field_simp; ring
    change p * (-δ / p + (δ / p) ^ 2) + q * (δ / q + (δ / q) ^ 2) ≤ q / 2
    rw [hcalc]
    have ht1 : δ ^ 2 / p ≤ q / 4 := by
      calc δ ^ 2 / p = (q / 2) ^ 2 / p := rfl
        _ ≤ (q / 2) ^ 2 / q := by gcongr
        _ = q / 4 := by field_simp; ring
    have ht2 : δ ^ 2 / q = q / 4 := by dsimp [δ]; field_simp; ring
    linarith
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
    let μ₀ : Measure X := μ.restrict (A ∪ Bk)ᶜ +
      ENNReal.ofReal (1 - δ / p) • μ.restrict A + μ.restrict Bk
    let γc : Measure (X × X) := μ₀.map (fun x ↦ (x, x)) +
      ENNReal.ofReal (δ / (p * q)) • ((μ.restrict A).prod (μ.restrict Bk))
    have hmeas_diag : Measurable (fun x : X ↦ (x, x)) := by fun_prop
    have hcoup : TauCeti.IsCoupling γc μ ν := by
      constructor
      · have hsmul_fst : ∀ (c : ℝ≥0∞) (ρ : Measure (X × X)), (c • ρ).fst = c • ρ.fst :=
          fun c ρ ↦ by ext t ht; simp [Measure.fst, Measure.map_apply measurable_fst ht]
        have hdiag_fst : (μ₀.map fun x : X ↦ (x, x)).fst = μ₀ := by
          rw [Measure.fst, Measure.map_map measurable_fst hmeas_diag,
            show Prod.fst ∘ (fun x : X ↦ (x, x)) = id from rfl, Measure.map_id]
        have hprod_fst : ((μ.restrict A).prod (μ.restrict Bk)).fst =
            (μ Bk) • μ.restrict A := by
          ext t ht
          rw [Measure.fst, Measure.map_apply measurable_fst ht,
            show Prod.fst ⁻¹' t = t ×ˢ (Set.univ : Set X) by ext z; simp,
            Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            smul_apply, smul_eq_mul, mul_comm]
        rw [Measure.fst_add, hsmul_fst, hdiag_fst, hprod_fst]
        ext s hs
        simp only [μ₀, add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
        have hpart : μ (s ∩ (A ∪ Bk)ᶜ) + μ (s ∩ A) + μ (s ∩ Bk) = μ s := by
          have h1 : Disjoint (s ∩ A) (s ∩ Bk) := hdisj.mono inter_subset_right inter_subset_right
          have h2 : Disjoint (s ∩ (A ∪ Bk)ᶜ) (s ∩ (A ∪ Bk)) :=
            disjoint_compl_left.mono inter_subset_right inter_subset_right
          rw [add_assoc, ← measure_union h1 (hs.inter hBk_meas), ← inter_union_distrib_left,
            ← measure_union h2 (hs.inter (hA_meas.union hBk_meas)), ← inter_union_distrib_left,
            compl_union_self, inter_univ]
        have hμB_eq : μ Bk = ENNReal.ofReal q :=
          (ENNReal.ofReal_toReal (measure_ne_top μ Bk)).symm
        rw [hμB_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show δ / (p * q) * q = δ / p by field_simp]
        have hsum_A : ENNReal.ofReal (1 - δ / p) * μ (s ∩ A) +
            ENNReal.ofReal (δ / p) * μ (s ∩ A) = μ (s ∩ A) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity),
            show 1 - δ / p + δ / p = 1 by ring, ENNReal.ofReal_one, one_mul]
        calc μ (s ∩ (A ∪ Bk)ᶜ) + ENNReal.ofReal (1 - δ / p) * μ (s ∩ A) + μ (s ∩ Bk) +
              ENNReal.ofReal (δ / p) * μ (s ∩ A)
            = μ (s ∩ (A ∪ Bk)ᶜ) + (ENNReal.ofReal (1 - δ / p) * μ (s ∩ A) +
                ENNReal.ofReal (δ / p) * μ (s ∩ A)) + μ (s ∩ Bk) := by ring
          _ = μ (s ∩ (A ∪ Bk)ᶜ) + μ (s ∩ A) + μ (s ∩ Bk) := by rw [hsum_A]
          _ = μ s := hpart
      · have hsmul_snd : ∀ (c : ℝ≥0∞) (ρ : Measure (X × X)), (c • ρ).snd = c • ρ.snd :=
          fun c ρ ↦ by ext t ht; simp [Measure.snd, Measure.map_apply measurable_snd ht]
        have hdiag_snd : (μ₀.map fun x : X ↦ (x, x)).snd = μ₀ := by
          rw [Measure.snd, Measure.map_map measurable_snd hmeas_diag,
            show Prod.snd ∘ (fun x : X ↦ (x, x)) = id from rfl, Measure.map_id]
        have hprod_snd : ((μ.restrict A).prod (μ.restrict Bk)).snd =
            (μ A) • μ.restrict Bk := by
          ext t ht
          rw [Measure.snd, Measure.map_apply measurable_snd ht,
            show Prod.snd ⁻¹' t = (Set.univ : Set X) ×ˢ t by ext z; simp,
            Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            smul_apply, smul_eq_mul]
        rw [Measure.snd_add, hsmul_snd, hdiag_snd, hprod_snd]
        ext s hs
        rw [withDensity_apply _ hs]
        let g1 : X → ℝ≥0∞ := (s ∩ A).indicator (fun _ ↦ ENNReal.ofReal (1 - δ / p))
        let g2 : X → ℝ≥0∞ := (s ∩ Bk).indicator (fun _ ↦ ENNReal.ofReal (1 + δ / q))
        let g3 : X → ℝ≥0∞ := (s ∩ (A ∪ Bk)ᶜ).indicator (fun _ ↦ 1)
        have hsplit_s : s.indicator w = g1 + g2 + g3 := by
          ext x
          by_cases hxs : x ∈ s
          · by_cases hxA : x ∈ A
            · have hxB : x ∉ Bk := fun hxB ↦ Set.disjoint_left.mp hdisj hxA hxB
              simp [w, g1, g2, g3, hxs, hxA, hxB]
            · by_cases hxB : x ∈ Bk
              · simp [w, g1, g2, g3, hxs, hxA, hxB]
              · simp [w, g1, g2, g3, hxs, hxA, hxB]
          · simp [g1, g2, g3, hxs]
        have hg1_m : Measurable g1 := measurable_const.indicator (hs.inter hA_meas)
        have hg2_m : Measurable g2 := measurable_const.indicator (hs.inter hBk_meas)
        rw [← lintegral_indicator hs, hsplit_s]
        simp only [Pi.add_apply]
        rw [lintegral_add_left (show Measurable (fun x ↦ g1 x + g2 x) from hg1_m.add hg2_m),
          lintegral_add_left hg1_m]
        simp only [g1, g2, g3, lintegral_indicator (hs.inter hA_meas),
          lintegral_indicator (hs.inter hBk_meas),
          lintegral_indicator (hs.inter (hA_meas.union hBk_meas).compl),
          setLIntegral_const, one_mul, μ₀, add_apply, smul_apply, smul_eq_mul,
          Measure.restrict_apply hs]
        have hμA_eq : μ A = ENNReal.ofReal p :=
          (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
        rw [hμA_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show δ / (p * q) * p = δ / q by field_simp]
        have hBterm : ENNReal.ofReal (1 + δ / q) * μ (s ∩ Bk) =
            μ (s ∩ Bk) + ENNReal.ofReal (δ / q) * μ (s ∩ Bk) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
        rw [hBterm]
        ring
    have hle_π := TauCeti.wassersteinEDist_le hcoup 1
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hle_π
    have hπ_lt : ∫⁻ z : X × X, ‖edist z.1 z.2‖ₑ ∂γc < ∞ := by
      simp only [eNorm_eq_self]
      have hdiag : ∫⁻ z : X × X, edist z.1 z.2 ∂(μ₀.map fun x : X ↦ (x, x)) = 0 := by
        rw [lintegral_map measurable_edist hmeas_diag]
        simp
      rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, hdiag, zero_add]
      have hprod_le : ∫⁻ z : X × X, edist z.1 z.2 ∂((μ.restrict A).prod (μ.restrict Bk)) ≤
          ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1)) * 1 := by
        have hle_z : ∀ x ∈ A, ∀ y ∈ Bk, edist x y ≤
            ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1)) := fun x hx y hy ↦ by
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : dist x x₀ ≤ R := Metric.mem_closedBall.mp hx
          have h2 : dist x₀ y < (2 : ℝ) ^ (k + 1) := hy.2
          exact (dist_triangle x x₀ y).trans (by linarith)
        rw [lintegral_prod _ measurable_edist.aemeasurable]
        calc ∫⁻ x, ∫⁻ y, edist x y ∂(μ.restrict Bk) ∂(μ.restrict A)
            ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1))
                ∂(μ.restrict Bk) ∂(μ.restrict A) := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem hA_meas fun x hx ↦ ?_)
              refine lintegral_mono_ae (ae_restrict_of_forall_mem hBk_meas fun y hy ↦ ?_)
              exact hle_z x hx y hy
          _ ≤ ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1)) * 1 := by
              simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
              calc ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1)) * μ Bk * μ A
                  ≤ ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1)) * 1 * 1 := by
                    gcongr <;> exact measure_mono (subset_univ _) |>.trans_eq measure_univ
                _ = ENNReal.ofReal ((R : ℝ) + (2 : ℝ) ^ (k + 1)) * 1 := by simp
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hprod_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top)))
    exact (hle_π.trans_lt hπ_lt).ne
  let f : X → ℝ := fun x ↦ min (max (dist x₀ x - (R : ℝ)) 0) ((2 : ℝ) ^ k - (R : ℝ))
  have hf_lip : LipschitzWith 1 f := by
    have h1 : LipschitzWith 1 (fun x ↦ dist x₀ x - (R : ℝ)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, dist_comm x₀] using abs_dist_sub_le x y x₀
    have h2 : LipschitzWith 1 (fun x ↦ max (dist x₀ x - (R : ℝ)) 0) := by
      simpa using h1.max (LipschitzWith.const 0)
    simpa using h2.min (LipschitzWith.const ((2 : ℝ) ^ k - (R : ℝ)))
  have hf_bdd : ∀ x, |f x| ≤ (2 : ℝ) ^ k - (R : ℝ) := fun x ↦ by
    have h0 : 0 ≤ f x := le_min (le_max_right _ _) (by linarith)
    exact abs_le.mpr ⟨by linarith, min_le_right _ _⟩
  have hf_μ : Integrable f μ :=
    Integrable.of_bound hf_lip.continuous.aestronglyMeasurable ((2 : ℝ) ^ k - (R : ℝ))
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hf_ν : Integrable f ν :=
    Integrable.of_bound hf_lip.continuous.aestronglyMeasurable ((2 : ℝ) ^ k - (R : ℝ))
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hf_A : ∀ x ∈ A, f x = 0 := fun x hxA ↦ by
    have hx : dist x₀ x ≤ (R : ℝ) := by rw [dist_comm]; exact Metric.mem_closedBall.mp hxA
    dsimp [f]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hf_Bk : ∀ x ∈ Bk, f x = (2 : ℝ) ^ k - (R : ℝ) := fun x hxB ↦ by
    have hx : (2 : ℝ) ^ k ≤ dist x₀ x := hxB.1
    dsimp [f]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  have hdiff : ∫ x, f x ∂ν - ∫ x, f x ∂μ = δ * ((2 : ℝ) ^ k - (R : ℝ)) := by
    have hw_ne_top : ∀ᵐ x ∂μ, w x < ∞ := .of_forall fun x ↦ by
      by_cases hxA : x ∈ A
      · simp [w, hxA]
      · by_cases hxB : x ∈ Bk <;> simp [w, hxA, hxB]
    have hwd : ∫ x, f x ∂ν = ∫ x, (w x).toReal * f x ∂μ := by
      simpa [ν, smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable hw_ne_top f
    have hwf_int : Integrable (fun x ↦ (w x).toReal * f x) μ := by
      refine Integrable.of_bound ((ENNReal.measurable_toReal.comp hw_meas).mul
        hf_lip.continuous.measurable).aestronglyMeasurable ((3 / 2) * ((2 : ℝ) ^ k - (R : ℝ)))
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [(hw_bounds x).1])]
      exact mul_le_mul (hw_bounds x).2 (hf_bdd x) (abs_nonneg _) (by norm_num)
    rw [hwd, ← integral_sub hwf_int hf_μ]
    have hfun : (fun x ↦ (w x).toReal * f x - f x) =
        Bk.indicator (fun _ ↦ (δ / q) * ((2 : ℝ) ^ k - (R : ℝ))) := by
      ext x
      by_cases hxA : x ∈ A
      · have hxB : x ∉ Bk := fun hxB ↦ Set.disjoint_left.mp hdisj hxA hxB
        simp [hf_A x hxA, hxB]
      · by_cases hxB : x ∈ Bk
        · have hwB : (w x).toReal = 1 + δ / q := by
            simp [w, hxA, hxB, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + δ / q)]
          rw [Set.indicator_of_mem hxB, hwB, hf_Bk x hxB]
          ring
        · simp [w, hxA, hxB]
    rw [hfun, integral_indicator hBk_meas, setIntegral_const, smul_eq_mul]
    change q * ((δ / q) * ((2 : ℝ) ^ k - (R : ℝ))) = δ * ((2 : ℝ) ^ k - (R : ℝ))
    field_simp
  have hW_lower : δ * ((2 : ℝ) ^ k - (R : ℝ)) ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have hle := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf_lip hf_ν hf_μ
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 ν μ, hdiff,
      ← ENNReal.ofReal_toReal hW_ne_top] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
  have hW_upper := h ν hν_prob hkl_ne_top
  have hsq_le : (δ * ((2 : ℝ) ^ k - (R : ℝ))) ^ 2 ≤ (C : ℝ) * q := by
    have hnonneg : 0 ≤ δ * ((2 : ℝ) ^ k - (R : ℝ)) := mul_nonneg hδ_pos.le (by linarith)
    have hsq1 : (δ * ((2 : ℝ) ^ k - (R : ℝ))) ^ 2 ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2 :=
      pow_le_pow_left₀ hnonneg hW_lower 2
    have hsq2 : (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2 ≤
        2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := by
      have h0 : 0 ≤ 2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := by positivity
      calc (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2
          ≤ (Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal)) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hW_upper 2
        _ = 2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := Real.sq_sqrt h0
    have hsq3 : 2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal ≤ 2 * (C : ℝ) * (q / 2) := by
      gcongr
    linarith
  have hlow2 : (q / 4 * (2 : ℝ) ^ k) ^ 2 ≤ (δ * ((2 : ℝ) ^ k - (R : ℝ))) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hsub : (2 : ℝ) ^ k / 2 ≤ (2 : ℝ) ^ k - (R : ℝ) := by linarith
    calc q / 4 * (2 : ℝ) ^ k = (q / 2) * ((2 : ℝ) ^ k / 2) := by ring
      _ ≤ δ * ((2 : ℝ) ^ k - (R : ℝ)) := mul_le_mul_of_nonneg_left hsub hδ_pos.le
  have hsq_final : q ^ 2 * (4 : ℝ) ^ k / 16 ≤ (C : ℝ) * q := by
    have h4pow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have heq : (q / 4 * (2 : ℝ) ^ k) ^ 2 = q ^ 2 * (4 : ℝ) ^ k / 16 := by
      rw [mul_pow, h4pow]; ring
    linarith [hlow2.trans hsq_le]
  have hq4_le : q * (4 : ℝ) ^ k ≤ 16 * (C : ℝ) := by
    have h1 : q * (q * (4 : ℝ) ^ k) ≤ q * (16 * (C : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h1 hq_pos
  have hk_gt' : 32 * (C : ℝ) + 1 < q * (4 : ℝ) ^ k := hk_gt
  linarith [C.coe_nonneg]

private lemma hasFiniteMoment_one_of_klDiv_ne_top_of_forall_wassersteinDist_le_sqrt
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ≥0}
    (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (h : ∀ ν' : Measure X, IsProbabilityMeasure ν' → InformationTheory.klDiv ν' μ ≠ ∞ →
      (TauCeti.wassersteinEDist 1 μ ν').toReal ≤
        Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv ν' μ).toReal))
    (hkl : InformationTheory.klDiv ν μ ≠ ∞) :
    TauCeti.HasFiniteMoment 1 ν := by
  obtain ⟨hναc, hllr_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  obtain ⟨x₀⟩ := ν.nonempty_of_neZero
  have huniv : (⋃ R : ℕ, Metric.closedBall x₀ (R : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    obtain ⟨R, hR⟩ := exists_nat_ge (dist x₀ x)
    exact ⟨R, by rw [dist_comm]; exact hR⟩
  have hex : ∃ R₀ : ℕ, ν (Metric.closedBall x₀ (R₀ : ℝ)) ≠ 0 := by
    by_contra! hzero
    have hnull : ν Set.univ = 0 := by rw [← huniv, measure_iUnion_null_iff]; exact hzero
    rw [measure_univ] at hnull
    exact one_ne_zero hnull
  obtain ⟨R₀, hR₀⟩ := hex
  have hdist_μ : Integrable (fun x ↦ dist x₀ x) μ :=
    hμ_mom.integrable_of_lipschitzWith (LipschitzWith.dist_right x₀)
  let M_const : ℝ := ∫ x, dist x₀ x ∂μ +
    Real.sqrt (2 * (C : ℝ) * (1 + ∫ x, |llr ν μ x| ∂ν))
  have hbound : ∀ R : ℕ, R₀ ≤ R → ∫ x in Metric.closedBall x₀ (R : ℝ), dist x₀ x ∂ν ≤ M_const := by
    intro R hR
    let BR : Set X := Metric.closedBall x₀ (R : ℝ)
    have hBR_meas : MeasurableSet BR := Metric.isClosed_closedBall.measurableSet
    have hBR_ne0 : ν BR ≠ 0 := fun h0 ↦ hR₀ (measure_mono_null
      (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hR)) h0)
    have hBR_pos : 0 < ν.real BR := ENNReal.toReal_pos hBR_ne0 (measure_ne_top ν BR)
    have hBR_le1 : ν.real BR ≤ 1 := by
      simpa [Measure.real, probReal_univ] using measureReal_mono (subset_univ BR) (μ := ν)
    let νR : Measure X := (ν BR)⁻¹ • ν.restrict BR
    have hνR_prob : IsProbabilityMeasure νR :=
      { measure_univ := by
          rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
          exact ENNReal.inv_mul_cancel hBR_ne0 (measure_ne_top ν BR) }
    have hνR_ae : ∀ᵐ x ∂νR, x ∈ BR := by
      rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' hBR_meas]
      have hempty : {a : X | a ∉ BR} ∩ BR = ∅ := by ext x; simp
      rw [hempty, measure_empty, mul_zero]
    have hνR_mom : TauCeti.HasFiniteMoment 1 νR :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ Metric.isBounded_closedBall hνR_ae
    have hW_ne_top : TauCeti.wassersteinEDist 1 μ νR ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ_mom).mp hνR_mom
    let g : X → ℝ≥0∞ := BR.indicator (fun x ↦ (ν BR)⁻¹ * ν.rnDeriv μ x)
    have hg_meas : Measurable g :=
      ((measurable_const.mul (Measure.measurable_rnDeriv ν μ)).indicator hBR_meas)
    have hνR_eq_wd : νR = μ.withDensity g := by
      ext s hs
      rw [smul_apply, Measure.restrict_apply hs, smul_eq_mul, withDensity_apply _ hs,
        ← lintegral_indicator hs]
      have hind : s.indicator g = (s ∩ BR).indicator (fun x ↦ (ν BR)⁻¹ * ν.rnDeriv μ x) := by
        ext x
        by_cases hxs : x ∈ s <;> by_cases hxB : x ∈ BR <;> simp [g, hxs, hxB]
      rw [hind, lintegral_indicator (hs.inter hBR_meas),
        lintegral_const_mul _ (Measure.measurable_rnDeriv ν μ),
        Measure.setLIntegral_rnDeriv hναc]
    have hνR_ac_ν : νR ≪ ν := fun s hs ↦ by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hBR_meas,
        measure_mono_null inter_subset_left hs, mul_zero]
    have hνR_ac_μ : νR ≪ μ := hνR_ac_ν.trans hναc
    have hrn_ν_ae : ∀ᵐ x ∂ν, ν.rnDeriv μ x ≠ 0 ∧ ν.rnDeriv μ x ≠ ∞ := by
      have h0 : ν {x | ν.rnDeriv μ x = 0} = 0 := by
        have hm : MeasurableSet {x | ν.rnDeriv μ x = 0} :=
          (Measure.measurable_rnDeriv ν μ) (measurableSet_singleton 0)
        rw [← Measure.setLIntegral_rnDeriv hναc]
        refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν μ)).mpr ?_
        filter_upwards [ae_restrict_mem hm] with x hx
        exact hx
      have h0' : ν {x | ¬ ν.rnDeriv μ x ≠ 0} = 0 := by simpa using h0
      have htop : ∀ᵐ x ∂ν, ν.rnDeriv μ x < ∞ :=
        hναc.ae_le (Measure.rnDeriv_lt_top ν μ)
      filter_upwards [ae_iff.mpr h0', htop] with x hx0 hxtop
      exact ⟨hx0, hxtop.ne⟩
    have hllr_ae : llr νR μ =ᵐ[νR] fun x ↦ -Real.log (ν.real BR) + llr ν μ x := by
      have hrn : νR.rnDeriv μ =ᵐ[νR] g :=
        hνR_ac_μ.ae_le (hνR_eq_wd ▸ Measure.rnDeriv_withDensity μ hg_meas)
      filter_upwards [hrn, hνR_ae, hνR_ac_ν.ae_le hrn_ν_ae] with x hx hxB ⟨hx0, hxtop⟩
      have hgx : g x = (ν BR)⁻¹ * ν.rnDeriv μ x := Set.indicator_of_mem hxB _
      simp only [llr, hx, hgx, ENNReal.toReal_mul, ENNReal.toReal_inv]
      change Real.log ((ν.real BR)⁻¹ * (ν.rnDeriv μ x).toReal) =
        -Real.log (ν.real BR) + Real.log (ν.rnDeriv μ x).toReal
      rw [Real.log_mul (inv_ne_zero hBR_pos.ne') (ENNReal.toReal_ne_zero.mpr ⟨hx0, hxtop⟩),
        Real.log_inv]
    have hinv_ne_top : (ν BR)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hBR_ne0
    have hllr_R_int : Integrable (llr νR μ) νR := by
      have h1 : Integrable (fun x ↦ -Real.log (ν.real BR) + llr ν μ x) νR := by
        refine (integrable_const _).add ?_
        have hr : Integrable (llr ν μ) (ν.restrict BR) := hllr_int.restrict
        exact hr.smul_measure hinv_ne_top
      exact h1.congr hllr_ae.symm
    have hkl_R : InformationTheory.klDiv νR μ ≠ ∞ :=
      InformationTheory.klDiv_ne_top hνR_ac_μ hllr_R_int
    have hkl_R_le : ν.real BR * (InformationTheory.klDiv νR μ).toReal ≤
        1 + ∫ x, |llr ν μ x| ∂ν := by
      rw [InformationTheory.toReal_klDiv_of_measure_eq hνR_ac_μ (by simp),
        integral_congr_ae hllr_ae, integral_add (integrable_const _)
          (hllr_int.restrict.smul_measure hinv_ne_top),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsmul_int : ∫ x, llr ν μ x ∂νR =
          (ν.real BR)⁻¹ * ∫ x in BR, llr ν μ x ∂ν := by
        simp only [νR, integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]
      rw [hsmul_int, mul_add, ← mul_assoc, mul_inv_cancel₀ hBR_pos.ne', one_mul]
      have ht1 : ν.real BR * -Real.log (ν.real BR) ≤ 1 := by
        calc ν.real BR * -Real.log (ν.real BR)
            = ν.real BR * Real.log ((ν.real BR)⁻¹) := by rw [Real.log_inv]
          _ ≤ ν.real BR * ((ν.real BR)⁻¹ - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hBR_pos))
                hBR_pos.le
          _ = 1 - ν.real BR := by field_simp [hBR_pos.ne']
          _ ≤ 1 := by linarith [hBR_pos]
      have ht2 : ∫ x in BR, llr ν μ x ∂ν ≤ ∫ x, |llr ν μ x| ∂ν := by
        calc ∫ x in BR, llr ν μ x ∂ν
            ≤ ∫ x in BR, |llr ν μ x| ∂ν :=
              setIntegral_mono_on hllr_int.integrableOn hllr_int.abs.integrableOn hBR_meas
                fun x _ ↦ le_abs_self _
          _ ≤ ∫ x, |llr ν μ x| ∂ν :=
              setIntegral_le_integral hllr_int.abs (.of_forall fun _ ↦ abs_nonneg _)
      exact add_le_add ht1 ht2
    have hW_R := h νR hνR_prob hkl_R
    have hdist_νR : Integrable (fun x ↦ dist x₀ x) νR :=
      hνR_mom.integrable_of_lipschitzWith (LipschitzWith.dist_right x₀)
    have hint_diff : ∫ x, dist x₀ x ∂νR - ∫ x, dist x₀ x ∂μ ≤
        (TauCeti.wassersteinEDist 1 μ νR).toReal := by
      have hle := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (LipschitzWith.dist_right x₀) hdist_νR hdist_μ
      rw [TauCeti.wassersteinEDist_comm measurable_edist 1 νR μ,
        ← ENNReal.ofReal_toReal hW_ne_top] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
    have hint_νR : ∫ x, dist x₀ x ∂νR ≤ ∫ x, dist x₀ x ∂μ +
        Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv νR μ).toReal) := by linarith
    have hint_BR : ∫ x in BR, dist x₀ x ∂ν = ν.real BR * ∫ x, dist x₀ x ∂νR := by
      have h1 : ∫ x, dist x₀ x ∂νR = (ν.real BR)⁻¹ * ∫ x in BR, dist x₀ x ∂ν := by
        simp only [νR, integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hBR_pos.ne', one_mul]
    rw [hint_BR]
    calc ν.real BR * ∫ x, dist x₀ x ∂νR
        ≤ ν.real BR * (∫ x, dist x₀ x ∂μ +
            Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv νR μ).toReal)) :=
          mul_le_mul_of_nonneg_left hint_νR hBR_pos.le
      _ = ν.real BR * ∫ x, dist x₀ x ∂μ +
            ν.real BR * Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv νR μ).toReal) := by ring
      _ ≤ 1 * ∫ x, dist x₀ x ∂μ + Real.sqrt
            ((ν.real BR) ^ 2 * (2 * (C : ℝ) * (InformationTheory.klDiv νR μ).toReal)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hBR_le1
            (integral_nonneg fun _ ↦ dist_nonneg)) ?_
          conv_lhs => rw [← Real.sqrt_sq hBR_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
      _ ≤ ∫ x, dist x₀ x ∂μ +
            Real.sqrt (2 * (C : ℝ) * (1 + ∫ x, |llr ν μ x| ∂ν)) := by
          rw [one_mul]
          refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
          have hsq_le : (ν.real BR) ^ 2 ≤ ν.real BR := by nlinarith [hBR_pos, hBR_le1]
          have hkl_nonneg : 0 ≤ (InformationTheory.klDiv νR μ).toReal := ENNReal.toReal_nonneg
          calc (ν.real BR) ^ 2 * (2 * (C : ℝ) * (InformationTheory.klDiv νR μ).toReal)
              ≤ ν.real BR * (2 * (C : ℝ) * (InformationTheory.klDiv νR μ).toReal) :=
                mul_le_mul_of_nonneg_right hsq_le (by positivity)
            _ = 2 * (C : ℝ) * (ν.real BR * (InformationTheory.klDiv νR μ).toReal) := by ring
            _ ≤ 2 * (C : ℝ) * (1 + ∫ x, |llr ν μ x| ∂ν) :=
                mul_le_mul_of_nonneg_left hkl_R_le (by positivity)
  have hlin_lt : ∫⁻ x, edist x₀ x ^ (1 : ℝ≥0∞).toReal ∂ν < ∞ := by
    let F : ℕ → X → ℝ≥0∞ := fun n x ↦
      (Metric.closedBall x₀ ((n + R₀ : ℕ) : ℝ)).indicator (fun y ↦ edist x₀ y) x
    have hF_meas : ∀ n, Measurable (F n) := fun n ↦
      measurable_edist_right.indicator Metric.isClosed_closedBall.measurableSet
    have hF_mono : Monotone F := fun m n hmn x ↦ by
      by_cases hx : x ∈ Metric.closedBall x₀ ((m + R₀ : ℕ) : ℝ)
      · have hx' : x ∈ Metric.closedBall x₀ ((n + R₀ : ℕ) : ℝ) :=
          Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (Nat.add_le_add_right hmn R₀)) hx
        simp only [F, Set.indicator_of_mem hx, Set.indicator_of_mem hx', le_rfl]
      · simp only [F, Set.indicator_of_notMem hx, zero_le]
    have hF_sup : (fun x ↦ edist x₀ x ^ (1 : ℝ≥0∞).toReal) = fun x ↦ ⨆ n : ℕ, F n x := by
      ext x
      rw [ENNReal.toReal_one, ENNReal.rpow_one]
      refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ x)
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x₀ x)
      refine le_iSup_of_le n ?_
      have hx : x ∈ Metric.closedBall x₀ ((n + R₀ : ℕ) : ℝ) := by
        rw [Metric.mem_closedBall, dist_comm]
        exact hn.trans (Nat.cast_le.mpr (Nat.le_add_right n R₀))
      dsimp only [F]
      rw [Set.indicator_of_mem hx]
    rw [hF_sup, lintegral_iSup hF_meas hF_mono]
    refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M_const))
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    have hint_R : IntegrableOn (fun x ↦ dist x₀ x)
        (Metric.closedBall x₀ ((n + R₀ : ℕ) : ℝ)) ν :=
      IntegrableOn.of_bound (measure_lt_top ν _)
        (LipschitzWith.dist_right x₀).continuous.aestronglyMeasurable.restrict
        ((n + R₀ : ℕ) : ℝ) (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet
          fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
            exact Metric.mem_closedBall.mp hx)
    have hlint_eq : ∫⁻ x in Metric.closedBall x₀ ((n + R₀ : ℕ) : ℝ), edist x₀ x ∂ν =
        ENNReal.ofReal (∫ x in Metric.closedBall x₀ ((n + R₀ : ℕ) : ℝ), dist x₀ x ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_R (.of_forall fun _ ↦ dist_nonneg)]
      refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
        (fun x _ ↦ edist_dist x₀ x)
    rw [hlint_eq]
    exact ENNReal.ofReal_le_ofReal (hbound (n + R₀) (Nat.le_add_left R₀ n))
  exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    one_ne_zero ENNReal.one_ne_top x₀ ν).mpr hlin_lt.ne

/-- **Definition 1 (full equivalence)**: `HasTransportEntropy μ C` holds if and only if for every
probability measure `ν` with `klDiv ν μ ≠ ∞`,
`(W₁(μ, ν)).toReal ≤ Real.sqrt (2 * C * (klDiv ν μ).toReal)`. -/
theorem hasTransportEntropy_iff_forall_wassersteinDist_le_sqrt
    {μ : Measure X} [IsProbabilityMeasure μ] {C : ℝ≥0} :
    InformationTheory.HasTransportEntropy μ C ↔
      ∀ ν : Measure X, IsProbabilityMeasure ν → InformationTheory.klDiv ν μ ≠ ∞ →
        (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
          Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal) := by
  refine ⟨fun hT ν _ hkl ↦ wassersteinDist_le_sqrt_two_mul_toReal_klDiv hT hkl, fun h ↦ ?_⟩
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
    hasFiniteMoment_one_of_forall_wassersteinDist_le_sqrt h
  rw [InformationTheory.hasTransportEntropy_iff]
  intro ν hν_prob hkl
  have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
    hasFiniteMoment_one_of_klDiv_ne_top_of_forall_wassersteinDist_le_sqrt hμ_mom h hkl
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ_mom).mp hν_mom
  have hreal := h ν hν_prob hkl
  have hsq : (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2 ≤
      2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := by
    have h0 : 0 ≤ 2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := by positivity
    calc (TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2
        ≤ (Real.sqrt (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal)) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
      _ = 2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := Real.sq_sqrt h0
  rw [TauCeti.wassersteinEDist_comm measurable_edist 1 ν μ, ← ENNReal.ofReal_toReal hW_ne_top,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  calc ENNReal.ofReal ((TauCeti.wassersteinEDist 1 μ ν).toReal ^ 2)
      ≤ ENNReal.ofReal (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal) :=
        ENNReal.ofReal_le_ofReal hsq
    _ = 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hkl]

end DefinitionOne

section BobkovGotzeAndSingleSample

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Lemma 1 (Bobkov–Götze equivalence)**: on a second-countable standard Borel pseudometric
space, `HasTransportEntropy μ C` holds if and only if every `K`-Lipschitz function `f : X → ℝ` has
`(K ^ 2 * C)`-sub-Gaussian centered moment-generating function under `μ`. -/
theorem bobkovGotze_iff [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {C : ℝ≥0} :
    InformationTheory.HasTransportEntropy μ C ↔
      ∀ {K : ℝ≥0} {f : X → ℝ}, LipschitzWith K f →
        ProbabilityTheory.HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (K ^ 2 * C) μ := by
  rw [InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF']
  refine ⟨fun h {K f} hf ↦ ?_, fun h f hf ↦ ?_⟩
  · have hT := InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'.mpr
      h
    exact hT.hasSubgaussianMGF_of_lipschitzWith' hf
  · simpa using h (K := 1) hf

/-- **Lemma 1 (explicit Laplace-transform bound)**: if `μ` satisfies `HasTransportEntropy μ C`
and `f : X → ℝ` is `K`-Lipschitz, then for all `lam : ℝ`, `exp (lam * (f - ∫ f dμ))` is
`μ`-integrable with integral at most `exp (lam ^ 2 / 2 * C * K ^ 2)`. -/
theorem bobkovGotze_integral_exp_le {μ : Measure X} [IsProbabilityMeasure μ] {C K : ℝ≥0}
    (hT : InformationTheory.HasTransportEntropy μ C)
    {f : X → ℝ} (hf : LipschitzWith K f) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * (f x - ∫ y, f y ∂μ))) μ ∧
      ∫ x, Real.exp (lam * (f x - ∫ y, f y ∂μ)) ∂μ ≤
        Real.exp (lam ^ 2 / 2 * (C : ℝ) * (K : ℝ) ^ 2) := by
  have hsub := hT.hasSubgaussianMGF_of_lipschitzWith' hf
  refine ⟨hsub.integrable_exp_mul lam, ?_⟩
  have hmgf := hsub.mgf_le lam
  rw [ProbabilityTheory.mgf] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_pow]
  ring

/-- **Remark 1 (single-sample Lipschitz deviation bound)**: if `μ` satisfies
`HasTransportEntropy μ C`, `r : X → ℝ` is `K`-Lipschitz, and `0 ≤ ε`, then
`μ.real {x | ε < |r x - ∫ y, r y ∂μ|} ≤ 2 * exp (-ε ^ 2 / (2 * C * K ^ 2))`. -/
theorem lipschitz_deviation_le {μ : Measure X} [IsProbabilityMeasure μ] {C K : ℝ≥0}
    (hT : InformationTheory.HasTransportEntropy μ C)
    {r : X → ℝ} (hr : LipschitzWith K r) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε < |r x - ∫ y, r y ∂μ|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) := by
  let g : X → ℝ := fun x ↦ r x - ∫ y, r y ∂μ
  have hsub : ProbabilityTheory.HasSubgaussianMGF g (K ^ 2 * C) μ :=
    hT.hasSubgaussianMGF_of_lipschitzWith' hr
  have hsub_neg : ProbabilityTheory.HasSubgaussianMGF (-g) (K ^ 2 * C) μ := hsub.neg
  have hsub_set : {x | ε < |g x|} ⊆ {x | ε ≤ g x} ∪ {x | ε ≤ -g x} := fun x hx ↦ by
    change ε < |g x| at hx
    rcases lt_abs.mp hx with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hpos := hsub.measure_ge_le hε
  have hneg := hsub_neg.measure_ge_le hε
  have hcoef : ((K ^ 2 * C : ℝ≥0) : ℝ) = (K : ℝ) ^ 2 * (C : ℝ) := by push_cast; ring
  calc μ.real {x | ε < |g x|}
      ≤ μ.real ({x | ε ≤ g x} ∪ {x | ε ≤ -g x}) := measureReal_mono hsub_set
    _ ≤ μ.real {x | ε ≤ g x} + μ.real {x | ε ≤ -g x} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * ((K ^ 2 * C : ℝ≥0) : ℝ))) +
          Real.exp (-ε ^ 2 / (2 * ((K ^ 2 * C : ℝ≥0) : ℝ))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) := by
        rw [hcoef]; ring_nf

end BobkovGotzeAndSingleSample

section EmpiricalAverage

private lemma opensMeasurableSpace_piLp (p : ℝ≥0∞) (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (N : ℕ) :
    OpensMeasurableSpace (PiLp p (fun _ : Fin N ↦ X)) where
  borel_le := by
    change @borel (WithLp p (Fin N → X)) (Pi.topologicalSpace.induced WithLp.ofLp) ≤
      (MeasurableSpace.pi).comap WithLp.ofLp
    rw [borel_comap]
    exact MeasurableSpace.comap_mono Pi.opensMeasurableSpace.borel_le

/-- The empirical average `(x₁, …, xₙ) ↦ (1 / N) ∑ i, r (xᵢ)` on `PiLp 1 (fun _ : Fin N ↦ X)` is
`(1 / N)`-Lipschitz whenever `r : X → ℝ` is `1`-Lipschitz and `0 < N`. -/
theorem lipschitzWith_empiricalAverage {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} (_hN : 0 < N) {r : X → ℝ} (hr : LipschitzWith 1 r) :
    LipschitzWith ⟨1 / (N : ℝ), by positivity⟩
      (fun x : PiLp 1 (fun _ : Fin N ↦ X) ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (x i)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  have hsum : |∑ i : Fin N, (r (x i) - r (y i))| ≤ ∑ i : Fin N, dist (x i) (y i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.dist_eq] using hr.dist_le_mul (x i) (y i))
  have hdist : dist x y = ∑ i : Fin N, dist (x i) (y i) := by
    rw [PiLp.dist_eq_sum (by norm_num)]
    simp
  rw [hdist]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Equation (6) (trajectory empirical-average concentration)**: if `μN` on
`PiLp 1 (fun _ : Fin N ↦ X)` satisfies `HasTransportEntropy μN (N * C)` and `r : X → ℝ` is
`1`-Lipschitz, then for `0 < N` and `0 ≤ ε`,
`μN.real {x | ε < |(1 / N) ∑ i, r (xᵢ) - ∫ y, (1 / N) ∑ i, r (yᵢ) ∂μN|} ≤ 2 exp(-N ε² / (2C))`.
-/
theorem empirical_average_deviation_of_piLp_transportEntropy
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {N : ℕ} (hN : 0 < N)
    {μN : Measure (PiLp 1 (fun _ : Fin N ↦ X))} [IsProbabilityMeasure μN]
    {C : ℝ≥0} (hT : InformationTheory.HasTransportEntropy μN (N * C))
    {r : X → ℝ} (hr : LipschitzWith 1 r) {ε : ℝ} (hε : 0 ≤ ε) :
    μN.real {x | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (x i) -
      ∫ y, ((1 / (N : ℝ)) * ∑ i : Fin N, r (y i)) ∂μN|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (C : ℝ))) := by
  have _ : OpensMeasurableSpace (PiLp 1 (fun _ : Fin N ↦ X)) := opensMeasurableSpace_piLp 1 X N
  have hbound := lipschitz_deviation_le hT (lipschitzWith_empiricalAverage hN hr) hε
  refine hbound.trans_eq ?_
  congr 2
  change -ε ^ 2 / (2 * ((N : ℝ) * (C : ℝ)) * (1 / (N : ℝ)) ^ 2) =
    -(N : ℝ) * ε ^ 2 / (2 * (C : ℝ))
  by_cases hC : (C : ℝ) = 0
  · simp [hC]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp

/-- **Equation**: distance on `PiLp 2 (fun _ : Fin N ↦ X)` is
`d_{(N)}^2(x, y) = √(∑ i : Fin N, dist (x i) (y i) ^ 2)`. -/
theorem piLp_two_dist_eq {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (x y : PiLp 2 (fun _ : Fin N ↦ X)) :
    dist x y = Real.sqrt (∑ i : Fin N, dist (x i) (y i) ^ 2) := by
  rw [PiLp.dist_eq_sum (by norm_num), Real.sqrt_eq_rpow]
  simp

/-- **Section 2.3 Remark 2**: the empirical average `(1 / N) ∑ i, r (xᵢ)` on
`PiLp 2 (fun _ : Fin N ↦ X)` is `(1 / √N)`-Lipschitz whenever `r : X → ℝ` is `1`-Lipschitz and
`0 < N`. -/
theorem lipschitzWith_empiricalAverage_l2 {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} (_hN : 0 < N) {r : X → ℝ} (hr : LipschitzWith 1 r) :
    LipschitzWith ⟨1 / Real.sqrt (N : ℝ), by positivity⟩
      (fun x : PiLp 2 (fun _ : Fin N ↦ X) ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (x i)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  have hsum : |∑ i : Fin N, (r (x i) - r (y i))| ≤ ∑ i : Fin N, dist (x i) (y i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.dist_eq] using hr.dist_le_mul (x i) (y i))
  have hcs : (∑ i : Fin N, dist (x i) (y i)) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, dist (x i) (y i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ dist (x i) (y i))
  have hcs_sqrt : ∑ i : Fin N, dist (x i) (y i) ≤ Real.sqrt (N : ℝ) * dist x y := by
    have hrhs := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ dist_nonneg),
      Real.sqrt_mul (Nat.cast_nonneg N), ← piLp_two_dist_eq x y] at hrhs
    exact hrhs
  have hmul : (1 / (N : ℝ)) * (Real.sqrt (N : ℝ) * dist x y) =
      (1 / Real.sqrt (N : ℝ)) * dist x y := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr _hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    calc (1 / (N : ℝ)) * (Real.sqrt (N : ℝ) * dist x y)
        = (Real.sqrt (N : ℝ) / (N : ℝ)) * dist x y := by ring
      _ = (Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) ^ 2)) * dist x y := by rw [hsq]
      _ = (1 / Real.sqrt (N : ℝ)) * dist x y := by
          field_simp [hsqrt_pos.ne']
  calc (1 / (N : ℝ)) * |∑ i : Fin N, (r (x i) - r (y i))|
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, dist (x i) (y i) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1 / (N : ℝ)) * (Real.sqrt (N : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
    _ = (1 / Real.sqrt (N : ℝ)) * dist x y := hmul

/-- **Section 2.3 Remark 2 (`ℓ²`-trajectory empirical-average concentration)**: if `μN` on
`PiLp 2 (fun _ : Fin N ↦ X)` satisfies dimension-free `HasTransportEntropy μN C` (`𝒪(1)`), and
`r : X → ℝ` is `1`-Lipschitz, then for `0 < N` and `0 ≤ ε`,
`μN.real {x | ε < |(1 / N) ∑ i, r (xᵢ) - ∫ y, (1 / N) ∑ i, r (yᵢ) ∂μN|} ≤ 2 exp(-N ε² / (2C))`.
-/
theorem empirical_average_deviation_of_piLp_two_transportEntropy
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {N : ℕ} (hN : 0 < N)
    {μN : Measure (PiLp 2 (fun _ : Fin N ↦ X))} [IsProbabilityMeasure μN]
    {C : ℝ≥0} (hT : InformationTheory.HasTransportEntropy μN C)
    {r : X → ℝ} (hr : LipschitzWith 1 r) {ε : ℝ} (hε : 0 ≤ ε) :
    μN.real {x | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (x i) -
      ∫ y, ((1 / (N : ℝ)) * ∑ i : Fin N, r (y i)) ∂μN|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (C : ℝ))) := by
  have _ : OpensMeasurableSpace (PiLp 2 (fun _ : Fin N ↦ X)) := opensMeasurableSpace_piLp 2 X N
  have hbound := lipschitz_deviation_le hT (lipschitzWith_empiricalAverage_l2 hN hr) hε
  refine hbound.trans_eq ?_
  congr 2
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
  change -ε ^ 2 / (2 * (C : ℝ) * (1 / Real.sqrt (N : ℝ)) ^ 2) =
    -(N : ℝ) * ε ^ 2 / (2 * (C : ℝ))
  rw [div_pow, one_pow, hsq]
  by_cases hC : (C : ℝ) = 0
  · simp [hC]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp

end EmpiricalAverage

/-! ### Section 2.2–2.3: Trajectory Tensorization, Stationary Concentration, and Correlation Decay
-/

section MarkovChainResults

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]

/-- **Lemma 2 (Djellout–Guillin–Wu trajectory tensorization)**: under uniform one-step `T₁(c)` and
`1`-Wasserstein contractivity `γ < 1`, the `N`-step law of `(X₁, …, Xₙ)` started at `x` in
`PiLp 1 (fun _ : Fin N ↦ X)` satisfies `HasTransportEntropy` with constant
`c * N / (1 - γ) ^ 2`. -/
theorem markovChainLaw_prefix_hasTransportEntropy
    (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) (x : X) (N : ℕ) :
    InformationTheory.HasTransportEntropy
      ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
        (fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.1 + 1))))
      ⟨(c : ℝ) * (N : ℝ) / (1 - (γ : ℝ)) ^ 2, by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ
        positivity⟩ := by
  refine (ProbabilityTheory.Kernel.hasTransportEntropy_markovChainLaw_prefix_succ κ hT hW x N).mono
    (NNReal.coe_le_coe.mp ?_)
  change (ProbabilityTheory.Kernel.dgwSubgaussianConst c γ N : ℝ) ≤
    (c : ℝ) * (N : ℝ) / (1 - (γ : ℝ)) ^ 2
  exact (ProbabilityTheory.Kernel.coe_dgwSubgaussianConst_le c hγ N).trans_eq (by ring)

/-- Geometric `1`-Wasserstein contraction toward an invariant probability measure `μ_π`:
`W₁((κ ^ (i + 1)) x, μ_π) ≤ γ ^ i * W₁(κ x, μ_π)`. -/
theorem wassersteinEDist_pow_invariant_le
    (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {μ_π : Measure X} [IsProbabilityMeasure μ_π] (hinv : κ.Invariant μ_π)
    (x : X) (i : ℕ) :
    TauCeti.wassersteinEDist 1 ((κ ^ (i + 1)) x) μ_π ≤
      (γ : ℝ≥0∞) ^ i * TauCeti.wassersteinEDist 1 (κ x) μ_π := by
  have hmom_π : TauCeti.HasFiniteMoment 1 μ_π :=
    (ProbabilityTheory.Kernel.hasTransportEntropy_of_invariant κ hT hW hγ hinv).hasFiniteMoment_one
  induction i with
  | zero => simp
  | succ i ih =>
    have hpow_comp : (κ ^ (i + 2)) x = κ ∘ₘ ((κ ^ (i + 1)) x) := by
      rw [pow_succ']
      exact Kernel.comp_apply κ (κ ^ (i + 1)) x
    have hmom_step : TauCeti.HasFiniteMoment 1 (κ ∘ₘ ((κ ^ (i + 1)) x)) := by
      rw [← hpow_comp]
      exact (ProbabilityTheory.Kernel.hasTransportEntropy_pow κ hT hW x (i + 2)).hasFiniteMoment_one
    have hinv_eq : κ ∘ₘ μ_π = μ_π := hinv
    have hmom_inv : TauCeti.HasFiniteMoment 1 (κ ∘ₘ μ_π) := by
      rw [hinv_eq]
      exact hmom_π
    calc TauCeti.wassersteinEDist 1 ((κ ^ (i + 2)) x) μ_π
        = TauCeti.wassersteinEDist 1 (κ ∘ₘ ((κ ^ (i + 1)) x)) (κ ∘ₘ μ_π) := by
          rw [hpow_comp, hinv_eq]
      _ ≤ (γ : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ((κ ^ (i + 1)) x) μ_π :=
          TauCeti.wassersteinEDist_comp_le_mul le_rfl ENNReal.one_ne_top hmom_step hmom_inv hW
      _ ≤ (γ : ℝ≥0∞) * ((γ : ℝ≥0∞) ^ i * TauCeti.wassersteinEDist 1 (κ x) μ_π) :=
          mul_le_mul_right ih _
      _ = (γ : ℝ≥0∞) ^ (i + 1) * TauCeti.wassersteinEDist 1 (κ x) μ_π := by
          rw [← mul_assoc, pow_succ']

private lemma geom_sum_le_one_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
  have hmul : (∑ i ∈ Finset.range N, r ^ i) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (sub_pos.mpr hr1), hmul]
  linarith [pow_nonneg hr0 N]

/-- **Theorem 1 (empirical-average concentration around stationary mean)**: under uniform one-step
`T₁(c)`, `1`-Wasserstein contraction `γ < 1`, and an invariant probability measure `μ_π`, for any
`1`-Lipschitz observable `r`, `0 < N`, and `0 ≤ ε`,
`ℙ_x(|(1/N) ∑_{i=1}^N r(Xᵢ) - ∫ r dμ_π| > W₁(κ x, μ_π) / (N (1 - γ)) + ε) ≤
2 exp(-N ε² (1 - γ)² / (2 c))`. -/
theorem markovChainLaw_empirical_average_deviation_stationary
    (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {μ_π : Measure X} [IsProbabilityMeasure μ_π] (hinv : κ.Invariant μ_π)
    (x : X) {r : X → ℝ} (hr : LipschitzWith 1 r)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real
      {ω | (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal / ((N : ℝ) * (1 - (γ : ℝ))) + ε <
        |(1 / (N : ℝ)) * ∑ i : Fin N, r (ω (i.1 + 1)) - ∫ y, r y ∂μ_π|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * (1 - (γ : ℝ)) ^ 2 / (2 * (c : ℝ))) := by
  have _ : OpensMeasurableSpace (PiLp 1 (fun _ : Fin N ↦ X)) := opensMeasurableSpace_piLp 1 X N
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
  let proj : (ℕ → X) → PiLp 1 (fun _ : Fin N ↦ X) :=
    fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.1 + 1))
  have hproj_meas : Measurable proj := (WithLp.measurable_toLp 1 _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1))
  let μN : Measure (PiLp 1 (fun _ : Fin N ↦ X)) := P.map proj
  have hμN_prob : IsProbabilityMeasure μN :=
    { measure_univ := by rw [Measure.map_apply hproj_meas MeasurableSet.univ, preimage_univ,
        measure_univ] }
  have hpos_1γ : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ
  let Cst : ℝ≥0 := ⟨(c : ℝ) / (1 - (γ : ℝ)) ^ 2, by positivity⟩
  have hT_μN : InformationTheory.HasTransportEntropy μN (N * Cst) := by
    have hT0 := markovChainLaw_prefix_hasTransportEntropy κ hT hW hγ x N
    refine hT0.mono (NNReal.coe_le_coe.mp ?_)
    change (c : ℝ) * (N : ℝ) / (1 - (γ : ℝ)) ^ 2 ≤ (N : ℝ) * ((c : ℝ) / (1 - (γ : ℝ)) ^ 2)
    rw [mul_comm (c : ℝ) (N : ℝ), mul_div_assoc']
  have hconc := empirical_average_deviation_of_piLp_transportEntropy hN hT_μN hr hε
  let Φ : PiLp 1 (fun _ : Fin N ↦ X) → ℝ := fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (w i)
  have hΦ_lip := lipschitzWith_empiricalAverage hN hr
  have hΦ_meas : Measurable Φ := hΦ_lip.continuous.measurable
  have hT_π := ProbabilityTheory.Kernel.hasTransportEntropy_of_invariant κ hT hW hγ hinv
  have hmom_π : TauCeti.HasFiniteMoment 1 μ_π := hT_π.hasFiniteMoment_one
  have hr_π : Integrable r μ_π := hmom_π.integrable_of_lipschitzWith hr
  have hmom_κx : TauCeti.HasFiniteMoment 1 (κ x) := (hT x).hasFiniteMoment_one
  have hW_κx_ne_top : TauCeti.wassersteinEDist 1 (κ x) μ_π ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hmom_κx).mp hmom_π
  have hcoord_int : ∀ i : Fin N, Integrable (fun w : PiLp 1 (fun _ : Fin N ↦ X) ↦ r (w i)) μN := by
    intro i
    have hli : LipschitzWith 1 (fun w : PiLp 1 (fun _ : Fin N ↦ X) ↦ r (w i)) :=
      LipschitzWith.of_edist_le fun w w' ↦ by
        have h1 : edist (r (w i)) (r (w' i)) ≤ edist (w i) (w' i) := by
          simpa using hr (w i) (w' i)
        exact h1.trans (PiLp.edist_apply_le w w' i)
    exact hT_μN.integrable_of_lipschitzWith hli
  have hcoord_mean : ∀ i : Fin N,
      ∫ w, r (w i) ∂μN = ∫ y, r y ∂((κ ^ (i.1 + 1)) x) := by
    intro i
    have heval_meas : Measurable (fun w : PiLp 1 (fun _ : Fin N ↦ X) ↦ w i) :=
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 1 _)
    have hmap_eq : μN.map (fun w ↦ w i) = (κ ^ (i.1 + 1)) x := by
      rw [Measure.map_map heval_meas hproj_meas]
      have hcomp : (fun w : PiLp 1 (fun _ : Fin N ↦ X) ↦ w i) ∘ proj = fun ω ↦ ω (i.1 + 1) := by
        ext ω; rfl
      rw [hcomp, Measure.markovChainLaw_map_eval]
      ext s hs
      rw [Measure.bind_apply hs (κ ^ (i.1 + 1)).aemeasurable,
        lintegral_dirac' x ((κ ^ (i.1 + 1)).measurable_coe hs)]
    rw [← hmap_eq, integral_map heval_meas.aemeasurable hr.continuous.aestronglyMeasurable]
  have hΦ_mean : ∫ w, Φ w ∂μN =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∫ y, r y ∂((κ ^ (i.1 + 1)) x) := by
    simp only [Φ, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hcoord_mean i
  have hmean_π : ∫ y, r y ∂μ_π = (1 / (N : ℝ)) * ∑ _i : Fin N, ∫ y, r y ∂μ_π := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hbias : |∫ w, Φ w ∂μN - ∫ y, r y ∂μ_π| ≤
      (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal / ((N : ℝ) * (1 - (γ : ℝ))) := by
    rw [hΦ_mean, hmean_π, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
      ← Finset.sum_sub_distrib]
    have hstep_le : ∀ i : Fin N,
        |∫ y, r y ∂((κ ^ (i.1 + 1)) x) - ∫ y, r y ∂μ_π| ≤
          (γ : ℝ) ^ i.1 * (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal := fun i ↦ by
      have hr_pow : Integrable r ((κ ^ (i.1 + 1)) x) :=
        (ProbabilityTheory.Kernel.hasTransportEntropy_pow κ hT hW x (i.1 + 1))
          |>.integrable_of_lipschitzWith hr
      have hWi := wassersteinEDist_pow_invariant_le κ hT hW hγ hinv x i.1
      have hWi_fin : TauCeti.wassersteinEDist 1 ((κ ^ (i.1 + 1)) x) μ_π ≠ ∞ := by
        refine ne_top_of_le_ne_top ?_ hWi
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hW_κx_ne_top
      have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hr hr_pow hr_π
      have h2 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        hr.neg hr_pow.neg hr_π.neg
      simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at h2
      rw [← ENNReal.ofReal_toReal hWi_fin] at h1 h2
      have h1r := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1
      have h2r := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h2
      have habs : |∫ y, r y ∂((κ ^ (i.1 + 1)) x) - ∫ y, r y ∂μ_π| ≤
          (TauCeti.wassersteinEDist 1 ((κ ^ (i.1 + 1)) x) μ_π).toReal :=
        abs_le.mpr ⟨by linarith, h1r⟩
      refine habs.trans ?_
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hW_κx_ne_top) hWi
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using htoReal
    calc (1 / (N : ℝ)) * |∑ i : Fin N, (∫ y, r y ∂((κ ^ (i.1 + 1)) x) - ∫ y, r y ∂μ_π)|
        ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |∫ y, r y ∂((κ ^ (i.1 + 1)) x) - ∫ y, r y ∂μ_π| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N,
            (γ : ℝ) ^ i.1 * (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hstep_le i) (by positivity)
      _ = (1 / (N : ℝ)) * (∑ i ∈ Finset.range N, (γ : ℝ) ^ i) *
            (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]; ring
      _ ≤ (1 / (N : ℝ)) * (1 / (1 - (γ : ℝ))) *
            (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal := by
          gcongr
          exact geom_sum_le_one_div_one_sub γ.coe_nonneg hγ N
      _ = (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal / ((N : ℝ) * (1 - (γ : ℝ))) := by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp
  have hset_meas :
      MeasurableSet {w : PiLp 1 (fun _ : Fin N ↦ X) | ε < |Φ w - ∫ z, Φ z ∂μN|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hΦ_meas.sub measurable_const))
  have hmap_real : μN.real {w | ε < |Φ w - ∫ z, Φ z ∂μN|} =
      P.real {ω | ε < |Φ (proj ω) - ∫ z, Φ z ∂μN|} := by
    simp only [Measure.real, μN, Measure.map_apply hproj_meas hset_meas]
    rfl
  have hsub_ev : {ω | (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal / ((N : ℝ) * (1 - (γ : ℝ))) +
      ε < |Φ (proj ω) - ∫ y, r y ∂μ_π|} ⊆ {ω | ε < |Φ (proj ω) - ∫ z, Φ z ∂μN|} := by
    intro ω hω
    change (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal / ((N : ℝ) * (1 - (γ : ℝ))) + ε <
      |Φ (proj ω) - ∫ y, r y ∂μ_π| at hω
    have htri : |Φ (proj ω) - ∫ y, r y ∂μ_π| ≤
        |Φ (proj ω) - ∫ z, Φ z ∂μN| + |∫ z, Φ z ∂μN - ∫ y, r y ∂μ_π| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (Φ (proj ω) - ∫ z, Φ z ∂μN)
        (∫ z, Φ z ∂μN - ∫ y, r y ∂μ_π)
    change ε < |Φ (proj ω) - ∫ z, Φ z ∂μN|
    linarith
  have hreal_mono : P.real {ω | (TauCeti.wassersteinEDist 1 (κ x) μ_π).toReal /
      ((N : ℝ) * (1 - (γ : ℝ))) + ε < |Φ (proj ω) - ∫ y, r y ∂μ_π|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (Cst : ℝ))) :=
    (measureReal_mono hsub_ev).trans (hmap_real ▸ hconc)
  refine hreal_mono.trans_eq ?_
  congr 2
  change -(N : ℝ) * ε ^ 2 / (2 * ((c : ℝ) / (1 - (γ : ℝ)) ^ 2)) =
    -(N : ℝ) * ε ^ 2 * (1 - (γ : ℝ)) ^ 2 / (2 * (c : ℝ))
  by_cases hc : (c : ℝ) = 0
  · simp [hc]
  · field_simp

/-- **Decay of correlation**: under uniform one-step `T₁(c)` and `1`-Wasserstein contractivity
`γ < 1`, for any `K`-Lipschitz observable `f : X → ℝ` and times `n, k : ℕ`,
`|Cov_{P_x}(f(Xₙ), f(X_{n+k}))| ≤ (γ ^ k / (1 - γ ^ 2)) * c * K ^ 2`. -/
theorem markovChainLaw_covariance_decay
    (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) (x : X) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ f (ω (n + k)))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)| ≤
      ((γ : ℝ) ^ k / (1 - (γ : ℝ) ^ 2)) * (c : ℝ) * (K : ℝ) ^ 2 := by
  refine (ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_dirac_le_geom
    κ hT hW hγ x hf hf n k).trans_eq ?_
  ring

end MarkovChainResults

end Papers.arxiv_2205_12448
