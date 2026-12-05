module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v1), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2208_11542.CoveringAndGRS
public import Papers.arxiv_2208_11542.Defs
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.Weibull.Quantile
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convergence Rates of PRS/GRS and Zador's Weibull Coverage Limit

This module formalizes Section 2.3 and Section 3.1 of Noonan and Zhigljavsky, *Improving
exploration strategies in large dimensions and rate of convergence of global random search
algorithms*, `arXiv:2208.11542v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.11542».prsSampleThreshold`, `Papers.«arxiv-2208.11542».prs_miss_prob_eq`,
  `Papers.«arxiv-2208.11542».prs_hit_prob_eq`,
  `Papers.«arxiv-2208.11542».prsSampleThreshold_eq_ceil`:
  exact Bernoulli miss/hit probabilities for pure random search (PRS) and the closed-form sample
  threshold `n_γ = ⌈ln γ / ln (1 - P(B))⌉`, together with small-probability asymptotics.
* `Papers.«arxiv-2208.11542».asymptoticPrsThreshold`,
  `Papers.«arxiv-2208.11542».volumeReal_restrictedBall_eq_of_subset`,
  `Papers.«arxiv-2208.11542».volumeReal_restrictedBall_lt_of_not_subset`,
  `Papers.«arxiv-2208.11542».asymptoticPrsThreshold_le_prsSampleThreshold`,
  `Papers.«arxiv-2208.11542».asymptoticPrsThreshold_lt_prsSampleThreshold`,
  `Papers.«arxiv-2208.11542».exactInteriorPrsThreshold_le_prsSampleThreshold`,
  `Papers.«arxiv-2208.11542».counterexample_prsSampleThreshold_lt_asymptoticPrsThreshold`:
  interior ball volume `V_d * ε ^ d`, strict boundary volume loss when a closed ball protrudes
  outside `X`, exact non-asymptotic interior comparison, sharp lower bounds comparing `n_γ^{as}`
  against `n_γ`, and a genuine unit-cube boundary counterexample where `n_γ < n_γ^{as}`.
* `Papers.«arxiv-2208.11542».grsAdaptiveThreshold`,
  `Papers.«arxiv-2208.11542».grs_hit_prob_ge_of_grsAdaptiveThreshold`,
  `Papers.«arxiv-2208.11542».grsAdaptiveThreshold_harmonic_bounds`: worst-case sample complexity
  `n(γ)` for adaptive global random search (GRS) with exploration weights `α_j` and two-sided
  exponential scaling under the harmonic schedule `α_j = 1 / (j + 1)`.
* `Papers.«arxiv-2208.11542».expectedCoverage_lebesgueUniformOn_eq_integral_div`,
  `Papers.«arxiv-2208.11542».expectedCoverage_lebesgueUniformOn_eq_integral_of_volume_one`,
  `Papers.«arxiv-2208.11542».expectedCoverage_eq_integral_closedBall`,
  `Papers.«arxiv-2208.11542».normalizedCoverageCdf`,
  `Papers.«arxiv-2208.11542».tendstoUniformly_normalizedCoverageCdf`: Tonelli/Fubini
  representations of the expected covered proportion `F_d(r, X_n)`, Lebesgue-null boundary of
  compact convex domains of positive volume, and Lemma 1 proving uniform convergence of the
  normalized coverage CDF `F_n(t)` to the Weibull law `TauCeti.Probability.weibullMeasure d 1`.
* `Papers.«arxiv-2208.11542».cdf_weibullMeasure_quantile`,
  `Papers.«arxiv-2208.11542».quantile_weibullMeasure_pow_div_eq_asymptoticPrsThreshold`,
  `Papers.«arxiv-2208.11542».asymptoticRadius`,
  `Papers.«arxiv-2208.11542».asymptoticRadius_eq`,
  `Papers.«arxiv-2208.11542».tendsto_expectedCoverage_asymptoticRadius`: the Weibull
  `(1 - γ)`-quantile `(-ln γ)^{1 / d}`, asymptotic weak-covering radius `r_{n, 1 - γ}`, and
  convergence of expected covered volume at radius `r_{n, 1 - γ}` to `1 - γ`.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`):
* Section 2.3 (`\label{eq:tends_to_zero}`, `\label{eq:n_g}`, `\label{eq:ball}`,
  `\label{eq:n_gAS}`, lines 470–598): PRS Bernoulli hit complexity, boundary volume loss, and
  adaptive GRS worst-case sample complexity.
* Section 3.1 (`\label{eq:cdf_1}`, `\label{eq:cdf_2}`, Lemma 1 / `\label{lem:1}` /
  `\label{eq:Zador1}`, `\label{n_gamma}`, `\label{normalised_radius}`, `\label{eq:prod}`,
  `\label{eq:prod5}`, lines 621–687): expected covered volume, Zador's Weibull limit, and
  asymptotic quantile radii.

## Formalization notes

* Note #6 (`global_random_search.tex:552`): Section 2.3 states that whenever boundary
  truncation reduces `vol(B(x_*, ε))` strictly below `ε ^ d * V_d`, the true PRS sample
  threshold `n_γ = ⌈ln γ / ln (1 - vol(B(x_*, ε)))⌉` exceeds the asymptotic threshold
  `n_γ^{as} = -ln γ / (ε ^ d * V_d)`. While this holds against the exact non-asymptotic interior
  threshold `⌈ln γ / ln (1 - ε ^ d * V_d)⌉` when `ε ^ d * V_d < 1`
  (`exactInteriorPrsThreshold_le_prsSampleThreshold`), it can fail against `n_γ^{as}` when
  `1 - exp(-(ε ^ d * V_d)) < vol(B(x_*, ε))`
  (`counterexample_prsSampleThreshold_lt_asymptoticPrsThreshold` on `EuclideanSpace.unitCube 1`
  with `x_star = constVec 1 (7 / 10)`, `ε = 2 / 5`, `γ = 1 / 100`). Requiring
  `vol(B(x_*, ε)) ≤ 1 - exp(-(ε ^ d * V_d))` (resp. `<`) repairs the comparison
  (`asymptoticPrsThreshold_le_prsSampleThreshold`, `asymptoticPrsThreshold_lt_prsSampleThreshold`);
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal

/-! ### Section 2.3: Pure random search (PRS) Bernoulli trials and exact sample threshold -/

/-- Exact miss probability for `n` independent samples from `P` avoiding a measurable target `B`:
`Pr(x_1 ∉ B, ..., x_n ∉ B) = (1 - P(B)) ^ n`. -/
theorem prs_miss_prob_eq {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ P).real {pts | ∀ j : Fin n, pts j ∉ B} =
      (1 - P.real B) ^ n := by
  have hset : {pts : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j : Fin n, pts j ∉ B} =
      Set.pi univ (fun _ : Fin n ↦ Bᶜ) := by
    ext pts
    simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_compl_iff]
  rw [hset, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, ← Measure.real, probReal_compl_eq_one_sub hB]

/-- Exact hit probability (`\label{eq:tends_to_zero}`) for `n` independent samples from `P`
reaching a measurable target `B` at least once:
`Pr(∃ j, x_j ∈ B) = 1 - (1 - P(B)) ^ n`. -/
theorem prs_hit_prob_eq {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B} =
      1 - (1 - P.real B) ^ n := by
  have hset : {pts : Fin n → EuclideanSpace ℝ (Fin d) | ∃ j : Fin n, pts j ∈ B} =
      {pts : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j : Fin n, pts j ∉ B}ᶜ := by
    ext pts
    simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_not]
  have hms : MeasurableSet {pts : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j : Fin n, pts j ∉ B} := by
    have hpi : {pts : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j : Fin n, pts j ∉ B} =
        Set.pi univ (fun _ : Fin n ↦ Bᶜ) := by
      ext pts
      simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_compl_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ hB.compl
  rw [hset, probReal_compl_eq_one_sub hms, prs_miss_prob_eq P hB n]

/-- When `P(B) > 0`, the PRS hit probability `Pr(∃ j < n, x_j ∈ B)` converges to `1` as
`n → ∞`. -/
theorem tendsto_prs_hit_prob_one {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hpos : 0 < P.real B) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B})
      atTop (nhds 1) := by
  simp_rw [prs_hit_prob_eq P hB]
  have h0 : 0 ≤ 1 - P.real B := sub_nonneg.mpr measureReal_le_one
  have h1 : 1 - P.real B < 1 := sub_lt_self 1 hpos
  simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

/-- Exact PRS sample size threshold `n_γ = min {n : Pr(∃ j, x_j ∈ B) ≥ 1 - γ}` required to hit `B`
with probability at least `1 - γ`. -/
noncomputable def prsSampleThreshold {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (B : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ) : ℕ :=
  sInf {n : ℕ | 1 - γ ≤
    (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B}}

theorem prsSampleThreshold_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (B : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ) :
    prsSampleThreshold P B γ =
      sInf {n : ℕ | 1 - γ ≤
        (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B}} := by rfl

private lemma prs_hit_ge_iff_ceil_le {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hB0 : 0 < P.real B) (hB1 : P.real B < 1) {γ : ℝ} (hγ0 : 0 < γ) (n : ℕ) :
    1 - γ ≤ (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B} ↔
      Nat.ceil (Real.log γ / Real.log (1 - P.real B)) ≤ n := by
  rw [prs_hit_prob_eq P hB n]
  have hq0 : 0 < 1 - P.real B := sub_pos.mpr hB1
  have hq1 : 1 - P.real B < 1 := sub_lt_self 1 hB0
  have hlog_neg : Real.log (1 - P.real B) < 0 := Real.log_neg hq0 hq1
  have hsub : 1 - γ ≤ 1 - (1 - P.real B) ^ n ↔ (1 - P.real B) ^ n ≤ γ := by
    constructor <;> intro h <;> linarith
  rw [hsub, ← Real.log_le_log_iff (pow_pos hq0 n) hγ0, Real.log_pow, Nat.ceil_le,
    div_le_iff_of_neg hlog_neg]

/-- Closed-form expression (`\label{eq:n_g}`) for the PRS sample threshold:
`n_γ = ⌈ln γ / ln (1 - P(B))⌉` whenever `0 < P(B) < 1` and `0 < γ < 1`. -/
theorem prsSampleThreshold_eq_ceil {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hB0 : 0 < P.real B) (hB1 : P.real B < 1) {γ : ℝ} (hγ0 : 0 < γ) :
    prsSampleThreshold P B γ = Nat.ceil (Real.log γ / Real.log (1 - P.real B)) := by
  rw [prsSampleThreshold_def]
  have hset : {n : ℕ | 1 - γ ≤
      (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B}} =
      Ici (Nat.ceil (Real.log γ / Real.log (1 - P.real B))) := by
    ext n
    simp only [mem_ofPred_eq, mem_Ici]
    exact prs_hit_ge_iff_ceil_le P hB hB0 hB1 hγ0 n
  rw [hset, csInf_Ici]

/-- Characterization of the PRS sample threshold: `n` independent samples reach `B` with
probability at least `1 - γ` if and only if `prsSampleThreshold P B γ ≤ n`. -/
theorem prsSampleThreshold_le_iff {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hB0 : 0 < P.real B) (hB1 : P.real B < 1) {γ : ℝ} (hγ0 : 0 < γ) (n : ℕ) :
    1 - γ ≤ (Measure.pi fun _ : Fin n ↦ P).real {pts | ∃ j : Fin n, pts j ∈ B} ↔
      prsSampleThreshold P B γ ≤ n := by
  rw [prsSampleThreshold_eq_ceil P hB hB0 hB1 hγ0]
  exact prs_hit_ge_iff_ceil_le P hB hB0 hB1 hγ0 n

/-- For nontrivial target probability `0 < P(B) < 1` and confidence parameter `0 < γ < 1`, at
least one sample is required (`1 ≤ n_γ`). -/
theorem one_le_prsSampleThreshold {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hB0 : 0 < P.real B) (hB1 : P.real B < 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 ≤ prsSampleThreshold P B γ := by
  rw [prsSampleThreshold_eq_ceil P hB hB0 hB1 hγ0]
  have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlogq : Real.log (1 - P.real B) < 0 :=
    Real.log_neg (sub_pos.mpr hB1) (sub_lt_self 1 hB0)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos_of_neg_of_neg hlogγ hlogq)).ne'

/-- Small-probability comparison and asymptotic equivalence (`\label{eq:n_g}`): for `0 < p < 1`
and `0 < γ < 1`, `0 < ln γ / ln (1 - p) ≤ -ln γ / p` and the ratio converges to `1` as `p → 0⁺`. -/
theorem log_ratio_small_prob_bounds_and_tendsto {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ {p : ℝ}, 0 < p → p < 1 →
      0 < Real.log γ / Real.log (1 - p) ∧ Real.log γ / Real.log (1 - p) ≤ -Real.log γ / p) ∧
    Tendsto (fun p : ℝ ↦ (Real.log γ / Real.log (1 - p)) / (-Real.log γ / p))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hneg_logγ_pos : 0 < -Real.log γ := neg_pos.mpr hlogγ_neg
  refine ⟨fun {p} hp0 hp1 ↦ ?_, ?_⟩
  · have hq0 : 0 < 1 - p := sub_pos.mpr hp1
    have hlogq_neg : Real.log (1 - p) < 0 := Real.log_neg hq0 (sub_lt_self 1 hp0)
    have hpos : 0 < Real.log γ / Real.log (1 - p) := div_pos_of_neg_of_neg hlogγ_neg hlogq_neg
    have hlog_le : Real.log (1 - p) ≤ -p := by
      have h := Real.log_le_sub_one_of_pos hq0
      linarith
    have hp_le : p ≤ -Real.log (1 - p) := by linarith
    have hdiv : (-Real.log γ) / (-Real.log (1 - p)) ≤ (-Real.log γ) / p :=
      div_le_div_of_nonneg_left hneg_logγ_pos.le hp0 hp_le
    have hrewrite : (-Real.log γ) / (-Real.log (1 - p)) = Real.log γ / Real.log (1 - p) :=
      neg_div_neg_eq (Real.log γ) (Real.log (1 - p))
    exact ⟨hpos, hrewrite ▸ hdiv⟩
  · have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      have h2 : HasDerivAt Real.log (1 - (0 : ℝ))⁻¹ (1 - 0) :=
        Real.hasDerivAt_log (by norm_num)
      exact (h2.comp (0 : ℝ) h1).congr_deriv (by norm_num)
    have hslope : Tendsto (fun p : ℝ ↦ p⁻¹ * Real.log (1 - p))
        (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx ↦ ne_of_gt hx
      simpa [slope_def_field] using
        hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
    have hinv : Tendsto (fun p : ℝ ↦ -(p⁻¹ * Real.log (1 - p))⁻¹)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using (hslope.inv₀ (by norm_num)).neg
    refine hinv.congr' ?_
    have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with p hp
    have hlogq_ne : Real.log (1 - p) ≠ 0 :=
      (Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1)).ne
    have hp_ne : p ≠ 0 := hp.1.ne'
    have hlogγ_ne : Real.log γ ≠ 0 := hlogγ_neg.ne
    field_simp

/-! ### Interior ball volume, boundary volume loss, and asymptotic PRS threshold -/

/-- Equation `(2.5)` (`\label{eq:ball}`): when `closedBall x_star ε ⊆ X` and `0 ≤ ε`, the
restricted ball `restrictedBall X x_star ε` has full Euclidean ball volume `V_d * ε ^ d`. -/
theorem volumeReal_restrictedBall_eq_of_subset {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {x_star : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hsub : closedBall x_star ε ⊆ X) (hε : 0 ≤ ε) :
    volume.real (restrictedBall X x_star ε) = EuclideanSpace.unitBallVolume d * ε ^ d := by
  rw [restrictedBall_def, inter_eq_self_of_subset_right hsub, volumeReal_closedBall_eq x_star hε]

/-- General upper bound: `vol(B(x_star, ε)) ≤ V_d * ε ^ d` for every `X` and `0 ≤ ε`. -/
theorem volumeReal_restrictedBall_le {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x_star : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (restrictedBall X x_star ε) ≤ EuclideanSpace.unitBallVolume d * ε ^ d := by
  rw [restrictedBall_def, ← volumeReal_closedBall_eq x_star hε]
  exact measureReal_mono inter_subset_right (isCompact_closedBall x_star ε).measure_lt_top.ne

/-- Strict boundary volume loss: if `X` is closed, `0 < ε`, and `closedBall x_star ε` is not
contained in `X`, then `vol(restrictedBall X x_star ε) < V_d * ε ^ d`. -/
theorem volumeReal_restrictedBall_lt_of_not_subset {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_closed : IsClosed X)
    {x_star : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε)
    (hnot : ¬ closedBall x_star ε ⊆ X) :
    volume.real (restrictedBall X x_star ε) < EuclideanSpace.unitBallVolume d * ε ^ d := by
  have hnot_open : ¬ ball x_star ε ⊆ X := by
    intro hsub
    exact hnot (closure_ball x_star hε.ne' ▸ hX_closed.closure_subset_iff.mpr hsub)
  obtain ⟨z, hz_ball, hz_notX⟩ := not_subset.mp hnot_open
  let U : Set (EuclideanSpace ℝ (Fin d)) := ball x_star ε \ X
  have hU_open : IsOpen U := isOpen_ball.sdiff hX_closed
  have hU_ne : U.Nonempty := ⟨z, hz_ball, hz_notX⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hcb_fin : volume (closedBall x_star ε) ≠ ∞ :=
    (isCompact_closedBall x_star ε).measure_lt_top.ne
  have hsdiff_fin : volume (closedBall x_star ε \ X) ≠ ∞ :=
    ne_top_of_le_ne_top hcb_fin (measure_mono sdiff_subset)
  have hU_sub : U ⊆ closedBall x_star ε \ X :=
    fun w hw ↦ ⟨ball_subset_closedBall hw.1, hw.2⟩
  have hsdiff_pos : 0 < volume.real (closedBall x_star ε \ X) :=
    ENNReal.toReal_pos (hU_pos.trans_le (measure_mono hU_sub)).ne' hsdiff_fin
  have hsplit : volume.real (closedBall x_star ε ∩ X) + volume.real (closedBall x_star ε \ X) =
      volume.real (closedBall x_star ε) :=
    measureReal_inter_add_sdiff (μ := volume) (s := closedBall x_star ε) hX_closed.measurableSet
      hcb_fin
  rw [restrictedBall_def, inter_comm, ← volumeReal_closedBall_eq x_star hε.le]
  linarith

/-- Asymptotic PRS sample complexity approximation `n_γ^{as} = -ln γ / (ε ^ d * V_d)`
(`\label{eq:n_gAS}`). -/
noncomputable def asymptoticPrsThreshold (d : ℕ) (ε γ : ℝ) : ℝ :=
  -Real.log γ / (ε ^ d * EuclideanSpace.unitBallVolume d)

theorem asymptoticPrsThreshold_def (d : ℕ) (ε γ : ℝ) :
    asymptoticPrsThreshold d ε γ = -Real.log γ / (ε ^ d * EuclideanSpace.unitBallVolume d) := by
  rfl

private lemma volume_eq_one_of_volumeReal_eq_one {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_vol : volume.real X = 1) : volume X = 1 := by
  have hfin : volume X ≠ ∞ := by
    intro htop
    simp [Measure.real, htop] at hX_vol
  rw [← ENNReal.ofReal_toReal hfin, ← Measure.real, hX_vol, ENNReal.ofReal_one]

private lemma prsSampleThreshold_restrictedBall_eq_ceil {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_meas : MeasurableSet X)
    (hX_vol : volume.real X = 1) {x_star : EuclideanSpace ℝ (Fin d)} {ε γ : ℝ}
    (hγ0 : 0 < γ) (hv_pos : 0 < volume.real (restrictedBall X x_star ε))
    (hv_lt : volume.real (restrictedBall X x_star ε) < 1) :
    (lebesgueUniformOn X).real (restrictedBall X x_star ε) =
        volume.real (restrictedBall X x_star ε) ∧
      prsSampleThreshold (lebesgueUniformOn X) (restrictedBall X x_star ε) γ =
        Nat.ceil (Real.log γ /
          Real.log (1 - (lebesgueUniformOn X).real (restrictedBall X x_star ε))) := by
  have hvol_eq : volume X = 1 := volume_eq_one_of_volumeReal_eq_one hX_vol
  have hprob : IsProbabilityMeasure (lebesgueUniformOn X) :=
    isProbabilityMeasure_lebesgueUniformOn (hvol_eq ▸ one_ne_zero) (hvol_eq ▸ ENNReal.one_ne_top)
  have hB_meas : MeasurableSet (restrictedBall X x_star ε) := by
    rw [restrictedBall_def]
    exact hX_meas.inter measurableSet_closedBall
  have hp_eq : (lebesgueUniformOn X).real (restrictedBall X x_star ε) =
      volume.real (restrictedBall X x_star ε) := by
    rw [lebesgueUniformOn_real_of_subset hX_meas
      (by rw [restrictedBall_def]; exact inter_subset_left), hX_vol, div_one]
  exact ⟨hp_eq, prsSampleThreshold_eq_ceil (lebesgueUniformOn X) hB_meas
    (hp_eq ▸ hv_pos) (hp_eq ▸ hv_lt) hγ0⟩

/-- Whenever `X` has unit volume and boundary truncation reduces `vol(B(x_star, ε))` to at most
`1 - exp(-(ε ^ d * V_d))` while keeping it positive, the true PRS sample threshold `n_γ` under
`lebesgueUniformOn X` is at least `n_γ^{as}`. -/
theorem asymptoticPrsThreshold_le_prsSampleThreshold {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_meas : MeasurableSet X)
    (hX_vol : volume.real X = 1) {x_star : EuclideanSpace ℝ (Fin d)} {ε γ : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hv_pos : 0 < volume.real (restrictedBall X x_star ε))
    (hv_le : volume.real (restrictedBall X x_star ε) ≤
      1 - Real.exp (-(ε ^ d * EuclideanSpace.unitBallVolume d))) :
    asymptoticPrsThreshold d ε γ ≤
      (prsSampleThreshold (lebesgueUniformOn X) (restrictedBall X x_star ε) γ : ℝ) := by
  let B := restrictedBall X x_star ε
  let u := ε ^ d * EuclideanSpace.unitBallVolume d
  have hu_pos : 0 < u := mul_pos (pow_pos hε d) (EuclideanSpace.unitBallVolume_pos d)
  have hv_lt1 : volume.real B < 1 := by
    have hexp := Real.exp_pos (-u)
    linarith [hv_le]
  obtain ⟨hp_eq, hceil⟩ :=
    prsSampleThreshold_restrictedBall_eq_ceil hX_meas hX_vol hγ0 hv_pos hv_lt1
  have hlog_neg : Real.log (1 - (lebesgueUniformOn X).real B) < 0 :=
    Real.log_neg (sub_pos.mpr (hp_eq ▸ hv_lt1)) (sub_lt_self 1 (hp_eq ▸ hv_pos))
  have hlog_ge : -u ≤ Real.log (1 - (lebesgueUniformOn X).real B) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos (-u)) (by linarith [hp_eq, hv_le] :
        Real.exp (-u) ≤ 1 - (lebesgueUniformOn X).real B)
  have hdiv : -Real.log γ / u ≤ Real.log γ / Real.log (1 - (lebesgueUniformOn X).real B) := by
    have h1 := div_le_div_of_nonneg_left (neg_pos.mpr (Real.log_neg hγ0 hγ1)).le
      (neg_pos.mpr hlog_neg) (neg_le.mpr hlog_ge)
    rwa [neg_div_neg_eq] at h1
  rw [asymptoticPrsThreshold_def, hceil]
  exact hdiv.trans (Nat.le_ceil _)

/-- Strict boundary comparison: whenever `X` has unit volume and boundary truncation reduces
`vol(B(x_star, ε))` strictly below `1 - exp(-(ε ^ d * V_d))` while keeping it positive, the true
PRS sample threshold `n_γ` under `lebesgueUniformOn X` strictly exceeds `n_γ^{as}`. -/
theorem asymptoticPrsThreshold_lt_prsSampleThreshold {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_meas : MeasurableSet X)
    (hX_vol : volume.real X = 1) {x_star : EuclideanSpace ℝ (Fin d)} {ε γ : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hv_pos : 0 < volume.real (restrictedBall X x_star ε))
    (hv_lt : volume.real (restrictedBall X x_star ε) <
      1 - Real.exp (-(ε ^ d * EuclideanSpace.unitBallVolume d))) :
    asymptoticPrsThreshold d ε γ <
      (prsSampleThreshold (lebesgueUniformOn X) (restrictedBall X x_star ε) γ : ℝ) := by
  let B := restrictedBall X x_star ε
  let u := ε ^ d * EuclideanSpace.unitBallVolume d
  have hu_pos : 0 < u := mul_pos (pow_pos hε d) (EuclideanSpace.unitBallVolume_pos d)
  have hv_lt1 : volume.real B < 1 := by linarith [hv_lt, Real.exp_pos (-u)]
  obtain ⟨hp_eq, hceil⟩ :=
    prsSampleThreshold_restrictedBall_eq_ceil hX_meas hX_vol hγ0 hv_pos hv_lt1
  have hlog_gt : -u < Real.log (1 - (lebesgueUniformOn X).real B) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos (-u)) (by linarith [hp_eq, hv_lt] :
        Real.exp (-u) < 1 - (lebesgueUniformOn X).real B)
  have hneg_log_pos : 0 < -Real.log (1 - (lebesgueUniformOn X).real B) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr (hp_eq ▸ hv_lt1)) (sub_lt_self 1 (hp_eq ▸ hv_pos)))
  have hdiv : -Real.log γ / u < Real.log γ / Real.log (1 - (lebesgueUniformOn X).real B) := by
    have h1 := div_lt_div_of_pos_left (neg_pos.mpr (Real.log_neg hγ0 hγ1)) hneg_log_pos
      (neg_lt.mpr hlog_gt)
    rwa [neg_div_neg_eq] at h1
  rw [asymptoticPrsThreshold_def, hceil]
  exact hdiv.trans_le (Nat.le_ceil _)

/-- Exact non-asymptotic interior comparison: when `X` has unit volume and boundary truncation
yields `0 < vol(B(x_star, ε)) < ε ^ d * V_d < 1`, the unapproximated logarithmic ratio and the
exact PRS sample threshold are strictly/weakly larger than their full-ball interior
counterparts. -/
theorem exactInteriorPrsThreshold_le_prsSampleThreshold {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_meas : MeasurableSet X)
    (hX_vol : volume.real X = 1) {x_star : EuclideanSpace ℝ (Fin d)} {ε γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hv_pos : 0 < volume.real (restrictedBall X x_star ε))
    (hv_lt : volume.real (restrictedBall X x_star ε) <
      ε ^ d * EuclideanSpace.unitBallVolume d)
    (hu_lt : ε ^ d * EuclideanSpace.unitBallVolume d < 1) :
    Real.log γ / Real.log (1 - ε ^ d * EuclideanSpace.unitBallVolume d) <
        Real.log γ / Real.log (1 - (lebesgueUniformOn X).real (restrictedBall X x_star ε)) ∧
      Nat.ceil (Real.log γ / Real.log (1 - ε ^ d * EuclideanSpace.unitBallVolume d)) ≤
        prsSampleThreshold (lebesgueUniformOn X) (restrictedBall X x_star ε) γ := by
  let B := restrictedBall X x_star ε
  let u := ε ^ d * EuclideanSpace.unitBallVolume d
  have hv_lt1 : volume.real B < 1 := hv_lt.trans hu_lt
  obtain ⟨hp_eq, hceil⟩ :=
    prsSampleThreshold_restrictedBall_eq_ceil hX_meas hX_vol hγ0 hv_pos hv_lt1
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1u_lt_1p : 1 - u < 1 - (lebesgueUniformOn X).real B := by linarith [hp_eq, hv_lt]
  have hlogp_neg : Real.log (1 - (lebesgueUniformOn X).real B) < 0 :=
    Real.log_neg (h1u_pos.trans h1u_lt_1p) (sub_lt_self 1 (hp_eq ▸ hv_pos))
  have hlog_lt : Real.log (1 - u) < Real.log (1 - (lebesgueUniformOn X).real B) :=
    Real.log_lt_log h1u_pos h1u_lt_1p
  have hdiv : Real.log γ / Real.log (1 - u) <
      Real.log γ / Real.log (1 - (lebesgueUniformOn X).real B) := by
    have h1 := div_lt_div_of_pos_left (neg_pos.mpr (Real.log_neg hγ0 hγ1))
      (neg_pos.mpr hlogp_neg) (neg_lt_neg hlog_lt)
    rwa [neg_div_neg_eq, neg_div_neg_eq] at h1
  exact ⟨hdiv, hceil ▸ Nat.ceil_le_ceil hdiv.le⟩

/-- Counterexample showing that strict boundary volume loss (`0 < vol(B(x_star, ε)) < ε ^ d * V_d`)
does not imply `n_γ^{as} ≤ n_γ`: on the unit interval `EuclideanSpace.unitCube 1` with
`x_star = constVec 1 (7 / 10)`, `ε = 2 / 5`, and `γ = 1 / 100`, the ball protrudes outside `X`,
giving `vol(B(x_star, ε)) = 7 / 10 < 4 / 5 = ε * V_1`, yet `n_γ = 4 < n_γ^{as}`. -/
theorem counterexample_prsSampleThreshold_lt_asymptoticPrsThreshold :
    let X := EuclideanSpace.unitCube 1
    IsCompact X ∧ Convex ℝ X ∧ volume.real X = 1 ∧ constVec 1 (7 / 10) ∈ X ∧
      ¬ closedBall (constVec 1 (7 / 10)) (2 / 5) ⊆ X ∧
      0 < volume.real (restrictedBall X (constVec 1 (7 / 10)) (2 / 5)) ∧
      volume.real (restrictedBall X (constVec 1 (7 / 10)) (2 / 5)) <
        (2 / 5 : ℝ) ^ 1 * EuclideanSpace.unitBallVolume 1 ∧
      prsSampleThreshold (lebesgueUniformOn X)
        (restrictedBall X (constVec 1 (7 / 10)) (2 / 5)) (1 / 100) = 4 ∧
      (prsSampleThreshold (lebesgueUniformOn X)
        (restrictedBall X (constVec 1 (7 / 10)) (2 / 5)) (1 / 100) : ℝ) <
        asymptoticPrsThreshold 1 (2 / 5) (1 / 100) := by
  intro X
  let x_star : EuclideanSpace ℝ (Fin 1) := constVec 1 (7 / 10)
  let B : Set (EuclideanSpace ℝ (Fin 1)) := restrictedBall X x_star (2 / 5)
  have hX_compact : IsCompact X := EuclideanSpace.isCompact_unitCube 1
  have hX_conv : Convex ℝ X := convex_unitCube 1
  have hX_vol : volume.real X = 1 := volumeReal_unitCube 1
  have hX_meas : MeasurableSet X := EuclideanSpace.measurableSet_unitCube 1
  have hx_mem : x_star ∈ X := constVec_mem_unitCube 1 (by norm_num) (by norm_num)
  have hnot_sub : ¬ closedBall x_star (2 / 5) ⊆ X := by
    intro hsub
    have hz_ball : constVec 1 (11 / 10) ∈ closedBall x_star (2 / 5) := by
      rw [mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_constVec_sq,
        Fin.sum_univ_one, constVec_apply, Real.sqrt_sq_eq_abs]
      norm_num
    have hz_mem := (EuclideanSpace.mem_unitCube_iff.mp (hsub hz_ball)) 0
    rw [constVec_apply] at hz_mem
    norm_num at hz_mem
  have hB_eq : B =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Icc (3 / 10 : ℝ) 1} := by
    ext x
    have hX_mem : x ∈ X ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
      simp [X, EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_one]
    have hnorm_eq : ‖x - x_star‖ = |x 0 - 7 / 10| := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_constVec_sq, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs]
    simp only [B, restrictedBall_def, mem_inter_iff, mem_closedBall, dist_eq_norm,
      mem_ofPred_eq, mem_Icc, Fin.forall_fin_one, hX_mem, hnorm_eq, abs_sub_le_iff]
    exact ⟨fun ⟨⟨_, hx1⟩, _, hd2⟩ ↦ ⟨by linarith, hx1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, by linarith, by linarith⟩⟩
  have hB_vol : volume.real B = 7 / 10 := by
    rw [hB_eq, Measure.real, volume_axisBox, Finset.prod_const, Finset.card_fin, pow_one]
    norm_num
  have hB_pos : 0 < volume.real B := by linarith
  have hB_lt_u : volume.real B < (2 / 5 : ℝ) ^ 1 * EuclideanSpace.unitBallVolume 1 := by
    rw [hB_vol, EuclideanSpace.unitBallVolume_one]
    norm_num
  have hvol_eq : volume X = 1 := EuclideanSpace.volume_unitCube 1
  have hprob : IsProbabilityMeasure (lebesgueUniformOn X) :=
    isProbabilityMeasure_lebesgueUniformOn (hvol_eq ▸ one_ne_zero) (hvol_eq ▸ ENNReal.one_ne_top)
  have hB_meas : MeasurableSet B := by
    rw [show B = _ from restrictedBall_def X x_star (2 / 5)]
    exact hX_meas.inter measurableSet_closedBall
  have hp_eq : (lebesgueUniformOn X).real B = 7 / 10 := by
    rw [lebesgueUniformOn_real_of_subset hX_meas
      (by rw [show B = _ from restrictedBall_def X x_star (2 / 5)]; exact inter_subset_left),
      hX_vol, div_one, hB_vol]
  have hp0 : 0 < (lebesgueUniformOn X).real B := by rw [hp_eq]; norm_num
  have hp1 : (lebesgueUniformOn X).real B < 1 := by rw [hp_eq]; norm_num
  have hthr_eq : prsSampleThreshold (lebesgueUniformOn X) B (1 / 100) = 4 := by
    have h4 : prsSampleThreshold (lebesgueUniformOn X) B (1 / 100) ≤ 4 := by
      rw [← prsSampleThreshold_le_iff (lebesgueUniformOn X) hB_meas hp0 hp1 (by norm_num) 4,
        prs_hit_prob_eq (lebesgueUniformOn X) hB_meas 4, hp_eq]
      norm_num
    have h3 : ¬ prsSampleThreshold (lebesgueUniformOn X) B (1 / 100) ≤ 3 := by
      rw [← prsSampleThreshold_le_iff (lebesgueUniformOn X) hB_meas hp0 hp1 (by norm_num) 3,
        prs_hit_prob_eq (lebesgueUniformOn X) hB_meas 3, hp_eq]
      norm_num
    omega
  have hthr_lt : (prsSampleThreshold (lebesgueUniformOn X) B (1 / 100) : ℝ) <
      asymptoticPrsThreshold 1 (2 / 5) (1 / 100) := by
    rw [hthr_eq, asymptoticPrsThreshold_def, EuclideanSpace.unitBallVolume_one, pow_one]
    have hexp4 : Real.exp (4 : ℝ) < 100 := by
      have h1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [h4]
      calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        _ < 100 := by norm_num
    have hlog100 : (4 : ℝ) < Real.log 100 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
    have hneg_log : -Real.log (1 / 100 : ℝ) = Real.log 100 := by
      rw [one_div, Real.log_inv, neg_neg]
    have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hneg_log, hcast, lt_div_iff₀ (by norm_num)]
    linarith
  exact ⟨hX_compact, hX_conv, hX_vol, hx_mem, hnot_sub, hB_pos, hB_lt_u, hthr_eq, hthr_lt⟩

/-! ### Section 2.3: Adaptive GRS worst-case sample complexity and harmonic schedule -/

/-- Worst-case sample threshold `n(γ) = min {n : ∑_{j < n} α_j ≥ -ln γ / P_U(B)}` for an
adaptive GRS algorithm with uniform-exploration mixture weights `α`. -/
noncomputable def grsAdaptiveThreshold {d : ℕ} (α : ℕ → ℝ)
    (X B : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ) : ℕ :=
  sInf {n : ℕ | -Real.log γ / (lebesgueUniformOn X).real B ≤ ∑ j ∈ Finset.range n, α j}

theorem grsAdaptiveThreshold_def {d : ℕ} (α : ℕ → ℝ)
    (X B : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ) :
    grsAdaptiveThreshold α X B γ =
      sInf {n : ℕ |
        -Real.log γ / (lebesgueUniformOn X).real B ≤ ∑ j ∈ Finset.range n, α j} := by
  rfl

/-- When `α ≥ 0` and `∑ α_j = ∞`, the threshold `N = grsAdaptiveThreshold α X B γ` attains
`-ln γ / P_U(B) ≤ ∑_{j < N} α_j`, and any adaptive GRS process whose conditional hit probability
at step `j` is at least `α_j * P_U(B)` reaches `B` within `N` steps with probability `≥ 1 - γ`. -/
theorem grs_hit_prob_ge_of_grsAdaptiveThreshold {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) {d : ℕ}
    (X_proc : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (X B : Set (EuclideanSpace ℝ (Fin d))) {γ : ℝ}
    (hmeas : ∀ j, MeasurableSet[𝓕 (j + 1)] {ω | X_proc j ω ∈ B})
    (hα0 : ∀ j, 0 ≤ α j) (hα_div : ¬ Summable α)
    (hB_pos : 0 < (lebesgueUniformOn X).real B) (hγ0 : 0 < γ)
    (hstep : ∀ j (H : Set Ω), MeasurableSet[𝓕 j] H →
      (α j * (lebesgueUniformOn X).real B) * P.real H ≤
        P.real (H ∩ {ω | X_proc j ω ∈ B})) :
    -Real.log γ / (lebesgueUniformOn X).real B ≤
        ∑ j ∈ Finset.range (grsAdaptiveThreshold α X B γ), α j ∧
      1 - γ ≤ P.real {ω | ∃ j < grsAdaptiveThreshold α X B γ, X_proc j ω ∈ B} := by
  let N := grsAdaptiveThreshold α X B γ
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hα0).mp hα_div
  have hne : {n : ℕ | -Real.log γ / (lebesgueUniformOn X).real B ≤
      ∑ j ∈ Finset.range n, α j}.Nonempty :=
    (tendsto_atTop.mp htend (-Real.log γ / (lebesgueUniformOn X).real B)).exists
  have hN_mem : -Real.log γ / (lebesgueUniformOn X).real B ≤ ∑ j ∈ Finset.range N, α j := by
    have hm := Nat.sInf_mem hne
    simpa only [mem_ofPred_eq, ← grsAdaptiveThreshold_def] using hm
  refine ⟨hN_mem, ?_⟩
  have hmiss_raw := (grs_miss_prob_range_Ico_le (P := P) 𝓕 X_proc B hmeas hstep 0 N).1.trans
    (grs_miss_prob_range_Ico_le (P := P) 𝓕 X_proc B hmeas hstep 0 N).2
  have hIco : Finset.Ico 0 (0 + N) = Finset.range N := by
    rw [Nat.zero_add, Finset.range_eq_Ico]
  rw [hIco] at hmiss_raw
  have hsum_ge : -Real.log γ ≤ ∑ j ∈ Finset.range N, α j * (lebesgueUniformOn X).real B := by
    rw [← Finset.sum_mul]
    exact (div_le_iff₀ hB_pos).mp hN_mem
  have hexp_le : Real.exp (- ∑ j ∈ Finset.range N, α j * (lebesgueUniformOn X).real B) ≤ γ := by
    have hle : - ∑ j ∈ Finset.range N, α j * (lebesgueUniformOn X).real B ≤ Real.log γ := by
      linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hγ0)
  have hmiss_le : P.real (⋂ j ∈ Finset.range N, {ω | X_proc j ω ∉ B}) ≤ γ :=
    hmiss_raw.trans hexp_le
  have hM_meas : MeasurableSet (⋂ j ∈ Finset.range N, {ω | X_proc j ω ∉ B}) :=
    Finset.measurableSet_biInter _ fun j _ ↦ (𝓕.le (j + 1) _ (hmeas j)).compl
  have hset : {ω | ∃ j < N, X_proc j ω ∈ B} =
      (⋂ j ∈ Finset.range N, {ω | X_proc j ω ∉ B})ᶜ := by
    ext ω
    simp
  rw [hset, probReal_compl_eq_one_sub hM_meas]
  linarith

/-- Lower logarithmic bound for harmonic partial sums: `ln (n + 1) ≤ ∑_{j < n} 1 / (j + 1)`. -/
theorem log_add_one_le_sum_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hstep : Real.log (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have hdiv : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by field_simp
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      linarith
    rw [Real.log_div hk2.ne' hk1.ne'] at hstep
    linarith

/-- Upper logarithmic bound for harmonic partial sums: `∑_{j < n} 1 / (j + 1) ≤ 1 + ln n` for
`1 ≤ n`. -/
theorem sum_harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) ≤ 1 + Real.log (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ k ih =>
    have hm1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hprev := ih hm1
    have hstep_eq : k + 1 + 1 = (k + 1) + 1 := rfl
    rw [hstep_eq, Finset.sum_range_succ]
    set r : ℝ := ((k + 1 : ℕ) : ℝ)
    have hr_pos : 0 < r := by positivity
    have hr1_pos : 0 < r + 1 := by positivity
    have hlog : Real.log (r / (r + 1)) ≤ r / (r + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hr_pos hr1_pos)
    have hdiff : r / (r + 1) - 1 = -(1 / (r + 1)) := by field_simp; ring
    rw [Real.log_div hr_pos.ne' hr1_pos.ne', hdiff] at hlog
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = r + 1 := by simp [r]
    rw [hcast]
    linarith

/-- Divergence of the harmonic exploration schedule `α_j = 1 / (j + 1)`. -/
theorem not_summable_harmonic_schedule :
    ¬ Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ by positivity)]
  refine tendsto_atTop_mono log_add_one_le_sum_harmonic ?_
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Explicit two-sided exponential scaling (`lines 588–592`) for the worst-case adaptive GRS
threshold under the harmonic exploration schedule `α_j = 1 / (j + 1)`:
`exp(-ln γ / P_U(B) - 1) ≤ n(γ) ≤ exp(-ln γ / P_U(B)) + 1`. -/
theorem grsAdaptiveThreshold_harmonic_bounds {d : ℕ}
    (X B : Set (EuclideanSpace ℝ (Fin d))) {γ : ℝ}
    (hB_pos : 0 < (lebesgueUniformOn X).real B) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Real.exp (-Real.log γ / (lebesgueUniformOn X).real B - 1) ≤
        (grsAdaptiveThreshold (fun j ↦ 1 / ((j : ℝ) + 1)) X B γ : ℝ) ∧
      (grsAdaptiveThreshold (fun j ↦ 1 / ((j : ℝ) + 1)) X B γ : ℝ) ≤
        Real.exp (-Real.log γ / (lebesgueUniformOn X).real B) + 1 := by
  let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  let c : ℝ := -Real.log γ / (lebesgueUniformOn X).real B
  have hc_pos : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hγ0 hγ1)) hB_pos
  let S : Set ℕ := {n : ℕ | c ≤ ∑ j ∈ Finset.range n, α j}
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ by positivity)).mp
    not_summable_harmonic_schedule
  have hS_ne : S.Nonempty := (tendsto_atTop.mp htend c).exists
  let N := grsAdaptiveThreshold α X B γ
  have hN_eq : N = sInf S := grsAdaptiveThreshold_def α X B γ
  have hN_mem : c ≤ ∑ j ∈ Finset.range N, α j := by
    have hm := Nat.sInf_mem hS_ne
    rwa [← hN_eq] at hm
  have hN_pos : 1 ≤ N := by
    by_contra! hlt
    have h0 : N = 0 := Nat.lt_one_iff.mp hlt
    rw [h0, Finset.range_zero, Finset.sum_empty] at hN_mem
    linarith
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  constructor
  · have hup := sum_harmonic_le_one_add_log hN_pos
    have hlog_ge : c - 1 ≤ Real.log (N : ℝ) := by linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hN_cast_pos)
  · have hlt_sInf : N - 1 < sInf S := by omega
    have hnot_mem : N - 1 ∉ S := notMem_of_lt_csInf hlt_sInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    have hsum_lt : ∑ j ∈ Finset.range (N - 1), α j < c := not_le.mp hnot_mem
    have hlow := log_add_one_le_sum_harmonic (N - 1)
    have hpred_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN_pos, Nat.cast_one, sub_add_cancel]
    rw [hpred_cast] at hlow
    have hlog_lt : Real.log (N : ℝ) < c := hlow.trans_lt hsum_lt
    have hN_lt_exp : (N : ℝ) < Real.exp c :=
      (Real.exp_log hN_cast_pos).symm.trans_lt (Real.exp_lt_exp.mpr hlog_lt)
    linarith

/-! ### Section 3.1: Expected covered volume, Fubini identities, and null boundary -/

private lemma measurableSet_designDist_le {d n : ℕ} [NeZero n] (r : ℝ) :
    MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        designDist p.1 p.2 ≤ r} := by
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        designDist p.1 p.2) := by
    simp_rw [designDist_def]
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
      continuous_fst.dist ((continuous_apply j).comp continuous_snd)
  exact (isClosed_Iic.preimage hcont).measurableSet

/-- Equation `(3.1)` (`\label{eq:cdf_1}`): for measurable `X` and any sampling probability
measure `P_sample`, the coverage CDF `F_d(r, X_n)` equals the expected covered volume ratio
`E_{X_n}[vol(B(X_n, r)) / vol(X)]`. -/
theorem expectedCoverage_lebesgueUniformOn_eq_integral_div {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X)
    (P_sample : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_sample]
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (lebesgueUniformOn X) P_sample n r =
      ∫ pts, volume.real (coveredRegion X pts r) / volume.real X
        ∂(Measure.pi fun _ : Fin n ↦ P_sample) := by
  let μ := lebesgueUniformOn X
  let ν := Measure.pi fun _ : Fin n ↦ P_sample
  let A : Set (EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    {p | designDist p.1 p.2 ≤ r}
  have hA : MeasurableSet A := measurableSet_designDist_le r
  have hf : Integrable (A.indicator
      (1 : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [expectedCoverage_def, ← integral_indicator_one hA, integral_prod_symm _ hf]
  refine integral_congr_ae (Eventually.of_forall fun pts ↦ ?_)
  dsimp only
  have hsec : (fun u ↦ A.indicator
        (1 : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ) (u, pts)) =
      (ballUnion pts r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    ext u
    by_cases h : designDist u pts ≤ r
    · have hb : u ∈ ballUnion pts r := designDist_le_iff_mem_ballUnion.mp h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hb]
      rfl
    · have hb : u ∉ ballUnion pts r := fun hm ↦ h (designDist_le_iff_mem_ballUnion.mpr hm)
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hb]
  have hbu_meas : MeasurableSet (ballUnion pts r) := by
    rw [ballUnion_def]
    exact (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall).measurableSet
  rw [hsec, integral_indicator_one hbu_meas, lebesgueUniformOn_real_apply hX,
    coveredRegion_eq_inter_ballUnion]

/-- Unit-volume specialization of Eq. `(3.1)` (`\label{eq:cdf_1}`): when `vol(X) = 1`,
`F_d(r, X_n) = E_{X_n}[vol(B(X_n, r))]`. -/
theorem expectedCoverage_lebesgueUniformOn_eq_integral_of_volume_one {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) (hvol : volume.real X = 1)
    (P_sample : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_sample]
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (lebesgueUniformOn X) P_sample n r =
      ∫ pts, volume.real (coveredRegion X pts r) ∂(Measure.pi fun _ : Fin n ↦ P_sample) := by
  rw [expectedCoverage_lebesgueUniformOn_eq_integral_div hX P_sample n r]
  simp [hvol]

/-- Conditional and `U`-averaged product formula (`\label{eq:prod}`, `\label{eq:prod5}`):
`F_d(r, X_n) = E_{U ~ P_target}[1 - (1 - P_sample(closedBall U r)) ^ n]`. -/
theorem expectedCoverage_eq_integral_closedBall {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P_target] [IsProbabilityMeasure P_sample]
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage P_target P_sample n r =
      ∫ u, (1 - (1 - P_sample.real (closedBall u r)) ^ n) ∂P_target := by
  let ν := Measure.pi fun _ : Fin n ↦ P_sample
  let A : Set (EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    {p | designDist p.1 p.2 ≤ r}
  have hA : MeasurableSet A := measurableSet_designDist_le r
  have hf : Integrable (A.indicator
      (1 : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ))
      (P_target.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [expectedCoverage_def, ← integral_indicator_one hA, integral_prod _ hf]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  let S : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {pts | ∃ j : Fin n, pts j ∈ closedBall u r}
  have hsec : (fun pts ↦ A.indicator
        (1 : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ) (u, pts)) =
      S.indicator (1 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ) := by
    ext pts
    have hiff : designDist u pts ≤ r ↔ pts ∈ S := by
      simp only [designDist_le_iff, S, mem_ofPred_eq, mem_closedBall, dist_comm]
    by_cases h : pts ∈ S
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Set.pi univ fun _ : Fin n ↦ (closedBall u r)ᶜ)ᶜ := by
      ext pts
      simp only [S, mem_ofPred_eq, mem_compl_iff, Set.mem_pi, mem_univ, forall_true_left,
        not_forall, not_not]
    rw [hS_eq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall.compl).compl
  rw [hsec, integral_indicator_one hS_meas, prs_hit_prob_eq P_sample measurableSet_closedBall n]

/-- Every compact convex subset `X ⊆ ℝ^d` of positive Lebesgue volume has nonempty interior,
Lebesgue-null boundary `volume (frontier X) = 0`, and full `lebesgueUniformOn X`-mass on
`interior X`. -/
theorem compact_convex_frontier_volume_zero {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_compact : IsCompact X) (hX_conv : Convex ℝ X) (hX_vol : 0 < volume.real X) :
    (interior X).Nonempty ∧ volume (frontier X) = 0 ∧
      (lebesgueUniformOn X) (interior X) = 1 := by
  obtain ⟨hne, _⟩ :=
    closure_interior_eq_self_of_isClosed_convex_pos_volume hX_compact.isClosed hX_conv hX_vol
  obtain ⟨x₀, hx₀⟩ := hne
  have hX_fin : volume X ≠ ∞ := hX_compact.measure_lt_top.ne
  have hX_ne0 : volume X ≠ 0 := by
    intro h0
    simp [Measure.real, h0] at hX_vol
  have hint_fin : volume (interior X) ≠ ∞ :=
    ne_top_of_le_ne_top hX_fin (measure_mono interior_subset)
  have hscale_le : ∀ r : ℝ, 0 < r → r < 1 → r ^ d * volume.real X ≤ volume.real (interior X) := by
    intro r hr0 hr1
    let T : Set (EuclideanSpace ℝ (Fin d)) := AffineMap.homothety x₀ r '' X
    have hT_sub : T ⊆ interior X := by
      rintro _ ⟨z, hz, rfl⟩
      have hhom : AffineMap.homothety x₀ r z = (1 - r) • x₀ + r • z := by
        simp [AffineMap.homothety_def, vsub_eq_sub, vadd_eq_add]
        module
      rw [hhom]
      exact hX_conv.combo_interior_self_mem_interior hx₀ hz (sub_pos.mpr hr1) hr0.le
        (sub_add_cancel 1 r)
    have hT_vol : volume.real T = r ^ d * volume.real X := by
      rw [Measure.real, Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos hr0 d), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr0.le d), Measure.real]
    exact hT_vol ▸ measureReal_mono hT_sub hint_fin
  have hseq_tend : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ d * volume.real X)
      atTop (nhds (volume.real X)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
      have hd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd)
    simpa using (h1.pow d).mul_const (volume.real X)
  have hseq_le : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) ^ d * volume.real X ≤
      volume.real (interior X) := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hdiv_lt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact hscale_le _ (by linarith) (by linarith)
  have hvol_le : volume.real X ≤ volume.real (interior X) :=
    le_of_tendsto' hseq_tend hseq_le
  have hfront_eq : frontier X = X \ interior X := by
    rw [frontier, hX_compact.isClosed.closure_eq]
  have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := X) (t := interior X)
    isOpen_interior.measurableSet hX_fin
  rw [inter_eq_self_of_subset_right interior_subset, ← hfront_eq] at hsplit
  have hfront_real : volume.real (frontier X) = 0 :=
    le_antisymm (by linarith) measureReal_nonneg
  have hfront_fin : volume (frontier X) ≠ ∞ :=
    ne_top_of_le_ne_top hX_fin (hfront_eq ▸ measure_mono sdiff_subset)
  have hfront_zero : volume (frontier X) = 0 :=
    (ENNReal.toReal_eq_zero_iff (volume (frontier X))).mp hfront_real |>.resolve_right hfront_fin
  have hint_eq_X : volume (interior X) = volume X := by
    have hadd := measure_inter_add_sdiff (μ := volume) X (t := interior X)
      isOpen_interior.measurableSet
    rw [inter_eq_self_of_subset_right interior_subset, ← hfront_eq, hfront_zero, add_zero] at hadd
    exact hadd
  have hunif : (lebesgueUniformOn X) (interior X) = 1 := by
    rw [lebesgueUniformOn_def,
      ProbabilityTheory.cond_apply hX_compact.isClosed.measurableSet volume,
      inter_eq_self_of_subset_right interior_subset, hint_eq_X,
      ENNReal.inv_mul_cancel hX_ne0 hX_fin]
  exact ⟨⟨x₀, hx₀⟩, hfront_zero, hunif⟩

/-! ### Section 3.1: Normalized coverage CDF, Zador's Weibull limit (Lemma 1), and quantiles -/

/-- Normalized distance CDF (`\label{eq:cdf_2}`):
`F_n(t) = F_d((n * V_d)^{-1 / d} * t, X_n)` for `U` and `x_1, ..., x_n` independent uniform on
`X`. -/
noncomputable def normalizedCoverageCdf {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  expectedCoverage (lebesgueUniformOn X) (lebesgueUniformOn X) n
    (((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * t)

theorem normalizedCoverageCdf_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) [NeZero n] (t : ℝ) :
    normalizedCoverageCdf X n t =
      expectedCoverage (lebesgueUniformOn X) (lebesgueUniformOn X) n
        (((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * t) := by rfl

private lemma cdf_weibullMeasure_one_of_nonneg {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1) t = 1 - Real.exp (-(t ^ d)) := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq (by positivity : (0 : ℝ) < d) zero_lt_one]
  split_ifs with h0
  · have ht0 : t = 0 := le_antisymm h0 ht
    subst ht0
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp hd), neg_zero, Real.exp_zero, sub_self]
  · rw [div_one, Real.rpow_natCast]

private lemma cdf_weibullMeasure_one_of_nonpos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ≤ 0) :
    cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1) t = 0 := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq (by positivity : (0 : ℝ) < d) zero_lt_one,
    ite_eq_left ht]

private lemma stronglyMeasurable_measureReal_closedBall {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (r : ℝ) :
    StronglyMeasurable (fun u ↦ μ.real (closedBall u r)) := by
  have hs : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 ≤ r} :=
    (isClosed_Iic.preimage (continuous_fst.dist continuous_snd)).measurableSet
  have hpre : ∀ u : EuclideanSpace ℝ (Fin d),
      Prod.mk u ⁻¹' {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 ≤ r} =
        closedBall u r := fun u ↦ by
    ext x
    simp [dist_comm]
  have hm : Measurable (fun u ↦ μ.real (closedBall u r)) := by
    simp_rw [Measure.real, ← hpre]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs)
  exact hm.stronglyMeasurable

private lemma tendsto_normalizedCoverageCdf_pointwise {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_compact : IsCompact X) (hX_conv : Convex ℝ X)
    (hX_vol : volume.real X = 1) (t : ℝ) :
    Tendsto (fun n : ℕ+ ↦ normalizedCoverageCdf X (n : ℕ) t)
      atTop (nhds (cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1) t)) := by
  have hd_ne : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  have hX_meas : MeasurableSet X := hX_compact.isClosed.measurableSet
  have hvol_eq : volume X = 1 := volume_eq_one_of_volumeReal_eq_one hX_vol
  have hprob : IsProbabilityMeasure (lebesgueUniformOn X) :=
    isProbabilityMeasure_lebesgueUniformOn (hvol_eq ▸ one_ne_zero) (hvol_eq ▸ ENNReal.one_ne_top)
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [cdf_weibullMeasure_one_of_nonpos hd ht_neg.le]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n : ℕ+ ↦ ?_)
    dsimp only
    symm
    rw [normalizedCoverageCdf_def, expectedCoverage_def]
    have hc_pos : 0 < ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) :=
      Real.rpow_pos_of_pos
        (mul_pos (Nat.cast_pos.mpr n.pos) (EuclideanSpace.unitBallVolume_pos d)) _
    have hr_neg : ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * t < 0 :=
      mul_neg_of_pos_of_neg hc_pos ht_neg
    have hemp : {p : EuclideanSpace ℝ (Fin d) × (Fin (n : ℕ) → EuclideanSpace ℝ (Fin d)) |
        designDist p.1 p.2 ≤
          ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * t} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hr_neg.trans_le (designDist_nonneg p.1 p.2)
    rw [hemp, measureReal_empty]
  · rw [cdf_weibullMeasure_one_of_nonpos hd le_rfl]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n : ℕ+ ↦ ?_)
    dsimp only
    symm
    rw [normalizedCoverageCdf_def, mul_zero, expectedCoverage_eq_integral_closedBall
      (lebesgueUniformOn X) (lebesgueUniformOn X) (n : ℕ) 0]
    have hzero : ∀ u, (lebesgueUniformOn X).real (closedBall u 0) = 0 := fun u ↦ by
      rw [lebesgueUniformOn_real_apply hX_meas, hX_vol, div_one]
      have hle := volumeReal_restrictedBall_le X u (le_rfl : (0 : ℝ) ≤ 0)
      rw [restrictedBall_def, zero_pow hd_ne, mul_zero] at hle
      exact le_antisymm hle measureReal_nonneg
    simp_rw [hzero]
    simp
  · rw [cdf_weibullMeasure_one_of_nonneg hd ht_pos.le]
    let rad : ℕ → ℝ := fun m ↦
      ((m : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * t
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k u ↦
      1 - (1 - (lebesgueUniformOn X).real (closedBall u (rad (k + 1)))) ^ (k + 1)
    have hrad_tend : Tendsto (fun k : ℕ ↦ rad (k + 1)) atTop (nhds 0) := by
      have hbase : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d)
          atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
          (EuclideanSpace.unitBallVolume_pos d))
      have hd_pos : 0 < (1 : ℝ) / d := div_pos zero_lt_one (by positivity)
      have hrp : Tendsto (fun k : ℕ ↦
          (((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d))
          atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop hd_pos).comp hbase).congr fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [neg_div]
      simpa [rad] using hrp.mul_const t
    have hrad_nonneg : ∀ k : ℕ, 0 ≤ rad (k + 1) := fun k ↦
      mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (EuclideanSpace.unitBallVolume_pos d).le) _) ht_pos.le
    have hvol_rad : ∀ k : ℕ, EuclideanSpace.unitBallVolume d * rad (k + 1) ^ d =
        t ^ d / ((k + 1 : ℕ) : ℝ) := by
      intro k
      have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hv_pos : 0 < EuclideanSpace.unitBallVolume d := EuclideanSpace.unitBallVolume_pos d
      have hmul_pos : 0 < ((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d :=
        mul_pos hm_pos hv_pos
      have hd_cast_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
      calc
        EuclideanSpace.unitBallVolume d * rad (k + 1) ^ d
            = EuclideanSpace.unitBallVolume d *
                (((((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d) ^
                  (-(1 : ℝ) / d)) ^ d * t ^ d) := by
              rw [mul_pow]
        _ = EuclideanSpace.unitBallVolume d *
              ((((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d) ^
                (-(1 : ℝ) / d * (d : ℝ)) * t ^ d) := by
              rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hmul_pos.le]
        _ = EuclideanSpace.unitBallVolume d *
              ((((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-1 : ℝ) * t ^ d) := by
              have hexp : -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 := div_mul_cancel₀ (-1) hd_cast_ne
              rw [hexp]
        _ = t ^ d / ((k + 1 : ℕ) : ℝ) := by
              rw [Real.rpow_neg_one]
              field_simp
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (lebesgueUniformOn X) := fun k ↦ by
      have hsm := stronglyMeasurable_measureReal_closedBall (lebesgueUniformOn X) (rad (k + 1))
      exact (stronglyMeasurable_const.sub
        ((stronglyMeasurable_const.sub hsm).pow (k + 1))).aestronglyMeasurable
    have hF_bdd : ∀ k : ℕ, ∀ᵐ u ∂(lebesgueUniformOn X), ‖F k u‖ ≤ (1 : ℝ) := fun k ↦
      Eventually.of_forall fun u ↦ by
        have hp0 : 0 ≤ (lebesgueUniformOn X).real (closedBall u (rad (k + 1))) :=
          measureReal_nonneg
        have hp1 : (lebesgueUniformOn X).real (closedBall u (rad (k + 1))) ≤ 1 :=
          measureReal_le_one
        have hpow0 :
            0 ≤ (1 - (lebesgueUniformOn X).real (closedBall u (rad (k + 1)))) ^ (k + 1) :=
          pow_nonneg (by linarith) _
        have hpow1 :
            (1 - (lebesgueUniformOn X).real (closedBall u (rad (k + 1)))) ^ (k + 1) ≤ 1 :=
          pow_le_one₀ (by linarith) (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; linarith)]
        dsimp [F]
        linarith
    have hint_one : (lebesgueUniformOn X) (interior X) = 1 :=
      (compact_convex_frontier_volume_zero hX_compact hX_conv (by linarith)).2.2
    have hae_int : ∀ᵐ u ∂(lebesgueUniformOn X), u ∈ interior X := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff isOpen_interior.measurableSet).mpr hint_one
    have hae_tend : ∀ᵐ u ∂(lebesgueUniformOn X),
        Tendsto (fun k : ℕ ↦ F k u) atTop (nhds (1 - Real.exp (-(t ^ d)))) := by
      refine hae_int.mono fun u hu ↦ ?_
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
      have hev : ∀ᶠ k : ℕ in atTop,
          F k u = 1 - (1 + (-(t ^ d)) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
        filter_upwards [hrad_tend.eventually (gt_mem_nhds hδ_pos)] with k hk
        have hcb_sub : closedBall u (rad (k + 1)) ⊆ X :=
          (closedBall_subset_ball hk).trans hball_sub
        have hp_eq : (lebesgueUniformOn X).real (closedBall u (rad (k + 1))) =
            t ^ d / ((k + 1 : ℕ) : ℝ) := by
          rw [lebesgueUniformOn_real_of_subset hX_meas hcb_sub, hX_vol, div_one,
            volumeReal_closedBall_eq u (hrad_nonneg k), hvol_rad k]
        dsimp [F]
        rw [hp_eq]
        ring
      have hexp_seq : Tendsto (fun k : ℕ ↦
          1 - (1 + (-(t ^ d)) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1))
          atTop (nhds (1 - Real.exp (-(t ^ d)))) := by
        have h1 := (Real.tendsto_one_add_div_pow_exp (-(t ^ d))).comp (tendsto_add_atTop_nat 1)
        simpa using tendsto_const_nhds.sub h1
      exact hexp_seq.congr' (hev.mono fun _ hk ↦ hk.symm)
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const (1 : ℝ)) hF_bdd hae_tend
    rw [integral_const, probReal_univ, one_smul] at hdom
    have hint_eq : ∀ k : ℕ,
        ∫ u, F k u ∂(lebesgueUniformOn X) = normalizedCoverageCdf X (k + 1) t := by
      intro k
      symm
      exact (normalizedCoverageCdf_def X (k + 1) t).trans
        (expectedCoverage_eq_integral_closedBall
          (lebesgueUniformOn X) (lebesgueUniformOn X) (k + 1) _)
    simp_rw [hint_eq] at hdom
    have hpred_tend : Tendsto PNat.natPred atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
        have hle : b + 1 ≤ (n : ℕ) := hn
        have hp := PNat.natPred_add_one n
        omega⟩
    refine (hdom.comp hpred_tend).congr fun n ↦ ?_
    change normalizedCoverageCdf X (n.natPred + 1) t = normalizedCoverageCdf X (n : ℕ) t
    congr 1
    exact PNat.natPred_add_one n

/-- **Lemma 1** (`\label{lem:1}`, `\label{eq:Zador1}`): for `d ≥ 1` and any compact convex domain
`X ⊆ ℝ^d` of unit Lebesgue volume, the normalized coverage CDFs `F_n` converge uniformly on `ℝ`
to the Weibull CDF `cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)` as `n → ∞`. -/
theorem tendstoUniformly_normalizedCoverageCdf {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_compact : IsCompact X) (hX_conv : Convex ℝ X)
    (hX_vol : volume.real X = 1) :
    TendstoUniformly (fun n : ℕ+ ↦ normalizedCoverageCdf X (n : ℕ))
      (cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)) atTop := by
  have hvol_eq : volume X = 1 := volume_eq_one_of_volumeReal_eq_one hX_vol
  have hprob : IsProbabilityMeasure (lebesgueUniformOn X) :=
    isProbabilityMeasure_lebesgueUniformOn (hvol_eq ▸ one_ne_zero) (hvol_eq ▸ ENNReal.one_ne_top)
  have hF_mono : ∀ n : ℕ+, Monotone (normalizedCoverageCdf X (n : ℕ)) := fun n x y hxy ↦ by
    rw [normalizedCoverageCdf_def, normalizedCoverageCdf_def, expectedCoverage_def,
      expectedCoverage_def]
    have hc_nonneg : 0 ≤ ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) :=
      Real.rpow_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (EuclideanSpace.unitBallVolume_pos d).le) _
    have hmul : ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * x ≤
        ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) * y :=
      mul_le_mul_of_nonneg_left hxy hc_nonneg
    exact measureReal_mono (fun p hp ↦ le_trans hp hmul) (measure_ne_top _ _)
  have hF_bdd : ∀ n : ℕ+, ∀ x : ℝ, normalizedCoverageCdf X (n : ℕ) x ∈ Icc (0 : ℝ) 1 :=
    fun n x ↦ by
      rw [normalizedCoverageCdf_def, expectedCoverage_def]
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure (d : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by positivity : (0 : ℝ) < d)
      zero_lt_one
  have hH_mono : Monotone (cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)) :=
    monotone_cdf _
  have hH_bot : Tendsto (cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)) atBot (nhds 0) :=
    tendsto_cdf_atBot _
  have hH_top : Tendsto (cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)) atTop (nhds 1) :=
    tendsto_cdf_atTop _
  have hH_cont : Continuous (cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)) := by
    have hcdf_eq : cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1) =
        fun t : ℝ ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(t ^ d)) := by
      ext t
      by_cases ht : t ≤ 0
      · rw [cdf_weibullMeasure_one_of_nonpos hd ht, ite_eq_left ht]
      · rw [cdf_weibullMeasure_one_of_nonneg hd (le_of_not_ge ht), ite_eq_right ht]
    rw [hcdf_eq]
    refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn
      (continuous_const.sub (Real.continuous_exp.comp (continuous_pow d).neg)).continuousOn ?_
    intro x hx
    subst hx
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp hd), neg_zero, Real.exp_zero, sub_self]
  have hH_bdd :
      ∀ x : ℝ, cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1) x ∈ Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨cdf_nonneg _ x, cdf_le_one _ x⟩
  have hks := ProbabilityTheory.tendsto_kolmogorovCdfDist_of_pointwise
    (Eventually.of_forall hF_mono) (Eventually.of_forall hF_bdd) hH_mono hH_cont hH_bot hH_top
    (tendsto_normalizedCoverageCdf_pointwise hd hX_compact hX_conv hX_vol)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hks.eventually (gt_mem_nhds hε)] with n hn t
  rw [Real.dist_eq, abs_sub_comm]
  exact (ProbabilityTheory.abs_sub_le_kolmogorovCdfDist
    (ProbabilityTheory.bddAbove_range_abs_sub_of_Icc (hF_bdd n) hH_bdd) t).trans_lt hn

/-- `ℕ`-indexed uniform convergence formulation of Lemma 1 (`\label{lem:1}`): for every `ε > 0`,
there exists `N ≥ 1` such that `|F_n(t) - F(t)| < ε` uniformly for all `t : ℝ` and all `n ≥ N`. -/
theorem exists_nat_uniform_bound_normalizedCoverageCdf {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_compact : IsCompact X) (hX_conv : Convex ℝ X)
    (hX_vol : volume.real X = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ 1, ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ t : ℝ,
      |normalizedCoverageCdf X n t -
        cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1) t| < ε := by
  have hunif := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_normalizedCoverageCdf hd hX_compact hX_conv hX_vol) ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hunif
  refine ⟨(N₀ : ℕ), N₀.pos, fun n _ hn t ↦ ?_⟩
  let n_pos : ℕ+ := ⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hle : N₀ ≤ n_pos := hn
  have hdist := hN₀ n_pos hle t
  rwa [Real.dist_eq, abs_sub_comm] at hdist

/-- Asymptotic weak-covering radius `r_{n, 1 - γ} = n^{-1 / d} * V_d^{-1 / d} * t_{1 - γ}`
(`\label{normalised_radius}`), expressed via the Weibull `(1 - γ)`-quantile. -/
noncomputable def asymptoticRadius (d n : ℕ) (γ : ℝ) : ℝ :=
  (n : ℝ) ^ (-(1 : ℝ) / d) * (EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) *
    (TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ)

theorem asymptoticRadius_def (d n : ℕ) (γ : ℝ) :
    asymptoticRadius d n γ =
      (n : ℝ) ^ (-(1 : ℝ) / d) * (EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) *
        (TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ) := by
  rfl

/-- For `1 ≤ d` and `0 < γ < 1`, the `(1 - γ)`-quantile `t_{1 - γ}` of `weibullMeasure d 1`
satisfies `t_{1 - γ} ^ d = -ln γ` and `cdf (weibullMeasure d 1) t_{1 - γ} = 1 - γ`. -/
theorem cdf_weibullMeasure_quantile {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ((TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ)) ^ d = -Real.log γ ∧
      cdf (TauCeti.Probability.weibullMeasure (d : ℝ) 1)
        ((TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ)) = 1 - γ := by
  have hpos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  have hq_eq : (TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ) =
      (-Real.log γ) ^ ((1 : ℝ) / d) := by
    rw [TauCeti.Probability.quantile_weibullMeasure (by positivity : (0 : ℝ) < d) zero_lt_one
      (show 1 - γ ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩), sub_sub_cancel, one_mul]
  have hpow : ((TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ)) ^ d =
      -Real.log γ := by
    rw [hq_eq, ← Real.rpow_natCast _ d, ← Real.rpow_mul hpos.le,
      div_mul_cancel₀ 1 hd_ne, Real.rpow_one]
  refine ⟨hpow, ?_⟩
  have hnonneg : 0 ≤ (TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ) := by
    rw [hq_eq]
    exact Real.rpow_nonneg hpos.le _
  rw [cdf_weibullMeasure_one_of_nonneg hd hnonneg, hpow, neg_neg, Real.exp_log hγ0]

/-- Equation `(3.4)` (`\label{n_gamma}`): `t_{1 - γ} ^ d / (ε ^ d * V_d)` coincides with the
asymptotic PRS sample complexity `n_γ^{as}`. -/
theorem quantile_weibullMeasure_pow_div_eq_asymptoticPrsThreshold {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ) :
    ((TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ)) ^ d /
        (ε ^ d * EuclideanSpace.unitBallVolume d) =
      asymptoticPrsThreshold d ε γ := by
  rw [(cdf_weibullMeasure_quantile hd hγ0 hγ1).1, asymptoticPrsThreshold_def]

/-- Equation `(3.5)` (`\label{normalised_radius}`): `r_{n, 1 - γ}` equals
`(n * V_d)^{-1 / d} * (-ln γ)^{1 / d}`. -/
theorem asymptoticRadius_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    asymptoticRadius d n γ =
      ((n : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d) *
        (-Real.log γ) ^ ((1 : ℝ) / d) := by
  rw [asymptoticRadius_def,
    TauCeti.Probability.quantile_weibullMeasure (by positivity : (0 : ℝ) < d) zero_lt_one
      (show 1 - γ ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩),
    sub_sub_cancel, one_mul,
    Real.mul_rpow (Nat.cast_nonneg n) (EuclideanSpace.unitBallVolume_pos d).le]

/-- At the asymptotic radius `r_{n, 1 - γ}`, the expected covered volume of a unit-volume compact
convex domain `X` under `n` uniform random centers converges to `1 - γ` as `n → ∞`. -/
theorem tendsto_expectedCoverage_asymptoticRadius {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_compact : IsCompact X) (hX_conv : Convex ℝ X)
    (hX_vol : volume.real X = 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n : ℕ+ ↦
      expectedCoverage (lebesgueUniformOn X) (lebesgueUniformOn X) (n : ℕ)
        (asymptoticRadius d (n : ℕ) γ))
      atTop (nhds (1 - γ)) := by
  have heq : ∀ n : ℕ+,
      expectedCoverage (lebesgueUniformOn X) (lebesgueUniformOn X) (n : ℕ)
        (asymptoticRadius d (n : ℕ) γ) =
        normalizedCoverageCdf X (n : ℕ)
          ((TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ)) := by
    intro n
    rw [normalizedCoverageCdf_def, asymptoticRadius_def,
      Real.mul_rpow (Nat.cast_nonneg (n : ℕ)) (EuclideanSpace.unitBallVolume_pos d).le]
  have hlim := tendsto_normalizedCoverageCdf_pointwise hd hX_compact hX_conv hX_vol
    ((TauCeti.Probability.weibullMeasure (d : ℝ) 1).quantile (1 - γ))
  rw [(cdf_weibullMeasure_quantile hd hγ0 hγ1).2] at hlim
  exact hlim.congr fun n ↦ (heq n).symm

end Papers.arxiv_2208_11542
