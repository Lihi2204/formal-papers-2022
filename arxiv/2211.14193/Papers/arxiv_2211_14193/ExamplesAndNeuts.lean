module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.Defs
public import Papers.arxiv_2211_14193.Recurrence
public import Papers.arxiv_2211_14193.Transience
public import Papers.arxiv_2211_14193.PositiveRecurrence
public import Papers.arxiv_2211_14193.NeutsModel
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration

/-!
# Section 2 Log-Pareto Phase Transition Example and Section 5 Neuts' Model Coupling

This module formalizes Section 2 ("An example", `main.tex:113-139`) and Section 5
("Neuts' model", `main.tex:584-616`, together with the Section 3 summary `main.tex:144-151`)
of Fontes, Machado, and Schinazi (`arXiv:2211.14193v2`).

## Main definitions and results

* `Papers.arxiv_2211_14193.logParetoWeight`, `Papers.arxiv_2211_14193.logParetoConst`,
  `Papers.arxiv_2211_14193.logParetoMeasure`: the log-Pareto influx distribution
  `P(Z = k) = C / (k (ln k)^{a+1})` for `k ≥ 2` and `a > 0` (`main.tex:116-117`).
* `Papers.arxiv_2211_14193.tendsto_logPareto_tail_ratio`: the integral-comparison asymptotic
  `lim_{t → ∞} (t P(ln Z > t)) / (C / (a t^{a-1})) = 1` (`main.tex:130-131`).
* `Papers.arxiv_2211_14193.tendsto_logPareto_tail_of_one_lt`,
  `Papers.arxiv_2211_14193.integrable_log_logParetoMeasure_of_one_lt`,
  `Papers.arxiv_2211_14193.tendsto_logPareto_tail_of_lt_one`,
  `Papers.arxiv_2211_14193.not_integrable_log_logParetoMeasure_of_lt_one`,
  `Papers.arxiv_2211_14193.tendsto_logPareto_tail_one`,
  `Papers.arxiv_2211_14193.not_integrable_log_logParetoMeasure_one`: the three asymptotic and
  log-moment regimes `a > 1`, `0 < a < 1`, and `a = 1` (`main.tex:120-135`).
* `Papers.arxiv_2211_14193.criticalBeta`, `Papers.arxiv_2211_14193.lt_criticalBeta_iff`,
  `Papers.arxiv_2211_14193.criticalBeta_lt_iff`: the critical survival probability
  `β_c = exp(-C) ∈ (0, 1)` at `a = 1` and its threshold characterizations (`main.tex:136-138`).
* `logParetoEnvMeasure`,
  `isPositiveRecurrent_catastropheKernel_logPareto_of_one_lt`,
  `isTransient_catastropheKernel_logPareto_of_lt_one`,
  `not_isPositiveRecurrent_catastropheKernel_logPareto_one`,
  `isRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta`,
  `isNullRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta`,
  `isTransient_catastropheKernel_logPareto_one_of_criticalBeta_lt`,
  `not_isNullRecurrent_catastropheKernel_logPareto_one_of_criticalBeta_lt`,
  `exists_beta_gt_criticalBeta_isTransient_catastropheKernel_logPareto_one`:
  the Section 2 joint environment-influx law and Markov chain phase-transition classification
  on `catastropheKernel (logParetoEnvMeasure β a)` (`main.tex:115-124`, `132-138`).
* `Papers.arxiv_2211_14193.neutsRenewalTime`, `Papers.arxiv_2211_14193.neutsProcessY`,
  `Papers.arxiv_2211_14193.neutsEmbeddedX`, `Papers.arxiv_2211_14193.neutsCompoundZ`,
  `Papers.arxiv_2211_14193.neutsEmbeddedX_succ`: the Section 5 generalized Neuts catastrophe
  process `(Y_n)`, renewal times `T_k = ∑_{i=1}^k G_i`, embedded chain `X'_n = Y_{T_n - 1}`,
  compound influx `Z'_n = ∑_{k = T_{n-1} + 1}^{T_n - 1} Z_k`, and the embedded catastrophe
  recursion (`main.tex:588-609`).
* `Papers.arxiv_2211_14193.integrable_log_compoundSum_iff`: equivalence of finite logarithmic
  moments `E[ln Z'] < ∞ ↔ E[ln Z_1] < ∞` for compound sums (`main.tex:150`, `main.tex:612-615`).
* `Papers.arxiv_2211_14193.tendsto_compoundSum_logTail_of_tendsto`: exact scaling law
  `lim_{t → ∞} t P(ln Z' > t) = E[G'] · c` for the logarithmic tail of compound sums.
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### Section 2: Log-Pareto influx distribution and integral comparison (`main.tex:113-139`) -/

/-- The continuous log-Pareto density function `x ↦ 1 / (x * (ln x)^{a+1})` on `ℝ`. -/
private noncomputable def logParetoRealFun (a : ℝ) (x : ℝ) : ℝ :=
  1 / (x * (Real.log x) ^ (a + 1))

/-- The antiderivative `x ↦ - (1 / (a * (ln x)^a))` of `logParetoRealFun a` on `(1, ∞)`. -/
private noncomputable def logParetoPrimitive (a : ℝ) (x : ℝ) : ℝ :=
  -(a⁻¹ * (Real.log x) ^ (-a))

private lemma logParetoRealFun_nonneg (a : ℝ) {x : ℝ} (hx : 1 < x) :
    0 ≤ logParetoRealFun a x := by
  unfold logParetoRealFun
  have hlog : 0 < Real.log x := Real.log_pos hx
  positivity

private lemma antitoneOn_logParetoRealFun {a : ℝ} (ha : 0 ≤ a) :
    AntitoneOn (logParetoRealFun a) (Ici (2 : ℝ)) := by
  intro x hx y hy hxy
  unfold logParetoRealFun
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hy1 : 1 < y := lt_of_lt_of_le one_lt_two hy
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hrpow : (Real.log x) ^ (a + 1) ≤ (Real.log y) ^ (a + 1) :=
    Real.rpow_le_rpow hlogx.le hlog_le (by linarith)
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul hxy hrpow (by positivity) (by positivity)

private lemma hasDerivAt_logParetoPrimitive {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logParetoPrimitive a) (logParetoRealFun a x) x := by
  unfold logParetoPrimitive logParetoRealFun
  have hx0 : x ≠ 0 := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (-a))
      (x⁻¹ * (-a) * (Real.log x) ^ (-a - 1)) x :=
    h1.rpow_const (Or.inl hlog.ne')
  have h3 : HasDerivAt (fun u : ℝ ↦ -(a⁻¹ * (Real.log u) ^ (-a)))
      (-(a⁻¹ * (x⁻¹ * (-a) * (Real.log x) ^ (-a - 1)))) x :=
    (h2.const_mul a⁻¹).neg
  convert h3 using 1
  have ha0 : a ≠ 0 := ha.ne'
  have hpow : (Real.log x) ^ (-a - 1) = ((Real.log x) ^ (a + 1))⁻¹ := by
    have : -a - 1 = -(a + 1) := by ring
    rw [this, Real.rpow_neg hlog.le]
  rw [hpow]
  field_simp

private lemma tendsto_logParetoPrimitive_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (logParetoPrimitive a) atTop (𝓝 0) := by
  unfold logParetoPrimitive
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp Real.tendsto_log_atTop
  simpa using (h1.const_mul a⁻¹).neg

private lemma integrableOn_logParetoRealFun_Ioi {a : ℝ} (ha : 0 < a) {A : ℝ} (hA : 1 < A) :
    IntegrableOn (logParetoRealFun a) (Ioi A) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx ↦ hasDerivAt_logParetoPrimitive ha (lt_of_lt_of_le hA hx))
    (fun x hx ↦ logParetoRealFun_nonneg a (lt_trans hA hx))
    (tendsto_logParetoPrimitive_atTop ha)

private lemma integral_logParetoRealFun_Ioi {a : ℝ} (ha : 0 < a) {A : ℝ} (hA : 1 < A) :
    ∫ x in Ioi A, logParetoRealFun a x = 1 / (a * (Real.log A) ^ a) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx ↦ hasDerivAt_logParetoPrimitive ha (lt_of_lt_of_le hA hx))
    (fun x hx ↦ logParetoRealFun_nonneg a (lt_trans hA hx))
    (tendsto_logParetoPrimitive_atTop ha)
  rw [h]
  unfold logParetoPrimitive
  have hlog : 0 < Real.log A := Real.log_pos hA
  rw [zero_sub, neg_neg, Real.rpow_neg hlog.le]
  ring

private lemma summable_logParetoRealFun {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ logParetoRealFun a (n : ℝ)) := by
  refine (antitoneOn_logParetoRealFun ha.le).summable_of_integrableOn_Ioi
    (integrableOn_logParetoRealFun_Ioi ha one_lt_two) ?_
  intro t ht
  exact logParetoRealFun_nonneg a (lt_trans one_lt_two ht)

/-- Unnormalized log-Pareto weight `1 / (k (ln k)^{a+1})` for `k ≥ 2` and `0` for `k < 2`
(`main.tex:116-117`). -/
noncomputable def logParetoWeight (a : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k then 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ (a + 1)) else 0

/-- Definitional unfolding of `logParetoWeight`. -/
theorem logParetoWeight_def (a : ℝ) (k : ℕ) :
    logParetoWeight a k =
      if 2 ≤ k then 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ (a + 1)) else 0 := by rfl

/-- Evaluation of `logParetoWeight a k` for `2 ≤ k`. -/
theorem logParetoWeight_of_ge (a : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    logParetoWeight a k = 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ (a + 1)) := by
  simp [logParetoWeight_def, hk]

/-- Evaluation of `logParetoWeight a k` for `k < 2`. -/
theorem logParetoWeight_of_lt (a : ℝ) {k : ℕ} (hk : k < 2) :
    logParetoWeight a k = 0 := by
  simp [logParetoWeight_def, not_le.mpr hk]

/-- The weights `logParetoWeight a k` are nonnegative for all `a : ℝ` and `k : ℕ`. -/
theorem logParetoWeight_nonneg (a : ℝ) (k : ℕ) : 0 ≤ logParetoWeight a k := by
  rw [logParetoWeight_def]
  split_ifs with hk
  · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact logParetoRealFun_nonneg a hk1
  · exact le_rfl

/-- For `k ≥ 2`, `logParetoWeight a k` is strictly positive. -/
theorem logParetoWeight_pos (a : ℝ) {k : ℕ} (hk : 2 ≤ k) : 0 < logParetoWeight a k := by
  rw [logParetoWeight_of_ge a hk]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  positivity

/-- For `a > 0`, the log-Pareto weight series `∑_{k ≥ 2} 1 / (k (ln k)^{a+1})` is summable
(`main.tex:116-117`). -/
theorem summable_logParetoWeight {a : ℝ} (ha : 0 < a) :
    Summable (logParetoWeight a) := by
  rw [← summable_nat_add_iff 2]
  refine ((summable_nat_add_iff 2).mpr (summable_logParetoRealFun ha)).congr fun n ↦ ?_
  have hn2 : 2 ≤ n + 2 := Nat.le_add_left 2 n
  rw [logParetoWeight_of_ge a hn2, logParetoRealFun]

/-- For `a > 0`, the total log-Pareto weight `∑' k, logParetoWeight a k` is strictly positive. -/
theorem tsum_logParetoWeight_pos {a : ℝ} (ha : 0 < a) :
    0 < ∑' k : ℕ, logParetoWeight a k :=
  (summable_logParetoWeight ha).tsum_pos (logParetoWeight_nonneg a) 2
    (logParetoWeight_pos a le_rfl)

/-- The normalizing constant `C = (∑_{k ≥ 2} 1 / (k (ln k)^{a+1}))⁻¹` of the log-Pareto
distribution (`main.tex:116-117`). -/
noncomputable def logParetoConst (a : ℝ) : ℝ :=
  (∑' k : ℕ, logParetoWeight a k)⁻¹

/-- Definitional unfolding of `logParetoConst`. -/
theorem logParetoConst_def (a : ℝ) :
    logParetoConst a = (∑' k : ℕ, logParetoWeight a k)⁻¹ := by rfl

/-- For `a > 0`, `logParetoConst a > 0` (`C > 0`, `main.tex:117`). -/
theorem logParetoConst_pos {a : ℝ} (ha : 0 < a) : 0 < logParetoConst a :=
  inv_pos.mpr (tsum_logParetoWeight_pos ha)

/-- Normalization identity `C * ∑' k, logParetoWeight a k = 1` for `a > 0`. -/
theorem logParetoConst_mul_tsum {a : ℝ} (ha : 0 < a) :
    logParetoConst a * ∑' k : ℕ, logParetoWeight a k = 1 :=
  inv_mul_cancel₀ (tsum_logParetoWeight_pos ha).ne'

/-- The log-Pareto probability measure on `ℕ` with `P(Z = k) = C / (k (ln k)^{a+1})` for `k ≥ 2`
(`main.tex:116-117`). -/
noncomputable def logParetoMeasure (a : ℝ) : Measure ℕ :=
  Measure.count.withDensity
    (fun k : ℕ ↦ ENNReal.ofReal (logParetoConst a * logParetoWeight a k))

/-- Definitional unfolding of `logParetoMeasure`. -/
theorem logParetoMeasure_def (a : ℝ) :
    logParetoMeasure a =
      Measure.count.withDensity
        (fun k : ℕ ↦ ENNReal.ofReal (logParetoConst a * logParetoWeight a k)) := by rfl

/-- Evaluation of `logParetoMeasure a` on a set `s : Set ℕ`. -/
theorem logParetoMeasure_apply {a : ℝ} (ha : 0 < a) (s : Set ℕ) :
    logParetoMeasure a s =
      ENNReal.ofReal (logParetoConst a * ∑' k : ℕ, s.indicator (logParetoWeight a) k) := by
  have hC : 0 ≤ logParetoConst a := (logParetoConst_pos ha).le
  have hsum : Summable (fun k : ℕ ↦ logParetoConst a * s.indicator (logParetoWeight a) k) :=
    ((summable_logParetoWeight ha).indicator s).mul_left (logParetoConst a)
  rw [logParetoMeasure_def, withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count]
  have hind : (fun k : ℕ ↦ s.indicator
      (fun j : ℕ ↦ ENNReal.ofReal (logParetoConst a * logParetoWeight a j)) k) =
      fun k : ℕ ↦ ENNReal.ofReal (logParetoConst a * s.indicator (logParetoWeight a) k) := by
    ext k
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hind, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg hC (indicator_nonneg (fun j _ ↦ logParetoWeight_nonneg a j) k)) hsum,
    tsum_mul_left]

/-- Real-valued measure `(logParetoMeasure a).real s` for `a > 0`. -/
theorem logParetoMeasure_real_apply {a : ℝ} (ha : 0 < a) (s : Set ℕ) :
    (logParetoMeasure a).real s =
      logParetoConst a * ∑' k : ℕ, s.indicator (logParetoWeight a) k := by
  rw [Measure.real, logParetoMeasure_apply ha s, ENNReal.toReal_ofReal]
  exact mul_nonneg (logParetoConst_pos ha).le
    (tsum_nonneg fun k ↦ indicator_nonneg (fun j _ ↦ logParetoWeight_nonneg a j) k)

/-- Point mass formula `(logParetoMeasure a).real {k} = C * logParetoWeight a k`. -/
theorem logParetoMeasure_real_singleton {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (logParetoMeasure a).real {k} = logParetoConst a * logParetoWeight a k := by
  rw [logParetoMeasure_real_apply ha {k}, tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

/-- For `k ≥ 2`, `(logParetoMeasure a).real {k} = C / (k * (ln k)^{a+1})` (`main.tex:116`). -/
theorem logParetoMeasure_real_singleton_of_ge {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    (logParetoMeasure a).real {k} =
      logParetoConst a / ((k : ℝ) * (Real.log (k : ℝ)) ^ (a + 1)) := by
  rw [logParetoMeasure_real_singleton ha k, logParetoWeight_of_ge a hk, mul_one_div]

/-- For `a > 0`, `logParetoMeasure a` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_logParetoMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (logParetoMeasure a) := by
  constructor
  rw [logParetoMeasure_apply ha Set.univ, Set.indicator_univ, logParetoConst_mul_tsum ha,
    ENNReal.ofReal_one]

/-! ### Integral comparison and tail asymptotics (`main.tex:130-139`) -/

private lemma tsum_indicator_Ici_logParetoWeight {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    ∑' k : ℕ, {k : ℕ | N ≤ k}.indicator (logParetoWeight a) k =
      ∑' n : ℕ, logParetoRealFun a ((n + N : ℕ) : ℝ) := by
  have hsum := ((summable_logParetoWeight ha).indicator {k : ℕ | N ≤ k}).sum_add_tsum_nat_add N
  have hfin : ∑ i ∈ Finset.range N, {k : ℕ | N ≤ k}.indicator (logParetoWeight a) i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : ¬ (N ≤ i) := not_le.mpr (Finset.mem_range.mp hi)
    simp [Set.indicator_of_notMem, hiN]
  rw [← hsum, hfin, zero_add]
  refine tsum_congr fun n ↦ ?_
  have hnN : N ≤ n + N := Nat.le_add_left N n
  have hn2 : 2 ≤ n + N := le_trans hN hnN
  simp [Set.indicator_of_mem, hnN, logParetoWeight_of_ge a hn2, logParetoRealFun]

private lemma logPareto_tail_sum_bounds {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    1 / (a * (Real.log (N : ℝ)) ^ a) ≤
        ∑' k : ℕ, {k : ℕ | N ≤ k}.indicator (logParetoWeight a) k ∧
      ∑' k : ℕ, {k : ℕ | N ≤ k}.indicator (logParetoWeight a) k ≤
        1 / (a * (Real.log (N : ℝ)) ^ a) + 1 / ((N : ℝ) * (Real.log (N : ℝ)) ^ (a + 1)) := by
  rw [tsum_indicator_Ici_logParetoWeight ha hN]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hanti : AntitoneOn (logParetoRealFun a) (Ici (N : ℝ)) :=
    (antitoneOn_logParetoRealFun ha.le).mono (Ici_subset_Ici.mpr hN2)
  have hint : IntegrableOn (logParetoRealFun a) (Ioi (N : ℝ)) :=
    integrableOn_logParetoRealFun_Ioi ha hN1
  have hnonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ logParetoRealFun a t :=
    fun t ht ↦ logParetoRealFun_nonneg a (lt_trans hN1 ht)
  constructor
  · rw [← integral_logParetoRealFun_Ioi ha hN1]
    exact hanti.integral_le_tsum_comp_add N (summable_logParetoRealFun ha) hnonneg
  · have hsplit := ((summable_logParetoRealFun ha).comp_injective
      (add_left_injective N)).tsum_eq_zero_add
    have hle := hanti.tsum_comp_add_le_integral N hint hnonneg
    rw [integral_logParetoRealFun_Ioi ha hN1] at hle
    have hsplit' : ∑' n : ℕ, logParetoRealFun a ((n + N : ℕ) : ℝ) =
        (∑' n : ℕ, logParetoRealFun a ((n + N + 1 : ℕ) : ℝ)) + logParetoRealFun a (N : ℝ) := by
      rw [add_comm]
      simpa [add_assoc, add_comm, add_left_comm] using hsplit
    rw [hsplit']
    exact add_le_add_left hle (logParetoRealFun a (N : ℝ))

private lemma log_tail_set_eq_Ici {t : ℝ} (ht : 1 ≤ t) :
    {k : ℕ | t < Real.log (k : ℝ)} = {k : ℕ | ⌊Real.exp t⌋₊ + 1 ≤ k} := by
  ext k
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    have hk0 : (0 : ℝ) < (k : ℝ) := by
      by_contra hle
      push Not at hle
      have hk_eq : k = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg k)
      subst hk_eq
      simp at h
      linarith
    have hexp : Real.exp t < (k : ℝ) := by
      simpa [Real.exp_log hk0] using Real.exp_lt_exp.mpr h
    exact (Nat.floor_lt (Real.exp_pos t).le).mpr hexp
  · intro hk
    have hexp : Real.exp t < (k : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one (Real.exp t)) (by exact_mod_cast hk)
    have hk0 : 0 < Real.exp t := Real.exp_pos t
    simpa [Real.log_exp] using Real.log_lt_log hk0 hexp

private lemma tendsto_div_log_floor_exp :
    Tendsto (fun t : ℝ ↦ t / Real.log ((⌊Real.exp t⌋₊ + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ ↦ t / (t + 1)) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Tendsto (fun t : ℝ ↦ (1 + t⁻¹)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) := by
      refine Tendsto.inv₀ (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by norm_num)
    rw [add_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    set N : ℕ := ⌊Real.exp t⌋₊ + 1
    have hexp_lt : Real.exp t < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (Real.exp t)
    have hlog_gt : t < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos t) hexp_lt
    have hexp_le : (N : ℝ) ≤ Real.exp (t + 1) := by
      have hfloor : (⌊Real.exp t⌋₊ : ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos t).le
      have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (by linarith)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      calc
        (N : ℝ) = (⌊Real.exp t⌋₊ : ℝ) + 1 := by simp [N]
        _ ≤ Real.exp t + 1 := by linarith
        _ ≤ Real.exp t + Real.exp t := by linarith
        _ = Real.exp t * 2 := by ring
        _ ≤ Real.exp t * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
        _ = Real.exp (t + 1) := (Real.exp_add t 1).symm
    have hlog_le : Real.log (N : ℝ) ≤ t + 1 := by
      have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos t) hexp_lt
      simpa [Real.log_exp] using Real.log_le_log hN0 hexp_le
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    set N : ℕ := ⌊Real.exp t⌋₊ + 1
    have hexp_lt : Real.exp t < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (Real.exp t)
    have hlog_gt : t < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos t) hexp_lt
    exact div_le_one_of_le₀ hlog_gt.le (by linarith)

/-- Integral comparison asymptotic (`main.tex:130-131`): for `a > 0`,
`lim_{t → ∞} (t * P(ln Z > t)) / (C / (a * t^{a-1})) = 1`. -/
theorem tendsto_logPareto_tail_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦
      (t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)}) /
        (logParetoConst a / (a * t ^ (a - 1))))
      atTop (𝓝 1) := by
  let L : ℝ → ℝ := fun t ↦ (t / Real.log ((⌊Real.exp t⌋₊ + 1 : ℕ) : ℝ)) ^ a
  have hL : Tendsto L atTop (𝓝 1) := by
    have h1 := (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at h1
    exact h1.comp tendsto_div_log_floor_exp
  have herr : Tendsto (fun t : ℝ ↦ a * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul a
  have hboth : ∀ᶠ t in atTop,
      L t ≤ (t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)}) /
          (logParetoConst a / (a * t ^ (a - 1))) ∧
        (t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)}) /
          (logParetoConst a / (a * t ^ (a - 1))) ≤ L t + a * t⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    set N : ℕ := ⌊Real.exp t⌋₊ + 1
    have hN2 : 2 ≤ N := by
      have h2 : (1 : ℝ) < Real.exp t := Real.one_lt_exp_iff.mpr (by linarith)
      have hfloor : 1 ≤ ⌊Real.exp t⌋₊ := (Nat.one_le_floor_iff (Real.exp t)).mpr h2.le
      omega
    rw [log_tail_set_eq_Ici ht, logParetoMeasure_real_apply ha]
    have hb := logPareto_tail_sum_bounds ha hN2
    have hC : 0 < logParetoConst a := logParetoConst_pos ha
    have hexp_lt : Real.exp t < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (Real.exp t)
    have hlog_gt : t < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos t) hexp_lt
    have hlog : 0 < Real.log (N : ℝ) := by linarith
    have ht0 : 0 < t := by linarith
    have hden : 0 < logParetoConst a / (a * t ^ (a - 1)) := by positivity
    have hta : t * t ^ (a - 1) = t ^ a := by
      rw [mul_comm, ← Real.rpow_add_one ht0.ne' (a - 1), sub_add_cancel]
    have hC0 : logParetoConst a ≠ 0 := hC.ne'
    have ha0 : a ≠ 0 := ha.ne'
    have hloga0 : (Real.log (N : ℝ)) ^ a ≠ 0 := (Real.rpow_pos_of_pos hlog a).ne'
    have hta1 : t ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos ht0 (a - 1)).ne'
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hlog0 : Real.log (N : ℝ) ≠ 0 := hlog.ne'
    constructor
    · have hrew : (t * (logParetoConst a * (1 / (a * (Real.log (N : ℝ)) ^ a)))) /
          (logParetoConst a / (a * t ^ (a - 1))) = L t := by
        dsimp [L]
        rw [Real.div_rpow ht0.le hlog.le, ← hta]
        field_simp
      rw [← hrew]
      refine div_le_div_of_nonneg_right ?_ hden.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.1 hC.le) ht0.le
    · have hrew : (t * (logParetoConst a *
          (1 / (a * (Real.log (N : ℝ)) ^ a) + 1 / ((N : ℝ) * (Real.log (N : ℝ)) ^ (a + 1))))) /
          (logParetoConst a / (a * t ^ (a - 1))) =
          L t + a * L t / ((N : ℝ) * Real.log (N : ℝ)) := by
        dsimp [L]
        rw [Real.div_rpow ht0.le hlog.le, Real.rpow_add_one hlog0 a, ← hta]
        field_simp
      have hstep1 : (t * (logParetoConst a *
          ∑' k : ℕ, {k : ℕ | N ≤ k}.indicator (logParetoWeight a) k)) /
          (logParetoConst a / (a * t ^ (a - 1))) ≤
          L t + a * L t / ((N : ℝ) * Real.log (N : ℝ)) := by
        rw [← hrew]
        refine div_le_div_of_nonneg_right ?_ hden.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.2 hC.le) ht0.le
      refine hstep1.trans (add_le_add_right ?_ (L t))
      have hL_le_one : L t ≤ 1 :=
        Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hlog_gt.le hlog.le) ha.le
      have hN_ge_t : t ≤ (N : ℝ) := by
        have : t ≤ Real.exp t := le_trans (by linarith) (Real.add_one_le_exp t)
        linarith
      have hprod_ge : t ≤ (N : ℝ) * Real.log (N : ℝ) := by
        calc
          t = t * 1 := by ring
          _ ≤ (N : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul hN_ge_t (by linarith) zero_le_one (by positivity)
      calc
        a * L t / ((N : ℝ) * Real.log (N : ℝ))
          ≤ (a * 1) / ((N : ℝ) * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_one ha.le) (by positivity)
        _ ≤ a / t := by rw [mul_one]; exact div_le_div_of_nonneg_left ha.le ht0 hprod_ge
        _ = a * t⁻¹ := div_eq_mul_inv a t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL (by simpa using hL.add herr)
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

/-- In the regime `a > 1`, `lim_{t → ∞} t * P(ln Z > t) = 0`
(`main.tex:120`, `main.tex:131-132`). -/
theorem tendsto_logPareto_tail_of_one_lt {a : ℝ} (ha : 1 < a) :
    Tendsto (fun t : ℝ ↦
      t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)})
      atTop (𝓝 0) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hrat := tendsto_logPareto_tail_ratio ha0
  have hden : Tendsto (fun t : ℝ ↦ logParetoConst a / (a * t ^ (a - 1))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ (t ^ (a - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (sub_pos.mpr ha))
    have hmul := hpow.const_mul (logParetoConst a / a)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    ring
  have hprod := hrat.mul hden
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hC : 0 < logParetoConst a := logParetoConst_pos ha0
  have hden_ne : logParetoConst a / (a * t ^ (a - 1)) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hden_ne

/-- In the regime `a > 1`, `E[ln Z] < +∞` under `logParetoMeasure a` (`main.tex:120`). -/
theorem integrable_log_logParetoMeasure_of_one_lt {a : ℝ} (ha : 1 < a) :
    Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (logParetoMeasure a) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  rw [logParetoMeasure_def, integrable_withDensity_iff measurable_from_top
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integrable_count_iff]
  have hsum : Summable (fun k : ℕ ↦ logParetoConst a * logParetoWeight (a - 1) k) :=
    (summable_logParetoWeight ha1).mul_left (logParetoConst a)
  refine hsum.congr fun k ↦ ?_
  have hC : 0 ≤ logParetoConst a := (logParetoConst_pos ha0).le
  have hw : 0 ≤ logParetoWeight a k := logParetoWeight_nonneg a k
  rw [ENNReal.toReal_ofReal (mul_nonneg hC hw)]
  by_cases hk : 2 ≤ k
  · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    rw [Real.norm_of_nonneg (mul_nonneg hlog.le (mul_nonneg hC hw)),
      logParetoWeight_of_ge (a - 1) hk, logParetoWeight_of_ge a hk]
    have hpow : (Real.log (k : ℝ)) ^ (a + 1) =
        (Real.log (k : ℝ)) ^ (a - 1 + 1) * Real.log (k : ℝ) := by
      rw [sub_add_cancel, Real.rpow_add_one hlog.ne' a]
    rw [hpow]
    have hlog0 : Real.log (k : ℝ) ≠ 0 := hlog.ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hpow0 : (Real.log (k : ℝ)) ^ a ≠ 0 := (Real.rpow_pos_of_pos hlog a).ne'
    rw [sub_add_cancel]
    field_simp
  · have hklt : k < 2 := not_le.mp hk
    simp [logParetoWeight_of_lt _ hklt]

/-- In the regime `0 < a < 1`, `lim_{t → ∞} t * P(ln Z > t) = +∞`
(`main.tex:121`, `main.tex:131-132`). -/
theorem tendsto_logPareto_tail_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun t : ℝ ↦
      t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)})
      atTop atTop := by
  have hrat := tendsto_logPareto_tail_ratio ha0
  have hden : Tendsto (fun t : ℝ ↦ logParetoConst a / (a * t ^ (a - 1))) atTop atTop := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (1 - a)) atTop atTop :=
      tendsto_rpow_atTop (sub_pos.mpr ha1)
    have hC : 0 < logParetoConst a / a := div_pos (logParetoConst_pos ha0) ha0
    refine (Tendsto.const_mul_atTop hC hpow).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hneg : t ^ (1 - a) = (t ^ (a - 1))⁻¹ := by
      have : 1 - a = -(a - 1) := by ring
      rw [this, Real.rpow_neg ht.le]
    rw [hneg]
    ring
  refine (Tendsto.pos_mul_atTop zero_lt_one hrat hden).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hC : 0 < logParetoConst a := logParetoConst_pos ha0
  have hden_ne : logParetoConst a / (a * t ^ (a - 1)) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hden_ne

/-- At the critical parameter `a = 1`, `lim_{t → ∞} t * P(ln Z > t) = C` (`main.tex:135`). -/
theorem tendsto_logPareto_tail_one :
    Tendsto (fun t : ℝ ↦
      t * (logParetoMeasure 1).real {k : ℕ | t < Real.log (k : ℝ)})
      atTop (𝓝 (logParetoConst 1)) := by
  have hrat := tendsto_logPareto_tail_ratio zero_lt_one
  have hmul := hrat.mul_const (logParetoConst 1)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  simp [sub_self, Real.rpow_zero, div_one,
    div_mul_cancel₀ _ (logParetoConst_pos zero_lt_one).ne']

private lemma tendsto_tail_zero_of_integrable_log {a : ℝ} (ha : 0 < a)
    (hint : Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (logParetoMeasure a)) :
    Tendsto (fun t : ℝ ↦
      t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)})
      atTop (𝓝 0) := by
  have hC : 0 ≤ logParetoConst a := (logParetoConst_pos ha).le
  rw [logParetoMeasure_def, integrable_withDensity_iff measurable_from_top
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integrable_count_iff] at hint
  let g : ℕ → ℝ := fun k ↦ Real.log (k : ℝ) * (logParetoConst a * logParetoWeight a k)
  have hg_nonneg (k : ℕ) : 0 ≤ g k :=
    mul_nonneg (Real.log_natCast_nonneg k) (mul_nonneg hC (logParetoWeight_nonneg a k))
  have hsum : Summable g := by
    refine hint.congr fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (logParetoWeight_nonneg a k)),
      Real.norm_of_nonneg (hg_nonneg k)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, g (n + N)) atTop (𝓝 0) := by
    have h := hsum.tendsto_sum_tsum_nat
    have hsub : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, g k) - ∑ i ∈ Finset.range N, g i)
        atTop (𝓝 ((∑' k : ℕ, g k) - ∑' k : ℕ, g k)) :=
      tendsto_const_nhds.sub h
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rcases (Metric.tendsto_atTop.mp htail) ε hε with ⟨N, hN⟩
  refine ⟨max 1 (Real.log (N : ℝ)), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_of_max_le_left ht
  have htN : Real.log (N : ℝ) ≤ t := le_of_max_le_right ht
  have hnonneg : 0 ≤ t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)} :=
    mul_nonneg (by linarith) ENNReal.toReal_nonneg
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnonneg]
  rw [logParetoMeasure_real_apply ha, ← mul_assoc, mul_comm t (logParetoConst a), mul_assoc,
    ← tsum_mul_left, ← tsum_mul_left]
  have hle : (∑' k : ℕ, logParetoConst a * (t *
      {k : ℕ | t < Real.log (k : ℝ)}.indicator (logParetoWeight a) k)) ≤
      ∑' k : ℕ, {k : ℕ | N ≤ k}.indicator g k := by
    refine Summable.tsum_le_tsum ?_ ?_ (hsum.indicator {k : ℕ | N ≤ k})
    · intro k
      by_cases htk : k ∈ {k : ℕ | t < Real.log (k : ℝ)}
      · have htk' : t < Real.log (k : ℝ) := htk
        have hkN : k ∈ {k : ℕ | N ≤ k} := by
          change N ≤ k
          by_contra hlt
          push Not at hlt
          have hlog_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) := by
            rcases eq_or_ne k 0 with rfl | hk0
            · simpa using Real.log_natCast_nonneg N
            · exact Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
          linarith
        rw [Set.indicator_of_mem htk, Set.indicator_of_mem hkN]
        dsimp [g]
        calc
          logParetoConst a * (t * logParetoWeight a k)
            = t * (logParetoConst a * logParetoWeight a k) := by ring
          _ ≤ Real.log (k : ℝ) * (logParetoConst a * logParetoWeight a k) :=
            mul_le_mul_of_nonneg_right htk'.le (mul_nonneg hC (logParetoWeight_nonneg a k))
      · rw [Set.indicator_of_notMem htk, mul_zero, mul_zero]
        exact indicator_nonneg (fun j _ ↦ hg_nonneg j) k
    · exact (((summable_logParetoWeight ha).indicator _).mul_left t).mul_left (logParetoConst a)
  have hshift : (∑' k : ℕ, {k : ℕ | N ≤ k}.indicator g k) = ∑' n : ℕ, g (n + N) := by
    have hs := (hsum.indicator {k : ℕ | N ≤ k}).sum_add_tsum_nat_add N
    have hfin : ∑ i ∈ Finset.range N, {k : ℕ | N ≤ k}.indicator g i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiN : i ∉ {k : ℕ | N ≤ k} := not_le.mpr (Finset.mem_range.mp hi)
      exact Set.indicator_of_notMem hiN g
    rw [← hs, hfin, zero_add]
    refine tsum_congr fun n ↦ ?_
    have hnN : n + N ∈ {k : ℕ | N ≤ k} := Nat.le_add_left N n
    exact Set.indicator_of_mem hnN g
  have hN_lt := hN N le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun n ↦ hg_nonneg (n + N))] at hN_lt
  linarith

/-- At `a = 1`, `E[ln Z] = +∞` under `logParetoMeasure 1` (`main.tex:134`). -/
theorem not_integrable_log_logParetoMeasure_one :
    ¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (logParetoMeasure 1) := by
  intro hint
  have h0 := tendsto_tail_zero_of_integrable_log zero_lt_one hint
  have hC := tendsto_logPareto_tail_one
  have heq : logParetoConst 1 = 0 := tendsto_nhds_unique hC h0
  exact (logParetoConst_pos zero_lt_one).ne' heq

/-- In the regime `0 < a < 1`, `E[ln Z] = +∞` under `logParetoMeasure a` (`main.tex:121`). -/
theorem not_integrable_log_logParetoMeasure_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (logParetoMeasure a) := by
  intro hint
  have h0 := tendsto_tail_zero_of_integrable_log ha0 hint
  have htop := tendsto_logPareto_tail_of_lt_one ha0 ha1
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 h0

/-! ### Critical survival threshold `β_c = exp(-C)` at `a = 1` (`main.tex:122-124`, `136-138`) -/

/-- The critical survival probability `β_c = exp(-C)` for the `a = 1` log-Pareto example
(`main.tex:136`). -/
noncomputable def criticalBeta : ℝ :=
  Real.exp (-logParetoConst 1)

/-- Definitional unfolding of `criticalBeta`. -/
theorem criticalBeta_def : criticalBeta = Real.exp (-logParetoConst 1) := by rfl

/-- `criticalBeta > 0` (`main.tex:122`, `main.tex:136`). -/
theorem criticalBeta_pos : 0 < criticalBeta := by
  rw [criticalBeta_def]
  exact Real.exp_pos _

/-- `criticalBeta < 1` since `C = logParetoConst 1 > 0` (`main.tex:122`, `main.tex:136`). -/
theorem criticalBeta_lt_one : criticalBeta < 1 := by
  rw [criticalBeta_def, Real.exp_lt_one_iff, neg_lt_zero]
  exact logParetoConst_pos zero_lt_one

/-- `criticalBeta ∈ (0, 1)` (`main.tex:122`). -/
theorem criticalBeta_mem_Ioo : criticalBeta ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨criticalBeta_pos, criticalBeta_lt_one⟩

/-- For deterministic `β > 0` (so `μ = -ln β`), `β < β_c ↔ C < -ln β` (`C < μ`), which is the
Theorem 1 recurrence/null-recurrence threshold in the proof at `main.tex:137-138`. -/
theorem lt_criticalBeta_iff {β : ℝ} (hβ : 0 < β) :
    β < criticalBeta ↔ logParetoConst 1 < -Real.log β := by
  rw [criticalBeta_def, ← Real.log_lt_log_iff hβ (Real.exp_pos _), Real.log_exp, lt_neg]

/-- For deterministic `β > 0` (so `μ = -ln β`), `β_c < β ↔ -ln β < C` (`μ < C`), which is the
Theorem 2 transience threshold in the proof at `main.tex:138`. -/
theorem criticalBeta_lt_iff {β : ℝ} (hβ : 0 < β) :
    criticalBeta < β ↔ -Real.log β < logParetoConst 1 := by
  rw [criticalBeta_def, ← Real.log_lt_log_iff (Real.exp_pos _) hβ, Real.log_exp, neg_lt]

/-- Explicit witness (`README.md`, `## Formalization Notes`, `main.tex:123` vs `main.tex:137-138`):
there exists `β ∈ (criticalBeta, 1)` such that `μ = -ln β < C = logParetoConst 1` (the Theorem 2
transience regime, whereas the summary bullet at `main.tex:123` swaps `<` and `>`). -/
theorem exists_beta_gt_criticalBeta_neg_log_lt :
    ∃ β ∈ Set.Ioo criticalBeta 1,
      0 < -Real.log β ∧ -Real.log β < logParetoConst 1 ∧
        ¬ (logParetoConst 1 < -Real.log β) := by
  refine ⟨(criticalBeta + 1) / 2, ?_, ?_, ?_, ?_⟩
  · have hlt := criticalBeta_lt_one
    constructor <;> linarith
  · have hlt := criticalBeta_lt_one
    have hpos := criticalBeta_pos
    have h1 : (criticalBeta + 1) / 2 < 1 := by linarith
    have h0 : 0 < (criticalBeta + 1) / 2 := by linarith
    rw [neg_pos]
    exact Real.log_neg h0 h1
  · have hlt := criticalBeta_lt_one
    have hpos := criticalBeta_pos
    have h0 : 0 < (criticalBeta + 1) / 2 := by linarith
    exact (criticalBeta_lt_iff h0).mp (by linarith)
  · have hlt := criticalBeta_lt_one
    have hpos := criticalBeta_pos
    have h0 : 0 < (criticalBeta + 1) / 2 := by linarith
    have h := (criticalBeta_lt_iff h0).mp (by linarith)
    linarith

/-! ### Section 2: Markov chain phase-transition classification (`main.tex:115-124`, `132-138`) -/

section PhaseTransition

open TauCeti.Probability

/-- The Section 2 joint environment-influx law `δ_β ⊗ logParetoMeasure a` on `unitInterval × ℕ`,
corresponding to deterministic survival probability `β` and log-Pareto influx `Z` with parameter
`a > 0` (`main.tex:115-117`). -/
noncomputable def logParetoEnvMeasure (β : unitInterval) (a : ℝ) : Measure (unitInterval × ℕ) :=
  (Measure.dirac β).prod (logParetoMeasure a)

/-- Definitional unfolding of `logParetoEnvMeasure`. -/
theorem logParetoEnvMeasure_def (β : unitInterval) (a : ℝ) :
    logParetoEnvMeasure β a = (Measure.dirac β).prod (logParetoMeasure a) := by rfl

/-- For `a > 0`, `logParetoEnvMeasure β a` is a probability measure on `unitInterval × ℕ`. -/
theorem isProbabilityMeasure_logParetoEnvMeasure (β : unitInterval) {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (logParetoEnvMeasure β a) := by
  have := isProbabilityMeasure_logParetoMeasure ha
  rw [logParetoEnvMeasure_def]
  infer_instance

/-- For `a > 0`, `catastropheKernel (logParetoEnvMeasure β a)` is a Markov kernel. -/
theorem isMarkovKernel_catastropheKernel_logParetoEnvMeasure (β : unitInterval) {a : ℝ}
    (ha : 0 < a) :
    IsMarkovKernel (catastropheKernel (logParetoEnvMeasure β a)) := by
  have := isProbabilityMeasure_logParetoEnvMeasure β ha
  infer_instance

/-- At `a = 1`, `logParetoEnvMeasure β 1` is a probability measure on `unitInterval × ℕ`. -/
instance instIsProbabilityMeasureLogParetoEnvMeasureOne (β : unitInterval) :
    IsProbabilityMeasure (logParetoEnvMeasure β 1) :=
  isProbabilityMeasure_logParetoEnvMeasure β zero_lt_one

/-- For `β ∈ (0, 1)` and `a > 0`, the joint law `logParetoEnvMeasure β a` assigns strictly positive
probability to the base event `{(b, k) | b ∈ (0, 1) ∧ k = 2}`. -/
theorem logParetoEnvMeasure_base_pos {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : 0 < a) :
    0 < logParetoEnvMeasure β a
      {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = 2} := by
  have := isProbabilityMeasure_logParetoMeasure ha
  rw [logParetoEnvMeasure_def]
  have hsub : ({β} : Set unitInterval) ×ˢ ({2} : Set ℕ) ⊆
      {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = 2} := by
    intro r hr
    rcases hr with ⟨hr1, hr2⟩
    simp only [Set.mem_singleton_iff] at hr1 hr2
    exact ⟨hr1 ▸ hβ, hr2⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton β),
    Set.indicator_of_mem (Set.mem_singleton β), Pi.one_apply, one_mul,
    logParetoMeasure_apply ha {2}, tsum_eq_single 2]
  · simp only [Set.indicator_of_mem (Set.mem_singleton 2), ENNReal.ofReal_pos]
    exact mul_pos (logParetoConst_pos ha) (logParetoWeight_pos a le_rfl)
  · intro k hk
    exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hk) _

private lemma dirac_prod_eq_map_prodMk {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (b : α) (μ : Measure γ) [SFinite μ] :
    (Measure.dirac b).prod μ = μ.map (Prod.mk b) := by
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

private lemma map_eval_logParetoInfinitePi {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a)).map (fun ω : ℕ → ℕ ↦ ω i) =
      logParetoMeasure a := by
  have := isProbabilityMeasure_logParetoMeasure ha
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ logParetoMeasure a) i

private lemma map_pair_logParetoInfinitePi (β : unitInterval) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a)).map (fun ω : ℕ → ℕ ↦ (β, ω i)) =
      logParetoEnvMeasure β a := by
  have := isProbabilityMeasure_logParetoMeasure ha
  have hcomp : (fun ω : ℕ → ℕ ↦ (β, ω i)) = Prod.mk β ∘ (fun ω : ℕ → ℕ ↦ ω i) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_eval_logParetoInfinitePi ha i, logParetoEnvMeasure_def, dirac_prod_eq_map_prodMk]

private lemma map_coePair_logParetoInfinitePi (β : unitInterval) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a)).map
        (fun ω : ℕ → ℕ ↦ ((β : ℝ), ω (i + 1))) =
      (logParetoEnvMeasure β a).map (Prod.map Subtype.val id) := by
  have hcomp : (fun ω : ℕ → ℕ ↦ ((β : ℝ), ω (i + 1))) =
      Prod.map Subtype.val id ∘ (fun ω : ℕ → ℕ ↦ (β, ω (i + 1))) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_pair_logParetoInfinitePi β ha (i + 1)]

private lemma logTailProb_logParetoInfinitePi {a : ℝ} (ha : 0 < a) (t : ℝ) :
    logTailProb (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a))
        (fun ω : ℕ → ℕ ↦ ω 1) t =
      (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)} := by
  calc
    logTailProb (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a))
        (fun ω : ℕ → ℕ ↦ ω 1) t
      = ((Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a))
          ((fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {k : ℕ | t < Real.log (k : ℝ)})).toReal := by
        rw [logTailProb_apply]
        rfl
    _ = (((Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a)).map
          (fun ω : ℕ → ℕ ↦ ω 1)) {k : ℕ | t < Real.log (k : ℝ)}).toReal := by
        rw [Measure.map_apply (measurable_pi_apply 1) MeasurableSet.of_discrete]
    _ = (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)} := by
        rw [map_eval_logParetoInfinitePi ha 1]; rfl

private lemma hasFiniteLogInfluxMoment_logParetoInfinitePi_iff {a : ℝ} (ha : 0 < a) :
    HasFiniteLogInfluxMoment (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a))
        (fun ω : ℕ → ℕ ↦ ω 1) ↔
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (logParetoMeasure a) := by
  rw [hasFiniteLogInfluxMoment_iff]
  have hmap := map_eval_logParetoInfinitePi ha 1
  have hiff := integrable_map_measure (μ := Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a))
    (f := fun ω : ℕ → ℕ ↦ ω 1) (g := fun k : ℕ ↦ Real.log (k : ℝ))
    (Measurable.of_discrete.aestronglyMeasurable) (measurable_pi_apply 1).aemeasurable
  rw [hmap] at hiff
  exact hiff.symm

private lemma hasFiniteLogEnvironmentMoment_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {β : unitInterval}
    (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    HasFiniteLogEnvironmentMoment P (fun _ : Ω ↦ (β : ℝ)) (-Real.log (β : ℝ)) := by
  rw [hasFiniteLogEnvironmentMoment_iff]
  refine ⟨integrable_const _, ?_, neg_pos.mpr (Real.log_neg hβ.1 hβ.2)⟩
  simp

private lemma isPositiveRecurrent_catastropheKernel_logPareto_iff
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : 0 < a) {x : ℕ} (hx : 2 ≤ x) :
    @Kernel.IsPositiveRecurrent ℕ _ (catastropheKernel (logParetoEnvMeasure β a))
        (isMarkovKernel_catastropheKernel_logParetoEnvMeasure β ha) x ↔
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (logParetoMeasure a) := by
  have := isProbabilityMeasure_logParetoMeasure ha
  have := isProbabilityMeasure_logParetoEnvMeasure β ha
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a)
  rw [← hasFiniteLogInfluxMoment_logParetoInfinitePi_iff ha]
  refine thm3_isPositiveRecurrent_iff (P := P) (ν := logParetoEnvMeasure β a)
    (β := fun _ _ ↦ (β : ℝ)) (Z := fun i ω ↦ ω i) (μ := -Real.log (β : ℝ)) (k₀ := 2)
    (by norm_num) (logParetoEnvMeasure_base_pos hβ ha)
    (fun _ ↦ measurable_const) (fun i ↦ measurable_pi_apply (i + 1)) (fun _ _ ↦ hβ)
    ?_ (fun i ↦ map_coePair_logParetoInfinitePi β ha i)
    (hasFiniteLogEnvironmentMoment_const P hβ) hx
  exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ logParetoMeasure a)
    (X := fun _ z ↦ ((β : ℝ), z)) (fun _ ↦ measurable_const.prodMk measurable_id)).precomp
    Nat.succ_injective

/-- **Section 2 classification (`a > 1`, positive recurrence)** (`main.tex:120`, `132`): for
deterministic survival probability `β ∈ (0, 1)` and log-Pareto influx parameter `a > 1`, every
state `x ≥ 2` is positive recurrent for `catastropheKernel (logParetoEnvMeasure β a)`. -/
theorem isPositiveRecurrent_catastropheKernel_logPareto_of_one_lt
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : 1 < a) {x : ℕ} (hx : 2 ≤ x) :
    @Kernel.IsPositiveRecurrent ℕ _ (catastropheKernel (logParetoEnvMeasure β a))
      (isMarkovKernel_catastropheKernel_logParetoEnvMeasure β (lt_trans zero_lt_one ha)) x :=
  (isPositiveRecurrent_catastropheKernel_logPareto_iff hβ (lt_trans zero_lt_one ha) hx).mpr
    (integrable_log_logParetoMeasure_of_one_lt ha)

/-- **Section 2 classification (`0 < a < 1`, transience)** (`main.tex:121`, `132`): for
deterministic survival probability `β ∈ (0, 1)` and log-Pareto influx parameter `0 < a < 1`, every
state `x ≥ 2` is transient for `catastropheKernel (logParetoEnvMeasure β a)`. -/
theorem isTransient_catastropheKernel_logPareto_of_lt_one
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℕ} (hx : 2 ≤ x) :
    @Kernel.IsTransient ℕ _ (catastropheKernel (logParetoEnvMeasure β a))
      (isMarkovKernel_catastropheKernel_logParetoEnvMeasure β ha0) x := by
  have := isProbabilityMeasure_logParetoMeasure ha0
  have := isProbabilityMeasure_logParetoEnvMeasure β ha0
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure a)
  let q : ℕ → (ℕ → ℕ) → unitInterval × ℕ := fun i ω ↦ (β, ω i)
  refine thm2_isTransient (P := P) (ν := logParetoEnvMeasure β a) (q := q)
    (μ := -Real.log (β : ℝ)) (k₀ := 2)
    (by norm_num) (logParetoEnvMeasure_base_pos hβ ha0)
    (fun i ↦ measurable_const.prodMk (measurable_pi_apply i))
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ logParetoMeasure a)
      (X := fun _ z ↦ (β, z)) (fun _ ↦ measurable_const.prodMk measurable_id))
    (fun i ↦ map_pair_logParetoInfinitePi β ha0 i)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hβ)
    (hasFiniteLogEnvironmentMoment_const P hβ)
    ((hypothesis2_iff _ _).mpr ⟨1, zero_lt_one, integrable_const ((β : ℝ) ^ (-1 : ℝ))⟩) ?_ hx
  have htend : Tendsto
      (fun t : ℝ ↦ ((t * logTailProb P (fun ω ↦ (q 1 ω).2) t : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
    have hfun : (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1 ω).2) t) =
        fun t : ℝ ↦ t * (logParetoMeasure a).real {k : ℕ | t < Real.log (k : ℝ)} := by
      ext t
      exact congrArg (t * ·) (logTailProb_logParetoInfinitePi ha0 t)
    refine EReal.tendsto_coe_nhds_top_iff.mpr ?_
    rw [hfun]
    exact tendsto_logPareto_tail_of_lt_one ha0 ha1
  rw [htend.liminf_eq]
  exact EReal.coe_lt_top _

/-- **Section 2 classification (`a = 1`, failure of positive recurrence)** (`main.tex:122-124`,
`134`): at `a = 1`, `E[ln Z] = +∞`, so no state `x ≥ 2` is positive recurrent for
`catastropheKernel (logParetoEnvMeasure β 1)`. -/
theorem not_isPositiveRecurrent_catastropheKernel_logPareto_one
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {x : ℕ} (hx : 2 ≤ x) :
    ¬ (catastropheKernel (logParetoEnvMeasure β 1)).IsPositiveRecurrent x := by
  rw [isPositiveRecurrent_catastropheKernel_logPareto_iff hβ zero_lt_one hx]
  exact not_integrable_log_logParetoMeasure_one

/-- **Section 2 classification (`a = 1`, `β < β_c`, recurrence)** (`main.tex:137-138`): at `a = 1`,
if `β < criticalBeta`, then `C < -ln β = μ`, so by Theorem 1 every state `x ≥ 2` is recurrent for
`catastropheKernel (logParetoEnvMeasure β 1)`. -/
theorem isRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hβc : (β : ℝ) < criticalBeta) {x : ℕ} (hx : 2 ≤ x) :
    (catastropheKernel (logParetoEnvMeasure β 1)).IsRecurrent x := by
  have := isProbabilityMeasure_logParetoMeasure zero_lt_one
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure 1)
  let q : ℕ → (ℕ → ℕ) → unitInterval × ℕ := fun i ω ↦ (β, ω i)
  have htend : Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1 ω).2) t)
      atTop (𝓝 (logParetoConst 1)) := by
    have hfun : (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1 ω).2) t) =
        fun t : ℝ ↦ t * (logParetoMeasure 1).real {k : ℕ | t < Real.log (k : ℝ)} := by
      ext t
      exact congrArg (t * ·) (logTailProb_logParetoInfinitePi zero_lt_one t)
    rw [hfun]
    exact tendsto_logPareto_tail_one
  refine thm1_isRecurrent (P := P) (ν := logParetoEnvMeasure β 1) (q := q)
    (μ := -Real.log (β : ℝ)) (k₀ := 2)
    (by norm_num) (logParetoEnvMeasure_base_pos hβ zero_lt_one)
    (fun i ↦ measurable_const.prodMk (measurable_pi_apply i))
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ logParetoMeasure 1)
      (X := fun _ z ↦ (β, z)) (fun _ ↦ measurable_const.prodMk measurable_id))
    (fun i ↦ map_pair_logParetoInfinitePi β zero_lt_one i)
    (by
      rw [hypothesis1_iff]
      exact indepFun_const_left (fun _ : ℕ ↦ (β : ℝ)) (fun ω i ↦ (q i ω).2))
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hβ)
    (hasFiniteLogEnvironmentMoment_const P hβ)
    ?_ htend.isBoundedUnder_le hx
  rw [htend.limsup_eq]
  exact (lt_criticalBeta_iff hβ.1).mp hβc

/-- **Section 2 classification (`a = 1`, `β < β_c`, null recurrence)** (`main.tex:122-124`,
`134-138`): at `a = 1`, if `β < criticalBeta`, then every state `x ≥ 2` is null recurrent for
`catastropheKernel (logParetoEnvMeasure β 1)`. -/
theorem isNullRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hβc : (β : ℝ) < criticalBeta) {x : ℕ} (hx : 2 ≤ x) :
    (catastropheKernel (logParetoEnvMeasure β 1)).IsNullRecurrent x := by
  have := isProbabilityMeasure_logParetoMeasure zero_lt_one
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure 1)
  rw [isNullRecurrent_catastropheKernel_iff (P := P) (ν := logParetoEnvMeasure β 1)
    (β := fun _ _ ↦ (β : ℝ)) (Z := fun i ω ↦ ω i) (μ := -Real.log (β : ℝ)) (k₀ := 2)
    (by norm_num) (logParetoEnvMeasure_base_pos hβ zero_lt_one)
    (fun _ ↦ measurable_const) (fun i ↦ measurable_pi_apply (i + 1)) (fun _ _ ↦ hβ)
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ logParetoMeasure 1)
      (X := fun _ z ↦ ((β : ℝ), z)) (fun _ ↦ measurable_const.prodMk measurable_id)).precomp
      Nat.succ_injective)
    (fun i ↦ map_coePair_logParetoInfinitePi β zero_lt_one i)
    (hasFiniteLogEnvironmentMoment_const P hβ) hx]
  refine ⟨isRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta hβ hβc hx, ?_⟩
  rw [hasFiniteLogInfluxMoment_logParetoInfinitePi_iff zero_lt_one]
  exact not_integrable_log_logParetoMeasure_one

/-- **Section 2 classification (`a = 1`, `β_c < β`, transience)** (`main.tex:138`): at `a = 1`,
if `criticalBeta < β`, then `μ = -ln β < C`, so by Theorem 2 every state `x ≥ 2` is transient for
`catastropheKernel (logParetoEnvMeasure β 1)`. -/
theorem isTransient_catastropheKernel_logPareto_one_of_criticalBeta_lt
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hβc : criticalBeta < (β : ℝ)) {x : ℕ} (hx : 2 ≤ x) :
    (catastropheKernel (logParetoEnvMeasure β 1)).IsTransient x := by
  have := isProbabilityMeasure_logParetoMeasure zero_lt_one
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure 1)
  let q : ℕ → (ℕ → ℕ) → unitInterval × ℕ := fun i ω ↦ (β, ω i)
  refine thm2_isTransient (P := P) (ν := logParetoEnvMeasure β 1) (q := q)
    (μ := -Real.log (β : ℝ)) (k₀ := 2)
    (by norm_num) (logParetoEnvMeasure_base_pos hβ zero_lt_one)
    (fun i ↦ measurable_const.prodMk (measurable_pi_apply i))
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ logParetoMeasure 1)
      (X := fun _ z ↦ (β, z)) (fun _ ↦ measurable_const.prodMk measurable_id))
    (fun i ↦ map_pair_logParetoInfinitePi β zero_lt_one i)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hβ)
    (hasFiniteLogEnvironmentMoment_const P hβ)
    ((hypothesis2_iff _ _).mpr ⟨1, zero_lt_one, integrable_const ((β : ℝ) ^ (-1 : ℝ))⟩) ?_ hx
  have htend : Tendsto
      (fun t : ℝ ↦ ((t * logTailProb P (fun ω ↦ (q 1 ω).2) t : ℝ) : EReal))
      atTop (𝓝 (logParetoConst 1 : EReal)) := by
    have hfun : (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1 ω).2) t) =
        fun t : ℝ ↦ t * (logParetoMeasure 1).real {k : ℕ | t < Real.log (k : ℝ)} := by
      ext t
      exact congrArg (t * ·) (logTailProb_logParetoInfinitePi zero_lt_one t)
    have hreal : Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1 ω).2) t)
        atTop (𝓝 (logParetoConst 1)) := by
      rw [hfun]
      exact tendsto_logPareto_tail_one
    exact (continuous_coe_real_ereal.tendsto (logParetoConst 1)).comp hreal
  rw [htend.liminf_eq]
  exact EReal.coe_lt_coe_iff.mpr ((criticalBeta_lt_iff hβ.1).mp hβc)

/-- **Section 2 classification (`a = 1`, `β_c < β`, not null recurrent)** (`main.tex:138`): at
`a = 1`, if `criticalBeta < β`, then no state `x ≥ 2` is null recurrent for
`catastropheKernel (logParetoEnvMeasure β 1)`. -/
theorem not_isNullRecurrent_catastropheKernel_logPareto_one_of_criticalBeta_lt
    {β : unitInterval} (hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hβc : criticalBeta < (β : ℝ)) {x : ℕ} (hx : 2 ≤ x) :
    ¬ (catastropheKernel (logParetoEnvMeasure β 1)).IsNullRecurrent x := by
  intro hnull
  have hrec : (catastropheKernel (logParetoEnvMeasure β 1)).IsRecurrent x :=
    (Kernel.isNullRecurrent_iff.mp hnull).1
  have htrans : (catastropheKernel (logParetoEnvMeasure β 1)).IsTransient x :=
    isTransient_catastropheKernel_logPareto_one_of_criticalBeta_lt hβ hβc hx
  exact (Kernel.isTransient_iff.mp htrans) hrec

/-- Explicit Markov-chain witness (`README.md`, `## Formalization Notes`,
`main.tex:123` vs `main.tex:137-138`): there exists `β ∈ (0, 1)` with `criticalBeta < β` such that
every state `x ≥ 2` of the actual Markov chain `catastropheKernel (logParetoEnvMeasure β 1)` is
transient and not null recurrent. -/
theorem exists_beta_gt_criticalBeta_isTransient_catastropheKernel_logPareto_one :
    ∃ β : unitInterval, (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ criticalBeta < (β : ℝ) ∧
      ∀ x ≥ 2, (catastropheKernel (logParetoEnvMeasure β 1)).IsTransient x ∧
        ¬ (catastropheKernel (logParetoEnvMeasure β 1)).IsNullRecurrent x := by
  have hpos := criticalBeta_pos
  have hlt := criticalBeta_lt_one
  let β : unitInterval := ⟨(criticalBeta + 1) / 2, ⟨by linarith, by linarith⟩⟩
  have hβ_val : (β : ℝ) = (criticalBeta + 1) / 2 := rfl
  have hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hβc : criticalBeta < (β : ℝ) := by linarith
  refine ⟨β, hβ, hβc, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact isTransient_catastropheKernel_logPareto_one_of_criticalBeta_lt hβ hβc hx
  · exact not_isNullRecurrent_catastropheKernel_logPareto_one_of_criticalBeta_lt hβ hβc hx

/-- Concrete probability-space counterexample (`README.md`, `## Formalization Notes`,
`main.tex:612-615`): on the product space
`P = (ProbabilityTheory.geometricMeasure ⟨1 - p, ...⟩).prod`
`(Measure.infinitePi (fun _ ↦ logParetoMeasure 1))` with geometric `G' ω = ω.1` and i.i.d.
`Z i ω = max 1 (ω.2 i) ~ logParetoMeasure 1`, for every `p ∈ (0, 1)` with `p ≠ 1 / 2`,
`t * P(ln Z_1 > t) → C = logParetoConst 1` while
`t * P(ln (∑_{i=1}^{G'} Z_i) > t) → (p / (1 - p)) * C ≠ C`, and there exists `μ > 0` separating
the two thresholds. -/
theorem exists_compoundSum_logPareto_one_probSpace {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_ne : p ≠ 1 / 2) :
    let P : Measure (ℕ × (ℕ → ℕ)) :=
      (ProbabilityTheory.geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩).prod
        (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure 1))
    let G' : ℕ × (ℕ → ℕ) → ℕ := Prod.fst
    let Z : ℕ → ℕ × (ℕ → ℕ) → ℕ := fun i ω ↦ max 1 (ω.2 i)
    IsProbabilityMeasure P ∧
      Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 (logParetoConst 1)) ∧
      Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t)
        atTop (𝓝 ((p / (1 - p)) * logParetoConst 1)) ∧
      (p / (1 - p)) * logParetoConst 1 ≠ logParetoConst 1 ∧
      ∃ μ > 0,
        (logParetoConst 1 < μ ∧ μ < (p / (1 - p)) * logParetoConst 1) ∨
          ((p / (1 - p)) * logParetoConst 1 < μ ∧ μ < logParetoConst 1) := by
  have : IsProbabilityMeasure (logParetoMeasure 1) :=
    isProbabilityMeasure_logParetoMeasure zero_lt_one
  have h0 : logParetoMeasure 1 {0} = 0 := by
    rw [logParetoMeasure_apply zero_lt_one]
    simp [logParetoWeight_of_lt 1 (show 0 < 2 by omega)]
  rcases exists_compoundSum_probSpace_of_measure hp0 hp1 (logParetoMeasure 1) h0
      tendsto_logPareto_tail_one with ⟨hP, hZ1, hZ', _⟩
  rcases exists_mu_separating_compound_scaling hp0 hp1 hp_ne (logParetoConst_pos zero_lt_one) with
    ⟨hne, hμ⟩
  exact ⟨hP, hZ1, hZ', hne, hμ⟩

end PhaseTransition

end Papers.arxiv_2211_14193
