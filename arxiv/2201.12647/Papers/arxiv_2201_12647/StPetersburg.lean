module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova,
   "Supercentenarian paradox", arXiv:2201.12647, https://arxiv.org/abs/2201.12647. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# The St. Petersburg Paradox

This file formalizes the St. Petersburg coin-flip game from Section 3 of Vladimir Gurvich and
Mariya Naumova's "Supercentenarian paradox" (`arXiv:2201.12647`), modeled on `ℕ` via
Mathlib/TauCeti's geometric distribution with success probability `1 / 2`.

In the game, a fair coin is flipped until heads appears for the first time; letting `t : ℕ`
denote the number of preceding tails, the gambler wins `2 ^ (t + 1)` dollars with probability
`(1 / 2) ^ (t + 1)`. Every term in the expected gain series equals `1`, so the expected gain
diverges to infinity under unlimited casino resources while remaining finite under either a
finite horizon or a capped bankroll, and the probability of winning more than `$20` is `1 / 16`.

## Main declarations

* `Papers.arxiv_2201_12647.stPetersburgLaw`: geometric distribution with parameter `1 / 2` on `ℕ`.
* `Papers.arxiv_2201_12647.stPetersburgPayoff`: the St. Petersburg payoff `2 ^ (t + 1)`.
* `Papers.arxiv_2201_12647.stPetersburgPayoff_mul_prob_eq_one` and
  `Papers.arxiv_2201_12647.tendsto_sum_range_stPetersburg_expected_gain`: divergence of the
  partial-sum expected gains.
* `Papers.arxiv_2201_12647.not_integrable_stPetersburgPayoff`,
  `Papers.arxiv_2201_12647.lintegral_stPetersburgPayoff_eq_top`, and
  `Papers.arxiv_2201_12647.tsum_stPetersburgPayoff_eq_top`: infinite expectation under unlimited
  casino resources.
* `Papers.arxiv_2201_12647.stPetersburgTruncatedPayoff`,
  `Papers.arxiv_2201_12647.integral_stPetersburgTruncatedPayoff`,
  `Papers.arxiv_2201_12647.stPetersburgHorizonPayoff`, and
  `Papers.arxiv_2201_12647.integral_stPetersburgHorizonPayoff`: finite expected gain under a
  capped bankroll or finite horizon.
* `Papers.arxiv_2201_12647.stPetersburgLaw_real_Ici`,
  `Papers.arxiv_2201_12647.tendsto_stPetersburgLaw_Ici_atTop`,
  `Papers.arxiv_2201_12647.stPetersburgLaw_payoff_le_twenty`,
  `Papers.arxiv_2201_12647.stPetersburgLaw_payoff_gt_twenty`, and
  `Papers.arxiv_2201_12647.stPetersburgLaw_cond_Ici`: tail decay, modest-win probabilities, and
  conditional tail memorylessness.

## Source correspondence

* Section 3 (lines 323–360 of `main.tex`): St. Petersburg game,
  divergent expected gain, `$20` payoff comparison, and tail-probability decay.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2201_12647

private lemma fairCoin_ne_zero :
    (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) ≠ 0 :=
  unitInterval.coe_ne_zero.mp (by norm_num)

/-- The probability law of the number `t : ℕ` of preceding tails before the first heads in fair
coin flipping, modeled as the geometric distribution with parameter `1 / 2`. -/
noncomputable def stPetersburgLaw : Measure ℕ :=
  geometricMeasure ⟨1 / 2, by constructor <;> norm_num⟩

/-- Unfolding identity for the St. Petersburg probability law. -/
theorem stPetersburgLaw_def :
    stPetersburgLaw = geometricMeasure ⟨1 / 2, by constructor <;> norm_num⟩ :=
  (rfl)

/-- The St. Petersburg law is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_stPetersburgLaw :
    IsProbabilityMeasure stPetersburgLaw := by
  rw [stPetersburgLaw_def]
  infer_instance

/-- The St. Petersburg payoff `2 ^ (t + 1)` when `t` tails precede the first heads. -/
noncomputable def stPetersburgPayoff (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (t + 1)

/-- Unfolding identity for the St. Petersburg payoff. -/
theorem stPetersburgPayoff_def (t : ℕ) :
    stPetersburgPayoff t = (2 : ℝ) ^ (t + 1) :=
  (rfl)

/-- The extended nonnegative measure of a singleton `{t}` under the St. Petersburg law is
`(1 / 2) ^ (t + 1)`. -/
theorem stPetersburgLaw_singleton (t : ℕ) :
    stPetersburgLaw {t} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (t + 1)) := by
  rw [stPetersburgLaw_def, geometricMeasure_singleton fairCoin_ne_zero]
  congr 1
  ring

/-- The probability of observing `t` tails before the first heads is `(1 / 2) ^ (t + 1)`. -/
theorem stPetersburgLaw_real_singleton (t : ℕ) :
    stPetersburgLaw.real {t} = (1 / 2 : ℝ) ^ (t + 1) := by
  rw [stPetersburgLaw_def, geometricMeasure_real_singleton fairCoin_ne_zero]
  ring

/-- Each outcome `t` contributes `1` to the expected payoff of the St. Petersburg game. -/
theorem stPetersburgPayoff_mul_prob_eq_one (t : ℕ) :
    stPetersburgPayoff t * stPetersburgLaw.real {t} = 1 := by
  rw [stPetersburgPayoff_def, stPetersburgLaw_real_singleton, ← mul_pow]
  norm_num

/-- The truncated partial sum over the first `N` outcomes equals `N`. -/
theorem sum_range_stPetersburg_expected_gain (N : ℕ) :
    ∑ t ∈ Finset.range N, stPetersburgPayoff t * stPetersburgLaw.real {t} = (N : ℝ) := by
  simp [stPetersburgPayoff_mul_prob_eq_one]

/-- The partial sums of expected gains in the St. Petersburg game tend to infinity. -/
theorem tendsto_sum_range_stPetersburg_expected_gain :
    Tendsto
      (fun N : ℕ ↦ ∑ t ∈ Finset.range N, stPetersburgPayoff t * stPetersburgLaw.real {t})
      atTop atTop := by
  simp_rw [sum_range_stPetersburg_expected_gain]
  exact tendsto_natCast_atTop_atTop

/-- For any proposed entry fee `C`, a sufficiently large finite truncation has expected gain
strictly exceeding `C`. -/
theorem exists_lt_sum_range_stPetersburg_expected_gain (C : ℝ) :
    ∃ N : ℕ, C < ∑ t ∈ Finset.range N, stPetersburgPayoff t * stPetersburgLaw.real {t} := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  exact ⟨N, by simpa [sum_range_stPetersburg_expected_gain] using hN⟩

/-- The real expected-gain series of the St. Petersburg game is not summable. -/
theorem not_summable_stPetersburg_expected_gain :
    ¬ Summable (fun t : ℕ ↦ stPetersburgPayoff t * stPetersburgLaw.real {t}) := by
  intro h
  have h0 :
      Tendsto (fun t : ℕ ↦ stPetersburgPayoff t * stPetersburgLaw.real {t}) atTop (𝓝 0) :=
    h.tendsto_atTop_zero
  simp_rw [stPetersburgPayoff_mul_prob_eq_one] at h0
  exact one_ne_zero (tendsto_const_nhds_iff.mp h0)

/-- The St. Petersburg payoff is not Bochner integrable with respect to `stPetersburgLaw`. -/
theorem not_integrable_stPetersburgPayoff :
    ¬ Integrable stPetersburgPayoff stPetersburgLaw := by
  rw [stPetersburgLaw_def, integrable_geometricMeasure_iff fairCoin_ne_zero]
  intro h
  apply not_summable_stPetersburg_expected_gain
  convert h using 1
  ext t
  rw [stPetersburgLaw_real_singleton, stPetersburgPayoff_def, Real.norm_of_nonneg (by positivity)]
  ring

/-- The extended nonnegative sum of `ENNReal.ofReal (stPetersburgPayoff t) * stPetersburgLaw {t}`
equals `⊤`. -/
theorem tsum_stPetersburgPayoff_eq_top :
    ∑' t : ℕ, ENNReal.ofReal (stPetersburgPayoff t) * stPetersburgLaw {t} = ⊤ := by
  have hterm : ∀ t : ℕ, ENNReal.ofReal (stPetersburgPayoff t) * stPetersburgLaw {t} = 1 := by
    intro t
    rw [stPetersburgLaw_singleton,
      ← ENNReal.ofReal_mul (by rw [stPetersburgPayoff_def]; positivity),
      ← stPetersburgLaw_real_singleton, stPetersburgPayoff_mul_prob_eq_one, ENNReal.ofReal_one]
  simp_rw [hterm]
  rw [tsum_eq_iSup_sum]
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt (⨆ s : Finset ℕ, ∑ _ ∈ s, (1 : ℝ≥0∞)).toReal
  have hle : (N : ℝ≥0∞) ≤ ⨆ s : Finset ℕ, ∑ _ ∈ s, (1 : ℝ≥0∞) := by
    calc
      (N : ℝ≥0∞) = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ⨆ s : Finset ℕ, ∑ _ ∈ s, (1 : ℝ≥0∞) :=
        le_iSup (fun s : Finset ℕ ↦ ∑ _ ∈ s, (1 : ℝ≥0∞)) (Finset.range N)
  have hle' : (N : ℝ) ≤ (⨆ s : Finset ℕ, ∑ _ ∈ s, (1 : ℝ≥0∞)).toReal := by
    simpa using ENNReal.toReal_mono hne hle
  linarith

/-- Under unlimited casino resources, the Lebesgue integral of the St. Petersburg payoff equals
`⊤`. -/
theorem lintegral_stPetersburgPayoff_eq_top :
    ∫⁻ t, ENNReal.ofReal (stPetersburgPayoff t) ∂stPetersburgLaw = ⊤ := by
  rw [lintegral_countable', tsum_stPetersburgPayoff_eq_top]

/-- The cumulative probability that at most `t` tails precede the first heads is
`1 - (1 / 2) ^ (t + 1)`. -/
theorem stPetersburgLaw_real_Iic (t : ℕ) :
    stPetersburgLaw.real {k : ℕ | k ≤ t} = 1 - (1 / 2 : ℝ) ^ (t + 1) := by
  rw [stPetersburgLaw_def, TauCeti.Probability.geometricMeasure_real_Iic fairCoin_ne_zero]
  ring

/-- The upper-tail probability that at least `t` tails precede the first heads is `(1 / 2) ^ t`. -/
theorem stPetersburgLaw_real_Ici (t : ℕ) :
    stPetersburgLaw.real {k : ℕ | t ≤ k} = (1 / 2 : ℝ) ^ t := by
  rw [stPetersburgLaw_def, TauCeti.Probability.geometricMeasure_real_Ici fairCoin_ne_zero]
  ring

/-- The probability of observing at least `t` preceding tails tends to `0` as `t → ∞`. -/
theorem tendsto_stPetersburgLaw_Ici_atTop :
    Tendsto (fun t : ℕ ↦ stPetersburgLaw.real {k : ℕ | t ≤ k}) atTop (𝓝 0) := by
  simp_rw [stPetersburgLaw_real_Ici]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The conditional probability of at least `t + Δt` tails given at least `t` tails equals
`(1 / 2) ^ Δt`. -/
theorem stPetersburgLaw_cond_Ici (t Δt : ℕ) :
    (ProbabilityTheory.cond stPetersburgLaw {k : ℕ | t ≤ k}).real {k : ℕ | t + Δt ≤ k} =
      (1 / 2 : ℝ) ^ Δt := by
  have hne : stPetersburgLaw {k : ℕ | t ≤ k} ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top _ _), stPetersburgLaw_real_Ici]
    positivity
  rw [stPetersburgLaw_def] at hne ⊢
  rw [TauCeti.Probability.geometricMeasure_cond_Ici _ t Δt hne, ← stPetersburgLaw_def,
    stPetersburgLaw_real_Ici]

/-- Finite-horizon St. Petersburg payoff: the gambler receives `2 ^ (t + 1)` if heads occurs
after strictly fewer than `N` tails, and `0` otherwise. -/
noncomputable def stPetersburgHorizonPayoff (N t : ℕ) : ℝ :=
  if t < N then stPetersburgPayoff t else 0

/-- Unfolding identity for `stPetersburgHorizonPayoff`. -/
theorem stPetersburgHorizonPayoff_def (N t : ℕ) :
    stPetersburgHorizonPayoff N t = if t < N then stPetersburgPayoff t else 0 :=
  (rfl)

/-- The finite-horizon St. Petersburg payoff is integrable. -/
theorem integrable_stPetersburgHorizonPayoff (N : ℕ) :
    Integrable (stPetersburgHorizonPayoff N) stPetersburgLaw := by
  rw [stPetersburgLaw_def, integrable_geometricMeasure_iff fairCoin_ne_zero]
  refine summable_of_ne_finset_zero (s := Finset.range N) fun t ht ↦ ?_
  have hnt : ¬ t < N := by simpa using ht
  simp [stPetersburgHorizonPayoff_def, hnt]

/-- The expected gain of the finite-horizon St. Petersburg game truncated at `N` outcomes
equals `N`. -/
theorem integral_stPetersburgHorizonPayoff (N : ℕ) :
    ∫ t, stPetersburgHorizonPayoff N t ∂stPetersburgLaw = (N : ℝ) := by
  rw [stPetersburgLaw_def, integral_geometricMeasure fairCoin_ne_zero]
  have hfin :
      ∑' t : ℕ, ((1 - (1 / 2 : ℝ)) ^ t * (1 / 2 : ℝ)) • stPetersburgHorizonPayoff N t =
        ∑ t ∈ Finset.range N, stPetersburgPayoff t * stPetersburgLaw.real {t} := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt : t < N := Finset.mem_range.mp ht
      simp only [stPetersburgHorizonPayoff_def, hlt, ↓reduceIte, smul_eq_mul,
        stPetersburgLaw_real_singleton]
      ring
    · intro t ht
      have hnt : ¬ t < N := by simpa using ht
      simp [stPetersburgHorizonPayoff_def, hnt]
  simpa [sum_range_stPetersburg_expected_gain] using hfin

/-- Finite-bankroll capped St. Petersburg payoff: the payoff grows as `2 ^ (t + 1)` for `t < M`
and is capped at `2 ^ (M + 1)` thereafter. -/
noncomputable def stPetersburgTruncatedPayoff (M t : ℕ) : ℝ :=
  if t < M then stPetersburgPayoff t else (2 : ℝ) ^ (M + 1)

/-- Unfolding identity for `stPetersburgTruncatedPayoff`. -/
theorem stPetersburgTruncatedPayoff_def (M t : ℕ) :
    stPetersburgTruncatedPayoff M t = if t < M then stPetersburgPayoff t else (2 : ℝ) ^ (M + 1) :=
  (rfl)

/-- The capped payoff equals `min (stPetersburgPayoff t) (2 ^ (M + 1))`. -/
theorem stPetersburgTruncatedPayoff_eq_min (M t : ℕ) :
    stPetersburgTruncatedPayoff M t = min (stPetersburgPayoff t) ((2 : ℝ) ^ (M + 1)) := by
  rw [stPetersburgTruncatedPayoff_def, stPetersburgPayoff_def]
  split_ifs with h
  · exact (min_eq_left (pow_le_pow_right₀ (by norm_num) (by omega))).symm
  · exact (min_eq_right (pow_le_pow_right₀ (by norm_num) (by omega))).symm

/-- The capped St. Petersburg payoff is integrable under `stPetersburgLaw`. -/
theorem integrable_stPetersburgTruncatedPayoff (M : ℕ) :
    Integrable (stPetersburgTruncatedPayoff M) stPetersburgLaw := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((2 : ℝ) ^ (M + 1)) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [stPetersburgTruncatedPayoff_eq_min, Real.norm_of_nonneg]
  · exact min_le_right _ _
  · exact le_min (by rw [stPetersburgPayoff_def]; positivity) (by positivity)

/-- Under a casino bankroll cap of `2 ^ (M + 1)`, the expected gain equals `M + 2`. -/
theorem integral_stPetersburgTruncatedPayoff (M : ℕ) :
    ∫ t, stPetersburgTruncatedPayoff M t ∂stPetersburgLaw = (M : ℝ) + 2 := by
  have hsplit :
      stPetersburgTruncatedPayoff M = fun t ↦
        stPetersburgHorizonPayoff M t +
          {k : ℕ | M ≤ k}.indicator (fun _ ↦ (2 : ℝ) ^ (M + 1)) t := by
    ext t
    rw [stPetersburgTruncatedPayoff_def, stPetersburgHorizonPayoff_def]
    by_cases h : t < M
    · have hnot : ¬ M ≤ t := by omega
      simp [h, hnot]
    · have hle : M ≤ t := by omega
      simp [h, hle]
  have hind :
      Integrable ({k : ℕ | M ≤ k}.indicator (fun _ ↦ (2 : ℝ) ^ (M + 1))) stPetersburgLaw :=
    (integrable_const _).indicator MeasurableSet.of_discrete
  rw [hsplit, integral_add (integrable_stPetersburgHorizonPayoff M) hind,
    integral_stPetersburgHorizonPayoff, integral_indicator_const _ MeasurableSet.of_discrete,
    smul_eq_mul, stPetersburgLaw_real_Ici]
  have hpow : (1 / 2 : ℝ) ^ M * (2 : ℝ) ^ (M + 1) = 2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  linarith

/-- For any threshold `C`, a sufficiently large bankroll cap `M` yields expected gain strictly
exceeding `C`. -/
theorem exists_lt_integral_stPetersburgTruncatedPayoff (C : ℝ) :
    ∃ M : ℕ, C < ∫ t, stPetersburgTruncatedPayoff M t ∂stPetersburgLaw := by
  obtain ⟨M, hM⟩ := exists_nat_gt C
  refine ⟨M, ?_⟩
  rw [integral_stPetersburgTruncatedPayoff]
  linarith

/-- The probability that the St. Petersburg payoff is at most `2 ^ (M + 1)` equals
`1 - (1 / 2) ^ (M + 1)`. -/
theorem stPetersburgLaw_payoff_le_pow (M : ℕ) :
    stPetersburgLaw.real {k : ℕ | stPetersburgPayoff k ≤ (2 : ℝ) ^ (M + 1)} =
      1 - (1 / 2 : ℝ) ^ (M + 1) := by
  have hset : {k : ℕ | stPetersburgPayoff k ≤ (2 : ℝ) ^ (M + 1)} = {k : ℕ | k ≤ M} := by
    ext k
    simp only [Set.mem_ofPred_eq, stPetersburgPayoff_def]
    constructor
    · intro hk
      by_contra hlt
      have hgt : (2 : ℝ) ^ (M + 1) < (2 : ℝ) ^ (k + 1) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    · intro hk
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hset, stPetersburgLaw_real_Iic]

/-- The probability that the St. Petersburg payoff strictly exceeds `2 ^ (M + 1)` equals
`(1 / 2) ^ (M + 1)`. -/
theorem stPetersburgLaw_payoff_gt_pow (M : ℕ) :
    stPetersburgLaw.real {k : ℕ | (2 : ℝ) ^ (M + 1) < stPetersburgPayoff k} =
      (1 / 2 : ℝ) ^ (M + 1) := by
  have hset : {k : ℕ | (2 : ℝ) ^ (M + 1) < stPetersburgPayoff k} = {k : ℕ | M + 1 ≤ k} := by
    ext k
    simp only [Set.mem_ofPred_eq, stPetersburgPayoff_def]
    constructor
    · intro hk
      by_contra hlt
      have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (M + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · intro hk
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [hset, stPetersburgLaw_real_Ici]

/-- The probability of winning at most `$20` in the St. Petersburg game is `15 / 16`. -/
theorem stPetersburgLaw_payoff_le_twenty :
    stPetersburgLaw.real {k : ℕ | stPetersburgPayoff k ≤ 20} = 15 / 16 := by
  have hset : {k : ℕ | stPetersburgPayoff k ≤ 20} = {k : ℕ | k ≤ 3} := by
    ext k
    simp only [Set.mem_ofPred_eq, stPetersburgPayoff_def]
    constructor
    · intro hk
      by_contra hlt
      have hge : (32 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        calc
          (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · intro hk
      calc
        (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ 20 := by norm_num
  rw [hset, stPetersburgLaw_real_Iic]
  norm_num

/-- The probability of winning strictly more than `$20` in the St. Petersburg game is `1 / 16`. -/
theorem stPetersburgLaw_payoff_gt_twenty :
    stPetersburgLaw.real {k : ℕ | 20 < stPetersburgPayoff k} = 1 / 16 := by
  have hset : {k : ℕ | 20 < stPetersburgPayoff k} = {k : ℕ | 4 ≤ k} := by
    ext k
    simp only [Set.mem_ofPred_eq, stPetersburgPayoff_def]
    constructor
    · intro hk
      by_contra hlt
      have hle : (2 : ℝ) ^ (k + 1) ≤ 16 := by
        calc
          (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 16 := by norm_num
      linarith
    · intro hk
      calc
        (20 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hset, stPetersburgLaw_real_Ici]
  norm_num

end Papers.arxiv_2201_12647
