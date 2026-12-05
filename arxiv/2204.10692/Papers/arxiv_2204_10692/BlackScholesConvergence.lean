module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10692.AmericanOption
public import Papers.arxiv_2204_10692.CubatureWiener
public import Papers.arxiv_2204_10692.PathConvergence

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Finance.BlackScholes.GeometricBrownianMotion

/-!
# Black--Scholes Option Price Convergence, FTAP I, and Calibrated American Calls

Formalizes the convergence, martingale-residual, FTAP I, and American call pricing theorems for
general trinomial trees (`c ≥ 1`), the degree-5 Wiener cubature tree (`c = 3`), the Jarrow--Rudd
reduced binomial tree (`c = 1`), and Black's forward-rate tree (`r = 0`) in Nohrouzian, Malyarenko,
and Ni (`arXiv:2204.10692v1`), proved under standard Lean axioms:

1. One-dimensional CDF convergence of the standardized trinomial sum and discrete stock price.
2. European put price convergence (`c ≥ 1`, `c = 3` cubature, `c = 1` Jarrow--Rudd, and Black
   forward-rate `r = 0`).
3. Martingale product limit, undiscounted martingale residual, and European call convergence
   (`c ≥ 1`, `c = 3`, `c = 1`, and Black forward-rate).
4. Trinomial FTAP I (`IsArbitrageFreeMarket`) characterization, `O(h √h)` small-`h` risk-neutral
   calibration, total-variation path-measure bound, and non-dividend American call convergence.

## Main declarations

* `Papers.arxiv_2204_10692.tendsto_cdf_trinomialStandardizedSum`,
  `Papers.arxiv_2204_10692.tendsto_cdf_cubatureStandardizedSum`,
  `Papers.arxiv_2204_10692.tendsto_cdf_trinomialDiscretePrice`,
  `Papers.arxiv_2204_10692.tendsto_cdf_cubatureDiscretePrice`.
* `Papers.arxiv_2204_10692.tendsto_trinomialEuropeanPutPrice`,
  `Papers.arxiv_2204_10692.tendsto_cubatureTrinomialEuropeanPutPrice`,
  `Papers.arxiv_2204_10692.tendsto_jarrowRuddEuropeanPutPrice`,
  `Papers.arxiv_2204_10692.tendsto_blackTrinomialPutPrice`.
* `Papers.arxiv_2204_10692.tendsto_trinomialMartingaleLHS_pow`,
  `Papers.arxiv_2204_10692.undiscountedMartingaleResidual`,
  `Papers.arxiv_2204_10692.tendsto_trinomialEuropeanCallPrice`,
  `Papers.arxiv_2204_10692.tendsto_cubatureTrinomialEuropeanCallPrice`,
  `Papers.arxiv_2204_10692.tendsto_jarrowRuddEuropeanCallPrice`,
  `Papers.arxiv_2204_10692.tendsto_blackTrinomialCallPrice`.
* `Papers.arxiv_2204_10692.isArbitrageFreeMarket_trinomial_iff`,
  `Papers.arxiv_2204_10692.isArbitrageFreeMarket_trinomial_iff_lt`,
  `Papers.arxiv_2204_10692.exists_calibrated_riskNeutral_trinomialProbs_of_small_h`,
  `Papers.arxiv_2204_10692.isArbitrageFreeMarket_trinomial_of_small_h`,
  `Papers.arxiv_2204_10692.tendsto_calibratedTrinomialEuropeanPutPrice`,
  `Papers.arxiv_2204_10692.tendsto_calibratedTrinomialEuropeanCallPrice`,
  `Papers.arxiv_2204_10692.tendsto_calibratedTrinomialAmericanCallValue`,
  `Papers.arxiv_2204_10692.tendsto_cubatureCalibratedAmericanCallValue`.

## Source correspondence

* Sections 4 and 6 (1D CDF convergence and European put/call convergence for `c ≥ 1`, cubature
  `c = 3`, Jarrow--Rudd `c = 1`, and Black forward-rate `r = 0` in
  `Nohrouzianetal.tex`):
  `tendsto_cdf_trinomialStandardizedSum`, `tendsto_cdf_trinomialDiscretePrice`,
  `tendsto_trinomialEuropeanPutPrice`, `tendsto_cubatureTrinomialEuropeanPutPrice`,
  `tendsto_jarrowRuddEuropeanPutPrice`, `tendsto_blackTrinomialPutPrice`,
  `tendsto_trinomialEuropeanCallPrice`, `tendsto_cubatureTrinomialEuropeanCallPrice`,
  `tendsto_jarrowRuddEuropeanCallPrice`, `tendsto_blackTrinomialCallPrice`.
* Section 5 (`(\mathcal{NA})`, `(\mathcal{M}_1)`, `(\mathcal{M}_2)`, FTAP I, and martingale limit):
  `tendsto_trinomialMartingaleLHS_pow`, `undiscountedMartingaleResidual_isBigO_sq`,
  `undiscountedMartingaleResidual_three_isBigO_cube`, `isArbitrageFreeMarket_trinomial_iff`,
  `isArbitrageFreeMarket_trinomial_iff_lt`,
  `exists_calibrated_riskNeutral_trinomialProbs_of_small_h`,
  `isArbitrageFreeMarket_trinomial_of_small_h`.
* Section 6.1 (calibrated risk-neutral European and non-dividend American call convergence):
  `tendsto_calibratedTrinomialEuropeanPutPrice`, `tendsto_calibratedTrinomialEuropeanCallPrice`,
  `tendsto_calibratedTrinomialAmericanCallValue`, `tendsto_cubatureCalibratedAmericanCallValue`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. One-Dimensional CDF Convergence -/

section OneDimCdfConvergence

/-- Pointwise CDF convergence of the standardized trinomial random walk `Z_n` to the standard
normal CDF `Φ(z)`. -/
theorem tendsto_cdf_trinomialStandardizedSum {c : ℝ} (hc : 1 ≤ c) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (P_inf c hc).real {w | trinomialStandardizedSum c n w ≤ z})
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z)) := by
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hconv := tendstoInDistribution_trinomialStandardizedSum hc
    (⟨aemeasurable_id, Measure.map_id⟩ : ProbabilityTheory.HasLaw id μ₀ μ₀)
  let _ : NullSingletonClass (μ₀.map id) := by
    rw [Measure.map_id]
    exact ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hcdf := hconv.tendsto_cdf z; rw [Measure.map_id] at hcdf
  refine hcdf.congr fun n ↦ ?_
  have hm : Measurable (trinomialStandardizedSum c n) := by
    rw [funext (trinomialStandardizedSum_def c n)]; fun_prop
  rw [Measure.cdf_map (P_inf c hc) (trinomialStandardizedSum c n) hm.aemeasurable z]; rfl

/-- Degree-5 cubature (`c = 3`) specialization of `tendsto_cdf_trinomialStandardizedSum`. -/
theorem tendsto_cdf_cubatureStandardizedSum (z : ℝ) :
    Tendsto (fun n : ℕ ↦ cubatureInfMeasure.real {w | trinomialStandardizedSum 3 n w ≤ z})
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z)) := by
  simpa only [cubatureInfMeasure_def] using
    tendsto_cdf_trinomialStandardizedSum (by norm_num : (1 : ℝ) ≤ 3) z

private lemma nullSingletonClass_map_geometricBrownianMotion
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P')
    {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    NullSingletonClass (P'.map fun ω' ↦
      TauCeti.Probability.geometricBrownianMotion S₀ r σ B ⟨T, hT.le⟩ ω') := by
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  rw [(hB.hasLaw_geometricBrownianMotion_terminalSpot S₀ r σ T_nn).map_eq,
    show (T_nn : ℝ) = T from rfl]
  have hstrict : StrictMono (TauCeti.BlackScholes.terminalSpot S₀ r σ T) := fun z₁ z₂ hz ↦ by
    simp only [TauCeti.BlackScholes.terminalSpot_def]
    exact mul_lt_mul_of_pos_left (Real.exp_strictMono
      (by linarith [mul_lt_mul_of_pos_left hz (mul_pos hσ (Real.sqrt_pos.mpr hT))])) hS₀
  let _ := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.map_apply (TauCeti.BlackScholes.measurable_terminalSpot S₀ r σ T)
    (measurableSet_singleton x)]
  by_cases hx : ∃ z, TauCeti.BlackScholes.terminalSpot S₀ r σ T z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [show TauCeti.BlackScholes.terminalSpot S₀ r σ T ⁻¹'
      {TauCeti.BlackScholes.terminalSpot S₀ r σ T z} = {z} by
        ext y; simp [hstrict.injective.eq_iff], measure_singleton]
  · rw [show TauCeti.BlackScholes.terminalSpot S₀ r σ T ⁻¹' {x} = ∅ by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun hy ↦ hx ⟨y, hy⟩, measure_empty]

/-- Pointwise CDF convergence of the terminal discrete trinomial stock price `S(t_n)` to the
terminal geometric Brownian motion CDF. -/
theorem tendsto_cdf_trinomialDiscretePrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T c : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P') (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (P_inf c hc).real {w | trinomialDiscretePrice S₀ r σ (T / n) c n w ≤ x})
      atTop (𝓝 (ProbabilityTheory.cdf (P'.map fun ω' ↦
        TauCeti.Probability.geometricBrownianMotion S₀ r σ B ⟨T, hT.le⟩ ω') x)) := by
  have hconv := tendstoInDistribution_trinomialDiscretePrice_gbm S₀ r σ hT.le hc hB
  have hnull := nullSingletonClass_map_geometricBrownianMotion hB hS₀ r hσ hT
  refine (@MeasureTheory.TendstoInDistribution.tendsto_cdf _ _ _ _ _ _ _ _ _ _ _ _
    hnull hconv x).congr fun n ↦ ?_
  have hm : Measurable (fun w : ℕ → Fin 3 ↦ trinomialDiscretePrice S₀ r σ (T / n) c n w) := by
    simp only [trinomialDiscretePrice_def]; fun_prop
  rw [Measure.cdf_map (P_inf c hc) _ hm.aemeasurable x]; rfl

/-- Degree-5 cubature (`c = 3`) specialization of `tendsto_cdf_trinomialDiscretePrice`. -/
theorem tendsto_cdf_cubatureDiscretePrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P') (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        cubatureInfMeasure.real {w | trinomialDiscretePrice S₀ r σ (T / n) 3 n w ≤ x})
      atTop (𝓝 (ProbabilityTheory.cdf (P'.map fun ω' ↦
        TauCeti.Probability.geometricBrownianMotion S₀ r σ B ⟨T, hT.le⟩ ω') x)) := by
  simpa only [cubatureInfMeasure_def] using
    tendsto_cdf_trinomialDiscretePrice hS₀ r hσ hT (by norm_num : (1 : ℝ) ≤ 3) hB x

end OneDimCdfConvergence

/-! ### 2. European Put Option Convergence -/

section EuropeanPutConvergence

/-- Bridge identifying `trinomialEuropeanPutPrice` with a discounted expectation under
`P_inf c hc`. -/
theorem trinomialEuropeanPutPrice_eq_integral_P_inf (n : ℕ) (S₀ r σ T : ℝ)
    {c : ℝ} (hc : 1 ≤ c) (K : ℝ) :
    trinomialEuropeanPutPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K =
      Real.exp (-r * T) * ∫ w, ProbabilityTheory.callPayoff
        (trinomialDiscretePrice S₀ r σ (T / n) c n w) K ∂(P_inf c hc) := by
  rw [trinomialEuropeanPutPrice_eq_integral n S₀ r T _ _ _
      (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc) (trinomialDownProb_pos hc).le K,
    ← trinomialMeasure_def n c, ← map_prefix_P_inf hc n,
    integral_map (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  congr 1; exact integral_congr_ae (.of_forall fun w ↦ by
    dsimp only; rw [← trinomialDiscretePrice_eq_trinomialPathPrice S₀ r σ (T / n) c n w])

/-- Bridge identifying `trinomialEuropeanCallPrice` with a discounted expectation under
`P_inf c hc`. -/
theorem trinomialEuropeanCallPrice_eq_integral_P_inf (n : ℕ) (S₀ r σ T : ℝ)
    {c : ℝ} (hc : 1 ≤ c) (K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K =
      Real.exp (-r * T) * ∫ w, ProbabilityTheory.callPayoff
        K (trinomialDiscretePrice S₀ r σ (T / n) c n w) ∂(P_inf c hc) := by
  rw [trinomialEuropeanCallPrice_eq_integral n S₀ r T _ _ _
      (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc) (trinomialDownProb_pos hc).le K,
    ← trinomialMeasure_def n c, ← map_prefix_P_inf hc n,
    integral_map (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  congr 1; exact integral_congr_ae (.of_forall fun w ↦ by
    dsimp only; rw [← trinomialDiscretePrice_eq_trinomialPathPrice S₀ r σ (T / n) c n w])

private lemma trinomialDiscretePrice_pos {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ h c : ℝ) (n : ℕ)
    (w : ℕ → Fin 3) : 0 < trinomialDiscretePrice S₀ r σ h c n w := by
  rw [trinomialDiscretePrice_def]; exact mul_pos hS₀ (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- **European Put Option Price Convergence**: for `S₀, σ, T, K > 0` and `c ≥ 1`, the `n`-step
trinomial European put price converges to `TauCeti.BlackScholes.putPrice S₀ r σ K T` as
`n → ∞`. -/
theorem tendsto_trinomialEuropeanPutPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanPutPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K)
      atTop (𝓝 (TauCeti.BlackScholes.putPrice S₀ r σ K T)) := by
  have hB := ProbabilityTheory.isBrownianReal_gluedWienerProcess.toIsPreBrownianReal
  have hconv := tendstoInDistribution_trinomialDiscretePrice_gbm S₀ r σ hT.le hc hB
  have hφ_cont : Continuous fun x : ℝ ↦ ProbabilityTheory.callPayoff (max x 0) K := by
    simp_rw [ProbabilityTheory.callPayoff_apply]; fun_prop
  have hb : ∀ z : ℝ, 0 ≤ ProbabilityTheory.callPayoff (max z 0) K ∧
      ProbabilityTheory.callPayoff (max z 0) K ≤ K := fun z ↦ by
    rw [ProbabilityTheory.callPayoff_apply]
    exact ⟨le_max_right _ _, max_le (by linarith [le_max_right z 0]) hK.le⟩
  let φ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨_, hφ_cont⟩ K fun x y ↦ by
      rcases hb x with ⟨_, _⟩; rcases hb y with ⟨_, _⟩
      rw [Real.dist_eq, abs_le, ContinuousMap.coe_mk]; exact ⟨by linarith, by linarith⟩
  have hint_tend := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv) φ
  have hrhs : Real.exp (-r * T) * ∫ ω', φ (TauCeti.Probability.geometricBrownianMotion S₀ r σ
      ProbabilityTheory.gluedWienerProcess ⟨T, hT.le⟩ ω')
      ∂ProbabilityTheory.stdWienerInfinitePi = TauCeti.BlackScholes.putPrice S₀ r σ K T := by
    rw [blackScholes_putPrice_eq_discounted_integral hB hS₀ hK hσ hT]
    congr 1; refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
    change ProbabilityTheory.callPayoff (max _ 0) K = _
    rw [max_eq_left (TauCeti.Probability.geometricBrownianMotion_pos hS₀ r σ
      ProbabilityTheory.gluedWienerProcess ⟨T, hT.le⟩ ω').le]
  rw [← hrhs]
  refine (hint_tend.const_mul (Real.exp (-r * T))).congr fun n ↦ ?_
  rw [trinomialEuropeanPutPrice_eq_integral_P_inf n S₀ r σ T hc K]
  congr 1; refine integral_congr_ae (.of_forall fun w ↦ ?_)
  change ProbabilityTheory.callPayoff (max _ 0) K = _
  rw [max_eq_left (trinomialDiscretePrice_pos hS₀ r σ (T / n) c n w).le]

/-- Degree-5 cubature (`c = 3`) European put option price convergence. -/
theorem tendsto_cubatureTrinomialEuropeanPutPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanPutPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) 3) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) 3) (1 / 6) (2 / 3) (1 / 6) K)
      atTop (𝓝 (TauCeti.BlackScholes.putPrice S₀ r σ K T)) := by
  simpa only [trinomialUpProb_three, trinomialMidProb_three, trinomialDownProb_three] using
    tendsto_trinomialEuropeanPutPrice hS₀ r hσ hT (by norm_num : (1 : ℝ) ≤ 3) hK

/-- Jarrow--Rudd (`c = 1`) reduced binomial European put option price convergence. -/
theorem tendsto_jarrowRuddEuropeanPutPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanPutPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) 1) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) 1) (1 / 2) 0 (1 / 2) K)
      atTop (𝓝 (TauCeti.BlackScholes.putPrice S₀ r σ K T)) := by
  simpa only [trinomialUpProb_one, trinomialMidProb_one, trinomialDownProb_one] using
    tendsto_trinomialEuropeanPutPrice hS₀ r hσ hT le_rfl hK

private lemma blackTrinomialFactors_eq (σ h c : ℝ) :
    blackTrinomialUpFactor σ h c = trinomialUpFactor 0 σ h c ∧
      blackTrinomialMidFactor σ h = trinomialMidFactor 0 σ h ∧
      blackTrinomialDownFactor σ h c = trinomialDownFactor 0 σ h c := by
  simp only [blackTrinomialUpFactor_def, blackTrinomialMidFactor_def,
    blackTrinomialDownFactor_def, blackTrinomialUpLog_def, blackTrinomialMidLog_def,
    blackTrinomialDownLog_def, trinomialUpFactor_def, trinomialMidFactor_def,
    trinomialDownFactor_def, and_self]

/-- Zero-rate (`r = 0`) Black forward-rate trinomial put convergence. -/
theorem tendsto_blackTrinomialPutPrice_zero_rate {F₀ : ℝ} (hF₀ : 0 < F₀)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanPutPrice n F₀ 0 T
        (blackTrinomialUpFactor σ (T / n) c) (blackTrinomialMidFactor σ (T / n))
        (blackTrinomialDownFactor σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K)
      atTop (𝓝 (blackFuturesPutPrice F₀ 0 σ T K)) := by
  simp_rw [(blackTrinomialFactors_eq σ _ c).1, (blackTrinomialFactors_eq σ _ c).2.1,
    (blackTrinomialFactors_eq σ _ c).2.2]
  rw [blackFuturesPutPrice_zero_rate]
  simpa using tendsto_trinomialEuropeanPutPrice hF₀ 0 hσ hT hc hK

/-- Discounted Black trinomial futures put convergence to `blackFuturesPutPrice F₀ r σ T K`. -/
theorem tendsto_blackTrinomialPutPrice {F₀ : ℝ} (hF₀ : 0 < F₀) (r : ℝ)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ Real.exp (-r * T) * trinomialEuropeanPutPrice n F₀ 0 T
        (blackTrinomialUpFactor σ (T / n) c) (blackTrinomialMidFactor σ (T / n))
        (blackTrinomialDownFactor σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K)
      atTop (𝓝 (blackFuturesPutPrice F₀ r σ T K)) := by
  have h0 := tendsto_blackTrinomialPutPrice_zero_rate hF₀ hσ hT hc hK
  rw [blackFuturesPutPrice_zero_rate] at h0
  rw [blackFuturesPutPrice_def]
  simpa using h0.const_mul (Real.exp (-r * T))

end EuropeanPutConvergence

/-! ### 3. Martingale Product Limit, Undiscounted Residual, and Call Convergence -/

section MartingaleLimitAndCallConvergence

private lemma abs_log_one_add_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_abs := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, show (1 + x)⁻¹ - 1 = -x * (1 + x)⁻¹ by field_simp [hpos.ne']; ring] at hinv
  have hinv_le : (1 + x)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
  have hbound : -x * (1 + x)⁻¹ ≤ 2 * |x| :=
    (mul_le_mul_of_nonneg_right (neg_le_abs x) (inv_pos.mpr hpos).le).trans
      ((mul_le_mul_of_nonneg_left hinv_le (abs_nonneg x)).trans_eq (by ring))
  exact abs_le.mpr
    ⟨by linarith, hup.trans (le_trans (le_abs_self x) (by linarith [abs_nonneg x]))⟩

private lemma abs_trinomialMartingaleGap_le (r σ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 →
      |trinomialMartingaleGap r σ c h| ≤ K₀ * h ^ 2 := by
  obtain ⟨C, _, hbound⟩ := abs_trinomialMartingaleGap_sub_sq_le r σ hc
  refine ⟨|c - 3| / 24 * σ ^ 4 + C, by positivity, fun {h} hh0 hh1 ↦ ?_⟩
  have h2 : |((c - 3) / 24) * σ ^ 4 * h ^ 2| = (|c - 3| / 24 * σ ^ 4) * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
      abs_of_nonneg (by positivity : 0 ≤ σ ^ 4), abs_of_nonneg (sq_nonneg h)]
  have h3 : h ^ 3 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
  calc |trinomialMartingaleGap r σ c h|
      ≤ |trinomialMartingaleGap r σ c h - ((c - 3) / 24) * σ ^ 4 * h ^ 2| +
          |((c - 3) / 24) * σ ^ 4 * h ^ 2| := by
        simpa only [sub_zero] using
          abs_sub_le (trinomialMartingaleGap r σ c h) (((c - 3) / 24) * σ ^ 4 * h ^ 2) 0
    _ ≤ C * h ^ 3 + (|c - 3| / 24 * σ ^ 4) * h ^ 2 := add_le_add (hbound hh0 hh1) h2.le
    _ ≤ C * h ^ 2 + (|c - 3| / 24 * σ ^ 4) * h ^ 2 := by gcongr
    _ = (|c - 3| / 24 * σ ^ 4 + C) * h ^ 2 := by ring

/-- **Martingale Product Limit**: for `0 ≤ T` and `0 < c`, the `n`-step martingale factor
`trinomialMartingaleLHS r σ c (T / n) ^ n` converges to `1` as `n → ∞`. -/
theorem tendsto_trinomialMartingaleLHS_pow (r σ : ℝ) {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ ↦ trinomialMartingaleLHS r σ c (T / (n : ℝ)) ^ n) atTop (𝓝 1) := by
  obtain ⟨K₀, _, hgap_bound⟩ := abs_trinomialMartingaleGap_le r σ hc
  have hgap_tend := tendsto_trinomialMartingaleGap_div_nat r σ c T hc.ne'
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((tendsto_order.1 hgap_tend.abs).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le)
  let N : ℕ := max N₁ (max 1 (Nat.ceil T))
  have hlog_tend : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Real.log (trinomialMartingaleLHS r σ c (T / n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      (by rw [← mul_zero (2 * K₀ * T ^ 2)]
          exact tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * K₀ * T ^ 2))
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hTn_le1 : T / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr <| (Nat.le_ceil T).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
    have hlhs_eq : trinomialMartingaleLHS r σ c (T / n) =
        1 + trinomialMartingaleGap r σ c (T / n) := by rw [trinomialMartingaleGap_def]; ring
    rw [Real.norm_eq_abs, hlhs_eq, abs_mul, abs_of_nonneg hn_pos.le]
    calc (n : ℝ) * |Real.log (1 + trinomialMartingaleGap r σ c (T / n))|
        ≤ (n : ℝ) * (2 * |trinomialMartingaleGap r σ c (T / n)|) :=
          mul_le_mul_of_nonneg_left
            (abs_log_one_add_le_two_mul (hN₁ n (le_trans (le_max_left _ _) hn))) hn_pos.le
      _ ≤ (n : ℝ) * (2 * (K₀ * (T / (n : ℝ)) ^ 2)) := by
          gcongr; exact hgap_bound (div_nonneg hT hn_pos.le) hTn_le1
      _ = 2 * K₀ * T ^ 2 * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
  have hexp_tend : Tendsto
      (fun n : ℕ ↦ Real.exp ((n : ℝ) * Real.log (trinomialMartingaleLHS r σ c (T / n))))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hlog_tend
  refine hexp_tend.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hlhs_pos : 0 < trinomialMartingaleLHS r σ c (T / n) := by
    have h1 := (abs_le.mp (hN₁ n (le_trans (le_max_left _ _) hn))).1
    rw [trinomialMartingaleGap_def] at h1; linarith
  rw [Real.exp_nat_mul, Real.exp_log hlhs_pos]

/-- Undiscounted martingale condition residual
`|(p_u u_0 + p_m m_0 + p_d d_0) - exp (r h)|`. -/
noncomputable def undiscountedMartingaleResidual (r σ c h : ℝ) : ℝ :=
  |(trinomialUpProb c * trinomialUpFactor r σ h c +
      trinomialMidProb c * trinomialMidFactor r σ h +
      trinomialDownProb c * trinomialDownFactor r σ h c) - Real.exp (r * h)|

/-- Definitional formula for `undiscountedMartingaleResidual`. -/
@[grind =] theorem undiscountedMartingaleResidual_def (r σ c h : ℝ) :
    undiscountedMartingaleResidual r σ c h =
      |(trinomialUpProb c * trinomialUpFactor r σ h c +
          trinomialMidProb c * trinomialMidFactor r σ h +
          trinomialDownProb c * trinomialDownFactor r σ h c) - Real.exp (r * h)| := by rfl

/-- Exact factorization `undiscountedMartingaleResidual r σ c h =
Real.exp (r * h) * |trinomialMartingaleGap r σ c h|`. -/
theorem undiscountedMartingaleResidual_eq (r σ c h : ℝ) :
    undiscountedMartingaleResidual r σ c h =
      Real.exp (r * h) * |trinomialMartingaleGap r σ c h| := by
  rw [undiscountedMartingaleResidual_def,
    show (trinomialUpProb c * trinomialUpFactor r σ h c +
        trinomialMidProb c * trinomialMidFactor r σ h +
        trinomialDownProb c * trinomialDownFactor r σ h c) - Real.exp (r * h) =
      Real.exp (r * h) * trinomialMartingaleGap r σ c h by
      rw [trinomialMartingaleGap_def, trinomialMartingaleLHS_def, mul_sub, ← mul_assoc,
        ← Real.exp_add, show r * h + -r * h = 0 by ring, Real.exp_zero, one_mul, mul_one],
    abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Vanishing of `undiscountedMartingaleResidual r σ c h → 0` as `h → 0` for `c ≠ 0`. -/
theorem tendsto_undiscountedMartingaleResidual (r σ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (undiscountedMartingaleResidual r σ c) (𝓝 0) (𝓝 0) := by
  rw [funext (undiscountedMartingaleResidual_eq r σ c)]
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp (r * h)) (𝓝 0) (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      (Real.continuous_exp.comp (continuous_const_mul r)).tendsto 0
  simpa only [one_mul, abs_zero] using
    hexp.mul (tendsto_trinomialMartingaleGap_zero r σ c hc).abs

private lemma isBigO_exp_mul_one (r : ℝ) :
    (fun h : ℝ ↦ Real.exp (r * h)) =O[𝓝[≥] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((Real.continuous_exp.comp (continuous_const_mul r)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).isBigO_one ℝ

/-- Second-order asymptotic rate `O(h ^ 2)` of `undiscountedMartingaleResidual` as `h → 0⁺` for
any `0 < c`. -/
theorem undiscountedMartingaleResidual_isBigO_sq (r σ : ℝ) {c : ℝ} (hc : 0 < c) :
    undiscountedMartingaleResidual r σ c =O[𝓝[≥] 0] (fun h : ℝ ↦ h ^ 2) :=
  ((isBigO_exp_mul_one r).mul (trinomialMartingaleGap_isBigO_sq r σ hc).norm_left).congr'
    (.of_forall fun _ ↦ by simp [undiscountedMartingaleResidual_eq]) (.of_forall fun _ ↦ by simp)

/-- Cubature `O(h ^ 3)` cancellation (`c = 3`):
`undiscountedMartingaleResidual r σ 3 h = O(h ^ 3)` as `h → 0⁺`. -/
theorem undiscountedMartingaleResidual_three_isBigO_cube (r σ : ℝ) :
    undiscountedMartingaleResidual r σ 3 =O[𝓝[≥] 0] (fun h : ℝ ↦ h ^ 3) :=
  ((isBigO_exp_mul_one r).mul (trinomialMartingaleGap_three_isBigO_cube r σ).norm_left).congr'
    (.of_forall fun _ ↦ by simp [undiscountedMartingaleResidual_eq]) (.of_forall fun _ ↦ by simp)

/-- Put--call parity identity expressing the `n`-step trinomial European call price in terms of
the put price and `trinomialMartingaleLHS r σ c (T / n) ^ n` (`n ≥ 1`, `c ≠ 0`). -/
theorem trinomialEuropeanCallPrice_sub_putPrice_eq_martingaleLHS_pow
    {n : ℕ} (hn : 1 ≤ n) (S₀ r σ T : ℝ) {c : ℝ} (hc : c ≠ 0) (K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K -
      trinomialEuropeanPutPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K =
      S₀ * trinomialMartingaleLHS r σ c (T / n) ^ n - Real.exp (-r * T) * K := by
  rw [trinomialEuropeanCallPrice_sub_putPrice n S₀ r T _ _ _
    (trinomialUpProb_add_mid_add_down hc) K]
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.exp (-r * T) = (Real.exp (-r * (T / n))) ^ n by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hn0],
    mul_comm (Real.exp (-r * (T / n)) ^ n) S₀, mul_assoc, ← mul_pow,
    ← trinomialMartingaleLHS_def]

/-- **European Call Option Price Convergence**: for `S₀, σ, T, K > 0` and `c ≥ 1`, the `n`-step
trinomial European call price converges to `TauCeti.BlackScholes.callPrice S₀ r σ K T` as
`n → ∞`. -/
theorem tendsto_trinomialEuropeanCallPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanCallPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K)
      atTop (𝓝 (TauCeti.BlackScholes.callPrice S₀ r σ K T)) := by
  have hcomb := ((tendsto_trinomialEuropeanPutPrice hS₀ r hσ hT hc hK).add
    ((tendsto_trinomialMartingaleLHS_pow r σ (zero_lt_one.trans_le hc) hT.le).const_mul
      S₀)).sub_const (Real.exp (-r * T) * K)
  rw [show TauCeti.BlackScholes.putPrice S₀ r σ K T + S₀ * 1 - Real.exp (-r * T) * K =
      TauCeti.BlackScholes.callPrice S₀ r σ K T by
    linarith [TauCeti.BlackScholes.callPrice_sub_putPrice S₀ r σ K T]] at hcomb
  refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  linarith [trinomialEuropeanCallPrice_sub_putPrice_eq_martingaleLHS_pow
    hn S₀ r σ T (zero_lt_one.trans_le hc).ne' K]

/-- Degree-5 cubature (`c = 3`) European call option price convergence. -/
theorem tendsto_cubatureTrinomialEuropeanCallPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanCallPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) 3) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) 3) (1 / 6) (2 / 3) (1 / 6) K)
      atTop (𝓝 (TauCeti.BlackScholes.callPrice S₀ r σ K T)) := by
  simpa only [trinomialUpProb_three, trinomialMidProb_three, trinomialDownProb_three] using
    tendsto_trinomialEuropeanCallPrice hS₀ r hσ hT (by norm_num : (1 : ℝ) ≤ 3) hK

/-- Jarrow--Rudd (`c = 1`) reduced binomial European call option price convergence. -/
theorem tendsto_jarrowRuddEuropeanCallPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanCallPrice n S₀ r T
        (trinomialUpFactor r σ (T / n) 1) (trinomialMidFactor r σ (T / n))
        (trinomialDownFactor r σ (T / n) 1) (1 / 2) 0 (1 / 2) K)
      atTop (𝓝 (TauCeti.BlackScholes.callPrice S₀ r σ K T)) := by
  simpa only [trinomialUpProb_one, trinomialMidProb_one, trinomialDownProb_one] using
    tendsto_trinomialEuropeanCallPrice hS₀ r hσ hT le_rfl hK

/-- Zero-rate (`r = 0`) Black forward-rate trinomial call convergence. -/
theorem tendsto_blackTrinomialCallPrice_zero_rate {F₀ : ℝ} (hF₀ : 0 < F₀)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ trinomialEuropeanCallPrice n F₀ 0 T
        (blackTrinomialUpFactor σ (T / n) c) (blackTrinomialMidFactor σ (T / n))
        (blackTrinomialDownFactor σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K)
      atTop (𝓝 (blackFuturesCallPrice F₀ 0 σ T K)) := by
  simp_rw [(blackTrinomialFactors_eq σ _ c).1, (blackTrinomialFactors_eq σ _ c).2.1,
    (blackTrinomialFactors_eq σ _ c).2.2]
  rw [blackFuturesCallPrice_zero_rate]
  simpa using tendsto_trinomialEuropeanCallPrice hF₀ 0 hσ hT hc hK

/-- Discounted Black trinomial futures call convergence to `blackFuturesCallPrice F₀ r σ T K`. -/
theorem tendsto_blackTrinomialCallPrice {F₀ : ℝ} (hF₀ : 0 < F₀) (r : ℝ)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ Real.exp (-r * T) * trinomialEuropeanCallPrice n F₀ 0 T
        (blackTrinomialUpFactor σ (T / n) c) (blackTrinomialMidFactor σ (T / n))
        (blackTrinomialDownFactor σ (T / n) c)
        (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) K)
      atTop (𝓝 (blackFuturesCallPrice F₀ r σ T K)) := by
  have h0 := tendsto_blackTrinomialCallPrice_zero_rate hF₀ hσ hT hc hK
  rw [blackFuturesCallPrice_zero_rate] at h0
  rw [blackFuturesCallPrice_def]
  simpa using h0.const_mul (Real.exp (-r * T))

end MartingaleLimitAndCallConvergence

/-! ### 4. FTAP I and Small-`h` Calibrated American Call Convergence -/

section FundamentalTheoremAndCalibratedAmerican

/-- **First Fundamental Theorem of Asset Pricing for the Trinomial Tree**: for `0 < S₀, u₀, m₀, d₀`,
`1 ≤ n`, and strictly positive physical weights `p_u, p_m, p_d > 0` summing to `1`, the `n`-step
trinomial market is arbitrage-free iff there exist strictly positive risk-neutral weights
`q_u, q_m, q_d > 0` summing to `1` satisfying `exp (r * h) = q_u * u₀ + q_m * m₀ + q_d * d₀`. -/
theorem isArbitrageFreeMarket_trinomial_iff {S₀ : ℝ} (hS₀ : 0 < S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) {n : ℕ} (hn : 1 ≤ n)
    {p_u p_m p_d : ℝ} (hpu : 0 < p_u) (hpm : 0 < p_m) (hpd : 0 < p_d)
    (hpsum : p_u + p_m + p_d = 1) :
    ProbabilityTheory.IsArbitrageFreeMarket (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) n
        (fun k _ ↦ Real.exp (r * ((min k n : ℕ) : ℝ) * h))
        (fun _ : Unit ↦ trinomialPrefixStock S₀ u₀ m₀ d₀) ↔
      ∃ q_u q_m q_d : ℝ, 0 < q_u ∧ 0 < q_m ∧ 0 < q_d ∧ q_u + q_m + q_d = 1 ∧
        Real.exp (r * h) = q_u * u₀ + q_m * m₀ + q_d * d₀ := by
  have hPprob := isProbabilityMeasure_trinomialPathMeasure (n := n) hpu.le hpm.le hpd.le hpsum
  have hP_pos := trinomialPathMeasure_singleton_ne_zero n hpu hpm hpd
  have hadp : ∀ (i : Unit), ∀ k ≤ n, StronglyMeasurable[trinomialFiltration n k]
      (ProbabilityTheory.discountedAssetPrice
        (fun m (_ : Fin n → Fin 3) ↦ Real.exp (r * ((min m n : ℕ) : ℝ) * h))
        (fun _ : Unit ↦ trinomialPrefixStock S₀ u₀ m₀ d₀) i k) := fun _ k _ ↦ by
    convert stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n k using 1
    ext w; rw [ProbabilityTheory.discountedAssetPrice_apply, discountedTrinomialStock_def,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm]; congr 2; ring
  rw [ProbabilityTheory.isArbitrageFreeMarket_iff_exists_emm hP_pos hadp]
  refine ⟨fun ⟨Q, hemm⟩ ↦ ?_, fun ⟨q_u, q_m, q_d, hqu, hqm, hqd, hqsum, hmart⟩ ↦
    ⟨trinomialPathMeasure n q_u q_m q_d, (isEquivalentMartingaleMeasure_trinomial_iff hS₀ r h
      hu₀ hm₀ hd₀ hn hpu hpm hpd hqu hqm hqd hqsum).mpr hmart⟩⟩
  have : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  have hQ_pos : ∀ w : Fin n → Fin 3, 0 < Q.real {w} := fun w ↦
    ENNReal.toReal_pos (fun h0 ↦ hP_pos w (hemm.absolutelyContinuous_left h0))
      (measure_ne_top Q {w})
  let i₀ : Fin n := ⟨0, hn⟩; let Su : Set (Fin n → Fin 3) := {w | w i₀ = stepUp}
  let Sm : Set (Fin n → Fin 3) := {w | w i₀ = stepMid}
  let Sd : Set (Fin n → Fin 3) := {w | w i₀ = stepDown}
  have hdisj {a b : Fin 3} (hab : a ≠ b) :
      Disjoint {w : Fin n → Fin 3 | w i₀ = a} {w | w i₀ = b} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.symm.trans h2)
  have hqsum : Q.real Su + Q.real Sm + Q.real Sd = 1 := by
    have h3 : (Su ∪ Sm) ∪ Sd = Set.univ := by
      ext w; simp only [Set.mem_union, Set.mem_univ, iff_true, Su, Sm, Sd, Set.mem_ofPred_eq]
      rcases fin3_eq_step (w i₀) with h | h | h
      exacts [Or.inr h, Or.inl (Or.inr h), Or.inl (Or.inl h)]
    rw [← measureReal_union (μ := Q) (hdisj (by decide)) MeasurableSet.of_discrete,
      ← measureReal_union (μ := Q)
        ((hdisj (by decide)).union_left (hdisj (by decide))) MeasurableSet.of_discrete,
      h3, probReal_univ]
  have hint_eq : _ = S₀ := (integral_condExp ((trinomialFiltration n).le 0)).symm.trans
    ((integral_congr_ae (hemm.condExp_discountedAssetPrice () hn)).trans (by
      simp [ProbabilityTheory.discountedAssetPrice_apply]))
  rw [integral_congr_ae (.of_forall fun w ↦
      show ProbabilityTheory.discountedAssetPrice _ _ () 1 w =
          (Real.exp (-r * h) * S₀) * (u₀ * Su.indicator (fun _ ↦ (1 : ℝ)) w +
            m₀ * Sm.indicator (fun _ ↦ (1 : ℝ)) w + d₀ * Sd.indicator (fun _ ↦ (1 : ℝ)) w) from by
        rw [ProbabilityTheory.discountedAssetPrice_apply,
          trinomialPrefixStock_succ S₀ u₀ m₀ d₀ hn w, trinomialPrefixStock_zero, min_eq_left hn,
          Nat.cast_one, mul_one, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
        rcases fin3_eq_step (w i₀) with hw | hw | hw <;>
          · simp [i₀, Su, Sm, Sd, hw]
            simp [hw, i₀, stepUp_def, stepMid_def, stepDown_def]; ring)] at hint_eq
  simp only [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
    setIntegral_const, smul_eq_mul, mul_one] at hint_eq
  have hmul : Real.exp (-r * h) * (Q.real Su * u₀ + Q.real Sm * m₀ + Q.real Sd * d₀) = 1 :=
    mul_left_cancel₀ hS₀.ne' (by linarith)
  have hmart : Real.exp (r * h) = Q.real Su * u₀ + Q.real Sm * m₀ + Q.real Sd * d₀ := calc
    Real.exp (r * h) = (Real.exp (r * h) * Real.exp (-r * h)) *
        (Q.real Su * u₀ + Q.real Sm * m₀ + Q.real Sd * d₀) := by rw [mul_assoc, hmul, mul_one]
    _ = _ := by rw [← Real.exp_add, show r * h + -r * h = 0 by ring, Real.exp_zero, one_mul]
  have hpos_of : ∀ s : Fin 3, 0 < Q.real {w | w i₀ = s} := fun s ↦
    lt_of_lt_of_le (hQ_pos (fun _ ↦ s)) (measureReal_mono (Set.singleton_subset_iff.mpr rfl))
  exact ⟨Q.real Su, Q.real Sm, Q.real Sd,
    hpos_of stepUp, hpos_of stepMid, hpos_of stepDown, hqsum, hmart⟩

/-- Simplified FTAP I criterion under `d₀ ≤ m₀ ≤ u₀` and `d₀ < u₀`: the `n`-step trinomial
market is arbitrage-free iff `d₀ < exp (r * h) < u₀`. -/
theorem isArbitrageFreeMarket_trinomial_iff_lt {S₀ : ℝ} (hS₀ : 0 < S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀)
    (hdm : d₀ ≤ m₀) (hmu : m₀ ≤ u₀) (hdu : d₀ < u₀) {n : ℕ} (hn : 1 ≤ n)
    {p_u p_m p_d : ℝ} (hpu : 0 < p_u) (hpm : 0 < p_m) (hpd : 0 < p_d)
    (hpsum : p_u + p_m + p_d = 1) :
    ProbabilityTheory.IsArbitrageFreeMarket (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) n
        (fun k _ ↦ Real.exp (r * ((min k n : ℕ) : ℝ) * h))
        (fun _ : Unit ↦ trinomialPrefixStock S₀ u₀ m₀ d₀) ↔
      d₀ < Real.exp (r * h) ∧ Real.exp (r * h) < u₀ := by
  rw [isArbitrageFreeMarket_trinomial_iff hS₀ r h hu₀ hm₀ hd₀ hn hpu hpm hpd hpsum]
  refine ⟨fun ⟨_, _, _, _, _, _, _, hmart⟩ ↦ ?_, fun ⟨hd_lt, hlt_u⟩ ↦ ?_⟩
  · rw [hmart]; exact ⟨by nlinarith, by nlinarith⟩
  · let e := Real.exp (r * h); have hud : 0 < u₀ - d₀ := sub_pos.mpr hdu
    let q_m := min (1 / 2) (min ((e - d₀) / (2 * (u₀ - d₀))) ((u₀ - e) / (2 * (u₀ - d₀))))
    have hqm_pos : 0 < q_m := lt_min (by norm_num)
      (lt_min (div_pos (sub_pos.mpr hd_lt) (by positivity))
        (div_pos (sub_pos.mpr hlt_u) (by positivity)))
    have hqm1 : q_m ≤ (e - d₀) / (2 * (u₀ - d₀)) := (min_le_right _ _).trans (min_le_left _ _)
    have hqm2 : q_m ≤ (u₀ - e) / (2 * (u₀ - d₀)) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (u₀ - d₀))).mp hqm1
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (u₀ - d₀))).mp hqm2
    have hlow : d₀ * (1 - q_m) + m₀ * q_m < e := by
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hmu d₀) hqm_pos.le, sub_pos.mpr hd_lt]
    have hhigh : e < u₀ * (1 - q_m) + m₀ * q_m := by
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hdm u₀) hqm_pos.le, sub_pos.mpr hlt_u]
    refine ⟨calibratedTrinomialUpProb r h u₀ m₀ d₀ q_m, q_m,
      calibratedTrinomialDownProb r h u₀ m₀ d₀ q_m, ?_, hqm_pos, ?_, ?_, ?_⟩ <;>
      simp only [calibratedTrinomialUpProb_def, calibratedTrinomialDownProb_def]
    · exact div_pos (by linarith) hud
    · exact div_pos (by linarith) hud
    · field_simp [hud.ne']; ring
    · field_simp [hud.ne']; ring

/-- **Small-`h` Risk-Neutral Calibration & `O(h √h)` Perturbation Bound (`1 ≤ c`)**: for any
`r : ℝ`, `σ > 0`, and `1 ≤ c`, there exist `h₀ > 0` and `C ≥ 0` such that for every `0 < h < h₀`,
the calibrated probabilities `q_u` and `q_d` satisfy `0 < q_u`, `0 ≤ p_m`, `0 < q_d`,
`q_u + p_m + q_d = 1`, `exp (r * h) = q_u * u₀ + p_m * m₀ + q_d * d₀`, `d₀ < exp (r * h) < u₀`,
and `|q_u - p_u| ≤ C * h * √h`, `|q_d - p_d| ≤ C * h * √h`. -/
theorem exists_calibrated_riskNeutral_trinomialProbs_of_small_h (r : ℝ)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 1 ≤ c) :
    ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h < h₀ →
      let u₀ := trinomialUpFactor r σ h c; let m₀ := trinomialMidFactor r σ h
      let d₀ := trinomialDownFactor r σ h c; let p_u := trinomialUpProb c
      let p_m := trinomialMidProb c; let p_d := trinomialDownProb c
      let q_u := calibratedTrinomialUpProb r h u₀ m₀ d₀ p_m
      let q_d := calibratedTrinomialDownProb r h u₀ m₀ d₀ p_m
      0 < q_u ∧ 0 ≤ p_m ∧ 0 < q_d ∧ q_u + p_m + q_d = 1 ∧
        Real.exp (r * h) = q_u * u₀ + p_m * m₀ + q_d * d₀ ∧
        d₀ < Real.exp (r * h) ∧ Real.exp (r * h) < u₀ ∧
        |q_u - p_u| ≤ C * h * Real.sqrt h ∧ |q_d - p_d| ≤ C * h * Real.sqrt h := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨K₀, _, hgap⟩ := abs_trinomialMartingaleGap_le r σ hc_pos
  let denom_lb : ℝ := Real.exp (-|r - σ ^ 2 / 2|) * σ * Real.sqrt c
  have hdenom_pos : 0 < denom_lb := by positivity
  let C : ℝ := Real.exp |r| * K₀ / denom_lb; have hC_nn : 0 ≤ C := by positivity
  refine ⟨min 1 (1 / (2 * c * (C + 1))), C, lt_min zero_lt_one (by positivity), hC_nn,
    fun {h} hh_pos hh_lt ↦ ?_⟩
  have hh_le1 : h ≤ 1 := (hh_lt.trans_le (min_le_left _ _)).le
  let u₀ := trinomialUpFactor r σ h c; let m₀ := trinomialMidFactor r σ h
  let d₀ := trinomialDownFactor r σ h c; let p_u := trinomialUpProb c
  let p_m := trinomialMidProb c; let p_d := trinomialDownProb c
  let q_u := calibratedTrinomialUpProb r h u₀ m₀ d₀ p_m
  let q_d := calibratedTrinomialDownProb r h u₀ m₀ d₀ p_m
  have hd_m := trinomialDownFactor_lt_trinomialMidFactor r hσ hh_pos hc_pos
  have hm_u := trinomialMidFactor_lt_trinomialUpFactor r hσ hh_pos hc_pos
  have hud_pos : 0 < u₀ - d₀ := sub_pos.mpr (hd_m.trans hm_u)
  have hud_lb : denom_lb * Real.sqrt h ≤ u₀ - d₀ := by
    let x : ℝ := σ * Real.sqrt (c * h); have hx_nn : 0 ≤ x := by positivity
    have hexp_x : x ≤ Real.exp x - Real.exp (-x) := by
      linarith [Real.add_one_le_exp x, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nn)]
    have hm₀_lb : Real.exp (-|r - σ ^ 2 / 2|) ≤ m₀ := by
      simp only [m₀, trinomialMidFactor_def, trinomialMidLog_def]
      exact Real.exp_le_exp.mpr (by
        nlinarith [neg_abs_le (r - σ ^ 2 / 2), abs_nonneg (r - σ ^ 2 / 2), hh_pos.le, hh_le1])
    have hud_fac : u₀ - d₀ = m₀ * (Real.exp x - Real.exp (-x)) := by
      simp only [u₀, m₀, d₀, trinomialUpFactor_def, trinomialMidFactor_def,
        trinomialDownFactor_def, trinomialUpLog_def, trinomialMidLog_def,
        trinomialDownLog_def, x]
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc denom_lb * Real.sqrt h = Real.exp (-|r - σ ^ 2 / 2|) * x := by
          dsimp [denom_lb, x]; rw [Real.sqrt_mul hc_pos.le]; ring
      _ ≤ m₀ * (Real.exp x - Real.exp (-x)) :=
          mul_le_mul hm₀_lb hexp_x hx_nn (trinomialMidFactor_pos r σ h).le
      _ = u₀ - d₀ := hud_fac.symm
  have hexp_ub : Real.exp (r * h) ≤ Real.exp |r| := Real.exp_le_exp.mpr
    (by have := le_abs_self r; have := neg_abs_le r; nlinarith)
  have hsum_p : p_u + p_m + p_d = 1 := trinomialUpProb_add_mid_add_down hc_pos.ne'
  have hq_diff : q_u - p_u = -Real.exp (r * h) * trinomialMartingaleGap r σ c h / (u₀ - d₀) := by
    have hmart : p_u * u₀ + p_m * m₀ + p_d * d₀ =
        Real.exp (r * h) * (1 + trinomialMartingaleGap r σ c h) := by
      rw [trinomialMartingaleGap_def, trinomialMartingaleLHS_def, add_sub_cancel, ← mul_assoc,
        ← Real.exp_add, show r * h + -r * h = 0 by ring, Real.exp_zero, one_mul]
    simp only [q_u, calibratedTrinomialUpProb_def, show 1 - p_m = p_u + p_d by linarith]
    field_simp [hud_pos.ne']; linarith
  have hsum_q : q_u + p_m + q_d = 1 := by
    simp only [q_u, q_d, calibratedTrinomialUpProb_def, calibratedTrinomialDownProb_def]
    field_simp [hud_pos.ne']; ring
  have hqu_abs : |q_u - p_u| ≤ C * h * Real.sqrt h := by
    rw [hq_diff, abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hud_pos]
    calc Real.exp (r * h) * |trinomialMartingaleGap r σ c h| / (u₀ - d₀)
        ≤ Real.exp |r| * (K₀ * h ^ 2) / (denom_lb * Real.sqrt h) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hexp_ub (hgap hh_pos.le hh_le1) (abs_nonneg _) (Real.exp_pos _).le)
            (mul_pos hdenom_pos (Real.sqrt_pos.mpr hh_pos)) hud_lb
      _ = C * h * Real.sqrt h := by
          dsimp [C]; field_simp [hdenom_pos.ne', (Real.sqrt_pos.mpr hh_pos).ne']
          nlinarith [Real.sq_sqrt hh_pos.le]
  have hqd_abs : |q_d - p_d| ≤ C * h * Real.sqrt h := by
    rwa [show q_d - p_d = -(q_u - p_u) by linarith, abs_neg]
  have hsmall : C * h * Real.sqrt h < 1 / (2 * c) := by
    have hle : C * h * Real.sqrt h ≤ C * h := by
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hh_le1) (mul_nonneg hC_nn hh_pos.le)
    have hlt4 := (lt_div_iff₀ (by positivity : 0 < 2 * c * (C + 1))).mp
      (hh_lt.trans_le (min_le_right _ _))
    exact (lt_div_iff₀ (by positivity : 0 < 2 * c)).mpr (by nlinarith)
  have hqu_pos : 0 < q_u := by
    linarith [(abs_lt.mp (trinomialUpProb_def c ▸ hqu_abs.trans_lt hsmall)).1]
  have hqd_pos : 0 < q_d := by
    linarith [(abs_lt.mp (trinomialDownProb_def c ▸ hqd_abs.trans_lt hsmall)).1]
  have hmart_q : Real.exp (r * h) = q_u * u₀ + p_m * m₀ + q_d * d₀ := by
    simp only [q_u, q_d, calibratedTrinomialUpProb_def, calibratedTrinomialDownProb_def]
    field_simp [hud_pos.ne']; ring
  have hd_lt : d₀ < Real.exp (r * h) := by
    have hdiff : Real.exp (r * h) - d₀ = q_u * (u₀ - d₀) + p_m * (m₀ - d₀) := by
      linear_combination hmart_q - d₀ * hsum_q.symm
    linarith [add_pos_of_pos_of_nonneg (mul_pos hqu_pos hud_pos)
      (mul_nonneg (trinomialMidProb_nonneg hc) (sub_nonneg.mpr hd_m.le))]
  have hlt_u : Real.exp (r * h) < u₀ := by
    have hdiff : u₀ - Real.exp (r * h) = q_d * (u₀ - d₀) + p_m * (u₀ - m₀) := by
      linear_combination u₀ * hsum_q.symm - hmart_q
    linarith [add_pos_of_pos_of_nonneg (mul_pos hqd_pos hud_pos)
      (mul_nonneg (trinomialMidProb_nonneg hc) (sub_nonneg.mpr hm_u.le))]
  exact ⟨hqu_pos, trinomialMidProb_nonneg hc, hqd_pos, hsum_q, hmart_q, hd_lt, hlt_u,
    hqu_abs, hqd_abs⟩

/-- **Small-`h` Strictly Positive Risk-Neutral Calibration (`1 < c`)**: strengthens
`exists_calibrated_riskNeutral_trinomialProbs_of_small_h` with `0 < trinomialMidProb c`. -/
theorem exists_strictlyPos_riskNeutral_trinomialProbs_of_small_h (r : ℝ)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 1 < c) :
    ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h < h₀ →
      let u₀ := trinomialUpFactor r σ h c; let m₀ := trinomialMidFactor r σ h
      let d₀ := trinomialDownFactor r σ h c; let p_u := trinomialUpProb c
      let p_m := trinomialMidProb c; let p_d := trinomialDownProb c
      let q_u := calibratedTrinomialUpProb r h u₀ m₀ d₀ p_m
      let q_d := calibratedTrinomialDownProb r h u₀ m₀ d₀ p_m
      0 < q_u ∧ 0 < p_m ∧ 0 < q_d ∧ q_u + p_m + q_d = 1 ∧
        Real.exp (r * h) = q_u * u₀ + p_m * m₀ + q_d * d₀ ∧
        d₀ < Real.exp (r * h) ∧ Real.exp (r * h) < u₀ ∧
        |q_u - p_u| ≤ C * h * Real.sqrt h ∧ |q_d - p_d| ≤ C * h * Real.sqrt h := by
  obtain ⟨h₀, C, hh₀, hC, H⟩ := exists_calibrated_riskNeutral_trinomialProbs_of_small_h r hσ hc.le
  refine ⟨h₀, C, hh₀, hC, fun hh_pos hh_lt ↦ ?_⟩
  rcases H hh_pos hh_lt with ⟨hqu, _, hqd, hsum, hmart, hd_lt, hlt_u, hbd1, hbd2⟩
  exact ⟨hqu, trinomialMidProb_pos hc, hqd, hsum, hmart, hd_lt, hlt_u, hbd1, hbd2⟩

/-- For `1 < c` and `0 < σ`, the physical `n`-step trinomial market is arbitrage-free for all
sufficiently small step sizes `0 < h < h₀`. -/
theorem isArbitrageFreeMarket_trinomial_of_small_h {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 1 < c) :
    ∃ h₀ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {h : ℝ}, 0 < h → h < h₀ →
      ProbabilityTheory.IsArbitrageFreeMarket (trinomialFiltration n) (trinomialMeasure n c) n
        (fun k _ ↦ Real.exp (r * ((min k n : ℕ) : ℝ) * h))
        (fun _ : Unit ↦ trinomialPrefixStock S₀ (trinomialUpFactor r σ h c)
          (trinomialMidFactor r σ h) (trinomialDownFactor r σ h c)) := by
  obtain ⟨h₀, _, hh₀, _, H⟩ := exists_strictlyPos_riskNeutral_trinomialProbs_of_small_h r hσ hc
  refine ⟨h₀, hh₀, fun {n} hn {h} hh_pos hh_lt ↦ ?_⟩
  rcases H hh_pos hh_lt with ⟨hqu, hqm, hqd, hsum, hmart, _, _, _, _⟩
  rw [trinomialMeasure_def]
  exact (isArbitrageFreeMarket_trinomial_iff hS₀ r h (trinomialUpFactor_pos _ _ _ _)
    (trinomialMidFactor_pos _ _ _) (trinomialDownFactor_pos _ _ _ _) hn
    (trinomialUpProb_pos hc.le) (trinomialMidProb_pos hc) (trinomialDownProb_pos hc.le)
    (trinomialUpProb_add_mid_add_down_of_one_le hc.le)).mpr ⟨_, _, _, hqu, hqm, hqd, hsum, hmart⟩

/-- **Total-variation telescoping bound on `Fin n → Fin 3`**: for probability triples
`(q_u, q_m, q_d)` and `(p_u, p_m, p_d)`, `∑ w, |wordProb q_u q_m q_d w - wordProb p_u p_m p_d w|`
is bounded by `n * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|)`. -/
theorem sum_abs_wordProb_sub_le (n : ℕ) {q_u q_m q_d p_u p_m p_d : ℝ}
    (hqu : 0 ≤ q_u) (hqm : 0 ≤ q_m) (hqd : 0 ≤ q_d) (hqsum : q_u + q_m + q_d = 1)
    (hpu : 0 ≤ p_u) (hpm : 0 ≤ p_m) (hpd : 0 ≤ p_d) (hpsum : p_u + p_m + p_d = 1) :
    ∑ w : Fin n → Fin 3, |wordProb q_u q_m q_d w - wordProb p_u p_m p_d w| ≤
      (n : ℝ) * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|) := by
  induction n with
  | zero => simp [wordProb_eq_prod]
  | succ m ih =>
    let qf := trinomialStepFactor q_u q_m q_d; let pf := trinomialStepFactor p_u p_m p_d
    have hsplit : (∑ w : Fin (m + 1) → Fin 3,
        |wordProb q_u q_m q_d w - wordProb p_u p_m p_d w|) =
        ∑ s : Fin 3, ∑ u : Fin m → Fin 3,
          |qf s * wordProb q_u q_m q_d u - pf s * wordProb p_u p_m p_d u| := by
      rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ Fin 3) 0),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Fin.insertNthEquiv_apply, wordProb_eq_prod]; dsimp only [qf, pf]
      rw [Fin.prod_univ_succAbove _ 0, Fin.prod_univ_succAbove _ 0]
      simp [Fin.insertNth_apply_same]
    have hsum_qf : ∑ s : Fin 3, |qf s - pf s| = |q_u - p_u| + |q_m - p_m| + |q_d - p_d| := by
      rw [Fin.sum_univ_three]; change |qf 0 - pf 0| + |qf 1 - pf 1| + |qf 2 - pf 2| = _
      rw [← stepDown_def, ← stepMid_def, ← stepUp_def]
      simp only [qf, pf, trinomialStepFactor_down, trinomialStepFactor_mid,
        trinomialStepFactor_up]; ring
    have hsum_pf : ∑ s : Fin 3, pf s = 1 := by
      rw [Fin.sum_univ_three]; change pf 0 + pf 1 + pf 2 = 1
      rw [← stepDown_def, ← stepMid_def, ← stepUp_def]
      simp only [pf, trinomialStepFactor_down, trinomialStepFactor_mid,
        trinomialStepFactor_up]; linarith
    calc _ = ∑ s : Fin 3, ∑ u : Fin m → Fin 3,
          |qf s * wordProb q_u q_m q_d u - pf s * wordProb p_u p_m p_d u| := hsplit
      _ ≤ ∑ s : Fin 3, ∑ u : Fin m → Fin 3, (|qf s - pf s| * wordProb q_u q_m q_d u +
            pf s * |wordProb q_u q_m q_d u - wordProb p_u p_m p_d u|) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun u _ ↦ by
            rw [show qf s * wordProb q_u q_m q_d u - pf s * wordProb p_u p_m p_d u =
              (qf s - pf s) * wordProb q_u q_m q_d u +
                pf s * (wordProb q_u q_m q_d u - wordProb p_u p_m p_d u) by ring]
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (wordProb_nonneg hqu hqm hqd u),
              abs_of_nonneg (trinomialStepFactor_nonneg hpu hpm hpd s)]
      _ = (∑ s : Fin 3, |qf s - pf s|) * (∑ u : Fin m → Fin 3, wordProb q_u q_m q_d u) +
            (∑ s : Fin 3, pf s) *
              (∑ u : Fin m → Fin 3, |wordProb q_u q_m q_d u - wordProb p_u p_m p_d u|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|) := by
          rw [sum_wordProb_eq_one, hqsum, one_pow, hsum_qf, hsum_pf]; push_cast; linarith

private lemma abs_trinomialEuropeanPutPrice_sub_le (n : ℕ) {S₀ : ℝ} (hS₀ : 0 < S₀) (r T : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀)
    {q_u q_m q_d p_u p_m p_d : ℝ} (hqu : 0 ≤ q_u) (hqm : 0 ≤ q_m) (hqd : 0 ≤ q_d)
    (hqsum : q_u + q_m + q_d = 1) (hpu : 0 ≤ p_u) (hpm : 0 ≤ p_m) (hpd : 0 ≤ p_d)
    (hpsum : p_u + p_m + p_d = 1) {K : ℝ} (hK : 0 < K) :
    |trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ q_u q_m q_d K -
        trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K| ≤
      Real.exp (-r * T) * K * (n : ℝ) * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|) := by
  rw [trinomialEuropeanPutPrice_def, trinomialEuropeanPutPrice_def, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsum_bd : |∑ w : Fin n → Fin 3, (wordProb q_u q_m q_d w *
        ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K - wordProb p_u p_m p_d w *
        ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K)| ≤
      K * (n : ℝ) * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|) := calc
    _ ≤ ∑ w : Fin n → Fin 3, |wordProb q_u q_m q_d w - wordProb p_u p_m p_d w| *
          |ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ by rw [← sub_mul, abs_mul])
    _ ≤ ∑ w : Fin n → Fin 3, |wordProb q_u q_m q_d w - wordProb p_u p_m p_d w| * K := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hS_pos : 0 < trinomialPathPrice S₀ u₀ m₀ d₀ w := by
          rw [trinomialPathPrice_eq_pow]; positivity
        rw [ProbabilityTheory.callPayoff_apply, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) hK.le
    _ ≤ K * ((n : ℝ) * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|)) := by
        rw [← Finset.sum_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (sum_abs_wordProb_sub_le n hqu hqm hqd hqsum hpu hpm hpd hpsum) hK.le
    _ = K * (n : ℝ) * (|q_u - p_u| + |q_m - p_m| + |q_d - p_d|) := by ring
  exact (mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos _).le).trans_eq (by ring)

private lemma div_nat_lt_of_ge {T h₀ : ℝ} (hT : 0 < T) (hh₀ : 0 < h₀) {n : ℕ}
    (hn : max 1 (Nat.floor (T / h₀) + 1) ≤ n) :
    1 ≤ n ∧ 0 < T / (n : ℝ) ∧ T / (n : ℝ) < h₀ := by
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlt : T / h₀ < n := (Nat.lt_floor_add_one (T / h₀)).trans_le <| by
    exact_mod_cast le_trans (le_max_right _ _) hn
  exact ⟨hn1, div_pos hT hn_pos,
    (div_lt_iff₀ hn_pos).mpr (((div_lt_iff₀ hh₀).mp hlt).trans_eq (mul_comm _ _))⟩

/-- **Calibrated Risk-Neutral European Put Option Convergence**: for `1 ≤ c`, using the
exact-martingale calibrated probabilities `(q_u(n), p_m, q_d(n))`, the European put price
converges to `TauCeti.BlackScholes.putPrice S₀ r σ K T` as `n → ∞`. -/
theorem tendsto_calibratedTrinomialEuropeanPutPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦
      let u₀ := trinomialUpFactor r σ (T / n) c; let m₀ := trinomialMidFactor r σ (T / n)
      let d₀ := trinomialDownFactor r σ (T / n) c; let p_m := trinomialMidProb c
      trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀
        (calibratedTrinomialUpProb r (T / n) u₀ m₀ d₀ p_m) p_m
        (calibratedTrinomialDownProb r (T / n) u₀ m₀ d₀ p_m) K)
      atTop (𝓝 (TauCeti.BlackScholes.putPrice S₀ r σ K T)) := by
  obtain ⟨h₀, C, hh₀, _, H⟩ := exists_calibrated_riskNeutral_trinomialProbs_of_small_h r hσ hc
  have hput := tendsto_trinomialEuropeanPutPrice hS₀ r hσ hT hc hK
  rw [← zero_add (TauCeti.BlackScholes.putPrice S₀ r σ K T)]
  refine Tendsto.congr (fun n ↦ sub_add_cancel _ _) (Tendsto.add ?_ hput)
  refine squeeze_zero_norm'
    (eventually_atTop.mpr ⟨max 1 (Nat.floor (T / h₀) + 1), fun n hn ↦ ?_⟩)
    (by simpa only [div_zero, Real.sqrt_zero, mul_zero] using
      (((tendsto_const_nhds (x := T)).div_atTop tendsto_natCast_atTop_atTop).sqrt.const_mul
        (2 * Real.exp (-r * T) * K * C * T)))
  obtain ⟨hn1, hh_pos, hh_lt⟩ := div_nat_lt_of_ge hT hh₀ hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let u₀ := trinomialUpFactor r σ (T / n) c; let m₀ := trinomialMidFactor r σ (T / n)
  let d₀ := trinomialDownFactor r σ (T / n) c; let p_m := trinomialMidProb c
  rcases H hh_pos hh_lt with ⟨hqu, hqm, hqd, hsum, _, _, _, hbd1, hbd2⟩
  rw [Real.norm_eq_abs]
  calc _ ≤ Real.exp (-r * T) * K * (n : ℝ) * (|calibratedTrinomialUpProb r (T / n) u₀ m₀ d₀ p_m -
          trinomialUpProb c| + |p_m - p_m| +
          |calibratedTrinomialDownProb r (T / n) u₀ m₀ d₀ p_m - trinomialDownProb c|) :=
        abs_trinomialEuropeanPutPrice_sub_le n hS₀ r T (trinomialUpFactor_pos r σ (T / n) c)
          (trinomialMidFactor_pos r σ (T / n)) (trinomialDownFactor_pos r σ (T / n) c) hqu.le hqm
          hqd.le hsum (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
          (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) hK
    _ ≤ Real.exp (-r * T) * K * (n : ℝ) *
          (C * (T / n) * Real.sqrt (T / n) + 0 + C * (T / n) * Real.sqrt (T / n)) := by
        rw [sub_self, abs_zero]; gcongr
    _ = 2 * Real.exp (-r * T) * K * C * T * Real.sqrt (T / n) := by
        field_simp [hn_pos.ne']; ring

/-- **Calibrated Risk-Neutral European Call Option Convergence**: for `1 ≤ c`, using the
exact-martingale calibrated probabilities `(q_u(n), p_m, q_d(n))`, the European call price
converges to `TauCeti.BlackScholes.callPrice S₀ r σ K T` as `n → ∞`. -/
theorem tendsto_calibratedTrinomialEuropeanCallPrice {S₀ : ℝ} (hS₀ : 0 < S₀) (r : ℝ)
    {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦
      let u₀ := trinomialUpFactor r σ (T / n) c; let m₀ := trinomialMidFactor r σ (T / n)
      let d₀ := trinomialDownFactor r σ (T / n) c; let p_m := trinomialMidProb c
      trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀
        (calibratedTrinomialUpProb r (T / n) u₀ m₀ d₀ p_m) p_m
        (calibratedTrinomialDownProb r (T / n) u₀ m₀ d₀ p_m) K)
      atTop (𝓝 (TauCeti.BlackScholes.callPrice S₀ r σ K T)) := by
  obtain ⟨h₀, _, hh₀, _, H⟩ := exists_calibrated_riskNeutral_trinomialProbs_of_small_h r hσ hc
  have hcomb := ((tendsto_calibratedTrinomialEuropeanPutPrice hS₀ r hσ hT hc hK).add_const
    S₀).sub_const (Real.exp (-r * T) * K)
  rw [show TauCeti.BlackScholes.putPrice S₀ r σ K T + S₀ - Real.exp (-r * T) * K =
      TauCeti.BlackScholes.callPrice S₀ r σ K T by
    linarith [TauCeti.BlackScholes.callPrice_sub_putPrice S₀ r σ K T]] at hcomb
  refine hcomb.congr' (eventually_atTop.mpr ⟨max 1 (Nat.floor (T / h₀) + 1), fun n hn ↦ ?_⟩)
  obtain ⟨_, hh_pos, hh_lt⟩ := div_nat_lt_of_ge hT hh₀ hn
  rcases H hh_pos hh_lt with ⟨_, _, _, hsum, hmart, _, _, _, _⟩
  linarith [trinomialEuropeanCallPrice_sub_putPrice_of_martingale_div (by omega : n ≠ 0) S₀ r T
    (trinomialUpFactor r σ (T / n) c) (trinomialMidFactor r σ (T / n))
    (trinomialDownFactor r σ (T / n) c) hsum hmart.symm K]

/-- **Non-Dividend Calibrated American Call Option Convergence**: for `S₀, σ, T, K > 0`, `r ≥ 0`,
and `1 ≤ c`, the backward-recursion American call price under the calibrated risk-neutral trinomial
tree converges to `TauCeti.BlackScholes.callPrice S₀ r σ K T` as `n → ∞`. -/
theorem tendsto_calibratedTrinomialAmericanCallValue {S₀ : ℝ} (hS₀ : 0 < S₀)
    {r : ℝ} (hr : 0 ≤ r) {σ T c K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦
      let u₀ := trinomialUpFactor r σ (T / n) c; let m₀ := trinomialMidFactor r σ (T / n)
      let d₀ := trinomialDownFactor r σ (T / n) c; let p_m := trinomialMidProb c
      trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * (T / n)))
        (calibratedTrinomialUpProb r (T / n) u₀ m₀ d₀ p_m) p_m
        (calibratedTrinomialDownProb r (T / n) u₀ m₀ d₀ p_m)
        (ProbabilityTheory.callPayoff K) 0 0)
      atTop (𝓝 (TauCeti.BlackScholes.callPrice S₀ r σ K T)) := by
  obtain ⟨h₀, _, hh₀, _, H⟩ := exists_calibrated_riskNeutral_trinomialProbs_of_small_h r hσ hc
  refine (tendsto_calibratedTrinomialEuropeanCallPrice hS₀ r hσ hT hc hK).congr'
    (eventually_atTop.mpr ⟨max 1 (Nat.floor (T / h₀) + 1), fun n hn ↦ ?_⟩)
  obtain ⟨_, hh_pos, hh_lt⟩ := div_nat_lt_of_ge hT hh₀ hn
  rcases H hh_pos hh_lt with ⟨hqu, hqm, hqd, hsum, hmart, _, _, _, _⟩
  exact (trinomialAmericanCall_eq_europeanCall_of_submartingale_terminal
    (by omega : n ≠ 0) hS₀.le hr hT.le (trinomialUpFactor_pos _ _ _ _).le
    (trinomialMidFactor_pos _ _ _).le (trinomialDownFactor_pos _ _ _ _).le
    (trinomialUpFactor_mul_trinomialDownFactor _ _ _ _)
    hqu.le hqm hqd.le hsum (by rw [← hmart, ← Real.exp_add]; simp) hK.le).symm

/-- Degree-5 cubature (`c = 3`) specialization of
`tendsto_calibratedTrinomialAmericanCallValue`. -/
theorem tendsto_cubatureCalibratedAmericanCallValue {S₀ : ℝ} (hS₀ : 0 < S₀)
    {r : ℝ} (hr : 0 ≤ r) {σ T K : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦
      let u₀ := trinomialUpFactor r σ (T / n) 3; let m₀ := trinomialMidFactor r σ (T / n)
      let d₀ := trinomialDownFactor r σ (T / n) 3
      trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * (T / n)))
        (calibratedTrinomialUpProb r (T / n) u₀ m₀ d₀ (2 / 3)) (2 / 3)
        (calibratedTrinomialDownProb r (T / n) u₀ m₀ d₀ (2 / 3))
        (ProbabilityTheory.callPayoff K) 0 0)
      atTop (𝓝 (TauCeti.BlackScholes.callPrice S₀ r σ K T)) := by
  simpa only [trinomialMidProb_three] using
    tendsto_calibratedTrinomialAmericanCallValue hS₀ hr hσ hT (by norm_num : (1 : ℝ) ≤ 3) hK

end FundamentalTheoremAndCalibratedAmerican

end Papers.arxiv_2204_10692
