module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2212_01411.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LSeries.Dirichlet
import Papers.arxiv_2212_01411.DiscardingPrimes
import Papers.arxiv_2212_01411.FourierExpectations
import Papers.arxiv_2212_01411.GaussianComparison
import Papers.arxiv_2212_01411.MollifierSecondMoment
import Papers.arxiv_2212_01411.MovingOffAxis
import Papers.arxiv_2212_01411.PrimeLargeValuesAndProps
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Main Results: Multivariate Rate of Convergence for Selberg's CLT

This module assembles the seven intermediate approximation propositions of Asher Roberts
(`arXiv:2212.01411`) to prove Theorem 1, establishes the repaired
version of Corollary 1 for Borel sets with null topological
frontier, refutes the literal all-measurable-sets formulation of Corollary 1 via an explicit `F_σ`
null-volume counterexample, and proves joint non-vacuity of all standing hypotheses.

## Main declarations

- `SelbergCLT.selberg_multivariate_clt_rate`: Theorem 1, the
  `O((log log log T)² / √(log log T))` Dudley-distance rate of convergence of `vecV` to the
  centered bivariate Gaussian with covariance `targetCovMatrix α`.
- `SelbergCLT.selberg_multivariate_clt_rate_hasLaw`: random-variable (`HasLaw`) formulation of
  Theorem 1 using `ProbabilityTheory.dudleyDistRV`.
- `SelbergCLT.selberg_multivariate_clt_of_null_frontier`: repaired Corollary 1 for every
  measurable set `B ⊆ ℝ²` with
  `volume (frontier B) = 0`.
- `SelbergCLT.not_selberg_multivariate_clt_all_measurable`: refutation of the literal
  all-measurable-sets statement of Corollary 1 via an explicit `F_σ` null-volume set `B`.
- `SelbergCLT.exists_joint_nonvacuity_witness`: concrete non-degenerate witness showing that all
  hypotheses of Theorem 1, Corollary 1, and all seven intermediate propositions hold jointly with
  strictly positive limiting probability.

## Source correspondence

Corresponds to `Selberg_Multivariate_Rate_of_Convergence.tex`:
- : `SelbergCLT.selberg_multivariate_clt_rate`,
  `SelbergCLT.selberg_multivariate_clt_rate_hasLaw`.
- : `SelbergCLT.selberg_multivariate_clt_of_null_frontier`
  (repaired null-frontier statement) and `SelbergCLT.not_selberg_multivariate_clt_all_measurable`
  (refutation of the literal all-measurable-sets statement).

## Formalization Notes

In , weak convergence (convergence in the Dudley metric)
implies convergence of probabilities `P(X_T ∈ B) → P(Z ∈ B)` for measurable sets `B` whose
topological frontier has zero limit measure (`volume (frontier B) = 0`), not for arbitrary
measurable subsets `B ⊂ ℝ²`. `SelbergCLT.not_selberg_multivariate_clt_all_measurable` constructs an
explicit `F_σ` set `B ⊂ ℝ²` of Lebesgue measure zero (hence zero Gaussian integral) whose
probability under `vecV` equals `1` along every integer `T = n ≥ 10`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Real Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.MeasureTheory
open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Part 1: Asymptotic Rate Comparisons and Theorem 1 -/

private lemma tendsto_log_log_atTop_main :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop_main :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop_main

private lemma isBigO_inv_sqrt_log_log_rate :
    (fun T : ℝ ↦ 1 / Real.sqrt (Real.log (Real.log T))) =O[atTop]
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_log_atTop_main.eventually_gt_atTop 0,
    tendsto_log_log_log_atTop_main.eventually_ge_atTop 1] with T hll hlll
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)

private lemma isBigO_rpow_neg80_rate :
    (fun T : ℝ ↦ (Real.log (Real.log T)) ^ (-80 : ℝ)) =O[atTop]
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  refine IsBigO.trans ?_ isBigO_inv_sqrt_log_log_rate
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_log_atTop_main.eventually_ge_atTop 1] with T hll1
  have hllpos : 0 < Real.log (Real.log T) := lt_of_lt_of_le zero_lt_one hll1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hllpos.le _), Real.norm_of_nonneg (by positivity),
    one_mul, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hllpos.le]
  exact Real.rpow_le_rpow_of_exponent_le hll1 (by norm_num)

private lemma isBigO_sqrt_log_log_log_div_rate :
    (fun T : ℝ ↦ Real.sqrt (Real.log (Real.log (Real.log T))) /
        Real.sqrt (Real.log (Real.log T))) =O[atTop]
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_log_atTop_main.eventually_gt_atTop 0,
    tendsto_log_log_log_atTop_main.eventually_ge_atTop 1] with T hll hlll
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  have hsq : Real.sqrt (Real.log (Real.log (Real.log T))) ≤
      (Real.log (Real.log (Real.log T))) ^ 2 := by
    have h1 : Real.sqrt (Real.log (Real.log (Real.log T))) ≤ Real.log (Real.log (Real.log T)) := by
      have := Real.sq_sqrt (zero_le_one.trans hlll)
      nlinarith [Real.sqrt_nonneg (Real.log (Real.log (Real.log T)))]
    nlinarith
  exact div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg _)

private lemma tendsto_main_rate_zero :
    Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T)))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have hsq := h0.pow 2
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [div_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.le]
    norm_num
  refine (hpow.comp tendsto_log_log_atTop_main).congr' ?_
  filter_upwards [tendsto_log_log_atTop_main.eventually_gt_atTop 0] with T _
  simp [Real.sqrt_eq_rpow]

/-- **Theorem 1:** For `α ∈ (0, 1)` and shift functions `h, h'`
satisfying eventually `|h T| ≤ T / 2`, `|h' T| ≤ T / 2`, and `|h T - h' T| ~ (log T)^{-α}`, the
Dudley distance between the law of `vecV T (h T) (h' T)` under `uniformMeasure T (2 * T)` and the
centered bivariate Gaussian `multivariateGaussian 0 (targetCovMatrix α)` is
`O((log log log T)² / √(log log T))` as `T → ∞`. -/
theorem selberg_multivariate_clt_rate {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h h' : ℝ → ℝ}
    (hh : ∀ᶠ T in atTop, |h T| ≤ T / 2)
    (hh' : ∀ᶠ T in atTop, |h' T| ≤ T / 2)
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ MeasureTheory.dudleyDist
      ((TauCeti.Probability.uniformMeasure T (2 * T)).map (vecV T (h T) (h' T)))
      (multivariateGaussian 0 (targetCovMatrix α))) =O[atTop]
    (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  let K' : ℝ := 1000
  let K : ℝ := 85000
  have hK'0 : 0 < K' := by norm_num [K']
  have hK'800 : 800 < K' := by norm_num [K']
  have hK0 : 0 < K := by norm_num [K]
  have hKK' : K' < K := by norm_num [K, K']
  have hK85 : 85 * K' ≤ K := by norm_num [K, K']
  have h1 := dudleyDistRV_vecV_vecW_isBigO hK0 hh hh'
  have h2 := (dudleyDistRV_vecW_vecX_isBigO hK'800 hKK' hh hh').trans isBigO_inv_sqrt_log_log_rate
  have h3 := (dudleyDistRV_vecX_vecY_isBigO hK'800 hK85 h h').trans isBigO_rpow_neg80_rate
  have h4 := (dudleyDistRV_vecY_vecP_isBigO hK0 hK'0 h h').trans isBigO_inv_sqrt_log_log_rate
  have h5 := (dudleyDistRV_vecP_vecP1_isBigO hK0 hK'0 h h').trans isBigO_sqrt_log_log_log_div_rate
  have h6 := (dudleyDistRV_vecP1_tildeZ_isBigO hK0 hK'800 hα0 hα1 hsep).trans
    isBigO_inv_sqrt_log_log_rate
  have h7 := (dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isLittleO_rate
    hK0 hK'0 hα0 hα1 hsep).isBigO
  have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
  refine IsBigO.trans ?_ hsum
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hpmV : IsProbabilityMeasure (μ.map (vecV T (h T) (h' T))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecV T (h T) (h' T)).aemeasurable).2 hprob
  have hpmW : IsProbabilityMeasure (μ.map (vecW K T (h T) (h' T))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecW K T (h T) (h' T)).aemeasurable).2 hprob
  have hpmX : IsProbabilityMeasure (μ.map (vecX K K' T (h T) (h' T))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecX K K' T (h T) (h' T)).aemeasurable).2
      hprob
  have hpmY : IsProbabilityMeasure (μ.map (vecY K K' T (h T) (h' T))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecY K K' T (h T) (h' T)).aemeasurable).2
      hprob
  have hpmP : IsProbabilityMeasure (μ.map (vecP K K' T (h T) (h' T))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecP K K' T (h T) (h' T)).aemeasurable).2
      hprob
  have hpmP1 : IsProbabilityMeasure (μ.map (vecP1 K K' T (h T) (h' T))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecP1 K K' T (h T) (h' T)).aemeasurable).2
      hprob
  have ht1 := dudleyDist_triangle (μ.map (vecV T (h T) (h' T))) (μ.map (vecW K T (h T) (h' T)))
    (multivariateGaussian 0 (targetCovMatrix α))
  have ht2 := dudleyDist_triangle (μ.map (vecW K T (h T) (h' T))) (μ.map (vecX K K' T (h T) (h' T)))
    (multivariateGaussian 0 (targetCovMatrix α))
  have ht3 := dudleyDist_triangle (μ.map (vecX K K' T (h T) (h' T)))
    (μ.map (vecY K K' T (h T) (h' T))) (multivariateGaussian 0 (targetCovMatrix α))
  have ht4 := dudleyDist_triangle (μ.map (vecY K K' T (h T) (h' T)))
    (μ.map (vecP K K' T (h T) (h' T))) (multivariateGaussian 0 (targetCovMatrix α))
  have ht5 := dudleyDist_triangle (μ.map (vecP K K' T (h T) (h' T)))
    (μ.map (vecP1 K K' T (h T) (h' T))) (multivariateGaussian 0 (targetCovMatrix α))
  have ht6 := dudleyDist_triangle (μ.map (vecP1 K K' T (h T) (h' T)))
    (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
    (multivariateGaussian 0 (targetCovMatrix α))
  have hnn : 0 ≤ dudleyDistRV μ (vecV T (h T) (h' T)) (vecW K T (h T) (h' T)) +
      dudleyDistRV μ (vecW K T (h T) (h' T)) (vecX K K' T (h T) (h' T)) +
      dudleyDistRV μ (vecX K K' T (h T) (h' T)) (vecY K K' T (h T) (h' T)) +
      dudleyDistRV μ (vecY K K' T (h T) (h' T)) (vecP K K' T (h T) (h' T)) +
      dudleyDistRV μ (vecP K K' T (h T) (h' T)) (vecP1 K K' T (h T) (h' T)) +
      dudleyDist (μ.map (vecP1 K K' T (h T) (h' T)))
        (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T))) +
      dudleyDist (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
        (multivariateGaussian 0 (targetCovMatrix α)) := by
    have := dudleyDistRV_nonneg μ (vecV T (h T) (h' T)) (vecW K T (h T) (h' T))
    have := dudleyDistRV_nonneg μ (vecW K T (h T) (h' T)) (vecX K K' T (h T) (h' T))
    have := dudleyDistRV_nonneg μ (vecX K K' T (h T) (h' T)) (vecY K K' T (h T) (h' T))
    have := dudleyDistRV_nonneg μ (vecY K K' T (h T) (h' T)) (vecP K K' T (h T) (h' T))
    have := dudleyDistRV_nonneg μ (vecP K K' T (h T) (h' T)) (vecP1 K K' T (h T) (h' T))
    have := dudleyDist_nonneg (μ.map (vecP1 K K' T (h T) (h' T)))
      (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
    have := dudleyDist_nonneg (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))
      (multivariateGaussian 0 (targetCovMatrix α))
    linarith
  rw [Real.norm_of_nonneg (dudleyDist_nonneg _ _), Real.norm_of_nonneg hnn, one_mul]
  simp only [dudleyDistRV_def]
  linarith

/-- Random-variable (`HasLaw`) formulation of Theorem 1: for any
probability space `(Ω, P)`, random vectors `X T` distributed as `vecV T (h T) (h' T)` under
`uniformMeasure T (2 * T)`, and a bivariate Gaussian vector `Z` with law
`multivariateGaussian 0 (targetCovMatrix α)`, `dudleyDistRV P (X T) Z =
O((log log log T)² / √(log log T))`. -/
theorem selberg_multivariate_clt_rate_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h h' : ℝ → ℝ}
    (hh : ∀ᶠ T in atTop, |h T| ≤ T / 2)
    (hh' : ∀ᶠ T in atTop, |h' T| ≤ T / 2)
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α)))
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {Z : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ᶠ T in atTop,
      HasLaw (X T) ((TauCeti.Probability.uniformMeasure T (2 * T)).map (vecV T (h T) (h' T))) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (targetCovMatrix α)) P) :
    (fun T ↦ dudleyDistRV P (X T) Z) =O[atTop]
      (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  refine (selberg_multivariate_clt_rate hα0 hα1 hh hh' hsep).congr' ?_ EventuallyEq.rfl
  filter_upwards [hX] with T hXT
  exact (dudleyDistRV_eq_dudleyDist_of_hasLaw hXT hZ).symm

/-! ### Part 2: Repaired Corollary 1 (Null-Frontier Borel Sets) -/

private lemma preimage_vecV_eq_smul_set {T h h' : ℝ} (hs : 0 < stdDev T)
    (B : Set (EuclideanSpace ℝ (Fin 2))) :
    vecV T h h' ⁻¹' B =
      {t : ℝ | euclideanPair
        (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h))‖)
        (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h'))‖) ∈ (stdDev T) • B} := by
  ext t
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · intro ht
    refine ⟨vecV T h h' t, ht, ?_⟩
    ext i
    fin_cases i <;> simp [vecV_def, euclideanPair_apply_zero, euclideanPair_apply_one,
      mul_div_cancel₀ _ hs.ne']
  · rintro ⟨x, hx, hxeq⟩
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hxeq
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hxeq
    simp only [PiLp.smul_apply, smul_eq_mul, euclideanPair_apply_zero,
      euclideanPair_apply_one] at h0 h1
    have hv : vecV T h h' t = x := by
      ext i
      fin_cases i
      · change Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h))‖ / stdDev T = x 0
        rw [← h0, mul_div_cancel_left₀ _ hs.ne']
      · change Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h'))‖ / stdDev T = x 1
        rw [← h1, mul_div_cancel_left₀ _ hs.ne']
    rwa [hv]

/-- **Corollary 1 (, repaired for continuity sets):** For
`α ∈ (0, 1)`, shifts `h, h'` satisfying eventually `|h T| ≤ T / 2`, `|h' T| ≤ T / 2`, and
`|h T - h' T| ~ (log T)^{-α}`, and every measurable subset `B ⊆ ℝ²` with `volume (frontier B) = 0`,
the probability that `(log |ζ(1/2 + i(τ + h))|, log |ζ(1/2 + i(τ + h'))|) ∈ √(1/2 log log T) • B`
converges as `T → ∞` to the bivariate Gaussian integral over `B` with covariance
`targetCovMatrix α`. -/
theorem selberg_multivariate_clt_of_null_frontier {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h h' : ℝ → ℝ}
    (hh : ∀ᶠ T in atTop, |h T| ≤ T / 2)
    (hh' : ∀ᶠ T in atTop, |h' T| ≤ T / 2)
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α)))
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B)
    (hfront : volume (frontier B) = 0) :
    Tendsto
      (fun T ↦ ((TauCeti.Probability.uniformMeasure T (2 * T))
        {t : ℝ | euclideanPair
          (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h T))‖)
          (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h' T))‖) ∈
          (stdDev T) • B}).toReal)
      atTop
      (𝓝 (∫ x in B,
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det))) := by
  have hα_abs : |α| < 1 := by rw [abs_of_pos hα0]; exact hα1
  have hpd : (targetCovMatrix α).PosDef := targetCovMatrix_posDef hα_abs
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    ⟨multivariateGaussian 0 (targetCovMatrix α), inferInstance⟩
  have hν_front : (ν : Measure (EuclideanSpace ℝ (Fin 2))) (frontier B) = 0 := by
    change multivariateGaussian 0 (targetCovMatrix α) (frontier B) = 0
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hpd 0]
    exact withDensity_absolutelyContinuous _ _ hfront
  let μs : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun T ↦
    if hT : 0 < T then
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure T (2 * T)) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
      ⟨(TauCeti.Probability.uniformMeasure T (2 * T)).map (vecV T (h T) (h' T)),
        (Measure.isProbabilityMeasure_map_iff (measurable_vecV T (h T) (h' T)).aemeasurable).2
          this⟩
    else ν
  have hdud_zero : Tendsto (fun T ↦ dudleyDist (μs T : Measure (EuclideanSpace ℝ (Fin 2)))
      (ν : Measure (EuclideanSpace ℝ (Fin 2)))) atTop (𝓝 0) := by
    have h0 := (selberg_multivariate_clt_rate hα0 hα1 hh hh' hsep).trans_tendsto
      tendsto_main_rate_zero
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [μs, hT, ν]
  have hconv := tendsto_measure_of_tendsto_dudleyDist_of_null_frontier hdud_zero hν_front
  rw [show ((ν : Measure (EuclideanSpace ℝ (Fin 2))) B).toReal =
      ∫ x in B, Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
        (2 * Real.pi * Real.sqrt (targetCovMatrix α).det) from
    multivariateGaussian_targetCovMatrix_apply_toReal hα_abs hB] at hconv
  refine hconv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_stdDev_pos] with T hT hs
  simp only [μs, hT, ↓reduceDIte, ProbabilityMeasure.coe_mk]
  rw [Measure.map_apply (measurable_vecV T (h T) (h' T)) hB,
    preimage_vecV_eq_smul_set hs B]

/-! ### Part 3: Counterexample to the Literal All-Measurable-Sets Statement of Corollary 1 -/

private lemma isPreconnected_compl_one_complex : IsPreconnected ({s : ℂ | s ≠ 1}) := by
  let H₁ : Set ℂ := {s | s.re < 1}
  let H₂ : Set ℂ := {s | 1 < s.re}
  let H₃ : Set ℂ := {s | 0 < s.im}
  let H₄ : Set ℂ := {s | s.im < 0}
  have h1 : IsPreconnected H₁ := (convex_halfSpace_re_lt 1).isPreconnected
  have h2 : IsPreconnected H₂ := (convex_halfSpace_re_gt 1).isPreconnected
  have h3 : IsPreconnected H₃ := (convex_halfSpace_im_gt 0).isPreconnected
  have h4 : IsPreconnected H₄ := (convex_halfSpace_im_lt 0).isPreconnected
  have h13 : IsPreconnected (H₁ ∪ H₃) :=
    h1.union' ⟨Complex.I, by simp [H₁], by simp [H₃]⟩ h3
  have h132 : IsPreconnected ((H₁ ∪ H₃) ∪ H₂) :=
    h13.union' ⟨(2 : ℂ) + Complex.I, Or.inr (by simp [H₃]), by simp [H₂]⟩ h2
  have h1324 : IsPreconnected (((H₁ ∪ H₃) ∪ H₂) ∪ H₄) :=
    h132.union' ⟨-Complex.I, Or.inl (Or.inl (by simp [H₁])), by simp [H₄]⟩ h4
  have heq : (((H₁ ∪ H₃) ∪ H₂) ∪ H₄) = {s : ℂ | s ≠ 1} := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, H₁, H₂, H₃, H₄]
    constructor
    · rintro (((h | h) | h) | h) h1' <;> simp [h1'] at h
    · intro hne
      by_contra h
      push Not at h
      rcases h with ⟨⟨⟨hre1, him1⟩, hre2⟩, him2⟩
      apply hne
      apply Complex.ext
      · simp; linarith
      · simp; linarith
  rwa [← heq]

private lemma volume_riemannZeta_line_zeros_eq_zero (c : ℝ) :
    volume {t : ℝ | riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ))) = 0} = 0 := by
  let Z : Set ℝ := {t : ℝ | riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ))) = 0}
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne
  have hline_ne1 : ∀ t : ℝ, (1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ)) ≠ 1 := fun t h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have hiso : ∀ t₀ ∈ Z, ∃ s ∈ 𝓝 t₀, s ∩ Z = {t₀} := by
    intro t₀ ht₀
    by_contra hnot
    have hfreq_r : ∃ᶠ (t : ℝ) in 𝓝[≠] t₀,
        riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ))) = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      rcases hU with ⟨V, hVopen, ht₀V, hVU⟩
      have hne_sub : V ∩ Z ≠ {t₀} := fun heq ↦ hnot ⟨V, hVopen.mem_nhds ht₀V, heq⟩
      have hsub : {t₀} ⊆ V ∩ Z := Set.singleton_subset_iff.2 ⟨ht₀V, ht₀⟩
      have hss : {t₀} ⊂ V ∩ Z := ssubset_iff_subset_ne.2 ⟨hsub, hne_sub.symm⟩
      rcases Set.exists_of_ssubset hss with ⟨t, ⟨htV, htZ⟩, htne⟩
      exact ⟨t, hVU ⟨htV, htne⟩, htZ⟩
    let φ : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ))
    have hφ_inj : Function.Injective φ := fun a b hab ↦ by
      have him := congrArg Complex.im hab
      simp only [φ, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
      linarith
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_tend : Tendsto φ (𝓝[≠] t₀) (𝓝[≠] (φ t₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun heq ↦ ht (hφ_inj heq)
    have hfreq_c : ∃ᶠ s in 𝓝[≠] (φ t₀), riemannZeta s = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨t, htU, ht0⟩ := (Filter.frequently_iff.1 hfreq_r) (hφ_tend hU)
      exact ⟨φ t, htU, ht0⟩
    have hzero := hζ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_compl_one_complex (hline_ne1 t₀) hfreq_c
    have h2 : riemannZeta (2 : ℂ) = 0 := hzero (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) h2
  have hdisc : DiscreteTopology Z := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨t₀, ht₀⟩
    obtain ⟨U, hU, hUZ⟩ := hiso t₀ ht₀
    rw [mem_nhds_iff] at hU
    rcases hU with ⟨V, hVU, hVopen, ht₀V⟩
    have heq : ({⟨t₀, ht₀⟩} : Set Z) = (Subtype.val ⁻¹' V) := by
      ext ⟨t, ht⟩
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq, Set.mem_preimage]
      constructor
      · rintro rfl; exact ht₀V
      · intro htV
        have hmem : t ∈ U ∩ Z := ⟨hVU htV, ht⟩
        rw [hUZ] at hmem
        exact hmem
    rw [heq]
    exact hVopen.preimage continuous_subtype_val
  have hcount : Z.Countable :=
    (isLindelof_univ (X := Z)).countable_of_discrete.image Subtype.val |>.mono (by
      intro t ht; exact ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩)
  exact hcount.measure_zero volume

private lemma volume_image_Icc_eq_zero_of_lipschitzOnWith {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    volume (γ '' Icc a b) = 0 := by
  by_cases heq : a = b
  · subst heq
    rw [Set.Icc_self, Set.image_singleton]
    exact measure_singleton _
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hbound : ∀ N : ℕ, 1 ≤ N →
      volume (γ '' Icc a b) ≤ ENNReal.ofReal (((K : ℝ) * (b - a)) ^ 2 * Real.pi / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    let r : ℝ := (K : ℝ) * (b - a) / (N : ℝ)
    have hr_nn : 0 ≤ r := by positivity
    let m : ℕ → ℝ := fun k ↦ a + ((k : ℝ) + 1 / 2) * (b - a) / (N : ℝ)
    have hcov : γ '' Icc a b ⊆ ⋃ k ∈ Finset.range N, Metric.closedBall (γ (m k)) r := by
      rintro _ ⟨t, ⟨hta, htb⟩, rfl⟩
      let idx : ℕ := min (N - 1) ⌊(t - a) / (b - a) * (N : ℝ)⌋₊
      have hidx_lt : idx < N := lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hidx_mem : idx ∈ Finset.range N := Finset.mem_range.2 hidx_lt
      refine Set.mem_biUnion hidx_mem ?_
      have hm_mem : m idx ∈ Icc a b := by
        have hidx_le : (idx : ℝ) ≤ (N : ℝ) - 1 := by
          have : idx ≤ N - 1 := Nat.min_le_left _ _
          have := (Nat.cast_le (α := ℝ)).2 this
          rwa [Nat.cast_sub hN, Nat.cast_one] at this
        constructor
        · dsimp [m]; have : 0 ≤ ((idx : ℝ) + 1 / 2) * (b - a) / (N : ℝ) := by positivity
          linarith
        · dsimp [m]
          have hle1 : ((idx : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNpos]; linarith
          have : ((idx : ℝ) + 1 / 2) * (b - a) / (N : ℝ) ≤ b - a := by
            rw [mul_div_right_comm]
            exact mul_le_of_le_one_left (by linarith) hle1
          linarith
      have hdist_t : dist t (m idx) ≤ (b - a) / (N : ℝ) := by
        rw [Real.dist_eq, abs_le]
        have hnn_q : 0 ≤ (t - a) / (b - a) * (N : ℝ) := by
          have : 0 ≤ t - a := by linarith
          positivity
        have hidx_le_q : (idx : ℝ) ≤ (t - a) / (b - a) * (N : ℝ) := by
          have hle : idx ≤ ⌊(t - a) / (b - a) * (N : ℝ)⌋₊ := Nat.min_le_right _ _
          exact ((Nat.cast_le (α := ℝ)).2 hle).trans (Nat.floor_le hnn_q)
        have hq_le_idx : (t - a) / (b - a) * (N : ℝ) ≤ (idx : ℝ) + 1 := by
          by_cases hcase : ⌊(t - a) / (b - a) * (N : ℝ)⌋₊ ≤ N - 1
          · have hidx_eq : idx = ⌊(t - a) / (b - a) * (N : ℝ)⌋₊ := Nat.min_eq_right hcase
            rw [hidx_eq]
            exact (Nat.lt_floor_add_one _).le
          · have hidx_eq : idx = N - 1 := Nat.min_eq_left (by omega)
            rw [hidx_eq, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
            have hle1 : (t - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
            nlinarith
        have hmul1 : (idx : ℝ) * (b - a) / (N : ℝ) ≤ t - a := by
          have := mul_le_mul_of_nonneg_right hidx_le_q (show 0 ≤ (b - a) / (N : ℝ) by positivity)
          have hrew : (t - a) / (b - a) * (N : ℝ) * ((b - a) / (N : ℝ)) = t - a := by
            field_simp [(show b - a ≠ 0 by linarith), hNpos.ne']
          rw [hrew, ← mul_div_assoc] at this; exact this
        have hmul2 : t - a ≤ ((idx : ℝ) + 1) * (b - a) / (N : ℝ) := by
          have := mul_le_mul_of_nonneg_right hq_le_idx (show 0 ≤ (b - a) / (N : ℝ) by positivity)
          have hrew : (t - a) / (b - a) * (N : ℝ) * ((b - a) / (N : ℝ)) = t - a := by
            field_simp [(show b - a ≠ 0 by linarith), hNpos.ne']
          rw [hrew, ← mul_div_assoc] at this; exact this
        dsimp [m]
        have hhalf : ((idx : ℝ) + 1 / 2) * (b - a) / (N : ℝ) =
            (idx : ℝ) * (b - a) / (N : ℝ) + (1 / 2) * ((b - a) / (N : ℝ)) := by ring
        have hnext : ((idx : ℝ) + 1) * (b - a) / (N : ℝ) =
            (idx : ℝ) * (b - a) / (N : ℝ) + (b - a) / (N : ℝ) := by ring
        have hpos_step : 0 ≤ (b - a) / (N : ℝ) := by positivity
        constructor <;> linarith
      rw [Metric.mem_closedBall]
      calc dist (γ t) (γ (m idx))
          ≤ (K : ℝ) * dist t (m idx) := hγ.dist_le_mul t ⟨hta, htb⟩ (m idx) hm_mem
        _ ≤ (K : ℝ) * ((b - a) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist_t K.coe_nonneg
        _ = r := by dsimp [r]; ring
    calc volume (γ '' Icc a b)
        ≤ volume (⋃ k ∈ Finset.range N, Metric.closedBall (γ (m k)) r) := measure_mono hcov
      _ ≤ ∑ k ∈ Finset.range N, volume (Metric.closedBall (γ (m k)) r) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _k ∈ Finset.range N, (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
          refine Finset.sum_congr rfl fun k _ ↦ EuclideanSpace.volume_closedBall_fin_two _ r
      _ = (N : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal (((K : ℝ) * (b - a)) ^ 2 * Real.pi / (N : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr_nn,
            ← ENNReal.ofReal_mul (sq_nonneg r),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1
          dsimp [r]
          field_simp [hNpos.ne']
  have htend : Tendsto
      (fun N : ℕ ↦ ENNReal.ofReal (((K : ℝ) * (b - a)) ^ 2 * Real.pi / (N : ℝ)))
      atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp <|
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [ENNReal.ofReal_zero] at htend
  exact le_antisymm
    (ge_of_tendsto htend (eventually_atTop.2 ⟨1, fun N hN ↦ hbound N hN⟩))
    (bot_le)

private lemma lipschitzOnWith_log_norm_riemannZeta_line {c a b : ℝ}
    (hζ : ∀ t ∈ Icc a b, riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ))) ≠ 0) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun t : ℝ ↦ Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ)))‖)
      (Icc a b) := by
  let φ : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ))
  let g : ℝ → ℝ := fun t ↦ Real.log ‖riemannZeta (φ t)‖
  have hφ_ne1 : ∀ t : ℝ, φ t ≠ 1 := fun t h ↦ by
    have hre := congrArg Complex.re h; simp [φ] at hre
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne
  have hcomp_c1 : ∀ t : ℝ, ContDiffAt ℝ 1 (fun u : ℝ ↦ riemannZeta (φ u)) t := fun t ↦ by
    have h1 : ContDiffAt ℝ 1 riemannZeta (φ t) :=
      ((hζ_an _ (hφ_ne1 t)).contDiffAt.of_le le_top).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 φ t := by
      dsimp [φ]
      exact contDiffAt_const.add
        (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const))
    exact h1.comp t h2
  have hg_c1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t := fun t ht ↦ by
    have hre : ContDiffAt ℝ 1 (fun u : ℝ ↦ (riemannZeta (φ u)).re) t :=
      Complex.reCLM.contDiff.contDiffAt.comp t (hcomp_c1 t)
    have him : ContDiffAt ℝ 1 (fun u : ℝ ↦ (riemannZeta (φ u)).im) t :=
      Complex.imCLM.contDiff.contDiffAt.comp t (hcomp_c1 t)
    have hnsq : ContDiffAt ℝ 1 (fun u : ℝ ↦ Complex.normSq (riemannZeta (φ u))) t := by
      have heq : (fun u : ℝ ↦ Complex.normSq (riemannZeta (φ u))) =
          fun u : ℝ ↦ (riemannZeta (φ u)).re * (riemannZeta (φ u)).re +
            (riemannZeta (φ u)).im * (riemannZeta (φ u)).im :=
        funext fun u ↦ Complex.normSq_apply _
      rw [heq]; exact (hre.mul hre).add (him.mul him)
    have hpos : Complex.normSq (riemannZeta (φ t)) ≠ 0 :=
      (Complex.normSq_pos.2 (hζ t ht)).ne'
    have hg_eq : g = fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (riemannZeta (φ u))) := by
      funext u; dsimp [g]; rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]; ring
    rw [hg_eq]
    exact contDiffAt_const.mul (hnsq.log hpos)
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t := fun t ht ↦
    (hg_c1 t ht).differentiableAt one_ne_zero
  have hcont_deriv : ContinuousOn (fun t : ℝ ↦ ‖deriv g t‖) (Icc a b) := by
    refine ContinuousOn.norm fun t ht ↦ ?_
    have hf : ContinuousAt (fun u : ℝ ↦ fderiv ℝ g u 1) t :=
      ((hg_c1 t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have heq : (fun u : ℝ ↦ fderiv ℝ g u 1) = deriv g := funext fun _ ↦ rfl
    rw [heq] at hf
    exact hf.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont_deriv).bddAbove
  let K : ℝ≥0 := Real.toNNReal (max M 0)
  refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_deriv_le hdiff (fun t ht ↦ ?_) (convex_Icc a b)⟩
  change ‖deriv g t‖ ≤ (K : ℝ)
  rw [Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)

private lemma lipschitzOnWith_vecV_on_Icc {T h h' a b : ℝ}
    (hζ : ∀ t ∈ Icc a b, riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) ≠ 0)
    (hζ' : ∀ t ∈ Icc a b, riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h' : ℂ))) ≠ 0) :
    ∃ K : ℝ≥0, LipschitzOnWith K (vecV T h h') (Icc a b) := by
  obtain ⟨K₀, hK₀⟩ := lipschitzOnWith_log_norm_riemannZeta_line hζ
  obtain ⟨K₁, hK₁⟩ := lipschitzOnWith_log_norm_riemannZeta_line hζ'
  let s : ℝ≥0 := ‖(stdDev T)⁻¹‖₊
  refine ⟨s * (K₀ + K₁), LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h0 := hK₀.dist_le_mul x hx y hy
  have h1 := hK₁.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h0 h1
  have hpair := dist_fin2_le_l1 (vecV T h h' x) (vecV T h h' y)
  have hsi : (s : ℝ) = |(stdDev T)⁻¹| := by simp [s]
  have hc0 : |vecV T h h' x 0 - vecV T h h' y 0| ≤ (s : ℝ) * (K₀ : ℝ) * dist x y := by
    rw [vecV_def, vecV_def, euclideanPair_apply_zero, euclideanPair_apply_zero, ← sub_div,
      div_eq_inv_mul, abs_mul, ← hsi, mul_assoc]
    exact mul_le_mul_of_nonneg_left h0 s.coe_nonneg
  have hc1 : |vecV T h h' x 1 - vecV T h h' y 1| ≤ (s : ℝ) * (K₁ : ℝ) * dist x y := by
    rw [vecV_def, vecV_def, euclideanPair_apply_one, euclideanPair_apply_one, ← sub_div,
      div_eq_inv_mul, abs_mul, ← hsi, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 s.coe_nonneg
  calc dist (vecV T h h' x) (vecV T h h' y)
      ≤ |vecV T h h' x 0 - vecV T h h' y 0| + |vecV T h h' x 1 - vecV T h h' y 1| := hpair
    _ ≤ (s : ℝ) * (K₀ : ℝ) * dist x y + (s : ℝ) * (K₁ : ℝ) * dist x y := add_le_add hc0 hc1
    _ = ((s * (K₀ + K₁) : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- **Refutation of the literal all-measurable-sets statement of Corollary 1:** For any `α : ℝ`
(in particular any `α ∈ (0, 1)`) and any
shift functions `h, h' : ℝ → ℝ`, there exists an explicit `F_σ` measurable subset `B ⊆ ℝ²` of zero
Lebesgue measure (hence zero bivariate Gaussian integral) such that the probability
`P((log |ζ(1/2 + i(τ + h))|, log |ζ(1/2 + i(τ + h'))|) ∈ √(1/2 log log T) • B)` equals `1` along
every integer `T = n ≥ 10`, and therefore does not converge to the Gaussian integral over `B`. -/
theorem not_selberg_multivariate_clt_all_measurable (α : ℝ) (h h' : ℝ → ℝ) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B ∧ volume B = 0 ∧
      ¬ Tendsto
        (fun T ↦ ((TauCeti.Probability.uniformMeasure T (2 * T))
          {t : ℝ | euclideanPair
            (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h T))‖)
            (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h' T))‖) ∈
            (stdDev T) • B}).toReal)
        atTop
        (𝓝 (∫ x in B,
          Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
            (2 * Real.pi * Real.sqrt (targetCovMatrix α).det))) := by
  let U : ℕ → Set ℝ := fun n ↦
    Ioo (n : ℝ) (2 * (n : ℝ)) ∩
      {t : ℝ | riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h n : ℂ))) ≠ 0 ∧
               riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h' n : ℂ))) ≠ 0}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    have hcont : ∀ c : ℝ,
        Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ)))) :=
      fun c ↦ by
        rw [continuous_iff_continuousAt]
        intro t
        have hne1 : (1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (c : ℂ)) ≠ 1 := fun h1 ↦ by
          have hre := congrArg Complex.re h1; simp at hre
        have hlin : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℂ) + Complex.I * ((u : ℂ) + (c : ℂ))) t :=
          by fun_prop
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun u : ℝ ↦ (1 / 2 : ℂ) + Complex.I * ((u : ℂ) + (c : ℂ)))
          (differentiableAt_riemannZeta hne1).continuousAt hlin
    exact isOpen_Ioo.inter
      ((isOpen_ne.preimage (hcont (h n))).inter (isOpen_ne.preimage (hcont (h' n))))
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ (n : ℕ) (_ : 10 ≤ n) (q : ℚ × ℚ) (_ : (q.1 : ℝ) ≤ (q.2 : ℝ) ∧ Icc (q.1 : ℝ) q.2 ⊆ U n),
      vecV n (h n) (h' n) '' Icc (q.1 : ℝ) q.2
  have hpiece : ∀ (n : ℕ) (q : ℚ × ℚ), (q.1 : ℝ) ≤ (q.2 : ℝ) → Icc (q.1 : ℝ) q.2 ⊆ U n →
      MeasurableSet (vecV n (h n) (h' n) '' Icc (q.1 : ℝ) q.2) ∧
      volume (vecV n (h n) (h' n) '' Icc (q.1 : ℝ) q.2) = 0 := by
    intro n q hqle hqsub
    obtain ⟨K, hK⟩ := lipschitzOnWith_vecV_on_Icc (T := (n : ℝ)) (h := h n) (h' := h' n)
      (fun t ht ↦ (hqsub ht).2.1) (fun t ht ↦ (hqsub ht).2.2)
    exact ⟨(isCompact_Icc.image_of_continuousOn hK.continuousOn).isClosed.measurableSet,
      volume_image_Icc_eq_zero_of_lipschitzOnWith hqle hK⟩
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦ (hpiece n q hq.1 hq.2).1
  have hB_vol : volume B = 0 := by
    refine measure_iUnion_null fun n ↦ measure_iUnion_null fun _ ↦
      measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ (hpiece n q hq.1 hq.2).2
  refine ⟨B, hB_meas, hB_vol, ?_⟩
  have hint_zero : (∫ x in B,
      Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
        (2 * Real.pi * Real.sqrt (targetCovMatrix α).det)) = 0 :=
    setIntegral_measure_zero _ hB_vol
  rw [hint_zero]
  intro htend
  have hsmall := (Metric.tendsto_atTop.1 htend) (1 / 2) (by norm_num)
  rcases hsmall with ⟨T₁, hT₁⟩
  rcases eventually_atTop.1 eventually_stdDev_pos with ⟨T₂, hT₂⟩
  let N : ℕ := max 10 (max ⌈max T₁ T₂⌉₊ 1)
  have hN10 : 10 ≤ N := le_max_left _ _
  have hN_T₁ : T₁ ≤ (N : ℝ) := by
    have h1 : max T₁ T₂ ≤ (⌈max T₁ T₂⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max T₁ T₂⌉₊ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
    linarith [le_max_left T₁ T₂]
  have hN_T₂ : T₂ ≤ (N : ℝ) := by
    have h1 : max T₁ T₂ ≤ (⌈max T₁ T₂⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max T₁ T₂⌉₊ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
    linarith [le_max_right T₁ T₂]
  have hsN : 0 < stdDev N := hT₂ N hN_T₂
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hU_sub : U N ⊆ vecV N (h N) (h' N) ⁻¹' B := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU_open N) t ht
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show t - ε < t by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show t < t + ε by linarith)
    have hqle : (q₁ : ℝ) ≤ (q₂ : ℝ) := le_trans hq₁_hi.le hq₂_lo.le
    have hqsub : Icc (q₁ : ℝ) q₂ ⊆ U N := fun u ⟨hu1, hu2⟩ ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    change vecV N (h N) (h' N) t ∈ B
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iUnion.2 ⟨hN10, Set.mem_iUnion.2
      ⟨(q₁, q₂), Set.mem_iUnion.2 ⟨⟨hqle, hqsub⟩, ⟨t, ⟨hq₁_hi.le, hq₂_lo.le⟩, rfl⟩⟩⟩⟩⟩
  have hdiff_null : volume (Ioc (N : ℝ) (2 * (N : ℝ)) \ U N) = 0 := by
    have hsub : Ioc (N : ℝ) (2 * (N : ℝ)) \ U N ⊆
        {(2 * (N : ℝ))} ∪
          ({t : ℝ | riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h N : ℂ))) = 0} ∪
           {t : ℝ | riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h' N : ℂ))) = 0}) := by
      intro t ⟨⟨ht1, ht2⟩, htU⟩
      by_cases htop : t = 2 * (N : ℝ)
      · exact Or.inl htop
      · right
        have hlt : t < 2 * (N : ℝ) := lt_of_le_of_ne ht2 htop
        by_contra hne
        exact htU ⟨⟨ht1, hlt⟩, fun h1 ↦ hne (Or.inl h1), fun h2 ↦ hne (Or.inr h2)⟩
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_singleton _) ?_
    exact measure_union_null (volume_riemannZeta_line_zeros_eq_zero (h N))
      (volume_riemannZeta_line_zeros_eq_zero (h' N))
  have hprobN : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (N : ℝ) (2 * (N : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hμ_UN : TauCeti.Probability.uniformMeasure (N : ℝ) (2 * (N : ℝ)) (U N) = 1 := by
    have hcompl_zero : TauCeti.Probability.uniformMeasure (N : ℝ) (2 * (N : ℝ)) (U N)ᶜ = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hinter : (U N)ᶜ ∩ Ioc (N : ℝ) (2 * (N : ℝ)) = Ioc (N : ℝ) (2 * (N : ℝ)) \ U N := by
        ext t; simp [and_comm]
      rw [hinter, hdiff_null, mul_zero]
    have hadd := measure_add_measure_compl (μ := TauCeti.Probability.uniformMeasure (N : ℝ)
      (2 * (N : ℝ))) (hU_open N).measurableSet
    rw [hcompl_zero, add_zero, measure_univ] at hadd
    exact hadd
  have hprob_eq_one :
      ((TauCeti.Probability.uniformMeasure (N : ℝ) (2 * (N : ℝ)))
        {t : ℝ | euclideanPair
          (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h N))‖)
          (Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t + h' N))‖) ∈
          (stdDev N) • B}).toReal = 1 := by
    rw [← preimage_vecV_eq_smul_set hsN B]
    have hge : (1 : ℝ≥0∞) ≤
        TauCeti.Probability.uniformMeasure (N : ℝ) (2 * (N : ℝ)) (vecV N (h N) (h' N) ⁻¹' B) :=
      hμ_UN ▸ measure_mono hU_sub
    have hle : TauCeti.Probability.uniformMeasure (N : ℝ) (2 * (N : ℝ))
        (vecV N (h N) (h' N) ⁻¹' B) ≤ 1 := prob_le_one
    rw [le_antisymm hle hge, ENNReal.toReal_one]
  have hclose := hT₁ (N : ℝ) hN_T₁
  rw [hprob_eq_one, Real.dist_eq, sub_zero, abs_one] at hclose
  norm_num at hclose

/-! ### Part 4: Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness confirming that all standing parameters (`K = 85000`, `K' = 1000`,
`α = 1 / 2`), shift functions (`h = 0`, `h'(T) = (log T)^{-1/2}`), and test set
(`B = Metric.ball 0 1`) simultaneously satisfy every hypothesis of Theorem 1, Corollary 1, and all
seven intermediate propositions, with strictly positive limiting Gaussian probability. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (K K' α : ℝ) (h h' : ℝ → ℝ) (B : Set (EuclideanSpace ℝ (Fin 2))),
      800 < K' ∧ K' < K ∧ 85 * K' ≤ K ∧ K ≤ 90 * K' ∧
      0 < α ∧ α < 1 ∧
      (∀ᶠ T in atTop, |h T| ≤ T / 2) ∧
      (∀ᶠ T in atTop, |h' T| ≤ T / 2) ∧
      ((fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) ∧
      MeasurableSet B ∧ volume (frontier B) = 0 ∧
      0 < ∫ x in B,
        Real.exp (-(x ⬝ᵥ (targetCovMatrix α)⁻¹.mulVec x) / 2) /
          (2 * Real.pi * Real.sqrt (targetCovMatrix α).det) := by
  let K : ℝ := 85000
  let K' : ℝ := 1000
  let α : ℝ := 1 / 2
  let h : ℝ → ℝ := fun _ ↦ 0
  let h' : ℝ → ℝ := fun T ↦ (Real.log T) ^ (-(1 / 2 : ℝ))
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  refine ⟨K, K', α, h, h', B, by norm_num [K'], by norm_num [K, K'], by norm_num [K, K'],
    by norm_num [K, K'], by norm_num [α], by norm_num [α], ?_, ?_, ?_,
    Metric.isOpen_ball.measurableSet, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp [h]; linarith
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hlog1 : 1 ≤ Real.log T := by
      have := Real.log_le_log (Real.exp_pos 1) hT
      rwa [Real.log_exp] at this
    have hlogpos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hlog1
    have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hrpow_le1 : (Real.log T) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (Real.log T) ^ (-(1 / 2 : ℝ))
          ≤ (Real.log T) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    simp only [h', abs_of_nonneg (Real.rpow_nonneg hlogpos.le _)]
    linarith
  · refine Asymptotics.IsEquivalent.congr_left (Asymptotics.IsEquivalent.refl) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
    have hlogpos : 0 < Real.log T := Real.log_pos hT1
    simp [h, h', α, abs_of_nonneg (Real.rpow_nonneg hlogpos.le _)]
  · have hsub : frontier B ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro x hx
      rw [frontier, Metric.isOpen_ball.interior_eq] at hx
      have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx.1
      rw [Metric.mem_sphere, le_antisymm (Metric.mem_closedBall.1 hcl)
        (not_lt.1 (Metric.mem_ball.not.1 hx.2))]
    exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 1)
  · have hα_abs : |α| < 1 := by norm_num [α]
    have hpd : (targetCovMatrix α).PosDef := targetCovMatrix_posDef hα_abs
    rw [← multivariateGaussian_targetCovMatrix_apply_toReal hα_abs Metric.isOpen_ball.measurableSet]
    have hne_top : multivariateGaussian 0 (targetCovMatrix α) B ≠ ⊤ := measure_ne_top _ _
    refine ENNReal.toReal_pos ?_ hne_top
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hpd 0,
      withDensity_apply _ Metric.isOpen_ball.measurableSet]
    intro h0
    have hsupp := (setLIntegral_eq_zero_iff' Metric.isOpen_ball.measurableSet
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0
        (targetCovMatrix α)).aemeasurable).1 h0
    have hdet : 0 < (targetCovMatrix α).det := by rw [targetCovMatrix_det]; norm_num [α]
    have hvol0 : volume B = 0 := by
      have hne_ae : ∀ᵐ x ∂volume, x ∉ B := by
        filter_upwards [hsupp] with x hx hxB
        exact (TauCeti.Probability.multivariateGaussianPDF_pos hdet 0 x).ne' (hx hxB)
      simpa using ae_iff.1 hne_ae
    have hvol_pos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
    exact hvol_pos.ne' hvol0

end

end SelbergCLT

end Papers.arxiv_2212_01411
