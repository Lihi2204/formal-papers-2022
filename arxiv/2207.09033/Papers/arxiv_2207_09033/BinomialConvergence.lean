module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09033.BlackScholes
public import Papers.arxiv_2207_09033.BinomialModel
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Convergence of the Binomial Option Pricing Model to Black--Scholes

This module formalizes the continuous-time convergence of the multi-step binomial option pricing
model to the Black--Scholes European call option formula, together with the asymptotic limit of
the paper's linearized-probability lattice call price and its zero-rate drift bias:

1. **Standardized binomial central limit theorem via characteristic functions**: definition of the
   standardized binomial coordinate map `standardizedBinomialMap`, exact trigonometric product
   formula for the characteristic function of `(binomial n p).map (standardizedBinomialMap n)`,
   pointwise convergence of characteristic functions to `gaussianReal (2 * μ) 1`, weak
   convergence of probability measures via `ProbabilityMeasure.tendsto_of_tendsto_charFun` and
   `MeasureTheory.TendstoInDistribution.of_tendsto_charFun`, and upper-tail convergence to
   `cdf (gaussianReal 0 1) (2 * μ - x)`.
2. **Asymptotics of CRR and linearized binomial probabilities and cutoffs**: exact root-`N`
   asymptotic limits for the Cox--Ross--Rubinstein risk-neutral probability `crrUpProb`, the
   stock-numéraire probability `ProbabilityTheory.crrStockNumeraireProb`, and the standardized
   in-the-money threshold `standardizedBinomialMap N (binomItmCutoff N S₀ (binomUp σ (T / N)) K)`.
3. **Convergence of CRR binomial tails and call price to Black--Scholes**: convergence of
   `binomBondTail` to `cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dMinus S₀ r σ K T)`,
   `binomStockTail` to `cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S₀ r σ K T)`, and
   `crrBinomCallPrice` to `TauCeti.BlackScholes.callPrice S₀ r σ K T`.
4. **Asymptotic limit of the linearized binomial call price and zero-rate drift bias**: closed-form
   limit `paperLinearCallLimit` of `paperBinomCallPrice`, zero-rate dominance
   `blackScholesCall_le_paperLinearCallLimit_zero_rate`, strict inequality
   `blackScholesCall_lt_paperLinearCallLimit_zero_rate` at the paper's benchmark parameters, and
   non-degenerate convergence witnesses.

## Main declarations

* `Papers.«arxiv-2207.09033».standardizedBinomialMap`,
  `Papers.«arxiv-2207.09033».charFun_map_standardizedBinomialMap`,
  `Papers.«arxiv-2207.09033».tendsto_charFun_map_standardizedBinomialMap`,
  `Papers.«arxiv-2207.09033».tendsto_probabilityMeasure_map_standardizedBinomialMap`,
  `Papers.«arxiv-2207.09033».tendstoInDistribution_standardizedBinomialMap`,
  `Papers.«arxiv-2207.09033».tendsto_binomial_upperTail_of_tendsto`: standardized binomial
  characteristic function, weak convergence, and upper-tail central limit theorem.
* `Papers.«arxiv-2207.09033».tendsto_sqrt_mul_crrUpProb_sub_half`,
  `Papers.«arxiv-2207.09033».tendsto_sqrt_mul_crrStockNumeraireProb_sub_half`,
  `Papers.«arxiv-2207.09033».tendsto_standardizedBinomialMap_binomItmCutoff`: asymptotic limits of
  binomial up-probabilities and in-the-money cutoffs.
* `Papers.«arxiv-2207.09033».tendsto_crrBondTail`,
  `Papers.«arxiv-2207.09033».tendsto_crrStockTail`,
  `Papers.«arxiv-2207.09033».tendsto_crrBinomCallPrice`: convergence of CRR tails and call price
  to the Black--Scholes formula.
* `Papers.«arxiv-2207.09033».paperLinearCallLimit`,
  `Papers.«arxiv-2207.09033».tendsto_paperBinomCallPrice`,
  `Papers.«arxiv-2207.09033».blackScholesCall_le_paperLinearCallLimit_zero_rate`,
  `Papers.«arxiv-2207.09033».blackScholesCall_lt_paperLinearCallLimit_zero_rate`,
  `Papers.«arxiv-2207.09033».exists_nontrivial_binomial_convergence_witness`: continuous-time limit
  of the linearized binomial call price and zero-rate drift bias.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.09033`):
* Section *Transformation/convergence from Black-Scholes to Binomial Model*:
  `tendsto_crrBondTail`, `tendsto_crrStockTail`, `tendsto_crrBinomCallPrice`.
* Sections *Numerical Finding* and *Discussion*: `paperLinearCallLimit`,
  `tendsto_paperBinomCallPrice`, `blackScholesCall_le_paperLinearCallLimit_zero_rate`,
  `blackScholesCall_lt_paperLinearCallLimit_zero_rate`,
  `exists_nontrivial_binomial_convergence_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti.BlackScholes TauCeti.Probability
open scoped Topology NNReal

namespace Papers.arxiv_2207_09033

/-! ### Standardized binomial central limit theorem via characteristic functions -/

section BinomialCLT

/-- Standardized binomial coordinate map `j ↦ (2 / √n) * (j - n / 2)`. -/
def standardizedBinomialMap (n : ℕ) (j : ℕ) : ℝ :=
  2 / √n * ((j : ℝ) - (n : ℝ) / 2)

/-- Definitional formula for `standardizedBinomialMap`. -/
theorem standardizedBinomialMap_def :
    standardizedBinomialMap = fun (n j : ℕ) ↦ 2 / √n * ((j : ℝ) - (n : ℝ) / 2) :=
  rfl

/-- Evaluation formula for `standardizedBinomialMap`. -/
@[simp, grind =]
theorem standardizedBinomialMap_apply (n j : ℕ) :
    standardizedBinomialMap n j = 2 / √n * ((j : ℝ) - (n : ℝ) / 2) :=
  rfl

/-- Closed-form trigonometric product expression for the characteristic function of the
standardized binomial distribution `(binomial n p).map (standardizedBinomialMap n)`. -/
theorem charFun_map_standardizedBinomialMap (n : ℕ) (p : unitInterval) (t : ℝ) :
    charFun ((ProbabilityTheory.binomial n p).map (standardizedBinomialMap n)) t =
      (↑(Real.cos (t / √n)) +
        ↑((2 * (p : ℝ) - 1) * Real.sin (t / √n)) * Complex.I) ^ n := by
  rw [charFun_apply_real,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_binomial, ← Nat.range_succ_eq_Iic]
  set θ : ℝ := t / √n
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)) •
          Complex.exp (↑t * ↑(standardizedBinomialMap n j) * Complex.I)) =
      ∑ j ∈ Finset.range (n + 1),
        ((p : ℂ) * Complex.exp (↑θ * Complex.I)) ^ j *
          ((1 - (p : ℂ)) * Complex.exp (↑(-θ) * Complex.I)) ^ (n - j) *
          (n.choose j : ℂ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hn_cast : (n : ℝ) = (j : ℝ) + ((n - j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hjn).symm
    have harg : t * standardizedBinomialMap n j =
        (j : ℝ) * θ + ((n - j : ℕ) : ℝ) * (-θ) := by
      rw [standardizedBinomialMap_apply]
      dsimp only [θ]
      rw [hn_cast]
      ring
    rw [Complex.real_smul, ← Complex.ofReal_mul, harg]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (j : ℂ), mul_assoc ((n - j : ℕ) : ℂ),
      Complex.exp_nat_mul, Complex.exp_nat_mul, mul_pow, mul_pow]
    ring
  rw [hsum, ← add_pow]
  congr 1
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma tendsto_piecewise_one_nhds_zero {f : ℝ → ℝ}
    (hslope : Tendsto f (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ if x = 0 then 1 else f x) (𝓝 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hmem : ∀ᶠ x in 𝓝 0, x ≠ 0 → dist (f x) 1 < ε :=
    eventually_nhdsWithin_iff.mp (hslope (Metric.ball_mem_nhds 1 hε))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hmem
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  split_ifs with hx0
  · simpa using hε
  · exact hδ_lt hx hx0

private def sincAux (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma mul_sincAux_eq_sin (x : ℝ) : x * sincAux x = Real.sin x := by
  rw [sincAux]
  split_ifs with hx
  · simp [hx]
  · exact mul_div_cancel₀ (Real.sin x) hx

private lemma tendsto_sincAux_zero : Tendsto sincAux (𝓝 0) (𝓝 1) := by
  have hslope : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  exact tendsto_piecewise_one_nhds_zero hslope

private lemma tendsto_nat_mul_cos_sub_one (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.cos (t / √n) - 1)) atTop (𝓝 (-t ^ 2 / 2)) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun n : ℕ ↦ t / (2 * √n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsqrt_top.const_mul_atTop (by norm_num))
  have hsinc : Tendsto (fun n : ℕ ↦ (-t ^ 2 / 2) * sincAux (t / (2 * √n)) ^ 2)
      atTop (𝓝 ((-t ^ 2 / 2) * 1 ^ 2)) :=
    ((tendsto_sincAux_zero.comp harg).pow 2).const_mul (-t ^ 2 / 2)
  rw [one_pow, mul_one] at hsinc
  refine hsinc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hcos : Real.cos (t / √n) = 1 - 2 * Real.sin (t / (2 * √n)) ^ 2 := by
    rw [show t / √n = 2 * (t / (2 * √n)) from by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos, ← mul_sincAux_eq_sin (t / (2 * √n))]
  field_simp [hsq_pos.ne']
  rw [hsq_sq]
  ring

private lemma tendsto_nat_mul_prob_mul_sin {p : ℕ → unitInterval} {μ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ √n * ((p n : ℝ) - 1 / 2)) atTop (𝓝 μ)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((2 * (p n : ℝ) - 1) * Real.sin (t / √n)))
      atTop (𝓝 (2 * μ * t)) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun n : ℕ ↦ t / √n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hsinc : Tendsto (fun n : ℕ ↦ 2 * (√n * ((p n : ℝ) - 1 / 2)) * t * sincAux (t / √n))
      atTop (𝓝 (2 * μ * t * 1)) :=
    (((hp.const_mul 2).mul_const t).mul (tendsto_sincAux_zero.comp harg))
  rw [mul_one] at hsinc
  refine hsinc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  rw [← mul_sincAux_eq_sin (t / √n)]
  field_simp [hsq_pos.ne']
  rw [hsq_sq]
  ring

/-- Pointwise convergence of the characteristic functions of the standardized binomial laws
`(binomial n (p n)).map (standardizedBinomialMap n)` to the characteristic function of
`gaussianReal (2 * μ) 1` when `√n * (p n - 1 / 2) → μ`. -/
theorem tendsto_charFun_map_standardizedBinomialMap {p : ℕ → unitInterval} {μ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ √n * ((p n : ℝ) - 1 / 2)) atTop (𝓝 μ)) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        charFun ((ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n)) t)
      atTop (𝓝 (charFun (ProbabilityTheory.gaussianReal (2 * μ) 1) t)) := by
  let g : ℕ → ℂ := fun n ↦
    ↑(Real.cos (t / √n) - 1) + ↑((2 * (p n : ℝ) - 1) * Real.sin (t / √n)) * Complex.I
  have hlim_re : Tendsto (fun n : ℕ ↦ (↑((n : ℝ) * (Real.cos (t / √n) - 1)) : ℂ))
      atTop (𝓝 (↑(-t ^ 2 / 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_nat_mul_cos_sub_one t)
  have hlim_im :
      Tendsto (fun n : ℕ ↦ (↑((n : ℝ) * ((2 * (p n : ℝ) - 1) * Real.sin (t / √n))) : ℂ) *
        Complex.I) atTop (𝓝 ((↑(2 * μ * t : ℝ) : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_nat_mul_prob_mul_sin hp t)).mul_const Complex.I
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℂ) * g n)
      atTop (𝓝 (↑(-t ^ 2 / 2 : ℝ) + ↑(2 * μ * t : ℝ) * Complex.I)) := by
    refine (hlim_re.add hlim_im).congr fun n ↦ ?_
    dsimp only [g]
    push_cast
    ring
  have hexp := Complex.tendsto_one_add_pow_exp_of_tendsto hlim
  have hcf_gauss : charFun (ProbabilityTheory.gaussianReal (2 * μ) 1) t =
      Complex.exp (↑(-t ^ 2 / 2 : ℝ) + ↑(2 * μ * t : ℝ) * Complex.I) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hcf_gauss]
  refine hexp.congr fun n ↦ ?_
  rw [charFun_map_standardizedBinomialMap]
  congr 1
  dsimp only [g]
  push_cast
  ring

/-- Convergence in distribution of `standardizedBinomialMap n` under `binomial n (p n)` to the
identity random variable under `gaussianReal (2 * μ) 1` when `√n * (p n - 1 / 2) → μ`. -/
theorem tendstoInDistribution_standardizedBinomialMap
    {p : ℕ → unitInterval} {μ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ √n * ((p n : ℝ) - 1 / 2)) atTop (𝓝 μ)) :
    TendstoInDistribution standardizedBinomialMap atTop (id : ℝ → ℝ)
      (fun n ↦ ProbabilityTheory.binomial n (p n)) (ProbabilityTheory.gaussianReal (2 * μ) 1) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable fun t ↦ ?_
  simpa using tendsto_charFun_map_standardizedBinomialMap hp t

/-- Weak convergence of the standardized binomial probability measures
`(binomial n (p n)).map (standardizedBinomialMap n)` to `gaussianReal (2 * μ) 1` when
`√n * (p n - 1 / 2) → μ`. -/
theorem tendsto_probabilityMeasure_map_standardizedBinomialMap
    {p : ℕ → unitInterval} {μ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ √n * ((p n : ℝ) - 1 / 2)) atTop (𝓝 μ)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        ⟨(ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n), inferInstance⟩)
      atTop
      (𝓝 ⟨ProbabilityTheory.gaussianReal (2 * μ) 1, inferInstance⟩) := by
  simpa [Measure.map_id] using (tendstoInDistribution_standardizedBinomialMap hp).tendsto

private lemma binomial_map_standardized_real_Ioi (n : ℕ) (p : unitInterval) (a : ℝ) :
    ((ProbabilityTheory.binomial n p).map (standardizedBinomialMap n)).real (Set.Ioi a) =
      ∑ j ∈ (Finset.Iic n).filter (fun j ↦ a < standardizedBinomialMap n j),
        (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) := by
  classical
  have hpre : MeasurableSet (standardizedBinomialMap n ⁻¹' Set.Ioi a) :=
    Measurable.of_discrete measurableSet_Ioi
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Ioi,
    ← integral_indicator_one hpre, ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul, Set.indicator_apply, Pi.one_apply, Set.mem_preimage, Set.mem_Ioi,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

private lemma tendsto_binomial_map_standardized_real_Ioi {p : ℕ → unitInterval} {μ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ √n * ((p n : ℝ) - 1 / 2)) atTop (𝓝 μ)) (a : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ((ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n)).real (Set.Ioi a))
      atTop (𝓝 (cdf (gaussianReal 0 1) (2 * μ - a))) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n), inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal (2 * μ) 1, inferInstance⟩
  have hweak : Tendsto μs atTop (𝓝 μ₀) :=
    tendsto_probabilityMeasure_map_standardizedBinomialMap hp
  have hnull : μ₀ (frontier (Set.Ioi a)) = 0 := by
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    dsimp only [μ₀]
    rw [ProbabilityMeasure.coe_mk, frontier_Ioi]
    let _ := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 2 * μ) one_ne_zero
    exact measure_singleton a
  have hport : Tendsto (fun n ↦ μs n (Set.Ioi a)) atTop (𝓝 (μ₀ (Set.Ioi a))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak hnull
  have hcoe : Tendsto (fun n : ℕ ↦ ((μs n (Set.Ioi a) : ℝ≥0) : ℝ))
      atTop (𝓝 ((μ₀ (Set.Ioi a) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hport
  have hgauss : ((μ₀ (Set.Ioi a) : ℝ≥0) : ℝ) = cdf (gaussianReal 0 1) (2 * μ - a) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn μ₀ (Set.Ioi a)]
    dsimp only [μ₀]
    rw [ProbabilityMeasure.coe_mk,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (2 * μ) one_ne_zero a]
    simp
  rw [hgauss] at hcoe
  refine hcoe.congr fun n ↦ ?_
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn (μs n) (Set.Ioi a)]
  rfl

/-- Upper-tail central limit theorem for standardized binomial sums: if
`√n * (p n - 1 / 2) → μ` and `standardizedBinomialMap n (m n) → x`, then the upper-tail
binomial probability over `Finset.Ico (m n) (n + 1)` converges to
`cdf (gaussianReal 0 1) (2 * μ - x)`. -/
theorem tendsto_binomial_upperTail_of_tendsto {p : ℕ → unitInterval} {μ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ √n * ((p n : ℝ) - 1 / 2)) atTop (𝓝 μ))
    {m : ℕ → ℕ} {x : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ standardizedBinomialMap n (m n)) atTop (𝓝 x)) :
    Tendsto
      (fun n : ℕ ↦
        ∑ j ∈ Finset.Ico (m n) (n + 1),
          (n.choose j : ℝ) * (p n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (n - j))
      atTop (𝓝 (cdf (gaussianReal 0 1) (2 * μ - x))) := by
  classical
  let T : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.Ico (m n) (n + 1),
      (n.choose j : ℝ) * (p n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (n - j)
  change Tendsto T atTop (𝓝 (cdf (gaussianReal 0 1) (2 * μ - x)))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont : ContinuousAt (fun z : ℝ ↦ cdf (gaussianReal 0 1) (2 * μ - z)) x :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (2 * μ - x)).continuousAt.comp
      ((hasDerivAt_id x).const_sub (2 * μ)).continuousAt
  obtain ⟨ε, hε, hε_lt⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto (δ / 2) (by positivity)
  have hupper_lim := tendsto_binomial_map_standardized_real_Ioi hp (x - ε / 2)
  have hlower_lim := tendsto_binomial_map_standardized_real_Ioi hp (x + ε / 2)
  have h_ev_m : ∀ᶠ n in atTop,
      x - ε / 2 < standardizedBinomialMap n (m n) ∧
        standardizedBinomialMap n (m n) < x + ε / 2 :=
    hm.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have h_ev_hi : ∀ᶠ n in atTop,
      ((ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n)).real
          (Set.Ioi (x - ε / 2)) <
        cdf (gaussianReal 0 1) (2 * μ - (x - ε / 2)) + δ / 2 :=
    hupper_lim.eventually (gt_mem_nhds (by linarith))
  have h_ev_lo : ∀ᶠ n in atTop,
      cdf (gaussianReal 0 1) (2 * μ - (x + ε / 2)) - δ / 2 <
        ((ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n)).real
          (Set.Ioi (x + ε / 2)) :=
    hlower_lim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (eventually_ge_atTop 1 |>.and (h_ev_m.and (h_ev_hi.and h_ev_lo)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, ⟨hm_gt, hm_lt⟩, hhi, hlo⟩ := hN n hn
  have hscale_pos : 0 < 2 / √(n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    positivity
  let w : ℕ → ℝ := fun j ↦
    (n.choose j : ℝ) * (p n : ℝ) ^ j * (1 - (p n : ℝ)) ^ (n - j)
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p n).2.1 j))
      (pow_nonneg (sub_nonneg.mpr (p n).2.2) (n - j))
  have hT_le : T n ≤
      ((ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n)).real
        (Set.Ioi (x - ε / 2)) := by
    rw [binomial_map_standardized_real_Ioi]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hw_nn j)
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Iic]
    refine ⟨by omega, ?_⟩
    have hle : standardizedBinomialMap n (m n) ≤ standardizedBinomialMap n j := by
      rw [standardizedBinomialMap_apply, standardizedBinomialMap_apply]
      have hj_cast : ((m n : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
      nlinarith
    linarith
  have hle_T :
      ((ProbabilityTheory.binomial n (p n)).map (standardizedBinomialMap n)).real
          (Set.Ioi (x + ε / 2)) ≤
        T n := by
    rw [binomial_map_standardized_real_Ioi]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hw_nn j)
    rw [Finset.mem_filter, Finset.mem_Iic] at hj
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    have hlt_std : standardizedBinomialMap n (m n) < standardizedBinomialMap n j :=
      lt_trans hm_lt hj.2
    rw [standardizedBinomialMap_apply, standardizedBinomialMap_apply] at hlt_std
    have hsub_lt : ((m n : ℕ) : ℝ) - (n : ℝ) / 2 < (j : ℝ) - (n : ℝ) / 2 :=
      (mul_lt_mul_iff_right₀ hscale_pos).mp hlt_std
    have hcast_lt : ((m n : ℕ) : ℝ) < (j : ℝ) := by linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hcast_lt)
  have hcdf_minus : cdf (gaussianReal 0 1) (2 * μ - (x - ε / 2)) <
      cdf (gaussianReal 0 1) (2 * μ - x) + δ / 2 := by
    have hdist_lt : dist (x - ε / 2) x < ε := by
      rw [Real.dist_eq, show (x - ε / 2) - x = -(ε / 2) from by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    have hdist := hε_lt hdist_lt
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hcdf_plus : cdf (gaussianReal 0 1) (2 * μ - x) - δ / 2 <
      cdf (gaussianReal 0 1) (2 * μ - (x + ε / 2)) := by
    have hdist_lt : dist (x + ε / 2) x < ε := by
      rw [Real.dist_eq, show (x + ε / 2) - x = ε / 2 from by ring, abs_of_pos (by positivity)]
      linarith
    have hdist := hε_lt hdist_lt
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end BinomialCLT

/-! ### Asymptotics of CRR and linearized binomial probabilities and cutoffs -/

section ProbabilityAndCutoffAsymptotics

private def expm1Div (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

private lemma mul_expm1Div_eq (x : ℝ) : x * expm1Div x = Real.exp x - 1 := by
  rw [expm1Div]
  split_ifs with hx
  · simp [hx]
  · exact mul_div_cancel₀ (Real.exp x - 1) hx

private lemma tendsto_expm1Div_zero : Tendsto expm1Div (𝓝 0) (𝓝 1) := by
  have hslope : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  exact tendsto_piecewise_one_nhds_zero hslope

private lemma tendsto_sqrt_div_nat (T : ℝ) :
    Tendsto (fun N : ℕ ↦ √(T / (N : ℝ))) atTop (𝓝 0) := by
  have hdt : Tendsto (fun N : ℕ ↦ T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hdt

private lemma tendsto_exp_mul_sqrt_div (a T : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.exp (a * √(T / (N : ℝ)))) atTop (𝓝 1) := by
  have harg : Tendsto (fun N : ℕ ↦ a * √(T / (N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sqrt_div_nat T).const_mul a
  simpa only [Function.comp_def, Real.exp_zero] using
    Real.continuous_exp.continuousAt.tendsto.comp harg

private lemma tendsto_expm1Div_mul_sqrt_div (a T : ℝ) :
    Tendsto (fun N : ℕ ↦ expm1Div (a * √(T / (N : ℝ)))) atTop (𝓝 1) := by
  have harg : Tendsto (fun N : ℕ ↦ a * √(T / (N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sqrt_div_nat T).const_mul a
  exact tendsto_expm1Div_zero.comp harg

private lemma exp_add_exp_neg_sub_two (h : ℝ) :
    Real.exp h + Real.exp (-h) - 2 = Real.exp (-h) * (Real.exp h - 1) ^ 2 := by
  have h1 : Real.exp (-h) * Real.exp (2 * h) = Real.exp h := by
    rw [← Real.exp_add, show -h + 2 * h = h from by ring]
  have h2 : Real.exp (-h) * Real.exp h = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp h + Real.exp (-h) - 2
      = Real.exp (-h) * Real.exp (2 * h) - 2 * (Real.exp (-h) * Real.exp h) +
          Real.exp (-h) := by rw [h1, h2]; ring
    _ = Real.exp (-h) * (Real.exp (2 * h) - 2 * Real.exp h + 1) := by ring
    _ = Real.exp (-h) * (Real.exp h - 1) ^ 2 := by
        rw [show (2 : ℝ) * h = h + h from two_mul h, Real.exp_add]
        ring

private lemma tendsto_sqrt_mul_exp_ratio {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (r : ℝ) {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        √N *
          (a N * (Real.exp (r * (T / N)) - 1) +
            b N * Real.exp (-σ * √(T / N)) * (Real.exp (σ * √(T / N)) - 1) ^ 2) /
          (Real.exp (σ * √(T / N)) - Real.exp (-σ * √(T / N))))
      atTop (𝓝 ((a₀ * r / (2 * σ) + b₀ * σ / 2) * √T)) := by
  have hdt : Tendsto (fun N : ℕ ↦ T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun N : ℕ ↦ r * (T / (N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdt.const_mul r
  have hexp_neg := tendsto_exp_mul_sqrt_div (-σ) T
  have hexp_k : Tendsto (fun N : ℕ ↦ expm1Div (r * (T / (N : ℝ)))) atTop (𝓝 1) :=
    tendsto_expm1Div_zero.comp hk
  have hexp_h := tendsto_expm1Div_mul_sqrt_div σ T
  have hexp_2h := tendsto_expm1Div_mul_sqrt_div (2 * σ) T
  have hnum :
      Tendsto
        (fun N : ℕ ↦
          a N * (r * √T / σ) * expm1Div (r * (T / (N : ℝ))) +
            b N * Real.exp (-σ * √(T / (N : ℝ))) * (σ * √T) *
              expm1Div (σ * √(T / (N : ℝ))) ^ 2)
        atTop (𝓝 (a₀ * (r * √T / σ) * 1 + b₀ * 1 * (σ * √T) * 1 ^ 2)) :=
    ((ha.mul_const (r * √T / σ)).mul hexp_k).add
      (((hb.mul hexp_neg).mul_const (σ * √T)).mul (hexp_h.pow 2))
  have hden :
      Tendsto
        (fun N : ℕ ↦
          2 * Real.exp (-σ * √(T / (N : ℝ))) * expm1Div (2 * σ * √(T / (N : ℝ))))
        atTop (𝓝 (2 * 1 * 1)) :=
    (hexp_neg.const_mul 2).mul hexp_2h
  have hquot :
      Tendsto
        (fun N : ℕ ↦
          (a N * (r * √T / σ) * expm1Div (r * (T / (N : ℝ))) +
              b N * Real.exp (-σ * √(T / (N : ℝ))) * (σ * √T) *
                expm1Div (σ * √(T / (N : ℝ))) ^ 2) /
            (2 * Real.exp (-σ * √(T / (N : ℝ))) * expm1Div (2 * σ * √(T / (N : ℝ)))))
        atTop
        (𝓝 ((a₀ * (r * √T / σ) * 1 + b₀ * 1 * (σ * √T) * 1 ^ 2) / (2 * 1 * 1))) :=
    hnum.div hden (by norm_num)
  have hlim_eq :
      (a₀ * (r * √T / σ) * 1 + b₀ * 1 * (σ * √T) * 1 ^ 2) / (2 * 1 * 1) =
        (a₀ * r / (2 * σ) + b₀ * σ / 2) * √T := by
    field_simp [hσ.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_sq : √(N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hsq_div : √(T / (N : ℝ)) = √T / √(N : ℝ) := Real.sqrt_div hT.le N
  set k : ℝ := r * (T / (N : ℝ))
  set h : ℝ := σ * √(T / (N : ℝ))
  have hdiff_exp : Real.exp h - Real.exp (-h) = Real.exp (-h) * (Real.exp (2 * h) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -h + 2 * h = h from by ring]
  have hk_eq : Real.exp k - 1 = k * expm1Div k := (mul_expm1Div_eq k).symm
  have hh_eq : Real.exp h - 1 = h * expm1Div h := (mul_expm1Div_eq h).symm
  have h2h_eq : Real.exp (2 * h) - 1 = (2 * h) * expm1Div (2 * h) := (mul_expm1Div_eq (2 * h)).symm
  have hk_val : k = r * T / √(N : ℝ) ^ 2 := by
    dsimp only [k]
    rw [hsqN_sq]
    ring
  have hh_val : h = σ * √T / √(N : ℝ) := by
    dsimp only [h]
    rw [hsq_div]
    ring
  have hexp_ne : Real.exp (-h) ≠ 0 := (Real.exp_pos (-h)).ne'
  by_cases h2h_ex : expm1Div (2 * h) = 0
  · exfalso
    have hzero : Real.exp (2 * h) - 1 = 0 := by rw [h2h_eq, h2h_ex, mul_zero]
    have h2h_pos : 0 < 2 * h := by
      rw [hh_val]
      positivity
    linarith [Real.one_lt_exp_iff.mpr h2h_pos]
  rw [show -σ * √(T / (N : ℝ)) = -h from by ring, show 2 * σ * √(T / (N : ℝ)) = 2 * h from by ring,
    hdiff_exp, hk_eq, hh_eq, h2h_eq, hk_val, hh_val]
  field_simp [hσ.ne', hsqN_pos.ne', hexp_ne, h2h_ex]
  rw [Real.sq_sqrt hT.le]
  ring

/-- Root-`N` asymptotic limit of `crrUpProb r σ (T / N) - 1 / 2`:
`√N * (crrUpProb r σ (T / N) - 1 / 2) → ((r - σ^2 / 2) / (2 σ)) √T`. -/
theorem tendsto_sqrt_mul_crrUpProb_sub_half (r : ℝ) {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto (fun N : ℕ ↦ √N * (crrUpProb r σ (T / N) - 1 / 2))
      atTop (𝓝 ((r - σ ^ 2 / 2) / (2 * σ) * √T)) := by
  have hlim := tendsto_sqrt_mul_exp_ratio
    (tendsto_const_nhds (x := (1 : ℝ))) (tendsto_const_nhds (x := (-1 / 2 : ℝ))) r hT hσ
  have heq_lim : ((1 : ℝ) * r / (2 * σ) + (-1 / 2 : ℝ) * σ / 2) * √T =
      (r - σ ^ 2 / 2) / (2 * σ) * √T := by
    field_simp [hσ.ne']
    ring
  rw [heq_lim] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  have hud : binomUp σ (T / N) - binomDown σ (T / N) ≠ 0 :=
    sub_ne_zero.mpr (binomDown_lt_binomUp hσ hdt).ne'
  rw [crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_def, binomGrossRate_apply,
    binomUp_apply, binomDown_apply]
  rw [binomUp_apply, binomDown_apply] at hud
  set k : ℝ := r * (T / (N : ℝ))
  set h : ℝ := σ * √(T / (N : ℝ))
  rw [show -σ * √(T / (N : ℝ)) = -h from by ring] at hud ⊢
  have hexp_id : Real.exp h + Real.exp (-h) - 2 = Real.exp (-h) * (Real.exp h - 1) ^ 2 :=
    exp_add_exp_neg_sub_two h
  have hsub_eq : (Real.exp k - Real.exp (-h)) / (Real.exp h - Real.exp (-h)) - 1 / 2 =
      (1 * (Real.exp k - 1) + (-1 / 2 : ℝ) * (Real.exp h + Real.exp (-h) - 2)) /
        (Real.exp h - Real.exp (-h)) := by
    field_simp [hud]
    ring
  rw [hsub_eq, hexp_id, ← mul_assoc (-1 / 2 : ℝ), mul_div_assoc]

/-- Root-`N` asymptotic limit of `crrStockNumeraireProb - 1 / 2`:
`√N * (crrStockNumeraireProb R_N u_N d_N - 1 / 2) → ((r + σ^2 / 2) / (2 σ)) √T`. -/
theorem tendsto_sqrt_mul_crrStockNumeraireProb_sub_half (r : ℝ) {T σ : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        √N * (ProbabilityTheory.crrStockNumeraireProb (binomGrossRate r (T / N))
          (binomUp σ (T / N)) (binomDown σ (T / N)) - 1 / 2))
      atTop (𝓝 ((r + σ ^ 2 / 2) / (2 * σ) * √T)) := by
  have hdt_lim : Tendsto (fun N : ℕ ↦ T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hR_inv : Tendsto (fun N : ℕ ↦ (Real.exp (r * (T / (N : ℝ))))⁻¹) atTop (𝓝 1) := by
    have harg : Tendsto (fun N : ℕ ↦ r * (T / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdt_lim.const_mul r
    have h1 : Tendsto (fun N : ℕ ↦ Real.exp (r * (T / (N : ℝ)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp harg
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hlim := tendsto_sqrt_mul_exp_ratio hR_inv (tendsto_const_nhds (x := (1 / 2 : ℝ))) r hT hσ
  have heq_lim : ((1 : ℝ) * r / (2 * σ) + (1 / 2 : ℝ) * σ / 2) * √T =
      (r + σ ^ 2 / 2) / (2 * σ) * √T := by
    field_simp [hσ.ne']
  rw [heq_lim] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  have hud : binomUp σ (T / N) - binomDown σ (T / N) ≠ 0 :=
    sub_ne_zero.mpr (binomDown_lt_binomUp hσ hdt).ne'
  have hprod1 : binomUp σ (T / N) * binomDown σ (T / N) = 1 :=
    binomUp_mul_binomDown σ (T / N)
  rw [ProbabilityTheory.crrStockNumeraireProb_def, ProbabilityTheory.crrRiskNeutralProb_def,
    binomGrossRate_apply, binomUp_apply, binomDown_apply]
  rw [binomUp_apply, binomDown_apply] at hud hprod1
  set k : ℝ := r * (T / (N : ℝ))
  set h : ℝ := σ * √(T / (N : ℝ))
  rw [show -σ * √(T / (N : ℝ)) = -h from by ring] at hud hprod1 ⊢
  have hR_ne : Real.exp k ≠ 0 := (Real.exp_pos k).ne'
  have hqt_sub : (Real.exp h / Real.exp k) * ((Real.exp k - Real.exp (-h)) /
      (Real.exp h - Real.exp (-h))) - 1 / 2 =
      (Real.exp k * (Real.exp h + Real.exp (-h)) - 2 * (Real.exp h * Real.exp (-h))) /
        (2 * Real.exp k * (Real.exp h - Real.exp (-h))) := by
    field_simp [hR_ne, hud]
    ring
  rw [hprod1, mul_one] at hqt_sub
  have hexp_id : Real.exp h + Real.exp (-h) - 2 = Real.exp (-h) * (Real.exp h - 1) ^ 2 :=
    exp_add_exp_neg_sub_two h
  have hnum_eq : (Real.exp k * (Real.exp h + Real.exp (-h)) - 2) /
      (2 * Real.exp k * (Real.exp h - Real.exp (-h))) =
      ((Real.exp k)⁻¹ * (Real.exp k - 1) +
        (1 / 2 : ℝ) * Real.exp (-h) * (Real.exp h - 1) ^ 2) /
        (Real.exp h - Real.exp (-h)) := by
    field_simp [hR_ne, hud]
    linear_combination Real.exp k * hexp_id
  rw [hqt_sub, hnum_eq, mul_div_assoc]

private lemma tendsto_half_nat_sub_sqrt_mul (c : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / 2 - √(N : ℝ) * c) atTop atTop := by
  have hsqrt_top : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hsqrt_top.eventually_ge_atTop (max 2 (2 * (max B 0 + |c|))))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := hN n hn
  have h2 : (2 : ℝ) ≤ √(n : ℝ) := le_trans (le_max_left _ _) hle
  have hB : 2 * (max B 0 + |c|) ≤ √(n : ℝ) := le_trans (le_max_right _ _) hle
  have hlin : max B 0 ≤ √(n : ℝ) / 2 - c := by
    linarith [le_abs_self c, neg_le_abs c]
  have hmul : 1 * max B 0 ≤ √(n : ℝ) * (√(n : ℝ) / 2 - c) :=
    mul_le_mul (by linarith : (1 : ℝ) ≤ √(n : ℝ)) hlin (le_max_right B 0) (by linarith)
  have hsq : √(n : ℝ) * (√(n : ℝ) / 2 - c) = (n : ℝ) / 2 - √(n : ℝ) * c := by
    rw [mul_sub, div_eq_mul_inv, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    ring
  rw [← hsq]
  linarith [le_max_left B 0]

/-- Convergence of the standardized in-the-money threshold index
`standardizedBinomialMap N (binomItmCutoff N S₀ (binomUp σ (T / N)) K)` to
`-Real.log (S₀ / K) / (σ * √T)`. -/
theorem tendsto_standardizedBinomialMap_binomItmCutoff {S₀ K T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        standardizedBinomialMap N (binomItmCutoff N S₀ (binomUp σ (T / N)) K))
      atTop (𝓝 (-Real.log (S₀ / K) / (σ * √T))) := by
  have hS₀K : S₀ / K ≠ 0 := (div_pos hS₀ hK).ne'
  set c : ℝ := Real.log (S₀ / K) / (2 * σ * √T)
  let x : ℕ → ℝ := fun N ↦ (N : ℝ) / 2 - √N * c
  have hsqrt_top : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hx_top : Tendsto x atTop atTop := tendsto_half_nat_sub_sqrt_mul c
  have hNx_top : Tendsto (fun N : ℕ ↦ (N : ℝ) - x N) atTop atTop := by
    refine (tendsto_half_nat_sub_sqrt_mul (-c)).congr fun N ↦ ?_
    dsimp only [x]
    ring
  have herr_lim : Tendsto (fun N : ℕ ↦ (2 / √(N : ℝ)) * (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsqrt_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_ge_atTop 1 |>.and
      ((hx_top.eventually_ge_atTop 0).and
        ((hNx_top.eventually_ge_atTop 1).and
          (herr_lim.eventually (gt_mem_nhds hε)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hx0, hNx1, herr⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdt_pos : 0 < T / (n : ℝ) := div_pos hT hn_pos
  have hlog_u : Real.log (binomUp σ (T / n)) = σ * √(T / (n : ℝ)) := by
    rw [binomUp_apply, Real.log_exp]
  have hx_eq : (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log (binomUp σ (T / n))) = x n := by
    dsimp only [x, c]
    rw [hlog_u, Real.sqrt_div hT.le n]
    have hsqT_ne : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hσ.ne', hsqT_ne, hsq_pos.ne']
  have hcut : binomItmCutoff n S₀ (binomUp σ (T / n)) K = Nat.floor (x n) + 1 := by
    rw [binomItmCutoff_apply]
    dsimp only
    rw [hx_eq, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx0))]
    have hfl_le : (Nat.floor (x n) : ℝ) ≤ x n := Nat.floor_le hx0
    have hfl_nat : Nat.floor (x n) ≤ n := by
      have hcast : (Nat.floor (x n) : ℝ) ≤ (n : ℝ) := by linarith
      exact Nat.cast_le.mp hcast
    exact Nat.min_eq_right (by omega)
  have hfl_lo : (0 : ℝ) < (Nat.floor (x n) : ℝ) + 1 - x n :=
    sub_pos.mpr (Nat.lt_floor_add_one (x n))
  have hfl_hi : (Nat.floor (x n) : ℝ) + 1 - x n ≤ 1 := by
    linarith [Nat.floor_le hx0]
  have hstd_eq : standardizedBinomialMap n (binomItmCutoff n S₀ (binomUp σ (T / n)) K) -
      (-Real.log (S₀ / K) / (σ * √T)) =
      (2 / √(n : ℝ)) * ((Nat.floor (x n) : ℝ) + 1 - x n) := by
    rw [hcut, standardizedBinomialMap_apply]
    push_cast
    dsimp only [x, c]
    have hsqT_ne : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hσ.ne', hsqT_ne, hsq_pos.ne', hS₀K]
    ring
  rw [Real.dist_eq, hstd_eq, abs_mul, abs_of_pos (by positivity), abs_of_pos hfl_lo]
  have hbound : (2 / √(n : ℝ)) * ((Nat.floor (x n) : ℝ) + 1 - x n) ≤ (2 / √(n : ℝ)) * 1 :=
    mul_le_mul_of_nonneg_left hfl_hi (by positivity)
  linarith

end ProbabilityAndCutoffAsymptotics

/-! ### Convergence of CRR binomial tails and call option price to Black--Scholes -/

section CRRConvergence

private def clampUnitInterval (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clampUnitInterval_coe_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (clampUnitInterval x : ℝ) = x := by
  change max 0 (min 1 x) = x
  rw [min_eq_right hx1, max_eq_right hx0]

private lemma tendsto_abs_mul_sqrt_div (r T : ℝ) :
    Tendsto (fun N : ℕ ↦ |r| * √(T / (N : ℝ))) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_sqrt_div_nat T).const_mul |r|

/-- Convergence of the CRR risk-neutral bond-numéraire upper tail `binomBondTail` (`A_2`) to
`cdf (gaussianReal 0 1) (dMinus S₀ r σ K T)`. -/
theorem tendsto_crrBondTail {S₀ K : ℝ} (r : ℝ) {T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        binomBondTail N S₀ (binomGrossRate r (T / N)) (binomUp σ (T / N))
          (binomDown σ (T / N)) K)
      atTop (𝓝 (cdf (gaussianReal 0 1) (dMinus S₀ r σ K T))) := by
  let p : ℕ → unitInterval := fun N ↦ clampUnitInterval (crrUpProb r σ (T / N))
  have hdt_lim := tendsto_abs_mul_sqrt_div r T
  have hp_lim : Tendsto (fun N : ℕ ↦ √N * ((p N : ℝ) - 1 / 2))
      atTop (𝓝 ((r - σ ^ 2 / 2) / (2 * σ) * √T)) := by
    refine (tendsto_sqrt_mul_crrUpProb_sub_half r hT hσ).congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      hdt_lim.eventually (gt_mem_nhds hσ)] with N hN hrσ
    have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
    obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ hdt
    dsimp only [p]
    rw [clampUnitInterval_coe_eq hq0.le hq1.le]
  have hm_lim := tendsto_standardizedBinomialMap_binomItmCutoff hS₀ hK hT hσ
  have hclt := tendsto_binomial_upperTail_of_tendsto hp_lim hm_lim
  have hd2_eq : 2 * ((r - σ ^ 2 / 2) / (2 * σ) * √T) - (-Real.log (S₀ / K) / (σ * √T)) =
      dMinus S₀ r σ K T := by
    rw [dMinus_eq]
    have hsqT_ne : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hsqT_sq : √T ^ 2 = T := Real.sq_sqrt hT.le
    field_simp [hσ.ne', hsqT_ne]
    rw [hsqT_sq]
    ring
  rw [hd2_eq] at hclt
  refine hclt.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    hdt_lim.eventually (gt_mem_nhds hσ)] with N hN hrσ
  have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ hdt
  have hp_eq : (p N : ℝ) = crrUpProb r σ (T / N) := clampUnitInterval_coe_eq hq0.le hq1.le
  rw [binomBondTail_apply, ← crrUpProb_apply]
  simp_rw [hp_eq]

/-- Convergence of the CRR stock-numéraire upper tail `binomStockTail` (`A_1`) to
`cdf (gaussianReal 0 1) (dPlus S₀ r σ K T)`. -/
theorem tendsto_crrStockTail {S₀ K : ℝ} (r : ℝ) {T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        binomStockTail N S₀ (binomGrossRate r (T / N)) (binomUp σ (T / N))
          (binomDown σ (T / N)) K)
      atTop (𝓝 (cdf (gaussianReal 0 1) (dPlus S₀ r σ K T))) := by
  let qtilde : ℕ → ℝ := fun N ↦
    ProbabilityTheory.crrStockNumeraireProb (binomGrossRate r (T / N))
      (binomUp σ (T / N)) (binomDown σ (T / N))
  let p : ℕ → unitInterval := fun N ↦ clampUnitInterval (qtilde N)
  have hdt_lim := tendsto_abs_mul_sqrt_div r T
  have hp_lim : Tendsto (fun N : ℕ ↦ √N * ((p N : ℝ) - 1 / 2))
      atTop (𝓝 ((r + σ ^ 2 / 2) / (2 * σ) * √T)) := by
    refine (tendsto_sqrt_mul_crrStockNumeraireProb_sub_half r hT hσ).congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      hdt_lim.eventually (gt_mem_nhds hσ)] with N hN hrσ
    have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
    obtain ⟨hdR, hRu⟩ := binomDown_lt_grossRate_lt_binomUp hrσ hdt
    obtain ⟨hq0, hq1⟩ :=
      ProbabilityTheory.crrStockNumeraireProb_mem_Ioo (binomDown_pos σ (T / N)) hdR hRu
    dsimp only [p, qtilde]
    rw [clampUnitInterval_coe_eq hq0.le hq1.le]
  have hm_lim := tendsto_standardizedBinomialMap_binomItmCutoff hS₀ hK hT hσ
  have hclt := tendsto_binomial_upperTail_of_tendsto hp_lim hm_lim
  have hd1_eq : 2 * ((r + σ ^ 2 / 2) / (2 * σ) * √T) - (-Real.log (S₀ / K) / (σ * √T)) =
      dPlus S₀ r σ K T := by
    rw [dPlus_def]
    have hsqT_ne : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hsqT_sq : √T ^ 2 = T := Real.sq_sqrt hT.le
    field_simp [hσ.ne', hsqT_ne]
    rw [hsqT_sq]
    ring
  rw [hd1_eq] at hclt
  refine hclt.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    hdt_lim.eventually (gt_mem_nhds hσ)] with N hN hrσ
  have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  obtain ⟨hdR, hRu⟩ := binomDown_lt_grossRate_lt_binomUp hrσ hdt
  obtain ⟨hq0, hq1⟩ :=
    ProbabilityTheory.crrStockNumeraireProb_mem_Ioo (binomDown_pos σ (T / N)) hdR hRu
  have hp_eq : (p N : ℝ) = qtilde N := clampUnitInterval_coe_eq hq0.le hq1.le
  rw [binomStockTail_apply]
  simp_rw [hp_eq]
  dsimp only [qtilde]

/-- **Continuous-time convergence of the CRR binomial call option price to Black--Scholes**:
for `0 < S₀`, `0 < K`, `0 < T`, `0 < σ`, and all `r : ℝ`,
`crrBinomCallPrice N S₀ K r T σ → callPrice S₀ r σ K T` as `N → ∞`. -/
theorem tendsto_crrBinomCallPrice {S₀ K : ℝ} (r : ℝ) {T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto (fun N : ℕ ↦ crrBinomCallPrice N S₀ K r T σ)
      atTop (𝓝 (callPrice S₀ r σ K T)) := by
  have h1 := (tendsto_crrStockTail r hS₀ hK hT hσ).const_mul S₀
  have h2 := (tendsto_crrBondTail r hS₀ hK hT hσ).const_mul (K * Real.exp (-r * T))
  have hlim := h1.sub h2
  have hbs_eq : S₀ * cdf (gaussianReal 0 1) (dPlus S₀ r σ K T) -
      K * Real.exp (-r * T) * cdf (gaussianReal 0 1) (dMinus S₀ r σ K T) =
      callPrice S₀ r σ K T :=
    (callPrice_def S₀ r σ K T).symm
  rw [hbs_eq] at hlim
  refine hlim.congr' ?_
  have hdt_lim := tendsto_abs_mul_sqrt_div r T
  filter_upwards [eventually_ge_atTop 1,
    hdt_lim.eventually (gt_mem_nhds hσ)] with N hN hrσ
  rw [crrBinomCallPrice_eq_sub_tails hN hS₀ hK hT hrσ]
  have hR_pow : (binomGrossRate r (T / N) ^ N)⁻¹ = Real.exp (-r * T) := by
    rw [binomGrossRate_apply, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]
  rw [hR_pow]

end CRRConvergence

/-! ### Asymptotic limit of the paper's linearized call price and zero-rate drift bias -/

section LinearizedLimitAndBias

/-- Continuous-time asymptotic limit of the paper's linearized binomial call option price
`paperBinomCallPrice N S₀ K r T σ` as `N → ∞`:
`S₀ exp(σ^2 T / 2) Φ((ln(S₀ / K) + (r + σ^2) T) / (σ √T)) -`
`e^{-rT} K Φ((ln(S₀ / K) + r T) / (σ √T))`. -/
def paperLinearCallLimit (S₀ K r T σ : ℝ) : ℝ :=
  S₀ * Real.exp (σ ^ 2 / 2 * T) *
      cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + (r + σ ^ 2) * T) / (σ * √T)) -
    Real.exp (-r * T) * K *
      cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + r * T) / (σ * √T))

/-- Definitional formula for `paperLinearCallLimit`. -/
theorem paperLinearCallLimit_def :
    paperLinearCallLimit = fun S₀ K r T σ ↦
      S₀ * Real.exp (σ ^ 2 / 2 * T) *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + (r + σ ^ 2) * T) / (σ * √T)) -
        Real.exp (-r * T) * K *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + r * T) / (σ * √T)) :=
  rfl

/-- Evaluation formula for `paperLinearCallLimit`. -/
@[simp, grind =]
theorem paperLinearCallLimit_apply (S₀ K r T σ : ℝ) :
    paperLinearCallLimit S₀ K r T σ =
      S₀ * Real.exp (σ ^ 2 / 2 * T) *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + (r + σ ^ 2) * T) / (σ * √T)) -
        Real.exp (-r * T) * K *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + r * T) / (σ * √T)) :=
  rfl

private lemma paper_callPayoff_split {N : ℕ} (hN : 1 ≤ N) {S₀ K T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    let m := binomItmCutoff N S₀ (binomUp σ (T / N)) K
    m ≤ N + 1 ∧
      ∀ j ≤ N,
        (m ≤ j → K ≤ S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) ∧
        (j < m → S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j) ≤ K) := by
  intro m
  have hm : m ≤ N + 1 := by
    dsimp only [m]
    rw [binomItmCutoff_apply]
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.min_le_left _ _
  refine ⟨hm, fun j hjN ↦ ?_⟩
  have hdt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  have hgt_iff := crrTerminalStock_gt_iff hS₀ hK hσ hdt hjN
  have hlog_u : Real.log (binomUp σ (T / N)) = σ * √(T / (N : ℝ)) := by
    rw [binomUp_apply, Real.log_exp]
  have hx_eq : (N : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log (binomUp σ (T / N))) =
      itmThreshold S₀ K σ (T / N) N := by
    rw [itmThreshold_apply, hlog_u]
    ring
  constructor
  · intro hmj
    have hgt : (j : ℝ) > itmThreshold S₀ K σ (T / N) N := by
      dsimp only [m] at hmj
      rw [binomItmCutoff_apply] at hmj
      dsimp only at hmj
      rw [hx_eq] at hmj
      split_ifs at hmj with hx
      · have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      · have hfl : Nat.floor (itmThreshold S₀ K σ (T / N) N) + 1 ≤ j := by
          change min (N + 1) (Nat.floor (itmThreshold S₀ K σ (T / N) N) + 1) ≤ j at hmj
          rcases le_total (N + 1) (Nat.floor (itmThreshold S₀ K σ (T / N) N) + 1) with
            hmin | hmin
          · rw [min_eq_left hmin] at hmj
            omega
          · rw [min_eq_right hmin] at hmj
            exact hmj
        have h1 : itmThreshold S₀ K σ (T / N) N <
            (Nat.floor (itmThreshold S₀ K σ (T / N) N) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2 : ((Nat.floor (itmThreshold S₀ K σ (T / N) N) + 1 : ℕ) : ℝ) ≤ (j : ℝ) :=
          Nat.cast_le.mpr hfl
        push_cast at h2
        linarith
    exact (hgt_iff.mpr hgt).le
  · intro hjm
    have hle : (j : ℝ) ≤ itmThreshold S₀ K σ (T / N) N := by
      dsimp only [m] at hjm
      rw [binomItmCutoff_apply] at hjm
      dsimp only at hjm
      rw [hx_eq] at hjm
      split_ifs at hjm with hx
      · omega
      · have hx0 : 0 ≤ itmThreshold S₀ K σ (T / N) N := not_lt.mp hx
        have hlt : j < Nat.floor (itmThreshold S₀ K σ (T / N) N) + 1 :=
          lt_of_lt_of_le hjm (Nat.min_le_right _ _)
        have hfl : j ≤ Nat.floor (itmThreshold S₀ K σ (T / N) N) := by omega
        exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le hx0)
    by_contra hnot
    push Not at hnot
    have hgt := hgt_iff.mp hnot
    linarith

private lemma tendsto_paperWeight_pow {r T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        (paperLinearUpProb r σ (T / N) * binomUp σ (T / N) +
          (1 - paperLinearUpProb r σ (T / N)) * binomDown σ (T / N)) ^ N)
      atTop (𝓝 (Real.exp ((r + σ ^ 2 / 2) * T))) := by
  let W : ℕ → ℝ := fun N ↦
    paperLinearUpProb r σ (T / N) * binomUp σ (T / N) +
      (1 - paperLinearUpProb r σ (T / N)) * binomDown σ (T / N)
  have hexp_neg := tendsto_exp_mul_sqrt_div (-σ) T
  have hexp_h := tendsto_expm1Div_mul_sqrt_div σ T
  have hexp_2h := tendsto_expm1Div_mul_sqrt_div (2 * σ) T
  have hN_sub : Tendsto (fun N : ℕ ↦ (N : ℝ) * (W N - 1))
      atTop (𝓝 ((r + σ ^ 2 / 2) * T)) := by
    have hlim :
        Tendsto
          (fun N : ℕ ↦
            (σ ^ 2 / 2 * T) * Real.exp (-σ * √(T / (N : ℝ))) *
                expm1Div (σ * √(T / (N : ℝ))) ^ 2 +
              (r * T) * Real.exp (-σ * √(T / (N : ℝ))) *
                expm1Div (2 * σ * √(T / (N : ℝ))))
          atTop (𝓝 ((σ ^ 2 / 2 * T) * 1 * 1 ^ 2 + (r * T) * 1 * 1)) :=
      ((hexp_neg.const_mul (σ ^ 2 / 2 * T)).mul (hexp_h.pow 2)).add
        ((hexp_neg.const_mul (r * T)).mul hexp_2h)
    rw [show (σ ^ 2 / 2 * T) * 1 * 1 ^ 2 + (r * T) * 1 * 1 = (r + σ ^ 2 / 2) * T from by ring]
      at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdt_pos : 0 < T / (N : ℝ) := div_pos hT hN_pos
    have hsq_sq : √(T / (N : ℝ)) ^ 2 = T / (N : ℝ) := Real.sq_sqrt hdt_pos.le
    dsimp only [W]
    rw [paperLinearUpProb_apply, binomUp_apply, binomDown_apply]
    set h : ℝ := σ * √(T / (N : ℝ))
    rw [show -σ * √(T / (N : ℝ)) = -h from by ring,
      show 2 * σ * √(T / (N : ℝ)) = 2 * h from by ring]
    have hW_split :
        (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h +
          (1 - (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ))) * Real.exp (-h) - 1 =
        (1 / 2) * (Real.exp h + Real.exp (-h) - 2) +
          (r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp (-h) * (Real.exp (2 * h) - 1) := by
      have hexp2 : Real.exp (-h) * Real.exp (2 * h) = Real.exp h := by
        rw [← Real.exp_add, show -h + 2 * h = h from by ring]
      calc (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h +
            (1 - (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ))) * Real.exp (-h) - 1
          = (1 / 2) * (Real.exp h + Real.exp (-h) - 2) +
              (r * √(T / (N : ℝ)) / (2 * σ)) * (Real.exp h - Real.exp (-h)) := by ring
        _ = (1 / 2) * (Real.exp h + Real.exp (-h) - 2) +
              (r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp (-h) * (Real.exp (2 * h) - 1) := by
            rw [← hexp2]
            ring
    rw [hW_split, exp_add_exp_neg_sub_two h, ← mul_expm1Div_eq h, ← mul_expm1Div_eq (2 * h)]
    have hh2 : h ^ 2 = σ ^ 2 * (T / (N : ℝ)) := by
      dsimp only [h]
      rw [mul_pow, hsq_sq]
    have hhr : (r * √(T / (N : ℝ)) / (2 * σ)) * (2 * h) = r * (T / (N : ℝ)) := by
      dsimp only [h]
      calc (r * √(T / (N : ℝ)) / (2 * σ)) * (2 * (σ * √(T / (N : ℝ))))
          = r * (√(T / (N : ℝ)) * √(T / (N : ℝ))) := by
              field_simp [hσ.ne']
        _ = r * (T / (N : ℝ)) := by rw [Real.mul_self_sqrt hdt_pos.le]
    have hNT : (N : ℝ) * (T / (N : ℝ)) = T := mul_div_cancel₀ T hN_pos.ne'
    have hterm1_eq : (N : ℝ) * ((1 / 2) * (Real.exp (-h) * (h * expm1Div h) ^ 2)) =
        (σ ^ 2 / 2 * T) * Real.exp (-h) * expm1Div h ^ 2 := by
      calc (N : ℝ) * ((1 / 2) * (Real.exp (-h) * (h * expm1Div h) ^ 2))
          = (σ ^ 2 / 2) * ((N : ℝ) * (T / (N : ℝ))) * Real.exp (-h) * expm1Div h ^ 2 := by
              rw [mul_pow, hh2]
              ring
        _ = (σ ^ 2 / 2 * T) * Real.exp (-h) * expm1Div h ^ 2 := by rw [hNT]
    have hterm2_eq : (N : ℝ) *
          ((r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp (-h) * ((2 * h) * expm1Div (2 * h))) =
        (r * T) * Real.exp (-h) * expm1Div (2 * h) := by
      calc (N : ℝ) *
            ((r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp (-h) * ((2 * h) * expm1Div (2 * h)))
          = (N : ℝ) * ((r * √(T / (N : ℝ)) / (2 * σ)) * (2 * h)) *
              Real.exp (-h) * expm1Div (2 * h) := by ring
        _ = (r * T) * Real.exp (-h) * expm1Div (2 * h) := by
            rw [hhr, ← mul_assoc (N : ℝ) r, mul_comm (N : ℝ) r, mul_assoc r, hNT]
    rw [mul_add, hterm1_eq, hterm2_eq]
  exact (Real.tendsto_one_add_pow_exp_of_tendsto hN_sub).congr fun N ↦ by
    dsimp only [W]
    ring

private lemma tendsto_sqrt_mul_paperTilted_sub_half (r : ℝ) {T σ : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto
      (fun N : ℕ ↦
        √N *
          ((paperLinearUpProb r σ (T / N) * binomUp σ (T / N)) /
            (paperLinearUpProb r σ (T / N) * binomUp σ (T / N) +
              (1 - paperLinearUpProb r σ (T / N)) * binomDown σ (T / N)) - 1 / 2))
      atTop (𝓝 ((r + σ ^ 2) / (2 * σ) * √T)) := by
  let W : ℕ → ℝ := fun N ↦
    paperLinearUpProb r σ (T / N) * binomUp σ (T / N) +
      (1 - paperLinearUpProb r σ (T / N)) * binomDown σ (T / N)
  have hsq_dt := tendsto_sqrt_div_nat T
  have hexp_pos := tendsto_exp_mul_sqrt_div σ T
  have hexp_neg := tendsto_exp_mul_sqrt_div (-σ) T
  have hexp_2h := tendsto_expm1Div_mul_sqrt_div (2 * σ) T
  have hp_lim : Tendsto (fun N : ℕ ↦ paperLinearUpProb r σ (T / N)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / 2 + r * √(T / (N : ℝ)) / (2 * σ))
        atTop (𝓝 (1 / 2 + r * 0 / (2 * σ))) :=
      tendsto_const_nhds.add ((hsq_dt.const_mul r).div_const (2 * σ))
    rw [mul_zero, zero_div, add_zero] at h1
    exact h1.congr fun N ↦ (paperLinearUpProb_apply r σ (T / N)).symm
  have hW_lim : Tendsto W atTop (𝓝 1) := by
    have h1 :
        Tendsto
          (fun N : ℕ ↦
            paperLinearUpProb r σ (T / N) * Real.exp (σ * √(T / (N : ℝ))) +
              (1 - paperLinearUpProb r σ (T / N)) * Real.exp (-σ * √(T / (N : ℝ))))
          atTop (𝓝 ((1 / 2) * 1 + (1 - 1 / 2) * 1)) :=
      (hp_lim.mul hexp_pos).add
        ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp_lim).mul hexp_neg)
    rw [show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1 = 1 from by norm_num] at h1
    refine h1.congr fun N ↦ ?_
    dsimp only [W]
    rw [binomUp_apply, binomDown_apply]
  have hW_ev : ∀ᶠ N in atTop, 0 < W N :=
    hW_lim.eventually (lt_mem_nhds zero_lt_one)
  have hnum :
      Tendsto
        (fun N : ℕ ↦
          (σ * √T) * Real.exp (-σ * √(T / (N : ℝ))) * expm1Div (2 * σ * √(T / (N : ℝ))) +
            (r * √T / (2 * σ)) *
              (Real.exp (σ * √(T / (N : ℝ))) + Real.exp (-σ * √(T / (N : ℝ)))))
        atTop (𝓝 ((σ * √T) * 1 * 1 + (r * √T / (2 * σ)) * (1 + 1))) :=
    ((hexp_neg.const_mul (σ * √T)).mul hexp_2h).add
      ((hexp_pos.add hexp_neg).const_mul (r * √T / (2 * σ)))
  have hquot := hnum.div (hW_lim.const_mul 2) (by norm_num)
  have hlim_eq : ((σ * √T) * 1 * 1 + (r * √T / (2 * σ)) * (1 + 1)) / (2 * 1) =
      (r + σ ^ 2) / (2 * σ) * √T := by
    field_simp [hσ.ne']
    ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hW_ev] with N hN hW0
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsq_div : √(T / (N : ℝ)) = √T / √(N : ℝ) := Real.sqrt_div hT.le N
  have hgoal_eq :
      √N * ((paperLinearUpProb r σ (T / N) * binomUp σ (T / N)) /
        (paperLinearUpProb r σ (T / N) * binomUp σ (T / N) +
          (1 - paperLinearUpProb r σ (T / N)) * binomDown σ (T / N)) - 1 / 2) =
      √N * ((paperLinearUpProb r σ (T / N) * binomUp σ (T / N)) / W N - 1 / 2) := rfl
  rw [hgoal_eq, paperLinearUpProb_apply, binomUp_apply]
  set h : ℝ := σ * √(T / (N : ℝ))
  have hdiff_exp : Real.exp h - Real.exp (-h) = Real.exp (-h) * (Real.exp (2 * h) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -h + 2 * h = h from by ring]
  have hnum_split :
      2 * ((1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h) -
        ((1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h +
          (1 - (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ))) * Real.exp (-h)) =
      (1 / 2) * (Real.exp h - Real.exp (-h)) +
        (r * √(T / (N : ℝ)) / (2 * σ)) * (Real.exp h + Real.exp (-h)) := by
    ring
  rw [show ((1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h) / W N - 1 / 2 =
      (2 * ((1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h) - W N) / (2 * W N) by
    field_simp [hW0.ne']]
  have hW_def : W N = (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ)) * Real.exp h +
      (1 - (1 / 2 + r * √(T / (N : ℝ)) / (2 * σ))) * Real.exp (-h) := by
    dsimp only [W, h]
    rw [paperLinearUpProb_apply, binomUp_apply, binomDown_apply,
      show -σ * √(T / (N : ℝ)) = -(σ * √(T / (N : ℝ))) from by ring]
  rw [Pi.div_apply,
    show 2 * σ * √(T / (N : ℝ)) = 2 * h from by dsimp only [h]; ring,
    show -σ * √(T / (N : ℝ)) = -h from by dsimp only [h]; ring,
    hW_def, hnum_split, hdiff_exp, ← mul_expm1Div_eq (2 * h), ← hW_def, mul_div_assoc]
  dsimp only [h]
  rw [hsq_div]
  field_simp [hσ.ne', hsqN_pos.ne']

/-- **Continuous-time convergence of the paper's linearized-probability call option price**:
for `0 < S₀`, `0 < K`, `0 < T`, `0 < σ`, and all `r : ℝ`,
`paperBinomCallPrice N S₀ K r T σ → paperLinearCallLimit S₀ K r T σ` as `N → ∞`. -/
theorem tendsto_paperBinomCallPrice {S₀ K : ℝ} (r : ℝ) {T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    Tendsto (fun N : ℕ ↦ paperBinomCallPrice N S₀ K r T σ)
      atTop (𝓝 (paperLinearCallLimit S₀ K r T σ)) := by
  let p_real : ℕ → ℝ := fun N ↦ paperLinearUpProb r σ (T / N)
  let W : ℕ → ℝ := fun N ↦
    p_real N * binomUp σ (T / N) + (1 - p_real N) * binomDown σ (T / N)
  let q_real : ℕ → ℝ := fun N ↦ (p_real N * binomUp σ (T / N)) / W N
  let p_unit : ℕ → unitInterval := fun N ↦ clampUnitInterval (p_real N)
  let q_unit : ℕ → unitInterval := fun N ↦ clampUnitInterval (q_real N)
  have hsq_dt := tendsto_sqrt_div_nat T
  have hp_real_lim : Tendsto p_real atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / 2 + r * √(T / (N : ℝ)) / (2 * σ))
        atTop (𝓝 (1 / 2 + r * 0 / (2 * σ))) :=
      tendsto_const_nhds.add ((hsq_dt.const_mul r).div_const (2 * σ))
    rw [mul_zero, zero_div, add_zero] at h1
    exact h1.congr fun N ↦ (paperLinearUpProb_apply r σ (T / N)).symm
  have hu_lim : Tendsto (fun N : ℕ ↦ binomUp σ (T / N)) atTop (𝓝 1) :=
    (tendsto_exp_mul_sqrt_div σ T).congr fun N ↦ (binomUp_apply σ (T / N)).symm
  have hd_lim : Tendsto (fun N : ℕ ↦ binomDown σ (T / N)) atTop (𝓝 1) :=
    (tendsto_exp_mul_sqrt_div (-σ) T).congr fun N ↦ (binomDown_apply σ (T / N)).symm
  have hW_lim : Tendsto W atTop (𝓝 1) := by
    have h1 :
        Tendsto (fun N : ℕ ↦ p_real N * binomUp σ (T / N) + (1 - p_real N) * binomDown σ (T / N))
          atTop (𝓝 ((1 / 2) * 1 + (1 - 1 / 2) * 1)) :=
      (hp_real_lim.mul hu_lim).add
        ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp_real_lim).mul hd_lim)
    rw [show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1 = 1 from by norm_num] at h1
    exact h1
  have hq_real_lim : Tendsto q_real atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (p_real N * binomUp σ (T / N)) / W N)
        atTop (𝓝 (((1 / 2) * 1) / 1)) :=
      (hp_real_lim.mul hu_lim).div hW_lim one_ne_zero
    rw [show ((1 / 2 : ℝ) * 1) / 1 = 1 / 2 from by norm_num] at h1
    exact h1
  have hp_ev : ∀ᶠ N in atTop, 0 < p_real N ∧ p_real N < 1 :=
    (hp_real_lim.eventually (lt_mem_nhds (by norm_num))).and
      (hp_real_lim.eventually (gt_mem_nhds (by norm_num)))
  have hW_ev : ∀ᶠ N in atTop, 0 < W N :=
    hW_lim.eventually (lt_mem_nhds zero_lt_one)
  have hq_ev : ∀ᶠ N in atTop, 0 < q_real N ∧ q_real N < 1 :=
    (hq_real_lim.eventually (lt_mem_nhds (by norm_num))).and
      (hq_real_lim.eventually (gt_mem_nhds (by norm_num)))
  have hp_sqrt : Tendsto (fun N : ℕ ↦ √N * ((p_unit N : ℝ) - 1 / 2))
      atTop (𝓝 (r / (2 * σ) * √T)) := by
    have hconst : Tendsto (fun _ : ℕ ↦ r / (2 * σ) * √T) atTop (𝓝 (r / (2 * σ) * √T)) :=
      tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hp_ev] with N hN ⟨hp0, hp1⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqN_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    dsimp only [p_unit]
    rw [clampUnitInterval_coe_eq hp0.le hp1.le]
    dsimp only [p_real]
    rw [paperLinearUpProb_apply, Real.sqrt_div hT.le N]
    field_simp [hσ.ne', hsqN_ne]
    ring
  have hq_sqrt : Tendsto (fun N : ℕ ↦ √N * ((q_unit N : ℝ) - 1 / 2))
      atTop (𝓝 ((r + σ ^ 2) / (2 * σ) * √T)) := by
    refine (tendsto_sqrt_mul_paperTilted_sub_half r hT hσ).congr' ?_
    filter_upwards [hq_ev] with N ⟨hq0, hq1⟩
    dsimp only [q_unit]
    rw [clampUnitInterval_coe_eq hq0.le hq1.le]
  have hm_lim := tendsto_standardizedBinomialMap_binomItmCutoff hS₀ hK hT hσ
  have hp_tail := tendsto_binomial_upperTail_of_tendsto hp_sqrt hm_lim
  have hq_tail := tendsto_binomial_upperTail_of_tendsto hq_sqrt hm_lim
  have hp_arg : 2 * (r / (2 * σ) * √T) - (-Real.log (S₀ / K) / (σ * √T)) =
      (Real.log (S₀ / K) + r * T) / (σ * √T) := by
    have hsqT_ne : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hsqT_sq : √T ^ 2 = T := Real.sq_sqrt hT.le
    field_simp [hσ.ne', hsqT_ne]
    rw [hsqT_sq]
    ring
  have hq_arg : 2 * ((r + σ ^ 2) / (2 * σ) * √T) - (-Real.log (S₀ / K) / (σ * √T)) =
      (Real.log (S₀ / K) + (r + σ ^ 2) * T) / (σ * √T) := by
    have hsqT_ne : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hsqT_sq : √T ^ 2 = T := Real.sq_sqrt hT.le
    field_simp [hσ.ne', hsqT_ne]
    rw [hsqT_sq]
    ring
  rw [hp_arg] at hp_tail
  rw [hq_arg] at hq_tail
  have hW_pow := tendsto_paperWeight_pow (r := r) hT hσ
  have hterm1 :
      Tendsto
        (fun N : ℕ ↦
          (S₀ * Real.exp (-r * T)) * W N ^ N *
            ∑ j ∈ Finset.Ico (binomItmCutoff N S₀ (binomUp σ (T / N)) K) (N + 1),
              (N.choose j : ℝ) * (q_unit N : ℝ) ^ j * (1 - (q_unit N : ℝ)) ^ (N - j))
        atTop
        (𝓝 ((S₀ * Real.exp (-r * T)) * Real.exp ((r + σ ^ 2 / 2) * T) *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + (r + σ ^ 2) * T) / (σ * √T)))) :=
    ((hW_pow.const_mul (S₀ * Real.exp (-r * T))).mul hq_tail)
  have hterm2 :
      Tendsto
        (fun N : ℕ ↦
          (Real.exp (-r * T) * K) *
            ∑ j ∈ Finset.Ico (binomItmCutoff N S₀ (binomUp σ (T / N)) K) (N + 1),
              (N.choose j : ℝ) * (p_unit N : ℝ) ^ j * (1 - (p_unit N : ℝ)) ^ (N - j))
        atTop
        (𝓝 ((Real.exp (-r * T) * K) *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + r * T) / (σ * √T)))) :=
    hp_tail.const_mul (Real.exp (-r * T) * K)
  have hlim := hterm1.sub hterm2
  have hlim_eq :
      (S₀ * Real.exp (-r * T)) * Real.exp ((r + σ ^ 2 / 2) * T) *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + (r + σ ^ 2) * T) / (σ * √T)) -
        (Real.exp (-r * T) * K) *
          cdf (gaussianReal 0 1) ((Real.log (S₀ / K) + r * T) / (σ * √T)) =
      paperLinearCallLimit S₀ K r T σ := by
    rw [paperLinearCallLimit_apply]
    have hexp_mul : Real.exp (-r * T) * Real.exp ((r + σ ^ 2 / 2) * T) =
        Real.exp (σ ^ 2 / 2 * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc S₀, hexp_mul]
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp_ev, hW_ev, hq_ev] with
    N hN ⟨hp0, hp1⟩ hW0 ⟨hq0, hq1⟩
  have hp_eq : (p_unit N : ℝ) = p_real N := clampUnitInterval_coe_eq hp0.le hp1.le
  have hq_eq : (q_unit N : ℝ) = q_real N := clampUnitInterval_coe_eq hq0.le hq1.le
  simp_rw [hp_eq, hq_eq]
  rw [paperBinomCallPrice_apply, latticeBackwardPrice_zero_eq_sum]
  have hR_pow : (binomGrossRate r (T / N) ^ N)⁻¹ = Real.exp (-r * T) := by
    rw [binomGrossRate_apply, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]
  rw [hR_pow]
  obtain ⟨hm_le, hsplit⟩ := paper_callPayoff_split hN hS₀ hK hT hσ
  set m : ℕ := binomItmCutoff N S₀ (binomUp σ (T / N)) K
  rw [← Finset.sum_range_add_sum_Ico _ hm_le]
  have hlow : ∑ j ∈ Finset.range m,
      (N.choose j : ℝ) * p_real N ^ j * (1 - p_real N) ^ (N - j) *
        ProbabilityTheory.callPayoff K
          (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hjN : j ≤ N := by omega
    rw [ProbabilityTheory.callPayoff_of_le ((hsplit j hjN).2 hjm), mul_zero]
  rw [hlow, zero_add]
  have hIco_split :
      (∑ j ∈ Finset.Ico m (N + 1),
        (N.choose j : ℝ) * p_real N ^ j * (1 - p_real N) ^ (N - j) *
          ProbabilityTheory.callPayoff K
            (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) =
      S₀ * W N ^ N * (∑ j ∈ Finset.Ico m (N + 1),
          (N.choose j : ℝ) * q_real N ^ j * (1 - q_real N) ^ (N - j)) -
        K * ∑ j ∈ Finset.Ico m (N + 1),
          (N.choose j : ℝ) * p_real N ^ j * (1 - p_real N) ^ (N - j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hmj, hj1⟩ := Finset.mem_Ico.mp hj
    have hjN : j ≤ N := by omega
    rw [ProbabilityTheory.callPayoff_of_ge ((hsplit j hjN).1 hmj)]
    have hW_ne : p_real N * binomUp σ (T / N) +
        (1 - p_real N) * binomDown σ (T / N) ≠ 0 := hW0.ne'
    have h1q : 1 - q_real N = ((1 - p_real N) * binomDown σ (T / N)) / W N := by
      dsimp only [q_real, W]
      field_simp [hW_ne]
      ring
    dsimp only [q_real]
    rw [h1q, div_pow, div_pow, mul_pow, mul_pow]
    have hWj : W N ^ j ≠ 0 := (pow_pos hW0 j).ne'
    have hWNj : W N ^ (N - j) ≠ 0 := (pow_pos hW0 (N - j)).ne'
    have hWsplit : W N ^ N = W N ^ j * W N ^ (N - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjN]
    field_simp [hWj, hWNj]
    rw [hWsplit]
    ring
  rw [hIco_split]
  ring

/-- At zero risk-free rate `r = 0`, the Black--Scholes European call price never exceeds the
asymptotic limit `paperLinearCallLimit S₀ K 0 T σ` of the paper's linearized binomial call
price. -/
theorem blackScholesCall_le_paperLinearCallLimit_zero_rate {S₀ K T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hσ : 0 < σ) :
    callPrice S₀ 0 σ K T ≤ paperLinearCallLimit S₀ K 0 T σ := by
  refine le_of_tendsto_of_tendsto
    (tendsto_crrBinomCallPrice 0 hS₀ hK hT hσ)
    (tendsto_paperBinomCallPrice 0 hS₀ hK hT hσ) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact crrBinomCallPrice_le_paperBinomCallPrice_zero_rate hN hS₀ hT hσ

/-- Strict zero-rate asymptotic call-price bias at the paper's benchmark parameters
`S₀ = 100`, `K = 100`, `r = 0`, `T = 1`, `σ = 1 / 5`:
`callPrice 100 0 (1 / 5) 100 1 < paperLinearCallLimit 100 100 0 1 (1 / 5)`. -/
theorem blackScholesCall_lt_paperLinearCallLimit_zero_rate :
    callPrice 100 0 (1 / 5) 100 1 < paperLinearCallLimit 100 100 0 1 (1 / 5) := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsqrt_gt : (2 : ℝ) < √(2 * π) := by
    have h4 : (2 : ℝ) ^ 2 < 2 * π := by linarith
    exact Real.lt_sqrt_of_sq_lt h4
  have hsqrt_pos : 0 < √(2 * π) := by linarith
  have hinv_lt : (√(2 * π))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hsqrt_gt
  have hinv_pos : 0 < (√(2 * π))⁻¹ := inv_pos.mpr hsqrt_pos
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have hsym := cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at hsym
    linarith
  obtain ⟨ξ₁, _, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope
    (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1)
    (by norm_num : (0 : ℝ) < 1 / 10)
    (fun t _ ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
  have hpdf_le : gaussianPDFReal 0 1 ξ₁ ≤ (√(2 * π))⁻¹ := by
    rw [gaussianPDFReal_zero_one]
    have hexp_le : Real.exp (-(ξ₁ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ₁])
    calc (√(2 * π))⁻¹ * Real.exp (-(ξ₁ ^ 2 / 2))
        ≤ (√(2 * π))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le hinv_pos.le
      _ = (√(2 * π))⁻¹ := mul_one _
  have hcdf_hi : cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) 0 ≤
      (1 / 10) * (√(2 * π))⁻¹ := by
    have hslope : cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) 0 =
        (1 / 10) * gaussianPDFReal 0 1 ξ₁ := by
      rw [eq_div_iff (by norm_num)] at hξ₁_eq
      linarith
    rw [hslope]
    exact mul_le_mul_of_nonneg_left hpdf_le (by norm_num)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope
    (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1)
    (by norm_num : (0 : ℝ) < 1 / 5)
    (fun t _ ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
  have hpdf_ge : (49 / 50 : ℝ) * (√(2 * π))⁻¹ ≤ gaussianPDFReal 0 1 ξ₂ := by
    rw [gaussianPDFReal_zero_one]
    have hξ₂_sq : ξ₂ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      have h1 : 0 ≤ ξ₂ := hξ₂_mem.1.le
      have h2 : ξ₂ ≤ 1 / 5 := hξ₂_mem.2.le
      nlinarith
    have hexp_ge : (49 / 50 : ℝ) ≤ Real.exp (-(ξ₂ ^ 2 / 2)) := by
      have h1 : (49 / 50 : ℝ) ≤ Real.exp (-1 / 50) := by
        linarith [Real.add_one_le_exp (-1 / 50)]
      have h2 : Real.exp (-1 / 50) ≤ Real.exp (-(ξ₂ ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact h1.trans h2
    calc (49 / 50 : ℝ) * (√(2 * π))⁻¹
        ≤ Real.exp (-(ξ₂ ^ 2 / 2)) * (√(2 * π))⁻¹ :=
          mul_le_mul_of_nonneg_right hexp_ge hinv_pos.le
      _ = (√(2 * π))⁻¹ * Real.exp (-(ξ₂ ^ 2 / 2)) := mul_comm _ _
  have hcdf_lo : 1 / 2 + (49 / 250 : ℝ) * (√(2 * π))⁻¹ ≤ cdf (gaussianReal 0 1) (1 / 5) := by
    have hslope : cdf (gaussianReal 0 1) (1 / 5) - cdf (gaussianReal 0 1) 0 =
        (1 / 5) * gaussianPDFReal 0 1 ξ₂ := by
      rw [eq_div_iff (by norm_num)] at hξ₂_eq
      linarith
    have h1 : (49 / 250 : ℝ) * (√(2 * π))⁻¹ ≤ (1 / 5) * gaussianPDFReal 0 1 ξ₂ := by
      nlinarith
    linarith
  have hexp_gt : (51 / 50 : ℝ) < Real.exp (1 / 50) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 50 : ℝ) ≠ 0)]
  have hbs_eq : callPrice 100 0 (1 / 5) 100 1 =
      200 * (cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) 0) := by
    rw [callPrice_def, dMinus_def, dPlus_def]
    have hd1 : (Real.log (100 / 100) + (0 + (1 / 5 : ℝ) ^ 2 / 2) * 1) / ((1 / 5 : ℝ) * √1) =
        1 / 10 := by
      norm_num
    rw [hd1]
    have hd2 : (1 / 10 : ℝ) - (1 / 5 : ℝ) * √1 = -1 / 10 := by
      norm_num
    rw [hd2, show (-1 / 10 : ℝ) = -(1 / 10) from by ring,
      cdf_gaussianReal_zero_one_neg (1 / 10), hcdf0]
    norm_num
    ring
  have hlin_eq : paperLinearCallLimit 100 100 0 1 (1 / 5) =
      100 * Real.exp (1 / 50) * cdf (gaussianReal 0 1) (1 / 5) - 50 := by
    rw [paperLinearCallLimit_apply]
    have ha1 : (Real.log (100 / 100) + (0 + (1 / 5 : ℝ) ^ 2) * 1) / ((1 / 5 : ℝ) * √1) =
        1 / 5 := by
      norm_num
    have ha2 : (Real.log (100 / 100) + 0 * 1) / ((1 / 5 : ℝ) * √1) = 0 := by
      norm_num
    rw [ha1, ha2, hcdf0]
    norm_num
  rw [hbs_eq, hlin_eq]
  have hprod_gt : (51 / 50 : ℝ) * (1 / 2 + (49 / 250 : ℝ) * (√(2 * π))⁻¹) <
      Real.exp (1 / 50) * cdf (gaussianReal 0 1) (1 / 5) :=
    calc (51 / 50 : ℝ) * (1 / 2 + (49 / 250 : ℝ) * (√(2 * π))⁻¹)
        < Real.exp (1 / 50) * (1 / 2 + (49 / 250 : ℝ) * (√(2 * π))⁻¹) :=
            mul_lt_mul_of_pos_right hexp_gt (by positivity)
      _ ≤ Real.exp (1 / 50) * cdf (gaussianReal 0 1) (1 / 5) :=
            mul_le_mul_of_nonneg_left hcdf_lo (Real.exp_pos _).le
  linarith

/-- Non-degenerate intended-domain witness for binomial option price convergence to Black--Scholes
and the zero-rate asymptotic drift bias of the linearized binomial model. -/
theorem exists_nontrivial_binomial_convergence_witness :
    Tendsto (fun N : ℕ ↦ crrBinomCallPrice N 100 100 (1 / 20) 1 (1 / 5))
        atTop (𝓝 (callPrice 100 (1 / 20) (1 / 5) 100 1)) ∧
      Tendsto (fun N : ℕ ↦ paperBinomCallPrice N 100 100 (1 / 20) 1 (1 / 5))
        atTop (𝓝 (paperLinearCallLimit 100 100 (1 / 20) 1 (1 / 5))) ∧
      Tendsto (fun N : ℕ ↦ crrBinomCallPrice N 100 100 0 1 (1 / 5))
        atTop (𝓝 (callPrice 100 0 (1 / 5) 100 1)) ∧
      Tendsto (fun N : ℕ ↦ paperBinomCallPrice N 100 100 0 1 (1 / 5))
        atTop (𝓝 (paperLinearCallLimit 100 100 0 1 (1 / 5))) ∧
      callPrice 100 0 (1 / 5) 100 1 < paperLinearCallLimit 100 100 0 1 (1 / 5) :=
  ⟨tendsto_crrBinomCallPrice (1 / 20) (by norm_num) (by norm_num) zero_lt_one (by norm_num),
    tendsto_paperBinomCallPrice (1 / 20) (by norm_num) (by norm_num) zero_lt_one (by norm_num),
    tendsto_crrBinomCallPrice 0 (by norm_num) (by norm_num) zero_lt_one (by norm_num),
    tendsto_paperBinomCallPrice 0 (by norm_num) (by norm_num) zero_lt_one (by norm_num),
    blackScholesCall_lt_paperLinearCallLimit_zero_rate⟩

end LinearizedLimitAndBias

end Papers.arxiv_2207_09033
