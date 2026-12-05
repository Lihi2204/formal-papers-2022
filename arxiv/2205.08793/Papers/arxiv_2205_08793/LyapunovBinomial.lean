module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "No Feedback? No Worries! The art of guessing the right card",
   arXiv:2205.08793, https://arxiv.org/abs/2205.08793. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- Title: "No Feedback? No Worries! The art of guessing the right card"
- Source: arXiv:2205.08793 (arXiv:2205.08793v1), https://arxiv.org/abs/2205.08793
- Copyright: Copyright (c) 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.
-/

public import PaperLib.Probability.GeneratingFunction.HarperDarroch
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

/-!
# Lyapunov Central Limit Theorem for Bernoulli and Binomial Sums, and Shifted Modes

This module formalizes the probabilistic central limit theorems and discrete binomial mode
infrastructure from Section 3 ("Lyapunov Central Limit Theorem" and "The trivial cases of
$p_{[1,1,\dots,1]}$ and $p_{[2,2,\dots,2]}$") of Krityakierne and Thanatipanonda
(arXiv:2205.08793v1):

1. **Lyapunov central limit theorem (statement discrepancy witness and repaired theorem)**:
   a concrete counterexample on an infinite product of fair Bernoulli laws demonstrating that the
   literal display $\frac{1}{s_n}\sum_{i=1}^n E(X_i - \mu_i) \xrightarrow{d} N(0,1)$ collapses to
   a Dirac mass at $0$, paired with the repaired standardized Lyapunov central limit theorem for
   mutually independent sequences with positive cumulative variance.
2. **Bernoulli third central moments and Poisson–binomial triangular-array CLT**:
   exact identity $E(|X - p|^3) = p(1-p)(1 - 2p(1-p)) \le p(1-p)$ for $X \sim \mathrm{Ber}(p)$,
   Lyapunov's condition at $\delta = 1$ under $\sum_{i=1}^n p_i(1-p_i) \to \infty$, and Gaussian
   weak convergence for both sequential Bernoulli partial sums and row-wise Poisson–binomial
   triangular arrays.
3. **Independent two-binomial sum CLT**:
   distributional identification of $T_1 + T_2$ ($T_1 \sim \mathrm{Bin}(m, p)$,
   $T_2 \sim \mathrm{Bin}(n, q)$ independent) with a Poisson–binomial law on
   $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n$, and asymptotic normality whenever $m + n \to \infty$
   (in particular whenever $m \to \infty$ or $n \to \infty$).
4. **Binomial unimodality, exact mode, trial-monotonicity, and shifted boundary modes**:
   adjacent-mass comparisons, exact mode $\lfloor (m + 1)q \rfloor$, trial-monotonicity of the
   binomial maximum mass, shift equivariance of discrete modes, and exact mode formulas for the
   shifted boundary binomial laws.

## Main declarations

- `Papers.arxiv_2205_08793.exists_lyapunov_bernoulli_not_tendstoInDistribution_sum_expectation`:
  counterexample on `Measure.infinitePi` of fair Bernoulli laws refuting the literal expectation-sum
  display in the source statement of the Lyapunov CLT while satisfying all of its hypotheses.
- `Papers.arxiv_2205_08793.tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov`:
  repaired sequential Lyapunov central limit theorem for mutually independent real random variables.
- `Papers.arxiv_2205_08793.integral_abs_sub_cube_of_hasLaw_bernoulli`,
  `Papers.arxiv_2205_08793.integral_abs_sub_cube_le_of_hasLaw_bernoulli`:
  exact third absolute central moment $p(1-p)(1 - 2p(1-p))$ and upper bound $p(1-p)$ for a
  Bernoulli random variable.
- `Papers.arxiv_2205_08793.tendsto_lyapunov_bernoulli_of_tendsto_sum_var_atTop`,
  `Papers.arxiv_2205_08793.tendstoInDistribution_bernoulli_of_tendsto_sum_var_atTop`,
  `Papers.arxiv_2205_08793.tendstoInDistribution_poissonBinomial_of_tendsto_var_atTop`:
  Lyapunov's condition at $\delta = 1$ and Gaussian weak convergence for independent Bernoulli
  sequences and row-dependent Poisson–binomial triangular arrays with diverging variance.
- `Papers.arxiv_2205_08793.hasLaw_add_poissonBinomialMeasure_of_hasLaw_binomial`,
  `Papers.arxiv_2205_08793.tendstoInDistribution_add_binomial_of_tendsto_add_atTop`,
  `Papers.arxiv_2205_08793.tendstoInDistribution_add_binomial_of_tendsto_or`:
  Poisson–binomial law of an independent sum $\mathrm{Bin}(m, p) + \mathrm{Bin}(n, q)$ and its
  standardized Gaussian limit as $m + n \to \infty$ or as $m \to \infty \lor n \to \infty$.
- `Papers.arxiv_2205_08793.binomial_real_singleton_lt_succ_of_lt`,
  `Papers.arxiv_2205_08793.binomial_real_singleton_eq_succ_of_eq`,
  `Papers.arxiv_2205_08793.binomial_real_singleton_gt_succ_of_gt`,
  `Papers.arxiv_2205_08793.isDiscreteMode_binomial_floor_add_one`,
  `Papers.arxiv_2205_08793.binomial_max_le_of_le`,
  `Papers.arxiv_2205_08793.isDiscreteMode_map_add_const`,
  `Papers.arxiv_2205_08793.isDiscreteMode_map_add_one_binomial_inv_two_pow`,
  `Papers.arxiv_2205_08793.isDiscreteMode_map_add_binomial_one_sub_inv_two_pow`:
  adjacent-mass comparisons, exact mode $\lfloor (m + 1)q \rfloor$, trial-monotonicity of the
  binomial maximum mass, shift equivariance of discrete modes, and shifted boundary binomial modes.

## Source correspondence

- `card2.tex` (arXiv:2205.08793v1), Section 3, lines 708–805:
  - Unnumbered Lyapunov CLT (`\begin{thm}[Lyapunov CLT]`, lines 717–734):
    `exists_lyapunov_bernoulli_not_tendstoInDistribution_sum_expectation`,
    `tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov`.
  - Unnumbered Bernoulli Lyapunov example (`\begin{ex}[Lyapunov's condition for Bernoulli random
    variables]`, lines 738–756):
    `integral_abs_sub_cube_of_hasLaw_bernoulli`, `integral_abs_sub_cube_le_of_hasLaw_bernoulli`,
    `tendsto_lyapunov_bernoulli_of_tendsto_sum_var_atTop`,
    `tendstoInDistribution_bernoulli_of_tendsto_sum_var_atTop`,
    `tendstoInDistribution_poissonBinomial_of_tendsto_var_atTop`.
  - `\label{cor:LyapunovCLTforBinomials}` (lines 759–781):
    `hasLaw_add_poissonBinomialMeasure_of_hasLaw_binomial`,
    `tendstoInDistribution_add_binomial_of_tendsto_add_atTop`,
    `tendstoInDistribution_add_binomial_of_tendsto_or`.
  - `\label{eq:mode1}` and `\label{eq:mode2}` (lines 794–805):
    `isDiscreteMode_binomial_floor_add_one`, `isDiscreteMode_map_add_const`,
    `isDiscreteMode_map_add_one_binomial_inv_two_pow`,
    `isDiscreteMode_map_add_binomial_one_sub_inv_two_pow`.

## Formalization Notes

- **Typographical expectation inside the sum in the Lyapunov CLT conclusion (`card2.tex`,
  line 732)**: the source display writes
  $\frac{1}{s_n}\sum_{i=1}^n E(X_i - \mu_i) \xrightarrow{d} N(0, 1)$ instead of
  $\frac{1}{s_n}\sum_{i=1}^n (X_i - \mu_i) \xrightarrow{d} N(0, 1)$. Because $E(X_i - \mu_i) = 0$
  for every $i$, the literal left-hand side is identically $0$ even when $s_n > 0$ for all
  $n \ge 1$; this statement discrepancy is witnessed on fair Bernoulli trials by
  `exists_lyapunov_bernoulli_not_tendstoInDistribution_sum_expectation` and
  repaired in `tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2205_08793

/-! ### Section 1: Lyapunov Central Limit Theorem — Discrepancy Witness and Repaired Theorem -/

section LyapunovSequence

private lemma memLp_two_sub_of_integrable_rpow_two_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hZ : AEStronglyMeasurable Z P) (hint : Integrable (fun ω ↦ |Z ω| ^ (2 + δ)) P) :
    MemLp Z 2 P := by
  refine (memLp_two_iff_integrable_sq hZ).mpr <|
    ((integrable_const (1 : ℝ)).add hint).mono' (hZ.pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg (Z ω))]
  have hnn : 0 ≤ |Z ω| ^ (2 + δ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt |Z ω| 1 with hle | hgt
  · have hsq : Z ω ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Z ω)]
    linarith
  · have hsq : Z ω ^ 2 ≤ |Z ω| ^ (2 + δ) := by
      rw [← sq_abs, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    linarith

/-- Concrete statement-discrepancy witness for the literal expectation-sum display in the source
statement of the Lyapunov central limit theorem (`card2.tex`, lines 717–734): on the infinite
product space `Ω = ℕ → ℕ` equipped with the i.i.d. fair Bernoulli product measure
`P = Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, 1 / 2)`, the coordinate random variables
`X i ω = (ω i : ℝ)` are mutually independent, belong to `L²(P)` with mean `μ n = 1 / 2`, variance
`σSq n = 1 / 4`, positive cumulative standard deviation `s n = √(∑ i ∈ range n, σSq i)` for
`1 ≤ n`, and satisfy Lyapunov's condition at `δ = 1`, yet the literal display
`ω ↦ (1 / s n) * ∑ i ∈ range n, ∫ ω', (X i ω' - μ i) ∂P` fails to converge in distribution to any
standard normal random variable `Z`. -/
theorem exists_lyapunov_bernoulli_not_tendstoInDistribution_sum_expectation
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, pHalf)
    ∃ (X : ℕ → (ℕ → ℕ) → ℝ) (μ σSq s : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ n, HasLaw (X n) Ber((1 : ℝ), 0, pHalf) P) ∧
      (∀ n, MemLp (X n) 2 P) ∧
      (∀ n, ∫ ω, X n ω ∂P = μ n ∧ μ n = 1 / 2) ∧
      (∀ n, Var[X n; P] = σSq n ∧ σSq n = 1 / 4) ∧
      (∀ n, s n = Real.sqrt (∑ i ∈ Finset.range n, σSq i)) ∧
      (∀ n, 1 ≤ n → 0 < s n) ∧
      (∀ n, Integrable (fun ω ↦ |X n ω - μ n| ^ (2 + (1 : ℝ))) P) ∧
      Tendsto (fun n ↦ (1 / s n ^ (2 + (1 : ℝ))) *
          ∑ i ∈ Finset.range n, ∫ ω, |X i ω - μ i| ^ (2 + (1 : ℝ)) ∂P)
        atTop (𝓝 0) ∧
      ¬ TendstoInDistribution
        (fun n (_ : ℕ → ℕ) ↦ (1 / s n) * ∑ i ∈ Finset.range n, ∫ ω', (X i ω' - μ i) ∂P)
        atTop Z (fun _ ↦ P) P' := by
  dsimp only
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, pHalf)
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  let μ : ℕ → ℝ := fun _ ↦ 1 / 2
  let σSq : ℕ → ℝ := fun _ ↦ 1 / 4
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (∑ i ∈ Finset.range n, σSq i)
  have hpHalf_coe : (pHalf : ℝ) = 1 / 2 := rfl
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Ber((1 : ℕ), 0, pHalf))
      (X := fun _ (k : ℕ) ↦ (k : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw : ∀ n, HasLaw (X n) Ber((1 : ℝ), 0, pHalf) P := fun n ↦ by
    have heval : HasLaw (fun ω : ℕ → ℕ ↦ ω n) Ber((1 : ℕ), 0, pHalf) P :=
      ⟨(measurable_pi_apply n).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ Ber((1 : ℕ), 0, pHalf)) n⟩
    simpa [X, Function.comp_def] using
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure pHalf).comp heval
  have hmemLp : ∀ n, MemLp (X n) 2 P := fun n ↦
    (hlaw n).memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_bernoulliMeasure (1 : ℝ) 0 pHalf fun x ↦ x ^ 2))
  have hmean : ∀ n, ∫ ω, X n ω ∂P = μ n ∧ μ n = 1 / 2 := fun n ↦
    ⟨by rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw n), hpHalf_coe], rfl⟩
  have hvar : ∀ n, Var[X n; P] = σSq n ∧ σSq n = 1 / 4 := fun n ↦ by
    refine ⟨?_, rfl⟩
    rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw n), hpHalf_coe]
    norm_num
  have hs_eq : ∀ n, s n = Real.sqrt ((n : ℝ) / 4) := fun n ↦ by
    dsimp only [s, σSq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf
  have hs_pos : ∀ n, 1 ≤ n → 0 < s n := fun n hn ↦ by
    rw [hs_eq n]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hint3 : ∀ n, Integrable (fun ω ↦ |X n ω - μ n| ^ (2 + (1 : ℝ))) P := fun n ↦
    (hlaw n).integrable_fun_comp
      (integrable_bernoulliMeasure (1 : ℝ) 0 pHalf fun x ↦ |x - μ n| ^ (2 + (1 : ℝ)))
  have hm3_eq : ∀ n, ∫ ω, |X n ω - μ n| ^ (2 + (1 : ℝ)) ∂P = 1 / 8 := fun n ↦ by
    have hcomp := (hlaw n).integral_comp (f := fun x : ℝ ↦ |x - μ n| ^ (2 + (1 : ℝ)))
      (((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable)
    rw [show (fun ω ↦ |X n ω - μ n| ^ (2 + (1 : ℝ))) =
        (fun x : ℝ ↦ |x - μ n| ^ (2 + (1 : ℝ))) ∘ X n from rfl,
      hcomp, integral_bernoulliMeasure]
    dsimp only [μ]
    rw [hpHalf_coe, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hlyap : Tendsto (fun n ↦ (1 / s n ^ (2 + (1 : ℝ))) *
      ∑ i ∈ Finset.range n, ∫ ω, |X i ω - μ i| ^ (2 + (1 : ℝ)) ∂P) atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine hinv_sqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum3 : ∑ i ∈ Finset.range n, ∫ ω, |X i ω - μ i| ^ (2 + (1 : ℝ)) ∂P = (n : ℝ) / 8 := by
      simp_rw [hm3_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsum3, hs_eq n, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
      Real.sqrt_div hn_pos.le, hsqrt4]
    have hsq : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
        _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    have hpow : (Real.sqrt (n : ℝ) / 2) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) / 8 := by
      rw [div_pow, hsq]; norm_num
    rw [hpow]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hnot : ¬ TendstoInDistribution
      (fun n (_ : ℕ → ℕ) ↦ (1 / s n) * ∑ i ∈ Finset.range n, ∫ ω', (X i ω' - μ i) ∂P)
      atTop Z (fun _ ↦ P) P' := by
    intro htend
    have hzero_term : ∀ i, ∫ ω', (X i ω' - μ i) ∂P = 0 := fun i ↦ by
      rw [integral_sub ((hmemLp i).integrable one_le_two) (integrable_const _),
        (hmean i).1, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htend.tendsto) 1
    have hmap_zero : ∀ n,
        charFun (P.map (fun _ : ℕ → ℕ ↦
          (1 / s n) * ∑ i ∈ Finset.range n, ∫ ω', (X i ω' - μ i) ∂P)) 1 = 1 := fun n ↦ by
      simp_rw [hzero_term, Finset.sum_const_zero, mul_zero]
      rw [Measure.map_const, measure_univ, one_smul, charFun_dirac]
      simp
    have hchar' : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 (charFun (gaussianReal 0 1) 1)) := by
      have hsub : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨gaussianReal 0 1, inferInstance⟩ := Subtype.ext hZ.map_eq
      have hchar0 : Tendsto (fun n ↦ charFun (P.map (fun _ : ℕ → ℕ ↦
          (1 / s n) * ∑ i ∈ Finset.range n, ∫ ω', (X i ω' - μ i) ∂P)) 1)
          atTop (𝓝 (charFun (gaussianReal 0 1) 1)) := by
        simpa only [ProbabilityMeasure.coe_mk, hsub] using hchar
      exact hchar0.congr (fun n ↦ hmap_zero n)
    rw [charFun_gaussianReal] at hchar'
    have heq : (1 : ℂ) = Complex.exp (-1 / 2 : ℂ) := by
      have ht := tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℂ)) (l := atTop)
        tendsto_const_nhds hchar'
      convert ht using 2
      push_cast; ring
    have hre := congrArg Complex.re heq
    rw [Complex.one_re, show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_ofReal_re] at hre
    have hlt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨X, μ, σSq, s, inferInstance, hindep, hlaw, hmemLp, hmean, hvar, fun _ ↦ rfl,
    hs_pos, hint3, hlyap, hnot⟩

/-- **Repaired Lyapunov central limit theorem** (`card2.tex`, lines 717–734): let `X : ℕ → Ω → ℝ`
be a mutually independent sequence of random variables on a probability space `(Ω, P)` with means
`μ i = ∫ ω, X i ω ∂P` and variances `σSq i = Var[X i; P]`. If `δ > 0`, every `|X i - μ i| ^ (2 + δ)`
is integrable, at least one summand has strictly positive variance `0 < σSq i₀`, and Lyapunov's
condition `(1 / (√(∑ i ∈ range n, σSq i)) ^ (2 + δ)) * ∑ i ∈ range n, ∫ |X i - μ i| ^ (2 + δ) → 0`
holds, then `(1 / √(∑ i ∈ range n, σSq i)) * ∑ i ∈ range n, (X i ω - μ i)` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {μ σSq : ℕ → ℝ} {δ : ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hμ : ∀ i, ∫ ω, X i ω ∂P = μ i)
    (hσSq : ∀ i, Var[X i; P] = σSq i)
    (hδ : 0 < δ)
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω - μ i| ^ (2 + δ)) P)
    (hpos : ∃ i₀, 0 < σSq i₀)
    (hlyap : Tendsto (fun n ↦
        (1 / (Real.sqrt (∑ i ∈ Finset.range n, σSq i)) ^ (2 + δ)) *
          ∑ i ∈ Finset.range n, ∫ ω, |X i ω - μ i| ^ (2 + δ) ∂P)
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (1 / Real.sqrt (∑ i ∈ Finset.range n, σSq i)) *
        ∑ i ∈ Finset.range n, (X i ω - μ i))
      atTop Z (fun _ ↦ P) P' := by
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (∑ i ∈ Finset.range n, σSq i)
  let Y : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ (1 / s n) * (X j ω - μ j)
  have hmem2_sub : ∀ j, MemLp (fun ω ↦ X j ω - μ j) 2 P := fun j ↦
    memLp_two_sub_of_integrable_rpow_two_add hδ
      ((hX j).aestronglyMeasurable.sub aestronglyMeasurable_const) (hint j)
  have hmem2 : ∀ j, MemLp (X j) 2 P := fun j ↦
    ((hmem2_sub j).add (memLp_const (μ j))).ae_eq (.of_forall fun _ ↦ sub_add_cancel _ _)
  have hσSq_eq : ∀ j, ∫ ω, (X j ω - μ j) ^ 2 ∂P = σSq j := fun j ↦ by
    rw [← hσSq j, variance_eq_integral (hX j), hμ j]
  have hσSq_nn : ∀ j, 0 ≤ σSq j := fun j ↦ by
    rw [← hσSq_eq j]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hs_nn : ∀ n, 0 ≤ 1 / s n := fun n ↦ one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hY_pow : ∀ n j, (fun ω ↦ |Y n j ω| ^ (2 + δ)) =
      fun ω ↦ (1 / s n ^ (2 + δ)) * |X j ω - μ j| ^ (2 + δ) := fun n j ↦ by
    ext ω
    dsimp only [Y]
    rw [abs_mul, abs_of_nonneg (hs_nn n), Real.mul_rpow (hs_nn n) (abs_nonneg _),
      Real.div_rpow zero_le_one (Real.sqrt_nonneg _), Real.one_rpow]
  have hY_meas : ∀ n, ∀ j < n, AEStronglyMeasurable (Y n j) P := fun n j _ ↦
    ((hX j).aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul (1 / s n)
  have hY_int : ∀ n, ∀ j < n, Integrable (fun ω ↦ |Y n j ω| ^ (2 + δ)) P := fun n j _ ↦ by
    rw [hY_pow n j]
    exact (hint j).const_mul _
  have hY_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, |Y n j ω| ^ (2 + δ) ∂P)
      atTop (𝓝 0) := by
    refine hlyap.congr fun n ↦ ?_
    symm
    simp_rw [hY_pow n, integral_const_mul, ← Finset.mul_sum]
    rfl
  have hY_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P := fun n ↦
    (hindep.restrict (Finset.range n)).comp
      (fun j x ↦ (1 / s n) * (x - μ j.1)) (fun _ ↦ by fun_prop)
  have hY_mean : ∀ n, ∀ j < n, ∫ ω, Y n j ω ∂P = 0 := fun n j _ ↦ by
    dsimp only [Y]
    rw [integral_const_mul, integral_sub ((hmem2 j).integrable one_le_two) (integrable_const _),
      hμ j, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  obtain ⟨i₀, hi₀⟩ := hpos
  have hY_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, Y n j ω ^ 2 ∂P)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (i₀ + 1)] with n hn
    have hsum_pos : 0 < ∑ j ∈ Finset.range n, σSq j :=
      lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun j _ ↦ hσSq_nn j)
        (Finset.mem_range.mpr (by omega)))
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, Y n j ω ^ 2 ∂P = (1 / s n) ^ 2 * σSq j :=
      fun j _ ↦ by
        have hrew : (fun ω ↦ Y n j ω ^ 2) = fun ω ↦ (1 / s n) ^ 2 * (X j ω - μ j) ^ 2 := by
          ext ω; dsimp only [Y]; ring
        rw [hrew, integral_const_mul, hσSq_eq j]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    dsimp only [s]
    rw [one_div, inv_pow, Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne', NNReal.coe_one]
  have hsum_eq : (fun n ω ↦ (1 / s n) * ∑ j ∈ Finset.range n, (X j ω - μ j)) =
      fun n ω ↦ ∑ j ∈ Finset.range n, Y n j ω :=
    funext₂ fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hsum_eq]
  exact tendstoInDistribution_sum_of_lyapunov hδ hY_meas hY_int hY_lyap hY_indep hY_mean hY_var hZ

end LyapunovSequence

/-! ### Section 2: Bernoulli Lyapunov Condition and Poisson–Binomial Triangular-Array CLT -/

section BernoulliAndPoissonBinomialCLT

/-- Exact third central absolute moment of a Bernoulli random variable (`card2.tex`, line 743):
if `X` has law `Ber((1 : ℝ), 0, p)` under `P`, then
`∫ ω, |X ω - p| ^ 3 ∂P = p * (1 - p) * (1 - 2 * p * (1 - p))`. -/
theorem integral_abs_sub_cube_of_hasLaw_bernoulli
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∫ ω, |X ω - (p : ℝ)| ^ 3 ∂P =
      (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ) * (1 - (p : ℝ))) := by
  have hcomp := hX.integral_comp (f := fun x : ℝ ↦ |x - (p : ℝ)| ^ 3) (by fun_prop)
  rw [show (fun ω ↦ |X ω - (p : ℝ)| ^ 3) = (fun x : ℝ ↦ |x - (p : ℝ)| ^ 3) ∘ X from rfl,
    hcomp, integral_bernoulliMeasure]
  simp only [smul_eq_mul, zero_sub, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (unitInterval.le_one p)),
    abs_of_nonneg (unitInterval.nonneg p)]
  ring

/-- Upper bound on the third central absolute moment of a Bernoulli random variable (`card2.tex`,
line 743): if `X` has law `Ber((1 : ℝ), 0, p)` under `P`, then
`∫ ω, |X ω - p| ^ 3 ∂P ≤ p * (1 - p)`. -/
theorem integral_abs_sub_cube_le_of_hasLaw_bernoulli
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∫ ω, |X ω - (p : ℝ)| ^ 3 ∂P ≤ (p : ℝ) * (1 - (p : ℝ)) := by
  rw [integral_abs_sub_cube_of_hasLaw_bernoulli hX]
  have hp_nn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) :=
    mul_nonneg (unitInterval.nonneg p) (sub_nonneg.mpr (unitInterval.le_one p))
  nlinarith

/-- Lyapunov's condition at `δ = 1` for Bernoulli random variables (`card2.tex`, lines 738–756):
if `X i` has law `Ber((1 : ℝ), 0, p i)` under `P` and
`∑ i ∈ Finset.range n, p i * (1 - p i) → +∞`, then the `δ = 1` Lyapunov ratio tends to `0`. -/
theorem tendsto_lyapunov_bernoulli_of_tendsto_sum_var_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {p : ℕ → unitInterval}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hvar : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (p i : ℝ) * (1 - (p i : ℝ))) atTop atTop) :
    Tendsto (fun n ↦
        (1 / (Real.sqrt (∑ i ∈ Finset.range n, (p i : ℝ) * (1 - (p i : ℝ)))) ^ (2 + (1 : ℝ))) *
          ∑ i ∈ Finset.range n, ∫ ω, |X i ω - (p i : ℝ)| ^ (2 + (1 : ℝ)) ∂P)
      atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, (p i : ℝ) * (1 - (p i : ℝ))
  have hinv_sqrt : Tendsto (fun n ↦ 1 / Real.sqrt (v n)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hvar)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt
    (Eventually.of_forall fun n ↦ mul_nonneg
      (one_div_nonneg.mpr (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [hvar.eventually_gt_atTop 0] with n hvn
  have hpow3 : ∀ i, (fun ω ↦ |X i ω - (p i : ℝ)| ^ (2 + (1 : ℝ))) =
      fun ω ↦ |X i ω - (p i : ℝ)| ^ 3 := fun i ↦ by
    ext ω
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hsum_le : ∑ i ∈ Finset.range n, ∫ ω, |X i ω - (p i : ℝ)| ^ (2 + (1 : ℝ)) ∂P ≤ v n := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hpow3 i]
    exact integral_abs_sub_cube_le_of_hasLaw_bernoulli (hX i)
  have hs_pos : 0 < Real.sqrt (v n) := Real.sqrt_pos.mpr hvn
  have hs3 : (Real.sqrt (v n)) ^ (2 + (1 : ℝ)) = v n * Real.sqrt (v n) := by
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc Real.sqrt (v n) ^ 3 = Real.sqrt (v n) ^ 2 * Real.sqrt (v n) := by ring
      _ = v n * Real.sqrt (v n) := by rw [Real.sq_sqrt hvn.le]
  calc (1 / (Real.sqrt (v n)) ^ (2 + (1 : ℝ))) *
          ∑ i ∈ Finset.range n, ∫ ω, |X i ω - (p i : ℝ)| ^ (2 + (1 : ℝ)) ∂P
      ≤ (1 / (v n * Real.sqrt (v n))) * v n := by
        rw [hs3]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / Real.sqrt (v n) := by
        rw [one_div, mul_inv, mul_comm (v n)⁻¹, mul_assoc,
          inv_mul_cancel₀ hvn.ne', mul_one, one_div]

/-- **Bernoulli central limit theorem under diverging variance sum** (`card2.tex`, lines 738–756):
for a mutually independent sequence `X : ℕ → Ω → ℝ` with `HasLaw (X i) Ber((1 : ℝ), 0, p i) P`
and `∑ i ∈ Finset.range n, p i * (1 - p i) → +∞`, the standardized partial sums converge in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_bernoulli_of_tendsto_sum_var_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {p : ℕ → unitInterval}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hvar : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (p i : ℝ) * (1 - (p i : ℝ))) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (1 / Real.sqrt (∑ i ∈ Finset.range n, (p i : ℝ) * (1 - (p i : ℝ)))) *
        ∑ i ∈ Finset.range n, (X i ω - (p i : ℝ)))
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨N, hN⟩ := (hvar.eventually_gt_atTop 0).exists
  have hex_pos : ∃ i₀, 0 < (p i₀ : ℝ) * (1 - (p i₀ : ℝ)) := by
    by_contra! hall
    have hle : ∑ i ∈ Finset.range N, (p i : ℝ) * (1 - (p i : ℝ)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  exact tendstoInDistribution_inv_sqrt_sum_sub_of_lyapunov
    (fun i ↦ (hX i).aemeasurable)
    hindep
    (fun i ↦ TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX i))
    (fun i ↦ TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hX i))
    zero_lt_one
    (fun i ↦ (hX i).integrable_fun_comp
      (integrable_bernoulliMeasure (1 : ℝ) 0 (p i) fun x ↦ |x - (p i : ℝ)| ^ (2 + (1 : ℝ))))
    hex_pos
    (tendsto_lyapunov_bernoulli_of_tendsto_sum_var_atTop hX hvar)
    hZ

/-- **Poisson–binomial triangular-array central limit theorem**: if for each row `r : ℕ`, `S r`
has law `TauCeti.Probability.poissonBinomialMeasure (p r)` on `(Ω r, P r)` for a finite family
`p r : ι r → unitInterval` whose row variances `∑ i : ι r, p r i * (1 - p r i)` diverge to `+∞`,
then `((S r ω : ℝ) - ∑ i, p r i) / √(∑ i, p r i * (1 - p r i))` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_poissonBinomial_of_tendsto_var_atTop
    {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : (r : ℕ) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : (r : ℕ) → Ω r → ℕ} {Z : Ω' → ℝ} {p : (r : ℕ) → ι r → unitInterval}
    (hS : ∀ r, HasLaw (S r) (TauCeti.Probability.poissonBinomialMeasure (p r)) (P r))
    (hvar : Tendsto (fun r ↦ ∑ i : ι r, (p r i : ℝ) * (1 - (p r i : ℝ))) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun r ω ↦ ((S r ω : ℝ) - ∑ i : ι r, (p r i : ℝ)) /
        Real.sqrt (∑ i : ι r, (p r i : ℝ) * (1 - (p r i : ℝ))))
      atTop Z P P' := by
  classical
  let k : ℕ → ℕ := fun r ↦ Fintype.card (ι r)
  let e : ∀ r, Fin (k r) ≃ ι r := fun r ↦ (Fintype.equivFin (ι r)).symm
  let q : ℕ → ℕ → unitInterval := fun r j ↦
    if hj : j < k r then p r (e r ⟨j, hj⟩) else 0
  let μ_mean : ℕ → ℝ := fun r ↦ ∑ i : ι r, (p r i : ℝ)
  let v : ℕ → ℝ := fun r ↦ ∑ i : ι r, (p r i : ℝ) * (1 - (p r i : ℝ))
  let s : ℕ → ℝ := fun r ↦ Real.sqrt (v r)
  have hq_mean : ∀ r, ∑ j ∈ Finset.range (k r), (q r j : ℝ) = μ_mean r := fun r ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [q, Fin.is_lt, ↓reduceDIte, Fin.eta]
    exact Equiv.sum_comp (e r) (fun i ↦ (p r i : ℝ))
  have hq_var : ∀ r, ∑ j ∈ Finset.range (k r), (q r j : ℝ) * (1 - (q r j : ℝ)) = v r := fun r ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [q, Fin.is_lt, ↓reduceDIte, Fin.eta]
    exact Equiv.sum_comp (e r) (fun i ↦ (p r i : ℝ) * (1 - (p r i : ℝ)))
  let P₀ : ℕ → Measure (ℕ → ℕ) :=
    fun r ↦ Measure.infinitePi fun j : ℕ ↦ Ber((1 : ℕ), 0, q r j)
  let Y : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun r j ω ↦ ((ω j : ℝ) - (q r j : ℝ)) / s r
  have hindep_nat : ∀ r, iIndepFun (fun (j : ℕ) (ω : ℕ → ℕ) ↦ ω j) (P₀ r) := fun r ↦
    iIndepFun_infinitePi (P := fun j : ℕ ↦ Ber((1 : ℕ), 0, q r j))
      (X := fun _ (m : ℕ) ↦ m) (fun _ ↦ measurable_id)
  have hlaw_nat : ∀ r j, HasLaw (fun ω : ℕ → ℕ ↦ ω j) Ber((1 : ℕ), 0, q r j) (P₀ r) :=
    fun r j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (fun j : ℕ ↦ Ber((1 : ℕ), 0, q r j)) j⟩
  have hlaw_real : ∀ r j, HasLaw (fun ω : ℕ → ℕ ↦ (ω j : ℝ)) Ber((1 : ℝ), 0, q r j) (P₀ r) :=
    fun r j ↦ by
      simpa [Function.comp_def] using
        (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure (q r j)).comp (hlaw_nat r j)
  have hY_meas : ∀ r, ∀ j < k r, AEStronglyMeasurable (Y r j) (P₀ r) := fun r j _ ↦ by
    simpa [Y, div_eq_mul_inv] using
      ((hlaw_real r j).aemeasurable.aestronglyMeasurable.sub
        aestronglyMeasurable_const).mul_const (s r)⁻¹
  have hY_pow : ∀ r j,
      (fun ω ↦ |Y r j ω| ^ (2 + (1 : ℝ))) =
        fun ω ↦ (1 / s r ^ 3) * |(ω j : ℝ) - (q r j : ℝ)| ^ 3 := fun r j ↦ by
    ext ω
    dsimp only [Y]
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow]
    ring
  have hY_int : ∀ r, ∀ j < k r, Integrable (fun ω ↦ |Y r j ω| ^ (2 + (1 : ℝ))) (P₀ r) :=
    fun r j _ ↦ by
      rw [hY_pow r j]
      exact ((hlaw_real r j).integrable_fun_comp
        (integrable_bernoulliMeasure (1 : ℝ) 0 (q r j)
          fun u ↦ |u - (q r j : ℝ)| ^ 3)).const_mul _
  have hY_lyap :
      Tendsto (fun r ↦ ∑ j ∈ Finset.range (k r), ∫ ω, |Y r j ω| ^ (2 + (1 : ℝ)) ∂P₀ r)
        atTop (𝓝 0) := by
    have hinv_s : Tendsto (fun r ↦ 1 / s r) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hvar)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_s
      (Eventually.of_forall fun r ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [hvar.eventually_gt_atTop 0] with r hvr
    have hsr : 0 < s r := Real.sqrt_pos.mpr hvr
    have hs3 : s r ^ 3 = v r * s r := by
      calc s r ^ 3 = s r ^ 2 * s r := by ring
        _ = v r * s r := by rw [Real.sq_sqrt hvr.le]
    calc ∑ j ∈ Finset.range (k r), ∫ ω, |Y r j ω| ^ (2 + (1 : ℝ)) ∂P₀ r
        = (1 / s r ^ 3) * ∑ j ∈ Finset.range (k r), ∫ ω, |(ω j : ℝ) - (q r j : ℝ)| ^ 3 ∂P₀ r := by
          simp_rw [hY_pow, integral_const_mul, ← Finset.mul_sum]
      _ ≤ (1 / s r ^ 3) * ∑ j ∈ Finset.range (k r), (q r j : ℝ) * (1 - (q r j : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦
              integral_abs_sub_cube_le_of_hasLaw_bernoulli (hlaw_real r j))
            (by positivity)
      _ = 1 / s r := by
          rw [hq_var r, hs3]
          rw [one_div, mul_inv, mul_comm (v r)⁻¹, mul_assoc,
            inv_mul_cancel₀ hvr.ne', mul_one, one_div]
  have hY_indep : ∀ r, iIndepFun ((Finset.range (k r)).restrict (Y r)) (P₀ r) := fun r ↦
    ((hindep_nat r).restrict (Finset.range (k r))).comp
      (fun j (m : ℕ) ↦ ((m : ℝ) - (q r j.1 : ℝ)) / s r) (fun _ ↦ Measurable.of_discrete)
  have hY_mean : ∀ r, ∀ j < k r, ∫ ω, Y r j ω ∂P₀ r = 0 := fun r j _ ↦ by
    have hint1 : Integrable (fun ω : ℕ → ℕ ↦ (ω j : ℝ)) (P₀ r) :=
      (hlaw_real r j).integrable (integrable_bernoulliMeasure (1 : ℝ) 0 (q r j) id)
    dsimp only [Y]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hint1 (integrable_const _),
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_real r j),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul]
  have hY_var : Tendsto (fun r ↦ ∑ j ∈ Finset.range (k r), ∫ ω, Y r j ω ^ 2 ∂P₀ r)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hvar.eventually_gt_atTop 0] with r hvr
    have hterm : ∀ j ∈ Finset.range (k r),
        ∫ ω, Y r j ω ^ 2 ∂P₀ r = (1 / s r ^ 2) * ((q r j : ℝ) * (1 - (q r j : ℝ))) :=
      fun j _ ↦ by
        have hrew : (fun ω : ℕ → ℕ ↦ Y r j ω ^ 2) =
            fun ω ↦ (1 / s r ^ 2) * ((ω j : ℝ) - (q r j : ℝ)) ^ 2 := by
          ext ω; dsimp only [Y]; ring
        have hvar_j := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_real r j)
        have hmean_j := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_real r j)
        rw [variance_eq_integral (hlaw_real r j).aemeasurable, hmean_j] at hvar_j
        rw [hrew, integral_const_mul, hvar_j]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hq_var r]
    dsimp only [s]
    rw [Real.sq_sqrt hvr.le, one_div, inv_mul_cancel₀ hvr.ne', NNReal.coe_one]
  have htend₀ : TendstoInDistribution
      (fun r ω ↦ ∑ j ∈ Finset.range (k r), Y r j ω) atTop Z P₀ P' :=
    tendstoInDistribution_sum_of_lyapunov zero_lt_one hY_meas hY_int hY_lyap hY_indep
      hY_mean hY_var hZ
  have hsum_law₀ : ∀ r, HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (k r), ω j)
      (TauCeti.Probability.poissonBinomialMeasure (p r)) (P₀ r) := fun r ↦ by
    have hmeas₀ : AEMeasurable (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (k r), ω j) (P₀ r) :=
      Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw_nat r j).aemeasurable
    refine ⟨hmeas₀, TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_⟩
    rw [TauCeti.Probability.pgf_map hmeas₀]
    have hfn : (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (k r), ω j) =
        ∑ j ∈ Finset.range (k r), fun ω : ℕ → ℕ ↦ ω j := by
      ext ω; simp
    rw [hfn, TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one (hindep_nat r) (Finset.range (k r))
      (fun j _ ↦ (hlaw_nat r j).aemeasurable) (abs_le.mpr ⟨hz.1.le, hz.2.le⟩),
      TauCeti.Probability.pgf_poissonBinomialMeasure]
    have hprod_term : ∀ j ∈ Finset.range (k r),
        TauCeti.Probability.pgf (fun ω : ℕ → ℕ ↦ ω j) (P₀ r) z =
          1 - (q r j : ℝ) + (q r j : ℝ) * z := fun j _ ↦ by
      rw [TauCeti.Probability.HasLaw.pgf_eq (hlaw_nat r j),
        TauCeti.Probability.pgf_bernoulliMeasure]
    rw [Finset.prod_congr rfl hprod_term, ← Fin.prod_univ_eq_prod_range]
    simp only [q, Fin.is_lt, ↓reduceDIte, Fin.eta]
    exact Equiv.prod_comp (e r) (fun i ↦ 1 - (p r i : ℝ) + (p r i : ℝ) * z)
  let g : ℕ → ℕ → ℝ := fun r m ↦ ((m : ℝ) - μ_mean r) / s r
  have hmap_eq : ∀ r,
      (P r).map (fun ω ↦ g r (S r ω)) =
        (P₀ r).map (fun ω ↦ ∑ j ∈ Finset.range (k r), Y r j ω) := fun r ↦ by
    have hY_sum : (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (k r), Y r j ω) =
        fun ω ↦ g r (∑ j ∈ Finset.range (k r), ω j) := by
      ext ω
      dsimp only [Y, g]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hq_mean r, Nat.cast_sum]
    rw [hY_sum,
      ← Function.comp_def (g r) (S r),
      ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
        (hS r).aemeasurable,
      (hS r).map_eq,
      ← Function.comp_def (g r) (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range (k r), ω j),
      ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
        (hsum_law₀ r).aemeasurable,
      (hsum_law₀ r).map_eq]
  have hmeas_res : ∀ r, AEMeasurable (fun ω ↦ g r (S r ω)) (P r) := fun r ↦
    (Measurable.of_discrete (f := g r)).comp_aemeasurable (hS r).aemeasurable
  refine ⟨hmeas_res, htend₀.aemeasurable_limit, htend₀.tendsto.congr fun r ↦ ?_⟩
  exact Subtype.ext (hmap_eq r).symm

end BernoulliAndPoissonBinomialCLT

/-! ### Section 3: Independent Sum of Two Binomial Random Variables -/

section AddBinomialCLT

/-- Distributional identity (`card2.tex`, line 774): if `T₁` has law `binomial m p`, `T₂` has law
`binomial n q`, and `T₁` and `T₂` are independent under `P`, then `T₁ + T₂` has the
Poisson–binomial law with parameter tuple `Sum.elim (fun _ : Fin m ↦ p) (fun _ : Fin n ↦ q)`. -/
theorem hasLaw_add_poissonBinomialMeasure_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ} {p q : unitInterval}
    {T₁ T₂ : Ω → ℕ}
    (hT₁ : HasLaw T₁ (binomial m p) P)
    (hT₂ : HasLaw T₂ (binomial n q) P)
    (hindep : IndepFun T₁ T₂ P) :
    HasLaw (fun ω ↦ T₁ ω + T₂ ω)
      (TauCeti.Probability.poissonBinomialMeasure
        (Sum.elim (fun _ : Fin m ↦ p) (fun _ : Fin n ↦ q))) P := by
  have : IsProbabilityMeasure P := hT₁.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ T₁ ω + T₂ ω) P := hT₁.aemeasurable.add hT₂.aemeasurable
  refine ⟨hmeas, TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_⟩
  rw [TauCeti.Probability.pgf_map hmeas]
  have hfn : (fun ω ↦ T₁ ω + T₂ ω) = T₁ + T₂ := rfl
  rw [hfn, TauCeti.Probability.IndepFun.pgf_add_of_abs_le_one hindep hT₁.aemeasurable
      hT₂.aemeasurable (abs_le.mpr ⟨hz.1.le, hz.2.le⟩),
    TauCeti.Probability.HasLaw.pgf_eq hT₁, TauCeti.Probability.HasLaw.pgf_eq hT₂,
    TauCeti.Probability.pgf_binomial, TauCeti.Probability.pgf_binomial,
    TauCeti.Probability.pgf_poissonBinomialMeasure,
    Fintype.prod_sum_type]
  simp

/-- **Lyapunov central limit theorem for independent binomial sums**
(`\label{cor:LyapunovCLTforBinomials}`, `card2.tex`, lines 759–768, divergence of total trials
`m r + n r → +∞`): for fixed `p q : unitInterval` with `0 < p < 1` and `0 < q < 1`, if
`T₁ r ~ Binomial(m r, p)` and `T₂ r ~ Binomial(n r, q)` are independent on `(Ω r, P r)` and
`m r + n r → +∞`, then
`((T₁ r + T₂ r) - (m r * p + n r * q)) / √(m r * p * (1 - p) + n r * q * (1 - q))` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_add_binomial_of_tendsto_add_atTop
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : (r : ℕ) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p q : unitInterval} {m n : ℕ → ℕ} {T₁ T₂ : (r : ℕ) → Ω r → ℕ} {Z : Ω' → ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hmn : Tendsto (fun r ↦ m r + n r) atTop atTop)
    (hT₁ : ∀ r, HasLaw (T₁ r) (binomial (m r) p) (P r))
    (hT₂ : ∀ r, HasLaw (T₂ r) (binomial (n r) q) (P r))
    (hindep : ∀ r, IndepFun (T₁ r) (T₂ r) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun r ω ↦ (((T₁ r ω + T₂ r ω : ℕ) : ℝ) - ((m r : ℝ) * (p : ℝ) + (n r : ℝ) * (q : ℝ))) /
        Real.sqrt ((m r : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (n r : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
      atTop Z P P' := by
  let params : ∀ r, Fin (m r) ⊕ Fin (n r) → unitInterval :=
    fun r ↦ Sum.elim (fun _ : Fin (m r) ↦ p) (fun _ : Fin (n r) ↦ q)
  have hlaw : ∀ r, HasLaw (fun ω ↦ T₁ r ω + T₂ r ω)
      (TauCeti.Probability.poissonBinomialMeasure (params r)) (P r) :=
    fun r ↦ hasLaw_add_poissonBinomialMeasure_of_hasLaw_binomial (hT₁ r) (hT₂ r) (hindep r)
  have hmean_eq : ∀ r, ∑ i : Fin (m r) ⊕ Fin (n r), (params r i : ℝ) =
      (m r : ℝ) * (p : ℝ) + (n r : ℝ) * (q : ℝ) := fun r ↦ by
    simp [params, Fintype.sum_sum_type]
  have hvar_eq : ∀ r, ∑ i : Fin (m r) ⊕ Fin (n r), (params r i : ℝ) * (1 - (params r i : ℝ)) =
      (m r : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (n r : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := fun r ↦ by
    simp [params, Fintype.sum_sum_type, mul_assoc]
  have hvar_atTop : Tendsto
      (fun r ↦ ∑ i : Fin (m r) ⊕ Fin (n r), (params r i : ℝ) * (1 - (params r i : ℝ)))
      atTop atTop := by
    let c : ℝ := min ((p : ℝ) * (1 - (p : ℝ))) ((q : ℝ) * (1 - (q : ℝ)))
    have hc_pos : 0 < c := lt_min (mul_pos hp0 (sub_pos.mpr hp1)) (mul_pos hq0 (sub_pos.mpr hq1))
    have hcast_mn : Tendsto (fun r ↦ ((m r + n r : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hmn
    refine tendsto_atTop_mono (fun r ↦ ?_) (Tendsto.const_mul_atTop hc_pos hcast_mn)
    rw [hvar_eq r, Nat.cast_add, mul_add]
    have hcp : c ≤ (p : ℝ) * (1 - (p : ℝ)) := min_le_left _ _
    have hcq : c ≤ (q : ℝ) * (1 - (q : ℝ)) := min_le_right _ _
    nlinarith [(Nat.cast_nonneg (m r) : (0 : ℝ) ≤ m r), (Nat.cast_nonneg (n r) : (0 : ℝ) ≤ n r)]
  simpa only [hmean_eq, hvar_eq] using
    tendstoInDistribution_poissonBinomial_of_tendsto_var_atTop hlaw hvar_atTop hZ

/-- **Lyapunov central limit theorem for independent binomial sums**
(`\label{cor:LyapunovCLTforBinomials}`, `card2.tex`, lines 759–768, disjunctive divergence
`m → ∞ ∨ n → ∞`): under the hypotheses of `tendstoInDistribution_add_binomial_of_tendsto_add_atTop`,
asymptotic normality holds whenever `Tendsto m atTop atTop ∨ Tendsto n atTop atTop`. -/
theorem tendstoInDistribution_add_binomial_of_tendsto_or
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : (r : ℕ) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p q : unitInterval} {m n : ℕ → ℕ} {T₁ T₂ : (r : ℕ) → Ω r → ℕ} {Z : Ω' → ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hmn : Tendsto m atTop atTop ∨ Tendsto n atTop atTop)
    (hT₁ : ∀ r, HasLaw (T₁ r) (binomial (m r) p) (P r))
    (hT₂ : ∀ r, HasLaw (T₂ r) (binomial (n r) q) (P r))
    (hindep : ∀ r, IndepFun (T₁ r) (T₂ r) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun r ω ↦ (((T₁ r ω + T₂ r ω : ℕ) : ℝ) - ((m r : ℝ) * (p : ℝ) + (n r : ℝ) * (q : ℝ))) /
        Real.sqrt ((m r : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (n r : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
      atTop Z P P' := by
  have hadd : Tendsto (fun r ↦ m r + n r) atTop atTop :=
    hmn.elim (tendsto_atTop_mono fun r ↦ Nat.le_add_right (m r) (n r))
      (tendsto_atTop_mono fun r ↦ Nat.le_add_left (n r) (m r))
  exact tendstoInDistribution_add_binomial_of_tendsto_add_atTop hp0 hp1 hq0 hq1 hadd
    hT₁ hT₂ hindep hZ

end AddBinomialCLT



/-! ### Section 4: Binomial Unimodality, Exact Modes, Trial Monotonicity, and Shifted Modes -/

section BinomialModeAndMonotonicity

private lemma binomial_real_singleton_pos {m k : ℕ} (hk : k ≤ m) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    0 < (binomial m q).real {k} := by
  rw [binomial_real_singleton]
  have hchoose : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  positivity

/-- Strict increase of binomial point masses below the mode: if `0 < q < 1`, `r < m`, and
`r + 1 < (m + 1) * q`, then `Bin(m, q).real {r} < Bin(m, q).real {r + 1}`. -/
theorem binomial_real_singleton_lt_succ_of_lt {m r : ℕ} {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hrm : r < m)
    (hlt : (r : ℝ) + 1 < ((m : ℝ) + 1) * (q : ℝ)) :
    (binomial m q).real {r} < (binomial m q).real {r + 1} := by
  have hrec := binomial_real_singleton_succ_mul hrm q
  have hpos : 0 < (binomial m q).real {r} := binomial_real_singleton_pos hrm.le hq0 hq1
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hcoef : ((r : ℝ) + 1) * (1 - (q : ℝ)) < ((m : ℝ) - (r : ℝ)) * (q : ℝ) := by nlinarith
  have hmul :
      ((r : ℝ) + 1) * (1 - (q : ℝ)) * (binomial m q).real {r} <
        ((r : ℝ) + 1) * (1 - (q : ℝ)) * (binomial m q).real {r + 1} := by
    rw [hrec]
    exact mul_lt_mul_of_pos_right hcoef hpos
  exact lt_of_mul_lt_mul_left hmul (by positivity)

/-- Equality of adjacent binomial point masses at an integer mode threshold: if `q < 1`, `r < m`,
and `r + 1 = (m + 1) * q`, then `Bin(m, q).real {r} = Bin(m, q).real {r + 1}`. -/
theorem binomial_real_singleton_eq_succ_of_eq {m r : ℕ} {q : unitInterval}
    (hq1 : (q : ℝ) < 1) (hrm : r < m)
    (heq : (r : ℝ) + 1 = ((m : ℝ) + 1) * (q : ℝ)) :
    (binomial m q).real {r} = (binomial m q).real {r + 1} := by
  have hrec := binomial_real_singleton_succ_mul hrm q
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hcoef : ((r : ℝ) + 1) * (1 - (q : ℝ)) = ((m : ℝ) - (r : ℝ)) * (q : ℝ) := by nlinarith
  have hcoef_pos : 0 < ((r : ℝ) + 1) * (1 - (q : ℝ)) := by positivity
  rw [← hcoef] at hrec
  exact (mul_left_cancel₀ hcoef_pos.ne' hrec).symm

/-- Strict decrease of binomial point masses above the mode: if `0 < q < 1`, `r < m`, and
`(m + 1) * q < r + 1`, then `Bin(m, q).real {r + 1} < Bin(m, q).real {r}`. -/
theorem binomial_real_singleton_gt_succ_of_gt {m r : ℕ} {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hrm : r < m)
    (hgt : ((m : ℝ) + 1) * (q : ℝ) < (r : ℝ) + 1) :
    (binomial m q).real {r + 1} < (binomial m q).real {r} := by
  have hrec := binomial_real_singleton_succ_mul hrm q
  have hpos : 0 < (binomial m q).real {r} := binomial_real_singleton_pos hrm.le hq0 hq1
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hcoef : ((m : ℝ) - (r : ℝ)) * (q : ℝ) < ((r : ℝ) + 1) * (1 - (q : ℝ)) := by nlinarith
  have hmul :
      ((r : ℝ) + 1) * (1 - (q : ℝ)) * (binomial m q).real {r + 1} <
        ((r : ℝ) + 1) * (1 - (q : ℝ)) * (binomial m q).real {r} := by
    rw [hrec]
    exact mul_lt_mul_of_pos_right hcoef hpos
  exact lt_of_mul_lt_mul_left hmul (by positivity)

/-- **Exact mode formula for `ProbabilityTheory.binomial`**: for every `m : ℕ` and
`q : unitInterval` with `q < 1`, `⌊((m : ℝ) + 1) * (q : ℝ)⌋₊` is a discrete mode of
`binomial m q`. -/
theorem isDiscreteMode_binomial_floor_add_one (m : ℕ) {q : unitInterval} (hq1 : (q : ℝ) < 1) :
    IsDiscreteMode (binomial m q) ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊ := by
  set j₀ : ℕ := ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊
  have hprod_nn : 0 ≤ ((m : ℝ) + 1) * (q : ℝ) :=
    mul_nonneg (by positivity) (unitInterval.nonneg q)
  have hj₀_le_m : j₀ ≤ m := by
    have hlt : (j₀ : ℝ) < (m : ℝ) + 1 :=
      (Nat.floor_le hprod_nn).trans_lt
        (mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < (m : ℝ) + 1) hq1)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  rw [isDiscreteMode_binomial_iff]
  refine ⟨hj₀_le_m, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le (unitInterval.nonneg q) with hq0_eq | hq0
  · have hq_zero : q = 0 := Subtype.ext hq0_eq.symm
    have hj₀_zero : j₀ = 0 := by simp [j₀, hq_zero]
    rw [hj₀_zero]
    rcases eq_or_ne k 0 with rfl | hk_ne
    · exact le_rfl
    · simp [binomial_real_singleton, hq_zero, hk_ne]
  · have hmono_le : ∀ a b : ℕ, a ≤ b → b ≤ j₀ →
        (binomial m q).real {a} ≤ (binomial m q).real {b} := by
      intro a b hab hb
      induction b with
      | zero =>
        obtain rfl : a = 0 := Nat.le_zero.mp hab
        exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | halt
        · exact le_rfl
        · have hab' : a ≤ b := Nat.lt_succ_iff.mp halt
          have hbm : b < m := lt_of_lt_of_le (Nat.lt_succ_self b) (hb.trans hj₀_le_m)
          have hb_le : (b : ℝ) + 1 ≤ ((m : ℝ) + 1) * (q : ℝ) := by
            have hb1 : ((b + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hb
            exact_mod_cast hb1.trans (Nat.floor_le hprod_nn)
          have hstep : (binomial m q).real {b} ≤ (binomial m q).real {b + 1} := by
            rcases eq_or_lt_of_le hb_le with heq | hlt
            · exact (binomial_real_singleton_eq_succ_of_eq hq1 hbm heq).le
            · exact (binomial_real_singleton_lt_succ_of_lt hq0 hq1 hbm hlt).le
          exact (ih hab' (Nat.le_of_succ_le hb)).trans hstep
    have hanti_ge : ∀ a b : ℕ, j₀ ≤ a → a ≤ b → b ≤ m →
        (binomial m q).real {b} ≤ (binomial m q).real {a} := by
      intro a b ha hab hbm
      induction b with
      | zero =>
        have ha0 : a = 0 := Nat.le_zero.mp hab
        subst ha0; exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | halt
        · exact le_rfl
        · have hab' : a ≤ b := Nat.lt_succ_iff.mp halt
          have hb_lt_m : b < m := Nat.lt_of_succ_le hbm
          have hgt : ((m : ℝ) + 1) * (q : ℝ) < (b : ℝ) + 1 := by
            have hfl := Nat.lt_floor_add_one (((m : ℝ) + 1) * (q : ℝ))
            have hj_le_b : (j₀ : ℝ) + 1 ≤ (b : ℝ) + 1 := by
              exact_mod_cast Nat.succ_le_succ (ha.trans hab')
            exact hfl.trans_le hj_le_b
          have hstep : (binomial m q).real {b + 1} ≤ (binomial m q).real {b} :=
            (binomial_real_singleton_gt_succ_of_gt hq0 hq1 hb_lt_m hgt).le
          exact hstep.trans (ih hab' hb_lt_m.le)
    rcases le_total k j₀ with hkj | hjk
    · exact hmono_le k j₀ hkj le_rfl
    · exact hanti_ge j₀ k le_rfl hjk hk

/-- **Monotonicity of the binomial peak in the number of trials**: for any `m₁ ≤ m₂`,
`q : unitInterval` with `q < 1`, and `r : ℕ`,
`Bin(m₂, q).real {r} ≤ Bin(m₁, q).real {⌊(m₁ + 1) * q⌋₊}`. -/
theorem binomial_max_le_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {q : unitInterval}
    (hq1 : (q : ℝ) < 1) (r : ℕ) :
    (binomial m₂ q).real {r} ≤ (binomial m₁ q).real {⌊((m₁ : ℝ) + 1) * (q : ℝ)⌋₊} := by
  have hstep : ∀ m : ℕ, ∀ s : ℕ,
      (binomial (m + 1) q).real {s} ≤ (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := by
    intro m s
    have hmode := isDiscreteMode_binomial_floor_add_one m hq1
    have hq_nn : 0 ≤ (q : ℝ) := unitInterval.nonneg q
    have h1q_nn : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr hq1.le
    rcases s with _ | s
    · have h0_succ : (binomial (m + 1) q).real {0} = (1 - (q : ℝ)) * (binomial m q).real {0} := by
        rw [binomial_real_singleton, binomial_real_singleton]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
          one_mul, pow_succ']
      rw [h0_succ]
      calc (1 - (q : ℝ)) * (binomial m q).real {0}
          ≤ 1 * (binomial m q).real {0} :=
            mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
        _ = (binomial m q).real {0} := one_mul _
        _ ≤ (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := hmode 0
    · have hrec :
          (binomial (m + 1) q).real {s + 1} =
            (1 - (q : ℝ)) * (binomial m q).real {s + 1} + (q : ℝ) * (binomial m q).real {s} := by
        rw [binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
          Nat.choose_succ_succ, Nat.cast_add, add_mul, add_mul]
        rcases le_or_gt (s + 1) m with hsm | hsm
        · have hsub1 : m + 1 - (s + 1) = (m - (s + 1)) + 1 := by omega
          have hsub2 : m + 1 - (s + 1) = m - s := by omega
          have hpow1 : (1 - (q : ℝ)) ^ (m + 1 - (s + 1)) =
              (1 - (q : ℝ)) ^ (m - (s + 1)) * (1 - (q : ℝ)) := by
            rw [hsub1, pow_succ]
          have hpow2 : (1 - (q : ℝ)) ^ (m + 1 - (s + 1)) = (1 - (q : ℝ)) ^ (m - s) := by
            rw [hsub2]
          rw [pow_succ (q : ℝ) s]
          calc (m.choose s : ℝ) * ((q : ℝ) ^ s * (q : ℝ)) *
                  (1 - (q : ℝ)) ^ (m + 1 - (s + 1)) +
                (m.choose (s + 1) : ℝ) * ((q : ℝ) ^ s * (q : ℝ)) *
                  (1 - (q : ℝ)) ^ (m + 1 - (s + 1))
              = (m.choose (s + 1) : ℝ) * ((q : ℝ) ^ s * (q : ℝ)) *
                  ((1 - (q : ℝ)) ^ (m - (s + 1)) * (1 - (q : ℝ))) +
                (m.choose s : ℝ) * ((q : ℝ) ^ s * (q : ℝ)) * (1 - (q : ℝ)) ^ (m - s) := by
                  rw [hpow2]
                  conv_lhs => rhs; rw [← hpow2, hpow1]
                  ring
            _ = (1 - (q : ℝ)) * ((m.choose (s + 1) : ℝ) * ((q : ℝ) ^ s * (q : ℝ)) *
                    (1 - (q : ℝ)) ^ (m - (s + 1))) +
                  (q : ℝ) * ((m.choose s : ℝ) * (q : ℝ) ^ s * (1 - (q : ℝ)) ^ (m - s)) := by
                  ring
        · have hsm' : m < s + 1 := hsm
          rw [Nat.choose_eq_zero_of_lt hsm']
          have hsub2 : m + 1 - (s + 1) = m - s := by omega
          rw [hsub2, pow_succ (q : ℝ) s]
          ring
      rw [hrec]
      have h1 : (binomial m q).real {s + 1} ≤ (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} :=
        hmode (s + 1)
      have h2 : (binomial m q).real {s} ≤ (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} :=
        hmode s
      calc (1 - (q : ℝ)) * (binomial m q).real {s + 1} + (q : ℝ) * (binomial m q).real {s}
          ≤ (1 - (q : ℝ)) * (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} +
              (q : ℝ) * (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := by
            gcongr
        _ = (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := by ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing r with
  | zero =>
    simpa using isDiscreteMode_binomial_floor_add_one m₁ hq1 r
  | succ d ih =>
    have h1 := hstep (m₁ + d) r
    have h2 := ih ⌊(((m₁ + d : ℕ) : ℝ) + 1) * (q : ℝ)⌋₊ (Nat.le_add_right m₁ d)
    rw [show m₁ + (d + 1) = m₁ + d + 1 by ring]
    exact h1.trans h2

/-- Shift equivariance of discrete modes on `ℕ`: if `m` is a discrete mode of `ν : Measure ℕ`,
then `m + c` is a discrete mode of `ν.map (· + c)`. -/
theorem isDiscreteMode_map_add_const {ν : Measure ℕ} {m : ℕ} (hm : IsDiscreteMode ν m) (c : ℕ) :
    IsDiscreteMode (ν.map (· + c)) (m + c) := by
  intro r
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton r),
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton (m + c))]
  have hpre_m : (· + c) ⁻¹' {m + c} = {m} := by ext x; simp
  rw [hpre_m]
  by_cases hcr : c ≤ r
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcr
    have hpre_r : (· + c) ⁻¹' {c + k} = {k} := by ext x; simp [add_comm]
    rw [hpre_r]
    exact hm k
  · have hpre_empty : (· + c) ⁻¹' {r} = ∅ := by ext x; simp; omega
    rw [hpre_empty, measureReal_empty]
    exact measureReal_nonneg

/-- Exact mode formula (`card2.tex`, line 797) for the shifted first-card
boundary distribution `(binomial (i - 1) (2 ^ (-k))).map (· + 1)`: for `1 ≤ i` and `1 ≤ k`,
`⌊(i : ℝ) / (2 : ℝ) ^ k⌋₊ + 1` is a discrete mode. -/
theorem isDiscreteMode_map_add_one_binomial_inv_two_pow {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    let q₁ : unitInterval := ⟨(2 : ℝ)⁻¹ ^ k, by positivity,
      pow_le_one₀ (by positivity) (by norm_num)⟩
    IsDiscreteMode ((binomial (i - 1) q₁).map (· + 1)) (⌊(i : ℝ) / (2 : ℝ) ^ k⌋₊ + 1) := by
  dsimp only
  let q₁ : unitInterval := ⟨(2 : ℝ)⁻¹ ^ k, by positivity,
    pow_le_one₀ (by positivity) (by norm_num)⟩
  have hk_ne : k ≠ 0 := by omega
  have hq₁_lt : (q₁ : ℝ) < 1 := pow_lt_one₀ (by positivity) (by norm_num) hk_ne
  have hmode :=
    isDiscreteMode_map_add_const (isDiscreteMode_binomial_floor_add_one (i - 1) hq₁_lt) 1
  have harg : (((i - 1 : ℕ) : ℝ) + 1) * (q₁ : ℝ) = (i : ℝ) / (2 : ℝ) ^ k := by
    rw [Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]
    dsimp only [q₁]
    rw [inv_pow, div_eq_mul_inv]
  rwa [harg] at hmode

/-- Exact mode formula (`card2.tex`, line 802) for the shifted last-card
boundary distribution `(binomial (n - i) (1 - 2 ^ (-k))).map (· + i)`: for `n, i, k : ℕ`,
`⌊((n - i : ℕ) + 1 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ k)⌋₊ + i` is a discrete mode. -/
theorem isDiscreteMode_map_add_binomial_one_sub_inv_two_pow (n i k : ℕ) :
    let q₂ : unitInterval := ⟨1 - (2 : ℝ)⁻¹ ^ k,
      sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)),
      sub_le_self 1 (by positivity)⟩
    IsDiscreteMode ((binomial (n - i) q₂).map (· + i))
      (⌊((n - i : ℕ) + 1 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ k)⌋₊ + i) := by
  dsimp only
  let q₂ : unitInterval := ⟨1 - (2 : ℝ)⁻¹ ^ k,
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)),
    sub_le_self 1 (by positivity)⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hq₂_lt : (q₂ : ℝ) < 1 := by
    dsimp only [q₂]
    linarith
  simpa [q₂] using
    isDiscreteMode_map_add_const (isDiscreteMode_binomial_floor_add_one (n - i) hq₂_lt) i

end BinomialModeAndMonotonicity

end Papers.arxiv_2205_08793

