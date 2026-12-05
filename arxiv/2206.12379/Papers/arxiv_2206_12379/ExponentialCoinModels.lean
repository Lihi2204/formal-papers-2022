module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "The Bayes Estimator of
   a Conditional Density: Consistency", arXiv:2206.12379 (v1), https://arxiv.org/abs/2206.12379.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2206_12379.Framework

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Conjugate Exponential-Gamma and Coin-Tossing Beta-Bernoulli Conditional Density Models

This module formalizes the first two Bayesian conjugate bivariate models in Section 5 of
Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"*,
`arXiv:2206.12379v1`, under standard Lean axioms.

## Main declarations

- **Standard Borel parameter spaces and conjugate moment integrals**:
  `instStandardBorelSpaceIoiZero`, `instStandardBorelSpaceIooZeroOne`, `instNonemptyIooZeroOne`,
  `integral_pow_mul_exp_neg_mul_Ioi`, `integrableOn_pow_mul_exp_neg_mul_Ioi`,
  `integral_pow_mul_one_sub_pow_Ioo`.
- **Exponential-Gamma bivariate model on $\Theta_1 = (0, \infty)$ and $\mathbb{R} \times
  \mathbb{R}$**:
  `expGammaPrior`, `expGammaPrior_eq_comap_gammaMeasure`, `isProbabilityMeasure_expGammaPrior`,
  `integral_expGammaPrior_coe`, `integral_expGammaPrior`, `expGammaJointDensity`,
  `measurable_uncurry_expGammaJointDensity`, `expGammaJointDensity_nonneg`, `expGammaKernel`,
  `integral_expGammaJointDensity_snd_of_pos`, `integral_expGammaJointDensity_snd_of_nonpos`,
  `integrable_expGammaJointDensity`, `integral_expGammaJointDensity`, `ae_expGammaKernel_pos`,
  `expGamma_condDensity_of_pos`, `expGammaKernel_real_Ioi_one_prod_Ioi_zero`,
  `injective_expGammaKernel`, `expGammaScale`, `ae_samplePriorPredictive_expGamma_pos`,
  `expGamma_posteriorPredictive_condDensity_ae`.
- **Coin-tossing Beta-Bernoulli bivariate model on $\Theta_2 = (0, 1)$ and $\mathrm{Fin}\,2 \times
  \mathrm{Fin}\,2$**:
  `coinUniformPrior`, `integral_coinUniformPrior_coe`, `integral_coinUniformPrior_interval`,
  `coinJointPMF`, `coinJointPMF_of_snd_zero`, `coinJointPMF_zero_one`, `coinJointPMF_one_one`,
  `measurable_uncurry_coinJointPMF`, `coinJointPMF_pos`, `coinJointPMF_nonneg`,
  `sum_coinJointPMF_snd`, `sum_coinJointPMF_snd_zero`, `sum_coinJointPMF_snd_one`,
  `coin_condPMF_eq`, `coinKernel`, `coinKernel_real_singleton_one_one`, `injective_coinKernel`,
  `countPlusZero`, `countZeroOne`, `countPlusZero_add_two_mul_countZeroOne_le`,
  `samplePriorPredictive_coin_singleton_ne_zero`, `coinRepairedEstimator`,
  `coin_posteriorPredictive_condPMF_eq`, `coin_posteriorPredictive_condDensity_count_eq`,
  `coinPaperDisplayedFormula`, `coin_counterexample_zero_zero`, `coin_counterexample_one_zero`.

## Source correspondence

- **Section 5, Example 1** (lines 446–459): exponential-Gamma sampling model with prior
  $Q = G(1, \lambda^{-1})$ on $(0, \infty)$, joint density
  $f_\theta(x_1, x_2) = \theta^2 x_1 \exp\{-\theta x_1(1 + x_2)\} I_{(0, \infty)^2}(x_1, x_2)$,
  conditional density $f_\theta^{X_2 \mid X_1 = x_1}(x_2) = \theta x_1 \exp\{-\theta x_1 x_2\}$,
  identifiability of $\{R_\theta : \theta > 0\}$, scale statistic
  $a_n(x', x_1) = \lambda + x_1 + \sum_{i=1}^n x'_{i1}(1 + x'_{i2})$, and exact posterior
  predictive conditional density ratio
  $(2n + 2) x_1 a_n(x', x_1)^{2n + 2} / (x_1 x_2 + a_n(x', x_1))^{2n + 3}$.
- **Section 5, Example 2** (lines 461–483): coin-tossing Bernoulli sampling model on
  $\{0, 1\}^2$ with uniform prior on $(0, 1)$, three-branch joint probability mass function,
  identifiability of $\{R_\theta : \theta \in (0, 1)\}$, count statistics $n_{+0}(k')$ and
  $n_{01}(k')$, and exact Beta-Binomial posterior predictive conditional probability mass function.

## Formalization Notes

In Section 5, Example 2 of `arXiv:2206.12379v1` (lines 475–480, quoted from Nogales 2022b,
Example 2), the displayed four-branch formula (`coinPaperDisplayedFormula`) has denominators
$2n + n_{+0}(k') + 2n_{01}(k') + 3$ and $2n + n_{+0}(k') + 2n_{01}(k') + 4$ and numerators
$2n + 2$, $n_{+0}(k') + 2n_{01}(k') + 1$, and $2n + 3$. Under the model's exact Beta$(a + 1,
b + 1)$ posterior with $a = 2n - n_{+0}(k') - 2n_{01}(k')$ and $b = n_{+0}(k') + 2n_{01}(k')$,
the true posterior predictive conditional probability mass function (`coinRepairedEstimator`) has
uniform denominator $2n + 3$ and numerators $a + 1$, $b + 2$, $b + 1$, and $a + 2$ at $(0, 0)$,
$(0, 1)$, $(1, 0)$, and $(1, 1)$, respectively (`coin_posteriorPredictive_condPMF_eq`). At
$n = 1$ with observed sample $k' = ((0, 0))$, the true values at $(0, 0)$ and $(1, 0)$ are both
$2 / 5$, whereas the displayed formula evaluates to $2 / 3$ and $5 / 7$
(`coin_counterexample_zero_zero`, `coin_counterexample_one_zero`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_12379

/-! ### Standard Borel parameter spaces and conjugate moment integrals -/

/-- The open positive half-line $(0, \infty) \subset \mathbb{R}$ is a standard Borel space. -/
scoped instance instStandardBorelSpaceIoiZero : StandardBorelSpace (Set.Ioi (0 : ℝ)) := by
  exact measurableSet_Ioi.standardBorel

/-- The open unit interval $(0, 1) \subset \mathbb{R}$ is a standard Borel space. -/
scoped instance instStandardBorelSpaceIooZeroOne : StandardBorelSpace (Set.Ioo (0 : ℝ) 1) := by
  exact measurableSet_Ioo.standardBorel

/-- The open unit interval $(0, 1) \subset \mathbb{R}$ is nonempty, witnessed by $1 / 2$. -/
scoped instance instNonemptyIooZeroOne : Nonempty (Set.Ioo (0 : ℝ) 1) :=
  ⟨⟨1 / 2, by norm_num⟩⟩

/-- Exact Gamma polynomial-exponential moment formula on $(0, \infty)$: for every $k \in
\mathbb{N}$ and $c > 0$, $\int_0^\infty u^k e^{-c u}\,\mathrm{d}u = k! / c^{k + 1}$. -/
theorem integral_pow_mul_exp_neg_mul_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-c * u) = (k.factorial : ℝ) / c ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-c * u) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (((k : ℝ) + 1) - 1) * Real.exp (-(c * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hk_pos hc, Real.Gamma_nat_eq_factorial]
  have hrpow : (1 / c) ^ ((k : ℝ) + 1) = 1 / c ^ (k + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast, one_div_pow]
  rw [hrpow, one_div_mul_eq_div]

/-- Integrability of $u \mapsto u^k e^{-c u}$ on $(0, \infty)$ with respect to Lebesgue measure
for every $k \in \mathbb{N}$ and $c > 0$. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) (Set.Ioi 0) volume := by
  by_contra hnot
  have hzero : ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-c * u) = 0 := integral_undef hnot
  rw [integral_pow_mul_exp_neg_mul_Ioi k hc] at hzero
  exact (div_pos (Nat.cast_pos.mpr k.factorial_pos) (pow_pos hc _)).ne' hzero

private lemma integrableOn_const_mul_exp_neg_mul_Ioi (d : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ d * Real.exp (-c * u)) (Set.Ioi 0) volume :=
  ((integrableOn_pow_mul_exp_neg_mul_Ioi 0 hc).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi).const_mul d

private lemma setIntegral_self_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), c * Real.exp (-c * u) = 1 := by
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), c * Real.exp (-c * u) =
      c * ∫ u in Set.Ioi (0 : ℝ), u ^ 0 * Real.exp (-c * u) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, integral_pow_mul_exp_neg_mul_Ioi 0 hc]; simp [hc.ne']

/-- Exact Beta polynomial integral on $(0, 1)$: for all $a, b \in \mathbb{N}$,
$\int_0^1 u^a (1 - u)^b\,\mathrm{d}u = a!\,b! / (a + b + 1)!$. -/
theorem integral_pow_mul_one_sub_pow_Ioo (a b : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ a * (1 - u) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_succ a, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    field_simp
  | succ b ih =>
    let f : ℝ → ℝ := fun x ↦ (1 - x) ^ (b + 1)
    let f' : ℝ → ℝ := fun x ↦ -(((b : ℝ) + 1) * (1 - x) ^ b)
    let g : ℝ → ℝ := fun x ↦ x ^ (a + 1) / ((a : ℝ) + 1)
    let g' : ℝ → ℝ := fun x ↦ x ^ a
    have ha_ne : (a : ℝ) + 1 ≠ 0 := by positivity
    have hf_der : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      convert h1.pow (b + 1) using 1
      dsimp only [f']
      push_cast
      ring
    have hg_der : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' x) x := fun x _ ↦ by
      convert (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1) using 1
      dsimp only [g']
      push_cast
      field_simp
    have hf'_int : IntervalIntegrable f' volume 0 1 :=
      (by fun_prop : Continuous f').intervalIntegrable 0 1
    have hg'_int : IntervalIntegrable g' volume 0 1 :=
      (by fun_prop : Continuous g').intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_der hg_der hf'_int hg'_int
    have hlhs : ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1) = ∫ u in (0 : ℝ)..1, f u * g' u :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    have hbdry : f 1 * g 1 - f 0 * g 0 = 0 := by
      simp [f, g, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    have hrhs : -∫ u in (0 : ℝ)..1, f' u * g u =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [f', g]
      ring
    rw [hlhs, hibp, hbdry, zero_sub, hrhs, ih (a + 1)]
    have hadd : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hadd, Nat.factorial_succ a, Nat.factorial_succ b]
    have hden : (((a + (b + 1) + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp

/-! ### Finite product of densities and singleton upgrade from a.e. -/

private lemma pi_withDensity_ofReal {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] {f : E → ℝ} (_hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f ν) :
    Measure.pi (fun _ : Fin n ↦ ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      (Measure.pi (fun _ : Fin n ↦ ν)).withDensity
        (fun x' ↦ ENNReal.ofReal (∏ i : Fin n, f (x' i))) := by
  have : IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    isFiniteMeasure_withDensity
      ((hasFiniteIntegral_iff_ofReal (ae_of_all ν hf_nonneg)).mp hf_int.2).ne
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g : Fin n → E → ℝ := fun i ↦ (s i).indicator f
  have hg_nonneg : ∀ i x, 0 ≤ g i x := fun i x ↦ Set.indicator_nonneg (fun y _ ↦ hf_nonneg y) x
  have hg_int : ∀ i, Integrable (g i) ν := fun i ↦ hf_int.indicator (hs i)
  have hprod_int : Integrable (fun x' : Fin n → E ↦ ∏ i : Fin n, g i (x' i))
      (Measure.pi fun _ : Fin n ↦ ν) := Integrable.fin_nat_prod hg_int
  have hprod_nonneg : ∀ x' : Fin n → E, 0 ≤ ∏ i : Fin n, g i (x' i) := fun x' ↦
    Finset.prod_nonneg fun i _ ↦ hg_nonneg i (x' i)
  have hind_eq : (Set.univ.pi s).indicator
      (fun x' : Fin n → E ↦ ENNReal.ofReal (∏ i : Fin n, f (x' i))) =
      fun x' ↦ ENNReal.ofReal (∏ i : Fin n, g i (x' i)) := by
    ext x'
    by_cases hx' : x' ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx']
      exact congr_arg ENNReal.ofReal
        (Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx' i trivial) f).symm)
    · rw [Set.indicator_of_notMem hx']
      rw [Set.mem_univ_pi, not_forall] at hx'
      obtain ⟨i₀, hi₀⟩ := hx'
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ f),
        ENNReal.ofReal_zero]
  rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ hprod_nonneg),
    MeasureTheory.integral_fin_nat_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hg_nonneg i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all ν (hg_nonneg i)),
    withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s i <;> simp [g, hx]

private lemma of_ae_of_singleton_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} (h : ∀ᵐ x ∂μ, P x) {x₀ : α} (hx₀ : μ {x₀} ≠ 0) : P x₀ := by
  by_contra hnot
  exact hx₀ (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp h))

/-! ### Exponential-Gamma conjugate model on $\Theta_1 = (0, \infty)$ and $\mathbb{R}^2$ -/

/-- Gamma$(1, \lambda^{-1})$ (exponential of rate $\lambda$) prior measure on $\Theta_1 =
(0, \infty)$, defined with density $\theta \mapsto \lambda \exp(-\lambda \theta)$ against the
subspace Lebesgue measure `Measure.comap Subtype.val volume`. -/
noncomputable def expGammaPrior (lam : ℝ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
    (fun θ ↦ ENNReal.ofReal (lam * Real.exp (-lam * (θ : ℝ))))

/-- Unfolding equation for `expGammaPrior`. -/
@[grind =] theorem expGammaPrior_def (lam : ℝ) :
    expGammaPrior lam =
      (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
        (fun θ ↦ ENNReal.ofReal (lam * Real.exp (-lam * (θ : ℝ)))) := rfl

/-- Identification of `expGammaPrior lam` with the pullback of `ProbabilityTheory.gammaMeasure 1
lam` to the positive half-line `Set.Ioi (0 : ℝ)`. -/
theorem expGammaPrior_eq_comap_gammaMeasure (lam : ℝ) :
    expGammaPrior lam = (ProbabilityTheory.gammaMeasure 1 lam).comap Subtype.val := by
  ext s hs
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  rw [expGammaPrior, withDensity_apply _ hs, hemb.comap_apply, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (hemb.measurableSet_image.mpr hs), hemb.restrict_comap,
    lintegral_subtype_comap measurableSet_Ioi
      (fun u ↦ ENNReal.ofReal (lam * Real.exp (-lam * u))),
    Measure.restrict_restrict measurableSet_Ioi]
  have hset : Set.Ioi (0 : ℝ) ∩ Subtype.val '' s = Subtype.val '' s := by
    rw [Set.inter_eq_right]
    rintro _ ⟨θ, _, rfl⟩
    exact θ.2
  rw [hset]
  refine setLIntegral_congr_fun (hemb.measurableSet_image.mpr hs) fun u hu ↦ ?_
  rcases hu with ⟨θ, -, rfl⟩
  rw [ProbabilityTheory.gammaPDF_of_nonneg θ.2.le]
  simp [Real.Gamma_one, neg_mul]

private lemma expGammaPrior_univ_of_pos {lam : ℝ} (hlam : 0 < lam) :
    expGammaPrior lam Set.univ = 1 := by
  rw [expGammaPrior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_Ioi
      (fun u ↦ ENNReal.ofReal (lam * Real.exp (-lam * u))),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_const_mul_exp_neg_mul_Ioi lam hlam)
      (ae_of_all _ fun _ ↦ mul_nonneg hlam.le (Real.exp_pos _).le),
    setIntegral_self_mul_exp_neg_mul_Ioi hlam, ENNReal.ofReal_one]

/-- `expGammaPrior lam` is a finite measure for every $\lambda \in \mathbb{R}$ (with total mass $1$
for $\lambda > 0$ and $0$ for $\lambda \le 0$). -/
instance instIsFiniteMeasureExpGammaPrior (lam : ℝ) :
    IsFiniteMeasure (expGammaPrior lam) := by
  refine ⟨?_⟩
  by_cases hlam : 0 < lam
  · rw [expGammaPrior_univ_of_pos hlam]; exact ENNReal.one_lt_top
  · push Not at hlam
    rw [expGammaPrior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hzero : ∀ θ : Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam * Real.exp (-lam * (θ : ℝ))) = 0 := fun _ ↦
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam (Real.exp_pos _).le)
    simp_rw [hzero, lintegral_zero]
    exact ENNReal.zero_lt_top

/-- For every $\lambda > 0$, `expGammaPrior lam` is a probability measure on $(0, \infty)$. -/
theorem isProbabilityMeasure_expGammaPrior {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (expGammaPrior lam) :=
  ⟨expGammaPrior_univ_of_pos hlam⟩

/-- Bochner integration of a function of `(θ : ℝ)` against `expGammaPrior lam` reduces to a set
integral over `Set.Ioi (0 : ℝ)` with weight $\lambda e^{-\lambda u}$. -/
theorem integral_expGammaPrior_coe {lam : ℝ} (hlam : 0 < lam) (g : ℝ → ℝ) :
    ∫ θ : Set.Ioi (0 : ℝ), g (θ : ℝ) ∂(expGammaPrior lam) =
      ∫ u in Set.Ioi (0 : ℝ), g u * (lam * Real.exp (-lam * u)) ∂volume := by
  have hmeas : Measurable fun θ : Set.Ioi (0 : ℝ) ↦
      ENNReal.ofReal (lam * Real.exp (-lam * (θ : ℝ))) := by fun_prop
  rw [expGammaPrior, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ θ : Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (lam * Real.exp (-lam * (θ : ℝ)))).toReal • g (θ : ℝ)
      ∂(Measure.comap Subtype.val volume) =
      ∫ θ : Set.Ioi (0 : ℝ), g (θ : ℝ) * (lam * Real.exp (-lam * (θ : ℝ)))
      ∂(Measure.comap Subtype.val volume) := by
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg hlam.le (Real.exp_pos _).le), smul_eq_mul, mul_comm]
  rw [hcongr,
    integral_subtype_comap measurableSet_Ioi (fun u ↦ g u * (lam * Real.exp (-lam * u)))]

/-- Bochner integration of an arbitrary function `g : Set.Ioi (0 : ℝ) → ℝ` against
`expGammaPrior lam` for $\lambda > 0$. -/
theorem integral_expGammaPrior {lam : ℝ} (hlam : 0 < lam) (g : Set.Ioi (0 : ℝ) → ℝ) :
    ∫ θ, g θ ∂(expGammaPrior lam) =
      ∫ u in Set.Ioi (0 : ℝ),
        (if hu : 0 < u then g ⟨u, hu⟩ else 0) * (lam * Real.exp (-lam * u)) ∂volume := by
  let gExt : ℝ → ℝ := fun u ↦ if hu : 0 < u then g ⟨u, hu⟩ else 0
  have heq : ∀ θ : Set.Ioi (0 : ℝ), g θ = gExt (θ : ℝ) := fun θ ↦ by
    dsimp only [gExt]
    exact (dite_eq_left_iff.mpr fun h ↦ absurd θ.2 h).symm
  rw [integral_congr_ae (ae_of_all _ heq), integral_expGammaPrior_coe hlam gExt]

/-- Joint Lebesgue density $f_\theta(x_1, x_2) = \theta^2 x_1 \exp\{-\theta x_1(1 + x_2)\}
I_{(0, \infty)^2}(x_1, x_2)$ of the exponential-Gamma bivariate model. -/
noncomputable def expGammaJointDensity (θ : Set.Ioi (0 : ℝ)) (x : ℝ × ℝ) : ℝ :=
  if 0 < x.1 ∧ 0 < x.2 then
    (θ : ℝ) ^ 2 * x.1 * Real.exp (-(θ : ℝ) * x.1 * (1 + x.2))
  else 0

/-- Unfolding equation for `expGammaJointDensity`. -/
@[grind =] theorem expGammaJointDensity_def (θ : Set.Ioi (0 : ℝ)) (x : ℝ × ℝ) :
    expGammaJointDensity θ x =
      if 0 < x.1 ∧ 0 < x.2 then
        (θ : ℝ) ^ 2 * x.1 * Real.exp (-(θ : ℝ) * x.1 * (1 + x.2))
      else 0 := rfl

/-- Evaluation of `expGammaJointDensity` on the positive quadrant $x_1 > 0, x_2 > 0$. -/
theorem expGammaJointDensity_of_pos (θ : Set.Ioi (0 : ℝ)) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    expGammaJointDensity θ (x₁, x₂) =
      (θ : ℝ) ^ 2 * x₁ * Real.exp (-(θ : ℝ) * x₁ * (1 + x₂)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx₁, hx₂⟩ h

/-- Vanishing of `expGammaJointDensity` outside the open positive quadrant. -/
theorem expGammaJointDensity_of_not_pos (θ : Set.Ioi (0 : ℝ)) {x : ℝ × ℝ}
    (hx : ¬ (0 < x.1 ∧ 0 < x.2)) :
    expGammaJointDensity θ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Joint measurability of $(\theta, x) \mapsto f_\theta(x)$ on $(0, \infty) \times (\mathbb{R}
\times \mathbb{R})$. -/
theorem measurable_uncurry_expGammaJointDensity :
    Measurable (Function.uncurry expGammaJointDensity) := by
  have hset : MeasurableSet
      {p : Set.Ioi (0 : ℝ) × (ℝ × ℝ) | 0 < p.2.1 ∧ 0 < p.2.2} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- Nonnegativity of `expGammaJointDensity` everywhere on $(0, \infty) \times (\mathbb{R} \times
\mathbb{R})$. -/
theorem expGammaJointDensity_nonneg (θ : Set.Ioi (0 : ℝ)) (x : ℝ × ℝ) :
    0 ≤ expGammaJointDensity θ x := by
  unfold expGammaJointDensity
  split_ifs with hx
  · have hθ : 0 < (θ : ℝ) := θ.2
    have hx₁ : 0 < x.1 := hx.1
    positivity
  · exact le_rfl

/-- Sampling Markov kernel $R_\theta$ on $\mathbb{R} \times \mathbb{R}$ with Lebesgue density
`expGammaJointDensity θ`. -/
noncomputable def expGammaKernel : Kernel (Set.Ioi (0 : ℝ)) (ℝ × ℝ) where
  toFun θ := (volume.prod volume).withDensity
    (fun x ↦ ENNReal.ofReal (expGammaJointDensity θ x))
  measurable' := by
    let κ : Kernel (Set.Ioi (0 : ℝ)) (ℝ × ℝ) :=
      Kernel.const (Set.Ioi (0 : ℝ)) (volume.prod volume)
    let g : Set.Ioi (0 : ℝ) → ℝ × ℝ → ℝ≥0∞ :=
      fun θ x ↦ ENNReal.ofReal (expGammaJointDensity θ x)
    have hg : Measurable (Function.uncurry g) :=
      ENNReal.measurable_ofReal.comp measurable_uncurry_expGammaJointDensity
    have heq : (fun θ : Set.Ioi (0 : ℝ) ↦ (volume.prod volume).withDensity (g θ)) =
        ⇑(κ.withDensity g) := funext fun θ ↦ by
      rw [Kernel.withDensity_apply κ hg θ, Kernel.const_apply]
    rw [heq]
    exact (κ.withDensity g).measurable

/-- Evaluation of `expGammaKernel` at $\theta \in (0, \infty)$. -/
@[simp, grind =] theorem expGammaKernel_apply (θ : Set.Ioi (0 : ℝ)) :
    expGammaKernel θ =
      (volume.prod volume).withDensity (fun x ↦ ENNReal.ofReal (expGammaJointDensity θ x)) := rfl

private lemma expGamma_snd_indicator_eq (θ : Set.Ioi (0 : ℝ)) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    (fun x₂ : ℝ ↦ expGammaJointDensity θ (x₁, x₂)) =
      (Set.Ioi (0 : ℝ)).indicator (fun x₂ ↦
        ((θ : ℝ) ^ 2 * x₁ * Real.exp (-(θ : ℝ) * x₁)) *
          (x₂ ^ 0 * Real.exp (-((θ : ℝ) * x₁) * x₂))) := by
  ext x₂
  by_cases hx₂ : 0 < x₂
  · rw [Set.indicator_of_mem hx₂, expGammaJointDensity_of_pos θ hx₁ hx₂]
    have hexp : -(θ : ℝ) * x₁ * (1 + x₂) = -(θ : ℝ) * x₁ + (-((θ : ℝ) * x₁) * x₂) := by ring
    rw [hexp, Real.exp_add]
    ring
  · rw [Set.indicator_of_notMem hx₂,
      expGammaJointDensity_of_not_pos θ (x := (x₁, x₂)) (fun h ↦ hx₂ h.2)]

private lemma integrable_expGammaJointDensity_snd (θ : Set.Ioi (0 : ℝ)) (x₁ : ℝ) :
    Integrable (fun x₂ ↦ expGammaJointDensity θ (x₁, x₂)) volume := by
  by_cases hx₁ : 0 < x₁
  · rw [expGamma_snd_indicator_eq θ hx₁, integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_pow_mul_exp_neg_mul_Ioi 0 (mul_pos θ.2 hx₁)).const_mul _
  · have hzero : (fun x₂ ↦ expGammaJointDensity θ (x₁, x₂)) = 0 :=
      funext fun x₂ ↦ expGammaJointDensity_of_not_pos θ (x := (x₁, x₂)) (fun h ↦ hx₁ h.1)
    rw [hzero]
    exact integrable_zero _ _ _

/-- First marginal density integral: for $x_1 > 0$, integrating `expGammaJointDensity θ (x₁, x₂)`
over $x_2 \in \mathbb{R}$ yields the $G(1, \theta^{-1})$ density $\theta e^{-\theta x_1}$. -/
theorem integral_expGammaJointDensity_snd_of_pos (θ : Set.Ioi (0 : ℝ)) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∫ x₂, expGammaJointDensity θ (x₁, x₂) ∂volume =
      (θ : ℝ) * Real.exp (-(θ : ℝ) * x₁) := by
  rw [expGamma_snd_indicator_eq θ hx₁, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi 0 (mul_pos θ.2 hx₁)]
  have hθ_ne : (θ : ℝ) ≠ 0 := θ.2.ne'
  have hx₁_ne : x₁ ≠ 0 := hx₁.ne'
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
  field_simp

/-- Vanishing of the first marginal density integral for $x_1 \le 0$. -/
theorem integral_expGammaJointDensity_snd_of_nonpos (θ : Set.Ioi (0 : ℝ)) {x₁ : ℝ}
    (hx₁ : x₁ ≤ 0) :
    ∫ x₂, expGammaJointDensity θ (x₁, x₂) ∂volume = 0 := by
  have hzero : (fun x₂ ↦ expGammaJointDensity θ (x₁, x₂)) = 0 :=
    funext fun x₂ ↦ expGammaJointDensity_of_not_pos θ (x := (x₁, x₂)) (fun h ↦ hx₁.not_gt h.1)
  simp [hzero]

private lemma lintegral_expGammaJointDensity_eq_one (θ : Set.Ioi (0 : ℝ)) :
    ∫⁻ x, ENNReal.ofReal (expGammaJointDensity θ x) ∂(volume.prod volume) = 1 := by
  have hmeas : Measurable fun x : ℝ × ℝ ↦ ENNReal.ofReal (expGammaJointDensity θ x) :=
    ENNReal.measurable_ofReal.comp
      (measurable_uncurry_expGammaJointDensity.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : (fun x₁ : ℝ ↦
      ∫⁻ x₂, ENNReal.ofReal (expGammaJointDensity θ (x₁, x₂)) ∂volume) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x₁ ↦ ENNReal.ofReal ((θ : ℝ) * Real.exp (-(θ : ℝ) * x₁))) := by
    ext x₁
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_expGammaJointDensity_snd θ x₁)
      (ae_of_all _ fun x₂ ↦ expGammaJointDensity_nonneg θ (x₁, x₂))]
    by_cases hx₁ : 0 < x₁
    · rw [Set.indicator_of_mem hx₁, integral_expGammaJointDensity_snd_of_pos θ hx₁]
    · rw [Set.indicator_of_notMem hx₁,
        integral_expGammaJointDensity_snd_of_nonpos θ (not_lt.mp hx₁), ENNReal.ofReal_zero]
  rw [hinner, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_const_mul_exp_neg_mul_Ioi (θ : ℝ) θ.2)
      (ae_of_all _ fun _ ↦ mul_nonneg θ.2.le (Real.exp_pos _).le),
    setIntegral_self_mul_exp_neg_mul_Ioi θ.2, ENNReal.ofReal_one]

/-- Integrability of `expGammaJointDensity θ` on $\mathbb{R} \times \mathbb{R}$ with respect to
product Lebesgue measure. -/
theorem integrable_expGammaJointDensity (θ : Set.Ioi (0 : ℝ)) :
    Integrable (expGammaJointDensity θ) (volume.prod volume) := by
  have hmeas : Measurable (expGammaJointDensity θ) :=
    measurable_uncurry_expGammaJointDensity.comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (expGammaJointDensity_nonneg θ))).mpr ?_⟩
  rw [lintegral_expGammaJointDensity_eq_one θ]; exact ENNReal.one_lt_top

/-- Total integral of `expGammaJointDensity θ` over $\mathbb{R} \times \mathbb{R}$ equals $1$. -/
theorem integral_expGammaJointDensity (θ : Set.Ioi (0 : ℝ)) :
    ∫ x, expGammaJointDensity θ x ∂(volume.prod volume) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_expGammaJointDensity θ)
    (ae_of_all _ (expGammaJointDensity_nonneg θ))
  rw [lintegral_expGammaJointDensity_eq_one θ] at h
  have hnn : 0 ≤ ∫ x, expGammaJointDensity θ x ∂(volume.prod volume) :=
    integral_nonneg (expGammaJointDensity_nonneg θ)
  simpa [ENNReal.toReal_ofReal hnn] using congr_arg ENNReal.toReal h

/-- `expGammaKernel` is a Markov kernel on $(0, \infty) \to \mathbb{R} \times \mathbb{R}$. -/
instance instIsMarkovKernelExpGammaKernel : IsMarkovKernel expGammaKernel :=
  ⟨fun θ ↦ ⟨by
    rw [expGammaKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_expGammaJointDensity_eq_one θ]⟩⟩

/-- Almost every pair $(x_1, x_2)$ under `expGammaKernel θ` lies in the open positive quadrant
$x_1 > 0 \wedge x_2 > 0$. -/
theorem ae_expGammaKernel_pos (θ : Set.Ioi (0 : ℝ)) :
    ∀ᵐ x ∂(expGammaKernel θ), 0 < x.1 ∧ 0 < x.2 := by
  rw [ae_iff]
  have hset : MeasurableSet {x : ℝ × ℝ | ¬ (0 < x.1 ∧ 0 < x.2)} :=
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)).compl
  rw [expGammaKernel_apply, withDensity_apply _ hset]
  have hmeas : Measurable fun x : ℝ × ℝ ↦ ENNReal.ofReal (expGammaJointDensity θ x) :=
    ENNReal.measurable_ofReal.comp
      (measurable_uncurry_expGammaJointDensity.comp (measurable_const.prodMk measurable_id))
  rw [setLIntegral_eq_zero_iff hset hmeas]
  exact ae_of_all _ fun x hx ↦ by rw [expGammaJointDensity_of_not_pos θ hx, ENNReal.ofReal_zero]

/-- Conditional density ratio $f_\theta(x_1, x_2) / \int_{\mathbb{R}} f_\theta(x_1, t)\,
\mathrm{d}t = \theta x_1 \exp(-\theta x_1 x_2)$ for $x_1 > 0$ and $x_2 > 0$. -/
theorem expGamma_condDensity_of_pos (θ : Set.Ioi (0 : ℝ)) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    expGammaJointDensity θ (x₁, x₂) / (∫ t, expGammaJointDensity θ (x₁, t) ∂volume) =
      (θ : ℝ) * x₁ * Real.exp (-(θ : ℝ) * x₁ * x₂) := by
  rw [expGammaJointDensity_of_pos θ hx₁ hx₂, integral_expGammaJointDensity_snd_of_pos θ hx₁]
  have hexp : -(θ : ℝ) * x₁ * (1 + x₂) = -(θ : ℝ) * x₁ + (-(θ : ℝ) * x₁ * x₂) := by ring
  rw [hexp, Real.exp_add]
  have hθ_ne : (θ : ℝ) ≠ 0 := θ.2.ne'
  have hexp_ne : Real.exp (-(θ : ℝ) * x₁) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Evaluation of `(expGammaKernel θ).real` on the tail rectangle $(1, \infty) \times (0, \infty)$
yields $\exp(-\theta)$. -/
theorem expGammaKernel_real_Ioi_one_prod_Ioi_zero (θ : Set.Ioi (0 : ℝ)) :
    (expGammaKernel θ).real (Set.Ioi 1 ×ˢ Set.Ioi 0) = Real.exp (-(θ : ℝ)) := by
  have hrect : MeasurableSet (Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  rw [measureReal_def, expGammaKernel_apply, withDensity_apply _ hrect, ← Measure.prod_restrict]
  have hmeas : Measurable fun x : ℝ × ℝ ↦ ENNReal.ofReal (expGammaJointDensity θ x) :=
    ENNReal.measurable_ofReal.comp
      (measurable_uncurry_expGammaJointDensity.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ x₁ : ℝ, 1 < x₁ →
      ∫⁻ x₂ in Set.Ioi (0 : ℝ), ENNReal.ofReal (expGammaJointDensity θ (x₁, x₂)) ∂volume =
        ENNReal.ofReal ((θ : ℝ) * Real.exp (-(θ : ℝ) * x₁)) := by
    intro x₁ hx₁
    rw [← lintegral_indicator measurableSet_Ioi]
    have hind : (Set.Ioi (0 : ℝ)).indicator
        (fun x₂ ↦ ENNReal.ofReal (expGammaJointDensity θ (x₁, x₂))) =
        fun x₂ ↦ ENNReal.ofReal (expGammaJointDensity θ (x₁, x₂)) := by
      ext x₂
      by_cases hx₂ : 0 < x₂
      · exact Set.indicator_of_mem hx₂ _
      · rw [Set.indicator_of_notMem hx₂,
          expGammaJointDensity_of_not_pos θ (x := (x₁, x₂)) (fun h ↦ hx₂ h.2), ENNReal.ofReal_zero]
    rw [hind, ← ofReal_integral_eq_lintegral_ofReal (integrable_expGammaJointDensity_snd θ x₁)
      (ae_of_all _ fun x₂ ↦ expGammaJointDensity_nonneg θ (x₁, x₂)),
      integral_expGammaJointDensity_snd_of_pos θ (zero_lt_one.trans hx₁)]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun x₁ hx₁ ↦ hinner x₁ hx₁)]
  have hint₁ : IntegrableOn (fun x₁ : ℝ ↦ (θ : ℝ) * Real.exp (-(θ : ℝ) * x₁))
      (Set.Ioi 1) volume :=
    (integrableOn_const_mul_exp_neg_mul_Ioi (θ : ℝ) θ.2).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [← ofReal_integral_eq_lintegral_ofReal hint₁
    (ae_of_all _ fun _ ↦ mul_nonneg θ.2.le (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg θ.2.le (Real.exp_pos _).le),
    ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self
      (fun u : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator (fun x₁ ↦ (θ : ℝ) * Real.exp (-(θ : ℝ) * x₁)) u) 1]
  have hshift : (fun u : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator
      (fun x₁ ↦ (θ : ℝ) * Real.exp (-(θ : ℝ) * x₁)) (u + 1)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun u ↦ Real.exp (-(θ : ℝ)) * ((θ : ℝ) * Real.exp (-(θ : ℝ) * u))) := by
    ext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (by linarith : 1 < u + 1), Set.indicator_of_mem hu]
      have hexp : -(θ : ℝ) * (u + 1) = -(θ : ℝ) + (-(θ : ℝ) * u) := by ring
      rw [hexp, Real.exp_add]; ring
    · rw [Set.indicator_of_notMem (by linarith : ¬ 1 < u + 1), Set.indicator_of_notMem hu]
  rw [hshift, integral_indicator measurableSet_Ioi, integral_const_mul,
    setIntegral_self_mul_exp_neg_mul_Ioi θ.2, mul_one]

/-- Identifiability of the exponential-Gamma sampling model: $\theta \mapsto R_\theta$ is injective
on $(0, \infty)$. -/
theorem injective_expGammaKernel : Function.Injective expGammaKernel := by
  intro θ₁ θ₂ h
  have hreal := congr_arg (fun μ : Measure (ℝ × ℝ) ↦ μ.real (Set.Ioi 1 ×ˢ Set.Ioi 0)) h
  simp only [expGammaKernel_real_Ioi_one_prod_Ioi_zero] at hreal
  exact Subtype.ext (neg_injective (Real.exp_injective hreal))

/-- Posterior predictive scale statistic $a_n(x', x_1) = \lambda + x_1 + \sum_{i=1}^n x'_{i1}(1 +
x'_{i2})$ for the exponential-Gamma model. -/
def expGammaScale (n : ℕ) (lam : ℝ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) : ℝ :=
  lam + x₁ + ∑ i : Fin n, (x' i).1 * (1 + (x' i).2)

/-- Unfolding equation for `expGammaScale`. -/
@[simp, grind =] theorem expGammaScale_apply (n : ℕ) (lam : ℝ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    expGammaScale n lam x' x₁ = lam + x₁ + ∑ i : Fin n, (x' i).1 * (1 + (x' i).2) := rfl

private lemma prod_expGammaJointDensity_of_forall_pos {n : ℕ} (θ : Set.Ioi (0 : ℝ))
    {x' : Fin n → ℝ × ℝ} (hx' : ∀ i : Fin n, 0 < (x' i).1 ∧ 0 < (x' i).2) :
    ∏ i : Fin n, expGammaJointDensity θ (x' i) =
      (∏ i : Fin n, (x' i).1) * (θ : ℝ) ^ (2 * n) *
        Real.exp (-(θ : ℝ) * ∑ i : Fin n, (x' i).1 * (1 + (x' i).2)) := by
  have hcongr : ∏ i : Fin n, expGammaJointDensity θ (x' i) =
      ∏ i : Fin n, ((x' i).1 * ((θ : ℝ) ^ 2 *
        Real.exp (-(θ : ℝ) * ((x' i).1 * (1 + (x' i).2))))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [expGammaJointDensity_of_pos θ (hx' i).1 (hx' i).2]
    have hexp : -(θ : ℝ) * (x' i).1 * (1 + (x' i).2) =
        -(θ : ℝ) * ((x' i).1 * (1 + (x' i).2)) := by ring
    rw [hexp]
    ring
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, ← Real.exp_sum, ← Finset.mul_sum, mul_assoc]

private lemma measurable_uncurry_sampleExpGammaLikelihood (n : ℕ) :
    Measurable (Function.uncurry
      (fun (θ : Set.Ioi (0 : ℝ)) (x' : Fin n → ℝ × ℝ) ↦
        ∏ i : Fin n, expGammaJointDensity θ (x' i))) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_uncurry_expGammaJointDensity.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private lemma iidSampleKernel_expGamma_eq_withDensity (n : ℕ) (θ : Set.Ioi (0 : ℝ)) :
    iidSampleKernel (Fin n) expGammaKernel θ =
      (Measure.pi (fun _ : Fin n ↦ volume.prod volume)).withDensity
        (fun x' ↦ ENNReal.ofReal (∏ i : Fin n, expGammaJointDensity θ (x' i))) := by
  rw [iidSampleKernel_eq_pi]
  exact pi_withDensity_ofReal (volume.prod volume)
    (measurable_uncurry_expGammaJointDensity.comp (measurable_const.prodMk measurable_id))
    (expGammaJointDensity_nonneg θ) (integrable_expGammaJointDensity θ)

/-- Under `samplePriorPredictive (Fin n) (expGammaPrior lam) expGammaKernel`, almost every sample
$x'$ has all coordinates strictly positive: $\forall i,\, x'_{i1} > 0 \wedge x'_{i2} > 0$. -/
theorem ae_samplePriorPredictive_expGamma_pos (n : ℕ) (lam : ℝ) :
    ∀ᵐ x' ∂(samplePriorPredictive (Fin n) (expGammaPrior lam) expGammaKernel),
      ∀ i : Fin n, 0 < (x' i).1 ∧ 0 < (x' i).2 := by
  have hae := ae_priorPredictive_pos_integral_density (expGammaPrior lam)
    (iidSampleKernel (Fin n) expGammaKernel)
    (Measure.pi fun _ : Fin n ↦ volume.prod volume)
    (measurable_uncurry_sampleExpGammaLikelihood n)
    (fun θ x' ↦ Finset.prod_nonneg fun i _ ↦ expGammaJointDensity_nonneg θ (x' i))
    (iidSampleKernel_expGamma_eq_withDensity n)
  filter_upwards [hae] with x' ⟨_, hpos⟩ i
  by_contra hnot
  have hzero : ∀ θ : Set.Ioi (0 : ℝ), ∏ j : Fin n, expGammaJointDensity θ (x' j) = 0 := fun θ ↦
    Finset.prod_eq_zero (Finset.mem_univ i) (expGammaJointDensity_of_not_pos θ hnot)
  simp_rw [hzero, integral_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Exact conjugate closed-form posterior predictive conditional density for the exponential-Gamma
model: for $\lambda > 0$, $n \in \mathbb{N}$, and `samplePriorPredictive`-almost every sample $x'$,
for all $x_1 > 0$ and $x_2 > 0$, the posterior predictive conditional density ratio equals
$(2n + 2) x_1 a_n(x', x_1)^{2n + 2} / (x_1 x_2 + a_n(x', x_1))^{2n + 3}$. -/
theorem expGamma_posteriorPredictive_condDensity_ae (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ x' ∂(samplePriorPredictive (Fin n) (expGammaPrior lam) expGammaKernel),
      ∀ ⦃x₁ x₂ : ℝ⦄, 0 < x₁ → 0 < x₂ →
        (∫ θ, expGammaJointDensity θ (x₁, x₂)
          ∂(samplePosterior (Fin n) (expGammaPrior lam) expGammaKernel x')) /
        (∫ t, (∫ θ, expGammaJointDensity θ (x₁, t)
          ∂(samplePosterior (Fin n) (expGammaPrior lam) expGammaKernel x')) ∂volume) =
        (2 * (n : ℝ) + 2) * x₁ * expGammaScale n lam x' x₁ ^ (2 * n + 2) /
          (x₁ * x₂ + expGammaScale n lam x' x₁) ^ (2 * n + 3) := by
  have hpost_ae := posterior_ae_eq_withDensity (expGammaPrior lam)
    (iidSampleKernel (Fin n) expGammaKernel)
    (Measure.pi fun _ : Fin n ↦ volume.prod volume)
    (measurable_uncurry_sampleExpGammaLikelihood n)
    (fun θ x' ↦ Finset.prod_nonneg fun i _ ↦ expGammaJointDensity_nonneg θ (x' i))
    (iidSampleKernel_expGamma_eq_withDensity n)
  have hm_ae := ae_priorPredictive_pos_integral_density (expGammaPrior lam)
    (iidSampleKernel (Fin n) expGammaKernel)
    (Measure.pi fun _ : Fin n ↦ volume.prod volume)
    (measurable_uncurry_sampleExpGammaLikelihood n)
    (fun θ x' ↦ Finset.prod_nonneg fun i _ ↦ expGammaJointDensity_nonneg θ (x' i))
    (iidSampleKernel_expGamma_eq_withDensity n)
  filter_upwards [hpost_ae, hm_ae, ae_samplePriorPredictive_expGamma_pos n lam]
    with x' hpost ⟨_, hm_pos⟩ hx' x₁ x₂ hx₁ hx₂
  let μ_post := samplePosterior (Fin n) (expGammaPrior lam) expGammaKernel x'
  let p_lik : Set.Ioi (0 : ℝ) → ℝ := fun θ ↦ ∏ i : Fin n, expGammaJointDensity θ (x' i)
  let m : ℝ := ∫ θ', p_lik θ' ∂(expGammaPrior lam)
  let C : ℝ := ∏ i : Fin n, (x' i).1
  let S : ℝ := ∑ i : Fin n, (x' i).1 * (1 + (x' i).2)
  have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦ (hx' i).1
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hx' i).1.le (by linarith [(hx' i).2])
  have ha_pos : 0 < expGammaScale n lam x' x₁ := by
    rw [expGammaScale_apply]; linarith
  have hden_pos : 0 < x₁ * x₂ + expGammaScale n lam x' x₁ :=
    add_pos (mul_pos hx₁ hx₂) ha_pos
  have hp_lik_meas : Measurable p_lik :=
    (measurable_uncurry_sampleExpGammaLikelihood n).comp (measurable_id.prodMk measurable_const)
  have hr_meas : Measurable fun θ : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (p_lik θ / m) :=
    ENNReal.measurable_ofReal.comp (hp_lik_meas.div measurable_const)
  have hpost_int : ∀ g : Set.Ioi (0 : ℝ) → ℝ,
      ∫ θ, g θ ∂μ_post = ∫ θ, g θ * (p_lik θ / m) ∂(expGammaPrior lam) := fun g ↦ by
    change ∫ θ, g θ ∂((iidSampleKernel (Fin n) expGammaKernel)†(expGammaPrior lam)) x' = _
    rw [hpost, integral_withDensity_eq_integral_toReal_smul hr_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hnn : 0 ≤ p_lik θ / m :=
      div_nonneg (Finset.prod_nonneg fun i _ ↦ expGammaJointDensity_nonneg θ (x' i)) hm_pos.le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  have hmonom : ∀ (k : ℕ) {r : ℝ}, 0 < lam + r + S →
      ∫ θ, ((θ : ℝ) ^ k * Real.exp (-r * (θ : ℝ))) ∂μ_post =
        (C * lam / m) *
          (((2 * n + k).factorial : ℝ) / (lam + r + S) ^ (2 * n + k + 1)) := by
    intro k r hr_pos
    rw [hpost_int]
    let g_sub : ℝ → ℝ := fun u ↦ (C / m) * (u ^ (2 * n + k) * Real.exp (-(r + S) * u))
    have hcoe : ∀ θ : Set.Ioi (0 : ℝ),
        (θ : ℝ) ^ k * Real.exp (-r * (θ : ℝ)) * (p_lik θ / m) = g_sub (θ : ℝ) := fun θ ↦ by
      dsimp only [p_lik, g_sub]
      rw [prod_expGammaJointDensity_of_forall_pos θ hx']
      have hexp : Real.exp (-r * (θ : ℝ)) * Real.exp (-(θ : ℝ) * S) =
          Real.exp (-(r + S) * (θ : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (θ : ℝ) ^ k * Real.exp (-r * (θ : ℝ)) *
            (C * (θ : ℝ) ^ (2 * n) * Real.exp (-(θ : ℝ) * S) / m)
          = (C / m) * (((θ : ℝ) ^ (2 * n) * (θ : ℝ) ^ k) *
              (Real.exp (-r * (θ : ℝ)) * Real.exp (-(θ : ℝ) * S))) := by ring
        _ = (C / m) * ((θ : ℝ) ^ (2 * n + k) * Real.exp (-(r + S) * (θ : ℝ))) := by
            rw [← pow_add, hexp]
    rw [integral_congr_ae (ae_of_all _ hcoe), integral_expGammaPrior_coe hlam g_sub]
    have hcomb : ∀ u : ℝ, g_sub u * (lam * Real.exp (-lam * u)) =
        (C * lam / m) * (u ^ (2 * n + k) * Real.exp (-(lam + r + S) * u)) := fun u ↦ by
      dsimp only [g_sub]
      have hexp : Real.exp (-(r + S) * u) * Real.exp (-lam * u) =
          Real.exp (-(lam + r + S) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (C / m) * (u ^ (2 * n + k) * Real.exp (-(r + S) * u)) * (lam * Real.exp (-lam * u))
          = (C * lam / m) * (u ^ (2 * n + k) *
              (Real.exp (-(r + S) * u) * Real.exp (-lam * u))) := by ring
        _ = (C * lam / m) * (u ^ (2 * n + k) * Real.exp (-(lam + r + S) * u)) := by rw [hexp]
    simp_rw [hcomb]
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi (2 * n + k) hr_pos]
  have hnum : ∫ θ, expGammaJointDensity θ (x₁, x₂) ∂μ_post =
      x₁ * ((C * lam / m) *
        (((2 * n + 2).factorial : ℝ) /
          (x₁ * x₂ + expGammaScale n lam x' x₁) ^ (2 * n + 3))) := by
    have heq : ∀ θ : Set.Ioi (0 : ℝ), expGammaJointDensity θ (x₁, x₂) =
        x₁ * ((θ : ℝ) ^ 2 * Real.exp (-(x₁ * (1 + x₂)) * (θ : ℝ))) := fun θ ↦ by
      rw [expGammaJointDensity_of_pos θ hx₁ hx₂]
      have hexp : -(θ : ℝ) * x₁ * (1 + x₂) = -(x₁ * (1 + x₂)) * (θ : ℝ) := by ring
      rw [hexp]; ring
    have hr_eq : lam + x₁ * (1 + x₂) + S = x₁ * x₂ + expGammaScale n lam x' x₁ := by
      rw [expGammaScale_apply]; dsimp only [S]; ring
    rw [integral_congr_ae (ae_of_all _ heq), integral_const_mul,
      hmonom 2 (hr_eq.symm ▸ hden_pos), hr_eq]
  have hprod_int : Integrable
      (fun q : ℝ × Set.Ioi (0 : ℝ) ↦ expGammaJointDensity q.2 (x₁, q.1))
      (volume.prod μ_post) := by
    have hq_meas : Measurable fun q : ℝ × Set.Ioi (0 : ℝ) ↦
        expGammaJointDensity q.2 (x₁, q.1) :=
      measurable_uncurry_expGammaJointDensity.comp
        (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
    refine ⟨hq_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q : ℝ × Set.Ioi (0 : ℝ) ↦
        expGammaJointDensity_nonneg q.2 (x₁, q.1))).mpr ?_⟩
    rw [lintegral_prod_symm _ hq_meas.ennreal_ofReal.aemeasurable]
    have hle : ∀ θ : Set.Ioi (0 : ℝ),
        ∫⁻ t, ENNReal.ofReal (expGammaJointDensity θ (x₁, t)) ∂volume ≤
          ENNReal.ofReal (1 / x₁) := fun θ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_expGammaJointDensity_snd θ x₁)
        (ae_of_all _ fun t ↦ expGammaJointDensity_nonneg θ (x₁, t)),
        integral_expGammaJointDensity_snd_of_pos θ hx₁]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hx₁, one_mul]
      linarith [Real.add_one_le_exp ((θ : ℝ) * x₁)]
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have hden : ∫ t, (∫ θ, expGammaJointDensity θ (x₁, t) ∂μ_post) ∂volume =
      (C * lam / m) *
        (((2 * n + 1).factorial : ℝ) / expGammaScale n lam x' x₁ ^ (2 * n + 2)) := by
    rw [integral_integral_swap hprod_int]
    have hmarg : ∀ θ : Set.Ioi (0 : ℝ),
        ∫ t, expGammaJointDensity θ (x₁, t) ∂volume =
          (θ : ℝ) ^ 1 * Real.exp (-x₁ * (θ : ℝ)) := fun θ ↦ by
      rw [integral_expGammaJointDensity_snd_of_pos θ hx₁, pow_one]
      have hexp : -(θ : ℝ) * x₁ = -x₁ * (θ : ℝ) := by ring
      rw [hexp]
    have hr_eq : lam + x₁ + S = expGammaScale n lam x' x₁ := rfl
    rw [integral_congr_ae (ae_of_all _ hmarg), hmonom 1 (hr_eq.symm ▸ ha_pos), hr_eq]
  rw [hnum, hden]
  have hC_ne : C ≠ 0 := hC_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hfac_ne : (((2 * n + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_pow_ne : expGammaScale n lam x' x₁ ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ ha_pos.ne'
  have hden_pow_ne : (x₁ * x₂ + expGammaScale n lam x' x₁) ^ (2 * n + 3) ≠ 0 :=
    pow_ne_zero _ hden_pos.ne'
  have hfac_succ : (((2 * n + 2).factorial : ℝ)) =
      (2 * (n : ℝ) + 2) * (((2 * n + 1).factorial : ℝ)) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [hfac_succ]; field_simp

/-! ### Coin-tossing Beta-Bernoulli model on $\Theta_2 = (0, 1)$ and $\mathrm{Fin}\,2^2$ -/

/-- Uniform prior measure on the open unit interval $\Theta_2 = (0, 1)$, defined as the subspace
pullback of `volume.restrict (Set.Ioo 0 1)`. -/
noncomputable def coinUniformPrior : Measure (Set.Ioo (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume.restrict (Set.Ioo 0 1))

/-- Unfolding equation for `coinUniformPrior`. -/
@[grind =] theorem coinUniformPrior_def :
    coinUniformPrior = Measure.comap Subtype.val (volume.restrict (Set.Ioo 0 1)) := rfl

/-- `coinUniformPrior` is a probability measure on $(0, 1)$. -/
instance instIsProbabilityMeasureCoinUniformPrior : IsProbabilityMeasure coinUniformPrior := by
  refine ⟨?_⟩
  rw [coinUniformPrior, comap_subtype_coe_apply measurableSet_Ioo _ Set.univ,
    Set.image_univ, Subtype.range_coe, Measure.restrict_apply_self, Real.volume_Ioo]
  norm_num

/-- Bochner integration of a function of `(θ : ℝ)` against `coinUniformPrior` equals its Lebesgue
set integral over `Set.Ioo (0 : ℝ) 1`. -/
theorem integral_coinUniformPrior_coe (g : ℝ → ℝ) :
    ∫ θ : Set.Ioo (0 : ℝ) 1, g (θ : ℝ) ∂coinUniformPrior =
      ∫ u in Set.Ioo (0 : ℝ) 1, g u ∂volume := by
  rw [coinUniformPrior, integral_subtype_comap measurableSet_Ioo g,
    Measure.restrict_restrict_of_subset Subset.rfl]

/-- Bochner integration of a function of `(θ : ℝ)` against `coinUniformPrior` equals the interval
integral $\int_0^1 g(u)\,\mathrm{d}u$. -/
theorem integral_coinUniformPrior_interval (g : ℝ → ℝ) :
    ∫ θ : Set.Ioo (0 : ℝ) 1, g (θ : ℝ) ∂coinUniformPrior = ∫ u in (0 : ℝ)..1, g u := by
  rw [integral_coinUniformPrior_coe, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Joint probability mass function $f_\theta(k_1, k_2)$ on $\mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$ for the coin-tossing Bernoulli model with parameter $\theta \in (0, 1)$. -/
def coinJointPMF (θ : Set.Ioo (0 : ℝ) 1) (k : Fin 2 × Fin 2) : ℝ :=
  ((θ : ℝ) ^ (k.1 : ℕ)) * ((1 - (θ : ℝ)) ^ (1 - (k.1 : ℕ))) *
    ((((k.1 : ℕ) : ℝ) + (1 - 2 * ((k.1 : ℕ) : ℝ)) * (1 - (θ : ℝ))) ^ (k.2 : ℕ)) *
    ((1 - ((k.1 : ℕ) : ℝ) - (1 - 2 * ((k.1 : ℕ) : ℝ)) * (1 - (θ : ℝ))) ^ (1 - (k.2 : ℕ)))

/-- Unfolding equation for `coinJointPMF`. -/
@[grind =] theorem coinJointPMF_def (θ : Set.Ioo (0 : ℝ) 1) (k : Fin 2 × Fin 2) :
    coinJointPMF θ k =
      ((θ : ℝ) ^ (k.1 : ℕ)) * ((1 - (θ : ℝ)) ^ (1 - (k.1 : ℕ))) *
        ((((k.1 : ℕ) : ℝ) + (1 - 2 * ((k.1 : ℕ) : ℝ)) * (1 - (θ : ℝ))) ^ (k.2 : ℕ)) *
        ((1 - ((k.1 : ℕ) : ℝ) - (1 - 2 * ((k.1 : ℕ) : ℝ)) * (1 - (θ : ℝ))) ^ (1 - (k.2 : ℕ))) :=
  rfl

/-- Whenever $k_2 = 0$, the joint probability mass function evaluates to $\theta(1 - \theta)$. -/
theorem coinJointPMF_of_snd_zero (θ : Set.Ioo (0 : ℝ) 1) {k : Fin 2 × Fin 2} (hk : k.2 = 0) :
    coinJointPMF θ k = (θ : ℝ) * (1 - (θ : ℝ)) := by
  rcases k with ⟨k₁, k₂⟩
  subst hk
  fin_cases k₁
  · simp only [coinJointPMF, Fin.isValue, Fin.val_zero, pow_zero, Nat.sub_zero, pow_one,
      CharP.cast_eq_zero, mul_zero, sub_zero, one_mul, zero_add, sub_sub_cancel]; ring
  · simp only [coinJointPMF, Fin.isValue, pow_one, Nat.sub_self, pow_zero, mul_one,
      Fin.val_zero, Nat.sub_zero, Nat.cast_one, sub_self]; ring

@[simp, grind =] theorem coinJointPMF_zero_zero (θ : Set.Ioo (0 : ℝ) 1) :
    coinJointPMF θ (0, 0) = (θ : ℝ) * (1 - (θ : ℝ)) :=
  coinJointPMF_of_snd_zero θ rfl

@[simp, grind =] theorem coinJointPMF_one_zero (θ : Set.Ioo (0 : ℝ) 1) :
    coinJointPMF θ (1, 0) = (θ : ℝ) * (1 - (θ : ℝ)) :=
  coinJointPMF_of_snd_zero θ rfl

/-- At $k = (0, 1)$, the joint probability mass function evaluates to $(1 - \theta)^2$. -/
@[simp, grind =] theorem coinJointPMF_zero_one (θ : Set.Ioo (0 : ℝ) 1) :
    coinJointPMF θ (0, 1) = (1 - (θ : ℝ)) ^ 2 := by
  simp only [coinJointPMF, Fin.isValue, Fin.val_zero, pow_zero, Nat.sub_zero, pow_one,
    CharP.cast_eq_zero, mul_zero, sub_zero, one_mul, zero_add, Fin.val_one, Nat.sub_self, mul_one]
  ring

/-- At $k = (1, 1)$, the joint probability mass function evaluates to $\theta^2$. -/
@[simp, grind =] theorem coinJointPMF_one_one (θ : Set.Ioo (0 : ℝ) 1) :
    coinJointPMF θ (1, 1) = (θ : ℝ) ^ 2 := by
  simp only [coinJointPMF, Fin.isValue, Fin.val_one, pow_one, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one]
  ring

/-- Joint measurability of $(\theta, k) \mapsto f_\theta(k)$ on $(0, 1) \times (\mathrm{Fin}\,2
\times \mathrm{Fin}\,2)$. -/
theorem measurable_uncurry_coinJointPMF : Measurable (Function.uncurry coinJointPMF) := by
  have heq : Function.uncurry coinJointPMF =
      fun p : Set.Ioo (0 : ℝ) 1 × (Fin 2 × Fin 2) ↦
        if p.2.2 = 0 then (p.1 : ℝ) * (1 - (p.1 : ℝ))
        else if p.2 = (0, 1) then (1 - (p.1 : ℝ)) ^ 2
        else (p.1 : ℝ) ^ 2 := by
    ext ⟨θ, k₁, k₂⟩
    fin_cases k₁ <;> fin_cases k₂
    · simp only [Function.uncurry_apply_pair, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        coinJointPMF_zero_zero]
    · simp only [Function.uncurry_apply_pair, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero,
        ↓reduceIte, coinJointPMF_zero_one]
    · simp only [Function.uncurry_apply_pair, Fin.mk_one, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        coinJointPMF_one_zero]
    · simp only [Function.uncurry_apply_pair, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        Prod.mk.injEq, and_true, coinJointPMF_one_one]
  rw [heq]
  have hs₁ : MeasurableSet {p : Set.Ioo (0 : ℝ) 1 × (Fin 2 × Fin 2) | p.2.2 = 0} :=
    (measurableSet_singleton 0).preimage (measurable_snd.comp measurable_snd)
  have hs₂ : MeasurableSet {p : Set.Ioo (0 : ℝ) 1 × (Fin 2 × Fin 2) | p.2 = (0, 1)} :=
    (measurableSet_singleton (0, 1)).preimage measurable_snd
  exact Measurable.ite hs₁ (by fun_prop) (Measurable.ite hs₂ (by fun_prop) (by fun_prop))

/-- Strict positivity of `coinJointPMF θ k` for every $\theta \in (0, 1)$ and $k \in
\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
theorem coinJointPMF_pos (θ : Set.Ioo (0 : ℝ) 1) (k : Fin 2 × Fin 2) :
    0 < coinJointPMF θ k := by
  have h0 : 0 < (θ : ℝ) := θ.2.1
  have h1 : 0 < 1 - (θ : ℝ) := sub_pos.mpr θ.2.2
  rcases k with ⟨k₁, k₂⟩
  fin_cases k₁ <;> fin_cases k₂
  · rw [Fin.zero_eta, coinJointPMF_zero_zero]; positivity
  · rw [Fin.zero_eta, Fin.mk_one, coinJointPMF_zero_one]; positivity
  · rw [Fin.mk_one, Fin.zero_eta, coinJointPMF_one_zero]; positivity
  · rw [Fin.mk_one, coinJointPMF_one_one]; positivity

/-- Nonnegativity of `coinJointPMF θ k` for every $\theta \in (0, 1)$ and $k \in \mathrm{Fin}\,2
\times \mathrm{Fin}\,2$. -/
theorem coinJointPMF_nonneg (θ : Set.Ioo (0 : ℝ) 1) (k : Fin 2 × Fin 2) :
    0 ≤ coinJointPMF θ k :=
  (coinJointPMF_pos θ k).le

/-- First marginal probability mass function: summing `coinJointPMF θ (k₁, k₂)` over $k_2 \in
\mathrm{Fin}\,2$ yields the $\mathrm{Bernoulli}(\theta)$ probability $\theta^{k_1}(1 -
\theta)^{1 - k_1}$. -/
theorem sum_coinJointPMF_snd (θ : Set.Ioo (0 : ℝ) 1) (k₁ : Fin 2) :
    ∑ k₂ : Fin 2, coinJointPMF θ (k₁, k₂) =
      ((θ : ℝ) ^ (k₁ : ℕ)) * ((1 - (θ : ℝ)) ^ (1 - (k₁ : ℕ))) := by
  fin_cases k₁
  · rw [Fin.zero_eta, Fin.sum_univ_two, coinJointPMF_zero_zero, coinJointPMF_zero_one,
      Fin.val_zero, pow_zero, Nat.sub_zero, pow_one, one_mul]
    ring
  · rw [Fin.mk_one, Fin.sum_univ_two, coinJointPMF_one_zero, coinJointPMF_one_one,
      Fin.val_one, pow_one, Nat.sub_self, pow_zero, mul_one]
    ring

/-- Marginal probability at $k_1 = 0$ equals $1 - \theta$. -/
theorem sum_coinJointPMF_snd_zero (θ : Set.Ioo (0 : ℝ) 1) :
    ∑ k₂ : Fin 2, coinJointPMF θ (0, k₂) = 1 - (θ : ℝ) := by
  rw [sum_coinJointPMF_snd, Fin.val_zero, pow_zero, Nat.sub_zero, pow_one, one_mul]

/-- Marginal probability at $k_1 = 1$ equals $\theta$. -/
theorem sum_coinJointPMF_snd_one (θ : Set.Ioo (0 : ℝ) 1) :
    ∑ k₂ : Fin 2, coinJointPMF θ (1, k₂) = (θ : ℝ) := by
  rw [sum_coinJointPMF_snd, Fin.val_one, pow_one, Nat.sub_self, pow_zero, mul_one]

/-- Conditional probability mass function $f_\theta(k_1, k_2) / \sum_{t \in \mathrm{Fin}\,2}
f_\theta(k_1, t)$ of $X_2$ given $X_1 = k_1$, equal to the $\mathrm{Bernoulli}(k_1 + (1 -
2k_1)(1 - \theta))$ mass function. -/
theorem coin_condPMF_eq (θ : Set.Ioo (0 : ℝ) 1) (k₁ k₂ : Fin 2) :
    coinJointPMF θ (k₁, k₂) / (∑ t : Fin 2, coinJointPMF θ (k₁, t)) =
      ((((k₁ : ℕ) : ℝ) + (1 - 2 * ((k₁ : ℕ) : ℝ)) * (1 - (θ : ℝ))) ^ (k₂ : ℕ)) *
      ((1 - ((k₁ : ℕ) : ℝ) - (1 - 2 * ((k₁ : ℕ) : ℝ)) * (1 - (θ : ℝ))) ^ (1 - (k₂ : ℕ))) := by
  have h0 : (θ : ℝ) ≠ 0 := θ.2.1.ne'
  have h1 : 1 - (θ : ℝ) ≠ 0 := (sub_pos.mpr θ.2.2).ne'
  fin_cases k₁ <;> fin_cases k₂
  · rw [Fin.zero_eta, sum_coinJointPMF_snd_zero, coinJointPMF_zero_zero, Fin.val_zero, pow_zero,
      Nat.sub_zero, pow_one, Nat.cast_zero]
    field_simp; ring
  · rw [Fin.zero_eta, Fin.mk_one, sum_coinJointPMF_snd_zero, coinJointPMF_zero_one, Fin.val_zero,
      Fin.val_one, pow_one, Nat.sub_self, pow_zero, Nat.cast_zero]
    field_simp; ring
  · rw [Fin.mk_one, Fin.zero_eta, sum_coinJointPMF_snd_one, coinJointPMF_one_zero, Fin.val_one,
      Fin.val_zero, pow_zero, Nat.sub_zero, pow_one, Nat.cast_one]
    field_simp; ring
  · rw [Fin.mk_one, sum_coinJointPMF_snd_one, coinJointPMF_one_one, Fin.val_one, pow_one,
      Nat.sub_self, pow_zero, Nat.cast_one]
    field_simp; ring

/-- Sampling Markov kernel $R_\theta$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with counting
density `coinJointPMF θ`. -/
noncomputable def coinKernel : Kernel (Set.Ioo (0 : ℝ) 1) (Fin 2 × Fin 2) where
  toFun θ := (Measure.count.prod Measure.count).withDensity
    (fun k ↦ ENNReal.ofReal (coinJointPMF θ k))
  measurable' := by
    let κ : Kernel (Set.Ioo (0 : ℝ) 1) (Fin 2 × Fin 2) :=
      Kernel.const (Set.Ioo (0 : ℝ) 1) (Measure.count.prod Measure.count)
    let g : Set.Ioo (0 : ℝ) 1 → Fin 2 × Fin 2 → ℝ≥0∞ :=
      fun θ k ↦ ENNReal.ofReal (coinJointPMF θ k)
    have hg : Measurable (Function.uncurry g) :=
      ENNReal.measurable_ofReal.comp measurable_uncurry_coinJointPMF
    have heq : (fun θ : Set.Ioo (0 : ℝ) 1 ↦
        (Measure.count.prod Measure.count).withDensity (g θ)) = ⇑(κ.withDensity g) :=
      funext fun θ ↦ by rw [Kernel.withDensity_apply κ hg θ, Kernel.const_apply]
    rw [heq]
    exact (κ.withDensity g).measurable

/-- Evaluation of `coinKernel` at $\theta \in (0, 1)$. -/
@[simp, grind =] theorem coinKernel_apply (θ : Set.Ioo (0 : ℝ) 1) :
    coinKernel θ =
      (Measure.count.prod Measure.count).withDensity
        (fun k ↦ ENNReal.ofReal (coinJointPMF θ k)) := rfl

private lemma count_prod_count_singleton (k : Fin 2 × Fin 2) :
    (Measure.count.prod Measure.count : Measure (Fin 2 × Fin 2)) {k} = 1 := by
  have hsing : ({k} : Set (Fin 2 × Fin 2)) = {k.1} ×ˢ {k.2} := by
    ext ⟨p₁, p₂⟩
    rcases k with ⟨k₁, k₂⟩
    simp
  rw [hsing, Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, mul_one]

private lemma lintegral_count_prod_count (g : Fin 2 × Fin 2 → ℝ≥0∞) :
    ∫⁻ k, g k ∂(Measure.count.prod Measure.count) = ∑ k : Fin 2 × Fin 2, g k := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [count_prod_count_singleton, mul_one]

/-- `coinKernel` is a Markov kernel on $(0, 1) \to \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
instance instIsMarkovKernelCoinKernel : IsMarkovKernel coinKernel :=
  ⟨fun θ ↦ ⟨by
    rw [coinKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count_prod_count,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ coinJointPMF_nonneg θ k]
    have hsum : ∑ k : Fin 2 × Fin 2, coinJointPMF θ k = 1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, sum_coinJointPMF_snd_zero,
        sum_coinJointPMF_snd_one]
      ring
    rw [hsum, ENNReal.ofReal_one]⟩⟩

/-- Evaluating `(coinKernel θ).real` on the singleton `{(1, 1)}` yields $\theta^2$. -/
theorem coinKernel_real_singleton_one_one (θ : Set.Ioo (0 : ℝ) 1) :
    (coinKernel θ).real {(1, 1)} = (θ : ℝ) ^ 2 := by
  rw [measureReal_def, coinKernel_apply, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, count_prod_count_singleton, mul_one, coinJointPMF_one_one,
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Identifiability of the coin-tossing sampling model: $\theta \mapsto R_\theta$ is injective on
$(0, 1)$. -/
theorem injective_coinKernel : Function.Injective coinKernel := by
  intro θ₁ θ₂ h
  have hreal := congr_arg (fun μ : Measure (Fin 2 × Fin 2) ↦ μ.real {(1, 1)}) h
  simp only [coinKernel_real_singleton_one_one] at hreal
  exact Subtype.ext ((sq_eq_sq₀ θ₁.2.1.le θ₂.2.1.le).mp hreal)

/-! ### Sample count statistics, Beta-Binomial posterior predictive formula, and counterexample -/

/-- Sample count $n_{+0}(k')$ of observations in $k' : \mathrm{Fin}\,n \to \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$ whose second coordinate equals $0$. -/
def countPlusZero (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (k' i).2 = 0).card

/-- Unfolding equation for `countPlusZero`. -/
@[grind =] theorem countPlusZero_def (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    countPlusZero n k' = (Finset.univ.filter fun i : Fin n ↦ (k' i).2 = 0).card := rfl

/-- Sample count $n_{01}(k')$ of observations in $k' : \mathrm{Fin}\,n \to \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$ equal to $(0, 1)$. -/
def countZeroOne (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ k' i = (0, 1)).card

/-- Unfolding equation for `countZeroOne`. -/
@[grind =] theorem countZeroOne_def (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    countZeroOne n k' = (Finset.univ.filter fun i : Fin n ↦ k' i = (0, 1)).card := rfl

private def countOneOne (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ k' i = (1, 1)).card

private lemma sample_three_way_partition (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    Disjoint (Finset.univ.filter fun i : Fin n ↦ (k' i).2 = 0)
        (Finset.univ.filter fun i : Fin n ↦ k' i = (0, 1)) ∧
      Disjoint ((Finset.univ.filter fun i : Fin n ↦ (k' i).2 = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ k' i = (0, 1)))
        (Finset.univ.filter fun i : Fin n ↦ k' i = (1, 1)) ∧
      ((Finset.univ.filter fun i : Fin n ↦ (k' i).2 = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ k' i = (0, 1))) ∪
        (Finset.univ.filter fun i : Fin n ↦ k' i = (1, 1)) = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun i hi₀ hi₀₁ ↦ ?_,
    Finset.disjoint_left.mpr fun i hi hi₁₁ ↦ ?_, ?_⟩
  · have h1 := (Finset.mem_filter.mp hi₀).2
    rw [(Finset.mem_filter.mp hi₀₁).2] at h1
    exact zero_ne_one h1.symm
  · have h11 := (Finset.mem_filter.mp hi₁₁).2
    rcases Finset.mem_union.mp hi with hi₀ | hi₀₁
    · have h0 := (Finset.mem_filter.mp hi₀).2
      rw [h11] at h0; exact one_ne_zero h0
    · have h01 := (Finset.mem_filter.mp hi₀₁).2
      rw [h11] at h01; exact one_ne_zero (Prod.mk.inj h01).1
  · ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases k' i with ⟨k₁, k₂⟩
    fin_cases k₁ <;> fin_cases k₂ <;> decide

private lemma count_partition_eq (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    countPlusZero n k' + countZeroOne n k' + countOneOne n k' = n := by
  obtain ⟨hd₁, hd₂, huniv⟩ := sample_three_way_partition n k'
  unfold countPlusZero countZeroOne countOneOne
  rw [← Finset.card_union_of_disjoint hd₁, ← Finset.card_union_of_disjoint hd₂, huniv,
    Finset.card_univ, Fintype.card_fin]

/-- Sharp bound $n_{+0}(k') + 2 n_{01}(k') \le 2n$ for every sample $k'$ of size $n$. -/
theorem countPlusZero_add_two_mul_countZeroOne_le (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    countPlusZero n k' + 2 * countZeroOne n k' ≤ 2 * n := by
  have hpart := count_partition_eq n k'
  omega

private lemma prod_coinJointPMF_eq (n : ℕ) (θ : Set.Ioo (0 : ℝ) 1) (k' : Fin n → Fin 2 × Fin 2) :
    ∏ i : Fin n, coinJointPMF θ (k' i) =
      (θ : ℝ) ^ (2 * n - countPlusZero n k' - 2 * countZeroOne n k') *
        (1 - (θ : ℝ)) ^ (countPlusZero n k' + 2 * countZeroOne n k') := by
  obtain ⟨hd₁, hd₂, huniv⟩ := sample_three_way_partition n k'
  rw [← huniv, Finset.prod_union hd₂, Finset.prod_union hd₁]
  have hp₀ : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (k' i).2 = 0), coinJointPMF θ (k' i) =
      ((θ : ℝ) * (1 - (θ : ℝ))) ^ countPlusZero n k' := by
    rw [countPlusZero_def, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ coinJointPMF_of_snd_zero θ (Finset.mem_filter.mp hi).2
  have hp₀₁ : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k' i = (0, 1)), coinJointPMF θ (k' i) =
      ((1 - (θ : ℝ)) ^ 2) ^ countZeroOne n k' := by
    rw [countZeroOne_def, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, coinJointPMF_zero_one]
  have hp₁₁ : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k' i = (1, 1)), coinJointPMF θ (k' i) =
      ((θ : ℝ) ^ 2) ^ countOneOne n k' := by
    rw [show countOneOne n k' = (Finset.univ.filter fun i : Fin n ↦ k' i = (1, 1)).card from rfl,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, coinJointPMF_one_one]
  rw [hp₀, hp₀₁, hp₁₁, mul_pow, ← pow_mul, ← pow_mul]
  have hpart := count_partition_eq n k'
  have hexp_θ : countPlusZero n k' + 2 * countOneOne n k' =
      2 * n - countPlusZero n k' - 2 * countZeroOne n k' := by omega
  calc
    (θ : ℝ) ^ countPlusZero n k' * (1 - (θ : ℝ)) ^ countPlusZero n k' *
        (1 - (θ : ℝ)) ^ (2 * countZeroOne n k') * (θ : ℝ) ^ (2 * countOneOne n k')
      = ((θ : ℝ) ^ countPlusZero n k' * (θ : ℝ) ^ (2 * countOneOne n k')) *
          ((1 - (θ : ℝ)) ^ countPlusZero n k' * (1 - (θ : ℝ)) ^ (2 * countZeroOne n k')) := by
          ring
    _ = (θ : ℝ) ^ (2 * n - countPlusZero n k' - 2 * countZeroOne n k') *
          (1 - (θ : ℝ)) ^ (countPlusZero n k' + 2 * countZeroOne n k') := by
          rw [← pow_add, ← pow_add, hexp_θ]

private lemma measurable_uncurry_sampleCoinLikelihood (n : ℕ) :
    Measurable (Function.uncurry
      (fun (θ : Set.Ioo (0 : ℝ) 1) (k' : Fin n → Fin 2 × Fin 2) ↦
        ∏ i : Fin n, coinJointPMF θ (k' i))) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_uncurry_coinJointPMF.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private lemma iidSampleKernel_coin_eq_withDensity (n : ℕ) (θ : Set.Ioo (0 : ℝ) 1) :
    iidSampleKernel (Fin n) coinKernel θ =
      (Measure.pi (fun _ : Fin n ↦ Measure.count.prod Measure.count)).withDensity
        (fun k' ↦ ENNReal.ofReal (∏ i : Fin n, coinJointPMF θ (k' i))) := by
  rw [iidSampleKernel_eq_pi]
  exact pi_withDensity_ofReal (Measure.count.prod Measure.count)
    (measurable_uncurry_coinJointPMF.comp (measurable_const.prodMk measurable_id))
    (coinJointPMF_nonneg θ) Integrable.of_finite

private lemma integral_prod_coinJointPMF_eq (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    ∫ θ, (∏ i : Fin n, coinJointPMF θ (k' i)) ∂coinUniformPrior =
      (((2 * n - countPlusZero n k' - 2 * countZeroOne n k').factorial *
        (countPlusZero n k' + 2 * countZeroOne n k').factorial : ℝ)) /
        (((2 * n + 1).factorial : ℝ)) := by
  let a := 2 * n - countPlusZero n k' - 2 * countZeroOne n k'
  let b := countPlusZero n k' + 2 * countZeroOne n k'
  have hab : a + b = 2 * n := by
    have hle := countPlusZero_add_two_mul_countZeroOne_le n k'
    omega
  simp_rw [prod_coinJointPMF_eq n _ k']
  rw [integral_coinUniformPrior_coe (fun u ↦ u ^ a * (1 - u) ^ b),
    integral_pow_mul_one_sub_pow_Ioo a b, hab]

/-- Every finite sample configuration $k' : \mathrm{Fin}\,n \to \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$ has strictly positive prior predictive probability under `coinUniformPrior` and
`coinKernel`. -/
theorem samplePriorPredictive_coin_singleton_ne_zero (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    samplePriorPredictive (Fin n) coinUniformPrior coinKernel {k'} ≠ 0 := by
  have hprior := priorPredictive_eq_withDensity coinUniformPrior
    (iidSampleKernel (Fin n) coinKernel)
    (Measure.pi fun _ : Fin n ↦ Measure.count.prod Measure.count)
    (measurable_uncurry_sampleCoinLikelihood n)
    (fun θ k'' ↦ Finset.prod_nonneg fun i _ ↦ coinJointPMF_nonneg θ (k'' i))
    (iidSampleKernel_coin_eq_withDensity n)
  rw [samplePriorPredictive_def, hprior, withDensity_apply _ (measurableSet_singleton k'),
    lintegral_singleton]
  have hpi_sing : (Measure.pi fun _ : Fin n ↦
      (Measure.count.prod Measure.count : Measure (Fin 2 × Fin 2))) {k'} = 1 := by
    have hsing : ({k'} : Set (Fin n → Fin 2 × Fin 2)) = Set.univ.pi fun i ↦ {k' i} := by
      ext x'; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ ↦ count_prod_count_singleton (k' i)
  rw [hpi_sing, mul_one, integral_prod_coinJointPMF_eq]
  have hpos : 0 < (((2 * n - countPlusZero n k' - 2 * countZeroOne n k').factorial *
      (countPlusZero n k' + 2 * countZeroOne n k').factorial : ℝ)) /
      (((2 * n + 1).factorial : ℝ)) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Exact closed-form posterior predictive conditional probability mass function
${f^*_{n, k'}}^{X_2 \mid X_1 = k_1}(k_2)$ for the coin-tossing model under `coinUniformPrior`. -/
noncomputable def coinRepairedEstimator (n : ℕ) (k' : Fin n → Fin 2 × Fin 2)
    (k₁ k₂ : Fin 2) : ℝ :=
  if k₁ = 0 then
    if k₂ = 0 then
      (2 * (n : ℝ) - (countPlusZero n k' : ℝ) - 2 * (countZeroOne n k' : ℝ) + 1) /
        (2 * (n : ℝ) + 3)
    else
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 2) / (2 * (n : ℝ) + 3)
  else
    if k₂ = 0 then
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 1) / (2 * (n : ℝ) + 3)
    else
      (2 * (n : ℝ) - (countPlusZero n k' : ℝ) - 2 * (countZeroOne n k' : ℝ) + 2) /
        (2 * (n : ℝ) + 3)

@[simp, grind =] theorem coinRepairedEstimator_zero_zero (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    coinRepairedEstimator n k' 0 0 =
      (2 * (n : ℝ) - (countPlusZero n k' : ℝ) - 2 * (countZeroOne n k' : ℝ) + 1) /
        (2 * (n : ℝ) + 3) := rfl

@[simp, grind =] theorem coinRepairedEstimator_zero_one (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    coinRepairedEstimator n k' 0 1 =
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 2) / (2 * (n : ℝ) + 3) := by
  simp [coinRepairedEstimator]

@[simp, grind =] theorem coinRepairedEstimator_one_zero (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    coinRepairedEstimator n k' 1 0 =
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 1) / (2 * (n : ℝ) + 3) := by
  simp [coinRepairedEstimator]

@[simp, grind =] theorem coinRepairedEstimator_one_one (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    coinRepairedEstimator n k' 1 1 =
      (2 * (n : ℝ) - (countPlusZero n k' : ℝ) - 2 * (countZeroOne n k' : ℝ) + 2) /
        (2 * (n : ℝ) + 3) := by
  simp [coinRepairedEstimator]

private lemma samplePosterior_coin_eq_withDensity (n : ℕ) (k' : Fin n → Fin 2 × Fin 2) :
    samplePosterior (Fin n) coinUniformPrior coinKernel k' =
      coinUniformPrior.withDensity (fun θ ↦ ENNReal.ofReal
        ((∏ i : Fin n, coinJointPMF θ (k' i)) /
          ∫ θ', (∏ i : Fin n, coinJointPMF θ' (k' i)) ∂coinUniformPrior)) := by
  have hae := posterior_ae_eq_withDensity coinUniformPrior
    (iidSampleKernel (Fin n) coinKernel)
    (Measure.pi fun _ : Fin n ↦ Measure.count.prod Measure.count)
    (measurable_uncurry_sampleCoinLikelihood n)
    (fun θ k'' ↦ Finset.prod_nonneg fun i _ ↦ coinJointPMF_nonneg θ (k'' i))
    (iidSampleKernel_coin_eq_withDensity n)
  exact of_ae_of_singleton_ne_zero hae (samplePriorPredictive_coin_singleton_ne_zero n k')

private lemma integral_samplePosterior_coin_monomial (n : ℕ) (k' : Fin n → Fin 2 × Fin 2)
    (r s : ℕ) (hrs : r + s = 2) :
    ∫ θ, ((θ : ℝ) ^ r * (1 - (θ : ℝ)) ^ s)
        ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k') =
      (((2 * n - countPlusZero n k' - 2 * countZeroOne n k' + r).factorial *
        (countPlusZero n k' + 2 * countZeroOne n k' + s).factorial : ℝ) /
        ((2 * n + 3).factorial : ℝ)) /
      (((2 * n - countPlusZero n k' - 2 * countZeroOne n k').factorial *
        (countPlusZero n k' + 2 * countZeroOne n k').factorial : ℝ) /
        ((2 * n + 1).factorial : ℝ)) := by
  let a := 2 * n - countPlusZero n k' - 2 * countZeroOne n k'
  let b := countPlusZero n k' + 2 * countZeroOne n k'
  have hab : a + b = 2 * n := by
    have hle := countPlusZero_add_two_mul_countZeroOne_le n k'
    omega
  let Z : ℝ := ∫ θ', (∏ i : Fin n, coinJointPMF θ' (k' i)) ∂coinUniformPrior
  have hZ_eq : Z = (a.factorial * b.factorial : ℝ) / ((2 * n + 1).factorial : ℝ) :=
    integral_prod_coinJointPMF_eq n k'
  have hZ_pos : 0 < Z := by
    rw [hZ_eq]
    exact div_pos (mul_pos (Nat.cast_pos.mpr a.factorial_pos) (Nat.cast_pos.mpr b.factorial_pos))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hp_meas : Measurable fun θ : Set.Ioo (0 : ℝ) 1 ↦ ∏ i : Fin n, coinJointPMF θ (k' i) :=
    (measurable_uncurry_sampleCoinLikelihood n).comp (measurable_id.prodMk measurable_const)
  have hr_meas : Measurable fun θ : Set.Ioo (0 : ℝ) 1 ↦
      ENNReal.ofReal ((∏ i : Fin n, coinJointPMF θ (k' i)) / Z) :=
    ENNReal.measurable_ofReal.comp (hp_meas.div measurable_const)
  rw [samplePosterior_coin_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul hr_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ θ : Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal ((∏ i : Fin n, coinJointPMF θ (k' i)) / Z)).toReal •
        ((θ : ℝ) ^ r * (1 - (θ : ℝ)) ^ s) ∂coinUniformPrior =
      (1 / Z) * ∫ θ : Set.Ioo (0 : ℝ) 1,
        (θ : ℝ) ^ (a + r) * (1 - (θ : ℝ)) ^ (b + s) ∂coinUniformPrior := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hnn : 0 ≤ (∏ i : Fin n, coinJointPMF θ (k' i)) / Z :=
      div_nonneg (Finset.prod_nonneg fun i _ ↦ coinJointPMF_nonneg θ (k' i)) hZ_pos.le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, prod_coinJointPMF_eq]
    dsimp only [a, b]
    rw [pow_add, pow_add]
    ring
  rw [hcongr, integral_coinUniformPrior_coe (fun u ↦ u ^ (a + r) * (1 - u) ^ (b + s)),
    integral_pow_mul_one_sub_pow_Ioo (a + r) (b + s)]
  have htot : a + r + (b + s) + 1 = 2 * n + 3 := by omega
  rw [htot, hZ_eq, one_div_mul_eq_div]

/-- Exact Beta-Binomial posterior predictive conditional probability mass function for **every**
sample size $n \in \mathbb{N}$, **every** sample $k' : \mathrm{Fin}\,n \to \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$, and **every** $(k_1, k_2) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
theorem coin_posteriorPredictive_condPMF_eq (n : ℕ) (k' : Fin n → Fin 2 × Fin 2)
    (k₁ k₂ : Fin 2) :
    (∫ θ, coinJointPMF θ (k₁, k₂) ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k')) /
      (∑ t : Fin 2, ∫ θ, coinJointPMF θ (k₁, t)
        ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k')) =
      coinRepairedEstimator n k' k₁ k₂ := by
  let a := 2 * n - countPlusZero n k' - 2 * countZeroOne n k'
  let b := countPlusZero n k' + 2 * countZeroOne n k'
  have hle := countPlusZero_add_two_mul_countZeroOne_le n k'
  have ha_real : (a : ℝ) =
      2 * (n : ℝ) - (countPlusZero n k' : ℝ) - 2 * (countZeroOne n k' : ℝ) := by
    have h1 : countPlusZero n k' ≤ 2 * n := by omega
    have h2 : 2 * countZeroOne n k' ≤ 2 * n - countPlusZero n k' := by omega
    dsimp only [a]; rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
  have hb_real : (b : ℝ) = (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) := by
    dsimp only [b]; push_cast; ring
  have hab_sum : (a : ℝ) + (b : ℝ) = 2 * (n : ℝ) := by linarith
  let Z : ℝ := (a.factorial * b.factorial : ℝ) / ((2 * n + 1).factorial : ℝ)
  have hZ_ne : Z ≠ 0 := div_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr a.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr b.factorial_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hfac2n3 : (((2 * n + 3).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n3_pos : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have h11 : ∫ θ, ((θ : ℝ) * (1 - (θ : ℝ)))
      ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k') =
      (((a + 1) * (b + 1) : ℝ) * (a.factorial * b.factorial : ℝ) /
        ((2 * n + 3).factorial : ℝ)) / Z := by
    have hm := integral_samplePosterior_coin_monomial n k' 1 1 rfl
    simp only [pow_one] at hm
    rw [hm, Nat.factorial_succ a, Nat.factorial_succ b]
    dsimp only [a, b, Z]; push_cast; ring_nf
  have h02 : ∫ θ, (1 - (θ : ℝ)) ^ 2
      ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k') =
      (((b + 2) * (b + 1) : ℝ) * (a.factorial * b.factorial : ℝ) /
        ((2 * n + 3).factorial : ℝ)) / Z := by
    have hm := integral_samplePosterior_coin_monomial n k' 0 2 rfl
    simp only [pow_zero, one_mul] at hm
    rw [hm, show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ (b + 1), Nat.factorial_succ b]
    dsimp only [a, b, Z]; push_cast; ring_nf
  have h20 : ∫ θ, (θ : ℝ) ^ 2
      ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k') =
      (((a + 2) * (a + 1) : ℝ) * (a.factorial * b.factorial : ℝ) /
        ((2 * n + 3).factorial : ℝ)) / Z := by
    have hm := integral_samplePosterior_coin_monomial n k' 2 0 rfl
    simp only [pow_zero, mul_one] at hm
    rw [hm, show a + 2 = (a + 1) + 1 by omega, Nat.factorial_succ (a + 1), Nat.factorial_succ a]
    dsimp only [a, b, Z]; push_cast; ring_nf
  have hab_ne : (a.factorial * b.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr a.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr b.factorial_ne_zero)
  have hb1_ne : ((b : ℝ) + 1) ≠ 0 := by positivity
  have ha1_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
  fin_cases k₁ <;> fin_cases k₂
  · simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, coinJointPMF_zero_zero,
      coinJointPMF_zero_one, coinRepairedEstimator_zero_zero]
    rw [h11, h02, ← ha_real]
    field_simp; nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, Fin.isValue, coinJointPMF_zero_zero,
      coinJointPMF_zero_one, coinRepairedEstimator_zero_one]
    rw [h11, h02, ← hb_real]
    field_simp; nlinarith
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, coinJointPMF_one_zero,
      coinJointPMF_one_one, coinRepairedEstimator_one_zero]
    rw [h11, h20, ← hb_real]
    field_simp; nlinarith
  · simp only [Fin.mk_one, Fin.sum_univ_two, Fin.isValue, coinJointPMF_one_zero,
      coinJointPMF_one_one, coinRepairedEstimator_one_one]
    rw [h11, h20, ← ha_real]
    field_simp; nlinarith

/-- Counting-measure integral form of `coin_posteriorPredictive_condPMF_eq`, expressing the
marginal denominator as $\int_{\mathrm{Fin}\,2} \dots\,\mathrm{d}\mathrm{count}(t)$. -/
theorem coin_posteriorPredictive_condDensity_count_eq (n : ℕ) (k' : Fin n → Fin 2 × Fin 2)
    (k₁ k₂ : Fin 2) :
    (∫ θ, coinJointPMF θ (k₁, k₂) ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k')) /
      (∫ t, (∫ θ, coinJointPMF θ (k₁, t)
        ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k'))
        ∂(Measure.count : Measure (Fin 2))) =
      coinRepairedEstimator n k' k₁ k₂ := by
  have hcount : ∫ t, (∫ θ, coinJointPMF θ (k₁, t)
      ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k'))
      ∂(Measure.count : Measure (Fin 2)) =
      ∑ t : Fin 2, ∫ θ, coinJointPMF θ (k₁, t)
        ∂(samplePosterior (Fin n) coinUniformPrior coinKernel k') := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [hcount]
  exact coin_posteriorPredictive_condPMF_eq n k' k₁ k₂

/-- Four-branch rational expression displayed in the source text for the posterior predictive
conditional probability mass function of the coin-tossing model. -/
noncomputable def coinPaperDisplayedFormula (n : ℕ) (k' : Fin n → Fin 2 × Fin 2)
    (k₁ k₂ : Fin 2) : ℝ :=
  if k₁ = 0 then
    if k₂ = 0 then
      (2 * (n : ℝ) + 2) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 3)
    else
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 1) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 3)
  else
    if k₂ = 0 then
      (2 * (n : ℝ) + 3) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 4)
    else
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 1) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 4)

@[simp, grind =] theorem coinPaperDisplayedFormula_zero_zero (n : ℕ)
    (k' : Fin n → Fin 2 × Fin 2) :
    coinPaperDisplayedFormula n k' 0 0 =
      (2 * (n : ℝ) + 2) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 3) := rfl

@[simp, grind =] theorem coinPaperDisplayedFormula_zero_one (n : ℕ)
    (k' : Fin n → Fin 2 × Fin 2) :
    coinPaperDisplayedFormula n k' 0 1 =
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 1) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 3) := by
  simp [coinPaperDisplayedFormula]

@[simp, grind =] theorem coinPaperDisplayedFormula_one_zero (n : ℕ)
    (k' : Fin n → Fin 2 × Fin 2) :
    coinPaperDisplayedFormula n k' 1 0 =
      (2 * (n : ℝ) + 3) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 4) := by
  simp [coinPaperDisplayedFormula]

@[simp, grind =] theorem coinPaperDisplayedFormula_one_one (n : ℕ)
    (k' : Fin n → Fin 2 × Fin 2) :
    coinPaperDisplayedFormula n k' 1 1 =
      ((countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 1) /
        (2 * (n : ℝ) + (countPlusZero n k' : ℝ) + 2 * (countZeroOne n k' : ℝ) + 4) := by
  simp [coinPaperDisplayedFormula]

/-- Concrete counterexample at $n = 1$, $k' = ((0, 0))$, and $(k_1, k_2) = (0, 0)$: the exact
posterior predictive conditional probability mass function equals $2 / 5$, whereas
`coinPaperDisplayedFormula` evaluates to $2 / 3 \ne 2 / 5$. -/
theorem coin_counterexample_zero_zero :
    let k' : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
    (∫ θ, coinJointPMF θ (0, 0) ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) /
        (∑ t : Fin 2, ∫ θ, coinJointPMF θ (0, t)
          ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) = 2 / 5 ∧
      coinPaperDisplayedFormula 1 k' 0 0 = 2 / 3 ∧
      (∫ θ, coinJointPMF θ (0, 0) ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) /
        (∑ t : Fin 2, ∫ θ, coinJointPMF θ (0, t)
          ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) ≠
        coinPaperDisplayedFormula 1 k' 0 0 := by
  intro k'
  have hc1 : countPlusZero 1 k' = 1 := by decide
  have hc2 : countZeroOne 1 k' = 0 := by decide
  have htrue :
      (∫ θ, coinJointPMF θ (0, 0) ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) /
        (∑ t : Fin 2, ∫ θ, coinJointPMF θ (0, t)
          ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) = 2 / 5 := by
    rw [coin_posteriorPredictive_condPMF_eq, coinRepairedEstimator_zero_zero, hc1, hc2]; norm_num
  have hdisp : coinPaperDisplayedFormula 1 k' 0 0 = 2 / 3 := by
    rw [coinPaperDisplayedFormula_zero_zero, hc1, hc2]; norm_num
  exact ⟨htrue, hdisp, by rw [htrue, hdisp]; norm_num⟩

/-- Concrete counterexample at $n = 1$, $k' = ((0, 0))$, and $(k_1, k_2) = (1, 0)$: the exact
posterior predictive conditional probability mass function equals $2 / 5$, whereas
`coinPaperDisplayedFormula` evaluates to $5 / 7 \ne 2 / 5$. -/
theorem coin_counterexample_one_zero :
    let k' : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
    (∫ θ, coinJointPMF θ (1, 0) ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) /
        (∑ t : Fin 2, ∫ θ, coinJointPMF θ (1, t)
          ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) = 2 / 5 ∧
      coinPaperDisplayedFormula 1 k' 1 0 = 5 / 7 ∧
      (∫ θ, coinJointPMF θ (1, 0) ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) /
        (∑ t : Fin 2, ∫ θ, coinJointPMF θ (1, t)
          ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) ≠
        coinPaperDisplayedFormula 1 k' 1 0 := by
  intro k'
  have hc1 : countPlusZero 1 k' = 1 := by decide
  have hc2 : countZeroOne 1 k' = 0 := by decide
  have htrue :
      (∫ θ, coinJointPMF θ (1, 0) ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) /
        (∑ t : Fin 2, ∫ θ, coinJointPMF θ (1, t)
          ∂(samplePosterior (Fin 1) coinUniformPrior coinKernel k')) = 2 / 5 := by
    rw [coin_posteriorPredictive_condPMF_eq, coinRepairedEstimator_one_zero, hc1, hc2]; norm_num
  have hdisp : coinPaperDisplayedFormula 1 k' 1 0 = 5 / 7 := by
    rw [coinPaperDisplayedFormula_one_zero, hc1, hc2]; norm_num
  exact ⟨htrue, hdisp, by rw [htrue, hdisp]; norm_num⟩

end Papers.arxiv_2206_12379
