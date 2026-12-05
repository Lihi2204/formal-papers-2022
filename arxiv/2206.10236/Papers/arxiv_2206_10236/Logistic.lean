module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Mixture representations of noncentral distributions",
arXiv:2206.10236, https://arxiv.org/abs/2206.10236. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.OrderStatistic.RenyiSukhatme
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Mixture Representations in the Logistic Case

This module formalizes the logistic-distribution results from Sections 2.1 and 3.1 of Baringhaus
and Grübel, *Mixture representations of noncentral distributions* (`arXiv:2206.10236v1`). For
$X$ distributed according to the standard logistic law `TauCeti.Probability.logisticMeasure 0 1`
(symmetric about $0$) and $\delta \in \mathbb{R}$ with rescaled parameter
$\theta(\delta) = F(\delta) = e^\delta / (1 + e^\delta) \in (0, 1)$, it establishes:

1. Symmetry of the standard logistic law (`isNegInvariant_logisticMeasure_zero` and
   `cdf_logisticMeasure_zero_symm`) and the basic identities for `logisticTheta`;
2. The discrete mixing law `logisticMixIndexMeasure θ` on $\mathbb{N}$ assigning mass
   $w_\theta(n) = \theta(1 - \theta)^n + (1 - \theta)\theta^n$ to each $n \ge 1$ and $0$ to $0$,
   together with its shifted-geometric mixture decomposition
   `logisticMixIndexMeasure_eq_mixture_geometric`;
3. The geometric series expansion `cdf_abs_add_logistic` for the cumulative distribution function
   of $|X + \delta|$ on $[0, \infty)$;
4. The measure-level harmonic-hypoexponential mixture
   `map_abs_add_logisticMeasure_eq_bind_hypoexponential` and the random-variable distributional
   representations equating $|X + \delta|$ with $\max\{E_1, \dots, E_N\}$ and
   $\sum_{j=1}^N j^{-1} E_j$, and $(X + \delta)^2$ with $\max\{E_1^2, \dots, E_N^2\}$ and
   $\max\{W_1, \dots, W_N\}$ for i.i.d. $\mathrm{Exp}(1)$ variables $E_j$ and
   $\mathrm{Weibull}(1/2, 1)$ variables $W_j$ independent of $N$ (generalizing the paper's
   $\delta \neq 0$ hypothesis to all $\delta \in \mathbb{R}$, since $\theta(0) = 1/2 \in (0, 1)$).

## Main declarations

* `Papers.«arxiv-2206.10236».isNegInvariant_logisticMeasure_zero`,
  `Papers.«arxiv-2206.10236».cdf_logisticMeasure_zero_symm`: negation invariance and CDF
  symmetry $F(x) = 1 - F(-x)$ of `TauCeti.Probability.logisticMeasure 0 1`.
* `Papers.«arxiv-2206.10236».logisticTheta`,
  `Papers.«arxiv-2206.10236».logisticTheta_mem_Ioo`,
  `Papers.«arxiv-2206.10236».logisticTheta_eq_div`,
  `Papers.«arxiv-2206.10236».one_sub_logisticTheta`: the rescaled parameter
  $\theta(\delta) = \mathrm{sigmoid}(\delta) = e^\delta / (1 + e^\delta) \in (0, 1)$.
* `Papers.«arxiv-2206.10236».logisticMixWeight`,
  `Papers.«arxiv-2206.10236».hasSum_logisticMixWeight`,
  `Papers.«arxiv-2206.10236».logisticMixIndexMeasure`,
  `Papers.«arxiv-2206.10236».isProbabilityMeasure_logisticMixIndexMeasure`,
  `Papers.«arxiv-2206.10236».logisticMixIndexMeasure_real_singleton`,
  `Papers.«arxiv-2206.10236».ae_pos_of_hasLaw_logisticMixIndexMeasure`,
  `Papers.«arxiv-2206.10236».logisticMixIndexMeasure_eq_mixture_geometric`: the mixing
  weights, probability measure on $\mathbb{N}$, almost-sure positivity $1 \le N$, and mixture
  decomposition into shifted geometric laws.
* `Papers.«arxiv-2206.10236».cdf_abs_add_logistic_of_neg`,
  `Papers.«arxiv-2206.10236».cdf_abs_add_logistic`: the cumulative distribution function
  and series expansion of $|X + \delta|$.
* `Papers.«arxiv-2206.10236».map_abs_add_logisticMeasure_eq_bind_hypoexponential`,
  `Papers.«arxiv-2206.10236».identDistrib_abs_add_max_exp`,
  `Papers.«arxiv-2206.10236».identDistrib_abs_add_max_exp_of_one_le`,
  `Papers.«arxiv-2206.10236».identDistrib_abs_add_logistic_sum`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_logistic_max_sq`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_logistic_max_sq_of_one_le`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_logistic_max_weibull`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_logistic_max_weibull_of_one_le`:
  measure-level and random-variable mixture representations for $|X + \delta|$ and
  $(X + \delta)^2$.

## Source correspondence

* `main.tex` (`arXiv:2206.10236v1`):
  - Section 2.1 (`\label{eq:logDF}`, line 152, `\label{eq:delta_to_theta}`):
    `isNegInvariant_logisticMeasure_zero`, `cdf_logisticMeasure_zero_symm`, `logisticTheta`,
    `logisticTheta_mem_Ioo`, `logisticTheta_eq_div`, `one_sub_logisticTheta`.
  - Section 2.1 (`\label{eq:sumlog}`, Remark 2(a)): `logisticMixWeight`,
    `hasSum_logisticMixWeight`, `logisticMixIndexMeasure`,
    `isProbabilityMeasure_logisticMixIndexMeasure`, `logisticMixIndexMeasure_real_singleton`,
    `logisticMixIndexMeasure_eq_mixture_geometric`.
  - Section 2.1 (`\label{thm:logistic}`, `\label{eq:reprlog1}`, `\label{eq:reprlog2}`,
    Remark 2(b) `\label{eq:max2}`): `identDistrib_abs_add_logistic_sum`,
    `identDistrib_sq_add_logistic_max_sq`, `identDistrib_sq_add_logistic_max_sq_of_one_le`,
    `identDistrib_sq_add_logistic_max_weibull`,
    `identDistrib_sq_add_logistic_max_weibull_of_one_le`.
  - Section 3.1 (`\label{eq:logis}`, `\label{eq:logis2}`): `cdf_abs_add_logistic_of_neg`,
    `cdf_abs_add_logistic`, `map_abs_add_logisticMeasure_eq_bind_hypoexponential`,
    `identDistrib_abs_add_max_exp`, `identDistrib_abs_add_max_exp_of_one_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10236

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### 1. Standard logistic symmetry and rescaled parameter -/

/-- The standard logistic law `TauCeti.Probability.logisticMeasure 0 1` is invariant under negation
($F(x) = 1 - F(-x)$). -/
local instance isNegInvariant_logisticMeasure_zero :
    Measure.IsNegInvariant (TauCeti.Probability.logisticMeasure 0 1) := by
  refine ⟨?_⟩
  rw [Measure.neg_def]
  simpa using TauCeti.Probability.map_affine_logisticMeasure 0 1 (a := 0) (b := -1) (by norm_num)

/-- Symmetry of the standard logistic cumulative distribution function: $F(x) = 1 - F(-x)$. -/
theorem cdf_logisticMeasure_zero_symm (x : ℝ) :
    cdf (TauCeti.Probability.logisticMeasure 0 1) x =
      1 - cdf (TauCeti.Probability.logisticMeasure 0 1) (-x) := by
  rw [TauCeti.Probability.cdf_logisticMeasure_eq one_pos,
    TauCeti.Probability.cdf_logisticMeasure_eq one_pos, sub_zero, div_one, sub_zero, div_one,
    Real.sigmoid_neg]
  ring

/-- The rescaled parameter $\theta(\delta) = F(\delta) = (1 + e^{-\delta})^{-1}$ for the standard
logistic cumulative distribution function $F$. -/
def logisticTheta (δ : ℝ) : ℝ :=
  Real.sigmoid δ

/-- Unfolding equation for `logisticTheta`. -/
theorem logisticTheta_def (δ : ℝ) : logisticTheta δ = Real.sigmoid δ := by
  rw [logisticTheta]

/-- The rescaled parameter $\theta(\delta)$ lies strictly in $(0, 1)$ for every
$\delta \in \mathbb{R}$. -/
theorem logisticTheta_mem_Ioo (δ : ℝ) : logisticTheta δ ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos δ, Real.sigmoid_lt_one δ⟩

/-- Exponential-ratio formula $\theta(\delta) = \frac{e^\delta}{1 + e^\delta}$. -/
theorem logisticTheta_eq_div (δ : ℝ) :
    logisticTheta δ = Real.exp δ / (1 + Real.exp δ) := by
  rw [logisticTheta_def, Real.sigmoid_def, Real.exp_neg]
  have hexp : 0 < Real.exp δ := Real.exp_pos δ
  field_simp
  ring

/-- Complementary identity $1 - \theta(\delta) = (1 + e^\delta)^{-1}$. -/
theorem one_sub_logisticTheta (δ : ℝ) :
    1 - logisticTheta δ = (1 + Real.exp δ)⁻¹ := by
  rw [logisticTheta_def, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]

/-! ### 2. Mixing distribution on `ℕ` -/

/-- Probability mass function of the random mixture index $N$ on $\mathbb{N}$:
$w_\theta(n) = \theta (1 - \theta)^n + (1 - \theta) \theta^n$ for $n \ge 1$, and $0$ at $n = 0$. -/
def logisticMixWeight (θ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else θ * (1 - θ) ^ n + (1 - θ) * θ ^ n

/-- Unfolding equation for `logisticMixWeight`. -/
theorem logisticMixWeight_def (θ : ℝ) (n : ℕ) :
    logisticMixWeight θ n = if n = 0 then 0 else θ * (1 - θ) ^ n + (1 - θ) * θ ^ n := by
  rw [logisticMixWeight]

/-- At $n = 0$, the logistic mixing weight vanishes. -/
@[simp]
theorem logisticMixWeight_zero (θ : ℝ) : logisticMixWeight θ 0 = 0 := by
  rw [logisticMixWeight_def, ite_eq_left rfl]

/-- At $n + 1$, the logistic mixing weight is
$\theta (1 - \theta)^{n + 1} + (1 - \theta) \theta^{n + 1}$. -/
@[simp]
theorem logisticMixWeight_succ (θ : ℝ) (n : ℕ) :
    logisticMixWeight θ (n + 1) = θ * (1 - θ) ^ (n + 1) + (1 - θ) * θ ^ (n + 1) := by
  rw [logisticMixWeight_def, ite_eq_right (Nat.succ_ne_zero n)]

/-- For every positive index $0 < n$, `logisticMixWeight θ n` equals
$\theta (1 - \theta)^n + (1 - \theta) \theta^n$. -/
theorem logisticMixWeight_of_pos {θ : ℝ} {n : ℕ} (hn : 0 < n) :
    logisticMixWeight θ n = θ * (1 - θ) ^ n + (1 - θ) * θ ^ n := by
  rw [logisticMixWeight_def, ite_eq_right hn.ne']

/-- Nonnegativity of `logisticMixWeight θ n` for $\theta \in [0, 1]$. -/
theorem logisticMixWeight_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    0 ≤ logisticMixWeight θ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [logisticMixWeight_succ]
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    positivity

/-- Strict positivity of `logisticMixWeight θ n` for $\theta \in (0, 1)$ and $0 < n$. -/
theorem logisticMixWeight_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {n : ℕ} (hn : 0 < n) :
    0 < logisticMixWeight θ n := by
  rw [logisticMixWeight_of_pos hn]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  positivity

/-- For $\theta \in (0, 1)$, the logistic mixing weights sum to $1$. -/
theorem hasSum_logisticMixWeight {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasSum (logisticMixWeight θ) 1 := by
  have h1 : HasSum (fun n : ℕ ↦ θ * (1 - θ) ^ (n + 1)) (1 - θ) := by
    have hgeom := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hθ1.le) (by linarith)).mul_left
      (θ * (1 - θ))
    have hlim : θ * (1 - θ) * (1 - (1 - θ))⁻¹ = 1 - θ := by
      have hden : 1 - (1 - θ) ≠ 0 := by linarith
      field_simp [hden]
      ring
    rw [hlim] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    rw [pow_succ']
    ring
  have h2 : HasSum (fun n : ℕ ↦ (1 - θ) * θ ^ (n + 1)) θ := by
    have hgeom := (hasSum_geometric_of_lt_one hθ0.le hθ1).mul_left ((1 - θ) * θ)
    have hlim : (1 - θ) * θ * (1 - θ)⁻¹ = θ := by
      have hne : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
      field_simp [hne]
    rw [hlim] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    rw [pow_succ']
    ring
  have hsucc : HasSum (fun n : ℕ ↦ logisticMixWeight θ (n + 1)) 1 := by
    simpa only [logisticMixWeight_succ, sub_add_cancel] using h1.add h2
  rw [← hasSum_nat_add_iff' 1]
  simpa [logisticMixWeight_zero] using hsucc

/-- The discrete mixing measure on $\mathbb{N}$ assigning mass `logisticMixWeight θ n` to `{n}`
(supported on $n \ge 1$). -/
def logisticMixIndexMeasure (θ : ℝ) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (logisticMixWeight θ n) • Measure.dirac n

/-- Unfolding equation for `logisticMixIndexMeasure`. -/
theorem logisticMixIndexMeasure_def (θ : ℝ) :
    logisticMixIndexMeasure θ =
      Measure.sum fun n ↦ ENNReal.ofReal (logisticMixWeight θ n) • Measure.dirac n := by
  rw [logisticMixIndexMeasure]

/-- For $\theta \in (0, 1)$, `logisticMixIndexMeasure θ` is a probability measure on
$\mathbb{N}$. -/
theorem isProbabilityMeasure_logisticMixIndexMeasure {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsProbabilityMeasure (logisticMixIndexMeasure θ) := by
  rw [logisticMixIndexMeasure_def]
  exact (hasSum_logisticMixWeight hθ0 hθ1).isProbabilityMeasure_sum_dirac
    (logisticMixWeight_nonneg hθ0.le hθ1.le)

/-- Singleton mass of `logisticMixIndexMeasure θ` at $n \in \mathbb{N}$. -/
theorem logisticMixIndexMeasure_singleton (θ : ℝ) (n : ℕ) :
    logisticMixIndexMeasure θ {n} = ENNReal.ofReal (logisticMixWeight θ n) := by
  rw [logisticMixIndexMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real singleton mass of `logisticMixIndexMeasure θ` at $n$ for $\theta \in [0, 1]$. -/
theorem logisticMixIndexMeasure_real_singleton {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (logisticMixIndexMeasure θ).real {n} = logisticMixWeight θ n := by
  rw [measureReal_def, logisticMixIndexMeasure_singleton,
    ENNReal.toReal_ofReal (logisticMixWeight_nonneg hθ0 hθ1 n)]

/-- `logisticMixIndexMeasure θ` gives mass zero to `{0}`. -/
@[simp]
theorem logisticMixIndexMeasure_apply_zero (θ : ℝ) :
    logisticMixIndexMeasure θ {0} = 0 := by
  rw [logisticMixIndexMeasure_singleton, logisticMixWeight_zero, ENNReal.ofReal_zero]

/-- A random index $N$ with law `logisticMixIndexMeasure θ` satisfies $1 \le N$ almost surely. -/
theorem ae_pos_of_hasLaw_logisticMixIndexMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {θ : ℝ} (hN : HasLaw N (logisticMixIndexMeasure θ) P) :
    ∀ᵐ ω ∂P, 1 ≤ N ω := by
  rw [ae_iff]
  have hset : {ω | ¬ 1 ≤ N ω} = N ⁻¹' {0} := by
    ext ω
    simp [Nat.one_le_iff_ne_zero]
  rw [hset, ← Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton 0),
    hN.map_eq, logisticMixIndexMeasure_apply_zero]

/-- Mixture decomposition of `logisticMixIndexMeasure θ` into two shifted geometric distributions
with weights $\theta$ and $1 - \theta$ and success parameters $1 - \theta$ and $\theta$
respectively. -/
theorem logisticMixIndexMeasure_eq_mixture_geometric {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    logisticMixIndexMeasure θ =
      ENNReal.ofReal θ •
          ((geometricMeasure ⟨1 - θ, sub_nonneg.mpr hθ1.le, sub_le_self 1 hθ0.le⟩).map (· + 1)) +
        ENNReal.ofReal (1 - θ) •
          ((geometricMeasure ⟨θ, hθ0.le, hθ1.le⟩).map (· + 1)) := by
  apply Measure.ext_of_singleton
  intro n
  set p₁ : unitInterval := ⟨1 - θ, sub_nonneg.mpr hθ1.le, sub_le_self 1 hθ0.le⟩
  set p₂ : unitInterval := ⟨θ, hθ0.le, hθ1.le⟩
  have hp₁ : p₁ ≠ 0 := by
    intro h
    have hval := congrArg Subtype.val h
    dsimp [p₁] at hval
    linarith
  have hp₂ : p₂ ≠ 0 := by
    intro h
    have hval := congrArg Subtype.val h
    dsimp [p₂] at hval
    linarith
  have hmeas : Measurable (fun k : ℕ ↦ k + 1) := Measurable.of_discrete
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply hmeas (measurableSet_singleton n),
    Measure.map_apply hmeas (measurableSet_singleton n)]
  cases n with
  | zero =>
    have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {0} = ∅ := by
      ext k
      simp
    simp [hpre]
  | succ m =>
    have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {m + 1} = {m} := by
      ext k
      simp
    rw [hpre, geometricMeasure_singleton hp₁ m, geometricMeasure_singleton hp₂ m,
      logisticMixIndexMeasure_singleton, logisticMixWeight_succ]
    have hp₁_val : (p₁ : ℝ) = 1 - θ := rfl
    have hp₂_val : (p₂ : ℝ) = θ := rfl
    rw [hp₁_val, hp₂_val]
    have hsub : 1 - (1 - θ) = θ := by ring
    rw [hsub, ← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1.le),
      ← ENNReal.ofReal_add
        (mul_nonneg hθ0.le (mul_nonneg (pow_nonneg hθ0.le m) (sub_nonneg.mpr hθ1.le)))
        (mul_nonneg (sub_nonneg.mpr hθ1.le)
          (mul_nonneg (pow_nonneg (sub_nonneg.mpr hθ1.le) m) hθ0.le))]
    congr 1
    ring

/-! ### 3. Cumulative distribution function of `|X + δ|` -/

private lemma map_abs_add_logisticMeasure_eq (δ : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|) =
      (TauCeti.Probability.logisticMeasure δ 1).map (|·|) := by
  have hshift : (TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ t + δ) =
      TauCeti.Probability.logisticMeasure δ 1 := by
    have hfn : (fun t : ℝ ↦ t + δ) = (fun t : ℝ ↦ δ + 1 * t) := by
      funext t
      ring
    rw [hfn, TauCeti.Probability.map_affine_logisticMeasure 0 1 (a := δ) (b := 1) one_ne_zero]
    simp
  rw [← hshift, Measure.map_map continuous_abs.measurable (by fun_prop)]
  rfl

/-- For $x < 0$, the cumulative distribution function of $|X + \delta|$ vanishes. -/
theorem cdf_abs_add_logistic_of_neg (δ : ℝ) {x : ℝ} (hx : x < 0) :
    cdf ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) x = 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure δ 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure one_pos δ
  rw [map_abs_add_logisticMeasure_eq]
  exact Measure.cdf_map_abs_of_neg (TauCeti.Probability.logisticMeasure δ 1) hx

/-- Series expansion of the cumulative distribution function of $|X + \delta|$ for
$X \sim \mathrm{Logistic}(0, 1)$ at any $x \ge 0$:
$$F_\delta(x) = \sum_{n=1}^\infty \bigl(\theta(1 - \theta)^n + (1 - \theta)\theta^n\bigr)
(1 - e^{-x})^n.$$ -/
theorem cdf_abs_add_logistic (δ x : ℝ) (hx : 0 ≤ x) :
    HasSum
      (fun n : ℕ ↦ logisticMixWeight (logisticTheta δ) (n + 1) * (1 - Real.exp (-x)) ^ (n + 1))
      (cdf ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) x) := by
  let μδ := TauCeti.Probability.logisticMeasure δ 1
  let _ : IsProbabilityMeasure μδ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure one_pos δ
  have hnoatom : μδ {-x} = 0 := by
    rw [show μδ = volume.withDensity (TauCeti.Probability.logisticPDF δ 1) from
      TauCeti.Probability.logisticMeasure_eq_withDensity δ 1]
    have hsing : NullSingletonClass (volume.withDensity (TauCeti.Probability.logisticPDF δ 1)) := by
      infer_instance
    exact hsing.measure_singleton (-x)
  have hcdf_eq :
      cdf ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) x =
        (1 + Real.exp (-x + δ))⁻¹ - (1 + Real.exp (x + δ))⁻¹ := by
    rw [map_abs_add_logisticMeasure_eq, Measure.cdf_map_abs_of_nonneg μδ hx,
      measureReal_congr (Iio_ae_eq_Iic' hnoatom), ← cdf_eq_real,
      TauCeti.Probability.cdf_logisticMeasure_eq one_pos δ x,
      TauCeti.Probability.cdf_logisticMeasure_eq one_pos δ (-x)]
    simp only [div_one, Real.sigmoid_def]
    have h1 : -(-x - δ) = x + δ := by ring
    have h2 : -(x - δ) = -x + δ := by ring
    rw [h1, h2]
  rw [hcdf_eq]
  set θ := logisticTheta δ
  set r := 1 - Real.exp (-x)
  have hθ_mem := logisticTheta_mem_Ioo δ
  have hθ0 : 0 < θ := hθ_mem.1
  have hθ1 : θ < 1 := hθ_mem.2
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hr1 : r < 1 := sub_lt_self 1 (Real.exp_pos (-x))
  have hθr1 : θ * r < 1 := by nlinarith
  have h1θr1 : (1 - θ) * r < 1 := by nlinarith
  have hθ_eq : θ = Real.exp δ / (1 + Real.exp δ) := logisticTheta_eq_div δ
  have h1θ_eq : 1 - θ = (1 + Real.exp δ)⁻¹ := one_sub_logisticTheta δ
  have hs1 : HasSum (fun n : ℕ ↦ (1 - θ) * θ ^ (n + 1) * r ^ (n + 1))
      ((1 + Real.exp (-x + δ))⁻¹ - (1 - θ)) := by
    have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg hθ0.le hr0) hθr1).mul_left
      ((1 - θ) * θ * r)
    have hlim : (1 - θ) * θ * r * (1 - θ * r)⁻¹ = (1 + Real.exp (-x + δ))⁻¹ - (1 - θ) := by
      have hexp_d : 0 < Real.exp δ := Real.exp_pos δ
      have hexp_x : 0 < Real.exp x := Real.exp_pos x
      have hsum_ed : 0 < 1 + Real.exp δ := by positivity
      have hsum_exd : 0 < 1 + Real.exp (-x + δ) := by positivity
      have hfrac : 1 - θ * r = (1 + Real.exp (-x + δ)) / (1 + Real.exp δ) := by
        rw [hθ_eq]
        dsimp [r]
        rw [Real.exp_add, Real.exp_neg]
        field_simp [hexp_x.ne', hsum_ed.ne']
        ring
      rw [hfrac, inv_div, h1θ_eq, hθ_eq]
      dsimp [r]
      rw [Real.exp_add, Real.exp_neg]
      field_simp [hexp_x.ne', hsum_ed.ne', hsum_exd.ne']
      ring
    rw [hlim] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    rw [mul_pow, pow_succ']
    ring
  have hs2 : HasSum (fun n : ℕ ↦ θ * (1 - θ) ^ (n + 1) * r ^ (n + 1))
      ((1 - θ) - (1 + Real.exp (x + δ))⁻¹) := by
    have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg h1θ.le hr0) h1θr1).mul_left
      (θ * (1 - θ) * r)
    have hlim : θ * (1 - θ) * r * (1 - (1 - θ) * r)⁻¹ = (1 - θ) - (1 + Real.exp (x + δ))⁻¹ := by
      have hexp_x : 0 < Real.exp x := Real.exp_pos x
      have hexp_d : 0 < Real.exp δ := Real.exp_pos δ
      have hsum_ed : 0 < 1 + Real.exp δ := by positivity
      have hsum_exd : 0 < 1 + Real.exp (x + δ) := by positivity
      have hfrac : 1 - (1 - θ) * r = (1 + Real.exp (x + δ)) / (Real.exp x * (1 + Real.exp δ)) := by
        rw [h1θ_eq]
        dsimp [r]
        rw [Real.exp_neg, Real.exp_add]
        field_simp [hexp_x.ne', hsum_ed.ne']
        ring
      rw [hfrac, inv_div, h1θ_eq, hθ_eq]
      dsimp [r]
      rw [Real.exp_neg, Real.exp_add]
      field_simp [hexp_x.ne', hsum_ed.ne', hsum_exd.ne']
      ring
    rw [hlim] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    rw [mul_pow, pow_succ']
    ring
  have hsum := hs2.add hs1
  have hlim_eq : ((1 - θ) - (1 + Real.exp (x + δ))⁻¹) + ((1 + Real.exp (-x + δ))⁻¹ - (1 - θ)) =
      (1 + Real.exp (-x + δ))⁻¹ - (1 + Real.exp (x + δ))⁻¹ := by
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [logisticMixWeight_succ]
  ring

/-! ### 4. Mixture and order-statistic representations -/

private lemma measurable_finset_sup' {ι α : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Measurable (f j)) :
    Measurable fun x ↦ s.sup' hs (fun j ↦ f j x) := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have hfn : (fun x ↦ (Finset.cons a t ha).sup' hs (fun j ↦ f j x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun j ↦ f j x)) := by
        funext x
        exact Finset.sup'_cons (f := fun j ↦ f j x) ht
      rw [hfn]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih ht fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private def prefixMaxFun (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) x else 0

private lemma measurable_prefixMaxFun : Measurable (Function.uncurry prefixMaxFun) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  dsimp [Function.uncurry, prefixMaxFun]
  split_ifs with hn
  · exact measurable_finset_sup' (Finset.nonempty_Icc.mpr hn) (fun j (x : ℕ → ℝ) ↦ x j)
      fun j _ ↦ measurable_pi_apply j
  · exact measurable_const

private lemma measurable_prefixWeightedSum :
    Measurable (fun z : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.Icc 1 z.1, (j : ℝ)⁻¹ * z.2 j) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  dsimp
  exact Finset.measurable_sum (Finset.Icc 1 n) fun (j : ℕ) _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma finset_sup'_sq_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) :
    (s.sup' hs f) ^ 2 = s.sup' hs (fun j ↦ f j ^ 2) := by
  apply le_antisymm
  · obtain ⟨j₀, hj₀, hmax⟩ := s.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (f := fun j ↦ f j ^ 2) hj₀
  · rw [Finset.sup'_le_iff]
    intro j hj
    exact pow_le_pow_left₀ (hf j hj) (Finset.le_sup' (f := f) hj) 2

private lemma hasLaw_comp_pair_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Measure ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {Z : ℕ → Ω → ℝ} {G : ℕ → (ℕ → ℝ) → ℝ}
    (hN : HasLaw N ρ P)
    (hZ : ∀ j, HasLaw (Z j) μ P)
    (hZ_indep : iIndepFun Z P)
    (hNZ : IndepFun N (fun ω j ↦ Z j ω) P)
    (hG : Measurable (Function.uncurry G)) :
    HasLaw (fun ω ↦ G (N ω) (fun j ↦ Z j ω))
      (ρ.bind fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ μ).map (G n)) P := by
  let _ : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let _ : IsProbabilityMeasure ρ := hN.isProbabilityMeasure_iff.mp inferInstance
  have hseq : AEMeasurable (fun ω j ↦ Z j ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hZ j).aemeasurable
  have hpair : HasLaw (fun ω ↦ (N ω, fun j ↦ Z j ω))
      (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) P :=
    hNZ.hasLaw_prod hN (hZ_indep.hasLaw_infinitePi hZ hseq)
  have hcomp := (hasLaw_map hG.aemeasurable).fun_comp hpair
  refine ⟨hcomp.aemeasurable, hcomp.map_eq.trans ?_⟩
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
    hG.aemeasurable]
  refine Measure.bind_congr_right (ae_of_all _ fun n ↦ ?_)
  exact Measure.map_map hG measurable_prodMk_left

private lemma map_prefixMaxFun_infinitePi_expMeasure {n : ℕ} (hn : 1 ≤ n) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (prefixMaxFun n) =
      TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * 1)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hind : iIndepFun (fun (j : ℕ) (x : ℕ → ℝ) ↦ x j)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hinj : Function.Injective (fun j : Fin n ↦ (j : ℕ) + 1) :=
    fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hind_fin : iIndepFun (fun (j : Fin n) (x : ℕ → ℝ) ↦ x ((j : ℕ) + 1))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    hind.precomp hinj
  have hlaw_fin : ∀ j : Fin n,
      HasLaw (fun x : ℕ → ℝ ↦ x ((j : ℕ) + 1)) (expMeasure 1)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) ((j : ℕ) + 1)).hasLaw
  have hpi : HasLaw (fun (x : ℕ → ℝ) (j : Fin n) ↦ x ((j : ℕ) + 1))
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    hind_fin.hasLaw_pi hlaw_fin
  have hsup_eq : prefixMaxFun n =
      (fun x : Fin n → ℝ ↦ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x) ∘
        (fun x j ↦ x ((j : ℕ) + 1)) := by
    funext x
    dsimp [prefixMaxFun]
    rw [dite_eq_left hn]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hle := Finset.le_sup' (f := fun j : Fin n ↦ x ((j : ℕ) + 1))
        (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin n))
      dsimp only at hle
      rwa [Nat.sub_add_cancel hk.1] at hle
    · rw [Finset.sup'_le_iff]
      intro j _
      exact Finset.le_sup' (f := x)
        (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 (j : ℕ), Nat.succ_le_of_lt j.isLt⟩)
  have hmeas_fin : Measurable (fun x : Fin n → ℝ ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x) :=
    measurable_finset_sup' _ (fun j (x : Fin n → ℝ) ↦ x j) fun j _ ↦ measurable_pi_apply j
  rw [hsup_eq, ← map_sup'_pi_expMeasure_eq_hypoexponentialMeasure hn one_pos]
  exact ((hasLaw_map hmeas_fin.aemeasurable).fun_comp hpi).map_eq

/-- Measure-level mixture representation of $|X + \delta|$ ($X \sim \mathrm{Logistic}(0, 1)$) as
the mixture of harmonic-rate hypoexponential laws with mixing measure
`logisticMixIndexMeasure (logisticTheta δ)`. -/
theorem map_abs_add_logisticMeasure_eq_bind_hypoexponential (δ : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|) =
      (logisticMixIndexMeasure (logisticTheta δ)).bind
        (fun n ↦ TauCeti.Probability.hypoexponentialMeasure
          (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * 1))) := by
  set θ := logisticTheta δ
  have hθ_mem := logisticTheta_mem_Ioo δ
  let ρ := logisticMixIndexMeasure θ
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_logisticMixIndexMeasure hθ_mem.1 hθ_mem.2
  let _ : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure one_pos 0
  let _ : IsProbabilityMeasure ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun t : ℝ ↦ |t + δ|).aemeasurable).mpr inferInstance
  let K : ℕ → Measure ℝ := fun n ↦
    TauCeti.Probability.hypoexponentialMeasure (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * 1))
  have hK_prob : ∀ n, IsProbabilityMeasure (K n) := fun n ↦
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      fun j ↦ mul_pos (Nat.cast_add_one_pos j) one_pos
  let _ : IsProbabilityMeasure (ρ.bind K) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable (ae_of_all _ hK_prob)
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_bind ρ K Measurable.of_discrete.aemeasurable (ae_of_all _ hK_prob)]
  have hint_eq : ∫ n, cdf (K n) x ∂ρ = ∑' n : ℕ, logisticMixWeight θ n * cdf (K n) x := by
    dsimp only [ρ]
    rw [logisticMixIndexMeasure_def, integral_sum_dirac (by simp)]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.toReal_ofReal (logisticMixWeight_nonneg hθ_mem.1.le hθ_mem.2.le n), smul_eq_mul]
  rw [hint_eq]
  have hsum_w := hasSum_logisticMixWeight hθ_mem.1 hθ_mem.2
  have hsummable : Summable fun n : ℕ ↦ logisticMixWeight θ n * cdf (K n) x := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (logisticMixWeight_nonneg hθ_mem.1.le hθ_mem.2.le n) (cdf_nonneg _ _))
      (fun n ↦ mul_le_of_le_one_right (logisticMixWeight_nonneg hθ_mem.1.le hθ_mem.2.le n)
        (cdf_le_one _ _))
      hsum_w.summable
  rw [hsummable.tsum_eq_zero_add, logisticMixWeight_zero, zero_mul, zero_add]
  have hcdf_K : ∀ n : ℕ,
      cdf (K (n + 1)) x = if 0 ≤ x then (1 - Real.exp (-x)) ^ (n + 1) else 0 := fun n ↦ by
    have h := cdf_hypoexponentialMeasure_harmonic (Nat.succ_pos n) one_pos x
    simp only [one_mul, neg_mul] at h
    exact h
  simp_rw [hcdf_K]
  by_cases hx : 0 ≤ x
  · simp_rw [ite_eq_left hx]
    exact (cdf_abs_add_logistic δ x hx).tsum_eq.symm
  · simp_rw [ite_eq_right hx]
    rw [cdf_abs_add_logistic_of_neg δ (not_le.mp hx)]
    simp

/-- Intermediate random-maximum representation of $|X + \delta|$ (`\label{eq:logis2}`, with the
intended maximum $\max(E_1, \dots, E_N)$): if $X \sim \mathrm{Logistic}(0, 1)$, $N$ has law
`logisticMixIndexMeasure (logisticTheta δ)`, and $(E_j)_{j \in \mathbb{N}}$ are i.i.d.
$\mathrm{Exp}(1)$ variables independent of $N$, then
$|X + \delta| =_{\mathcal{D}} \max\{E_1, \dots, E_N\}$. -/
theorem identDistrib_abs_add_max_exp
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hE : ∀ j : ℕ, HasLaw (E j) (expMeasure 1) P')
    (hE_indep : iIndepFun E P')
    (hNE : IndepFun N (fun ω' j ↦ E j ω') P') :
    IdentDistrib (fun ω ↦ |X ω + δ|)
      (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ E j ω') else 0)
      P P' := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hLHS : HasLaw (fun ω ↦ |X ω + δ|)
      ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) P :=
    (hasLaw_map (by fun_prop : Measurable fun t : ℝ ↦ |t + δ|).aemeasurable).fun_comp hX
  have hRHS := hasLaw_comp_pair_infinitePi hN hE hE_indep hNE measurable_prefixMaxFun
  have hae : ∀ᵐ n ∂logisticMixIndexMeasure (logisticTheta δ), 1 ≤ n := by
    rw [ae_iff]
    have hset : {n : ℕ | ¬ 1 ≤ n} = {0} := by
      ext n
      simp [Nat.one_le_iff_ne_zero]
    rw [hset, logisticMixIndexMeasure_apply_zero]
  have hbind : (logisticMixIndexMeasure (logisticTheta δ)).bind
        (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (prefixMaxFun n)) =
      (TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|) := by
    rw [map_abs_add_logisticMeasure_eq_bind_hypoexponential]
    refine Measure.bind_congr_right ?_
    filter_upwards [hae] with n hn
    exact map_prefixMaxFun_infinitePi_expMeasure hn
  rw [hbind] at hRHS
  exact hLHS.identDistrib hRHS

/-- Variant of `identDistrib_abs_add_max_exp` when $N \ge 1$ holds pointwise on the sample space. -/
theorem identDistrib_abs_add_max_exp_of_one_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hNpos : ∀ ω', 1 ≤ N ω')
    (hE : ∀ j : ℕ, HasLaw (E j) (expMeasure 1) P')
    (hE_indep : iIndepFun E P')
    (hNE : IndepFun N (fun ω' j ↦ E j ω') P') :
    IdentDistrib (fun ω ↦ |X ω + δ|)
      (fun ω' ↦ (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr (hNpos ω'))
        (fun j ↦ E j ω')) P P' := by
  have hid := identDistrib_abs_add_max_exp δ hX hN hE hE_indep hNE
  have hfn : (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ E j ω') else 0) =
      fun ω' ↦ (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr (hNpos ω'))
        (fun j ↦ E j ω') := by
    funext ω'
    exact dite_eq_left (hNpos ω')
  rwa [hfn] at hid

/-- First distributional representation of the logistic theorem (`\label{thm:logistic}`,
`\label{eq:reprlog1}`): for $X \sim \mathrm{Logistic}(0, 1)$, $N$ with law
`logisticMixIndexMeasure (logisticTheta δ)`, and i.i.d. $\mathrm{Exp}(1)$ variables
$(E_j)_{j \in \mathbb{N}}$ independent of $N$,
$$|X + \delta| =_{\mathcal{D}} \sum_{j=1}^N \frac{1}{j} E_j.$$ -/
theorem identDistrib_abs_add_logistic_sum
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hE : ∀ j : ℕ, HasLaw (E j) (expMeasure 1) P')
    (hE_indep : iIndepFun E P')
    (hNE : IndepFun N (fun ω' j ↦ E j ω') P') :
    IdentDistrib (fun ω ↦ |X ω + δ|)
      (fun ω' ↦ ∑ j ∈ Finset.Icc 1 (N ω'), (j : ℝ)⁻¹ * E j ω') P P' := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hRHS := hasLaw_comp_pair_infinitePi (G := fun n x ↦ ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ * x j)
    hN hE hE_indep hNE measurable_prefixWeightedSum
  have hae : ∀ᵐ n ∂logisticMixIndexMeasure (logisticTheta δ), 1 ≤ n := by
    rw [ae_iff]
    have hset : {n : ℕ | ¬ 1 ≤ n} = {0} := by
      ext n
      simp [Nat.one_le_iff_ne_zero]
    rw [hset, logisticMixIndexMeasure_apply_zero]
  have hind_pi : iIndepFun (fun (j : ℕ) (x : ℕ → ℝ) ↦ x j)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hlaw_pi : ∀ j : ℕ, HasLaw (fun x : ℕ → ℝ ↦ x j) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
  have hbind : (logisticMixIndexMeasure (logisticTheta δ)).bind
        (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
          (fun x ↦ ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ * x j)) =
      (TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|) := by
    rw [map_abs_add_logisticMeasure_eq_bind_hypoexponential]
    refine Measure.bind_congr_right ?_
    filter_upwards [hae] with n hn
    have hrs := identDistrib_sup'_Icc_weightedSum_expMeasure hn one_pos hind_pi hlaw_pi
    rw [← map_prefixMaxFun_infinitePi_expMeasure hn]
    have hpre : (fun x : ℕ → ℝ ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) x) =
        prefixMaxFun n := by
      funext x
      simp [prefixMaxFun, hn]
    rw [← hrs.map_eq, hpre]
  rw [hbind] at hRHS
  have hLHS : HasLaw (fun ω ↦ |X ω + δ|)
      ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) P :=
    (hasLaw_map (by fun_prop : Measurable fun t : ℝ ↦ |t + δ|).aemeasurable).fun_comp hX
  exact hLHS.identDistrib hRHS

/-- Second distributional representation of the logistic theorem (`\label{thm:logistic}`,
`\label{eq:reprlog2}`): for $X \sim \mathrm{Logistic}(0, 1)$, $N$ with law
`logisticMixIndexMeasure (logisticTheta δ)`, and i.i.d. $\mathrm{Exp}(1)$ variables
$(E_j)_{j \in \mathbb{N}}$ independent of $N$,
$$(X + \delta)^2 =_{\mathcal{D}} \max\{E_1^2, E_2^2, \dots, E_N^2\}.$$ -/
theorem identDistrib_sq_add_logistic_max_sq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hE : ∀ j : ℕ, HasLaw (E j) (expMeasure 1) P')
    (hE_indep : iIndepFun E P')
    (hNE : IndepFun N (fun ω' j ↦ E j ω') P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2)
      (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ E j ω' ^ 2) else 0)
      P P' := by
  have hmax_sq := (identDistrib_abs_add_max_exp δ hX hN hE hE_indep hNE).sq
  have hLHS : (fun ω ↦ |X ω + δ| ^ 2) = fun ω ↦ (X ω + δ) ^ 2 := by
    funext ω
    exact sq_abs (X ω + δ)
  rw [hLHS] at hmax_sq
  have hae_pos : ∀ᵐ ω' ∂P', ∀ j : ℕ, 0 ≤ E j ω' :=
    ae_all_iff.mpr fun j ↦
      (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE j)).mono fun _ h ↦ h.le
  have hae_eq : (fun ω' ↦ (if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ E j ω') else 0) ^ 2) =ᵐ[P']
      (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ E j ω' ^ 2) else 0) := by
    filter_upwards [hae_pos] with ω' hpos
    by_cases h : 1 ≤ N ω'
    · simp only [dite_eq_left h]
      exact finset_sup'_sq_of_nonneg (Finset.nonempty_Icc.mpr h) fun j _ ↦ hpos j
    · simp [dite_eq_right h]
  exact hmax_sq.trans (IdentDistrib.of_ae_eq hmax_sq.aemeasurable_snd hae_eq)

/-- Variant of `identDistrib_sq_add_logistic_max_sq` when $N \ge 1$ holds pointwise on the sample
space. -/
theorem identDistrib_sq_add_logistic_max_sq_of_one_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hNpos : ∀ ω', 1 ≤ N ω')
    (hE : ∀ j : ℕ, HasLaw (E j) (expMeasure 1) P')
    (hE_indep : iIndepFun E P')
    (hNE : IndepFun N (fun ω' j ↦ E j ω') P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2)
      (fun ω' ↦ (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr (hNpos ω'))
        (fun j ↦ E j ω' ^ 2)) P P' := by
  have hid := identDistrib_sq_add_logistic_max_sq δ hX hN hE hE_indep hNE
  have hfn : (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ E j ω' ^ 2) else 0) =
      fun ω' ↦ (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr (hNpos ω'))
        (fun j ↦ E j ω' ^ 2) := by
    funext ω'
    exact dite_eq_left (hNpos ω')
  rwa [hfn] at hid

/-- Weibull random-maximum representation (Remark 2(b), `\label{eq:max2}`): for
$X \sim \mathrm{Logistic}(0, 1)$, $N$ with law `logisticMixIndexMeasure (logisticTheta δ)`, and
i.i.d. $\mathrm{Weibull}(1/2, 1)$ variables $(W_j)_{j \in \mathbb{N}}$ independent of $N$,
$$(X + \delta)^2 =_{\mathcal{D}} \max\{W_1, W_2, \dots, W_N\}.$$ -/
theorem identDistrib_sq_add_logistic_max_weibull
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {W : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hW : ∀ j : ℕ, HasLaw (W j) (TauCeti.Probability.weibullMeasure (1 / 2) 1) P')
    (hW_indep : iIndepFun W P')
    (hNW : IndepFun N (fun ω' j ↦ W j ω') P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2)
      (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ W j ω') else 0)
      P P' := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure (1 / 2) 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  let _ : IsProbabilityMeasure (logisticMixIndexMeasure (logisticTheta δ)) :=
    isProbabilityMeasure_logisticMixIndexMeasure
      (logisticTheta_mem_Ioo δ).1 (logisticTheta_mem_Ioo δ).2
  let _ : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure one_pos 0
  have hLHS : HasLaw (fun ω ↦ (X ω + δ) ^ 2)
      (((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)).map (· ^ 2)) P := by
    have h1 : HasLaw (fun ω ↦ |X ω + δ|)
        ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)) P :=
      (hasLaw_map (by fun_prop : Measurable fun t : ℝ ↦ |t + δ|).aemeasurable).fun_comp hX
    have h2 : HasLaw (fun ω ↦ |X ω + δ| ^ 2)
        (((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)).map (· ^ 2)) P :=
      (hasLaw_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2).aemeasurable).fun_comp h1
    refine h2.congr (ae_of_all _ fun ω ↦ ?_)
    exact (sq_abs (X ω + δ)).symm
  have hRHS := hasLaw_comp_pair_infinitePi hN hW hW_indep hNW measurable_prefixMaxFun
  have hsq_inf :
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (fun (x : ℕ → ℝ) (j : ℕ) ↦ x j ^ 2) =
        Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.weibullMeasure (1 / 2) 1 := by
    have hind : iIndepFun (fun (j : ℕ) (x : ℕ → ℝ) ↦ x j ^ 2)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
      (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id).comp
        (fun _ t ↦ t ^ 2) fun _ ↦ by fun_prop
    have hlaw : ∀ j : ℕ,
        HasLaw (fun x : ℕ → ℝ ↦ x j ^ 2) (TauCeti.Probability.weibullMeasure (1 / 2) 1)
          (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := fun j ↦
      hasLaw_sq_expMeasure_one
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    exact (hind.hasLaw_infinitePi hlaw
      (aemeasurable_pi_iff.2 fun j ↦ (hlaw j).aemeasurable)).map_eq
  have hmeas_sq : Measurable (fun t : ℝ ↦ t ^ 2) := by fun_prop
  have hcomp_eq : ∀ n : ℕ, 1 ≤ n →
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.weibullMeasure (1 / 2) 1).map
          (prefixMaxFun n) =
        ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (prefixMaxFun n)).map (· ^ 2) := by
    intro n hn
    have hmeas_n : Measurable (prefixMaxFun n) :=
      measurable_prefixMaxFun.comp measurable_prodMk_left
    rw [← hsq_inf, Measure.map_map hmeas_n (by fun_prop), Measure.map_map hmeas_sq hmeas_n]
    refine Measure.map_congr ?_
    have hae_pos : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1), ∀ j : ℕ, 0 ≤ x j :=
      ae_all_iff.mpr fun j ↦
        (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw).mono
          fun _ h ↦ h.le
    filter_upwards [hae_pos] with x hx
    simp only [Function.comp_def, prefixMaxFun, dite_eq_left hn]
    exact (finset_sup'_sq_of_nonneg (Finset.nonempty_Icc.mpr hn) fun j _ ↦ hx j).symm
  have hae_N : ∀ᵐ n ∂logisticMixIndexMeasure (logisticTheta δ), 1 ≤ n := by
    rw [ae_iff]
    have hset : {n : ℕ | ¬ 1 ≤ n} = {0} := by
      ext n
      simp [Nat.one_le_iff_ne_zero]
    rw [hset, logisticMixIndexMeasure_apply_zero]
  have hbind : (logisticMixIndexMeasure (logisticTheta δ)).bind
        (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦
          TauCeti.Probability.weibullMeasure (1 / 2) 1).map (prefixMaxFun n)) =
      ((TauCeti.Probability.logisticMeasure 0 1).map (fun t ↦ |t + δ|)).map (· ^ 2) := by
    rw [map_abs_add_logisticMeasure_eq_bind_hypoexponential,
      Measure.map_bind Measurable.of_discrete.aemeasurable hmeas_sq.aemeasurable]
    refine Measure.bind_congr_right ?_
    filter_upwards [hae_N] with n hn
    rw [hcomp_eq n hn, map_prefixMaxFun_infinitePi_expMeasure hn]
  rw [hbind] at hRHS
  exact hLHS.identDistrib hRHS

/-- Variant of `identDistrib_sq_add_logistic_max_weibull` when $N \ge 1$ holds pointwise on the
sample space. -/
theorem identDistrib_sq_add_logistic_max_weibull_of_one_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {N : Ω' → ℕ} {W : ℕ → Ω' → ℝ}
    (hX : HasLaw X (TauCeti.Probability.logisticMeasure 0 1) P)
    (hN : HasLaw N (logisticMixIndexMeasure (logisticTheta δ)) P')
    (hNpos : ∀ ω', 1 ≤ N ω')
    (hW : ∀ j : ℕ, HasLaw (W j) (TauCeti.Probability.weibullMeasure (1 / 2) 1) P')
    (hW_indep : iIndepFun W P')
    (hNW : IndepFun N (fun ω' j ↦ W j ω') P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2)
      (fun ω' ↦ (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr (hNpos ω'))
        (fun j ↦ W j ω')) P P' := by
  have hid := identDistrib_sq_add_logistic_max_weibull δ hX hN hW hW_indep hNW
  have hfn : (fun ω' ↦ if h : 1 ≤ N ω' then
        (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ W j ω') else 0) =
      fun ω' ↦ (Finset.Icc 1 (N ω')).sup' (Finset.nonempty_Icc.mpr (hNpos ω'))
        (fun j ↦ W j ω') := by
    funext ω'
    exact dite_eq_left (hNpos ω')
  rwa [hfn] at hid

end Papers.arxiv_2206_10236
