module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2209_11139.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2209_11139.Properties
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Discrete Counterexamples and Continuous Multivariate True Skewness

This module formalizes Sections 4.2 and 4.3 of Kovchegov, Negrón, Pertel, and Wang
(`arXiv:2209.11139v1`) under standard Lean axioms.

## Main declarations

* **Section 4.2 (Discrete Bernoulli vs. Binomial)**:
  `pThird`, `pMeanDomain_bernoulli_third`, `pMean_bernoulli_third_one`,
  `pMean_bernoulli_third_of_gt_one`, `isTrulyPositivelySkewedOnDomain_bernoulli_third`,
  `bernoulli_conv_self_eq_binomial`, `bernoulli_conv_self_eq_binomial_two`,
  `pMeanDomain_binomial_two_third`, `pMean_binomial_two_third_one`,
  `pMean_binomial_two_third_two`, `not_isTrulyNonnegativelySkewed_binomial_two_third`,
  `not_isTrulyPositivelySkewedOnDomain_binomial_two_third`.
* **Section 4.3 (Multivariate Fréchet $p$-Means & Skew-Normal Distribution)**:
  `multivariatePMeanDomain`, `multivariatePMeanObjective`, `strictConvexOn_norm_sub_rpow`,
  `tendsto_multivariatePMeanObjective_cocompact`,
  `existsUnique_isMinOn_multivariatePMeanObjective`, `multivariatePMean`,
  `multivariatePMean_isUniqueMin`, `multivariatePMean_two`,
  `multivariatePMean_eq_of_isCentralSymmetric`, `multivariatePMeanTangent`,
  `multivariateSkewNormalPDFReal`, `multivariateSkewNormalMeasure`,
  `isProbabilityMeasure_multivariateSkewNormalMeasure`, `multivariateSkewNormalMeasure_zero`,
  `multivariatePMeanDomain_multivariateSkewNormalMeasure`,
  `multivariatePMean_multivariateSkewNormalMeasure_zero`,
  `multivariatePMean_multivariateSkewNormalMeasure_one_collinear`,
  `multivariatePMeanTangent_multivariateSkewNormalMeasure_one_collinear`.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 4.2 (lines 1197–1200): $\mathrm{Bernoulli}(1/3)$ vs. $\mathrm{Binom}(2, 1/3)$.
- Section 4.3 (lines 1228–1276, `\eqref{multivariate nu_p}`, `\eqref{MVSN density}`,
  Figure `\ref{fig: mvsn distribution plots}`): multivariate Fréchet $p$-mean on
  `EuclideanSpace ℝ ι` (specializing at `ι = Fin k`), unit tangent vector $\boldsymbol{\tau}_p$,
  and the multivariate skew-normal distribution.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2209_11139

/-! ### 1. Section 4.2: Bernoulli(1/3) vs. Binomial(2, 1/3) -/

/-- The parameter $1/3$ as an element of `unitInterval`. -/
def pThird : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- Coercion of `pThird` to `ℝ`. -/
@[simp]
theorem coe_pThird : (pThird : ℝ) = 1 / 3 := by rfl

/-- The moment domain of $\mathrm{Bernoulli}(1/3)$ on $\mathbb{R}$ is $[1, \infty)$. -/
theorem pMeanDomain_bernoulli_third :
    pMeanDomain (bernoulliMeasure (1 : ℝ) 0 pThird) = Ici 1 := by
  ext p
  rw [mem_pMeanDomain_iff, mem_Ici]
  exact and_iff_left (integrable_bernoulliMeasure (1 : ℝ) 0 pThird _)

/-- The median ($p = 1$) of $\mathrm{Bernoulli}(1/3)$ is $0$. -/
theorem pMean_bernoulli_third_one :
    pMean (bernoulliMeasure (1 : ℝ) 0 pThird) 1 = 0 := by
  rw [pMean_one]
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real]
  by_cases hx0 : (0 : ℝ) ∈ Iic x
  · by_cases hx1 : (1 : ℝ) ∈ Iic x
    · rw [bernoulliMeasure_real_apply_of_mem_of_mem pThird measurableSet_Iic hx1 hx0]
      exact iff_of_true (by norm_num) (mem_Iic.mp hx0)
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem pThird measurableSet_Iic hx1 hx0]
      exact iff_of_true (by norm_num [coe_pThird]) (mem_Iic.mp hx0)
  · have hx1 : (1 : ℝ) ∉ Iic x := fun h ↦ hx0 (mem_Iic.mpr (by linarith [mem_Iic.mp h]))
    rw [bernoulliMeasure_real_apply_of_notMem_of_notMem pThird measurableSet_Iic hx1 hx0]
    exact iff_of_false (by norm_num) (mem_Iic.not.mp hx0)

/-- Closed-form $p$-mean of $\mathrm{Bernoulli}(1/3)$ for $p > 1$:
$\nu_p = \bigl(1 + 2^{1 / (p - 1)}\bigr)^{-1}$. -/
theorem pMean_bernoulli_third_of_gt_one {p : ℝ} (hp : 1 < p) :
    pMean (bernoulliMeasure (1 : ℝ) 0 pThird) p = 1 / (1 + (2 : ℝ) ^ (1 / (p - 1))) := by
  have hp_dom : p ∈ pMeanDomain (bernoulliMeasure (1 : ℝ) 0 pThird) := by
    rw [pMeanDomain_bernoulli_third, mem_Ici]; exact hp.le
  rw [pMean_eq_iff hp hp_dom, pMeanBalance_def,
    integral_bernoulliMeasure, integral_bernoulliMeasure]
  set c : ℝ := (2 : ℝ) ^ (1 / (p - 1))
  set a : ℝ := 1 / (1 + c)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  have ha_pos : 0 < a := by positivity
  have ha_lt_one : a < 1 := by dsimp [a]; rw [div_lt_one (by linarith)]; linarith
  have h1a : 1 - a = c * a := by dsimp [a]; field_simp [hc_pos.ne']; ring
  have hcp : c ^ (p - 1) = 2 := by
    dsimp [c]
    rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one]
  rw [max_eq_right (sub_nonpos.mpr ha_lt_one.le), sub_zero, max_eq_left ha_pos.le,
    max_eq_left (sub_nonneg.mpr ha_lt_one.le), max_eq_right (by linarith),
    Real.zero_rpow (sub_pos.mpr hp).ne', h1a, Real.mul_rpow hc_pos.le ha_pos.le, hcp]
  simp only [smul_eq_mul, coe_pThird]
  ring

/-- For every $p > 1$, the $p$-mean of $\mathrm{Bernoulli}(1/3)$ is strictly positive. -/
theorem pMean_bernoulli_third_pos {p : ℝ} (hp : 1 < p) :
    0 < pMean (bernoulliMeasure (1 : ℝ) 0 pThird) p := by
  rw [pMean_bernoulli_third_of_gt_one hp]
  positivity

/-- $\mathrm{Bernoulli}(1/3)$ is truly positively skewed on its moment domain $[1, \infty)$:
$p \mapsto \nu_p$ is strictly increasing on $[1, \infty)$. -/
theorem isTrulyPositivelySkewedOnDomain_bernoulli_third :
    IsTrulyPositivelySkewedOnDomain (bernoulliMeasure (1 : ℝ) 0 pThird) := by
  rw [isTrulyPositivelySkewedOnDomain_iff, pMeanDomain_bernoulli_third]
  refine ⟨⟨2, by rw [interior_Ici, mem_Ioi]; norm_num⟩, fun p hp q hq hpq ↦ ?_⟩
  rw [mem_Ici] at hp hq
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [pMean_bernoulli_third_one]
    exact pMean_bernoulli_third_pos hpq
  · have hq1 : 1 < q := hp1.trans hpq
    rw [pMean_bernoulli_third_of_gt_one hp1, pMean_bernoulli_third_of_gt_one hq1]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (one_div_lt_one_div_of_lt (sub_pos.mpr hp1) (sub_lt_sub_right hpq 1))
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- $\mathrm{Bernoulli}(1/3)$ is truly non-negatively skewed. -/
theorem isTrulyNonnegativelySkewed_bernoulli_third :
    IsTrulyNonnegativelySkewed (bernoulliMeasure (1 : ℝ) 0 pThird) :=
  isTrulyNonnegativelySkewed_of_isTrulyPositivelySkewedOnDomain
    isTrulyPositivelySkewedOnDomain_bernoulli_third

/-- The sum (additive convolution) of two independent $\mathrm{Bernoulli}(p)$ laws on $\mathbb{R}$
equals $\mathrm{Binom}(2, p)$ on $\mathbb{R}$. -/
theorem bernoulli_conv_self_eq_binomial (p : unitInterval) :
    bernoulliMeasure (1 : ℝ) 0 p ∗ bernoulliMeasure (1 : ℝ) 0 p = Bin(ℝ, 2, p) := by
  have h := TauCeti.Probability.bernoulliMeasure_convolutionPower_multiples (1 : ℝ) p 2
  rw [Measure.convolutionPower_succ, Measure.convolutionPower_one] at h
  have hhom : ⇑(multiplesHom ℝ (1 : ℝ)) = (Nat.cast : ℕ → ℝ) := by ext n; simp
  rwa [hhom] at h

/-- The convolution of two $\mathrm{Bernoulli}(1/3)$ laws on $\mathbb{R}$ equals
$\mathrm{Binom}(2, 1/3)$ on $\mathbb{R}$. -/
theorem bernoulli_conv_self_eq_binomial_two :
    bernoulliMeasure (1 : ℝ) 0 pThird ∗ bernoulliMeasure (1 : ℝ) 0 pThird = Bin(ℝ, 2, pThird) :=
  bernoulli_conv_self_eq_binomial pThird

/-- The moment domain of $\mathrm{Binom}(2, 1/3)$ on $\mathbb{R}$ is $[1, \infty)$. -/
theorem pMeanDomain_binomial_two_third :
    pMeanDomain Bin(ℝ, 2, pThird) = Ici 1 := by
  ext p
  rw [mem_pMeanDomain_iff, mem_Ici]
  exact and_iff_left (integrable_map_cast_binomial _)

/-- The median ($p = 1$) of $\mathrm{Binom}(2, 1/3)$ is $1$. -/
theorem pMean_binomial_two_third_one :
    pMean Bin(ℝ, 2, pThird) 1 = 1 := by
  rw [pMean_one]
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real,
    map_measureReal_apply .of_discrete measurableSet_Iic]
  rcases lt_or_ge x 1 with hx | hx
  · have hsub : (Nat.cast : ℕ → ℝ) ⁻¹' Iic x ⊆ ({0} : Set ℕ) := fun k hk ↦ by
      have : (k : ℝ) < 1 := (mem_Iic.mp hk).trans_lt hx
      have : k < 1 := by exact_mod_cast this
      simp only [mem_singleton_iff]; omega
    have hle := measureReal_mono (μ := Bin(2, pThird)) hsub
    rw [binomial_real_zero, coe_pThird] at hle
    exact iff_of_false (by linarith) (not_le.mpr hx)
  · have hsub : ({0, 1} : Set ℕ) ⊆ (Nat.cast : ℕ → ℝ) ⁻¹' Iic x := fun k hk ↦ by
      rw [mem_preimage, mem_Iic]
      rcases hk with rfl | rfl
      · simpa using zero_le_one.trans hx
      · exact_mod_cast hx
    have hm := measureReal_mono (μ := Bin(2, pThird)) hsub
    rw [show ({0, 1} : Set ℕ) = {0} ∪ {1} by rfl,
      measureReal_union (by simp) (measurableSet_singleton 1),
      binomial_real_zero, binomial_real_singleton, coe_pThird] at hm
    exact iff_of_true (by norm_num at hm; linarith) hx

/-- The mean ($p = 2$) of $\mathrm{Binom}(2, 1/3)$ is $2/3$. -/
theorem pMean_binomial_two_third_two :
    pMean Bin(ℝ, 2, pThird) 2 = 2 / 3 := by
  rw [pMean_two (integrable_map_cast_binomial _)]
  have h := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, 2, pThird)))
  simpa [coe_pThird] using h.trans (by norm_num [coe_pThird])

/-- $\mathrm{Binom}(2, 1/3)$ fails to be truly non-negatively skewed because
$\nu_2 = 2/3 < 1 = \nu_1$. -/
theorem not_isTrulyNonnegativelySkewed_binomial_two_third :
    ¬ IsTrulyNonnegativelySkewed Bin(ℝ, 2, pThird) := by
  rw [isTrulyNonnegativelySkewed_iff]
  intro hmono
  have h1 : (1 : ℝ) ∈ pMeanDomain Bin(ℝ, 2, pThird) := by
    rw [pMeanDomain_binomial_two_third, mem_Ici]
  have h2 : (2 : ℝ) ∈ pMeanDomain Bin(ℝ, 2, pThird) := by
    rw [pMeanDomain_binomial_two_third, mem_Ici]; norm_num
  have hle := hmono h1 h2 one_le_two
  rw [pMean_binomial_two_third_one, pMean_binomial_two_third_two] at hle
  norm_num at hle

/-- $\mathrm{Binom}(2, 1/3)$ is not truly positively skewed on its moment domain, showing that
sums of independent truly positively skewed discrete random variables need not remain truly
skewed. -/
theorem not_isTrulyPositivelySkewedOnDomain_binomial_two_third :
    ¬ IsTrulyPositivelySkewedOnDomain Bin(ℝ, 2, pThird) := fun h ↦
  not_isTrulyNonnegativelySkewed_binomial_two_third
    (isTrulyNonnegativelySkewed_of_isTrulyPositivelySkewedOnDomain h)

/-! ### 2. Section 4.3: Multivariate Fréchet $p$-Means and Tangent Vector -/

section MultivariatePMean

variable {ι : Type*} [Fintype ι]

/-- The multivariate $p$-mean moment domain
$\{p > 1 : \mathbb{E}[\|X\|^p] < \infty\}$ for a measure on `EuclideanSpace ℝ ι`. -/
def multivariatePMeanDomain (μ : Measure (EuclideanSpace ℝ ι)) : Set ℝ :=
  {p : ℝ | 1 < p ∧ Integrable (fun x ↦ ‖x‖ ^ p) μ}

/-- Defining membership characterization for `multivariatePMeanDomain`. -/
@[simp, grind =]
theorem mem_multivariatePMeanDomain_iff {μ : Measure (EuclideanSpace ℝ ι)} {p : ℝ} :
    p ∈ multivariatePMeanDomain μ ↔ 1 < p ∧ Integrable (fun x ↦ ‖x‖ ^ p) μ := by
  rfl

/-- Downward closure of `multivariatePMeanDomain` in $(1, \infty)$ for finite measures. -/
theorem mem_multivariatePMeanDomain_of_le {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {p q : ℝ} (hq1 : 1 < q) (hqp : q ≤ p) (hp : p ∈ multivariatePMeanDomain μ) :
    q ∈ multivariatePMeanDomain μ := by
  rw [mem_multivariatePMeanDomain_iff] at hp ⊢
  exact ⟨hq1, integrable_norm_rpow_of_le aestronglyMeasurable_id (by linarith) (by linarith) hqp
    hp.2⟩

/-- The Fréchet $p$-mean objective $a \mapsto \int \|x - a\|^p \, d\mu(x)$. -/
def multivariatePMeanObjective (μ : Measure (EuclideanSpace ℝ ι)) (p : ℝ)
    (a : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, ‖x - a‖ ^ p ∂μ

/-- Defining equation for `multivariatePMeanObjective`. -/
theorem multivariatePMeanObjective_def (μ : Measure (EuclideanSpace ℝ ι)) (p : ℝ)
    (a : EuclideanSpace ℝ ι) :
    multivariatePMeanObjective μ p a = ∫ x, ‖x - a‖ ^ p ∂μ := by
  rfl

private lemma add_rpow_le_two_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hle : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hmax : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) hle hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow (by norm_num) hmax
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

private lemma norm_sub_rpow_le {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 ≤ r)
    (x a : E) : ‖x - a‖ ^ r ≤ (2 : ℝ) ^ r * (‖x‖ ^ r + ‖a‖ ^ r) :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x a) hr).trans
    (add_rpow_le_two_rpow (norm_nonneg x) (norm_nonneg a) hr)

private lemma aestronglyMeasurable_norm_sub_rpow {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (a : E) :
    AEStronglyMeasurable (fun x ↦ ‖x - a‖ ^ p) μ :=
  ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
    fun _ ↦ Or.inr hp).measurable.aestronglyMeasurable

/-- Integrability of $x \mapsto \|x - a\|^p$ whenever $p \ge 0$ and
$\int \|x\|^p \, d\mu < \infty$. -/
theorem integrable_norm_sub_rpow {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hpmom : Integrable (fun x ↦ ‖x‖ ^ p) μ)
    (a : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ ‖x - a‖ ^ p) μ := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖a‖ ^ p)) μ :=
    (hpmom.add (integrable_const (‖a‖ ^ p))).const_mul ((2 : ℝ) ^ p)
  refine hdom.mono' (aestronglyMeasurable_norm_sub_rpow hp0 a) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact norm_sub_rpow_le hp0 x a

/-- For every $p > 1$ and $x \in \mathbb{R}^\iota$, $a \mapsto \|x - a\|^p$ is strictly convex. -/
theorem strictConvexOn_norm_sub_rpow {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ ι) :
    StrictConvexOn ℝ univ (fun a ↦ ‖x - a‖ ^ p) := by
  refine ⟨convex_univ, fun a _ b _ hab u v hu hv huv ↦ ?_⟩
  dsimp only [smul_eq_mul]
  set y : EuclideanSpace ℝ ι := x - a
  set z : EuclideanSpace ℝ ι := x - b
  have hyz : y ≠ z := fun h ↦ hab (by dsimp [y, z] at h; rwa [sub_right_inj] at h)
  have hcomb : x - (u • a + v • b) = u • y + v • z := by
    calc x - (u • a + v • b) = (u + v) • x - (u • a + v • b) := by rw [huv, one_smul]
      _ = u • (x - a) + v • (x - b) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb]
  have hnorm_smul : ‖u • y‖ + ‖v • z‖ = u * ‖y‖ + v * ‖z‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hv.le]
  by_cases hray : SameRay ℝ y z
  · have hr1 := Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans_eq hnorm_smul)
      (by positivity : 0 ≤ p)
    have hr2 := (strictConvexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg y))
      (mem_Ici.mpr (norm_nonneg z)) (fun h ↦ hyz (hray.eq_of_norm_eq h)) hu hv huv
    simp only [smul_eq_mul] at hr2
    exact hr1.trans_lt hr2
  · have hray_smul : ¬ SameRay ℝ (u • y) (v • z) := fun h ↦ hray <| by
      have h1 := (h.pos_smul_left (inv_pos.mpr hu)).pos_smul_right (inv_pos.mpr hv)
      rwa [inv_smul_smul₀ hu.ne', inv_smul_smul₀ hv.ne'] at h1
    have hr1 := Real.rpow_lt_rpow (norm_nonneg _)
      ((norm_add_lt_of_not_sameRay hray_smul).trans_eq hnorm_smul) (by positivity : 0 < p)
    have hr2 := (convexOn_rpow hp.le).2 (mem_Ici.mpr (norm_nonneg y))
      (mem_Ici.mpr (norm_nonneg z)) hu.le hv.le huv
    simp only [smul_eq_mul] at hr2
    exact hr1.trans_le hr2

/-- For $p \in \mathcal{D}_\mu$, the multivariate Fréchet objective
$a \mapsto \int \|x - a\|^p\,d\mu$ is strictly convex on $\mathbb{R}^\iota$. -/
theorem strictConvexOn_multivariatePMeanObjective {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) :
    StrictConvexOn ℝ univ (multivariatePMeanObjective μ p) := by
  rw [mem_multivariatePMeanDomain_iff] at hp
  refine ⟨convex_univ, fun a _ b _ hab u v hu hv huv ↦ ?_⟩
  simp only [multivariatePMeanObjective_def, smul_eq_mul]
  have hint_a := integrable_norm_sub_rpow (by linarith) hp.2 a
  have hint_b := integrable_norm_sub_rpow (by linarith) hp.2 b
  have hint_c := integrable_norm_sub_rpow (by linarith) hp.2 (u • a + v • b)
  have hint_rhs : Integrable (fun x ↦ u * ‖x - a‖ ^ p + v * ‖x - b‖ ^ p) μ :=
    (hint_a.const_mul u).add (hint_b.const_mul v)
  have hpt : ∀ x, ‖x - (u • a + v • b)‖ ^ p < u * ‖x - a‖ ^ p + v * ‖x - b‖ ^ p := fun x ↦ by
    simpa [smul_eq_mul] using
      (strictConvexOn_norm_sub_rpow hp.1 x).2 (mem_univ a) (mem_univ b) hab hu hv huv
  have hpos :
      0 < ∫ x, ((u * ‖x - a‖ ^ p + v * ‖x - b‖ ^ p) - ‖x - (u • a + v • b)‖ ^ p) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.mpr (hpt x).le)
      (hint_rhs.sub hint_c)]
    have hsupp : Function.support (fun x ↦
        (u * ‖x - a‖ ^ p + v * ‖x - b‖ ^ p) - ‖x - (u • a + v • b)‖ ^ p) = univ :=
      eq_univ_of_forall fun x ↦ (sub_pos.mpr (hpt x)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub hint_rhs hint_c, integral_add (hint_a.const_mul u) (hint_b.const_mul v),
    integral_const_mul, integral_const_mul] at hpos
  linarith

/-- Continuity of the multivariate Fréchet $p$-mean objective. -/
theorem continuous_multivariatePMeanObjective {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {p : ℝ} (hp0 : 0 ≤ p)
    (hpmom : Integrable (fun x ↦ ‖x‖ ^ p) μ) :
    Continuous (multivariatePMeanObjective μ p) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  simp only [funext (multivariatePMeanObjective_def μ p)]
  refine continuousAt_of_dominated
    (bound := fun x ↦ (2 : ℝ) ^ p * (‖x‖ ^ p + (‖a₀‖ + 1) ^ p))
    (Eventually.of_forall fun a ↦ aestronglyMeasurable_norm_sub_rpow hp0 a) ?_
    ((hpmom.add (integrable_const _)).const_mul _)
    (ae_of_all _ fun x ↦ Continuous.continuousAt (by fun_prop))
  filter_upwards [Metric.ball_mem_nhds a₀ zero_lt_one] with a ha
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have ha_norm : ‖a‖ ≤ ‖a₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at ha
    linarith [norm_sub_norm_le a a₀]
  exact (norm_sub_rpow_le hp0 x a).trans (by gcongr)

/-- Coercivity: as $\|a\| \to \infty$, $\int \|x - a\|^p \, d\mu(x) \to +\infty$. -/
theorem tendsto_multivariatePMeanObjective_cocompact {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) :
    Tendsto (multivariatePMeanObjective μ p) (cocompact (EuclideanSpace ℝ ι)) atTop := by
  rw [mem_multivariatePMeanDomain_iff] at hp
  let B : ℕ → Set (EuclideanSpace ℝ ι) := fun n ↦ Metric.closedBall 0 n
  have hB_mono : Monotone B := fun m n hmn ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have hB_union : (⋃ n, B n) = univ := eq_univ_of_forall fun x ↦ by simp [B]
  have htend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [Function.comp_def, hB_union, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := μ) hB_mono
  obtain ⟨N, hN⟩ :=
    (htend.eventually (Ioi_mem_nhds (by norm_num : ENNReal.ofReal (1 / 2) < 1))).exists
  have hN_real : (1 / 2 : ℝ) ≤ μ.real (B N) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (mem_Ioi.mp hN).le
  have hlim_lb : Tendsto (fun a : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (‖a‖ - N) ^ p)
      (cocompact (EuclideanSpace ℝ ι)) atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < p)).comp
      (tendsto_atTop_add_const_right _ (-(N : ℝ)) tendsto_norm_cocompact_atTop)).const_mul_atTop
      (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hlim_lb
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop ((N : ℝ) + 1)] with a ha
  have hint_a := integrable_norm_sub_rpow (by linarith) hp.2 a
  have hpos_base : 0 ≤ ‖a‖ - (N : ℝ) := by linarith
  have h1 : (‖a‖ - (N : ℝ)) ^ p * μ.real (B N) ≤ ∫ x in B N, ‖x - a‖ ^ p ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint_a.integrableOn
      measurableSet_closedBall fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have htri : ‖a‖ - ‖x‖ ≤ ‖x - a‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le a x
    exact Real.rpow_le_rpow hpos_base (by linarith) (by linarith)
  have h2 : ∫ x in B N, ‖x - a‖ ^ p ∂μ ≤ multivariatePMeanObjective μ p a := by
    rw [multivariatePMeanObjective_def]
    exact setIntegral_le_integral hint_a (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have h3 : (1 / 2 : ℝ) * (‖a‖ - (N : ℝ)) ^ p ≤ (‖a‖ - (N : ℝ)) ^ p * μ.real (B N) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN_real (Real.rpow_nonneg hpos_base _)
  linarith

/-- Existence and uniqueness of the multivariate Fréchet $p$-mean minimizer for
$p \in \mathcal{D}_\mu$. -/
theorem existsUnique_isMinOn_multivariatePMeanObjective {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) :
    ∃! a : EuclideanSpace ℝ ι, IsMinOn (multivariatePMeanObjective μ p) univ a := by
  have hp' := mem_multivariatePMeanDomain_iff.mp hp
  obtain ⟨a₀, ha₀⟩ := (continuous_multivariatePMeanObjective (by linarith) hp'.2).exists_forall_le
    (tendsto_multivariatePMeanObjective_cocompact hp)
  refine ⟨a₀, isMinOn_univ_iff.mpr ha₀, fun a₁ ha₁ ↦ ?_⟩
  by_contra hne
  have hm := (strictConvexOn_multivariatePMeanObjective hp).2 (mem_univ a₁) (mem_univ a₀) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have hle0 := ha₀ ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₀)
  have hle1 : multivariatePMeanObjective μ p a₁ ≤ multivariatePMeanObjective μ p a₀ :=
    ha₁ (mem_univ a₀)
  linarith

/-- The multivariate Fréchet $p$-mean
$\boldsymbol{\nu}_p(\mu) = \arg\min_a \mathbb{E}[\|X - a\|^p]$ for $p > 1$ with
$\mathbb{E}[\|X\|^p] < \infty$, and $0$ outside the domain. -/
def multivariatePMean (μ : Measure (EuclideanSpace ℝ ι)) (p : ℝ) : EuclideanSpace ℝ ι := by
  classical
  exact if h : p ∈ multivariatePMeanDomain μ ∧ IsProbabilityMeasure μ then
    have := h.2
    (existsUnique_isMinOn_multivariatePMeanObjective h.1).choose
  else 0

/-- For $p \in \mathcal{D}_\mu$, `multivariatePMean μ p` minimizes
`multivariatePMeanObjective μ p`. -/
theorem multivariatePMean_isMinOn {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) :
    IsMinOn (multivariatePMeanObjective μ p) univ (multivariatePMean μ p) := by
  classical
  have hcond : p ∈ multivariatePMeanDomain μ ∧ IsProbabilityMeasure μ := ⟨hp, inferInstance⟩
  have heq : multivariatePMean μ p =
      (existsUnique_isMinOn_multivariatePMeanObjective hp).choose := by
    simp only [multivariatePMean, dite_eq_left hcond]
  rw [heq]
  exact (existsUnique_isMinOn_multivariatePMeanObjective hp).choose_spec.1

/-- Uniqueness characterization of `multivariatePMean μ p`: for $p \in \mathcal{D}_\mu$,
$\boldsymbol{\nu}_p(\mu) = a$ if and only if $a$ is a global minimizer of
`multivariatePMeanObjective μ p`. -/
theorem multivariatePMean_eq_iff {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) {a : EuclideanSpace ℝ ι} :
    multivariatePMean μ p = a ↔ IsMinOn (multivariatePMeanObjective μ p) univ a :=
  ⟨by rintro rfl; exact multivariatePMean_isMinOn hp,
    fun ha ↦ (existsUnique_isMinOn_multivariatePMeanObjective hp).unique
      (multivariatePMean_isMinOn hp) ha⟩

/-- `multivariatePMean μ p` is the strict unique global minimizer of $\int \|x - a\|^p \, d\mu(x)$
when $p \in \mathcal{D}_\mu$. -/
theorem multivariatePMean_isUniqueMin {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) :
    (∀ a : EuclideanSpace ℝ ι,
        multivariatePMeanObjective μ p (multivariatePMean μ p) ≤
          multivariatePMeanObjective μ p a) ∧
      ∀ a : EuclideanSpace ℝ ι, a ≠ multivariatePMean μ p →
        multivariatePMeanObjective μ p (multivariatePMean μ p) <
          multivariatePMeanObjective μ p a := by
  have hmin := isMinOn_univ_iff.mp (multivariatePMean_isMinOn hp)
  refine ⟨hmin, fun a hne ↦ lt_of_le_of_ne (hmin a) fun heq ↦ hne ?_⟩
  exact ((multivariatePMean_eq_iff hp).mpr
    (isMinOn_univ_iff.mpr fun b ↦ heq.symm.le.trans (hmin b))).symm

/-- At $p = 2$, if $X \in L^2(\mu)$ then $\boldsymbol{\nu}_2(\mu) = \int x \, d\mu(x)$. -/
theorem multivariatePMean_two {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) :
    multivariatePMean μ 2 = ∫ x, x ∂μ := by
  have h2 : (2 : ℝ) ∈ multivariatePMeanDomain μ := by
    rw [mem_multivariatePMeanDomain_iff]
    exact ⟨one_lt_two, by simpa using hmem.integrable_norm_rpow (by simp) (by simp)⟩
  rw [multivariatePMean_eq_iff h2, isMinOn_univ_iff]
  set m : EuclideanSpace ℝ ι := ∫ x, x ∂μ
  have hid : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ := hmem.integrable one_le_two
  have hsub_int : Integrable (fun x ↦ x - m) μ := hid.sub (integrable_const m)
  intro a
  simp only [multivariatePMeanObjective_def]
  have hint_m : Integrable (fun x ↦ ‖x - m‖ ^ (2 : ℝ)) μ :=
    integrable_norm_sub_rpow (by norm_num) h2.2 m
  have hint_in : Integrable (fun x ↦ 2 * ⟪m - a, x - m⟫_ℝ) μ :=
    ((innerSL ℝ (m - a)).integrable_comp hsub_int).const_mul 2
  have hint_add : Integrable (fun x ↦ ‖x - m‖ ^ (2 : ℝ) + 2 * ⟪m - a, x - m⟫_ℝ) μ :=
    hint_m.add hint_in
  have hmean_in : ∫ x, 2 * ⟪m - a, x - m⟫_ℝ ∂μ = 0 := by
    have h0 : ∫ x, ⟪m - a, x - m⟫_ℝ ∂μ = ⟪m - a, ∫ x, (x - m) ∂μ⟫_ℝ :=
      (innerSL ℝ (m - a)).integral_comp_comm hsub_int
    rw [integral_const_mul, h0, integral_sub hid (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self, inner_zero_right, mul_zero]
  have hpt : (fun x ↦ ‖x - a‖ ^ (2 : ℝ)) =
      fun x ↦ (‖x - m‖ ^ (2 : ℝ) + 2 * ⟪m - a, x - m⟫_ℝ) + ‖m - a‖ ^ (2 : ℝ) := funext fun x ↦ by
    simp only [Real.rpow_two]
    have hsq := norm_add_sq_real (x - m) (m - a)
    rw [sub_add_sub_cancel, real_inner_comm] at hsq
    linarith
  rw [hpt, integral_add hint_add (integrable_const (‖m - a‖ ^ (2 : ℝ))),
    integral_add hint_m hint_in, hmean_in, integral_const, probReal_univ, one_smul]
  linarith [Real.rpow_nonneg (norm_nonneg (m - a)) (2 : ℝ)]

/-- Equivariance of `multivariatePMean` under any surjective isometry of `EuclideanSpace ℝ ι`. -/
theorem multivariatePMean_map_isometryEquiv {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (e : EuclideanSpace ℝ ι ≃ᵢ EuclideanSpace ℝ ι)
    {p : ℝ} (hp : p ∈ multivariatePMeanDomain μ) :
    multivariatePMean (μ.map e) p = e (multivariatePMean μ p) := by
  have hp_mem := mem_multivariatePMeanDomain_iff.mp hp
  have hp_pos : 0 ≤ p := by linarith
  have he_meas : Measurable e := e.continuous.measurable
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hmeas0 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ p) (μ.map e) := by
    simpa only [sub_zero] using aestronglyMeasurable_norm_sub_rpow hp_pos (0 : EuclideanSpace ℝ ι)
  have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖e 0‖ ^ p)) μ :=
    (hp_mem.2.add (integrable_const (‖e 0‖ ^ p))).const_mul ((2 : ℝ) ^ p)
  have hp_map : p ∈ multivariatePMeanDomain (μ.map e) := by
    rw [mem_multivariatePMeanDomain_iff]
    refine ⟨hp_mem.1, ?_⟩
    rw [integrable_map_measure hmeas0 he_meas.aemeasurable]
    refine hdom.mono' (hmeas0.comp_measurable he_meas) (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hle : ‖e x‖ ≤ ‖x‖ + ‖e 0‖ := by
      calc ‖e x‖ = dist (e x) 0 := (dist_zero_right _).symm
        _ ≤ dist (e x) (e 0) + dist (e 0) 0 := dist_triangle _ _ _
        _ = ‖x‖ + ‖e 0‖ := by rw [e.dist_eq, dist_zero_right, dist_zero_right]
    exact (Real.rpow_le_rpow (norm_nonneg _) hle hp_pos).trans
      (add_rpow_le_two_rpow (norm_nonneg x) (norm_nonneg (e 0)) hp_pos)
  rw [multivariatePMean_eq_iff hp_map, isMinOn_univ_iff]
  intro a
  have hobj : ∀ b : EuclideanSpace ℝ ι,
      multivariatePMeanObjective (μ.map e) p (e b) =
        multivariatePMeanObjective μ p b := fun b ↦ by
    simp only [multivariatePMeanObjective_def]
    rw [integral_map he_meas.aemeasurable (aestronglyMeasurable_norm_sub_rpow hp_pos (e b))]
    congr 1; ext x; rw [← dist_eq_norm, ← dist_eq_norm, e.dist_eq]
  have hmin := isMinOn_univ_iff.mp (multivariatePMean_isMinOn hp) (e.symm a)
  rwa [← hobj (multivariatePMean μ p), ← hobj (e.symm a), e.apply_symm_apply] at hmin

/-- If $\mu$ is centrally symmetric about $m$ ($\mu \circ (2m - \cdot)^{-1} = \mu$), then
$\boldsymbol{\nu}_p(\mu) = m$ for every $p \in \mathcal{D}_\mu$. -/
theorem multivariatePMean_eq_of_isCentralSymmetric {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ ι} {p : ℝ}
    (hsym : μ.map (fun x ↦ (2 : ℝ) • m - x) = μ) (hp : p ∈ multivariatePMeanDomain μ) :
    multivariatePMean μ p = m := by
  let e : EuclideanSpace ℝ ι ≃ᵢ EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ (2 : ℝ) • m - x
      invFun := fun x ↦ (2 : ℝ) • m - x
      left_inv := fun x ↦ by simp only [two_smul]; abel
      right_inv := fun x ↦ by simp only [two_smul]; abel
      isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm,
          show ((2 : ℝ) • m - x) - ((2 : ℝ) • m - y) = y - x by simp only [two_smul]; abel,
          norm_sub_rev] }
  have heq : multivariatePMean μ p = (2 : ℝ) • m - multivariatePMean μ p := by
    calc multivariatePMean μ p = multivariatePMean (μ.map e) p := by
          rw [show (⇑e : _ → _) = fun x ↦ (2 : ℝ) • m - x from rfl, hsym]
      _ = e (multivariatePMean μ p) := multivariatePMean_map_isometryEquiv e hp
      _ = (2 : ℝ) • m - multivariatePMean μ p := rfl
  have h2 : (2 : ℝ) • multivariatePMean μ p = (2 : ℝ) • m := by
    rw [two_smul]; exact eq_sub_iff_add_eq.mp heq
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2

/-- The unit tangent vector $\boldsymbol{\tau}_p = \frac{d\boldsymbol{\nu}_p}{dp} /
\left\|\frac{d\boldsymbol{\nu}_p}{dp}\right\|$ along the multivariate $p$-mean curve
(returning $0$ when the derivative vanishes or is undefined). -/
def multivariatePMeanTangent (μ : Measure (EuclideanSpace ℝ ι)) (p : ℝ) :
    EuclideanSpace ℝ ι :=
  (‖deriv (multivariatePMean μ) p‖)⁻¹ • deriv (multivariatePMean μ) p

/-- Defining equation for `multivariatePMeanTangent`. -/
theorem multivariatePMeanTangent_def (μ : Measure (EuclideanSpace ℝ ι)) (p : ℝ) :
    multivariatePMeanTangent μ p =
      (‖deriv (multivariatePMean μ) p‖)⁻¹ • deriv (multivariatePMean μ) p := by
  rfl

/-- Whenever `deriv (multivariatePMean μ) p ≠ 0`, `multivariatePMeanTangent μ p` has unit norm. -/
theorem norm_multivariatePMeanTangent_of_ne_zero {μ : Measure (EuclideanSpace ℝ ι)} {p : ℝ}
    (h : deriv (multivariatePMean μ) p ≠ 0) :
    ‖multivariatePMeanTangent μ p‖ = 1 := by
  rw [multivariatePMeanTangent_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- `multivariatePMeanTangent μ p` always has norm at most $1$. -/
theorem norm_multivariatePMeanTangent_le_one (μ : Measure (EuclideanSpace ℝ ι)) (p : ℝ) :
    ‖multivariatePMeanTangent μ p‖ ≤ 1 := by
  by_cases h : deriv (multivariatePMean μ) p = 0
  · simp [multivariatePMeanTangent_def, h]
  · exact (norm_multivariatePMeanTangent_of_ne_zero h).le

end MultivariatePMean

/-! ### 3. Section 4.3: Multivariate Skew-Normal Distribution -/

section MultivariateSkewNormal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real-valued density of the multivariate skew-normal distribution:
$f(y) = 2 \phi_k(y; m, S) \Phi_1(\lambda^\top S^{-1/2}(y - m))$. -/
def multivariateSkewNormalPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) : ℝ :=
  2 * TauCeti.Probability.multivariateGaussianPDFReal m S y *
    cdf (gaussianReal 0 1) ⟪lam, (Matrix.toEuclideanLin (CFC.sqrt S)⁻¹) (y - m)⟫_ℝ

/-- Defining formula for `multivariateSkewNormalPDFReal`. -/
theorem multivariateSkewNormalPDFReal_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDFReal m S lam y =
      2 * TauCeti.Probability.multivariateGaussianPDFReal m S y *
        cdf (gaussianReal 0 1) ⟪lam, (Matrix.toEuclideanLin (CFC.sqrt S)⁻¹) (y - m)⟫_ℝ := by
  rfl

/-- The multivariate skew-normal measure on `EuclideanSpace ℝ ι`. -/
def multivariateSkewNormalMeasure (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (multivariateSkewNormalPDFReal m S lam y)

/-- Defining formula for `multivariateSkewNormalMeasure`. -/
theorem multivariateSkewNormalMeasure_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) :
    multivariateSkewNormalMeasure m S lam =
      volume.withDensity fun y ↦ ENNReal.ofReal (multivariateSkewNormalPDFReal m S lam y) := by
  rfl

/-- `multivariateSkewNormalPDFReal` is nonnegative everywhere. -/
theorem multivariateSkewNormalPDFReal_nonneg (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam y : EuclideanSpace ℝ ι) : 0 ≤ multivariateSkewNormalPDFReal m S lam y := by
  rw [multivariateSkewNormalPDFReal_def]
  have h1 := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S y
  have h2 := cdf_nonneg (gaussianReal 0 1)
    ⟪lam, (Matrix.toEuclideanLin (CFC.sqrt S)⁻¹) (y - m)⟫_ℝ
  positivity

/-- When `S` is positive definite, `multivariateSkewNormalPDFReal` is strictly positive
everywhere. -/
theorem multivariateSkewNormalPDFReal_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m lam y : EuclideanSpace ℝ ι) : 0 < multivariateSkewNormalPDFReal m S lam y := by
  rw [multivariateSkewNormalPDFReal_def]
  have h1 := TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m y
  have h2 := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
    ⟪lam, (Matrix.toEuclideanLin (CFC.sqrt S)⁻¹) (y - m)⟫_ℝ
  positivity

/-- `multivariateSkewNormalPDFReal` is measurable. -/
@[fun_prop]
theorem measurable_multivariateSkewNormalPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) : Measurable (multivariateSkewNormalPDFReal m S lam) := by
  simp only [funext (multivariateSkewNormalPDFReal_def m S lam)]
  have hlin : Continuous fun y : EuclideanSpace ℝ ι ↦
      ⟪lam, (Matrix.toEuclideanLin (CFC.sqrt S)⁻¹) (y - m)⟫_ℝ := by
    have hc : Continuous ((Matrix.toEuclideanLin (CFC.sqrt S)⁻¹) :
        EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
      LinearMap.continuous_of_finiteDimensional _
    exact continuous_const.inner (hc.comp (continuous_id.sub continuous_const))
  exact ((measurable_const.mul
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S)).mul
    ((monotone_cdf _).measurable.comp hlin.measurable))

/-- Pointwise domination of `multivariateSkewNormalPDFReal` by twice the Gaussian density. -/
theorem multivariateSkewNormalPDFReal_le_two_mul_gaussian (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (lam y : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDFReal m S lam y ≤
      2 * TauCeti.Probability.multivariateGaussianPDFReal m S y := by
  rw [multivariateSkewNormalPDFReal_def]
  have hnn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S y
  exact mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)

private lemma integrable_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  refine TauCeti.Probability.integrable_of_eq_withDensity
    (ν := multivariateGaussian m S) ?_
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  simp only [TauCeti.Probability.multivariateGaussianPDF_def]

private lemma integral_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    ∫ y, TauCeti.Probability.multivariateGaussianPDFReal m S y = 1 := by
  have h1 : ENNReal.ofReal (∫ y, TauCeti.Probability.multivariateGaussianPDFReal m S y) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_multivariateGaussianPDFReal hS m)
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    have hpdf : (fun y ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S y)) =
        TauCeti.Probability.multivariateGaussianPDF m S := by
      ext y; exact congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S).symm y
    rw [hpdf, ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, measure_univ]
  exact ENNReal.ofReal_eq_one.mp h1

/-- When `S` is positive definite, `multivariateSkewNormalPDFReal m S lam` is Lebesgue
integrable. -/
theorem integrable_multivariateSkewNormalPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m lam : EuclideanSpace ℝ ι) :
    Integrable (multivariateSkewNormalPDFReal m S lam) volume := by
  refine ((integrable_multivariateGaussianPDFReal hS m).const_mul 2).mono'
    (measurable_multivariateSkewNormalPDFReal m S lam).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (multivariateSkewNormalPDFReal_nonneg m S lam y)]
  exact multivariateSkewNormalPDFReal_le_two_mul_gaussian m S lam y

private lemma multivariateGaussianPDFReal_reflect (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S ((2 : ℝ) • m - y) =
      TauCeti.Probability.multivariateGaussianPDFReal m S y := by
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hsub : (2 : ℝ) • m - y - m = -(y - m) := by rw [two_smul]; abel
  rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- When `S` is positive definite, `multivariateSkewNormalPDFReal m S lam` integrates to $1$ over
`EuclideanSpace ℝ ι`. -/
theorem integral_multivariateSkewNormalPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m lam : EuclideanSpace ℝ ι) :
    ∫ y, multivariateSkewNormalPDFReal m S lam y = 1 := by
  have hf := integrable_multivariateSkewNormalPDFReal hS m lam
  have hrefl : ∫ y, multivariateSkewNormalPDFReal m S lam ((2 : ℝ) • m - y) =
      ∫ y, multivariateSkewNormalPDFReal m S lam y :=
    integral_sub_left_eq_self (multivariateSkewNormalPDFReal m S lam) volume ((2 : ℝ) • m)
  have hsum_pt : ∀ y : EuclideanSpace ℝ ι,
      multivariateSkewNormalPDFReal m S lam y +
        multivariateSkewNormalPDFReal m S lam ((2 : ℝ) • m - y) =
      2 * TauCeti.Probability.multivariateGaussianPDFReal m S y := fun y ↦ by
    rw [multivariateSkewNormalPDFReal_def, multivariateSkewNormalPDFReal_def,
      multivariateGaussianPDFReal_reflect]
    have hsub : (2 : ℝ) • m - y - m = -(y - m) := by rw [two_smul]; abel
    rw [hsub, map_neg, inner_neg_right, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have hsum : (∫ y, multivariateSkewNormalPDFReal m S lam y) +
      ∫ y, multivariateSkewNormalPDFReal m S lam ((2 : ℝ) • m - y) = 2 := by
    rw [← integral_add hf (hf.comp_sub_left ((2 : ℝ) • m))]
    simp_rw [hsum_pt]
    rw [integral_const_mul, integral_multivariateGaussianPDFReal hS m, mul_one]
  linarith

/-- For any positive-definite `S`, `multivariateSkewNormalMeasure m S lam` is a probability
measure. -/
theorem isProbabilityMeasure_multivariateSkewNormalMeasure {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m lam : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (multivariateSkewNormalMeasure m S lam) := by
  constructor
  rw [multivariateSkewNormalMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_multivariateSkewNormalPDFReal hS m lam)
      (ae_of_all _ (multivariateSkewNormalPDFReal_nonneg m S lam)),
    integral_multivariateSkewNormalPDFReal hS m lam, ENNReal.ofReal_one]

/-- Setting the skewness parameter $\boldsymbol{\lambda} = 0$ recovers the multivariate normal
distribution $N(m, S)$ when `S` is positive definite. -/
theorem multivariateSkewNormalMeasure_zero {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    multivariateSkewNormalMeasure m S 0 = multivariateGaussian m S := by
  rw [multivariateSkewNormalMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  congr 1
  ext y
  rw [TauCeti.Probability.multivariateGaussianPDF_def, multivariateSkewNormalPDFReal_def,
    inner_zero_left, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring_nf

/-- Every multivariate skew-normal distribution with positive-definite covariance has finite
moments of all orders $p > 1$, so its $p$-mean domain is $(1, \infty)$. -/
theorem multivariatePMeanDomain_multivariateSkewNormalMeasure {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m lam : EuclideanSpace ℝ ι) :
    multivariatePMeanDomain (multivariateSkewNormalMeasure m S lam) = Ioi 1 := by
  ext p
  rw [mem_multivariatePMeanDomain_iff, mem_Ioi]
  refine and_iff_left_of_imp fun hp1 ↦ ?_
  have hmem := IsGaussian.memLp_id (multivariateGaussian m S) (ENNReal.ofReal p)
    ENNReal.ofReal_ne_top
  have hint_g : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ p) (multivariateGaussian m S) := by
    simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using hmem.integrable_norm_rpow'
  have hpdf_eq : TauCeti.Probability.multivariateGaussianPDF m S =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) :=
    funext (congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S))
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, hpdf_eq,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))] at hint_g
  rw [multivariateSkewNormalMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_multivariateSkewNormalPDFReal m S lam).aemeasurable
    (ae_of_all _ (multivariateSkewNormalPDFReal_nonneg m S lam))]
  have hae : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ multivariateSkewNormalPDFReal m S lam x • ‖x‖ ^ p) volume :=
    ((measurable_multivariateSkewNormalPDFReal m S lam).smul
      (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).measurable).aestronglyMeasurable
  refine (hint_g.const_mul 2).mono' hae (ae_of_all _ fun x ↦ ?_)
  have hrp_nn : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg x) _
  rw [smul_eq_mul, Real.norm_of_nonneg
    (mul_nonneg (multivariateSkewNormalPDFReal_nonneg m S lam x) hrp_nn)]
  have hle := multivariateSkewNormalPDFReal_le_two_mul_gaussian m S lam x
  simp only [smul_eq_mul]
  nlinarith

omit [DecidableEq ι] in
private def affineLinearIsometry (m : EuclideanSpace ℝ ι)
    (R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι ≃ᵢ EuclideanSpace ℝ ι where
  toFun y := m + R (y - m)
  invFun y := m + R.symm (y - m)
  left_inv y := by simp
  right_inv y := by simp
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
    simp [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, R.norm_map]

omit [DecidableEq ι] in
private lemma volume_map_affineLinearIsometry (m : EuclideanSpace ℝ ι)
    (R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    (volume : Measure (EuclideanSpace ℝ ι)).map (affineLinearIsometry m R) = volume := by
  have hcomp : ⇑(affineLinearIsometry m R) = (fun y ↦ m + y) ∘ ⇑R ∘ (fun y ↦ (-m) + y) := by
    ext y; simp [affineLinearIsometry, sub_eq_neg_add]
  rw [hcomp, ← Measure.map_map (measurable_const_add m)
    (R.continuous.measurable.comp (measurable_const_add (-m))),
    ← Measure.map_map R.continuous.measurable (measurable_const_add (-m)),
    map_add_left_eq_self volume (-m), R.measurePreserving.map_eq,
    map_add_left_eq_self volume m]

/-- When $\boldsymbol{\lambda} = 0$ and `S` is positive definite, every Fréchet $p$-mean ($p > 1$)
of the multivariate skew-normal distribution equals the location vector $m$. -/
theorem multivariatePMean_multivariateSkewNormalMeasure_zero {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) {p : ℝ} (hp : 1 < p) :
    multivariatePMean (multivariateSkewNormalMeasure m S 0) p = m := by
  have : IsProbabilityMeasure (multivariateSkewNormalMeasure m S 0) :=
    isProbabilityMeasure_multivariateSkewNormalMeasure hS m 0
  have hp_dom : p ∈ multivariatePMeanDomain (multivariateSkewNormalMeasure m S 0) := by
    rw [multivariatePMeanDomain_multivariateSkewNormalMeasure hS m 0, mem_Ioi]; exact hp
  refine multivariatePMean_eq_of_isCentralSymmetric ?_ hp_dom
  let eI := affineLinearIsometry m (LinearIsometryEquiv.neg ℝ)
  let eM := eI.toHomeomorph.toMeasurableEquiv
  have he_fun : ⇑eM = fun x : EuclideanSpace ℝ ι ↦ (2 : ℝ) • m - x := by
    funext x; change m + -(x - m) = (2 : ℝ) • m - x; rw [two_smul]; abel
  have he_symm : ⇑eM.symm = fun x : EuclideanSpace ℝ ι ↦ (2 : ℝ) • m - x := by
    funext x; change m + -(x - m) = (2 : ℝ) • m - x; rw [two_smul]; abel
  rw [← he_fun, multivariateSkewNormalMeasure_def, MeasurableEquiv.map_withDensity,
    show (volume : Measure (EuclideanSpace ℝ ι)).map eM = volume from
      volume_map_affineLinearIsometry m (LinearIsometryEquiv.neg ℝ)]
  congr 1; ext y; rw [he_symm]
  simp only [multivariateSkewNormalPDFReal_def, inner_zero_left,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, multivariateGaussianPDFReal_reflect]

private lemma multivariateSkewNormalPDFReal_one (m lam y : EuclideanSpace ℝ ι) :
    multivariateSkewNormalPDFReal m 1 lam y =
      2 * TauCeti.Probability.multivariateGaussianPDFReal m 1 y *
        cdf (gaussianReal 0 1) ⟪lam, y - m⟫_ℝ := by
  simp [multivariateSkewNormalPDFReal_def, CFC.sqrt_one]

private lemma multivariateGaussianPDFReal_one_affine (m : EuclideanSpace ℝ ι)
    (R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m 1 (affineLinearIsometry m R y) =
      TauCeti.Probability.multivariateGaussianPDFReal m 1 y := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [show affineLinearIsometry m R y - m = R (y - m) from add_sub_cancel_left m _,
    show (1 : Matrix ι ι ℝ)⁻¹ = 1 from inv_one,
    show Matrix.toEuclideanLin 1 (R (y - m)) = R (y - m) by simp,
    show Matrix.toEuclideanLin 1 (y - m) = y - m by simp, R.inner_map_map]

/-- For an isotropic multivariate skew-normal distribution ($S = I$), every Fréchet $p$-mean
($p > 1$) lies in the ray $\{m + c \boldsymbol{\lambda} : c \ge 0\}$ along the skewness vector
$\boldsymbol{\lambda}$. -/
theorem multivariatePMean_multivariateSkewNormalMeasure_one_collinear (m lam : EuclideanSpace ℝ ι)
    {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 ≤ c ∧
      multivariatePMean (multivariateSkewNormalMeasure m 1 lam) p - m = c • lam := by
  have hS : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have : IsProbabilityMeasure (multivariateSkewNormalMeasure m 1 lam) :=
    isProbabilityMeasure_multivariateSkewNormalMeasure hS m lam
  have hp_dom : p ∈ multivariatePMeanDomain (multivariateSkewNormalMeasure m 1 lam) := by
    rw [multivariatePMeanDomain_multivariateSkewNormalMeasure hS m lam, mem_Ioi]; exact hp
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {lam}
  let R := K.reflection
  let eI := affineLinearIsometry m R
  let eM := eI.toHomeomorph.toMeasurableEquiv
  have hRlam : R lam = lam :=
    K.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self lam)
  have hmap : (multivariateSkewNormalMeasure m 1 lam).map eI =
      multivariateSkewNormalMeasure m 1 lam := by
    change (multivariateSkewNormalMeasure m 1 lam).map eM = _
    rw [multivariateSkewNormalMeasure_def, MeasurableEquiv.map_withDensity,
      show (volume : Measure (EuclideanSpace ℝ ι)).map eM = volume from
        volume_map_affineLinearIsometry m R]
    congr 1; ext y
    have he_symm : eM.symm y = affineLinearIsometry m R y := by
      change m + R.symm (y - m) = m + R (y - m); rw [Submodule.reflection_symm]
    rw [he_symm, multivariateSkewNormalPDFReal_one, multivariateSkewNormalPDFReal_one,
      multivariateGaussianPDFReal_one_affine]
    have hinner : ⟪lam, affineLinearIsometry m R y - m⟫_ℝ = ⟪lam, y - m⟫_ℝ := by
      simpa [affineLinearIsometry, hRlam] using R.inner_map_map lam (y - m)
    rw [hinner]
  have hRfix : R (multivariatePMean (multivariateSkewNormalMeasure m 1 lam) p - m) =
      multivariatePMean (multivariateSkewNormalMeasure m 1 lam) p - m := by
    have hfix : eI (multivariatePMean (multivariateSkewNormalMeasure m 1 lam) p) =
        multivariatePMean (multivariateSkewNormalMeasure m 1 lam) p := by
      rw [← multivariatePMean_map_isometryEquiv eI hp_dom, hmap]
    simpa [eI, affineLinearIsometry] using congrArg (· - m) hfix
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((K.reflection_eq_self_iff _).mp hRfix)
  by_cases hlam0 : lam = 0
  · exact ⟨0, le_rfl, by rw [← hc, hlam0, smul_zero, smul_zero]⟩
  · refine ⟨c, ?_, hc.symm⟩
    by_contra hc_neg
    push Not at hc_neg
    set ν := multivariatePMean (multivariateSkewNormalMeasure m 1 lam) p
    let R' := Kᗮ.reflection
    let e' := affineLinearIsometry m R'
    let eM' := e'.toHomeomorph.toMeasurableEquiv
    have hR'lam : R' lam = -lam := by
      dsimp only [R']; rw [Submodule.reflection_orthogonal]
      change -(K.reflection lam) = -lam; rw [hRlam]
    have hR'neg_lam : R' (-lam) = lam := by simp [hR'lam]
    have he'_idem : ∀ y, e' (e' y) = y := fun y ↦ by
      have hRR : R' (R' (y - m)) = y - m := R'.apply_symm_apply (y - m)
      change m + R' ((m + R' (y - m)) - m) = y
      rw [add_sub_cancel_left, hRR, add_sub_cancel]
    let f := multivariateSkewNormalPDFReal m 1 lam
    have hf_meas : Measurable f := measurable_multivariateSkewNormalPDFReal m 1 lam
    have hf_nn : ∀ y, 0 ≤ f y := multivariateSkewNormalPDFReal_nonneg m 1 lam
    have he'_mp : MeasurePreserving e' volume volume :=
      ⟨e'.continuous.measurable, volume_map_affineLinearIsometry m R'⟩
    have hint_comp : ∀ g : EuclideanSpace ℝ ι → ℝ,
        Integrable g volume → Integrable (fun y ↦ g (e' y)) volume :=
      fun _ hg ↦ (he'_mp.integrable_comp_emb eM'.measurableEmbedding).mpr hg
    have hint_eq : ∀ g : EuclideanSpace ℝ ι → ℝ, ∫ y, g (e' y) = ∫ y, g y :=
      fun g ↦ he'_mp.integral_comp eM'.measurableEmbedding g
    have hobj_eq : ∀ a : EuclideanSpace ℝ ι,
        multivariatePMeanObjective (multivariateSkewNormalMeasure m 1 lam) p a =
          ∫ y, f y * ‖y - a‖ ^ p := fun a ↦ by
      rw [multivariatePMeanObjective_def, multivariateSkewNormalMeasure_def,
        TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nn)]
      simp [smul_eq_mul, f]
    have hint_obj : ∀ a : EuclideanSpace ℝ ι, Integrable (fun y ↦ f y * ‖y - a‖ ^ p) volume :=
      fun a ↦ by
      have h := integrable_norm_sub_rpow (by linarith)
        (mem_multivariatePMeanDomain_iff.mp hp_dom).2 a
      rw [multivariateSkewNormalMeasure_def,
        TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
          (ae_of_all _ hf_nn)] at h
      simpa [smul_eq_mul, f] using h
    have hA := hint_obj ν
    have hD := hint_obj (e' ν)
    have hB : Integrable (fun y ↦ f (e' y) * ‖y - ν‖ ^ p) volume :=
      (hint_comp _ hD).congr (ae_of_all _ fun y ↦ by
        change f (e' y) * ‖e' y - e' ν‖ ^ p = f (e' y) * ‖y - ν‖ ^ p
        rw [← dist_eq_norm, ← dist_eq_norm, e'.dist_eq])
    have hC : Integrable (fun y ↦ f (e' y) * ‖e' y - ν‖ ^ p) volume := hint_comp _ hA
    have hD' : Integrable (fun y ↦ f y * ‖e' y - ν‖ ^ p) volume :=
      (hint_comp _ hB).congr (ae_of_all _ fun y ↦ by
        change f (e' (e' y)) * ‖e' y - ν‖ ^ p = _; rw [he'_idem])
    let G : EuclideanSpace ℝ ι → ℝ := fun y ↦ (‖y - ν‖ ^ p - ‖e' y - ν‖ ^ p) * (f y - f (e' y))
    have hG_eq : G = fun y ↦ (f y * ‖y - ν‖ ^ p - f (e' y) * ‖y - ν‖ ^ p) +
        (f (e' y) * ‖e' y - ν‖ ^ p - f y * ‖e' y - ν‖ ^ p) := funext fun y ↦ by dsimp [G]; ring
    have hG_int : Integrable G volume := by rw [hG_eq]; exact (hA.sub hB).add (hC.sub hD')
    have hI_le : ∫ y, G y ≤ 0 := by
      have h1 : ∫ y, f (e' y) * ‖y - ν‖ ^ p = ∫ y, f y * ‖y - e' ν‖ ^ p := by
        rw [← hint_eq (fun y ↦ f y * ‖y - e' ν‖ ^ p)]
        congr 1; ext y; rw [← dist_eq_norm, ← dist_eq_norm, e'.dist_eq]
      have h2 : ∫ y, f (e' y) * ‖e' y - ν‖ ^ p = ∫ y, f y * ‖y - ν‖ ^ p :=
        hint_eq (fun y ↦ f y * ‖y - ν‖ ^ p)
      have h3 : ∫ y, f y * ‖e' y - ν‖ ^ p = ∫ y, f (e' y) * ‖y - ν‖ ^ p := by
        rw [← hint_eq (fun y ↦ f (e' y) * ‖y - ν‖ ^ p)]
        congr 1; ext y; rw [he'_idem]
      have hadd : ∫ y, G y = (∫ y, f y * ‖y - ν‖ ^ p - f (e' y) * ‖y - ν‖ ^ p) +
          ∫ y, f (e' y) * ‖e' y - ν‖ ^ p - f y * ‖e' y - ν‖ ^ p := by
        rw [hG_eq]; exact integral_add (hA.sub hB) (hC.sub hD')
      rw [hadd, integral_sub hA hB, integral_sub hC hD', h1, h2, h3.trans h1,
        ← hobj_eq ν, ← hobj_eq (e' ν)]
      have hmin := (isMinOn_univ_iff.mp (multivariatePMean_isMinOn hp_dom)) (e' ν)
      linarith
    have hinner_neg : ∀ y, ⟪lam, e' y - m⟫_ℝ = -⟪lam, y - m⟫_ℝ := fun y ↦ by
      calc ⟪lam, e' y - m⟫_ℝ = ⟪R' (-lam), R' (y - m)⟫_ℝ := by
            rw [hR'neg_lam, show e' y - m = R' (y - m) from add_sub_cancel_left m _]
        _ = ⟪-lam, y - m⟫_ℝ := R'.inner_map_map (-lam) (y - m)
        _ = -⟪lam, y - m⟫_ℝ := inner_neg_left lam (y - m)
    have hf_diff : ∀ y, f y - f (e' y) =
        2 * TauCeti.Probability.multivariateGaussianPDFReal m 1 y *
          (cdf (gaussianReal 0 1) ⟪lam, y - m⟫_ℝ - cdf (gaussianReal 0 1) (-⟪lam, y - m⟫_ℝ)) :=
      fun y ↦ by
      dsimp [f]
      rw [multivariateSkewNormalPDFReal_one, multivariateSkewNormalPDFReal_one,
        multivariateGaussianPDFReal_one_affine, hinner_neg]
      ring
    have hsq_diff : ∀ y, ‖y - ν‖ ^ 2 - ‖e' y - ν‖ ^ 2 = -4 * c * ⟪lam, y - m⟫_ℝ := fun y ↦ by
      have hyν : y - ν = (y - m) - c • lam := by rw [← hc.symm]; abel
      have heyν : e' y - ν = R' (y - m) - c • lam := by
        rw [show e' y - ν = (e' y - m) - (ν - m) by abel,
          show e' y - m = R' (y - m) from add_sub_cancel_left m _, ← hc]
      have hR'inner : ⟪R' (y - m), lam⟫_ℝ = -⟪lam, y - m⟫_ℝ := by
        rw [real_inner_comm, ← hinner_neg y,
          show e' y - m = R' (y - m) from add_sub_cancel_left m _]
      rw [hyν, heyν, norm_sub_sq_real (y - m), norm_sub_sq_real (R' (y - m)), R'.norm_map,
        real_inner_smul_right, real_inner_smul_right, hR'inner, real_inner_comm (y - m) lam]
      ring
    have hc_strict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    have hG_pos_of : ∀ y, 0 < ⟪lam, y - m⟫_ℝ → 0 < G y := fun y ht ↦ by
      have hf_pos : 0 < f y - f (e' y) := by
        rw [hf_diff]
        have hg := TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m y
        have hcdf := hc_strict (by linarith : -⟪lam, y - m⟫_ℝ < ⟪lam, y - m⟫_ℝ)
        positivity
      have hsq_lt : ‖e' y - ν‖ ^ 2 < ‖y - ν‖ ^ 2 := by have := hsq_diff y; nlinarith
      have hr_lt : ‖e' y - ν‖ ^ p < ‖y - ν‖ ^ p :=
        Real.rpow_lt_rpow (norm_nonneg _) ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt)
          (by linarith)
      exact mul_pos (sub_pos.mpr hr_lt) hf_pos
    have hG_nn : ∀ y, 0 ≤ G y := fun y ↦ by
      by_cases ht : 0 < ⟪lam, y - m⟫_ℝ
      · exact (hG_pos_of y ht).le
      · push Not at ht
        have hf_np : f y - f (e' y) ≤ 0 := by
          rw [hf_diff]
          have hg := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m 1 y
          have hcdf := hc_strict.monotone (by linarith : ⟪lam, y - m⟫_ℝ ≤ -⟪lam, y - m⟫_ℝ)
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hcdf)
        have hsq_le : ‖y - ν‖ ^ 2 ≤ ‖e' y - ν‖ ^ 2 := by have := hsq_diff y; nlinarith
        have hr_le : ‖y - ν‖ ^ p ≤ ‖e' y - ν‖ ^ p :=
          Real.rpow_le_rpow (norm_nonneg _)
            ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le) (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr_le) hf_np
    have hI_pos : 0 < ∫ y, G y := by
      rw [integral_pos_iff_support_of_nonneg hG_nn hG_int]
      have hU : IsOpen {y : EuclideanSpace ℝ ι | 0 < ⟪lam, y - m⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
      refine (hU.measure_pos volume ⟨m + lam, ?_⟩).trans_le
        (measure_mono fun y (hy : 0 < ⟪lam, y - m⟫_ℝ) ↦ (hG_pos_of y hy).ne')
      change 0 < ⟪lam, (m + lam) - m⟫_ℝ
      simpa [add_sub_cancel_left] using real_inner_self_pos.mpr hlam0
    linarith

/-- For an isotropic multivariate skew-normal distribution ($S = I$), the unit tangent vector
$\boldsymbol{\tau}_p$ along the $p$-mean trajectory ($p > 1$) is collinear with the skewness
vector $\boldsymbol{\lambda}$. -/
theorem multivariatePMeanTangent_multivariateSkewNormalMeasure_one_collinear
    (m lam : EuclideanSpace ℝ ι) {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, multivariatePMeanTangent (multivariateSkewNormalMeasure m 1 lam) p = c • lam := by
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {lam}
  let g : ℝ → EuclideanSpace ℝ ι :=
    multivariatePMean (multivariateSkewNormalMeasure m 1 lam)
  have hmem : ∀ᶠ q in 𝓝 p, g q - m ∈ K := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    obtain ⟨c, _, hc⟩ := multivariatePMean_multivariateSkewNormalMeasure_one_collinear m lam hq
    rw [hc]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hderiv : deriv g p ∈ K := by
    by_cases h : DifferentiableAt ℝ g p
    · have htend0 : Tendsto (fun t : ℝ ↦ p + t) (𝓝 0) (𝓝 p) := by
        simpa only [add_zero] using (continuous_const_add p).tendsto 0
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (g (p + t) - g p) ∈ K := by
        filter_upwards [nhdsWithin_le_nhds (htend0.eventually hmem)] with t ht
        rw [show g (p + t) - g p = (g (p + t) - m) - (g p - m) by abel]
        exact K.smul_mem _ (K.sub_mem ht hmem.self_of_nhds)
      exact K.isClosed_of_finiteDimensional.mem_of_tendsto h.hasDerivAt.tendsto_slope_zero hev
    · simp [deriv_zero_of_not_differentiableAt h]
  have htan : multivariatePMeanTangent (multivariateSkewNormalMeasure m 1 lam) p ∈ K := by
    rw [multivariatePMeanTangent_def]
    exact K.smul_mem _ hderiv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp htan
  exact ⟨c, hc.symm⟩

end MultivariateSkewNormal

end Papers.arxiv_2209_11139

end
