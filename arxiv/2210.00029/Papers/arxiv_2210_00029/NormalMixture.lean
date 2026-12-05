module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harlan Campbell, Paul Gustafson, "Defining
   a credible interval is not always possible with "point-null'' priors: A lesser-known
   correlate of the Jeffreys-Lindley paradox", arXiv:2210.00029 (v1),
   https://arxiv.org/abs/2210.00029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Model-Averaged Posteriors for a Mixture of Two Normals

Formalizes Section 2 of Campbell and Gustafson (`arXiv:2210.00029v1`): two-model mixture priors
and posteriors, conjugate Gaussian updating, Bayes factor `BF₀₁`, one-sided and equal-tailed
two-sided credible intervals, frequentist upper confidence bounds, and the large-sample model
selection limit distinguishing model selection from parameter estimation.

## Main declarations

* `Papers.«arxiv-2210.00029».twoModelPrior` and `twoModelPriorDensity`: two-model mixture prior
  `p₀ π₀ + p₁ π₁`.
* `Papers.«arxiv-2210.00029».normalBayesFactor`: Bayes factor `BF₀₁` comparing `N(0, g₀)` and
  `N(0, g₁)` given `n` unit-variance observations with standardized statistic `z = √n ȳ`.
* `Papers.«arxiv-2210.00029».postModelProb₀`, `postModelProb₁`, `postModelProb₀_def`, and
  `postModelProb₁_def`: posterior model probabilities from prior odds and `BF₀₁`.
* `Papers.«arxiv-2210.00029».normalMixturePosterior` and `normalMixturePosteriorDensity`:
  model-averaged posterior measure and density under two Normal priors.
* `Papers.«arxiv-2210.00029».IsUpperCredibleLevel`, `IsTwoSidedCredibleLevel`, and
  `freqLowerBound`: Bayesian credible interval levels and frequentist upper confidence bounds.
* `Papers.«arxiv-2210.00029».tendsto_normalBayesFactor_atTop` and
  `tendsto_postModelProb₁_twoNormal`: asymptotic model selection limits as `n → ∞` with `z`
  fixed, plus `not_tendsto_postModelProb₁_example_eq_upper`: disproof of the Figure 3 caption
  swap between `Pr(M₁ | data)` and `Pr(M₀ | data)`.

## Source correspondence

* `eq:post_both`, `eq:mixprior`, `eq:norm_g0`, `eq:post_mod_mix`, `eq:alpha_thetastar` in
  `main.tex` (Section 2, lines 121–295).
* Note on Figure 3 caption (`main.tex`, line 293): the caption states that `Pr(M₁ | data)`
  increases towards `0.876` for `g₀ = 0.02, g₁ = 1`, swapping `M₁` and `M₀` relative to line 275
  and `credibleplot4a.pdf`. Disproved in `not_tendsto_postModelProb₁_example_eq_upper` and noted in
  `README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal Real

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2210_00029

section Definitions

/-- Two-model mixture prior measure `p₀ • μ₀ + p₁ • μ₁` on `ℝ`. -/
noncomputable def twoModelPrior (p₀ p₁ : ℝ) (μ₀ μ₁ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal p₀ • μ₀ + ENNReal.ofReal p₁ • μ₁

/-- Two-model mixture prior density `θ ↦ p₀ * π₀ θ + p₁ * π₁ θ`. -/
def twoModelPriorDensity (p₀ p₁ : ℝ) (π₀ π₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  p₀ * π₀ θ + p₁ * π₁ θ

/-- Joint Gaussian likelihood `∏ i, f_Normal(y i, θ, 1)` for `n` unit-variance observations. -/
noncomputable def normalLikProd {n : ℕ} (y : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal θ 1 (y i)

/-- Sample mean `ȳ = (∑ i, y i) / n` of `n` observations. -/
noncomputable def sampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (∑ i, y i) / n

/-- Standardized test statistic `z = √n * ȳ`. -/
noncomputable def zStat {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  √n * sampleMean y

/-- Bayes factor `BF₀₁` comparing `M₀ : θ ~ N(0, g₀)` against `M₁ : θ ~ N(0, g₁)` given sample
size `n` and standardized statistic `z = √n ȳ`. -/
noncomputable def normalBayesFactor (n : ℕ) (z g₀ g₁ : ℝ) : ℝ :=
  √((1 + n * g₁) / (1 + n * g₀)) *
    Real.exp ((g₀ - g₁) * n * z ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁)))

/-- Posterior model probability `Pr(M₀ | data) = p₀ / (p₁ / BF₀₁ + p₀)`. -/
noncomputable def postModelProb₀ (p₀ p₁ bf₀₁ : ℝ) : ℝ :=
  p₀ / (p₁ / bf₀₁ + p₀)

/-- Posterior model probability `Pr(M₁ | data) = 1 - Pr(M₀ | data)`. -/
noncomputable def postModelProb₁ (p₀ p₁ bf₀₁ : ℝ) : ℝ :=
  1 - postModelProb₀ p₀ p₁ bf₀₁

/-- Posterior mean `z * g / (√n * (1 / n + g))` of `θ` under `M_j : θ ~ N(0, g)`. -/
noncomputable def normalModelPostMean (n : ℕ) (z g : ℝ) : ℝ :=
  z * g / (√n * (1 / (n : ℝ) + g))

/-- Posterior variance `g / (1 + g * n)` of `θ` under `M_j : θ ~ N(0, g)`. -/
noncomputable def normalModelPostVar (n : ℕ) (g : ℝ) : ℝ :=
  g / (1 + g * n)

/-- Model-averaged posterior measure on `ℝ` for two Normal priors `N(0, g₀)` and `N(0, g₁)`. -/
noncomputable def normalMixturePosterior (p₀ p₁ : ℝ) (n : ℕ) (z g₀ g₁ : ℝ) : Measure ℝ :=
  let bf := normalBayesFactor n z g₀ g₁
  twoModelPrior (postModelProb₀ p₀ p₁ bf) (postModelProb₁ p₀ p₁ bf)
    (gaussianReal (normalModelPostMean n z g₀) (Real.toNNReal (normalModelPostVar n g₀)))
    (gaussianReal (normalModelPostMean n z g₁) (Real.toNNReal (normalModelPostVar n g₁)))

/-- Model-averaged posterior density `π(θ | data)` for two Normal priors `N(0, g₀)` and
`N(0, g₁)`. -/
noncomputable def normalMixturePosteriorDensity (p₀ p₁ : ℝ) (n : ℕ) (z g₀ g₁ θ : ℝ) : ℝ :=
  let bf := normalBayesFactor n z g₀ g₁
  twoModelPriorDensity (postModelProb₀ p₀ p₁ bf) (postModelProb₁ p₀ p₁ bf)
    (gaussianPDFReal (normalModelPostMean n z g₀) (Real.toNNReal (normalModelPostVar n g₀)))
    (gaussianPDFReal (normalModelPostMean n z g₁) (Real.toNNReal (normalModelPostVar n g₁))) θ

/-- Upper one-sided credible interval `[θ*, ∞)`. -/
def upperCredibleIci (θ_star : ℝ) : Set ℝ :=
  Set.Ici θ_star

/-- Equal-tailed two-sided credible interval `[θ^{l*}, θ^{u*})`. -/
def twoSidedCredibleIco (θ_l θ_u : ℝ) : Set ℝ :=
  Set.Ico θ_l θ_u

/-- Predicate stating that `[θ*, ∞)` is an upper one-sided `(1 - α)` credible interval under `μ`,
i.e., `μ.real (Iio θ*) = α`. -/
noncomputable def IsUpperCredibleLevel (μ : Measure ℝ) (α θ_star : ℝ) : Prop :=
  μ.real (Set.Iio θ_star) = α

/-- Predicate stating that `[θ_l, θ_u)` is an equal-tailed two-sided `(1 - α)` credible interval
under `μ`, i.e., `μ.real (Iio θ_l) = α / 2` and `μ.real (Iio θ_u) = 1 - α / 2`. -/
noncomputable def IsTwoSidedCredibleLevel (μ : Measure ℝ) (α θ_l θ_u : ℝ) : Prop :=
  μ.real (Set.Iio θ_l) = α / 2 ∧ μ.real (Set.Iio θ_u) = 1 - α / 2

/-- Lower bound `CI_A = ȳ - Q_Norm(1 - A) / √n` of a frequentist upper one-sided `(1 - A)`
confidence interval. -/
noncomputable def freqLowerBound (ybar : ℝ) (n : ℕ) (A : ℝ) : ℝ :=
  ybar - (gaussianReal 0 1).quantile (1 - A) / √n

end Definitions

section BasicAPI

@[simp]
lemma twoModelPrior_apply (p₀ p₁ : ℝ) (μ₀ μ₁ : Measure ℝ) (s : Set ℝ) :
    twoModelPrior p₀ p₁ μ₀ μ₁ s = ENNReal.ofReal p₀ * μ₀ s + ENNReal.ofReal p₁ * μ₁ s := by
  simp [twoModelPrior]

@[simp]
lemma twoModelPriorDensity_apply (p₀ p₁ : ℝ) (π₀ π₁ : ℝ → ℝ) (θ : ℝ) :
    twoModelPriorDensity p₀ p₁ π₀ π₁ θ = p₀ * π₀ θ + p₁ * π₁ θ := by
  rw [twoModelPriorDensity]

lemma normalBayesFactor_def (n : ℕ) (z g₀ g₁ : ℝ) :
    normalBayesFactor n z g₀ g₁ =
      √((1 + n * g₁) / (1 + n * g₀)) *
        Real.exp ((g₀ - g₁) * n * z ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁))) := by
  rw [normalBayesFactor]

lemma postModelProb₀_def (p₀ p₁ bf₀₁ : ℝ) :
    postModelProb₀ p₀ p₁ bf₀₁ = p₀ / (p₁ / bf₀₁ + p₀) := by
  rw [postModelProb₀]

@[simp]
lemma postModelProb₁_def (p₀ p₁ bf₀₁ : ℝ) :
    postModelProb₁ p₀ p₁ bf₀₁ = 1 - postModelProb₀ p₀ p₁ bf₀₁ := by
  rw [postModelProb₁]

lemma normalModelPostMean_def (n : ℕ) (z g : ℝ) :
    normalModelPostMean n z g = z * g / (√n * (1 / (n : ℝ) + g)) := by
  rw [normalModelPostMean]

lemma normalModelPostVar_def (n : ℕ) (g : ℝ) :
    normalModelPostVar n g = g / (1 + g * n) := by
  rw [normalModelPostVar]

lemma isUpperCredibleLevel_def (μ : Measure ℝ) (α θ_star : ℝ) :
    IsUpperCredibleLevel μ α θ_star = (μ.real (Set.Iio θ_star) = α) := by
  rw [IsUpperCredibleLevel]

@[simp]
lemma isUpperCredibleLevel_iff (μ : Measure ℝ) (α θ_star : ℝ) :
    IsUpperCredibleLevel μ α θ_star ↔ μ.real (Set.Iio θ_star) = α := by
  rw [isUpperCredibleLevel_def]

lemma isTwoSidedCredibleLevel_def (μ : Measure ℝ) (α θ_l θ_u : ℝ) :
    IsTwoSidedCredibleLevel μ α θ_l θ_u =
      (μ.real (Set.Iio θ_l) = α / 2 ∧ μ.real (Set.Iio θ_u) = 1 - α / 2) := by
  rw [IsTwoSidedCredibleLevel]

@[simp]
lemma isTwoSidedCredibleLevel_iff (μ : Measure ℝ) (α θ_l θ_u : ℝ) :
    IsTwoSidedCredibleLevel μ α θ_l θ_u ↔
      μ.real (Set.Iio θ_l) = α / 2 ∧ μ.real (Set.Iio θ_u) = 1 - α / 2 := by
  rw [isTwoSidedCredibleLevel_def]

lemma freqLowerBound_def (ybar : ℝ) (n : ℕ) (A : ℝ) :
    freqLowerBound ybar n A = ybar - (gaussianReal 0 1).quantile (1 - A) / √n := by
  rw [freqLowerBound]

/-- Simplified posterior mean `√n * z * g / (1 + n * g)` for `n ≠ 0`. -/
lemma normalModelPostMean_eq {n : ℕ} (hn : n ≠ 0) (z g : ℝ) :
    normalModelPostMean n z g = √n * z * g / (1 + n * g) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
  rw [normalModelPostMean_def]
  calc
    z * g / (√(n : ℝ) * (1 / (n : ℝ) + g))
        = (√(n : ℝ) * (z * g)) / (√(n : ℝ) * (√(n : ℝ) * (1 / (n : ℝ) + g))) := by
          rw [mul_div_mul_left _ _ hsqrt]
    _ = √(n : ℝ) * z * g / (1 + n * g) := by
          congr 1
          · ring
          · calc
              √(n : ℝ) * (√(n : ℝ) * (1 / (n : ℝ) + g))
                  = (√(n : ℝ) * √(n : ℝ)) * (1 / (n : ℝ) + g) := by ring
              _ = (n : ℝ) * (1 / (n : ℝ) + g) := by rw [hsq]
              _ = 1 + n * g := by field_simp [hn_pos.ne']

/-- Posterior variance is strictly positive when `0 < g`. -/
lemma normalModelPostVar_pos (n : ℕ) {g : ℝ} (hg : 0 < g) :
    0 < normalModelPostVar n g := by
  rw [normalModelPostVar_def]
  positivity

/-- Posterior model probability `Pr(M₀ | data)` lies in `(0, 1)` when `p₀, p₁, bf₀₁ > 0`. -/
lemma postModelProb₀_mem_Ioo {p₀ p₁ bf₀₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hbf : 0 < bf₀₁) :
    postModelProb₀ p₀ p₁ bf₀₁ ∈ Set.Ioo 0 1 := by
  rw [postModelProb₀_def]
  have hden : 0 < p₁ / bf₀₁ + p₀ := by positivity
  refine ⟨div_pos hp₀ hden, ?_⟩
  rw [div_lt_one hden]
  linarith [div_pos hp₁ hbf]

/-- Posterior model probability `Pr(M₁ | data)` lies in `(0, 1)` when `p₀, p₁, bf₀₁ > 0`. -/
lemma postModelProb₁_mem_Ioo {p₀ p₁ bf₀₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hbf : 0 < bf₀₁) :
    postModelProb₁ p₀ p₁ bf₀₁ ∈ Set.Ioo 0 1 := by
  have h0 := postModelProb₀_mem_Ioo hp₀ hp₁ hbf
  rw [postModelProb₁_def]
  exact ⟨by linarith [h0.2], by linarith [h0.1]⟩

/-- Alternative odds form `Pr(M₁ | data) = p₁ / (p₀ * bf₀₁ + p₁)` for `bf₀₁ ≠ 0` and
`p₀ * bf₀₁ + p₁ ≠ 0`. -/
lemma postModelProb₁_eq_div {p₀ p₁ bf₀₁ : ℝ} (hbf : bf₀₁ ≠ 0) (hden : p₀ * bf₀₁ + p₁ ≠ 0) :
    postModelProb₁ p₀ p₁ bf₀₁ = p₁ / (p₀ * bf₀₁ + p₁) := by
  rw [postModelProb₁_def, postModelProb₀_def]
  have hrewrite : p₁ / bf₀₁ + p₀ = (p₀ * bf₀₁ + p₁) / bf₀₁ := by
    field_simp [hbf]
    ring
  rw [hrewrite]
  have hdiv_ne : (p₀ * bf₀₁ + p₁) / bf₀₁ ≠ 0 := div_ne_zero hden hbf
  field_simp [hbf, hden, hdiv_ne]
  ring

/-- Bayes factor `normalBayesFactor n z g₀ g₁` is strictly positive for `0 < g₀, 0 < g₁`. -/
lemma normalBayesFactor_pos (n : ℕ) (z : ℝ) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    0 < normalBayesFactor n z g₀ g₁ := by
  rw [normalBayesFactor_def]
  have h1 : 0 < (1 + n * g₁) / (1 + n * g₀) := by positivity
  exact mul_pos (Real.sqrt_pos.mpr h1) (Real.exp_pos _)

/-- `twoModelPrior` of two probability measures with `0 ≤ p₀, 0 ≤ p₁, p₀ + p₁ = 1` is a
probability measure. -/
lemma isProbabilityMeasure_twoModelPrior {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hsum : p₀ + p₁ = 1) (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] :
    IsProbabilityMeasure (twoModelPrior p₀ p₁ μ₀ μ₁) where
  measure_univ := by
    rw [twoModelPrior_apply, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hp₀ hp₁, hsum, ENNReal.ofReal_one]

/-- `normalMixturePosterior` is a probability measure whenever `0 < p₀, 0 < p₁, 0 < g₀, 0 < g₁`. -/
instance instIsProbabilityMeasureNormalMixturePosterior {p₀ p₁ : ℝ} {n : ℕ} {z g₀ g₁ : ℝ}
    [Fact (0 < p₀)] [Fact (0 < p₁)] [Fact (0 < g₀)] [Fact (0 < g₁)] :
    IsProbabilityMeasure (normalMixturePosterior p₀ p₁ n z g₀ g₁) := by
  have hbf := normalBayesFactor_pos n z (Fact.out : 0 < g₀) (Fact.out : 0 < g₁)
  have h0 := postModelProb₀_mem_Ioo (Fact.out : 0 < p₀) (Fact.out : 0 < p₁) hbf
  have h1 := postModelProb₁_mem_Ioo (Fact.out : 0 < p₀) (Fact.out : 0 < p₁) hbf
  exact isProbabilityMeasure_twoModelPrior h0.1.le h1.1.le (by simp [postModelProb₁_def]) _ _

end BasicAPI

section ConjugateIdentity

/-- Sum-of-squares decomposition `∑ i, (y i - θ)^2 = ∑ i, (y i - ȳ)^2 + n * (ȳ - θ)^2`. -/
lemma sum_sq_sub_eq {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) (θ : ℝ) :
    ∑ i, (y i - θ) ^ 2 = ∑ i, (y i - sampleMean y) ^ 2 + n * (sampleMean y - θ) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : ∑ i, (y i - sampleMean y) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sampleMean]
    field_simp [hn_ne]
    ring
  calc
    ∑ i, (y i - θ) ^ 2
        = ∑ i, ((y i - sampleMean y) + (sampleMean y - θ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i, ((y i - sampleMean y) ^ 2 + 2 * (y i - sampleMean y) * (sampleMean y - θ) +
          (sampleMean y - θ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i, (y i - sampleMean y) ^ 2) +
          2 * (∑ i, (y i - sampleMean y)) * (sampleMean y - θ) +
          (∑ _i : Fin n, (sampleMean y - θ) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, (y i - sampleMean y) ^ 2 + n * (sampleMean y - θ) ^ 2 := by
          rw [hsum]
          simp

/-- Product of `n` unit-variance Normal densities factors through the sample mean `ȳ` and
`z = √n ȳ`. -/
lemma normalLikProd_eq {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) (θ : ℝ) :
    normalLikProd y θ =
      (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
        Real.exp (-(zStat y - θ * √n) ^ 2 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
  rw [normalLikProd]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  have hsum := sum_sq_sub_eq hn y θ
  have hz : (zStat y - θ * √(n : ℝ)) ^ 2 = (n : ℝ) * (sampleMean y - θ) ^ 2 := by
    rw [zStat]
    calc
      (√(n : ℝ) * sampleMean y - θ * √(n : ℝ)) ^ 2
          = (√(n : ℝ) * √(n : ℝ)) * (sampleMean y - θ) ^ 2 := by ring
      _ = (n : ℝ) * (sampleMean y - θ) ^ 2 := by rw [hsq]
  calc
    ∑ i, -(y i - θ) ^ 2 / 2
        = -(∑ i, (y i - θ) ^ 2) / 2 := by
          simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    _ = -(∑ i, (y i - sampleMean y) ^ 2 + n * (sampleMean y - θ) ^ 2) / 2 := by rw [hsum]
    _ = -(∑ i, (y i - sampleMean y) ^ 2) / 2 + -(zStat y - θ * √(n : ℝ)) ^ 2 / 2 := by
          rw [hz]
          ring

/-- Pointwise density factorization for `N(0, g)` prior and unit-variance Normal sample:
`normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g) θ` is proportional to the conjugate
posterior density. -/
lemma normalLikProd_mul_prior_eq {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (θ : ℝ) :
    normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g) θ =
      ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
        (1 / √(1 + n * g)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g)))) *
        gaussianPDFReal (normalModelPostMean n (zStat y) g)
          (Real.toNNReal (normalModelPostVar n g)) θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1ng : 0 < 1 + (n : ℝ) * g := by positivity
  have hv_pos : 0 < normalModelPostVar n g := normalModelPostVar_pos n hg
  have hv_coe : (Real.toNNReal (normalModelPostVar n g) : ℝ) = g / (1 + g * n) := by
    rw [Real.coe_toNNReal _ hv_pos.le, normalModelPostVar_def]
  have hm_eq : normalModelPostMean n (zStat y) g = √(n : ℝ) * zStat y * g / (1 + n * g) :=
    normalModelPostMean_eq hn (zStat y) g
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
  rw [normalLikProd_eq hn y θ]
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ hg.le, hv_coe, hm_eq, sub_zero]
  have hsqrt_id :
      (√(2 * Real.pi * g))⁻¹ =
        (1 / √(1 + n * g)) * (√(2 * Real.pi * (g / (1 + g * n))))⁻¹ := by
    have h1 : 2 * Real.pi * g = (1 + (n : ℝ) * g) * (2 * Real.pi * (g / (1 + g * n))) := by
      field_simp [h1ng.ne']
    rw [h1, Real.sqrt_mul h1ng.le]
    field_simp [(Real.sqrt_pos.mpr h1ng).ne']
  have hexp_id :
      -(zStat y - θ * √(n : ℝ)) ^ 2 / 2 + -θ ^ 2 / (2 * g) =
        -(zStat y) ^ 2 / (2 * (1 + n * g)) +
          -(θ - √(n : ℝ) * zStat y * g / (1 + n * g)) ^ 2 / (2 * (g / (1 + g * n))) := by
    have h_expand :
        (zStat y - θ * √(n : ℝ)) ^ 2 =
          (zStat y) ^ 2 - 2 * √(n : ℝ) * zStat y * θ + (n : ℝ) * θ ^ 2 := by
      calc
        (zStat y - θ * √(n : ℝ)) ^ 2
            = (zStat y) ^ 2 - 2 * √(n : ℝ) * zStat y * θ + (√(n : ℝ) * √(n : ℝ)) * θ ^ 2 := by
              ring
        _ = (zStat y) ^ 2 - 2 * √(n : ℝ) * zStat y * θ + (n : ℝ) * θ ^ 2 := by rw [hsq]
    rw [h_expand]
    field_simp [hg.ne', h1ng.ne']
    ring_nf
    rw [Real.sq_sqrt hn_pos.le]
  calc
    (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
        Real.exp (-(zStat y - θ * √(n : ℝ)) ^ 2 / 2) *
        ((√(2 * Real.pi * g))⁻¹ * Real.exp (-θ ^ 2 / (2 * g)))
        = (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
            (√(2 * Real.pi * g))⁻¹ *
            (Real.exp (-(zStat y - θ * √(n : ℝ)) ^ 2 / 2) * Real.exp (-θ ^ 2 / (2 * g))) := by
          ring
    _ = (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
          ((1 / √(1 + n * g)) * (√(2 * Real.pi * (g / (1 + g * n))))⁻¹) *
          Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g)) +
            -(θ - √(n : ℝ) * zStat y * g / (1 + n * g)) ^ 2 / (2 * (g / (1 + g * n)))) := by
          rw [hsqrt_id, ← Real.exp_add, hexp_id]
    _ = ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
          (1 / √(1 + n * g)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g)))) *
          ((√(2 * Real.pi * (g / (1 + g * n))))⁻¹ *
            Real.exp (-(θ - √(n : ℝ) * zStat y * g / (1 + n * g)) ^ 2 /
              (2 * (g / (1 + g * n))))) := by
          rw [Real.exp_add]
          ring

/-- Marginal likelihood `∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g) θ` for
`g > 0`. -/
lemma integral_normalLikProd_mul_prior {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {g : ℝ}
    (hg : 0 < g) :
    ∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g) θ =
      (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
        (1 / √(1 + n * g)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g))) := by
  have hv_ne : Real.toNNReal (normalModelPostVar n g) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr (normalModelPostVar_pos n hg)
  simp_rw [normalLikProd_mul_prior_eq hn y hg]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv_ne, mul_one]

/-- Ratio of marginal likelihoods under `M₀ : θ ~ N(0, g₀)` and `M₁ : θ ~ N(0, g₁)` equals
`normalBayesFactor n (zStat y) g₀ g₁`. -/
theorem marginalLik_ratio_eq_normalBayesFactor {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ)
    {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    (∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₀) θ) /
        (∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₁) θ) =
      normalBayesFactor n (zStat y) g₀ g₁ := by
  rw [integral_normalLikProd_mul_prior hn y hg₀, integral_normalLikProd_mul_prior hn y hg₁,
    normalBayesFactor_def]
  have h1ng₀ : 0 < 1 + (n : ℝ) * g₀ := by positivity
  have h1ng₁ : 0 < 1 + (n : ℝ) * g₁ := by positivity
  have hpi : (√(2 * Real.pi))⁻¹ ^ n ≠ 0 := by positivity
  have hexp0 : Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) ≠ 0 := Real.exp_ne_zero _
  have hsqrt_div :
      (1 / √(1 + n * g₀)) / (1 / √(1 + n * g₁)) = √((1 + n * g₁) / (1 + n * g₀)) := by
    rw [Real.sqrt_div h1ng₁.le]
    field_simp [(Real.sqrt_pos.mpr h1ng₀).ne', (Real.sqrt_pos.mpr h1ng₁).ne']
  have hexp_div :
      Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₀))) /
          Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₁))) =
        Real.exp ((g₀ - g₁) * n * (zStat y) ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁))) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp [h1ng₀.ne', h1ng₁.ne']
    ring
  calc
    ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
          (1 / √(1 + n * g₀)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₀)))) /
        ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
          (1 / √(1 + n * g₁)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₁))))
        = ((1 / √(1 + n * g₀)) / (1 / √(1 + n * g₁))) *
            (Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₀))) /
              Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₁)))) := by
          field_simp [hpi, hexp0, (Real.sqrt_pos.mpr h1ng₀).ne',
            (Real.sqrt_pos.mpr h1ng₁).ne', Real.exp_ne_zero]
    _ = √((1 + n * g₁) / (1 + n * g₀)) *
          Real.exp ((g₀ - g₁) * n * (zStat y) ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁))) := by
          rw [hsqrt_div, hexp_div]

/-- Exact Bayes' rule equivalence (`eq:alpha_thetastar`, lines 203–205): for `0 < p₀, 0 < p₁`
and `0 < g₀, 0 < g₁`, the mixture posterior measure of any measurable set `s` equals the ratio
of weighted prior-likelihood integrals. -/
theorem normalMixturePosterior_real_eq_integral_ratio {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (normalMixturePosterior p₀ p₁ n (zStat y) g₀ g₁).real s =
      (∫ θ in s, normalLikProd y θ *
          twoModelPriorDensity p₀ p₁
            (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) /
        (∫ θ, normalLikProd y θ *
          twoModelPriorDensity p₀ p₁
            (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) := by
  have hm₀_eq := integral_normalLikProd_mul_prior hn y hg₀
  have hm₁_eq := integral_normalLikProd_mul_prior hn y hg₁
  let z := zStat y
  let bf := normalBayesFactor n z g₀ g₁
  let m₀ := ∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₀) θ
  let m₁ := ∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₁) θ
  have hm₀_eq :
      m₀ = (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
        (1 / √(1 + n * g₀)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₀))) :=
    integral_normalLikProd_mul_prior hn y hg₀
  have hm₁_eq :
      m₁ = (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
        (1 / √(1 + n * g₁)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₁))) :=
    integral_normalLikProd_mul_prior hn y hg₁
  have hm₀_pos : 0 < m₀ := by rw [hm₀_eq]; positivity
  have hm₁_pos : 0 < m₁ := by rw [hm₁_eq]; positivity
  have hbf_eq : bf = m₀ / m₁ := (marginalLik_ratio_eq_normalBayesFactor hn y hg₀ hg₁).symm
  have hbf_pos : 0 < bf := normalBayesFactor_pos n z hg₀ hg₁
  have hw₀ : 0 < postModelProb₀ p₀ p₁ bf := (postModelProb₀_mem_Ioo hp₀ hp₁ hbf_pos).1
  have hw₁ : 0 < postModelProb₁ p₀ p₁ bf := (postModelProb₁_mem_Ioo hp₀ hp₁ hbf_pos).1
  have hv₀ : Real.toNNReal (normalModelPostVar n g₀) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr (normalModelPostVar_pos n hg₀)
  have hv₁ : Real.toNNReal (normalModelPostVar n g₁) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr (normalModelPostVar_pos n hg₁)
  have hint₀ : Integrable (fun θ ↦ normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₀) θ) := by
    simp_rw [normalLikProd_mul_prior_eq hn y hg₀]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  have hint₁ : Integrable (fun θ ↦ normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₁) θ) := by
    simp_rw [normalLikProd_mul_prior_eq hn y hg₁]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  have hset :
      ∀ t : Set ℝ,
        (∫ θ in t, normalLikProd y θ *
            twoModelPriorDensity p₀ p₁
              (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) =
          p₀ * m₀ * (∫ θ in t, gaussianPDFReal (normalModelPostMean n z g₀)
              (Real.toNNReal (normalModelPostVar n g₀)) θ) +
            p₁ * m₁ * (∫ θ in t, gaussianPDFReal (normalModelPostMean n z g₁)
              (Real.toNNReal (normalModelPostVar n g₁)) θ) := by
    intro t
    have hfun :
        ∀ θ : ℝ,
          normalLikProd y θ *
              twoModelPriorDensity p₀ p₁
                (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ =
            p₀ * (normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₀) θ) +
              p₁ * (normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₁) θ) := by
      intro θ
      simp only [twoModelPriorDensity_apply]
      ring
    simp_rw [hfun]
    rw [integral_add (hint₀.const_mul p₀).restrict (hint₁.const_mul p₁).restrict,
      integral_const_mul, integral_const_mul]
    congr 1
    · simp_rw [normalLikProd_mul_prior_eq hn y hg₀]
      rw [integral_const_mul, ← hm₀_eq]
      ring
    · simp_rw [normalLikProd_mul_prior_eq hn y hg₁]
      rw [integral_const_mul, ← hm₁_eq]
      ring
  have hnum := hset s
  have hden :
      (∫ θ, normalLikProd y θ *
          twoModelPriorDensity p₀ p₁
            (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) =
        p₀ * m₀ + p₁ * m₁ := by
    have h1_g0 :
        (∫ θ, gaussianPDFReal (normalModelPostMean n z g₀)
          (Real.toNNReal (normalModelPostVar n g₀)) θ) = 1 :=
      integral_gaussianPDFReal_eq_one _ hv₀
    have h1_g1 :
        (∫ θ, gaussianPDFReal (normalModelPostMean n z g₁)
          (Real.toNNReal (normalModelPostVar n g₁)) θ) = 1 :=
      integral_gaussianPDFReal_eq_one _ hv₁
    rw [← setIntegral_univ, hset Set.univ, setIntegral_univ, setIntegral_univ, h1_g0, h1_g1]
    ring
  have h_lhs :
      (normalMixturePosterior p₀ p₁ n z g₀ g₁).real s =
        postModelProb₀ p₀ p₁ bf *
            (∫ θ in s, gaussianPDFReal (normalModelPostMean n z g₀)
              (Real.toNNReal (normalModelPostVar n g₀)) θ) +
          postModelProb₁ p₀ p₁ bf *
            (∫ θ in s, gaussianPDFReal (normalModelPostMean n z g₁)
              (Real.toNNReal (normalModelPostVar n g₁)) θ) := by
    rw [measureReal_def, normalMixturePosterior, twoModelPrior_apply,
      gaussianReal_apply_eq_integral _ hv₀ s, gaussianReal_apply_eq_integral _ hv₁ s,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hw₀.le, ENNReal.toReal_ofReal hw₁.le,
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [h_lhs, hnum, hden]
  have hw₀_eq : postModelProb₀ p₀ p₁ bf = (p₀ * m₀) / (p₀ * m₀ + p₁ * m₁) := by
    rw [postModelProb₀_def, hbf_eq]
    have hden' : p₀ * m₀ + p₁ * m₁ ≠ 0 := by positivity
    have hrewrite : p₁ / (m₀ / m₁) + p₀ = (p₀ * m₀ + p₁ * m₁) / m₀ := by
      field_simp [hm₀_pos.ne', hm₁_pos.ne']
      ring
    rw [hrewrite]
    have hdiv_ne : (p₀ * m₀ + p₁ * m₁) / m₀ ≠ 0 := div_ne_zero hden' hm₀_pos.ne'
    field_simp [hm₀_pos.ne', hden', hdiv_ne]
  have hw₁_eq : postModelProb₁ p₀ p₁ bf = (p₁ * m₁) / (p₀ * m₀ + p₁ * m₁) := by
    rw [postModelProb₁_def, hw₀_eq]
    have hden' : p₀ * m₀ + p₁ * m₁ ≠ 0 := by positivity
    field_simp [hden']
    ring
  rw [hw₀_eq, hw₁_eq]
  have hden' : p₀ * m₀ + p₁ * m₁ ≠ 0 := by positivity
  field_simp [hden']

end ConjugateIdentity

section CredibleAndConfidence

/-- For any atom-free probability measure `μ` on `ℝ` and any `α ∈ (0, 1)`, `θ* = μ.quantile α`
uniquely defines an upper one-sided `(1 - α)` credible interval `[θ*, ∞)`. -/
theorem isUpperCredibleLevel_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsUpperCredibleLevel μ α (μ.quantile α) := by
  rw [isUpperCredibleLevel_def, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)),
    ← cdf_eq_real, Measure.cdf_quantile_of_noAtoms μ h0 h1]

/-- For any atom-free probability measure `μ` on `ℝ` and any `α ∈ (0, 1)`,
`θ^{l*} = μ.quantile (α / 2)` and `θ^{u*} = μ.quantile (1 - α / 2)` define an equal-tailed
two-sided `(1 - α)` credible interval `[θ^{l*}, θ^{u*})`. -/
theorem isTwoSidedCredibleLevel_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsTwoSidedCredibleLevel μ α (μ.quantile (α / 2)) (μ.quantile (1 - α / 2)) :=
  ⟨isUpperCredibleLevel_quantile (by linarith) (by linarith),
    isUpperCredibleLevel_quantile (by linarith) (by linarith)⟩

/-- `normalMixturePosterior` has no atoms when `0 < g₀` and `0 < g₁`, so deterministic upper
and two-sided credible intervals exist at every level `α ∈ (0, 1)`. -/
theorem nullSingletonClass_normalMixturePosterior {p₀ p₁ : ℝ} {n : ℕ} {z g₀ g₁ : ℝ}
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    NullSingletonClass (normalMixturePosterior p₀ p₁ n z g₀ g₁) := by
  have hv₀ : Real.toNNReal (normalModelPostVar n g₀) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr (normalModelPostVar_pos n hg₀)
  have hv₁ : Real.toNNReal (normalModelPostVar n g₁) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr (normalModelPostVar_pos n hg₁)
  have hns₀ : NullSingletonClass
      (gaussianReal (normalModelPostMean n z g₀) (Real.toNNReal (normalModelPostVar n g₀))) :=
    nullSingletonClass_gaussianReal hv₀
  have hns₁ : NullSingletonClass
      (gaussianReal (normalModelPostMean n z g₁) (Real.toNNReal (normalModelPostVar n g₁))) :=
    nullSingletonClass_gaussianReal hv₁
  refine ⟨fun x ↦ ?_⟩
  simp [normalMixturePosterior, twoModelPrior, hns₀.measure_singleton x, hns₁.measure_singleton x]

/-- Standard normal symmetry: `Φ(-x) = 1 - Φ(x)`. -/
lemma cdf_gaussianReal_zero_one_neg (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : (gaussianReal 0 1).map (fun t ↦ -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : cdf (gaussianReal 0 1) (-x) = (gaussianReal 0 1).real (Set.Ici x) := by
    rw [cdf_eq_real]
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext t
    simp
  have h2 : (gaussianReal 0 1).real (Set.Ici x) = (gaussianReal 0 1).real (Set.Ioi x) :=
    measureReal_congr (Ioi_ae_eq_Ici' (hns.measure_singleton x)).symm
  have h3 : (gaussianReal 0 1).real (Set.Iic x) + (gaussianReal 0 1).real (Set.Ioi x) = 1 := by
    have hdisj : Disjoint (Set.Iic x) (Set.Ioi x) := Set.Iic_disjoint_Ioi le_rfl
    have hunion : Set.Iic x ∪ Set.Ioi x = Set.univ := Set.Iic_union_Ioi
    rw [← measureReal_union hdisj measurableSet_Ioi, hunion, probReal_univ]
  rw [h1, h2, cdf_eq_real]
  linarith

/-- Standard normal quantile symmetry: `Q_Norm(1 - A) = -Q_Norm(A)` for `0 < A < 1`. -/
lemma quantile_gaussianReal_zero_one_one_sub {A : ℝ} (h0 : 0 < A) (h1 : A < 1) :
    (gaussianReal 0 1).quantile (1 - A) = -(gaussianReal 0 1).quantile A := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hstrict : StrictMono (cdf (gaussianReal 0 1)) := by
    intro x y hxy
    have hset : Set.Iic y \ Set.Iic x = Set.Ioc x y := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]
      exact and_comm
    have hdiff :
        cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x =
          (gaussianReal 0 1).real (Set.Ioc x y) := by
      rw [cdf_eq_real, cdf_eq_real, ← hset,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hxy.le) measurableSet_Iic]
    have hpos : 0 < (gaussianReal 0 1).real (Set.Ioc x y) := by
      rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero _,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
          fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
        MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
          (integrable_gaussianPDFReal _ _).integrableOn]
      have hsupp : Function.support (gaussianPDFReal 0 1) = Set.univ := by
        ext t
        simp [(gaussianPDFReal_pos 0 1 t one_ne_zero).ne']
      rw [hsupp, Set.univ_inter, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
    linarith
  have hcdfA : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile A) = A :=
    Measure.cdf_quantile_of_noAtoms _ h0 h1
  have hcdf_neg : cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile A) = 1 - A := by
    rw [cdf_gaussianReal_zero_one_neg, hcdfA]
  exact Measure.quantile_eq_of_cdf_eq _ (hstrict.strictMonoOn _) hcdf_neg
    ⟨by linarith, by linarith⟩

/-- Frequentist lower bound `CI_A = ȳ - Q_Norm(1 - A) / √n = ȳ + Q_Norm(A) / √n` for
`0 < A < 1`. -/
lemma freqLowerBound_eq_add {ybar : ℝ} (n : ℕ) {A : ℝ} (h0 : 0 < A) (h1 : A < 1) :
    freqLowerBound ybar n A = ybar + (gaussianReal 0 1).quantile A / √n := by
  rw [freqLowerBound_def, quantile_gaussianReal_zero_one_one_sub h0 h1]
  ring

end CredibleAndConfidence

section AsymptoticModelSelection

/-- Asymptotic Bayes factor limit (`main.tex:275`): for fixed `z : ℝ` and `0 < g₀, 0 < g₁`,
`BF₀₁(n) → √(g₁ / g₀)` as `n → ∞`. -/
theorem tendsto_normalBayesFactor_atTop (z : ℝ) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ normalBayesFactor n z g₀ g₁) atTop (𝓝 (√(g₁ / g₀))) := by
  have hratio :
      Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) * g₁) / (1 + (n : ℝ) * g₀)) atTop (𝓝 (g₁ / g₀)) := by
    have h_eq :
        ∀ᶠ n : ℕ in atTop,
          (1 + (n : ℝ) * g₁) / (1 + (n : ℝ) * g₀) = ((n : ℝ)⁻¹ + g₁) / ((n : ℝ)⁻¹ + g₀) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn']
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden_ne : (0 : ℝ) + g₀ ≠ 0 := by linarith
    simpa [Pi.div_def] using (hinv.add_const g₁).div (hinv.add_const g₀) hden_ne
  have hexp_arg :
      Tendsto (fun n : ℕ ↦ (g₀ - g₁) * n * z ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁)))
        atTop (𝓝 0) := by
    have h_eq :
        ∀ᶠ n : ℕ in atTop,
          (g₀ - g₁) * n * z ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁)) =
            ((g₀ - g₁) * z ^ 2) * ((n : ℝ)⁻¹ / (2 * ((n : ℝ)⁻¹ + g₀) * ((n : ℝ)⁻¹ + g₁))) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn']
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden :
        Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ)⁻¹ + g₀) * ((n : ℝ)⁻¹ + g₁)) atTop
          (𝓝 (2 * (0 + g₀) * (0 + g₁))) :=
      (tendsto_const_nhds.mul (hinv.add_const g₀)).mul (hinv.add_const g₁)
    have hden_ne : 2 * (0 + g₀) * (0 + g₁) ≠ 0 := by positivity
    simpa using tendsto_const_nhds.mul (hinv.div hden hden_ne)
  have hsqrt : Tendsto (fun n : ℕ ↦ √((1 + (n : ℝ) * g₁) / (1 + (n : ℝ) * g₀)))
      atTop (𝓝 (√(g₁ / g₀))) :=
    (Real.continuous_sqrt.tendsto _).comp hratio
  have hexp : Tendsto (fun n : ℕ ↦
      Real.exp ((g₀ - g₁) * n * z ^ 2 / (2 * (1 + n * g₀) * (1 + n * g₁)))) atTop (𝓝 1) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp hexp_arg
    rw [Real.exp_zero] at hcomp
    exact hcomp
  simpa [normalBayesFactor_def] using hsqrt.mul hexp

/-- Asymptotic posterior model probability `Pr(M₁ | data) → (1 + √(g₁ / g₀))⁻¹` under equal
model priors `p₀ = p₁ = 1 / 2` (`main.tex:275`). -/
theorem tendsto_postModelProb₁_twoNormal (z : ℝ) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ postModelProb₁ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁))
      atTop (𝓝 ((1 + √(g₁ / g₀))⁻¹)) := by
  have hbf := tendsto_normalBayesFactor_atTop z hg₀ hg₁
  have hden_ne : (1 / 2 : ℝ) * √(g₁ / g₀) + 1 / 2 ≠ 0 := by positivity
  have h_eq :
      ∀ n : ℕ,
        postModelProb₁ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁) =
          (1 / 2) / ((1 / 2) * normalBayesFactor n z g₀ g₁ + 1 / 2) := fun n ↦
    postModelProb₁_eq_div (normalBayesFactor_pos n z hg₀ hg₁).ne'
      (by have := normalBayesFactor_pos n z hg₀ hg₁; positivity)
  simp_rw [h_eq]
  have hlim :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / ((1 / 2) * normalBayesFactor n z g₀ g₁ + 1 / 2))
        atTop (𝓝 ((1 / 2 : ℝ) / ((1 / 2) * √(g₁ / g₀) + 1 / 2))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.mul hbf).add tendsto_const_nhds) hden_ne
  convert hlim using 2
  field_simp
  ring

/-- Asymptotic posterior model probability `Pr(M₀ | data) → (1 + √(g₀ / g₁))⁻¹` under equal
model priors `p₀ = p₁ = 1 / 2` (`main.tex:275`). -/
theorem tendsto_postModelProb₀_twoNormal (z : ℝ) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ postModelProb₀ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁))
      atTop (𝓝 ((1 + √(g₀ / g₁))⁻¹)) := by
  have h1 := tendsto_postModelProb₁_twoNormal z hg₀ hg₁
  have h0 :
      Tendsto (fun n : ℕ ↦ postModelProb₀ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁))
        atTop (𝓝 (1 - (1 + √(g₁ / g₀))⁻¹)) := by
    have : ∀ n : ℕ,
        postModelProb₀ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁) =
          1 - postModelProb₁ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁) := by
      intro n
      simp [postModelProb₁_def]
    simp_rw [this]
    exact tendsto_const_nhds.sub h1
  convert h0 using 2
  have hsqrt_inv : √(g₀ / g₁) = (√(g₁ / g₀))⁻¹ := by
    rw [Real.sqrt_div hg₀.le, Real.sqrt_div hg₁.le, inv_div]
  rw [hsqrt_inv]
  have hpos : 0 < √(g₁ / g₀) := Real.sqrt_pos.mpr (div_pos hg₁ hg₀)
  field_simp [hpos.ne']
  ring

/-- When `0 < g₀ < g₁` and `p₀ = p₁ = 1 / 2`, for all sufficiently large `n` we have
`Pr(M₁ | data) < Pr(M₀ | data)` regardless of the fixed value of `z` (`main.tex:275`). -/
theorem eventually_postModelProb₁_lt_postModelProb₀ (z : ℝ) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀)
    (hlt : g₀ < g₁) :
    ∀ᶠ n : ℕ in atTop,
      postModelProb₁ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁) <
        postModelProb₀ (1 / 2) (1 / 2) (normalBayesFactor n z g₀ g₁) := by
  have hg₁ : 0 < g₁ := hg₀.trans hlt
  have h1 := tendsto_postModelProb₁_twoNormal z hg₀ hg₁
  have h0 := tendsto_postModelProb₀_twoNormal z hg₀ hg₁
  have hlim_lt : (1 + √(g₁ / g₀))⁻¹ < (1 + √(g₀ / g₁))⁻¹ := by
    have hgt1 : 1 < √(g₁ / g₀) := by
      rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hg₀]
      exact hlt
    have hlt1 : √(g₀ / g₁) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hg₁]
      exact hlt
    exact inv_strictAnti₀ (by positivity) (by linarith)
  exact h1.eventually_lt h0 hlim_lt

/-- Counterexample to the caption of Figure 3 (`\label{fig:tost}`, `main.tex:293`), which
states that `Pr(M₁ | data)` increases towards `0.876` for `g₀ = 0.02, g₁ = 1`: in fact,
`lim_{n→∞} Pr(M₁ | data) = (1 + √50)⁻¹ < 1 / 2 < (1 + √0.02)⁻¹` (whereas `Pr(M₀ | data)`
converges to `(1 + √0.02)⁻¹ ≈ 0.876`). -/
theorem not_tendsto_postModelProb₁_example_eq_upper (z : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦ postModelProb₁ (1 / 2) (1 / 2) (normalBayesFactor n z 0.02 1))
      atTop (𝓝 ((1 + √0.02)⁻¹)) := by
  intro hfalse
  have htrue := tendsto_postModelProb₁_twoNormal z (by norm_num : (0 : ℝ) < 0.02) zero_lt_one
  have heq : (1 + √(1 / 0.02 : ℝ))⁻¹ = (1 + √0.02)⁻¹ := tendsto_nhds_unique htrue hfalse
  have hlt : (1 + √(1 / 0.02 : ℝ))⁻¹ < (1 + √0.02)⁻¹ := by
    have h1 : (1 : ℝ) < √(1 / 0.02 : ℝ) := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have h2 : √(0.02 : ℝ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
    exact inv_strictAnti₀ (by positivity) (by linarith)
  exact hlt.ne heq

end AsymptoticModelSelection

end Papers.arxiv_2210_00029
