module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harlan Campbell, Paul Gustafson, "Defining
   a credible interval is not always possible with "point-null'' priors: A lesser-known
   correlate of the Jeffreys-Lindley paradox", arXiv:2210.00029 (v2),
   https://arxiv.org/abs/2210.00029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00029.NormalMixture

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Point-Null Priors and the Incredibity Interval

Formalizes Section 3 (Part 1, lines 299–382) of Campbell and Gustafson (`arXiv:2210.00029v2`):
spike-and-slab point-null priors `p₀ δ₀ + p₁ N(0, g₁)`, point-null Bayes factor `BF₀₁` and its
`g₀ → 0⁺` limit, posterior point mass `Pr(θ = 0 | data) = Pr(M₀ | data)`, the incredibility
interval `[L, U] = [Pr(θ < 0 | data), Pr(θ ≤ 0 | data)]`, the sharp non-existence and existence
dichotomy for deterministic one-sided credible intervals, and the large-sample Jeffreys–Lindley
asymptotics showing that deterministic one-sided and equal-tailed two-sided credible intervals
eventually cease to exist for every level `α ∈ (0, 1)`.

## Main declarations

* `Papers.«arxiv-2210.00029».pointNullPrior` and `pointNullPrior_def`: spike-and-slab prior
  `p₀ δ₀ + p₁ N(0, g₁)` on `ℝ`.
* `Papers.«arxiv-2210.00029».pointNullBayesFactor` and `pointNullBayesFactor_def`: point-null
  Bayes factor `BF₀₁ = √(1 + n g₁) exp(-n g₁ z² / (2 (1 + n g₁)))`.
* `Papers.«arxiv-2210.00029».pointNullPostModelProb₀`, `pointNullPostModelProb₀_def`,
  `pointNullPostModelProb₁`, and `pointNullPostModelProb₁_def`: posterior model probabilities
  under a point-null prior.
* `Papers.«arxiv-2210.00029».pointNullPosterior` and `pointNullPosterior_def`: spike-and-slab
  model-averaged posterior measure on `ℝ`.
* `Papers.«arxiv-2210.00029».incredibilityLower`, `incredibilityLower_def`,
  `incredibilityUpper`, `incredibilityUpper_def`, `incredibilityInterval`, and
  `incredibilityInterval_def`: lower and upper bounds of the jump in the posterior CDF at `0`.
* `Papers.«arxiv-2210.00029».marginalLik_ratio_eq_pointNullBayesFactor` and
  `tendsto_normalBayesFactor_nhdsGT_zero`: marginal likelihood ratio identity and `g₀ → 0⁺` limit.
* `Papers.«arxiv-2210.00029».not_exists_upperCredible_of_mem_Ioc`,
  `not_exists_closedUpperCredible_of_mem_Ico`, `not_exists_anyUpperCredible_of_mem_Ioo`,
  `existsUnique_upperCredible_of_mem_Ioc_left`, and
  `existsUnique_upperCredible_of_mem_Ioo_right`: sharp existence/non-existence dichotomy.
* `Papers.«arxiv-2210.00029».tendsto_pointNullBayesFactor_atTop`,
  `tendsto_incredibilityLower_atTop`, `tendsto_incredibilityUpper_atTop`,
  `eventually_not_exists_upperCredible`, and `eventually_not_exists_twoSidedCredible`:
  Jeffreys–Lindley large-`n` asymptotics.

## Source correspondence

* `eq:pointnullprior`, `fig:priorpost2`, `fig:alpha_for_p_point`, `fig:cdfplot`, `fig:alpha_0005`,
  and the unnumbered Bayes factor, posterior density, and incredibility interval equations in
  `main.tex` (Section 3, lines 299–382).
-/

public section

open scoped ENNReal NNReal Real

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2210_00029

section Definitions

/-- Spike-and-slab point-null prior measure `p₀ • δ₀ + p₁ • N(0, g₁)` on `ℝ` (`eq:pointnullprior`,
`main.tex:302`). -/
noncomputable def pointNullPrior (p₀ p₁ g₁ : ℝ) : Measure ℝ :=
  twoModelPrior p₀ p₁ (Measure.dirac 0) (gaussianReal 0 (Real.toNNReal g₁))

/-- Point-null Bayes factor `BF₀₁ = √(1 + n g₁) exp(-n g₁ z² / (2 (1 + n g₁)))` comparing
`M₀ : θ = 0` against `M₁ : θ ~ N(0, g₁)` given sample size `n` and `z = √n ȳ`
(`main.tex:324`). -/
noncomputable def pointNullBayesFactor (n : ℕ) (z g₁ : ℝ) : ℝ :=
  √(1 + n * g₁) * Real.exp (-n * g₁ * z ^ 2 / (2 * (1 + n * g₁)))

/-- Posterior probability `Pr(M₀ | data)` of the point-null model `M₀ : θ = 0`. -/
noncomputable def pointNullPostModelProb₀ (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) : ℝ :=
  postModelProb₀ p₀ p₁ (pointNullBayesFactor n z g₁)

/-- Posterior probability `Pr(M₁ | data)` of the alternative model `M₁ : θ ~ N(0, g₁)`. -/
noncomputable def pointNullPostModelProb₁ (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) : ℝ :=
  postModelProb₁ p₀ p₁ (pointNullBayesFactor n z g₁)

/-- Model-averaged posterior measure `Pr(M₀ | data) δ₀ + Pr(M₁ | data) N(μ₁, v₁)` under a
point-null prior (`main.tex:330`). -/
noncomputable def pointNullPosterior (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) : Measure ℝ :=
  twoModelPrior (pointNullPostModelProb₀ p₀ p₁ n z g₁)
    (pointNullPostModelProb₁ p₀ p₁ n z g₁) (Measure.dirac 0)
    (gaussianReal (normalModelPostMean n z g₁) (Real.toNNReal (normalModelPostVar n g₁)))

/-- Lower bound `L = Pr(θ < 0 | data)` of the incredibility interval (`main.tex:372`). -/
noncomputable def incredibilityLower (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) : ℝ :=
  (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iio 0)

/-- Upper bound `U = Pr(θ ≤ 0 | data)` of the incredibility interval (`main.tex:372`). -/
noncomputable def incredibilityUpper (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) : ℝ :=
  (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iic 0)

/-- Closed incredibility interval `[Pr(θ < 0 | data), Pr(θ ≤ 0 | data)]` spanned by the jump of
the posterior CDF at `0` (`main.tex:372–375`). -/
noncomputable def incredibilityInterval (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) : Set ℝ :=
  Set.Icc (incredibilityLower p₀ p₁ n z g₁) (incredibilityUpper p₀ p₁ n z g₁)

end Definitions

section BasicAPI

lemma pointNullPrior_def (p₀ p₁ g₁ : ℝ) :
    pointNullPrior p₀ p₁ g₁ =
      twoModelPrior p₀ p₁ (Measure.dirac 0) (gaussianReal 0 (Real.toNNReal g₁)) := by
  rw [pointNullPrior]

@[simp]
lemma pointNullPrior_apply (p₀ p₁ g₁ : ℝ) (s : Set ℝ) :
    pointNullPrior p₀ p₁ g₁ s =
      ENNReal.ofReal p₀ * Measure.dirac 0 s +
        ENNReal.ofReal p₁ * gaussianReal 0 (Real.toNNReal g₁) s := by
  rw [pointNullPrior_def, twoModelPrior_apply]

lemma pointNullBayesFactor_def (n : ℕ) (z g₁ : ℝ) :
    pointNullBayesFactor n z g₁ =
      √(1 + n * g₁) * Real.exp (-n * g₁ * z ^ 2 / (2 * (1 + n * g₁))) := by
  rw [pointNullBayesFactor]

lemma pointNullPostModelProb₀_def (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    pointNullPostModelProb₀ p₀ p₁ n z g₁ = postModelProb₀ p₀ p₁ (pointNullBayesFactor n z g₁) := by
  rw [pointNullPostModelProb₀]

lemma pointNullPostModelProb₁_def (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    pointNullPostModelProb₁ p₀ p₁ n z g₁ = postModelProb₁ p₀ p₁ (pointNullBayesFactor n z g₁) := by
  rw [pointNullPostModelProb₁]

lemma pointNullPosterior_def (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    pointNullPosterior p₀ p₁ n z g₁ =
      twoModelPrior (pointNullPostModelProb₀ p₀ p₁ n z g₁)
        (pointNullPostModelProb₁ p₀ p₁ n z g₁) (Measure.dirac 0)
        (gaussianReal (normalModelPostMean n z g₁) (Real.toNNReal (normalModelPostVar n g₁))) := by
  rw [pointNullPosterior]

@[simp]
lemma pointNullPosterior_apply (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) (s : Set ℝ) :
    pointNullPosterior p₀ p₁ n z g₁ s =
      ENNReal.ofReal (pointNullPostModelProb₀ p₀ p₁ n z g₁) * Measure.dirac 0 s +
        ENNReal.ofReal (pointNullPostModelProb₁ p₀ p₁ n z g₁) *
          gaussianReal (normalModelPostMean n z g₁)
            (Real.toNNReal (normalModelPostVar n g₁)) s := by
  rw [pointNullPosterior_def, twoModelPrior_apply]

lemma incredibilityLower_def (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    incredibilityLower p₀ p₁ n z g₁ = (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iio 0) := by
  rw [incredibilityLower]

lemma incredibilityUpper_def (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    incredibilityUpper p₀ p₁ n z g₁ = (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iic 0) := by
  rw [incredibilityUpper]

lemma incredibilityInterval_def (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    incredibilityInterval p₀ p₁ n z g₁ =
      Set.Icc (incredibilityLower p₀ p₁ n z g₁) (incredibilityUpper p₀ p₁ n z g₁) := by
  rw [incredibilityInterval]

private lemma pointNullPostModelProb_add_eq_one (p₀ p₁ : ℝ) (n : ℕ) (z g₁ : ℝ) :
    pointNullPostModelProb₀ p₀ p₁ n z g₁ + pointNullPostModelProb₁ p₀ p₁ n z g₁ = 1 := by
  rw [pointNullPostModelProb₀_def, pointNullPostModelProb₁_def, postModelProb₁_def]; ring

/-- `pointNullBayesFactor n z g₁` is strictly positive whenever `0 < g₁`. -/
lemma pointNullBayesFactor_pos (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    0 < pointNullBayesFactor n z g₁ := by
  rw [pointNullBayesFactor_def]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

/-- `pointNullPostModelProb₀ p₀ p₁ n z g₁` lies in `(0, 1)` when `p₀, p₁, g₁ > 0`. -/
lemma pointNullPostModelProb₀_mem_Ioo {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    pointNullPostModelProb₀ p₀ p₁ n z g₁ ∈ Set.Ioo 0 1 :=
  postModelProb₀_mem_Ioo hp₀ hp₁ (pointNullBayesFactor_pos n z hg₁)

/-- `pointNullPostModelProb₁ p₀ p₁ n z g₁` lies in `(0, 1)` when `p₀, p₁, g₁ > 0`. -/
lemma pointNullPostModelProb₁_mem_Ioo {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    pointNullPostModelProb₁ p₀ p₁ n z g₁ ∈ Set.Ioo 0 1 :=
  postModelProb₁_mem_Ioo hp₀ hp₁ (pointNullBayesFactor_pos n z hg₁)

/-- `pointNullPosterior` is a probability measure whenever `0 < p₀`, `0 < p₁`, and `0 < g₁`. -/
theorem isProbabilityMeasure_pointNullPosterior {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    IsProbabilityMeasure (pointNullPosterior p₀ p₁ n z g₁) := by
  have h0 := pointNullPostModelProb₀_mem_Ioo hp₀ hp₁ n z hg₁
  have h1 := pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁
  rw [pointNullPosterior_def]
  exact isProbabilityMeasure_twoModelPrior h0.1.le h1.1.le
    (pointNullPostModelProb_add_eq_one p₀ p₁ n z g₁) _ _

/-- Typeclass instance for `IsProbabilityMeasure (pointNullPosterior p₀ p₁ n z g₁)`. -/
instance instIsProbabilityMeasurePointNullPosterior {p₀ p₁ : ℝ} {n : ℕ} {z g₁ : ℝ}
    [Fact (0 < p₀)] [Fact (0 < p₁)] [Fact (0 < g₁)] :
    IsProbabilityMeasure (pointNullPosterior p₀ p₁ n z g₁) :=
  isProbabilityMeasure_pointNullPosterior Fact.out Fact.out n z Fact.out

end BasicAPI

section MarginalLikelihoodAndLimit

/-- Ratio of marginal likelihoods under `M₀ : θ ~ δ₀` and `M₁ : θ ~ N(0, g₁)` equals
`pointNullBayesFactor n (zStat y) g₁` (`main.tex:324`). -/
theorem marginalLik_ratio_eq_pointNullBayesFactor {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ)
    {g₁ : ℝ} (hg₁ : 0 < g₁) :
    (∫ θ, normalLikProd y θ ∂Measure.dirac 0) /
        (∫ θ, normalLikProd y θ * gaussianPDFReal 0 (Real.toNNReal g₁) θ) =
      pointNullBayesFactor n (zStat y) g₁ := by
  rw [integral_dirac (normalLikProd y) 0, normalLikProd_eq hn y 0,
    integral_normalLikProd_mul_prior hn y hg₁, pointNullBayesFactor_def]
  simp only [zero_mul, sub_zero]
  have h1ng₁ : 0 < 1 + (n : ℝ) * g₁ := by positivity
  have hsqrt_pos : 0 < √(1 + (n : ℝ) * g₁) := Real.sqrt_pos.mpr h1ng₁
  have hpi : (√(2 * Real.pi))⁻¹ ^ n ≠ 0 := by positivity
  have hexp0 : Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) ≠ 0 := Real.exp_ne_zero _
  have hcancel :
      ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
            Real.exp (-(zStat y) ^ 2 / 2)) /
          ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
            (1 / √(1 + n * g₁)) * Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₁)))) =
        √(1 + n * g₁) *
          (Real.exp (-(zStat y) ^ 2 / 2) / Real.exp (-(zStat y) ^ 2 / (2 * (1 + n * g₁)))) := by
    field_simp [hpi, hexp0, hsqrt_pos.ne', Real.exp_ne_zero]
  rw [hcancel, ← Real.exp_sub]
  congr 2; field_simp [h1ng₁.ne']; ring

/-- As `g₀ → 0⁺`, the two-Normal Bayes factor `normalBayesFactor n z g₀ g₁` converges to
`pointNullBayesFactor n z g₁` (`main.tex:305`). -/
theorem tendsto_normalBayesFactor_nhdsGT_zero (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Tendsto (fun g₀ ↦ normalBayesFactor n z g₀ g₁) (𝓝[>] 0)
      (𝓝 (pointNullBayesFactor n z g₁)) := by
  have h1ng₁ : 0 < 1 + (n : ℝ) * g₁ := by positivity
  have hcont : ContinuousAt (fun g₀ ↦ normalBayesFactor n z g₀ g₁) 0 := by
    simp only [normalBayesFactor_def]
    refine ContinuousAt.mul
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by norm_num)))
      (Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).mul
            continuousAt_const)
          ((continuousAt_const.mul
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).mul
              continuousAt_const)
          (by positivity)))
  have hval : normalBayesFactor n z 0 g₁ = pointNullBayesFactor n z g₁ := by
    rw [normalBayesFactor_def, pointNullBayesFactor_def]
    simp only [mul_zero, add_zero, div_one, zero_sub, mul_one]; congr 2; ring
  rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end MarginalLikelihoodAndLimit

section IncredibityInterval

private noncomputable def pointNullAltPost (n : ℕ) (z g₁ : ℝ) : Measure ℝ :=
  gaussianReal (normalModelPostMean n z g₁) (Real.toNNReal (normalModelPostVar n g₁))

private instance instIsProbabilityMeasurePointNullAltPost (n : ℕ) (z g₁ : ℝ) :
    IsProbabilityMeasure (pointNullAltPost n z g₁) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))

private lemma pointNullAltPost_var_ne_zero (n : ℕ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Real.toNNReal (normalModelPostVar n g₁) ≠ 0 :=
  ne_of_gt (Real.toNNReal_pos.mpr (normalModelPostVar_pos n hg₁))

private lemma nullSingletonClass_pointNullAltPost (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    NullSingletonClass (pointNullAltPost n z g₁) :=
  nullSingletonClass_gaussianReal (pointNullAltPost_var_ne_zero n hg₁)

private lemma strictMono_cdf_pointNullAltPost (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    StrictMono (cdf (pointNullAltPost n z g₁)) := by
  have hv := pointNullAltPost_var_ne_zero n hg₁
  intro x y hxy
  have hset : Set.Iic y \ Set.Iic x = Set.Ioc x y := by
    ext t; simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]; exact and_comm
  have hdiff : cdf (pointNullAltPost n z g₁) y - cdf (pointNullAltPost n z g₁) x =
      (pointNullAltPost n z g₁).real (Set.Ioc x y) := by
    rw [cdf_eq_real, cdf_eq_real, ← hset,
      measureReal_sdiff (Set.Iic_subset_Iic.mpr hxy.le) measurableSet_Iic]
  have hpos : 0 < (pointNullAltPost n z g₁).real (Set.Ioc x y) := by
    rw [measureReal_def, pointNullAltPost, gaussianReal_apply_eq_integral _ hv _,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
        (integrable_gaussianPDFReal _ _).integrableOn]
    have hsupp : Function.support (gaussianPDFReal (normalModelPostMean n z g₁)
        (Real.toNNReal (normalModelPostVar n g₁))) = Set.univ := by
      ext t; simp [(gaussianPDFReal_pos _ _ t hv).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  linarith

private lemma pointNullPosterior_real_of_notMem {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {s : Set ℝ} (h0 : (0 : ℝ) ∉ s) :
    (pointNullPosterior p₀ p₁ n z g₁).real s =
      pointNullPostModelProb₁ p₀ p₁ n z g₁ * (pointNullAltPost n z g₁).real s := by
  have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
  rw [measureReal_def, pointNullPosterior_apply, Measure.dirac_apply 0 s,
    Set.indicator_of_notMem h0, mul_zero, zero_add, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw₁.le, ← measureReal_def, pointNullAltPost]

private lemma pointNullPosterior_real_of_mem {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) :
    (pointNullPosterior p₀ p₁ n z g₁).real s =
      pointNullPostModelProb₀ p₀ p₁ n z g₁ +
        pointNullPostModelProb₁ p₀ p₁ n z g₁ * (pointNullAltPost n z g₁).real s := by
  have hw₀ := (pointNullPostModelProb₀_mem_Ioo hp₀ hp₁ n z hg₁).1
  have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
  rw [measureReal_def, pointNullPosterior_apply, Measure.dirac_apply_of_mem h0, mul_one,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal hw₀.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₁.le,
    ← measureReal_def, pointNullAltPost]

/-- Under a point-null prior, `Pr(θ = 0 | data) = Pr(M₀ | data)` (`main.tex:319`). -/
theorem pointNullPosterior_real_singleton_zero {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    (pointNullPosterior p₀ p₁ n z g₁).real {0} = pointNullPostModelProb₀ p₀ p₁ n z g₁ := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  rw [pointNullPosterior_real_of_mem hp₀ hp₁ n z hg₁ (Set.mem_singleton 0),
    measureReal_def, hns.measure_singleton 0, ENNReal.toReal_zero, mul_zero, add_zero]

/-- Under a point-null prior, `Pr(θ ≠ 0 | data) = Pr(M₁ | data)` (`main.tex:319`). -/
theorem pointNullPosterior_real_compl_singleton_zero {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    (pointNullPosterior p₀ p₁ n z g₁).real ({0}ᶜ) = pointNullPostModelProb₁ p₀ p₁ n z g₁ := by
  have hprob := isProbabilityMeasure_pointNullPosterior hp₀ hp₁ n z hg₁
  rw [probReal_compl_eq_one_sub (measurableSet_singleton 0),
    pointNullPosterior_real_singleton_zero hp₀ hp₁ n z hg₁,
    pointNullPostModelProb₁_def, postModelProb₁_def, ← pointNullPostModelProb₀_def]

/-- Lower bound `incredibilityLower = Pr(θ < 0 | data, M₁) Pr(M₁ | data)` (`main.tex:372`). -/
theorem incredibilityLower_eq {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    incredibilityLower p₀ p₁ n z g₁ =
      pointNullPostModelProb₁ p₀ p₁ n z g₁ *
        (gaussianReal (normalModelPostMean n z g₁)
          (Real.toNNReal (normalModelPostVar n g₁))).real (Set.Iio 0) := by
  rw [incredibilityLower_def,
    pointNullPosterior_real_of_notMem hp₀ hp₁ n z hg₁ (lt_irrefl 0), pointNullAltPost]

/-- Upper bound `incredibilityUpper = incredibilityLower + Pr(M₀ | data)` (`main.tex:372`). -/
theorem incredibilityUpper_eq_add {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    incredibilityUpper p₀ p₁ n z g₁ =
      incredibilityLower p₀ p₁ n z g₁ + pointNullPostModelProb₀ p₀ p₁ n z g₁ := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  rw [incredibilityUpper_def, pointNullPosterior_real_of_mem hp₀ hp₁ n z hg₁ le_rfl,
    measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton 0)).symm,
    incredibilityLower_eq hp₀ hp₁ n z hg₁, pointNullAltPost]; ring

/-- Width `U - L` of the incredibility interval equals `Pr(M₀ | data)` (`main.tex:372–375`). -/
theorem incredibilityUpper_sub_lower {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    incredibilityUpper p₀ p₁ n z g₁ - incredibilityLower p₀ p₁ n z g₁ =
      pointNullPostModelProb₀ p₀ p₁ n z g₁ := by
  rw [incredibilityUpper_eq_add hp₀ hp₁ n z hg₁]; ring

private lemma incredibilityLower_eq_cdf {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    incredibilityLower p₀ p₁ n z g₁ =
      pointNullPostModelProb₁ p₀ p₁ n z g₁ * cdf (pointNullAltPost n z g₁) 0 := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  rw [incredibilityLower_eq hp₀ hp₁ n z hg₁, ← pointNullAltPost,
    measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton 0)), ← cdf_eq_real]

private lemma incredibilityUpper_eq_cdf {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    incredibilityUpper p₀ p₁ n z g₁ =
      pointNullPostModelProb₀ p₀ p₁ n z g₁ +
        pointNullPostModelProb₁ p₀ p₁ n z g₁ * cdf (pointNullAltPost n z g₁) 0 := by
  rw [incredibilityUpper_eq_add hp₀ hp₁ n z hg₁, incredibilityLower_eq_cdf hp₀ hp₁ n z hg₁]; ring

/-- The incredibility lower bound `L = Pr(θ < 0 | data)` is strictly positive when
`p₀, p₁, g₁ > 0`. -/
theorem incredibilityLower_pos {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    0 < incredibilityLower p₀ p₁ n z g₁ := by
  have hstrict := strictMono_cdf_pointNullAltPost n z hg₁
  rw [incredibilityLower_eq_cdf hp₀ hp₁ n z hg₁]
  exact mul_pos (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
    ((cdf_nonneg _ (-1)).trans_lt (hstrict (by norm_num : (-1 : ℝ) < 0)))

/-- The incredibility upper bound `U = Pr(θ ≤ 0 | data)` is strictly less than `1` when
`p₀, p₁, g₁ > 0`. -/
theorem incredibilityUpper_lt_one {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    incredibilityUpper p₀ p₁ n z g₁ < 1 := by
  have hstrict := strictMono_cdf_pointNullAltPost n z hg₁
  have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
  have hsum := pointNullPostModelProb_add_eq_one p₀ p₁ n z g₁
  have hcdf1 : cdf (pointNullAltPost n z g₁) 0 < 1 :=
    (hstrict (zero_lt_one : (0 : ℝ) < 1)).trans_le (cdf_le_one _ 1)
  rw [incredibilityUpper_eq_cdf hp₀ hp₁ n z hg₁]; nlinarith

end IncredibityInterval

section Dichotomy

private lemma pointNullPosterior_real_Iio_of_le_zero {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {θ : ℝ} (hθ : θ ≤ 0) :
    (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iio θ) =
      pointNullPostModelProb₁ p₀ p₁ n z g₁ * cdf (pointNullAltPost n z g₁) θ := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  rw [pointNullPosterior_real_of_notMem hp₀ hp₁ n z hg₁ (not_lt.mpr hθ),
    measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton θ)), ← cdf_eq_real]

private lemma pointNullPosterior_real_Iio_of_pos {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {θ : ℝ} (hθ : 0 < θ) :
    (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iio θ) =
      pointNullPostModelProb₀ p₀ p₁ n z g₁ +
        pointNullPostModelProb₁ p₀ p₁ n z g₁ * cdf (pointNullAltPost n z g₁) θ := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  rw [pointNullPosterior_real_of_mem hp₀ hp₁ n z hg₁ hθ,
    measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton θ)), ← cdf_eq_real]

/-- No deterministic upper one-sided credible level `Pr(θ < θ* | data) = α` exists for any
`α ∈ (L, U]` (`main.tex:337, 369–375`). -/
theorem not_exists_upperCredible_of_mem_Ioc {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ}
    (hα : α ∈ Set.Ioc (incredibilityLower p₀ p₁ n z g₁) (incredibilityUpper p₀ p₁ n z g₁)) :
    ¬ ∃ θ_star, IsUpperCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ_star := by
  have hprob := isProbabilityMeasure_pointNullPosterior hp₀ hp₁ n z hg₁
  rintro ⟨θ_star, hθ⟩
  rw [isUpperCredibleLevel_iff] at hθ
  by_cases hle : θ_star ≤ 0
  · have hmono := measureReal_mono (μ := pointNullPosterior p₀ p₁ n z g₁) (Set.Iio_subset_Iio hle)
    rw [← incredibilityLower_def] at hmono; linarith [hα.1]
  · push Not at hle
    have hstrict := strictMono_cdf_pointNullAltPost n z hg₁
    have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
    rw [pointNullPosterior_real_Iio_of_pos hp₀ hp₁ n z hg₁ hle] at hθ
    have hU := incredibilityUpper_eq_cdf hp₀ hp₁ n z hg₁
    nlinarith [hstrict hle, hα.2]

/-- No closed deterministic upper one-sided credible level `Pr(θ ≤ θ* | data) = α` exists for any
`α ∈ [L, U)` (`main.tex:337, 375`). -/
theorem not_exists_closedUpperCredible_of_mem_Ico {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ}
    (hα : α ∈ Set.Ico (incredibilityLower p₀ p₁ n z g₁) (incredibilityUpper p₀ p₁ n z g₁)) :
    ¬ ∃ θ_star, (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iic θ_star) = α := by
  have hprob := isProbabilityMeasure_pointNullPosterior hp₀ hp₁ n z hg₁
  rintro ⟨θ_star, hθ⟩
  by_cases hge : 0 ≤ θ_star
  · have hmono :=
      measureReal_mono (μ := pointNullPosterior p₀ p₁ n z g₁) (Set.Iic_subset_Iic.mpr hge)
    rw [← incredibilityUpper_def] at hmono; linarith [hα.2]
  · push Not at hge
    have hstrict := strictMono_cdf_pointNullAltPost n z hg₁
    have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
    rw [pointNullPosterior_real_of_notMem hp₀ hp₁ n z hg₁ (not_le.mpr hge), ← cdf_eq_real] at hθ
    have hL := incredibilityLower_eq_cdf hp₀ hp₁ n z hg₁
    nlinarith [hstrict hge, hα.1]

/-- For `α ∈ (L, U)`, neither `Pr(θ < θ* | data) = α` nor `Pr(θ ≤ θ* | data) = α` holds for any
deterministic `θ* : ℝ` (`main.tex:337, 369–375`). -/
theorem not_exists_anyUpperCredible_of_mem_Ioo {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ}
    (hα : α ∈ Set.Ioo (incredibilityLower p₀ p₁ n z g₁) (incredibilityUpper p₀ p₁ n z g₁)) :
    (¬ ∃ θ_star, (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iio θ_star) = α) ∧
      (¬ ∃ θ_star, (pointNullPosterior p₀ p₁ n z g₁).real (Set.Iic θ_star) = α) :=
  ⟨by simpa only [isUpperCredibleLevel_iff] using
      not_exists_upperCredible_of_mem_Ioc hp₀ hp₁ n z hg₁ ⟨hα.1, hα.2.le⟩,
    not_exists_closedUpperCredible_of_mem_Ico hp₀ hp₁ n z hg₁ ⟨hα.1.le, hα.2⟩⟩

/-- For any `α ∈ (0, L]`, there exists a unique deterministic threshold `θ* ≤ 0` with
`Pr(θ < θ* | data) = α` (`main.tex:369–375`). -/
theorem existsUnique_upperCredible_of_mem_Ioc_left {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 (incredibilityLower p₀ p₁ n z g₁)) :
    ∃! θ_star, IsUpperCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ_star := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  have hstrict := strictMono_cdf_pointNullAltPost n z hg₁
  have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
  have hL := incredibilityLower_eq_cdf hp₀ hp₁ n z hg₁
  set β := α / pointNullPostModelProb₁ p₀ p₁ n z g₁
  have hβ0 : 0 < β := div_pos hα.1 hw₁
  have hβ_le : β ≤ cdf (pointNullAltPost n z g₁) 0 := by
    rw [div_le_iff₀ hw₁, mul_comm, ← hL]; exact hα.2
  have hβ1 : β < 1 :=
    hβ_le.trans_lt ((hstrict (zero_lt_one : (0 : ℝ) < 1)).trans_le (cdf_le_one _ 1))
  set θ₀ := (pointNullAltPost n z g₁).quantile β
  have hcdf_θ₀ : cdf (pointNullAltPost n z g₁) θ₀ = β := Measure.cdf_quantile_of_noAtoms _ hβ0 hβ1
  have hθ₀_le : θ₀ ≤ 0 := (Measure.quantile_le_iff _ hβ0 hβ1).mpr hβ_le
  refine ⟨θ₀, (isUpperCredibleLevel_iff _ _ _).mpr ?_, fun θ' hθ' ↦ ?_⟩
  · rw [pointNullPosterior_real_Iio_of_le_zero hp₀ hp₁ n z hg₁ hθ₀_le, hcdf_θ₀]
    exact mul_div_cancel₀ α hw₁.ne'
  · change IsUpperCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ' at hθ'
    rw [isUpperCredibleLevel_iff] at hθ'
    have hθ'_le : θ' ≤ 0 := by
      by_contra! hgt
      have hU := incredibilityUpper_eq_cdf hp₀ hp₁ n z hg₁
      have hw₀ := (pointNullPostModelProb₀_mem_Ioo hp₀ hp₁ n z hg₁).1
      rw [pointNullPosterior_real_Iio_of_pos hp₀ hp₁ n z hg₁ hgt] at hθ'
      nlinarith [hstrict hgt, hα.2]
    rw [pointNullPosterior_real_Iio_of_le_zero hp₀ hp₁ n z hg₁ hθ'_le] at hθ'
    exact hstrict.injective (hcdf_θ₀.symm ▸ (eq_div_iff hw₁.ne').mpr (by linarith))

/-- For any `α ∈ (U, 1)`, there exists a unique deterministic threshold `θ* > 0` with
`Pr(θ < θ* | data) = α` (`main.tex:369–375`). -/
theorem existsUnique_upperCredible_of_mem_Ioo_right {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ}
    (hα : α ∈ Set.Ioo (incredibilityUpper p₀ p₁ n z g₁) 1) :
    ∃! θ_star, IsUpperCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ_star := by
  have hns := nullSingletonClass_pointNullAltPost n z hg₁
  have hstrict := strictMono_cdf_pointNullAltPost n z hg₁
  have hw₁ := (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1
  have hU := incredibilityUpper_eq_cdf hp₀ hp₁ n z hg₁
  have hsum := pointNullPostModelProb_add_eq_one p₀ p₁ n z g₁
  set β := (α - pointNullPostModelProb₀ p₀ p₁ n z g₁) / pointNullPostModelProb₁ p₀ p₁ n z g₁
  have hcdf0_lt : cdf (pointNullAltPost n z g₁) 0 < β := by rw [lt_div_iff₀ hw₁]; linarith [hα.1]
  have hβ0 : 0 < β :=
    ((cdf_nonneg _ (-1)).trans_lt (hstrict (by norm_num : (-1 : ℝ) < 0))).trans hcdf0_lt
  have hβ1 : β < 1 := by rw [div_lt_one hw₁]; linarith [hα.2]
  set θ₀ := (pointNullAltPost n z g₁).quantile β
  have hcdf_θ₀ : cdf (pointNullAltPost n z g₁) θ₀ = β := Measure.cdf_quantile_of_noAtoms _ hβ0 hβ1
  have hθ₀_pos : 0 < θ₀ := (Measure.lt_quantile_iff _ hβ0 hβ1).mpr hcdf0_lt
  refine ⟨θ₀, (isUpperCredibleLevel_iff _ _ _).mpr ?_, fun θ' hθ' ↦ ?_⟩
  · rw [pointNullPosterior_real_Iio_of_pos hp₀ hp₁ n z hg₁ hθ₀_pos, hcdf_θ₀,
      mul_div_cancel₀ _ hw₁.ne']; ring
  · change IsUpperCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ' at hθ'
    rw [isUpperCredibleLevel_iff] at hθ'
    have hθ'_pos : 0 < θ' := by
      by_contra! hle
      have hL := incredibilityLower_eq_cdf hp₀ hp₁ n z hg₁
      have hw₀ := (pointNullPostModelProb₀_mem_Ioo hp₀ hp₁ n z hg₁).1
      rw [pointNullPosterior_real_Iio_of_le_zero hp₀ hp₁ n z hg₁ hle] at hθ'
      nlinarith [hstrict.monotone hle, hα.1]
    rw [pointNullPosterior_real_Iio_of_pos hp₀ hp₁ n z hg₁ hθ'_pos] at hθ'
    exact hstrict.injective (hcdf_θ₀.symm ▸ (eq_div_iff hw₁.ne').mpr (by linarith))

end Dichotomy

section JeffreysLindleyAsymptotics

/-- Jeffreys–Lindley Bayes factor divergence (`main.tex:335`): for fixed `z : ℝ` and `0 < g₁`,
`pointNullBayesFactor n z g₁ → +∞` as `n → ∞`. -/
theorem tendsto_pointNullBayesFactor_atTop (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ pointNullBayesFactor n z g₁) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(1 + (n : ℝ) * g₁)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hg₁))
  have hexp_arg :
      Tendsto (fun n : ℕ ↦ -(n : ℝ) * g₁ * z ^ 2 / (2 * (1 + (n : ℝ) * g₁)))
        atTop (𝓝 (-z ^ 2 / 2)) := by
    have h_eq :
        ∀ᶠ n : ℕ in atTop,
          -(n : ℝ) * g₁ * z ^ 2 / (2 * (1 + (n : ℝ) * g₁)) =
            (-g₁ * z ^ 2) / (2 * ((n : ℝ)⁻¹ + g₁)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn']
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ)⁻¹ + g₁)) atTop (𝓝 (2 * (0 + g₁))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add_const g₁)
    have hlim :
        Tendsto (fun n : ℕ ↦ (-g₁ * z ^ 2) / (2 * ((n : ℝ)⁻¹ + g₁))) atTop
          (𝓝 (-g₁ * z ^ 2 / (2 * (0 + g₁)))) :=
      (tendsto_const_nhds (x := -g₁ * z ^ 2)).div hden (by positivity)
    convert hlim using 2; field_simp [hg₁.ne']; ring
  simpa [pointNullBayesFactor_def] using
    Filter.Tendsto.atTop_mul_pos (Real.exp_pos _) hsqrt
      ((Real.continuous_exp.tendsto _).comp hexp_arg)

/-- Jeffreys–Lindley posterior model selection limit (`main.tex:335`): for fixed `z : ℝ`,
`0 < p₀`, and `0 < g₁`, `Pr(M₀ | data) → 1` as `n → ∞`. -/
theorem tendsto_pointNullPostModelProb₀_atTop {p₀ : ℝ} (hp₀ : 0 < p₀) (p₁ : ℝ)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ pointNullPostModelProb₀ p₀ p₁ n z g₁) atTop (𝓝 1) := by
  have hden :
      Tendsto (fun n : ℕ ↦ p₁ / pointNullBayesFactor n z g₁ + p₀) atTop (𝓝 (0 + p₀)) :=
    ((tendsto_const_nhds (x := p₁)).div_atTop
      (tendsto_pointNullBayesFactor_atTop z hg₁)).add_const p₀
  have hlim :
      Tendsto (fun n : ℕ ↦ p₀ / (p₁ / pointNullBayesFactor n z g₁ + p₀)) atTop
        (𝓝 (p₀ / (0 + p₀))) :=
    (tendsto_const_nhds (x := p₀)).div hden (by linarith)
  simp only [zero_add, div_self hp₀.ne'] at hlim
  simpa [pointNullPostModelProb₀_def, postModelProb₀_def] using hlim

/-- For fixed `z : ℝ`, `0 < p₀`, and `0 < g₁`, `Pr(M₁ | data) → 0` as `n → ∞`
(`main.tex:375`). -/
theorem tendsto_pointNullPostModelProb₁_atTop {p₀ : ℝ} (hp₀ : 0 < p₀) (p₁ : ℝ)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ pointNullPostModelProb₁ p₀ p₁ n z g₁) atTop (𝓝 0) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pointNullPostModelProb₀_atTop hp₀ p₁ z hg₁)
  simp only [sub_self] at hsub
  simp only [pointNullPostModelProb₁_def, postModelProb₁_def, ← pointNullPostModelProb₀_def]
  exact hsub

/-- The incredibility lower bound `L_n = Pr(θ < 0 | data)` converges to `0` as `n → ∞`
(`main.tex:375`). -/
theorem tendsto_incredibilityLower_atTop {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ incredibilityLower p₀ p₁ n z g₁) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pointNullPostModelProb₁_atTop hp₀ p₁ z hg₁)
    (fun n ↦ (incredibilityLower_pos hp₀ hp₁ n z hg₁).le) (fun n ↦ ?_)
  rw [incredibilityLower_eq hp₀ hp₁ n z hg₁]
  exact mul_le_of_le_one_right (pointNullPostModelProb₁_mem_Ioo hp₀ hp₁ n z hg₁).1.le
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- The incredibility upper bound `U_n = Pr(θ ≤ 0 | data)` converges to `1` as `n → ∞`
(`main.tex:375`). -/
theorem tendsto_incredibilityUpper_atTop {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) :
    Tendsto (fun n : ℕ ↦ incredibilityUpper p₀ p₁ n z g₁) atTop (𝓝 1) := by
  have hadd := (tendsto_incredibilityLower_atTop hp₀ hp₁ z hg₁).add
    (tendsto_pointNullPostModelProb₀_atTop hp₀ p₁ z hg₁)
  simp only [zero_add] at hadd
  simpa [incredibilityUpper_eq_add hp₀ hp₁ _ z hg₁] using hadd

/-- For any fixed `z : ℝ`, `p₀, p₁, g₁ > 0`, and `α ∈ (0, 1)`, for all sufficiently large `n` there
is no deterministic upper one-sided `(1 - α)` credible interval (`main.tex:337, 375`). -/
theorem eventually_not_exists_upperCredible {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      ¬ ∃ θ_star, IsUpperCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ_star := by
  have hL := (tendsto_incredibilityLower_atTop hp₀ hp₁ z hg₁).eventually (gt_mem_nhds hα0)
  have hU := (tendsto_incredibilityUpper_atTop hp₀ hp₁ z hg₁).eventually (lt_mem_nhds hα1)
  filter_upwards [hL, hU] with n hnL hnU
  exact not_exists_upperCredible_of_mem_Ioc hp₀ hp₁ n z hg₁ ⟨hnL, hnU.le⟩

/-- For any fixed `z : ℝ`, `p₀, p₁, g₁ > 0`, and `α ∈ (0, 1)`, for all sufficiently large `n` there
is no deterministic equal-tailed two-sided `(1 - α)` credible interval (`main.tex:375`). -/
theorem eventually_not_exists_twoSidedCredible {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      ¬ ∃ θ_l θ_u, IsTwoSidedCredibleLevel (pointNullPosterior p₀ p₁ n z g₁) α θ_l θ_u := by
  have h_half :=
    eventually_not_exists_upperCredible hp₀ hp₁ z hg₁ (half_pos hα0) (by linarith)
  filter_upwards [h_half] with n hn
  rintro ⟨θ_l, θ_u, h_two⟩
  rw [isTwoSidedCredibleLevel_iff, ← isUpperCredibleLevel_iff] at h_two
  exact hn ⟨θ_l, h_two.1⟩

end JeffreysLindleyAsymptotics

end Papers.arxiv_2210_00029
