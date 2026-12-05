module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2210_01516.CovarianceOrdering
public import Papers.arxiv_2210_01516.CRValidity
public import Papers.arxiv_2210_01516.EmpiricalSample
public import Papers.arxiv_2210_01516.Preliminaries
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Randomisation Central Limit Theorem (Theorem 5)

This module formalizes Theorem 5 of Łazęcka, Kołodziejek, and Mielniczuk
under standard Lean axioms. Given a discrete joint distribution `p : PMF (𝒳 × 𝒴 × 𝒵)` with
full support and known conditional distribution `condPMFXGivenZ p hp`, Conditional Randomisation
(CR) resamples $X_i^* \sim p(\cdot \mid Z_i)$ independently while holding $(Y_i, Z_i)_{i=1}^n$
fixed. Using the multivariate triangular-array Lindeberg–Feller central limit theorem applied to
the coordinate summands under `crResampleMeasure`, we prove both the deterministic
good-sample-path weak limit and the almost-sure conditional weak limit for i.i.d. observations:
$$\sqrt{n}\,(\hat p^* - \hat p_{tci}) \xrightarrow{d} \mathcal{N}(0, \tilde\Sigma).$$

## Main declarations

* `Papers.arxiv_2210_01516.crSampleCovMatrix`: exact finite-sample CR covariance matrix
  $n\,\mathrm{Cov}^*(\hat p^*)$, together with `IsGoodSamplePath.tendsto_crSampleCovMatrix`.
* `Papers.arxiv_2210_01516.crCenteredSummand`: centered $j$-th CR triangular-array summand
  whose row sum equals $\sqrt{n}(\hat p^* - \hat p_{tci})$ (`sum_crCenteredSummand_eq`), with
  uniform norm bound, `iIndepFun`, zero mean, and exact covariance sum.
* `Papers.arxiv_2210_01516.integral_empiricalProb_crResampleMeasure`,
  `Papers.arxiv_2210_01516.mul_integral_sub_empiricalProb_crResampleMeasure`,
  `Papers.arxiv_2210_01516.exists_crCovariance_ne_appendix_multinomial_witness`: exact
  finite-sample CR mean $\hat p_{tci}$ and block-diagonal covariance `crSampleCovMatrix`, together
  with a full-support binary-triple counterexample refuting the multinomial covariance formula in
  the Appendix proof.
* `Papers.arxiv_2210_01516.tendstoInDistribution_crResample_of_isGoodSamplePath`: deterministic
  good-sample-path form of Theorem 5.
* `Papers.arxiv_2210_01516.ae_tendstoInDistribution_crResample_of_iid`: almost-sure conditional
  i.i.d. form of Theorem 5.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 3.2 Theorem 5 (`\label{theorem_CR}`, lines 345–352) and Appendix Proof of Theorem 5
  (lines 829–872): `crSampleCovMatrix`, `crCenteredSummand`,
  `integral_empiricalProb_crResampleMeasure`, `mul_integral_sub_empiricalProb_crResampleMeasure`,
  `tendstoInDistribution_crResample_of_isGoodSamplePath`,
  `ae_tendstoInDistribution_crResample_of_iid`.

## Formalization notes

In `arXiv:2210.01516v2`, Appendix lines 839–845 write that $\hat p^*$ follows a multinomial law
with covariance $\frac{1}{n}(\delta - \hat p_{tci})\hat p_{tci}$. Under Conditional
Randomisation, $(Y_i, Z_i)$ are held fixed rather than resampled, so cells with
$(y, z) \neq (y', z')$ are conditionally independent and have zero covariance; the true scaled
conditional covariance matrix is the block-diagonal `crSampleCovMatrix p sample`
(`mul_integral_sub_empiricalProb_crResampleMeasure`, converging to `crCovMatrix p` by
`IsGoodSamplePath.tendsto_crSampleCovMatrix`), and
`exists_crCovariance_ne_appendix_multinomial_witness` exhibits a full-support counterexample on
`Fin 2 × Fin 2 × Fin 1` where both diagonal and off-diagonal entries disagree with lines 842–845.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01516
open scoped Papers.arxiv_2210_01516

/-! ### 1. Finite-Sample CR Covariance Matrix and Convergence -/

section SampleCovMatrix

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]

/-- Exact finite-sample Conditional Randomisation covariance matrix
$n\,\mathrm{Cov}^*(\hat{p}^*(x, y, z), \hat{p}^*(x', y', z'))$: block-diagonal across $(y, z)$
with $(y, z)$-block $(n(y, z) / n)$ times `multinomialCenteredCov (condProbXGivenZ p · z)`. -/
def crSampleCovMatrix (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ :=
  Matrix.of fun a b ↦
    if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then
      ((sampleCountYZ sample a.2.1 a.2.2 : ℝ) / (n : ℝ)) *
        multinomialCenteredCov (condProbXGivenZ p · a.2.2) a.1 b.1
    else 0

/-- Definitional unfolding of `crSampleCovMatrix`. -/
theorem crSampleCovMatrix_def (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    crSampleCovMatrix p sample = Matrix.of fun a b ↦
      if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then
        ((sampleCountYZ sample a.2.1 a.2.2 : ℝ) / (n : ℝ)) *
          multinomialCenteredCov (condProbXGivenZ p · a.2.2) a.1 b.1
      else 0 := by rfl

/-- Entrywise evaluation of `crSampleCovMatrix`. -/
@[simp, grind =]
theorem crSampleCovMatrix_apply (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (a b : 𝒳 × 𝒴 × 𝒵) :
    crSampleCovMatrix p sample a b =
      if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then
        ((sampleCountYZ sample a.2.1 a.2.2 : ℝ) / (n : ℝ)) *
          multinomialCenteredCov (condProbXGivenZ p · a.2.2) a.1 b.1
      else 0 := by rfl

/-- Along any good sample path `IsGoodSamplePath p seq`, the finite-sample CR covariance matrix
`crSampleCovMatrix` converges entrywise to `crCovMatrix p`. -/
theorem IsGoodSamplePath.tendsto_crSampleCovMatrix {p : PMF (𝒳 × 𝒴 × 𝒵)}
    {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (h : IsGoodSamplePath p seq) (a b : 𝒳 × 𝒴 × 𝒵) :
    Tendsto (fun n : ℕ ↦ crSampleCovMatrix p (fun i : Fin n ↦ seq i) a b)
      atTop (𝓝 (crCovMatrix p a b)) := by
  rcases a with ⟨x, y, z⟩
  rcases b with ⟨x', y', z'⟩
  rw [crCovMatrix_eq_block]
  by_cases hyz : y = y' ∧ z = z'
  · rcases hyz with ⟨rfl, rfl⟩
    simp only [crSampleCovMatrix_apply, and_self, ↓reduceIte]
    exact (h.tendsto_sampleCountYZ_div y z).mul tendsto_const_nhds
  · simp only [crSampleCovMatrix_apply, hyz, ↓reduceIte]
    exact tendsto_const_nhds

end SampleCovMatrix

/-! ### 2. Triangular-Array Representation under `crResampleMeasure` -/

section CenteredSummand

variable {𝒳 𝒴 𝒵 : Type*}

private lemma condProbXGivenZ_le_one [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) : condProbXGivenZ p x z ≤ 1 := by
  rw [condProbXGivenZ_def]
  by_cases hz : marginalZ p z = 0
  · simp [hz]
  · exact div_le_one_of_le₀ (marginalXZ_le_marginalZ p x z) (marginalZ_nonneg p z)

/-- The `j`-th centered and $n^{-1/2}$-scaled Conditional Randomisation summand in
`EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)` for `j < n`, vanishing for `n ≤ j`. -/
def crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  if hj : j < n then
    WithLp.toLp 2 fun w ↦
      ((if s ⟨j, hj⟩ = w then (1 : ℝ) else 0) -
        if (seq j).2 = w.2 then condProbXGivenZ p w.1 w.2.2 else 0) / Real.sqrt (n : ℝ)
  else 0

/-- Definitional unfolding of `crCenteredSummand`. -/
theorem crCenteredSummand_def [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
    crCenteredSummand p seq n j s =
      if hj : j < n then
        WithLp.toLp 2 fun w ↦
          ((if s ⟨j, hj⟩ = w then (1 : ℝ) else 0) -
            if (seq j).2 = w.2 then condProbXGivenZ p w.1 w.2.2 else 0) / Real.sqrt (n : ℝ)
      else 0 := by rfl

/-- Coordinatewise evaluation of `crCenteredSummand`. -/
@[simp, grind =]
theorem crCenteredSummand_apply [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    crCenteredSummand p seq n j s w =
      if hj : j < n then
        ((if s ⟨j, hj⟩ = w then (1 : ℝ) else 0) -
          if (seq j).2 = w.2 then condProbXGivenZ p w.1 w.2.2 else 0) / Real.sqrt (n : ℝ)
      else 0 := by
  by_cases hj : j < n <;> simp [crCenteredSummand, hj]

private def crCenteredSummandCoord [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (yz : 𝒴 × 𝒵) (n : ℕ) (u : 𝒳 × 𝒴 × 𝒵) :
    EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦
    ((if u = w then (1 : ℝ) else 0) -
      if yz = w.2 then condProbXGivenZ p w.1 w.2.2 else 0) / Real.sqrt (n : ℝ)

private lemma crCenteredSummand_eq_coord [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) {n j : ℕ} (hj : j < n)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
    crCenteredSummand p seq n j s = crCenteredSummandCoord p (seq j).2 n (s ⟨j, hj⟩) := by
  ext w; simp [crCenteredSummand_apply, hj, crCenteredSummandCoord]

/-- The row sum of `crCenteredSummand p seq n j s` over `j < n` equals
$\sqrt{n}(\hat{p}^*(s) - \hat{p}_{tci}(p, \mathrm{seq}_n))$. -/
theorem sum_crCenteredSummand_eq [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
    ∑ j ∈ Finset.range n, crCenteredSummand p seq n j s =
      Real.sqrt (n : ℝ) •
        (empiricalProb s - empiricalTrueCIProb p (fun i : Fin n ↦ seq i)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, empiricalProb_apply, empiricalTrueCIProb_eq]
    have hsum :
        ∑ j : Fin n, crCenteredSummand p seq n j.1 s w =
          ((sampleCountXYZ s w.1 w.2.1 w.2.2 : ℝ) -
            condProbXGivenZ p w.1 w.2.2 *
              (sampleCountYZ (fun i : Fin n ↦ seq i) w.2.1 w.2.2 : ℝ)) /
            Real.sqrt (n : ℝ) := by
      simp only [crCenteredSummand_apply, Fin.isLt, ↓reduceDIte]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      congr 1
      rcases w with ⟨x, y, z⟩
      have hc1 : (sampleCountXYZ s x y z : ℝ) =
          ∑ j : Fin n, if s j = (x, y, z) then 1 else 0 := by
        rw [sampleCountXYZ_eq_card_filter, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      have hc2 : condProbXGivenZ p x z *
          (sampleCountYZ (fun i : Fin n ↦ seq i) y z : ℝ) =
          ∑ j : Fin n, if (seq j.1).2 = (y, z) then condProbXGivenZ p x z else 0 := by
        rw [sampleCountYZ_eq_card_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Prod.ext_iff]
      rw [hc1, hc2]
    rw [hsum]; field_simp [hr]; rw [Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma sum_crCenteredSummand_apply [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    ∑ j ∈ Finset.range n, crCenteredSummand p seq n j s w =
      Real.sqrt (n : ℝ) *
        (empiricalProb s w - empiricalTrueCIProb p (fun i : Fin n ↦ seq i) w) := by
  have h := congrArg (fun v : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ v w)
    (sum_crCenteredSummand_eq p seq n s)
  simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] using h

private lemma abs_crCenteredSummand_apply_le [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    |crCenteredSummand p seq n j s w| ≤ 1 / Real.sqrt (n : ℝ) := by
  by_cases hj : j < n
  · simp only [crCenteredSummand_apply, hj, ↓reduceDIte, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : (if s ⟨j, hj⟩ = w then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by
      split_ifs <;> norm_num
    have h2 : (if (seq j).2 = w.2 then condProbXGivenZ p w.1 w.2.2 else 0) ∈ Set.Icc 0 1 := by
      split_ifs
      · exact ⟨condProbXGivenZ_nonneg p w.1 w.2.2, condProbXGivenZ_le_one p w.1 w.2.2⟩
      · norm_num
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩) (Real.sqrt_nonneg _)
  · simp only [crCenteredSummand_apply, hj, ↓reduceDIte, abs_zero]
    positivity

/-- Uniform Euclidean norm bound on `crCenteredSummand`. -/
theorem norm_crCenteredSummand_le [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
    ‖crCenteredSummand p seq n j s‖ ≤
      Real.sqrt (Fintype.card (𝒳 × 𝒴 × 𝒵) : ℝ) / Real.sqrt (n : ℝ) := by
  have hnorm_sq : ‖crCenteredSummand p seq n j s‖ ^ 2 ≤
      (Real.sqrt (Fintype.card (𝒳 × 𝒴 × 𝒵) : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ w : 𝒳 × 𝒴 × 𝒵, ‖crCenteredSummand p seq n j s w‖ ^ 2
          = ∑ w : 𝒳 × 𝒴 × 𝒵, |crCenteredSummand p seq n j s w| ^ 2 := by
            simp [Real.norm_eq_abs]
      _ ≤ ∑ _w : 𝒳 × 𝒴 × 𝒵, (1 / Real.sqrt (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun w _ ↦ pow_le_pow_left₀ (abs_nonneg _)
              (abs_crCenteredSummand_apply_le p seq n j s w) 2
      _ = (Real.sqrt (Fintype.card (𝒳 × 𝒴 × 𝒵) : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, div_pow, one_pow]
            simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
            rw [mul_one_div]
  exact le_of_sq_le_sq hnorm_sq (by positivity)

/-- Measurability of `crCenteredSummand p seq n j`. -/
theorem measurable_crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ) :
    Measurable (crCenteredSummand p seq n j) := by
  by_cases hj : j < n
  · have heq : crCenteredSummand p seq n j =
        crCenteredSummandCoord p (seq j).2 n ∘ fun s ↦ s ⟨j, hj⟩ := by
      ext s w
      exact congrArg (fun v : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ v w)
        (crCenteredSummand_eq_coord p seq hj s)
    rw [heq]
    exact (measurable_of_countable _).comp (measurable_pi_apply (⟨j, hj⟩ : Fin n))
  · have hzero : crCenteredSummand p seq n j = 0 := by ext s w; simp [crCenteredSummand_apply, hj]
    rw [hzero]; exact measurable_const

private lemma memLp_crCenteredSummand_apply [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (κ : 𝒵 → PMF 𝒳) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ)
    (w : 𝒳 × 𝒴 × 𝒵) :
    MemLp (fun s ↦ crCenteredSummand p seq n j s w) 2
      (crResampleMeasure κ (fun i : Fin n ↦ seq i)) := by
  refine MemLp.of_bound ?_ (1 / Real.sqrt (n : ℝ)) (ae_of_all _ fun s ↦ by
    simpa [Real.norm_eq_abs] using abs_crCenteredSummand_apply_le p seq n j s w)
  by_cases hj : j < n
  · have heq : (fun s ↦ crCenteredSummand p seq n j s w) =
        (fun u ↦ crCenteredSummandCoord p (seq j).2 n u w) ∘ fun s ↦ s ⟨j, hj⟩ := by
      ext s
      exact congrArg (fun v : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ v w)
        (crCenteredSummand_eq_coord p seq hj s)
    rw [heq]
    exact ((measurable_of_countable _).comp
      (measurable_pi_apply (⟨j, hj⟩ : Fin n))).aestronglyMeasurable
  · have hzero : (fun s ↦ crCenteredSummand p seq n j s w) = 0 := by
      ext s; simp [crCenteredSummand_apply, hj]
    rw [hzero]; exact aestronglyMeasurable_const

/-- `MemLp _ 2` integrability of `crCenteredSummand p seq n j` under `crResampleMeasure`. -/
theorem memLp_crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (κ : 𝒵 → PMF 𝒳) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n j : ℕ) :
    MemLp (crCenteredSummand p seq n j) 2
      (crResampleMeasure κ (fun i : Fin n ↦ seq i)) :=
  MemLp.of_bound (measurable_crCenteredSummand p seq n j).aestronglyMeasurable
    (Real.sqrt (Fintype.card (𝒳 × 𝒴 × 𝒵) : ℝ) / Real.sqrt (n : ℝ))
    (ae_of_all _ (norm_crCenteredSummand_le p seq n j))

/-- Row-wise mutual independence of `crCenteredSummand p seq n` under `crResampleMeasure`. -/
theorem iIndepFun_crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (κ : 𝒵 → PMF 𝒳) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) (n : ℕ) :
    iIndepFun ((Finset.range n).restrict (crCenteredSummand p seq n))
      (crResampleMeasure κ (fun i : Fin n ↦ seq i)) := by
  have hind_pi : iIndepFun (fun (i : Fin n) (s : Fin n → 𝒳 × 𝒴 × 𝒵) ↦ s i)
      (crResampleMeasure κ (fun i : Fin n ↦ seq i)) := by
    rw [crResampleMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let emb : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
  have hemb : Injective emb := fun a b h ↦ Subtype.ext (congrArg Fin.val h)
  have hind_comp := (hind_pi.precomp hemb).comp (fun j ↦ crCenteredSummandCoord p (seq j.1).2 n)
    fun _ ↦ measurable_of_countable _
  have heq : (Finset.range n).restrict (crCenteredSummand p seq n) =
      fun j : Finset.range n ↦ crCenteredSummandCoord p (seq j.1).2 n ∘ fun s ↦ s (emb j) := by
    funext j s; exact crCenteredSummand_eq_coord p seq (Finset.mem_range.mp j.2) s
  rwa [heq]

private lemma integral_eval_crResampleMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    {n j : ℕ} (hj : j < n) (f : 𝒳 × 𝒴 × 𝒵 → E) :
    ∫ s, f (s ⟨j, hj⟩)
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) =
      ∑ x : 𝒳, condProbXGivenZ p x (seq j).2.2 • f (x, (seq j).2.1, (seq j).2.2) := by
  let ι_j : 𝒳 → 𝒳 × 𝒴 × 𝒵 := fun x ↦ (x, (seq j).2.1, (seq j).2.2)
  let μ_coord : Fin n → Measure (𝒳 × 𝒴 × 𝒵) := fun i ↦
    ((condPMFXGivenZ p hp (seq i.1).2.2).map fun x ↦ (x, (seq i.1).2.1, (seq i.1).2.2)).toMeasure
  have hι_meas : Measurable ι_j := measurable_of_countable ι_j
  have hf_meas : Measurable f := measurable_of_countable f
  have heval_map :
      (crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)).map
          (Function.eval ⟨j, hj⟩) =
        (condPMFXGivenZ p hp (seq j).2.2).toMeasure.map ι_j := by
    rw [crResampleMeasure_def]
    change (Measure.pi μ_coord).map (Function.eval ⟨j, hj⟩) = _
    rw [(measurePreserving_eval μ_coord ⟨j, hj⟩).map_eq,
      PMF.toMeasure_map ι_j (condPMFXGivenZ p hp (seq j).2.2) hι_meas]
  rw [← integral_map (measurable_pi_apply (⟨j, hj⟩ : Fin n)).aemeasurable
      hf_meas.aestronglyMeasurable, heval_map,
    integral_map hι_meas.aemeasurable hf_meas.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    toReal_condPMFXGivenZ_apply]

private lemma integral_crCenteredSummand_apply [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    {n j : ℕ} (hj : j < n) (w : 𝒳 × 𝒴 × 𝒵) :
    ∫ s, crCenteredSummand p seq n j s w
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) = 0 := by
  have heq : (fun s ↦ crCenteredSummand p seq n j s w) =
      fun s ↦ crCenteredSummandCoord p (seq j).2 n (s ⟨j, hj⟩) w :=
    funext fun s ↦ congrArg (fun v : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ v w)
      (crCenteredSummand_eq_coord p seq hj s)
  rw [heq, integral_eval_crResampleMeasure p hp seq hj
    (f := fun u ↦ crCenteredSummandCoord p (seq j).2 n u w)]
  rcases w with ⟨wx, wy, wz⟩
  simp_rw [smul_eq_mul]
  by_cases hyz : (seq j).2 = (wy, wz)
  · have hterm (x : 𝒳) :
        condProbXGivenZ p x (seq j).2.2 *
            crCenteredSummandCoord p (seq j).2 n (x, (seq j).2.1, (seq j).2.2) (wx, wy, wz) =
          (if x = wx then condProbXGivenZ p x wz else 0) / Real.sqrt (n : ℝ) -
            condProbXGivenZ p x wz * (condProbXGivenZ p wx wz / Real.sqrt (n : ℝ)) := by
      simp only [crCenteredSummandCoord, hyz, ↓reduceIte, Prod.mk.injEq, and_true]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      sum_condProbXGivenZ hp wz, one_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, sub_self]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : (x, (seq j).2.1, (seq j).2.2) ≠ (wx, wy, wz) := fun h ↦
      hyz (by simpa using congrArg Prod.snd h)
    simp [crCenteredSummandCoord, hne, hyz]

/-- Each `crCenteredSummand p seq n j` for `j < n` has mean `0` under `crResampleMeasure`. -/
theorem integral_crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    {n j : ℕ} (hj : j < n) :
    ∫ s, crCenteredSummand p seq n j s
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) = 0 := by
  ext w
  change EuclideanSpace.proj (𝕜 := ℝ) w
      (∫ s, crCenteredSummand p seq n j s
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i))) =
    (0 : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) w
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) w).integral_comp_comm
    ((memLp_crCenteredSummand p (condPMFXGivenZ p hp) seq n j).integrable one_le_two),
    PiLp.zero_apply]
  exact integral_crCenteredSummand_apply p hp seq hj w

/-- Exact second-moment sum of `crCenteredSummand` under `crResampleMeasure`, equaling
`crSampleCovMatrix p (fun i : Fin n ↦ seq i)`. -/
theorem sum_integral_mul_crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    (n : ℕ) (a b : 𝒳 × 𝒴 × 𝒵) :
    ∑ j ∈ Finset.range n,
      ∫ s, crCenteredSummand p seq n j s a * crCenteredSummand p seq n j s b
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) =
      crSampleCovMatrix p (fun i : Fin n ↦ seq i) a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [crSampleCovMatrix_apply]
  · have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hterm : ∀ j : Fin n,
        ∫ s, crCenteredSummand p seq n j.1 s a * crCenteredSummand p seq n j.1 s b
            ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) =
          if (seq j.1).2 = a.2 ∧ (seq j.1).2 = b.2 then
            multinomialCenteredCov (condProbXGivenZ p · a.2.2) a.1 b.1 / (n : ℝ)
          else 0 := fun j ↦ by
      have heq :
          (fun s ↦ crCenteredSummand p seq n j.1 s a * crCenteredSummand p seq n j.1 s b) =
            fun s ↦ crCenteredSummandCoord p (seq j.1).2 n (s ⟨j.1, j.isLt⟩) a *
              crCenteredSummandCoord p (seq j.1).2 n (s ⟨j.1, j.isLt⟩) b :=
        funext fun s ↦ by rw [crCenteredSummand_eq_coord p seq j.isLt s]
      rw [heq, integral_eval_crResampleMeasure p hp seq j.isLt
        (f := fun u ↦ crCenteredSummandCoord p (seq j.1).2 n u a *
          crCenteredSummandCoord p (seq j.1).2 n u b)]
      simp_rw [smul_eq_mul]
      by_cases hab : (seq j.1).2 = a.2 ∧ (seq j.1).2 = b.2
      · rcases hab with ⟨ha2, hb2⟩
        rcases a with ⟨ax, ay, az⟩
        rcases b with ⟨bx, by', bz⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ha2.symm.trans hb2)
        dsimp only
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨ha2, ha2⟩)]
        have hval (x cx : 𝒳) :
            crCenteredSummandCoord p (seq j.1).2 n (x, (seq j.1).2.1, (seq j.1).2.2)
                (cx, ay, az) =
              ((if x = cx then (1 : ℝ) else 0) - condProbXGivenZ p cx az) / √n := by
          simp [crCenteredSummandCoord, ha2]
        simp_rw [hval, div_mul_div_comm, hsq, ← mul_div_assoc, ← Finset.sum_div,
          congrArg Prod.snd ha2]
        congr 1
        have hsum_x :
            ∑ x : 𝒳, condProbXGivenZ p x az *
                (((if x = ax then (1 : ℝ) else 0) - condProbXGivenZ p ax az) *
                  ((if x = bx then (1 : ℝ) else 0) - condProbXGivenZ p bx az)) =
              ∑ x : 𝒳,
                ((if x = ax then (if x = bx then condProbXGivenZ p x az else 0) else 0) -
                  (if x = ax then condProbXGivenZ p x az * condProbXGivenZ p bx az else 0) -
                  (if x = bx then condProbXGivenZ p x az * condProbXGivenZ p ax az else 0) +
                  condProbXGivenZ p x az *
                    (condProbXGivenZ p ax az * condProbXGivenZ p bx az)) :=
          Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        rw [hsum_x, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_mul,
          sum_condProbXGivenZ hp az, multinomialCenteredCov_apply]
        simp only [Finset.mem_univ, ↓reduceIte]
        split_ifs <;> ring
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rcases not_and_or.mp hab with hna | hnb
        · have hne : (x, (seq j.1).2.1, (seq j.1).2.2) ≠ a := fun h ↦
            hna (by simpa using congrArg Prod.snd h)
          simp [crCenteredSummandCoord, hne, hna]
        · have hne : (x, (seq j.1).2.1, (seq j.1).2.2) ≠ b := fun h ↦
            hnb (by simpa using congrArg Prod.snd h)
          simp [crCenteredSummandCoord, hne, hnb]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hterm]
    rcases a with ⟨ax, ay, az⟩
    rcases b with ⟨bx, by', bz⟩
    by_cases hab2 : ay = by' ∧ az = bz
    · rcases hab2 with ⟨rfl, rfl⟩
      simp only [crSampleCovMatrix_apply, and_self, ↓reduceIte]
      have hcnt :
          ∑ j : Fin n, (if (seq j.1).2 = (ay, az) then
              multinomialCenteredCov (condProbXGivenZ p · az) ax bx / (n : ℝ) else 0) =
            (∑ j : Fin n, if (seq j.1).2.1 = ay ∧ (seq j.1).2.2 = az then (1 : ℝ) else 0) *
              (multinomialCenteredCov (condProbXGivenZ p · az) ax bx / (n : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Prod.ext_iff]
      rw [hcnt, sampleCountYZ_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring
    · have hne2 : ∀ j : Fin n, ¬ ((seq j.1).2 = (ay, az) ∧ (seq j.1).2 = (by', bz)) :=
        fun j ⟨h1, h2⟩ ↦ hab2 (Prod.ext_iff.mp (h1.symm.trans h2))
      simp [crSampleCovMatrix_apply, hab2, hne2]

private lemma tendsto_lindeberg_crCenteredSummand [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ s in {s | ε < ‖crCenteredSummand p seq n j s‖},
        ‖crCenteredSummand p seq n j s‖ ^ 2
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)))
      atTop (𝓝 0) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ Real.sqrt (Fintype.card (𝒳 × 𝒴 × 𝒵) : ℝ) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
  symm
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hemp : {s : Fin n → 𝒳 × 𝒴 × 𝒵 | ε < ‖crCenteredSummand p seq n j s‖} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (norm_crCenteredSummand_le p seq n j s).trans hn.le
  rw [hemp, setIntegral_empty]

end CenteredSummand

/-! ### 3. Exact Finite-Sample CR Moments and Appendix Discrepancy Counterexample -/

section FiniteSampleCRMoments

/-- Under `crResampleMeasure (condPMFXGivenZ p hp)`, the conditional expectation of
`empiricalProb s a` equals `empiricalTrueCIProb p (fun i : Fin n ↦ seq i) a`. -/
theorem integral_empiricalProb_crResampleMeasure {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    (n : ℕ) (a : 𝒳 × 𝒴 × 𝒵) :
    ∫ s, empiricalProb s a
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) =
      empiricalTrueCIProb p (fun i : Fin n ↦ seq i) a := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalProb_apply, sampleCountXYZ_eq_card_filter, empiricalMarginalZ_def]
  · let μ := crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)
    let c := empiricalTrueCIProb p (fun i : Fin n ↦ seq i) a
    have hr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hpt (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
        empiricalProb s a =
          c + (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, crCenteredSummand p seq n j s a := by
      have h := sum_crCenteredSummand_apply p seq n s a
      field_simp [hr]; linarith
    have hint : ∀ j ∈ Finset.range n, Integrable (fun s ↦ crCenteredSummand p seq n j s a) μ :=
      fun j _ ↦ (memLp_crCenteredSummand_apply p (condPMFXGivenZ p hp) seq n j a).integrable
        one_le_two
    simp_rw [hpt]
    rw [integral_add (integrable_const c) ((integrable_finsetSum _ hint).const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
      integral_finsetSum _ hint,
      Finset.sum_eq_zero fun j hj ↦
        integral_crCenteredSummand_apply p hp seq (Finset.mem_range.mp hj) a,
      mul_zero, add_zero]

/-- Sharp repair of the Conditional Randomisation covariance formula (`arXiv:2210.01516v2`,
`Resampling_CMI_revised.tex`, Appendix lines 842–845): the exact scaled conditional covariance
$n\,\mathrm{Cov}^*(\hat p^*(a), \hat p^*(b))$ under `crResampleMeasure` equals the block-diagonal
matrix `crSampleCovMatrix p (fun i : Fin n ↦ seq i) a b`. -/
theorem mul_integral_sub_empiricalProb_crResampleMeasure {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (seq : ℕ → 𝒳 × 𝒴 × 𝒵)
    (n : ℕ) (a b : 𝒳 × 𝒴 × 𝒵) :
    (n : ℝ) *
      ∫ s, (empiricalProb s a - empiricalTrueCIProb p (fun i : Fin n ↦ seq i) a) *
        (empiricalProb s b - empiricalTrueCIProb p (fun i : Fin n ↦ seq i) b)
        ∂(crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) =
      crSampleCovMatrix p (fun i : Fin n ↦ seq i) a b := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · simp [crSampleCovMatrix_apply]
  · let μ := crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)
    have hpt (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
        (n : ℝ) * ((empiricalProb s a - empiricalTrueCIProb p (fun i : Fin n ↦ seq i) a) *
            (empiricalProb s b - empiricalTrueCIProb p (fun i : Fin n ↦ seq i) b)) =
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
            crCenteredSummand p seq n j s a * crCenteredSummand p seq n k s b := by
      rw [← Finset.sum_mul_sum, sum_crCenteredSummand_apply, sum_crCenteredSummand_apply,
        mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hLp (j : ℕ) (w : 𝒳 × 𝒴 × 𝒵) :=
      memLp_crCenteredSummand_apply p (condPMFXGivenZ p hp) seq n j w
    have hint (j k : ℕ) :
        Integrable
          (fun s ↦ crCenteredSummand p seq n j s a * crCenteredSummand p seq n k s b) μ :=
      (hLp j a).integrable_mul (hLp k b)
    have hind_pi : iIndepFun (fun (i : Fin n) (s : Fin n → 𝒳 × 𝒴 × 𝒵) ↦ s i) μ := by
      dsimp only [μ]; rw [crResampleMeasure_def]
      exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hco (m : ℕ) (hm : m < n) (w : 𝒳 × 𝒴 × 𝒵) :
        (fun u ↦ crCenteredSummandCoord p (seq m).2 n u w) ∘
            (fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ s ⟨m, hm⟩) =
          fun s ↦ crCenteredSummand p seq n m s w :=
      funext fun s ↦ congrArg (fun v : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ v w)
        (crCenteredSummand_eq_coord p seq hm s).symm
    have hoff : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n, k ≠ j →
        ∫ s, crCenteredSummand p seq n j s a * crCenteredSummand p seq n k s b ∂μ = 0 := by
      intro j hj k hk hkj
      have hij : (⟨j, Finset.mem_range.mp hj⟩ : Fin n) ≠ ⟨k, Finset.mem_range.mp hk⟩ :=
        fun h ↦ hkj (congrArg Fin.val h).symm
      have hind_jk :
          (fun s ↦ crCenteredSummand p seq n j s a) ⟂ᵢ[μ]
            (fun s ↦ crCenteredSummand p seq n k s b) := by
        have hcomp := (hind_pi.indepFun hij).comp
          (measurable_of_countable (fun u ↦ crCenteredSummandCoord p (seq j).2 n u a))
          (measurable_of_countable (fun u ↦ crCenteredSummandCoord p (seq k).2 n u b))
        rwa [hco j (Finset.mem_range.mp hj) a, hco k (Finset.mem_range.mp hk) b] at hcomp
      rw [← Pi.mul_def, hind_jk.integral_mul_eq_mul_integral
          (hLp j a).aestronglyMeasurable (hLp k b).aestronglyMeasurable,
        integral_crCenteredSummand_apply p hp seq (Finset.mem_range.mp hj) a,
        integral_crCenteredSummand_apply p hp seq (Finset.mem_range.mp hk) b, mul_zero]
    rw [← integral_const_mul]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
    have hdiag :
        ∑ j ∈ Finset.range n, ∫ s, ∑ k ∈ Finset.range n,
            crCenteredSummand p seq n j s a * crCenteredSummand p seq n k s b ∂μ =
          ∑ j ∈ Finset.range n,
            ∫ s, crCenteredSummand p seq n j s a * crCenteredSummand p seq n j s b ∂μ :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [integral_finsetSum _ fun k _ ↦ hint j k]
        exact Finset.sum_eq_single j (hoff j hj) fun hj' ↦ False.elim (hj' hj)
    rw [hdiag]
    exact sum_integral_mul_crCenteredSummand p hp seq n a b

/-- Genuine-carrier counterexample to the multinomial covariance formula claimed in
`arXiv:2210.01516v2`, `Resampling_CMI_revised.tex`, Appendix lines 842–845: on the uniform
full-support PMF over `Fin 2 × Fin 2 × Fin 1` and sample `![(0, 0, 0), (0, 1, 0)]`, both the
diagonal variance and an off-diagonal covariance under `crResampleMeasure` differ from the
multinomial formula. -/
theorem exists_crCovariance_ne_appendix_multinomial_witness :
    ∃ (p : PMF (Fin 2 × Fin 2 × Fin 1)) (hp : ∀ w, 0 < p w)
      (sample : Fin 2 → Fin 2 × Fin 2 × Fin 1) (a b : Fin 2 × Fin 2 × Fin 1),
      a ≠ b ∧
      let μ := crResampleMeasure (condPMFXGivenZ p hp) sample
      let pTCI := empiricalTrueCIProb p sample
      (∫ s, (empiricalProb s a - pTCI a) ^ 2 ∂μ ≠ (2 : ℝ)⁻¹ * pTCI a * (1 - pTCI a)) ∧
      (∫ s, (empiricalProb s a - pTCI a) * (empiricalProb s b - pTCI b) ∂μ ≠
        -(2 : ℝ)⁻¹ * pTCI a * pTCI b) := by
  let p : PMF (Fin 2 × Fin 2 × Fin 1) :=
    PMF.ofFintype (fun _ ↦ (4 : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let sample : Fin 2 → Fin 2 × Fin 2 × Fin 1 := ![(0, 0, 0), (0, 1, 0)]
  let seq : ℕ → Fin 2 × Fin 2 × Fin 1 := fun i ↦ sample ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  have hseq : (fun i : Fin 2 ↦ seq i) = sample :=
    funext fun i ↦ congrArg sample (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have hjprob : ∀ x y z, jointProb p x y z = 1 / 4 := fun x y z ↦ by
    simp [jointProb_def, p, ENNReal.toReal_inv]
  have hmZ : marginalZ p 0 = 1 := by simp [marginalZ_def, hjprob]; norm_num
  have hcond : condProbXGivenZ p 0 0 = 1 / 2 := by
    simp [condProbXGivenZ_def, marginalXZ_def, hmZ, hjprob]; norm_num
  have hcnt0 : sampleCountYZ sample 0 0 = 1 := by rw [sampleCountYZ_eq_card_filter]; decide
  have hcnt1 : sampleCountYZ sample 1 0 = 1 := by rw [sampleCountYZ_eq_card_filter]; decide
  have hpTCIa : empiricalTrueCIProb p sample (0, 0, 0) = 1 / 4 := by
    rw [empiricalTrueCIProb_eq]; simp [hcond, hcnt0]; norm_num
  have hpTCIb : empiricalTrueCIProb p sample (0, 1, 0) = 1 / 4 := by
    rw [empiricalTrueCIProb_eq]; simp [hcond, hcnt1]; norm_num
  have hvar := mul_integral_sub_empiricalProb_crResampleMeasure p (fun _ ↦ by simp [p]) seq 2
    (0, 0, 0) (0, 0, 0)
  have hcov := mul_integral_sub_empiricalProb_crResampleMeasure p (fun _ ↦ by simp [p]) seq 2
    (0, 0, 0) (0, 1, 0)
  rw [hseq] at hvar hcov
  have hdiag_mat : crSampleCovMatrix p sample (0, 0, 0) (0, 0, 0) = 1 / 8 := by
    simp [crSampleCovMatrix_apply, multinomialCenteredCov_apply, hcnt0, hcond]; norm_num
  have hoff_mat : crSampleCovMatrix p sample (0, 0, 0) (0, 1, 0) = 0 := by
    simp [crSampleCovMatrix_apply]
  refine ⟨p, fun _ ↦ by simp [p], sample, (0, 0, 0), (0, 1, 0), by decide, ?_, ?_⟩
  · dsimp only; simp_rw [← sq] at hvar
    rw [hdiag_mat, hpTCIa] at hvar; rw [hpTCIa]; norm_num at hvar ⊢; linarith
  · dsimp only
    rw [hoff_mat, hpTCIa, hpTCIb] at hcov; rw [hpTCIa, hpTCIb]; norm_num at hcov ⊢; linarith

end FiniteSampleCRMoments

/-! ### 4. Theorem 5: Conditional Weak Limit for Conditional Randomisation -/

section CRTheorem5

/-- **Theorem 5 (`\label{theorem_CR}`, deterministic good-sample-path version)**: along any sample
path `seq` satisfying `IsGoodSamplePath p seq` under full support `∀ w, 0 < p w`, the centered
and $\sqrt{n}$-scaled Conditional Randomisation empirical proportions
$\sqrt{n}(\hat p^* - \hat p_{tci})$ converge in distribution under `crResampleMeasure` to
$\mathcal{N}(0, \tilde\Sigma)$ (`crCovMatrix p`). -/
theorem tendstoInDistribution_crResample_of_isGoodSamplePath
    {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (hgood : IsGoodSamplePath p seq) :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ Real.sqrt (n : ℝ) •
        (empiricalProb s - empiricalTrueCIProb p (fun i : Fin n ↦ seq i)))
      atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ x)
      (fun n ↦ crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i))
      (multivariateGaussian 0 (crCovMatrix p)) := by
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (P := fun n ↦ crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i))
    (X := crCenteredSummand p seq) (k := fun n ↦ n)
    (S := crCovMatrix p) (Z := (fun x : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ x))
    (posSemidef_crCovMatrix p)
    (fun n j _ ↦ memLp_crCenteredSummand p (condPMFXGivenZ p hp) seq n j)
    (fun n ↦ iIndepFun_crCenteredSummand p (condPMFXGivenZ p hp) seq n)
    (fun n j hj ↦ integral_crCenteredSummand p hp seq hj)
    (fun ε hε ↦ tendsto_lindeberg_crCenteredSummand p hp seq hε)
    (fun a b ↦ (hgood.tendsto_crSampleCovMatrix a b).congr fun n ↦
      (sum_integral_mul_crCenteredSummand p hp seq n a b).symm)
    HasLaw.id
  simpa only [sum_crCenteredSummand_eq] using hclt

/-- **Theorem 5 (`\label{theorem_CR}`, almost-sure conditional i.i.d. version)**: if
`(seq n)_{n ∈ ℕ}` are i.i.d. with full-support joint distribution `p.toMeasure` on `(Ω, P)`, then
for `P`-almost every `ω`, conditionally on `(seq i ω)_{i ∈ ℕ}`, the resampled empirical law of
$\sqrt{n}(\hat p^* - \hat p_{tci})$ under `crResampleMeasure (condPMFXGivenZ p hp)` converges in
distribution to $\mathcal{N}(0, \tilde\Sigma)$ (`crCovMatrix p`). -/
theorem ae_tendstoInDistribution_crResample_of_iid
    {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {seq : ℕ → Ω → 𝒳 × 𝒴 × 𝒵}
    (hmeas : ∀ n, Measurable (seq n)) (hindep : iIndepFun seq P)
    (hlaw : ∀ n, P.map (seq n) = p.toMeasure) :
    ∀ᵐ ω ∂P,
      TendstoInDistribution
        (fun (n : ℕ) s ↦ Real.sqrt (n : ℝ) •
          (empiricalProb s - empiricalTrueCIProb p (fun i : Fin n ↦ seq i ω)))
        atTop
        (fun x : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ x)
        (fun n ↦ crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i ω))
        (multivariateGaussian 0 (crCovMatrix p)) := by
  filter_upwards [ae_isGoodSamplePath_of_iid hmeas hindep hlaw] with ω hω
  exact tendstoInDistribution_crResample_of_isGoodSamplePath hp hω

end CRTheorem5

end Papers.arxiv_2210_01516

end
