module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2210_09080.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2210_09080.MarkovProjections

/-!
# Maximum Likelihood Estimators for Density and Compositional Heterogeneities

This module formalizes the parametric likelihood, log-likelihood, score derivatives, rate maximum
likelihood estimator, profile stationary equations, and tail-count Fubini rearrangements for
density concentration (`zetaD`) under the Negative-Binomial model and compositional concentration
(`zetaC`) under the conditional Dirichlet-Multinomial model from Chapter 6 of
`arXiv:2210.09080v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09080».sum_range_div_eq_sum_Icc_tail`,
  `Papers.«arxiv-2210.09080».sum_range_div_eq_sum_Icc_sup`: tail-count Fubini rearrangements.
* `Papers.«arxiv-2210.09080».nbBatchLikelihood`, `Papers.«arxiv-2210.09080».nbBatchLogLikelihood`,
  `Papers.«arxiv-2210.09080».nbScoreRate`, `Papers.«arxiv-2210.09080».nbScoreConc`,
  `Papers.«arxiv-2210.09080».isMaxOn_nbBatchLogLikelihood_iff`,
  `Papers.«arxiv-2210.09080».nb_profile_mle_stationary_eq_sup`: Negative-Binomial likelihood,
  scores, strict global rate maximizer `lam = sampleMean`, and profile stationary equation.
* `Papers.«arxiv-2210.09080».dmDropletCondFactor`, `Papers.«arxiv-2210.09080».dmBatchLikelihood`,
  `Papers.«arxiv-2210.09080».dmBatchLogLikelihood`, `Papers.«arxiv-2210.09080».dmScoreConc`,
  `Papers.«arxiv-2210.09080».dm_mle_stationary_eq_sup`: conditional Dirichlet-Multinomial batch
  likelihood, log-likelihood, score, tail-count rearrangement, and stationary equation.

## Source correspondence

* `hetero_estimator_performance/density_mle.tex:16–201` (`eq:NB_full_likelihood` through
  `eq:NB_dconcentration_MLE_eq_efficient`): `nbBatchLikelihood` through
  `nb_profile_mle_stationary_eq_sup`.
* `hetero_estimator_performance/compositional_mle.tex:17–211` (`eq:DM_full_likelihood` through
  `eq:DM_cconcentration_MLE_eq`): `dmDropletCondFactor` through `dm_mle_stationary_eq_sup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_09080

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Fubini Tail-Count Rearrangements for Harmonic Score Sums -/

section TailCountFubini

private lemma sum_range_eq_sum_Icc_ite (n M : ℕ) (h : n ≤ M) (g : ℕ → ℝ) :
    (∑ ν ∈ Finset.range n, g ν) =
      ∑ m ∈ Finset.Icc 1 M, if m ≤ n then g (m - 1) else 0 := by
  induction M generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    simp [hn]
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    rcases Nat.of_le_succ h with hle | rfl
    · have hlt : ¬ M + 1 ≤ n := by omega
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hlt, zero_add, ih n hle]
    · simp only [le_refl, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ, add_comm (g M)]
      refine congrArg (· + g M) ((ih M (le_refl M)).trans (Finset.sum_congr rfl fun m hm ↦ ?_))
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hmM1 : m ≤ M + 1 := by omega
      simp [hmM, hmM1]

/-- General Fubini rearrangement converting a batch sum of prefix sums `0 ≤ ν < counts d` into a
tail-cardinality sum over `1 ≤ m ≤ M` whenever `∀ d, counts d ≤ M`. -/
theorem sum_range_mul_eq_sum_Icc_tail {δ : Type*} [Fintype δ] (counts : δ → ℕ) {M : ℕ}
    (hM : ∀ d, counts d ≤ M) (g : ℕ → ℝ) :
    (∑ d : δ, ∑ ν ∈ Finset.range (counts d), g ν) =
      ∑ m ∈ Finset.Icc 1 M,
        ((Finset.univ.filter fun d ↦ m ≤ counts d).card : ℝ) * g (m - 1) := by
  calc
    (∑ d : δ, ∑ ν ∈ Finset.range (counts d), g ν)
        = ∑ d : δ, ∑ m ∈ Finset.Icc 1 M, if m ≤ counts d then g (m - 1) else 0 :=
      Finset.sum_congr rfl fun d _ ↦ sum_range_eq_sum_Icc_ite (counts d) M (hM d) g
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ d : δ, (if m ≤ counts d then g (m - 1) else 0) :=
      Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 M,
          ((Finset.univ.filter fun d ↦ m ≤ counts d).card : ℝ) * g (m - 1) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Fubini tail-count rearrangement for reciprocal linear sums `1 / (x + ν)` for any upper bound
`M` with `∀ d, counts d ≤ M`. -/
theorem sum_range_div_eq_sum_Icc_tail {δ : Type*} [Fintype δ] (counts : δ → ℕ) {M : ℕ}
    (hM : ∀ d, counts d ≤ M) (x : ℝ) :
    (∑ d : δ, ∑ ν ∈ Finset.range (counts d), 1 / (x + (ν : ℝ))) =
      ∑ m ∈ Finset.Icc 1 M,
        ((Finset.univ.filter fun d ↦ m ≤ counts d).card : ℝ) / (x + ((m - 1 : ℕ) : ℝ)) := by
  simpa only [mul_one_div] using
    sum_range_mul_eq_sum_Icc_tail counts hM (fun ν ↦ 1 / (x + (ν : ℝ)))

/-- Specialization of `sum_range_div_eq_sum_Icc_tail` to the batch maximum
`M = Finset.univ.sup counts`. -/
theorem sum_range_div_eq_sum_Icc_sup {δ : Type*} [Fintype δ] (counts : δ → ℕ) (x : ℝ) :
    (∑ d : δ, ∑ ν ∈ Finset.range (counts d), 1 / (x + (ν : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (Finset.univ.sup counts),
        ((Finset.univ.filter fun d ↦ m ≤ counts d).card : ℝ) / (x + ((m - 1 : ℕ) : ℝ)) :=
  sum_range_div_eq_sum_Icc_tail counts (fun d ↦ Finset.le_sup (Finset.mem_univ d)) x

end TailCountFubini

/-! ### 2. Negative-Binomial Batch Likelihood, Log-Likelihood, Score, and Rate MLE -/

section NegativeBinomialMle

private lemma card_mul_sampleMean_eq_sum {δ : Type*} [Fintype δ] (X : δ → ℝ) :
    (Fintype.card δ : ℝ) * sampleMean X = ∑ d : δ, X d := by
  rw [sampleMean_def]
  by_cases h0 : Fintype.card δ = 0
  · have : IsEmpty δ := Fintype.card_eq_zero_iff.mp h0
    simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)

private lemma risingFactorial_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < risingFactorial x n := by
  rw [risingFactorial_def]
  exact Finset.prod_pos fun ν _ ↦ add_pos_of_pos_of_nonneg hx ν.cast_nonneg

private lemma log_risingFactorial {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (risingFactorial x n) = ∑ ν ∈ Finset.range n, Real.log (x + (ν : ℝ)) := by
  rw [risingFactorial_def,
    Real.log_prod fun ν _ ↦ (add_pos_of_pos_of_nonneg hx ν.cast_nonneg).ne']

private lemma hasDerivAt_log_affine_mul {c b : ℝ} {x : ℝ} (hx : 0 < x * c + b) :
    HasDerivAt (fun z ↦ Real.log (z * c + b)) (c / (x * c + b)) x := by
  have hlin : HasDerivAt (fun z ↦ z * c + b) c x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const c).add_const b
  exact hlin.log hx.ne'

/-- Full Negative-Binomial likelihood across a batch `δ` of independent droplet counts `counts d`
with rate `lam`, density concentration `zetaD`, and total strain count `S`. -/
def nbBatchLikelihood {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) : ℝ :=
  ∏ d : δ, (risingFactorial (zetaD * S) (counts d) *
    (1 + lam / (zetaD * S)) ^ (-(zetaD * S)) * (1 / (zetaD * S + lam)) ^ counts d *
    (lam ^ counts d / ((counts d).factorial : ℝ)))

theorem nbBatchLikelihood_def {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) :
    nbBatchLikelihood counts S lam zetaD =
      ∏ d : δ, (risingFactorial (zetaD * S) (counts d) *
        (1 + lam / (zetaD * S)) ^ (-(zetaD * S)) * (1 / (zetaD * S + lam)) ^ counts d *
        (lam ^ counts d / ((counts d).factorial : ℝ))) := (rfl)

/-- Full Negative-Binomial log-likelihood across a batch `δ` of droplet counts `counts d`. -/
def nbBatchLogLikelihood {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) : ℝ :=
  (∑ d : δ, ∑ ν ∈ Finset.range (counts d), Real.log (zetaD * S + (ν : ℝ))) -
    (Fintype.card δ : ℝ) * zetaD * S * Real.log (1 + lam / (zetaD * S)) +
    (Fintype.card δ : ℝ) * sampleMean (fun d ↦ (counts d : ℝ)) *
      Real.log (1 / (zetaD * S + lam)) +
    (Fintype.card δ : ℝ) * sampleMean (fun d ↦ (counts d : ℝ)) * Real.log lam -
    ∑ d : δ, Real.log ((counts d).factorial : ℝ)

theorem nbBatchLogLikelihood_def {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) :
    nbBatchLogLikelihood counts S lam zetaD =
      (∑ d : δ, ∑ ν ∈ Finset.range (counts d), Real.log (zetaD * S + (ν : ℝ))) -
        (Fintype.card δ : ℝ) * zetaD * S * Real.log (1 + lam / (zetaD * S)) +
        (Fintype.card δ : ℝ) * sampleMean (fun d ↦ (counts d : ℝ)) *
          Real.log (1 / (zetaD * S + lam)) +
        (Fintype.card δ : ℝ) * sampleMean (fun d ↦ (counts d : ℝ)) * Real.log lam -
        ∑ d : δ, Real.log ((counts d).factorial : ℝ) := (rfl)

/-- Exact identity between `nbBatchLikelihood` and the product of singleton probabilities under
`krinsmanNBMeasure (zetaD * S) lam`. -/
theorem nbBatchLikelihood_eq_prod_krinsmanNBMeasure {δ : Type*} [Fintype δ] (counts : δ → ℕ)
    {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 ≤ lam) :
    nbBatchLikelihood counts S lam zetaD =
      ∏ d : δ, (krinsmanNBMeasure (zetaD * S) lam).real {counts d} := by
  rw [nbBatchLikelihood_def]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  set r : ℝ := zetaD * S
  have hr : 0 < r := mul_pos hzetaD hS
  have hrl : 0 < r + lam := by linarith
  rw [krinsmanNBMeasure_real_singleton_risingFactorial hr hlam (counts d)]
  have h1 : 1 + lam / r = (r + lam) / r := by field_simp [hr.ne']
  have hrpow : (1 + lam / r) ^ (-r) = r ^ r / (r + lam) ^ r := by
    rw [h1, Real.rpow_neg (div_nonneg hrl.le hr.le), Real.div_rpow hrl.le hr.le, inv_div]
  have hnpow : (1 / (r + lam)) ^ counts d = 1 / (r + lam) ^ (counts d : ℝ) := by
    rw [one_div_pow, Real.rpow_natCast]
  rw [hrpow, hnpow, Real.rpow_add hrl r (counts d : ℝ)]; ring

private lemma nbDropletFactor_pos {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S)
    (hlam : 0 < lam) (n : ℕ) :
    0 < risingFactorial (zetaD * S) n * (1 + lam / (zetaD * S)) ^ (-(zetaD * S)) *
      (1 / (zetaD * S + lam)) ^ n * (lam ^ n / (n.factorial : ℝ)) := by
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  have hrf : 0 < risingFactorial (zetaD * S) n := risingFactorial_pos hr n
  have hrpow : 0 < (1 + lam / (zetaD * S)) ^ (-(zetaD * S)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- For positive `zetaD`, `S`, and `lam`, `nbBatchLikelihood` is strictly positive. -/
theorem nbBatchLikelihood_pos {δ : Type*} [Fintype δ] (counts : δ → ℕ) {S lam zetaD : ℝ}
    (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 < lam) :
    0 < nbBatchLikelihood counts S lam zetaD := by
  rw [nbBatchLikelihood_def]
  exact Finset.prod_pos fun d _ ↦ nbDropletFactor_pos hzetaD hS hlam (counts d)

/-- For positive `zetaD`, `S`, and `lam`, the logarithm of `nbBatchLikelihood` equals
`nbBatchLogLikelihood`. -/
theorem log_nbBatchLikelihood {δ : Type*} [Fintype δ] (counts : δ → ℕ) {S lam zetaD : ℝ}
    (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 < lam) :
    Real.log (nbBatchLikelihood counts S lam zetaD) =
      nbBatchLogLikelihood counts S lam zetaD := by
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  have hbase : 0 < 1 + lam / (zetaD * S) := by positivity
  have hinv : 0 < 1 / (zetaD * S + lam) := by positivity
  rw [nbBatchLikelihood_def, Real.log_prod fun d _ ↦
    (nbDropletFactor_pos hzetaD hS hlam (counts d)).ne']
  have hterm (d : δ) :
      Real.log (risingFactorial (zetaD * S) (counts d) *
        (1 + lam / (zetaD * S)) ^ (-(zetaD * S)) * (1 / (zetaD * S + lam)) ^ counts d *
        (lam ^ counts d / ((counts d).factorial : ℝ))) =
        (∑ ν ∈ Finset.range (counts d), Real.log (zetaD * S + (ν : ℝ))) -
          zetaD * S * Real.log (1 + lam / (zetaD * S)) +
          (counts d : ℝ) * Real.log (1 / (zetaD * S + lam)) +
          (counts d : ℝ) * Real.log lam - Real.log ((counts d).factorial : ℝ) := by
    have hrf : 0 < risingFactorial (zetaD * S) (counts d) := risingFactorial_pos hr (counts d)
    have hrpow : 0 < (1 + lam / (zetaD * S)) ^ (-(zetaD * S)) := Real.rpow_pos_of_pos hbase _
    have hpow1 : 0 < (1 / (zetaD * S + lam)) ^ counts d := pow_pos hinv _
    have hfac : 0 < ((counts d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow2 : 0 < lam ^ counts d / ((counts d).factorial : ℝ) := div_pos (pow_pos hlam _) hfac
    rw [Real.log_mul (mul_pos (mul_pos hrf hrpow) hpow1).ne' hpow2.ne',
      Real.log_mul (mul_pos hrf hrpow).ne' hpow1.ne', Real.log_mul hrf.ne' hrpow.ne',
      log_risingFactorial hr, Real.log_rpow hbase, Real.log_pow,
      Real.log_div (pow_pos hlam _).ne' hfac.ne', Real.log_pow]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
  rw [← card_mul_sampleMean_eq_sum (fun d ↦ (counts d : ℝ)), nbBatchLogLikelihood_def]; ring

/-- Negative-Binomial score function with respect to the mean count rate `lam`. -/
def nbScoreRate {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) : ℝ :=
  -((Fintype.card δ : ℝ) * zetaD * S) / (zetaD * S + lam) +
    (sampleMean (fun d ↦ (counts d : ℝ)) / lam) *
      (((Fintype.card δ : ℝ) * zetaD * S) / (zetaD * S + lam))

theorem nbScoreRate_def {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) :
    nbScoreRate counts S lam zetaD =
      -((Fintype.card δ : ℝ) * zetaD * S) / (zetaD * S + lam) +
        (sampleMean (fun d ↦ (counts d : ℝ)) / lam) *
          (((Fintype.card δ : ℝ) * zetaD * S) / (zetaD * S + lam)) := (rfl)

/-- Negative-Binomial score function with respect to the density concentration `zetaD`. -/
def nbScoreConc {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) : ℝ :=
  (∑ d : δ, ∑ ν ∈ Finset.range (counts d), S / (zetaD * S + (ν : ℝ))) +
    ((Fintype.card δ : ℝ) * S * lam) / (zetaD * S + lam) -
    (Fintype.card δ : ℝ) * S * Real.log (1 + lam / (zetaD * S)) -
    ((Fintype.card δ : ℝ) * S * sampleMean (fun d ↦ (counts d : ℝ))) / (zetaD * S + lam)

theorem nbScoreConc_def {δ : Type*} [Fintype δ] (counts : δ → ℕ) (S lam zetaD : ℝ) :
    nbScoreConc counts S lam zetaD =
      (∑ d : δ, ∑ ν ∈ Finset.range (counts d), S / (zetaD * S + (ν : ℝ))) +
        ((Fintype.card δ : ℝ) * S * lam) / (zetaD * S + lam) -
        (Fintype.card δ : ℝ) * S * Real.log (1 + lam / (zetaD * S)) -
        ((Fintype.card δ : ℝ) * S * sampleMean (fun d ↦ (counts d : ℝ))) /
          (zetaD * S + lam) := (rfl)

/-- Exact derivative of `nbBatchLogLikelihood` with respect to `lam` on `(0, ∞)`. -/
theorem hasDerivAt_nbBatchLogLikelihood_lam {δ : Type*} [Fintype δ] (counts : δ → ℕ)
    {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ nbBatchLogLikelihood counts S l zetaD)
      (nbScoreRate counts S lam zetaD) lam := by
  set r : ℝ := zetaD * S
  set D : ℝ := (Fintype.card δ : ℝ)
  set nbar : ℝ := sampleMean (fun d ↦ (counts d : ℝ))
  have hr : 0 < r := mul_pos hzetaD hS
  have hrl : 0 < r + lam := by linarith
  have hbase : 0 < 1 + lam / r := by positivity
  have hinv : 0 < 1 / (r + lam) := by positivity
  have hd2 : HasDerivAt (fun l ↦ D * zetaD * S * Real.log (1 + l / r))
      ((D * r) * ((1 / r) / (1 + lam / r))) lam := by
    have hlin : HasDerivAt (fun l ↦ 1 + l / r) (1 / r) lam :=
      ((hasDerivAt_id' lam).div_const r).const_add 1
    simpa only [r, mul_assoc] using (hlin.log hbase.ne').const_mul (D * r)
  have hd3 : HasDerivAt (fun l ↦ D * nbar * Real.log (1 / (r + l)))
      ((D * nbar) * ((-1 / (r + lam) ^ 2) / (1 / (r + lam)))) lam := by
    have hlin : HasDerivAt (fun l ↦ r + l) 1 lam := (hasDerivAt_id' lam).const_add r
    have hdiv : HasDerivAt (fun l ↦ 1 / (r + l)) (-1 / (r + lam) ^ 2) lam := by
      simpa only [one_div] using hlin.fun_inv hrl.ne'
    exact (hdiv.log hinv.ne').const_mul (D * nbar)
  have hd4 : HasDerivAt (fun l ↦ D * nbar * Real.log l) ((D * nbar) * lam⁻¹) lam :=
    (Real.hasDerivAt_log hlam.ne').const_mul (D * nbar)
  simp_rw [nbBatchLogLikelihood_def]
  refine ((((hd2.const_sub _).fun_add hd3).fun_add hd4).sub_const _).congr_deriv ?_
  rw [nbScoreRate_def, show 1 + lam / r = (r + lam) / r by field_simp [hr.ne']]
  dsimp only [r, D, nbar]; field_simp [hr.ne', hrl.ne', hlam.ne']; ring

/-- Exact derivative of `nbBatchLogLikelihood` with respect to `zetaD` on `(0, ∞)`. -/
theorem hasDerivAt_nbBatchLogLikelihood_zetaD {δ : Type*} [Fintype δ] (counts : δ → ℕ)
    {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 < lam) :
    HasDerivAt (fun z ↦ nbBatchLogLikelihood counts S lam z)
      (nbScoreConc counts S lam zetaD) zetaD := by
  set D : ℝ := (Fintype.card δ : ℝ)
  set nbar : ℝ := sampleMean (fun d ↦ (counts d : ℝ))
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  have hrl : 0 < zetaD * S + lam := by linarith
  have hbase : 0 < 1 + lam / (zetaD * S) := by positivity
  have hinv : 0 < 1 / (zetaD * S + lam) := by positivity
  have hd1 : HasDerivAt
      (fun z ↦ ∑ d : δ, ∑ ν ∈ Finset.range (counts d), Real.log (z * S + (ν : ℝ)))
      (∑ d : δ, ∑ ν ∈ Finset.range (counts d), S / (zetaD * S + (ν : ℝ))) zetaD :=
    HasDerivAt.fun_sum fun d _ ↦ HasDerivAt.fun_sum fun ν _ ↦
      hasDerivAt_log_affine_mul (add_pos_of_pos_of_nonneg hr (Nat.cast_nonneg ν))
  have hd2 : HasDerivAt (fun z ↦ D * z * S * Real.log (1 + lam / (z * S)))
      (D * (S * Real.log (1 + lam / (zetaD * S)) +
        (zetaD * S) * ((-lam * S / (zetaD * S) ^ 2) / (1 + lam / (zetaD * S))))) zetaD := by
    have hzS : HasDerivAt (fun z ↦ z * S) S zetaD := by
      simpa only [one_mul] using (hasDerivAt_id' zetaD).mul_const S
    have hquot : HasDerivAt (fun z ↦ 1 + lam / (z * S)) (-lam * S / (zetaD * S) ^ 2) zetaD := by
      have hdiv : HasDerivAt (fun z ↦ lam / (z * S)) (-lam * S / (zetaD * S) ^ 2) zetaD := by
        simpa [div_eq_mul_inv, mul_assoc, neg_div] using (hzS.fun_inv hr.ne').const_mul lam
      exact hdiv.const_add 1
    simpa [mul_assoc] using (hzS.fun_mul (hquot.log hbase.ne')).const_mul D
  have hd3 : HasDerivAt (fun z ↦ D * nbar * Real.log (1 / (z * S + lam)))
      ((D * nbar) * ((-S / (zetaD * S + lam) ^ 2) / (1 / (zetaD * S + lam)))) zetaD := by
    have hlin : HasDerivAt (fun z ↦ z * S + lam) S zetaD := by
      simpa only [one_mul] using ((hasDerivAt_id' zetaD).mul_const S).add_const lam
    have hdiv : HasDerivAt (fun z ↦ 1 / (z * S + lam)) (-S / (zetaD * S + lam) ^ 2) zetaD := by
      simpa [one_div, neg_div] using hlin.fun_inv hrl.ne'
    exact (hdiv.log hinv.ne').const_mul (D * nbar)
  simp_rw [nbBatchLogLikelihood_def]
  refine ((((hd1.fun_sub hd2).fun_add hd3).add_const _).sub_const _).congr_deriv ?_
  rw [nbScoreConc_def,
    show 1 + lam / (zetaD * S) = (zetaD * S + lam) / (zetaD * S) by field_simp [hr.ne']]
  dsimp only [D, nbar]; field_simp [hr.ne', hrl.ne']; ring

/-- Factored form of the Negative-Binomial rate score showing its sign matches `n̄ - lam`. -/
theorem nbScoreRate_eq_factored {δ : Type*} [Fintype δ] (counts : δ → ℕ) {S lam zetaD : ℝ}
    (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 < lam) :
    nbScoreRate counts S lam zetaD =
      ((Fintype.card δ : ℝ) * zetaD * S *
        (sampleMean (fun d ↦ (counts d : ℝ)) - lam)) / (lam * (zetaD * S + lam)) := by
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  have hrl : 0 < zetaD * S + lam := by linarith
  rw [nbScoreRate_def]
  field_simp [hlam.ne', hrl.ne']; ring

/-- For a nonempty droplet batch, `0 < zetaD`, `0 < S`, and `0 < lam`, the rate score vanishes if
and only if `lam` equals the empirical mean count `sampleMean (fun d ↦ (counts d : ℝ))`. -/
theorem nbScoreRate_eq_zero_iff {δ : Type*} [Fintype δ] [Nonempty δ] (counts : δ → ℕ)
    {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S) (hlam : 0 < lam) :
    nbScoreRate counts S lam zetaD = 0 ↔ lam = sampleMean (fun d ↦ (counts d : ℝ)) := by
  have hD : 0 < (Fintype.card δ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  have hden : 0 < lam * (zetaD * S + lam) := mul_pos hlam (by linarith)
  rw [nbScoreRate_eq_factored counts hzetaD hS hlam, div_eq_zero_iff,
    mul_eq_zero, or_iff_left hden.ne',
    or_iff_right (mul_pos (mul_pos hD hzetaD) hS).ne', sub_eq_zero, eq_comm]

/-- For `[Nonempty δ]`, `0 < zetaD`, `0 < S`, and positive empirical mean count,
`lam = sampleMean` is the strict global maximizer of `nbBatchLogLikelihood` over `(0, ∞)`. -/
theorem nbBatchLogLikelihood_lt_at_sampleMean {δ : Type*} [Fintype δ] [Nonempty δ]
    (counts : δ → ℕ) {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S)
    (hmean : 0 < sampleMean (fun d ↦ (counts d : ℝ))) (hlam : 0 < lam)
    (hne : lam ≠ sampleMean (fun d ↦ (counts d : ℝ))) :
    nbBatchLogLikelihood counts S lam zetaD <
      nbBatchLogLikelihood counts S (sampleMean (fun d ↦ (counts d : ℝ))) zetaD := by
  set nbar : ℝ := sampleMean (fun d ↦ (counts d : ℝ))
  have hD : 0 < (Fintype.card δ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn (fun l ↦ nbBatchLogLikelihood counts S l zetaD) (Icc lam nbar) :=
      fun l hl ↦ (hasDerivAt_nbBatchLogLikelihood_lam counts hzetaD hS
        (lt_of_lt_of_le hlam hl.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ l ∈ Ioo lam nbar,
        HasDerivAt (fun x ↦ nbBatchLogLikelihood counts S x zetaD)
          (nbScoreRate counts S l zetaD) l :=
      fun l hl ↦ hasDerivAt_nbBatchLogLikelihood_lam counts hzetaD hS (lt_trans hlam hl.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
    have hc_pos : 0 < c := lt_trans hlam hc.1
    have hden_pos : 0 < c * (zetaD * S + c) := mul_pos hc_pos (by linarith)
    have hsc_pos : 0 < nbScoreRate counts S c zetaD := by
      rw [nbScoreRate_eq_factored counts hzetaD hS hc_pos]
      exact div_pos (mul_pos (mul_pos (mul_pos hD hzetaD) hS) (sub_pos.mpr hc.2)) hden_pos
    rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hsc_pos
    exact sub_pos.mp hsc_pos
  · have hcont : ContinuousOn (fun l ↦ nbBatchLogLikelihood counts S l zetaD) (Icc nbar lam) :=
      fun l hl ↦ (hasDerivAt_nbBatchLogLikelihood_lam counts hzetaD hS
        (lt_of_lt_of_le hmean hl.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ l ∈ Ioo nbar lam,
        HasDerivAt (fun x ↦ nbBatchLogLikelihood counts S x zetaD)
          (nbScoreRate counts S l zetaD) l :=
      fun l hl ↦ hasDerivAt_nbBatchLogLikelihood_lam counts hzetaD hS (lt_trans hmean hl.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont hderiv
    have hc_pos : 0 < c := lt_trans hmean hc.1
    have hden_pos : 0 < c * (zetaD * S + c) := mul_pos hc_pos (by linarith)
    have hsc_neg : nbScoreRate counts S c zetaD < 0 := by
      rw [nbScoreRate_eq_factored counts hzetaD hS hc_pos]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (mul_pos hD hzetaD) hS) (sub_neg.mpr hc.1)) hden_pos
    rw [hslope, div_neg_iff] at hsc_neg
    rcases hsc_neg with ⟨_, hbad⟩ | ⟨hnum, _⟩
    · linarith [sub_pos.mpr hgt]
    · exact sub_neg.mp hnum

/-- Characterization of the global maximizer of `nbBatchLogLikelihood` over `lam ∈ (0, ∞)`:
a positive rate `lam > 0` maximizes the log-likelihood if and only if `lam = sampleMean`. -/
theorem isMaxOn_nbBatchLogLikelihood_iff {δ : Type*} [Fintype δ] [Nonempty δ] (counts : δ → ℕ)
    {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S)
    (hmean : 0 < sampleMean (fun d ↦ (counts d : ℝ))) (hlam : 0 < lam) :
    IsMaxOn (fun l ↦ nbBatchLogLikelihood counts S l zetaD) (Ioi 0) lam ↔
      lam = sampleMean (fun d ↦ (counts d : ℝ)) := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hne
    have hle : nbBatchLogLikelihood counts S (sampleMean (fun d ↦ (counts d : ℝ))) zetaD ≤
        nbBatchLogLikelihood counts S lam zetaD := hmax hmean
    linarith [nbBatchLogLikelihood_lt_at_sampleMean counts hzetaD hS hmean hlam hne]
  · rintro rfl l (hl : 0 < l)
    by_cases hne : l = sampleMean (fun d ↦ (counts d : ℝ))
    · simp [hne]
    · exact (nbBatchLogLikelihood_lt_at_sampleMean counts hzetaD hS hmean hl hne).le

/-- `lam = sampleMean` is also the strict global maximizer of `nbBatchLikelihood` on `(0, ∞)`. -/
theorem nbBatchLikelihood_lt_at_sampleMean {δ : Type*} [Fintype δ] [Nonempty δ] (counts : δ → ℕ)
    {S lam zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S)
    (hmean : 0 < sampleMean (fun d ↦ (counts d : ℝ))) (hlam : 0 < lam)
    (hne : lam ≠ sampleMean (fun d ↦ (counts d : ℝ))) :
    nbBatchLikelihood counts S lam zetaD <
      nbBatchLikelihood counts S (sampleMean (fun d ↦ (counts d : ℝ))) zetaD := by
  rw [← Real.log_lt_log_iff (nbBatchLikelihood_pos counts hzetaD hS hlam)
      (nbBatchLikelihood_pos counts hzetaD hS hmean),
    log_nbBatchLikelihood counts hzetaD hS hlam,
    log_nbBatchLikelihood counts hzetaD hS hmean]
  exact nbBatchLogLikelihood_lt_at_sampleMean counts hzetaD hS hmean hlam hne

/-- Evaluated at the rate MLE `lam = sampleMean`, the concentration score vanishes if and only if
the profile MLE equation holds. -/
theorem nbScoreConc_at_sampleMean_eq_zero_iff {δ : Type*} [Fintype δ] (counts : δ → ℕ)
    {S zetaD : ℝ} (hS : 0 < S) :
    nbScoreConc counts S (sampleMean (fun d ↦ (counts d : ℝ))) zetaD = 0 ↔
      (Fintype.card δ : ℝ) *
          Real.log (1 + sampleMean (fun d ↦ (counts d : ℝ)) / (zetaD * S)) =
        ∑ d : δ, ∑ ν ∈ Finset.range (counts d), 1 / (zetaD * S + (ν : ℝ)) := by
  rw [nbScoreConc_def]
  have hsum : (∑ d : δ, ∑ ν ∈ Finset.range (counts d), S / (zetaD * S + (ν : ℝ))) =
      S * ∑ d : δ, ∑ ν ∈ Finset.range (counts d), 1 / (zetaD * S + (ν : ℝ)) := by
    simp_rw [Finset.mul_sum, mul_one_div]
  rw [hsum]
  set A : ℝ := ∑ d : δ, ∑ ν ∈ Finset.range (counts d), 1 / (zetaD * S + (ν : ℝ))
  set nbar : ℝ := sampleMean (fun d ↦ (counts d : ℝ))
  set B : ℝ := (Fintype.card δ : ℝ) * Real.log (1 + nbar / (zetaD * S))
  have hcancel : S * A + ((Fintype.card δ : ℝ) * S * nbar) / (zetaD * S + nbar) -
      (Fintype.card δ : ℝ) * S * Real.log (1 + nbar / (zetaD * S)) -
      ((Fintype.card δ : ℝ) * S * nbar) / (zetaD * S + nbar) = S * (A - B) := by
    dsimp only [B]; ring
  rw [hcancel, mul_eq_zero, or_iff_right hS.ne', sub_eq_zero, eq_comm]

/-- Necessary profile stationary condition at any local extremum `zetaD > 0` of the profiled
Negative-Binomial log-likelihood, together with its tail-count rearrangement for any `M` bounding
all droplet counts. -/
theorem nb_profile_mle_stationary_eq {δ : Type*} [Fintype δ] (counts : δ → ℕ) {M : ℕ}
    (hM : ∀ d, counts d ≤ M) {S zetaD : ℝ} (hzetaD : 0 < zetaD) (hS : 0 < S)
    (hmean : 0 < sampleMean (fun d ↦ (counts d : ℝ)))
    (hextr : IsLocalExtr
      (fun z ↦ nbBatchLogLikelihood counts S (sampleMean (fun d ↦ (counts d : ℝ))) z) zetaD) :
    (Fintype.card δ : ℝ) *
        Real.log (1 + sampleMean (fun d ↦ (counts d : ℝ)) / (zetaD * S)) =
      ∑ m ∈ Finset.Icc 1 M,
        ((Finset.univ.filter fun d ↦ m ≤ counts d).card : ℝ) /
          (zetaD * S + ((m - 1 : ℕ) : ℝ)) := by
  have hzero : nbScoreConc counts S (sampleMean (fun d ↦ (counts d : ℝ))) zetaD = 0 := by
    rw [← (hasDerivAt_nbBatchLogLikelihood_zetaD counts hzetaD hS hmean).deriv]
    exact hextr.deriv_eq_zero
  rw [← sum_range_div_eq_sum_Icc_tail counts hM (zetaD * S)]
  exact (nbScoreConc_at_sampleMean_eq_zero_iff counts hS).mp hzero

/-- Specialization of `nb_profile_mle_stationary_eq` to `M = Finset.univ.sup counts`. -/
theorem nb_profile_mle_stationary_eq_sup {δ : Type*} [Fintype δ] (counts : δ → ℕ) {S zetaD : ℝ}
    (hzetaD : 0 < zetaD) (hS : 0 < S) (hmean : 0 < sampleMean (fun d ↦ (counts d : ℝ)))
    (hextr : IsLocalExtr
      (fun z ↦ nbBatchLogLikelihood counts S (sampleMean (fun d ↦ (counts d : ℝ))) z) zetaD) :
    (Fintype.card δ : ℝ) *
        Real.log (1 + sampleMean (fun d ↦ (counts d : ℝ)) / (zetaD * S)) =
      ∑ m ∈ Finset.Icc 1 (Finset.univ.sup counts),
        ((Finset.univ.filter fun d ↦ m ≤ counts d).card : ℝ) /
          (zetaD * S + ((m - 1 : ℕ) : ℝ)) :=
  nb_profile_mle_stationary_eq counts (fun d ↦ Finset.le_sup (Finset.mem_univ d))
    hzetaD hS hmean hextr

end NegativeBinomialMle

/-! ### 3. Conditional Dirichlet-Multinomial Batch Likelihood, Score, and Stationary Equation -/

section DirichletMultinomialMle

/-- Single-droplet conditional Dirichlet-Multinomial factor in rising-product and multinomial
coefficient form. -/
def dmDropletCondFactor {ι : Type*} [Fintype ι] (k : ι → ℕ) (f : ι → ℝ) (zetaC : ℝ) : ℝ :=
  let S : ℝ := (Fintype.card ι : ℝ)
  (∏ ν ∈ Finset.range (totalCount k), (zetaC * S + (ν : ℝ))⁻¹) *
    (∏ s : ι, ∏ ν ∈ Finset.range (k s), (zetaC * S * f s + (ν : ℝ))) *
    (Nat.multinomial Finset.univ k : ℝ)

theorem dmDropletCondFactor_def {ι : Type*} [Fintype ι] (k : ι → ℕ) (f : ι → ℝ) (zetaC : ℝ) :
    dmDropletCondFactor k f zetaC =
      (∏ ν ∈ Finset.range (totalCount k), (zetaC * (Fintype.card ι : ℝ) + (ν : ℝ))⁻¹) *
        (∏ s : ι, ∏ ν ∈ Finset.range (k s), (zetaC * (Fintype.card ι : ℝ) * f s + (ν : ℝ))) *
        (Nat.multinomial Finset.univ k : ℝ) := (rfl)

/-- Full batch likelihood of droplet count vectors `N₀ d` combining count-distribution weights
`pCount d` with conditional Dirichlet-Multinomial factors. -/
def dmBatchLikelihood {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (pCount : δ → ℝ)
    (f : ι → ℝ) (zetaC : ℝ) : ℝ :=
  ∏ d : δ, pCount d * dmDropletCondFactor (N₀ d) f zetaC

theorem dmBatchLikelihood_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (pCount : δ → ℝ) (f : ι → ℝ) (zetaC : ℝ) :
    dmBatchLikelihood N₀ pCount f zetaC =
      ∏ d : δ, pCount d * dmDropletCondFactor (N₀ d) f zetaC := (rfl)

/-- Full batch log-likelihood under conditional Dirichlet-Multinomial compositions. -/
def dmBatchLogLikelihood {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (pCount : δ → ℝ) (f : ι → ℝ) (zetaC : ℝ) : ℝ :=
  let S : ℝ := (Fintype.card ι : ℝ)
  ∑ d : δ, (Real.log (pCount d) -
    (∑ ν ∈ Finset.range (totalCount (N₀ d)), Real.log (zetaC * S + (ν : ℝ))) +
    (∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s), Real.log (zetaC * S * f s + (ν : ℝ))) +
    Real.log (Nat.multinomial Finset.univ (N₀ d) : ℝ))

theorem dmBatchLogLikelihood_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (pCount : δ → ℝ) (f : ι → ℝ) (zetaC : ℝ) :
    dmBatchLogLikelihood N₀ pCount f zetaC =
      ∑ d : δ, (Real.log (pCount d) -
        (∑ ν ∈ Finset.range (totalCount (N₀ d)),
          Real.log (zetaC * (Fintype.card ι : ℝ) + (ν : ℝ))) +
        (∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s),
          Real.log (zetaC * (Fintype.card ι : ℝ) * f s + (ν : ℝ))) +
        Real.log (Nat.multinomial Finset.univ (N₀ d) : ℝ)) := (rfl)

/-- Exact equality between `dmDropletCondFactor k f zetaC` and the singleton probability of `k`
under `dirichletMultinomialMeasure (totalCount k) (fun s ↦ zetaC * S * f s)`. -/
theorem dmDropletCondFactor_eq_dirichletMultinomialMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) {f : ι → ℝ} {zetaC : ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s)
    (hf_sum : ∑ s, f s = 1) :
    dmDropletCondFactor k f zetaC =
      (dirichletMultinomialMeasure (totalCount k)
        (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)).real {k} := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hS : 0 < S := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ s, 0 < zetaC * S * f s := fun s ↦ mul_pos (mul_pos hzetaC hS) (hf_pos s)
  have hsum_a : ∑ s, zetaC * S * f s = zetaC * S := by rw [← Finset.mul_sum, hf_sum, mul_one]
  rw [dirichletMultinomialMeasure_real_singleton ha (totalCount k) k,
    ite_eq_left_iff.mpr fun h ↦ absurd (totalCount_def k).symm h, hsum_a, dmDropletCondFactor_def]
  have hmult : ((totalCount k).factorial : ℝ) / (∏ s : ι, ((k s).factorial : ℝ)) =
      (Nat.multinomial Finset.univ k : ℝ) := by
    have hprod_ne : (∏ s : ι, ((k s).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff hprod_ne, mul_comm, totalCount_def]
    exact_mod_cast (Nat.multinomial_spec Finset.univ k).symm
  have hrf_tot : (∏ ν ∈ Finset.range (totalCount k), (zetaC * S + (ν : ℝ))⁻¹) =
      Real.Gamma (zetaC * S) / Real.Gamma (zetaC * S + (totalCount k : ℝ)) := by
    rw [Finset.prod_inv_distrib, ← risingFactorial_def,
      risingFactorial_eq_gamma_div (mul_pos hzetaC hS), inv_div]
  have hrf_str : (∏ s : ι, ∏ ν ∈ Finset.range (k s), (zetaC * S * f s + (ν : ℝ))) =
      ∏ s : ι, Real.Gamma (zetaC * S * f s + (k s : ℝ)) / Real.Gamma (zetaC * S * f s) :=
    Finset.prod_congr rfl fun s _ ↦ by
      rw [← risingFactorial_def, risingFactorial_eq_gamma_div (ha s)]
  rw [hmult, hrf_tot, hrf_str]; ring

/-- Exact equality between `dmBatchLikelihood` and the product of count weights times conditional
`dirichletMultinomialMeasure` singleton probabilities. -/
theorem dmBatchLikelihood_eq_prod_dirichletMultinomialMeasure {δ ι : Type*} [Fintype δ]
    [Fintype ι] [Nonempty ι] (N₀ : δ → ι → ℕ) (pCount : δ → ℝ) {f : ι → ℝ} {zetaC : ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    dmBatchLikelihood N₀ pCount f zetaC =
      ∏ d : δ, pCount d * (dirichletMultinomialMeasure (totalCount (N₀ d))
        (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)).real {N₀ d} := by
  rw [dmBatchLikelihood_def]
  exact Finset.prod_congr rfl fun d _ ↦ by
    rw [dmDropletCondFactor_eq_dirichletMultinomialMeasure (N₀ d) hzetaC hf_pos hf_sum]

private lemma dmDropletCondFactor_pos {ι : Type*} [Fintype ι] [Nonempty ι] (k : ι → ℕ)
    {f : ι → ℝ} {zetaC : ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s) :
    0 < dmDropletCondFactor k f zetaC := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hzS : 0 < zetaC * S := mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)
  rw [dmDropletCondFactor_def]
  have hp1 : 0 < ∏ ν ∈ Finset.range (totalCount k), (zetaC * S + (ν : ℝ))⁻¹ :=
    Finset.prod_pos fun ν _ ↦ inv_pos.mpr (add_pos_of_pos_of_nonneg hzS ν.cast_nonneg)
  have hp2 : 0 < ∏ s : ι, ∏ ν ∈ Finset.range (k s), (zetaC * S * f s + (ν : ℝ)) :=
    Finset.prod_pos fun s _ ↦ Finset.prod_pos fun ν _ ↦
      add_pos_of_pos_of_nonneg (mul_pos hzS (hf_pos s)) ν.cast_nonneg
  have hp3 : 0 < (Nat.multinomial Finset.univ k : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ k)
  positivity

/-- Positivity of `dmBatchLikelihood` when `zetaC > 0`, `∀ s, 0 < f s`, and `∀ d, 0 < pCount d`.
-/
theorem dmBatchLikelihood_pos {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (N₀ : δ → ι → ℕ) {pCount : δ → ℝ} {f : ι → ℝ} {zetaC : ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s) (hp : ∀ d, 0 < pCount d) :
    0 < dmBatchLikelihood N₀ pCount f zetaC := by
  rw [dmBatchLikelihood_def]
  exact Finset.prod_pos fun d _ ↦ mul_pos (hp d) (dmDropletCondFactor_pos (N₀ d) hzetaC hf_pos)

/-- Logarithm of `dmBatchLikelihood` equals `dmBatchLogLikelihood` when `zetaC > 0`,
`∀ s, 0 < f s`, and `∀ d, 0 < pCount d`. -/
theorem log_dmBatchLikelihood {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (N₀ : δ → ι → ℕ) {pCount : δ → ℝ} {f : ι → ℝ} {zetaC : ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s) (hp : ∀ d, 0 < pCount d) :
    Real.log (dmBatchLikelihood N₀ pCount f zetaC) = dmBatchLogLikelihood N₀ pCount f zetaC := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hzS : 0 < zetaC * S := mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)
  rw [dmBatchLikelihood_def, Real.log_prod fun d _ ↦
    (mul_pos (hp d) (dmDropletCondFactor_pos (N₀ d) hzetaC hf_pos)).ne', dmBatchLogLikelihood_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Real.log_mul (hp d).ne' (dmDropletCondFactor_pos (N₀ d) hzetaC hf_pos).ne',
    dmDropletCondFactor_def]
  have hp1 : 0 < ∏ ν ∈ Finset.range (totalCount (N₀ d)), (zetaC * S + (ν : ℝ))⁻¹ :=
    Finset.prod_pos fun ν _ ↦ inv_pos.mpr (add_pos_of_pos_of_nonneg hzS ν.cast_nonneg)
  have hp2 : 0 < ∏ s : ι, ∏ ν ∈ Finset.range (N₀ d s), (zetaC * S * f s + (ν : ℝ)) :=
    Finset.prod_pos fun s _ ↦ Finset.prod_pos fun ν _ ↦
      add_pos_of_pos_of_nonneg (mul_pos hzS (hf_pos s)) ν.cast_nonneg
  have hp3 : 0 < (Nat.multinomial Finset.univ (N₀ d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ (N₀ d))
  rw [Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_prod fun ν _ ↦ (inv_pos.mpr (add_pos_of_pos_of_nonneg hzS ν.cast_nonneg)).ne',
    Real.log_prod fun s _ ↦ (Finset.prod_pos fun ν _ ↦
      add_pos_of_pos_of_nonneg (mul_pos hzS (hf_pos s)) ν.cast_nonneg).ne']
  simp_rw [Real.log_inv, Finset.sum_neg_distrib]
  have hstr_sum : (∑ s : ι, Real.log (∏ ν ∈ Finset.range (N₀ d s), (zetaC * S * f s + (ν : ℝ)))) =
      ∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s), Real.log (zetaC * S * f s + (ν : ℝ)) :=
    Finset.sum_congr rfl fun s _ ↦ Real.log_prod fun ν _ ↦
      (add_pos_of_pos_of_nonneg (mul_pos hzS (hf_pos s)) ν.cast_nonneg).ne'
  rw [hstr_sum]; ring

/-- Conditional Dirichlet-Multinomial score function with respect to `zetaC`. -/
def dmScoreConc {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (f : ι → ℝ)
    (zetaC : ℝ) : ℝ :=
  let S : ℝ := (Fintype.card ι : ℝ)
  ∑ d : δ, (-(∑ ν ∈ Finset.range (totalCount (N₀ d)), S / (zetaC * S + (ν : ℝ))) +
    ∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s), (S * f s) / (zetaC * S * f s + (ν : ℝ)))

theorem dmScoreConc_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (f : ι → ℝ)
    (zetaC : ℝ) :
    dmScoreConc N₀ f zetaC =
      ∑ d : δ, (-(∑ ν ∈ Finset.range (totalCount (N₀ d)),
          (Fintype.card ι : ℝ) / (zetaC * (Fintype.card ι : ℝ) + (ν : ℝ))) +
        ∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s),
          ((Fintype.card ι : ℝ) * f s) /
            (zetaC * (Fintype.card ι : ℝ) * f s + (ν : ℝ))) := (rfl)

/-- Exact derivative of `dmBatchLogLikelihood` with respect to `zetaC` on `(0, ∞)` when `pCount`
has no dependence on `zetaC`. -/
theorem hasDerivAt_dmBatchLogLikelihood {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (N₀ : δ → ι → ℕ) (pCount : δ → ℝ) {f : ι → ℝ} {zetaC : ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s) :
    HasDerivAt (dmBatchLogLikelihood N₀ pCount f) (dmScoreConc N₀ f zetaC) zetaC := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hzS : 0 < zetaC * S := mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)
  rw [show dmBatchLogLikelihood N₀ pCount f = fun z ↦ dmBatchLogLikelihood N₀ pCount f z from rfl,
    dmScoreConc_def]
  simp_rw [dmBatchLogLikelihood_def]
  refine HasDerivAt.fun_sum fun d _ ↦ ?_
  have hd2 : HasDerivAt
      (fun z ↦ ∑ ν ∈ Finset.range (totalCount (N₀ d)), Real.log (z * S + (ν : ℝ)))
      (∑ ν ∈ Finset.range (totalCount (N₀ d)), S / (zetaC * S + (ν : ℝ))) zetaC :=
    HasDerivAt.fun_sum fun ν _ ↦
      hasDerivAt_log_affine_mul (add_pos_of_pos_of_nonneg hzS (Nat.cast_nonneg ν))
  have hd3 : HasDerivAt
      (fun z ↦ ∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s), Real.log (z * S * f s + (ν : ℝ)))
      (∑ s : ι, ∑ ν ∈ Finset.range (N₀ d s), (S * f s) / (zetaC * S * f s + (ν : ℝ))) zetaC :=
    HasDerivAt.fun_sum fun s _ ↦ HasDerivAt.fun_sum fun ν _ ↦ by
      have hpos : 0 < zetaC * (S * f s) + (ν : ℝ) := by
        simpa only [mul_assoc] using
          add_pos_of_pos_of_nonneg (mul_pos hzS (hf_pos s)) (Nat.cast_nonneg ν)
      simpa only [mul_assoc] using hasDerivAt_log_affine_mul hpos
  simpa only [zero_sub, add_zero] using
    (((hasDerivAt_const zetaC _).fun_sub hd2).fun_add hd3).fun_add (hasDerivAt_const _ _)

/-- Computationally efficient tail-count rearrangement of `dmScoreConc` for any total-count bound
`M` and per-strain count bounds `Ms s`. -/
theorem dmScoreConc_eq_tail_sum {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    {M : ℕ} {Ms : ι → ℕ} (hM : ∀ d, totalCount (N₀ d) ≤ M) (hMs : ∀ d s, N₀ d s ≤ Ms s)
    (f : ι → ℝ) (zetaC : ℝ) :
    dmScoreConc N₀ f zetaC =
      -(∑ m ∈ Finset.Icc 1 M,
          (((Finset.univ.filter fun d ↦ m ≤ totalCount (N₀ d)).card : ℝ) *
            (Fintype.card ι : ℝ)) /
            (zetaC * (Fintype.card ι : ℝ) + ((m - 1 : ℕ) : ℝ))) +
        ∑ s : ι, ∑ m ∈ Finset.Icc 1 (Ms s),
          (((Finset.univ.filter fun d ↦ m ≤ N₀ d s).card : ℝ) *
            (Fintype.card ι : ℝ) * f s) /
            (zetaC * (Fintype.card ι : ℝ) * f s + ((m - 1 : ℕ) : ℝ)) := by
  set S : ℝ := (Fintype.card ι : ℝ)
  rw [dmScoreConc_def, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have htot := sum_range_mul_eq_sum_Icc_tail (fun d ↦ totalCount (N₀ d)) hM
    (fun ν ↦ S / (zetaC * S + (ν : ℝ)))
  have hstr (s : ι) := sum_range_mul_eq_sum_Icc_tail (fun d ↦ N₀ d s) (fun d ↦ hMs d s)
    (fun ν ↦ (S * f s) / (zetaC * S * f s + (ν : ℝ)))
  rw [htot, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  congr 1
  · exact congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ by ring)
  · exact Finset.sum_congr rfl fun s _ ↦ (hstr s).trans (Finset.sum_congr rfl fun m _ ↦ by ring)

/-- Specialization of `dmScoreConc_eq_tail_sum` to the empirical batch maxima
`M = Finset.univ.sup (totalCount ∘ N₀)` and `Ms s = Finset.univ.sup (N₀ · s)`. -/
theorem dmScoreConc_eq_tail_sum_sup {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ)
    (f : ι → ℝ) (zetaC : ℝ) :
    dmScoreConc N₀ f zetaC =
      -(∑ m ∈ Finset.Icc 1 (Finset.univ.sup fun d ↦ totalCount (N₀ d)),
          (((Finset.univ.filter fun d ↦ m ≤ totalCount (N₀ d)).card : ℝ) *
            (Fintype.card ι : ℝ)) /
            (zetaC * (Fintype.card ι : ℝ) + ((m - 1 : ℕ) : ℝ))) +
        ∑ s : ι, ∑ m ∈ Finset.Icc 1 (Finset.univ.sup fun d ↦ N₀ d s),
          (((Finset.univ.filter fun d ↦ m ≤ N₀ d s).card : ℝ) *
            (Fintype.card ι : ℝ) * f s) /
            (zetaC * (Fintype.card ι : ℝ) * f s + ((m - 1 : ℕ) : ℝ)) :=
  dmScoreConc_eq_tail_sum N₀
    (fun d ↦ Finset.le_sup (f := fun d ↦ totalCount (N₀ d)) (Finset.mem_univ d))
    (fun d s ↦ Finset.le_sup (f := fun d ↦ N₀ d s) (Finset.mem_univ d)) f zetaC

/-- Necessary stationary equation for a compositional concentration maximum likelihood estimate at
any local extremum `zetaC > 0` of `dmBatchLogLikelihood`. -/
theorem dm_mle_stationary_eq {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (N₀ : δ → ι → ℕ) (pCount : δ → ℝ) {M : ℕ} {Ms : ι → ℕ}
    (hM : ∀ d, totalCount (N₀ d) ≤ M) (hMs : ∀ d s, N₀ d s ≤ Ms s)
    {f : ι → ℝ} {zetaC : ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s)
    (hextr : IsLocalExtr (dmBatchLogLikelihood N₀ pCount f) zetaC) :
    (∑ m ∈ Finset.Icc 1 M,
        ((Finset.univ.filter fun d ↦ m ≤ totalCount (N₀ d)).card : ℝ) /
          (zetaC * (Fintype.card ι : ℝ) + ((m - 1 : ℕ) : ℝ))) =
      ∑ s : ι, ∑ m ∈ Finset.Icc 1 (Ms s),
        (((Finset.univ.filter fun d ↦ m ≤ N₀ d s).card : ℝ) * f s) /
          (zetaC * (Fintype.card ι : ℝ) * f s + ((m - 1 : ℕ) : ℝ)) := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hS : S ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hzero : dmScoreConc N₀ f zetaC = 0 := by
    rw [← (hasDerivAt_dmBatchLogLikelihood N₀ pCount hzetaC hf_pos).deriv]
    exact hextr.deriv_eq_zero
  rw [dmScoreConc_eq_tail_sum N₀ hM hMs f zetaC] at hzero
  set L : ℝ := ∑ m ∈ Finset.Icc 1 M,
    ((Finset.univ.filter fun d ↦ m ≤ totalCount (N₀ d)).card : ℝ) /
      (zetaC * S + ((m - 1 : ℕ) : ℝ))
  set R : ℝ := ∑ s : ι, ∑ m ∈ Finset.Icc 1 (Ms s),
    (((Finset.univ.filter fun d ↦ m ≤ N₀ d s).card : ℝ) * f s) /
      (zetaC * S * f s + ((m - 1 : ℕ) : ℝ))
  have hL : (∑ m ∈ Finset.Icc 1 M,
      (((Finset.univ.filter fun d ↦ m ≤ totalCount (N₀ d)).card : ℝ) * S) /
        (zetaC * S + ((m - 1 : ℕ) : ℝ))) = S * L := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hR : (∑ s : ι, ∑ m ∈ Finset.Icc 1 (Ms s),
      (((Finset.univ.filter fun d ↦ m ≤ N₀ d s).card : ℝ) * S * f s) /
        (zetaC * S * f s + ((m - 1 : ℕ) : ℝ))) = S * R := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hL, hR] at hzero
  have hSR : S * (R - L) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hSR).resolve_left hS)).symm

/-- Specialization of `dm_mle_stationary_eq` to the empirical batch maxima
`M = Finset.univ.sup (totalCount ∘ N₀)` and `Ms s = Finset.univ.sup (N₀ · s)`. -/
theorem dm_mle_stationary_eq_sup {δ ι : Type*} [Fintype δ] [Fintype ι] [Nonempty ι]
    (N₀ : δ → ι → ℕ) (pCount : δ → ℝ) {f : ι → ℝ} {zetaC : ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s)
    (hextr : IsLocalExtr (dmBatchLogLikelihood N₀ pCount f) zetaC) :
    (∑ m ∈ Finset.Icc 1 (Finset.univ.sup fun d ↦ totalCount (N₀ d)),
        ((Finset.univ.filter fun d ↦ m ≤ totalCount (N₀ d)).card : ℝ) /
          (zetaC * (Fintype.card ι : ℝ) + ((m - 1 : ℕ) : ℝ))) =
      ∑ s : ι, ∑ m ∈ Finset.Icc 1 (Finset.univ.sup fun d ↦ N₀ d s),
        (((Finset.univ.filter fun d ↦ m ≤ N₀ d s).card : ℝ) * f s) /
          (zetaC * (Fintype.card ι : ℝ) * f s + ((m - 1 : ℕ) : ℝ)) :=
  dm_mle_stationary_eq N₀ pCount
    (fun d ↦ Finset.le_sup (f := fun d ↦ totalCount (N₀ d)) (Finset.mem_univ d))
    (fun d s ↦ Finset.le_sup (f := fun d ↦ N₀ d s) (Finset.mem_univ d)) hzetaC hf_pos hextr

end DirichletMultinomialMle

end

end Papers.arxiv_2210_09080
