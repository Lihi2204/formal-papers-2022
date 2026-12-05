module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The Weighted Mean Error (WME) Map and Gaussian Noise Laws

Formalization of Section 3 of
*Parameter Estimation with Maximal Updated Densities* by Michael Pilosov, Carlos
del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson (`arXiv:2212.04587`).
The linear WME affine representation, predicted covariance, and predictability threshold live in
`Papers/arxiv_2212_04587/WmePredictability.lean`.

## Main declarations

- `Papers.arxiv_2212_04587.meanErrorMap`: the data-constructed mean error (ME) QoI map
  `Q_ME(λ)_j = (1 / N_j) ∑_{i=1}^{N_j} (M_j(λ) - d_{j,i})`, with `_def`, `_apply`, and
  `@[fun_prop]` measurability and continuity lemmas.
- `Papers.arxiv_2212_04587.wmeMap`: the weighted mean error (WME) QoI map
  `Q_WME(λ)_j = (1 / √N_j) ∑_{i=1}^{N_j} (M_j(λ) - d_{j,i}) / σ_j`, with `_def`, `_apply`, and
  `@[fun_prop]` measurability and continuity lemmas.
- `Papers.arxiv_2212_04587.wmeLinearMatrix`, `Papers.arxiv_2212_04587.wmeBiasVec`: the matrix
  `A(N) = diag(√N_j / σ_j) * M` and data-dependent bias vector `b(N)` in the linear WME
  representation `Q_WME(λ) = A(N) λ + b(N)`, with `_def`, `_apply`, and `@[fun_prop]` APIs.
- `Papers.arxiv_2212_04587.fisherNeyman_sum_sq_eq`,
  `Papers.arxiv_2212_04587.gaussianLikelihood_prod_eq_fisherNeyman`,
  `Papers.arxiv_2212_04587.gaussianLikelihood_prod_eq_fisherNeyman_of_card_pos`,
  `Papers.arxiv_2212_04587.gaussianPDFReal_prod_eq_fisherNeyman`: Fisher–Neyman quadratic
  re-factorization showing that the sample mean is a sufficient statistic for the Gaussian
  data-likelihood.
- `Papers.arxiv_2212_04587.meanErrorMap_apply_eq_neg_sampleMean`,
  `Papers.arxiv_2212_04587.wmeMap_apply_eq_neg_noise`,
  `Papers.arxiv_2212_04587.hasLaw_meanErrorMap_eval`,
  `Papers.arxiv_2212_04587.hasLaw_meanErrorMap`,
  `Papers.arxiv_2212_04587.hasLaw_wmeMap_eval`, `Papers.arxiv_2212_04587.hasLaw_wmeMap`:
  exact Gaussian pushforward laws under additive i.i.d. `N(0, σ_j^2)` measurement noise
  (`Q_ME(λ†) ~ N(0, diag(σ_j^2 / N_j))` and `Q_WME(λ†) ~ N(0, I_m)`).

## Source correspondence

Corresponds to `main.tex`, Section 3:

- `\label{eq:fisher-neyman}`: `Papers.arxiv_2212_04587.fisherNeyman_sum_sq_eq`,
  `Papers.arxiv_2212_04587.gaussianLikelihood_prod_eq_fisherNeyman`,
  `Papers.arxiv_2212_04587.gaussianLikelihood_prod_eq_fisherNeyman_of_card_pos`,
  `Papers.arxiv_2212_04587.gaussianPDFReal_prod_eq_fisherNeyman`.
- `\label{eq:obs_data_error}`, `\label{eq:qoi_ME}`: `Papers.arxiv_2212_04587.meanErrorMap`,
  `Papers.arxiv_2212_04587.meanErrorMap_apply_eq_neg_sampleMean`,
  `Papers.arxiv_2212_04587.hasLaw_meanErrorMap_eval`,
  `Papers.arxiv_2212_04587.hasLaw_meanErrorMap`.
- `\label{eq:qoi_WME}`: `Papers.arxiv_2212_04587.wmeMap`,
  `Papers.arxiv_2212_04587.wmeMap_apply_eq_neg_noise`,
  `Papers.arxiv_2212_04587.hasLaw_wmeMap_eval`, `Papers.arxiv_2212_04587.hasLaw_wmeMap`.
- `\label{sec:MUD_analysis}`, `\label{eq:q_wme_linear}`:
  `Papers.arxiv_2212_04587.wmeLinearMatrix`, `Papers.arxiv_2212_04587.wmeBiasVec`
  (affine representation and predictability threshold in `WmePredictability.lean`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators NNReal RealInnerProductSpace

section Definitions

/-- Mean error (ME) data-constructed QoI map
`Q_ME(λ)_j = (1 / N_j) ∑_{i=1}^{N_j} (M_j(λ) - d_{j,i})`. -/
def meanErrorMap {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (1 / (N j : ℝ)) * ∑ i : Fin (N j), (M j lam - d j i)

/-- Unfolding lemma for `Papers.arxiv_2212_04587.meanErrorMap`. -/
lemma meanErrorMap_def {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    meanErrorMap M N d =
      fun lam ↦ WithLp.toLp 2 fun j ↦ (1 / (N j : ℝ)) * ∑ i : Fin (N j), (M j lam - d j i) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2212_04587.meanErrorMap`. -/
@[simp, grind =]
lemma meanErrorMap_apply {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) (lam : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    meanErrorMap M N d lam j = (1 / (N j : ℝ)) * ∑ i : Fin (N j), (M j lam - d j i) := by
  rfl

/-- Continuity of `Papers.arxiv_2212_04587.meanErrorMap` in the parameter `lam` when every
component measurement map `M j` is continuous. -/
@[fun_prop]
lemma continuous_meanErrorMap {m p : ℕ} {M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ j, Continuous (M j)) (N : Fin m → ℕ) (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    Continuous (meanErrorMap M N d) := by
  rw [meanErrorMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (hM j).sub continuous_const

/-- Measurability of `Papers.arxiv_2212_04587.meanErrorMap` in the parameter `lam` when every
component measurement map `M j` is measurable. -/
@[fun_prop]
lemma measurable_meanErrorMap {m p : ℕ} {M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ j, Measurable (M j)) (N : Fin m → ℕ) (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    Measurable (meanErrorMap M N d) := by
  rw [meanErrorMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact (hM j).sub measurable_const

/-- Continuity of `Papers.arxiv_2212_04587.meanErrorMap` as a function of the observed data
`d`. -/
@[fun_prop]
lemma continuous_meanErrorMap_data {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (N : Fin m → ℕ) (lam : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun d : (∀ j : Fin m, Fin (N j) → ℝ) ↦ meanErrorMap M N d lam) := by
  simp_rw [meanErrorMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact continuous_const.sub ((continuous_apply i).comp (continuous_apply j))

/-- Measurability of `Papers.arxiv_2212_04587.meanErrorMap` as a function of the observed data
`d`. -/
@[fun_prop]
lemma measurable_meanErrorMap_data {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (N : Fin m → ℕ) (lam : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun d : (∀ j : Fin m, Fin (N j) → ℝ) ↦ meanErrorMap M N d lam) :=
  (continuous_meanErrorMap_data M N lam).measurable

/-- Weighted mean error (WME) data-constructed QoI map
`Q_WME(λ)_j = (1 / √N_j) ∑_{i=1}^{N_j} (M_j(λ) - d_{j,i}) / σ_j`. -/
def wmeMap {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    (1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), (M j lam - d j i) / σ j

/-- Unfolding lemma for `Papers.arxiv_2212_04587.wmeMap`. -/
lemma wmeMap_def {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    wmeMap M N σ d = fun lam ↦ WithLp.toLp 2 fun j ↦
      (1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), (M j lam - d j i) / σ j := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2212_04587.wmeMap`. -/
@[simp, grind =]
lemma wmeMap_apply {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (j : Fin m) :
    wmeMap M N σ d lam j =
      (1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), (M j lam - d j i) / σ j := by
  rfl

/-- Continuity of `Papers.arxiv_2212_04587.wmeMap` in the parameter `lam` when every component
measurement map `M j` is continuous. -/
@[fun_prop]
lemma continuous_wmeMap {m p : ℕ} {M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ j, Continuous (M j)) (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    Continuous (wmeMap M N σ d) := by
  rw [wmeMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact ((hM j).sub continuous_const).div_const (σ j)

/-- Measurability of `Papers.arxiv_2212_04587.wmeMap` in the parameter `lam` when every
component measurement map `M j` is measurable. -/
@[fun_prop]
lemma measurable_wmeMap {m p : ℕ} {M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ j, Measurable (M j)) (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    Measurable (wmeMap M N σ d) := by
  rw [wmeMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact ((hM j).sub measurable_const).div_const (σ j)

/-- Continuity of `Papers.arxiv_2212_04587.wmeMap` as a function of the observed data `d`. -/
@[fun_prop]
lemma continuous_wmeMap_data {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun d : (∀ j : Fin m, Fin (N j) → ℝ) ↦ wmeMap M N σ d lam) := by
  simp_rw [wmeMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (continuous_const.sub
    ((continuous_apply i : Continuous fun x : Fin (N j) → ℝ ↦ x i).comp
      (continuous_apply j :
        Continuous fun d : (∀ k : Fin m, Fin (N k) → ℝ) ↦ d j))).div_const (σ j)

/-- Measurability of `Papers.arxiv_2212_04587.wmeMap` as a function of the observed data `d`. -/
@[fun_prop]
lemma measurable_wmeMap_data {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun d : (∀ j : Fin m, Fin (N j) → ℝ) ↦ wmeMap M N σ d lam) :=
  (continuous_wmeMap_data M N σ lam).measurable

/-- Linear operator `A(N) = diag(√N_j / σ_j) * M` representing the linear WME map
`Q_WME(λ) = A(N) λ + b(N)`. -/
def wmeLinearMatrix {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) * M

/-- Unfolding lemma for `Papers.arxiv_2212_04587.wmeLinearMatrix`. -/
lemma wmeLinearMatrix_def {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) :
    wmeLinearMatrix M N σ = Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) * M := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2212_04587.wmeLinearMatrix`. -/
@[simp, grind =]
lemma wmeLinearMatrix_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Fin m → ℕ)
    (σ : Fin m → ℝ) (j : Fin m) (k : Fin p) :
    wmeLinearMatrix M N σ j k = (Real.sqrt (N j : ℝ) / σ j) * M j k := by
  rw [wmeLinearMatrix_def, Matrix.diagonal_mul]

/-- Continuity of `Papers.arxiv_2212_04587.wmeLinearMatrix` in the forward linear matrix
`M`. -/
@[fun_prop]
lemma continuous_wmeLinearMatrix {m p : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Continuous (fun M : Matrix (Fin m) (Fin p) ℝ ↦ wmeLinearMatrix M N σ) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [wmeLinearMatrix_apply]
  exact continuous_const.mul
    ((continuous_apply k : Continuous fun r : Fin p → ℝ ↦ r k).comp
      (continuous_apply j : Continuous fun M : Matrix (Fin m) (Fin p) ℝ ↦ M j))

/-- Measurability of `Papers.arxiv_2212_04587.wmeLinearMatrix` in the forward linear matrix
`M`. -/
@[fun_prop]
lemma measurable_wmeLinearMatrix {m p : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Measurable (fun M : Matrix (Fin m) (Fin p) ℝ ↦ wmeLinearMatrix M N σ) :=
  (continuous_wmeLinearMatrix N σ).measurable

/-- Data-dependent bias vector `b(N)_j = -(1 / √N_j) ∑_{i=1}^{N_j} d_{j,i} / σ_j` in the
affine WME representation `Q_WME(λ) = A(N) λ + b(N)`. -/
def wmeBiasVec {m : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), d j i / σ j

/-- Unfolding lemma for `Papers.arxiv_2212_04587.wmeBiasVec`. -/
lemma wmeBiasVec_def {m : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    wmeBiasVec N σ = fun d ↦
      WithLp.toLp 2 fun j ↦ -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), d j i / σ j := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2212_04587.wmeBiasVec`. -/
@[simp, grind =]
lemma wmeBiasVec_apply {m : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) (j : Fin m) :
    wmeBiasVec N σ d j = -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), d j i / σ j := by
  rfl

/-- Continuity of `Papers.arxiv_2212_04587.wmeBiasVec` in the observed data `d`. -/
@[fun_prop]
lemma continuous_wmeBiasVec {m : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Continuous (wmeBiasVec N σ) := by
  rw [wmeBiasVec_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact ((continuous_apply i : Continuous fun x : Fin (N j) → ℝ ↦ x i).comp
    (continuous_apply j :
      Continuous fun d : (∀ k : Fin m, Fin (N k) → ℝ) ↦ d j)).div_const (σ j)

/-- Measurability of `Papers.arxiv_2212_04587.wmeBiasVec` in the observed data `d`. -/
@[fun_prop]
lemma measurable_wmeBiasVec {m : ℕ} (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Measurable (wmeBiasVec N σ) :=
  (continuous_wmeBiasVec N σ).measurable

end Definitions

section FisherNeyman

/-- Fisher–Neyman quadratic sum-of-squares decomposition:
`∑ i, (d i - μ) ^ 2 = sampleSumSqDev d + |ι| * (sampleMean d - μ) ^ 2`. -/
theorem fisherNeyman_sum_sq_eq {ι : Type*} [Fintype ι] (d : ι → ℝ) (μ : ℝ) :
    ∑ i : ι, (d i - μ) ^ 2 =
      sampleSumSqDev d + (Fintype.card ι : ℝ) * (sampleMean d - μ) ^ 2 :=
  sum_sq_sub_const_eq_sampleSumSqDev_add d μ

/-- Fisher–Neyman factorization of the unnormalized i.i.d. Gaussian data-likelihood product
over any finite index type `ι` and nonzero standard deviation `σ`. -/
theorem gaussianLikelihood_prod_eq_fisherNeyman {ι : Type*} [Fintype ι]
    {σ : ℝ} (hσ : σ ≠ 0) (d : ι → ℝ) (μ : ℝ) :
    ∏ i : ι, Real.exp (-((d i - μ) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(sampleSumSqDev d) / (2 * σ ^ 2)) *
        Real.exp (-((Fintype.card ι : ℝ) * (sampleMean d - μ) ^ 2) / (2 * σ ^ 2)) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hsum : ∑ i : ι, -((d i - μ) ^ 2) / (2 * σ ^ 2) =
      (-(∑ i : ι, (d i - μ) ^ 2)) / (2 * σ ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum, fisherNeyman_sum_sq_eq]
  field_simp [hσ]
  ring

/-- Fisher–Neyman factorization of the i.i.d. Gaussian likelihood with sample-mean variance
denominator `2 * (σ ^ 2 / |ι|)` when `0 < Fintype.card ι` and `σ ≠ 0`. -/
theorem gaussianLikelihood_prod_eq_fisherNeyman_of_card_pos {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) {σ : ℝ} (hσ : σ ≠ 0) (d : ι → ℝ) (μ : ℝ) :
    ∏ i : ι, Real.exp (-((d i - μ) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(sampleSumSqDev d) / (2 * σ ^ 2)) *
        Real.exp (-((sampleMean d - μ) ^ 2) / (2 * (σ ^ 2 / (Fintype.card ι : ℝ)))) := by
  rw [gaussianLikelihood_prod_eq_fisherNeyman hσ d μ]
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  congr 2
  field_simp [hσ, hcard_ne]

/-- Fisher–Neyman factorization of the normalized i.i.d. Gaussian PDF product
`∏ i : ι, gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (d i)` when `0 < Fintype.card ι` and `0 < σ`. -/
theorem gaussianPDFReal_prod_eq_fisherNeyman {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) {σ : ℝ} (hσ : 0 < σ) (d : ι → ℝ) (μ : ℝ) :
    ∏ i : ι, gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (d i) =
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ Fintype.card ι *
        Real.exp (-(sampleSumSqDev d) / (2 * σ ^ 2)) *
          Real.exp (-((sampleMean d - μ) ^ 2) / (2 * (σ ^ 2 / (Fintype.card ι : ℝ)))) := by
  rw [gaussianPDFReal_def μ ⟨σ ^ 2, sq_nonneg σ⟩]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ Fintype.card ι *
      ∏ i : ι, Real.exp (-((d i - μ) ^ 2) / (2 * σ ^ 2)) = _
  have hnorm : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hnorm, gaussianLikelihood_prod_eq_fisherNeyman_of_card_pos hcard hσ.ne' d μ, mul_assoc]

end FisherNeyman

section GaussianLaws

/-- Evaluating the mean error map at the true parameter `lam_true` under additive noise
`d_{j,i} = M_j(lam_true) + ξ_{j,i}` gives the negated sample mean of the `j`-th noise vector. -/
theorem meanErrorMap_apply_eq_neg_sampleMean {m p : ℕ}
    (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (lam_true : EuclideanSpace ℝ (Fin p)) (ξ : (j : Fin m) × Fin (N j) → ℝ) (j : Fin m) :
    meanErrorMap M N (fun j i ↦ M j lam_true + ξ ⟨j, i⟩) lam_true j =
      -sampleMean (fun i : Fin (N j) ↦ ξ ⟨j, i⟩) := by
  simp only [meanErrorMap_apply, sampleMean_apply, Fintype.card_fin,
    sub_add_cancel_left, Finset.sum_neg_distrib]
  ring

/-- Evaluating the WME map at the true parameter `lam_true` under additive noise
`d_{j,i} = M_j(lam_true) + ξ_{j,i}` isolates the negated scaled noise sum
`-(1 / √N_j) ∑_{i=1}^{N_j} ξ_{j,i} / σ_j`. -/
theorem wmeMap_apply_eq_neg_noise {m p : ℕ}
    (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (lam_true : EuclideanSpace ℝ (Fin p)) (ξ : (j : Fin m) × Fin (N j) → ℝ) (j : Fin m) :
    wmeMap M N σ (fun j i ↦ M j lam_true + ξ ⟨j, i⟩) lam_true j =
      -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), ξ ⟨j, i⟩ / σ j := by
  simp only [wmeMap_apply, sub_add_cancel_left, neg_div, Finset.sum_neg_distrib]
  ring

/-- Helper identifying the pushforward of `Measure.pi (fun _ : Fin n ↦ N(0, s^2))` under the
negative WME scaling `v ↦ -(1 / √n) ∑ i, v i / s` as `N(0, 1)`. -/
private lemma measurePreserving_wmeFiber {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (fun v : Fin n → ℝ ↦ -(1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, v i / s)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩)
      (gaussianReal 0 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmean : HasLaw (sampleMean : (Fin n → ℝ) → ℝ)
      (gaussianReal 0 ⟨s ^ 2 / (Fintype.card (Fin n) : ℝ), by positivity⟩)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) :=
    hasLaw_sampleMean_pi_gaussianReal 0 hs
  have hscale := gaussianReal_const_mul hmean (-(Real.sqrt (n : ℝ) / s))
  have hm : Measurable (fun v : Fin n → ℝ ↦ -(1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, v i / s) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.div_const (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) i) s)
  refine ⟨hm, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfun : (fun v : Fin n → ℝ ↦ -(1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, v i / s) =
      fun v ↦ -(Real.sqrt (n : ℝ) / s) * sampleMean v := by
    funext v
    rw [sampleMean_apply, Fintype.card_fin, ← Finset.sum_div]
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsqrt_ne, hs.ne', hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  rw [hfun]
  refine hscale.map_eq.trans ?_
  congr 1
  · ring
  · apply NNReal.coe_injective
    change (-(Real.sqrt (n : ℝ) / s)) ^ 2 * (s ^ 2 / (Fintype.card (Fin n) : ℝ)) = 1
    rw [neg_sq, div_pow, Real.sq_sqrt hn_pos.le, Fintype.card_fin]
    field_simp [hs.ne', hn_pos.ne']

/-- Exact componentwise Gaussian law `N(0, σ_j^2 / N_j)` for the mean error (ME) map evaluated at
the true parameter `lam_true` under independent `N(0, σ_j^2)` measurement errors. -/
theorem hasLaw_meanErrorMap_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (hN : ∀ j, 0 < N j) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (lam_true : EuclideanSpace ℝ (Fin p)) (ξ : (j : Fin m) × Fin (N j) → Ω → ℝ)
    (hindep : iIndepFun ξ P)
    (hξ : ∀ j i, HasLaw (ξ ⟨j, i⟩) (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P)
    (j : Fin m) :
    HasLaw (fun ω ↦ meanErrorMap M N (fun j i ↦ M j lam_true + ξ ⟨j, i⟩ ω) lam_true j)
      (gaussianReal 0 ⟨(σ j) ^ 2 / (N j : ℝ), by positivity⟩) P := by
  have : Nonempty (Fin (N j)) := ⟨⟨0, hN j⟩⟩
  have hpre : iIndepFun (fun (i : Fin (N j)) ω ↦ ξ ⟨j, i⟩ ω) P :=
    hindep.precomp (g := fun i : Fin (N j) ↦ (⟨j, i⟩ : (k : Fin m) × Fin (N k)))
      fun _ _ h ↦ by cases h; rfl
  have hmean := hasLaw_sampleMean_of_iIndepFun (hσ j) hpre (fun i ↦ hξ j i)
  have hneg := gaussianReal_neg hmean
  simp only [neg_zero, Fintype.card_fin] at hneg
  refine hneg.congr (ae_of_all _ fun ω ↦ ?_)
  exact meanErrorMap_apply_eq_neg_sampleMean M N lam_true (fun q ↦ ξ q ω) j

/-- Exact componentwise standard normal law `N(0, 1)` for each coordinate of the WME map evaluated
at the true parameter `lam_true` under independent `N(0, σ_j^2)` measurement errors. -/
theorem hasLaw_wmeMap_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (hN : ∀ j, 0 < N j) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (lam_true : EuclideanSpace ℝ (Fin p)) (ξ : (j : Fin m) × Fin (N j) → Ω → ℝ)
    (hindep : iIndepFun ξ P)
    (hξ : ∀ j i, HasLaw (ξ ⟨j, i⟩) (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P)
    (j : Fin m) :
    HasLaw (fun ω ↦ wmeMap M N σ (fun j i ↦ M j lam_true + ξ ⟨j, i⟩ ω) lam_true j)
      (gaussianReal 0 1) P := by
  have hme := hasLaw_meanErrorMap_eval M N hN σ hσ lam_true ξ hindep hξ j
  have hmul := gaussianReal_const_mul hme (Real.sqrt (N j : ℝ) / σ j)
  have hmean0 : Real.sqrt (N j : ℝ) / σ j * 0 = 0 := by ring
  have hvar1 : NNReal.mk ((Real.sqrt (N j : ℝ) / σ j) ^ 2) (sq_nonneg _) *
      ⟨(σ j) ^ 2 / (N j : ℝ), by positivity⟩ = 1 := by
    apply NNReal.coe_injective
    have hNj : (0 : ℝ) < N j := Nat.cast_pos.mpr (hN j)
    change (Real.sqrt (N j : ℝ) / σ j) ^ 2 * ((σ j) ^ 2 / (N j : ℝ)) = 1
    rw [div_pow, Real.sq_sqrt hNj.le]
    field_simp [(hσ j).ne', hNj.ne']
  rw [hmean0, hvar1] at hmul
  refine hmul.congr (ae_of_all _ fun ω ↦ ?_)
  have hNj : (0 : ℝ) < N j := Nat.cast_pos.mpr (hN j)
  have hsq : Real.sqrt (N j : ℝ) * Real.sqrt (N j : ℝ) = (N j : ℝ) :=
    Real.mul_self_sqrt hNj.le
  have hsqrt_ne : Real.sqrt (N j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNj).ne'
  have hdiv_sqrt : (1 : ℝ) / Real.sqrt (N j : ℝ) = Real.sqrt (N j : ℝ) / (N j : ℝ) := by
    rw [div_eq_div_iff hsqrt_ne hNj.ne', one_mul, hsq]
  simp only [meanErrorMap_apply, wmeMap_apply, ← Finset.sum_div]
  rw [hdiv_sqrt]
  ring

/-- Exact multivariate standard normal law `N(0, I_m)` of the full WME map evaluated at the true
parameter `lam_true` under independent `N(0, σ_j^2)` measurement errors. -/
theorem hasLaw_wmeMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (hN : ∀ j, 0 < N j) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (lam_true : EuclideanSpace ℝ (Fin p)) (ξ : (j : Fin m) × Fin (N j) → Ω → ℝ)
    (hindep : iIndepFun ξ P)
    (hξ : ∀ j i, HasLaw (ξ ⟨j, i⟩) (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P) :
    HasLaw (fun ω ↦ wmeMap M N σ (fun j i ↦ M j lam_true + ξ ⟨j, i⟩ ω) lam_true)
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hpi : HasLaw (fun ω (q : (j : Fin m) × Fin (N j)) ↦ ξ q ω)
      (Measure.pi fun q : (j : Fin m) × Fin (N j) ↦
        gaussianReal 0 ⟨(σ q.1) ^ 2, sq_nonneg (σ q.1)⟩) P :=
    hindep.hasLaw_pi fun q ↦ hξ q.1 q.2
  have hsf : ∀ (j : Fin m) (_ : Fin (N j)),
      SigmaFinite (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) := fun j _ ↦ by
    let _ : IsProbabilityMeasure (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) :=
      instIsProbabilityMeasureGaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩
    infer_instance
  have hcurry : HasLaw (fun ω (j : Fin m) (i : Fin (N j)) ↦ ξ ⟨j, i⟩ ω)
      (Measure.pi fun j : Fin m ↦ Measure.pi fun _ : Fin (N j) ↦
        gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P :=
    (@TauCeti.measurePreserving_piCurry (Fin m) (fun j ↦ Fin (N j)) _ _ _ _
      (fun j (_ : Fin (N j)) ↦ gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) hsf).hasLaw.comp hpi
  have hfib_mp : MeasurePreserving
      (fun (x : ∀ j : Fin m, Fin (N j) → ℝ) j ↦
        -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), x j i / σ j)
      (Measure.pi fun j : Fin m ↦ Measure.pi fun _ : Fin (N j) ↦
        gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun j ↦ measurePreserving_wmeFiber (hN j) (hσ j)
  have hcoords : HasLaw
      (fun ω (j : Fin m) ↦
        -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), ξ ⟨j, i⟩ ω / σ j)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) P :=
    hfib_mp.hasLaw.comp hcurry
  have htoLp : HasLaw
      (fun ω ↦ WithLp.toLp 2 fun j : Fin m ↦
        -(1 / Real.sqrt (N j : ℝ)) * ∑ i : Fin (N j), ξ ⟨j, i⟩ ω / σ j)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (WithLp.toLp 2)) P :=
    (hasLaw_map (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable).comp
      hcoords
  have hgauss0 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin m))
  simp only [PiLp.zero_apply] at hgauss0
  rw [← hgauss0] at htoLp
  refine htoLp.congr (ae_of_all _ fun ω ↦ ?_)
  ext j
  simpa using wmeMap_apply_eq_neg_noise M N σ lam_true (fun q ↦ ξ q ω) j

/-- Exact multivariate normal law `N(0, diag(σ_j^2 / N_j))` of the mean error (ME) map
evaluated at the true parameter `lam_true` under independent `N(0, σ_j^2)` measurement errors. -/
theorem hasLaw_meanErrorMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin p) → ℝ) (N : Fin m → ℕ)
    (hN : ∀ j, 0 < N j) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (lam_true : EuclideanSpace ℝ (Fin p)) (ξ : (j : Fin m) × Fin (N j) → Ω → ℝ)
    (hindep : iIndepFun ξ P)
    (hξ : ∀ j i, HasLaw (ξ ⟨j, i⟩) (gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) P) :
    HasLaw (fun ω ↦ meanErrorMap M N (fun j i ↦ M j lam_true + ξ ⟨j, i⟩ ω) lam_true)
      (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σ j) ^ 2 / (N j : ℝ))) P := by
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ σ j / Real.sqrt (N j : ℝ)
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) Matrix.PosSemidef.one L 0
  have hcov : L * 1 * Lᵀ = Matrix.diagonal fun j ↦ (σ j) ^ 2 / (N j : ℝ) := by
    rw [Matrix.mul_one]
    simp only [L, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    have hNj : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
    rw [← sq, div_pow, Real.sq_sqrt hNj]
  simp only [map_zero, add_zero, hcov] at hmap
  have hwme := hasLaw_wmeMap M N hN σ hσ lam_true ξ hindep hξ
  have haff : HasLaw (fun ω ↦ L.toEuclideanLin
      (wmeMap M N σ (fun j i ↦ M j lam_true + ξ ⟨j, i⟩ ω) lam_true))
      (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σ j) ^ 2 / (N j : ℝ))) P :=
    (HasLaw.mk (by fun_prop) hmap).comp hwme
  refine haff.congr (ae_of_all _ fun ω ↦ ?_)
  ext j
  have hNj : (0 : ℝ) < N j := Nat.cast_pos.mpr (hN j)
  have hsq : Real.sqrt (N j : ℝ) * Real.sqrt (N j : ℝ) = (N j : ℝ) :=
    Real.mul_self_sqrt hNj.le
  simp only [Matrix.toLpLin_apply, L, Matrix.mulVec_diagonal,
    wmeMap_apply, meanErrorMap_apply]
  have hsum_div : (∑ i : Fin (N j), (M j lam_true - (M j lam_true + ξ ⟨j, i⟩ ω)) / σ j) =
      (∑ i : Fin (N j), (M j lam_true - (M j lam_true + ξ ⟨j, i⟩ ω))) / σ j :=
    (Finset.sum_div _ _ _).symm
  rw [hsum_div]
  calc
    (1 / (N j : ℝ)) * ∑ i : Fin (N j), (M j lam_true - (M j lam_true + ξ ⟨j, i⟩ ω))
        = (σ j / σ j) * (1 / (Real.sqrt (N j : ℝ) * Real.sqrt (N j : ℝ))) *
            (∑ i : Fin (N j), (M j lam_true - (M j lam_true + ξ ⟨j, i⟩ ω))) := by
          rw [div_self (hσ j).ne', hsq, one_mul]
    _ = (σ j / Real.sqrt (N j : ℝ)) * ((1 / Real.sqrt (N j : ℝ)) *
          ((∑ i : Fin (N j), (M j lam_true - (M j lam_true + ξ ⟨j, i⟩ ω))) / σ j)) := by ring

end GaussianLaws

end Papers.arxiv_2212_04587
