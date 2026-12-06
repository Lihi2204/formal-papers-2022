/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.StrongConvergence
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Probability.StochasticApproximation.LinearizedRecursion
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.CondExp

/-!
# Asymptotic Normality Preparation for SPSA1-A

Assumption 2', limiting Gaussian mean and repaired covariance parameters,
rescaled martingale-difference noise `spsaScaledNoise`, integral-averaged Hessian linearization
along the segment between `x̂_k` and `x*`, and the unconditional Lindeberg verification for
Proposition 2 of Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation
stochastic approximation: towards one-measurement per iteration* (`arXiv:2203.03075v1`,
Section 2.2 and Appendix D).

## Main declarations

* `Papers.arxiv_2203_03075.HasBoundedSpsaNoiseMoment`: Assumption 2'.
* `Papers.arxiv_2203_03075.spsaBetaPlus`: asymptotic exponent shift `β_+` (`β` if `α = 1`, `0`
  if `α < 1`).
* `Papers.arxiv_2203_03075.spsaProp2Mean`, `Papers.arxiv_2203_03075.spsaProp2Cov`: limiting
  Gaussian mean `μ` and repaired covariance `Pᵀ M P` of Proposition 2.
* `Papers.arxiv_2203_03075.spsaScaledNoise`: Fabian noise `V_k = k^{-γ} e_k`.
* `Papers.arxiv_2203_03075.spsaAvgHessian`, `Papers.arxiv_2203_03075.spsaTruncAvgHessian`:
  integral-averaged Hessian `H̄(x, x*)` satisfying `∇f(x) - ∇f(x*) = H̄(x, x*) (x - x*)`,
  continuity, measurability, and convergence `H̄(x_k, x*) → H(x*)`.
* `Papers.arxiv_2203_03075.integral_norm_spsaScaledNoise_rpow_le`,
  `Papers.arxiv_2203_03075.spsaScaledNoise_lindeberg`: uniform `(2 + δ)`-moment bound and
  unconditional Lindeberg condition `E[1_{‖V_k‖² ≥ r k^α} ‖V_k‖²] → 0` for all `r > 0` under
  Assumption 2' (Appendix D, L710–723).

## Source correspondence

*  (`SPSA1-A-arxiv.tex`, L339–341) and Appendix D (, L646–724).

## Formalization Notes

* Covariance conjugation in `spsaProp2Cov` uses `Pᵀ * M * P` (under `P * H(x*) * Pᵀ = a⁻¹ diag(λ)`)
  rather than `P * M * Pᵀ` as printed in `SPSA1-A-arxiv.tex` L351; see
  `README.md#formalization-notes` and `Papers/arxiv_2203_03075/ErrataCounterexamples.lean`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

/-! ### 1. Assumption 2', Limiting Parameters, and Rescaled Noise -/

/-- **Assumption 2'** of Li, Xia, and Xu (`arXiv:2203.03075v1`, L339–341):
there exist `δ > 0`, `α₀ > 0`, `α₁ > 0` such that uniformly over all `k : ℕ`,
`E[|ε_k^±|^{2+δ}] ≤ α₀` and `E[|f(x̂_k ± c_k ξ_k)|^{2+δ}] ≤ α₁`. -/
@[expose] def HasBoundedSpsaNoiseMoment {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℕ → ℝ)
    (xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (εPlus εMinus : ℕ → Ω → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ α₀ > 0, ∃ α₁ > 0, ∀ k,
    Integrable (fun ω ↦ |εPlus k ω| ^ (2 + δ)) P ∧
    Integrable (fun ω ↦ |εMinus k ω| ^ (2 + δ)) P ∧
    Integrable (fun ω ↦ |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ)) P ∧
    Integrable (fun ω ↦ |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ)) P ∧
    (∫ ω, |εPlus k ω| ^ (2 + δ) ∂P ≤ α₀) ∧
    (∫ ω, |εMinus k ω| ^ (2 + δ) ∂P ≤ α₀) ∧
    (∫ ω, |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ) ∂P ≤ α₁) ∧
    (∫ ω, |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ) ∂P ≤ α₁)

/-- Characterization of `HasBoundedSpsaNoiseMoment`. -/
@[simp] lemma hasBoundedSpsaNoiseMoment_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℕ → ℝ}
    {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ} :
    HasBoundedSpsaNoiseMoment P f c xHat ξ εPlus εMinus ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ α₀ > 0, ∃ α₁ > 0, ∀ k,
        Integrable (fun ω ↦ |εPlus k ω| ^ (2 + δ)) P ∧
        Integrable (fun ω ↦ |εMinus k ω| ^ (2 + δ)) P ∧
        Integrable (fun ω ↦ |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ)) P ∧
        Integrable (fun ω ↦ |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ)) P ∧
        (∫ ω, |εPlus k ω| ^ (2 + δ) ∂P ≤ α₀) ∧
        (∫ ω, |εMinus k ω| ^ (2 + δ) ∂P ≤ α₀) ∧
        (∫ ω, |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ) ∂P ≤ α₁) ∧
        (∫ ω, |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ) ∂P ≤ α₁) :=
  Iff.rfl

private lemma rpow_add_le_two_rpow {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 ≤ p) :
    (u + v) ^ p ≤ (2 : ℝ) ^ (p - 1) * (u ^ p + v ^ p) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨u, hu⟩ ⟨v, hv⟩ hp
  exact_mod_cast h

private lemma integrable_sq_and_bound_of_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ |g ω| ^ (2 + δ)) P)
    (hg_le : ∫ ω, |g ω| ^ (2 + δ) ∂P ≤ B) :
    Integrable (fun ω ↦ g ω ^ 2) P ∧ ∫ ω, g ω ^ 2 ∂P ≤ 1 + B := by
  have hpt : ∀ ω, g ω ^ 2 ≤ 1 + |g ω| ^ (2 + δ) := fun ω ↦ by
    rw [← sq_abs (g ω)]
    rcases le_or_gt |g ω| 1 with h1 | h1
    · have hsq : |g ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (g ω)]
      linarith [Real.rpow_nonneg (abs_nonneg (g ω)) (2 + δ)]
    · have hpow : |g ω| ^ (2 : ℝ) ≤ |g ω| ^ (2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      have h2 : |g ω| ^ (2 : ℝ) = |g ω| ^ 2 := Real.rpow_two |g ω|
      rw [h2] at hpow
      linarith
  have hsum_int : Integrable (fun ω ↦ (1 : ℝ) + |g ω| ^ (2 + δ)) P :=
    (integrable_const (1 : ℝ)).add hg_int
  have hint : Integrable (fun ω ↦ g ω ^ 2) P :=
    hsum_int.mono ((hg_meas.pow_const 2).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (le_trans (sq_nonneg _) (hpt ω))]
        exact hpt ω)
  refine ⟨hint, (integral_mono hint hsum_int hpt).trans ?_⟩
  rw [integral_add (integrable_const (1 : ℝ)) hg_int, integral_const, probReal_univ, one_smul]
  linarith

/-- Assumption 2' (`HasBoundedSpsaNoiseMoment`) implies Assumption 2 (`HasBoundedSpsaNoise`). -/
theorem HasBoundedSpsaNoiseMoment.hasBoundedSpsaNoise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f) {c : ℕ → ℝ}
    {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (h : HasBoundedSpsaNoiseMoment P f c xHat ξ εPlus εMinus) :
    HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus := by
  obtain ⟨δ, hδ, α₀, hα₀, α₁, hα₁, hbdd⟩ := h
  refine ⟨1 + α₀, by positivity, 1 + α₁, by positivity, fun k ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, b1, b2, b3, b4⟩ := hbdd k
  have hp1 := integrable_sq_and_bound_of_rpow hδ (hε_plus_meas k) h1 b1
  have hp2 := integrable_sq_and_bound_of_rpow hδ (hε_minus_meas k) h2 b2
  have hp3 := integrable_sq_and_bound_of_rpow hδ
    (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add ((hξ_meas k).const_smul (c k)))) h3 b3
  have hp4 := integrable_sq_and_bound_of_rpow hδ
    (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub ((hξ_meas k).const_smul (c k)))) h4 b4
  exact ⟨hp1.1, hp2.1, hp3.1, hp4.1, hp1.2, hp2.2, hp3.2, hp4.2⟩

/-- Exponent shift `β_+` from Proposition 2 (, L352): `β_+ = β` if `α = 1`, and
`β_+ = 0` otherwise (`α < 1`). -/
@[expose] noncomputable def spsaBetaPlus (α γ : ℝ) : ℝ :=
  if α = 1 then α - 2 * γ else 0

/-- Definitional formula for `spsaBetaPlus`. -/
lemma spsaBetaPlus_def (α γ : ℝ) :
    spsaBetaPlus α γ = if α = 1 then α - 2 * γ else 0 :=
  rfl

/-- Evaluation of `spsaBetaPlus` at `α = 1`. -/
@[simp] lemma spsaBetaPlus_one (γ : ℝ) : spsaBetaPlus 1 γ = 1 - 2 * γ := by
  simp [spsaBetaPlus_def]

/-- Evaluation of `spsaBetaPlus` when `α < 1`. -/
lemma spsaBetaPlus_of_lt_one {α γ : ℝ} (hα : α < 1) : spsaBetaPlus α γ = 0 := by
  simp [spsaBetaPlus_def, hα.ne]

/-- Limiting Gaussian mean `μ` in Proposition 2 (, L353–362): `0` when
`3 γ - α / 2 > 0`, and `(a H(x*) - (1/2) β_+ I)⁻¹ T` when `3 γ - α / 2 = 0`, where
`T = -(a * c²) • spsaCubicBiasLimit f x*`. -/
@[expose] noncomputable def spsaProp2Mean {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (a c α γ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if 3 * γ - α / 2 > 0 then
    0
  else
    ((a • Optimization.hessianMatrix f xStar -
        ((spsaBetaPlus α γ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹).toEuclideanLin
      ((-(a * c ^ 2)) • spsaCubicBiasLimit f xStar)

/-- Definitional formula for `spsaProp2Mean`. -/
lemma spsaProp2Mean_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (a c α γ : ℝ) :
    spsaProp2Mean f xStar a c α γ =
      if 3 * γ - α / 2 > 0 then
        0
      else
        ((a • Optimization.hessianMatrix f xStar -
            ((spsaBetaPlus α γ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹).toEuclideanLin
          ((-(a * c ^ 2)) • spsaCubicBiasLimit f xStar) :=
  rfl

/-- Repaired asymptotic covariance matrix `Pᵀ M P` in Proposition 2 (, L351–352),
where `M = (1/4) a² c⁻² σ² diag((2 λ_i - β_+)⁻¹)`. -/
@[expose] noncomputable def spsaProp2Cov {n : ℕ}
    (P_orth : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (a c σSq α γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  P_orthᵀ *
    (((1 / 4 : ℝ) * a ^ 2 * c ^ (-2 : ℤ) * σSq) •
      Matrix.diagonal (fun i ↦ (2 * lam i - spsaBetaPlus α γ)⁻¹)) * P_orth

/-- Definitional formula for `spsaProp2Cov`. -/
lemma spsaProp2Cov_def {n : ℕ}
    (P_orth : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (a c σSq α γ : ℝ) :
    spsaProp2Cov P_orth lam a c σSq α γ =
      P_orthᵀ *
        (((1 / 4 : ℝ) * a ^ 2 * c ^ (-2 : ℤ) * σSq) •
          Matrix.diagonal (fun i ↦ (2 * lam i - spsaBetaPlus α γ)⁻¹)) * P_orth :=
  rfl

/-- Positive semidefiniteness of `spsaProp2Cov` when `σ² ≥ 0` and `2 λ_i > β_+` for all `i`. -/
theorem posSemidef_spsaProp2Cov {n : ℕ} (P_orth : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} {a c σSq α γ : ℝ} (hσSq : 0 ≤ σSq)
    (hlam : ∀ i, spsaBetaPlus α γ < 2 * lam i) :
    (spsaProp2Cov P_orth lam a c σSq α γ).PosSemidef := by
  rw [spsaProp2Cov_def]
  have hdiag : (Matrix.diagonal (fun i ↦ (2 * lam i - spsaBetaPlus α γ)⁻¹)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ inv_nonneg.mpr (by linarith [hlam i])
  have hscal : 0 ≤ (1 / 4 : ℝ) * a ^ 2 * c ^ (-2 : ℤ) * σSq := by
    have hz : 0 ≤ c ^ (-2 : ℤ) := by
      rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact inv_nonneg.mpr (sq_nonneg c)
    positivity
  have hM := hdiag.smul hscal
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hM.mul_mul_conjTranspose_same P_orthᵀ

/-- Rescaled Fabian martingale-difference noise `V_k = (k : ℝ)^{-γ} • e_k` from Appendix D
(L654). -/
@[expose] noncomputable def spsaScaledNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (γ : ℝ) (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  ((k : ℝ) ^ (-γ)) • spsaNoise P xHat gHat ξHat k ω

/-- Definitional formula for `spsaScaledNoise`. -/
lemma spsaScaledNoise_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (γ : ℝ) (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ω : Ω) :
    spsaScaledNoise P γ xHat gHat ξHat k ω =
      ((k : ℝ) ^ (-γ)) • spsaNoise P xHat gHat ξHat k ω :=
  rfl

/-! ### 2. Integral-Averaged Hessian Linearization and Convergence -/

/-- Integral-averaged Hessian along the line segment from `xStar` to `x`:
`H̄(x, x*)_{ij} = ∫_0^1 H(x* + t (x - x*))_{ij} dt`. -/
@[expose] noncomputable def spsaAvgHessian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in (0 : ℝ)..1,
      Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j

/-- Entrywise formula for `spsaAvgHessian`. -/
@[simp] lemma spsaAvgHessian_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    spsaAvgHessian f xStar x i j =
      ∫ t in (0 : ℝ)..1,
        Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j :=
  rfl

/-- Exact fundamental-theorem-of-calculus linearization of `∇f(x) - ∇f(x*)`:
if `f` is `C²` on `Metric.ball xStar r` and `x ∈ Metric.ball xStar r`, then
`gradient f x - gradient f xStar = (spsaAvgHessian f xStar x).toEuclideanLin (x - xStar)`. -/
theorem gradient_sub_eq_spsaAvgHessian_mulVec {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar r)) (hx : x ∈ Metric.ball xStar r) :
    gradient f x - gradient f xStar =
      (spsaAvgHessian f xStar x).toEuclideanLin (x - xStar) := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, xStar + t • (x - xStar) ∈ Metric.ball xStar r := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hx)
  have hgrad_cd : ContDiffOn ℝ 1 (gradient f) (Metric.ball xStar r) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball xStar r) :=
      (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 1) (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      hfd
  ext i
  rw [PiLp.sub_apply]
  change gradient f x i - gradient f xStar i =
    ∑ j : Fin n, spsaAvgHessian f xStar x i j * (x - xStar).ofLp j
  let g : ℝ → ℝ := fun t ↦ gradient f (xStar + t • (x - xStar)) i
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (∑ j : Fin n,
        Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j * (x - xStar).ofLp j) t := by
    intro t ht
    have hmem := hseg t ht
    have hray : HasDerivAt (fun τ : ℝ ↦ xStar + τ • (x - xStar)) (x - xStar) t := by
      simpa using ((hasDerivAt_id' t).smul_const (x - xStar)).const_add xStar
    have hdiff_grad : DifferentiableAt ℝ (gradient f) (xStar + t • (x - xStar)) :=
      (hgrad_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt one_ne_zero
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t
      (hdiff_grad.hasFDerivAt.comp_hasDerivAt t hray)
    have hval : (EuclideanSpace.proj (𝕜 := ℝ) i)
        (fderiv ℝ (gradient f) (xStar + t • (x - xStar)) (x - xStar)) =
        ∑ j : Fin n,
          Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j * (x - xStar).ofLp j := by
      have hcd2 : ContDiffAt ℝ 2 f (xStar + t • (x - xStar)) :=
        hf.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) (xStar + t • (x - xStar)) :=
        (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hsum_v : x - xStar =
          ∑ j : Fin n, (x - xStar).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext m
        have happ : ∀ S : Finset (Fin n),
            (∑ j ∈ S, (x - xStar).ofLp j • EuclideanSpace.single j (1 : ℝ)) m =
              ∑ j ∈ S, ((x - xStar).ofLp j • EuclideanSpace.single j (1 : ℝ)) m := fun S ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
        rw [happ]; simp [PiLp.single_apply]
      nth_rw 2 [hsum_v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      congr 1
      have hsym := Optimization.hessianMatrix_isSymm hcd2
      have hij : Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j =
          Optimization.hessianMatrix f (xStar + t • (x - xStar)) j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsym j) i
      rw [hij, Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j i]; rfl
    have hd : HasDerivAt (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ gradient f ∘ fun τ ↦
        xStar + τ • (x - xStar))
        ((EuclideanSpace.proj (𝕜 := ℝ) i)
          (fderiv ℝ (gradient f) (xStar + t • (x - xStar)) (x - xStar))) t := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hcomp.hasDerivAt
    exact hd.congr_deriv hval
  have hcont_H : ∀ j : Fin n, ContinuousOn (fun t : ℝ ↦
      Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j) (Set.uIcc 0 1) := fun j ↦ by
    have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.ball xStar r) := by
      have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball xStar r) :=
        (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 1) (by norm_num)).congr
          fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
      exact h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hray : Continuous (fun t : ℝ ↦ xStar + t • (x - xStar)) := by fun_prop
    have hcomp : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (xStar + t • (x - xStar)))
        (Set.uIcc 0 1) :=
      hfd2.comp hray.continuousOn fun t ht ↦ hseg t ht
    have hev1 := (ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn hcomp
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
      |>.comp_continuousOn hev1
  have hint_term : ∀ j : Fin n, IntervalIntegrable (fun t : ℝ ↦
      Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j * (x - xStar).ofLp j)
      volume 0 1 := fun j ↦
    ((hcont_H j).mul continuousOn_const).intervalIntegrable
  have hint_sum : IntervalIntegrable (fun t : ℝ ↦ ∑ j : Fin n,
      Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j * (x - xStar).ofLp j)
      volume 0 1 := by
    rw [show (fun t : ℝ ↦ ∑ j : Fin n, Optimization.hessianMatrix f
        (xStar + t • (x - xStar)) i j * (x - xStar).ofLp j) =
        ∑ j : Fin n, fun t : ℝ ↦ Optimization.hessianMatrix f
          (xStar + t • (x - xStar)) i j * (x - xStar).ofLp j from
      funext fun t ↦ (Finset.sum_apply t Finset.univ
        (fun j u ↦ Optimization.hessianMatrix f (xStar + u • (x - xStar)) i j *
          (x - xStar).ofLp j)).symm]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_term j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sum
  have hg1 : g 1 = gradient f x i := by simp [g]
  have hg0 : g 0 = gradient f xStar i := by simp [g]
  rw [hg1, hg0] at hftc
  rw [← hftc, intervalIntegral.integral_finsetSum fun j _ ↦ hint_term j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spsaAvgHessian_apply, intervalIntegral.integral_mul_const]

/-- Continuity of `spsaAvgHessian f xStar` along sequences `x k → xStar` when `f` is `C²` at
`xStar`: `spsaAvgHessian f xStar (x k) → Optimization.hessianMatrix f xStar`. -/
theorem tendsto_spsaAvgHessian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) (hx : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ spsaAvgHessian f xStar (x k)) atTop
      (𝓝 (Optimization.hessianMatrix f xStar)) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hf_ball : ContDiffOn ℝ 2 f (Metric.ball xStar r) := hU_cd.mono hr_sub
  have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) xStar := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball xStar r) :=
      (hf_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 1) (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact (h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  have hlim_fn : Tendsto (fun k (i j : Fin n) ↦ spsaAvgHessian f xStar (x k) i j) atTop
      (𝓝 fun i j ↦ Optimization.hessianMatrix f xStar i j) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    have hHij_cont : ContinuousAt (fun z ↦ Optimization.hessianMatrix f z i j) xStar := by
      have h1 := (ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt.comp hfd2_cont
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt.comp h1
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hHij_cont (ε / 2) (half_pos hε)
    have hmin_pos : 0 < min r δ := lt_min hr_pos hδ_pos
    filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hx).eventually (gt_mem_nhds hmin_pos)]
      with k hk
    have hk_r : dist (x k) xStar < r := hk.trans_le (min_le_left _ _)
    have hk_δ : dist (x k) xStar < δ := hk.trans_le (min_le_right _ _)
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, xStar + t • (x k - xStar) ∈ Metric.ball xStar r := by
      rw [Set.uIcc_of_le zero_le_one]; intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by rwa [← dist_eq_norm])
    have hint_k : IntervalIntegrable
        (fun t : ℝ ↦ Optimization.hessianMatrix f (xStar + t • (x k - xStar)) i j) volume 0 1 := by
      have hfd2_on : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.ball xStar r) := by
        have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball xStar r) :=
          (hf_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 1) (by norm_num)).congr
            fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
        exact h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
      have hray : Continuous (fun t : ℝ ↦ xStar + t • (x k - xStar)) := by fun_prop
      have h1 := (ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
          (hfd2_on.comp hray.continuousOn fun t ht ↦ hseg t ht)
      exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn h1).intervalIntegrable
    have hconst_eq : Optimization.hessianMatrix f xStar i j =
        ∫ _t in (0 : ℝ)..1, Optimization.hessianMatrix f xStar i j := by simp
    change dist (spsaAvgHessian f xStar (x k) i j) (Optimization.hessianMatrix f xStar i j) < ε
    rw [spsaAvgHessian_apply, dist_eq_norm, hconst_eq,
      ← intervalIntegral.integral_sub hint_k intervalIntegrable_const]
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖Optimization.hessianMatrix f (xStar + t • (x k - xStar)) i j -
            Optimization.hessianMatrix f xStar i j‖ ≤ ε / 2 := fun t ht ↦ by
      have hdist : dist (xStar + t • (x k - xStar)) xStar < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by rwa [← dist_eq_norm])
      simpa [dist_eq_norm] using (hδ hdist).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 2) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact hpt t ht
    simp only [sub_zero, abs_one, mul_one] at hle
    linarith
  exact (Continuous.matrixOf (continuous_id : Continuous (fun A : Fin n → Fin n → ℝ ↦ A)))
    |>.continuousAt.tendsto.comp hlim_fn

/-- Truncated averaged Hessian agreeing with `spsaAvgHessian f xStar` inside `Metric.ball xStar r`
and equal to `Optimization.hessianMatrix f xStar` outside. -/
@[expose] noncomputable def spsaTruncAvgHessian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  if dist x xStar < r then spsaAvgHessian f xStar x else Optimization.hessianMatrix f xStar

/-- `spsaTruncAvgHessian` agrees with `spsaAvgHessian` inside `Metric.ball xStar r`. -/
lemma spsaTruncAvgHessian_of_mem_ball {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hx : x ∈ Metric.ball xStar r) :
    spsaTruncAvgHessian f xStar r x = spsaAvgHessian f xStar x :=
  ite_eq_left (Metric.mem_ball.mp hx)

/-- Continuity of `spsaAvgHessian f xStar` on `Metric.ball xStar r` when `f` is `C²` on that
ball. -/
theorem continuousOn_spsaAvgHessian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hf : ContDiffOn ℝ 2 f (Metric.ball xStar r)) :
    ContinuousOn (spsaAvgHessian f xStar) (Metric.ball xStar r) := by
  have hfd2_on : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.ball xStar r) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball xStar r) :=
      (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 1) (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hcont_fn : ContinuousOn (fun x (i j : Fin n) ↦ spsaAvgHessian f xStar x i j)
      (Metric.ball xStar r) := by
    rw [continuousOn_pi]; intro i
    rw [continuousOn_pi]; intro j
    have hHij_on : ContinuousOn (fun z ↦ Optimization.hessianMatrix f z i j)
        (Metric.ball xStar r) := by
      have h1 := (ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn hfd2_on
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn h1
    intro x hx
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hr_rem : 0 < r - dist x xStar := sub_pos.mpr (Metric.mem_ball.mp hx)
    let K' : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.closedBall xStar (dist x xStar + (r - dist x xStar) / 2)
    have hK'_comp : IsCompact K' := isCompact_closedBall _ _
    have hK'_sub : K' ⊆ Metric.ball xStar r := fun z hz ↦ by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz; linarith
    have huc : UniformContinuousOn (fun z ↦ Optimization.hessianMatrix f z i j) K' :=
      hK'_comp.uniformContinuousOn_of_continuous (hHij_on.mono hK'_sub)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨min δ₀ ((r - dist x xStar) / 2), lt_min hδ₀_pos (half_pos hr_rem), fun y _ hxy ↦ ?_⟩
    have hy_K' : ∀ t ∈ Set.Icc (0 : ℝ) 1, xStar + t • (y - xStar) ∈ K' := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      have hdy : dist y xStar ≤ dist y x + dist x xStar := dist_triangle y x xStar
      have hxy2 : dist y x < (r - dist x xStar) / 2 := lt_of_lt_of_le hxy (min_le_right _ _)
      calc t * ‖y - xStar‖ ≤ 1 * dist y xStar := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ dist x xStar + (r - dist x xStar) / 2 := by linarith
    have hx_K' : ∀ t ∈ Set.Icc (0 : ℝ) 1, xStar + t • (x - xStar) ∈ K' := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      calc t * ‖x - xStar‖ ≤ 1 * dist x xStar := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ dist x xStar + (r - dist x xStar) / 2 := by linarith
    have hint_y : IntervalIntegrable
        (fun t : ℝ ↦ Optimization.hessianMatrix f (xStar + t • (y - xStar)) i j) volume 0 1 := by
      refine (hHij_on.comp
        ((by fun_prop : Continuous fun t : ℝ ↦ xStar + t • (y - xStar)).continuousOn)
        ?_).intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]; intro t ht; exact hK'_sub (hy_K' t ht)
    have hint_x : IntervalIntegrable
        (fun t : ℝ ↦ Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j) volume 0 1 := by
      refine (hHij_on.comp
        ((by fun_prop : Continuous fun t : ℝ ↦ xStar + t • (x - xStar)).continuousOn)
        ?_).intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]; intro t ht; exact hK'_sub (hx_K' t ht)
    change dist (spsaAvgHessian f xStar y i j) (spsaAvgHessian f xStar x i j) < ε
    rw [spsaAvgHessian_apply, spsaAvgHessian_apply, dist_eq_norm,
      ← intervalIntegral.integral_sub hint_y hint_x]
    have hle : ‖∫ t in (0 : ℝ)..1,
        (Optimization.hessianMatrix f (xStar + t • (y - xStar)) i j -
          Optimization.hessianMatrix f (xStar + t • (x - xStar)) i j)‖ ≤ (ε / 2) * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hdist_t : dist (xStar + t • (y - xStar)) (xStar + t • (x - xStar)) < δ₀ := by
          rw [dist_eq_norm, show (xStar + t • (y - xStar)) - (xStar + t • (x - xStar)) =
              t • (y - x) by rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right],
            norm_smul, Real.norm_of_nonneg ht.1.le]
          have hxy1 : ‖y - x‖ < δ₀ := by
            simpa [dist_eq_norm] using lt_of_lt_of_le hxy (min_le_left _ _)
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hxy1
        have hd := (hδ₀ _ (hy_K' t ht_icc) _ (hx_K' t ht_icc) hdist_t).le
        rwa [Real.dist_eq, ← Real.norm_eq_abs] at hd
    simp only [sub_zero, abs_one, mul_one] at hle
    linarith
  exact (Continuous.matrixOf (continuous_id : Continuous (fun A : Fin n → Fin n → ℝ ↦ A)))
    |>.comp_continuousOn hcont_fn

/-- Measurability of `spsaTruncAvgHessian f xStar r` when `f` is `C²` on `Metric.ball xStar r`. -/
theorem measurable_spsaTruncAvgHessian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hf : ContDiffOn ℝ 2 f (Metric.ball xStar r)) :
    Measurable (spsaTruncAvgHessian f xStar r) := by
  classical
  have hpw : spsaTruncAvgHessian f xStar r =
      (Metric.ball xStar r).piecewise (spsaAvgHessian f xStar)
        (fun _ ↦ Optimization.hessianMatrix f xStar) := by
    funext x
    simp [spsaTruncAvgHessian, Set.piecewise]
  rw [hpw]
  exact (continuousOn_spsaAvgHessian hf).measurable_piecewise
    continuous_const.continuousOn Metric.isOpen_ball.measurableSet

/-! ### 3. Unconditional Lindeberg Verification (Appendix D, L710–723) -/

private lemma norm_spsa1ADir_rpow_le {n : ℕ} {fPlus fMinus εPlus εMinus c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) {ξ gHat ξHat : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ.ofLp ∈ signVectors n) (hξHat : ξHat.ofLp ∈ halfSpaceSigns n gHat)
    (hg : gHat = spsaGradEst (fPlus + εPlus) (fMinus + εMinus) c ξ) :
    ‖spsa1ADir gHat ξHat‖ ^ (2 + δ) ≤
      2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
        ((2 * c)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) *
          (|fPlus| ^ (2 + δ) + |fMinus| ^ (2 + δ) +
            |εPlus| ^ (2 + δ) + |εMinus| ^ (2 + δ)) + 1) := by
  have hp : 1 ≤ 2 + δ := by linarith
  have hp_pos : 0 < 2 + δ := by linarith
  have hadd_rpow : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (u + v) ^ (2 + δ) ≤ 2 ^ (1 + δ) * (u ^ (2 + δ) + v ^ (2 + δ)) := fun u v hu hv ↦ by
    have hconv := rpow_add_le_two_rpow hu hv hp
    have h2 : (2 : ℝ) ^ (2 + δ - 1) = 2 ^ (1 + δ) := by congr 1; ring
    rw [h2] at hconv; exact hconv
  have hdir_le : ‖spsa1ADir gHat ξHat‖ ≤ ‖gHat‖ + Real.sqrt n := by
    have h1 : 1 ≤ 1 + spsa1ARhoK gHat := le_add_of_nonneg_right (spsa1ARhoK_nonneg gHat)
    have hnorm_ξ : ‖ξHat‖ = Real.sqrt n :=
      norm_toLp_signVectors (d := ξHat.ofLp) (mem_halfSpaceSigns_iff.mp hξHat).1
    rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
      ((norm_add_le gHat ξHat).trans_eq (by rw [hnorm_ξ]))
  have hg_le : ‖gHat‖ ≤
      ((|fPlus| + |fMinus| + |εPlus| + |εMinus|) / (2 * c)) * Real.sqrt n := by
    rw [hg, spsaGradEst_eq_smul _ _ c (mem_signVectors_iff.mp hξ), norm_smul, Real.norm_eq_abs,
      norm_toLp_signVectors (d := ξ.ofLp) hξ, abs_div, abs_of_pos (by positivity : 0 < 2 * c)]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (Real.sqrt_nonneg _)
    have h1 : |(fPlus + εPlus) - (fMinus + εMinus)| ≤
        |fPlus - fMinus| + |εPlus - εMinus| := by
      rw [show (fPlus + εPlus) - (fMinus + εMinus) = (fPlus - fMinus) + (εPlus - εMinus) by ring]
      exact abs_add_le _ _
    linarith [abs_sub fPlus fMinus, abs_sub εPlus εMinus]
  set S := |fPlus| + |fMinus| + |εPlus| + |εMinus|
  have hS_nn : 0 ≤ S := by positivity
  have hS_rpow : S ^ (2 + δ) ≤
      4 ^ (1 + δ) * (|fPlus| ^ (2 + δ) + |fMinus| ^ (2 + δ) +
        |εPlus| ^ (2 + δ) + |εMinus| ^ (2 + δ)) := by
    have h1 := hadd_rpow (|fPlus| + |fMinus|) (|εPlus| + |εMinus|) (by positivity) (by positivity)
    have h2 := hadd_rpow |fPlus| |fMinus| (abs_nonneg _) (abs_nonneg _)
    have h3 := hadd_rpow |εPlus| |εMinus| (abs_nonneg _) (abs_nonneg _)
    have h4 : (2 : ℝ) ^ (1 + δ) * 2 ^ (1 + δ) = 4 ^ (1 + δ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hSeq : S = (|fPlus| + |fMinus|) + (|εPlus| + |εMinus|) := by dsimp [S]; ring
    rw [hSeq]
    calc ((|fPlus| + |fMinus|) + (|εPlus| + |εMinus|)) ^ (2 + δ)
        ≤ 2 ^ (1 + δ) * ((|fPlus| + |fMinus|) ^ (2 + δ) + (|εPlus| + |εMinus|) ^ (2 + δ)) := h1
      _ ≤ 2 ^ (1 + δ) * (2 ^ (1 + δ) * (|fPlus| ^ (2 + δ) + |fMinus| ^ (2 + δ)) +
            2 ^ (1 + δ) * (|εPlus| ^ (2 + δ) + |εMinus| ^ (2 + δ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)
      _ = 4 ^ (1 + δ) * (|fPlus| ^ (2 + δ) + |fMinus| ^ (2 + δ) +
            |εPlus| ^ (2 + δ) + |εMinus| ^ (2 + δ)) := by
          rw [← mul_add, ← mul_assoc, h4]; ring
  have hdir_le' : ‖spsa1ADir gHat ξHat‖ ≤ (Real.sqrt n) * ((2 * c)⁻¹ * S + 1) := by
    have := hdir_le.trans (add_le_add hg_le le_rfl)
    rw [div_eq_inv_mul] at this
    linarith
  calc ‖spsa1ADir gHat ξHat‖ ^ (2 + δ)
      ≤ ((Real.sqrt n) * ((2 * c)⁻¹ * S + 1)) ^ (2 + δ) :=
        Real.rpow_le_rpow (norm_nonneg _) hdir_le' hp_pos.le
    _ = (Real.sqrt n) ^ (2 + δ) * ((2 * c)⁻¹ * S + 1) ^ (2 + δ) :=
        Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (Real.sqrt n) ^ (2 + δ) *
          (2 ^ (1 + δ) * (((2 * c)⁻¹ * S) ^ (2 + δ) + (1 : ℝ) ^ (2 + δ))) :=
        mul_le_mul_of_nonneg_left (hadd_rpow _ _ (by positivity) zero_le_one) (by positivity)
    _ = 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
          ((2 * c)⁻¹ ^ (2 + δ) * S ^ (2 + δ) + 1) := by
        rw [Real.mul_rpow (by positivity) hS_nn, Real.one_rpow]; ring
    _ ≤ 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
          ((2 * c)⁻¹ ^ (2 + δ) * (4 ^ (1 + δ) *
            (|fPlus| ^ (2 + δ) + |fMinus| ^ (2 + δ) + |εPlus| ^ (2 + δ) + |εMinus| ^ (2 + δ))) +
            1) := by
        gcongr
    _ = 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
          ((2 * c)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) *
            (|fPlus| ^ (2 + δ) + |fMinus| ^ (2 + δ) + |εPlus| ^ (2 + δ) + |εMinus| ^ (2 + δ)) +
            1) := by ring

private lemma integral_norm_condExp_rpow_le {Ω E : Type*} {m₀ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : Ω → E} {p : ℝ} (hp : 1 ≤ p)
    (hg_sm : StronglyMeasurable g) (hg_int : Integrable (fun ω ↦ ‖g ω‖ ^ p) P) :
    Integrable (fun ω ↦ ‖P[g | m₀] ω‖ ^ p) P ∧
      ∫ ω, ‖P[g | m₀] ω‖ ^ p ∂P ≤ ∫ ω, ‖g ω‖ ^ p ∂P := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hqT : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hg_int_q : Integrable (fun ω ↦ ‖g ω‖ ^ q.toReal) P := by
    simpa only [hq_toReal] using hg_int
  have hg_Lp : MemLp g q P :=
    (integrable_norm_rpow_iff hg_sm.aestronglyMeasurable hq0 hqT).mp hg_int_q
  have hce_Lp : MemLp (P[g | m₀]) q P := hg_Lp.condExp hq1
  have hce_int : Integrable (fun ω ↦ ‖P[g | m₀] ω‖ ^ p) P := by
    have h := (integrable_norm_rpow_iff hce_Lp.aestronglyMeasurable hq0 hqT).mpr hce_Lp
    rwa [hq_toReal] at h
  have hsn : eLpNorm (P[g | m₀]) q P ≤ eLpNorm g q P :=
    MeasureTheory.eLpNorm_condExp_le_eLpNorm g hq1
  have h_eLp_eq : ∀ {h : Ω → E}, MemLp h q P → Integrable (fun ω ↦ ‖h ω‖ ^ p) P →
      (eLpNorm h q P).toReal ^ p = ∫ ω, ‖h ω‖ ^ p ∂P := fun {h} hhm hhi ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqT hhm.aestronglyMeasurable, hq_toReal,
      ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hlin := ofReal_integral_eq_lintegral_ofReal hhi
      (ae_of_all P fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hcongr : (∫⁻ ω, ‖h ω‖ₑ ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (‖h ω‖ ^ p) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hcongr, ← hlin, ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨hce_int, ?_⟩
  rw [← h_eLp_eq hce_Lp hce_int, ← h_eLp_eq hg_Lp hg_int]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hg_Lp.eLpNorm_lt_top.ne hsn) hp_pos.le

/-- **Uniform `(2 + δ)`-moment bound on `spsaScaledNoise`** (`E[‖V_k‖^{2 + δ}] ≤ C_δ`) for
polynomial perturbation schedule `c_k = c / k^γ` (`k ≥ 1`) under Assumption 2'. -/
theorem integral_norm_spsaScaledNoise_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (h_mom : HasBoundedSpsaNoiseMoment P f c xHat ξ εPlus εMinus) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ k ≥ 1,
      Integrable (fun ω ↦ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ)) P ∧
      ∫ ω, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) ∂P ≤ C_M := by
  obtain ⟨δ, hδ, α₀, hα₀, α₁, hα₁, hbdd⟩ := h_mom
  have hp_ge1 : (1 : ℝ) ≤ 2 + δ := by linarith
  have hp_pos : (0 : ℝ) < 2 + δ := by linarith
  let A_const : ℝ := 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
    ((2 * c₀)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) * (2 * (α₀ + α₁)) + 1)
  let C_M : ℝ := 2 ^ (2 + δ) * A_const
  refine ⟨δ, hδ, C_M, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hck_eq : c k = c₀ / (k : ℝ) ^ γ := hc_eq k hk
  obtain ⟨hεp_i, hεm_i, hfp_i, hfm_i, hεp_b, hεm_b, hfp_b, hfm_b⟩ := hbdd k
  let D : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)
  have hD_sm : StronglyMeasurable D := by
    have hg_m : Measurable (gHat k) := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    have hw : Measurable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) :=
      ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_m
    exact hw.stronglyMeasurable.smul
      (((hg_meas k).mono (ℱ.le (k + 1))).add ((hξHat_meas k).mono (ℱ.le (k + 1))))
  let S_dom : Ω → ℝ := fun ω ↦
    |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ) + |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ) +
      |εPlus k ω| ^ (2 + δ) + |εMinus k ω| ^ (2 + δ)
  have hS_dom_int : Integrable S_dom P := ((hfp_i.add hfm_i).add hεp_i).add hεm_i
  have hS_dom_le : ∫ ω, S_dom ω ∂P ≤ 2 * (α₀ + α₁) := by
    have h12 : Integrable (fun ω ↦
        |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ) + |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ)) P :=
      hfp_i.add hfm_i
    have h123 : Integrable (fun ω ↦
        |f (xHat k ω + c k • ξ k ω)| ^ (2 + δ) + |f (xHat k ω - c k • ξ k ω)| ^ (2 + δ) +
          |εPlus k ω| ^ (2 + δ)) P := h12.add hεp_i
    dsimp only [S_dom]
    rw [integral_add h123 hεm_i, integral_add h12 hεp_i, integral_add hfp_i hfm_i]
    linarith
  have hk_neg_rpow :
      ((k : ℝ) ^ (-γ)) ^ (2 + δ) * (2 * c k)⁻¹ ^ (2 + δ) = (2 * c₀)⁻¹ ^ (2 + δ) := by
    have hck_pos : 0 < c k := hc_pos k
    rw [← Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (by positivity), hck_eq]
    congr 1
    have hkg : (k : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hk_pos γ).ne'
    rw [Real.rpow_neg hk_pos.le]; field_simp [hc₀.ne', hkg]
  have hk_neg_le1 : ((k : ℝ) ^ (-γ)) ^ (2 + δ) ≤ 1 := by
    have h1 : (k : ℝ) ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by linarith)
    exact Real.rpow_le_one (Real.rpow_nonneg hk_pos.le _) h1 hp_pos.le
  let domD : Ω → ℝ := fun ω ↦
    2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
      ((2 * c₀)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) * S_dom ω + 1)
  have hdomD_int : Integrable domD P :=
    ((hS_dom_int.const_mul _).add (integrable_const (1 : ℝ))).const_mul _
  have hdomD_le : ∫ ω, domD ω ∂P ≤ A_const := by
    dsimp only [domD, A_const]
    have hmul_int : Integrable (fun ω ↦ (2 * c₀)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) * S_dom ω) P :=
      hS_dom_int.const_mul _
    rw [integral_const_mul, integral_add hmul_int (integrable_const (1 : ℝ)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    gcongr
  have hscaledD_ae : ∀ᵐ ω ∂P, ‖((k : ℝ) ^ (-γ)) • D ω‖ ^ (2 + δ) ≤ domD ω := by
    filter_upwards [ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k), hξHat_supp k]
      with ω hξ_m hξHat_m
    have hD_le := norm_spsa1ADir_rpow_le (hc_pos k) hδ hξ_m hξHat_m (hg_eq k ω)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (norm_nonneg _)]
    calc ((k : ℝ) ^ (-γ)) ^ (2 + δ) * ‖D ω‖ ^ (2 + δ)
        ≤ ((k : ℝ) ^ (-γ)) ^ (2 + δ) * (2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
            ((2 * c k)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) * S_dom ω + 1)) :=
          mul_le_mul_of_nonneg_left hD_le (by positivity)
      _ = 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
            ((((k : ℝ) ^ (-γ)) ^ (2 + δ) * (2 * c k)⁻¹ ^ (2 + δ)) * 4 ^ (1 + δ) * S_dom ω +
              ((k : ℝ) ^ (-γ)) ^ (2 + δ)) := by ring
      _ ≤ 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) *
            ((2 * c₀)⁻¹ ^ (2 + δ) * 4 ^ (1 + δ) * S_dom ω + 1) := by
          rw [hk_neg_rpow]
          have hnn : 0 ≤ 2 ^ (1 + δ) * (Real.sqrt n) ^ (2 + δ) := by positivity
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hk_neg_le1) hnn
  have hscaledD_int : Integrable (fun ω ↦ ‖((k : ℝ) ^ (-γ)) • D ω‖ ^ (2 + δ)) P :=
    hdomD_int.mono
      (((hD_sm.const_smul ((k : ℝ) ^ (-γ))).measurable.norm.pow_const
        (2 + δ)).aestronglyMeasurable)
      (hscaledD_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg (le_trans (Real.rpow_nonneg (norm_nonneg _) _) hω)]
        exact hω)
  obtain ⟨hce_int, hce_int_le⟩ := integral_norm_condExp_rpow_le (mΩ := mΩ)
    (m₀ := MeasurableSpace.comap (xHat k) inferInstance) hp_ge1
    (hD_sm.const_smul ((k : ℝ) ^ (-γ))) hscaledD_int
  have hV_ae_eq : spsaScaledNoise P γ xHat gHat ξHat k =ᵐ[P]
      fun ω ↦ ((k : ℝ) ^ (-γ)) • D ω -
        P[((k : ℝ) ^ (-γ)) • D | MeasurableSpace.comap (xHat k) inferInstance] ω := by
    have hpull := condExp_smul ((k : ℝ) ^ (-γ)) D
      (MeasurableSpace.comap (xHat k) inferInstance) (μ := P)
    filter_upwards [hpull] with ω hω
    change ((k : ℝ) ^ (-γ)) • (D ω - P[D | MeasurableSpace.comap (xHat k) inferInstance] ω) =
      ((k : ℝ) ^ (-γ)) • D ω -
        P[((k : ℝ) ^ (-γ)) • D | MeasurableSpace.comap (xHat k) inferInstance] ω
    dsimp only [Pi.smul_apply] at hω
    rw [smul_sub, ← hω]
  have hpt_sub : ∀ᵐ ω ∂P, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) ≤
      2 ^ (1 + δ) * (‖((k : ℝ) ^ (-γ)) • D ω‖ ^ (2 + δ) +
        ‖P[((k : ℝ) ^ (-γ)) • D |
          MeasurableSpace.comap (xHat k) inferInstance] ω‖ ^ (2 + δ)) := by
    filter_upwards [hV_ae_eq] with ω hω
    rw [hω]
    have htri : ‖((k : ℝ) ^ (-γ)) • D ω - P[((k : ℝ) ^ (-γ)) • D |
        MeasurableSpace.comap (xHat k) inferInstance] ω‖ ≤
        ‖((k : ℝ) ^ (-γ)) • D ω‖ + ‖P[((k : ℝ) ^ (-γ)) • D |
          MeasurableSpace.comap (xHat k) inferInstance] ω‖ :=
      norm_sub_le _ _
    have hpow := Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
    have hconv := rpow_add_le_two_rpow (norm_nonneg (((k : ℝ) ^ (-γ)) • D ω))
      (norm_nonneg (P[((k : ℝ) ^ (-γ)) • D |
        MeasurableSpace.comap (xHat k) inferInstance] ω)) hp_ge1
    rw [show (2 : ℝ) + δ - 1 = 1 + δ by ring] at hconv
    exact hpow.trans hconv
  have hV_sm : StronglyMeasurable (spsaScaledNoise P γ xHat gHat ξHat k) := by
    have hmx_le : MeasurableSpace.comap (xHat k) inferInstance ≤ mΩ :=
      (((hx_meas k).mono (ℱ.le k)).measurable).comap_le
    exact (hD_sm.sub (stronglyMeasurable_condExp.mono hmx_le)).const_smul ((k : ℝ) ^ (-γ))
  have hsum_int : Integrable (fun ω ↦
      ‖((k : ℝ) ^ (-γ)) • D ω‖ ^ (2 + δ) +
        ‖P[((k : ℝ) ^ (-γ)) • D |
          MeasurableSpace.comap (xHat k) inferInstance] ω‖ ^ (2 + δ)) P :=
    hscaledD_int.add hce_int
  have hV_int : Integrable (fun ω ↦ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ)) P :=
    (hsum_int.const_mul (2 ^ (1 + δ))).mono
      ((hV_sm.measurable.norm.pow_const (2 + δ)).aestronglyMeasurable)
      (hpt_sub.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg (le_trans (Real.rpow_nonneg (norm_nonneg _) _) hω)]
        exact hω)
  refine ⟨hV_int, ?_⟩
  have hle_sum := integral_mono_ae hV_int (hsum_int.const_mul _) hpt_sub
  rw [integral_const_mul, integral_add hscaledD_int hce_int] at hle_sum
  have hD_int_le : ∫ ω, ‖((k : ℝ) ^ (-γ)) • D ω‖ ^ (2 + δ) ∂P ≤ A_const :=
    (integral_mono_ae hscaledD_int hdomD_int hscaledD_ae).trans hdomD_le
  have h2pow : (2 : ℝ) ^ (1 + δ) * 2 = 2 ^ (2 + δ) := by
    conv_rhs => rw [show (2 : ℝ) + δ = (1 + δ) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
  calc ∫ ω, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) ∂P
      ≤ 2 ^ (1 + δ) * ((∫ ω, ‖((k : ℝ) ^ (-γ)) • D ω‖ ^ (2 + δ) ∂P) +
          ∫ ω, ‖P[((k : ℝ) ^ (-γ)) • D |
            MeasurableSpace.comap (xHat k) inferInstance] ω‖ ^ (2 + δ) ∂P) := hle_sum
    _ ≤ 2 ^ (1 + δ) * (A_const + A_const) :=
        mul_le_mul_of_nonneg_left (add_le_add hD_int_le (hce_int_le.trans hD_int_le))
          (by positivity)
    _ = C_M := by dsimp [C_M]; rw [← h2pow]; ring

/-- **Unconditional Lindeberg condition (Fabian's condition `(2.2.3)`, Appendix D L710–723)**:
under Assumption 2' (`HasBoundedSpsaNoiseMoment`) and `c_k = c₀ / k^γ`, for every `r > 0`,
`∫ ω, (if r * k^α ≤ ‖V_k ω‖² then ‖V_k ω‖² else 0) ∂P → 0` as `k → ∞`. -/
theorem spsaScaledNoise_lindeberg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ α γ : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α) (hγ : 0 < γ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (h_mom : HasBoundedSpsaNoiseMoment P f c xHat ξ εPlus εMinus) :
    ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ α ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 then
        ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2
      else 0 ∂P) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, C_M, hC_M_nn, hM_bdd⟩ := integral_norm_spsaScaledNoise_rpow_le hc₀ hγ
    hc_pos hc_eq hx_meas hg_meas hξ_meas hξ_law hg_eq hξHat_meas hξHat_supp h_mom
  intro r hr
  have hmaj : Tendsto (fun k : ℕ ↦ C_M / (r * (k : ℝ) ^ α) ^ (δ / 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (r * (k : ℝ) ^ α) ^ (δ / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hδ)).comp
        (Tendsto.const_mul_atTop hr ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop))
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul C_M
  refine squeeze_zero' (Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦ by
    split_ifs <;> positivity) ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hthr_pos : 0 < r * (k : ℝ) ^ α := mul_pos hr (Real.rpow_pos_of_pos hk_pos α)
  obtain ⟨hint_rpow, hle_rpow⟩ := hM_bdd k hk
  have hV_sm : StronglyMeasurable (spsaScaledNoise P γ xHat gHat ξHat k) := by
    have hg_m : Measurable (gHat k) := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    have hw : Measurable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) :=
      ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_m
    have hD_sm : StronglyMeasurable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) :=
      hw.stronglyMeasurable.smul
        (((hg_meas k).mono (ℱ.le (k + 1))).add ((hξHat_meas k).mono (ℱ.le (k + 1))))
    have hmx_le : MeasurableSpace.comap (xHat k) inferInstance ≤ mΩ :=
      (((hx_meas k).mono (ℱ.le k)).measurable).comap_le
    have hce_sm : StronglyMeasurable
        (P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
          MeasurableSpace.comap (xHat k) inferInstance]) :=
      stronglyMeasurable_condExp.mono hmx_le
    exact (hD_sm.sub hce_sm).const_smul ((k : ℝ) ^ (-γ))
  have hpt : ∀ ω, (if r * (k : ℝ) ^ α ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 then
      ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 else 0) ≤
      ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) / (r * (k : ℝ) ^ α) ^ (δ / 2) := fun ω ↦ by
    split_ifs with hge
    · have hv_nn : 0 ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ := norm_nonneg _
      have hrp : (r * (k : ℝ) ^ α) ^ (δ / 2) ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ δ := by
        calc (r * (k : ℝ) ^ α) ^ (δ / 2)
            ≤ (‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2) ^ (δ / 2) :=
              Real.rpow_le_rpow hthr_pos.le hge (half_pos hδ).le
          _ = ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ δ := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv_nn]; congr 1; norm_num; ring
      have hmul : ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 * (r * (k : ℝ) ^ α) ^ (δ / 2) ≤
          ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) := by
        have hv_pos : 0 < ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ := by
          by_contra h0; push Not at h0
          have hv0 : ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ = 0 := le_antisymm h0 hv_nn
          rw [hv0, zero_pow two_ne_zero] at hge; linarith
        calc ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 * (r * (k : ℝ) ^ α) ^ (δ / 2)
            ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 *
                ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ δ :=
              mul_le_mul_of_nonneg_left hrp (sq_nonneg _)
          _ = ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) := by
              rw [Real.rpow_add hv_pos, Real.rpow_two]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hthr_pos (δ / 2))).mpr hmul
    · positivity
  have hint_lhs : Integrable (fun ω ↦
      if r * (k : ℝ) ^ α ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 then
        ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 else 0) P := by
    refine (hint_rpow.div_const ((r * (k : ℝ) ^ α) ^ (δ / 2))).mono ?_ (ae_of_all P fun ω ↦ ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const (hV_sm.measurable.norm.pow_const 2))
        (hV_sm.measurable.norm.pow_const 2) measurable_const).aestronglyMeasurable
    · have hnn : 0 ≤ (if r * (k : ℝ) ^ α ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 then
          ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 else 0) := by split_ifs <;> positivity
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (le_trans hnn (hpt ω))]
      exact hpt ω
  calc ∫ ω, (if r * (k : ℝ) ^ α ≤ ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 then
          ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 else 0) ∂P
      ≤ ∫ ω, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) /
          (r * (k : ℝ) ^ α) ^ (δ / 2) ∂P :=
        integral_mono hint_lhs (hint_rpow.div_const _) hpt
    _ = (∫ ω, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ (2 + δ) ∂P) /
          (r * (k : ℝ) ^ α) ^ (δ / 2) := integral_div _ _
    _ ≤ C_M / (r * (k : ℝ) ^ α) ^ (δ / 2) :=
        div_le_div_of_nonneg_right hle_rpow (Real.rpow_pos_of_pos hthr_pos (δ / 2)).le

end Papers.arxiv_2203_03075
