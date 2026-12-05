module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12158.DoubleIntegrator
public import Papers.arxiv_2202_12158.TubeTranscription

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tube Stochastic Optimal Control: Deterministic Dynamics and Resampling

This module formalizes the unscented-transform deterministic transcription of the nonlinear
stochastic dynamical system with sigma-point resampling from Section 3.4 of Ozaki, Campagnola, and
Funase (`arXiv:2202.12158v1`):

* `Papers.arxiv_2202_12158.tsocPropagateCloud`, `Papers.arxiv_2202_12158.tsocNextMean`,
  `Papers.arxiv_2202_12158.tsocNextCov`, `Papers.arxiv_2202_12158.tsocNextCov_posSemidef`:
  propagated product sigma-point cloud and unscented mean and covariance estimators.
* `Papers.arxiv_2202_12158.tsocDynamicsStep`, `Papers.arxiv_2202_12158.tsocRollout`,
  `Papers.arxiv_2202_12158.tsocDynamicsStep_affine`,
  `Papers.arxiv_2202_12158.tsocRollout_affine_eq_utSigmaEnsemble`: one-step Gaussian resampling
  map `F_k(X_k, U_k, W_k)`, finite-horizon sigma-point rollout, and exact closed-loop affine tube
  propagation.
* `Papers.arxiv_2202_12158.tsocNextCovCenteredAt`,
  `Papers.arxiv_2202_12158.tsocNextCovCenteredAt_eq_add_vecMulVec`,
  `Papers.arxiv_2202_12158.doubleInteg_cov_center_mismatch_counterexample`,
  `Papers.arxiv_2202_12158.doubleInteg_gaussian_cov_center_mismatch`: parallel-axis identity and
  benchmark counterexamples for the Section 3.4 Eq. (24) LHS covariance-center discrepancy.

## Source correspondence

Anchored to `arXiv:2202.12158v1`, `contents/3_tsoc_by_ut.tex`
(–
).

## Formalization Notes

In `contents/3_tsoc_by_ut.tex` Section 3.4, Eq. (24) LHS subtracts the stage-`k` mean `\bar{x}_k`
instead of the stage-`k+1` mean `\bar{x}_{k+1}` inside the covariance expectation (whereas the UT
formula on the second line correctly subtracts `\bar{x}_{k+1}`). By the parallel-axis identity
(`tsocNextCovCenteredAt_eq_add_vecMulVec`), these differ by
`(\bar{x}_{k+1} - \bar{x}_k)(\bar{x}_{k+1} - \bar{x}_k)^T`, which is nonzero whenever the mean
advances (`doubleInteg_cov_center_mismatch_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open MeasureTheory PaperLib ProbabilityTheory
open scoped NNReal Matrix MatrixOrder

/-! ### Deterministic dynamics, UT moments, resampling, and Section 3.4 erratum -/

section DeterministicDynamics

/-- Propagated product cloud `X_{k+1}^{(i,j)} = f(X_k^{(i)}, U_k^{(i)}, W_k^{(j)})` over all
`(2 n_x + 1)(2 n_w + 1)` state-noise sigma-point pairs. -/
def tsocPropagateCloud {nx nu nw : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) :
    Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ :=
  fun i j ↦ f (X i) (U i) (W j)

/-- Definitional unfolding of `tsocPropagateCloud`. -/
theorem tsocPropagateCloud_def {nx nu nw : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) :
    tsocPropagateCloud f X U W = fun i j ↦ f (X i) (U i) (W j) :=
  rfl

@[simp, grind =]
lemma tsocPropagateCloud_apply {nx nu nw : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw)
    (i : Fin (2 * nx + 1)) (j : Fin (2 * nw + 1)) :
    tsocPropagateCloud f X U W i j = f (X i) (U i) (W j) :=
  rfl

/-- Unscented transform estimate `\bar{x}_{k+1}` of the propagated next-step state mean from the
product sigma-point cloud. -/
noncomputable def tsocNextMean {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) : Fin nx → ℝ :=
  ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
    (utWeight nx κx i * utWeight nw κw j) • cloud i j

/-- Definitional unfolding of `tsocNextMean`. -/
theorem tsocNextMean_def {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) :
    tsocNextMean κx κw cloud =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        (utWeight nx κx i * utWeight nw κw j) • cloud i j :=
  rfl

@[simp, grind =]
lemma tsocNextMean_apply {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) (r : Fin nx) :
    tsocNextMean κx κw cloud r =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j * cloud i j r := by
  simp [tsocNextMean_def, Finset.sum_apply]

/-- Bridge between `tsocNextMean` on a closed-loop propagated cloud and `utProdMean`. -/
theorem tsocNextMean_propagateCloud_eq_utProdMean {nx nu nw : ℕ} (κx κw : ℝ)
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (μ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nw) (Fin nw) ℝ) :
    tsocNextMean κx κw
        (tsocPropagateCloud f (utSigmaEnsemble κx xbar P)
          (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar P)) (utNoiseEnsemble κw R)) =
      utProdMean (fun x w ↦ f x (μ x) w) κx xbar P κw 0 R :=
  rfl

/-- Unscented transform estimate `P_{k+1}` of the propagated next-step state covariance centered at
`m = tsocNextMean κx κw cloud`. -/
noncomputable def tsocNextCov {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  let m := tsocNextMean κx κw cloud
  ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
    (utWeight nx κx i * utWeight nw κw j) • Matrix.vecMulVec (cloud i j - m) (cloud i j - m)

/-- Definitional unfolding of `tsocNextCov`. -/
theorem tsocNextCov_def {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) :
    tsocNextCov κx κw cloud =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        (utWeight nx κx i * utWeight nw κw j) •
          Matrix.vecMulVec (cloud i j - tsocNextMean κx κw cloud)
            (cloud i j - tsocNextMean κx κw cloud) :=
  rfl

@[simp, grind =]
lemma tsocNextCov_apply {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) (r s : Fin nx) :
    tsocNextCov κx κw cloud r s =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j *
          ((cloud i j r - tsocNextMean κx κw cloud r) *
            (cloud i j s - tsocNextMean κx κw cloud s)) := by
  simp [tsocNextCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Bridge between `tsocNextCov` on a closed-loop propagated cloud and `utProdCov`. -/
theorem tsocNextCov_propagateCloud_eq_utProdCov {nx nu nw : ℕ} (κx κw : ℝ)
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (μ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nw) (Fin nw) ℝ) :
    tsocNextCov κx κw
        (tsocPropagateCloud f (utSigmaEnsemble κx xbar P)
          (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar P)) (utNoiseEnsemble κw R)) =
      utProdCov (fun x w ↦ f x (μ x) w) κx xbar P κw 0 R :=
  rfl

/-- Symmetry of the propagated UT covariance matrix `tsocNextCov`. -/
theorem tsocNextCov_isSymm {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) :
    (tsocNextCov κx κw cloud).IsSymm := by
  ext r s
  simp [tsocNextCov_apply, mul_comm]

/-- Positive semidefiniteness of `tsocNextCov` for arbitrary nonlinear dynamics whenever both sets
of UT weights are nonnegative (`nx + κx > 0`, `κx ≥ 0`, `nw + κw > 0`, `κw ≥ 0`). -/
theorem tsocNextCov_posSemidef {nx nw : ℕ} {κx κw : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (hw : 0 < (nw : ℝ) + κw) (hκw : 0 ≤ κw)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) :
    (tsocNextCov κx κw cloud).PosSemidef := by
  rw [tsocNextCov_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  have hw_nonneg : 0 ≤ utWeight nx κx i * utWeight nw κw j :=
    mul_nonneg (utWeight_nonneg_of_nonneg hx hκx i) (utWeight_nonneg_of_nonneg hw hκw j)
  have hv :
      (Matrix.vecMulVec (cloud i j - tsocNextMean κx κw cloud)
        (cloud i j - tsocNextMean κx κw cloud)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (cloud i j - tsocNextMean κx κw cloud)
  exact hv.smul hw_nonneg

/-- Second moment matrix of `cloud` centered at an arbitrary reference vector `xold` (matching the
printed stage-`k` mean subtraction in Section 3.4 Eq. (24) LHS of `arXiv:2202.12158v1`). -/
noncomputable def tsocNextCovCenteredAt {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ)
    (xold : Fin nx → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
    (utWeight nx κx i * utWeight nw κw j) • Matrix.vecMulVec (cloud i j - xold) (cloud i j - xold)

/-- Definitional unfolding of `tsocNextCovCenteredAt`. -/
theorem tsocNextCovCenteredAt_def {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ)
    (xold : Fin nx → ℝ) :
    tsocNextCovCenteredAt κx κw cloud xold =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        (utWeight nx κx i * utWeight nw κw j) •
          Matrix.vecMulVec (cloud i j - xold) (cloud i j - xold) :=
  rfl

@[simp, grind =]
lemma tsocNextCovCenteredAt_apply {nx nw : ℕ} (κx κw : ℝ)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ)
    (xold : Fin nx → ℝ) (r s : Fin nx) :
    tsocNextCovCenteredAt κx κw cloud xold r s =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j *
          ((cloud i j r - xold r) * (cloud i j s - xold s)) := by
  simp [tsocNextCovCenteredAt_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Parallel-axis identity for `tsocNextCovCenteredAt`: whenever the product weights sum to `1`,
centering at `xold` adds the rank-one outer product `(m - xold)(m - xold)ᵀ` to the covariance
`tsocNextCov`. -/
theorem tsocNextCovCenteredAt_eq_add_vecMulVec {nx nw : ℕ} {κx κw : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0)
    (cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ) (xold : Fin nx → ℝ) :
    tsocNextCovCenteredAt κx κw cloud xold =
      tsocNextCov κx κw cloud +
        Matrix.vecMulVec (tsocNextMean κx κw cloud - xold)
          (tsocNextMean κx κw cloud - xold) := by
  set m := tsocNextMean κx κw cloud
  have hsum1 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j = 1 := sum_utWeight_prod nx nw hx hw
  have hzero : ∀ t : Fin nx,
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j * (cloud i j t - m t) = 0 := by
    intro t
    have hsplit : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j * (cloud i j t - m t) =
        (∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
          utWeight nx κx i * utWeight nw κw j * cloud i j t) -
          (∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
            utWeight nx κx i * utWeight nw κw j) * m t := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsplit, hsum1, one_mul, ← tsocNextMean_apply κx κw cloud t, sub_self]
  ext r s
  rw [tsocNextCovCenteredAt_apply, Matrix.add_apply, tsocNextCov_apply, Matrix.vecMulVec_apply]
  have hexp : ∀ i j,
      utWeight nx κx i * utWeight nw κw j * ((cloud i j r - xold r) * (cloud i j s - xold s)) =
        utWeight nx κx i * utWeight nw κw j * ((cloud i j r - m r) * (cloud i j s - m s)) +
        (m s - xold s) * (utWeight nx κx i * utWeight nw κw j * (cloud i j r - m r)) +
        (m r - xold r) * (utWeight nx κx i * utWeight nw κw j * (cloud i j s - m s)) +
        (utWeight nx κx i * utWeight nw κw j) * ((m r - xold r) * (m s - xold s)) := by
    intro i j
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hc1 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      (m s - xold s) * (utWeight nx κx i * utWeight nw κw j * (cloud i j r - m r)) = 0 := by
    simp_rw [← Finset.mul_sum, hzero r, mul_zero]
  have hc2 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      (m r - xold r) * (utWeight nx κx i * utWeight nw κw j * (cloud i j s - m s)) = 0 := by
    simp_rw [← Finset.mul_sum, hzero s, mul_zero]
  have hc3 : ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
      (utWeight nx κx i * utWeight nw κw j) * ((m r - xold r) * (m s - xold s)) =
      (m r - xold r) * (m s - xold s) := by
    simp_rw [← Finset.sum_mul]
    rw [hsum1, one_mul]
  rw [hc1, hc2, hc3]
  simp only [Pi.sub_apply]
  ring

/-- Whenever `tsocNextMean κx κw cloud ≠ xold`, centering at `xold` does not equal `tsocNextCov`. -/
theorem tsocNextCovCenteredAt_ne_tsocNextCov_of_mean_ne {nx nw : ℕ} {κx κw : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0)
    {cloud : Fin (2 * nx + 1) → Fin (2 * nw + 1) → Fin nx → ℝ} {xold : Fin nx → ℝ}
    (hne : tsocNextMean κx κw cloud ≠ xold) :
    tsocNextCovCenteredAt κx κw cloud xold ≠ tsocNextCov κx κw cloud := by
  have hsub_ne : tsocNextMean κx κw cloud - xold ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hsub_ne
  intro heq
  have hdiag := congr_fun (congr_fun (heq.symm.trans
    (tsocNextCovCenteredAt_eq_add_vecMulVec hx hw cloud xold)) r) r
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply] at hdiag
  have hsq : (tsocNextMean κx κw cloud r - xold r) * (tsocNextMean κx κw cloud r - xold r) = 0 :=
    by linarith
  exact hr (mul_self_eq_zero.mp hsq)

private lemma integral_sq_sub_eq_variance_add_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (a : ℝ) :
    ∫ ω, (Y ω - a) ^ 2 ∂P = variance Y P + (∫ ω, Y ω ∂P - a) ^ 2 := by
  have hZ : MemLp (fun ω ↦ Y ω - a) 2 P := hY.sub (memLp_const a)
  have hsub := variance_eq_sub (μ := P) hZ
  simp only [Pi.pow_apply] at hsub
  have hvar : variance (fun ω ↦ Y ω - a) P = variance Y P :=
    variance_sub_const hY.aestronglyMeasurable a
  have hint : ∫ ω, (Y ω - a) ∂P = (∫ ω, Y ω ∂P) - a := by
    rw [integral_sub (hY.integrable one_le_two) (integrable_const a), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  rw [hvar, hint] at hsub
  linarith

/-- One-step deterministic TSOC transition `F_k(X_k, U_k, W_k)`: propagates `(X, U, W)` through
`f`, computes the UT mean and covariance, and resamples `2 n_x + 1` state sigma points with
scaling parameter `κres`. -/
noncomputable def tsocDynamicsStep {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) : SigmaState nx :=
  let cloud := tsocPropagateCloud f X U W
  utSigmaEnsemble κres (tsocNextMean κx κw cloud) (tsocNextCov κx κw cloud)

/-- Definitional unfolding of `tsocDynamicsStep`. -/
theorem tsocDynamicsStep_def {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) :
    tsocDynamicsStep κx κw κres f X U W =
      utSigmaEnsemble κres
        (tsocNextMean κx κw (tsocPropagateCloud f X U W))
        (tsocNextCov κx κw (tsocPropagateCloud f X U W)) :=
  rfl

@[simp, grind =]
lemma tsocDynamicsStep_apply {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw)
    (i : Fin (2 * nx + 1)) :
    tsocDynamicsStep κx κw κres f X U W i =
      utSigmaEnsemble κres
        (tsocNextMean κx κw (tsocPropagateCloud f X U W))
        (tsocNextCov κx κw (tsocPropagateCloud f X U W)) i :=
  rfl

/-- At zero state and disturbance covariances, `tsocDynamicsStep` collapses to the zero-covariance
ensemble centered at `f xbar (μ xbar) 0`. -/
theorem tsocDynamicsStep_zero_cov {nx nu nw : ℕ} {κx κw : ℝ} (κres : ℝ)
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0)
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (μ : (Fin nx → ℝ) → (Fin nu → ℝ)) (xbar : Fin nx → ℝ) :
    tsocDynamicsStep κx κw κres f (utSigmaEnsemble κx xbar 0)
      (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar 0)) (utNoiseEnsemble κw 0) =
      utSigmaEnsemble κres (f xbar (μ xbar) 0) 0 := by
  have hcloud :
      tsocPropagateCloud f (utSigmaEnsemble κx xbar 0)
        (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar 0)) (utNoiseEnsemble κw 0) =
        fun _ _ ↦ f xbar (μ xbar) 0 := by
    ext i j r
    simp [utSigmaEnsemble_apply, evalPolicyOnSigma_apply, utNoiseEnsemble_apply]
  have hmean :
      tsocNextMean κx κw
        (fun (_ : Fin (2 * nx + 1)) (_ : Fin (2 * nw + 1)) ↦ f xbar (μ xbar) 0) =
        f xbar (μ xbar) 0 := by
    ext r
    rw [tsocNextMean_apply]
    simp_rw [← Finset.sum_mul]
    rw [sum_utWeight_prod nx nw hx hw, one_mul]
  have hcov :
      tsocNextCov κx κw
        (fun (_ : Fin (2 * nx + 1)) (_ : Fin (2 * nw + 1)) ↦ f xbar (μ xbar) 0) = 0 := by
    ext r s
    rw [tsocNextCov_apply, hmean]
    simp
  rw [tsocDynamicsStep_def, hcloud, hmean, hcov]

private lemma propagateCloud_affine_eq {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) (d : Fin nx → ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (k₀ : Fin nu → ℝ)
    (X : SigmaState nx) (W : SigmaNoise nw) :
    tsocPropagateCloud (fun x u w ↦ A *ᵥ x + B *ᵥ u + C *ᵥ w + d) X
        (evalPolicyOnSigma (fun x ↦ K *ᵥ x + k₀) X) W =
      fun i j ↦ (A + B * K) *ᵥ (X i) + C *ᵥ (W j) + (B *ᵥ k₀ + d) := by
  ext i j r
  simp only [tsocPropagateCloud_apply, evalPolicyOnSigma_apply, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  ring

/-- Exact closed-loop mean propagation under TSOC for affine dynamics `A x + B u + C w + d` and
affine feedback policy `u = K x + k₀`. -/
theorem tsocNextMean_affine {nx nu nw : ℕ} {κx κw : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) (d : Fin nx → ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (k₀ : Fin nu → ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nw) (Fin nw) ℝ) :
    tsocNextMean κx κw
        (tsocPropagateCloud (fun x u w ↦ A *ᵥ x + B *ᵥ u + C *ᵥ w + d)
          (utSigmaEnsemble κx xbar P)
          (evalPolicyOnSigma (fun x ↦ K *ᵥ x + k₀) (utSigmaEnsemble κx xbar P))
          (utNoiseEnsemble κw R)) =
      (A + B * K) *ᵥ xbar + B *ᵥ k₀ + d := by
  rw [propagateCloud_affine_eq]
  change utProdMean (fun x w ↦ (A + B * K) *ᵥ x + C *ᵥ w + (B *ᵥ k₀ + d))
      κx xbar P κw 0 R = _
  rw [utProdMean_affine hx hw xbar P 0 R (A + B * K) C (B *ᵥ k₀ + d), Matrix.mulVec_zero,
    add_zero, add_assoc]

/-- Exact closed-loop covariance propagation under TSOC for affine dynamics `A x + B u + C w + d`
and affine feedback policy `u = K x + k₀`: `(A + B K) P (A + B K)ᵀ + C R Cᵀ`. -/
theorem tsocNextCov_affine {nx nu nw : ℕ} {κx κw : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hw : 0 < (nw : ℝ) + κw)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) (d : Fin nx → ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (k₀ : Fin nu → ℝ)
    (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosSemidef)
    {R : Matrix (Fin nw) (Fin nw) ℝ} (hR : R.PosSemidef) :
    tsocNextCov κx κw
        (tsocPropagateCloud (fun x u w ↦ A *ᵥ x + B *ᵥ u + C *ᵥ w + d)
          (utSigmaEnsemble κx xbar P)
          (evalPolicyOnSigma (fun x ↦ K *ᵥ x + k₀) (utSigmaEnsemble κx xbar P))
          (utNoiseEnsemble κw R)) =
      (A + B * K) * P * (A + B * K)ᵀ + C * R * Cᵀ := by
  rw [propagateCloud_affine_eq]
  change utProdCov (fun x w ↦ (A + B * K) *ᵥ x + C *ᵥ w + (B *ᵥ k₀ + d))
      κx xbar P κw 0 R = _
  exact utProdCov_affine hx hw xbar hP 0 hR (A + B * K) C (B *ᵥ k₀ + d)

/-- Exact closed-loop one-step resampled sigma-point ensemble under TSOC for affine dynamics and
affine state feedback. -/
theorem tsocDynamicsStep_affine {nx nu nw : ℕ} {κx κw : ℝ} (κres : ℝ)
    (hx : 0 < (nx : ℝ) + κx) (hw : 0 < (nw : ℝ) + κw)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) (d : Fin nx → ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (k₀ : Fin nu → ℝ)
    (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosSemidef)
    {R : Matrix (Fin nw) (Fin nw) ℝ} (hR : R.PosSemidef) :
    tsocDynamicsStep κx κw κres (fun x u w ↦ A *ᵥ x + B *ᵥ u + C *ᵥ w + d)
        (utSigmaEnsemble κx xbar P)
        (evalPolicyOnSigma (fun x ↦ K *ᵥ x + k₀) (utSigmaEnsemble κx xbar P))
        (utNoiseEnsemble κw R) =
      utSigmaEnsemble κres
        ((A + B * K) *ᵥ xbar + B *ᵥ k₀ + d)
        ((A + B * K) * P * (A + B * K)ᵀ + C * R * Cᵀ) := by
  rw [tsocDynamicsStep_def, tsocNextMean_affine hx.ne' hw.ne',
    tsocNextCov_affine hx hw _ _ _ _ _ _ _ hP hR]

/-- Deterministic TSOC sigma-point trajectory rollout built on `Dynamics.stateRollout`. -/
noncomputable def tsocRollout {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X₀ : SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) :
    ℕ → SigmaState nx :=
  Dynamics.stateRollout (fun k X Uk ↦ tsocDynamicsStep κx κw κres (f k) X Uk (W k)) X₀ U

/-- Definitional unfolding of `tsocRollout`. -/
theorem tsocRollout_def {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X₀ : SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) :
    tsocRollout κx κw κres f X₀ U W =
      Dynamics.stateRollout (fun k X Uk ↦ tsocDynamicsStep κx κw κres (f k) X Uk (W k)) X₀ U :=
  rfl

@[simp, grind =]
lemma tsocRollout_zero {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X₀ : SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) :
    tsocRollout κx κw κres f X₀ U W 0 = X₀ :=
  rfl

@[simp, grind =]
lemma tsocRollout_succ {nx nu nw : ℕ} (κx κw κres : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (X₀ : SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) (k : ℕ) :
    tsocRollout κx κw κres f X₀ U W (k + 1) =
      tsocDynamicsStep κx κw κres (f k) (tsocRollout κx κw κres f X₀ U W k) (U k) (W k) :=
  rfl

/-- Strict causality of `tsocRollout`: stage `k` depends only on `f t`, `U t`, and `W t` for
`t < k`. -/
theorem tsocRollout_congr {nx nu nw : ℕ} (κx κw κres : ℝ)
    {f₁ f₂ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ)}
    {X₀ : SigmaState nx} {U₁ U₂ : ℕ → SigmaControl nx nu} {W₁ W₂ : ℕ → SigmaNoise nw}
    {k : ℕ} (hf : ∀ t < k, f₁ t = f₂ t) (hU : ∀ t < k, U₁ t = U₂ t)
    (hW : ∀ t < k, W₁ t = W₂ t) :
    tsocRollout κx κw κres f₁ X₀ U₁ W₁ k = tsocRollout κx κw κres f₂ X₀ U₂ W₂ k := by
  simp only [tsocRollout_def]
  refine Dynamics.stateRollout_congr (fun t ht ↦ ?_) hU
  funext X Uk
  rw [hf t ht, hW t ht]

/-- Finite-horizon uniqueness of `tsocRollout` from initial agreement and one-step recurrence for
all `t < N`. -/
theorem eq_tsocRollout_of_recurrence {nx nu nw : ℕ} (κx κw κres : ℝ)
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ)}
    {X₀ : SigmaState nx} {U : ℕ → SigmaControl nx nu} {W : ℕ → SigmaNoise nw}
    {X : ℕ → SigmaState nx} {N : ℕ}
    (hX₀ : X 0 = X₀)
    (hstep : ∀ t < N, X (t + 1) = tsocDynamicsStep κx κw κres (f t) (X t) (U t) (W t))
    {k : ℕ} (hk : k ≤ N) :
    X k = tsocRollout κx κw κres f X₀ U W k :=
  Dynamics.eq_stateRollout_of_lt hX₀ hstep hk

/-- Multi-step exact tube propagation under TSOC: along any sequence of time-varying affine
dynamics `A_k x + B_k u + C_k w + d_k` and affine feedback policies `K_k x + k_{0,k}` with
positive-semidefinite initial and process-noise covariances, `tsocRollout` equals the exact UT
ensemble around the mean and covariance tube recurrences at every stage `k`. -/
theorem tsocRollout_affine_eq_utSigmaEnsemble {nx nu nw : ℕ} {κx κw : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hw : 0 < (nw : ℝ) + κw)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (C : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (d : ℕ → Fin nx → ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (k₀ : ℕ → Fin nu → ℝ)
    (xbar : ℕ → Fin nx → ℝ) (P : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (hxbar : ∀ k, xbar (k + 1) = (A k + B k * K k) *ᵥ xbar k + B k *ᵥ k₀ k + d k)
    (hP : ∀ k, P (k + 1) = (A k + B k * K k) * P k * (A k + B k * K k)ᵀ + C k * R k * (C k)ᵀ)
    (hP₀ : (P 0).PosSemidef) (hR : ∀ k, (R k).PosSemidef)
    (U : ℕ → SigmaControl nx nu)
    (hU : ∀ k, U k = evalPolicyOnSigma (fun x ↦ K k *ᵥ x + k₀ k)
      (utSigmaEnsemble κx (xbar k) (P k))) (k : ℕ) :
    (P k).PosSemidef ∧
      tsocRollout κx κw κx (fun t x u w ↦ A t *ᵥ x + B t *ᵥ u + C t *ᵥ w + d t)
        (utSigmaEnsemble κx (xbar 0) (P 0)) U (fun t ↦ utNoiseEnsemble κw (R t)) k =
      utSigmaEnsemble κx (xbar k) (P k) := by
  induction k with
  | zero => exact ⟨hP₀, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hPk, hXk⟩
    have hPs : (P (k + 1)).PosSemidef := by
      rw [hP k]
      have h1 : ((A k + B k * K k) * P k * (A k + B k * K k)ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hPk.mul_mul_conjTranspose_same (A k + B k * K k)
      have h2 : (C k * R k * (C k)ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hR k).mul_mul_conjTranspose_same (C k)
      exact h1.add h2
    refine ⟨hPs, ?_⟩
    rw [tsocRollout_succ, hXk, hU k, tsocDynamicsStep_affine κx hx hw (A k) (B k) (C k) (d k)
      (K k) (k₀ k) (xbar k) hPk (hR k), ← hxbar k, ← hP k]

/-- Concrete Section 4 Double Integrator counterexample for Section 3.4 Eq. (24) LHS of
`arXiv:2202.12158v1`: at stage `0` under Table 1 parameters with `u = 1`, centering the propagated
second moment at `x̄₀` instead of `x̄₁` increases the `(1, 1)` velocity variance entry by
`(1 / 4)^2 = 1 / 16` and fails to equal `tsocNextCov`. -/
theorem doubleInteg_cov_center_mismatch_counterexample :
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x u w ↦ doubleIntegStep doubleIntegDt doubleIntegAccel x (u 0) w
    let X : SigmaState 2 := utSigmaEnsemble 1 doubleIntegInitState 0
    let U : SigmaControl 2 1 := fun _ _ ↦ 1
    let W : SigmaNoise 2 := utNoiseEnsemble 1 doubleIntegCovR
    let cloud := tsocPropagateCloud f X U W
    tsocNextCovCenteredAt 1 1 cloud doubleIntegInitState 1 1 -
        tsocNextCov 1 1 cloud 1 1 = 1 / 16 ∧
      tsocNextCovCenteredAt 1 1 cloud doubleIntegInitState ≠ tsocNextCov 1 1 cloud := by
  intro f X U W cloud
  have hx : ((2 : ℕ) : ℝ) + (1 : ℝ) ≠ 0 := by norm_num
  have hw : ((2 : ℕ) : ℝ) + (1 : ℝ) ≠ 0 := by norm_num
  have hf_eq : f = fun x u w ↦ doubleIntegA doubleIntegDt *ᵥ x +
      doubleIntegB doubleIntegAccel *ᵥ u + (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w + 0 := by
    funext x u w
    have hu : u = fun _ : Fin 1 ↦ u 0 := by ext j; fin_cases j; rfl
    rw [show f x u w = doubleIntegStep doubleIntegDt doubleIntegAccel x (u 0) w from rfl,
      doubleIntegStep_def, add_zero, Matrix.one_mulVec]
    conv_rhs => rw [hu, doubleIntegB_mulVec_const]
  have hmean : tsocNextMean 1 1 cloud =
      doubleIntegStep doubleIntegDt doubleIntegAccel doubleIntegInitState 1 0 := by
    have hU : U = evalPolicyOnSigma (fun _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) X := rfl
    have h := tsocNextMean_affine hx hw (doubleIntegA doubleIntegDt)
      (doubleIntegB doubleIntegAccel) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (0 : Matrix (Fin 1) (Fin 2) ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
      doubleIntegInitState (0 : Matrix (Fin 2) (Fin 2) ℝ) doubleIntegCovR
    simp only [Matrix.mul_zero, add_zero] at h
    rw [show cloud = tsocPropagateCloud f X U W from rfl, hf_eq, hU]
    simp only [add_zero]
    rw [show (fun x : Fin 2 → ℝ ↦ (0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x +
        fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ fun _ : Fin 1 ↦ (1 : ℝ) by
      ext x j; simp] at h
    rw [h, doubleIntegStep_def, add_zero, doubleIntegB_mulVec_const, one_smul]
  have hm1 : tsocNextMean 1 1 cloud 1 - doubleIntegInitState 1 = 1 / 4 := by
    rw [hmean, doubleIntegStep_vel, doubleIntegAccel_def, doubleIntegInitState_one]
    norm_num
  have hne : tsocNextMean 1 1 cloud ≠ doubleIntegInitState := by
    intro heq
    rw [heq, sub_self] at hm1
    norm_num at hm1
  have hdiff := congr_fun (congr_fun
    (tsocNextCovCenteredAt_eq_add_vecMulVec hx hw cloud doubleIntegInitState) 1) 1
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply] at hdiff
  refine ⟨?_, tsocNextCovCenteredAt_ne_tsocNextCov_of_mean_ne hx hw hne⟩
  rw [hdiff, hm1]
  norm_num

/-- Gaussian probability-measure form of the Section 3.4 Eq. (24) LHS center mismatch on the
Table 1 Double Integrator velocity marginal at stage `1`: centering around `x̄₀(1) = 0` adds
`(1 / 4)^2 = 1 / 16` to the true velocity variance. -/
theorem doubleInteg_gaussian_cov_center_mismatch :
    let v : ℝ≥0 := ⟨(25 : ℝ) / 100000, by norm_num⟩
    let m : ℝ := doubleIntegStep doubleIntegDt doubleIntegAccel doubleIntegInitState 1 0 1
    let P := gaussianReal m v
    ∫ y, (y - doubleIntegInitState 1) ^ 2 ∂P = (v : ℝ) + 1 / 16 ∧
      ∫ y, (y - doubleIntegInitState 1) ^ 2 ∂P ≠ variance id P := by
  intro v m P
  have hmem : MemLp id 2 P := memLp_id_gaussianReal 2
  have hident := integral_sq_sub_eq_variance_add_sq hmem (doubleIntegInitState 1)
  simp only [id_eq] at hident
  have hm : m = 1 / 4 := by
    dsimp only [m]
    rw [doubleIntegStep_vel, doubleIntegAccel_def, doubleIntegInitState_one]
    norm_num
  have hint : ∫ y, y ∂P = m := integral_id_gaussianReal
  have hvar : variance id P = (v : ℝ) := variance_id_gaussianReal
  rw [hvar, hint, hm, doubleIntegInitState_one] at hident
  have heq : ∫ y, (y - doubleIntegInitState 1) ^ 2 ∂P = (v : ℝ) + 1 / 16 := by
    rw [doubleIntegInitState_one]
    linarith
  refine ⟨heq, ?_⟩
  rw [heq, hvar]
  norm_num

end DeterministicDynamics

end Papers.arxiv_2202_12158
