module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng
   Mu, Xiaojun Jing, Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC
   Systems: MSE Lower Bound and DoF Completion", arXiv:2203.06409 (v1),
   https://arxiv.org/abs/2203.06409. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monostatic ISAC System Model, LMMSE Estimation, and MSE Objectives

Formalization of Section II (System Model: Communication Model, Sensing Model, Target Model, and
MSE-Based Transmit Waveform Design) of Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun
Jing, and Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC Systems: MSE Lower
Bound and DoF Completion" (`arXiv:2203.06409v1`).

## Main declarations

* **Communication model**: `rankOneOuter`, `channelMatrix`, `downlinkReceivedSignal`,
  `userSignalPower`, `userInterferencePower`, `userSinr`, `userRate`, nonnegativity and
  positivity bounds (`userSinr_nonneg`, `userRate_nonneg`, `userSinr_pos`, `userRate_pos`),
  semidefinite trace identities (`userSignalPower_eq_re_trace`,
  `userSignalPower_add_interference_eq_re_trace`, `userInterferencePower_eq_re_trace`), and power
  scaling invariance (`userSinr_smul`).
* **Sensing and extended target models**: `precoderCov`, `posSemidef_precoderCov`,
  `precoderCov_eq_sum_col`, `waveformSampleCov_eq_precoderCov`, `sensingEchoMatrix`,
  `equivSensingMatrix`, `vec_sensingEchoMatrix`, `equivSensingMatrix_conjTranspose_mul_self`,
  `extendedTargetCov`, `posSemidef_extendedTargetCov`, `posDef_kronecker_one`, and
  `posDef_extendedTargetCov_of_eq_kronecker`.
* **Bayesian LMMSE estimator and MSE objectives**: `lmmseEstimatorMatrix`, `linearEstimatorMse`,
  `woodbury_mse_mul_eq_one`, `woodbury_mse_identity`, `lmmseEstimator_optimal`,
  `lmmseEstimator_optimal_eq_iff`, `linearEstimatorMse_lmmseEstimatorMatrix_eq`, `normalizedMse`,
  `sensingMse`, `sensingMse_eq_mul_normalizedMse`, `normalizedMse_pos`, `sensingMse_pos`, and
  `linearEstimatorMse_lmmse_kronecker_eq_sensingMse`.

## Source correspondence

Corresponds to Section II (`arXiv:2203.06409v1`, Eqs. 1-11; Problem (12) is formalized in
`MseLowerBound.lean`):
* Eq. (1): `downlinkReceivedSignal`, `downlinkReceivedSignal_eq_channelMatrix_mul`.
* Eq. (2): `userRate`, `userRate_eq_log_div_log_two`.
* Eq. (3): `userSignalPower`, `userInterferencePower`, `userSinr`, `userSinr_smul`.
* Eq. (4): `precoderCov`, `precoderCov_eq_sum_col`, `waveformSampleCov_eq_precoderCov`.
* Eq. (5): `sensingEchoMatrix`.
* Eq. (6): `equivSensingMatrix`, `vec_sensingEchoMatrix`.
* Eq. (7): `extendedTargetCov`, `posSemidef_extendedTargetCov`.
* Eq. (8): `posDef_kronecker_one`, `posDef_extendedTargetCov_of_eq_kronecker`.
* Eq. (9): `lmmseEstimatorMatrix` (including the prior covariance `R_g`; see
  `README.md#formalization-notes`).
* Eq. (10): `linearEstimatorMse`, `woodbury_mse_mul_eq_one`, `woodbury_mse_identity`,
  `lmmseEstimator_optimal`, `lmmseEstimator_optimal_eq_iff`,
  `linearEstimatorMse_lmmseEstimatorMatrix_eq`.
* Eq. (11): `equivSensingMatrix_conjTranspose_mul_self`, `normalizedMse`, `sensingMse`,
  `sensingMse_eq_mul_normalizedMse`, `normalizedMse_pos`, `sensingMse_pos`,
  `linearEstimatorMse_lmmse_kronecker_eq_sensingMse` (with explicit hypothesis `(X * Xᴴ)ᵀ = R_P`).
-/

@[expose] public section

namespace Papers.arxiv_2203_06409

open scoped Matrix Kronecker ComplexOrder

/-! ### 1. Downlink Multi-User Communication Model -/

section CommunicationModel

/-- Rank-one Hermitian outer product `v * vᴴ` of a complex column vector `v`. -/
def rankOneOuter {n : Nat} (v : Fin n → Complex) : Matrix (Fin n) (Fin n) Complex :=
  Matrix.vecMulVec v (star v)

/-- Entrywise evaluation of `rankOneOuter`. -/
@[simp, grind =]
theorem rankOneOuter_apply {n : Nat} (v : Fin n → Complex) (i j : Fin n) :
    rankOneOuter v i j = v i * star (v j) :=
  rfl

/-- Definitional expansion of `rankOneOuter`. -/
theorem rankOneOuter_def {n : Nat} (v : Fin n → Complex) :
    rankOneOuter v = Matrix.vecMulVec v (star v) :=
  rfl

/-- `rankOneOuter v` equals the product of the single-column matrix of `v` with its conjugate
transpose. -/
theorem rankOneOuter_eq_replicateCol_mul_conjTranspose {n : Nat} (v : Fin n → Complex) :
    rankOneOuter v = Matrix.replicateCol (Fin 1) v * (Matrix.replicateCol (Fin 1) v)ᴴ := by
  ext i j
  simp [rankOneOuter, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Every rank-one outer product `rankOneOuter v` is positive semidefinite. -/
theorem posSemidef_rankOneOuter {n : Nat} (v : Fin n → Complex) : (rankOneOuter v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

/-- Downlink multi-user channel matrix `H = [h_1, ..., h_K]ᴴ` of size `K × N_T`. -/
def channelMatrix {K N_T : Nat} (h : Fin K → Fin N_T → Complex) :
    Matrix (Fin K) (Fin N_T) Complex :=
  Matrix.of fun k i ↦ star (h k i)

/-- Entrywise evaluation of `channelMatrix`. -/
@[simp, grind =]
theorem channelMatrix_apply {K N_T : Nat} (h : Fin K → Fin N_T → Complex)
    (k : Fin K) (i : Fin N_T) : channelMatrix h k i = star (h k i) :=
  rfl

/-- Downlink received signal at user `k` and time slot `l`, decomposed into desired signal,
inter-user interference, and additive receiver noise. -/
def downlinkReceivedSignal {K N_T L : Nat}
    (h : Fin K → Fin N_T → Complex) (P : Matrix (Fin N_T) (Fin K) Complex)
    (S N_C : Matrix (Fin K) (Fin L) Complex) (k : Fin K) (l : Fin L) : Complex :=
  (star (h k) ⬝ᵥ Matrix.col P k) * S k l +
    (∑ j ∈ Finset.univ.erase k, (star (h k) ⬝ᵥ Matrix.col P j) * S j l) + N_C k l

/-- Equivalence between the decomposed downlink received signal and the matrix product
`channelMatrix h * P * S + N_C`. -/
theorem downlinkReceivedSignal_eq_channelMatrix_mul {K N_T L : Nat}
    (h : Fin K → Fin N_T → Complex) (P : Matrix (Fin N_T) (Fin K) Complex)
    (S N_C : Matrix (Fin K) (Fin L) Complex) (k : Fin K) (l : Fin L) :
    downlinkReceivedSignal h P S N_C k l = (channelMatrix h * P * S + N_C) k l := by
  have hsum :
      (star (h k) ⬝ᵥ Matrix.col P k) * S k l +
          ∑ j ∈ Finset.univ.erase k, (star (h k) ⬝ᵥ Matrix.col P j) * S j l =
        ∑ j : Fin K, (star (h k) ⬝ᵥ Matrix.col P j) * S j l :=
    Finset.add_sum_erase Finset.univ
      (fun j ↦ (star (h k) ⬝ᵥ Matrix.col P j) * S j l) (Finset.mem_univ k)
  rw [downlinkReceivedSignal, hsum]
  simp [Matrix.mul_apply, dotProduct, Matrix.col_apply, channelMatrix]

/-- Desired signal power `|h_kᴴ p_k|²` at communication user `k`. -/
noncomputable def userSignalPower {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) : Real :=
  ‖∑ i : Fin N_T, star (h k i) * P i k‖ ^ 2

/-- Desired signal power written via `dotProduct` and `Matrix.col`. -/
theorem userSignalPower_eq_normSq_dotProduct {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    userSignalPower h k P = ‖star (h k) ⬝ᵥ Matrix.col P k‖ ^ 2 := by
  simp [userSignalPower, dotProduct, Matrix.col_apply]

/-- Multi-user interference power `∑_{j ≠ k} |h_kᴴ p_j|²` at communication user `k`. -/
noncomputable def userInterferencePower {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) : Real :=
  ∑ j ∈ Finset.univ.erase k, ‖∑ i : Fin N_T, star (h k i) * P i j‖ ^ 2

/-- Instantaneous per-user downlink SINR `γ_k(P)`. -/
noncomputable def userSinr {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) (noiseVar : Real) : Real :=
  userSignalPower h k P / (userInterferencePower h k P + noiseVar)

/-- Achievable downlink communication rate `log₂(1 + γ_k(P))` at user `k`. -/
noncomputable def userRate {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) (noiseVar : Real) : Real :=
  Real.logb 2 (1 + userSinr h k P noiseVar)

/-- Achievable rate expanded as `Real.log (1 + γ_k(P)) / Real.log 2`. -/
theorem userRate_eq_log_div_log_two {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) (noiseVar : Real) :
    userRate h k P noiseVar = Real.log (1 + userSinr h k P noiseVar) / Real.log 2 :=
  rfl

/-- Desired signal power is always nonnegative. -/
theorem userSignalPower_nonneg {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) : 0 ≤ userSignalPower h k P :=
  sq_nonneg _

/-- Multi-user interference power is always nonnegative. -/
theorem userInterferencePower_nonneg {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) : 0 ≤ userInterferencePower h k P :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Per-user SINR is nonnegative whenever the receiver noise variance is nonnegative. -/
theorem userSinr_nonneg {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) {noiseVar : Real} (hσ : 0 ≤ noiseVar) :
    0 ≤ userSinr h k P noiseVar :=
  div_nonneg (userSignalPower_nonneg h k P)
    (add_nonneg (userInterferencePower_nonneg h k P) hσ)

/-- Achievable user rate is nonnegative whenever the receiver noise variance is nonnegative. -/
theorem userRate_nonneg {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) {noiseVar : Real} (hσ : 0 ≤ noiseVar) :
    0 ≤ userRate h k P noiseVar := by
  rw [userRate_eq_log_div_log_two]
  exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (userSinr_nonneg h k P hσ)))
    (Real.log_nonneg (by norm_num))

/-- Per-user SINR is strictly positive when the desired beamformed inner product is nonzero and
the receiver noise variance is strictly positive. -/
theorem userSinr_pos {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) {noiseVar : Real}
    (hsig : ∑ i : Fin N_T, star (h k i) * P i k ≠ 0) (hσ : 0 < noiseVar) :
    0 < userSinr h k P noiseVar :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr hsig))
    (add_pos_of_nonneg_of_pos (userInterferencePower_nonneg h k P) hσ)

/-- Achievable user rate is strictly positive when the desired beamformed inner product is nonzero
and the receiver noise variance is strictly positive. -/
theorem userRate_pos {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) {noiseVar : Real}
    (hsig : ∑ i : Fin N_T, star (h k i) * P i k ≠ 0) (hσ : 0 < noiseVar) :
    0 < userRate h k P noiseVar := by
  rw [userRate_eq_log_div_log_two]
  exact div_pos (Real.log_pos (lt_add_of_pos_right 1 (userSinr_pos h k P hsig hσ)))
    (Real.log_pos (by norm_num))

private lemma trace_rankOneOuter_mul {n : Nat} (u v : Fin n → Complex) :
    (rankOneOuter u * rankOneOuter v).trace =
      ((‖∑ i : Fin n, star (u i) * v i‖ ^ 2 : Real) : Complex) := by
  let z : Complex := ∑ i : Fin n, star (u i) * v i
  have hconj : starRingEnd Complex z = ∑ i : Fin n, u i * star (v i) := by
    simp [z, map_sum, mul_comm]
  have htr : (rankOneOuter u * rankOneOuter v).trace = starRingEnd Complex z * z := by
    calc (rankOneOuter u * rankOneOuter v).trace
        = ∑ i : Fin n, ∑ j : Fin n, (u i * star (v i)) * (star (u j) * v j) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneOuter_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ i : Fin n, u i * star (v i)) * (∑ j : Fin n, star (u j) * v j) :=
          (Finset.sum_mul_sum Finset.univ Finset.univ
            (fun i ↦ u i * star (v i)) (fun j ↦ star (u j) * v j)).symm
      _ = starRingEnd Complex z * z := by rw [hconj]
  rw [htr, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Trace identity expressing user `k`'s desired signal power via the rank-one channel outer
product and the rank-one precoder outer product. -/
theorem userSignalPower_eq_re_trace_rankOne {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    userSignalPower h k P =
      Complex.re ((rankOneOuter (h k) * rankOneOuter (Matrix.col P k)).trace) := by
  rw [trace_rankOneOuter_mul, Complex.ofReal_re]
  rfl

/-- Trace identity expressing user `k`'s desired signal power via the column-vector outer
product `p_k * p_kᴴ`. -/
theorem userSignalPower_eq_re_trace {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    userSignalPower h k P =
      Complex.re ((rankOneOuter (h k) *
        (Matrix.replicateCol (Fin 1) (Matrix.col P k) *
          (Matrix.replicateCol (Fin 1) (Matrix.col P k))ᴴ)).trace) := by
  rw [← rankOneOuter_eq_replicateCol_mul_conjTranspose, userSignalPower_eq_re_trace_rankOne]

/-- Trace identity expressing the sum of user `k`'s desired signal power and inter-user
interference power via the full precoder covariance `P * Pᴴ`. -/
theorem userSignalPower_add_interference_eq_re_trace {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    userSignalPower h k P + userInterferencePower h k P =
      Complex.re ((rankOneOuter (h k) * (P * Pᴴ)).trace) := by
  have hPP : P * Pᴴ = ∑ j : Fin K, rankOneOuter (Matrix.col P j) := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      rankOneOuter_apply, Matrix.col_apply]
  rw [hPP, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp_rw [trace_rankOneOuter_mul, Complex.ofReal_re, Matrix.col_apply]
  simp only [userSignalPower, userInterferencePower]
  exact Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖∑ i : Fin N_T, star (h k i) * P i j‖ ^ 2) (Finset.mem_univ k)

/-- Trace identity expressing user `k`'s inter-user interference power via `P * Pᴴ - p_k * p_kᴴ`.
-/
theorem userInterferencePower_eq_re_trace {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    userInterferencePower h k P =
      Complex.re ((rankOneOuter (h k) *
        (P * Pᴴ - Matrix.replicateCol (Fin 1) (Matrix.col P k) *
          (Matrix.replicateCol (Fin 1) (Matrix.col P k))ᴴ)).trace) := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    ← userSignalPower_add_interference_eq_re_trace, ← userSignalPower_eq_re_trace]
  ring

/-- Trace identity expressing user `k`'s inter-user interference power as a sum over `j ≠ k`. -/
theorem userInterferencePower_eq_re_trace_sum {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) :
    userInterferencePower h k P =
      Complex.re ((rankOneOuter (h k) *
        ∑ j ∈ Finset.univ.erase k, rankOneOuter (Matrix.col P j)).trace) := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_rankOneOuter_mul, Complex.ofReal_re]
  rfl

/-- Scaling the precoding matrix `P` by a nonzero complex scalar `c` scales the effective
receiver noise variance in the per-user SINR by `‖c‖⁻²`. -/
theorem userSinr_smul {K N_T : Nat}
    (h : Fin K → Fin N_T → Complex) (k : Fin K)
    (P : Matrix (Fin N_T) (Fin K) Complex) (noiseVar : Real)
    {c : Complex} (hc : c ≠ 0) :
    userSinr h k (c • P) noiseVar = userSinr h k P (noiseVar / ‖c‖ ^ 2) := by
  have hbeam : ∀ j : Fin K,
      ‖∑ i : Fin N_T, star (h k i) * (c • P) i j‖ ^ 2 =
        ‖c‖ ^ 2 * ‖∑ i : Fin N_T, star (h k i) * P i j‖ ^ 2 := by
    intro j
    have hsum : (∑ i : Fin N_T, star (h k i) * (c • P) i j) =
        c * ∑ i : Fin N_T, star (h k i) * P i j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, norm_mul, mul_pow]
  have hsig : userSignalPower h k (c • P) = ‖c‖ ^ 2 * userSignalPower h k P := hbeam k
  have hint : userInterferencePower h k (c • P) = ‖c‖ ^ 2 * userInterferencePower h k P := by
    simp only [userInterferencePower, hbeam, ← Finset.mul_sum]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [userSinr, hsig, hint, userSinr]
  have hden : ‖c‖ ^ 2 * userInterferencePower h k P + noiseVar =
      ‖c‖ ^ 2 * (userInterferencePower h k P + noiseVar / ‖c‖ ^ 2) := by
    rw [mul_add, mul_div_cancel₀ _ hc2]
  rw [hden, mul_div_mul_left _ _ hc2]

end CommunicationModel

/-! ### 2. Sensing Channel and Extended Target Covariance Models -/

section SensingAndTargetModel

/-- Transmit precoder covariance matrix `R_P = P * Pᴴ`. -/
def precoderCov {m k : Nat} (P : Matrix (Fin m) (Fin k) Complex) :
    Matrix (Fin m) (Fin m) Complex :=
  P * Pᴴ

/-- Definitional expansion of `precoderCov`. -/
theorem precoderCov_def {m k : Nat} (P : Matrix (Fin m) (Fin k) Complex) :
    precoderCov P = P * Pᴴ :=
  rfl

/-- The transmit precoder covariance matrix `P * Pᴴ` is positive semidefinite. -/
theorem posSemidef_precoderCov {m k : Nat} (P : Matrix (Fin m) (Fin k) Complex) :
    (precoderCov P).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose P

/-- Decomposition of the precoder covariance `P * Pᴴ` as the sum of column outer products
`∑ j, p_j * p_jᴴ`. -/
theorem precoderCov_eq_sum_col {m k : Nat} (P : Matrix (Fin m) (Fin k) Complex) :
    P * Pᴴ =
      ∑ j : Fin k, Matrix.replicateCol (Fin 1) (Matrix.col P j) *
        (Matrix.replicateCol (Fin 1) (Matrix.col P j))ᴴ := by
  ext i i'
  simp [Matrix.mul_apply, Matrix.sum_apply]

/-- When `X = P * S` and the data symbol streams have orthogonal sample covariance
`(1 / L) • (S * Sᴴ) = 1`, the transmit waveform sample covariance `(1 / L) • (X * Xᴴ)`
equals the precoder covariance `precoderCov P`. -/
theorem waveformSampleCov_eq_precoderCov {N_T K L : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex) (S : Matrix (Fin K) (Fin L) Complex)
    (X : Matrix (Fin N_T) (Fin L) Complex) (hX : X = P * S)
    (hS : ((1 / (L : Complex)) • (S * Sᴴ)) = 1) :
    ((1 / (L : Complex)) • (X * Xᴴ)) = precoderCov P := by
  calc ((1 / (L : Complex)) • (X * Xᴴ))
      = (1 / (L : Complex)) • ((P * S) * (P * S)ᴴ) := by rw [hX]
    _ = (1 / (L : Complex)) • (P * (S * Sᴴ) * Pᴴ) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = P * ((1 / (L : Complex)) • (S * Sᴴ)) * Pᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    _ = precoderCov P := by
        rw [hS, Matrix.mul_one, precoderCov_def]

/-- Monostatic radar sensing echo matrix `Y_S = G * X + N_S` received at the base station. -/
def sensingEchoMatrix {N_R N_T L : Nat}
    (G : Matrix (Fin N_R) (Fin N_T) Complex) (X : Matrix (Fin N_T) (Fin L) Complex)
    (N_S : Matrix (Fin N_R) (Fin L) Complex) : Matrix (Fin N_R) (Fin L) Complex :=
  G * X + N_S

/-- Equivalent block-Kronecker sensing matrix `X̄ = Xᵀ ⊗ₖ I_{N_R}` for vectorized echo
observations. -/
def equivSensingMatrix {N_T L : Nat}
    (X : Matrix (Fin N_T) (Fin L) Complex) (N_R : Nat) :
    Matrix (Fin L × Fin N_R) (Fin N_T × Fin N_R) Complex :=
  Xᵀ ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex)

/-- Vectorization identity `vec(G * X + N_S) = (Xᵀ ⊗ₖ I_{N_R}) *ᵥ vec(G) + vec(N_S)`. -/
theorem vec_sensingEchoMatrix {N_R N_T L : Nat}
    (G : Matrix (Fin N_R) (Fin N_T) Complex) (X : Matrix (Fin N_T) (Fin L) Complex)
    (N_S : Matrix (Fin N_R) (Fin L) Complex) :
    (sensingEchoMatrix G X N_S).vec = equivSensingMatrix X N_R *ᵥ G.vec + N_S.vec := by
  rw [sensingEchoMatrix, Matrix.vec_add, equivSensingMatrix, Matrix.kronecker_mulVec_vec,
    Matrix.one_mul, Matrix.transpose_transpose]

/-- Gram matrix identity `(Xᵀ ⊗ₖ I_{N_R})ᴴ * (Xᵀ ⊗ₖ I_{N_R}) = (X * Xᴴ)ᵀ ⊗ₖ I_{N_R}`. -/
theorem equivSensingMatrix_conjTranspose_mul_self {N_T L : Nat}
    (X : Matrix (Fin N_T) (Fin L) Complex) (N_R : Nat) :
    (equivSensingMatrix X N_R)ᴴ * equivSensingMatrix X N_R =
      (X * Xᴴ)ᵀ ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex) := by
  have htr : Xᵀᴴ * Xᵀ = (X * Xᴴ)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [equivSensingMatrix, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, htr]

/-- Extended target spatial covariance matrix `R_g` formed from `M` point scatterers with
radar cross sections `α_m` and transmit/receive steering vectors `a_m, b_m`. -/
def extendedTargetCov {M N_T N_R : Nat} (α : Fin M → Real)
    (a : Fin M → Matrix (Fin N_T) (Fin 1) Complex)
    (b : Fin M → Matrix (Fin N_R) (Fin 1) Complex) :
    Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) Complex :=
  ∑ m : Fin M, ((α m ^ 2 : Real) : Complex) • ((a m * (a m)ᴴ) ⊗ₖ (b m * (b m)ᴴ))

private lemma ofReal_nonneg_complex {r : Real} (hr : 0 ≤ r) : (0 : Complex) ≤ (r : Complex) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

/-- The extended target spatial covariance matrix is always positive semidefinite. -/
theorem posSemidef_extendedTargetCov {M N_T N_R : Nat} (α : Fin M → Real)
    (a : Fin M → Matrix (Fin N_T) (Fin 1) Complex)
    (b : Fin M → Matrix (Fin N_R) (Fin 1) Complex) :
    (extendedTargetCov α a b).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun m _ ↦ ?_
  have ha : (a m * (a m)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (a m)
  have hb : (b m * (b m)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (b m)
  exact (ha.kronecker hb).smul (ofReal_nonneg_complex (sq_nonneg (α m)))

/-- If `R_{g_T}` is positive definite, then `R_{g_T} ⊗ₖ I_{N_R}` is positive definite. -/
theorem posDef_kronecker_one {N_T N_R : Nat}
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hRgT : R_gT.PosDef) :
    (R_gT ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex)).PosDef :=
  hRgT.kronecker Matrix.PosDef.one

/-- When the extended target covariance simplifies to `R_{g_T} ⊗ₖ I_{N_R}` with `R_{g_T}`
positive definite and `0 < N_R`, both `extendedTargetCov α a b` and `R_{g_T} ⊗ₖ I_{N_R}` are
positive definite. -/
theorem posDef_extendedTargetCov_of_eq_kronecker {M N_T N_R : Nat} {α : Fin M → Real}
    {a : Fin M → Matrix (Fin N_T) (Fin 1) Complex}
    {b : Fin M → Matrix (Fin N_R) (Fin 1) Complex}
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hEq : extendedTargetCov α a b = R_gT ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex))
    (hRgT : R_gT.PosDef) (_hNR : 0 < N_R) :
    (extendedTargetCov α a b).PosDef ∧
      (R_gT ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex)).PosDef := by
  have hKron : (R_gT ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex)).PosDef :=
    posDef_kronecker_one hRgT
  exact ⟨hEq ▸ hKron, hKron⟩

end SensingAndTargetModel

/-! ### 3. Bayesian LMMSE Estimator and MSE Objectives -/

section LmmseAndMseObjectives

/-- Bayesian linear minimum mean-square error (LMMSE) estimator matrix
`W* = R_g X̄ᴴ (X̄ R_g X̄ᴴ + δ_S² I)⁻¹`. -/
noncomputable def lmmseEstimatorMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (R_g : Matrix n n Complex)
    (Xbar : Matrix m n Complex) (δ_S : Real) : Matrix n m Complex :=
  R_g * Xbarᴴ * (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1)⁻¹

/-- Definitional expansion of `lmmseEstimatorMatrix`. -/
theorem lmmseEstimatorMatrix_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (R_g : Matrix n n Complex)
    (Xbar : Matrix m n Complex) (δ_S : Real) :
    lmmseEstimatorMatrix R_g Xbar δ_S =
      R_g * Xbarᴴ * (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1)⁻¹ :=
  rfl

/-- Mean-square error `Re(Tr((W X̄ - I) R_g (W X̄ - I)ᴴ + δ_S² W Wᴴ))` of a linear estimator
matrix `W`. -/
noncomputable def linearEstimatorMse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (R_g : Matrix n n Complex) (Xbar : Matrix m n Complex)
    (δ_S : Real) (W : Matrix n m Complex) : Real :=
  Complex.re (((W * Xbar - 1) * R_g * (W * Xbar - 1)ᴴ +
    ((δ_S ^ 2 : Real) : Complex) • (W * Wᴴ)).trace)

/-- Definitional expansion of `linearEstimatorMse`. -/
theorem linearEstimatorMse_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (R_g : Matrix n n Complex) (Xbar : Matrix m n Complex)
    (δ_S : Real) (W : Matrix n m Complex) :
    linearEstimatorMse R_g Xbar δ_S W =
      Complex.re (((W * Xbar - 1) * R_g * (W * Xbar - 1)ᴴ +
        ((δ_S ^ 2 : Real) : Complex) • (W * Wᴴ)).trace) :=
  rfl

private lemma posDef_obsCov {m n : Type*} [Finite m] [Fintype n] [DecidableEq m]
    {R_g : Matrix n n Complex} (hRg : R_g.PosSemidef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) •
      (1 : Matrix m m Complex)).PosDef := by
  have := Fintype.ofFinite m
  have hpos : (0 : Complex) < ((δ_S ^ 2 : Real) : Complex) :=
    Complex.pos_iff.mpr ⟨sq_pos_of_ne_zero hδ, rfl⟩
  exact Matrix.PosDef.posSemidef_add (hRg.mul_mul_conjTranspose_same Xbar)
    ((Matrix.PosDef.one (n := m) (R := Complex)).smul hpos)

/-- Woodbury product identity for the Bayesian posterior error covariance matrix. -/
theorem woodbury_mse_mul_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosDef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (((δ_S ^ 2 : Real)⁻¹ : Complex) • (Xbarᴴ * Xbar) + R_g⁻¹) *
      (R_g - R_g * Xbarᴴ *
        (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1)⁻¹ * Xbar * R_g) = 1 := by
  let c : Complex := ((δ_S ^ 2 : Real) : Complex)
  let Sigma : Matrix m m Complex := Xbar * R_g * Xbarᴴ + c • 1
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ)
  have hSigma_mul_inv : Sigma * Sigma⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det Sigma).mp (posDef_obsCov hRg.posSemidef Xbar hδ).isUnit)
  have hRg_inv : R_g⁻¹ * R_g = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R_g).mp hRg.isUnit)
  have hXRX : Xbar * R_g * Xbarᴴ = Sigma - c • 1 := by simp [Sigma]
  have hinner :
      Xbar * R_g - (Xbar * R_g * Xbarᴴ) * Sigma⁻¹ * Xbar * R_g =
        c • (Sigma⁻¹ * Xbar * R_g) := by
    have h1 : (Sigma - c • 1) * Sigma⁻¹ = 1 - c • Sigma⁻¹ := by
      rw [Matrix.sub_mul, hSigma_mul_inv, Matrix.smul_mul, Matrix.one_mul]
    rw [hXRX, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, sub_sub_cancel]
  let E : Matrix n n Complex := R_g - R_g * Xbarᴴ * Sigma⁻¹ * Xbar * R_g
  have hleft1 :
      (((δ_S ^ 2 : Real)⁻¹ : Complex) • (Xbarᴴ * Xbar)) * E =
        Xbarᴴ * Sigma⁻¹ * Xbar * R_g := by
    have hE_assoc :
        (Xbarᴴ * Xbar) * E =
          Xbarᴴ * (Xbar * R_g - (Xbar * R_g * Xbarᴴ) * Sigma⁻¹ * Xbar * R_g) := by
      simp only [E, Matrix.mul_sub, Matrix.mul_assoc]
    rw [Matrix.smul_mul, hE_assoc, hinner, Matrix.mul_smul, smul_smul]
    change (c⁻¹ * c) • (Xbarᴴ * (Sigma⁻¹ * Xbar * R_g)) = Xbarᴴ * Sigma⁻¹ * Xbar * R_g
    rw [inv_mul_cancel₀ hc_ne, one_smul]
    simp only [Matrix.mul_assoc]
  have hleft2 : R_g⁻¹ * E = 1 - Xbarᴴ * Sigma⁻¹ * Xbar * R_g := by
    have hterm : R_g⁻¹ * (R_g * Xbarᴴ * Sigma⁻¹ * Xbar * R_g) = Xbarᴴ * Sigma⁻¹ * Xbar * R_g := by
      simp only [← Matrix.mul_assoc, hRg_inv, Matrix.one_mul]
    rw [Matrix.mul_sub, hRg_inv, hterm]
  change (((δ_S ^ 2 : Real)⁻¹ : Complex) • (Xbarᴴ * Xbar) + R_g⁻¹) * E = 1
  rw [Matrix.add_mul, hleft1, hleft2, add_sub_cancel]

/-- Woodbury matrix inversion identity equating the LMMSE error covariance
`R_g - R_g X̄ᴴ (X̄ R_g X̄ᴴ + δ_S² I)⁻¹ X̄ R_g` with `(δ_S⁻² X̄ᴴ X̄ + R_g⁻¹)⁻¹`. -/
theorem woodbury_mse_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosDef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) :
    R_g - R_g * Xbarᴴ *
        (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1)⁻¹ * Xbar * R_g =
      (((δ_S ^ 2 : Real)⁻¹ : Complex) • (Xbarᴴ * Xbar) + R_g⁻¹)⁻¹ :=
  (Matrix.inv_eq_right_inv (woodbury_mse_mul_eq_one hRg Xbar hδ)).symm

private lemma linearEstimatorMse_matrix_decomp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosSemidef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) (W : Matrix n m Complex) :
    let c : Complex := ((δ_S ^ 2 : Real) : Complex)
    let Sigma : Matrix m m Complex := Xbar * R_g * Xbarᴴ + c • 1
    let W0 : Matrix n m Complex := lmmseEstimatorMatrix R_g Xbar δ_S
    (W * Xbar - 1) * R_g * (W * Xbar - 1)ᴴ + c • (W * Wᴴ) =
      (W - W0) * Sigma * (W - W0)ᴴ + (R_g - W0 * Sigma * W0ᴴ) := by
  intro c Sigma W0
  have hSigma_pd : Sigma.PosDef := posDef_obsCov hRg Xbar hδ
  have hSigma_inv_mul : Sigma⁻¹ * Sigma = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma_pd.isUnit)
  have hW0_Sigma : W0 * Sigma = R_g * Xbarᴴ := by
    change R_g * Xbarᴴ * Sigma⁻¹ * Sigma = R_g * Xbarᴴ
    rw [Matrix.mul_assoc, hSigma_inv_mul, Matrix.mul_one]
  have hSigma_W0H : Sigma * W0ᴴ = Xbar * R_g := by
    have h1 := congrArg Matrix.conjTranspose hW0_Sigma
    simpa [Matrix.conjTranspose_mul, hSigma_pd.isHermitian.eq, hRg.isHermitian.eq] using h1
  have hLHS :
      (W * Xbar - 1) * R_g * (W * Xbar - 1)ᴴ + c • (W * Wᴴ) =
        W * Sigma * Wᴴ - W * (Xbar * R_g) - (R_g * Xbarᴴ) * Wᴴ + R_g := by
    simp only [Sigma, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  have hRHS :
      (W - W0) * Sigma * (W - W0)ᴴ + (R_g - W0 * Sigma * W0ᴴ) =
        W * Sigma * Wᴴ - W * (Sigma * W0ᴴ) - (W0 * Sigma) * Wᴴ + R_g := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hLHS, hRHS, hW0_Sigma, hSigma_W0H]

/-- Completing-the-square decomposition for the linear estimator MSE around the Bayesian LMMSE
estimator `lmmseEstimatorMatrix R_g Xbar δ_S`. -/
theorem linearEstimatorMse_eq_lmmse_add {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosSemidef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) (W : Matrix n m Complex) :
    linearEstimatorMse R_g Xbar δ_S W =
      linearEstimatorMse R_g Xbar δ_S (lmmseEstimatorMatrix R_g Xbar δ_S) +
        Complex.re (((W - lmmseEstimatorMatrix R_g Xbar δ_S) *
          (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1) *
          (W - lmmseEstimatorMatrix R_g Xbar δ_S)ᴴ).trace) := by
  let W0 := lmmseEstimatorMatrix R_g Xbar δ_S
  have hW :
      linearEstimatorMse R_g Xbar δ_S W =
        Complex.re (((W - W0) *
          (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1) * (W - W0)ᴴ).trace) +
          Complex.re ((R_g - W0 *
            (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1) * W0ᴴ).trace) := by
    rw [linearEstimatorMse, linearEstimatorMse_matrix_decomp hRg Xbar hδ W,
      Matrix.trace_add, Complex.add_re]
  have hW0 :
      linearEstimatorMse R_g Xbar δ_S W0 =
        Complex.re ((R_g - W0 *
          (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1) * W0ᴴ).trace) := by
    rw [linearEstimatorMse, linearEstimatorMse_matrix_decomp hRg Xbar hδ W0]
    simp [W0]
  rw [hW, hW0, add_comm]

private lemma re_trace_posSemidef_nonneg {n : Type*} [Fintype n]
    {A : Matrix n n Complex} (hA : A.PosSemidef) : 0 ≤ Complex.re A.trace :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

private lemma re_trace_obsCov_conj_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {R_g : Matrix n n Complex} (hRg : R_g.PosSemidef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) (Δ : Matrix n m Complex) :
    Complex.re ((Δ * (Xbar * R_g * Xbarᴴ +
      ((δ_S ^ 2 : Real) : Complex) • 1) * Δᴴ).trace) = 0 ↔ Δ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hdecomp :
      (Δ * (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1) * Δᴴ).trace =
        ((Δ * Xbar) * R_g * (Δ * Xbar)ᴴ).trace +
          ((δ_S ^ 2 : Real) : Complex) * (Δ * Δᴴ).trace := by
    have hmat :
        Δ * (Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • 1) * Δᴴ =
          (Δ * Xbar) * R_g * (Δ * Xbar)ᴴ +
            ((δ_S ^ 2 : Real) : Complex) • (Δ * Δᴴ) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmat, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have h1 : 0 ≤ Complex.re (((Δ * Xbar) * R_g * (Δ * Xbar)ᴴ).trace) :=
    re_trace_posSemidef_nonneg (hRg.mul_mul_conjTranspose_same (Δ * Xbar))
  have h2 : 0 ≤ Complex.re ((Δ * Δᴴ).trace) :=
    re_trace_posSemidef_nonneg (Matrix.posSemidef_self_mul_conjTranspose Δ)
  have hδ2 : 0 < δ_S ^ 2 := sq_pos_of_ne_zero hδ
  have hre :
      Complex.re (((Δ * Xbar) * R_g * (Δ * Xbar)ᴴ).trace) +
        δ_S ^ 2 * Complex.re ((Δ * Δᴴ).trace) = 0 := by
    rw [hdecomp, Complex.add_re, Complex.re_ofReal_mul] at h0
    exact h0
  have hΔΔ_re : Complex.re ((Δ * Δᴴ).trace) = 0 := by nlinarith
  have hΔΔ_im : Complex.im ((Δ * Δᴴ).trace) = 0 := by
    have hh : star (Δ * Δᴴ).trace = (Δ * Δᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    exact Complex.conj_eq_iff_im.mp hh
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (Complex.ext hΔΔ_re hΔΔ_im)

/-- Global MSE optimality of the Bayesian LMMSE estimator over all linear estimators `W`. -/
theorem lmmseEstimator_optimal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosDef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) (W : Matrix n m Complex) :
    linearEstimatorMse R_g Xbar δ_S (lmmseEstimatorMatrix R_g Xbar δ_S) ≤
      linearEstimatorMse R_g Xbar δ_S W := by
  rw [linearEstimatorMse_eq_lmmse_add hRg.posSemidef Xbar hδ W]
  exact le_add_of_nonneg_right (re_trace_posSemidef_nonneg
    ((posDef_obsCov hRg.posSemidef Xbar hδ).posSemidef.mul_mul_conjTranspose_same
      (W - lmmseEstimatorMatrix R_g Xbar δ_S)))

/-- Uniqueness of the MSE-optimal linear estimator: `W` achieves the minimum LMMSE value if
and only if `W = lmmseEstimatorMatrix R_g Xbar δ_S`. -/
theorem lmmseEstimator_optimal_eq_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosDef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) (W : Matrix n m Complex) :
    linearEstimatorMse R_g Xbar δ_S W =
      linearEstimatorMse R_g Xbar δ_S (lmmseEstimatorMatrix R_g Xbar δ_S) ↔
        W = lmmseEstimatorMatrix R_g Xbar δ_S := by
  rw [linearEstimatorMse_eq_lmmse_add hRg.posSemidef Xbar hδ W, add_eq_left,
    re_trace_obsCov_conj_eq_zero_iff hRg.posSemidef Xbar hδ, sub_eq_zero]

/-- Closed-form information-matrix expression for the minimum LMMSE sensing MSE
`Re(Tr((δ_S⁻² X̄ᴴ X̄ + R_g⁻¹)⁻¹))`. -/
theorem linearEstimatorMse_lmmseEstimatorMatrix_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {R_g : Matrix n n Complex} (hRg : R_g.PosDef)
    (Xbar : Matrix m n Complex) {δ_S : Real} (hδ : δ_S ≠ 0) :
    linearEstimatorMse R_g Xbar δ_S (lmmseEstimatorMatrix R_g Xbar δ_S) =
      Complex.re ((((δ_S ^ 2 : Real)⁻¹ : Complex) • (Xbarᴴ * Xbar) + R_g⁻¹)⁻¹.trace) := by
  let Sigma := Xbar * R_g * Xbarᴴ + ((δ_S ^ 2 : Real) : Complex) • (1 : Matrix m m Complex)
  have hSigma_inv : Sigma⁻¹ * Sigma = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det Sigma).mp (posDef_obsCov hRg.posSemidef Xbar hδ).isUnit)
  have hcov :
      R_g - lmmseEstimatorMatrix R_g Xbar δ_S * Sigma * (lmmseEstimatorMatrix R_g Xbar δ_S)ᴴ =
        R_g - R_g * Xbarᴴ * Sigma⁻¹ * Xbar * R_g := by
    have hSigma_herm : Sigma.IsHermitian := (posDef_obsCov hRg.posSemidef Xbar hδ).isHermitian
    have hW0H : (R_g * Xbarᴴ * Sigma⁻¹)ᴴ = Sigma⁻¹ * Xbar * R_g := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_nonsing_inv, hSigma_herm.eq, hRg.isHermitian.eq,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    change R_g - (R_g * Xbarᴴ * Sigma⁻¹) * Sigma * (R_g * Xbarᴴ * Sigma⁻¹)ᴴ =
      R_g - R_g * Xbarᴴ * Sigma⁻¹ * Xbar * R_g
    rw [hW0H]
    congr 1
    calc R_g * Xbarᴴ * Sigma⁻¹ * Sigma * (Sigma⁻¹ * Xbar * R_g)
        = R_g * Xbarᴴ * (Sigma⁻¹ * Sigma) * (Sigma⁻¹ * Xbar * R_g) := by
          simp only [Matrix.mul_assoc]
      _ = R_g * Xbarᴴ * Sigma⁻¹ * Xbar * R_g := by
          rw [hSigma_inv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hW0_mse :
      linearEstimatorMse R_g Xbar δ_S (lmmseEstimatorMatrix R_g Xbar δ_S) =
        Complex.re ((R_g - lmmseEstimatorMatrix R_g Xbar δ_S * Sigma *
          (lmmseEstimatorMatrix R_g Xbar δ_S)ᴴ).trace) := by
    rw [linearEstimatorMse, linearEstimatorMse_matrix_decomp hRg.posSemidef Xbar hδ
      (lmmseEstimatorMatrix R_g Xbar δ_S)]
    simp [Sigma]
  rw [hW0_mse, hcov, woodbury_mse_identity hRg Xbar hδ]

/-- Normalized per-receive-antenna sensing MSE objective
`Re(Tr((δ_S⁻² R_P + R_{g_T}⁻¹)⁻¹))`. -/
noncomputable def normalizedMse {N_T : Nat}
    (R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) : Real :=
  Complex.re ((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P + R_gT⁻¹)⁻¹.trace)

/-- Definitional expansion of `normalizedMse`. -/
theorem normalizedMse_def {N_T : Nat}
    (R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) :
    normalizedMse R_P R_gT δ_S =
      Complex.re ((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P + R_gT⁻¹)⁻¹.trace) :=
  rfl

/-- Total Kronecker sensing MSE objective
`Re(Tr(((δ_S⁻² R_P + R_{g_T}⁻¹) ⊗ₖ I_{N_R})⁻¹))`. -/
noncomputable def sensingMse (N_R : Nat) {N_T : Nat}
    (R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) : Real :=
  Complex.re ((((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P + R_gT⁻¹) ⊗ₖ
    (1 : Matrix (Fin N_R) (Fin N_R) Complex))⁻¹).trace)

private lemma inv_kronecker_one {n m : Nat} (A : Matrix (Fin n) (Fin n) Complex) :
    (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) Complex))⁻¹ =
      A⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) Complex) := by
  by_cases hm : m = 0
  · subst hm
    ext ⟨_, j⟩ ⟨_, _⟩
    exact j.elim0
  · by_cases hA : IsUnit A
    · refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.mul_kronecker_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
        Matrix.one_mul, Matrix.one_kronecker_one]
    · have hA_not : ¬ IsUnit A.det := fun h ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr h)
      have hAdet : A.det = 0 := by simpa using hA_not
      have hKdet : (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) Complex)).det = 0 := by
        rw [Matrix.det_kronecker, hAdet, Fintype.card_fin, zero_pow hm, zero_mul]
      have hK_not : ¬ IsUnit (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) Complex)).det := by simp [hKdet]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hK_not,
        Matrix.nonsing_inv_apply_not_isUnit _ hA_not, Matrix.zero_kronecker]

/-- Factorization of the total sensing MSE across `N_R` receive antennas as
`N_R * normalizedMse R_P R_gT δ_S`. -/
theorem sensingMse_eq_mul_normalizedMse (N_R : Nat) {N_T : Nat}
    (R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex) (δ_S : Real) :
    sensingMse N_R R_P R_gT δ_S = (N_R : Real) * normalizedMse R_P R_gT δ_S := by
  rw [sensingMse, inv_kronecker_one, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fin, mul_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, normalizedMse]

/-- Strict positivity of the normalized sensing MSE when `0 < N_T`, `R_P` is positive
semidefinite, `R_{g_T}` is positive definite, and `δ_S ≠ 0`. -/
theorem normalizedMse_pos {N_T : Nat} (hNT : 0 < N_T)
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    0 < normalizedMse R_P R_gT δ_S := by
  have h_smul_nonneg : (0 : Complex) ≤ (((δ_S ^ 2 : Real)⁻¹ : Complex)) := by
    rw [← Complex.ofReal_inv]
    exact ofReal_nonneg_complex (inv_pos.mpr (sq_pos_of_ne_zero hδ)).le
  have h_inv_pd : ((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P + R_gT⁻¹)⁻¹).PosDef :=
    Matrix.PosDef.inv (hRgT.inv.posSemidef_add (hRP.smul h_smul_nonneg))
  have : Nonempty (Fin N_T) := ⟨⟨0, hNT⟩⟩
  exact (Complex.pos_iff.mp h_inv_pd.trace_pos).1

/-- Strict positivity of the total Kronecker sensing MSE when `0 < N_R`, `0 < N_T`, `R_P` is
positive semidefinite, `R_{g_T}` is positive definite, and `δ_S ≠ 0`. -/
theorem sensingMse_pos {N_R N_T : Nat} (hNR : 0 < N_R) (hNT : 0 < N_T)
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    0 < sensingMse N_R R_P R_gT δ_S := by
  rw [sensingMse_eq_mul_normalizedMse]
  exact mul_pos (Nat.cast_pos.mpr hNR) (normalizedMse_pos hNT hRP hRgT hδ)

/-- Equivalence between the vectorized LMMSE sensing MSE for `R_g = R_{g_T} ⊗ₖ I_{N_R}` and
`sensingMse N_R R_P R_gT δ_S` when `(X * Xᴴ)ᵀ = R_P`. -/
theorem linearEstimatorMse_lmmse_kronecker_eq_sensingMse {N_T N_R L : Nat}
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hRgT : R_gT.PosDef)
    (X : Matrix (Fin N_T) (Fin L) Complex) (R_P : Matrix (Fin N_T) (Fin N_T) Complex)
    (hX : (X * Xᴴ)ᵀ = R_P) {δ_S : Real} (hδ : δ_S ≠ 0) :
    linearEstimatorMse (R_gT ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex))
      (equivSensingMatrix X N_R) δ_S
      (lmmseEstimatorMatrix (R_gT ⊗ₖ (1 : Matrix (Fin N_R) (Fin N_R) Complex))
        (equivSensingMatrix X N_R) δ_S) =
      sensingMse N_R R_P R_gT δ_S := by
  rw [linearEstimatorMse_lmmseEstimatorMatrix_eq (posDef_kronecker_one hRgT)
    (equivSensingMatrix X N_R) hδ, equivSensingMatrix_conjTranspose_mul_self, hX,
    inv_kronecker_one, ← Matrix.smul_kronecker, ← Matrix.add_kronecker, sensingMse]

end LmmseAndMseObjectives

end Papers.arxiv_2203_06409
