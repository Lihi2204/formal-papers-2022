module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12223.SystemModel

/-!
# Objective Function Upper Bound and Single-Element Decomposition

This file formalizes Sections III-A and III-B of Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
Tiesong Zhao, and Feng Shu, *"Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
Communications"*, arXiv:2203.12223 (v2), under standard Lean axioms.

## Main declarations

* `transmitSNR`, `upperBoundMatrix`, and `covertRateUpperBound`: normalized transmit SNR
  $\rho = P_a / \sigma_b^2$, upper-bound matrix $\mathbf{R} + \rho \mathbf{U}_b$, positivity and
  determinant bounds, and upper-bound rate $f_0(\mathbf{\Theta}, P_a) = \log_2 |\mathbf{R} +
  \rho \mathbf{U}_b|$.
* `bobCovertRate_eq_covertRateUpperBound_sub`, `det_one_add_bobOmegaMatrix_eq_ofReal_re`,
  `im_det_one_add_bobOmegaMatrix_eq_zero`, `bobCovertRate_le_covertRateUpperBound`,
  `bobCovertRate_eq_covertRateUpperBound_of_psi_zero`, and
  `bobCovertRate_eq_covertRateUpperBound_empty`: identity $f(\mathbf{\Theta}, P_a) =
  f_0(\mathbf{\Theta}, P_a) - \log_2 |\mathbf{R}|$, reality of $\det(\mathbf{I}_{N_b} +
  \mathbf{\Omega}_b)$, upper bound $f \le f_0$, and tightness for $\mathbb{Q} = \emptyset$.
* `aliceVec`, `bobVec`, `outerProd`, `mul_diagonal_mul_eq_sum_outerProd`,
  `bobNoiseCov_psiMatrix_eq_one_add_sum`, `upperBoundMatrix_eq_expanded`, and
  `covertRateUpperBound_eq_expanded`: vector extraction, outer-product calculus, and rank-1
  expansion of $\mathbf{R} + \rho \mathbf{U}_b$ and $f_0(\mathbf{\Theta}, P_a)$.
* `remChannel`, `matrixA`, `matrixB`, `matrixC`, `upperBoundMatrix_eq_singleElement`,
  `covertRateUpperBound_eq_singleElement`, `matrixBCoeff`, `matrixB_eq_smul_outerProd`,
  `matrixCVec`, and `matrixC_eq_outerProd`: single-element decomposition isolating $\theta_n$,
  positivity and invertibility of $\mathbf{A}_n$, positive semidefiniteness of $\mathbf{B}_n$,
  and rank-1 factorizations of $\mathbf{B}_n$ and $\mathbf{C}_n$.
* `matrixAPaper`, `matrixCPaper`, `errata_line254_active_cross_term_counterexample`, and
  `errata_line263_passive_noise_omitted_counterexample`: printed formulas for $\mathbf{A}_n$ and
  $\mathbf{C}_n$, singleton agreement for $\mathbb{Q} = \{n\}$, and counterexamples for general
  $\mathbb{Q}$.
* `bobVecNormSq`, `relayTransmitPower_psiMatrix_eq_sum`, `errata_eq5_relay_gram_counterexample`,
  `otherRelayPower`, `otherRelayPower_le_relayTransmitPower`, `otherRelayPower_le_insert`,
  `otherRelayPower_lt_insert`, `relayTransmitPower_eq_add_otherRelayPower`,
  `relayTransmitPower_le_iff_norm_beta_sq_le`, and `errata_eq17_double_count_counterexample`:
  active relay power sum, counterexample to the matrix product order in Eq. (5), single-element
  split, monotonicity under enlarging $\mathbb{Q}$, $|\beta_n|^2$ upper bound, and counterexample
  to the printed power split in Eq. (17).

## Source correspondence

* Section III-A, lines 209–226, Equations (12)–(13): `transmitSNR`, `upperBoundMatrix`,
  `posDef_upperBoundMatrix`, `isHermitian_upperBoundMatrix`, `one_le_re_det_upperBoundMatrix`,
  `re_det_upperBoundMatrix_pos`, `covertRateUpperBound`,
  `det_one_add_bobOmegaMatrix_eq_ofReal_re`, `im_det_one_add_bobOmegaMatrix_eq_zero`,
  `bobCovertRate_eq_covertRateUpperBound_sub`, `bobCovertRate_le_covertRateUpperBound`,
  `bobCovertRate_eq_covertRateUpperBound_of_psi_zero`,
  `bobCovertRate_eq_covertRateUpperBound_empty`.
* Section III-B, lines 227–241, Equation (14): `aliceVec`, `bobVec`, `outerProd`,
  `posSemidef_outerProd_self`, `mul_diagonal_mul_eq_sum_outerProd`,
  `bobNoiseCov_psiMatrix_eq_one_add_sum`, `upperBoundMatrix_eq_expanded`,
  `covertRateUpperBound_eq_expanded`.
* Section III-B, lines 244–269, Equation (15) and unnumbered displays: `remChannel`, `matrixA`,
  `matrixB`, `matrixC`, `upperBoundMatrix_eq_singleElement`,
  `covertRateUpperBound_eq_singleElement`, `matrixA_update_self`, `matrixC_update_self`,
  `posDef_matrixA`, `isHermitian_matrixA`, `isUnit_matrixA`, `isUnit_det_matrixA`,
  `one_le_re_det_matrixA`, `re_det_matrixA_pos`,
  `posSemidef_matrixB`, `isHermitian_matrixB`, `matrixBCoeff`, `matrixB_eq_smul_outerProd`,
  `matrixCVec`, `matrixC_eq_outerProd`, `matrixAPaper`, `matrixCPaper`,
  `matrixAPaper_singleton`, `matrixCPaper_singleton`.
* Section III-B, lines 271–285 and 306–307, Equations (16)–(17) and (20): `bobVecNormSq`,
  `relayTransmitPower_psiMatrix_eq_sum`, `otherRelayPower`,
  `otherRelayPower_le_relayTransmitPower`, `otherRelayPower_le_insert`,
  `otherRelayPower_lt_insert`, `relayTransmitPower_eq_add_otherRelayPower`,
  `relayTransmitPower_le_iff_norm_beta_sq_le`.

## Formalization notes

* Equation (5) (line 154) and Equation (16) (line 273) write $\mathbf{H}_{rb}\mathbf{H}_{rb}^H
  P_a + \sigma_b^2$ inside $\mathbf{\Psi}(\cdots)\mathbf{\Psi}^H$; for $N_b \neq N$ this product
  is non-conformable, and even when $N_b = N$ it disagrees with the column-norm expansion
  $P_a \sum_{n\in\mathbb{Q}} |\psi_n|^2 \|\mathbf{b}_n\|^2 + \sigma_b^2 \sum_{n\in\mathbb{Q}}
  |\psi_n|^2$ in line 275 whenever $\mathbf{H}_{rb}$ has distinct row and column norms
  (`errata_eq5_relay_gram_counterexample`).
* Section III-B, lines 254–258 write $(\sum_{i\in\mathbb{Q},i\neq n}\theta_i\mathbf{b}_i)
  (\sum_{i\in\mathbb{Q},i\neq n}\theta_i^*\mathbf{b}_i^H)$ inside $\mathbf{A}_n$ and
  $\mathbf{b}_n \sum_{i\in\mathbb{Q},i\neq n}\theta_i^*\mathbf{b}_i^H$ inside $\mathbf{C}_n$ for
  $n \in \mathbb{Q}$, introducing spurious cross terms $\theta_i\theta_j^*\mathbf{b}_i
  \mathbf{b}_j^H$ ($i \neq j$) absent from $\mathbf{R}$ whenever $|\mathbb{Q}| \ge 2$
  (`errata_line254_active_cross_term_counterexample`).
* Section III-B, lines 263–266 omit $\sum_{i\in\mathbb{Q}} |\theta_i|^2
  \mathbf{b}_i\mathbf{b}_i^H$ from $\mathbf{A}_n$ when $n \notin \mathbb{Q}$
  (`errata_line263_passive_noise_omitted_counterexample`).
* Equation (17), lines 281–284 sums over all $n \in \mathbb{Q}$ in addition to $+\widetilde{P}_r$
  (and line 279 writes $\mathbf{b}_n$ for $\mathbf{b}_i$ in $\widetilde{P}_r$), double-counting
  $\widetilde{P}_r$ whenever $\widetilde{P}_r > 0$ (`errata_eq17_double_count_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2203_12223

open Matrix Complex
open scoped Matrix ComplexOrder

variable {m k N N_a N_b : ℕ}

/-! ### Normalized Transmit SNR and Covert Rate Upper Bound -/

/-- Normalized transmit signal-to-noise ratio $\rho = P_a / \sigma_b^2$. -/
noncomputable def transmitSNR (P_a σ_b_sq : ℝ) : ℝ := P_a / σ_b_sq
theorem transmitSNR_def (P_a σ_b_sq : ℝ) : transmitSNR P_a σ_b_sq = P_a / σ_b_sq := rfl
@[simp] theorem transmitSNR_zero_left (σ_b_sq : ℝ) : transmitSNR 0 σ_b_sq = 0 := by
  simp [transmitSNR]

/-- $\rho = P_a / \sigma_b^2$ is nonnegative when $P_a \ge 0$ and $\sigma_b^2 > 0$. -/
theorem transmitSNR_nonneg {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) :
    0 ≤ transmitSNR P_a σ_b_sq := div_nonneg hPa hσ.le

/-- $\rho = P_a / \sigma_b^2$ is strictly positive when $P_a > 0$ and $\sigma_b^2 > 0$. -/
theorem transmitSNR_pos {P_a σ_b_sq : ℝ} (hPa : 0 < P_a) (hσ : 0 < σ_b_sq) :
    0 < transmitSNR P_a σ_b_sq := div_pos hPa hσ

/-- Upper-bound covariance matrix $\mathbf{R} + \rho \mathbf{U}_b \in
\mathbb{C}^{N_b \times N_b}$. -/
noncomputable def upperBoundMatrix (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  bobNoiseCov H_rb Ψ + ((transmitSNR P_a σ_b_sq : ℝ) : ℂ) • bobSignalCov H_rb Θ H_ar H_ab

theorem upperBoundMatrix_def (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab = bobNoiseCov H_rb Ψ +
      ((transmitSNR P_a σ_b_sq : ℝ) : ℂ) • bobSignalCov H_rb Θ H_ar H_ab := rfl

private theorem isHermitian_ofReal_smul {r : ℝ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- Decomposition of `upperBoundMatrix` as $\mathbf{I}_{N_b}$ plus a positive semidefinite
perturbation. -/
theorem upperBoundMatrix_eq_one_add (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab = 1 + ((H_rb * Ψ) * (H_rb * Ψ)ᴴ +
      ((transmitSNR P_a σ_b_sq : ℝ) : ℂ) • bobSignalCov H_rb Θ H_ar H_ab) := by
  rw [upperBoundMatrix_def, bobNoiseCov_def, add_assoc]

private theorem posSemidef_upperBoundPerturb {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    ((H_rb * Ψ) * (H_rb * Ψ)ᴴ +
      ((transmitSNR P_a σ_b_sq : ℝ) : ℂ) • bobSignalCov H_rb Θ H_ar H_ab).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose _).add
    ((posSemidef_bobSignalCov H_rb Θ H_ar H_ab).smul (by exact_mod_cast transmitSNR_nonneg hPa hσ))

/-- $\mathbf{R} + \rho \mathbf{U}_b$ is positive definite when $P_a \ge 0$ and $\sigma_b^2 > 0$.
-/
theorem posDef_upperBoundMatrix {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).PosDef := by
  rw [upperBoundMatrix_eq_one_add]
  exact posDef_one_add_posSemidef (posSemidef_upperBoundPerturb hPa hσ H_rb Θ Ψ H_ar H_ab)

/-- The upper-bound matrix $\mathbf{R} + \rho \mathbf{U}_b$ is Hermitian. -/
theorem isHermitian_upperBoundMatrix (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).IsHermitian := by
  rw [upperBoundMatrix_def]
  exact (isHermitian_bobNoiseCov H_rb Ψ).add
    (isHermitian_ofReal_smul (isHermitian_bobSignalCov H_rb Θ H_ar H_ab))

/-- $\mathbf{R} + \rho \mathbf{U}_b$ is invertible when $P_a \ge 0$ and $\sigma_b^2 > 0$. -/
theorem isUnit_upperBoundMatrix {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    IsUnit (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab) :=
  (posDef_upperBoundMatrix hPa hσ H_rb Θ Ψ H_ar H_ab).isUnit

/-- $\det(\mathbf{R} + \rho \mathbf{U}_b)$ is a unit when $P_a \ge 0$ and $\sigma_b^2 > 0$. -/
theorem isUnit_det_upperBoundMatrix {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    IsUnit (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_upperBoundMatrix hPa hσ H_rb Θ Ψ H_ar H_ab)

/-- $1 \le \mathrm{Re}\det(\mathbf{R} + \rho \mathbf{U}_b)$ when $P_a \ge 0$ and
$\sigma_b^2 > 0$. -/
theorem one_le_re_det_upperBoundMatrix {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    1 ≤ (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re := by
  rw [upperBoundMatrix_eq_one_add]
  exact one_le_re_det_one_add_posSemidef (posSemidef_upperBoundPerturb hPa hσ H_rb Θ Ψ H_ar H_ab)

/-- $0 < \mathrm{Re}\det(\mathbf{R} + \rho \mathbf{U}_b)$ when $P_a \ge 0$ and
$\sigma_b^2 > 0$. -/
theorem re_det_upperBoundMatrix_pos {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    0 < (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re :=
  lt_of_lt_of_le zero_lt_one (one_le_re_det_upperBoundMatrix hPa hσ H_rb Θ Ψ H_ar H_ab)

/-- The determinant of $\mathbf{R} + \rho \mathbf{U}_b$ equals its real part coerced to `ℂ`. -/
theorem det_upperBoundMatrix_eq_ofReal_re (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det =
      ((upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re : ℂ) :=
  det_isHermitian_eq_ofReal_re (isHermitian_upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab)

/-- Upper bound on Bob's covert rate:
$f_0(\mathbf{\Theta}, P_a) = \log_2 |\mathbf{R} + \rho \mathbf{U}_b|$. -/
noncomputable def covertRateUpperBound (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : ℝ :=
  Real.logb 2 ((upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re)

theorem covertRateUpperBound_def (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab =
      Real.logb 2 ((upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re) := rfl

/-- $f_0(\mathbf{\Theta}, P_a) \ge 0$ whenever $P_a \ge 0$ and $\sigma_b^2 > 0$. -/
theorem covertRateUpperBound_nonneg {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    0 ≤ covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab :=
  Real.logb_nonneg one_lt_two (one_le_re_det_upperBoundMatrix hPa hσ H_rb Θ Ψ H_ar H_ab)

/-- Factorization $(\mathbf{I}_{N_b} + \mathbf{\Omega}_b)\mathbf{R} = \mathbf{R} + \rho
\mathbf{U}_b$. -/
theorem one_add_bobOmegaMatrix_mul_bobNoiseCov (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab) * bobNoiseCov H_rb Ψ =
      upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab := by
  rw [add_mul, one_mul, bobOmegaMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_bobNoiseCov H_rb Ψ), Matrix.mul_one,
    upperBoundMatrix_def, transmitSNR_def]

/-- The determinant of $\mathbf{I}_{N_b} + \mathbf{\Omega}_b$ is real for any real $P_a$ and
$\sigma_b^2$, so taking `.det.re` in `bobCovertRate` is lossless. -/
theorem det_one_add_bobOmegaMatrix_eq_ofReal_re (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det =
      (((1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re : ℝ) : ℂ) := by
  have hmul := congrArg Matrix.det
    (one_add_bobOmegaMatrix_mul_bobNoiseCov P_a σ_b_sq H_rb Θ Ψ H_ar H_ab)
  rw [Matrix.det_mul, det_upperBoundMatrix_eq_ofReal_re, det_bobNoiseCov_eq_ofReal_re] at hmul
  have hrpos : 0 < (bobNoiseCov H_rb Ψ).det.re := re_det_bobNoiseCov_pos H_rb Ψ
  have hdet : (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det =
      (((upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re /
        (bobNoiseCov H_rb Ψ).det.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hrpos.ne') hmul
  rw [hdet, Complex.ofReal_re]

/-- The imaginary part of $\det(\mathbf{I}_{N_b} + \mathbf{\Omega}_b)$ is zero for any real
$P_a$ and $\sigma_b^2$. -/
@[simp] theorem im_det_one_add_bobOmegaMatrix_eq_zero (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.im = 0 := by
  rw [det_one_add_bobOmegaMatrix_eq_ofReal_re, Complex.ofReal_im]

/-- Exact log-determinant difference identity:
$f(\mathbf{\Theta}, P_a) = f_0(\mathbf{\Theta}, P_a) - \log_2 |\mathbf{R}|$. -/
theorem bobCovertRate_eq_covertRateUpperBound_sub {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a)
    (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobCovertRate P_a σ_b_sq H_rb Θ Ψ H_ar H_ab =
      covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab -
        Real.logb 2 (bobNoiseCov H_rb Ψ).det.re := by
  have hmul := congrArg Matrix.det
    (one_add_bobOmegaMatrix_mul_bobNoiseCov P_a σ_b_sq H_rb Θ Ψ H_ar H_ab)
  rw [Matrix.det_mul, det_upperBoundMatrix_eq_ofReal_re, det_bobNoiseCov_eq_ofReal_re] at hmul
  have hrpos : 0 < (bobNoiseCov H_rb Ψ).det.re := re_det_bobNoiseCov_pos H_rb Ψ
  have hupos : 0 < (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re :=
    re_det_upperBoundMatrix_pos hPa hσ H_rb Θ Ψ H_ar H_ab
  have hdet : (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det =
      (((upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re /
        (bobNoiseCov H_rb Ψ).det.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hrpos.ne') hmul
  have hre : (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re =
      (upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re / (bobNoiseCov H_rb Ψ).det.re := by
    rw [hdet, Complex.ofReal_re]
  rw [bobCovertRate_def, covertRateUpperBound_def, hre, Real.logb_div hupos.ne' hrpos.ne']

/-- Upper bound $f(\mathbf{\Theta}, P_a) \le f_0(\mathbf{\Theta}, P_a)$. -/
theorem bobCovertRate_le_covertRateUpperBound {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobCovertRate P_a σ_b_sq H_rb Θ Ψ H_ar H_ab ≤
      covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab := by
  rw [bobCovertRate_eq_covertRateUpperBound_sub hPa hσ]
  linarith [logb_re_det_bobNoiseCov_nonneg H_rb Ψ]

/-- Equality $f(\mathbf{\Theta}, P_a) = f_0(\mathbf{\Theta}, P_a)$ when $\mathbf{\Psi} = 0$. -/
theorem bobCovertRate_eq_covertRateUpperBound_of_psi_zero (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {Ψ : Matrix (Fin N) (Fin N) ℂ} (hΨ : Ψ = 0) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobCovertRate P_a σ_b_sq H_rb Θ Ψ H_ar H_ab =
      covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab := by
  subst hΨ
  rw [bobCovertRate_def, covertRateUpperBound_def, bobOmegaMatrix_def, upperBoundMatrix_def,
    bobNoiseCov_zero_right, inv_one, Matrix.mul_one, transmitSNR_def]

/-- Equality $f(\mathbf{\Theta}, P_a) = f_0(\mathbf{\Theta}, P_a)$ for a passive RIS
($\mathbb{Q} = \emptyset$). -/
theorem bobCovertRate_eq_covertRateUpperBound_empty (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobCovertRate P_a σ_b_sq H_rb Θ (psiMatrix ∅ β μ) H_ar H_ab =
      covertRateUpperBound P_a σ_b_sq H_rb Θ (psiMatrix ∅ β μ) H_ar H_ab :=
  bobCovertRate_eq_covertRateUpperBound_of_psi_zero P_a σ_b_sq H_rb Θ (psiMatrix_empty β μ)
    H_ar H_ab

/-! ### Vector Extraction, Outer Products, and Matrix Expansion -/

/-- Conjugate transpose of the $n$-th row of $\mathbf{H}_{ar}$, denoted $\mathbf{a}_n \in
\mathbb{C}^{N_a}$. -/
def aliceVec (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) : Fin N_a → ℂ :=
  fun j ↦ star (H_ar n j)

/-- The $n$-th column vector $\mathbf{b}_n \in \mathbb{C}^{N_b}$ of $\mathbf{H}_{rb}$. -/
def bobVec (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) : Fin N_b → ℂ := fun i ↦ H_rb i n

/-- Complex outer product $\mathbf{u}\mathbf{v}^H \in \mathbb{C}^{m \times k}$. -/
def outerProd (u : Fin m → ℂ) (v : Fin k → ℂ) : Matrix (Fin m) (Fin k) ℂ :=
  Matrix.vecMulVec u (star v)

theorem aliceVec_def (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) :
    aliceVec H_ar n = fun j ↦ star (H_ar n j) := rfl
theorem bobVec_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) :
    bobVec H_rb n = fun i ↦ H_rb i n := rfl
theorem outerProd_def (u : Fin m → ℂ) (v : Fin k → ℂ) :
    outerProd u v = Matrix.vecMulVec u (star v) := rfl
theorem aliceVec_apply (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) (j : Fin N_a) :
    aliceVec H_ar n j = star (H_ar n j) := rfl
theorem star_aliceVec (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) (j : Fin N_a) :
    star (aliceVec H_ar n j) = H_ar n j := star_star (H_ar n j)
theorem bobVec_apply (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) (i : Fin N_b) :
    bobVec H_rb n i = H_rb i n := rfl
@[simp] theorem outerProd_apply (u : Fin m → ℂ) (v : Fin k → ℂ) (i : Fin m) (j : Fin k) :
    outerProd u v i j = u i * star (v j) := rfl
@[simp] theorem outerProd_zero_right (u : Fin m → ℂ) : outerProd u (0 : Fin k → ℂ) = 0 := by
  ext i j; simp
@[simp] theorem conjTranspose_outerProd (u : Fin m → ℂ) (v : Fin k → ℂ) :
    (outerProd u v)ᴴ = outerProd v u := by ext i j; simp [mul_comm]
theorem outerProd_smul_right (c : ℂ) (u : Fin m → ℂ) (v : Fin k → ℂ) :
    outerProd u (c • v) = star c • outerProd u v := by ext i j; simp [mul_left_comm]

theorem outerProd_mul_outerProd {l : ℕ} (u₁ : Fin m → ℂ) (v₁ : Fin k → ℂ) (u₂ : Fin k → ℂ)
    (v₂ : Fin l → ℂ) : outerProd u₁ v₁ * outerProd u₂ v₂ = (star v₁ ⬝ᵥ u₂) • outerProd u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem outerProd_mul_conjTranspose_outerProd {l : ℕ} (u₁ : Fin m → ℂ) (v₁ : Fin k → ℂ)
    (u₂ : Fin l → ℂ) (v₂ : Fin k → ℂ) :
    outerProd u₁ v₁ * (outerProd u₂ v₂)ᴴ = (star v₁ ⬝ᵥ v₂) • outerProd u₁ u₂ := by
  rw [conjTranspose_outerProd, outerProd_mul_outerProd]

theorem outerProd_mul_conjTranspose_matrix {l : ℕ} (u : Fin m → ℂ) (v : Fin k → ℂ)
    (M : Matrix (Fin l) (Fin k) ℂ) : outerProd u v * Mᴴ = outerProd u (M *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private theorem outerProd_self_eq_col_mul_conjTranspose (u : Fin m → ℂ) :
    outerProd u u =
      (Matrix.of fun i (_ : Fin 1) ↦ u i) * (Matrix.of fun i (_ : Fin 1) ↦ u i)ᴴ := by
  ext i j; simp [Matrix.mul_apply]

/-- Any rank-1 outer product $\mathbf{u}\mathbf{u}^H$ is positive semidefinite. -/
theorem posSemidef_outerProd_self (u : Fin m → ℂ) : (outerProd u u).PosSemidef := by
  rw [outerProd_self_eq_col_mul_conjTranspose]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Any rank-1 outer product $\mathbf{u}\mathbf{u}^H$ is Hermitian. -/
theorem isHermitian_outerProd_self (u : Fin m → ℂ) : (outerProd u u).IsHermitian :=
  (posSemidef_outerProd_self u).isHermitian

/-- Outer-product sum $\mathbf{H}_{rb} \mathrm{diag}(\theta) \mathbf{H}_{ar} =
\sum_{n} \theta_n \mathbf{b}_n \mathbf{a}_n^H$. -/
theorem mul_diagonal_mul_eq_sum_outerProd (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (θ : Fin N → ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) :
    H_rb * Matrix.diagonal θ * H_ar =
      ∑ n : Fin N, θ n • outerProd (bobVec H_rb n) (aliceVec H_ar n) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    outerProd_apply, bobVec_apply, star_aliceVec]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private theorem mul_diagonal_mul_conjTranspose_eq_sum_outerProd
    (H : Matrix (Fin m) (Fin N) ℂ) (d : Fin N → ℂ) :
    H * Matrix.diagonal d * Hᴴ = ∑ i : Fin N, d i • outerProd (bobVec H i) (bobVec H i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, outerProd_apply, bobVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Outer-product expansion of $\mathbf{H}_{rb}\mathbf{\Theta}\mathbf{H}_{ar} +
\mathbf{H}_{ab}$. -/
theorem effectiveBobChannel_thetaMatrix_eq (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    effectiveBobChannel H_rb (thetaMatrix Q β μ) H_ar H_ab =
      (∑ n : Fin N, thetaCoeff Q β μ n • outerProd (bobVec H_rb n) (aliceVec H_ar n)) + H_ab := by
  rw [effectiveBobChannel_def, thetaMatrix_def, mul_diagonal_mul_eq_sum_outerProd]

/-- Outer-product expansion $\mathbf{R} = \mathbf{I}_{N_b} + \sum_{i \in \mathbb{Q}}
|\theta_i|^2 \mathbf{b}_i \mathbf{b}_i^H$. -/
theorem bobNoiseCov_psiMatrix_eq_one_add_sum (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) :
    bobNoiseCov H_rb (psiMatrix Q β μ) =
      1 + ∑ i ∈ Q, ((‖thetaCoeff Q β μ i‖ ^ 2 : ℝ) : ℂ) •
        outerProd (bobVec H_rb i) (bobVec H_rb i) := by
  rw [bobNoiseCov_eq, Matrix.mul_assoc H_rb (psiMatrix Q β μ) _,
    psiMatrix_mul_conjTranspose_psiMatrix, mul_diagonal_mul_conjTranspose_eq_sum_outerProd]
  congr 1; simp_rw [ite_smul, zero_smul]
  have hfilt : Finset.univ.filter (fun i ↦ i ∈ Q) = Q := by ext i; simp
  rw [← Finset.sum_filter, hfilt]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [norm_thetaCoeff_of_mem β μ hi]

/-- Equivalent $\theta_i \theta_i^*$ outer-product expansion of Bob's noise covariance matrix. -/
theorem bobNoiseCov_psiMatrix_eq_one_add_sum_mul_star (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) :
    bobNoiseCov H_rb (psiMatrix Q β μ) =
      1 + ∑ i ∈ Q, (thetaCoeff Q β μ i * star (thetaCoeff Q β μ i)) •
        outerProd (bobVec H_rb i) (bobVec H_rb i) := by
  rw [bobNoiseCov_psiMatrix_eq_one_add_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [thetaCoeff_mul_star_thetaCoeff]

private theorem add_mul_conjTranspose_add {A B : Matrix (Fin N_b) (Fin N_a) ℂ} :
    (A + B) * (A + B)ᴴ = A * Aᴴ + B * Bᴴ + (B * Aᴴ + A * Bᴴ) := by
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel

private theorem sum_smul_mul_conjTranspose_sum_smul {E : Fin N → Matrix (Fin N_b) (Fin N_a) ℂ}
    (θ : Fin N → ℂ) :
    (∑ i : Fin N, θ i • E i) * (∑ j : Fin N, θ j • E j)ᴴ =
      (∑ i : Fin N, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • (E i * (E i)ᴴ)) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (θ i * star (θ j)) • (E i * (E j)ᴴ) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (θ i * star (θ j)) • (E i * (E j)ᴴ) =
      (∑ i : Fin N, (θ i * star (θ i)) • (E i * (E i)ᴴ)) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (θ i * star (θ j)) • (E i * (E j)ᴴ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase Finset.univ
      (fun j ↦ (θ i * star (θ j)) • (E i * (E j)ᴴ)) (Finset.mem_univ i)).symm
  rw [hsum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Full rank-1 outer-product expansion of $\mathbf{R} + \rho \mathbf{U}_b$. -/
theorem upperBoundMatrix_eq_expanded (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    let ρ := transmitSNR P_a σ_b_sq
    let θ := thetaCoeff Q β μ
    let E := fun i ↦ outerProd (bobVec H_rb i) (aliceVec H_ar i)
    upperBoundMatrix P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab =
      1 + (∑ i ∈ Q, (θ i * star (θ i)) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
        (ρ : ℂ) • (∑ i : Fin N, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • (E i * (E i)ᴴ)) +
        (ρ : ℂ) • (H_ab * H_abᴴ) +
        (ρ : ℂ) • (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (θ i * star (θ j)) • (E i * (E j)ᴴ)) +
        (ρ : ℂ) • ∑ i : Fin N, (star (θ i) • (H_ab * (E i)ᴴ) + θ i • (E i * H_abᴴ)) := by
  dsimp only
  rw [upperBoundMatrix_def, bobNoiseCov_psiMatrix_eq_one_add_sum_mul_star, bobSignalCov_def,
    effectiveBobChannel_thetaMatrix_eq, add_mul_conjTranspose_add,
    sum_smul_mul_conjTranspose_sum_smul]
  have hcross : H_ab * (∑ i : Fin N, thetaCoeff Q β μ i •
      outerProd (bobVec H_rb i) (aliceVec H_ar i))ᴴ +
      (∑ i : Fin N, thetaCoeff Q β μ i • outerProd (bobVec H_rb i) (aliceVec H_ar i)) * H_abᴴ =
      ∑ i : Fin N,
        (star (thetaCoeff Q β μ i) • (H_ab * (outerProd (bobVec H_rb i) (aliceVec H_ar i))ᴴ) +
          thetaCoeff Q β μ i • (outerProd (bobVec H_rb i) (aliceVec H_ar i) * H_abᴴ)) := by
    rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcross]; simp only [smul_add]; abel

/-- Full rank-1 outer-product expansion of $f_0(\mathbf{\Theta}, P_a)$. -/
theorem covertRateUpperBound_eq_expanded (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    let ρ := transmitSNR P_a σ_b_sq
    let θ := thetaCoeff Q β μ
    let E := fun i ↦ outerProd (bobVec H_rb i) (aliceVec H_ar i)
    covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab =
      Real.logb 2
        ((1 + (∑ i ∈ Q, (θ i * star (θ i)) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
          (ρ : ℂ) • (∑ i : Fin N, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • (E i * (E i)ᴴ)) +
          (ρ : ℂ) • (H_ab * H_abᴴ) +
          (ρ : ℂ) • (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (θ i * star (θ j)) • (E i * (E j)ᴴ)) +
          (ρ : ℂ) • ∑ i : Fin N,
            (star (θ i) • (H_ab * (E i)ᴴ) + θ i • (E i * H_abᴴ))).det.re) := by
  dsimp only; rw [covertRateUpperBound_def, upperBoundMatrix_eq_expanded]

/-! ### Single-Element Matrix Decomposition and Printed Formula Counterexamples -/

/-- Remaining effective Alice-to-Bob channel excluding the $n$-th HR-RIS element. -/
def remChannel (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    Matrix (Fin N_b) (Fin N_a) ℂ :=
  (∑ i ∈ Finset.univ.erase n, θ i • outerProd (bobVec H_rb i) (aliceVec H_ar i)) + H_ab

/-- Constant matrix $\mathbf{A}_n$ in the single-element decomposition. -/
noncomputable def matrixA (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  1 + (∑ i ∈ Q.erase n, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
    (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ)

/-- Quadratic matrix $\mathbf{B}_n$ in the single-element decomposition. -/
def matrixB (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  if n ∈ Q then
    (ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
      (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ) + outerProd (bobVec H_rb n) (bobVec H_rb n)
  else
    (ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
      (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ)

/-- Linear coupling matrix $\mathbf{C}_n$ in the single-element decomposition. -/
def matrixC (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    Matrix (Fin N_b) (Fin N_b) ℂ :=
  (ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) * (remChannel H_rb H_ar H_ab θ n)ᴴ)

theorem remChannel_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    remChannel H_rb H_ar H_ab θ n =
      (∑ i ∈ Finset.univ.erase n, θ i • outerProd (bobVec H_rb i) (aliceVec H_ar i)) + H_ab := rfl
theorem matrixA_def (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixA Q ρ H_rb H_ar H_ab θ n =
      1 + (∑ i ∈ Q.erase n, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
        (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ) := rfl
theorem matrixB_def (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) :
    matrixB Q ρ H_rb H_ar n = if n ∈ Q then
      (ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
        (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ) + outerProd (bobVec H_rb n) (bobVec H_rb n)
      else (ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
        (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ) := rfl
theorem matrixC_def (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixC ρ H_rb H_ar H_ab θ n = (ρ : ℂ) •
      (outerProd (bobVec H_rb n) (aliceVec H_ar n) * (remChannel H_rb H_ar H_ab θ n)ᴴ) := rfl

/-- Single-element decomposition of $\mathbf{R} + \rho \mathbf{U}_b$ isolating $\theta_n$. -/
theorem upperBoundMatrix_eq_singleElement (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    upperBoundMatrix P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab =
      matrixA Q (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n +
        ((‖thetaCoeff Q β μ n‖ ^ 2 : ℝ) : ℂ) •
          matrixB Q (transmitSNR P_a σ_b_sq) H_rb H_ar n +
        thetaCoeff Q β μ n •
          matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n +
        star (thetaCoeff Q β μ n) •
          (matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ := by
  have hchan : effectiveBobChannel H_rb (thetaMatrix Q β μ) H_ar H_ab =
      thetaCoeff Q β μ n • outerProd (bobVec H_rb n) (aliceVec H_ar n) +
        remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n := by
    rw [effectiveBobChannel_thetaMatrix_eq, remChannel_def,
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ thetaCoeff Q β μ i • outerProd (bobVec H_rb i) (aliceVec H_ar i))
        (Finset.mem_univ n),
      add_assoc]
  have hsig : bobSignalCov H_rb (thetaMatrix Q β μ) H_ar H_ab =
      remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n *
          (remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ +
        ((‖thetaCoeff Q β μ n‖ ^ 2 : ℝ) : ℂ) •
          (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
            (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ) +
        thetaCoeff Q β μ n • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
          (remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ) +
        star (thetaCoeff Q β μ n) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
          (remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ)ᴴ := by
    rw [bobSignalCov_def, hchan, add_mul_conjTranspose_add]
    have h1 : (thetaCoeff Q β μ n • outerProd (bobVec H_rb n) (aliceVec H_ar n)) *
        (thetaCoeff Q β μ n • outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ =
        ((‖thetaCoeff Q β μ n‖ ^ 2 : ℝ) : ℂ) •
          (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
            (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h2 : remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n *
          (thetaCoeff Q β μ n • outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ +
        (thetaCoeff Q β μ n • outerProd (bobVec H_rb n) (aliceVec H_ar n)) *
          (remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ =
        thetaCoeff Q β μ n • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
          (remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ) +
        star (thetaCoeff Q β μ n) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
          (remChannel H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ)ᴴ := by
      rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, add_comm]
    rw [h1, h2]; abel
  rw [upperBoundMatrix_def, bobNoiseCov_psiMatrix_eq_one_add_sum, hsig, matrixA_def, matrixB_def,
    matrixC_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [smul_add, smul_comm ((transmitSNR P_a σ_b_sq : ℝ) : ℂ)]
  by_cases hn : n ∈ Q
  · simp only [hn, ↓reduceIte, smul_add]
    rw [← Finset.add_sum_erase Q (fun i ↦ ((‖thetaCoeff Q β μ i‖ ^ 2 : ℝ) : ℂ) •
      outerProd (bobVec H_rb i) (bobVec H_rb i)) hn]
    abel
  · simp only [hn, ↓reduceIte, Finset.erase_eq_of_notMem hn]; abel

/-- Single-element decomposition of $f_0(\mathbf{\Theta}, P_a)$ isolating $\theta_n$. -/
theorem covertRateUpperBound_eq_singleElement (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab =
      Real.logb 2
        ((matrixA Q (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n +
          ((‖thetaCoeff Q β μ n‖ ^ 2 : ℝ) : ℂ) •
            matrixB Q (transmitSNR P_a σ_b_sq) H_rb H_ar n +
          thetaCoeff Q β μ n •
            matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n +
          star (thetaCoeff Q β μ n) •
            (matrixC (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n)ᴴ).det.re) := by
  rw [covertRateUpperBound_def, upperBoundMatrix_eq_singleElement]

/-- The remaining channel excludes index $n$ and is invariant under updating $\theta_n$. -/
theorem remChannel_update_self (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    remChannel H_rb H_ar H_ab (Function.update θ n z) n = remChannel H_rb H_ar H_ab θ n := by
  rw [remChannel_def, remChannel_def]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- The matrix $\mathbf{A}_n$ does not depend on $\theta_n$. -/
theorem matrixA_update_self (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    matrixA Q ρ H_rb H_ar H_ab (Function.update θ n z) n =
      matrixA Q ρ H_rb H_ar H_ab θ n := by
  rw [matrixA_def, matrixA_def, remChannel_update_self]; congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- The matrix $\mathbf{C}_n$ does not depend on $\theta_n$. -/
theorem matrixC_update_self (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    matrixC ρ H_rb H_ar H_ab (Function.update θ n z) n = matrixC ρ H_rb H_ar H_ab θ n := by
  rw [matrixC_def, matrixC_def, remChannel_update_self]

private theorem posSemidef_sum_outerProd {s : Finset (Fin N)} {w : Fin N → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (v : Fin N → Fin m → ℂ) :
    (∑ i ∈ s, ((w i : ℝ) : ℂ) • outerProd (v i) (v i)).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert i s his ih =>
      rw [Finset.sum_insert his]
      exact ((posSemidef_outerProd_self (v i)).smul
        (by exact_mod_cast hw i (Finset.mem_insert_self i s))).add
        (ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))

private theorem posSemidef_matrixAPerturb (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    ((∑ i ∈ Q.erase n, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
      (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ)).PosSemidef :=
  (posSemidef_sum_outerProd (w := fun i ↦ ‖θ i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) _).add
    ((Matrix.posSemidef_self_mul_conjTranspose _).smul (by exact_mod_cast hρ))

/-- The matrix $\mathbf{A}_n$ is positive definite whenever $\rho \ge 0$. -/
theorem posDef_matrixA (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    (matrixA Q ρ H_rb H_ar H_ab θ n).PosDef := by
  rw [matrixA_def, add_assoc]
  exact posDef_one_add_posSemidef (posSemidef_matrixAPerturb Q hρ H_rb H_ar H_ab θ n)

/-- The matrix $\mathbf{A}_n$ is Hermitian. -/
theorem isHermitian_matrixA (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) : (matrixA Q ρ H_rb H_ar H_ab θ n).IsHermitian := by
  rw [matrixA_def, add_assoc]
  exact (Matrix.PosDef.one.isHermitian).add
    ((posSemidef_sum_outerProd (w := fun i ↦ ‖θ i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) _).isHermitian.add
      (isHermitian_ofReal_smul (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian))

/-- The matrix $\mathbf{A}_n$ is invertible whenever $\rho \ge 0$. -/
theorem isUnit_matrixA (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    IsUnit (matrixA Q ρ H_rb H_ar H_ab θ n) := (posDef_matrixA Q hρ H_rb H_ar H_ab θ n).isUnit

/-- The determinant of $\mathbf{A}_n$ is a unit whenever $\rho \ge 0$. -/
theorem isUnit_det_matrixA (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    IsUnit (matrixA Q ρ H_rb H_ar H_ab θ n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matrixA Q hρ H_rb H_ar H_ab θ n)

/-- $1 \le \mathrm{Re}\det \mathbf{A}_n$ when $\rho \ge 0$. -/
theorem one_le_re_det_matrixA (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    1 ≤ (matrixA Q ρ H_rb H_ar H_ab θ n).det.re := by
  rw [matrixA_def, add_assoc]
  exact one_le_re_det_one_add_posSemidef (posSemidef_matrixAPerturb Q hρ H_rb H_ar H_ab θ n)

/-- $0 < \mathrm{Re}\det \mathbf{A}_n$ whenever $\rho \ge 0$. -/
theorem re_det_matrixA_pos (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    0 < (matrixA Q ρ H_rb H_ar H_ab θ n).det.re :=
  lt_of_lt_of_le zero_lt_one (one_le_re_det_matrixA Q hρ H_rb H_ar H_ab θ n)

/-- The matrix $\mathbf{B}_n$ is positive semidefinite whenever $\rho \ge 0$. -/
theorem posSemidef_matrixB (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) :
    (matrixB Q ρ H_rb H_ar n).PosSemidef := by
  rw [matrixB_def]
  have h1 : ((ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
      (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose _).smul (by exact_mod_cast hρ)
  split_ifs
  · exact h1.add (posSemidef_outerProd_self (bobVec H_rb n))
  · exact h1

/-- The matrix $\mathbf{B}_n$ is Hermitian. -/
theorem isHermitian_matrixB (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) :
    (matrixB Q ρ H_rb H_ar n).IsHermitian := by
  rw [matrixB_def]
  have h1 : ((ρ : ℂ) • (outerProd (bobVec H_rb n) (aliceVec H_ar n) *
      (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ)).IsHermitian :=
    isHermitian_ofReal_smul (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  split_ifs
  · exact h1.add (isHermitian_outerProd_self (bobVec H_rb n))
  · exact h1

/-- Scalar rank-1 coefficient $\rho \|\mathbf{a}_n\|^2 + \mathbf{1}_{n \in \mathbb{Q}}$ of
$\mathbf{B}_n$. -/
noncomputable def matrixBCoeff (Q : Finset (Fin N)) (ρ : ℝ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (n : Fin N) : ℝ := ρ * (∑ j : Fin N_a, ‖aliceVec H_ar n j‖ ^ 2) + if n ∈ Q then 1 else 0

theorem matrixBCoeff_def (Q : Finset (Fin N)) (ρ : ℝ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (n : Fin N) : matrixBCoeff Q ρ H_ar n =
      ρ * (∑ j : Fin N_a, ‖aliceVec H_ar n j‖ ^ 2) + if n ∈ Q then 1 else 0 := rfl

theorem matrixBCoeff_nonneg (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) : 0 ≤ matrixBCoeff Q ρ H_ar n := by
  rw [matrixBCoeff_def]
  refine add_nonneg (mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_
  split_ifs <;> norm_num

/-- Rank-1 factorization $\mathbf{B}_n = (\rho \|\mathbf{a}_n\|^2 + \mathbf{1}_{n \in \mathbb{Q}})
\mathbf{b}_n \mathbf{b}_n^H$. -/
theorem matrixB_eq_smul_outerProd (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) :
    matrixB Q ρ H_rb H_ar n =
      ((matrixBCoeff Q ρ H_ar n : ℝ) : ℂ) • outerProd (bobVec H_rb n) (bobVec H_rb n) := by
  have hprod : outerProd (bobVec H_rb n) (aliceVec H_ar n) *
      (outerProd (bobVec H_rb n) (aliceVec H_ar n))ᴴ =
      ((∑ j : Fin N_a, ‖aliceVec H_ar n j‖ ^ 2 : ℝ) : ℂ) •
        outerProd (bobVec H_rb n) (bobVec H_rb n) := by
    rw [outerProd_mul_conjTranspose_outerProd]; congr 1
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, RCLike.star_def, Complex.mul_conj']
  rw [matrixB_def, matrixBCoeff_def, hprod, smul_smul]
  split_ifs with hn
  · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, add_smul, one_smul]
  · simp only [add_zero, Complex.ofReal_mul]

/-- Right factor vector $\mathbf{c}_n \in \mathbb{C}^{N_b}$ such that
$\mathbf{C}_n = \mathbf{b}_n \mathbf{c}_n^H$. -/
def matrixCVec (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) : Fin N_b → ℂ :=
  (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n *ᵥ aliceVec H_ar n)

theorem matrixCVec_def (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixCVec ρ H_rb H_ar H_ab θ n =
      (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n *ᵥ aliceVec H_ar n) := rfl

theorem matrixCVec_update_self (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    matrixCVec ρ H_rb H_ar H_ab (Function.update θ n z) n =
      matrixCVec ρ H_rb H_ar H_ab θ n := by
  rw [matrixCVec_def, matrixCVec_def, remChannel_update_self]

/-- Rank-1 factorization $\mathbf{C}_n = \mathbf{b}_n \mathbf{c}_n^H$. -/
theorem matrixC_eq_outerProd (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixC ρ H_rb H_ar H_ab θ n =
      outerProd (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n) := by
  rw [matrixC_def, outerProd_mul_conjTranspose_matrix, matrixCVec_def, outerProd_smul_right,
    Complex.star_def, Complex.conj_ofReal]

/-- Printed formula for $\mathbf{A}_n$ in the source paper. -/
def matrixAPaper (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  if n ∈ Q then
    1 + outerProd (∑ i ∈ Q.erase n, θ i • bobVec H_rb i)
          (∑ i ∈ Q.erase n, θ i • bobVec H_rb i) +
      (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ)
  else 1 + (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ)

/-- Printed formula for $\mathbf{C}_n$ in the source paper. -/
def matrixCPaper (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  if n ∈ Q then
    outerProd (bobVec H_rb n) (∑ i ∈ Q.erase n, θ i • bobVec H_rb i) + matrixC ρ H_rb H_ar H_ab θ n
  else matrixC ρ H_rb H_ar H_ab θ n

theorem matrixAPaper_def (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixAPaper Q ρ H_rb H_ar H_ab θ n = if n ∈ Q then
      1 + outerProd (∑ i ∈ Q.erase n, θ i • bobVec H_rb i)
            (∑ i ∈ Q.erase n, θ i • bobVec H_rb i) +
        (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ)
      else 1 + (ρ : ℂ) • (remChannel H_rb H_ar H_ab θ n * (remChannel H_rb H_ar H_ab θ n)ᴴ) := rfl

theorem matrixCPaper_def (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixCPaper Q ρ H_rb H_ar H_ab θ n = if n ∈ Q then
        outerProd (bobVec H_rb n) (∑ i ∈ Q.erase n, θ i • bobVec H_rb i) +
          matrixC ρ H_rb H_ar H_ab θ n
      else matrixC ρ H_rb H_ar H_ab θ n := rfl

/-- When $\mathbb{Q} = \{n\}$ ($K = 1$, $n \in \mathbb{Q}$), `matrixAPaper` equals `matrixA`. -/
theorem matrixAPaper_singleton (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixAPaper {n} ρ H_rb H_ar H_ab θ n = matrixA {n} ρ H_rb H_ar H_ab θ n := by
  rw [matrixAPaper_def, matrixA_def]; simp [Finset.erase_singleton]

/-- When $\mathbb{Q} = \{n\}$ ($K = 1$, $n \in \mathbb{Q}$), `matrixCPaper` equals `matrixC`. -/
theorem matrixCPaper_singleton (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) (n : Fin N) :
    matrixCPaper {n} ρ H_rb H_ar H_ab θ n = matrixC ρ H_rb H_ar H_ab θ n := by
  rw [matrixCPaper_def]; simp [Finset.erase_singleton]

/-- For $\mathbb{Q} = \{n\}$, the printed formulas satisfy the single-element decomposition. -/
theorem upperBoundMatrix_eq_singleElement_paper_singleton (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    upperBoundMatrix P_a σ_b_sq H_rb (thetaMatrix {n} β μ) (psiMatrix {n} β μ) H_ar H_ab =
      matrixAPaper {n} (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff {n} β μ) n +
        ((‖thetaCoeff {n} β μ n‖ ^ 2 : ℝ) : ℂ) •
          matrixB {n} (transmitSNR P_a σ_b_sq) H_rb H_ar n +
        thetaCoeff {n} β μ n •
          matrixCPaper {n} (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff {n} β μ) n +
        star (thetaCoeff {n} β μ n) •
          (matrixCPaper {n} (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff {n} β μ) n)ᴴ := by
  rw [matrixAPaper_singleton, matrixCPaper_singleton, upperBoundMatrix_eq_singleElement]

private theorem logb_two_ne_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.logb 2 a ≠ Real.logb 2 b :=
  ((Real.strictMonoOn_logb one_lt_two) ha (ha.trans hab) hab).ne

private theorem matrix_fin_one_ne_of_re {A B : Matrix (Fin 1) (Fin 1) ℂ}
    (h : (A 0 0).re ≠ (B 0 0).re) : A ≠ B := fun hAB ↦ h (by rw [hAB])

/-- Counterexample showing that for $n \in \mathbb{Q}$ with $|\mathbb{Q}| \ge 2$, the printed
single-element decomposition (lines 254–258) differs from $\mathbf{R} + \rho \mathbf{U}_b$ because
of spurious active cross terms. -/
theorem errata_line254_active_cross_term_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 1) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 1) ℂ) (H_ab : Matrix (Fin 1) (Fin 1) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧ n ∈ Q ∧
      let ρ := transmitSNR P_a σ_b_sq
      let θ := thetaCoeff Q β μ
      let Θ := thetaMatrix Q β μ
      let Ψ := psiMatrix Q β μ
      let paperRHS := matrixAPaper Q ρ H_rb H_ar H_ab θ n +
        ((‖θ n‖ ^ 2 : ℝ) : ℂ) • matrixB Q ρ H_rb H_ar n +
        θ n • matrixCPaper Q ρ H_rb H_ar H_ab θ n +
        star (θ n) • (matrixCPaper Q ρ H_rb H_ar H_ab θ n)ᴴ
      upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab ≠ paperRHS ∧
      covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab ≠ Real.logb 2 paperRHS.det.re := by
  let H12 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H21 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H11 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨Finset.univ, 1, 1, H12, H21, H11, β0, μ0, 0,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hasUnitPassiveModulus_univ _, Finset.mem_univ 0, ?_⟩
  dsimp only
  have hup : upperBoundMatrix 1 1 H12 (thetaMatrix Finset.univ β0 μ0)
      (psiMatrix Finset.univ β0 μ0) H21 H11 = Matrix.of fun _ _ ↦ 12 := by
    rw [upperBoundMatrix_def, bobNoiseCov_psiMatrix_eq_one_add_sum, bobSignalCov_def,
      effectiveBobChannel_thetaMatrix_eq, transmitSNR_def]
    ext i j; fin_cases i; fin_cases j
    simp [bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0, Matrix.mul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hpaper : matrixAPaper Finset.univ (transmitSNR 1 1) H12 H21 H11
        (thetaCoeff Finset.univ β0 μ0) 0 +
      ((‖thetaCoeff Finset.univ β0 μ0 0‖ ^ 2 : ℝ) : ℂ) •
        matrixB Finset.univ (transmitSNR 1 1) H12 H21 0 +
      thetaCoeff Finset.univ β0 μ0 0 • matrixCPaper Finset.univ (transmitSNR 1 1) H12 H21 H11
        (thetaCoeff Finset.univ β0 μ0) 0 +
      star (thetaCoeff Finset.univ β0 μ0 0) • (matrixCPaper Finset.univ (transmitSNR 1 1)
        H12 H21 H11 (thetaCoeff Finset.univ β0 μ0) 0)ᴴ = Matrix.of fun _ _ ↦ 14 := by
    rw [matrixAPaper_def, matrixB_def, matrixCPaper_def, matrixC_def, remChannel_def,
      transmitSNR_def]
    ext i j; fin_cases i; fin_cases j
    simp [bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0, Matrix.mul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hup, hpaper]; exact matrix_fin_one_ne_of_re (by norm_num)
  · rw [covertRateUpperBound_def, hup, hpaper]
    simp only [Matrix.det_fin_one, Matrix.of_apply, Complex.re_ofNat]
    exact logb_two_ne_of_lt (by norm_num) (by norm_num)

/-- Counterexample showing that for $n \notin \mathbb{Q}$, the printed single-element
decomposition (lines 263–266) differs from $\mathbf{R} + \rho \mathbf{U}_b$ because it omits the
active noise contribution $|\theta_i|^2 \mathbf{b}_i \mathbf{b}_i^H$ ($i \in \mathbb{Q}$) from
$\mathbf{R}$. -/
theorem errata_line263_passive_noise_omitted_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 1) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 1) ℂ) (H_ab : Matrix (Fin 1) (Fin 1) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧ n ∉ Q ∧
      let ρ := transmitSNR P_a σ_b_sq
      let θ := thetaCoeff Q β μ
      let Θ := thetaMatrix Q β μ
      let Ψ := psiMatrix Q β μ
      let paperRHS := matrixAPaper Q ρ H_rb H_ar H_ab θ n +
        ((‖θ n‖ ^ 2 : ℝ) : ℂ) • matrixB Q ρ H_rb H_ar n +
        θ n • matrixCPaper Q ρ H_rb H_ar H_ab θ n +
        star (θ n) • (matrixCPaper Q ρ H_rb H_ar H_ab θ n)ᴴ
      upperBoundMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab ≠ paperRHS ∧
      covertRateUpperBound P_a σ_b_sq H_rb Θ Ψ H_ar H_ab ≠ Real.logb 2 paperRHS.det.re := by
  let H12 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H21 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H11 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨{0}, 1, 1, H12, H21, H11, β0, μ0, 1,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one), by simp, ?_⟩
  dsimp only
  have hup : upperBoundMatrix 1 1 H12 (thetaMatrix {0} β0 μ0)
      (psiMatrix {0} β0 μ0) H21 H11 = Matrix.of fun _ _ ↦ 11 := by
    rw [upperBoundMatrix_def, bobNoiseCov_psiMatrix_eq_one_add_sum, bobSignalCov_def,
      effectiveBobChannel_thetaMatrix_eq, transmitSNR_def]
    ext i j; fin_cases i; fin_cases j
    simp [bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0, Matrix.mul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hpaper : matrixAPaper {0} (transmitSNR 1 1) H12 H21 H11 (thetaCoeff {0} β0 μ0) 1 +
      ((‖thetaCoeff {0} β0 μ0 1‖ ^ 2 : ℝ) : ℂ) •
        matrixB {0} (transmitSNR 1 1) H12 H21 1 +
      thetaCoeff {0} β0 μ0 1 •
        matrixCPaper {0} (transmitSNR 1 1) H12 H21 H11 (thetaCoeff {0} β0 μ0) 1 +
      star (thetaCoeff {0} β0 μ0 1) • (matrixCPaper {0} (transmitSNR 1 1) H12 H21 H11
        (thetaCoeff {0} β0 μ0) 1)ᴴ = Matrix.of fun _ _ ↦ 10 := by
    rw [matrixAPaper_def, matrixB_def, matrixCPaper_def, matrixC_def, remChannel_def,
      transmitSNR_def]
    ext i j; fin_cases i; fin_cases j
    simp [bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0, Matrix.mul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hup, hpaper]; exact matrix_fin_one_ne_of_re (by norm_num)
  · rw [covertRateUpperBound_def, hup, hpaper]
    simp only [Matrix.det_fin_one, Matrix.of_apply, Complex.re_ofNat]
    exact (logb_two_ne_of_lt (by norm_num) (by norm_num)).symm

/-! ### Active Relay Transmit Power Expansion and Single-Element Split -/

/-- Squared Euclidean norm $\|\mathbf{b}_n\|^2 = \sum_{i} |(\mathbf{H}_{rb})_{i,n}|^2$ of the
$n$-th column of $\mathbf{H}_{rb}$. -/
noncomputable def bobVecNormSq (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) : ℝ :=
  ∑ i : Fin N_b, ‖H_rb i n‖ ^ 2
theorem bobVecNormSq_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) :
    bobVecNormSq H_rb n = ∑ i : Fin N_b, ‖H_rb i n‖ ^ 2 := rfl
theorem bobVecNormSq_nonneg (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) :
    0 ≤ bobVecNormSq H_rb n := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem conjTranspose_mul_self_diag (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (n : Fin N) :
    (H_rbᴴ * H_rb) n n = ((bobVecNormSq H_rb n : ℝ) : ℂ) := by
  rw [bobVecNormSq_def, Complex.ofReal_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, RCLike.star_def, Complex.mul_conj']

/-- Active relay transmit power expanded into split sums over $\psi_n$. -/
theorem relayTransmitPower_psiMatrix_eq_psi_split_sum (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) =
      P_a * (∑ n ∈ Q, ‖psiCoeff Q β μ n‖ ^ 2 * bobVecNormSq H_rb n) +
        σ_b_sq * (∑ n ∈ Q, ‖psiCoeff Q β μ n‖ ^ 2) := by
  let M : Matrix (Fin N) (Fin N) ℂ :=
    (P_a : ℂ) • (H_rbᴴ * H_rb) + (σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hcomm : (psiMatrix Q β μ)ᴴ * psiMatrix Q β μ = psiMatrix Q β μ * (psiMatrix Q β μ)ᴴ := by
    rw [psiMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
  have htr : Matrix.trace (psiMatrix Q β μ * M * (psiMatrix Q β μ)ᴴ) =
      ((P_a * (∑ n ∈ Q, ‖psiCoeff Q β μ n‖ ^ 2 * bobVecNormSq H_rb n) +
        σ_b_sq * (∑ n ∈ Q, ‖psiCoeff Q β μ n‖ ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm (psiMatrix Q β μ * M) (psiMatrix Q β μ)ᴴ, ← Matrix.mul_assoc,
      hcomm, psiMatrix_mul_conjTranspose_psiMatrix]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    simp_rw [ite_mul, zero_mul]
    have hfilt : Finset.univ.filter (fun n ↦ n ∈ Q) = Q := by ext n; simp
    rw [← Finset.sum_filter, hfilt]
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, conjTranspose_mul_self_diag, norm_psiCoeff_of_mem β μ hn]
    ring
  rw [relayTransmitPower_def, htr, Complex.ofReal_re]

/-- Active relay transmit power $P_r = \sum_{n \in \mathbb{Q}} |\beta_n|^2
(P_a \|\mathbf{b}_n\|^2 + \sigma_b^2)$. -/
theorem relayTransmitPower_psiMatrix_eq_sum (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) =
      ∑ n ∈ Q, ‖β n‖ ^ 2 * (P_a * bobVecNormSq H_rb n + σ_b_sq) := by
  rw [relayTransmitPower_psiMatrix_eq_psi_split_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [norm_psiCoeff_of_mem β μ hn]; ring

/-- Counterexample showing that even when $N_b = N$ so $\mathbf{H}_{rb}\mathbf{H}_{rb}^H$ has
the same dimension as $\mathbf{\Psi}$, the printed product order in Equation (5) (line 154) and
Equation (16) (line 273) differs from the column-norm expansion in line 275 whenever
$\mathbf{H}_{rb}$ has unequal row and column norms. -/
theorem errata_eq5_relay_gram_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 2) (Fin 2) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧
      let Ψ := psiMatrix Q β μ
      (Matrix.trace (Ψ * ((P_a : ℂ) • (H_rb * H_rbᴴ) +
        (σ_b_sq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Ψᴴ)).re ≠
        ∑ n ∈ Q, ‖β n‖ ^ 2 * (P_a * bobVecNormSq H_rb n + σ_b_sq) := by
  let H22 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨{0}, 1, 1, H22, β0, μ0, by simp [activeCount_def], by simp [activeCount_def],
    zero_lt_one, zero_lt_one, hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one), ?_⟩
  dsimp only
  simp [psiMatrix_def, psiCoeff_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.one_apply, bobVecNormSq_def, H22, β0, μ0, Fin.sum_univ_two]

/-- Relay transmit power $\widetilde{P}_{r,n}$ contributed by active elements $i \in \mathbb{Q}
\setminus \{n\}$. -/
noncomputable def otherRelayPower (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) : ℝ :=
  ∑ i ∈ Q.erase n, ‖β i‖ ^ 2 * (P_a * bobVecNormSq H_rb i + σ_b_sq)
theorem otherRelayPower_def (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) :
    otherRelayPower Q P_a σ_b_sq H_rb β n =
      ∑ i ∈ Q.erase n, ‖β i‖ ^ 2 * (P_a * bobVecNormSq H_rb i + σ_b_sq) := rfl

theorem otherRelayPower_nonneg (Q : Finset (Fin N)) {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a)
    (hσ : 0 ≤ σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) :
    0 ≤ otherRelayPower Q P_a σ_b_sq H_rb β n := by
  rw [otherRelayPower_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hPa (bobVecNormSq_nonneg H_rb i)) hσ)

theorem otherRelayPower_update_self (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    otherRelayPower Q P_a σ_b_sq H_rb (Function.update β n z) n =
      otherRelayPower Q P_a σ_b_sq H_rb β n := by
  rw [otherRelayPower_def, otherRelayPower_def]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- For every element $n$, the remaining relay power satisfies
$\widetilde{P}_{r,n} \le P_r$. -/
theorem otherRelayPower_le_relayTransmitPower (Q : Finset (Fin N)) {P_a σ_b_sq : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 ≤ σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    otherRelayPower Q P_a σ_b_sq H_rb β n ≤
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) := by
  rw [otherRelayPower_def, relayTransmitPower_psiMatrix_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset n Q) fun i _ _ ↦
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hPa (bobVecNormSq_nonneg H_rb i)) hσ)

/-- Enlarging the active subset $\mathbb{Q}$ by inserting an element $m \neq n$ increases
$\widetilde{P}_{r,n}$ monotonically (Remark 1). -/
theorem otherRelayPower_le_insert {Q : Finset (Fin N)} {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a)
    (hσ : 0 ≤ σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {m n : Fin N}
    (hmn : m ≠ n) :
    otherRelayPower Q P_a σ_b_sq H_rb β n ≤
      otherRelayPower (insert m Q) P_a σ_b_sq H_rb β n := by
  rw [otherRelayPower_def, otherRelayPower_def, Finset.erase_insert_of_ne hmn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert m (Q.erase n))
    fun i _ _ ↦ mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg hPa (bobVecNormSq_nonneg H_rb i)) hσ)

/-- Enlarging $\mathbb{Q}$ by inserting an active element $m \notin \mathbb{Q}$ ($m \neq n$)
with nonzero gain $\beta_m \neq 0$ strictly increases $\widetilde{P}_{r,n}$ when $\sigma_b^2 > 0$
(Remark 1). -/
theorem otherRelayPower_lt_insert {Q : Finset (Fin N)} {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a)
    (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {m n : Fin N}
    (hm : m ∉ Q) (hmn : m ≠ n) (hβm : β m ≠ 0) :
    otherRelayPower Q P_a σ_b_sq H_rb β n <
      otherRelayPower (insert m Q) P_a σ_b_sq H_rb β n := by
  rw [otherRelayPower_def, otherRelayPower_def, Finset.erase_insert_of_ne hmn]
  have hm_erase : m ∉ Q.erase n := fun h ↦ hm (Finset.erase_subset n Q h)
  rw [Finset.sum_insert hm_erase]
  have hterm : 0 < ‖β m‖ ^ 2 * (P_a * bobVecNormSq H_rb m + σ_b_sq) := by
    have hnorm : 0 < ‖β m‖ := norm_pos_iff.mpr hβm
    have hden : 0 < P_a * bobVecNormSq H_rb m + σ_b_sq :=
      add_pos_of_nonneg_of_pos (mul_nonneg hPa (bobVecNormSq_nonneg H_rb m)) hσ
    exact mul_pos (sq_pos_of_pos hnorm) hden
  linarith

/-- Single-element split $P_r = |\beta_n|^2 (P_a \|\mathbf{b}_n\|^2 + \sigma_b^2) +
\widetilde{P}_{r,n}$ for $n \in \mathbb{Q}$. -/
theorem relayTransmitPower_eq_add_otherRelayPower (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) {n : Fin N}
    (hn : n ∈ Q) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) =
      ‖β n‖ ^ 2 * (P_a * bobVecNormSq H_rb n + σ_b_sq) +
        otherRelayPower Q P_a σ_b_sq H_rb β n := by
  rw [relayTransmitPower_psiMatrix_eq_sum, otherRelayPower_def,
    ← Finset.add_sum_erase Q (fun i ↦ ‖β i‖ ^ 2 * (P_a * bobVecNormSq H_rb i + σ_b_sq)) hn]

/-- Equivalence between $P_r \le P_r^{\mathrm{max}}$ and the single-element bound on
$|\beta_n|^2$ for $n \in \mathbb{Q}$. -/
theorem relayTransmitPower_le_iff_norm_beta_sq_le (Q : Finset (Fin N)) {P_a σ_b_sq : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (P_r_max : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) {n : Fin N} (hn : n ∈ Q) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max ↔
      ‖β n‖ ^ 2 ≤ (P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) /
        (σ_b_sq + P_a * bobVecNormSq H_rb n) := by
  have hd : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
    add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
  rw [relayTransmitPower_eq_add_otherRelayPower Q P_a σ_b_sq H_rb β μ hn,
    add_comm (P_a * bobVecNormSq H_rb n) σ_b_sq, ← le_sub_iff_add_le, ← le_div_iff₀ hd]

/-- The printed full-sum expression $\sum_{m \in \mathbb{Q}} |\beta_m|^2 [P_a \|\mathbf{b}_m\|^2
+ \sigma_b^2] + \widetilde{P}_{r,n}$ in Equation (17) equals $P_r + \widetilde{P}_{r,n}$,
double-counting $\widetilde{P}_{r,n}$. -/
theorem eq17_printed_eq_relayTransmitPower_add_otherRelayPower (Q : Finset (Fin N))
    (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) :
    (∑ m ∈ Q, ‖β m‖ ^ 2 * (P_a * bobVecNormSq H_rb m + σ_b_sq)) +
        otherRelayPower Q P_a σ_b_sq H_rb β n =
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) +
        otherRelayPower Q P_a σ_b_sq H_rb β n := by
  rw [relayTransmitPower_psiMatrix_eq_sum]

/-- Counterexample showing that the literal printed power-split formula in Equation (17) (lines
281–284) double-counts $\widetilde{P}_r$ whenever $\widetilde{P}_r > 0$. -/
theorem errata_eq17_double_count_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 1) (Fin 2) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧ n ∈ Q ∧
      0 < otherRelayPower Q P_a σ_b_sq H_rb β n ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≠
        (∑ m ∈ Q, ‖β m‖ ^ 2 * (P_a * bobVecNormSq H_rb m + σ_b_sq)) +
          otherRelayPower Q P_a σ_b_sq H_rb β n := by
  let H12 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨Finset.univ, 1, 1, H12, β0, μ0, 0,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hasUnitPassiveModulus_univ _, Finset.mem_univ 0, ?_, ?_⟩
  · simp [otherRelayPower_def, bobVecNormSq_def, H12, β0]
  · rw [relayTransmitPower_psiMatrix_eq_sum]
    simp [otherRelayPower_def, bobVecNormSq_def, H12, β0]

end Papers.arxiv_2203_12223
