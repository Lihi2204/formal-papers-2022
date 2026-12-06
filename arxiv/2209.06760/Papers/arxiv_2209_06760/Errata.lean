module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.InverterModel
public import Papers.arxiv_2209_06760.KalmanPosterior

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Probability.HasLawExists

/-!
# Source Discrepancy Definitions and Counterexamples (`arXiv:2209.06760v1`)

This module formalizes machine-checked counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) refuting six typographical/mathematical discrepancies in
`arXiv:2209.06760v1`:

1. Missing resistive load factor $R$ in entry $(1, 2)$ of the printed fault-free single-axis state
   matrix $A_h$ (`eqn:cn09j2`, `faultFreeChannelAPaper_ne_faultFreeChannelA`,
   `exists_state_faultFreeMatAPaper_ne_innerIntegratorRate`);
2. Printed gain $k_p^I k_i^I V_{\mathrm{DC}} / (2 L_1)$ in place of
   $k_p^I k_p^V V_{\mathrm{DC}} / (2 L_1)$ in entry $(2, 1)$ of the printed fault-free single-axis
   input matrix $B_h$ (`eqn:cn09j2`, `faultFreeChannelBPaper_ne_faultFreeChannelB`,
   `faultFreeMatBPaper_ne_currentDerivRate_of_vRef_ne_zero`);
3. Swapped state-index ordering $(x_3, x_4)$ in the prose below `eqn:cn09j2` relative to the
   Kronecker block-diagonal state-space realization $I_2 \otimes A_h$ (`swapStatesThreeFour`,
   `faultFreeSwappedStateOrder_ne_kronecker`);
4. Discrete Riccati equation transpose mismatch `paperDAREResidual` (Eq. (13),
   `not_exists_posSemidef_paperDAREResidual_erratum2`) and unmultiplied filter-gain slip in the
   predictor recursion (`candidatePredictorErrorCov`,
   `candidatePredictorErrorCov_steadyFilterGain_ne_kalmanCovarianceStep`);
5. Unweighted Euclidean residual exponent $\alpha_{k|i} = \|y_k - \hat{y}_{k|i}\|$ in the MMKF
   posterior update (Eq. (14), `paperStepLikelihoodFactor`,
   `paperStepLikelihoodFactor_ne_normalized_modeStepLikelihood`,
   `mmkfBayesStep_paperStepLikelihoodFactor_ne_modeStepLikelihood`);
6. Shifted $(k - 1, l - 1)$ state-covariance indexing in the output cross-covariance formula
   (Eq. (21), `paperOutputCrossCov`, `paperOutputCrossCov_one_one_ne_outputCrossCov`,
   `paperOutputCrossCov_one_one_ne_vecCov_modeOutputTrajectory`,
   `exists_secondOrderRealization_paperOutputCrossCov_ne_vecCov`).
-/

public section

namespace Papers.arxiv_2209_06760

open Matrix ProbabilityTheory
open scoped Matrix

/-! ### 1. Printed Fault-Free Inverter Matrix and State-Order Discrepancies -/

/-- Discrepancy (a): on `paperInverterCircuit`, entry $(0, 1)$ of the printed matrix
`faultFreeChannelAPaper` (`-110`) differs from the physical matrix `faultFreeChannelA` (`-200`). -/
theorem faultFreeChannelAPaper_ne_faultFreeChannelA :
    faultFreeChannelAPaper paperInverterCircuit 0 1 ≠
      faultFreeChannelA paperInverterCircuit 0 1 := by
  simp only [faultFreeChannelAPaper_zero_one, faultFreeChannelA_zero_one,
    paperInverterCircuit_kiI, paperInverterCircuit_kpV, paperInverterCircuit_R]
  norm_num

/-- Discrepancy (a) ODE violation: on `paperInverterCircuit`, there exists an initial state
$x \in \mathbb{R}^6$ for which row $0$ of `faultFreeMatAPaper` violates the physical $d$-axis inner
current integrator rate $k_i^I E_1^d$. -/
theorem exists_state_faultFreeMatAPaper_ne_innerIntegratorRate (vRef du : Fin 2 → ℝ) :
    ∃ x : Fin 6 → ℝ,
      let p := paperInverterCircuit
      let e2d := vRef 0 - p.R * x 1
      let e1d := p.kpV * e2d + x 2 + du 0 - x 1
      (faultFreeMatAPaper p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du) 0 ≠ p.kiI * e1d := by
  refine ⟨![0, 1, 0, 0, 0, 0], ?_⟩
  dsimp only
  intro h
  have hlhs : (faultFreeMatAPaper paperInverterCircuit *ᵥ ![0, 1, 0, 0, 0, 0] +
      faultFreeMatB paperInverterCircuit *ᵥ twoAxisInput vRef du) 0 =
      -110 + 10 * vRef 0 + 100 * du 0 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring
  rw [hlhs] at h
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    paperInverterCircuit_R, paperInverterCircuit_kpV, paperInverterCircuit_kiI] at h
  linarith

/-- Discrepancy (b): on `paperInverterCircuit`, entry $(1, 0)$ of the printed matrix
`faultFreeChannelBPaper` (`4250000`) differs from the physical matrix `faultFreeChannelB` (`4250`).
-/
theorem faultFreeChannelBPaper_ne_faultFreeChannelB :
    faultFreeChannelBPaper paperInverterCircuit 1 0 ≠
      faultFreeChannelB paperInverterCircuit 1 0 := by
  simp only [faultFreeChannelBPaper_one_zero, faultFreeChannelB_one_zero,
    paperInverterCircuit_kpI, paperInverterCircuit_kiI, paperInverterCircuit_kpV,
    paperInverterCircuit_vDC, paperInverterCircuit_L1]
  norm_num

/-- Discrepancy (b) ODE violation: on `paperInverterCircuit`, whenever
$V_{\mathrm{PCC}}^{\mathrm{ref}, d} \neq 0$, row $1$ of `faultFreeMatBPaper` violates the physical
$d$-axis filter inductor current derivative rate
$\frac{V_{\mathrm{DC}}}{2 L_1} u_I^d - \frac{R_1}{L_1} I_i^d$. -/
theorem faultFreeMatBPaper_ne_currentDerivRate_of_vRef_ne_zero
    {vRef : Fin 2 → ℝ} (hvRef : vRef 0 ≠ 0) (du : Fin 2 → ℝ) (x : Fin 6 → ℝ) :
    let p := paperInverterCircuit
    let e2d := vRef 0 - p.R * x 1
    let e1d := p.kpV * e2d + x 2 + du 0 - x 1
    let uId := p.kpI * e1d + x 0
    (faultFreeMatA p *ᵥ x + faultFreeMatBPaper p *ᵥ twoAxisInput vRef du) 1 ≠
      (p.vDC / (2 * p.L1)) * uId - (p.R1 / p.L1) * x 1 := by
  dsimp only
  intro h
  have hlhs : (faultFreeMatA paperInverterCircuit *ᵥ x +
      faultFreeMatBPaper paperInverterCircuit *ᵥ twoAxisInput vRef du) 1 =
      250 * x 0 - (17000001 / 200 : ℝ) * x 1 + 42500 * x 2 +
        4250000 * vRef 0 + 42500 * du 0 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring
  rw [hlhs] at h
  simp only [Fin.isValue, paperInverterCircuit_R, paperInverterCircuit_kpV,
    paperInverterCircuit_kpI, paperInverterCircuit_vDC, paperInverterCircuit_L1,
    paperInverterCircuit_R1] at h
  have hv0 : vRef 0 = 0 := by linarith
  exact hvRef hv0

/-- Permutation of $\mathrm{Fin}\,6$ swapping state indices $2$ and $3$ ($1$-indexed $x_3$ and
$x_4$), relating the Kronecker block-diagonal state order $[z_1^d, I_i^d, z_3^d, z_1^q, I_i^q,
z_3^q]^\top$ to the swapped prose state order $[z_1^d, I_i^d, z_1^q, z_3^d, I_i^q, z_3^q]^\top$. -/
def swapStatesThreeFour : Equiv.Perm (Fin 6) := Equiv.swap 2 3

lemma swapStatesThreeFour_def : swapStatesThreeFour = Equiv.swap 2 3 := by rfl

@[simp, grind =] lemma swapStatesThreeFour_two : swapStatesThreeFour 2 = 3 :=
  Equiv.swap_apply_left 2 3

@[simp, grind =] lemma swapStatesThreeFour_three : swapStatesThreeFour 3 = 2 :=
  Equiv.swap_apply_right 2 3

/-- Discrepancy (c): on `paperInverterCircuit`, swapping $x_3$ and $x_4$ (as listed in the prose
below `eqn:cn09j2`) is incompatible with the Kronecker block-diagonal state-space equation
$(I_2 \otimes A_h) x + (I_2 \otimes B_h) u$: the conjugated state matrix differs from
`faultFreeMatA paperInverterCircuit`. -/
theorem faultFreeSwappedStateOrder_ne_kronecker :
    Matrix.reindex swapStatesThreeFour swapStatesThreeFour
        (faultFreeMatA paperInverterCircuit) ≠
      faultFreeMatA paperInverterCircuit := by
  intro h
  have h02 := congr_arg (fun M ↦ M 0 2) h
  have hswap0 : swapStatesThreeFour.symm 0 = 0 := by decide
  have hswap2 : swapStatesThreeFour.symm 2 = 3 := by decide
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hswap0, hswap2] at h02
  have hl : faultFreeMatA paperInverterCircuit 0 3 = 0 := by simp
  have hr : faultFreeMatA paperInverterCircuit 0 2 = 100 := by simp
  rw [hl, hr] at h02
  norm_num at h02

/-! ### 2. Steady-State Kalman Predictor DARE and Gain Discrepancies -/

/-- Verbatim printed discrete Riccati residual:
$-P + A P A^\top + \Sigma_w - A^\top P C^\top (C P C^\top + \Sigma_v)^{-1} C P A$,
which mixes $A P A^\top$ with the transposed gain product $A^\top P C^\top (\cdots)^{-1} C P A$. -/
noncomputable def paperDAREResidual {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (A : Matrix nx nx ℝ) (C : Matrix nz nx ℝ) (Sw : Matrix nx nx ℝ) (Sv : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  -P + A * P * Aᵀ + Sw - Aᵀ * P * Cᵀ * (C * P * Cᵀ + Sv)⁻¹ * C * P * A

/-- Definitional unfolding of `paperDAREResidual`. -/
lemma paperDAREResidual_def {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (A : Matrix nx nx ℝ) (C : Matrix nz nx ℝ) (Sw : Matrix nx nx ℝ) (Sv : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) :
    paperDAREResidual A C Sw Sv P =
      -P + A * P * Aᵀ + Sw - Aᵀ * P * Cᵀ * (C * P * Cᵀ + Sv)⁻¹ * C * P * A := by rfl

@[simp, grind =]
lemma paperDAREResidual_apply {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (A : Matrix nx nx ℝ) (C : Matrix nz nx ℝ) (Sw : Matrix nx nx ℝ) (Sv : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) (i j : nx) :
    paperDAREResidual A C Sw Sv P i j =
      (-P + A * P * Aᵀ + Sw - Aᵀ * P * Cᵀ * (C * P * Cᵀ + Sv)⁻¹ * C * P * A) i j := by rfl

/-- Concrete two-state, single-input, single-output shift realization on `Fin 2` demonstrating the
transpose mismatch in `paperDAREResidual`: $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$,
$B = 0$, $C = \begin{bmatrix} 1 & 0 \end{bmatrix}$, $\Sigma_0 = I_2$,
$\Sigma_w = \mathrm{diag}(10, 1)$, and $\Sigma_v = I_1$. -/
def erratum2StateSpace : DiscreteStateSpace (Fin 2) (Fin 1) (Fin 1) where
  A := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  B := 0
  C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  mean0 := 0
  cov0 := 1
  covW := diagonal ![10, 1]
  covV := 1

/-- Positive definiteness of `erratum2StateSpace.covW = diagonal ![10, 1]`. -/
theorem posDef_covW_erratum2StateSpace : erratum2StateSpace.covW.PosDef := by
  change (diagonal (![10, 1] : Fin 2 → ℝ)).PosDef
  rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `erratum2StateSpace` satisfies covariance well-posedness (`IsWellPosed`). -/
theorem isWellPosed_erratum2StateSpace : erratum2StateSpace.IsWellPosed :=
  ⟨PosDef.one.posSemidef, posDef_covW_erratum2StateSpace.posSemidef, PosDef.one⟩

private lemma sq_A_erratum2StateSpace : erratum2StateSpace.A ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, erratum2StateSpace, Matrix.mul_apply]

/-- `erratum2StateSpace.A` is nilpotent (`A ^ 2 = 0`) and therefore Schur stable. -/
theorem isSchurStable_erratum2StateSpace : erratum2StateSpace.A.IsSchurStable :=
  IsNilpotent.isSchurStable ⟨2, sq_A_erratum2StateSpace⟩

/-- `(erratum2StateSpace.A, erratum2StateSpace.C)` is observable over `ℝ`. -/
theorem isObservable_erratum2StateSpace :
    IsObservable erratum2StateSpace.A erratum2StateSpace.C := by
  rw [isObservable_iff_forall_eq_zero]; intro x hx
  have h0 : x 0 = 0 := by
    simpa [erratum2StateSpace, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hx 0) 0
  have h1 : x 1 = 0 := by
    have hCA0 : (erratum2StateSpace.C * erratum2StateSpace.A) 0 0 = 0 := by
      simp [erratum2StateSpace, Matrix.mul_apply]
    have hCA1 : (erratum2StateSpace.C * erratum2StateSpace.A) 0 1 = 1 := by
      simp [erratum2StateSpace, Matrix.mul_apply]
    simpa [pow_one, mulVec, dotProduct, Fin.sum_univ_two, hCA0, hCA1] using congrFun (hx 1) 0
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma erratum2_C_mul_P (P : Matrix (Fin 2) (Fin 2) ℝ) :
    erratum2StateSpace.C * P = Matrix.of fun _ j ↦ P 0 j := by
  ext i j; fin_cases i; simp [erratum2StateSpace, Matrix.mul_apply]

private lemma erratum2_C_mul_P_mul_CT (P : Matrix (Fin 2) (Fin 2) ℝ) :
    erratum2StateSpace.C * P * erratum2StateSpace.Cᵀ = Matrix.of fun _ _ ↦ P 0 0 := by
  rw [erratum2_C_mul_P]; ext i j; fin_cases i; fin_cases j
  simp [erratum2StateSpace, Matrix.mul_apply]

private lemma erratum2_C_mul_P_mul_A (P : Matrix (Fin 2) (Fin 2) ℝ) :
    erratum2StateSpace.C * P * erratum2StateSpace.A =
      Matrix.of fun _ j ↦ if j = 1 then P 0 0 else 0 := by
  rw [erratum2_C_mul_P]; ext i j; fin_cases i; fin_cases j <;>
    simp [erratum2StateSpace, Matrix.mul_apply]

private lemma erratum2_AT_mul_P_mul_CT (P : Matrix (Fin 2) (Fin 2) ℝ) :
    erratum2StateSpace.Aᵀ * P * erratum2StateSpace.Cᵀ =
      Matrix.of fun i _ ↦ if i = 1 then P 0 0 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2StateSpace, Matrix.mul_apply]

private lemma erratum2_A_mul_P_mul_CT (P : Matrix (Fin 2) (Fin 2) ℝ) :
    erratum2StateSpace.A * P * erratum2StateSpace.Cᵀ =
      Matrix.of fun i _ ↦ if i = 0 then P 1 0 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2StateSpace, Matrix.mul_apply]

private lemma erratum2_A_mul_P_mul_AT (P : Matrix (Fin 2) (Fin 2) ℝ) :
    erratum2StateSpace.A * P * erratum2StateSpace.Aᵀ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then P 1 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2StateSpace, Matrix.mul_apply]

/-- For `erratum2StateSpace`, $P = \mathrm{diag}(11, 1)$ is the stabilizing Kalman predictor
DARE solution. -/
theorem isKalmanPredictorDARE_erratum2StateSpace :
    IsKalmanPredictorDARE erratum2StateSpace (diagonal (![11, 1] : Fin 2 → ℝ)) := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![11, 1] : Fin 2 → ℝ)
  rw [isKalmanPredictorDARE_iff_kalmanCovarianceStep
    (PosDef.one.isHermitian.isSymm : erratum2StateSpace.covV.IsSymm)]
  have hP_pos : P₀.PosDef := by
    dsimp [P₀]; rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hAPC : erratum2StateSpace.A * P₀ * erratum2StateSpace.Cᵀ = 0 := by
    rw [erratum2_A_mul_P_mul_CT]; ext i j; fin_cases i <;> fin_cases j <;> simp [P₀]
  refine ⟨hP_pos.posSemidef, ?_, ?_⟩
  · rw [kalmanCovarianceStep_def, hAPC, erratum2_A_mul_P_mul_AT]
    simp only [Matrix.zero_mul]; ext i j; fin_cases i <;> fin_cases j
    · dsimp [P₀]; simp [erratum2StateSpace]; norm_num
    all_goals dsimp [P₀]; simp [erratum2StateSpace]
  · have hcl : erratum2StateSpace.A -
        steadyPredictorGain erratum2StateSpace P₀ * erratum2StateSpace.C =
        erratum2StateSpace.A := by
      rw [steadyPredictorGain_def, steadyFilterGain_def, kalmanFilterGain_def,
        ← Matrix.mul_assoc erratum2StateSpace.A (P₀ * erratum2StateSpace.Cᵀ),
        ← Matrix.mul_assoc erratum2StateSpace.A P₀ erratum2StateSpace.Cᵀ, hAPC,
        Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    rw [hcl]; exact isSchurStable_erratum2StateSpace

/-- `erratum2StateSpace` admits a unique stabilizing Kalman predictor DARE solution. -/
theorem existsUnique_isKalmanPredictorDARE_erratum2StateSpace :
    ∃! P : Matrix (Fin 2) (Fin 2) ℝ, IsKalmanPredictorDARE erratum2StateSpace P :=
  existsUnique_isKalmanPredictorDARE_of_posDef_covW PosDef.one
    isObservable_erratum2StateSpace.isDetectable posDef_covW_erratum2StateSpace

/-- **No positive-semidefinite solution to `paperDAREResidual = 0` on `erratum2StateSpace`**:
although `erratum2StateSpace` is Schur stable, observable, and has strictly positive-definite noise
covariances, no positive-semidefinite matrix $P \succeq 0$ satisfies Eq. (13)
(`paperDAREResidual = 0`). -/
theorem not_exists_posSemidef_paperDAREResidual_erratum2 :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosSemidef ∧
        paperDAREResidual erratum2StateSpace.A erratum2StateSpace.C
          erratum2StateSpace.covW erratum2StateSpace.covV P = 0 := by
  rintro ⟨P, hP, hres⟩
  have h00_nn : 0 ≤ P 0 0 := hP.diag_nonneg
  have h11_nn : 0 ≤ P 1 1 := hP.diag_nonneg
  have hpos : 0 < P 0 0 + 1 := by linarith
  have hS_eq : erratum2StateSpace.C * P * erratum2StateSpace.Cᵀ + erratum2StateSpace.covV =
      (P 0 0 + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [erratum2_C_mul_P_mul_CT]; ext i j; fin_cases i; fin_cases j; simp [erratum2StateSpace]
  have hS_inv : (erratum2StateSpace.C * P * erratum2StateSpace.Cᵀ + erratum2StateSpace.covV)⁻¹ =
      (P 0 0 + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hS_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hpos.ne',
      one_smul]
  have hquad_mat : erratum2StateSpace.Aᵀ * P * erratum2StateSpace.Cᵀ *
        (erratum2StateSpace.C * P * erratum2StateSpace.Cᵀ + erratum2StateSpace.covV)⁻¹ *
        erratum2StateSpace.C * P * erratum2StateSpace.A =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then P 0 0 * (P 0 0 + 1)⁻¹ * P 0 0 else 0 := by
    have hassoc : erratum2StateSpace.Aᵀ * P * erratum2StateSpace.Cᵀ *
          (erratum2StateSpace.C * P * erratum2StateSpace.Cᵀ + erratum2StateSpace.covV)⁻¹ *
          erratum2StateSpace.C * P * erratum2StateSpace.A =
        (erratum2StateSpace.Aᵀ * P * erratum2StateSpace.Cᵀ) *
          (erratum2StateSpace.C * P * erratum2StateSpace.Cᵀ + erratum2StateSpace.covV)⁻¹ *
          (erratum2StateSpace.C * P * erratum2StateSpace.A) := by simp only [Matrix.mul_assoc]
    rw [hassoc, erratum2_AT_mul_P_mul_CT, erratum2_C_mul_P_mul_A, hS_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm (P 0 0 + 1)⁻¹ (P 0 0)]
  rw [paperDAREResidual_def, erratum2_A_mul_P_mul_AT, hquad_mat] at hres
  have h00 : -P 0 0 + P 1 1 + 10 = 0 := by
    simpa [erratum2StateSpace] using congrFun (congrFun hres 0) 0
  have h11 : -P 1 1 + 1 - P 0 0 * (P 0 0 + 1)⁻¹ * P 0 0 = 0 := by
    simpa [erratum2StateSpace] using congrFun (congrFun hres 1) 1
  have hP11 : P 1 1 = P 0 0 - 10 := by linarith
  have hclear : (-P 1 1 + 1) * (P 0 0 + 1) - P 0 0 ^ 2 = 0 := by
    have hmul : (-P 1 1 + 1) * (P 0 0 + 1) - P 0 0 ^ 2 = 0 * (P 0 0 + 1) := by
      rw [← h11]; field_simp [hpos.ne']
    linarith
  nlinarith

/-- One-step prediction error covariance under an arbitrary candidate predictor gain $K$, starting
from prior prediction error covariance $P$:
$(A - K C) P (A - K C)^\top + \Sigma_w + K \Sigma_v K^\top$. -/
def candidatePredictorErrorCov {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) :
    Matrix nx nx ℝ :=
  (M.A - K * M.C) * P * (M.A - K * M.C)ᵀ + M.covW + K * M.covV * Kᵀ

/-- Definitional unfolding of `candidatePredictorErrorCov`. -/
lemma candidatePredictorErrorCov_def {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) :
    candidatePredictorErrorCov M P K =
      (M.A - K * M.C) * P * (M.A - K * M.C)ᵀ + M.covW + K * M.covV * Kᵀ := by rfl

@[simp, grind =]
lemma candidatePredictorErrorCov_apply {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (i j : nx) :
    candidatePredictorErrorCov M P K i j =
      ((M.A - K * M.C) * P * (M.A - K * M.C)ᵀ + M.covW + K * M.covV * Kᵀ) i j := by rfl

/-- Using the predictor gain `steadyPredictorGain M P` ($A_i H_i(P)$) achieves the MMSE
one-step predicted state error covariance `kalmanCovarianceStep M.A M.C M.covW M.covV P`. -/
theorem candidatePredictorErrorCov_steadyPredictorGain {nx nu nz : Type*} [Fintype nx]
    [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hV : M.covV.PosDef) :
    candidatePredictorErrorCov M P (steadyPredictorGain M P) =
      kalmanCovarianceStep M.A M.C M.covW M.covV P := by
  classical
  rw [candidatePredictorErrorCov_def, steadyPredictorGain_def, steadyFilterGain_def,
    kalmanCovarianceStep_eq_mul_measUpdateCov, kalmanMeasUpdateCov_eq_joseph M.C hP hV]
  set K := kalmanFilterGain M.C M.covV P
  have hsub : M.A - M.A * K * M.C = M.A * (1 - K * M.C) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have htr1 : (M.A * (1 - K * M.C))ᵀ = (1 - K * M.C)ᵀ * M.Aᵀ := transpose_mul _ _
  have htr2 : (M.A * K)ᵀ = Kᵀ * M.Aᵀ := transpose_mul _ _
  rw [hsub, htr1, htr2, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- **Discrepancy of omitting $A_i$ in the predictor gain**: on a stable, observable scalar mode
($A = 2^{-1} I_1$, $C = I_1$, $\Sigma_w = I_1$, $\Sigma_v = I_1$, $P = I_1$), using the
unmultiplied filter gain `steadyFilterGain M 1` ($H_i$) instead of `steadyPredictorGain M 1`
($A_i H_i$) strictly fails to produce the MMSE one-step predicted state error covariance
`kalmanCovarianceStep`. -/
theorem candidatePredictorErrorCov_steadyFilterGain_ne_kalmanCovarianceStep :
    let M : DiscreteStateSpace (Fin 1) (Fin 1) (Fin 1) :=
      { A := (1 / 2 : ℝ) • 1, B := 0, C := 1, mean0 := 0, cov0 := 1, covW := 1, covV := 1 }
    M.IsWellPosed ∧ M.A.IsSchurStable ∧ IsObservable M.A M.C ∧
      candidatePredictorErrorCov M 1 (steadyFilterGain M 1) ≠
        kalmanCovarianceStep M.A M.C M.covW M.covV 1 := by
  intro M
  have hobs : IsObservable M.A M.C := by
    rw [isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simpa [M] using h0
  refine ⟨⟨PosDef.one.posSemidef, PosDef.one.posSemidef, PosDef.one⟩,
    isSchurStable_smul_one (by norm_num), hobs, fun heq ↦ ?_⟩
  let Two1 : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hTwo : M.C * (1 : Matrix (Fin 1) (Fin 1) ℝ) * M.Cᵀ + M.covV = Two1 := by
    ext i j; fin_cases i; fin_cases j; simp [M, Two1]; norm_num
  have hTwo_inv : Two1⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Two1]
  have h00 := congrFun (congrFun heq 0) 0
  rw [candidatePredictorErrorCov_apply, steadyFilterGain_def, kalmanFilterGain_def,
    kalmanCovarianceStep_apply, hTwo, hTwo_inv] at h00
  simp [M] at h00
  norm_num at h00

/-! ### 3. Unweighted Euclidean Residual Exponent and Shifted Output Cross-Covariance -/

section Section3Discrepancies

open MeasureTheory

/-- Printed unnormalized single-step likelihood factor $\beta_i e^{-\alpha_{k|i}}$ from
Eq. (14) (`Body.tex` lines 240–247), using the unweighted Euclidean residual norm
$\alpha_{k|i} = \|y_k - \hat{y}_{k|i}\|_2$ instead of the squared Mahalanobis quadratic form
$\frac{1}{2} (y_k - \hat{y}_{k|i})^\top \Sigma_{y|i}^{-1} (y_k - \hat{y}_{k|i})$. -/
noncomputable def paperStepLikelihoodFactor {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ)
    (y : nz → ℝ) : ℝ :=
  (Real.sqrt (steadyInnovCov M P).det)⁻¹ * Real.exp (-‖WithLp.toLp 2 (y - M.C *ᵥ xPred)‖)

/-- Definitional unfolding of `paperStepLikelihoodFactor`. -/
lemma paperStepLikelihoodFactor_def {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ) (y : nz → ℝ) :
    paperStepLikelihoodFactor M P xPred y =
      (Real.sqrt (steadyInnovCov M P).det)⁻¹ *
        Real.exp (-‖WithLp.toLp 2 (y - M.C *ᵥ xPred)‖) := by rfl

@[simp, grind =]
lemma paperStepLikelihoodFactor_apply {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ)
    (y : nz → ℝ) :
    paperStepLikelihoodFactor M P xPred y =
      (Real.sqrt (steadyInnovCov M P).det)⁻¹ *
        Real.exp (-‖WithLp.toLp 2 (y - M.C *ᵥ xPred)‖) := by rfl

/-- **Discrepancy of the unweighted Euclidean residual exponent**: on a
well-posed scalar mode ($A = 0$, $C = I_1$, $\Sigma_0 = 0$, $\Sigma_w = 0$, $\Sigma_v = I_1$) with
$P = 0$, $\hat{x} = 0$, and measurement $y = [1]$, `paperStepLikelihoodFactor` equals $e^{-1}$,
whereas the $(2\pi)^{1/2}$-normalized Gaussian innovation density `modeStepLikelihood` equals
$e^{-1/2}$. -/
theorem paperStepLikelihoodFactor_ne_normalized_modeStepLikelihood :
    let M : DiscreteStateSpace (Fin 1) (Fin 1) (Fin 1) :=
      { A := 0, B := 0, C := 1, mean0 := 0, cov0 := 0, covW := 0, covV := 1 }
    let P : Matrix (Fin 1) (Fin 1) ℝ := 0
    let xPred : Fin 1 → ℝ := 0
    let y : Fin 1 → ℝ := ![1]
    M.IsWellPosed ∧
      paperStepLikelihoodFactor M P xPred y ≠
        (2 * Real.pi) ^ ((1 : ℝ) / 2) * modeStepLikelihood M P xPred y := by
  intro M P xPred y
  refine ⟨⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Matrix.PosDef.one⟩, fun heq ↦ ?_⟩
  have hS : steadyInnovCov M P = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [M, P]
  have hnorm : ‖WithLp.toLp 2 (y - M.C *ᵥ xPred)‖ = 1 := by
    have hsub : y - M.C *ᵥ xPred = ![1] := by ext i; fin_cases i; simp [y, M, xPred]
    rw [hsub, EuclideanSpace.norm_eq]
    simp
  have hpaper : paperStepLikelihoodFactor M P xPred y = Real.exp (-1) := by
    rw [paperStepLikelihoodFactor_apply, hS, Matrix.det_one, Real.sqrt_one, inv_one, one_mul, hnorm]
  have hgauss : (2 * Real.pi) ^ ((1 : ℝ) / 2) * modeStepLikelihood M P xPred y =
      Real.exp (-(1 / 2 : ℝ)) := by
    rw [modeStepLikelihood_eq_exp, hS, Matrix.det_one, inv_one]
    have hdot : (y - M.C *ᵥ xPred) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (y - M.C *ᵥ xPred)) =
        1 := by
      simp [dotProduct, y, M, xPred]
    have hpi : (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    simp only [Fintype.card_fin, Nat.cast_one, Real.one_rpow, mul_one, hdot]
    rw [← mul_assoc, hpi, one_mul]
  rw [hpaper, hgauss] at heq
  have hinj := Real.exp_injective heq
  norm_num at hinj

/-- **MMKF Bayesian update divergence under `paperStepLikelihoodFactor`**: on a two-mode well-posed
scalar system with $\Sigma_{v,0} = I_1$, $\Sigma_{v,1} = 4 I_1$, equal prior $p_0 = [1/2, 1/2]$,
predicted states $\hat{x}_0 = \hat{x}_1 = 0$, and measurement $y = [1]$, the posterior probability
computed with `paperStepLikelihoodFactor` differs strictly from the Gaussian MMKF posterior
computed with `modeStepLikelihood` (since the unweighted Euclidean norm gives equal exponentials
$e^{-1}$ across modes, whereas the precision-weighted Gaussian exponent gives $e^{-1/2}$ vs
$e^{-1/8}$). -/
theorem mmkfBayesStep_paperStepLikelihoodFactor_ne_modeStepLikelihood :
    let modes : Fin 2 → DiscreteStateSpace (Fin 1) (Fin 1) (Fin 1) := fun i ↦
      { A := 0, B := 0, C := 1, mean0 := 0, cov0 := 0, covW := 0,
        covV := if i = 0 then 1 else (4 : ℝ) • 1 }
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let xPred : Fin 2 → Fin 1 → ℝ := fun _ ↦ 0
    let y : Fin 1 → ℝ := ![1]
    (∀ i, (modes i).IsWellPosed) ∧
      mmkfBayesStep p (fun j ↦ paperStepLikelihoodFactor (modes j) (P j) (xPred j) y) 0 ≠
        mmkfBayesStep p (fun j ↦ modeStepLikelihood (modes j) (P j) (xPred j) y) 0 := by
  intro modes P p xPred y
  have hV : ∀ i, (modes i).covV.PosDef := by
    intro i; fin_cases i
    · simp only [modes]; exact Matrix.PosDef.one
    · simp only [modes]; norm_num
      exact (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 4)
  refine ⟨fun i ↦ ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, hV i⟩, fun heq ↦ ?_⟩
  have hP0 : (P 0).PosSemidef := Matrix.PosSemidef.zero
  have hP1 : (P 1).PosSemidef := Matrix.PosSemidef.zero
  have hS0 : steadyInnovCov (modes 0) (P 0) = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [modes, P]
  have hS1 : steadyInnovCov (modes 1) (P 1) = (4 : ℝ) • 1 := by
    ext a b; fin_cases a; fin_cases b; simp [modes, P]
  have hS1_inv : (steadyInnovCov (modes 1) (P 1))⁻¹ = (1 / 4 : ℝ) • 1 := by
    rw [hS1]; refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b; simp
  have hnorm : ∀ j, ‖WithLp.toLp 2 (y - (modes j).C *ᵥ xPred j)‖ = 1 := fun j ↦ by
    have hsub : y - (modes j).C *ᵥ xPred j = ![1] := by
      ext a; fin_cases a; simp [y, modes, xPred]
    rw [hsub, EuclideanSpace.norm_eq]
    simp
  have hpaper0 : paperStepLikelihoodFactor (modes 0) (P 0) (xPred 0) y = Real.exp (-1) := by
    rw [paperStepLikelihoodFactor_apply, hS0, Matrix.det_one, Real.sqrt_one, inv_one, one_mul,
      hnorm 0]
  have hpaper1 : paperStepLikelihoodFactor (modes 1) (P 1) (xPred 1) y =
      (1 / 2 : ℝ) * Real.exp (-1) := by
    have hdet4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 4 := by simp
    have hsqrt4 : (Real.sqrt 4)⁻¹ = (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [paperStepLikelihoodFactor_apply, hS1, hdet4, hsqrt4, hnorm 1]
  have hlhs : mmkfBayesStep p (fun j ↦ paperStepLikelihoodFactor (modes j) (P j) (xPred j) y) 0 =
      (2 / 3 : ℝ) := by
    rw [mmkfBayesStep_apply, Fin.sum_univ_two, hpaper0, hpaper1]
    have hp0 : p 0 = 1 / 2 := rfl
    have hp1 : p 1 = 1 / 2 := rfl
    rw [hp0, hp1]
    have hexp : Real.exp (-1) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp]
    ring
  have hrhs_eq := mmkfBayesStep_modeStepLikelihood_eq_beta_exp modes P
    (fun j ↦ by fin_cases j <;> [exact hP0; exact hP1]) hV p xPred y 0
  have hbeta0 : (Real.sqrt (steadyInnovCov (modes 0) (P 0)).det)⁻¹ = 1 := by
    rw [hS0, Matrix.det_one, Real.sqrt_one, inv_one]
  have hbeta1 : (Real.sqrt (steadyInnovCov (modes 1) (P 1)).det)⁻¹ = (1 / 2 : ℝ) := by
    have hdet4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 4 := by simp
    rw [hS1, hdet4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have halpha0 : (1 / 2 : ℝ) * ((y - (modes 0).C *ᵥ xPred 0) ⬝ᵥ
      ((steadyInnovCov (modes 0) (P 0))⁻¹ *ᵥ (y - (modes 0).C *ᵥ xPred 0))) = 1 / 2 := by
    rw [hS0, inv_one]
    simp [dotProduct, y, modes, xPred]
  have halpha1 : (1 / 2 : ℝ) * ((y - (modes 1).C *ᵥ xPred 1) ⬝ᵥ
      ((steadyInnovCov (modes 1) (P 1))⁻¹ *ᵥ (y - (modes 1).C *ᵥ xPred 1))) = 1 / 8 := by
    rw [hS1_inv]
    simp [dotProduct, mulVec, y, modes, xPred]
    norm_num
  dsimp only at hrhs_eq
  rw [Fin.sum_univ_two, hbeta0, hbeta1, halpha0, halpha1] at hrhs_eq
  have hp0 : p 0 = 1 / 2 := rfl
  have hp1 : p 1 = 1 / 2 := rfl
  rw [hp0, hp1] at hrhs_eq
  rw [hlhs, hrhs_eq] at heq
  have hden_pos : 0 < 1 * Real.exp (-(1 / 2 : ℝ)) * (1 / 2) +
      (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) * (1 / 2) := by positivity
  have hcross : (2 : ℝ) * (1 * Real.exp (-(1 / 2 : ℝ)) * (1 / 2) +
      (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) * (1 / 2)) =
      3 * (1 * Real.exp (-(1 / 2 : ℝ)) * (1 / 2)) := by
    have hmul := congrArg (fun t ↦ t * (3 * (1 * Real.exp (-(1 / 2 : ℝ)) * (1 / 2) +
      (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) * (1 / 2)))) heq
    have hne : 1 * Real.exp (-(1 / 2 : ℝ)) * (1 / 2) +
        (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) * (1 / 2) ≠ 0 := hden_pos.ne'
    field_simp [hne] at hmul
    linarith
  have hexp_eq : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(1 / 8 : ℝ)) := by linarith
  have hinj := Real.exp_injective hexp_eq
  norm_num at hinj

/-- Verbatim printed output cross-covariance formula from Eq. (21) (`Body.tex` lines
312–319), indexing `stateCrossCov M (k - 1) (l - 1)` instead of `stateCrossCov M k l`. -/
def paperOutputCrossCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k l : ℕ) : Matrix nz nz ℝ :=
  if k = l then M.C * stateCrossCov M (k - 1) (l - 1) * M.Cᵀ + M.covV
  else M.C * stateCrossCov M (k - 1) (l - 1) * M.Cᵀ

/-- Definitional unfolding of `paperOutputCrossCov`. -/
lemma paperOutputCrossCov_def {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k l : ℕ) :
    paperOutputCrossCov M k l =
      if k = l then M.C * stateCrossCov M (k - 1) (l - 1) * M.Cᵀ + M.covV
      else M.C * stateCrossCov M (k - 1) (l - 1) * M.Cᵀ := by rfl

@[simp, grind =]
lemma paperOutputCrossCov_of_eq {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) (k : ℕ) :
    paperOutputCrossCov M k k = M.C * stateCrossCov M (k - 1) (k - 1) * M.Cᵀ + M.covV := by
  simp [paperOutputCrossCov_def]

@[simp]
lemma paperOutputCrossCov_of_ne {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (M : DiscreteStateSpace nx nu nz) {k l : ℕ} (hkl : k ≠ l) :
    paperOutputCrossCov M k l = M.C * stateCrossCov M (k - 1) (l - 1) * M.Cᵀ := by
  simp [paperOutputCrossCov_def, hkl]

/-- Scalar discrete state-space mode ($A = 0$, $B = 0$, $C = I_1$, $\Sigma_0 = 0$, $\Sigma_w = I_1$,
$\Sigma_v = I_1$) witnessing the shifted output cross-covariance discrepancy in Eq. (21). -/
def shiftedCovCounterexampleMode : DiscreteStateSpace (Fin 1) (Fin 1) (Fin 1) where
  A := 0
  B := 0
  C := 1
  mean0 := 0
  cov0 := 0
  covW := 1
  covV := 1

private lemma isWellPosed_shiftedCovCounterexampleMode :
    shiftedCovCounterexampleMode.IsWellPosed :=
  ⟨Matrix.PosSemidef.zero, Matrix.PosDef.one.posSemidef, Matrix.PosDef.one⟩

/-- **Discrepancy of the $(k - 1, l - 1)$ index shift in Eq. (21)**: on a well-posed
scalar mode ($A = 0$, $C = I_1$, $\Sigma_0 = 0$, $\Sigma_w = I_1$, $\Sigma_v = I_1$),
`paperOutputCrossCov M 1 1 = I_1` whereas `outputCrossCov M 1 1 = 2 • I_1`.
-/
theorem paperOutputCrossCov_one_one_ne_outputCrossCov :
    shiftedCovCounterexampleMode.IsWellPosed ∧
      paperOutputCrossCov shiftedCovCounterexampleMode 1 1 ≠
        outputCrossCov shiftedCovCounterexampleMode 1 1 := by
  refine ⟨isWellPosed_shiftedCovCounterexampleMode, fun heq ↦ ?_⟩
  have hpaper : paperOutputCrossCov shiftedCovCounterexampleMode 1 1 0 0 = 1 := by
    simp [paperOutputCrossCov_of_eq, stateCrossCov_def, shiftedCovCounterexampleMode]
  have htrue : outputCrossCov shiftedCovCounterexampleMode 1 1 0 0 = 2 := by
    simp [outputCrossCov_of_eq, stateCrossCov_def, shiftedCovCounterexampleMode]
    norm_num
  have h00 := congrFun (congrFun heq 0) 0
  rw [hpaper, htrue] at h00
  norm_num at h00

/-- For every second-order white-noise realization `(x₀, w, v)` of
`shiftedCovCounterexampleMode`, `paperOutputCrossCov shiftedCovCounterexampleMode 1 1` differs
from `vecCov P (modeOutputTrajectory shiftedCovCounterexampleMode u x₀ w v 1)`. -/
theorem paperOutputCrossCov_one_one_ne_vecCov_modeOutputTrajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (u : ℕ → Fin 1 → ℝ) {x₀ : Ω → Fin 1 → ℝ} {w v : ℕ → Ω → Fin 1 → ℝ}
    (hR : IsSecondOrderRealization shiftedCovCounterexampleMode.mean0
      shiftedCovCounterexampleMode.cov0 (fun _ ↦ shiftedCovCounterexampleMode.covW)
      (fun _ ↦ shiftedCovCounterexampleMode.covV) P x₀ w v) :
    paperOutputCrossCov shiftedCovCounterexampleMode 1 1 ≠
      vecCov P (modeOutputTrajectory shiftedCovCounterexampleMode u x₀ w v 1) := by
  rw [vecCov_modeOutputTrajectory shiftedCovCounterexampleMode u hR 1]
  exact paperOutputCrossCov_one_one_ne_outputCrossCov.2

/-- Non-vacuous probability-space witness for
`paperOutputCrossCov_one_one_ne_vecCov_modeOutputTrajectory`: there exist a `[Nontrivial]`
probability space `(Ω, P)` and a second-order white-noise realization `(x₀, w, v)` of
`shiftedCovCounterexampleMode` on which `paperOutputCrossCov shiftedCovCounterexampleMode 1 1`
differs from the true output covariance
`vecCov P (modeOutputTrajectory shiftedCovCounterexampleMode 0 x₀ w v 1)`. -/
theorem exists_secondOrderRealization_paperOutputCrossCov_ne_vecCov :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 1 → ℝ) (w v : ℕ → Ω → Fin 1 → ℝ),
      IsSecondOrderRealization shiftedCovCounterexampleMode.mean0
        shiftedCovCounterexampleMode.cov0 (fun _ ↦ shiftedCovCounterexampleMode.covW)
        (fun _ ↦ shiftedCovCounterexampleMode.covV) P x₀ w v ∧
      paperOutputCrossCov shiftedCovCounterexampleMode 1 1 ≠
        vecCov P (modeOutputTrajectory shiftedCovCounterexampleMode 0 x₀ w v 1) := by
  let μFam : Unit ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 1))
    | Sum.inl () => multivariateGaussian 0 0
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 1
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 1
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 1)) μFam
  let x₀ : Ω → Fin 1 → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hGauss : IsGaussianRealization shiftedCovCounterexampleMode.mean0
      shiftedCovCounterexampleMode.cov0 (fun _ ↦ shiftedCovCounterexampleMode.covW)
      (fun _ ↦ shiftedCovCounterexampleMode.covV) P x₀ w v := by
    rw [isGaussianRealization_iff]
    refine ⟨by simpa [x₀, μFam, shiftedCovCounterexampleMode] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam, shiftedCovCounterexampleMode] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam, shiftedCovCounterexampleMode] using hX_law (Sum.inr (Sum.inr k)),
      ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 1) →
        ShockSpace (Fin 1) (Fin 1) (Fin 1) idx
      | Sum.inl _ => fun y ↦ y.ofLp
      | Sum.inr (Sum.inl _) => fun y ↦ y.ofLp
      | Sum.inr (Sum.inr _) => fun y ↦ y.ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    rw [show shockFamily x₀ w v = fun idx ω ↦ g idx (X idx ω) by
      ext idx ω; rcases idx with ⟨⟨⟩⟩ | k | k <;> simp [g, x₀, w, v]]
    exact hX_ind.comp g hg_meas
  have hSO := hGauss.isSecondOrderRealization
    isWellPosed_shiftedCovCounterexampleMode.isWellPosedStateSpaceCov
  have hNontriv : Nontrivial Ω := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hv0 : v 0 = fun _ ↦ v 0 ω₀ := funext fun ω ↦ congrArg (v 0) (Subsingleton.elim ω ω₀)
    have h00 := congrFun (congrFun (hSO.2.2.2.2.2.2.2.2.1 0) 0) 0
    rw [hv0, vecCov_const] at h00
    simp [shiftedCovCounterexampleMode] at h00
  exact ⟨Ω, mΩ, hNontriv, P, hP, x₀, w, v, hSO,
    paperOutputCrossCov_one_one_ne_vecCov_modeOutputTrajectory 0 hSO⟩

end Section3Discrepancies

attribute [nolint defsWithUnderscore]
  swapStatesThreeFour paperDAREResidual erratum2StateSpace candidatePredictorErrorCov
  paperStepLikelihoodFactor paperOutputCrossCov shiftedCovCounterexampleMode

end Papers.arxiv_2209_06760
