module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Quantum
   Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars",
   arXiv:2211.02228 (v1), https://arxiv.org/abs/2211.02228. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02228.Defs

import Mathlib.Analysis.CStarAlgebra.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Attacker's Optimal Gibbs Strategies, Uniqueness, and Limiting Regimes

This module proves the attacker's optimal distorted mixed-state strategies in the quantum
man-in-the-middle Stackelberg game of Yinan Hu and Quanyan Zhu,
*Quantum Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars*
(`arXiv:2211.02228v1`), together with strict global uniqueness and the asymptotic and commuting
analytical regimes:

1. **Gibbs Hamiltonian bridge and well-posedness**: Identifying the effective Hamiltonian
   `attackerHamiltonian ρ₁ P lam = P - lam • cfc Real.log ρ₁` bridges `optimalAttackerDensity1`
   and `optimalPartitionFunction` to `Matrix.gibbsDensity` and `Matrix.gibbsFreeEnergy`, proving
   positivity of `optimalPartitionFunction` and positive definiteness and unit-trace density
   structure of `optimalAttackerDensity1`.
2. **Global optimality and strict uniqueness**: Expressing the `H₁` objective term via the
   quantum relative entropy to `optimalAttackerDensity1` yields the minimum value
   `-lam * Real.log (optimalPartitionFunction ρ₁ P lam)`, global optimality of
   `(optimalAttackerDensity1 ρ₁ P lam, optimalAttackerDensity0 ρ₀)` for both the extended-real
   objective `attackerCostEReal` (valid for arbitrary density matrices `ρ₀` with nontrivial
   kernels) and the real objective `attackerCost` (when `ρ₀` is positive definite), strict
   uniqueness of the minimizer pair, single-state detection-rate bounds, and leader optimality in
   `QuantumMITMStackelbergGame`.
3. **High/low regularization limits and commuting classical reduction**: As `lam → +∞`, the
   partition function tends to `1`, `optimalAttackerDensity1` tends to `ρ₁`, and
   `genuineDetectionRate` tends to `detectionRate ρ₁ P`. As `lam → 0⁺`, for any nontrivial
   orthogonal projection `P ≠ 1`, `genuineDetectionRate` vanishes (`→ 0`). When `ρ₁` commutes with
   `P` (in particular when `ρ₁` and `ρ₀` commute and `P = helstromProjection ρ₁ ρ₀ τ`), the
   matrix exponential factors into orthogonal subspace components and recovers the classical
   likelihood-attenuation formulas for `optimalPartitionFunction`, `optimalAttackerDensity1`, and
   `genuineDetectionRate`.

## Main declarations

- `Papers.«arxiv-2211.02228».attackerHamiltonian`,
  `Papers.«arxiv-2211.02228».isHermitian_attackerHamiltonian`,
  `Papers.«arxiv-2211.02228».neg_inv_smul_attackerHamiltonian`,
  `Papers.«arxiv-2211.02228».optimalAttackerDensity1_eq_gibbsDensity`,
  `Papers.«arxiv-2211.02228».optimalPartitionFunction_pos`,
  `Papers.«arxiv-2211.02228».posDef_optimalAttackerDensity1`,
  `Papers.«arxiv-2211.02228».isDensityMatrix_optimalAttackerDensity1`
- `Papers.«arxiv-2211.02228».attackerCostEReal_optimal_eq`,
  `Papers.«arxiv-2211.02228».attackerCostEReal_optimal_le`,
  `Papers.«arxiv-2211.02228».attackerCostEReal_eq_optimal_iff`,
  `Papers.«arxiv-2211.02228».attackerCost_optimal_eq`,
  `Papers.«arxiv-2211.02228».attackerCost_optimal_le`,
  `Papers.«arxiv-2211.02228».attackerCost_eq_optimal_iff`
- `Papers.«arxiv-2211.02228».genuineDetectionRate_add_mul_relativeEntropy_le`,
  `Papers.«arxiv-2211.02228».genuineDetectionRate_le_detectionRate_add_mul`,
  `Papers.«arxiv-2211.02228».genuineDetectionRate_le_detectionRate`
- `Papers.«arxiv-2211.02228».QuantumMITMStackelbergGame.optimalLeaderDensity0`,
  `Papers.«arxiv-2211.02228».QuantumMITMStackelbergGame.optimalLeaderDensity1`,
  `Papers.«arxiv-2211.02228».QuantumMITMStackelbergGame.attackerObjectiveEReal_optimal_le`,
  `Papers.«arxiv-2211.02228».QuantumMITMStackelbergGame.attackerObjective_optimal_le`
- `Papers.«arxiv-2211.02228».tendsto_optimalPartitionFunction_atTop`,
  `Papers.«arxiv-2211.02228».tendsto_optimalAttackerDensity1_atTop`,
  `Papers.«arxiv-2211.02228».tendsto_genuineDetectionRate_atTop`,
  `Papers.«arxiv-2211.02228».tendsto_genuineDetectionRate_nhdsWithin_zero`
- `Papers.«arxiv-2211.02228».commute_helstromProjection_of_commute`,
  `Papers.«arxiv-2211.02228».exp_smul_of_isStarProjection`,
  `Papers.«arxiv-2211.02228».exp_cfc_log_sub_smul_of_commute`,
  `Papers.«arxiv-2211.02228».optimalPartitionFunction_of_commute`,
  `Papers.«arxiv-2211.02228».optimalAttackerDensity1_of_commute`,
  `Papers.«arxiv-2211.02228».genuineDetectionRate_of_commute`

## Source correspondence

- `MAIN_ICASSP_PAPER.tex`, `\label{sec:format}` and Appendix 5.2:
  - Equations `\label{attacker_stackelberg}`, `\label{sol0_attacker_Stackelberg}`,
    `\label{sol1_attacker_Stackelberg}`, `\label{rho1_first_order_condition}`, and
    `\label{rho0_first_order_condition}`, and `\label{attacker_strategies_stackelberg_prop}`
    (lines 260–301, 510–536): `attackerHamiltonian`,
    `optimalAttackerDensity1_eq_gibbsDensity`, `isDensityMatrix_optimalAttackerDensity1`,
    `attackerCostEReal_optimal_le`, `attackerCostEReal_eq_optimal_iff`,
    `attackerCost_optimal_le`, `attackerCost_eq_optimal_iff`,
    `QuantumMITMStackelbergGame.attackerObjectiveEReal_optimal_le`,
    `QuantumMITMStackelbergGame.attackerObjective_optimal_le`.
  - Asymptotic regularization discussion (lines 324–326):
    `tendsto_optimalPartitionFunction_atTop`, `tendsto_optimalAttackerDensity1_atTop`,
    `tendsto_genuineDetectionRate_atTop`, `tendsto_genuineDetectionRate_nhdsWithin_zero`.
  - Commuting / classical reduction discussion (lines 327–334):
    `commute_helstromProjection_of_commute`, `exp_smul_of_isStarProjection`,
    `exp_cfc_log_sub_smul_of_commute`, `optimalPartitionFunction_of_commute`,
    `optimalAttackerDensity1_of_commute`, `genuineDetectionRate_of_commute`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2211_02228

/-! ### Section 1: Gibbs Bridge and Well-Posedness of `optimalAttackerDensity1` -/

section GibbsBridge

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isHermitian_cfc_real (f : ℝ → ℝ) (A : Matrix n n 𝕜) : (cfc f A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  exact IsSelfAdjoint.cfc

/-- Effective Hamiltonian `H = P - lam • ln ρ₁` governing the attacker's relative-entropy
regularized optimization under alternative hypothesis `H₁`. -/
def attackerHamiltonian (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) : Matrix n n 𝕜 :=
  P - lam • cfc Real.log ρ₁

/-- Definitional unfolding of `attackerHamiltonian`. -/
theorem attackerHamiltonian_def (ρ₁ P : Matrix n n 𝕜) (lam : ℝ) :
    attackerHamiltonian ρ₁ P lam = P - lam • cfc Real.log ρ₁ := by rfl

/-- Whenever the measurement matrix `P` is Hermitian, the effective Hamiltonian
`attackerHamiltonian ρ₁ P lam` is Hermitian for every `ρ₁` and `lam`. -/
theorem isHermitian_attackerHamiltonian (ρ₁ : Matrix n n 𝕜) {P : Matrix n n 𝕜}
    (hP : P.IsHermitian) (lam : ℝ) :
    (attackerHamiltonian ρ₁ P lam).IsHermitian := by
  rw [attackerHamiltonian_def]
  exact hP.sub ((isHermitian_cfc_real Real.log ρ₁).smul (IsSelfAdjoint.all lam))

/-- Rescaling `attackerHamiltonian ρ₁ P lam` by `-lam⁻¹` for `lam ≠ 0` recovers the matrix
exponent `cfc Real.log ρ₁ - lam⁻¹ • P` of `optimalAttackerDensity1`. -/
theorem neg_inv_smul_attackerHamiltonian (ρ₁ P : Matrix n n 𝕜) {lam : ℝ} (hlam : lam ≠ 0) :
    -(lam⁻¹ • attackerHamiltonian ρ₁ P lam) = cfc Real.log ρ₁ - lam⁻¹ • P := by
  rw [attackerHamiltonian_def, smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul, neg_sub]

/-- For `lam ≠ 0`, `optimalAttackerDensity1 ρ₁ P lam` coincides with the Gibbs state
`Matrix.gibbsDensity (attackerHamiltonian ρ₁ P lam) lam`. -/
theorem optimalAttackerDensity1_eq_gibbsDensity (ρ₁ P : Matrix n n 𝕜) {lam : ℝ}
    (hlam : lam ≠ 0) :
    optimalAttackerDensity1 ρ₁ P lam =
      Matrix.gibbsDensity (attackerHamiltonian ρ₁ P lam) lam := by
  rw [optimalAttackerDensity1_def, optimalPartitionFunction_def, Matrix.gibbsDensity_def,
    neg_inv_smul_attackerHamiltonian ρ₁ P hlam]

/-- For `lam ≠ 0`, the Gibbs free energy of `attackerHamiltonian ρ₁ P lam` at temperature `lam`
equals `-lam * Real.log (optimalPartitionFunction ρ₁ P lam)`. -/
theorem gibbsFreeEnergy_attackerHamiltonian (ρ₁ P : Matrix n n 𝕜) {lam : ℝ} (hlam : lam ≠ 0) :
    Matrix.gibbsFreeEnergy (attackerHamiltonian ρ₁ P lam) lam =
      -lam * Real.log (optimalPartitionFunction ρ₁ P lam) := by
  rw [Matrix.gibbsFreeEnergy_def, optimalPartitionFunction_def,
    neg_inv_smul_attackerHamiltonian ρ₁ P hlam]

/-- On a nonempty basis `n`, `optimalPartitionFunction ρ₁ P lam` is strictly positive whenever `P`
is Hermitian. -/
theorem optimalPartitionFunction_pos [Nonempty n] (ρ₁ : Matrix n n 𝕜) {P : Matrix n n 𝕜}
    (hP : P.IsHermitian) (lam : ℝ) :
    0 < optimalPartitionFunction ρ₁ P lam := by
  rw [optimalPartitionFunction_def]
  have harg : (cfc Real.log ρ₁ - lam⁻¹ • P).IsHermitian :=
    (isHermitian_cfc_real Real.log ρ₁).sub (hP.smul (IsSelfAdjoint.all lam⁻¹))
  exact harg.re_trace_exp_pos

/-- On a nonempty basis `n`, `optimalAttackerDensity1 ρ₁ P lam` is strictly positive definite for
any Hermitian `P` and nonzero regularization weight `lam ≠ 0`. -/
theorem posDef_optimalAttackerDensity1 [Nonempty n] (ρ₁ : Matrix n n 𝕜) {P : Matrix n n 𝕜}
    (hP : P.IsHermitian) {lam : ℝ} (hlam : lam ≠ 0) :
    (optimalAttackerDensity1 ρ₁ P lam).PosDef := by
  rw [optimalAttackerDensity1_eq_gibbsDensity ρ₁ P hlam]
  exact (isHermitian_attackerHamiltonian ρ₁ hP lam).posDef_gibbsDensity lam

/-- On a nonempty basis `n`, `optimalAttackerDensity1 ρ₁ P lam` is a valid quantum density matrix
(positive semidefinite of unit trace) for any Hermitian `P` and `lam ≠ 0`. -/
theorem isDensityMatrix_optimalAttackerDensity1 [Nonempty n] (ρ₁ : Matrix n n 𝕜)
    {P : Matrix n n 𝕜} (hP : P.IsHermitian) {lam : ℝ} (hlam : lam ≠ 0) :
    (optimalAttackerDensity1 ρ₁ P lam).IsDensityMatrix := by
  rw [optimalAttackerDensity1_eq_gibbsDensity ρ₁ P hlam]
  exact (isHermitian_attackerHamiltonian ρ₁ hP lam).isDensityMatrix_gibbsDensity lam

end GibbsBridge

/-! ### Section 2: Attacker's Optimal Strategies, Strict Uniqueness, and Game Optimality -/

section OptimalStrategies

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Variational free-energy decomposition of the `H₁` objective term in `ℝ`: for positive definite
`ρ₁`, Hermitian `P`, `lam > 0`, and any density matrix `ρ'₁`, the sum of expected detection rate
and `lam`-weighted relative entropy to `ρ₁` equals `-lam * log Z₁` plus `lam` times the relative
entropy from `ρ'₁` to `optimalAttackerDensity1 ρ₁ P lam`. -/
private lemma h1_objective_eq_freeEnergy_add_relativeEntropy {ρ₁ P ρ'₁ : Matrix n n 𝕜}
    {lam : ℝ} (hρ₁_pos : ρ₁.PosDef) (hP : P.IsHermitian) (hlam : 0 < lam)
    (hρ'₁ : ρ'₁.IsDensityMatrix) :
    RCLike.re (P * ρ'₁).trace +
      lam * RCLike.re (ρ'₁ * (cfc Real.log ρ'₁ - cfc Real.log ρ₁)).trace =
      -lam * Real.log (optimalPartitionFunction ρ₁ P lam) +
        lam * RCLike.re (ρ'₁ *
          (cfc Real.log ρ'₁ - cfc Real.log (optimalAttackerDensity1 ρ₁ P lam))).trace := by
  have : Nonempty n := hρ'₁.nonempty
  set H : Matrix n n 𝕜 := attackerHamiltonian ρ₁ P lam
  have hH : H.IsHermitian := isHermitian_attackerHamiltonian ρ₁ hP lam
  have hopt_pos : (optimalAttackerDensity1 ρ₁ P lam).PosDef :=
    posDef_optimalAttackerDensity1 ρ₁ hP hlam.ne'
  have hrel₁ : Matrix.relativeEntropy ρ'₁ ρ₁ =
      ((-ρ'₁.vonNeumannEntropy - RCLike.re (ρ'₁ * cfc Real.log ρ₁).trace : ℝ) : EReal) := by
    refine hρ'₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub ?_
    rw [LinearMap.ker_eq_bot.mpr hρ₁_pos.mulVec_injective]
    exact bot_le
  rw [Matrix.relativeEntropy_of_posDef hρ₁_pos, EReal.coe_eq_coe_iff] at hrel₁
  have hrel_gibbs := hH.relativeEntropy_gibbsDensity hlam hρ'₁
  rw [← optimalAttackerDensity1_eq_gibbsDensity ρ₁ P hlam.ne',
    gibbsFreeEnergy_attackerHamiltonian ρ₁ P hlam.ne',
    Matrix.relativeEntropy_of_posDef hopt_pos, EReal.coe_eq_coe_iff] at hrel_gibbs
  have htr_H : RCLike.re (H * ρ'₁).trace =
      RCLike.re (P * ρ'₁).trace - lam * RCLike.re (ρ'₁ * cfc Real.log ρ₁).trace := by
    dsimp only [H]
    rw [attackerHamiltonian_def, sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_comm (cfc Real.log ρ₁) ρ'₁, map_sub, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul]
  have hmul : lam * RCLike.re (ρ'₁ *
      (cfc Real.log ρ'₁ - cfc Real.log (optimalAttackerDensity1 ρ₁ P lam))).trace =
      RCLike.re (H * ρ'₁).trace - lam * ρ'₁.vonNeumannEntropy -
        (-lam * Real.log (optimalPartitionFunction ρ₁ P lam)) := by
    rw [hrel_gibbs, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  nlinarith

/-- Extended-real `H₁` variational identity relating `relativeEntropy ρ'₁ ρ₁` to
`relativeEntropy ρ'₁ (optimalAttackerDensity1 ρ₁ P lam)`. -/
theorem re_trace_add_mul_relativeEntropy_eq {ρ₁ P ρ'₁ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁_pos : ρ₁.PosDef) (hP : P.IsHermitian) (hlam : 0 < lam)
    (hρ'₁ : ρ'₁.IsDensityMatrix) :
    ((RCLike.re (P * ρ'₁).trace : ℝ) : EReal) + (lam : EReal) * Matrix.relativeEntropy ρ'₁ ρ₁ =
      ((-lam * Real.log (optimalPartitionFunction ρ₁ P lam) : ℝ) : EReal) +
        (lam : EReal) * Matrix.relativeEntropy ρ'₁ (optimalAttackerDensity1 ρ₁ P lam) := by
  have : Nonempty n := hρ'₁.nonempty
  have hopt_pos : (optimalAttackerDensity1 ρ₁ P lam).PosDef :=
    posDef_optimalAttackerDensity1 ρ₁ hP hlam.ne'
  rw [Matrix.relativeEntropy_of_posDef hρ₁_pos, Matrix.relativeEntropy_of_posDef hopt_pos,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  exact h1_objective_eq_freeEnergy_add_relativeEntropy hρ₁_pos hP hlam hρ'₁

/-- Minimum value of the real-valued attacker cost `attackerCost` achieved at the optimal pair
`(optimalAttackerDensity1 ρ₁ P lam, optimalAttackerDensity0 ρ₀)`. -/
theorem attackerCost_optimal_eq {ρ₁ P : Matrix n n 𝕜} (hρ₁ : ρ₁.IsDensityMatrix)
    (hρ₁_pos : ρ₁.PosDef) (ρ₀ : Matrix n n 𝕜) (hP : P.IsHermitian) {lam : ℝ}
    (hlam : 0 < lam) :
    attackerCost ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam) (optimalAttackerDensity0 ρ₀) P =
      -lam * Real.log (optimalPartitionFunction ρ₁ P lam) := by
  have : Nonempty n := hρ₁.nonempty
  have hopt₁ : (optimalAttackerDensity1 ρ₁ P lam).IsDensityMatrix :=
    isDensityMatrix_optimalAttackerDensity1 ρ₁ hP hlam.ne'
  have h1 := h1_objective_eq_freeEnergy_add_relativeEntropy hρ₁_pos hP hlam hopt₁
  simp only [sub_self, mul_zero, Matrix.trace_zero, map_zero, add_zero] at h1
  rw [attackerCost_def, optimalAttackerDensity0_eq, sub_self, mul_zero, Matrix.trace_zero,
    map_zero, add_zero]
  exact h1

/-- Minimum value of the extended-real attacker cost `attackerCostEReal` achieved at the optimal
pair `(optimalAttackerDensity1 ρ₁ P lam, optimalAttackerDensity0 ρ₀)`. -/
theorem attackerCostEReal_optimal_eq {ρ₁ P : Matrix n n 𝕜} (hρ₁ : ρ₁.IsDensityMatrix)
    (hρ₁_pos : ρ₁.PosDef) (ρ₀ : Matrix n n 𝕜) (hP : P.IsHermitian) {lam : ℝ}
    (hlam : 0 < lam) :
    attackerCostEReal ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam)
      (optimalAttackerDensity0 ρ₀) P =
      ((-lam * Real.log (optimalPartitionFunction ρ₁ P lam) : ℝ) : EReal) := by
  rw [attackerCostEReal_def, optimalAttackerDensity0_eq, Matrix.relativeEntropy_self, add_zero,
    Matrix.relativeEntropy_of_posDef hρ₁_pos, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_eq_coe_iff]
  have hcost := attackerCost_optimal_eq hρ₁ hρ₁_pos ρ₀ hP hlam
  rw [attackerCost_def, optimalAttackerDensity0_eq, sub_self, mul_zero, Matrix.trace_zero,
    map_zero, add_zero] at hcost
  exact hcost

/-- Global optimality of `(optimalAttackerDensity1 ρ₁ P lam, optimalAttackerDensity0 ρ₀)` for the
extended-real attacker objective `attackerCostEReal` over all density matrices `ρ'₁, ρ'₀` (valid
even when `ρ₀` has a nontrivial kernel). -/
theorem attackerCostEReal_optimal_le {ρ₁ ρ₀ P ρ'₁ ρ'₀ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix)
    (hP : P.IsHermitian) (hlam : 0 < lam)
    (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    attackerCostEReal ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam)
      (optimalAttackerDensity0 ρ₀) P ≤
      attackerCostEReal ρ₁ ρ₀ lam ρ'₁ ρ'₀ P := by
  have : Nonempty n := hρ₁.nonempty
  rw [attackerCostEReal_optimal_eq hρ₁ hρ₁_pos ρ₀ hP hlam]
  by_cases hker₀ : LinearMap.ker ρ₀.mulVecLin ≤ LinearMap.ker ρ'₀.mulVecLin
  · have hopt_dens : (optimalAttackerDensity1 ρ₁ P lam).IsDensityMatrix :=
      isDensityMatrix_optimalAttackerDensity1 ρ₁ hP hlam.ne'
    have hopt_pos : (optimalAttackerDensity1 ρ₁ P lam).PosDef :=
      posDef_optimalAttackerDensity1 ρ₁ hP hlam.ne'
    have hd₁_nn : 0 ≤ RCLike.re (ρ'₁ *
        (cfc Real.log ρ'₁ - cfc Real.log (optimalAttackerDensity1 ρ₁ P lam))).trace := by
      have hnn := hρ'₁.relativeEntropy_nonneg hopt_dens
      rwa [Matrix.relativeEntropy_of_posDef hopt_pos, EReal.coe_nonneg] at hnn
    have hd₀_nn : 0 ≤ RCLike.re (ρ'₀ * (cfc Real.log ρ'₀ - cfc Real.log ρ₀)).trace := by
      have hnn := hρ'₀.relativeEntropy_nonneg hρ₀
      rwa [Matrix.relativeEntropy_of_ker_le hker₀, EReal.coe_nonneg] at hnn
    rw [attackerCostEReal_def, Matrix.relativeEntropy_of_posDef hρ₁_pos,
      Matrix.relativeEntropy_of_ker_le hker₀, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have h1 := h1_objective_eq_freeEnergy_add_relativeEntropy hρ₁_pos hP hlam hρ'₁
    nlinarith
  · rw [attackerCostEReal_def, Matrix.relativeEntropy_of_posDef hρ₁_pos,
      Matrix.relativeEntropy_of_not_ker_le hker₀, EReal.coe_add_top,
      EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]
    exact le_top

/-- Strict uniqueness of the attacker's optimal distorted states in `EReal`: among all density
matrices `ρ'₁, ρ'₀`, `attackerCostEReal` attains its minimum if and only if
`ρ'₁ = optimalAttackerDensity1 ρ₁ P lam` and `ρ'₀ = optimalAttackerDensity0 ρ₀`. -/
theorem attackerCostEReal_eq_optimal_iff {ρ₁ ρ₀ P ρ'₁ ρ'₀ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hρ₀ : ρ₀.IsDensityMatrix)
    (hP : P.IsHermitian) (hlam : 0 < lam)
    (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    attackerCostEReal ρ₁ ρ₀ lam ρ'₁ ρ'₀ P =
      attackerCostEReal ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam)
        (optimalAttackerDensity0 ρ₀) P ↔
      ρ'₁ = optimalAttackerDensity1 ρ₁ P lam ∧ ρ'₀ = optimalAttackerDensity0 ρ₀ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h0⟩ ↦ by rw [h1, h0]⟩
  have : Nonempty n := hρ₁.nonempty
  rw [attackerCostEReal_optimal_eq hρ₁ hρ₁_pos ρ₀ hP hlam] at heq
  have hker₀ : LinearMap.ker ρ₀.mulVecLin ≤ LinearMap.ker ρ'₀.mulVecLin := by
    by_contra hnot
    rw [attackerCostEReal_def, Matrix.relativeEntropy_of_posDef hρ₁_pos,
      Matrix.relativeEntropy_of_not_ker_le hnot, EReal.coe_add_top,
      EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top] at heq
    exact EReal.top_ne_coe _ heq
  have hopt_dens : (optimalAttackerDensity1 ρ₁ P lam).IsDensityMatrix :=
    isDensityMatrix_optimalAttackerDensity1 ρ₁ hP hlam.ne'
  have hopt_pos : (optimalAttackerDensity1 ρ₁ P lam).PosDef :=
    posDef_optimalAttackerDensity1 ρ₁ hP hlam.ne'
  set d₁ : ℝ := RCLike.re (ρ'₁ *
    (cfc Real.log ρ'₁ - cfc Real.log (optimalAttackerDensity1 ρ₁ P lam))).trace
  set d₀ : ℝ := RCLike.re (ρ'₀ * (cfc Real.log ρ'₀ - cfc Real.log ρ₀)).trace
  have hd₁_nn : 0 ≤ d₁ := by
    have hnn := hρ'₁.relativeEntropy_nonneg hopt_dens
    rwa [Matrix.relativeEntropy_of_posDef hopt_pos, EReal.coe_nonneg] at hnn
  have hd₀_nn : 0 ≤ d₀ := by
    have hnn := hρ'₀.relativeEntropy_nonneg hρ₀
    rwa [Matrix.relativeEntropy_of_ker_le hker₀, EReal.coe_nonneg] at hnn
  rw [attackerCostEReal_def, Matrix.relativeEntropy_of_posDef hρ₁_pos,
    Matrix.relativeEntropy_of_ker_le hker₀, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at heq
  have h1 := h1_objective_eq_freeEnergy_add_relativeEntropy hρ₁_pos hP hlam hρ'₁
  have hd₁_zero : d₁ = 0 := by dsimp only [d₁, d₀] at *; nlinarith
  have hd₀_zero : d₀ = 0 := by dsimp only [d₁, d₀] at *; nlinarith
  have hrel₁_zero : Matrix.relativeEntropy ρ'₁ (optimalAttackerDensity1 ρ₁ P lam) = 0 := by
    rw [Matrix.relativeEntropy_of_posDef hopt_pos, EReal.coe_eq_zero]
    exact hd₁_zero
  have hrel₀_zero : Matrix.relativeEntropy ρ'₀ ρ₀ = 0 := by
    rw [Matrix.relativeEntropy_of_ker_le hker₀, EReal.coe_eq_zero]
    exact hd₀_zero
  exact ⟨(hρ'₁.relativeEntropy_eq_zero_iff hopt_dens).mp hrel₁_zero,
    (optimalAttackerDensity0_eq ρ₀).symm ▸ (hρ'₀.relativeEntropy_eq_zero_iff hρ₀).mp hrel₀_zero⟩

/-- Global optimality of `(optimalAttackerDensity1 ρ₁ P lam, optimalAttackerDensity0 ρ₀)` for the
real-valued attacker objective `attackerCost` when both reference states `ρ₁, ρ₀` are positive
definite. -/
theorem attackerCost_optimal_le {ρ₁ ρ₀ P ρ'₁ ρ'₀ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (hP : P.IsHermitian) (hlam : 0 < lam)
    (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    attackerCost ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam) (optimalAttackerDensity0 ρ₀) P ≤
      attackerCost ρ₁ ρ₀ lam ρ'₁ ρ'₀ P := by
  rw [← EReal.coe_le_coe_iff, ← attackerCostEReal_eq_coe hρ₁_pos hρ₀_pos,
    ← attackerCostEReal_eq_coe hρ₁_pos hρ₀_pos]
  exact attackerCostEReal_optimal_le hρ₁ hρ₁_pos hρ₀ hP hlam hρ'₁ hρ'₀

/-- Strict uniqueness of `(optimalAttackerDensity1 ρ₁ P lam, optimalAttackerDensity0 ρ₀)` for the
real-valued attacker objective `attackerCost` when both `ρ₁` and `ρ₀` are positive definite. -/
theorem attackerCost_eq_optimal_iff {ρ₁ ρ₀ P ρ'₁ ρ'₀ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₀_pos : ρ₀.PosDef)
    (hP : P.IsHermitian) (hlam : 0 < lam)
    (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    attackerCost ρ₁ ρ₀ lam ρ'₁ ρ'₀ P =
      attackerCost ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam) (optimalAttackerDensity0 ρ₀) P ↔
      ρ'₁ = optimalAttackerDensity1 ρ₁ P lam ∧ ρ'₀ = optimalAttackerDensity0 ρ₀ := by
  rw [← EReal.coe_eq_coe_iff, ← attackerCostEReal_eq_coe hρ₁_pos hρ₀_pos,
    ← attackerCostEReal_eq_coe hρ₁_pos hρ₀_pos]
  exact attackerCostEReal_eq_optimal_iff hρ₁ hρ₁_pos hρ₀ hP hlam hρ'₁ hρ'₀

/-- Single-state `H₁` optimality bound: `optimalAttackerDensity1 ρ₁ P lam` minimizes
`detectionRate σ P + lam * Re Tr(σ (ln σ - ln ρ₁))` over all density matrices `σ`. -/
theorem genuineDetectionRate_add_mul_relativeEntropy_le {ρ₁ P σ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : P.IsHermitian) (hlam : 0 < lam) (hσ : σ.IsDensityMatrix) :
    genuineDetectionRate ρ₁ P lam +
      lam * RCLike.re (optimalAttackerDensity1 ρ₁ P lam *
        (cfc Real.log (optimalAttackerDensity1 ρ₁ P lam) - cfc Real.log ρ₁)).trace ≤
      detectionRate σ P +
        lam * RCLike.re (σ * (cfc Real.log σ - cfc Real.log ρ₁)).trace := by
  have hle := attackerCost_optimal_le hρ₁ hρ₁_pos hρ₁ hρ₁_pos hP hlam hσ hρ₁
  simp only [attackerCost_def, optimalAttackerDensity0_eq, sub_self, mul_zero,
    Matrix.trace_zero, map_zero, add_zero] at hle
  rwa [genuineDetectionRate_def, detectionRate_def, detectionRate_def]

/-- Dropping the nonnegative relative-entropy penalty of `optimalAttackerDensity1` yields
`genuineDetectionRate ρ₁ P lam ≤ detectionRate σ P + lam * Re Tr(σ (ln σ - ln ρ₁))` for every
candidate density matrix `σ`. -/
theorem genuineDetectionRate_le_detectionRate_add_mul {ρ₁ P σ : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : P.IsHermitian) (hlam : 0 < lam) (hσ : σ.IsDensityMatrix) :
    genuineDetectionRate ρ₁ P lam ≤
      detectionRate σ P +
        lam * RCLike.re (σ * (cfc Real.log σ - cfc Real.log ρ₁)).trace := by
  have : Nonempty n := hρ₁.nonempty
  have hopt_dens : (optimalAttackerDensity1 ρ₁ P lam).IsDensityMatrix :=
    isDensityMatrix_optimalAttackerDensity1 ρ₁ hP hlam.ne'
  have hrel_nn : 0 ≤ RCLike.re (optimalAttackerDensity1 ρ₁ P lam *
      (cfc Real.log (optimalAttackerDensity1 ρ₁ P lam) - cfc Real.log ρ₁)).trace := by
    have hnn := hopt_dens.relativeEntropy_nonneg hρ₁
    rwa [Matrix.relativeEntropy_of_posDef hρ₁_pos, EReal.coe_nonneg] at hnn
  have hpen_nn : 0 ≤ lam * RCLike.re (optimalAttackerDensity1 ρ₁ P lam *
      (cfc Real.log (optimalAttackerDensity1 ρ₁ P lam) - cfc Real.log ρ₁)).trace :=
    mul_nonneg hlam.le hrel_nn
  linarith [genuineDetectionRate_add_mul_relativeEntropy_le hρ₁ hρ₁_pos hP hlam hσ]

/-- Attacker's optimal distortion never increases the detection rate: for every Hermitian
measurement `P` and `lam > 0`, `genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P`. -/
theorem genuineDetectionRate_le_detectionRate {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : P.IsHermitian) (hlam : 0 < lam) :
    genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P := by
  have hle := genuineDetectionRate_le_detectionRate_add_mul hρ₁ hρ₁_pos hP hlam hρ₁
  simpa only [sub_self, mul_zero, Matrix.trace_zero, map_zero, mul_zero, add_zero] using hle

/-- Leader's optimal distorted state under null hypothesis `H₀` in the Stackelberg game `G`. -/
def QuantumMITMStackelbergGame.optimalLeaderDensity0
    (G : QuantumMITMStackelbergGame 𝕜 n) : Matrix n n 𝕜 :=
  optimalAttackerDensity0 G.ρ₀

/-- Definitional unfolding of `QuantumMITMStackelbergGame.optimalLeaderDensity0`. -/
theorem QuantumMITMStackelbergGame.optimalLeaderDensity0_def
    (G : QuantumMITMStackelbergGame 𝕜 n) :
    G.optimalLeaderDensity0 = optimalAttackerDensity0 G.ρ₀ := by rfl

/-- Under hypothesis `H₀`, the leader's optimal state equals the unperturbed density `G.ρ₀`. -/
@[simp]
theorem QuantumMITMStackelbergGame.optimalLeaderDensity0_eq
    (G : QuantumMITMStackelbergGame 𝕜 n) :
    G.optimalLeaderDensity0 = G.ρ₀ := by
  rw [QuantumMITMStackelbergGame.optimalLeaderDensity0_def, optimalAttackerDensity0_eq]

/-- Leader's optimal distorted state under alternative hypothesis `H₁` in `G` against the
follower's Bayesian-optimal Helstrom projection `G.optimalMeasurement`. -/
def QuantumMITMStackelbergGame.optimalLeaderDensity1
    (G : QuantumMITMStackelbergGame 𝕜 n) : Matrix n n 𝕜 :=
  optimalAttackerDensity1 G.ρ₁ G.optimalMeasurement G.lam

/-- Definitional unfolding of `QuantumMITMStackelbergGame.optimalLeaderDensity1`. -/
theorem QuantumMITMStackelbergGame.optimalLeaderDensity1_def
    (G : QuantumMITMStackelbergGame 𝕜 n) :
    G.optimalLeaderDensity1 = optimalAttackerDensity1 G.ρ₁ G.optimalMeasurement G.lam := by rfl

/-- `G.optimalLeaderDensity0` is a valid density matrix. -/
theorem QuantumMITMStackelbergGame.isDensityMatrix_optimalLeaderDensity0
    (G : QuantumMITMStackelbergGame 𝕜 n) :
    G.optimalLeaderDensity0.IsDensityMatrix := by
  rw [QuantumMITMStackelbergGame.optimalLeaderDensity0_eq]
  exact G.hρ₀

/-- `G.optimalLeaderDensity1` is a valid density matrix. -/
theorem QuantumMITMStackelbergGame.isDensityMatrix_optimalLeaderDensity1
    (G : QuantumMITMStackelbergGame 𝕜 n) :
    G.optimalLeaderDensity1.IsDensityMatrix := by
  have : Nonempty n := G.hρ₁.nonempty
  rw [QuantumMITMStackelbergGame.optimalLeaderDensity1_def,
    QuantumMITMStackelbergGame.optimalMeasurement_def]
  exact isDensityMatrix_optimalAttackerDensity1 G.ρ₁
    (isHermitian_helstromProjection G.ρ₁ G.ρ₀ G.priorOdds) G.hlam.ne'

/-- Leader optimality in `G` for the extended-real cost `attackerObjectiveEReal` over all density
matrices `ρ'₁, ρ'₀` when `G.ρ₁` is positive definite. -/
theorem QuantumMITMStackelbergGame.attackerObjectiveEReal_optimal_le
    (G : QuantumMITMStackelbergGame 𝕜 n) (hρ₁_pos : G.ρ₁.PosDef)
    {ρ'₁ ρ'₀ : Matrix n n 𝕜} (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    G.attackerObjectiveEReal G.optimalLeaderDensity1 G.optimalLeaderDensity0
      G.optimalMeasurement ≤
      G.attackerObjectiveEReal ρ'₁ ρ'₀ G.optimalMeasurement := by
  rw [QuantumMITMStackelbergGame.attackerObjectiveEReal_def,
    QuantumMITMStackelbergGame.attackerObjectiveEReal_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity1_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity0_def,
    QuantumMITMStackelbergGame.optimalMeasurement_def]
  exact attackerCostEReal_optimal_le G.hρ₁ hρ₁_pos G.hρ₀
    (isHermitian_helstromProjection G.ρ₁ G.ρ₀ G.priorOdds) G.hlam hρ'₁ hρ'₀

/-- Strict uniqueness of the leader's optimal state pair `(optimalLeaderDensity1,
optimalLeaderDensity0)` in `G` for `attackerObjectiveEReal`. -/
theorem QuantumMITMStackelbergGame.attackerObjectiveEReal_eq_optimal_iff
    (G : QuantumMITMStackelbergGame 𝕜 n) (hρ₁_pos : G.ρ₁.PosDef)
    {ρ'₁ ρ'₀ : Matrix n n 𝕜} (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    G.attackerObjectiveEReal ρ'₁ ρ'₀ G.optimalMeasurement =
      G.attackerObjectiveEReal G.optimalLeaderDensity1 G.optimalLeaderDensity0
        G.optimalMeasurement ↔
      ρ'₁ = G.optimalLeaderDensity1 ∧ ρ'₀ = G.optimalLeaderDensity0 := by
  rw [QuantumMITMStackelbergGame.attackerObjectiveEReal_def,
    QuantumMITMStackelbergGame.attackerObjectiveEReal_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity1_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity0_def,
    QuantumMITMStackelbergGame.optimalMeasurement_def]
  exact attackerCostEReal_eq_optimal_iff G.hρ₁ hρ₁_pos G.hρ₀
    (isHermitian_helstromProjection G.ρ₁ G.ρ₀ G.priorOdds) G.hlam hρ'₁ hρ'₀

/-- Leader optimality in `G` for the real-valued cost `attackerObjective` over all density
matrices `ρ'₁, ρ'₀` when both `G.ρ₁` and `G.ρ₀` are positive definite. -/
theorem QuantumMITMStackelbergGame.attackerObjective_optimal_le
    (G : QuantumMITMStackelbergGame 𝕜 n) (hρ₁_pos : G.ρ₁.PosDef) (hρ₀_pos : G.ρ₀.PosDef)
    {ρ'₁ ρ'₀ : Matrix n n 𝕜} (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    G.attackerObjective G.optimalLeaderDensity1 G.optimalLeaderDensity0 G.optimalMeasurement ≤
      G.attackerObjective ρ'₁ ρ'₀ G.optimalMeasurement := by
  rw [QuantumMITMStackelbergGame.attackerObjective_def,
    QuantumMITMStackelbergGame.attackerObjective_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity1_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity0_def,
    QuantumMITMStackelbergGame.optimalMeasurement_def]
  exact attackerCost_optimal_le G.hρ₁ hρ₁_pos G.hρ₀ hρ₀_pos
    (isHermitian_helstromProjection G.ρ₁ G.ρ₀ G.priorOdds) G.hlam hρ'₁ hρ'₀

/-- Strict uniqueness of the leader's optimal state pair `(optimalLeaderDensity1,
optimalLeaderDensity0)` in `G` for `attackerObjective` when `G.ρ₁` and `G.ρ₀` are positive
definite. -/
theorem QuantumMITMStackelbergGame.attackerObjective_eq_optimal_iff
    (G : QuantumMITMStackelbergGame 𝕜 n) (hρ₁_pos : G.ρ₁.PosDef) (hρ₀_pos : G.ρ₀.PosDef)
    {ρ'₁ ρ'₀ : Matrix n n 𝕜} (hρ'₁ : ρ'₁.IsDensityMatrix) (hρ'₀ : ρ'₀.IsDensityMatrix) :
    G.attackerObjective ρ'₁ ρ'₀ G.optimalMeasurement =
      G.attackerObjective G.optimalLeaderDensity1 G.optimalLeaderDensity0
        G.optimalMeasurement ↔
      ρ'₁ = G.optimalLeaderDensity1 ∧ ρ'₀ = G.optimalLeaderDensity0 := by
  rw [QuantumMITMStackelbergGame.attackerObjective_def,
    QuantumMITMStackelbergGame.attackerObjective_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity1_def,
    QuantumMITMStackelbergGame.optimalLeaderDensity0_def,
    QuantumMITMStackelbergGame.optimalMeasurement_def]
  exact attackerCost_eq_optimal_iff G.hρ₁ hρ₁_pos G.hρ₀ hρ₀_pos
    (isHermitian_helstromProjection G.ρ₁ G.ρ₀ G.priorOdds) G.hlam hρ'₁ hρ'₀

end OptimalStrategies

/-! ### Section 3: Asymptotic Regularization Limits and Commuting Classical Reduction -/

section LimitingRegimes

private lemma continuous_re_trace {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] :
    Continuous (fun A : Matrix n n 𝕜 ↦ RCLike.re A.trace) := by
  change Continuous fun A : Matrix n n 𝕜 ↦ RCLike.re (∑ i : n, A i i)
  fun_prop

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma tendsto_exp_cfc_log_sub_atTop {ρ₁ : Matrix n n 𝕜} (hρ₁_pos : ρ₁.PosDef)
    (P : Matrix n n 𝕜) :
    Filter.Tendsto (fun lam : ℝ ↦ NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P))
      Filter.atTop (nhds ρ₁) := by
  have h_inv : Filter.Tendsto (fun lam : ℝ ↦ lam⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have h_arg : Filter.Tendsto (fun lam : ℝ ↦ cfc Real.log ρ₁ - lam⁻¹ • P)
      Filter.atTop (nhds (cfc Real.log ρ₁)) := by
    simpa [zero_smul, sub_zero] using tendsto_const_nhds.sub (h_inv.smul_const P)
  have hexp : Filter.Tendsto (fun lam : ℝ ↦ NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P))
      Filter.atTop (nhds (NormedSpace.exp (cfc Real.log ρ₁))) :=
    open scoped Matrix.Norms.Operator in h_arg.exp
  rwa [hρ₁_pos.exp_cfc_log] at hexp

/-- In the infinite-penalty limit `lam → +∞`, the normalization partition function
`optimalPartitionFunction ρ₁ P lam` converges to `1`. -/
theorem tendsto_optimalPartitionFunction_atTop {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (P : Matrix n n 𝕜) :
    Filter.Tendsto (fun lam : ℝ ↦ optimalPartitionFunction ρ₁ P lam)
      Filter.atTop (nhds 1) := by
  simp_rw [optimalPartitionFunction_def]
  have h := (continuous_re_trace.tendsto ρ₁).comp (tendsto_exp_cfc_log_sub_atTop hρ₁_pos P)
  rwa [hρ₁.re_trace] at h

/-- In the infinite-penalty limit `lam → +∞`, the attacker's optimal distorted state
`optimalAttackerDensity1 ρ₁ P lam` converges to the unperturbed target state `ρ₁`. -/
theorem tendsto_optimalAttackerDensity1_atTop {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (P : Matrix n n 𝕜) :
    Filter.Tendsto (fun lam : ℝ ↦ optimalAttackerDensity1 ρ₁ P lam)
      Filter.atTop (nhds ρ₁) := by
  have h_inv : Filter.Tendsto (fun lam : ℝ ↦ (optimalPartitionFunction ρ₁ P lam)⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_optimalPartitionFunction_atTop hρ₁ hρ₁_pos P).inv₀ one_ne_zero
  simpa only [optimalAttackerDensity1_def, one_smul] using
    h_inv.smul (tendsto_exp_cfc_log_sub_atTop hρ₁_pos P)

/-- In the infinite-penalty limit `lam → +∞`, the genuine detection rate
`genuineDetectionRate ρ₁ P lam` converges to the counterfactual `detectionRate ρ₁ P`. -/
theorem tendsto_genuineDetectionRate_atTop {ρ₁ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (P : Matrix n n 𝕜) :
    Filter.Tendsto (fun lam : ℝ ↦ genuineDetectionRate ρ₁ P lam)
      Filter.atTop (nhds (detectionRate ρ₁ P)) := by
  simp_rw [genuineDetectionRate_def, detectionRate_def]
  have hmul : Continuous (fun A : Matrix n n 𝕜 ↦ RCLike.re (P * A).trace) :=
    continuous_re_trace.comp (continuous_const.mul continuous_id)
  exact (hmul.tendsto ρ₁).comp (tendsto_optimalAttackerDensity1_atTop hρ₁ hρ₁_pos P)

/-- In the vanishing-penalty limit `lam → 0⁺`, for any orthogonal projection `P ≠ 1`, the attacker
completely suppresses components in the detection subspace so that
`genuineDetectionRate ρ₁ P lam → 0`. -/
theorem tendsto_genuineDetectionRate_nhdsWithin_zero {ρ₁ P : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : IsStarProjection P) (hP_ne : P ≠ 1) :
    Filter.Tendsto (fun lam : ℝ ↦ genuineDetectionRate ρ₁ P lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have : Nonempty n := hρ₁.nonempty
  have hP_herm : P.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hP.isSelfAdjoint
  set Q : Matrix n n 𝕜 := 1 - P
  have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hP_ne.symm
  set M : Matrix n n 𝕜 := Q * ρ₁ * Qᴴ
  have hM_psd : M.PosSemidef := hρ₁.posSemidef.mul_mul_conjTranspose_same Q
  have hM_ne : M ≠ 0 := fun hM0 ↦ hQ_ne <| by
    have hQH_zero : Qᴴ = 0 := by
      ext i j
      have hv0 : Qᴴ *ᵥ Pi.single j (1 : 𝕜) = 0 := by
        by_contra hv_ne
        have hpos := hρ₁_pos.re_dotProduct_pos hv_ne
        have hdot : star (Qᴴ *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ
            (ρ₁ *ᵥ (Qᴴ *ᵥ Pi.single j (1 : 𝕜))) = 0 := by
          calc star (Qᴴ *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ (ρ₁ *ᵥ (Qᴴ *ᵥ Pi.single j (1 : 𝕜)))
              = (star (Pi.single j (1 : 𝕜)) ᵥ* Q) ⬝ᵥ (ρ₁ *ᵥ (Qᴴ *ᵥ Pi.single j (1 : 𝕜))) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            _ = star (Pi.single j (1 : 𝕜)) ⬝ᵥ
                (Q *ᵥ (ρ₁ *ᵥ (Qᴴ *ᵥ Pi.single j (1 : 𝕜)))) := by
                rw [← Matrix.dotProduct_mulVec]
            _ = star (Pi.single j (1 : 𝕜)) ⬝ᵥ (M *ᵥ Pi.single j (1 : 𝕜)) := by
                dsimp only [M]
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hM0, Matrix.zero_mulVec, dotProduct_zero]
        rw [hdot, RCLike.zero_re] at hpos
        exact lt_irrefl 0 hpos
      simpa [Matrix.mulVec_single] using congrFun hv0 i
    simpa using congrArg Matrix.conjTranspose hQH_zero
  set z : ℝ := RCLike.re M.trace
  have hz_pos : 0 < z := hM_psd.re_trace_pos_of_ne_zero hM_ne
  set σ₀ : Matrix n n 𝕜 := z⁻¹ • M
  have hM_tr : M.trace = (z : 𝕜) := by
    refine (RCLike.conj_eq_iff_re.mp ?_).symm
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hM_psd.isHermitian.eq]
  have hσ₀ : σ₀.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hM_psd.smul (inv_pos.mpr hz_pos).le, ?_⟩
    dsimp only [σ₀]
    rw [Matrix.trace_smul, hM_tr, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hz_pos.ne', RCLike.ofReal_one]
  have hPQ : P * Q = 0 := by
    dsimp only [Q]
    rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]
  have hdet_σ₀ : detectionRate σ₀ P = 0 := by
    rw [detectionRate_def]
    dsimp only [σ₀, M]
    rw [mul_smul_comm, ← Matrix.mul_assoc P (Q * ρ₁) Qᴴ, ← Matrix.mul_assoc P Q ρ₁, hPQ,
      zero_mul, zero_mul, smul_zero, Matrix.trace_zero, map_zero]
  set C : ℝ := RCLike.re (σ₀ * (cfc Real.log σ₀ - cfc Real.log ρ₁)).trace
  have h_lower : ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ genuineDetectionRate ρ₁ P lam := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ ?_
    have hopt := isDensityMatrix_optimalAttackerDensity1 ρ₁ hP_herm hlam.ne'
    rw [genuineDetectionRate_def, detectionRate_def]
    exact re_trace_mul_nonneg_of_posSemidef (posSemidef_of_isStarProjection hP) hopt.posSemidef
  have h_upper : ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0),
      genuineDetectionRate ρ₁ P lam ≤ lam * C := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ ?_
    have hle := genuineDetectionRate_le_detectionRate_add_mul hρ₁ hρ₁_pos hP_herm hlam hσ₀
    rwa [hdet_σ₀, zero_add] at hle
  have h_tend_upper : Filter.Tendsto (fun lam : ℝ ↦ lam * C)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Filter.Tendsto (fun lam : ℝ ↦ lam * C) (nhds 0) (nhds (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_upper h_lower h_upper

/-- Whenever two Hermitian matrices `ρ₁, ρ₀` commute, `ρ₁` commutes with the Helstrom positive
spectral projection `helstromProjection ρ₁ ρ₀ τ` for every threshold `τ`. -/
theorem commute_helstromProjection_of_commute {ρ₁ ρ₀ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsHermitian) (hρ₀ : ρ₀.IsHermitian) (hcomm : Commute ρ₁ ρ₀) (τ : ℝ) :
    Commute ρ₁ (helstromProjection ρ₁ ρ₀ τ) := by
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian := hρ₁.sub (hρ₀.smul (IsSelfAdjoint.all τ))
  have hcommΔ : (ρ₁ - τ • ρ₀) * ρ₁ = ρ₁ * (ρ₁ - τ • ρ₀) :=
    ((Commute.refl ρ₁).sub_left (hcomm.symm.smul_left τ)).eq
  rw [Commute, SemiconjBy, helstromProjection_def]
  exact (hΔ.cfc_mul_eq_mul_cfc hΔ hcommΔ _).symm

/-- Matrix exponential of a real multiple of an orthogonal projection `P`:
`exp(c • P) = (1 - P) + exp(c) • P`. -/
theorem exp_smul_of_isStarProjection {P : Matrix n n 𝕜} (hP : IsStarProjection P) (c : ℝ) :
    NormedSpace.exp (c • P) = (1 - P) + Real.exp c • P := by
  have hPs : IsSelfAdjoint P := hP.isSelfAdjoint
  have hPherm : P.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hPs
  have hcP : (c • P).IsHermitian := hPherm.smul (IsSelfAdjoint.all c)
  have hspec : spectrum ℝ P ⊆ {0, 1} :=
    (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hP).1
  rw [← hcP.cfc_exp, ← cfc_comp_smul c Real.exp P]
  have heq : cfc (fun x : ℝ ↦ Real.exp (c • x)) P =
      cfc (fun t : ℝ ↦ (1 : ℝ) + (Real.exp c - 1) * t) P := by
    refine cfc_congr fun t ht ↦ ?_
    rcases hspec ht with rfl | rfl <;> simp
  rw [heq, cfc_const_add (1 : ℝ) (fun t : ℝ ↦ (Real.exp c - 1) * t) P, map_one,
    cfc_const_mul (Real.exp c - 1) (fun t : ℝ ↦ t) P, cfc_id' ℝ P, sub_smul, one_smul]
  abel

/-- When a positive definite state `ρ₁` commutes with an orthogonal projection `P`, the
unnormalized attenuated state `exp(ln ρ₁ - lam⁻¹ • P)` decomposes as
`ρ₁ * (1 - P) + exp(-lam⁻¹) • (ρ₁ * P)`. -/
theorem exp_cfc_log_sub_smul_of_commute {ρ₁ P : Matrix n n 𝕜}
    (hρ₁_pos : ρ₁.PosDef) (hP : IsStarProjection P) (hcomm : Commute ρ₁ P) (lam : ℝ) :
    NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P) =
      ρ₁ * (1 - P) + Real.exp (-lam⁻¹) • (ρ₁ * P) := by
  have hcomm_log : Commute (cfc Real.log ρ₁) P :=
    hρ₁_pos.isHermitian.cfc_mul_eq_mul_cfc hρ₁_pos.isHermitian hcomm.eq Real.log
  have hsub : cfc Real.log ρ₁ - lam⁻¹ • P = cfc Real.log ρ₁ + (-lam⁻¹) • P := by
    rw [sub_eq_add_neg, neg_smul]
  rw [hsub, Matrix.exp_add_of_commute _ _ (hcomm_log.smul_right (-lam⁻¹)),
    hρ₁_pos.exp_cfc_log, exp_smul_of_isStarProjection hP (-lam⁻¹), mul_add, mul_smul_comm]

/-- Classical partition-function reduction: when `ρ₁` commutes with an orthogonal projection `P`,
`optimalPartitionFunction ρ₁ P lam = 1 - (1 - exp(-lam⁻¹)) * detectionRate ρ₁ P`. -/
theorem optimalPartitionFunction_of_commute {ρ₁ P : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : IsStarProjection P) (hcomm : Commute ρ₁ P) (lam : ℝ) :
    optimalPartitionFunction ρ₁ P lam =
      1 - (1 - Real.exp (-lam⁻¹)) * detectionRate ρ₁ P := by
  rw [optimalPartitionFunction_def, exp_cfc_log_sub_smul_of_commute hρ₁_pos hP hcomm lam,
    mul_sub, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_mul_comm ρ₁ P, map_add, map_sub, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, hρ₁.re_trace, detectionRate_def]
  ring

/-- Classical optimal-strategy reduction: when `ρ₁` commutes with an orthogonal projection `P`,
`optimalAttackerDensity1 ρ₁ P lam` attenuates the `P`-component by `exp(-lam⁻¹)` while preserving
the `(1 - P)`-component up to scalar normalization. -/
theorem optimalAttackerDensity1_of_commute {ρ₁ P : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : IsStarProjection P) (hcomm : Commute ρ₁ P) (lam : ℝ) :
    optimalAttackerDensity1 ρ₁ P lam =
      (1 - (1 - Real.exp (-lam⁻¹)) * detectionRate ρ₁ P)⁻¹ •
        (ρ₁ * (1 - P) + Real.exp (-lam⁻¹) • (ρ₁ * P)) := by
  rw [optimalAttackerDensity1_def, optimalPartitionFunction_of_commute hρ₁ hρ₁_pos hP hcomm lam,
    exp_cfc_log_sub_smul_of_commute hρ₁_pos hP hcomm lam]

/-- Classical genuine-detection-rate reduction: when `ρ₁` commutes with an orthogonal projection
`P`, `genuineDetectionRate ρ₁ P lam` reduces to the rational function
`(exp(-lam⁻¹) * detectionRate ρ₁ P) / (1 - (1 - exp(-lam⁻¹)) * detectionRate ρ₁ P)`. -/
theorem genuineDetectionRate_of_commute {ρ₁ P : Matrix n n 𝕜}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef)
    (hP : IsStarProjection P) (hcomm : Commute ρ₁ P) (lam : ℝ) :
    genuineDetectionRate ρ₁ P lam =
      (Real.exp (-lam⁻¹) * detectionRate ρ₁ P) /
        (1 - (1 - Real.exp (-lam⁻¹)) * detectionRate ρ₁ P) := by
  have hP_orth : P * (ρ₁ * (1 - P)) = 0 := by
    calc P * (ρ₁ * (1 - P)) = (P * ρ₁) * (1 - P) := (Matrix.mul_assoc P ρ₁ (1 - P)).symm
      _ = (ρ₁ * P) * (1 - P) := by rw [hcomm.eq]
      _ = ρ₁ * (P * (1 - P)) := Matrix.mul_assoc ρ₁ P (1 - P)
      _ = ρ₁ * 0 := by rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]
      _ = 0 := mul_zero ρ₁
  have hP_proj : P * (ρ₁ * P) = P * ρ₁ := by
    calc P * (ρ₁ * P) = (P * ρ₁) * P := (Matrix.mul_assoc P ρ₁ P).symm
      _ = (ρ₁ * P) * P := by rw [hcomm.eq]
      _ = ρ₁ * (P * P) := Matrix.mul_assoc ρ₁ P P
      _ = ρ₁ * P := by rw [hP.isIdempotentElem.eq]
      _ = P * ρ₁ := hcomm.eq
  rw [genuineDetectionRate_def, detectionRate_def, optimalAttackerDensity1_def,
    optimalPartitionFunction_of_commute hρ₁ hρ₁_pos hP hcomm lam,
    exp_cfc_log_sub_smul_of_commute hρ₁_pos hP hcomm lam,
    mul_smul_comm, mul_add, mul_smul_comm, hP_orth, zero_add, hP_proj,
    Matrix.trace_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, ← detectionRate_def, inv_mul_eq_div]

end LimitingRegimes

end Papers.arxiv_2211_02228
