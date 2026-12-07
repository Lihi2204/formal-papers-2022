module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v2),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2205_10673.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online CTH-RV Car-Following Parameter Estimation and Recursive Least Squares

This module formalizes, under standard Lean axioms, the online car-following parameter estimation
framework of `arXiv:2205.10673v2` used by the leading connected and automated vehicle (CAV) to
identify the longitudinal behavior of following human-driven vehicles (HDVs) in discrete time.

## Main declarations

* **CTH-RV car-following model and linear regressor representation**:
  `cthRvNextSpeed`, `cthRvVehicleNextSpeed`, `cthRvParamVec`, `cthRvRegressor`,
  `cthRvRegressor_congr_of_informationSet_eq`, `cthRvVehicleNextSpeed_eq_linear_combination`,
  `cthRvVehicleNextSpeed_eq_dotProduct`, and parameter recovery maps `recoveredEta`, `recoveredNu`,
  and `recoveredRho` with exact round-trip identities (`recoveredEta_cthRvParamVec`,
  `recoveredNu_cthRvParamVec`, `recoveredRho_cthRvParamVec`, `cthRvParamVec_recovered`).
* **Exponentially weighted batch least squares**:
  `linearPredict`, `weightedLsCost`, `weightedGramMatrix`, `weightedMomentVec`,
  `weightedLsEstimate`, and `unweightedLsEstimate`, with `isSymm_weightedGramMatrix`,
  `isHermitian_weightedGramMatrix`, `posSemidef_weightedGramMatrix`, `weightedLsCost_expansion`,
  `weightedLsCost_eq_add_quad_of_normal_eq`, `isMinOn_weightedLsCost_iff_normal_eq`,
  `weightedLsEstimate_unique_minimizer_of_isUnit`, `weightedLsEstimate_unique_minimizer`, and
  `counterexample_unweightedLsEstimate_not_optimal`.
* **Recursive Least Squares (RLS) algorithm and regularized optimality**:
  `rlsDenom`, `rlsPredictedOutput`, `rlsGain`, `rlsNextParam`, `rlsNextCov`, `rlsSeq`,
  `rlsParamSeq`, `rlsCovSeq`, and `regularizedWeightedLsCost`, with `rlsDenom_pos`,
  `rlsPrecisionUpdate_posDef`, `rlsNextCov_eq_inv`, `rlsNextCov_posDef`, `rlsNextCov_inv`,
  `rlsNextCov_mulVec_eq_rlsGain`, `rlsNextCov_inv_mulVec_rlsNextParam`, `rlsCovSeq_inv`,
  `rlsCovSeq_inv_mulVec_rlsParamSeq`, `rlsParamSeq_eq_closedForm`,
  `regularizedWeightedLsCost_eq_add_quad`, `rlsParamSeq_unique_minimizer`,
  `rlsParamSeq_sub_true_of_linear`, `rlsParamSeq_eq_true_of_init_eq`, `cthRvRlsParamError`,
  `simInitParamVec`, `simInitCovMatrix`, `simInitCovMatrix_posDef`, and
  `rlsCovSeq_simInitCovMatrix_posDef`.

## Source correspondence

* `main.tex`, and `\label{fig:estimation}`:
  `cthRvNextSpeed`, `cthRvVehicleNextSpeed`, `cthRvParamVec`, `cthRvRegressor`,
  `cthRvVehicleNextSpeed_eq_linear_combination`, `cthRvVehicleNextSpeed_eq_dotProduct`,
  `recoveredEta`, `recoveredNu`, `recoveredRho`.
* `main.tex`, `\label{eq:least-squares}` and
  `\label{eq:least_squares_sol}`: `linearPredict`, `weightedLsCost`, `weightedGramMatrix`,
  `weightedMomentVec`, `weightedLsEstimate`, `unweightedLsEstimate`,
  `isMinOn_weightedLsCost_iff_normal_eq`, `weightedLsEstimate_unique_minimizer`,
  `counterexample_unweightedLsEstimate_not_optimal`.
* `main.tex`, `\label{eq:rls}` and `\label{sec:sim}`:
  `rlsDenom`, `rlsPredictedOutput`, `rlsGain`, `rlsNextParam`, `rlsNextCov`, `rlsSeq`,
  `rlsParamSeq`, `rlsCovSeq`, `rlsPrecisionUpdate_posDef`, `rlsNextCov_eq_inv`,
  `rlsNextCov_posDef`, `rlsNextCov_mulVec_eq_rlsGain`, `regularizedWeightedLsCost`,
  `rlsParamSeq_unique_minimizer`, `rlsParamSeq_sub_true_of_linear`, `simInitParamVec`,
  `simInitCovMatrix`.

## Formalization Notes

* In `main.tex` (`arXiv:2205.10673v2`), the batch least-squares
  objective `\eqref{eq:least-squares}` includes exponential forgetting weights `\xi^{H^e - k}` for
  `\xi \in [0, 1]`, whereas the displayed closed-form expression `\eqref{eq:least_squares_sol}`
  writes the unweighted normal-equation estimator
  `\bigl[\sum_{k=1}^{H^e} \boldsymbol{\phi}_i(k)\boldsymbol{\phi}_i^T(k)\bigr]^{-1}
  \sum_{k=1}^{H^e} \boldsymbol{\phi}_i(k) v_i(k)`, omitting the weights `\xi^{H^e - k}`. When
  `\xi = 1` (as in the numerical simulations), the two formulas coincide
  (`weightedLsEstimate_one`); when `\xi \in (0, 1)`, the exact analytical minimizer is
  `weightedLsEstimate` and `counterexample_unweightedLsEstimate_not_optimal` exhibits a safe,
  constraint-admissible 5-step CTH-RV vehicle trajectory at `\xi = 1/2` with positive-definite
  weighted and unweighted Gram matrices on which `unweightedLsEstimate` achieves strictly larger
  weighted least-squares cost than `weightedLsEstimate`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10673

open scoped Matrix

/-! ### 1. CTH-RV Car-Following Model and Linear Regressor Representation -/

/-- Discrete-time Constant Time Headway Relative Velocity (CTH-RV) next-step speed update
`v + \eta (\Delta p - \rho v) \tau + \nu (v_{\mathrm{pred}} - v) \tau`. -/
def cthRvNextSpeed (τ η ν ρ vCurr Δp vPred : ℝ) : ℝ :=
  vCurr + η * (Δp - ρ * vCurr) * τ + ν * (vPred - vCurr) * τ

theorem cthRvNextSpeed_def (τ η ν ρ vCurr Δp vPred : ℝ) :
    cthRvNextSpeed τ η ν ρ vCurr Δp vPred =
      vCurr + η * (Δp - ρ * vCurr) * τ + ν * (vPred - vCurr) * τ := rfl

@[simp, grind =]
theorem cthRvNextSpeed_apply (τ η ν ρ vCurr Δp vPred : ℝ) :
    cthRvNextSpeed τ η ν ρ vCurr Δp vPred =
      vCurr + η * (Δp - ρ * vCurr) * τ + ν * (vPred - vCurr) * τ := rfl

/-- At desired spacing `\Delta p = \rho v` and zero speed gap `v_{\mathrm{pred}} = v`,
`cthRvNextSpeed` preserves speed `v`. -/
theorem cthRvNextSpeed_equilibrium (τ η ν ρ vCurr : ℝ) :
    cthRvNextSpeed τ η ν ρ vCurr (ρ * vCurr) vCurr = vCurr := by simp

/-- Discrete forward-difference acceleration implied by `cthRvNextSpeed` when `\tau \ne 0`. -/
theorem cthRvNextSpeed_sub_div_step {τ : ℝ} (hτ : τ ≠ 0) (η ν ρ vCurr Δp vPred : ℝ) :
    (cthRvNextSpeed τ η ν ρ vCurr Δp vPred - vCurr) / τ =
      η * (Δp - ρ * vCurr) + ν * (vPred - vCurr) := by
  rw [cthRvNextSpeed_def]; field_simp [hτ]; ring

/-- Strict monotonicity of `cthRvNextSpeed` in headway `\Delta p` (`0 < \tau`, `0 < \eta`). -/
theorem strictMono_cthRvNextSpeed_headway {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (ν ρ vCurr vPred : ℝ) :
    StrictMono (fun Δp ↦ cthRvNextSpeed τ η ν ρ vCurr Δp vPred) := fun _ _ _ ↦ by
  simp only [cthRvNextSpeed_def]; have := mul_pos hη hτ; nlinarith

/-- Strict monotonicity of `cthRvNextSpeed` in `v_{\mathrm{pred}}` (`0 < \tau`, `0 < \nu`). -/
theorem strictMono_cthRvNextSpeed_predSpeed {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν)
    (η ρ vCurr Δp : ℝ) :
    StrictMono (fun vPred ↦ cthRvNextSpeed τ η ν ρ vCurr Δp vPred) := fun _ _ _ ↦ by
  simp only [cthRvNextSpeed_def]; have := mul_pos hν hτ; nlinarith

/-- Vehicle-indexed discrete-time CTH-RV speed update for vehicle `i` at step `k`. -/
def cthRvVehicleNextSpeed (τ lc : ℝ) (η ν ρ : ℕ → ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) : ℝ :=
  cthRvNextSpeed τ (η i) (ν i) (ρ i) (v i k) (headway lc p i k) (v (i - 1) k)

theorem cthRvVehicleNextSpeed_def (τ lc : ℝ) (η ν ρ : ℕ → ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvVehicleNextSpeed τ lc η ν ρ p v i k =
      cthRvNextSpeed τ (η i) (ν i) (ρ i) (v i k) (headway lc p i k) (v (i - 1) k) := rfl

@[simp, grind =]
theorem cthRvVehicleNextSpeed_apply (τ lc : ℝ) (η ν ρ : ℕ → ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvVehicleNextSpeed τ lc η ν ρ p v i k =
      v i k + η i * (headway lc p i k - ρ i * v i k) * τ +
        ν i * (v (i - 1) k - v i k) * τ := rfl

/-- Reformulation of `cthRvVehicleNextSpeed` in terms of `approachRate`. -/
theorem cthRvVehicleNextSpeed_eq_add_approachRate (τ lc : ℝ) (η ν ρ : ℕ → ℝ)
    (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvVehicleNextSpeed τ lc η ν ρ p v i k =
      v i k + η i * (headway lc p i k - ρ i * v i k) * τ +
        ν i * approachRate v i k * τ := by
  rw [cthRvVehicleNextSpeed_apply, approachRate_apply]

/-- Reparameterized CTH-RV parameter vector
`\boldsymbol{\gamma} = [1 - (\eta \rho + \nu)\tau, \eta \tau, \nu \tau]^T \in \mathbb{R}^3`. -/
def cthRvParamVec (τ η ν ρ : ℝ) : Fin 3 → ℝ := ![1 - (η * ρ + ν) * τ, η * τ, ν * τ]

theorem cthRvParamVec_def (τ η ν ρ : ℝ) :
    cthRvParamVec τ η ν ρ = ![1 - (η * ρ + ν) * τ, η * τ, ν * τ] := rfl

@[simp, grind =]
theorem cthRvParamVec_zero (τ η ν ρ : ℝ) : cthRvParamVec τ η ν ρ 0 = 1 - (η * ρ + ν) * τ := rfl
@[simp, grind =]
theorem cthRvParamVec_one (τ η ν ρ : ℝ) : cthRvParamVec τ η ν ρ 1 = η * τ := rfl
@[simp, grind =]
theorem cthRvParamVec_two (τ η ν ρ : ℝ) : cthRvParamVec τ η ν ρ 2 = ν * τ := rfl

/-- Three-component CTH-RV regressor vector
`\boldsymbol{\phi}_i(k) = [v_i(k), \Delta p_i(k), v_{i-1}(k)]^T \in \mathbb{R}^3`. -/
def cthRvRegressor (lc : ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) : Fin 3 → ℝ :=
  ![v i k, headway lc p i k, v (i - 1) k]

theorem cthRvRegressor_def (lc : ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvRegressor lc p v i k = ![v i k, headway lc p i k, v (i - 1) k] := rfl

@[simp, grind =]
theorem cthRvRegressor_zero (lc : ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvRegressor lc p v i k 0 = v i k := rfl
@[simp, grind =]
theorem cthRvRegressor_one (lc : ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvRegressor lc p v i k 1 = headway lc p i k := rfl
@[simp, grind =]
theorem cthRvRegressor_two (lc : ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvRegressor lc p v i k 2 = v (i - 1) k := rfl

/-- Zero-delay state snapshot `informationSet N p v k` uniquely determines `cthRvRegressor` for
every vehicle `i \in vehicleSet N`. -/
theorem cthRvRegressor_congr_of_informationSet_eq {N i k : ℕ} {p₁ v₁ p₂ v₂ : ℕ → ℕ → ℝ}
    (lc : ℝ) (hI : informationSet N p₁ v₁ k = informationSet N p₂ v₂ k)
    (hi : i ∈ vehicleSet N) :
    cthRvRegressor lc p₁ v₁ i k = cthRvRegressor lc p₂ v₂ i k := by
  have hobs := observables_congr_of_informationSet_eq hI
  have hiN := mem_vehicleSet.mp hi
  have hipred : i - 1 ∈ vehicleSet N := mem_vehicleSet.mpr (by omega)
  ext j; fin_cases j
  · exact (hobs.1 i hi).2
  · change headway lc p₁ i k = headway lc p₂ i k; exact hobs.2.1 lc i hi
  · exact (hobs.1 (i - 1) hipred).2

/-- Inner-product form of `cthRvNextSpeed` against `[v, \Delta p, v_{\mathrm{pred}}]`. -/
theorem cthRvNextSpeed_eq_dotProduct (τ η ν ρ vCurr Δp vPred : ℝ) :
    cthRvNextSpeed τ η ν ρ vCurr Δp vPred = cthRvParamVec τ η ν ρ ⬝ᵥ ![vCurr, Δp, vPred] := by
  simp only [cthRvNextSpeed_def, dotProduct, Fin.sum_univ_three, cthRvParamVec_zero,
    cthRvParamVec_one, cthRvParamVec_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change vCurr + η * (Δp - ρ * vCurr) * τ + ν * (vPred - vCurr) * τ =
    (1 - (η * ρ + ν) * τ) * vCurr + η * τ * Δp + ν * τ * vPred
  ring

/-- Coordinatewise linear-in-parameters representation of `cthRvVehicleNextSpeed`. -/
theorem cthRvVehicleNextSpeed_eq_linear_combination (τ lc : ℝ) (η ν ρ : ℕ → ℝ)
    (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvVehicleNextSpeed τ lc η ν ρ p v i k =
      cthRvParamVec τ (η i) (ν i) (ρ i) 0 * v i k +
        cthRvParamVec τ (η i) (ν i) (ρ i) 1 * headway lc p i k +
        cthRvParamVec τ (η i) (ν i) (ρ i) 2 * v (i - 1) k := by
  rw [cthRvVehicleNextSpeed_apply, cthRvParamVec_zero, cthRvParamVec_one, cthRvParamVec_two]; ring

/-- Exact inner-product regression identity `v_i(k + 1) = \boldsymbol{\gamma}_i^T
\boldsymbol{\phi}_i(k)` for the CTH-RV car-following update. -/
theorem cthRvVehicleNextSpeed_eq_dotProduct (τ lc : ℝ) (η ν ρ : ℕ → ℝ)
    (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    cthRvVehicleNextSpeed τ lc η ν ρ p v i k =
      cthRvParamVec τ (η i) (ν i) (ρ i) ⬝ᵥ cthRvRegressor lc p v i k := by
  rw [cthRvVehicleNextSpeed_def, cthRvRegressor_def]
  exact cthRvNextSpeed_eq_dotProduct τ (η i) (ν i) (ρ i) (v i k) (headway lc p i k) (v (i - 1) k)

/-- Recovery of headway gain `\eta = \gamma_2 / \tau` from a CTH-RV parameter vector `\gamma`. -/
noncomputable def recoveredEta (τ : ℝ) (γ : Fin 3 → ℝ) : ℝ := γ 1 / τ
theorem recoveredEta_def (τ : ℝ) (γ : Fin 3 → ℝ) : recoveredEta τ γ = γ 1 / τ := rfl
@[simp, grind =]
theorem recoveredEta_apply (τ : ℝ) (γ : Fin 3 → ℝ) : recoveredEta τ γ = γ 1 / τ := rfl

/-- Recovery of approach-rate gain `\nu = \gamma_3 / \tau` from `\gamma`. -/
noncomputable def recoveredNu (τ : ℝ) (γ : Fin 3 → ℝ) : ℝ := γ 2 / τ
theorem recoveredNu_def (τ : ℝ) (γ : Fin 3 → ℝ) : recoveredNu τ γ = γ 2 / τ := rfl
@[simp, grind =]
theorem recoveredNu_apply (τ : ℝ) (γ : Fin 3 → ℝ) : recoveredNu τ γ = γ 2 / τ := rfl

/-- Recovery of desired safe time headway `\rho = (1 - \gamma_1 - \gamma_3) / \gamma_2`. -/
noncomputable def recoveredRho (γ : Fin 3 → ℝ) : ℝ := (1 - γ 0 - γ 2) / γ 1
theorem recoveredRho_def (γ : Fin 3 → ℝ) : recoveredRho γ = (1 - γ 0 - γ 2) / γ 1 := rfl
@[simp, grind =]
theorem recoveredRho_apply (γ : Fin 3 → ℝ) : recoveredRho γ = (1 - γ 0 - γ 2) / γ 1 := rfl

/-- Exact recovery of `\eta` from `cthRvParamVec \tau \eta \nu \rho` when `\tau \ne 0`. -/
theorem recoveredEta_cthRvParamVec {τ : ℝ} (hτ : τ ≠ 0) (η ν ρ : ℝ) :
    recoveredEta τ (cthRvParamVec τ η ν ρ) = η := by
  rw [recoveredEta_def, cthRvParamVec_one, mul_div_cancel_right₀ η hτ]

/-- Exact recovery of `\nu` from `cthRvParamVec \tau \eta \nu \rho` when `\tau \ne 0`. -/
theorem recoveredNu_cthRvParamVec {τ : ℝ} (hτ : τ ≠ 0) (η ν ρ : ℝ) :
    recoveredNu τ (cthRvParamVec τ η ν ρ) = ν := by
  rw [recoveredNu_def, cthRvParamVec_two, mul_div_cancel_right₀ ν hτ]

/-- Exact recovery of `\rho` from `cthRvParamVec` (`\tau \ne 0`, `\eta \ne 0`). -/
theorem recoveredRho_cthRvParamVec {τ η : ℝ} (hτ : τ ≠ 0) (hη : η ≠ 0) (ν ρ : ℝ) :
    recoveredRho (cthRvParamVec τ η ν ρ) = ρ := by
  rw [recoveredRho_def, cthRvParamVec_zero, cthRvParamVec_one, cthRvParamVec_two]
  have hprod : η * τ ≠ 0 := mul_ne_zero hη hτ
  field_simp [hprod]; ring

/-- Inverse round-trip identity reconstructing any `\gamma \in \mathbb{R}^3` with `\gamma_2 \ne 0`
from `(recoveredEta \tau \gamma, recoveredNu \tau \gamma, recoveredRho \gamma)` (`\tau \ne 0`). -/
theorem cthRvParamVec_recovered {τ : ℝ} (hτ : τ ≠ 0) {γ : Fin 3 → ℝ} (hγ₁ : γ 1 ≠ 0) :
    cthRvParamVec τ (recoveredEta τ γ) (recoveredNu τ γ) (recoveredRho γ) = γ := by
  ext j; fin_cases j
  · change 1 - (recoveredEta τ γ * recoveredRho γ + recoveredNu τ γ) * τ = γ 0
    rw [recoveredEta_def, recoveredNu_def, recoveredRho_def]; field_simp [hτ, hγ₁]; ring
  · change recoveredEta τ γ * τ = γ 1; rw [recoveredEta_def, div_mul_cancel₀ _ hτ]
  · change recoveredNu τ γ * τ = γ 2; rw [recoveredNu_def, div_mul_cancel₀ _ hτ]

/-! ### 2. Exponentially Weighted Batch Least Squares and Source Discrepancy -/

/-- Linear regressor prediction `\hat{y}(\gamma, \phi) = \gamma^T \phi` on `\mathbb{R}^d`. -/
def linearPredict {d : ℕ} (γ φ : Fin d → ℝ) : ℝ := γ ⬝ᵥ φ
theorem linearPredict_def {d : ℕ} (γ φ : Fin d → ℝ) : linearPredict γ φ = γ ⬝ᵥ φ := rfl
@[simp, grind =]
theorem linearPredict_apply {d : ℕ} (γ φ : Fin d → ℝ) : linearPredict γ φ = γ ⬝ᵥ φ := rfl

/-- Exponentially weighted batch least-squares objective
`\frac{1}{2} \sum_{k=1}^{H^e} \xi^{H^e - k} (y_k - \gamma^T \phi_k)^2`. -/
noncomputable def weightedLsCost {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (γ : Fin d → ℝ) : ℝ :=
  (1 / 2) * ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * (y k - linearPredict γ (φ k)) ^ 2

theorem weightedLsCost_def {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (γ : Fin d → ℝ) :
    weightedLsCost He ξ φ y γ =
      (1 / 2) * ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * (y k - linearPredict γ (φ k)) ^ 2 := rfl

@[simp]
theorem weightedLsCost_zero {d : ℕ} (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (γ : Fin d → ℝ) :
    weightedLsCost 0 ξ φ y γ = 0 := by simp [weightedLsCost_def]

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (He : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (He + 1), f k = (∑ k ∈ Finset.Icc 1 He, f k) + f (He + 1) := by
  have hins : Finset.Icc 1 (He + 1) = insert (He + 1) (Finset.Icc 1 He) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : He + 1 ∉ Finset.Icc 1 He := by simp only [Finset.mem_Icc]; omega
  rw [hins, Finset.sum_insert hnotmem, add_comm]

/-- One-step horizon recursion for `weightedLsCost`. -/
theorem weightedLsCost_succ {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (γ : Fin d → ℝ) :
    weightedLsCost (He + 1) ξ φ y γ =
      ξ * weightedLsCost He ξ φ y γ +
        (1 / 2) * (y (He + 1) - linearPredict γ (φ (He + 1))) ^ 2 := by
  rw [weightedLsCost_def, weightedLsCost_def, sum_Icc_one_succ]
  have hpow : ∑ k ∈ Finset.Icc 1 He, ξ ^ (He + 1 - k) * (y k - linearPredict γ (φ k)) ^ 2 =
      ξ * ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * (y k - linearPredict γ (φ k)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := (Finset.mem_Icc.mp hk).2
    rw [show He + 1 - k = (He - k) + 1 by omega, pow_succ]; ring
  rw [hpow, Nat.sub_self, pow_zero, one_mul]; ring

/-- Nonnegativity of `weightedLsCost` for nonnegative forgetting factors `0 \le \xi`. -/
theorem weightedLsCost_nonneg {d : ℕ} (He : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) (φ : ℕ → Fin d → ℝ)
    (y : ℕ → ℝ) (γ : Fin d → ℝ) : 0 ≤ weightedLsCost He ξ φ y γ := by
  rw [weightedLsCost_def]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hξ _) (sq_nonneg _))

/-- Zero batch residual cost on exact noiseless linear measurements `y_k = \gamma^T \phi_k`. -/
theorem weightedLsCost_eq_zero_of_linear {d : ℕ} {He : ℕ} (ξ : ℝ) {φ : ℕ → Fin d → ℝ}
    {y : ℕ → ℝ} {γ : Fin d → ℝ} (hy : ∀ k ∈ Finset.Icc 1 He, y k = γ ⬝ᵥ φ k) :
    weightedLsCost He ξ φ y γ = 0 := by
  rw [weightedLsCost_def]
  suffices h : ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * (y k - linearPredict γ (φ k)) ^ 2 = 0 by
    rw [h, mul_zero]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [linearPredict_apply, hy k hk, sub_self]; ring

/-- Exponentially weighted Gram matrix `\sum_{k=1}^{H^e} \xi^{H^e - k} \phi_k \phi_k^T`. -/
def weightedGramMatrix {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ Finset.Icc 1 He, (ξ ^ (He - k)) • Matrix.vecMulVec (φ k) (φ k)

theorem weightedGramMatrix_def {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) :
    weightedGramMatrix He ξ φ =
      ∑ k ∈ Finset.Icc 1 He, (ξ ^ (He - k)) • Matrix.vecMulVec (φ k) (φ k) := rfl

@[simp]
theorem weightedGramMatrix_zero {d : ℕ} (ξ : ℝ) (φ : ℕ → Fin d → ℝ) :
    weightedGramMatrix 0 ξ φ = 0 := by simp [weightedGramMatrix_def]

/-- One-step horizon update for `weightedGramMatrix`. -/
theorem weightedGramMatrix_succ {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) :
    weightedGramMatrix (He + 1) ξ φ =
      ξ • weightedGramMatrix He ξ φ + Matrix.vecMulVec (φ (He + 1)) (φ (He + 1)) := by
  rw [weightedGramMatrix_def, weightedGramMatrix_def, sum_Icc_one_succ, Nat.sub_self, pow_zero,
    one_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := (Finset.mem_Icc.mp hk).2
  rw [show He + 1 - k = (He - k) + 1 by omega, pow_succ', smul_smul]

/-- Unweighted specialization `\xi = 1` of `weightedGramMatrix`. -/
theorem weightedGramMatrix_one {d : ℕ} (He : ℕ) (φ : ℕ → Fin d → ℝ) :
    weightedGramMatrix He 1 φ = ∑ k ∈ Finset.Icc 1 He, Matrix.vecMulVec (φ k) (φ k) := by
  simp [weightedGramMatrix_def]

/-- Exponentially weighted moment vector `\sum_{k=1}^{H^e} \xi^{H^e - k} y_k \phi_k`. -/
def weightedMomentVec {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) : Fin d → ℝ :=
  ∑ k ∈ Finset.Icc 1 He, (ξ ^ (He - k) * y k) • φ k

theorem weightedMomentVec_def {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    weightedMomentVec He ξ φ y = ∑ k ∈ Finset.Icc 1 He, (ξ ^ (He - k) * y k) • φ k := rfl

@[simp]
theorem weightedMomentVec_zero {d : ℕ} (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    weightedMomentVec 0 ξ φ y = 0 := by simp [weightedMomentVec_def]

/-- One-step horizon update for `weightedMomentVec`. -/
theorem weightedMomentVec_succ {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    weightedMomentVec (He + 1) ξ φ y =
      ξ • weightedMomentVec He ξ φ y + y (He + 1) • φ (He + 1) := by
  rw [weightedMomentVec_def, weightedMomentVec_def, sum_Icc_one_succ, Nat.sub_self, pow_zero,
    one_mul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := (Finset.mem_Icc.mp hk).2
  rw [show He + 1 - k = (He - k) + 1 by omega, pow_succ', smul_smul, mul_assoc]

/-- Unweighted specialization `\xi = 1` of `weightedMomentVec`. -/
theorem weightedMomentVec_one {d : ℕ} (He : ℕ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    weightedMomentVec He 1 φ y = ∑ k ∈ Finset.Icc 1 He, y k • φ k := by
  simp [weightedMomentVec_def]

/-- Analytical weighted least-squares estimator `(weightedGramMatrix He \xi \phi)^{-1} *ᵥ b`. -/
noncomputable def weightedLsEstimate {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ)
    (y : ℕ → ℝ) : Fin d → ℝ :=
  (weightedGramMatrix He ξ φ)⁻¹ *ᵥ weightedMomentVec He ξ φ y

theorem weightedLsEstimate_def {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    weightedLsEstimate He ξ φ y =
      (weightedGramMatrix He ξ φ)⁻¹ *ᵥ weightedMomentVec He ξ φ y := rfl

/-- Literal unweighted least-squares estimator corresponding to `\xi = 1`. -/
noncomputable def unweightedLsEstimate {d : ℕ} (He : ℕ) (φ : ℕ → Fin d → ℝ)
    (y : ℕ → ℝ) : Fin d → ℝ :=
  (weightedGramMatrix He 1 φ)⁻¹ *ᵥ weightedMomentVec He 1 φ y

theorem unweightedLsEstimate_def {d : ℕ} (He : ℕ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    unweightedLsEstimate He φ y =
      (weightedGramMatrix He 1 φ)⁻¹ *ᵥ weightedMomentVec He 1 φ y := rfl

/-- Explicit unweighted sum formula `\bigl(\sum_{k=1}^{H^e} \phi_k \phi_k^T\bigr)^{-1}
\sum_{k=1}^{H^e} y_k \phi_k` for `unweightedLsEstimate`. -/
theorem unweightedLsEstimate_eq_sum_inv_mulVec {d : ℕ} (He : ℕ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    unweightedLsEstimate He φ y =
      (∑ k ∈ Finset.Icc 1 He, Matrix.vecMulVec (φ k) (φ k))⁻¹ *ᵥ
        ∑ k ∈ Finset.Icc 1 He, y k • φ k := by
  rw [unweightedLsEstimate_def, weightedGramMatrix_one, weightedMomentVec_one]

/-- At `\xi = 1`, `weightedLsEstimate` coincides with `unweightedLsEstimate`. -/
@[simp]
theorem weightedLsEstimate_one {d : ℕ} (He : ℕ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    weightedLsEstimate He 1 φ y = unweightedLsEstimate He φ y := rfl

private lemma vecMulVec_mulVec {d : ℕ} (u v x : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; change ∑ j : Fin d, (u i * v j) * x j = (∑ j : Fin d, v j * x j) * u i
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mulVec {d : ℕ} {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : (∑ k ∈ s, M k) *ᵥ x = ∑ k ∈ s, M k *ᵥ x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_mulVec, ih]

/-- Action of `weightedGramMatrix` on a vector `v \in \mathbb{R}^d`. -/
theorem weightedGramMatrix_mulVec {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (v : Fin d → ℝ) :
    weightedGramMatrix He ξ φ *ᵥ v =
      ∑ k ∈ Finset.Icc 1 He, (ξ ^ (He - k) * (φ k ⬝ᵥ v)) • φ k := by
  rw [weightedGramMatrix_def, sum_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul]

/-- Quadratic form `v^T G v = \sum_{k=1}^{H^e} \xi^{H^e - k} (v^T \phi_k)^2`. -/
theorem dotProduct_weightedGramMatrix_mulVec {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ)
    (v : Fin d → ℝ) :
    v ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ v) =
      ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * (v ⬝ᵥ φ k) ^ 2 := by
  rw [weightedGramMatrix_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (φ k) v]; ring

/-- Inner product of any vector `v` against `weightedMomentVec`. -/
theorem dotProduct_weightedMomentVec {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ)
    (y : ℕ → ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ weightedMomentVec He ξ φ y =
      ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * y k * (v ⬝ᵥ φ k) := by
  rw [weightedMomentVec_def, dotProduct_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [dotProduct_smul, smul_eq_mul]

/-- Under noiseless linear observations `y_k = \gamma_{\mathrm{true}}^T \phi_k`,
`weightedMomentVec` equals `weightedGramMatrix *ᵥ \gamma_{\mathrm{true}}`. -/
theorem weightedMomentVec_of_linear {d : ℕ} {He : ℕ} (ξ : ℝ) {φ : ℕ → Fin d → ℝ}
    {y : ℕ → ℝ} {γTrue : Fin d → ℝ} (hy : ∀ k ∈ Finset.Icc 1 He, y k = γTrue ⬝ᵥ φ k) :
    weightedMomentVec He ξ φ y = weightedGramMatrix He ξ φ *ᵥ γTrue := by
  rw [weightedMomentVec_def, weightedGramMatrix_mulVec]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hy k hk, dotProduct_comm γTrue (φ k)]

/-- Symmetry (`IsSymm`) of `weightedGramMatrix`. -/
theorem isSymm_weightedGramMatrix {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) :
    (weightedGramMatrix He ξ φ).IsSymm := by
  ext i j
  simp only [weightedGramMatrix_def, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Hermitian symmetry (`IsHermitian`) of `weightedGramMatrix` over `\mathbb{R}`. -/
theorem isHermitian_weightedGramMatrix {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) :
    (weightedGramMatrix He ξ φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_weightedGramMatrix He ξ φ

/-- Positive semidefiniteness of `weightedGramMatrix` for every `0 \le \xi`. -/
theorem posSemidef_weightedGramMatrix {d : ℕ} (He : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (φ : ℕ → Fin d → ℝ) : (weightedGramMatrix He ξ φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_weightedGramMatrix He ξ φ, fun x ↦ ?_⟩
  simp only [star_trivial]; rw [dotProduct_weightedGramMatrix_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hξ _) (sq_nonneg _)

/-- Exact second-order expansion of `weightedLsCost` around `\gamma_0 \in \mathbb{R}^d`. -/
theorem weightedLsCost_expansion {d : ℕ} (He : ℕ) (ξ : ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (γ₀ γ : Fin d → ℝ) :
    weightedLsCost He ξ φ y γ =
      weightedLsCost He ξ φ y γ₀ +
        (γ - γ₀) ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ γ₀ - weightedMomentVec He ξ φ y) +
        (1 / 2) * ((γ - γ₀) ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ (γ - γ₀))) := by
  have hlin : (γ - γ₀) ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ γ₀ - weightedMomentVec He ξ φ y) =
      (∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * (γ₀ ⬝ᵥ φ k) * ((γ - γ₀) ⬝ᵥ φ k)) -
        ∑ k ∈ Finset.Icc 1 He, ξ ^ (He - k) * y k * ((γ - γ₀) ⬝ᵥ φ k) := by
    rw [dotProduct_sub, dotProduct_weightedMomentVec, weightedGramMatrix_mulVec, dotProduct_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (φ k) γ₀]
  rw [weightedLsCost_def, weightedLsCost_def, hlin, dotProduct_weightedGramMatrix_mulVec]
  have hpoint : ∀ k : ℕ, ξ ^ (He - k) * (y k - linearPredict γ (φ k)) ^ 2 =
      ξ ^ (He - k) * (y k - linearPredict γ₀ (φ k)) ^ 2 +
        2 * (ξ ^ (He - k) * (γ₀ ⬝ᵥ φ k) * ((γ - γ₀) ⬝ᵥ φ k) -
          ξ ^ (He - k) * y k * ((γ - γ₀) ⬝ᵥ φ k)) +
        ξ ^ (He - k) * ((γ - γ₀) ⬝ᵥ φ k) ^ 2 := fun k ↦ by
    simp only [linearPredict_apply, sub_dotProduct γ γ₀ (φ k)]; ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-- **Quadratic excess identity**: if `G \gamma_0 = b`, then `weightedLsCost` equals its value at
`\gamma_0` plus `\frac{1}{2} (\gamma - \gamma_0)^T G (\gamma - \gamma_0)`. -/
theorem weightedLsCost_eq_add_quad_of_normal_eq {d : ℕ} {He : ℕ} {ξ : ℝ}
    {φ : ℕ → Fin d → ℝ} {y : ℕ → ℝ} {γ₀ : Fin d → ℝ}
    (hγ₀ : weightedGramMatrix He ξ φ *ᵥ γ₀ = weightedMomentVec He ξ φ y) (γ : Fin d → ℝ) :
    weightedLsCost He ξ φ y γ =
      weightedLsCost He ξ φ y γ₀ +
        (1 / 2) * ((γ - γ₀) ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ (γ - γ₀))) := by
  rw [weightedLsCost_expansion He ξ φ y γ₀ γ, hγ₀, sub_self, dotProduct_zero, add_zero]

private lemma eq_zero_of_quad_upper_bound {d : ℕ} {g : Fin d → ℝ} {M : ℝ}
    (h : ∀ t : ℝ, 0 ≤ -(t * (g ⬝ᵥ g)) + (1 / 2) * t ^ 2 * M) : g = 0 := by
  by_contra hg
  have hpos : 0 < g ⬝ᵥ g := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    exact (mul_self_pos.mpr hi).trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (g j)) (Finset.mem_univ i))
  set S : ℝ := g ⬝ᵥ g
  have hden : 0 < |M| + 1 := by positivity
  set t : ℝ := S / (|M| + 1)
  have ht : 0 < t := div_pos hpos hden
  have hle := h t
  have hbound : (1 / 2) * t ^ 2 * M ≤ (1 / 2) * t ^ 2 * |M| :=
    mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity)
  have hlt : t * |M| < 2 * S := by
    have habs_lt : |M| < 2 * (|M| + 1) := by linarith [abs_nonneg M]
    calc t * |M| = S * |M| / (|M| + 1) := div_mul_eq_mul_div S (|M| + 1) |M|
      _ < S * (2 * (|M| + 1)) / (|M| + 1) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left habs_lt hpos) hden
      _ = 2 * S := by field_simp [hden.ne']
  nlinarith

/-- **Normal-equations optimality equivalence**: for `0 \le \xi`, `\gamma_0` globally minimizes
`weightedLsCost` on `\mathbb{R}^d` iff `weightedGramMatrix He \xi \phi *ᵥ \gamma_0 =
weightedMomentVec He \xi \phi y`. -/
theorem isMinOn_weightedLsCost_iff_normal_eq {d : ℕ} {He : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (γ₀ : Fin d → ℝ) :
    IsMinOn (weightedLsCost He ξ φ y) Set.univ γ₀ ↔
      weightedGramMatrix He ξ φ *ᵥ γ₀ = weightedMomentVec He ξ φ y := by
  constructor
  · intro hmin
    set g : Fin d → ℝ := weightedGramMatrix He ξ φ *ᵥ γ₀ - weightedMomentVec He ξ φ y
    suffices hg : g = 0 from sub_eq_zero.mp hg
    apply eq_zero_of_quad_upper_bound (M := g ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ g)); intro t
    have hle : weightedLsCost He ξ φ y γ₀ ≤ weightedLsCost He ξ φ y (γ₀ - t • g) :=
      hmin (Set.mem_univ _)
    rw [weightedLsCost_expansion He ξ φ y γ₀ (γ₀ - t • g)] at hle
    have hdiff : γ₀ - t • g - γ₀ = -(t • g) := sub_sub_cancel_left γ₀ (t • g)
    change weightedLsCost He ξ φ y γ₀ ≤
      weightedLsCost He ξ φ y γ₀ + (γ₀ - t • g - γ₀) ⬝ᵥ g +
        (1 / 2) * ((γ₀ - t • g - γ₀) ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ (γ₀ - t • g - γ₀))) at hle
    simp only [hdiff, neg_dotProduct, smul_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_smul,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at hle
    nlinarith
  · intro hnorm γ _
    change weightedLsCost He ξ φ y γ₀ ≤ weightedLsCost He ξ φ y γ
    rw [weightedLsCost_eq_add_quad_of_normal_eq hnorm γ]
    have hpsd := (posSemidef_weightedGramMatrix He hξ φ).dotProduct_mulVec_nonneg (γ - γ₀)
    simp only [star_trivial] at hpsd; linarith

/-- Whenever `weightedGramMatrix` is invertible, `weightedLsEstimate` solves the weighted normal
equations. -/
theorem weightedGramMatrix_mulVec_weightedLsEstimate {d : ℕ} {He : ℕ} {ξ : ℝ}
    {φ : ℕ → Fin d → ℝ} (hG : IsUnit (weightedGramMatrix He ξ φ)) (y : ℕ → ℝ) :
    weightedGramMatrix He ξ φ *ᵥ weightedLsEstimate He ξ φ y = weightedMomentVec He ξ φ y := by
  rw [weightedLsEstimate_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec]

/-- Uniqueness of normal-equation solutions when `weightedGramMatrix` is invertible. -/
theorem eq_weightedLsEstimate_of_normal_eq {d : ℕ} {He : ℕ} {ξ : ℝ} {φ : ℕ → Fin d → ℝ}
    {y : ℕ → ℝ} {γ : Fin d → ℝ} (hG : IsUnit (weightedGramMatrix He ξ φ))
    (hnorm : weightedGramMatrix He ξ φ *ᵥ γ = weightedMomentVec He ξ φ y) :
    γ = weightedLsEstimate He ξ φ y := by
  rw [weightedLsEstimate_def, ← hnorm, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec]

/-- **Unique global minimizer under `0 \le \xi` and `IsUnit` Gram matrix**. -/
theorem weightedLsEstimate_unique_minimizer_of_isUnit {d : ℕ} {He : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {φ : ℕ → Fin d → ℝ} (hG : IsUnit (weightedGramMatrix He ξ φ)) (y : ℕ → ℝ) :
    IsMinOn (weightedLsCost He ξ φ y) Set.univ (weightedLsEstimate He ξ φ y) ∧
      ∀ γ : Fin d → ℝ,
        IsMinOn (weightedLsCost He ξ φ y) Set.univ γ → γ = weightedLsEstimate He ξ φ y :=
  ⟨(isMinOn_weightedLsCost_iff_normal_eq hξ φ y _).mpr
    (weightedGramMatrix_mulVec_weightedLsEstimate hG y), fun γ hmin ↦
    eq_weightedLsEstimate_of_normal_eq hG ((isMinOn_weightedLsCost_iff_normal_eq hξ φ y γ).mp hmin)⟩

/-- Strict optimality gap of `weightedLsEstimate` against `\gamma \ne weightedLsEstimate` when
`(weightedGramMatrix He \xi \phi).PosDef`. -/
theorem weightedLsCost_lt_of_ne_weightedLsEstimate {d : ℕ} {He : ℕ} {ξ : ℝ}
    {φ : ℕ → Fin d → ℝ} (hG : (weightedGramMatrix He ξ φ).PosDef) (y : ℕ → ℝ)
    {γ : Fin d → ℝ} (hγ : γ ≠ weightedLsEstimate He ξ φ y) :
    weightedLsCost He ξ φ y (weightedLsEstimate He ξ φ y) < weightedLsCost He ξ φ y γ := by
  rw [weightedLsCost_eq_add_quad_of_normal_eq
    (weightedGramMatrix_mulVec_weightedLsEstimate hG.isUnit y) γ]
  have hpos := hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hγ)
  simp only [star_trivial] at hpos; linarith

/-- **Unique analytical minimizer under positive-definite weighted Gram matrix**: whenever
`(weightedGramMatrix He \xi \phi).PosDef`, `weightedLsEstimate He \xi \phi y` is the unique global
minimizer of `weightedLsCost He \xi \phi y` on `Set.univ`. -/
theorem weightedLsEstimate_unique_minimizer {d : ℕ} {He : ℕ} {ξ : ℝ}
    {φ : ℕ → Fin d → ℝ} (hG : (weightedGramMatrix He ξ φ).PosDef) (y : ℕ → ℝ) :
    IsMinOn (weightedLsCost He ξ φ y) Set.univ (weightedLsEstimate He ξ φ y) ∧
      ∀ γ : Fin d → ℝ,
        IsMinOn (weightedLsCost He ξ φ y) Set.univ γ → γ = weightedLsEstimate He ξ φ y := by
  refine ⟨fun γ _ ↦ ?_, fun γ hmin ↦ ?_⟩
  · by_cases hγ : γ = weightedLsEstimate He ξ φ y
    · rw [hγ]; exact le_rfl
    · exact (weightedLsCost_lt_of_ne_weightedLsEstimate hG y hγ).le
  · by_contra hne
    exact (weightedLsCost_lt_of_ne_weightedLsEstimate hG y hne).not_ge (hmin (Set.mem_univ _))

/-- Exact parameter recovery by `weightedLsEstimate` on noiseless linear observations. -/
theorem weightedLsEstimate_eq_of_linear {d : ℕ} {He : ℕ} {ξ : ℝ} {φ : ℕ → Fin d → ℝ}
    {y : ℕ → ℝ} {γTrue : Fin d → ℝ} (hG : IsUnit (weightedGramMatrix He ξ φ))
    (hy : ∀ k ∈ Finset.Icc 1 He, y k = γTrue ⬝ᵥ φ k) :
    weightedLsEstimate He ξ φ y = γTrue :=
  (eq_weightedLsEstimate_of_normal_eq hG (weightedMomentVec_of_linear ξ hy).symm).symm

/-! #### Explicit 5-Step CTH-RV Trajectory Counterexample for Unweighted Formula at `\xi = 1/2` -/

private def ceVel : ℕ → ℕ → ℝ
  | 2, 0 => 10 | 2, 1 => 11 | 2, 2 => 11 | 2, _ => 12
  | _, 0 => 10 | _, 1 => 11 | _, 2 => 10 | _, _ => 12

private noncomputable def cePos : ℕ → ℕ → ℝ
  | 2, 0 => 0 | 2, 1 => 21 / 2 | 2, 2 => 43 / 2 | 2, 3 => 33 | 2, _ => 45
  | 1, 0 => 30 | 1, 1 => 81 / 2 | 1, 2 => 51 | 1, 3 => 62 | 1, _ => 74
  | _, 0 => 60 | _, 1 => 141 / 2 | _, 2 => 81 | _, 3 => 92 | _, _ => 104

private def ceCtrl : ℕ → ℕ → ℝ
  | 2, 0 => 1 | 2, 2 => 1 | 2, _ => 0
  | _, 0 => 1 | _, 1 => -1 | _, 2 => 2 | _, _ => 0

private lemma ceRegressor_posDef {ξ : ℝ} (hξ : 0 < ξ) :
    let φ : ℕ → Fin 3 → ℝ := fun k ↦ cthRvRegressor 5 cePos ceVel 2 (k - 1)
    (weightedGramMatrix 4 ξ φ).PosDef := by
  intro φ; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_weightedGramMatrix 4 ξ φ, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_weightedGramMatrix_mulVec, sum_Icc_one_succ 3, sum_Icc_one_succ 2,
    sum_Icc_one_succ 1, sum_Icc_one_succ 0]
  have h0 : Finset.Icc 1 0 = ∅ := by decide
  rw [h0, Finset.sum_empty, zero_add]
  have h1 : x ⬝ᵥ φ 1 = 10 * x 0 + 25 * x 1 + 10 * x 2 := by
    simp only [φ, dotProduct, Fin.sum_univ_three, cthRvRegressor_zero, cthRvRegressor_one,
      cthRvRegressor_two, headway_apply, ceVel, cePos]; ring
  have h2 : x ⬝ᵥ φ 2 = 11 * x 0 + 25 * x 1 + 11 * x 2 := by
    simp only [φ, dotProduct, Fin.sum_univ_three, cthRvRegressor_zero, cthRvRegressor_one,
      cthRvRegressor_two, headway_apply, ceVel, cePos]; ring
  have h3 : x ⬝ᵥ φ 3 = 11 * x 0 + (49 / 2) * x 1 + 10 * x 2 := by
    simp only [φ, dotProduct, Fin.sum_univ_three, cthRvRegressor_zero, cthRvRegressor_one,
      cthRvRegressor_two, headway_apply, ceVel, cePos]; ring
  have hw (m : ℕ) : 0 < ξ ^ m := pow_pos hξ m
  have hs (k : ℕ) : 0 ≤ ξ ^ (4 - k) * (x ⬝ᵥ φ k) ^ 2 :=
    mul_nonneg (pow_nonneg hξ.le _) (sq_nonneg _)
  by_contra hnotpos; push Not at hnotpos
  have hw1 := hw (4 - 1); have hw2 := hw (4 - 2); have hw3 := hw (4 - 3)
  have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3; have hs4 := hs 4
  have hd1 : x ⬝ᵥ φ 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hd2 : x ⬝ᵥ φ 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hd3 : x ⬝ᵥ φ 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  rw [h1] at hd1; rw [h2] at hd2; rw [h3] at hd3
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  exact hx (by ext j; fin_cases j <;> assumption)

/-- **Counterexample to unweighted optimality at `\xi \in (0, 1)`**: there exists an explicit
5-step (`k = 0, \dots, 4`, `H^e = 4`) discrete-time trajectory (`\tau = 1`, `l_c = 5`, `s_0 = 2`,
`\rho_i = 1/2`, `v_{\min} = 5`, `v_{\max} = 35`, `u_{\min} = -5`, `u_{\max} = 5`) obeying exact
zero-order-hold kinematics, speed and control bounds, and `IsRearEndSafeAt` across `platoonSet 2`
and `hdvSet 2` at every step `k \in \{0, \dots, 4\}` such that for `\phi_k = cthRvRegressor l_c p v
2 (k - 1)` and `y_k = v_2(k)` at `\xi = 1 / 2 \in (0, 1)`: both `weightedGramMatrix 4 1 \phi` and
`weightedGramMatrix 4 (1 / 2) \phi` are positive definite, `weightedLsCost` at `weightedLsEstimate`
is strictly smaller than at `unweightedLsEstimate`, and `unweightedLsEstimate` is not optimal. -/
theorem counterexample_unweightedLsEstimate_not_optimal :
    ∃ p v u : ℕ → ℕ → ℝ,
      let τ : ℝ := 1; let lc : ℝ := 5; let s₀ : ℝ := 2
      let ρ : ℕ → ℝ := fun _ ↦ 1 / 2; let ξ : ℝ := 1 / 2
      let φ : ℕ → Fin 3 → ℝ := fun k ↦ cthRvRegressor lc p v 2 (k - 1)
      let y : ℕ → ℝ := fun k ↦ v 2 k
      ξ ∈ Set.Ioo 0 1 ∧
      (∀ i ∈ vehicleSet 2, ∀ k ∈ Finset.Icc 0 3,
        p i (k + 1) = p i k + v i k * τ + (τ ^ 2 / 2) * u i k ∧
          v i (k + 1) = v i k + u i k * τ ∧ -5 ≤ u i k ∧ u i k ≤ 5) ∧
      (∀ i ∈ vehicleSet 2, ∀ k ∈ Finset.Icc 0 4, 5 ≤ v i k ∧ v i k ≤ 35) ∧
      (∀ k ∈ Finset.Icc 0 4,
        IsRearEndSafeAt lc s₀ ρ p v (platoonSet 2) k ∧
          IsRearEndSafeAt lc s₀ ρ p v (hdvSet 2) k) ∧
      (weightedGramMatrix 4 1 φ).PosDef ∧
      (weightedGramMatrix 4 ξ φ).PosDef ∧
      unweightedLsEstimate 4 φ y = ![14629 / 11042, 995 / 5521, -7717 / 11042] ∧
      weightedLsEstimate 4 ξ φ y = ![74677 / 50786, 3155 / 25393, -36661 / 50786] ∧
      weightedLsCost 4 ξ φ y (weightedLsEstimate 4 ξ φ y) <
        weightedLsCost 4 ξ φ y (unweightedLsEstimate 4 φ y) ∧
      ¬ IsMinOn (weightedLsCost 4 ξ φ y) Set.univ (unweightedLsEstimate 4 φ y) := by
  refine ⟨cePos, ceVel, ceCtrl, ?_⟩
  set φ : ℕ → Fin 3 → ℝ := fun k ↦ cthRvRegressor 5 cePos ceVel 2 (k - 1)
  set y : ℕ → ℝ := fun k ↦ ceVel 2 k
  have hIcc3 : (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} := by decide
  have hIcc4 : (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} := by decide
  have hIcc14 : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hveh : vehicleSet 2 = {0, 1, 2} := by
    ext i; simp only [mem_vehicleSet, Finset.mem_insert, Finset.mem_singleton]; omega
  have hplat : platoonSet 2 = {1, 2} := by
    ext i; simp only [mem_platoonSet, Finset.mem_insert, Finset.mem_singleton]; omega
  have hPD1 : (weightedGramMatrix 4 1 φ).PosDef := ceRegressor_posDef (by norm_num)
  have hPDhalf : (weightedGramMatrix 4 (1 / 2) φ).PosDef := ceRegressor_posDef (by norm_num)
  set g₁ : Fin 3 → ℝ := ![14629 / 11042, 995 / 5521, -7717 / 11042]
  set g₂ : Fin 3 → ℝ := ![74677 / 50786, 3155 / 25393, -36661 / 50786]
  have hunw : unweightedLsEstimate 4 φ y = g₁ := by
    symm; apply eq_weightedLsEstimate_of_normal_eq hPD1.isUnit
    ext j; rw [weightedGramMatrix_mulVec, weightedMomentVec_def, hIcc14]
    fin_cases j <;>
      simp [φ, y, g₁, dotProduct, Fin.sum_univ_three, cthRvRegressor_zero, cthRvRegressor_one,
        cthRvRegressor_two, headway_apply, ceVel, cePos] <;> norm_num
  have hwgt : weightedLsEstimate 4 (1 / 2) φ y = g₂ := by
    symm; apply eq_weightedLsEstimate_of_normal_eq hPDhalf.isUnit
    ext j; rw [weightedGramMatrix_mulVec, weightedMomentVec_def, hIcc14]
    fin_cases j <;>
      simp [φ, y, g₂, dotProduct, Fin.sum_univ_three, cthRvRegressor_zero, cthRvRegressor_one,
        cthRvRegressor_two, headway_apply, ceVel, cePos] <;> norm_num
  have hne : unweightedLsEstimate 4 φ y ≠ weightedLsEstimate 4 (1 / 2) φ y := by
    rw [hunw, hwgt]; intro heq; have h0 := congr_fun heq 0
    simp only [g₁, g₂, Matrix.cons_val_zero] at h0; norm_num at h0
  have hcost_lt := weightedLsCost_lt_of_ne_weightedLsEstimate hPDhalf y hne
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, hPD1, hPDhalf, hunw, hwgt, hcost_lt,
    fun hmin ↦ hcost_lt.not_ge (hmin (Set.mem_univ _))⟩
  · rw [hveh, hIcc3]; intro i hi k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hk
    rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;>
      norm_num [cePos, ceVel, ceCtrl]
  · rw [hveh, hIcc4]; intro i hi k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hk
    rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ceVel]
  · intro k hk
    have hsafe : IsRearEndSafeAt 5 2 (fun _ ↦ 1 / 2) cePos ceVel (platoonSet 2) k := by
      rw [isRearEndSafeAt_iff, hplat]; rw [hIcc4] at hk
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hk
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [vehicleSafeGap_apply, headway_apply, cePos, ceVel]
    exact ⟨hsafe, hsafe.mono (hdvSet_subset_platoonSet 2)⟩

/-! ### 3. Recursive Least Squares (RLS) Algorithm and Regularized Optimality -/

/-- Scalar innovation denominator `\xi + \phi^T P \phi` in the RLS update. -/
def rlsDenom {d : ℕ} (ξ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) : ℝ :=
  ξ + φ ⬝ᵥ (P *ᵥ φ)
theorem rlsDenom_def {d : ℕ} (ξ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    rlsDenom ξ P φ = ξ + φ ⬝ᵥ (P *ᵥ φ) := rfl
@[simp, grind =]
theorem rlsDenom_apply {d : ℕ} (ξ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    rlsDenom ξ P φ = ξ + φ ⬝ᵥ (P *ᵥ φ) := rfl

/-- Prior one-step RLS predicted output `\hat{y}_k = \hat{\gamma}_{k-1}^T \phi_k`. -/
def rlsPredictedOutput {d : ℕ} (γPrev φ : Fin d → ℝ) : ℝ := γPrev ⬝ᵥ φ
theorem rlsPredictedOutput_def {d : ℕ} (γPrev φ : Fin d → ℝ) :
    rlsPredictedOutput γPrev φ = γPrev ⬝ᵥ φ := rfl
@[simp, grind =]
theorem rlsPredictedOutput_apply {d : ℕ} (γPrev φ : Fin d → ℝ) :
    rlsPredictedOutput γPrev φ = γPrev ⬝ᵥ φ := rfl

/-- RLS gain vector `L_k = (\xi + \phi_k^T P_{k-1} \phi_k)^{-1} P_{k-1} \phi_k`. -/
noncomputable def rlsGain {d : ℕ} (ξ : ℝ) (PPrev : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    Fin d → ℝ := (rlsDenom ξ PPrev φ)⁻¹ • (PPrev *ᵥ φ)
theorem rlsGain_def {d : ℕ} (ξ : ℝ) (PPrev : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    rlsGain ξ PPrev φ = (rlsDenom ξ PPrev φ)⁻¹ • (PPrev *ᵥ φ) := rfl

/-- One-step RLS parameter update `\hat{\gamma}_k = \hat{\gamma}_{k-1} + (y_k - \hat{y}_k) L_k`. -/
noncomputable def rlsNextParam {d : ℕ} (ξ : ℝ) (γPrev : Fin d → ℝ)
    (PPrev : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) (y : ℝ) : Fin d → ℝ :=
  γPrev + (y - rlsPredictedOutput γPrev φ) • rlsGain ξ PPrev φ
theorem rlsNextParam_def {d : ℕ} (ξ : ℝ) (γPrev : Fin d → ℝ)
    (PPrev : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) (y : ℝ) :
    rlsNextParam ξ γPrev PPrev φ y =
      γPrev + (y - rlsPredictedOutput γPrev φ) • rlsGain ξ PPrev φ := rfl

/-- One-step RLS covariance update
`P_k = \xi^{-1} \bigl(P_{k-1} - (\xi + \phi_k^T P_{k-1} \phi_k)^{-1}
P_{k-1} \phi_k \phi_k^T P_{k-1}\bigr)`. -/
noncomputable def rlsNextCov {d : ℕ} (ξ : ℝ) (PPrev : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ξ⁻¹ • (PPrev - (rlsDenom ξ PPrev φ)⁻¹ • Matrix.vecMulVec (PPrev *ᵥ φ) (φ ᵥ* PPrev))
theorem rlsNextCov_def {d : ℕ} (ξ : ℝ) (PPrev : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    rlsNextCov ξ PPrev φ =
      ξ⁻¹ • (PPrev - (rlsDenom ξ PPrev φ)⁻¹ • Matrix.vecMulVec (PPrev *ᵥ φ) (φ ᵥ* PPrev)) := rfl

/-- Multi-step RLS state recursion `k \mapsto (\hat{\gamma}_k, P_k)` from `(\gamma_0, P_0)`. -/
noncomputable def rlsSeq {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (γ₀, P₀)
  | k + 1 =>
    let prev := rlsSeq ξ γ₀ P₀ φ y k
    (rlsNextParam ξ prev.1 prev.2 (φ (k + 1)) (y (k + 1)), rlsNextCov ξ prev.2 (φ (k + 1)))

@[simp, grind =]
theorem rlsSeq_zero {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) : rlsSeq ξ γ₀ P₀ φ y 0 = (γ₀, P₀) := rfl
@[simp, grind =]
theorem rlsSeq_succ {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsSeq ξ γ₀ P₀ φ y (k + 1) =
      (rlsNextParam ξ (rlsSeq ξ γ₀ P₀ φ y k).1 (rlsSeq ξ γ₀ P₀ φ y k).2 (φ (k + 1)) (y (k + 1)),
       rlsNextCov ξ (rlsSeq ξ γ₀ P₀ φ y k).2 (φ (k + 1))) := rfl

/-- Parameter estimate trajectory `\hat{\gamma}_k` generated by `rlsSeq`. -/
noncomputable def rlsParamSeq {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) : Fin d → ℝ := (rlsSeq ξ γ₀ P₀ φ y k).1
theorem rlsParamSeq_def {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsParamSeq ξ γ₀ P₀ φ y k = (rlsSeq ξ γ₀ P₀ φ y k).1 := rfl

/-- Estimation-error covariance trajectory `P_k` generated by `rlsSeq`. -/
noncomputable def rlsCovSeq {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) : Matrix (Fin d) (Fin d) ℝ := (rlsSeq ξ γ₀ P₀ φ y k).2
theorem rlsCovSeq_def {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsCovSeq ξ γ₀ P₀ φ y k = (rlsSeq ξ γ₀ P₀ φ y k).2 := rfl

@[simp, grind =]
theorem rlsParamSeq_zero {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) : rlsParamSeq ξ γ₀ P₀ φ y 0 = γ₀ := rfl
@[simp, grind =]
theorem rlsParamSeq_succ {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsParamSeq ξ γ₀ P₀ φ y (k + 1) =
      rlsNextParam ξ (rlsParamSeq ξ γ₀ P₀ φ y k) (rlsCovSeq ξ γ₀ P₀ φ y k)
        (φ (k + 1)) (y (k + 1)) := rfl
@[simp, grind =]
theorem rlsCovSeq_zero {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) : rlsCovSeq ξ γ₀ P₀ φ y 0 = P₀ := rfl
@[simp, grind =]
theorem rlsCovSeq_succ {d : ℕ} (ξ : ℝ) (γ₀ : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsCovSeq ξ γ₀ P₀ φ y (k + 1) = rlsNextCov ξ (rlsCovSeq ξ γ₀ P₀ φ y k) (φ (k + 1)) := rfl

/-- The covariance sequence `rlsCovSeq` is independent of `\gamma_0` and `y`. -/
theorem rlsCovSeq_indep {d : ℕ} (ξ : ℝ) (γ₀ γ₀' : Fin d → ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (k : ℕ) :
    rlsCovSeq ξ γ₀ P₀ φ y k = rlsCovSeq ξ γ₀' P₀ φ y' k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [rlsCovSeq_succ, rlsCovSeq_succ, ih]

/-- Strict positivity of `rlsDenom \xi P \phi` whenever `0 < \xi` and `P.PosSemidef`. -/
theorem rlsDenom_pos_of_posSemidef {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (φ : Fin d → ℝ) : 0 < rlsDenom ξ P φ := by
  rw [rlsDenom_def]; have hquad := hP.dotProduct_mulVec_nonneg φ
  simp only [star_trivial] at hquad; linarith

/-- Strict positivity of `rlsDenom \xi P \phi` when `0 < \xi` and `P.PosDef`. -/
theorem rlsDenom_pos {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (φ : Fin d → ℝ) : 0 < rlsDenom ξ P φ :=
  rlsDenom_pos_of_posSemidef hξ hP.posSemidef φ

theorem rlsDenom_ne_zero {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (φ : Fin d → ℝ) : rlsDenom ξ P φ ≠ 0 :=
  (rlsDenom_pos hξ hP φ).ne'

/-- Positive definiteness of `\xi P_{\mathrm{prev}}^{-1} + \phi\phi^T` (`0 < \xi`, `P.PosDef`). -/
theorem rlsPrecisionUpdate_posDef {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {PPrev : Matrix (Fin d) (Fin d) ℝ} (hP : PPrev.PosDef) (φ : Fin d → ℝ) :
    (ξ • PPrev⁻¹ + Matrix.vecMulVec φ φ).PosDef := by
  simpa only [star_trivial] using (hP.inv.smul hξ).add_vecMulVec_self_star φ

/-- **Sherman–Morrison precision identity for RLS**: for `0 < \xi` and `P_{\mathrm{prev}}.PosDef`,
`rlsNextCov \xi P_{\mathrm{prev}} \phi = (\xi P_{\mathrm{prev}}^{-1} + \phi \phi^T)^{-1}`. -/
theorem rlsNextCov_eq_inv {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {PPrev : Matrix (Fin d) (Fin d) ℝ}
    (hP : PPrev.PosDef) (φ : Fin d → ℝ) :
    rlsNextCov ξ PPrev φ = (ξ • PPrev⁻¹ + Matrix.vecMulVec φ φ)⁻¹ := by
  have hA : (ξ • PPrev⁻¹).PosDef := hP.inv.smul hξ
  have hAinv : (ξ • PPrev⁻¹)⁻¹ = ξ⁻¹ • PPrev := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hξ.ne', one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
  have hSM := hA.inv_add_vecMulVec_self_star φ
  simp only [star_trivial, hAinv] at hSM; rw [hSM, rlsNextCov_def, rlsDenom_def]
  have hden : 1 + φ ⬝ᵥ ((ξ⁻¹ • PPrev) *ᵥ φ) = ξ⁻¹ * (ξ + φ ⬝ᵥ (PPrev *ᵥ φ)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; field_simp [hξ.ne']
  rw [hden, mul_inv]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.smul_mulVec, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
  field_simp [hξ.ne']

/-- **Positive-definiteness preservation** of `rlsNextCov` (`0 < \xi`,
`P_{\mathrm{prev}}.PosDef`). -/
theorem rlsNextCov_posDef {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {PPrev : Matrix (Fin d) (Fin d) ℝ}
    (hP : PPrev.PosDef) (φ : Fin d → ℝ) : (rlsNextCov ξ PPrev φ).PosDef := by
  rw [rlsNextCov_eq_inv hξ hP φ]; exact (rlsPrecisionUpdate_posDef hξ hP φ).inv

theorem rlsNextCov_isHermitian {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {PPrev : Matrix (Fin d) (Fin d) ℝ}
    (hP : PPrev.PosDef) (φ : Fin d → ℝ) : (rlsNextCov ξ PPrev φ).IsHermitian :=
  (rlsNextCov_posDef hξ hP φ).isHermitian

theorem rlsNextCov_isSymm {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {PPrev : Matrix (Fin d) (Fin d) ℝ}
    (hP : PPrev.PosDef) (φ : Fin d → ℝ) : (rlsNextCov ξ PPrev φ).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    rlsNextCov_isHermitian hξ hP φ

theorem rlsNextCov_isUnit {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {PPrev : Matrix (Fin d) (Fin d) ℝ}
    (hP : PPrev.PosDef) (φ : Fin d → ℝ) : IsUnit (rlsNextCov ξ PPrev φ) :=
  (rlsNextCov_posDef hξ hP φ).isUnit

/-- **Inverse covariance (information-matrix) update**:
`(rlsNextCov \xi P_{\mathrm{prev}} \phi)^{-1} = \xi P_{\mathrm{prev}}^{-1} + \phi \phi^T`. -/
theorem rlsNextCov_inv {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {PPrev : Matrix (Fin d) (Fin d) ℝ}
    (hP : PPrev.PosDef) (φ : Fin d → ℝ) :
    (rlsNextCov ξ PPrev φ)⁻¹ = ξ • PPrev⁻¹ + Matrix.vecMulVec φ φ := by
  rw [rlsNextCov_eq_inv hξ hP φ]
  exact Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (rlsPrecisionUpdate_posDef hξ hP φ).isUnit)

/-- **Kalman / RLS gain identity**: `P_k \phi_k = L_k`. -/
theorem rlsNextCov_mulVec_eq_rlsGain {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {PPrev : Matrix (Fin d) (Fin d) ℝ} (hP : PPrev.PosDef) (φ : Fin d → ℝ) :
    rlsNextCov ξ PPrev φ *ᵥ φ = rlsGain ξ PPrev φ := by
  rw [rlsNextCov_def, rlsGain_def, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, vecMulVec_mulVec, ← Matrix.dotProduct_mulVec]
  have hden : rlsDenom ξ PPrev φ ≠ 0 := rlsDenom_ne_zero hξ hP φ
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hscalar : ξ⁻¹ * (1 - (rlsDenom ξ PPrev φ)⁻¹ * (φ ⬝ᵥ (PPrev *ᵥ φ))) =
      (rlsDenom ξ PPrev φ)⁻¹ := by
    have hsum : ξ + φ ⬝ᵥ (PPrev *ᵥ φ) = rlsDenom ξ PPrev φ := rfl
    field_simp [hξ.ne', hden]; linarith
  calc ξ⁻¹ * ((PPrev *ᵥ φ) i - (rlsDenom ξ PPrev φ)⁻¹ * ((φ ⬝ᵥ (PPrev *ᵥ φ)) * (PPrev *ᵥ φ) i))
      = (ξ⁻¹ * (1 - (rlsDenom ξ PPrev φ)⁻¹ * (φ ⬝ᵥ (PPrev *ᵥ φ)))) * (PPrev *ᵥ φ) i := by ring
    _ = (rlsDenom ξ PPrev φ)⁻¹ * (PPrev *ᵥ φ) i := by rw [hscalar]

/-- **One-step normal-equation update**: for `0 < \xi` and `P_{\mathrm{prev}}.PosDef`,
`P_k^{-1} \hat{\gamma}_k = \xi P_{\mathrm{prev}}^{-1} \hat{\gamma}_{k-1} + y_k \phi_k`. -/
theorem rlsNextCov_inv_mulVec_rlsNextParam {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γPrev : Fin d → ℝ)
    {PPrev : Matrix (Fin d) (Fin d) ℝ} (hP : PPrev.PosDef) (φ : Fin d → ℝ) (y : ℝ) :
    (rlsNextCov ξ PPrev φ)⁻¹ *ᵥ rlsNextParam ξ γPrev PPrev φ y =
      ξ • (PPrev⁻¹ *ᵥ γPrev) + y • φ := by
  have hPK := rlsNextCov_mulVec_eq_rlsGain hξ hP φ
  have hPU := rlsNextCov_isUnit hξ hP φ
  rw [rlsNextParam_def, ← hPK, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPU), Matrix.one_mulVec,
    rlsNextCov_inv hξ hP φ, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
    rlsPredictedOutput_apply, dotProduct_comm φ γPrev]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Multi-step positive-definiteness invariance of `rlsCovSeq` across all `He : \mathbb{N}`. -/
theorem rlsCovSeq_posDef {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin d → ℝ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (He : ℕ) :
    (rlsCovSeq ξ γ₀ P₀ φ y He).PosDef := by
  induction He with
  | zero => exact hP₀
  | succ k ih => rw [rlsCovSeq_succ]; exact rlsNextCov_posDef hξ ih (φ (k + 1))

theorem rlsCovSeq_isUnit {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin d → ℝ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (He : ℕ) :
    IsUnit (rlsCovSeq ξ γ₀ P₀ φ y He) := (rlsCovSeq_posDef hξ γ₀ hP₀ φ y He).isUnit

/-- **Multi-step closed-form precision identity**:
`P_{H^e}^{-1} = \xi^{H^e} P_0^{-1} + weightedGramMatrix H^e \xi \phi`. -/
theorem rlsCovSeq_inv {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin d → ℝ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (He : ℕ) :
    (rlsCovSeq ξ γ₀ P₀ φ y He)⁻¹ = (ξ ^ He) • P₀⁻¹ + weightedGramMatrix He ξ φ := by
  induction He with
  | zero => simp
  | succ k ih =>
    rw [rlsCovSeq_succ, rlsNextCov_inv hξ (rlsCovSeq_posDef hξ γ₀ hP₀ φ y k) (φ (k + 1)), ih,
      smul_add, smul_smul, ← pow_succ', weightedGramMatrix_succ, add_assoc]

/-- Closed-form inverse representation of `rlsCovSeq`. -/
theorem rlsCovSeq_eq_inv {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin d → ℝ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (He : ℕ) :
    rlsCovSeq ξ γ₀ P₀ φ y He = ((ξ ^ He) • P₀⁻¹ + weightedGramMatrix He ξ φ)⁻¹ := by
  rw [← rlsCovSeq_inv hξ γ₀ hP₀ φ y He]
  exact (Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (rlsCovSeq_isUnit hξ γ₀ hP₀ φ y He))).symm

/-- **Multi-step normal-equation identity for RLS**:
`P_{H^e}^{-1} \hat{\gamma}_{H^e} = \xi^{H^e} P_0^{-1} \gamma_0 +
weightedMomentVec H^e \xi \phi y`. -/
theorem rlsCovSeq_inv_mulVec_rlsParamSeq {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin d → ℝ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (He : ℕ) :
    (rlsCovSeq ξ γ₀ P₀ φ y He)⁻¹ *ᵥ rlsParamSeq ξ γ₀ P₀ φ y He =
      (ξ ^ He) • (P₀⁻¹ *ᵥ γ₀) + weightedMomentVec He ξ φ y := by
  induction He with
  | zero => simp
  | succ k ih =>
    rw [rlsCovSeq_succ, rlsParamSeq_succ,
      rlsNextCov_inv_mulVec_rlsNextParam hξ _ (rlsCovSeq_posDef hξ γ₀ hP₀ φ y k), ih,
      smul_add, smul_smul, ← pow_succ', weightedMomentVec_succ, add_assoc]

/-- **Explicit closed-form RLS parameter representation**:
`\hat{\gamma}_{H^e} = (\xi^{H^e} P_0^{-1} + G_{H^e})^{-1}
(\xi^{H^e} P_0^{-1} \gamma_0 + b_{H^e})`. -/
theorem rlsParamSeq_eq_closedForm {d : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin d → ℝ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (He : ℕ) :
    rlsParamSeq ξ γ₀ P₀ φ y He =
      ((ξ ^ He) • P₀⁻¹ + weightedGramMatrix He ξ φ)⁻¹ *ᵥ
        ((ξ ^ He) • (P₀⁻¹ *ᵥ γ₀) + weightedMomentVec He ξ φ y) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (rlsCovSeq_isUnit hξ γ₀ hP₀ φ y He)
  rw [← rlsCovSeq_eq_inv hξ γ₀ hP₀ φ y He, ← rlsCovSeq_inv_mulVec_rlsParamSeq hξ γ₀ hP₀ φ y He,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Prior-regularized exponentially weighted batch least-squares cost
`\frac{1}{2} \xi^{H^e} (\gamma - \gamma_0)^T P_0^{-1} (\gamma - \gamma_0) +
weightedLsCost H^e \xi \phi y \gamma`. -/
noncomputable def regularizedWeightedLsCost {d : ℕ} (He : ℕ) (ξ : ℝ) (γ₀ : Fin d → ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (γ : Fin d → ℝ) : ℝ :=
  (1 / 2) * ξ ^ He * ((γ - γ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (γ - γ₀))) + weightedLsCost He ξ φ y γ
theorem regularizedWeightedLsCost_def {d : ℕ} (He : ℕ) (ξ : ℝ) (γ₀ : Fin d → ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (γ : Fin d → ℝ) :
    regularizedWeightedLsCost He ξ γ₀ P₀ φ y γ =
      (1 / 2) * ξ ^ He * ((γ - γ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (γ - γ₀))) + weightedLsCost He ξ φ y γ := rfl

private lemma symm_quad_add {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (a b : Fin d → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (b ⬝ᵥ (M *ᵥ a)) + b ⬝ᵥ (M *ᵥ b) := by
  have hMsym : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  have hcomm : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    calc a ⬝ᵥ (M *ᵥ b) = (a ᵥ* M) ⬝ᵥ b := Matrix.dotProduct_mulVec a M b
      _ = (Mᵀ *ᵥ a) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
      _ = b ⬝ᵥ (M *ᵥ a) := by rw [hMsym, dotProduct_comm]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm]; ring

/-- **Exact quadratic excess identity for regularized batch WLS around `rlsParamSeq`**. -/
theorem regularizedWeightedLsCost_eq_add_quad {d : ℕ} (He : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (γ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (γ : Fin d → ℝ) :
    regularizedWeightedLsCost He ξ γ₀ P₀ φ y γ =
      regularizedWeightedLsCost He ξ γ₀ P₀ φ y (rlsParamSeq ξ γ₀ P₀ φ y He) +
        (1 / 2) * ((γ - rlsParamSeq ξ γ₀ P₀ φ y He) ⬝ᵥ
          ((rlsCovSeq ξ γ₀ P₀ φ y He)⁻¹ *ᵥ (γ - rlsParamSeq ξ γ₀ P₀ φ y He))) := by
  set γHat : Fin d → ℝ := rlsParamSeq ξ γ₀ P₀ φ y He
  set δ : Fin d → ℝ := γ - γHat
  have hsplit : γ - γ₀ = (γHat - γ₀) + δ := by
    ext i; simp only [δ, Pi.sub_apply, Pi.add_apply]; ring
  rw [regularizedWeightedLsCost_def, regularizedWeightedLsCost_def, hsplit,
    symm_quad_add hP₀.inv.isHermitian (γHat - γ₀) δ,
    weightedLsCost_expansion He ξ φ y γHat γ, rlsCovSeq_inv hξ γ₀ hP₀ φ y He,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hgrad : (ξ ^ He) • (P₀⁻¹ *ᵥ (γHat - γ₀)) +
      (weightedGramMatrix He ξ φ *ᵥ γHat - weightedMomentVec He ξ φ y) = 0 := by
    have hnorm := rlsCovSeq_inv_mulVec_rlsParamSeq hξ γ₀ hP₀ φ y He
    rw [rlsCovSeq_inv hξ γ₀ hP₀ φ y He, Matrix.add_mulVec, Matrix.smul_mulVec] at hnorm
    rw [Matrix.mulVec_sub, smul_sub]; ext i; have hi := congr_fun hnorm i
    simp only [γHat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hlin0 : δ ⬝ᵥ ((ξ ^ He) • (P₀⁻¹ *ᵥ (γHat - γ₀)) +
      (weightedGramMatrix He ξ φ *ᵥ γHat - weightedMomentVec He ξ φ y)) = 0 := by
    rw [hgrad, dotProduct_zero]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hlin0
  change (1 / 2) * ξ ^ He *
        ((γHat - γ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (γHat - γ₀)) + 2 * (δ ⬝ᵥ (P₀⁻¹ *ᵥ (γHat - γ₀))) +
          δ ⬝ᵥ (P₀⁻¹ *ᵥ δ)) +
      (weightedLsCost He ξ φ y γHat +
        δ ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ γHat - weightedMomentVec He ξ φ y) +
        (1 / 2) * (δ ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ δ))) =
    ((1 / 2) * ξ ^ He * ((γHat - γ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (γHat - γ₀))) +
      weightedLsCost He ξ φ y γHat) +
    (1 / 2) * (ξ ^ He * (δ ⬝ᵥ (P₀⁻¹ *ᵥ δ)) + δ ⬝ᵥ (weightedGramMatrix He ξ φ *ᵥ δ))
  linarith

/-- Strict optimality gap of `rlsParamSeq` against `\gamma \ne rlsParamSeq`. -/
theorem regularizedWeightedLsCost_lt_of_ne_rlsParamSeq {d : ℕ} (He : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (γ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) {γ : Fin d → ℝ} (hγ : γ ≠ rlsParamSeq ξ γ₀ P₀ φ y He) :
    regularizedWeightedLsCost He ξ γ₀ P₀ φ y (rlsParamSeq ξ γ₀ P₀ φ y He) <
      regularizedWeightedLsCost He ξ γ₀ P₀ φ y γ := by
  rw [regularizedWeightedLsCost_eq_add_quad He hξ γ₀ hP₀ φ y γ]
  have hpos := (rlsCovSeq_posDef hξ γ₀ hP₀ φ y He).inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hγ)
  simp only [star_trivial] at hpos; linarith

/-- **Unique global optimality of multi-step RLS**: for all `He : \mathbb{N}`, `0 < \xi`, and
`P_0.PosDef`, `rlsParamSeq \xi \gamma_0 P_0 \phi y He` is the unique global minimizer of
`regularizedWeightedLsCost He \xi \gamma_0 P_0 \phi y` on `\mathbb{R}^d`. -/
theorem rlsParamSeq_unique_minimizer {d : ℕ} (He : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (γ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    IsMinOn (regularizedWeightedLsCost He ξ γ₀ P₀ φ y) Set.univ (rlsParamSeq ξ γ₀ P₀ φ y He) ∧
      ∀ γ : Fin d → ℝ,
        IsMinOn (regularizedWeightedLsCost He ξ γ₀ P₀ φ y) Set.univ γ →
          γ = rlsParamSeq ξ γ₀ P₀ φ y He := by
  refine ⟨fun γ _ ↦ ?_, fun γ hmin ↦ ?_⟩
  · by_cases hγ : γ = rlsParamSeq ξ γ₀ P₀ φ y He
    · rw [hγ]; exact le_rfl
    · exact (regularizedWeightedLsCost_lt_of_ne_rlsParamSeq He hξ γ₀ hP₀ φ y hγ).le
  · by_contra hne
    exact (regularizedWeightedLsCost_lt_of_ne_rlsParamSeq He hξ γ₀ hP₀ φ y hne).not_ge
      (hmin (Set.mem_univ _))

/-! ### 4. Noiseless Parameter Error Propagation and Simulation Initialization -/

/-- **Noiseless RLS parameter error propagation**: if `y_k = \gamma_{\mathrm{true}}^T \phi_k` for
all `k \in \{1, \dots, H^e\}`, then `\hat{\gamma}_{H^e} - \gamma_{\mathrm{true}} = \xi^{H^e}
P_{H^e} P_0^{-1} (\gamma_0 - \gamma_{\mathrm{true}})`. -/
theorem rlsParamSeq_sub_true_of_linear {d : ℕ} {He : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (γ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    {φ : ℕ → Fin d → ℝ} {y : ℕ → ℝ} {γTrue : Fin d → ℝ}
    (hy : ∀ k ∈ Finset.Icc 1 He, y k = γTrue ⬝ᵥ φ k) :
    rlsParamSeq ξ γ₀ P₀ φ y He - γTrue =
      (ξ ^ He) • (rlsCovSeq ξ γ₀ P₀ φ y He *ᵥ (P₀⁻¹ *ᵥ (γ₀ - γTrue))) := by
  set PHe := rlsCovSeq ξ γ₀ P₀ φ y He
  set γHe := rlsParamSeq ξ γ₀ P₀ φ y He
  have hnorm := rlsCovSeq_inv_mulVec_rlsParamSeq hξ γ₀ hP₀ φ y He
  rw [weightedMomentVec_of_linear ξ hy] at hnorm
  have htrue : PHe⁻¹ *ᵥ γTrue =
      (ξ ^ He) • (P₀⁻¹ *ᵥ γTrue) + weightedGramMatrix He ξ φ *ᵥ γTrue := by
    rw [rlsCovSeq_inv hξ γ₀ hP₀ φ y He, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hdiff : PHe⁻¹ *ᵥ (γHe - γTrue) = (ξ ^ He) • (P₀⁻¹ *ᵥ (γ₀ - γTrue)) := by
    rw [Matrix.mulVec_sub, hnorm, htrue, Matrix.mulVec_sub, smul_sub]; abel
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (rlsCovSeq_isUnit hξ γ₀ hP₀ φ y He)
  calc γHe - γTrue
      = PHe *ᵥ (PHe⁻¹ *ᵥ (γHe - γTrue)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    _ = (ξ ^ He) • (PHe *ᵥ (P₀⁻¹ *ᵥ (γ₀ - γTrue))) := by rw [hdiff, Matrix.mulVec_smul]

/-- Exact fixed-point invariance of `rlsParamSeq` initialized at `\gamma_{\mathrm{true}}`. -/
theorem rlsParamSeq_eq_true_of_init_eq {d : ℕ} {He : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) {φ : ℕ → Fin d → ℝ} {y : ℕ → ℝ}
    {γTrue : Fin d → ℝ} (hy : ∀ k ∈ Finset.Icc 1 He, y k = γTrue ⬝ᵥ φ k) :
    rlsParamSeq ξ γTrue P₀ φ y He = γTrue := by
  have herr := rlsParamSeq_sub_true_of_linear hξ γTrue hP₀ hy
  simp only [sub_self, Matrix.mulVec_zero, smul_zero] at herr
  exact sub_eq_zero.mp herr

/-- **Noiseless CTH-RV vehicle parameter error propagation** along `cthRvVehicleNextSpeed`. -/
theorem cthRvRlsParamError {He : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (τ lc : ℝ) (η ν ρ : ℕ → ℝ)
    (p v : ℕ → ℕ → ℝ) (i : ℕ) (γ₀ : Fin 3 → ℝ) {P₀ : Matrix (Fin 3) (Fin 3) ℝ} (hP₀ : P₀.PosDef)
    (hdyn : ∀ m < He, v i (m + 1) = cthRvVehicleNextSpeed τ lc η ν ρ p v i m) :
    let φ : ℕ → Fin 3 → ℝ := fun k ↦ cthRvRegressor lc p v i (k - 1)
    let y : ℕ → ℝ := fun k ↦ v i k
    let γTrue : Fin 3 → ℝ := cthRvParamVec τ (η i) (ν i) (ρ i)
    rlsParamSeq ξ γ₀ P₀ φ y He - γTrue =
      (ξ ^ He) • (rlsCovSeq ξ γ₀ P₀ φ y He *ᵥ (P₀⁻¹ *ᵥ (γ₀ - γTrue))) := by
  intro φ y γTrue
  refine rlsParamSeq_sub_true_of_linear hξ γ₀ hP₀ fun k hk ↦ ?_
  obtain ⟨hk1, hkHe⟩ := Finset.mem_Icc.mp hk
  calc y k = v i ((k - 1) + 1) := by rw [show (k - 1) + 1 = k by omega]
    _ = cthRvVehicleNextSpeed τ lc η ν ρ p v i (k - 1) := hdyn (k - 1) (by omega)
    _ = γTrue ⬝ᵥ φ k := cthRvVehicleNextSpeed_eq_dotProduct τ lc η ν ρ p v i (k - 1)

/-- Simulation initial CTH-RV parameter vector `[0.67, 0.1, 0.18]^T`. -/
noncomputable def simInitParamVec : Fin 3 → ℝ := ![67 / 100, 1 / 10, 18 / 100]
theorem simInitParamVec_def : simInitParamVec = ![67 / 100, 1 / 10, 18 / 100] := rfl

/-- Physical gains `(\eta, \nu, \rho) = (1, 9/5, 3/2)` of `simInitParamVec` at `\tau = 1/10`. -/
theorem recoveredParams_simInitParamVec :
    recoveredEta (1 / 10) simInitParamVec = 1 ∧
      recoveredNu (1 / 10) simInitParamVec = 9 / 5 ∧
      recoveredRho simInitParamVec = 3 / 2 := by
  simp only [simInitParamVec_def, recoveredEta_apply, recoveredNu_apply, recoveredRho_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Simulation initial RLS covariance matrix `\boldsymbol{P}_i(0) = 0.01 \, \mathbb{I}_3`. -/
noncomputable def simInitCovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem simInitCovMatrix_def :
    simInitCovMatrix = (1 / 100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- Positive definiteness of the simulation initial covariance matrix `0.01 \, \mathbb{I}_3`. -/
theorem simInitCovMatrix_posDef : simInitCovMatrix.PosDef := by
  rw [simInitCovMatrix_def]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Starting from `simInitCovMatrix = 0.01 \, \mathbb{I}_3`, `rlsCovSeq` remains positive definite
at every step `k : \mathbb{N}` for any `0 < \xi` (including `\xi = 1`). -/
theorem rlsCovSeq_simInitCovMatrix_posDef {ξ : ℝ} (hξ : 0 < ξ) (γ₀ : Fin 3 → ℝ)
    (φ : ℕ → Fin 3 → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    (rlsCovSeq ξ γ₀ simInitCovMatrix φ y k).PosDef ∧
      (rlsCovSeq 1 simInitParamVec simInitCovMatrix φ y k).PosDef :=
  ⟨rlsCovSeq_posDef hξ γ₀ simInitCovMatrix_posDef φ y k,
    rlsCovSeq_posDef one_pos simInitParamVec simInitCovMatrix_posDef φ y k⟩

end Papers.arxiv_2205_10673
