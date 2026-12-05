module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2211_16300.Identification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predicted Set-Membership Identification and Dual LP Reformulation

This module formalizes Section 4.1 (Predicted set-membership identification, Equations (27)–(31),
and Remark 2) and Section 5 Remark 3 (non-recursive cumulative dual approximation, Equations
(44)–(45)) of Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith,
*"Dual adaptive MPC using an exact set-membership reformulation"* (`arXiv:2211.16300v1`),
using `Matrix.halfspacePolyhedron` and `Matrix.farkas_affine` from
`PaperLib.Optimization.IntegerProgramming.Basic`.

## Main declarations

* `Papers.arxiv_2211_16300.SatisfiesPredictedMeasurements`,
  `Papers.arxiv_2211_16300.predictedStateRollout`,
  `Papers.arxiv_2211_16300.predictedInputRollout`,
  `Papers.arxiv_2211_16300.satisfiesPredictedMeasurements_rollout`,
  `Papers.arxiv_2211_16300.satisfiesPredictedMeasurements_iff_eq_rollout`,
  `Papers.arxiv_2211_16300.extendFinState`,
  `Papers.arxiv_2211_16300.extendFinInput`: nominal predicted state and input rollout
  $\{\hat{x}_{l|k}\}_{l=0}^{N_p}$ and $\{\hat{u}_{l|k}\}_{l=0}^{N_p-1}$ under current point
  estimate $\bar{\theta}_k$ (Equation (27), `eq:xhat`) and natural-number trajectory extensions.
* `Papers.arxiv_2211_16300.combinedPredState`,
  `Papers.arxiv_2211_16300.combinedPredInput`,
  `Papers.arxiv_2211_16300.predictedDeltaSet`,
  `Papers.arxiv_2211_16300.stepDeltaMatrix`, `Papers.arxiv_2211_16300.stepDeltaRHS`,
  `Papers.arxiv_2211_16300.predictedDeltaMatrix`,
  `Papers.arxiv_2211_16300.predictedDeltaRHS`,
  `Papers.arxiv_2211_16300.predictedDeltaSet_eq_halfspacePolyhedron`,
  `Papers.arxiv_2211_16300.theta_bar_mem_predictedDeltaSet`: predicted non-falsified parameter
  sets $\hat{\Delta}_{l|k}$ and their exact stacked `Matrix.halfspacePolyhedron` representation
  $\{\theta \mid \hat{H}_{\Delta_{l|k}} \theta \le \hat{h}_{\Delta_{l|k}}\}$ (Equation (28),
  `eq:Delta_hat`).
* `Papers.arxiv_2211_16300.IsExactEPPSLPBound`,
  `Papers.arxiv_2211_16300.inter_subset_of_isExactEPPSLPBound`,
  `Papers.arxiv_2211_16300.predictedTheta_subset_prev_of_isExactEPPSLPBound`,
  `Papers.arxiv_2211_16300.SatisfiesEPPSDualStep`,
  `Papers.arxiv_2211_16300.inter_subset_of_satisfiesEPPSDualStep`,
  `Papers.arxiv_2211_16300.exact_le_of_satisfiesEPPSDualStep`,
  `Papers.arxiv_2211_16300.exists_isExactEPPSLPBound_of_nonempty`,
  `Papers.arxiv_2211_16300.exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound`,
  `Papers.arxiv_2211_16300.isExactEPPSLPBound_iff_minimal_dual`,
  `Papers.arxiv_2211_16300.SatisfiesEPPSDualHorizon`,
  `Papers.arxiv_2211_16300.satisfiesEPPSDualHorizon_const`,
  `Papers.arxiv_2211_16300.exists_satisfiesEPPSDualHorizon_of_exact`: primal LP support
  formulation (Equations (29)–(30), `eq:Theta_hat`, `eq:EPPS_RHS`), dual LP reformulation
  (Equation (31), `eq:EPPS_RHS_Dual`), weak duality, Farkas strong duality equivalence via
  `Matrix.farkas_affine`, and multi-step horizon multiplier existence.
* `Papers.arxiv_2211_16300.cumulativePredictedDeltaSet`,
  `Papers.arxiv_2211_16300.cumulativePredictedDeltaSet_eq_predictedDeltaSet`,
  `Papers.arxiv_2211_16300.SatisfiesEPPSDualApproxStep`,
  `Papers.arxiv_2211_16300.thetaK_inter_cumulativeDelta_subset_of_satisfiesEPPSDualApproxStep`:
  Remark 3 cumulative non-recursive dual approximation (Equations (44)–(45),
  `eq:EPPS_RHS_Dual_apx`, `eq:Delta_tilde`).

## Source correspondence

* Section 4.1, `eq:xhat` (Equation (27)): `SatisfiesPredictedMeasurements`,
  `predictedStateRollout`, `predictedInputRollout`, `satisfiesPredictedMeasurements_rollout`,
  `satisfiesPredictedMeasurements_iff_eq_rollout`, `extendFinState`, `extendFinInput`.
* Section 4.1, `eq:Delta_hat` (Equation (28)): `combinedPredState`, `combinedPredInput`,
  `predictedDeltaSet`, `stepDeltaMatrix`, `stepDeltaRHS`,
  `stepDelta_le_iff_mem_halfspacePolyhedron`, `predictedDeltaMatrix`, `predictedDeltaRHS`,
  `predictedDeltaSet_eq_halfspacePolyhedron`, `theta_bar_mem_predictedDeltaSet`.
* Section 4.1, `eq:Theta_hat` (Equation (29)) & `eq:EPPS_RHS` (Equation (30)):
  `IsExactEPPSLPBound`, `inter_subset_of_isExactEPPSLPBound`,
  `h_next_le_h_prev_of_isExactEPPSLPBound`, `predictedTheta_subset_prev_of_isExactEPPSLPBound`,
  `exists_isExactEPPSLPBound_of_nonempty`.
* Section 4.1, `eq:EPPS_RHS_Dual` (Equation (31)) & Remark 2: `SatisfiesEPPSDualStep`,
  `inter_subset_of_satisfiesEPPSDualStep`, `exact_le_of_satisfiesEPPSDualStep`,
  `exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound`, `isExactEPPSLPBound_iff_minimal_dual`,
  `satisfiesEPPSDualStep_identity`, `SatisfiesEPPSDualHorizon`, `satisfiesEPPSDualHorizon_const`,
  `exists_satisfiesEPPSDualHorizon_of_exact`,
  `exists_exact_and_dual_EPPSHorizon_of_common_feasible`.
* Section 5, Remark 3, `eq:EPPS_RHS_Dual_apx` (Equation (44)) & `eq:Delta_tilde` (Equation (45)):
  `cumulativePredictedDeltaSet`, `cumulativePredictedDeltaSet_eq_predictedDeltaSet`,
  `SatisfiesEPPSDualApproxStep`,
  `thetaK_inter_cumulativeDelta_subset_of_satisfiesEPPSDualApproxStep`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Section 4.1: Predicted Measurements (Equation (27)) -/

/-- Specification of the predicted nominal state and input measurement sequences
$\{\hat{x}_{l|k}\}_{l=0}^{N_p}$ and $\{\hat{u}_{l|k}\}_{l=0}^{N_p-1}$ propagated under the
point estimate $\bar{\theta}_k$ and affine feedback law $\hat{u}_{l|k} = K(\hat{x}_{l|k} - r_{k+l})
+ v_{l|k}$ (Equation (27), `eq:xhat`). -/
def SatisfiesPredictedMeasurements {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ)
    (x_hat : Fin (N_p + 1) → Fin n → ℝ) (u_hat : Fin N_p → Fin m → ℝ) : Prop :=
  x_hat 0 = x_k ∧
  (∀ l : Fin N_p, u_hat l = tubeControlLaw K (r (k + l.val)) (v l) (x_hat l.castSucc)) ∧
  (∀ l : Fin N_p,
    x_hat l.succ = sys.systemA θ_bar *ᵥ x_hat l.castSucc + sys.systemB θ_bar *ᵥ u_hat l)

theorem satisfiesPredictedMeasurements_def {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ)
    (x_hat : Fin (N_p + 1) → Fin n → ℝ) (u_hat : Fin N_p → Fin m → ℝ) :
    SatisfiesPredictedMeasurements sys K θ_bar N_p k x_k r v x_hat u_hat ↔
      x_hat 0 = x_k ∧
      (∀ l : Fin N_p, u_hat l = tubeControlLaw K (r (k + l.val)) (v l) (x_hat l.castSucc)) ∧
      (∀ l : Fin N_p,
        x_hat l.succ = sys.systemA θ_bar *ᵥ x_hat l.castSucc + sys.systemB θ_bar *ᵥ u_hat l) :=
  Iff.rfl

/-- Explicit recursive rollout of the predicted state sequence
$\{\hat{x}_{l|k}\}_{l=0}^{N_p}$ from $\hat{x}_{0|k} = x_k$ under nominal parameter estimate
$\bar{\theta}_k$ and feedforward control sequence $v$ (Equation (27), `eq:xhat`). -/
def predictedStateRollout {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) : Fin (N_p + 1) → Fin n → ℝ :=
  Fin.induction x_k fun l x_l ↦
    sys.systemA θ_bar *ᵥ x_l +
      sys.systemB θ_bar *ᵥ tubeControlLaw K (r (k + l.val)) (v l) x_l

theorem predictedStateRollout_def {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) :
    predictedStateRollout sys K θ_bar N_p k x_k r v =
      Fin.induction x_k fun l x_l ↦
        sys.systemA θ_bar *ᵥ x_l +
          sys.systemB θ_bar *ᵥ tubeControlLaw K (r (k + l.val)) (v l) x_l := by
  rfl

@[simp]
theorem predictedStateRollout_zero {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) :
    predictedStateRollout sys K θ_bar N_p k x_k r v 0 = x_k := by
  simp [predictedStateRollout]

/-- Explicit rollout of the predicted control input sequence
$\hat{u}_{l|k} = K(\hat{x}_{l|k} - r_{k+l}) + v_{l|k}$ for $l \in \mathbb{N}_0^{N_p-1}$
(Equation (27), `eq:xhat`). -/
def predictedInputRollout {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) (l : Fin N_p) : Fin m → ℝ :=
  tubeControlLaw K (r (k + l.val)) (v l)
    (predictedStateRollout sys K θ_bar N_p k x_k r v l.castSucc)

theorem predictedInputRollout_def {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) (l : Fin N_p) :
    predictedInputRollout sys K θ_bar N_p k x_k r v l =
      tubeControlLaw K (r (k + l.val)) (v l)
        (predictedStateRollout sys K θ_bar N_p k x_k r v l.castSucc) := by
  rfl

@[simp]
theorem predictedStateRollout_succ {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) (l : Fin N_p) :
    predictedStateRollout sys K θ_bar N_p k x_k r v l.succ =
      sys.systemA θ_bar *ᵥ predictedStateRollout sys K θ_bar N_p k x_k r v l.castSucc +
        sys.systemB θ_bar *ᵥ predictedInputRollout sys K θ_bar N_p k x_k r v l := by
  simp [predictedStateRollout, predictedInputRollout]

/-- The recursive rollout `(predictedStateRollout, predictedInputRollout)` satisfies Equation (27)
(`eq:xhat`). -/
theorem satisfiesPredictedMeasurements_rollout {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ) :
    SatisfiesPredictedMeasurements sys K θ_bar N_p k x_k r v
      (predictedStateRollout sys K θ_bar N_p k x_k r v)
      (predictedInputRollout sys K θ_bar N_p k x_k r v) :=
  ⟨predictedStateRollout_zero sys K θ_bar N_p k x_k r v,
   fun _ ↦ rfl,
   predictedStateRollout_succ sys K θ_bar N_p k x_k r v⟩

/-- Uniqueness of the predicted measurement sequence: any pair `(x_hat, u_hat)` satisfying
Equation (27) coincides with `(predictedStateRollout, predictedInputRollout)`. -/
theorem satisfiesPredictedMeasurements_iff_eq_rollout {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar : Fin p → ℝ) (N_p k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N_p → Fin m → ℝ)
    (x_hat : Fin (N_p + 1) → Fin n → ℝ) (u_hat : Fin N_p → Fin m → ℝ) :
    SatisfiesPredictedMeasurements sys K θ_bar N_p k x_k r v x_hat u_hat ↔
      x_hat = predictedStateRollout sys K θ_bar N_p k x_k r v ∧
      u_hat = predictedInputRollout sys K θ_bar N_p k x_k r v := by
  constructor
  · rintro ⟨hx0, hu, hx⟩
    have hx_eq : x_hat = predictedStateRollout sys K θ_bar N_p k x_k r v := by
      ext l : 1
      refine Fin.induction ?_ ?_ l
      · rw [hx0, predictedStateRollout_zero]
      · intro j ih
        rw [hx j, hu j, ih, predictedStateRollout_succ, predictedInputRollout_def]
    refine ⟨hx_eq, ?_⟩
    ext l : 1
    rw [hu l, hx_eq, predictedInputRollout_def]
  · rintro ⟨rfl, rfl⟩
    exact satisfiesPredictedMeasurements_rollout sys K θ_bar N_p k x_k r v

/-- Extension of a finite predicted state sequence $\hat{x} : \mathrm{Fin}(N_p + 1) \to
\mathbb{R}^n$ to $\mathbb{N}$ by zero padding beyond $N_p$, for indexing via
`combinedPredState`. -/
def extendFinState {n N_p : ℕ} (x_hat : Fin (N_p + 1) → Fin n → ℝ) (i : ℕ) : Fin n → ℝ :=
  if h : i < N_p + 1 then x_hat ⟨i, h⟩ else 0

theorem extendFinState_def {n N_p : ℕ} (x_hat : Fin (N_p + 1) → Fin n → ℝ) (i : ℕ) :
    extendFinState x_hat i = if h : i < N_p + 1 then x_hat ⟨i, h⟩ else 0 := by
  rfl

@[simp]
theorem extendFinState_coe {n N_p : ℕ} (x_hat : Fin (N_p + 1) → Fin n → ℝ)
    (l : Fin (N_p + 1)) :
    extendFinState x_hat l.val = x_hat l := by
  simp [extendFinState, l.isLt]

theorem extendFinState_of_le {n N_p : ℕ} (x_hat : Fin (N_p + 1) → Fin n → ℝ)
    {i : ℕ} (hi : N_p + 1 ≤ i) :
    extendFinState x_hat i = 0 := by
  simp [extendFinState, Nat.not_lt.mpr hi]

/-- Extension of a finite predicted input sequence $\hat{u} : \mathrm{Fin}\,N_p \to \mathbb{R}^m$
to $\mathbb{N}$ by zero padding beyond $N_p - 1$, for indexing via `combinedPredInput`. -/
def extendFinInput {m N_p : ℕ} (u_hat : Fin N_p → Fin m → ℝ) (i : ℕ) : Fin m → ℝ :=
  if h : i < N_p then u_hat ⟨i, h⟩ else 0

theorem extendFinInput_def {m N_p : ℕ} (u_hat : Fin N_p → Fin m → ℝ) (i : ℕ) :
    extendFinInput u_hat i = if h : i < N_p then u_hat ⟨i, h⟩ else 0 := by
  rfl

@[simp]
theorem extendFinInput_coe {m N_p : ℕ} (u_hat : Fin N_p → Fin m → ℝ) (l : Fin N_p) :
    extendFinInput u_hat l.val = u_hat l := by
  simp [extendFinInput, l.isLt]

theorem extendFinInput_of_le {m N_p : ℕ} (u_hat : Fin N_p → Fin m → ℝ)
    {i : ℕ} (hi : N_p ≤ i) :
    extendFinInput u_hat i = 0 := by
  simp [extendFinInput, Nat.not_lt.mpr hi]

/-! ### Section 4.1: Predicted Non-Falsified Parameter Sets (Equation (28)) -/

/-- Combined historical and predicted state trajectory $\hat{x}_{i|k}$ indexed by relative step
$i \in \mathbb{Z}$, returning the predicted state $\hat{x}_{i|k}$ for $i \ge 0$ and the historical
measurement $x_{k+i}$ for $i < 0$ (Equation (28), `eq:Delta_hat`). -/
def combinedPredState {n : ℕ} (x_hist : ℤ → Fin n → ℝ) (x_hat : ℕ → Fin n → ℝ)
    (k i : ℤ) : Fin n → ℝ :=
  if 0 ≤ i then x_hat i.toNat else x_hist (k + i)

theorem combinedPredState_def {n : ℕ} (x_hist : ℤ → Fin n → ℝ) (x_hat : ℕ → Fin n → ℝ)
    (k i : ℤ) :
    combinedPredState x_hist x_hat k i =
      if 0 ≤ i then x_hat i.toNat else x_hist (k + i) := by
  rfl

@[simp]
theorem combinedPredState_of_nonneg {n : ℕ} (x_hist : ℤ → Fin n → ℝ) (x_hat : ℕ → Fin n → ℝ)
    (k : ℤ) {i : ℤ} (hi : 0 ≤ i) :
    combinedPredState x_hist x_hat k i = x_hat i.toNat := by
  simp [combinedPredState, hi]

@[simp]
theorem combinedPredState_of_lt_zero {n : ℕ} (x_hist : ℤ → Fin n → ℝ) (x_hat : ℕ → Fin n → ℝ)
    (k : ℤ) {i : ℤ} (hi : i < 0) :
    combinedPredState x_hist x_hat k i = x_hist (k + i) := by
  simp [combinedPredState, not_le.mpr hi]

/-- Combined historical and predicted input trajectory $\hat{u}_{i|k}$ indexed by relative step
$i \in \mathbb{Z}$, returning the predicted input $\hat{u}_{i|k}$ for $i \ge 0$ and the historical
input $u_{k+i}$ for $i < 0$ (Equation (28), `eq:Delta_hat`). -/
def combinedPredInput {m : ℕ} (u_hist : ℤ → Fin m → ℝ) (u_hat : ℕ → Fin m → ℝ)
    (k i : ℤ) : Fin m → ℝ :=
  if 0 ≤ i then u_hat i.toNat else u_hist (k + i)

theorem combinedPredInput_def {m : ℕ} (u_hist : ℤ → Fin m → ℝ) (u_hat : ℕ → Fin m → ℝ)
    (k i : ℤ) :
    combinedPredInput u_hist u_hat k i =
      if 0 ≤ i then u_hat i.toNat else u_hist (k + i) := by
  rfl

@[simp]
theorem combinedPredInput_of_nonneg {m : ℕ} (u_hist : ℤ → Fin m → ℝ) (u_hat : ℕ → Fin m → ℝ)
    (k : ℤ) {i : ℤ} (hi : 0 ≤ i) :
    combinedPredInput u_hist u_hat k i = u_hat i.toNat := by
  simp [combinedPredInput, hi]

@[simp]
theorem combinedPredInput_of_lt_zero {m : ℕ} (u_hist : ℤ → Fin m → ℝ) (u_hat : ℕ → Fin m → ℝ)
    (k : ℤ) {i : ℤ} (hi : i < 0) :
    combinedPredInput u_hist u_hat k i = u_hist (k + i) := by
  simp [combinedPredInput, not_le.mpr hi]

/-- The predicted non-falsified parameter set
$\hat{\Delta}_{l|k} = \{\theta \in \mathbb{R}^p \mid \hat{x}_{i+1|k} - A(\theta) \hat{x}_{i|k}
- B(\theta) \hat{u}_{i|k} \in \mathbb{W}, \forall i \in \mathbb{N}_{l-\tau}^{l-1}\}$
at prediction step $l$ (first line of Equation (28), `eq:Delta_hat`). -/
def predictedDeltaSet {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) : Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Icc (l - (τ : ℤ)) (l - 1),
    x_comb (i + 1) - sys.systemA θ *ᵥ x_comb i - sys.systemB θ *ᵥ u_comb i ∈ W}

theorem predictedDeltaSet_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) :
    predictedDeltaSet sys W x_comb u_comb τ l =
      {θ | ∀ i ∈ Finset.Icc (l - (τ : ℤ)) (l - 1),
        x_comb (i + 1) - sys.systemA θ *ᵥ x_comb i - sys.systemB θ *ᵥ u_comb i ∈ W} := by
  rfl

@[simp, grind =]
theorem mem_predictedDeltaSet_iff {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) (θ : Fin p → ℝ) :
    θ ∈ predictedDeltaSet sys W x_comb u_comb τ l ↔
      ∀ i ∈ Finset.Icc (l - (τ : ℤ)) (l - 1),
        x_comb (i + 1) - sys.systemA θ *ᵥ x_comb i - sys.systemB θ *ᵥ u_comb i ∈ W :=
  Iff.rfl

/-- Single-step hyperplane matrix
$-H_w D(\hat{x}_{i|k}, \hat{u}_{i|k}) \in \mathbb{R}^{n_w \times p}$
contributing to $\hat{H}_{\Delta_{l|k}}$ at window index $i$ (Equations (7) and (28)). -/
def stepDeltaMatrix {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) :
    Matrix (Fin n_w) (Fin p) ℝ :=
  -(H_w * sys.regressorD x_i u_i)

theorem stepDeltaMatrix_def {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) :
    stepDeltaMatrix sys H_w x_i u_i = -(H_w * sys.regressorD x_i u_i) := by
  rfl

theorem stepDeltaMatrix_apply {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (x_i : Fin n → ℝ) (u_i : Fin m → ℝ)
    (row : Fin n_w) (col : Fin p) :
    stepDeltaMatrix sys H_w x_i u_i row col = -(H_w * sys.regressorD x_i u_i) row col := by
  rfl

/-- Single-step hyperplane right-hand side vector
$h_w + H_w d_{i+1|k} \in \mathbb{R}^{n_w}$ contributing to $\hat{h}_{\Delta_{l|k}}$ at window index
$i$ (Equations (7) and (28)). -/
def stepDeltaRHS {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) : Fin n_w → ℝ :=
  h_w + H_w *ᵥ sys.residualVec x_i u_i x_next

theorem stepDeltaRHS_def {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) :
    stepDeltaRHS sys H_w h_w x_i u_i x_next = h_w + H_w *ᵥ sys.residualVec x_i u_i x_next := by
  rfl

theorem stepDeltaRHS_apply {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) (row : Fin n_w) :
    stepDeltaRHS sys H_w h_w x_i u_i x_next row =
      h_w row + (H_w *ᵥ sys.residualVec x_i u_i x_next) row := by
  rfl

/-- Single-step equivalence between disturbance polyhedron membership in
`H_w.halfspacePolyhedron h_w` and the linear inequality
`stepDeltaMatrix sys H_w x_i u_i *ᵥ θ ≤ stepDeltaRHS sys H_w h_w x_i u_i x_next`. -/
theorem stepDelta_le_iff_mem_halfspacePolyhedron {n m p n_w : ℕ}
    (sys : UncertainLinearSystem n m p) (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) (θ : Fin p → ℝ) :
    stepDeltaMatrix sys H_w x_i u_i *ᵥ θ ≤ stepDeltaRHS sys H_w h_w x_i u_i x_next ↔
      x_next - sys.systemA θ *ᵥ x_i - sys.systemB θ *ᵥ u_i ∈ H_w.halfspacePolyhedron h_w := by
  rw [Matrix.mem_halfspacePolyhedron_iff, sys.sub_systemA_sub_systemB_eq θ x_i u_i x_next,
    stepDeltaMatrix_def, stepDeltaRHS_def,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  constructor <;> intro h row <;> {
    have hrow := h row
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hrow ⊢
    linarith
  }

/-- Stacked hyperplane matrix $\hat{H}_{\Delta_{l|k}} \in \mathbb{R}^{(\tau n_w) \times p}$ over
the window $i \in \mathbb{N}_{l-\tau}^{l-1}$, indexed via `finProdFinEquiv` (second line of
Equation (28), `eq:Delta_hat`). -/
def predictedDeltaMatrix {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) : Matrix (Fin (τ * n_w)) (Fin p) ℝ :=
  Matrix.of fun idx col ↦
    let sr := finProdFinEquiv.symm idx
    let i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
    stepDeltaMatrix sys H_w (x_comb i) (u_comb i) sr.2 col

theorem predictedDeltaMatrix_def {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) :
    predictedDeltaMatrix sys H_w x_comb u_comb τ l =
      Matrix.of fun idx col ↦
        let sr := finProdFinEquiv.symm idx
        let i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
        stepDeltaMatrix sys H_w (x_comb i) (u_comb i) sr.2 col := by
  rfl

theorem predictedDeltaMatrix_apply {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) (idx : Fin (τ * n_w)) (col : Fin p) :
    predictedDeltaMatrix sys H_w x_comb u_comb τ l idx col =
      let sr := finProdFinEquiv.symm idx
      let i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
      stepDeltaMatrix sys H_w (x_comb i) (u_comb i) sr.2 col := by
  rfl

/-- Stacked hyperplane right-hand side vector $\hat{h}_{\Delta_{l|k}} \in \mathbb{R}^{\tau n_w}$
over the window $i \in \mathbb{N}_{l-\tau}^{l-1}$, indexed via `finProdFinEquiv` (second line of
Equation (28), `eq:Delta_hat`). -/
def predictedDeltaRHS {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) : Fin (τ * n_w) → ℝ :=
  fun idx ↦
    let sr := finProdFinEquiv.symm idx
    let i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
    stepDeltaRHS sys H_w h_w (x_comb i) (u_comb i) (x_comb (i + 1)) sr.2

theorem predictedDeltaRHS_def {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) :
    predictedDeltaRHS sys H_w h_w x_comb u_comb τ l =
      fun idx ↦
        let sr := finProdFinEquiv.symm idx
        let i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
        stepDeltaRHS sys H_w h_w (x_comb i) (u_comb i) (x_comb (i + 1)) sr.2 := by
  rfl

theorem predictedDeltaRHS_apply {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) (idx : Fin (τ * n_w)) :
    predictedDeltaRHS sys H_w h_w x_comb u_comb τ l idx =
      let sr := finProdFinEquiv.symm idx
      let i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
      stepDeltaRHS sys H_w h_w (x_comb i) (u_comb i) (x_comb (i + 1)) sr.2 := by
  rfl

/-- Exact polyhedral reformulation of the predicted non-falsified set
$\hat{\Delta}_{l|k} = \{\theta \mid \hat{H}_{\Delta_{l|k}} \theta \le \hat{h}_{\Delta_{l|k}}\}$
(Equation (28), `eq:Delta_hat`) via `Matrix.halfspacePolyhedron`. -/
theorem predictedDeltaSet_eq_halfspacePolyhedron {n m p n_w : ℕ}
    (sys : UncertainLinearSystem n m p) (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ) (τ : ℕ) (l : ℤ) :
    predictedDeltaSet sys (H_w.halfspacePolyhedron h_w) x_comb u_comb τ l =
      (predictedDeltaMatrix sys H_w x_comb u_comb τ l).halfspacePolyhedron
        (predictedDeltaRHS sys H_w h_w x_comb u_comb τ l) := by
  ext θ
  rw [mem_predictedDeltaSet_iff, Matrix.mem_halfspacePolyhedron_iff]
  constructor
  · intro h idx
    set sr := finProdFinEquiv.symm idx
    set i : ℤ := l - (τ : ℤ) + (sr.1.val : ℤ)
    have hi_mem : i ∈ Finset.Icc (l - (τ : ℤ)) (l - 1) := by
      rw [Finset.mem_Icc]
      have hs : sr.1.val < τ := sr.1.isLt
      omega
    exact (stepDelta_le_iff_mem_halfspacePolyhedron sys H_w h_w
      (x_comb i) (u_comb i) (x_comb (i + 1)) θ).mpr (h i hi_mem) sr.2
  · intro h i hi
    rw [Finset.mem_Icc] at hi
    rw [← stepDelta_le_iff_mem_halfspacePolyhedron]
    intro r
    have hs_nonneg : 0 ≤ i - (l - (τ : ℤ)) := by omega
    have hs_lt : (i - (l - (τ : ℤ))).toNat < τ := by omega
    let s : Fin τ := ⟨(i - (l - (τ : ℤ))).toNat, hs_lt⟩
    have hi_eq : l - (τ : ℤ) + (s.val : ℤ) = i := by dsimp [s]; omega
    have hidx := h (finProdFinEquiv (s, r))
    dsimp [predictedDeltaMatrix, predictedDeltaRHS, Matrix.mulVec, dotProduct] at hidx
    rw [Equiv.symm_apply_apply] at hidx
    dsimp at hidx
    rwa [hi_eq] at hidx

/-- When $0 \in \mathbb{W}$ and $\tau \le l \le N_p$, the nominal point estimate $\bar{\theta}_k$
generating the disturbance-free predicted trajectory in Equation (27) always belongs to the
predicted non-falsified set $\hat{\Delta}_{l|k}$. -/
theorem theta_bar_mem_predictedDeltaSet {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (θ_bar : Fin p → ℝ)
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    {τ l N_p : ℕ} (h0 : (0 : Fin n → ℝ) ∈ W)
    (hτl : τ ≤ l) (hlN : l ≤ N_p)
    (hpred : ∀ t : ℕ, t < N_p →
      x_comb ((t : ℤ) + 1) =
        sys.systemA θ_bar *ᵥ x_comb (t : ℤ) + sys.systemB θ_bar *ᵥ u_comb (t : ℤ)) :
    θ_bar ∈ predictedDeltaSet sys W x_comb u_comb τ (l : ℤ) := by
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi_nonneg : 0 ≤ i := by omega
  have hi_lt : i.toNat < N_p := by omega
  have hi_eq : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi_nonneg
  have hstep := hpred i.toNat hi_lt
  rw [hi_eq] at hstep
  have hzero : x_comb (i + 1) - sys.systemA θ_bar *ᵥ x_comb i -
      sys.systemB θ_bar *ᵥ u_comb i = 0 := by
    rw [hstep]
    ext row
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    ring
  rwa [hzero]

/-! ### Section 4.1: Primal LP Support Bound and Dual LP Reformulation (Equations (29)–(31)) -/

/-- Primal linear programming support specification (Equations (29)–(30), `eq:Theta_hat`,
`eq:EPPS_RHS`): for each row $i \in \mathbb{N}_1^{n_\theta}$, $[\hat{h}_{\theta_{l|k}}]_i$ is the
least upper bound of $[H_\theta]_i \theta$ over
$\{\theta \mid H_\theta \theta \le \hat{h}_{\theta_{l-1|k}} \land
\hat{H}_{\Delta_{l|k}} \theta \le \hat{h}_{\Delta_{l|k}}\}$. -/
def IsExactEPPSLPBound {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin m_Δ → ℝ) (h_next : Fin n_θ → ℝ) : Prop :=
  ∀ i : Fin n_θ,
    IsLUB ((fun θ : Fin p → ℝ ↦ (H_θ *ᵥ θ) i) ''
      {θ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ}) (h_next i)

theorem isExactEPPSLPBound_def {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin m_Δ → ℝ) (h_next : Fin n_θ → ℝ) :
    IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next ↔
      ∀ i : Fin n_θ,
        IsLUB ((fun θ : Fin p → ℝ ↦ (H_θ *ᵥ θ) i) ''
          {θ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ}) (h_next i) :=
  Iff.rfl

/-- Under the primal LP definition (Equation (30)), the bounding box
$\hat{\Theta}_{l|k} = H_\theta.\mathrm{halfspacePolyhedron}\ \hat{h}_{\theta_{l|k}}$ contains
the intersection $\hat{\Theta}_{l-1|k} \cap \hat{\Delta}_{l|k}$. -/
theorem inter_subset_of_isExactEPPSLPBound {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ} {h_next : Fin n_θ → ℝ}
    (hlub : IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next) :
    {θ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ} ⊆ H_θ.halfspacePolyhedron h_next := by
  intro θ hθ
  rw [Matrix.mem_halfspacePolyhedron_iff]
  exact fun i ↦ (hlub i).1 ⟨θ, hθ, rfl⟩

/-- Under the primal LP definition (Equation (30)), the support vector is non-increasing:
$\hat{h}_{\theta_{l|k}} \le \hat{h}_{\theta_{l-1|k}}$. -/
theorem h_next_le_h_prev_of_isExactEPPSLPBound {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ} {h_next : Fin n_θ → ℝ}
    (hlub : IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next) :
    h_next ≤ h_prev := by
  intro i
  refine (hlub i).2 ?_
  rintro _ ⟨θ, ⟨hθ_prev, _⟩, rfl⟩
  exact hθ_prev i

/-- Under the primal LP definition (Equation (30)), predicted parameter sets are monotonically
nested: $\hat{\Theta}_{l|k} \subseteq \hat{\Theta}_{l-1|k}$ (verifying the claim in Section 4.2,
`main_ESM.tex:397`). -/
theorem predictedTheta_subset_prev_of_isExactEPPSLPBound {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ} {h_next : Fin n_θ → ℝ}
    (hlub : IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next) :
    H_θ.halfspacePolyhedron h_next ⊆ H_θ.halfspacePolyhedron h_prev :=
  halfspacePolyhedron_mono (h_next_le_h_prev_of_isExactEPPSLPBound hlub)

/-- Dual LP reformulation of the one-step predicted set-membership update (Equation (31),
`eq:EPPS_RHS_Dual`), with Lagrange multiplier matrix
$\hat{\Psi}_{l|k} = [\Psi_\theta \;\; \Psi_\Delta]$ split into blocks
$\Psi_\theta \in \mathbb{R}_{\ge 0}^{n_\theta \times n_\theta}$ and
$\Psi_\Delta \in \mathbb{R}_{\ge 0}^{n_\theta \times m_\Delta}$. -/
def SatisfiesEPPSDualStep {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin m_Δ → ℝ)
    (Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ)
    (h_next : Fin n_θ → ℝ) : Prop :=
  h_next = Ψ_θ *ᵥ h_prev + Ψ_Δ *ᵥ h_Δ ∧
  Ψ_θ * H_θ + Ψ_Δ * H_Δ = H_θ ∧
  (∀ i j, 0 ≤ Ψ_θ i j) ∧ (∀ i s, 0 ≤ Ψ_Δ i s)

theorem satisfiesEPPSDualStep_def {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin m_Δ → ℝ)
    (Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ)
    (h_next : Fin n_θ → ℝ) :
    SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ Ψ_θ Ψ_Δ h_next ↔
      h_next = Ψ_θ *ᵥ h_prev + Ψ_Δ *ᵥ h_Δ ∧
      Ψ_θ * H_θ + Ψ_Δ * H_Δ = H_θ ∧
      (∀ i j, 0 ≤ Ψ_θ i j) ∧ (∀ i s, 0 ≤ Ψ_Δ i s) :=
  Iff.rfl

/-- **Weak Duality / Sound Over-Approximation** for Equation (31) (`eq:EPPS_RHS_Dual`): any dual
feasible pair $(\Psi_\theta, \Psi_\Delta)$ yields a hyperbox right-hand side `h_next` whose
polytope $\hat{\Theta}_{l|k}$ contains $\hat{\Theta}_{l-1|k} \cap \hat{\Delta}_{l|k}$. -/
theorem inter_subset_of_satisfiesEPPSDualStep {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ}
    {Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ} {Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ}
    {h_next : Fin n_θ → ℝ}
    (hdual : SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ Ψ_θ Ψ_Δ h_next) :
    {θ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ} ⊆ H_θ.halfspacePolyhedron h_next := by
  rcases hdual with ⟨hh, hH, hΨθ, hΨΔ⟩
  rintro θ ⟨hθ_prev, hθ_Δ⟩
  rw [Matrix.mem_halfspacePolyhedron_iff, ← hH, hh, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  intro i
  exact add_le_add (mulVec_mono_of_nonneg hΨθ hθ_prev i) (mulVec_mono_of_nonneg hΨΔ hθ_Δ i)

/-- Any dual feasible vector `h_next` satisfying Equation (31) upper-bounds the exact primal LP
support vector `h_opt` of Equation (30). -/
theorem exact_le_of_satisfiesEPPSDualStep {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ}
    {Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ} {Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ}
    {h_opt h_next : Fin n_θ → ℝ}
    (hlub : IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_opt)
    (hdual : SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ Ψ_θ Ψ_Δ h_next) :
    h_opt ≤ h_next := by
  intro i
  refine (hlub i).2 ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hmem := inter_subset_of_satisfiesEPPSDualStep hdual hθ
  rw [Matrix.mem_halfspacePolyhedron_iff] at hmem
  exact hmem i

/-- Existence of the exact primal LP support bound (Equation (30), `eq:EPPS_RHS`) from
nonemptiness alone: since `H_θ *ᵥ θ ≤ h_prev` already bounds each coordinate `(H_θ *ᵥ θ) i`
above by `h_prev i`, the row-wise suprema exist whenever the feasible intersection
`{θ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ}` is nonempty. -/
theorem exists_isExactEPPSLPBound_of_nonempty {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ}
    (hne : {θ : Fin p → ℝ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ}.Nonempty) :
    ∃ h_next : Fin n_θ → ℝ, IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next := by
  let h_next : Fin n_θ → ℝ := fun i ↦
    sSup ((fun θ : Fin p → ℝ ↦ (H_θ *ᵥ θ) i) ''
      {θ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ})
  refine ⟨h_next, fun i ↦ isLUB_csSup (hne.image _) ?_⟩
  exact ⟨h_prev i, by rintro _ ⟨θ, ⟨hθ_prev, _⟩, rfl⟩; exact hθ_prev i⟩

/-- **Strong Duality for Equation (31)** (`main_ESM.tex:381-382`): whenever the feasible
intersection $\{\theta \mid H_\theta \theta \le h_{\mathrm{prev}} \land
H_\Delta \theta \le h_\Delta\}$ is nonempty, any exact primal LP support vector `h_next` satisfying
`IsExactEPPSLPBound` (Equation (30)) is realized by nonnegative dual Lagrange multipliers
$(\Psi_\theta, \Psi_\Delta)$ satisfying `SatisfiesEPPSDualStep` (Equation (31)), proved via
`Matrix.farkas_affine`. -/
theorem exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ} {h_next : Fin n_θ → ℝ}
    (hne : {θ : Fin p → ℝ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ}.Nonempty)
    (hlub : IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next) :
    ∃ (Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ),
      SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ Ψ_θ Ψ_Δ h_next := by
  classical
  let A : Matrix (Fin n_θ ⊕ Fin m_Δ) (Fin p) ℝ :=
    Matrix.of fun r k ↦ match r with
      | Sum.inl j => H_θ j k
      | Sum.inr s => H_Δ s k
  let b : Fin n_θ ⊕ Fin m_Δ → ℝ := fun r ↦ match r with
    | Sum.inl j => h_prev j
    | Sum.inr s => h_Δ s
  have hA_iff (θ : Fin p → ℝ) : A *ᵥ θ ≤ b ↔ H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ := by
    constructor
    · intro h
      exact ⟨fun j ↦ h (Sum.inl j), fun s ↦ h (Sum.inr s)⟩
    · rintro ⟨h1, h2⟩ r
      cases r with
      | inl j => exact h1 j
      | inr s => exact h2 s
  have hA_feas : ∃ θ : Fin p → ℝ, A *ᵥ θ ≤ b := by
    obtain ⟨θ₀, hθ₀⟩ := hne
    exact ⟨θ₀, (hA_iff θ₀).mpr hθ₀⟩
  have hrow : ∀ i : Fin n_θ, ∃ u_i : Fin n_θ ⊕ Fin m_Δ → ℝ,
      0 ≤ u_i ∧ Aᵀ *ᵥ u_i = H_θ i ∧ u_i ⬝ᵥ b ≤ h_next i := by
    intro i
    refine (Matrix.farkas_affine hA_feas (H_θ i) (h_next i)).mp ?_
    intro θ hθ
    exact (hlub i).1 ⟨θ, (hA_iff θ).mp hθ, rfl⟩
  choose u hu_nonneg hu_eq hu_dot using hrow
  have hdot_eq : ∀ i : Fin n_θ, u i ⬝ᵥ b = h_next i := by
    intro i
    refine le_antisymm (hu_dot i) ((hlub i).2 ?_)
    rintro _ ⟨θ, hθ, rfl⟩
    have hAθ : A *ᵥ θ ≤ b := (hA_iff θ).mpr hθ
    have hle : u i ⬝ᵥ (A *ᵥ θ) ≤ u i ⬝ᵥ b :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hAθ r) (hu_nonneg i r)
    have hpair : (H_θ *ᵥ θ) i = u i ⬝ᵥ (A *ᵥ θ) := by
      change H_θ i ⬝ᵥ θ = u i ⬝ᵥ (A *ᵥ θ)
      rw [← hu_eq i, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    dsimp only
    rw [hpair]
    exact hle
  let Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ := Matrix.of fun i j ↦ u i (Sum.inl j)
  let Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ := Matrix.of fun i s ↦ u i (Sum.inr s)
  refine ⟨Ψ_θ, Ψ_Δ, ?_, ?_, fun i j ↦ hu_nonneg i (Sum.inl j), fun i s ↦ hu_nonneg i (Sum.inr s)⟩
  · ext i
    rw [← hdot_eq i]
    simp [Ψ_θ, Ψ_Δ, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · ext i k
    have hk := congrFun (hu_eq i) k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
      Fintype.sum_sum_type] at hk
    have hk' : (∑ j : Fin n_θ, u i (Sum.inl j) * H_θ j k) +
        (∑ s : Fin m_Δ, u i (Sum.inr s) * H_Δ s k) = H_θ i k := by
      simpa [mul_comm] using hk
    simpa [Ψ_θ, Ψ_Δ, Matrix.mul_apply] using hk'

/-- Exact primal-dual equivalence for Equations (30)–(31): when the intersection
$\{\theta \mid H_\theta \theta \le h_{\mathrm{prev}} \land H_\Delta \theta \le h_\Delta\}$ is
nonempty, `h_next` satisfies the primal LP bound `IsExactEPPSLPBound` if and only if it is
realized by dual multipliers `(Ψ_θ, Ψ_Δ)` and minimizes `h'` over all dual-feasible steps. -/
theorem isExactEPPSLPBound_iff_minimal_dual {p n_θ m_Δ : ℕ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin m_Δ → ℝ} {h_next : Fin n_θ → ℝ}
    (hne : {θ : Fin p → ℝ | H_θ *ᵥ θ ≤ h_prev ∧ H_Δ *ᵥ θ ≤ h_Δ}.Nonempty) :
    IsExactEPPSLPBound H_θ h_prev H_Δ h_Δ h_next ↔
      (∃ (Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ),
        SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ Ψ_θ Ψ_Δ h_next) ∧
      (∀ (Ψ_θ' : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ' : Matrix (Fin n_θ) (Fin m_Δ) ℝ)
        (h' : Fin n_θ → ℝ),
        SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ Ψ_θ' Ψ_Δ' h' → h_next ≤ h') := by
  constructor
  · intro hlub
    refine ⟨exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound hne hlub,
      fun _ _ _ hdual ↦ exact_le_of_satisfiesEPPSDualStep hlub hdual⟩
  · rintro ⟨⟨Ψ_θ, Ψ_Δ, hdual⟩, hmin⟩
    obtain ⟨h_opt, hlub_opt⟩ := exists_isExactEPPSLPBound_of_nonempty hne
    obtain ⟨Ψ_θ_opt, Ψ_Δ_opt, hdual_opt⟩ :=
      exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound hne hlub_opt
    have h_opt_le : h_opt ≤ h_next := exact_le_of_satisfiesEPPSDualStep hlub_opt hdual
    have h_le_opt : h_next ≤ h_opt := hmin Ψ_θ_opt Ψ_Δ_opt h_opt hdual_opt
    have heq : h_next = h_opt := le_antisymm h_le_opt h_opt_le
    rwa [heq]

/-- Universal dual feasibility witness for Equation (31) (`eq:EPPS_RHS_Dual`): choosing
$\Psi_\theta = I_{n_\theta}$ and $\Psi_\Delta = 0$ is always feasible for any
$\hat{H}_{\Delta_{l|k}}$ and $\hat{h}_{\Delta_{l|k}}$, propagating
$\hat{h}_{\theta_{l|k}} = \hat{h}_{\theta_{l-1|k}}$. -/
theorem satisfiesEPPSDualStep_identity {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (H_Δ : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin m_Δ → ℝ) :
    SatisfiesEPPSDualStep H_θ h_prev H_Δ h_Δ 1 0 h_prev := by
  refine ⟨by simp, by simp, ?_, fun _ _ ↦ le_rfl⟩
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- Full prediction-horizon specification of the dual predicted parameter set sequence
$\{\hat{h}_{\theta_{l|k}}\}_{l=0}^N$ (Equations (29)–(31), `main_ESM.tex:360-380`):
* at $l = 0$, $\hat{h}_{\theta_{0|k}} = h_{\theta_k}$;
* for $1 \le l \le N_p$, $\hat{h}_{\theta_{l|k}}$ satisfies the dual LP equations (31);
* for $N_p < l \le N$, $\hat{h}_{\theta_{l|k}} = \hat{h}_{\theta_{N_p|k}}$ (no further
  identification is modeled beyond the look-ahead horizon $N_p$, `main_ESM.tex:370`). -/
def SatisfiesEPPSDualHorizon {p n_θ m_Δ N N_p : ℕ} (hNp : N_p ≤ N)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (H_Δ : Fin N_p → Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin N_p → Fin m_Δ → ℝ)
    (Ψ_θ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Fin N_p → Matrix (Fin n_θ) (Fin m_Δ) ℝ)
    (h_θ_hat : Fin (N + 1) → Fin n_θ → ℝ) : Prop :=
  h_θ_hat 0 = h_θ_k ∧
  (∀ l : Fin N_p,
    SatisfiesEPPSDualStep H_θ (h_θ_hat ⟨l.val, by omega⟩)
      (H_Δ l) (h_Δ l) (Ψ_θ l) (Ψ_Δ l) (h_θ_hat ⟨l.val + 1, by omega⟩)) ∧
  (∀ l : Fin (N + 1), N_p ≤ l.val → h_θ_hat l = h_θ_hat ⟨N_p, by omega⟩)

theorem satisfiesEPPSDualHorizon_def {p n_θ m_Δ N N_p : ℕ} (hNp : N_p ≤ N)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (H_Δ : Fin N_p → Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin N_p → Fin m_Δ → ℝ)
    (Ψ_θ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Fin N_p → Matrix (Fin n_θ) (Fin m_Δ) ℝ)
    (h_θ_hat : Fin (N + 1) → Fin n_θ → ℝ) :
    SatisfiesEPPSDualHorizon hNp H_θ h_θ_k H_Δ h_Δ Ψ_θ Ψ_Δ h_θ_hat ↔
      h_θ_hat 0 = h_θ_k ∧
      (∀ l : Fin N_p,
        SatisfiesEPPSDualStep H_θ (h_θ_hat ⟨l.val, by omega⟩)
          (H_Δ l) (h_Δ l) (Ψ_θ l) (Ψ_Δ l) (h_θ_hat ⟨l.val + 1, by omega⟩)) ∧
      (∀ l : Fin (N + 1), N_p ≤ l.val → h_θ_hat l = h_θ_hat ⟨N_p, by omega⟩) := by
  rfl

/-- Constant-tube feasibility witness across the full prediction horizon $[0, N]$: setting
$\hat{h}_{\theta_{l|k}} = h_{\theta_k}$ (so $\hat{\Theta}_{l|k} = \Theta_k$) with
$\Psi_\theta = I_{n_\theta}$ and $\Psi_\Delta = 0$ satisfies `SatisfiesEPPSDualHorizon` for any
predicted regressor/residual matrices. -/
theorem satisfiesEPPSDualHorizon_const {p n_θ m_Δ N N_p : ℕ} (hNp : N_p ≤ N)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (H_Δ : Fin N_p → Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ : Fin N_p → Fin m_Δ → ℝ) :
    SatisfiesEPPSDualHorizon hNp H_θ h_θ_k H_Δ h_Δ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ h_θ_k) :=
  ⟨rfl, fun l ↦ satisfiesEPPSDualStep_identity H_θ h_θ_k (H_Δ l) (h_Δ l), fun _ _ ↦ rfl⟩

/-- Existence of dual Lagrange multipliers `(Ψ_θ, Ψ_Δ)` realizing any exact primal horizon
sequence `h_θ_hat` satisfying Equations (29)–(30) across `[0, N]`. -/
theorem exists_satisfiesEPPSDualHorizon_of_exact {p n_θ m_Δ N N_p : ℕ} (hNp : N_p ≤ N)
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {H_Δ : Fin N_p → Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin N_p → Fin m_Δ → ℝ}
    {h_θ_hat : Fin (N + 1) → Fin n_θ → ℝ}
    (h0 : h_θ_hat 0 = h_θ_k)
    (hne : ∀ l : Fin N_p,
      {θ : Fin p → ℝ | H_θ *ᵥ θ ≤ h_θ_hat ⟨l.val, by omega⟩ ∧ H_Δ l *ᵥ θ ≤ h_Δ l}.Nonempty)
    (hexact : ∀ l : Fin N_p,
      IsExactEPPSLPBound H_θ (h_θ_hat ⟨l.val, by omega⟩) (H_Δ l) (h_Δ l)
        (h_θ_hat ⟨l.val + 1, by omega⟩))
    (hconst : ∀ l : Fin (N + 1), N_p ≤ l.val → h_θ_hat l = h_θ_hat ⟨N_p, by omega⟩) :
    ∃ (Ψ_θ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ)
      (Ψ_Δ : Fin N_p → Matrix (Fin n_θ) (Fin m_Δ) ℝ),
      SatisfiesEPPSDualHorizon hNp H_θ h_θ_k H_Δ h_Δ Ψ_θ Ψ_Δ h_θ_hat := by
  classical
  have hstep : ∀ l : Fin N_p,
      ∃ (Ψ_θ_l : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ_l : Matrix (Fin n_θ) (Fin m_Δ) ℝ),
        SatisfiesEPPSDualStep H_θ (h_θ_hat ⟨l.val, by omega⟩)
          (H_Δ l) (h_Δ l) Ψ_θ_l Ψ_Δ_l (h_θ_hat ⟨l.val + 1, by omega⟩) :=
    fun l ↦ exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound (hne l) (hexact l)
  choose Ψ_θ Ψ_Δ hΨ using hstep
  exact ⟨Ψ_θ, Ψ_Δ, h0, hΨ, hconst⟩

/-- Whenever there is a parameter $\theta_0 \in \Theta_k$ consistent with every predicted
non-falsified constraint $H_{\Delta_l} \theta_0 \le h_{\Delta_l}$ ($0 \le l < N_p$), the exact
primal LP recursion (Equations (29)–(30)) and its dual multipliers $(\Psi_\theta, \Psi_\Delta)$
(Equation (31)) both exist across the full prediction horizon $[0, N]$, and satisfy
$\hat{\Theta}_{l|k} \subseteq \Theta_k$ for all $l \in \mathbb{N}_0^N$. -/
theorem exists_exact_and_dual_EPPSHorizon_of_common_feasible {p n_θ m_Δ N N_p : ℕ}
    (hNp : N_p ≤ N)
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {H_Δ : Fin N_p → Matrix (Fin m_Δ) (Fin p) ℝ} {h_Δ : Fin N_p → Fin m_Δ → ℝ}
    (hcommon : ∃ θ₀ : Fin p → ℝ,
      θ₀ ∈ H_θ.halfspacePolyhedron h_θ_k ∧ ∀ l : Fin N_p, H_Δ l *ᵥ θ₀ ≤ h_Δ l) :
    ∃ (h_θ_hat : Fin (N + 1) → Fin n_θ → ℝ)
      (Ψ_θ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ)
      (Ψ_Δ : Fin N_p → Matrix (Fin n_θ) (Fin m_Δ) ℝ),
      (∀ l : Fin N_p,
        IsExactEPPSLPBound H_θ (h_θ_hat ⟨l.val, by omega⟩) (H_Δ l) (h_Δ l)
          (h_θ_hat ⟨l.val + 1, by omega⟩)) ∧
      SatisfiesEPPSDualHorizon hNp H_θ h_θ_k H_Δ h_Δ Ψ_θ Ψ_Δ h_θ_hat ∧
      (∀ l : Fin (N + 1),
        H_θ.halfspacePolyhedron (h_θ_hat l) ⊆ H_θ.halfspacePolyhedron h_θ_k) := by
  classical
  obtain ⟨θ₀, hθ₀_k, hθ₀_Δ⟩ := hcommon
  let seqStep : ℕ → (Fin n_θ → ℝ) → (Fin n_θ → ℝ) := fun l prev ↦
    if hl : l < N_p then
      fun i ↦ sSup ((fun θ : Fin p → ℝ ↦ (H_θ *ᵥ θ) i) ''
        {θ | H_θ *ᵥ θ ≤ prev ∧ H_Δ ⟨l, hl⟩ *ᵥ θ ≤ h_Δ ⟨l, hl⟩})
    else
      prev
  let seq : ℕ → Fin n_θ → ℝ := Nat.rec h_θ_k seqStep
  have hseq_prop : ∀ t : ℕ,
      θ₀ ∈ H_θ.halfspacePolyhedron (seq t) ∧ seq t ≤ h_θ_k := by
    intro t
    induction t with
    | zero => exact ⟨hθ₀_k, le_rfl⟩
    | succ t ih =>
        by_cases ht : t < N_p
        · have hne_t :
              {θ : Fin p → ℝ | H_θ *ᵥ θ ≤ seq t ∧ H_Δ ⟨t, ht⟩ *ᵥ θ ≤ h_Δ ⟨t, ht⟩}.Nonempty :=
            ⟨θ₀, ih.1, hθ₀_Δ ⟨t, ht⟩⟩
          have hlub_t : IsExactEPPSLPBound H_θ (seq t) (H_Δ ⟨t, ht⟩) (h_Δ ⟨t, ht⟩)
              (seq (t + 1)) := by
            intro i
            have hdef : seq (t + 1) i =
                sSup ((fun θ : Fin p → ℝ ↦ (H_θ *ᵥ θ) i) ''
                  {θ | H_θ *ᵥ θ ≤ seq t ∧ H_Δ ⟨t, ht⟩ *ᵥ θ ≤ h_Δ ⟨t, ht⟩}) := by
              simp [seq, seqStep, ht]
            rw [hdef]
            refine isLUB_csSup (hne_t.image _) ?_
            exact ⟨seq t i, by rintro _ ⟨θ, ⟨h1, _⟩, rfl⟩; exact h1 i⟩
          refine ⟨inter_subset_of_isExactEPPSLPBound hlub_t ⟨ih.1, hθ₀_Δ ⟨t, ht⟩⟩, ?_⟩
          exact le_trans (h_next_le_h_prev_of_isExactEPPSLPBound hlub_t) ih.2
        · have hseq_eq : seq (t + 1) = seq t := by simp [seq, seqStep, ht]
          rwa [hseq_eq]
  have hseq_const : ∀ t : ℕ, N_p ≤ t → seq t = seq N_p := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction m with
    | zero => rfl
    | succ m ih =>
        have hnot : ¬ (N_p + m < N_p) := by omega
        have hstep_eq : seq (N_p + m + 1) = seq (N_p + m) := by
          simp [seq, seqStep, hnot]
        rw [← Nat.add_assoc, hstep_eq]
        exact ih (by omega)
  let h_θ_hat : Fin (N + 1) → Fin n_θ → ℝ := fun l ↦ seq l.val
  have h0 : h_θ_hat 0 = h_θ_k := rfl
  have hne : ∀ l : Fin N_p,
      {θ : Fin p → ℝ | H_θ *ᵥ θ ≤ h_θ_hat ⟨l.val, by omega⟩ ∧ H_Δ l *ᵥ θ ≤ h_Δ l}.Nonempty :=
    fun l ↦ ⟨θ₀, (hseq_prop l.val).1, hθ₀_Δ l⟩
  have hexact : ∀ l : Fin N_p,
      IsExactEPPSLPBound H_θ (h_θ_hat ⟨l.val, by omega⟩) (H_Δ l) (h_Δ l)
        (h_θ_hat ⟨l.val + 1, by omega⟩) := by
    intro l i
    have hdef : h_θ_hat ⟨l.val + 1, by omega⟩ i =
        sSup ((fun θ : Fin p → ℝ ↦ (H_θ *ᵥ θ) i) ''
          {θ | H_θ *ᵥ θ ≤ seq l.val ∧ H_Δ l *ᵥ θ ≤ h_Δ l}) := by
      simp [h_θ_hat, seq, seqStep, l.isLt]
    rw [hdef]
    refine isLUB_csSup ((hne l).image _) ?_
    exact ⟨seq l.val i, by rintro _ ⟨θ, ⟨h1, _⟩, rfl⟩; exact h1 i⟩
  have hconst : ∀ l : Fin (N + 1), N_p ≤ l.val → h_θ_hat l = h_θ_hat ⟨N_p, by omega⟩ :=
    fun l hl ↦ hseq_const l.val hl
  obtain ⟨Ψ_θ, Ψ_Δ, hdual⟩ :=
    exists_satisfiesEPPSDualHorizon_of_exact hNp h0 hne hexact hconst
  refine ⟨h_θ_hat, Ψ_θ, Ψ_Δ, hexact, hdual, fun l ↦ ?_⟩
  exact halfspacePolyhedron_mono (hseq_prop l.val).2

/-! ### Section 5, Remark 3: Cumulative Non-Recursive Dual Approximation (Equations (44)–(45)) -/

/-- Cumulative predicted non-falsified parameter set
$\tilde{\Delta}_{l|k} = \{\theta \in \mathbb{R}^p \mid \hat{x}_{i+1|k} - A(\theta) \hat{x}_{i|k}
- B(\theta) \hat{u}_{i|k} \in \mathbb{W}, \forall i \in \mathbb{N}_{-\tau}^{l-1}\}$
using all predicted and recent measurements from $i = -\tau$ to $l - 1$ (Remark 3, Equation (45),
`eq:Delta_tilde`). -/
def cumulativePredictedDeltaSet {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) : Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Icc (-(τ : ℤ)) (l - 1),
    x_comb (i + 1) - sys.systemA θ *ᵥ x_comb i - sys.systemB θ *ᵥ u_comb i ∈ W}

theorem cumulativePredictedDeltaSet_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) :
    cumulativePredictedDeltaSet sys W x_comb u_comb τ l =
      {θ | ∀ i ∈ Finset.Icc (-(τ : ℤ)) (l - 1),
        x_comb (i + 1) - sys.systemA θ *ᵥ x_comb i - sys.systemB θ *ᵥ u_comb i ∈ W} := by
  rfl

@[simp, grind =]
theorem mem_cumulativePredictedDeltaSet_iff {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ)
    (τ : ℕ) (l : ℤ) (θ : Fin p → ℝ) :
    θ ∈ cumulativePredictedDeltaSet sys W x_comb u_comb τ l ↔
      ∀ i ∈ Finset.Icc (-(τ : ℤ)) (l - 1),
        x_comb (i + 1) - sys.systemA θ *ᵥ x_comb i - sys.systemB θ *ᵥ u_comb i ∈ W := by
  rfl

/-- For non-negative prediction step $l \in \mathbb{N}$, the cumulative predicted non-falsified set
$\tilde{\Delta}_{l|k}$ coincides with `predictedDeltaSet` of window length $\tau + l$, and hence
admits the exact stacked polyhedral representation
$\{\theta \mid \tilde{H}_{\Delta_{l|k}} \theta \le \tilde{h}_{\Delta_{l|k}}\}$ (Equation (45),
`eq:Delta_tilde`). -/
theorem cumulativePredictedDeltaSet_eq_predictedDeltaSet {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ) (τ l : ℕ) :
    cumulativePredictedDeltaSet sys W x_comb u_comb τ (l : ℤ) =
      predictedDeltaSet sys W x_comb u_comb (τ + l) (l : ℤ) := by
  ext θ
  simp only [mem_cumulativePredictedDeltaSet_iff, mem_predictedDeltaSet_iff]
  have h_sub : (l : ℤ) - ((τ + l : ℕ) : ℤ) = -(τ : ℤ) := by push_cast; ring
  rw [h_sub]

/-- Non-recursive dual LP approximation at step $l$ (Remark 3, Equation (44),
`eq:EPPS_RHS_Dual_apx`), replacing the previous predicted bound $\hat{h}_{\theta_{l-1|k}}$ by the
fixed current bound $h_{\theta_k}$ and intersecting $\Theta_k$ with $\tilde{\Delta}_{l|k}$ to avoid
recursive bilinear products across steps $l$. -/
def SatisfiesEPPSDualApproxStep {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (H_Δ_tilde : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ_tilde : Fin m_Δ → ℝ)
    (Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ)
    (h_θ_hat_l : Fin n_θ → ℝ) : Prop :=
  SatisfiesEPPSDualStep H_θ h_θ_k H_Δ_tilde h_Δ_tilde Ψ_θ Ψ_Δ h_θ_hat_l

theorem satisfiesEPPSDualApproxStep_def {p n_θ m_Δ : ℕ}
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (H_Δ_tilde : Matrix (Fin m_Δ) (Fin p) ℝ) (h_Δ_tilde : Fin m_Δ → ℝ)
    (Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ) (Ψ_Δ : Matrix (Fin n_θ) (Fin m_Δ) ℝ)
    (h_θ_hat_l : Fin n_θ → ℝ) :
    SatisfiesEPPSDualApproxStep H_θ h_θ_k H_Δ_tilde h_Δ_tilde Ψ_θ Ψ_Δ h_θ_hat_l ↔
      SatisfiesEPPSDualStep H_θ h_θ_k H_Δ_tilde h_Δ_tilde Ψ_θ Ψ_Δ h_θ_hat_l := by
  rfl

/-- Under the non-recursive cumulative dual approximation (Equations (44)–(45)), the resulting
predicted parameter polytope `H_θ.halfspacePolyhedron h_θ_hat_l` contains
`H_θ.halfspacePolyhedron h_θ_k ∩ cumulativePredictedDeltaSet ...`. -/
theorem thetaK_inter_cumulativeDelta_subset_of_satisfiesEPPSDualApproxStep
    {n m p n_w n_θ : ℕ}
    (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (x_comb : ℤ → Fin n → ℝ) (u_comb : ℤ → Fin m → ℝ) (τ l : ℕ)
    {Ψ_θ : Matrix (Fin n_θ) (Fin n_θ) ℝ}
    {Ψ_Δ : Matrix (Fin n_θ) (Fin ((τ + l) * n_w)) ℝ}
    {h_θ_hat_l : Fin n_θ → ℝ}
    (hdual : SatisfiesEPPSDualApproxStep H_θ h_θ_k
      (predictedDeltaMatrix sys H_w x_comb u_comb (τ + l) (l : ℤ))
      (predictedDeltaRHS sys H_w h_w x_comb u_comb (τ + l) (l : ℤ))
      Ψ_θ Ψ_Δ h_θ_hat_l) :
    H_θ.halfspacePolyhedron h_θ_k ∩
        cumulativePredictedDeltaSet sys (H_w.halfspacePolyhedron h_w)
          x_comb u_comb τ (l : ℤ) ⊆
      H_θ.halfspacePolyhedron h_θ_hat_l := by
  rintro θ ⟨hθ1, hθ2⟩
  rw [Matrix.mem_halfspacePolyhedron_iff] at hθ1
  rw [cumulativePredictedDeltaSet_eq_predictedDeltaSet,
    predictedDeltaSet_eq_halfspacePolyhedron, Matrix.mem_halfspacePolyhedron_iff] at hθ2
  exact inter_subset_of_satisfiesEPPSDualStep hdual ⟨hθ1, hθ2⟩

end Papers.arxiv_2211_16300
