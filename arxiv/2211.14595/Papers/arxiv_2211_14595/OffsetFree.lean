module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2211_14595.Algorithm

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Offset-Free Tracking DRMPC and Augmented Disturbance Observer (Appendix A)

Formalization of Appendix A (`\label{sec:offset-free_append}`, Eqs. `\eqref{eq:aug_sys}`,
`\eqref{eq:offset-tracking-DRMPC}`, and `\eqref{eq:offset_lin_MPC}`, lines 1020--1154) of Zhong,
del Rio-Chanona, and Petsagkourakis (`arXiv:2211.14595v1`), including:

1. **Augmented state-disturbance model and CSTR observer (`\eqref{eq:aug_sys}`)**:
   `Papers.arxiv_2211_14595.augSystemStep`,
   `Papers.arxiv_2211_14595.augSystemRollout`,
   `Papers.arxiv_2211_14595.augSystemStep_eq_self_of_fixed`,
   `Papers.arxiv_2211_14595.cstrAugDistMatrix`,
   `Papers.arxiv_2211_14595.cstrOutputMatrix`,
   `Papers.arxiv_2211_14595.cstrObserverLx`,
   `Papers.arxiv_2211_14595.cstrObserverLd`,
   `Papers.arxiv_2211_14595.cstrObserverStep`,
   `Papers.arxiv_2211_14595.cstrObserverStep_fixed_of_zero_innov`,
   `Papers.arxiv_2211_14595.cstrRefOutput`,
   `Papers.arxiv_2211_14595.cstrTargetState`,
   `Papers.arxiv_2211_14595.cstrOutputMatrix_mulVec_targetState`.
2. **Offset-free tracking DRMPC problem (`\eqref{eq:offset-tracking-DRMPC}`) and auxiliary
   coordinates**:
   `Papers.arxiv_2211_14595.offsetFreeExpectedObj`,
   `Papers.arxiv_2211_14595.offsetFreeExpectedObj_eq_det_add_const`,
   `Papers.arxiv_2211_14595.offsetFreeExpectedObj_le_iff`,
   `Papers.arxiv_2211_14595.offsetFree_aux_dynamics_iff`.
3. **Exact conic reformulation (`\eqref{eq:offset_lin_MPC}`) and CSTR non-vacuity**:
   `Papers.arxiv_2211_14595.IsOffsetFreeTubeDrmpcFeasible`,
   `Papers.arxiv_2211_14595.IsOffsetFreeConicDrmpcFeasible`,
   `Papers.arxiv_2211_14595.offsetFree_conic_reformulation_feasible_iff`,
   `Papers.arxiv_2211_14595.offsetFree_conic_reformulation_optimal_iff`,
   `Papers.arxiv_2211_14595.cstr_offsetFree_joint_nonvacuity`.

## Main declarations

- `Papers.arxiv_2211_14595.augSystemStep`,
  `Papers.arxiv_2211_14595.augSystemRollout`,
  `Papers.arxiv_2211_14595.augSystemStep_eq_self_of_fixed`
- `Papers.arxiv_2211_14595.cstrAugDistMatrix`,
  `Papers.arxiv_2211_14595.cstrOutputMatrix`,
  `Papers.arxiv_2211_14595.cstrObserverLx`,
  `Papers.arxiv_2211_14595.cstrObserverLd`,
  `Papers.arxiv_2211_14595.cstrObserverStep`,
  `Papers.arxiv_2211_14595.cstrObserverStep_fixed_of_zero_innov`,
  `Papers.arxiv_2211_14595.cstrRefOutput`,
  `Papers.arxiv_2211_14595.cstrOutputMatrix_mulVec_targetState`
- `Papers.arxiv_2211_14595.offsetFreeExpectedObj`,
  `Papers.arxiv_2211_14595.offsetFreeExpectedObj_eq_det_add_const`,
  `Papers.arxiv_2211_14595.offsetFreeExpectedObj_le_iff`,
  `Papers.arxiv_2211_14595.offsetFree_aux_dynamics_iff`
- `Papers.arxiv_2211_14595.IsOffsetFreeTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.isOffsetFreeTubeDrmpcFeasible_def`,
  `Papers.arxiv_2211_14595.IsOffsetFreeConicDrmpcFeasible`,
  `Papers.arxiv_2211_14595.isOffsetFreeConicDrmpcFeasible_def`,
  `Papers.arxiv_2211_14595.offsetFree_conic_reformulation_feasible_iff`,
  `Papers.arxiv_2211_14595.offsetFree_conic_reformulation_optimal_iff`,
  `Papers.arxiv_2211_14595.cstr_offsetFree_joint_nonvacuity`

## Source correspondence

All references are to `main.tex` (`arXiv:2211.14595v1`):

- Appendix A, Eq. `\eqref{eq:aug_sys}` (lines 1025--1050):
  `Papers.arxiv_2211_14595.augSystemStep`,
  `Papers.arxiv_2211_14595.augSystemRollout`,
  `Papers.arxiv_2211_14595.augSystemStep_eq_self_of_fixed`,
  `Papers.arxiv_2211_14595.cstrAugDistMatrix`,
  `Papers.arxiv_2211_14595.cstrOutputMatrix`.
- Appendix A observer (lines 1052--1074):
  `Papers.arxiv_2211_14595.cstrObserverLx`,
  `Papers.arxiv_2211_14595.cstrObserverLd`,
  `Papers.arxiv_2211_14595.cstrObserverStep`,
  `Papers.arxiv_2211_14595.cstrObserverStep_fixed_of_zero_innov`.
- Appendix A, Eq. `\eqref{eq:offset-tracking-DRMPC}` and Eq. `\eqref{eq:offset_lin_MPC}`
  (lines 1076--1154):
  `Papers.arxiv_2211_14595.cstrRefOutput`,
  `Papers.arxiv_2211_14595.cstrOutputMatrix_mulVec_targetState`,
  `Papers.arxiv_2211_14595.offsetFreeExpectedObj`,
  `Papers.arxiv_2211_14595.offsetFreeExpectedObj_eq_det_add_const`,
  `Papers.arxiv_2211_14595.offsetFree_aux_dynamics_iff`,
  `Papers.arxiv_2211_14595.IsOffsetFreeTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.IsOffsetFreeConicDrmpcFeasible`,
  `Papers.arxiv_2211_14595.offsetFree_conic_reformulation_feasible_iff`,
  `Papers.arxiv_2211_14595.offsetFree_conic_reformulation_optimal_iff`,
  `Papers.arxiv_2211_14595.cstr_offsetFree_joint_nonvacuity`.

## Formalization Notes

- In `\eqref{eq:offset-tracking-DRMPC}` (line 1093), the state constraint repeats the duplicate
  `+\delta_k` term (`z_{i|k} + e_{i|k} + \delta_k`), and in `\eqref{eq:offset_lin_MPC}` (line 1104)
  the displayed objective starts at `i = 1` and writes `Q` instead of `Q_f` at the terminal
  step; the repaired formulation retains `i = 0, ..., N - 1`, terminal weight `Q_f`, and
  `z_{i|k} + e_{i|k}` (see `Errata.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_14595

open MeasureTheory
open scoped ENNReal Matrix

/-! ### 1. Augmented System Dynamics and CSTR Disturbance Observer (`\eqref{eq:aug_sys}`) -/

section AugmentedObserver

/-- Single discrete-time step of the augmented system (`\eqref{eq:aug_sys}`, lines 1028--1029)
with constant disturbance state `d(k + 1) = d(k)`. -/
def augSystemStep {nx nd nu : ℕ}
    (fAug : (Fin nx → ℝ) → (Fin nd → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xd : (Fin nx → ℝ) × (Fin nd → ℝ)) (u : Fin nu → ℝ) :
    (Fin nx → ℝ) × (Fin nd → ℝ) :=
  (fAug xd.1 xd.2 u, xd.2)

/-- Definitional equality for `Papers.arxiv_2211_14595.augSystemStep`. -/
theorem augSystemStep_def {nx nd nu : ℕ}
    (fAug : (Fin nx → ℝ) → (Fin nd → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xd : (Fin nx → ℝ) × (Fin nd → ℝ)) (u : Fin nu → ℝ) :
    augSystemStep fAug xd u = (fAug xd.1 xd.2 u, xd.2) := rfl

/-- Discrete-time trajectory rollout of the augmented system (`\eqref{eq:aug_sys}`). -/
def augSystemRollout {nx nd nu : ℕ}
    (fAug : (Fin nx → ℝ) → (Fin nd → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xd0 : (Fin nx → ℝ) × (Fin nd → ℝ)) (u : ℕ → Fin nu → ℝ) :
    ℕ → (Fin nx → ℝ) × (Fin nd → ℝ)
  | 0 => xd0
  | k + 1 => augSystemStep fAug (augSystemRollout fAug xd0 u k) (u k)

/-- Equilibrium fixed-point property for the augmented system (line 1033): if
`fAug xBar dHat uBar = xBar`, then `(xBar, dHat)` is invariant under `augSystemStep` and constant
rollout. -/
theorem augSystemStep_eq_self_of_fixed {nx nd nu : ℕ}
    (fAug : (Fin nx → ℝ) → (Fin nd → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xBar : Fin nx → ℝ) (dHat : Fin nd → ℝ) (uBar : Fin nu → ℝ)
    (hfix : fAug xBar dHat uBar = xBar) :
    augSystemStep fAug (xBar, dHat) uBar = (xBar, dHat) ∧
      ∀ k : ℕ, augSystemRollout fAug (xBar, dHat) (fun _ ↦ uBar) k = (xBar, dHat) := by
  have hstep : augSystemStep fAug (xBar, dHat) uBar = (xBar, dHat) :=
    Prod.ext hfix rfl
  refine ⟨hstep, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => simp [augSystemRollout, ih, hstep]

/-- Augmented disturbance injection matrix `[I_2; 0_{2×2}]` in the CSTR augmented model
(`\eqref{eq:aug_sys}`, lines 1039--1041). -/
def cstrAugDistMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0

/-- CSTR output measurement matrix `C = [[1, 0, 0, 0], [0, 0, 1, 0]]` selecting concentration `c_A`
and reactor temperature `\vartheta` (`\eqref{eq:aug_sys}`, lines 1045--1048). -/
def cstrOutputMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) then 1 else 0

/-- Steady-state Kalman observer state gain `L_x ∈ ℝ^{4 × 2}` from Appendix A (lines 1066--1071).
-/
def cstrObserverLx : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    match i with
    | ⟨0, _⟩ => if j.1 = 0 then 98475743 / 100000000 else -(3074359 / 100000000)
    | ⟨1, _⟩ => if j.1 = 0 then 18526631 / 100000000 else 75600808 / 100000000
    | ⟨2, _⟩ => if j.1 = 0 then 116506026 / 100000000 else 167394808 / 100000000
    | ⟨3, _⟩ => if j.1 = 0 then 43648359 / 100000000 else 103137772 / 100000000

/-- Steady-state Kalman observer disturbance gain `L_d ∈ ℝ^{2 × 2}` from Appendix A
(lines 1071--1074). -/
def cstrObserverLd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
    if i.1 = 0 then
      if j.1 = 0 then 59509589 / 100000000 else 1123627 / 100000000
    else
      if j.1 = 0 then -(2060668 / 100000000) else 39146257 / 100000000

/-- Augmented state and disturbance observer update (Appendix A, lines 1053--1064). -/
def cstrObserverStep (fCstr : (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (Lx : Matrix (Fin 4) (Fin 2) ℝ) (Ld : Matrix (Fin 2) (Fin 2) ℝ)
    (xdHat : (Fin 4 → ℝ) × (Fin 2 → ℝ)) (u : Fin 2 → ℝ) (yReal : Fin 2 → ℝ) :
    (Fin 4 → ℝ) × (Fin 2 → ℝ) :=
  let innov := yReal - cstrOutputMatrix *ᵥ xdHat.1
  (fCstr xdHat.1 u + cstrAugDistMatrix *ᵥ xdHat.2 + Lx *ᵥ innov, xdHat.2 + Ld *ᵥ innov)

/-- Definitional equality for `Papers.arxiv_2211_14595.cstrObserverStep`. -/
theorem cstrObserverStep_def (fCstr : (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (Lx : Matrix (Fin 4) (Fin 2) ℝ) (Ld : Matrix (Fin 2) (Fin 2) ℝ)
    (xdHat : (Fin 4 → ℝ) × (Fin 2 → ℝ)) (u : Fin 2 → ℝ) (yReal : Fin 2 → ℝ) :
    cstrObserverStep fCstr Lx Ld xdHat u yReal =
      let innov := yReal - cstrOutputMatrix *ᵥ xdHat.1
      (fCstr xdHat.1 u + cstrAugDistMatrix *ᵥ xdHat.2 + Lx *ᵥ innov,
        xdHat.2 + Ld *ᵥ innov) := rfl

/-- Zero-innovation fixed-point property of `cstrObserverStep`: at any augmented equilibrium
`(xHat, dHat)` with zero output innovation `yReal = cstrOutputMatrix *ᵥ xHat`, the observer leaves
`(xHat, dHat)` invariant. -/
theorem cstrObserverStep_fixed_of_zero_innov
    (fCstr : (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (Lx : Matrix (Fin 4) (Fin 2) ℝ) (Ld : Matrix (Fin 2) (Fin 2) ℝ)
    (xHat : Fin 4 → ℝ) (dHat : Fin 2 → ℝ) (u : Fin 2 → ℝ) (yReal : Fin 2 → ℝ)
    (hfix : fCstr xHat u + cstrAugDistMatrix *ᵥ dHat = xHat)
    (hy : yReal = cstrOutputMatrix *ᵥ xHat) :
    cstrObserverStep fCstr Lx Ld (xHat, dHat) u yReal = (xHat, dHat) := by
  have hinnov : yReal - cstrOutputMatrix *ᵥ xHat = 0 := sub_eq_zero.mpr hy
  rw [cstrObserverStep_def]
  dsimp only
  rw [hinnov, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero, hfix]

/-- Reference output `r = [1.2345, 134.15]^T` for the CSTR offset-free tracking problem
(Appendix A, line 1097). -/
def cstrRefOutput : Fin 2 → ℝ := fun i : Fin 2 ↦
  if i.1 = 0 then 12345 / 10000 else 13415 / 100

/-- `cstrTargetState` matches the Appendix A reference output `cstrRefOutput` under
`cstrOutputMatrix`. -/
theorem cstrOutputMatrix_mulVec_targetState :
    cstrOutputMatrix *ᵥ cstrTargetState = cstrRefOutput := by
  ext i
  fin_cases i <;>
    simp [cstrOutputMatrix, cstrRefOutput, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

end AugmentedObserver

/-! ### 2. Offset-Free Tracking Objective, Auxiliary Coordinates, and Conic Reformulation -/

section OffsetFreeReformulation

/-- Expected quadratic tracking objective around equilibrium `(xBar, uBar)` in
`\eqref{eq:offset-tracking-DRMPC}` (Appendix A, line 1078). -/
def offsetFreeExpectedObj {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) (P : Measure E) : ℝ :=
  ∫ ξ : E,
    (∑ i : Fin N,
        (quadForm Q (z i.1 + errorTubeState Acl D (stepDisturbance (e ξ)) i.1 - xBar) +
          quadForm R (v i.1 + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1 - uBar))) +
      quadForm Qf (z N + errorTubeState Acl D (stepDisturbance (e ξ)) N - xBar) ∂P

/-- Definitional equality for `Papers.arxiv_2211_14595.offsetFreeExpectedObj`. -/
theorem offsetFreeExpectedObj_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) (P : Measure E) :
    offsetFreeExpectedObj e Acl D K Q R Qf z v xBar uBar P =
      ∫ ξ : E,
        (∑ i : Fin N,
            (quadForm Q (z i.1 + errorTubeState Acl D (stepDisturbance (e ξ)) i.1 - xBar) +
              quadForm R
                (v i.1 + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1 - uBar))) +
          quadForm Qf (z N + errorTubeState Acl D (stepDisturbance (e ξ)) N - xBar) ∂P := rfl

private lemma offsetFreeExpectedObj_eq_tubeApprox {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) (P : Measure E) :
    offsetFreeExpectedObj e Acl D K Q R Qf z v xBar uBar P =
      tubeApproxExpectedObj e Acl D K Q R Qf
        (fun i ↦ z i - xBar) (fun i ↦ v i - uBar) P := by
  rw [offsetFreeExpectedObj_def, tubeApproxExpectedObj_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hx : ∀ i : ℕ,
      z i + errorTubeState Acl D (stepDisturbance (e ξ)) i - xBar =
        (z i - xBar) + errorTubeState Acl D (stepDisturbance (e ξ)) i := fun i ↦ by
    ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hu : ∀ i : ℕ,
      v i + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i - uBar =
        (v i - uBar) + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i := fun i ↦ by
    ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp_rw [hx, hu]

/-- Under Assumption 3 (`IsZeroMeanFiniteVarDisturbance e P`), the shifted expected objective
`offsetFreeExpectedObj` equals the deterministic auxiliary quadratic cost
`tubeConicDetObj N Q R Qf (fun i ↦ z i - xBar) (fun i ↦ v i - uBar)` plus the trajectory-independent
error variance constant `tubeErrorVarianceConst`. -/
theorem offsetFreeExpectedObj_eq_det_add_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nu nw : ℕ}
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) :
    offsetFreeExpectedObj e Acl D K Q R Qf z v xBar uBar P =
      tubeConicDetObj N Q R Qf (fun i ↦ z i - xBar) (fun i ↦ v i - uBar) +
        tubeErrorVarianceConst e Acl D K Q R Qf P := by
  rw [offsetFreeExpectedObj_eq_tubeApprox]
  exact tubeApproxExpectedObj_eq_det_add_const e Acl D K Q R Qf
    (fun i ↦ z i - xBar) (fun i ↦ v i - uBar) hP

/-- Order equivalence between `offsetFreeExpectedObj` and the auxiliary deterministic tracking cost
`tubeConicDetObj N Q R Qf (fun i ↦ z i - xBar) (fun i ↦ v i - uBar)` under Assumption 3. -/
theorem offsetFreeExpectedObj_le_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nu nw : ℕ}
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z₁ z₂ : ℕ → Fin nx → ℝ) (v₁ v₂ : ℕ → Fin nu → ℝ)
    (xBar₁ xBar₂ : Fin nx → ℝ) (uBar₁ uBar₂ : Fin nu → ℝ) {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) :
    offsetFreeExpectedObj e Acl D K Q R Qf z₁ v₁ xBar₁ uBar₁ P ≤
        offsetFreeExpectedObj e Acl D K Q R Qf z₂ v₂ xBar₂ uBar₂ P ↔
      tubeConicDetObj N Q R Qf (fun i ↦ z₁ i - xBar₁) (fun i ↦ v₁ i - uBar₁) ≤
        tubeConicDetObj N Q R Qf (fun i ↦ z₂ i - xBar₂) (fun i ↦ v₂ i - uBar₂) := by
  rw [offsetFreeExpectedObj_eq_det_add_const e Acl D K Q R Qf z₁ v₁ xBar₁ uBar₁ hP,
    offsetFreeExpectedObj_eq_det_add_const e Acl D K Q R Qf z₂ v₂ xBar₂ uBar₂ hP]
  exact add_le_add_iff_right _

/-- **Auxiliary Coordinate Dynamics Equivalence** (`\eqref{eq:offset_lin_MPC}`, lines 1108--1115):
given an augmented equilibrium `xBar = A *ᵥ xBar + B *ᵥ uBar + δ + Bd *ᵥ dHat`, the disturbed
nominal state equation `z (i + 1) = A *ᵥ z i + B *ᵥ v i + δ + Bd *ᵥ dHat` holds if and only if
the shifted auxiliary coordinates `xAux i = z i - xBar` and `uAux i = v i - uBar` satisfy the
homogeneous linear recursion `xAux (i + 1) = A *ᵥ xAux i + B *ᵥ uAux i`. -/
theorem offsetFree_aux_dynamics_iff {nx nu nd : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (δ : Fin nx → ℝ) (dHat : Fin nd → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ)
    (heq : xBar = A *ᵥ xBar + B *ᵥ uBar + δ + Bd *ᵥ dHat)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) (i : ℕ) :
    z (i + 1) = A *ᵥ z i + B *ᵥ v i + δ + Bd *ᵥ dHat ↔
      z (i + 1) - xBar = A *ᵥ (z i - xBar) + B *ᵥ (v i - uBar) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
  constructor
  · intro h
    ext r
    have hr := congrFun h r
    have heqr := congrFun heq r
    simp only [Pi.sub_apply, Pi.add_apply] at hr heqr ⊢
    linarith
  · intro h
    ext r
    have hr := congrFun h r
    have heqr := congrFun heq r
    simp only [Pi.sub_apply, Pi.add_apply] at hr heqr ⊢
    linarith

/-- Feasibility predicate for the Appendix A offset-free distributionally robust tracking problem
(`\eqref{eq:offset-tracking-DRMPC}`, lines 1076--1096). -/
def IsOffsetFreeTubeDrmpcFeasible {N nx nu nw nd ny nh Nk nF nFN nG : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xHat : Fin nx → ℝ) (dHat : Fin nd → ℝ) (ref : Fin ny → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) : Prop :=
  IsApproxTubeDrmpcFeasible A B D K (δ + Bd *ᵥ dHat) xHat Hw hw ξHat ε F f FN fN G g z v ∧
    xBar = A *ᵥ xBar + B *ᵥ uBar + δ + Bd *ᵥ dHat ∧
    C *ᵥ xBar = ref

/-- Definitional equality for `Papers.arxiv_2211_14595.IsOffsetFreeTubeDrmpcFeasible`. -/
theorem isOffsetFreeTubeDrmpcFeasible_def {N nx nu nw nd ny nh Nk nF nFN nG : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xHat : Fin nx → ℝ) (dHat : Fin nd → ℝ) (ref : Fin ny → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) :
    IsOffsetFreeTubeDrmpcFeasible A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
        z v xBar uBar =
      (IsApproxTubeDrmpcFeasible A B D K (δ + Bd *ᵥ dHat) xHat
          Hw hw ξHat ε F f FN fN G g z v ∧
        xBar = A *ᵥ xBar + B *ᵥ uBar + δ + Bd *ᵥ dHat ∧
        C *ᵥ xBar = ref) := rfl

/-- Feasibility predicate for the Appendix A offset-free conic/LP dual reformulation
(`\eqref{eq:offset_lin_MPC}`, lines 1099--1152), explicitly incorporating the auxiliary coordinates
`xAux i = z i - xBar`, `uAux i = v i - uBar` and equilibrium conditions. -/
def IsOffsetFreeConicDrmpcFeasible {N nx nu nw nd ny nh Nk nF nFN nG : ℕ}
    (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xHat : Fin nx → ℝ) (dHat : Fin nd → ℝ) (ref : Fin ny → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) : Prop :=
  IsConicTubeDrmpcFeasible hN A B D K (δ + Bd *ᵥ dHat) xHat Hw hw ξHat ε F f FN fN G g z v ∧
    xBar = A *ᵥ xBar + B *ᵥ uBar + δ + Bd *ᵥ dHat ∧
    C *ᵥ xBar = ref ∧
    (∀ i : Fin N, z (i.1 + 1) - xBar = A *ᵥ (z i.1 - xBar) + B *ᵥ (v i.1 - uBar))

/-- Definitional equality for `Papers.arxiv_2211_14595.IsOffsetFreeConicDrmpcFeasible`. -/
theorem isOffsetFreeConicDrmpcFeasible_def {N nx nu nw nd ny nh Nk nF nFN nG : ℕ}
    (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xHat : Fin nx → ℝ) (dHat : Fin nd → ℝ) (ref : Fin ny → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) :
    IsOffsetFreeConicDrmpcFeasible hN A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
        z v xBar uBar =
      (IsConicTubeDrmpcFeasible hN A B D K (δ + Bd *ᵥ dHat) xHat
          Hw hw ξHat ε F f FN fN G g z v ∧
        xBar = A *ᵥ xBar + B *ᵥ uBar + δ + Bd *ᵥ dHat ∧
        C *ᵥ xBar = ref ∧
        (∀ i : Fin N,
          z (i.1 + 1) - xBar = A *ᵥ (z i.1 - xBar) + B *ᵥ (v i.1 - uBar))) := rfl

/-- **Appendix A Exact Offset-Free Conic Reformulation (Feasibility)**
(`\eqref{eq:offset-tracking-DRMPC}` ↔ `\eqref{eq:offset_lin_MPC}`, lines 1076--1154):
for `N ≥ 1`, `Nk ≥ 1` supported samples, and `ε ≥ 0`, the stochastic offset-free tracking problem
is feasible if and only if the deterministic auxiliary conic/LP program is feasible. -/
theorem offsetFree_conic_reformulation_feasible_iff
    {N nx nu nw nd ny nh Nk nF nFN nG : ℕ} (hN : 0 < N) [NeZero Nk]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xHat : Fin nx → ℝ) (dHat : Fin nd → ℝ) (ref : Fin ny → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) :
    IsOffsetFreeTubeDrmpcFeasible A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
        z v xBar uBar ↔
      IsOffsetFreeConicDrmpcFeasible hN A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
        z v xBar uBar := by
  rw [isOffsetFreeTubeDrmpcFeasible_def, isOffsetFreeConicDrmpcFeasible_def,
    exact_reformulation_feasible_iff hN A B D K (δ + Bd *ᵥ dHat) xHat
      Hw hw hξ hε F f FN fN G g z v]
  constructor
  · rintro ⟨hcon, heq, href⟩
    refine ⟨hcon, heq, href, fun i ↦ ?_⟩
    exact (offsetFree_aux_dynamics_iff A B Bd δ dHat xBar uBar heq z v i.1).mp
      (by simpa [add_assoc] using hcon.2.1 i)
  · rintro ⟨hcon, heq, href, _⟩
    exact ⟨hcon, heq, href⟩

/-- **Appendix A Exact Offset-Free Conic Reformulation (Optimality)**
(`\eqref{eq:offset-tracking-DRMPC}` ↔ `\eqref{eq:offset_lin_MPC}`, lines 1076--1154):
under Assumption 3 (`IsZeroMeanFiniteVarDisturbance e P`), a quadruple `(z, v, xBar, uBar)` is
globally optimal for the stochastic offset-free tracking problem if and only if it is globally
optimal for the deterministic auxiliary conic/LP program. -/
theorem offsetFree_conic_reformulation_optimal_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N nx nu nw nd ny nh Nk nF nFN nG : ℕ} (hN : 0 < N) [NeZero Nk]
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Bd : Matrix (Fin nx) (Fin nd) ℝ) (C : Matrix (Fin ny) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xHat : Fin nx → ℝ) (dHat : Fin nd → ℝ) (ref : Fin ny → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {P : Measure E} (hP : IsZeroMeanFiniteVarDisturbance e P)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) :
    (IsOffsetFreeTubeDrmpcFeasible A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
          z v xBar uBar ∧
        ∀ z' v' xBar' uBar',
          IsOffsetFreeTubeDrmpcFeasible A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
            z' v' xBar' uBar' →
          offsetFreeExpectedObj e (A + B * K) D K Q R Qf z v xBar uBar P ≤
            offsetFreeExpectedObj e (A + B * K) D K Q R Qf z' v' xBar' uBar' P) ↔
      (IsOffsetFreeConicDrmpcFeasible hN A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
          z v xBar uBar ∧
        ∀ z' v' xBar' uBar',
          IsOffsetFreeConicDrmpcFeasible hN A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
            z' v' xBar' uBar' →
          tubeConicDetObj N Q R Qf (fun i ↦ z i - xBar) (fun i ↦ v i - uBar) ≤
            tubeConicDetObj N Q R Qf (fun i ↦ z' i - xBar') (fun i ↦ v' i - uBar')) := by
  have hfeas : ∀ z0 v0 x0 u0,
      IsOffsetFreeTubeDrmpcFeasible A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
          z0 v0 x0 u0 ↔
        IsOffsetFreeConicDrmpcFeasible hN A B D K Bd C δ xHat dHat ref Hw hw ξHat ε F f FN fN G g
          z0 v0 x0 u0 :=
    offsetFree_conic_reformulation_feasible_iff hN A B D K Bd C δ xHat dHat ref
      Hw hw hξ hε F f FN fN G g
  refine and_congr (hfeas z v xBar uBar)
    (forall₄_congr fun z' v' xBar' uBar' ↦ imp_congr (hfeas z' v' xBar' uBar') ?_)
  exact offsetFreeExpectedObj_le_iff e (A + B * K) D K Q R Qf z z' v v' xBar xBar' uBar uBar' hP

/-- **Joint Intended-Domain Non-Vacuity Witness (Section 5.2 + Appendix A CSTR Domain)**:
instantiating the 4-state cyclopentenol CSTR weights `(cstrQ, cstrR)`, polyhedral disturbance
support `(cstrHw, cstrhw)`, disturbance matrix `cstrDisturbanceMatrix`, augmented embedding
`cstrAugDistMatrix`, output matrix `cstrOutputMatrix`, Kalman observer gains
`(cstrObserverLx, cstrObserverLd)`, and tracking setpoint `cstrRefOutput` (`x_1 ≥ 1.233`), there
exist non-degenerate linearized CSTR dynamics `(A, B, δ)`, nonzero disturbance estimate `dHat`,
steady-state equilibrium `(xBar, uBar)`, and control trajectory `(z, v)` such that `cstrQ.PosDef`,
`cstrR.PosDef`, zero-innovation observer invariance, and both `IsOffsetFreeConicDrmpcFeasible`
and `IsOffsetFreeTubeDrmpcFeasible` hold simultaneously. -/
theorem cstr_offsetFree_joint_nonvacuity :
    ∃ (hN : (0 : ℕ) < 1)
      (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 2) ℝ)
      (K : Matrix (Fin 2) (Fin 4) ℝ)
      (δ : Fin 4 → ℝ) (dHat : Fin 2 → ℝ)
      (ξHat : Fin 1 → Fin 1 × Fin 2 → ℝ)
      (FN : Matrix (Fin 1) (Fin 4) ℝ) (fN : Fin 1 → ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (z : ℕ → Fin 4 → ℝ) (v : ℕ → Fin 2 → ℝ)
      (xBar : Fin 4 → ℝ) (uBar : Fin 2 → ℝ),
      cstrQ.PosDef ∧
      cstrR.PosDef ∧
      (∀ l : Fin 1, ξHat l ∈ horizonDisturbanceSupport 1 cstrHw cstrhw) ∧
      cstrObserverStep (fun x u ↦ A *ᵥ x + B *ᵥ u + δ) cstrObserverLx cstrObserverLd
        (xBar, dHat) uBar cstrRefOutput = (xBar, dHat) ∧
      IsOffsetFreeConicDrmpcFeasible hN A B cstrDisturbanceMatrix K cstrAugDistMatrix
        cstrOutputMatrix δ xBar dHat cstrRefOutput cstrHw cstrhw ξHat (1 / 10000)
        (![] : Matrix (Fin 0) (Fin 4) ℝ) Fin.elim0 FN fN G g z v xBar uBar ∧
      IsOffsetFreeTubeDrmpcFeasible A B cstrDisturbanceMatrix K cstrAugDistMatrix
        cstrOutputMatrix δ xBar dHat cstrRefOutput cstrHw cstrhw ξHat (1 / 10000)
        (![] : Matrix (Fin 0) (Fin 4) ℝ) Fin.elim0 FN fN G g z v xBar uBar := by
  have hN : (0 : ℕ) < 1 := Nat.zero_lt_one
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun _ : Fin 4 ↦ 1 / 2
  let B : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 1) then 1 else 0
  let K : Matrix (Fin 2) (Fin 4) ℝ := 0
  let δ : Fin 4 → ℝ := fun i : Fin 4 ↦
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩ => 13415 / 200
    | ⟨3, _⟩ => 0
  let dHat : Fin 2 → ℝ := fun i : Fin 2 ↦ if i.1 = 0 then 1 / 100 else -(1 / 20)
  let xBar : Fin 4 → ℝ := cstrTargetState
  let uBar : Fin 2 → ℝ := fun i : Fin 2 ↦ if i.1 = 0 then 12145 / 20000 else 12897 / 200
  let ξHat : Fin 1 → Fin 1 × Fin 2 → ℝ := fun _ p ↦
    if p.2.1 = 0 then 1 / 2000 else 1 / 20
  have hξ : ∀ l : Fin 1, ξHat l ∈ horizonDisturbanceSupport 1 cstrHw cstrhw := by
    intro l
    rw [mem_horizonDisturbanceSupport_iff]
    rintro ⟨t, r⟩
    fin_cases l; fin_cases t
    fin_cases r <;>
      (simp only [horizonPolyMatrix_apply, horizonPolyRhs_apply, cstrHw_apply, cstrhw_apply, ξHat,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.isValue]
       norm_num)
  let FN : Matrix (Fin 1) (Fin 4) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦ if j.1 = 0 then -1 else 0
  let fN : Fin 1 → ℝ := fun _ ↦ -(1233 / 1000)
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ : Fin 2 ↦ 1
  let g : Fin 2 → ℝ := fun _ ↦ 100
  let z : ℕ → Fin 4 → ℝ := fun _ ↦ xBar
  let v : ℕ → Fin 2 → ℝ := fun _ ↦ uBar
  have heq : xBar = A *ᵥ xBar + B *ᵥ uBar + δ + cstrAugDistMatrix *ᵥ dHat := by
    ext i
    fin_cases i <;>
      (simp [xBar, A, B, uBar, δ, cstrAugDistMatrix, dHat, Matrix.mulVec, dotProduct]
       norm_num)
  have hfix : A *ᵥ xBar + B *ᵥ uBar + δ + cstrAugDistMatrix *ᵥ dHat = xBar := heq.symm
  have hzstep : z (0 + 1) = A *ᵥ z 0 + B *ᵥ v 0 + δ + cstrAugDistMatrix *ᵥ dHat := by
    simpa [z, v] using heq
  have hobs : cstrObserverStep (fun x u ↦ A *ᵥ x + B *ᵥ u + δ) cstrObserverLx cstrObserverLd
      (xBar, dHat) uBar cstrRefOutput = (xBar, dHat) :=
    cstrObserverStep_fixed_of_zero_innov (fun x u ↦ A *ᵥ x + B *ᵥ u + δ)
      cstrObserverLx cstrObserverLd xBar dHat uBar cstrRefOutput hfix
      cstrOutputMatrix_mulVec_targetState.symm
  have hconic :
      IsOffsetFreeConicDrmpcFeasible hN A B cstrDisturbanceMatrix K cstrAugDistMatrix
        cstrOutputMatrix δ xBar dHat cstrRefOutput cstrHw cstrhw ξHat (1 / 10000)
        (![] : Matrix (Fin 0) (Fin 4) ℝ) Fin.elim0 FN fN G g z v xBar uBar := by
    refine ⟨⟨rfl, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩,
      heq, cstrOutputMatrix_mulVec_targetState, fun i ↦ ?_⟩
    · fin_cases i
      simpa [z, v, add_assoc] using heq
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · ext ⟨t, r⟩
        fin_cases i
        fin_cases j <;>
          (fin_cases t; fin_cases r <;> simp [K, G, Matrix.mulVec, dotProduct])
      · fin_cases i
        fin_cases j <;>
          (simp [g, G, v, uBar, Matrix.mulVec, dotProduct]
           norm_num)
    · fin_cases j
      refine ⟨1, fun _ ↦ -(1 / 2000), fun _ _ ↦ 0, by norm_num, ?_, fun l ↦ ?_⟩
      · simp only [Fin.sum_univ_one]
        norm_num
      · fin_cases l
        refine ⟨le_rfl, ?_, ?_⟩
        · simp [FN, fN, z, xBar, ξHat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
            Fin.sum_univ_two]
          norm_num
        · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
          rintro ⟨t, r⟩
          fin_cases t
          fin_cases r <;>
            simp [FN, A, B, K, Matrix.mulVec, dotProduct]
    · fin_cases i
      exact (offsetFree_aux_dynamics_iff A B cstrAugDistMatrix δ dHat xBar uBar heq z v 0).mp hzstep
  have hε : (0 : ℝ) ≤ 1 / 10000 := by norm_num
  have htube :=
    (offsetFree_conic_reformulation_feasible_iff hN A B cstrDisturbanceMatrix K cstrAugDistMatrix
      cstrOutputMatrix δ xBar dHat cstrRefOutput cstrHw cstrhw hξ hε
      (![] : Matrix (Fin 0) (Fin 4) ℝ) Fin.elim0 FN fN G g z v xBar uBar).mpr hconic
  exact ⟨hN, A, B, K, δ, dHat, ξHat, FN, fN, G, g, z, v, xBar, uBar,
    cstrQ_posDef, cstrR_posDef, hξ, hobs, hconic, htube⟩

end OffsetFreeReformulation

end Papers.arxiv_2211_14595
