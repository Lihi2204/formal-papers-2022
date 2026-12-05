module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.WassersteinDRO.Polyhedral
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tube-Based Distributionally Robust MPC: Problem Formulation and Tube Preliminaries

Formalization of the discrete-time nonlinear stochastic dynamics, polyhedral disturbance supports,
data-driven 1-Wasserstein ambiguity sets, quadratic stage and expected objectives, nonlinear DRMPC
feasibility, linear tube state-error splitting, and disturbance convolution matrices $D_x$ and $D_u$
from Sections 2, 3, and 4.2 of Zhong, del Rio-Chanona, and Petsagkourakis (`arXiv:2211.14595v1`).

## Main declarations

- **Nonlinear stochastic dynamics**: `Papers.arxiv_2211_14595.nonlinearPlantRollout`,
  `Papers.arxiv_2211_14595.nonlinearPlantRollout_def`,
  `Papers.arxiv_2211_14595.nonlinearPlantRollout_zero`,
  `Papers.arxiv_2211_14595.nonlinearPlantRollout_succ`,
  `Papers.arxiv_2211_14595.nonlinearPlantRollout_congr_disturbance`,
  `Papers.arxiv_2211_14595.isNonlinearPlantTrajectoryUpTo_iff`.
- **Single-step and horizon polyhedral supports**: `Papers.arxiv_2211_14595.disturbanceSupport`,
  `Papers.arxiv_2211_14595.horizonPolyMatrix`, `Papers.arxiv_2211_14595.horizonPolyRhs`,
  `Papers.arxiv_2211_14595.horizonDisturbanceSupport`,
  `Papers.arxiv_2211_14595.stepDisturbance`,
  `Papers.arxiv_2211_14595.stackVec_mem_horizonDisturbanceSupport_iff`,
  `Papers.arxiv_2211_14595.horizonDisturbanceSupport_nonempty`,
  `Papers.arxiv_2211_14595.nonlinearPlantRollout_eq_stepDisturbance_stackVec`.
- **Empirical measure and Wasserstein ambiguity set**:
  `Papers.arxiv_2211_14595.uniformSampleWeights`,
  `Papers.arxiv_2211_14595.isWeightVec_uniformSampleWeights`,
  `Papers.arxiv_2211_14595.empiricalDisturbanceMeasure`,
  `Papers.arxiv_2211_14595.wassersteinAmbiguitySet`,
  `Papers.arxiv_2211_14595.wassersteinAmbiguitySet_eq_chanceConstrained`,
  `Papers.arxiv_2211_14595.wassersteinAmbiguitySet_mono_radius`,
  `Papers.arxiv_2211_14595.empiricalDisturbanceMeasure_mem_wassersteinAmbiguitySet`.
- **Quadratic forms and nonlinear DRMPC problem**: `Papers.arxiv_2211_14595.quadForm`,
  `Papers.arxiv_2211_14595.quadForm_add`, `Papers.arxiv_2211_14595.quadForm_smul`,
  `Papers.arxiv_2211_14595.quadForm_nonneg_of_posSemidef`,
  `Papers.arxiv_2211_14595.nonlinearDrmpcStageCost`,
  `Papers.arxiv_2211_14595.nonlinearDrmpcObj`,
  `Papers.arxiv_2211_14595.IsNonlinearDrmpcFeasible`,
  `Papers.arxiv_2211_14595.isNonlinearDrmpcFeasible_iff_forall_measure`.
- **Tube splitting and disturbance convolution matrices**:
  `Papers.arxiv_2211_14595.nominalTubeState`,
  `Papers.arxiv_2211_14595.errorTubeState`, `Papers.arxiv_2211_14595.linearAffineRollout`,
  `Papers.arxiv_2211_14595.tube_state_add_error_eq`,
  `Papers.arxiv_2211_14595.disturbanceStateConvMatrix`,
  `Papers.arxiv_2211_14595.disturbanceStateConvBlock`,
  `Papers.arxiv_2211_14595.disturbanceInputConvMatrix`,
  `Papers.arxiv_2211_14595.disturbanceInputConvBlock`,
  `Papers.arxiv_2211_14595.errorTubeState_eq_disturbanceStateConvBlock_mulVec`,
  `Papers.arxiv_2211_14595.feedbackError_eq_disturbanceInputConvBlock_mulVec`,
  `Papers.arxiv_2211_14595.stackVec_errorTubeState_eq_disturbanceStateConvMatrix_mulVec`,
  `Papers.arxiv_2211_14595.stackVec_feedbackError_eq_disturbanceInputConvMatrix_mulVec`.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.14595v1`):

- Section 2.2, Eq. `\eqref{eq:system}` (line 141):
  `Papers.arxiv_2211_14595.nonlinearPlantRollout`,
  `Papers.arxiv_2211_14595.nonlinearPlantRollout_congr_disturbance`,
  `Papers.arxiv_2211_14595.isNonlinearPlantTrajectoryUpTo_iff`.
- Assumption 1 (`\label{assump:iid}`, lines 144--155):
  `Papers.arxiv_2211_14595.disturbanceSupport`,
  `Papers.arxiv_2211_14595.horizonPolyMatrix`, `Papers.arxiv_2211_14595.horizonPolyRhs`,
  `Papers.arxiv_2211_14595.horizonDisturbanceSupport`,
  `Papers.arxiv_2211_14595.stackVec_mem_horizonDisturbanceSupport_iff`,
  `Papers.arxiv_2211_14595.horizonDisturbanceSupport_nonempty`.
- Section 3, Definition 1 and Eq. `\eqref{eq:Wasserstein_ball}`
  (lines 206--227): `Papers.arxiv_2211_14595.uniformSampleWeights`,
  `Papers.arxiv_2211_14595.isWeightVec_uniformSampleWeights`,
  `Papers.arxiv_2211_14595.empiricalDisturbanceMeasure`,
  `Papers.arxiv_2211_14595.wassersteinAmbiguitySet`,
  `Papers.arxiv_2211_14595.wassersteinAmbiguitySet_eq_chanceConstrained`,
  `Papers.arxiv_2211_14595.wassersteinAmbiguitySet_mono_radius`,
  `Papers.arxiv_2211_14595.empiricalDisturbanceMeasure_mem_wassersteinAmbiguitySet`.
- Section 2.2, Eqs. `\eqref{eq:proto_constraint}`--`\eqref{eq:prototype_prob}` and Problem 1
  (`\label{prob:orig_prob}`, lines 156--195): `Papers.arxiv_2211_14595.quadForm`,
  `Papers.arxiv_2211_14595.nonlinearDrmpcStageCost`,
  `Papers.arxiv_2211_14595.nonlinearDrmpcObj`,
  `Papers.arxiv_2211_14595.IsNonlinearDrmpcFeasible`.
- Section 4.2, Eqs. `\eqref{eq:control_law}`--`\eqref{eq:tube_form}` (lines 404--415) and
  disturbance convolution matrices $D_x, D_u$ (lines 498--510):
  `Papers.arxiv_2211_14595.nominalTubeState`,
  `Papers.arxiv_2211_14595.errorTubeState`, `Papers.arxiv_2211_14595.linearAffineRollout`,
  `Papers.arxiv_2211_14595.tube_state_add_error_eq`,
  `Papers.arxiv_2211_14595.disturbanceStateConvMatrix`,
  `Papers.arxiv_2211_14595.disturbanceStateConvBlock`,
  `Papers.arxiv_2211_14595.disturbanceInputConvMatrix`,
  `Papers.arxiv_2211_14595.disturbanceInputConvBlock`,
  `Papers.arxiv_2211_14595.errorTubeState_eq_disturbanceStateConvBlock_mulVec`,
  `Papers.arxiv_2211_14595.feedbackError_eq_disturbanceInputConvBlock_mulVec`.

## Formalization Notes

- In Definition 1 (`\label{def:Wassertein_metric}`, Eq. `\eqref{eq:wasserstein_metric}`, line 211),
  the displayed integral omits the outer $1/p$ exponent; for $p = 1$ (used throughout the paper)
  both expressions coincide, while for $p > 1$ omitting $1/p$ violates the triangle inequality.
- In Eq. `\eqref{eq:approx_prob}` (lines 299 and 305), the predicted state is written with a
  duplicate $+\delta_k$ term ($z_{i\mid k} + e_{i\mid k} + \delta_k$), whereas Section 4.2
  (lines 422 and 425) and Theorem 1 (lines 459 and 480) evaluate at $z_{i\mid k} + e_{i\mid k}$.
- In Theorem 1 (`\label{th:exact_reform}`, Eq. `\eqref{eq:seq_lin_MPC}`, line 459; also Eqs.
  `\eqref{eq:seq_lin_MPC_new}` and `\eqref{eq:offset_lin_MPC}`), the reformulated objective sum
  starts at $i = 1$ rather than $i = 0$ (dropping $v_{0\mid k}^\top R v_{0\mid k}$) and replaces
  the terminal penalty matrix $Q_f$ by $Q$.
- In Theorem 1 (line 502), $D_u$ appends an extra trailing zero block column in row $N$; in
  Section 4.3 (lines 585--589), $\tilde{F}$ is written as vertical stacking rather than the
  block-diagonal matrix $\mathrm{diag}(F, \dots, F, F_N)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_14595

open scoped ENNReal Matrix

/-! ### 1. Discrete-time nonlinear stochastic dynamics -/

section NonlinearDynamics

/-- Discrete-time nonlinear stochastic state rollout `x (k + 1) = fDyn (x k) (u k) + D *ᵥ w k`
starting from initial state `x0`. -/
def nonlinearPlantRollout {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) : ℕ → Fin nx → ℝ :=
  Dynamics.stateRollout (fun k x v ↦ fDyn x v + D *ᵥ w k) x0 u

/-- Definitional identity for `Papers.arxiv_2211_14595.nonlinearPlantRollout` via
`Dynamics.stateRollout`. -/
theorem nonlinearPlantRollout_def {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) :
    nonlinearPlantRollout fDyn D x0 u w =
      Dynamics.stateRollout (fun k x v ↦ fDyn x v + D *ᵥ w k) x0 u := rfl

/-- At step `0`, `Papers.arxiv_2211_14595.nonlinearPlantRollout` evaluates to the initial state
`x0`. -/
@[simp, grind =]
lemma nonlinearPlantRollout_zero {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) :
    nonlinearPlantRollout fDyn D x0 u w 0 = x0 := rfl

/-- One-step nonlinear stochastic transition for `Papers.arxiv_2211_14595.nonlinearPlantRollout`.
-/
@[simp, grind =]
lemma nonlinearPlantRollout_succ {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) (k : ℕ) :
    nonlinearPlantRollout fDyn D x0 u w (k + 1) =
      fDyn (nonlinearPlantRollout fDyn D x0 u w k) (u k) + D *ᵥ w k := rfl

/-- Strict causality of `Papers.arxiv_2211_14595.nonlinearPlantRollout` in the disturbance
sequence: the state
at step `k` depends only on `w t` for strictly earlier times `t < k`. -/
theorem nonlinearPlantRollout_congr_disturbance {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) {w₁ w₂ : ℕ → Fin nw → ℝ}
    {k : ℕ} (hw : ∀ t < k, w₁ t = w₂ t) :
    nonlinearPlantRollout fDyn D x0 u w₁ k = nonlinearPlantRollout fDyn D x0 u w₂ k :=
  Dynamics.stateRollout_congr (fun t ht ↦ by simp only [hw t ht]) (fun _ _ ↦ rfl)

/-- Finite-horizon trajectory uniqueness for `Papers.arxiv_2211_14595.nonlinearPlantRollout` on `0
≤ k ≤ T`. -/
theorem isNonlinearPlantTrajectoryUpTo_iff {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ)
    (x : ℕ → Fin nx → ℝ) (T : ℕ) :
    (x 0 = x0 ∧ ∀ k < T, x (k + 1) = fDyn (x k) (u k) + D *ᵥ w k) ↔
      ∀ k ≤ T, x k = nonlinearPlantRollout fDyn D x0 u w k :=
  Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout
    (fun k z v ↦ fDyn z v + D *ᵥ w k) x0 u x T

end NonlinearDynamics

/-! ### 2. Single-step and N-step polyhedral disturbance supports -/

section DisturbanceSupport

/-- Single-step polyhedral disturbance support `{w | Hw *ᵥ w ≤ hw}`. -/
def disturbanceSupport {nh nw : ℕ}
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ) : Set (Fin nw → ℝ) :=
  Matrix.matrixPolyhedron Hw hw

/-- Definitional equality for `Papers.arxiv_2211_14595.disturbanceSupport`. -/
theorem disturbanceSupport_def {nh nw : ℕ}
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ) :
    disturbanceSupport Hw hw = Matrix.matrixPolyhedron Hw hw := rfl

/-- Membership characterization for `Papers.arxiv_2211_14595.disturbanceSupport`. -/
@[simp, grind =]
lemma mem_disturbanceSupport_iff {nh nw : ℕ}
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ} {w : Fin nw → ℝ} :
    w ∈ disturbanceSupport Hw hw ↔ Hw *ᵥ w ≤ hw := Iff.rfl

/-- Block-diagonal polyhedral constraint matrix `diag(Hw, ..., Hw)` over horizon `N`. -/
def horizonPolyMatrix (N : ℕ) {nh nw : ℕ} (Hw : Matrix (Fin nh) (Fin nw) ℝ) :
    Matrix (Fin N × Fin nh) (Fin N × Fin nw) ℝ :=
  Matrix.blockDiagRepeat (κ := Fin N) Hw

/-- Definitional equality for `Papers.arxiv_2211_14595.horizonPolyMatrix`. -/
theorem horizonPolyMatrix_def (N : ℕ) {nh nw : ℕ} (Hw : Matrix (Fin nh) (Fin nw) ℝ) :
    horizonPolyMatrix N Hw = Matrix.blockDiagRepeat (κ := Fin N) Hw := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.horizonPolyMatrix`. -/
@[simp, grind =]
lemma horizonPolyMatrix_apply (N : ℕ) {nh nw : ℕ}
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (p : Fin N × Fin nh) (q : Fin N × Fin nw) :
    horizonPolyMatrix N Hw p q = if p.1 = q.1 then Hw p.2 q.2 else 0 := rfl

/-- Stacked polyhedral right-hand side repeating `hw` across horizon `N`. -/
def horizonPolyRhs (N : ℕ) {nh : ℕ} (hw : Fin nh → ℝ) : Fin N × Fin nh → ℝ :=
  Matrix.stackRepeat (Fin N) hw

/-- Definitional equality for `Papers.arxiv_2211_14595.horizonPolyRhs`. -/
theorem horizonPolyRhs_def (N : ℕ) {nh : ℕ} (hw : Fin nh → ℝ) :
    horizonPolyRhs N hw = Matrix.stackRepeat (Fin N) hw := rfl

/-- Coordinate evaluation of `Papers.arxiv_2211_14595.horizonPolyRhs`. -/
@[simp, grind =]
lemma horizonPolyRhs_apply (N : ℕ) {nh : ℕ} (hw : Fin nh → ℝ) (p : Fin N × Fin nh) :
    horizonPolyRhs N hw p = hw p.2 := rfl

/-- `N`-step stacked polyhedral disturbance support
`{ξ | horizonPolyMatrix N Hw *ᵥ ξ ≤ horizonPolyRhs N hw}`. -/
def horizonDisturbanceSupport (N : ℕ) {nh nw : ℕ}
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ) : Set (Fin N × Fin nw → ℝ) :=
  Matrix.matrixPolyhedron (horizonPolyMatrix N Hw) (horizonPolyRhs N hw)

/-- Definitional equality for `Papers.arxiv_2211_14595.horizonDisturbanceSupport`. -/
theorem horizonDisturbanceSupport_def (N : ℕ) {nh nw : ℕ}
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ) :
    horizonDisturbanceSupport N Hw hw =
      Matrix.matrixPolyhedron (horizonPolyMatrix N Hw) (horizonPolyRhs N hw) := rfl

/-- Membership characterization for `Papers.arxiv_2211_14595.horizonDisturbanceSupport`. -/
@[simp, grind =]
lemma mem_horizonDisturbanceSupport_iff (N : ℕ) {nh nw : ℕ}
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ} {ξ : Fin N × Fin nw → ℝ} :
    ξ ∈ horizonDisturbanceSupport N Hw hw ↔
      horizonPolyMatrix N Hw *ᵥ ξ ≤ horizonPolyRhs N hw := Iff.rfl

/-- A stacked disturbance sequence `Matrix.stackVec w` belongs to
`Papers.arxiv_2211_14595.horizonDisturbanceSupport N Hw hw` if and only if each step `w k` belongs
to
`Papers.arxiv_2211_14595.disturbanceSupport Hw hw`. -/
theorem stackVec_mem_horizonDisturbanceSupport_iff (N : ℕ) {nh nw : ℕ}
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ} {w : Fin N → Fin nw → ℝ} :
    Matrix.stackVec w ∈ horizonDisturbanceSupport N Hw hw ↔
      ∀ k : Fin N, w k ∈ disturbanceSupport Hw hw :=
  Matrix.stackVec_mem_matrixPolyhedron_iff

/-- If `Papers.arxiv_2211_14595.disturbanceSupport Hw hw` is nonempty, then
`Papers.arxiv_2211_14595.horizonDisturbanceSupport N Hw hw` is nonempty. -/
theorem horizonDisturbanceSupport_nonempty (N : ℕ) {nh nw : ℕ}
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    (hne : (disturbanceSupport Hw hw).Nonempty) :
    (horizonDisturbanceSupport N Hw hw).Nonempty :=
  Matrix.matrixPolyhedron_blockDiagRepeat_nonempty hne

/-- Extracts the step-`m` disturbance vector from a stacked `N`-step disturbance vector `ξ`
(returning `0` for `m ≥ N`). -/
def stepDisturbance {N nw : ℕ} (ξ : Fin N × Fin nw → ℝ) (m : ℕ) : Fin nw → ℝ :=
  if h : m < N then fun c ↦ ξ (⟨m, h⟩, c) else 0

/-- Definitional equality for `Papers.arxiv_2211_14595.stepDisturbance`. -/
theorem stepDisturbance_def {N nw : ℕ} (ξ : Fin N × Fin nw → ℝ) (m : ℕ) :
    stepDisturbance ξ m = if h : m < N then fun c ↦ ξ (⟨m, h⟩, c) else 0 := rfl

/-- Evaluation of `Papers.arxiv_2211_14595.stepDisturbance` at a step `m < N`. -/
@[simp, grind =]
lemma stepDisturbance_of_lt {N nw : ℕ} (ξ : Fin N × Fin nw → ℝ)
    {m : ℕ} (hm : m < N) (c : Fin nw) :
    stepDisturbance ξ m c = ξ (⟨m, hm⟩, c) := by
  simp [stepDisturbance, hm]

/-- Evaluation of `Papers.arxiv_2211_14595.stepDisturbance` at a step `N ≤ m`. -/
@[simp, grind =]
lemma stepDisturbance_of_ge {N nw : ℕ} (ξ : Fin N × Fin nw → ℝ) {m : ℕ} (hm : N ≤ m) :
    stepDisturbance ξ m = 0 := by
  simp [stepDisturbance, Nat.not_lt_of_ge hm]

/-- For every `i ≤ N`, `Papers.arxiv_2211_14595.nonlinearPlantRollout` driven by `w : ℕ → Fin nw →
ℝ` agrees
with the rollout driven by `Papers.arxiv_2211_14595.stepDisturbance (Matrix.stackVec fun m : Fin N
↦ w m.1)`. -/
theorem nonlinearPlantRollout_eq_stepDisturbance_stackVec {nx nu nw : ℕ} (N : ℕ)
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) {i : ℕ} (hi : i ≤ N) :
    nonlinearPlantRollout fDyn D x0 u w i =
      nonlinearPlantRollout fDyn D x0 u
        (stepDisturbance (Matrix.stackVec fun m : Fin N ↦ w m.1)) i := by
  refine nonlinearPlantRollout_congr_disturbance fDyn D x0 u fun t ht ↦ ?_
  have htN : t < N := lt_of_lt_of_le ht hi
  ext c
  simp [htN]

end DisturbanceSupport

/-! ### 3. Empirical disturbance measure and 1-Wasserstein ambiguity set -/

section WassersteinAmbiguity

/-- Uniform empirical weights `i ↦ (Nk : ℝ)⁻¹` over `Nk` offline disturbance samples. -/
def uniformSampleWeights (Nk : ℕ) : Fin Nk → ℝ :=
  fun _ ↦ (Nk : ℝ)⁻¹

/-- Definitional equality for `Papers.arxiv_2211_14595.uniformSampleWeights`. -/
theorem uniformSampleWeights_def (Nk : ℕ) :
    uniformSampleWeights Nk = fun _ ↦ (Nk : ℝ)⁻¹ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_14595.uniformSampleWeights`. -/
@[simp, grind =]
lemma uniformSampleWeights_apply (Nk : ℕ) (i : Fin Nk) :
    uniformSampleWeights Nk i = (Nk : ℝ)⁻¹ := rfl

/-- For nonzero sample count `Nk`, `Papers.arxiv_2211_14595.uniformSampleWeights Nk` is a valid
probability
weight vector. -/
theorem isWeightVec_uniformSampleWeights (Nk : ℕ) [NeZero Nk] :
    MeasureTheory.IsWeightVec (uniformSampleWeights Nk) := by
  simp [uniformSampleWeights_def]

/-- Empirical probability measure `∑ i, w i • δ_{e.symm (ξHat i)}` supported on the
coordinate-identified disturbance space `E`. -/
def empiricalDisturbanceMeasure {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) : MeasureTheory.Measure E :=
  MeasureTheory.finiteProbMeasure (e.symm ∘ ξHat) w

/-- Definitional equality for `Papers.arxiv_2211_14595.empiricalDisturbanceMeasure`. -/
theorem empiricalDisturbanceMeasure_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) :
    empiricalDisturbanceMeasure e ξHat w =
      MeasureTheory.finiteProbMeasure (e.symm ∘ ξHat) w := rfl

/-- Evaluation of `Papers.arxiv_2211_14595.empiricalDisturbanceMeasure` on arbitrary sets when
singletons are
measurable. -/
@[simp, grind =]
lemma empiricalDisturbanceMeasure_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {N nw Nk : ℕ}
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)) (ξHat : Fin Nk → Fin N × Fin nw → ℝ)
    (w : Fin Nk → ℝ) (s : Set E) :
    empiricalDisturbanceMeasure e ξHat w s =
      ∑ i, ENNReal.ofReal (w i) * s.indicator 1 (e.symm (ξHat i)) :=
  MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass (e.symm ∘ ξHat) w s

/-- Data-driven 1-Wasserstein ambiguity ball of radius `ε` centered at
`Papers.arxiv_2211_14595.empiricalDisturbanceMeasure e ξHat w` and supported on
`e.symm '' Papers.arxiv_2211_14595.horizonDisturbanceSupport N Hw hw`. -/
def wassersteinAmbiguitySet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nh nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ) :
    Set (MeasureTheory.Measure E) :=
  Optimization.transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2)
    (e.symm '' horizonDisturbanceSupport N Hw hw) (empiricalDisturbanceMeasure e ξHat w) ε

/-- Definitional equality for `Papers.arxiv_2211_14595.wassersteinAmbiguitySet`. -/
theorem wassersteinAmbiguitySet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nh nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ) :
    wassersteinAmbiguitySet e Hw hw ξHat w ε =
      Optimization.transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2)
        (e.symm '' horizonDisturbanceSupport N Hw hw)
        (empiricalDisturbanceMeasure e ξHat w) ε :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_14595.wassersteinAmbiguitySet`. -/
@[simp, grind =]
lemma mem_wassersteinAmbiguitySet_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nh nw Nk : ℕ} {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)}
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ} {w : Fin Nk → ℝ} {ε : ℝ}
    {Q : MeasureTheory.Measure E} :
    Q ∈ wassersteinAmbiguitySet e Hw hw ξHat w ε ↔
      MeasureTheory.IsProbabilityMeasure Q ∧
        Q (e.symm '' horizonDisturbanceSupport N Hw hw)ᶜ = 0 ∧
        TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2)
          (empiricalDisturbanceMeasure e ξHat w) Q ≤ ENNReal.ofReal ε := Iff.rfl

/-- Identification of `Papers.arxiv_2211_14595.wassersteinAmbiguitySet` with
`ChanceConstrained.wassersteinAmbiguityBall 1` on Borel finite-dimensional normed spaces. -/
theorem wassersteinAmbiguitySet_eq_chanceConstrained {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N nh nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ) :
    wassersteinAmbiguitySet e Hw hw ξHat w ε =
      ChanceConstrained.wassersteinAmbiguityBall 1
        (e.symm '' horizonDisturbanceSupport N Hw hw) (empiricalDisturbanceMeasure e ξHat w) ε := by
  have hsc : SecondCountableTopology E := by
    have hfd : FiniteDimensional ℝ E := e.symm.finiteDimensional
    infer_instance
  exact Optimization.transportAmbiguityBall_edist_eq_wassersteinAmbiguityBall _ _ _

/-- Monotonicity of `Papers.arxiv_2211_14595.wassersteinAmbiguitySet` in the ambiguity radius `ε`.
-/
theorem wassersteinAmbiguitySet_mono_radius {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {N nh nw Nk : ℕ}
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)) (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    wassersteinAmbiguitySet e Hw hw ξHat w ε₁ ⊆ wassersteinAmbiguitySet e Hw hw ξHat w ε₂ :=
  Optimization.transportAmbiguityBall_mono_radius _ _ _ hε

/-- When all empirical samples lie in `Papers.arxiv_2211_14595.horizonDisturbanceSupport N Hw hw`
and
`MeasureTheory.IsWeightVec w`, the empirical measure belongs to
`Papers.arxiv_2211_14595.wassersteinAmbiguitySet` for every radius `ε`. -/
theorem empiricalDisturbanceMeasure_mem_wassersteinAmbiguitySet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N nh nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ i : Fin Nk, ξHat i ∈ horizonDisturbanceSupport N Hw hw)
    {w : Fin Nk → ℝ} (hwProb : MeasureTheory.IsWeightVec w) (ε : ℝ) :
    empiricalDisturbanceMeasure e ξHat w ∈ wassersteinAmbiguitySet e Hw hw ξHat w ε := by
  have hsc : SecondCountableTopology E := by
    have hfd : FiniteDimensional ℝ E := e.symm.finiteDimensional
    infer_instance
  have hNull : empiricalDisturbanceMeasure e ξHat w
      (e.symm '' horizonDisturbanceSupport N Hw hw)ᶜ = 0 := by
    rw [empiricalDisturbanceMeasure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_mem : e.symm (ξHat i) ∈ e.symm '' horizonDisturbanceSupport N Hw hw :=
      ⟨ξHat i, hξ i, rfl⟩
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi_mem), mul_zero]
  exact @Optimization.self_mem_transportAmbiguityBall E _
    (fun z : E × E ↦ edist z.1 z.2) measurable_edist edist_self
    (e.symm '' horizonDisturbanceSupport N Hw hw) (empiricalDisturbanceMeasure e ξHat w)
    (MeasureTheory.isProbabilityMeasure_finiteProbMeasure (e.symm ∘ ξHat) hwProb) hNull ε

end WassersteinAmbiguity

/-! ### 4. Quadratic forms, expected objective, and nonlinear DRMPC feasibility -/

section NonlinearDRMPC

/-- Weighted quadratic form `x ⬝ᵥ (M *ᵥ x)` on `Fin n → ℝ`. -/
def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (M *ᵥ x)

/-- Definitional equality for `Papers.arxiv_2211_14595.quadForm`. -/
theorem quadForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm M x = dotProduct x (M *ᵥ x) := rfl

/-- Evaluation formula for `Papers.arxiv_2211_14595.quadForm`. -/
@[simp, grind =]
lemma quadForm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm M x = dotProduct x (M *ᵥ x) := rfl

/-- Evaluation of `Papers.arxiv_2211_14595.quadForm` at `0`. -/
lemma quadForm_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    quadForm M 0 = 0 := by
  simp [quadForm_apply]

/-- Bilinear expansion of `Papers.arxiv_2211_14595.quadForm` on a sum `x + y`. -/
theorem quadForm_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    quadForm M (x + y) =
      quadForm M x + dotProduct x (M *ᵥ y) + dotProduct y (M *ᵥ x) + quadForm M y := by
  simp only [quadForm_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- Quadratic homogeneity of `Papers.arxiv_2211_14595.quadForm` under scalar multiplication. -/
theorem quadForm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  simp only [quadForm_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Nonnegativity of `Papers.arxiv_2211_14595.quadForm` for positive semidefinite matrices. -/
theorem quadForm_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : Fin n → ℝ) : 0 ≤ quadForm M x := by
  rw [quadForm_apply]
  simpa using hM.dotProduct_mulVec_nonneg x

/-- Realized finite-horizon quadratic cost
`∑_{i=0}^{N-1} (‖x i‖_Q^2 + ‖u i‖_R^2) + ‖x N‖_{Qf}^2` along trajectory `(x, u)`. -/
def nonlinearDrmpcStageCost {nx nu : ℕ} (N : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : ℝ :=
  (∑ i : Fin N, (quadForm Q (x i.1) + quadForm R (u i.1))) + quadForm Qf (x N)

/-- Definitional equality for `Papers.arxiv_2211_14595.nonlinearDrmpcStageCost`. -/
theorem nonlinearDrmpcStageCost_def {nx nu : ℕ} (N : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    nonlinearDrmpcStageCost N Q R Qf x u =
      (∑ i : Fin N, (quadForm Q (x i.1) + quadForm R (u i.1))) + quadForm Qf (x N) := rfl

/-- Evaluation formula for `Papers.arxiv_2211_14595.nonlinearDrmpcStageCost`. -/
@[simp, grind =]
lemma nonlinearDrmpcStageCost_apply {nx nu : ℕ} (N : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    nonlinearDrmpcStageCost N Q R Qf x u =
      (∑ i : Fin N, (quadForm Q (x i.1) + quadForm R (u i.1))) + quadForm Qf (x N) := rfl

/-- Nonnegativity of `Papers.arxiv_2211_14595.nonlinearDrmpcStageCost` when `Q`, `R`, and `Qf` are
positive
semidefinite. -/
theorem nonlinearDrmpcStageCost_nonneg {nx nu : ℕ} (N : ℕ)
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {Qf : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hQf : Qf.PosSemidef)
    (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    0 ≤ nonlinearDrmpcStageCost N Q R Qf x u := by
  rw [nonlinearDrmpcStageCost_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦
      add_nonneg (quadForm_nonneg_of_posSemidef hQ _) (quadForm_nonneg_of_posSemidef hR _))
    (quadForm_nonneg_of_posSemidef hQf _)

/-- Expected finite-horizon quadratic DRMPC objective under disturbance distribution `P` and
disturbance-feedback policy `u`. -/
def nonlinearDrmpcObj {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (xk : Fin nx → ℝ)
    (u : ℕ → E → (Fin nu → ℝ)) (P : MeasureTheory.Measure E) : ℝ :=
  ∫ ξ : E, nonlinearDrmpcStageCost N Q R Qf
    (nonlinearPlantRollout fDyn D xk (fun i ↦ u i ξ) (stepDisturbance (e ξ)))
    (fun i ↦ u i ξ) ∂P

/-- Definitional equality for `Papers.arxiv_2211_14595.nonlinearDrmpcObj`. -/
theorem nonlinearDrmpcObj_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (xk : Fin nx → ℝ)
    (u : ℕ → E → (Fin nu → ℝ)) (P : MeasureTheory.Measure E) :
    nonlinearDrmpcObj e fDyn D Q R Qf xk u P =
      ∫ ξ : E, nonlinearDrmpcStageCost N Q R Qf
        (nonlinearPlantRollout fDyn D xk (fun i ↦ u i ξ) (stepDisturbance (e ξ)))
        (fun i ↦ u i ξ) ∂P := rfl

/-- Evaluation formula for `Papers.arxiv_2211_14595.nonlinearDrmpcObj`. -/
@[simp, grind =]
lemma nonlinearDrmpcObj_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (xk : Fin nx → ℝ)
    (u : ℕ → E → (Fin nu → ℝ)) (P : MeasureTheory.Measure E) :
    nonlinearDrmpcObj e fDyn D Q R Qf xk u P =
      ∫ ξ : E, nonlinearDrmpcStageCost N Q R Qf
        (nonlinearPlantRollout fDyn D xk (fun i ↦ u i ξ) (stepDisturbance (e ξ)))
        (fun i ↦ u i ξ) ∂P := rfl

/-- Nonnegativity of `Papers.arxiv_2211_14595.nonlinearDrmpcObj` when `Q`, `R`, and `Qf` are
positive
semidefinite. -/
theorem nonlinearDrmpcObj_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {Qf : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hQf : Qf.PosSemidef)
    (xk : Fin nx → ℝ) (u : ℕ → E → (Fin nu → ℝ)) (P : MeasureTheory.Measure E) :
    0 ≤ nonlinearDrmpcObj e fDyn D Q R Qf xk u P :=
  MeasureTheory.integral_nonneg fun _ ↦ nonlinearDrmpcStageCost_nonneg N hQ hR hQf _ _

/-- Feasibility predicate for the nonlinear DRMPC problem: distributionally robust expected state
inequalities `sup_{P ∈ P_k} E_P [F_j ⬝ᵥ x_{i+1|k}] ≤ f_j` (paired with upper boundedness) for
`i : Fin N`, `j : Fin nF`, and hard polyhedral input constraints `G *ᵥ u_{i|k} ≤ g` across all
supported disturbance realizations for `i : Fin N`. -/
def IsNonlinearDrmpcFeasible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nx nu nw nh Nk nF nG : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (xk : Fin nx → ℝ) (u : ℕ → E → (Fin nu → ℝ)) : Prop :=
  (∀ (i : Fin N) (j : Fin nF),
    let eval : MeasureTheory.Measure E → ℝ := fun P ↦ ∫ ξ : E,
      (F j) ⬝ᵥ nonlinearPlantRollout fDyn D xk (fun m ↦ u m ξ)
        (stepDisturbance (e ξ)) (i.1 + 1) ∂P
    BddAbove (eval '' wassersteinAmbiguitySet e Hw hw ξHat w ε) ∧
      sSup (eval '' wassersteinAmbiguitySet e Hw hw ξHat w ε) ≤ f j) ∧
  (∀ i : Fin N, ∀ ξ ∈ e.symm '' horizonDisturbanceSupport N Hw hw, G *ᵥ u i.1 ξ ≤ g)

/-- Definitional equality for `Papers.arxiv_2211_14595.IsNonlinearDrmpcFeasible`. -/
theorem isNonlinearDrmpcFeasible_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nx nu nw nh Nk nF nG : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (xk : Fin nx → ℝ) (u : ℕ → E → (Fin nu → ℝ)) :
    IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk u =
      ((∀ (i : Fin N) (j : Fin nF),
        let eval : MeasureTheory.Measure E → ℝ := fun P ↦ ∫ ξ : E,
          (F j) ⬝ᵥ nonlinearPlantRollout fDyn D xk (fun m ↦ u m ξ)
            (stepDisturbance (e ξ)) (i.1 + 1) ∂P
        BddAbove (eval '' wassersteinAmbiguitySet e Hw hw ξHat w ε) ∧
          sSup (eval '' wassersteinAmbiguitySet e Hw hw ξHat w ε) ≤ f j) ∧
      (∀ i : Fin N, ∀ ξ ∈ e.symm '' horizonDisturbanceSupport N Hw hw,
        G *ᵥ u i.1 ξ ≤ g)) := rfl

/-- Characterization of `Papers.arxiv_2211_14595.IsNonlinearDrmpcFeasible`. -/
@[simp, grind =]
lemma isNonlinearDrmpcFeasible_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nx nu nw nh Nk nF nG : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (xk : Fin nx → ℝ) (u : ℕ → E → (Fin nu → ℝ)) :
    IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk u ↔
      (∀ (i : Fin N) (j : Fin nF),
        let eval : MeasureTheory.Measure E → ℝ := fun P ↦ ∫ ξ : E,
          (F j) ⬝ᵥ nonlinearPlantRollout fDyn D xk (fun m ↦ u m ξ)
            (stepDisturbance (e ξ)) (i.1 + 1) ∂P
        BddAbove (eval '' wassersteinAmbiguitySet e Hw hw ξHat w ε) ∧
          sSup (eval '' wassersteinAmbiguitySet e Hw hw ξHat w ε) ≤ f j) ∧
      (∀ i : Fin N, ∀ ξ ∈ e.symm '' horizonDisturbanceSupport N Hw hw,
        G *ᵥ u i.1 ξ ≤ g) := Iff.rfl

/-- Pointwise measure-quantified equivalence for
`Papers.arxiv_2211_14595.IsNonlinearDrmpcFeasible` when the
ambiguity set is inhabited by the empirical disturbance measure. -/
theorem isNonlinearDrmpcFeasible_iff_forall_measure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N nx nu nw nh Nk nF nG : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {w : Fin Nk → ℝ} (hwProb : MeasureTheory.IsWeightVec w) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (xk : Fin nx → ℝ) (u : ℕ → E → (Fin nu → ℝ)) :
    IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk u ↔
      (∀ (i : Fin N) (j : Fin nF),
        let Pset := wassersteinAmbiguitySet e Hw hw ξHat w ε
        let eval : MeasureTheory.Measure E → ℝ := fun P ↦ ∫ ξ : E,
          (F j) ⬝ᵥ nonlinearPlantRollout fDyn D xk (fun m ↦ u m ξ)
            (stepDisturbance (e ξ)) (i.1 + 1) ∂P
        BddAbove (eval '' Pset) ∧ ∀ P ∈ Pset, eval P ≤ f j) ∧
      (∀ i : Fin N, ∀ ξ ∈ e.symm '' horizonDisturbanceSupport N Hw hw,
        G *ᵥ u i.1 ξ ≤ g) := by
  have hP0 : empiricalDisturbanceMeasure e ξHat w ∈
      wassersteinAmbiguitySet e Hw hw ξHat w ε :=
    empiricalDisturbanceMeasure_mem_wassersteinAmbiguitySet e Hw hw hξ hwProb ε
  rw [isNonlinearDrmpcFeasible_iff]
  refine and_congr_left fun _ ↦ forall₂_congr fun i j ↦ ?_
  dsimp only
  refine and_congr_right fun hbdd ↦ ?_
  have hne : ((fun P : MeasureTheory.Measure E ↦ ∫ ξ : E,
      (F j) ⬝ᵥ nonlinearPlantRollout fDyn D xk (fun m ↦ u m ξ)
        (stepDisturbance (e ξ)) (i.1 + 1) ∂P) ''
      wassersteinAmbiguitySet e Hw hw ξHat w ε).Nonempty := ⟨_, ⟨_, hP0, rfl⟩⟩
  rw [csSup_le_iff hbdd hne]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- When the ambiguity radius is `ε = 0` and all empirical samples lie in
`horizonDisturbanceSupport N Hw hw`, the Wasserstein ambiguity set collapses to the singleton
empirical measure `{empiricalDisturbanceMeasure e ξHat w}` (Section 3, sample-average limit). -/
theorem wassersteinAmbiguitySet_zero_eq_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N nh nw Nk : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ i : Fin Nk, ξHat i ∈ horizonDisturbanceSupport N Hw hw)
    {w : Fin Nk → ℝ} (hwProb : MeasureTheory.IsWeightVec w) :
    wassersteinAmbiguitySet e Hw hw ξHat w 0 = {empiricalDisturbanceMeasure e ξHat w} := by
  have hfd : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : PolishSpace E := inferInstance
  have : MeasureTheory.IsProbabilityMeasure (empiricalDisturbanceMeasure e ξHat w) :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure (e.symm ∘ ξHat) hwProb
  have hNull : empiricalDisturbanceMeasure e ξHat w
      (e.symm '' horizonDisturbanceSupport N Hw hw)ᶜ = 0 := by
    rw [empiricalDisturbanceMeasure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_mem : e.symm (ξHat i) ∈ e.symm '' horizonDisturbanceSupport N Hw hw :=
      ⟨ξHat i, hξ i, rfl⟩
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi_mem), mul_zero]
  rw [wassersteinAmbiguitySet_eq_chanceConstrained]
  exact ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 1
    (e.symm '' horizonDisturbanceSupport N Hw hw) (empiricalDisturbanceMeasure e ξHat w)
    one_ne_zero hNull

/-- Optimality predicate for the nonlinear DRMPC problem (Problem 1,
Eq. `\eqref{eq:prototype_prob}`): `uStar` is feasible and minimizes the expected quadratic cost
`nonlinearDrmpcObj` under disturbance distribution `P` among all feasible policies. -/
def IsNonlinearDrmpcOptimal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nx nu nw nh Nk nF nG : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ) (xk : Fin nx → ℝ)
    (P : MeasureTheory.Measure E) (uStar : ℕ → E → (Fin nu → ℝ)) : Prop :=
  IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk uStar ∧
    ∀ u : ℕ → E → (Fin nu → ℝ),
      IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk u →
        nonlinearDrmpcObj e fDyn D Q R Qf xk uStar P ≤
          nonlinearDrmpcObj e fDyn D Q R Qf xk u P

/-- Characterization of `Papers.arxiv_2211_14595.IsNonlinearDrmpcOptimal`. -/
@[simp, grind =]
lemma isNonlinearDrmpcOptimal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nx nu nw nh Nk nF nG : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (w : Fin Nk → ℝ) (ε : ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ) (xk : Fin nx → ℝ)
    (P : MeasureTheory.Measure E) (uStar : ℕ → E → (Fin nu → ℝ)) :
    IsNonlinearDrmpcOptimal e fDyn D Hw hw ξHat w ε Q R Qf F f G g xk P uStar ↔
      IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk uStar ∧
        ∀ u : ℕ → E → (Fin nu → ℝ),
          IsNonlinearDrmpcFeasible e fDyn D Hw hw ξHat w ε F f G g xk u →
            nonlinearDrmpcObj e fDyn D Q R Qf xk uStar P ≤
              nonlinearDrmpcObj e fDyn D Q R Qf xk u P := Iff.rfl

end NonlinearDRMPC

/-! ### 5. Tube splitting and disturbance convolution matrices -/

section TubeSplitting

/-- Nominal state trajectory `z (i + 1) = A *ᵥ z i + B *ᵥ v i + δ` initialized at `z 0 = xk`. -/
def nominalTubeState {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : ℕ → Fin nx → ℝ :=
  Nat.rec xk (fun i z ↦ A *ᵥ z + B *ᵥ v i + δ)

/-- Definitional equality for `Papers.arxiv_2211_14595.nominalTubeState`. -/
theorem nominalTubeState_def {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    nominalTubeState A B δ xk v = Nat.rec xk (fun i z ↦ A *ᵥ z + B *ᵥ v i + δ) := rfl

/-- At step `0`, `Papers.arxiv_2211_14595.nominalTubeState` equals `xk`. -/
@[simp, grind =]
lemma nominalTubeState_zero {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    nominalTubeState A B δ xk v 0 = xk := rfl

/-- One-step nominal tube transition for `Papers.arxiv_2211_14595.nominalTubeState`. -/
@[simp, grind =]
lemma nominalTubeState_succ {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) (i : ℕ) :
    nominalTubeState A B δ xk v (i + 1) =
      A *ᵥ nominalTubeState A B δ xk v i + B *ᵥ v i + δ := rfl

/-- Error state trajectory `e (i + 1) = Acl *ᵥ e i + D *ᵥ w i` initialized at `e 0 = 0`. -/
def errorTubeState {nx nw : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : ℕ → Fin nw → ℝ) : ℕ → Fin nx → ℝ :=
  Nat.rec 0 (fun i e ↦ Acl *ᵥ e + D *ᵥ w i)

/-- Definitional equality for `Papers.arxiv_2211_14595.errorTubeState`. -/
theorem errorTubeState_def {nx nw : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : ℕ → Fin nw → ℝ) :
    errorTubeState Acl D w = Nat.rec 0 (fun i e ↦ Acl *ᵥ e + D *ᵥ w i) := rfl

/-- At step `0`, `Papers.arxiv_2211_14595.errorTubeState` equals `0`. -/
@[simp, grind =]
lemma errorTubeState_zero {nx nw : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : ℕ → Fin nw → ℝ) :
    errorTubeState Acl D w 0 = 0 := rfl

/-- One-step error tube transition for `Papers.arxiv_2211_14595.errorTubeState`. -/
@[simp, grind =]
lemma errorTubeState_succ {nx nw : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : ℕ → Fin nw → ℝ) (i : ℕ) :
    errorTubeState Acl D w (i + 1) = Acl *ᵥ errorTubeState Acl D w i + D *ᵥ w i := rfl

/-- Linearized affine plant rollout
`x (k + 1) = A *ᵥ x k + B *ᵥ u k + δ + D *ᵥ w k` initialized at `x 0 = x0`. -/
def linearAffineRollout {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (δ : Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) : ℕ → Fin nx → ℝ :=
  nonlinearPlantRollout (fun x v ↦ A *ᵥ x + B *ᵥ v + δ) D x0 u w

/-- Definitional equality for `Papers.arxiv_2211_14595.linearAffineRollout`. -/
theorem linearAffineRollout_def {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (δ : Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) :
    linearAffineRollout A B D δ x0 u w =
      nonlinearPlantRollout (fun x v ↦ A *ᵥ x + B *ᵥ v + δ) D x0 u w := rfl

/-- At step `0`, `Papers.arxiv_2211_14595.linearAffineRollout` equals `x0`. -/
@[simp, grind =]
lemma linearAffineRollout_zero {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (δ : Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) :
    linearAffineRollout A B D δ x0 u w 0 = x0 := rfl

/-- One-step affine transition for `Papers.arxiv_2211_14595.linearAffineRollout`. -/
@[simp, grind =]
lemma linearAffineRollout_succ {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (δ : Fin nx → ℝ)
    (x0 : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) (k : ℕ) :
    linearAffineRollout A B D δ x0 u w (k + 1) =
      A *ᵥ linearAffineRollout A B D δ x0 u w k + B *ᵥ u k + δ + D *ᵥ w k := rfl

/-- **Tube state-error recombination**: when `Acl = A + B * K` and
`u j = K *ᵥ errorTubeState Acl D w j + v j`, the nominal plus error tube state equals
`Papers.arxiv_2211_14595.linearAffineRollout A B D δ xk u w i` at every step `i`. -/
theorem tube_state_add_error_eq {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} (hAcl : Acl = A + B * K)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ)
    {u : ℕ → Fin nu → ℝ} (hu : ∀ j, u j = K *ᵥ errorTubeState Acl D w j + v j) (i : ℕ) :
    nominalTubeState A B δ xk v i + errorTubeState Acl D w i =
      linearAffineRollout A B D δ xk u w i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [nominalTubeState_succ, errorTubeState_succ, linearAffineRollout_succ, ← ih,
      hu i, hAcl, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      ← Matrix.mulVec_mulVec]
    abel

/-- Lower-triangular state disturbance convolution matrix `D_x` over horizon `N`, with
`(i, m)`-block `(Acl ^ (i - 1 - m)) * D` for `m < i` and `0` otherwise. -/
def disturbanceStateConvMatrix {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ) :
    Matrix (Fin (N + 1) × Fin nx) (Fin N × Fin nw) ℝ :=
  Matrix.of fun p q ↦
    if q.1.1 < p.1.1 then ((Acl ^ (p.1.1 - 1 - q.1.1)) * D) p.2 q.2 else 0

/-- Definitional equality for `Papers.arxiv_2211_14595.disturbanceStateConvMatrix`. -/
theorem disturbanceStateConvMatrix_def {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ) :
    disturbanceStateConvMatrix N Acl D =
      Matrix.of fun p q ↦
        if q.1.1 < p.1.1 then ((Acl ^ (p.1.1 - 1 - q.1.1)) * D) p.2 q.2 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.disturbanceStateConvMatrix`. -/
@[simp, grind =]
lemma disturbanceStateConvMatrix_apply {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (p : Fin (N + 1) × Fin nx) (q : Fin N × Fin nw) :
    disturbanceStateConvMatrix N Acl D p q =
      if q.1.1 < p.1.1 then ((Acl ^ (p.1.1 - 1 - q.1.1)) * D) p.2 q.2 else 0 := rfl

/-- Block-row extractor `[D_x]_i` for step `i : Fin (N + 1)`. -/
def disturbanceStateConvBlock {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (i : Fin (N + 1)) : Matrix (Fin nx) (Fin N × Fin nw) ℝ :=
  Matrix.of fun r q ↦ disturbanceStateConvMatrix N Acl D (i, r) q

/-- Definitional equality for `Papers.arxiv_2211_14595.disturbanceStateConvBlock`. -/
theorem disturbanceStateConvBlock_def {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (i : Fin (N + 1)) :
    disturbanceStateConvBlock N Acl D i =
      Matrix.of fun r q ↦ disturbanceStateConvMatrix N Acl D (i, r) q := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.disturbanceStateConvBlock`. -/
@[simp, grind =]
lemma disturbanceStateConvBlock_apply {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (i : Fin (N + 1)) (r : Fin nx) (q : Fin N × Fin nw) :
    disturbanceStateConvBlock N Acl D i r q =
      if q.1.1 < i.1 then ((Acl ^ (i.1 - 1 - q.1.1)) * D) r q.2 else 0 := rfl

/-- Block-row multiplication identity for `Papers.arxiv_2211_14595.disturbanceStateConvMatrix`. -/
@[simp, grind =]
lemma disturbanceStateConvMatrix_mulVec_apply {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (ξ : Fin N × Fin nw → ℝ) (i : Fin (N + 1)) (r : Fin nx) :
    (disturbanceStateConvMatrix N Acl D *ᵥ ξ) (i, r) =
      (disturbanceStateConvBlock N Acl D i *ᵥ ξ) r := rfl

/-- Lower-triangular feedback-input disturbance convolution matrix
`D_u = diag(K, ..., K) * D_x` over horizon `N`. -/
def disturbanceInputConvMatrix {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin (N + 1) × Fin nu) (Fin N × Fin nw) ℝ :=
  Matrix.blockDiagRepeat (κ := Fin (N + 1)) K * disturbanceStateConvMatrix N Acl D

/-- Definitional equality for `Papers.arxiv_2211_14595.disturbanceInputConvMatrix`. -/
theorem disturbanceInputConvMatrix_def {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) :
    disturbanceInputConvMatrix N Acl D K =
      Matrix.blockDiagRepeat (κ := Fin (N + 1)) K * disturbanceStateConvMatrix N Acl D := rfl

/-- Block-row extractor `[D_u]_i = K * [D_x]_i` for step `i : Fin (N + 1)`. -/
def disturbanceInputConvBlock {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (i : Fin (N + 1)) :
    Matrix (Fin nu) (Fin N × Fin nw) ℝ :=
  K * disturbanceStateConvBlock N Acl D i

/-- Definitional equality for `Papers.arxiv_2211_14595.disturbanceInputConvBlock`. -/
theorem disturbanceInputConvBlock_def {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (i : Fin (N + 1)) :
    disturbanceInputConvBlock N Acl D K i = K * disturbanceStateConvBlock N Acl D i := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.disturbanceInputConvBlock`. -/
@[simp, grind =]
lemma disturbanceInputConvBlock_apply {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (i : Fin (N + 1)) (r : Fin nu) (q : Fin N × Fin nw) :
    disturbanceInputConvBlock N Acl D K i r q =
      if q.1.1 < i.1 then (K * (Acl ^ (i.1 - 1 - q.1.1)) * D) r q.2 else 0 := by
  rw [disturbanceInputConvBlock_def, Matrix.mul_apply]
  by_cases h : q.1.1 < i.1
  · simp only [disturbanceStateConvBlock_apply, h, ↓reduceIte]
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc]
  · simp [h]

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.disturbanceInputConvMatrix`. -/
@[simp, grind =]
lemma disturbanceInputConvMatrix_apply {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (p : Fin (N + 1) × Fin nu) (q : Fin N × Fin nw) :
    disturbanceInputConvMatrix N Acl D K p q =
      if q.1.1 < p.1.1 then (K * (Acl ^ (p.1.1 - 1 - q.1.1)) * D) p.2 q.2 else 0 := by
  rw [disturbanceInputConvMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagRepeat_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp only [↓reduceIte]
    exact disturbanceInputConvBlock_apply N Acl D K p.1 p.2 q
  · intro i' _ hi'
    simp [Ne.symm hi']
  · intro hp
    exact False.elim (hp (Finset.mem_univ p.1))

/-- Block-row multiplication identity for `Papers.arxiv_2211_14595.disturbanceInputConvMatrix`. -/
@[simp, grind =]
lemma disturbanceInputConvMatrix_mulVec_apply {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (ξ : Fin N × Fin nw → ℝ)
    (i : Fin (N + 1)) (r : Fin nu) :
    (disturbanceInputConvMatrix N Acl D K *ᵥ ξ) (i, r) =
      (disturbanceInputConvBlock N Acl D K i *ᵥ ξ) r := by
  rw [disturbanceInputConvMatrix_def, ← Matrix.mulVec_mulVec]
  have hstack :
      disturbanceStateConvMatrix N Acl D *ᵥ ξ =
        Matrix.stackVec (fun i' : Fin (N + 1) ↦ disturbanceStateConvBlock N Acl D i' *ᵥ ξ) := by
    ext ⟨i', s⟩
    rfl
  rw [hstack, Matrix.blockDiagRepeat_mulVec_stackVec, Matrix.stackVec_apply,
    Matrix.mulVec_mulVec, disturbanceInputConvBlock_def]

/-- **State error convolution identity**: for every step `i ≤ N`, the tube error state
`Papers.arxiv_2211_14595.errorTubeState Acl D w i` equals `[D_x]_i *ᵥ stackVec (w 0, ..., w (N -
1))`. -/
theorem errorTubeState_eq_disturbanceStateConvBlock_mulVec {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : ℕ → Fin nw → ℝ) {i : ℕ} (hi : i ≤ N) :
    errorTubeState Acl D w i =
      disturbanceStateConvBlock N Acl D ⟨i, Nat.lt_succ_of_le hi⟩ *ᵥ
        Matrix.stackVec (fun m : Fin N ↦ w m.1) := by
  let ξ : Fin N × Fin nw → ℝ := Matrix.stackVec (fun m : Fin N ↦ w m.1)
  change errorTubeState Acl D w i =
    disturbanceStateConvBlock N Acl D ⟨i, Nat.lt_succ_of_le hi⟩ *ᵥ ξ
  induction i with
  | zero =>
    ext r
    simp [Matrix.mulVec, dotProduct]
  | succ i ih =>
    have hi' : i ≤ N := Nat.le_of_succ_le hi
    rw [errorTubeState_succ, ih hi', Matrix.mulVec_mulVec]
    ext r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    let m₀ : Fin N := ⟨i, hi⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hm₀_lhs :
        (∑ c : Fin nw,
          (Acl * disturbanceStateConvBlock N Acl D ⟨i, Nat.lt_succ_of_le hi'⟩) r (m₀, c) *
            ξ (m₀, c)) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Matrix.mul_apply, m₀]
    rw [hm₀_lhs, zero_add]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hm₀_rhs :
        (∑ c : Fin nw,
          disturbanceStateConvBlock N Acl D ⟨i + 1, Nat.lt_succ_of_le hi⟩ r (m₀, c) *
            ξ (m₀, c)) =
          ∑ c : Fin nw, D r c * w i c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hlt : m₀.1 < i + 1 := Nat.lt_succ_self i
      simp [hlt, ξ, m₀]
    rw [hm₀_rhs, add_comm]
    refine congrArg (∑ c : Fin nw, D r c * w i c + ·) ?_
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
    refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * ξ (m, c)) ?_
    by_cases hlt : m.1 < i
    · have hlt' : m.1 < i + 1 := Nat.lt_succ_of_lt hlt
      have hexp : i + 1 - 1 - m.1 = i - 1 - m.1 + 1 := by omega
      rw [disturbanceStateConvBlock_apply]
      simp only [hlt', ↓reduceIte, hexp, pow_succ', Matrix.mul_assoc]
      simp [Matrix.mul_apply, hlt]
    · have hlt' : ¬ (m.1 < i + 1) := by omega
      simp [Matrix.mul_apply, hlt, hlt']

/-- **Feedback error convolution identity**: for every step `i ≤ N`, the tube feedback term
`K *ᵥ errorTubeState Acl D w i` equals `[D_u]_i *ᵥ stackVec (w 0, ..., w (N - 1))`. -/
theorem feedbackError_eq_disturbanceInputConvBlock_mulVec {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (w : ℕ → Fin nw → ℝ) {i : ℕ} (hi : i ≤ N) :
    K *ᵥ errorTubeState Acl D w i =
      disturbanceInputConvBlock N Acl D K ⟨i, Nat.lt_succ_of_le hi⟩ *ᵥ
        Matrix.stackVec (fun m : Fin N ↦ w m.1) := by
  rw [errorTubeState_eq_disturbanceStateConvBlock_mulVec N Acl D w hi,
    Matrix.mulVec_mulVec, disturbanceInputConvBlock_def]

/-- **Stacked state error convolution identity**: stacking `Papers.arxiv_2211_14595.errorTubeState
Acl D w i`
across `i : Fin (N + 1)` equals `D_x *ᵥ stackVec (w 0, ..., w (N - 1))`. -/
theorem stackVec_errorTubeState_eq_disturbanceStateConvMatrix_mulVec {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : ℕ → Fin nw → ℝ) :
    Matrix.stackVec (fun i : Fin (N + 1) ↦ errorTubeState Acl D w i.1) =
      disturbanceStateConvMatrix N Acl D *ᵥ Matrix.stackVec (fun m : Fin N ↦ w m.1) := by
  ext ⟨i, r⟩
  rw [Matrix.stackVec_apply, disturbanceStateConvMatrix_mulVec_apply,
    errorTubeState_eq_disturbanceStateConvBlock_mulVec N Acl D w (Nat.le_of_lt_succ i.2)]

/-- **Stacked feedback error convolution identity**: stacking `K *ᵥ errorTubeState Acl D w i`
across `i : Fin (N + 1)` equals `D_u *ᵥ stackVec (w 0, ..., w (N - 1))`. -/
theorem stackVec_feedbackError_eq_disturbanceInputConvMatrix_mulVec {nx nu nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (w : ℕ → Fin nw → ℝ) :
    Matrix.stackVec (fun i : Fin (N + 1) ↦ K *ᵥ errorTubeState Acl D w i.1) =
      disturbanceInputConvMatrix N Acl D K *ᵥ Matrix.stackVec (fun m : Fin N ↦ w m.1) := by
  ext ⟨i, r⟩
  rw [Matrix.stackVec_apply, disturbanceInputConvMatrix_mulVec_apply,
    feedbackError_eq_disturbanceInputConvBlock_mulVec N Acl D K w (Nat.le_of_lt_succ i.2)]

end TubeSplitting

end Papers.arxiv_2211_14595
