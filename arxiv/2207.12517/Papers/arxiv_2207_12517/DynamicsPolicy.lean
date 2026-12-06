module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli and John Lygeros,
   "Scenario-based Stochastic MPC for systems with uncertain dynamics",
   arXiv:2207.12517 (v1), https://arxiv.org/abs/2207.12517. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Uncertain LTI Prediction Operators and Disturbance-Affine Policies

This module formalizes the discrete-time linear time-invariant (LTI) dynamics with additive
disturbances, stacked finite-horizon prediction operators, causal and disturbance-affine feedback
policies, and policy-space dimension formulas from Section II and Section IV-C of Francesco
Micheli and John Lygeros, *Scenario-based Stochastic MPC for systems with uncertain dynamics*
(`arXiv:2207.12517v1`).

## Main declarations

- `Papers.arxiv_2207_12517.ltiDisturbanceStep`,
  `Papers.arxiv_2207_12517.ltiDisturbanceRollout`,
  `Papers.arxiv_2207_12517.reconstructDisturbance`,
  `Papers.arxiv_2207_12517.IsRealizableDynamics`.
- `Papers.arxiv_2207_12517.horizonRolloutState`,
  `Papers.arxiv_2207_12517.predFBlock`,
  `Papers.arxiv_2207_12517.predGBlock`,
  `Papers.arxiv_2207_12517.predHBlock`,
  `Papers.arxiv_2207_12517.predF`,
  `Papers.arxiv_2207_12517.predG`,
  `Papers.arxiv_2207_12517.predH`,
  `Papers.arxiv_2207_12517.horizonRolloutState_eq_predF_add_predG_add_predH`.
- `Papers.arxiv_2207_12517.IsCausalPolicy`,
  `Papers.arxiv_2207_12517.DisturbanceAffinePolicy`,
  `Papers.arxiv_2207_12517.finrank_disturbanceAffinePolicy`,
  `Papers.arxiv_2207_12517.subdiagPolicySubmodule`,
  `Papers.arxiv_2207_12517.finrank_subdiagPolicySubmodule`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section II, and
  `\label{eq:dynamics_flip}`: `ltiDisturbanceStep`, `ltiDisturbanceRollout`,
  `reconstructDisturbance`, `IsRealizableDynamics`.
- Section II, `\label{eq:MPC_problem_1}` and stacked prediction operators $\mathbf{F},
  \mathbf{G}, \mathbf{H}$: `horizonRolloutState`, `predFBlock`, `predGBlock`,
  `predHBlock`, `predF`, `predG`, `predH`, `horizonRolloutState_eq_predF_add_predG_add_predH`.
- Section II, `\label{eq:AffinePolicy}` and Section IV-C dimension formulas:
  `IsCausalPolicy`, `DisturbanceAffinePolicy`, `finrank_disturbanceAffinePolicy`,
  `subdiagPolicySubmodule`, `finrank_subdiagPolicySubmodule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open Dynamics Matrix

/-! ### 1. Discrete-time LTI dynamics with additive disturbance and disturbance reconstruction -/

section LTIDisturbanceDynamics
variable {Θ : Type*} {n m : ℕ}

/-- One-step LTI state transition with additive disturbance: $x^+ = A x + B u + \eta$. -/
def ltiDisturbanceStep (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (η : Fin n → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u + η

/-- Curried definitional identity for `Papers.arxiv_2207_12517.ltiDisturbanceStep`. -/
theorem ltiDisturbanceStep_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ltiDisturbanceStep A B = fun x u η ↦ A *ᵥ x + B *ᵥ u + η := rfl

@[simp, grind =] lemma ltiDisturbanceStep_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (η : Fin n → ℝ) :
    ltiDisturbanceStep A B x u η = A *ᵥ x + B *ᵥ u + η := rfl

/-- Infinite-horizon rollout of $x_{k+1} = A x_k + B u_k + \eta_k$ from $x_0 \in \mathbb{R}^n$. -/
def ltiDisturbanceRollout (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (η : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ :=
  stateRollout (fun k x v ↦ ltiDisturbanceStep A B x v (η k)) x₀ u

/-- Definitional bridge from `Papers.arxiv_2207_12517.ltiDisturbanceRollout` to
`Papers.arxiv_2207_12517.stateRollout`. -/
theorem ltiDisturbanceRollout_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (η : ℕ → Fin n → ℝ) :
    ltiDisturbanceRollout A B x₀ u η =
      stateRollout (fun k x v ↦ ltiDisturbanceStep A B x v (η k)) x₀ u := rfl

@[simp, grind =] lemma ltiDisturbanceRollout_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (η : ℕ → Fin n → ℝ) :
    ltiDisturbanceRollout A B x₀ u η 0 = x₀ := by
  rw [ltiDisturbanceRollout_def, stateRollout_zero]
@[simp, grind =] lemma ltiDisturbanceRollout_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (η : ℕ → Fin n → ℝ)
    (k : ℕ) : ltiDisturbanceRollout A B x₀ u η (k + 1) =
      ltiDisturbanceStep A B (ltiDisturbanceRollout A B x₀ u η k) (u k) (η k) := by
  rw [ltiDisturbanceRollout_def, stateRollout_succ]

/-- **Strict causality** of `Papers.arxiv_2207_12517.ltiDisturbanceRollout`: step $k$ depends only
on $t < k$. -/
theorem ltiDisturbanceRollout_congr {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {x₀ : Fin n → ℝ} {u₁ u₂ : ℕ → Fin m → ℝ}
    {η₁ η₂ : ℕ → Fin n → ℝ} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) (hη : ∀ t < k, η₁ t = η₂ t) :
    ltiDisturbanceRollout A B x₀ u₁ η₁ k = ltiDisturbanceRollout A B x₀ u₂ η₂ k := by
  rw [ltiDisturbanceRollout_def, ltiDisturbanceRollout_def]
  exact stateRollout_congr (fun t ht ↦ by funext x v; rw [hη t ht]) hu

/-- **Time-shift property** of `Papers.arxiv_2207_12517.ltiDisturbanceRollout` at step $\tau + k$.
-/
theorem ltiDisturbanceRollout_add (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (η : ℕ → Fin n → ℝ) (τ k : ℕ) :
    ltiDisturbanceRollout A B x₀ u η (τ + k) =
      ltiDisturbanceRollout A B (ltiDisturbanceRollout A B x₀ u η τ)
        (fun j ↦ u (τ + j)) (fun j ↦ η (τ + j)) k := by
  simp only [ltiDisturbanceRollout_def]; exact stateRollout_add _ x₀ u τ k

/-- Under $\eta = 0$, `ltiDisturbanceRollout` recovers `Matrix.controlTrajectory`. -/
theorem ltiDisturbanceRollout_zero_disturbance (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ltiDisturbanceRollout A B x₀ u 0 = Matrix.controlTrajectory A B x₀ u := by
  rw [ltiDisturbanceRollout_def]
  simpa [ltiDisturbanceStep_apply] using stateRollout_linear_eq_controlTrajectory A B x₀ u

/-- Discrete-time variation-of-constants formula for
`Papers.arxiv_2207_12517.ltiDisturbanceRollout`. -/
theorem ltiDisturbanceRollout_eq_pow_add_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (η : ℕ → Fin n → ℝ) (N : ℕ) :
    ltiDisturbanceRollout A B x₀ u η N =
      (A ^ N) *ᵥ x₀ + ∑ j ∈ Finset.range N, ((A ^ (N - 1 - j)) * B) *ᵥ u j +
        ∑ j ∈ Finset.range N, (A ^ (N - 1 - j)) *ᵥ η j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ltiDisturbanceRollout_succ, ltiDisturbanceStep_apply, ih, mulVec_add, mulVec_add,
      mulVec_mulVec, ← pow_succ', Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, one_mulVec,
      show A *ᵥ ∑ j ∈ Finset.range N, ((A ^ (N - 1 - j)) * B) *ᵥ u j =
        ∑ j ∈ Finset.range N, A *ᵥ (((A ^ (N - 1 - j)) * B) *ᵥ u j) from map_sum A.mulVecLin _ _,
      show A *ᵥ ∑ j ∈ Finset.range N, (A ^ (N - 1 - j)) *ᵥ η j =
        ∑ j ∈ Finset.range N, A *ᵥ ((A ^ (N - 1 - j)) *ᵥ η j) from map_sum A.mulVecLin _ _]
    have hsumU : ∑ j ∈ Finset.range N, A *ᵥ (((A ^ (N - 1 - j)) * B) *ᵥ u j) =
        ∑ j ∈ Finset.range N, ((A ^ (N - j)) * B) *ᵥ u j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show N - j = N - 1 - j + 1 by omega]
    have hsumH : ∑ j ∈ Finset.range N, A *ᵥ ((A ^ (N - 1 - j)) *ᵥ η j) =
        ∑ j ∈ Finset.range N, (A ^ (N - j)) *ᵥ η j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [mulVec_mulVec, ← pow_succ', show N - j = N - 1 - j + 1 by omega]
    rw [hsumU, hsumH]; abel

/-- One-step disturbance reconstruction $\eta_k = x_{k+1} - (A x_k + B u_k)$. -/
def reconstructDisturbance (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x xNext : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ := xNext - (A *ᵥ x + B *ᵥ u)

/-- Curried definitional identity for `Papers.arxiv_2207_12517.reconstructDisturbance`. -/
theorem reconstructDisturbance_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    reconstructDisturbance A B = fun x xNext u ↦ xNext - (A *ᵥ x + B *ᵥ u) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2207_12517.reconstructDisturbance`. -/
theorem reconstructDisturbance_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x xNext : Fin n → ℝ) (u : Fin m → ℝ) :
    reconstructDisturbance A B x xNext u = xNext - (A *ᵥ x + B *ᵥ u) := rfl

@[simp, grind =] lemma reconstructDisturbance_add_step (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (η : Fin n → ℝ) :
    reconstructDisturbance A B x (A *ᵥ x + B *ᵥ u + η) u = η := by
  rw [reconstructDisturbance_apply, add_sub_cancel_left]
/-- Reconstructing the disturbance from `ltiDisturbanceStep A B x u η` recovers `η`. -/
@[grind =] theorem reconstructDisturbance_ltiDisturbanceStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (η : Fin n → ℝ) :
    reconstructDisturbance A B x (ltiDisturbanceStep A B x u η) u = η := by simp
@[simp, grind =] lemma add_reconstructDisturbance (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x xNext : Fin n → ℝ) (u : Fin m → ℝ) :
    A *ᵥ x + B *ᵥ u + reconstructDisturbance A B x xNext u = xNext := by
  rw [reconstructDisturbance_apply, add_sub_cancel]
/-- Stepping from `x` with `u` and `reconstructDisturbance A B x xNext u` recovers `xNext`. -/
@[grind =] theorem ltiDisturbanceStep_reconstructDisturbance (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x xNext : Fin n → ℝ) (u : Fin m → ℝ) :
    ltiDisturbanceStep A B x u (reconstructDisturbance A B x xNext u) = xNext := by simp
/-- Along `ltiDisturbanceRollout`, disturbance reconstruction at step $k$ recovers $\eta_k$. -/
@[grind =] theorem reconstructDisturbance_ltiDisturbanceRollout (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (η : ℕ → Fin n → ℝ) (k : ℕ) :
    reconstructDisturbance A B (ltiDisturbanceRollout A B x₀ u η k)
      (ltiDisturbanceRollout A B x₀ u η (k + 1)) (u k) = η k := by simp

/-- Realizability of $(\bar{A}, \bar{B})$ within $(A(\vartheta), B(\vartheta))$ over
$\Theta_{\mathrm{supp}} \subseteq \Theta$. -/
def IsRealizableDynamics (Θ_supp : Set Θ) (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ θbar ∈ Θ_supp, Abar = A θbar ∧ Bbar = B θbar

/-- Definitional proposition for `Papers.arxiv_2207_12517.IsRealizableDynamics`. -/
theorem isRealizableDynamics_def (Θ_supp : Set Θ) (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) :
    IsRealizableDynamics Θ_supp A B Abar Bbar =
      (∃ θbar ∈ Θ_supp, Abar = A θbar ∧ Bbar = B θbar) := rfl
@[simp, grind =] lemma isRealizableDynamics_iff {Θ_supp : Set Θ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {Abar : Matrix (Fin n) (Fin n) ℝ} {Bbar : Matrix (Fin n) (Fin m) ℝ} :
    IsRealizableDynamics Θ_supp A B Abar Bbar ↔
      ∃ θbar ∈ Θ_supp, Abar = A θbar ∧ Bbar = B θbar := Iff.rfl
/-- Any $\bar{\vartheta} \in \Theta_{\mathrm{supp}}$ witnesses realizability of
$(A(\bar{\vartheta}), B(\bar{\vartheta}))$. -/
theorem IsRealizableDynamics.of_mem {Θ_supp : Set Θ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} {θbar : Θ} (hθ : θbar ∈ Θ_supp) :
    IsRealizableDynamics Θ_supp A B (A θbar) (B θbar) := ⟨θbar, hθ, rfl, rfl⟩

end LTIDisturbanceDynamics

/-! ### 2. Stacked $T$-step prediction operators $\mathbf{F}, \mathbf{G}, \mathbf{H}$ -/

section PredictionOperators
variable {n m T : ℕ}

/-- Stacked $T$-step predicted state trajectory $\boldsymbol{x}_+ = (x_{\tau+1}, \dots, x_{\tau+T})
\in (\mathbb{R}^n)^T$ starting from $x_\tau \in \mathbb{R}^n$. -/
def horizonRolloutState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) (η : Fin T → Fin n → ℝ) (k : Fin T) : Fin n → ℝ :=
  ltiDisturbanceRollout A B x_τ (fun t ↦ if ht : t < T then u ⟨t, ht⟩ else 0)
    (fun t ↦ if ht : t < T then η ⟨t, ht⟩ else 0) ((k : ℕ) + 1)

/-- Definitional characterization of `Papers.arxiv_2207_12517.horizonRolloutState`. -/
theorem horizonRolloutState_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) (η : Fin T → Fin n → ℝ) :
    horizonRolloutState A B x_τ u η = fun k : Fin T ↦
      ltiDisturbanceRollout A B x_τ (fun t ↦ if ht : t < T then u ⟨t, ht⟩ else 0)
        (fun t ↦ if ht : t < T then η ⟨t, ht⟩ else 0) ((k : ℕ) + 1) := rfl
/-- Pointwise rollout formula for `Papers.arxiv_2207_12517.horizonRolloutState`. -/
theorem horizonRolloutState_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) (η : Fin T → Fin n → ℝ) (k : Fin T) :
    horizonRolloutState A B x_τ u η k =
      ltiDisturbanceRollout A B x_τ (fun t ↦ if ht : t < T then u ⟨t, ht⟩ else 0)
        (fun t ↦ if ht : t < T then η ⟨t, ht⟩ else 0) ((k : ℕ) + 1) := rfl

/-- **Extension independence** of `Papers.arxiv_2207_12517.horizonRolloutState`. -/
theorem horizonRolloutState_eq_ltiDisturbanceRollout (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (u : Fin T → Fin m → ℝ)
    (η : Fin T → Fin n → ℝ) (u_ext : ℕ → Fin m → ℝ) (η_ext : ℕ → Fin n → ℝ)
    (hu : ∀ j : Fin T, u_ext j = u j) (hη : ∀ j : Fin T, η_ext j = η j) (k : Fin T) :
    horizonRolloutState A B x_τ u η k =
      ltiDisturbanceRollout A B x_τ u_ext η_ext ((k : ℕ) + 1) := by
  rw [horizonRolloutState_apply]
  refine ltiDisturbanceRollout_congr (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have htT : t < T := by omega
    simp [htT, hu ⟨t, htT⟩]
  · have htT : t < T := by omega
    simp [htT, hη ⟨t, htT⟩]

/-- **Receding-horizon window identity** connecting step $\tau + k + 1$ to `horizonRolloutState`. -/
theorem horizonRolloutState_shifted_eq_ltiDisturbanceRollout (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (η : ℕ → Fin n → ℝ)
    (τ : ℕ) (k : Fin T) :
    horizonRolloutState A B (ltiDisturbanceRollout A B x₀ u η τ)
      (fun j ↦ u (τ + j)) (fun j ↦ η (τ + j)) k =
      ltiDisturbanceRollout A B x₀ u η (τ + (k : ℕ) + 1) := by
  rw [Nat.add_assoc, ltiDisturbanceRollout_add]
  exact horizonRolloutState_eq_ltiDisturbanceRollout A B _ _ _
    (fun j ↦ u (τ + j)) (fun j ↦ η (τ + j)) (fun _ ↦ rfl) (fun _ ↦ rfl) k

/-- **Causality** of `Papers.arxiv_2207_12517.horizonRolloutState`: entry $k$ depends only on $j
\le k$. -/
theorem horizonRolloutState_congr {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {u₁ u₂ : Fin T → Fin m → ℝ} {η₁ η₂ : Fin T → Fin n → ℝ} {k : Fin T}
    (hu : ∀ j : Fin T, j ≤ k → u₁ j = u₂ j) (hη : ∀ j : Fin T, j ≤ k → η₁ j = η₂ j) :
    horizonRolloutState A B x_τ u₁ η₁ k = horizonRolloutState A B x_τ u₂ η₂ k := by
  rw [horizonRolloutState_apply, horizonRolloutState_apply]
  refine ltiDisturbanceRollout_congr (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have htT : t < T := by omega
    simp only [htT, ↓reduceDIte]; exact hu ⟨t, htT⟩ (Fin.mk_le_of_le_val (by omega))
  · have htT : t < T := by omega
    simp only [htT, ↓reduceDIte]; exact hη ⟨t, htT⟩ (Fin.mk_le_of_le_val (by omega))

@[simp, grind =] lemma horizonRolloutState_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (u : Fin (T + 1) → Fin m → ℝ) (η : Fin (T + 1) → Fin n → ℝ) :
    horizonRolloutState A B x_τ u η 0 = A *ᵥ x_τ + B *ᵥ u 0 + η 0 := by
  rw [horizonRolloutState_apply]; simp
@[simp, grind =] lemma horizonRolloutState_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (u : Fin (T + 1) → Fin m → ℝ) (η : Fin (T + 1) → Fin n → ℝ) (k : Fin T) :
    horizonRolloutState A B x_τ u η k.succ =
      A *ᵥ horizonRolloutState A B x_τ u η k.castSucc + B *ᵥ u k.succ + η k.succ := by
  have hk : (k : ℕ) + 1 < T + 1 := Nat.add_lt_add_right k.isLt 1
  rw [horizonRolloutState_apply, horizonRolloutState_apply]
  simp only [Fin.val_succ, Fin.val_castSucc, ltiDisturbanceRollout_succ, ltiDisturbanceStep_apply,
    hk, ↓reduceDIte]; rfl

/-- Block entry $\mathbf{F}_k = A^{k + 1} \in M_n(\mathbb{R})$ ($k \in \mathrm{Fin}\,T$). -/
def predFBlock (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin T) : Matrix (Fin n) (Fin n) ℝ :=
  A ^ ((k : ℕ) + 1)
/-- Curried definitional identity for `Papers.arxiv_2207_12517.predFBlock`. -/
theorem predFBlock_def (A : Matrix (Fin n) (Fin n) ℝ) :
    predFBlock (T := T) A = fun k : Fin T ↦ A ^ ((k : ℕ) + 1) := rfl
@[simp, grind =] lemma predFBlock_apply (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin T) :
    predFBlock A k = A ^ ((k : ℕ) + 1) := rfl

/-- Block entry $\mathbf{G}_{k, j} \in M_{n \times m}(\mathbb{R})$ of $\mathbf{G}$ ($A^{k - j} B$
for $j \le k$, $0$ for $k < j$). -/
def predGBlock (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k j : Fin T) : Matrix (Fin n) (Fin m) ℝ := if (j : ℕ) ≤ k then (A ^ ((k : ℕ) - j)) * B else 0
/-- Curried definitional identity for `Papers.arxiv_2207_12517.predGBlock`. -/
theorem predGBlock_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    predGBlock (T := T) A B =
      fun k j : Fin T ↦ if (j : ℕ) ≤ k then (A ^ ((k : ℕ) - j)) * B else 0 := rfl
/-- Pointwise evaluation formula for `Papers.arxiv_2207_12517.predGBlock`. -/
theorem predGBlock_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k j : Fin T) : predGBlock A B k j = if (j : ℕ) ≤ k then (A ^ ((k : ℕ) - j)) * B else 0 := rfl
/-- Lower-triangular evaluation of `Papers.arxiv_2207_12517.predGBlock` for $j \le k$. -/
theorem predGBlock_of_le (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {k j : Fin T} (h : j ≤ k) : predGBlock A B k j = (A ^ ((k : ℕ) - j)) * B := by
  have hle : (j : ℕ) ≤ k := h; simp [predGBlock_apply, hle]
@[simp, grind =] lemma predGBlock_self (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin T) : predGBlock A B k k = B := by simp [predGBlock_apply]
@[simp, grind =] lemma predGBlock_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {k j : Fin T} (h : k < j) : predGBlock A B k j = 0 := by
  have hnot : ¬(j : ℕ) ≤ k := not_le_of_gt h; simp [predGBlock_apply, hnot]

/-- Block entry $\mathbf{H}_{k, j} \in M_n(\mathbb{R})$ of $\mathbf{H}$ ($A^{k - j}$ for $j \le k$,
$0$ for $k < j$). -/
def predHBlock (A : Matrix (Fin n) (Fin n) ℝ) (k j : Fin T) : Matrix (Fin n) (Fin n) ℝ :=
  if (j : ℕ) ≤ k then A ^ ((k : ℕ) - j) else 0
/-- Curried definitional identity for `Papers.arxiv_2207_12517.predHBlock`. -/
theorem predHBlock_def (A : Matrix (Fin n) (Fin n) ℝ) :
    predHBlock (T := T) A = fun k j : Fin T ↦ if (j : ℕ) ≤ k then A ^ ((k : ℕ) - j) else 0 := rfl
/-- Pointwise evaluation formula for `Papers.arxiv_2207_12517.predHBlock`. -/
theorem predHBlock_apply (A : Matrix (Fin n) (Fin n) ℝ) (k j : Fin T) :
    predHBlock A k j = if (j : ℕ) ≤ k then A ^ ((k : ℕ) - j) else 0 := rfl
/-- Lower-triangular evaluation of `Papers.arxiv_2207_12517.predHBlock` for $j \le k$. -/
theorem predHBlock_of_le (A : Matrix (Fin n) (Fin n) ℝ) {k j : Fin T} (h : j ≤ k) :
    predHBlock A k j = A ^ ((k : ℕ) - j) := by
  have hle : (j : ℕ) ≤ k := h; simp [predHBlock_apply, hle]
@[simp, grind =] lemma predHBlock_self (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin T) :
    predHBlock A k k = 1 := by simp [predHBlock_apply]
@[simp, grind =] lemma predHBlock_of_lt (A : Matrix (Fin n) (Fin n) ℝ) {k j : Fin T} (h : k < j) :
    predHBlock A k j = 0 := by
  have hnot : ¬(j : ℕ) ≤ k := not_le_of_gt h; simp [predHBlock_apply, hnot]

/-- Stacked unforced state-prediction $\mathbb{R}$-linear operator
$\mathbf{F} : \mathbb{R}^n \toₗ[\mathbb{R}] (\mathbb{R}^n)^T$. -/
def predF (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin n → ℝ) where
  toFun x_τ k := predFBlock A k *ᵥ x_τ
  map_add' x y := by ext k i; simp [mulVec_add]
  map_smul' c x := by ext k i; simp [mulVec_smul]
/-- Underlying function characterization of `Papers.arxiv_2207_12517.predF`. -/
theorem predF_def (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    (predF A T : (Fin n → ℝ) → (Fin T → Fin n → ℝ)) = fun x_τ k ↦ predFBlock A k *ᵥ x_τ := rfl
@[simp, grind =] lemma predF_apply (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) (x_τ : Fin n → ℝ)
    (k : Fin T) : predF A T x_τ k = predFBlock A k *ᵥ x_τ := rfl

/-- Stacked control-to-state prediction $\mathbb{R}$-linear operator
$\mathbf{G} : (\mathbb{R}^m)^T \toₗ[\mathbb{R}] (\mathbb{R}^n)^T$. -/
def predG (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    (Fin T → Fin m → ℝ) →ₗ[ℝ] (Fin T → Fin n → ℝ) where
  toFun u k := ∑ j : Fin T, predGBlock A B k j *ᵥ u j
  map_add' u v := by ext k i; simp [mulVec_add, Finset.sum_add_distrib]
  map_smul' c u := by ext k i; simp [mulVec_smul, Finset.sum_apply, Finset.mul_sum]
/-- Underlying function characterization of `Papers.arxiv_2207_12517.predG`. -/
theorem predG_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    (predG A B T : (Fin T → Fin m → ℝ) → (Fin T → Fin n → ℝ)) =
      fun u k ↦ ∑ j : Fin T, predGBlock A B k j *ᵥ u j := rfl
@[simp, grind =] lemma predG_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℕ) (u : Fin T → Fin m → ℝ) (k : Fin T) :
    predG A B T u k = ∑ j : Fin T, predGBlock A B k j *ᵥ u j := rfl

/-- Causal lower-triangular sum expansion of `Papers.arxiv_2207_12517.predG`. -/
theorem predG_apply_eq_sum_le (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin T → Fin m → ℝ) (k : Fin T) :
    predG A B T u k = ∑ j ∈ Finset.univ.filter (· ≤ k), ((A ^ ((k : ℕ) - j)) * B) *ᵥ u j := by
  rw [predG_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬j ≤ k), predGBlock A B k j *ᵥ u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [predGBlock_of_lt A B (not_le.mp (Finset.mem_filter.mp hj).2), zero_mulVec]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [predGBlock_of_le A B (Finset.mem_filter.mp hj).2]

/-- Stacked disturbance-to-state prediction $\mathbb{R}$-linear operator
$\mathbf{H} : (\mathbb{R}^n)^T \toₗ[\mathbb{R}] (\mathbb{R}^n)^T$. -/
def predH (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin n → ℝ) where
  toFun η k := ∑ j : Fin T, predHBlock A k j *ᵥ η j
  map_add' η₁ η₂ := by ext k i; simp [mulVec_add, Finset.sum_add_distrib]
  map_smul' c η := by ext k i; simp [mulVec_smul, Finset.sum_apply, Finset.mul_sum]
/-- Underlying function characterization of `Papers.arxiv_2207_12517.predH`. -/
theorem predH_def (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    (predH A T : (Fin T → Fin n → ℝ) → (Fin T → Fin n → ℝ)) =
      fun η k ↦ ∑ j : Fin T, predHBlock A k j *ᵥ η j := rfl
@[simp, grind =] lemma predH_apply (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) (η : Fin T → Fin n → ℝ)
    (k : Fin T) : predH A T η k = ∑ j : Fin T, predHBlock A k j *ᵥ η j := rfl

/-- Causal lower-triangular sum expansion of `Papers.arxiv_2207_12517.predH`. -/
theorem predH_apply_eq_sum_le (A : Matrix (Fin n) (Fin n) ℝ)
    (η : Fin T → Fin n → ℝ) (k : Fin T) :
    predH A T η k = ∑ j ∈ Finset.univ.filter (· ≤ k), (A ^ ((k : ℕ) - j)) *ᵥ η j := by
  rw [predH_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬j ≤ k), predHBlock A k j *ᵥ η j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [predHBlock_of_lt A (not_le.mp (Finset.mem_filter.mp hj).2), zero_mulVec]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [predHBlock_of_le A (Finset.mem_filter.mp hj).2]

private lemma sum_range_succ_eq_sum_filter_le {M : Type*} [AddCommMonoid M] (k : Fin T)
    (g : Fin T → M) (g_ext : ℕ → M) (hg : ∀ j : Fin T, g_ext j = g j) :
    ∑ j ∈ Finset.range ((k : ℕ) + 1), g_ext j = ∑ j ∈ Finset.univ.filter (· ≤ k), g j :=
  Finset.sum_bij (fun j hj ↦ ⟨j, by have := Finset.mem_range.mp hj; omega⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.mk_le_of_le_val (by have := Finset.mem_range.mp hj; omega)⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2),
      Fin.ext rfl⟩)
    fun j hj ↦ hg ⟨j, by have := Finset.mem_range.mp hj; omega⟩

/-- **Stacked matrix rollout identity**:
$\mathrm{horizonRolloutState}\,A\,B\,x_\tau\,\boldsymbol{u}\,\boldsymbol{\eta} =
\mathbf{F} x_\tau + \mathbf{G} \boldsymbol{u} + \mathbf{H} \boldsymbol{\eta}$. -/
theorem horizonRolloutState_eq_predF_add_predG_add_predH
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) (η : Fin T → Fin n → ℝ) :
    horizonRolloutState A B x_τ u η = predF A T x_τ + predG A B T u + predH A T η := by
  funext k
  rw [horizonRolloutState_apply, ltiDisturbanceRollout_eq_pow_add_sum, Pi.add_apply, Pi.add_apply,
    predF_apply, predFBlock_apply, predG_apply_eq_sum_le, predH_apply_eq_sum_le]
  congr 1
  · congr 1
    exact sum_range_succ_eq_sum_filter_le k (fun j ↦ ((A ^ ((k : ℕ) - j)) * B) *ᵥ u j) _
      fun j ↦ by simp [j.isLt]
  · exact sum_range_succ_eq_sum_filter_le k (fun j ↦ (A ^ ((k : ℕ) - j)) *ᵥ η j) _
      fun j ↦ by simp [j.isLt]

end PredictionOperators

/-! ### 3. Causal policies, disturbance-affine policies, and state-feedback equivalence -/

section CausalAndDisturbanceAffinePolicies

/-- A finite-horizon policy $\mu : (\mathbb{R}^n)^T \to (\mathbb{R}^m)^T$ is **causal** if for each
$k \in \mathrm{Fin}\,T$, $\mu(\boldsymbol{x}_+)_k$ depends only on $(\boldsymbol{x}_+)_j$ with
$j < k$. -/
def IsCausalPolicy {n m T : ℕ} (μ : (Fin T → Fin n → ℝ) → (Fin T → Fin m → ℝ)) : Prop :=
  ∀ x₁ x₂ : Fin T → Fin n → ℝ, ∀ k : Fin T,
    (∀ j : Fin T, j < k → x₁ j = x₂ j) → μ x₁ k = μ x₂ k

/-- Definitional proposition for `Papers.arxiv_2207_12517.IsCausalPolicy`. -/
theorem isCausalPolicy_def {n m T : ℕ} (μ : (Fin T → Fin n → ℝ) → (Fin T → Fin m → ℝ)) :
    IsCausalPolicy μ = (∀ x₁ x₂ : Fin T → Fin n → ℝ, ∀ k : Fin T,
      (∀ j : Fin T, j < k → x₁ j = x₂ j) → μ x₁ k = μ x₂ k) := rfl
@[simp, grind =] lemma isCausalPolicy_iff {n m T : ℕ}
    {μ : (Fin T → Fin n → ℝ) → (Fin T → Fin m → ℝ)} :
    IsCausalPolicy μ ↔ ∀ x₁ x₂ : Fin T → Fin n → ℝ, ∀ k : Fin T,
      (∀ j : Fin T, j < k → x₁ j = x₂ j) → μ x₁ k = μ x₂ k := Iff.rfl
/-- Every open-loop (constant) control sequence $u_0 \in (\mathbb{R}^m)^T$ is causal. -/
theorem isCausalPolicy_const {n m T : ℕ} (u₀ : Fin T → Fin m → ℝ) :
    IsCausalPolicy (fun _ : Fin T → Fin n → ℝ ↦ u₀) := fun _ _ _ _ ↦ rfl

/-- Disturbance-affine control policy $(\Gamma, \Lambda)$ over horizon $T$ with input dimension $m$
and state/disturbance dimension $n$. -/
@[ext]
structure DisturbanceAffinePolicy (m n T : ℕ) where
  /-- Open-loop control sequence $\Gamma = (\gamma_0, \dots, \gamma_{T-1}) \in (\mathbb{R}^m)^T$. -/
  gamma : Fin T → Fin m → ℝ
  /-- Strictly lower-triangular disturbance-feedback blocks $\lambda_{k, j}$ for $j < k$. -/
  lambda : {p : Fin T × Fin T // p.2 < p.1} → Matrix (Fin m) (Fin n) ℝ

namespace DisturbanceAffinePolicy

section AlgebraicAndNormedStructure
variable {m n T : ℕ}

/-- Canonical equivalence between `DisturbanceAffinePolicy m n T` and its coordinate product. -/
def equivRaw :
    DisturbanceAffinePolicy m n T ≃
      (Fin T → Fin m → ℝ) × ({p : Fin T × Fin T // p.2 < p.1} → Fin m → Fin n → ℝ) where
  toFun π := (π.gamma, fun p r c ↦ π.lambda p r c)
  invFun raw := ⟨raw.1, fun p ↦ Matrix.of (raw.2 p)⟩
  left_inv π := by ext <;> rfl
  right_inv raw := by ext <;> rfl

@[simp, grind =] lemma equivRaw_apply_fst (π : DisturbanceAffinePolicy m n T) :
    (equivRaw π).1 = π.gamma := rfl
@[simp, grind =] lemma equivRaw_apply_snd (π : DisturbanceAffinePolicy m n T)
    (p : {p : Fin T × Fin T // p.2 < p.1}) (r : Fin m) (c : Fin n) :
    (equivRaw π).2 p r c = π.lambda p r c := rfl
@[simp, grind =] lemma equivRaw_symm_gamma
    (raw : (Fin T → Fin m → ℝ) × ({p : Fin T × Fin T // p.2 < p.1} → Fin m → Fin n → ℝ)) :
    (equivRaw.symm raw).gamma = raw.1 := rfl
@[simp, grind =] lemma equivRaw_symm_lambda
    (raw : (Fin T → Fin m → ℝ) × ({p : Fin T × Fin T // p.2 < p.1} → Fin m → Fin n → ℝ))
    (p : {p : Fin T × Fin T // p.2 < p.1}) :
    (equivRaw.symm raw).lambda p = Matrix.of (raw.2 p) := rfl

/-- Zero disturbance-affine policy $(\Gamma, \Lambda) = (0, 0)$. -/
instance instZero : Zero (DisturbanceAffinePolicy m n T) := ⟨⟨0, 0⟩⟩
/-- Pointwise addition of disturbance-affine policies. -/
instance instAdd : Add (DisturbanceAffinePolicy m n T) :=
  ⟨fun π₁ π₂ ↦ ⟨π₁.gamma + π₂.gamma, π₁.lambda + π₂.lambda⟩⟩
/-- Pointwise negation of disturbance-affine policies. -/
instance instNeg : Neg (DisturbanceAffinePolicy m n T) := ⟨fun π ↦ ⟨-π.gamma, -π.lambda⟩⟩
/-- Pointwise subtraction of disturbance-affine policies. -/
instance instSub : Sub (DisturbanceAffinePolicy m n T) :=
  ⟨fun π₁ π₂ ↦ ⟨π₁.gamma - π₂.gamma, π₁.lambda - π₂.lambda⟩⟩
/-- Scalar multiplication on disturbance-affine policies. -/
instance instSMul {α : Type*} [SMul α ℝ] : SMul α (DisturbanceAffinePolicy m n T) :=
  ⟨fun c π ↦ ⟨c • π.gamma, c • π.lambda⟩⟩

@[simp, grind =] lemma zero_gamma : (0 : DisturbanceAffinePolicy m n T).gamma = 0 := rfl
@[simp, grind =] lemma zero_lambda : (0 : DisturbanceAffinePolicy m n T).lambda = 0 := rfl
@[simp, grind =] lemma add_gamma (π₁ π₂ : DisturbanceAffinePolicy m n T) :
    (π₁ + π₂).gamma = π₁.gamma + π₂.gamma := rfl
@[simp, grind =] lemma add_lambda (π₁ π₂ : DisturbanceAffinePolicy m n T) :
    (π₁ + π₂).lambda = π₁.lambda + π₂.lambda := rfl
@[simp, grind =] lemma neg_gamma (π : DisturbanceAffinePolicy m n T) : (-π).gamma = -π.gamma := rfl
@[simp, grind =] lemma neg_lambda (π : DisturbanceAffinePolicy m n T) :
    (-π).lambda = -π.lambda := rfl
@[simp, grind =] lemma sub_gamma (π₁ π₂ : DisturbanceAffinePolicy m n T) :
    (π₁ - π₂).gamma = π₁.gamma - π₂.gamma := rfl
@[simp, grind =] lemma sub_lambda (π₁ π₂ : DisturbanceAffinePolicy m n T) :
    (π₁ - π₂).lambda = π₁.lambda - π₂.lambda := rfl
@[simp, grind =] lemma smul_gamma {α : Type*} [SMul α ℝ] (c : α)
    (π : DisturbanceAffinePolicy m n T) : (c • π).gamma = c • π.gamma := rfl
@[simp, grind =] lemma smul_lambda {α : Type*} [SMul α ℝ] (c : α)
    (π : DisturbanceAffinePolicy m n T) : (c • π).lambda = c • π.lambda := rfl

/-- Canonical additive commutative group structure on `DisturbanceAffinePolicy m n T`. -/
instance instAddCommGroup : AddCommGroup (DisturbanceAffinePolicy m n T) :=
  equivRaw.injective.addCommGroup equivRaw rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Canonical $\mathbb{R}$-module structure on `DisturbanceAffinePolicy m n T`. -/
instance instModule : Module ℝ (DisturbanceAffinePolicy m n T) :=
  Function.Injective.module ℝ { toFun := equivRaw, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    equivRaw.injective (fun _ _ ↦ rfl)

/-- Canonical $\mathbb{R}$-linear equivalence with the coordinate product. -/
def linearEquivRaw :
    DisturbanceAffinePolicy m n T ≃ₗ[ℝ]
      (Fin T → Fin m → ℝ) × ({p : Fin T × Fin T // p.2 < p.1} → Fin m → Fin n → ℝ) where
  __ := equivRaw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma coe_linearEquivRaw :
    (linearEquivRaw : DisturbanceAffinePolicy m n T → _) = equivRaw := rfl
@[simp, grind =] lemma coe_linearEquivRaw_symm :
    (linearEquivRaw.symm : _ → DisturbanceAffinePolicy m n T) = equivRaw.symm := rfl

/-- `DisturbanceAffinePolicy m n T` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensional : FiniteDimensional ℝ (DisturbanceAffinePolicy m n T) :=
  Module.Finite.equiv linearEquivRaw.symm
/-- Canonical normed additive group structure on `DisturbanceAffinePolicy m n T`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (DisturbanceAffinePolicy m n T) :=
  NormedAddCommGroup.induced (DisturbanceAffinePolicy m n T) _ linearEquivRaw
    linearEquivRaw.injective
/-- Canonical normed $\mathbb{R}$-vector space structure on `DisturbanceAffinePolicy m n T`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (DisturbanceAffinePolicy m n T) :=
  NormedSpace.induced ℝ (DisturbanceAffinePolicy m n T) _ linearEquivRaw

/-- Canonical $\mathbb{R}$-linear isometric equivalence with the coordinate product. -/
noncomputable def linearIsometryEquivRaw :
    DisturbanceAffinePolicy m n T ≃ₗᵢ[ℝ]
      (Fin T → Fin m → ℝ) × ({p : Fin T × Fin T // p.2 < p.1} → Fin m → Fin n → ℝ) where
  __ := linearEquivRaw
  norm_map' _ := rfl

/-- Canonical continuous $\mathbb{R}$-linear equivalence with the coordinate product. -/
noncomputable def continuousLinearEquivRaw :
    DisturbanceAffinePolicy m n T ≃L[ℝ]
      (Fin T → Fin m → ℝ) × ({p : Fin T × Fin T // p.2 < p.1} → Fin m → Fin n → ℝ) :=
  linearIsometryEquivRaw.toContinuousLinearEquiv

@[simp, grind =] lemma coe_continuousLinearEquivRaw :
    (continuousLinearEquivRaw : DisturbanceAffinePolicy m n T → _) = equivRaw := rfl
@[simp, grind =] lemma coe_continuousLinearEquivRaw_symm :
    (continuousLinearEquivRaw.symm : _ → DisturbanceAffinePolicy m n T) = equivRaw.symm := rfl

/-- Second-countable topology on `DisturbanceAffinePolicy m n T`. -/
instance instSecondCountableTopology :
    SecondCountableTopology (DisturbanceAffinePolicy m n T) :=
  continuousLinearEquivRaw.toHomeomorph.secondCountableTopology
/-- Canonical Borel measurable space on `DisturbanceAffinePolicy m n T`. -/
noncomputable instance instMeasurableSpace :
    MeasurableSpace (DisturbanceAffinePolicy m n T) := borel (DisturbanceAffinePolicy m n T)
/-- `DisturbanceAffinePolicy m n T` is a `BorelSpace`. -/
instance instBorelSpace : BorelSpace (DisturbanceAffinePolicy m n T) := ⟨rfl⟩

/-- Full $(k, j)$-block $\Lambda_{k, j} \in M_{m \times n}(\mathbb{R})$ of $\pi$ ($0$ for
$k \le j$). -/
def lambdaBlock (π : DisturbanceAffinePolicy m n T) (k j : Fin T) : Matrix (Fin m) (Fin n) ℝ :=
  if h : j < k then π.lambda ⟨(k, j), h⟩ else 0

/-- Definitional formula for `DisturbanceAffinePolicy.lambdaBlock`. -/
theorem lambdaBlock_def (π : DisturbanceAffinePolicy m n T) (k j : Fin T) :
    π.lambdaBlock k j = if h : j < k then π.lambda ⟨(k, j), h⟩ else 0 := rfl
@[simp, grind =] lemma lambdaBlock_of_lt (π : DisturbanceAffinePolicy m n T) {k j : Fin T}
    (h : j < k) : π.lambdaBlock k j = π.lambda ⟨(k, j), h⟩ := by simp [lambdaBlock_def, h]
@[simp, grind =] lemma lambdaBlock_of_le (π : DisturbanceAffinePolicy m n T) {k j : Fin T}
    (h : k ≤ j) : π.lambdaBlock k j = 0 := by simp [lambdaBlock_def, not_lt_of_ge h]
@[simp] lemma zero_lambdaBlock (k j : Fin T) :
    (0 : DisturbanceAffinePolicy m n T).lambdaBlock k j = 0 := by
  rcases lt_or_ge j k with h | h <;> simp [h]
@[simp] lemma add_lambdaBlock (π₁ π₂ : DisturbanceAffinePolicy m n T) (k j : Fin T) :
    (π₁ + π₂).lambdaBlock k j = π₁.lambdaBlock k j + π₂.lambdaBlock k j := by
  rcases lt_or_ge j k with h | h <;> simp [h]
@[simp] lemma smul_lambdaBlock (c : ℝ) (π : DisturbanceAffinePolicy m n T) (k j : Fin T) :
    (c • π).lambdaBlock k j = c • π.lambdaBlock k j := by
  rcases lt_or_ge j k with h | h <;> simp [h]

/-- Stacked linear disturbance-feedback operator
$\Lambda : (\mathbb{R}^n)^T \toₗ[\mathbb{R}] (\mathbb{R}^m)^T$. -/
def evalGain (π : DisturbanceAffinePolicy m n T) :
    (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin T → Fin m → ℝ) where
  toFun η k := ∑ j : Fin T, π.lambdaBlock k j *ᵥ η j
  map_add' η₁ η₂ := by ext k r; simp [mulVec_add, Finset.sum_add_distrib]
  map_smul' c η := by ext k r; simp [mulVec_smul, Finset.sum_apply, Finset.mul_sum]

/-- Underlying function characterization of `DisturbanceAffinePolicy.evalGain`. -/
theorem evalGain_def (π : DisturbanceAffinePolicy m n T) :
    (π.evalGain : (Fin T → Fin n → ℝ) → (Fin T → Fin m → ℝ)) =
      fun η k ↦ ∑ j : Fin T, π.lambdaBlock k j *ᵥ η j := rfl
@[simp, grind =] lemma evalGain_apply (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ)
    (k : Fin T) : π.evalGain η k = ∑ j : Fin T, π.lambdaBlock k j *ᵥ η j := rfl

/-- Strictly causal sum expansion of `DisturbanceAffinePolicy.evalGain` over $j < k$. -/
theorem evalGain_apply_eq_sum_lt (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ)
    (k : Fin T) :
    π.evalGain η k = ∑ j ∈ Finset.univ.filter (· < k), π.lambdaBlock k j *ᵥ η j := by
  rw [evalGain_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬j < k), π.lambdaBlock k j *ᵥ η j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [π.lambdaBlock_of_le (not_lt.mp (Finset.mem_filter.mp hj).2), zero_mulVec]
  rw [hzero, add_zero]

/-- `DisturbanceAffinePolicy.evalGain` defines a strictly causal policy map. -/
theorem isCausalPolicy_evalGain (π : DisturbanceAffinePolicy m n T) :
    IsCausalPolicy π.evalGain := by
  intro η₁ η₂ k hη; rw [evalGain_apply_eq_sum_lt, evalGain_apply_eq_sum_lt]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hη j (Finset.mem_filter.mp hj).2]

/-- At initial prediction index `0`, the strictly causal disturbance gain `evalGain` vanishes. -/
@[grind =] lemma evalGain_zero {T' : ℕ} (π : DisturbanceAffinePolicy m n (T' + 1))
    (η : Fin (T' + 1) → Fin n → ℝ) : π.evalGain η 0 = 0 := by
  rw [evalGain_apply_eq_sum_lt]
  exact Finset.sum_eq_zero fun j hj ↦ (Fin.not_lt_zero j (Finset.mem_filter.mp hj).2).elim
@[simp] lemma zero_evalGain : (0 : DisturbanceAffinePolicy m n T).evalGain = 0 := by
  refine LinearMap.ext fun η ↦ funext fun k ↦ ?_; simp
@[simp] lemma add_evalGain (π₁ π₂ : DisturbanceAffinePolicy m n T) :
    (π₁ + π₂).evalGain = π₁.evalGain + π₂.evalGain := by
  refine LinearMap.ext fun η ↦ funext fun k ↦ ?_; simp [add_mulVec, Finset.sum_add_distrib]
@[simp] lemma smul_evalGain (c : ℝ) (π : DisturbanceAffinePolicy m n T) :
    (c • π).evalGain = c • π.evalGain := by
  refine LinearMap.ext fun η ↦ funext fun k ↦ funext fun r ↦ ?_
  simp [smul_mulVec, Finset.sum_apply, Finset.mul_sum]

/-- Affine control input sequence $\boldsymbol{u} = \Gamma + \Lambda \boldsymbol{\eta}$. -/
def evalControl (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    Fin T → Fin m → ℝ := π.gamma + π.evalGain η

/-- Definitional identity for `DisturbanceAffinePolicy.evalControl`. -/
theorem evalControl_def (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ) :
    π.evalControl η = π.gamma + π.evalGain η := rfl
/-- Pointwise evaluation formula for `DisturbanceAffinePolicy.evalControl`. -/
theorem evalControl_apply (π : DisturbanceAffinePolicy m n T) (η : Fin T → Fin n → ℝ)
    (k : Fin T) : π.evalControl η k = π.gamma k + π.evalGain η k := rfl
/-- Expansion $u_{\tau + k} = \gamma_{\tau + k} + \sum_{j < k} \lambda_{k, j} \eta_{\tau + j}$. -/
theorem evalControl_eq_gamma_add_sum_lt (π : DisturbanceAffinePolicy m n T)
    (η : Fin T → Fin n → ℝ) (k : Fin T) :
    π.evalControl η k =
      π.gamma k + ∑ j ∈ Finset.univ.filter (· < k), π.lambdaBlock k j *ᵥ η j := by
  rw [evalControl_apply, evalGain_apply_eq_sum_lt]
@[simp, grind =] lemma evalControl_zero {T' : ℕ} (π : DisturbanceAffinePolicy m n (T' + 1))
    (η : Fin (T' + 1) → Fin n → ℝ) : π.evalControl η 0 = π.gamma 0 := by
  rw [evalControl_apply, evalGain_zero, add_zero]
/-- `DisturbanceAffinePolicy.evalControl` is causal in the disturbance sequence. -/
theorem isCausalPolicy_evalControl (π : DisturbanceAffinePolicy m n T) :
    IsCausalPolicy π.evalControl := by
  intro η₁ η₂ k hη; rw [evalControl_apply, evalControl_apply, π.isCausalPolicy_evalGain η₁ η₂ k hη]

/-- For fixed $\boldsymbol{\eta}$, evaluating `evalControl` is $\mathbb{R}$-linear in $\pi$. -/
def evalControlLinear (m n T : ℕ) (η : Fin T → Fin n → ℝ) :
    DisturbanceAffinePolicy m n T →ₗ[ℝ] (Fin T → Fin m → ℝ) where
  toFun π := π.evalControl η
  map_add' π₁ π₂ := by
    rw [evalControl_def, evalControl_def, evalControl_def, add_gamma, add_evalGain,
      LinearMap.add_apply]; abel
  map_smul' c π := by
    rw [evalControl_def, evalControl_def, smul_gamma, smul_evalGain, LinearMap.smul_apply,
      RingHom.id_apply, smul_add]
@[simp, grind =] lemma evalControlLinear_apply (η : Fin T → Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) : evalControlLinear m n T η π = π.evalControl η := rfl

end AlgebraicAndNormedStructure

end DisturbanceAffinePolicy

/-! ### Exact policy-space and sub-diagonal policy submodule dimensions -/

section PolicyDimensions

/-- Cardinality of $\{(k, j) \in \mathrm{Fin}\,T \times \mathrm{Fin}\,T \mid j < k\}$ equals
$\frac{(T - 1) T}{2}$. -/
theorem card_strictLowerTriangular (T : ℕ) :
    Fintype.card {p : Fin T × Fin T // p.2 < p.1} = (T - 1) * T / 2 := by
  induction T with
  | zero =>
    have : IsEmpty {p : Fin 0 × Fin 0 // p.2 < p.1} := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ T ih =>
    let e : {p : Fin (T + 1) × Fin (T + 1) // p.2 < p.1} ≃
        {p : Fin T × Fin T // p.2 < p.1} ⊕ Fin T :=
      { toFun := fun ⟨⟨k, j⟩, hjk⟩ ↦
          if hk : (k : ℕ) < T then Sum.inl ⟨(⟨k, hk⟩, ⟨j, Nat.lt_trans hjk hk⟩), hjk⟩
          else Sum.inr ⟨j, by have hjk' : (j : ℕ) < k := hjk; have := k.isLt; omega⟩
        invFun := Sum.elim (fun ⟨⟨k, j⟩, hjk⟩ ↦ ⟨(k.castSucc, j.castSucc), hjk⟩)
          (fun j ↦ ⟨(Fin.last T, j.castSucc), j.isLt⟩)
        left_inv := fun ⟨⟨k, j⟩, hjk⟩ ↦ by
          dsimp only; split_ifs with hk
          · ext <;> rfl
          · have hkT : (k : ℕ) = T := by have := k.isLt; omega
            ext; · exact hkT.symm
            · rfl
        right_inv := fun s ↦ by
          cases s with
          | inl p => rcases p with ⟨⟨k, j⟩, hjk⟩; simp [k.isLt]
          | inr j => simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih, Nat.add_sub_cancel]
    have heven : 2 ∣ (T - 1) * T := by
      rcases T with _ | T'
      · simp
      · rw [Nat.add_sub_cancel]; exact (Nat.even_mul_succ_self T').two_dvd
    obtain ⟨q, hq⟩ := heven
    have h1 : (T - 1) * T / 2 = q := by rw [hq, Nat.mul_div_right _ (by positivity)]
    have h2 : T * (T + 1) = 2 * (q + T) := by
      rcases T with _ | T'
      · simp at hq; omega
      · rw [Nat.add_sub_cancel] at hq; linarith
    rw [h1, h2, Nat.mul_div_right _ (by positivity)]

/-- **Exact dimension of the disturbance-affine policy space**:
$\dim_{\mathbb{R}} \mathrm{DisturbanceAffinePolicy}(m, n, T) = m T + m n \frac{(T - 1) T}{2}$. -/
theorem finrank_disturbanceAffinePolicy (m n T : ℕ) :
    Module.finrank ℝ (DisturbanceAffinePolicy m n T) = m * T + m * n * ((T - 1) * T / 2) := by
  rw [LinearEquiv.finrank_eq DisturbanceAffinePolicy.linearEquivRaw]
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one, card_strictLowerTriangular]
  ring

/-- Submodule of **sub-diagonal disturbance-affine policies** ($\lambda_{k, j} = 0$ for
$j + 1 \ne k$). -/
def subdiagPolicySubmodule (m n T : ℕ) : Submodule ℝ (DisturbanceAffinePolicy m n T) where
  carrier := {π | ∀ p : {p : Fin T × Fin T // p.2 < p.1},
    (p.1.2 : ℕ) + 1 ≠ (p.1.1 : ℕ) → π.lambda p = 0}
  zero_mem' _ _ := rfl
  add_mem' {π₁ π₂} h₁ h₂ p hp := by
    change π₁.lambda p + π₂.lambda p = 0; rw [h₁ p hp, h₂ p hp, add_zero]
  smul_mem' c {π} hπ p hp := by
    change c • π.lambda p = 0; rw [hπ p hp, smul_zero]

@[simp, grind =] lemma mem_subdiagPolicySubmodule_iff {m n T : ℕ}
    {π : DisturbanceAffinePolicy m n T} :
    π ∈ subdiagPolicySubmodule m n T ↔
      ∀ p : {p : Fin T × Fin T // p.2 < p.1},
        (p.1.2 : ℕ) + 1 ≠ (p.1.1 : ℕ) → π.lambda p = 0 := Iff.rfl

/-- Canonical equivalence between $\{p : j < k \mid j + 1 = k\}$ and $\mathrm{Fin}\,(T - 1)$. -/
def subdiagIndexEquiv (T : ℕ) :
    {p : {p : Fin T × Fin T // p.2 < p.1} // (p.1.2 : ℕ) + 1 = (p.1.1 : ℕ)} ≃ Fin (T - 1) where
  toFun q := ⟨q.1.1.2, by have := q.1.1.1.isLt; have := q.2; omega⟩
  invFun i := ⟨⟨(⟨(i : ℕ) + 1, by omega⟩, ⟨i, by omega⟩), Nat.lt_succ_self i⟩, rfl⟩
  left_inv q := by
    rcases q with ⟨⟨⟨k, j⟩, hjk⟩, hsub⟩; ext
    · exact hsub
    · rfl
  right_inv i := by ext; rfl

/-- Explicit $\mathbb{R}$-linear equivalence between `subdiagPolicySubmodule m n T` and
`(Fin T → Fin m → ℝ) × (Fin (T - 1) → Fin m → Fin n → ℝ)`. -/
def subdiagPolicyLinearEquiv (m n T : ℕ) :
    subdiagPolicySubmodule m n T ≃ₗ[ℝ]
      (Fin T → Fin m → ℝ) × (Fin (T - 1) → Fin m → Fin n → ℝ) where
  toFun π := (π.1.gamma, fun i r c ↦ π.1.lambda ((subdiagIndexEquiv T).symm i).1 r c)
  invFun raw :=
    ⟨⟨raw.1, fun p ↦ if hp : (p.1.2 : ℕ) + 1 = (p.1.1 : ℕ) then
      Matrix.of (raw.2 (subdiagIndexEquiv T ⟨p, hp⟩)) else 0⟩, fun p hp ↦ by simp [hp]⟩
  left_inv := fun ⟨π, hπ⟩ ↦ by
    ext p r c; · rfl
    · dsimp only; split_ifs with hp
      · have heq : ((subdiagIndexEquiv T).symm (subdiagIndexEquiv T ⟨p, hp⟩)).1 = p :=
          congrArg Subtype.val ((subdiagIndexEquiv T).symm_apply_apply ⟨p, hp⟩)
        rw [heq]; rfl
      · exact (congrFun (congrFun (hπ p hp) r) c).symm
  right_inv := fun ⟨γ, δ⟩ ↦ by
    ext i r c; · rfl
    · dsimp only
      have hp : (((subdiagIndexEquiv T).symm i).1.1.2 : ℕ) + 1 =
          (((subdiagIndexEquiv T).symm i).1.1.1 : ℕ) := ((subdiagIndexEquiv T).symm i).2
      simp only [hp, ↓reduceDIte]
      rw [(subdiagIndexEquiv T).apply_symm_apply i]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Exact dimension of the sub-diagonal disturbance-affine policy submodule**:
$\dim_{\mathbb{R}} \mathrm{subdiagPolicySubmodule}(m, n, T) = m T + m n (T - 1)$. -/
theorem finrank_subdiagPolicySubmodule (m n T : ℕ) :
    Module.finrank ℝ (subdiagPolicySubmodule m n T) = m * T + m * n * (T - 1) := by
  rw [LinearEquiv.finrank_eq (subdiagPolicyLinearEquiv m n T)]
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
  ring

end PolicyDimensions

end CausalAndDisturbanceAffinePolicies

end Papers.arxiv_2207_12517
