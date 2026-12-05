module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Shenyu Liu, Sonia Martinez,
   Jorge Cortes, "Using data informativity for online stabilization of unknown switched linear
   systems", arXiv:2207.14767, https://arxiv.org/abs/2207.14767. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14767.ModeDetection
public import Papers.arxiv_2207_14767.Timers

import Mathlib.Tactic.Linarith

/-!
# Closed-Loop Switched Feedback Controller

Formalization of the data-driven switched feedback controller (`\label{alg:controller_1}`),
Remark 3.7 (`\label{rem:unsynchronized}`), finite-horizon mode-detection phase duration,
alternating phase schedule properties, trajectory existence under prefix-constant switching, and
a formal counterexample for the online state-reset index from Section 3.3 of Eising, Liu,
Martínez, and Cortés (`arXiv:2207.14767v2`).

## Main declarations

- **Algorithm 2 closed-loop trajectory**: `Papers.arxiv_2207_14767.mdPhaseStart`,
  `Papers.arxiv_2207_14767.IsStabilizationTrigger`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.norm_u_le_of_isMD`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.decay_of_stab_stay`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.stay_stab_of_mode_eq`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.detected_mode_eq`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.md_duration_le_n_add_m_add_one`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.isAlternatingSchedule`,
  `Papers.arxiv_2207_14767.exists_closedLoopTrajectory_of_const`,
  `Papers.arxiv_2207_14767.exists_closedLoopTrajectory_of_prefix_const`,
  `Papers.arxiv_2207_14767.alg2_reset_xt_counterexample`.

## Source correspondence

- Remark 3.7 (`\label{rem:unsynchronized}`):
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.decay_of_stab_stay`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.stay_stab_of_mode_eq`.
- Algorithm 2 (`\label{alg:controller_1}`): `Papers.arxiv_2207_14767.mdPhaseStart`,
  `Papers.arxiv_2207_14767.IsStabilizationTrigger`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory`,
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.md_duration_le_n_add_m_add_one`,
  `Papers.arxiv_2207_14767.exists_closedLoopTrajectory_of_const`,
  `Papers.arxiv_2207_14767.exists_closedLoopTrajectory_of_prefix_const`,
  `Papers.arxiv_2207_14767.alg2_reset_xt_counterexample`.
- Assumption 3 alternating schedule (`\label{ass:detection_after_exercution}`):
  `Papers.arxiv_2207_14767.IsClosedLoopTrajectory.isAlternatingSchedule`.

## Formalization notes

In `arXiv:2207.14767v2`, Algorithm 2 (`\label{alg:controller_1}`) resets
`X^{\mathrm{on}} \gets x(t)` rather than `x(t + 1)` upon a switch trigger, which omits `x(t + 1)`
from the online state buffer (`Papers.arxiv_2207_14767.alg2_reset_xt_counterexample`);
`IsClosedLoopTrajectory` resets the online window starting at `mdPhaseStart isMD (t + 1) = t + 1`
(`x(t + 1)`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2207_14767

/-! ### Closed-Loop Trajectory Model -/

section ClosedLoopTrajectory

/-- Start time of the current phase window up to time `t` associated with `isMD : ℕ → Bool`:
at `0` it is `0`, and at `t + 1` it stays unchanged when `isMD t = true` and `isMD (t + 1) = true`,
otherwise resetting to `t + 1`. -/
def mdPhaseStart (isMD : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if isMD t && isMD (t + 1) then mdPhaseStart isMD t else t + 1

/-- Base case evaluation of `Papers.«arxiv-2207.14767».mdPhaseStart`. -/
@[simp, grind =]
lemma mdPhaseStart_zero (isMD : ℕ → Bool) : mdPhaseStart isMD 0 = 0 := rfl

/-- Step recursion for `Papers.«arxiv-2207.14767».mdPhaseStart`. -/
@[simp, grind =]
lemma mdPhaseStart_succ (isMD : ℕ → Bool) (t : ℕ) :
    mdPhaseStart isMD (t + 1) =
      if isMD t && isMD (t + 1) then mdPhaseStart isMD t else t + 1 := rfl

/-- `Papers.«arxiv-2207.14767».mdPhaseStart isMD t` never exceeds `t`. -/
theorem mdPhaseStart_le (isMD : ℕ → Bool) (t : ℕ) : mdPhaseStart isMD t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mdPhaseStart_succ]
    split_ifs
    · exact ih.trans (Nat.le_succ t)
    · exact le_rfl

/-- Every time index `s` between `mdPhaseStart isMD t` and `t` belongs to the mode-detection phase
whenever `isMD t = true`, and `mdPhaseStart isMD t` is either `0` or preceded by `false`. -/
theorem mdPhaseStart_spec {isMD : ℕ → Bool} {t : ℕ} (ht : isMD t = true) :
    (mdPhaseStart isMD t = 0 ∨
      ∃ t', mdPhaseStart isMD t = t' + 1 ∧ isMD t' = false) ∧
      ∀ s, mdPhaseStart isMD t ≤ s → s ≤ t → isMD s = true := by
  induction t with
  | zero =>
    refine ⟨Or.inl rfl, fun s hs0 hst ↦ ?_⟩
    have hs : s = 0 := by omega
    subst hs
    exact ht
  | succ t ih =>
    rw [mdPhaseStart_succ]
    by_cases ht_prev : isMD t = true
    · simp only [ht_prev, ht, Bool.and_self, ↓reduceIte]
      obtain ⟨hstart, hmem⟩ := ih ht_prev
      refine ⟨hstart, fun s hs1 hs2 ↦ ?_⟩
      rcases eq_or_lt_of_le hs2 with rfl | hs_lt
      · exact ht
      · exact hmem s hs1 (Nat.lt_succ_iff.mp hs_lt)
    · have ht_false : isMD t = false := Bool.eq_false_iff.mpr ht_prev
      simp only [ht_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inr ⟨t, rfl, ht_false⟩, fun s hs1 hs2 ↦ ?_⟩
      have hs : s = t + 1 := by omega
      subst hs
      exact ht

/-- If `t₀` is a mode-detection start time (`isMD t₀ = true` and `t₀ = 0` or
`isMD (t₀ - 1) = false`) and `isMD` remains `true` on `[t₀, t₀ + k]`, then
`mdPhaseStart isMD (t₀ + k) = t₀`. -/
theorem mdPhaseStart_add_eq {isMD : ℕ → Bool} {t₀ k : ℕ} (ht₀ : isMD t₀ = true)
    (hprev : t₀ = 0 ∨ ∃ t', t₀ = t' + 1 ∧ isMD t' = false)
    (hmd : ∀ j ≤ k, isMD (t₀ + j) = true) :
    mdPhaseStart isMD (t₀ + k) = t₀ := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    cases t₀ with
    | zero => exact mdPhaseStart_zero isMD
    | succ t' =>
      rcases hprev with h0 | ⟨s, hs, hfs⟩
      · omega
      · have hst : s = t' := by omega
        subst hst
        simp [hfs]
  | succ k ih =>
    rw [← Nat.add_assoc, mdPhaseStart_succ]
    have h1 : isMD (t₀ + k) = true := hmd k (Nat.le_succ k)
    have h2 : isMD (t₀ + k + 1) = true := hmd (k + 1) le_rfl
    simp [h1, h2, ih fun j hj ↦ hmd j (hj.trans (Nat.le_succ k))]

/-- Stabilization trigger predicate: the quadratic Lyapunov value strictly exceeds the desired decay
fraction `lam * (x t ⬝ᵥ P (σ_ctrl t) *ᵥ x t)`. -/
def IsStabilizationTrigger {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (x : ℕ → Fin n → ℝ) (σ_ctrl : ℕ → Fin p) (t : ℕ) : Prop :=
  lam * (x t ⬝ᵥ P (σ_ctrl t) *ᵥ x t) < x (t + 1) ⬝ᵥ P (σ_ctrl t) *ᵥ x (t + 1)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsStabilizationTrigger`. -/
lemma isStabilizationTrigger_def {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (x : ℕ → Fin n → ℝ) (σ_ctrl : ℕ → Fin p) (t : ℕ) :
    IsStabilizationTrigger P lam x σ_ctrl t =
      (lam * (x t ⬝ᵥ P (σ_ctrl t) *ᵥ x t) < x (t + 1) ⬝ᵥ P (σ_ctrl t) *ᵥ x (t + 1)) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsStabilizationTrigger`. -/
@[simp, grind =]
lemma isStabilizationTrigger_iff {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {x : ℕ → Fin n → ℝ} {σ_ctrl : ℕ → Fin p} {t : ℕ} :
    IsStabilizationTrigger P lam x σ_ctrl t ↔
      lam * (x t ⬝ᵥ P (σ_ctrl t) *ᵥ x t) < x (t + 1) ⬝ᵥ P (σ_ctrl t) *ᵥ x (t + 1) := Iff.rfl

/-- Closed-loop trajectory predicate for the data-driven switched feedback controller: starting from
`x 0 = x₀` in mode detection (`isMD 0 = true`), the plant follows `x (t+1) = A (σ t) x t +
B (σ t) u t`; during mode detection it applies `IsModeDetectionInput` on the reset window from
`mdPhaseStart isMD t` and transitions to stabilization as soon as `matchingModes` becomes a
singleton `{θ}`; during stabilization it applies `u t = K (σ_ctrl t) *ᵥ x t` and re-enters mode
detection iff `IsStabilizationTrigger` fires. -/
def IsClosedLoopTrajectory {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p) : Prop :=
  x 0 = x₀ ∧ isMD 0 = true ∧
    (∀ t : ℕ, x (t + 1) = A (σ t) *ᵥ x t + B (σ t) *ᵥ u t) ∧
    ∀ t : ℕ,
      @ite Prop (isMD t = true) (Classical.propDecidable _)
        (let t₀ := mdPhaseStart isMD t
         let x_win : ℕ → Fin n → ℝ := fun j ↦ x (t₀ + j)
         let u_win : ℕ → Fin m → ℝ := fun j ↦ u (t₀ + j)
         let M := matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1)
         IsModeDetectionInput x_win u_win u_max (t - t₀) ∧
           ((∃ θ : Fin p, M = {θ} ∧ isMD (t + 1) = false ∧ σ_ctrl (t + 1) = θ) ∨
             (1 < M.card ∧ isMD (t + 1) = true)))
        (u t = K (σ_ctrl t) *ᵥ x t ∧
          @ite Prop (IsStabilizationTrigger P lam x σ_ctrl t) (Classical.propDecidable _)
            (isMD (t + 1) = true)
            (isMD (t + 1) = false ∧ σ_ctrl (t + 1) = σ_ctrl t))

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsClosedLoopTrajectory`. -/
lemma isClosedLoopTrajectory_def {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p) :
    IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl =
      (x 0 = x₀ ∧ isMD 0 = true ∧
        (∀ t : ℕ, x (t + 1) = A (σ t) *ᵥ x t + B (σ t) *ᵥ u t) ∧
        ∀ t : ℕ,
          @ite Prop (isMD t = true) (Classical.propDecidable _)
            (let t₀ := mdPhaseStart isMD t
             let x_win : ℕ → Fin n → ℝ := fun j ↦ x (t₀ + j)
             let u_win : ℕ → Fin m → ℝ := fun j ↦ u (t₀ + j)
             let M := matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1)
             IsModeDetectionInput x_win u_win u_max (t - t₀) ∧
               ((∃ θ : Fin p, M = {θ} ∧ isMD (t + 1) = false ∧ σ_ctrl (t + 1) = θ) ∨
                 (1 < M.card ∧ isMD (t + 1) = true)))
            (u t = K (σ_ctrl t) *ᵥ x t ∧
              @ite Prop (IsStabilizationTrigger P lam x σ_ctrl t) (Classical.propDecidable _)
                (isMD (t + 1) = true)
                (isMD (t + 1) = false ∧ σ_ctrl (t + 1) = σ_ctrl t))) := rfl

namespace IsClosedLoopTrajectory

variable {n m p : ℕ} {T : Fin p → ℕ}
  {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
  {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
  {A : Fin p → Matrix (Fin n) (Fin n) ℝ}
  {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
  {K : Fin p → Matrix (Fin m) (Fin n) ℝ}
  {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
  {lam u_max : ℝ} {σ : ℕ → Fin p} {x₀ : Fin n → ℝ}
  {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
  {isMD : ℕ → Bool} {σ_ctrl : ℕ → Fin p}

/-- Extract initial state condition from a closed-loop trajectory. -/
theorem init_state
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl) :
    x 0 = x₀ := h.1

/-- Extract initial mode-detection phase flag from a closed-loop trajectory. -/
theorem init_isMD
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl) :
    isMD 0 = true := h.2.1

/-- Extract state transition equation from a closed-loop trajectory. -/
theorem state_succ
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (t : ℕ) : x (t + 1) = A (σ t) *ᵥ x t + B (σ t) *ᵥ u t := h.2.2.1 t

/-- During any mode-detection step `isMD t = true`, the control input satisfies the Euclidean norm
bound `‖WithLp.toLp 2 (u t)‖ ≤ u_max` whenever `0 ≤ u_max`. -/
theorem norm_u_le_of_isMD
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    {t : ℕ} (ht : isMD t = true) (hu : 0 ≤ u_max) :
    ‖WithLp.toLp 2 (u t)‖ ≤ u_max := by
  have hstep := h.2.2.2 t
  simp only [ht, ↓reduceIte] at hstep
  have hin := hstep.1.norm_le hu
  have hsub : mdPhaseStart isMD t + (t - mdPhaseStart isMD t) = t :=
    Nat.add_sub_of_le (mdPhaseStart_le isMD t)
  simpa [hsub] using hin

/-- During any stabilization step `isMD t = false`, the controller applies state feedback
`u t = K (σ_ctrl t) *ᵥ x t`. -/
theorem u_eq_of_not_isMD
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    {t : ℕ} (ht : isMD t = false) :
    u t = K (σ_ctrl t) *ᵥ x t := by
  have hstep := h.2.2.2 t
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hstep
  exact hstep.1

/-- When the controller remains in stabilization (`isMD t = false` and `isMD (t + 1) = false`), the
stabilizing feedback control keeps the active controller mode fixed (`σ_ctrl (t + 1) = σ_ctrl t`)
and preserves the one-step Lyapunov decay inequality regardless of whether the plant mode switched
without triggering. -/
theorem decay_of_stab_stay
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    {t : ℕ} (ht : isMD t = false) (ht1 : isMD (t + 1) = false) :
    σ_ctrl (t + 1) = σ_ctrl t ∧
      x (t + 1) ⬝ᵥ P (σ_ctrl t) *ᵥ x (t + 1) ≤ lam * (x t ⬝ᵥ P (σ_ctrl t) *ᵥ x t) := by
  have hstep := h.2.2.2 t
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases htrig : IsStabilizationTrigger P lam x σ_ctrl t
  · exfalso
    have htr := hstep.2
    simp only [htrig, ↓reduceIte, ht1, Bool.false_eq_true] at htr
  · have hstay := hstep.2
    simp only [htrig, ↓reduceIte] at hstay
    rw [isStabilizationTrigger_iff, not_lt] at htrig
    exact ⟨hstay.2, htrig⟩

/-- When the controller is in stabilization (`isMD t = false`), the plant mode matches the active
controller mode (`σ t = σ_ctrl t`), and `(K (σ_ctrl t), P (σ_ctrl t))` satisfies the uniform
stabilization inequality on `consistentSystems`, no switch trigger fires (`isMD (t + 1) = false`
and `σ_ctrl (t + 1) = σ_ctrl t`). -/
theorem stay_stab_of_mode_eq
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    {t : ℕ} (ht : isMD t = false) (hmode : σ t = σ_ctrl t)
    (hstab : ∀ A' B',
      (A', B') ∈ consistentSystems (X_plus (σ_ctrl t)) (X_minus (σ_ctrl t)) (U_minus (σ_ctrl t)) →
        (A' + B' * K (σ_ctrl t))ᵀ * P (σ_ctrl t) * (A' + B' * K (σ_ctrl t)) ≤
          lam • P (σ_ctrl t)) :
    ¬ IsStabilizationTrigger P lam x σ_ctrl t ∧
      isMD (t + 1) = false ∧ σ_ctrl (t + 1) = σ_ctrl t := by
  have hdec := uniformStabilization_decay (hstab _ _ (hcons (σ_ctrl t))) (x t)
  have hx1 : x (t + 1) = A (σ_ctrl t) *ᵥ x t + B (σ_ctrl t) *ᵥ (K (σ_ctrl t) *ᵥ x t) := by
    rw [h.state_succ t, h.u_eq_of_not_isMD ht, hmode]
  rw [← hx1] at hdec
  have hnot : ¬ IsStabilizationTrigger P lam x σ_ctrl t :=
    isStabilizationTrigger_iff.not.mpr (not_lt.mpr hdec)
  have hstep := h.2.2.2 t
  simp only [ht, Bool.false_eq_true, ↓reduceIte, hnot] at hstep
  exact ⟨hnot, hstep.2.1, hstep.2.2⟩

/-- At the end step `t` of any mode-detection phase (`isMD t = true` and `isMD (t + 1) = false`),
under initialization consistency and `HasNoMDModeSwitch`, the detected mode `σ_ctrl (t + 1)`
matches the active system mode `σ t` (as well as every mode across the phase). -/
theorem detected_mode_eq
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hnomd : HasNoMDModeSwitch σ isMD)
    {t : ℕ} (ht : isMD t = true) (ht1 : isMD (t + 1) = false) :
    σ_ctrl (t + 1) = σ t := by
  have hstep := h.2.2.2 t
  simp only [ht, ↓reduceIte] at hstep
  rcases hstep.2 with ⟨θ, hM, _, hσ⟩ | ⟨_, htrue⟩
  · have ⟨_, hmem_md⟩ := mdPhaseStart_spec ht
    let t₀ := mdPhaseStart isMD t
    let x_win : ℕ → Fin n → ℝ := fun j ↦ x (t₀ + j)
    let u_win : ℕ → Fin m → ℝ := fun j ↦ u (t₀ + j)
    have hσ_mem : σ t ∈ matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1) := by
      rw [mem_matchingModes_iff, areCompatibleData_iff]
      refine ⟨(A (σ t), B (σ t)), hcons (σ t), ?_⟩
      rw [mem_consistentSystems_online_iff]
      intro k hk
      have hle_t : t₀ + k ≤ t := by
        have hle0 := mdPhaseStart_le isMD t
        omega
      have hσ_eq : σ (t₀ + k) = σ t :=
        (hnomd.const_on_Icc hle_t fun s hs1 hs2 ↦ hmem_md s (by omega) hs2).symm
      rw [← hσ_eq]
      exact h.state_succ (t₀ + k)
    rw [hM, Finset.mem_singleton] at hσ_mem
    exact hσ.trans hσ_mem.symm
  · simp [ht1] at htrue

/-- Every mode-detection step `t` (`isMD t = true`) terminates in stabilization within at most
`n + m + 1` steps from `mdPhaseStart isMD t`: there exists `t₁ ≤ mdPhaseStart isMD t + n + m + 1`
with `t < t₁` and `isMD t₁ = false`. -/
theorem md_duration_le_n_add_m_add_one
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hnomd : HasNoMDModeSwitch σ isMD)
    {t : ℕ} (ht : isMD t = true) :
    ∃ t₁ : ℕ, t < t₁ ∧ t₁ ≤ mdPhaseStart isMD t + (n + m + 1) ∧ isMD t₁ = false := by
  let t₀ := mdPhaseStart isMD t
  obtain ⟨hstart, hmem⟩ := mdPhaseStart_spec ht
  have ht₀_md : isMD t₀ = true := hmem t₀ le_rfl (mdPhaseStart_le isMD t)
  by_contra hno
  push Not at hno
  have hall_range : ∀ k ≤ n + m + 1, isMD (t₀ + k) = true := by
    intro k hk
    by_cases hle : t₀ + k ≤ t
    · exact hmem (t₀ + k) (Nat.le_add_right t₀ k) hle
    · exact Bool.eq_true_of_not_eq_false (hno (t₀ + k) (by omega) (by omega))
  have hall_true : ∀ k ≤ n + m, isMD (t₀ + k) = true := fun k hk ↦ hall_range k (by omega)
  have hnext_true : isMD (t₀ + (n + m) + 1) = true := by
    simpa [Nat.add_assoc] using hall_range (n + m + 1) le_rfl
  let x_win : ℕ → Fin n → ℝ := fun j ↦ x (t₀ + j)
  let u_win : ℕ → Fin m → ℝ := fun j ↦ u (t₀ + j)
  have hconst_σ : ∀ k ≤ n + m, σ (t₀ + k) = σ t₀ := fun k hk ↦
    hnomd.const_on_Icc (Nat.le_add_right t₀ k) fun s hs1 hs2 ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs1
      exact hall_true j (by omega)
  have hstep : ∀ k < n + m + 1, x_win (k + 1) = A (σ t₀) *ᵥ x_win k + B (σ t₀) *ᵥ u_win k := by
    intro k hk
    dsimp [x_win, u_win]
    rw [← Nat.add_assoc, h.state_succ (t₀ + k), hconst_σ k (Nat.lt_succ_iff.mp hk)]
  have hin : ∀ k < n + m + 1, IsModeDetectionInput x_win u_win u_max k := by
    intro k hk
    have hk_le : k ≤ n + m := Nat.lt_succ_iff.mp hk
    have hmd_k : isMD (t₀ + k) = true := hall_true k hk_le
    have hstart_k : mdPhaseStart isMD (t₀ + k) = t₀ :=
      mdPhaseStart_add_eq ht₀_md hstart fun j hj ↦ hall_true j (hj.trans hk_le)
    have hstep_k := h.2.2.2 (t₀ + k)
    simp only [hmd_k, ↓reduceIte] at hstep_k
    simpa [t₀, hstart_k, Nat.add_sub_cancel_left] using hstep_k.1
  have ⟨_, hM⟩ := matchingModes_eq_singleton_at_add_of_prefix hinit2 hcons hstep hin
  have hlast := h.2.2.2 (t₀ + (n + m))
  have hmd_last : isMD (t₀ + (n + m)) = true := hall_true (n + m) le_rfl
  have hstart_last : mdPhaseStart isMD (t₀ + (n + m)) = t₀ :=
    mdPhaseStart_add_eq ht₀_md hstart hall_true
  simp only [hmd_last, ↓reduceIte] at hlast
  rcases hlast.2 with ⟨θ, _, hfalse, _⟩ | ⟨hcard, _⟩
  · simp [hnext_true] at hfalse
  · have hM' :
        matchingModes X_plus X_minus U_minus x_win u_win (t₀ + (n + m) - t₀ + 1) = {σ t₀} := by
      simpa [Nat.add_sub_cancel_left] using hM
    rw [hstart_last] at hcard
    change 1 < (matchingModes X_plus X_minus U_minus x_win u_win
      (t₀ + (n + m) - t₀ + 1)).card at hcard
    rw [hM', Finset.card_singleton] at hcard
    omega

/-- When infinitely many mode-detection phases occur along a closed-loop trajectory satisfying
controllability, pairwise incompatibility, initialization consistency, and `HasNoMDModeSwitch`, the
mode-detection and stabilization start times strictly alternate (`IsAlternatingSchedule t_m t_s`),
recovering `mdStartSet`, `stabStartSet`, and `mdPhaseSet = ⋃ i, [t_m i, t_s i)`. -/
theorem isAlternatingSchedule
    (h : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hnomd : HasNoMDModeSwitch σ isMD)
    (hinf : (mdStartSet isMD).Infinite) :
    ∃ t_m t_s : ℕ → ℕ,
      IsAlternatingSchedule t_m t_s ∧
      mdStartSet isMD = Set.range t_m ∧
      stabStartSet isMD = Set.range t_s ∧
      mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i) := by
  have hex_false : ∀ {t : ℕ}, isMD t = true → ∃ s : ℕ, t < s ∧ isMD s = false := by
    intro t ht
    obtain ⟨s, hts, _, hs⟩ := h.md_duration_le_n_add_m_add_one hinit2 hcons hnomd ht
    exact ⟨s, hts, hs⟩
  have hex_true : ∀ s : ℕ, ∃ r : ℕ, s < r ∧ isMD r = true := by
    intro s
    obtain ⟨r, hr_mem, hsr⟩ := hinf.exists_gt s
    exact ⟨r, hsr, mdStartSet_subset_mdPhaseSet isMD hr_mem⟩
  let nextStab : ℕ → ℕ := fun t ↦
    @dite ℕ (isMD t = true) (Classical.propDecidable _)
      (fun ht ↦ @Nat.find (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) (hex_false ht))
      (fun _ ↦ t + 1)
  let nextMD : ℕ → ℕ := fun s ↦
    @Nat.find (fun r ↦ s < r ∧ isMD r = true) (Classical.decPred _) (hex_true s)
  let t_m : ℕ → ℕ := Nat.rec 0 (fun _ tm ↦ nextMD (nextStab tm))
  let t_s : ℕ → ℕ := fun i ↦ nextStab (t_m i)
  have hm_true : ∀ i : ℕ, isMD (t_m i) = true := by
    rintro (_ | i)
    · exact h.init_isMD
    · exact (@Nat.find_spec (fun r ↦ t_s i < r ∧ isMD r = true)
        (Classical.decPred _) (hex_true (t_s i))).2
  have hts_eq : ∀ i : ℕ,
      t_s i = @Nat.find (fun s ↦ t_m i < s ∧ isMD s = false)
        (Classical.decPred _) (hex_false (hm_true i)) :=
    fun i ↦ dite_eq_left_of_eq_true (eq_true (hm_true i))
  have halt : IsAlternatingSchedule t_m t_s := by
    refine ⟨rfl, fun i ↦ ?_,
      fun i ↦ (@Nat.find_spec (fun r ↦ t_s i < r ∧ isMD r = true)
        (Classical.decPred _) (hex_true (t_s i))).1⟩
    rw [hts_eq i]
    exact (@Nat.find_spec (fun s ↦ t_m i < s ∧ isMD s = false)
      (Classical.decPred _) (hex_false (hm_true i))).1
  have hmd_on : ∀ i t : ℕ, t_m i ≤ t → t < t_s i → isMD t = true := by
    intro i t h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact hm_true i
    · rw [hts_eq i] at h2
      by_contra hnot
      exact @Nat.find_min (fun s ↦ t_m i < s ∧ isMD s = false)
        (Classical.decPred _) (hex_false (hm_true i)) t h2 ⟨hlt, Bool.eq_false_iff.mpr hnot⟩
  have hstab_off : ∀ i t : ℕ, t_s i ≤ t → t < t_m (i + 1) → isMD t = false := by
    intro i t h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [hts_eq i]
      exact (@Nat.find_spec (fun s ↦ t_m i < s ∧ isMD s = false)
        (Classical.decPred _) (hex_false (hm_true i))).2
    · by_contra hnot
      have htr : isMD t = true := Bool.eq_true_of_not_eq_false hnot
      exact @Nat.find_min (fun r ↦ t_s i < r ∧ isMD r = true)
        (Classical.decPred _) (hex_true (t_s i)) t h2 ⟨hlt, htr⟩
  have hphase : mdPhaseSet isMD = ⋃ i : ℕ, Set.Ico (t_m i) (t_s i) := by
    ext t
    simp only [mem_mdPhaseSet_iff, Set.mem_iUnion, Set.mem_Ico]
    rcases halt.mem_mdIco_or_stabIco t with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨fun _ ↦ ⟨i, h1, h2⟩, fun _ ↦ hmd_on i t h1 h2⟩
    · refine ⟨fun ht ↦ absurd ht (by simp [hstab_off i t h1 h2]), ?_⟩
      rintro ⟨k, hk1, hk2⟩
      exfalso
      rcases le_or_gt k i with hki | hik
      · have hss := halt.strictMono_stab.monotone hki
        omega
      · have hmm := halt.strictMono_md.monotone (show i + 1 ≤ k from hik)
        omega
  exact ⟨t_m, t_s, halt, halt.mdStartSet_eq_range_of_phase_eq hphase,
    halt.stabStartSet_eq_range_of_phase_eq hphase, hphase⟩

end IsClosedLoopTrajectory

private def chooseModeDetectionStepInput {n m : ℕ} (u_max : ℝ) (t : ℕ)
    (X_m : Matrix (Fin n) (Fin t) ℝ) (U_m : Matrix (Fin m) (Fin t) ℝ) (xt : Fin n → ℝ) :
    Fin m → ℝ :=
  @dite (Fin m → ℝ)
    (0 < t ∧ xt ∈ LinearMap.range X_m.mulVecLin ∧
      ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), X_mᵀ *ᵥ ξ + U_mᵀ *ᵥ η = 0 ∧ η ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦
      let ξ := Classical.choose h.2.2
      let η := Classical.choose (Classical.choose_spec h.2.2)
      @ite (Fin m → ℝ) (ξ ⬝ᵥ xt = 0) (Classical.propDecidable _)
        ((u_max / ‖WithLp.toLp 2 η‖) • η) 0)
    (fun _ ↦ 0)

private lemma chooseModeDetectionStepInput_spec {n m : ℕ} {u_max : ℝ} (hu_max : 0 < u_max)
    (t : ℕ) (X_m : Matrix (Fin n) (Fin t) ℝ) (U_m : Matrix (Fin m) (Fin t) ℝ)
    (xt : Fin n → ℝ) :
    let ut := chooseModeDetectionStepInput u_max t X_m U_m xt
    @ite Prop
      (0 < t ∧ xt ∈ LinearMap.range X_m.mulVecLin ∧
        ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), X_mᵀ *ᵥ ξ + U_mᵀ *ᵥ η = 0 ∧ η ≠ 0)
      (Classical.propDecidable _)
      (‖WithLp.toLp 2 ut‖ ≤ u_max ∧
        ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
          X_mᵀ *ᵥ ξ + U_mᵀ *ᵥ η = 0 ∧ η ≠ 0 ∧ ξ ⬝ᵥ xt + η ⬝ᵥ ut ≠ 0)
      (ut = 0) := by
  classical
  dsimp only [chooseModeDetectionStepInput]
  split_ifs with h hdot
  · set ξ := Classical.choose h.2.2
    set η := Classical.choose (Classical.choose_spec h.2.2)
    have hξη := Classical.choose_spec (Classical.choose_spec h.2.2)
    have hη_lp : WithLp.toLp 2 η ≠ 0 := fun h0 ↦ hξη.2 (congrArg WithLp.ofLp h0)
    have hη_norm : 0 < ‖WithLp.toLp 2 η‖ := norm_pos_iff.mpr hη_lp
    have hη_dot : 0 < η ⬝ᵥ η := by
      refine lt_of_le_of_ne (dotProduct_self_star_nonneg η) fun h0 ↦ hξη.2 ?_
      exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h0.symm)
    refine ⟨?_, ξ, η, hξη.1, hξη.2, ?_⟩
    · have hsmul : WithLp.toLp 2 ((u_max / ‖WithLp.toLp 2 η‖) • η) =
          (u_max / ‖WithLp.toLp 2 η‖) • WithLp.toLp 2 η := rfl
      rw [hsmul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hu_max hη_norm), div_mul_cancel₀ _ hη_norm.ne']
    · rw [hdot, zero_add, dotProduct_smul, smul_eq_mul]
      exact (mul_pos (div_pos hu_max hη_norm) hη_dot).ne'
  · set ξ := Classical.choose h.2.2
    set η := Classical.choose (Classical.choose_spec h.2.2)
    have hξη := Classical.choose_spec (Classical.choose_spec h.2.2)
    refine ⟨?_, ξ, η, hξη.1, hξη.2, ?_⟩
    · simp [hu_max.le]
    · simpa only [dotProduct_zero, add_zero] using hdot
  · rfl

private def closedLoopPrefix {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ) (θ₀ : Fin p) :
    ℕ → (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Bool) × (ℕ → Fin p)
  | 0 => (fun _ ↦ x₀, fun _ ↦ 0, fun _ ↦ true, fun _ ↦ θ₀)
  | t + 1 =>
    let st := closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t
    let x := st.1
    let u := st.2.1
    let isMD := st.2.2.1
    let σ_ctrl := st.2.2.2
    let t₀ := mdPhaseStart isMD t
    let x_win : ℕ → Fin n → ℝ := fun j ↦ x (t₀ + j)
    let u_win : ℕ → Fin m → ℝ := fun j ↦ u (t₀ + j)
    let ut := @ite (Fin m → ℝ) (isMD t = true) (Classical.propDecidable _)
      (chooseModeDetectionStepInput u_max (t - t₀)
        (onlineXMinus x_win (t - t₀)) (onlineUMinus u_win (t - t₀)) (x t))
      (K (σ_ctrl t) *ᵥ x t)
    let xt1 := A (σ t) *ᵥ x t + B (σ t) *ᵥ ut
    let x' : ℕ → Fin n → ℝ := fun k ↦ if k ≤ t then x k else xt1
    let u' : ℕ → Fin m → ℝ := fun k ↦ if k < t then u k else ut
    let M := matchingModes X_plus X_minus U_minus
      (fun j ↦ x' (t₀ + j)) (fun j ↦ u' (t₀ + j)) (t - t₀ + 1)
    let nextMD := @ite Bool (isMD t = true) (Classical.propDecidable _)
      (@ite Bool (∃ θ : Fin p, M = {θ}) (Classical.propDecidable _) false true)
      (@ite Bool (lam * (x t ⬝ᵥ P (σ_ctrl t) *ᵥ x t) < xt1 ⬝ᵥ P (σ_ctrl t) *ᵥ xt1)
        (Classical.propDecidable _) true false)
    let nextCtrl := @ite (Fin p) (isMD t = true) (Classical.propDecidable _)
      (@dite (Fin p) (∃ θ : Fin p, M = {θ}) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ σ_ctrl t))
      (σ_ctrl t)
    (x', u', fun k ↦ if k ≤ t then isMD k else nextMD,
      fun k ↦ if k ≤ t then σ_ctrl k else nextCtrl)

private lemma closedLoopPrefix_x_eq {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ) (θ₀ : Fin p)
    {k t₁ t₂ : ℕ} (hk : k ≤ t₁) (ht : t₁ ≤ t₂) :
    (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₂).1 k =
      (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₁).1 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
        (t₁ + d + 1)).1 k =
        (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
          (t₁ + d)).1 k := by
      simp only [closedLoopPrefix]
      split_ifs <;> first | rfl | omega
    exact hstep.trans (ih (by omega))

private lemma closedLoopPrefix_u_eq {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ) (θ₀ : Fin p)
    {k t₁ t₂ : ℕ} (hk : k < t₁) (ht : t₁ ≤ t₂) :
    (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₂).2.1 k =
      (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₁).2.1 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
        (t₁ + d + 1)).2.1 k =
        (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
          (t₁ + d)).2.1 k := by
      simp only [closedLoopPrefix]
      split_ifs <;> first | rfl | omega
    exact hstep.trans (ih (by omega))

private lemma closedLoopPrefix_isMD_eq {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ) (θ₀ : Fin p)
    {k t₁ t₂ : ℕ} (hk : k ≤ t₁) (ht : t₁ ≤ t₂) :
    (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₂).2.2.1 k =
      (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₁).2.2.1 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
        (t₁ + d + 1)).2.2.1 k =
        (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
          (t₁ + d)).2.2.1 k := by
      simp only [closedLoopPrefix]
      split_ifs <;> first | rfl | omega
    exact hstep.trans (ih (by omega))

private lemma closedLoopPrefix_ctrl_eq {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (σ : ℕ → Fin p) (x₀ : Fin n → ℝ) (θ₀ : Fin p)
    {k t₁ t₂ : ℕ} (hk : k ≤ t₁) (ht : t₁ ≤ t₂) :
    (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₂).2.2.2 k =
      (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t₁).2.2.2 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
        (t₁ + d + 1)).2.2.2 k =
        (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
          (t₁ + d)).2.2.2 k := by
      simp only [closedLoopPrefix]
      split_ifs <;> first | rfl | omega
    exact hstep.trans (ih (by omega))

private lemma mdPhaseStart_congr {f g : ℕ → Bool} {t : ℕ} (h : ∀ k ≤ t, f k = g k) :
    mdPhaseStart f t = mdPhaseStart g t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mdPhaseStart_succ, mdPhaseStart_succ, h t (Nat.le_succ t), h (t + 1) le_rfl,
      ih fun k hk ↦ h k (hk.trans (Nat.le_succ t))]

private lemma closedLoopPrefix_congr_σ {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) {σ₁ σ₂ : ℕ → Fin p} (x₀ : Fin n → ℝ) (θ₀ : Fin p)
    {k : ℕ} (hσ : ∀ t < k, σ₁ t = σ₂ t) :
    closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ₁ x₀ θ₀ k =
      closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ₂ x₀ θ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq := ih fun t ht ↦ hσ t (Nat.lt_succ_of_lt ht)
    have hk := hσ k (Nat.lt_succ_self k)
    dsimp only [closedLoopPrefix]
    rw [heq, hk]

private lemma isClosedLoopTrajectory_closedLoopPrefix_of_nomd {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (hu_max : 0 < u_max) (σ : ℕ → Fin p) (θ₀ : Fin p) (x₀ : Fin n → ℝ)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hnomd : HasNoMDModeSwitch σ
      (fun k ↦ (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ k).2.2.1 k)) :
    let pf := closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
    IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀
      (fun k ↦ (pf k).1 k) (fun k ↦ (pf (k + 1)).2.1 k)
      (fun k ↦ (pf k).2.2.1 k) (fun k ↦ (pf k).2.2.2 k) := by
  classical
  intro pf
  let x : ℕ → Fin n → ℝ := fun k ↦ (pf k).1 k
  let u : ℕ → Fin m → ℝ := fun k ↦ (pf (k + 1)).2.1 k
  let isMD : ℕ → Bool := fun k ↦ (pf k).2.2.1 k
  let σ_ctrl : ℕ → Fin p := fun k ↦ (pf k).2.2.2 k
  have ht0_eq : ∀ s : ℕ, mdPhaseStart (pf s).2.2.1 s = mdPhaseStart isMD s := fun s ↦
    mdPhaseStart_congr fun k hk ↦
      closedLoopPrefix_isMD_eq X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ le_rfl hk
  have hxm : ∀ s : ℕ,
      onlineXMinus (fun j ↦ (pf s).1 (mdPhaseStart isMD s + j)) (s - mdPhaseStart isMD s) =
        onlineXMinus (fun j ↦ x (mdPhaseStart isMD s + j)) (s - mdPhaseStart isMD s) := by
    intro s
    ext i j
    exact congrFun (closedLoopPrefix_x_eq X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
      le_rfl (by have := mdPhaseStart_le isMD s; omega)) i
  have hum : ∀ s : ℕ,
      onlineUMinus (fun j ↦ (pf s).2.1 (mdPhaseStart isMD s + j)) (s - mdPhaseStart isMD s) =
        onlineUMinus (fun j ↦ u (mdPhaseStart isMD s + j)) (s - mdPhaseStart isMD s) := by
    intro s
    ext i j
    exact congrFun (closedLoopPrefix_u_eq X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
      (Nat.lt_succ_self _) (by have := mdPhaseStart_le isMD s; omega)) i
  have hut : ∀ s : ℕ,
      u s = @ite (Fin m → ℝ) (isMD s = true) (Classical.propDecidable _)
        (chooseModeDetectionStepInput u_max (s - mdPhaseStart isMD s)
          (onlineXMinus (fun j ↦ x (mdPhaseStart isMD s + j)) (s - mdPhaseStart isMD s))
          (onlineUMinus (fun j ↦ u (mdPhaseStart isMD s + j)) (s - mdPhaseStart isMD s))
          (x s))
        (K (σ_ctrl s) *ᵥ x s) := by
    intro s
    have h1 : (pf (s + 1)).2.1 s =
        @ite (Fin m → ℝ) ((pf s).2.2.1 s = true) (Classical.propDecidable _)
          (chooseModeDetectionStepInput u_max (s - mdPhaseStart (pf s).2.2.1 s)
            (onlineXMinus (fun j ↦ (pf s).1 (mdPhaseStart (pf s).2.2.1 s + j))
              (s - mdPhaseStart (pf s).2.2.1 s))
            (onlineUMinus (fun j ↦ (pf s).2.1 (mdPhaseStart (pf s).2.2.1 s + j))
              (s - mdPhaseStart (pf s).2.2.1 s))
            ((pf s).1 s))
          (K ((pf s).2.2.2 s) *ᵥ (pf s).1 s) := by
      change (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ (s + 1)).2.1 s = _
      dsimp only [closedLoopPrefix]
      exact ite_eq_right (lt_irrefl s)
    change (pf (s + 1)).2.1 s = _
    rw [h1, ht0_eq s, hxm s, hum s]
  have hstate_all : ∀ s : ℕ, x (s + 1) = A (σ s) *ᵥ x s + B (σ s) *ᵥ u s := by
    intro s
    have hnot : ¬ s + 1 ≤ s := by omega
    change (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ (s + 1)).1 (s + 1) =
      A (σ s) *ᵥ (pf s).1 s + B (σ s) *ᵥ (pf (s + 1)).2.1 s
    dsimp only [closedLoopPrefix]
    rw [ite_eq_right hnot]
    congr 2
    exact (ite_eq_right (lt_irrefl s)).symm
  change IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl
  refine ⟨rfl, rfl, hstate_all, fun t ↦ ?_⟩
  have hx_prefix : ∀ j ≤ t - mdPhaseStart isMD t + 1,
      (pf (t + 1)).1 (mdPhaseStart isMD t + j) = x (mdPhaseStart isMD t + j) := fun j hj ↦ by
    have hle : mdPhaseStart isMD t + j ≤ t + 1 := by
      have := mdPhaseStart_le isMD t
      omega
    exact closedLoopPrefix_x_eq X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ le_rfl hle
  have hu_prefix : ∀ j < t - mdPhaseStart isMD t + 1,
      (pf (t + 1)).2.1 (mdPhaseStart isMD t + j) = u (mdPhaseStart isMD t + j) := fun j hj ↦ by
    have hlt : mdPhaseStart isMD t + j < t + 1 := by
      have := mdPhaseStart_le isMD t
      omega
    exact closedLoopPrefix_u_eq X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
      (Nat.lt_succ_self _) hlt
  have hnot_t : ¬ t + 1 ≤ t := by omega
  by_cases hmd : isMD t = true
  · rw [ite_eq_left hmd]
    let t₀ := mdPhaseStart isMD t
    let x_win : ℕ → Fin n → ℝ := fun j ↦ x (t₀ + j)
    let u_win : ℕ → Fin m → ℝ := fun j ↦ u (t₀ + j)
    have hut_md : u_win (t - t₀) =
        chooseModeDetectionStepInput u_max (t - t₀)
          (onlineXMinus x_win (t - t₀)) (onlineUMinus u_win (t - t₀)) (x_win (t - t₀)) := by
      have hadd : t₀ + (t - t₀) = t := Nat.add_sub_of_le (mdPhaseStart_le isMD t)
      simpa [u_win, x_win, t₀, hadd, hmd] using hut t
    have hin_step : IsModeDetectionInput x_win u_win u_max (t - t₀) := by
      rw [isModeDetectionInput_iff, hut_md]
      exact chooseModeDetectionStepInput_spec hu_max (t - t₀)
        (onlineXMinus x_win (t - t₀)) (onlineUMinus u_win (t - t₀)) (x_win (t - t₀))
    have hM_eq :
        matchingModes X_plus X_minus U_minus
            (fun j ↦ (pf (t + 1)).1 (t₀ + j))
            (fun j ↦ (pf (t + 1)).2.1 (t₀ + j)) (t - t₀ + 1) =
          matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1) := by
      have h1 : onlineXPlus (fun j ↦ (pf (t + 1)).1 (t₀ + j)) (t - t₀ + 1) =
          onlineXPlus x_win (t - t₀ + 1) := by
        ext i j
        exact congrFun (hx_prefix (j.1 + 1) j.2) i
      have h2 : onlineXMinus (fun j ↦ (pf (t + 1)).1 (t₀ + j)) (t - t₀ + 1) =
          onlineXMinus x_win (t - t₀ + 1) := by
        ext i j
        exact congrFun (hx_prefix j.1 (by omega)) i
      have h3 : onlineUMinus (fun j ↦ (pf (t + 1)).2.1 (t₀ + j)) (t - t₀ + 1) =
          onlineUMinus u_win (t - t₀ + 1) := by
        ext i j
        exact congrFun (hu_prefix j.1 j.2) i
      ext i
      simp only [mem_matchingModes_iff, h1, h2, h3]
    have hM_ne : (matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1)).Nonempty := by
      have ⟨_, hmem_md⟩ := mdPhaseStart_spec hmd
      refine ⟨σ t₀, ?_⟩
      rw [mem_matchingModes_iff, areCompatibleData_iff]
      refine ⟨(A (σ t₀), B (σ t₀)), (isConsistentModeInit_iff.mp hcons) (σ t₀), ?_⟩
      rw [mem_consistentSystems_online_iff]
      intro k hk
      have hle_t : t₀ + k ≤ t := by have := mdPhaseStart_le isMD t; omega
      have hσ_eq : σ (t₀ + k) = σ t₀ :=
        hnomd.const_on_Icc (Nat.le_add_right t₀ k) fun r hr1 hr2 ↦ hmem_md r hr1 (hr2.trans hle_t)
      dsimp [x_win, u_win]
      rw [← Nat.add_assoc, ← hσ_eq]
      exact hstate_all (t₀ + k)
    refine ⟨hin_step, ?_⟩
    let M_pf := matchingModes X_plus X_minus U_minus
      (fun j ↦ (pf (t + 1)).1 (mdPhaseStart (pf t).2.2.1 t + j))
      (fun j ↦ (pf (t + 1)).2.1 (mdPhaseStart (pf t).2.2.1 t + j))
      (t - mdPhaseStart (pf t).2.2.1 t + 1)
    have hM_eq' : M_pf = matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1) := by
      dsimp only [M_pf]
      simp only [ht0_eq t]
      exact hM_eq
    have h_succ_md :
        isMD (t + 1) = @ite Bool (∃ θ : Fin p, M_pf = {θ}) (Classical.propDecidable _) false true ∧
          σ_ctrl (t + 1) =
            @dite (Fin p) (∃ θ : Fin p, M_pf = {θ}) (Classical.propDecidable _)
              (fun h ↦ Classical.choose h) (fun _ ↦ σ_ctrl t) := by
      dsimp only [isMD, σ_ctrl, M_pf, pf, closedLoopPrefix]
      have h_in :
          (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ t).2.2.1 t = true :=
        hmd
      rw [ite_eq_right hnot_t, ite_eq_left h_in, ite_eq_right hnot_t]
      simp only [h_in, ite_eq_left]
      exact ⟨trivial, trivial⟩
    by_cases h1 : ∃ θ : Fin p,
        matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1) = {θ}
    · left
      have h1_pf : ∃ θ : Fin p, M_pf = {θ} := by
        simpa only [hM_eq'] using h1
      refine ⟨Classical.choose h1, Classical.choose_spec h1, ?_, ?_⟩
      · rw [h_succ_md.1, ite_eq_left h1_pf]
      · rw [h_succ_md.2, dite_eq_left h1_pf]
        have hs1 := Classical.choose_spec h1_pf
        have hs2 := Classical.choose_spec h1
        rw (occs := [1]) [hM_eq'] at hs1
        have hmem : Classical.choose h1_pf ∈ ({Classical.choose h1} : Finset (Fin p)) := by
          rw [← hs2, hs1]
          exact Finset.mem_singleton_self _
        exact Finset.mem_singleton.mp hmem
    · right
      have hne1 : (matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1)).card ≠ 1 := by
        intro hcard
        rw [Finset.card_eq_one] at hcard
        exact h1 hcard
      have hpos : 0 < (matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1)).card :=
        Finset.card_pos.mpr hM_ne
      have h1_pf : ¬ ∃ θ : Fin p, M_pf = {θ} := by
        simpa only [hM_eq'] using h1
      refine ⟨?_, ?_⟩
      · change 1 < (matchingModes X_plus X_minus U_minus x_win u_win (t - t₀ + 1)).card
        omega
      · rw [h_succ_md.1, ite_eq_right h1_pf]
  · rw [ite_eq_right hmd]
    have hut_stab : u t = K (σ_ctrl t) *ᵥ x t := by
      rw [hut t, ite_eq_right hmd]
    refine ⟨hut_stab, ?_⟩
    have hxt1_pf : A (σ t) *ᵥ (pf t).1 t + B (σ t) *ᵥ
        (@ite (Fin m → ℝ) ((pf t).2.2.1 t = true) (Classical.propDecidable _)
          (chooseModeDetectionStepInput u_max (t - mdPhaseStart (pf t).2.2.1 t)
            (onlineXMinus (fun j ↦ (pf t).1 (mdPhaseStart (pf t).2.2.1 t + j))
              (t - mdPhaseStart (pf t).2.2.1 t))
            (onlineUMinus (fun j ↦ (pf t).2.1 (mdPhaseStart (pf t).2.2.1 t + j))
              (t - mdPhaseStart (pf t).2.2.1 t))
            ((pf t).1 t))
          (K ((pf t).2.2.2 t) *ᵥ (pf t).1 t)) = x (t + 1) := by
      rw [ht0_eq t, hxm t, hum t]
      change A (σ t) *ᵥ x t + B (σ t) *ᵥ
        (@ite (Fin m → ℝ) (isMD t = true) (Classical.propDecidable _) _ _) = _
      rw [← hut t]
      exact (hstate_all t).symm
    by_cases htrig : IsStabilizationTrigger P lam x σ_ctrl t
    · rw [ite_eq_left htrig]
      change (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ (t + 1)).2.2.1
          (t + 1) = true
      dsimp only [closedLoopPrefix]
      rw [ite_eq_right hnot_t, ite_eq_right hmd, hxt1_pf]
      exact ite_eq_left (isStabilizationTrigger_iff.mp htrig)
    · rw [ite_eq_right htrig]
      refine ⟨?_, ?_⟩
      · change (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ (t + 1)).2.2.1
            (t + 1) = false
        dsimp only [closedLoopPrefix]
        rw [ite_eq_right hnot_t, ite_eq_right hmd, hxt1_pf]
        exact ite_eq_right (by simpa [isStabilizationTrigger_iff] using htrig)
      · change (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ (t + 1)).2.2.2
            (t + 1) = σ_ctrl t
        dsimp only [closedLoopPrefix]
        rw [ite_eq_right hnot_t, ite_eq_right hmd]

/-- Existence of a closed-loop trajectory for any constant plant mode `θ₀`, consistent
initialization data, gains `K`, Lyapunov matrices `P`, decay rate `lam`, positive input bound
`0 < u_max`, and initial state `x₀`. -/
theorem exists_closedLoopTrajectory_of_const {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (hu_max : 0 < u_max) (θ₀ : Fin p) (x₀ : Fin n → ℝ)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p),
      IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max
        (fun _ ↦ θ₀) x₀ x u isMD σ_ctrl :=
  let pf := closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max (fun _ ↦ θ₀) x₀ θ₀
  ⟨fun k ↦ (pf k).1 k, fun k ↦ (pf (k + 1)).2.1 k, fun k ↦ (pf k).2.2.1 k, fun k ↦ (pf k).2.2.2 k,
    isClosedLoopTrajectory_closedLoopPrefix_of_nomd X_plus X_minus U_minus A B K P lam u_max
      hu_max (fun _ ↦ θ₀) θ₀ x₀ hcons (fun _ _ _ ↦ rfl)⟩

/-- Existence of a closed-loop trajectory for a time-varying switching signal `σ : ℕ → Fin p` that
dwells in `θ₀` across `[0, n + m]` and whose subsequent plant modes remain Lyapunov-contracting
under `K θ₀` and `P θ₀` (illustrating unsynchronized switching without re-triggering). -/
theorem exists_closedLoopTrajectory_of_prefix_const {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam u_max : ℝ) (hu_max : 0 < u_max) (σ : ℕ → Fin p) (θ₀ : Fin p) (x₀ : Fin n → ℝ)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hσ_init : ∀ t ≤ n + m, σ t = θ₀)
    (hstab : ∀ t : ℕ, (A (σ t) + B (σ t) * K θ₀)ᵀ * P θ₀ * (A (σ t) + B (σ t) * K θ₀) ≤
      lam • P θ₀) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p),
      HasNoMDModeSwitch σ isMD ∧
      (∀ r : ℕ, isMD r = true → r < n + m + 1) ∧
      mdStartSet isMD = {0} ∧
      IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl := by
  classical
  let pf := closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀
  let pf₀ := closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max (fun _ ↦ θ₀) x₀ θ₀
  have htr₀ := isClosedLoopTrajectory_closedLoopPrefix_of_nomd X_plus X_minus U_minus A B K P
    lam u_max hu_max (fun _ ↦ θ₀) θ₀ x₀ hcons (fun _ _ _ ↦ rfl)
  have hpf_eq : ∀ k ≤ n + m + 1, pf k = pf₀ k := fun k hk ↦
    closedLoopPrefix_congr_σ X_plus X_minus U_minus A B K P lam u_max x₀ θ₀
      fun t ht ↦ hσ_init t (by omega)
  obtain ⟨t₁, ht₁_gt, ht₁_le, ht₁_false⟩ :=
    htr₀.md_duration_le_n_add_m_add_one hinit2 hcons (fun _ _ _ ↦ rfl) htr₀.init_isMD
  have hex0 : ∃ s : ℕ, 0 < s ∧ (pf₀ s).2.2.1 s = false := ⟨t₁, ht₁_gt, ht₁_false⟩
  let t_s : ℕ := @Nat.find (fun s ↦ 0 < s ∧ (pf₀ s).2.2.1 s = false) (Classical.decPred _) hex0
  have ht_s_spec := @Nat.find_spec (fun s ↦ 0 < s ∧ (pf₀ s).2.2.1 s = false)
    (Classical.decPred _) hex0
  have ht_s_le : t_s ≤ n + m + 1 :=
    (@Nat.find_min' (fun s ↦ 0 < s ∧ (pf₀ s).2.2.1 s = false) (Classical.decPred _) hex0 t₁
      ⟨ht₁_gt, ht₁_false⟩).trans (by simpa [mdPhaseStart_zero] using ht₁_le)
  have hbefore₀ : ∀ r < t_s, (pf₀ r).2.2.1 r = true := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact rfl
    · by_contra hnot
      have hmin := @Nat.find_min' (fun s ↦ 0 < s ∧ (pf₀ s).2.2.1 s = false)
        (Classical.decPred _) hex0 r ⟨hr_pos, Bool.eq_false_iff.mpr hnot⟩
      omega
  have hsucc_ts : t_s - 1 + 1 = t_s := by omega
  have hdet_ts₀ : (pf₀ t_s).2.2.2 t_s = θ₀ := by
    have hd := htr₀.detected_mode_eq hcons (fun _ _ _ ↦ rfl) (hbefore₀ (t_s - 1) (by omega))
      (by simpa [hsucc_ts] using ht_s_spec.2)
    simpa [hsucc_ts] using hd
  have hstab_after : ∀ d : ℕ,
      (pf (t_s + d)).2.2.1 (t_s + d) = false ∧ (pf (t_s + d)).2.2.2 (t_s + d) = θ₀ := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, hpf_eq t_s ht_s_le]
      exact ⟨ht_s_spec.2, hdet_ts₀⟩
    | succ d ih =>
      set s := t_s + d
      have hnot_s : ¬ s + 1 ≤ s := by omega
      have hmd_ne :
          (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ s).2.2.1 s ≠ true := by
        have hf : (pf s).2.2.1 s = false := ih.1
        dsimp only [pf] at hf
        simp [hf]
      have hctrl_s :
          (closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ s).2.2.2 s = θ₀ := ih.2
      have hdec := uniformStabilization_decay (hstab s)
        ((closedLoopPrefix X_plus X_minus U_minus A B K P lam u_max σ x₀ θ₀ s).1 s)
      have hnot_lt := not_lt.mpr hdec
      change (pf (s + 1)).2.2.1 (s + 1) = false ∧ (pf (s + 1)).2.2.2 (s + 1) = θ₀
      dsimp only [pf, closedLoopPrefix]
      rw [ite_eq_right hnot_s, ite_eq_right hmd_ne, ite_eq_right hmd_ne,
        ite_eq_right hnot_s, ite_eq_right hmd_ne, hctrl_s, ite_eq_right hnot_lt]
      exact ⟨rfl, rfl⟩
  have hmd_lt : ∀ r : ℕ, (pf r).2.2.1 r = true → r < t_s := fun r hr ↦ by
    by_contra hge
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show t_s ≤ r by omega)
    simp [(hstab_after d).1] at hr
  have hnomd : HasNoMDModeSwitch σ (fun k ↦ (pf k).2.2.1 k) := fun r hr0 hr1 ↦ by
    have hr1_lt := hmd_lt (r + 1) hr1
    rw [hσ_init (r + 1) (by omega), hσ_init r (by omega)]
  have hstart_eq : mdStartSet (fun k ↦ (pf k).2.2.1 k) = {0} := by
    ext r
    simp only [mem_mdStartSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h0 ↦ by subst h0; exact Or.inl ⟨rfl, rfl⟩⟩
    rintro (⟨rfl, _⟩ | ⟨r', rfl, hr'_f, hr'_t⟩)
    · rfl
    · have hlt : r' < t_s := by have := hmd_lt (r' + 1) hr'_t; omega
      have htr : (pf r').2.2.1 r' = true := by rw [hpf_eq r' (by omega)]; exact hbefore₀ r' hlt
      simp [htr] at hr'_f
  exact ⟨fun k ↦ (pf k).1 k, fun k ↦ (pf (k + 1)).2.1 k, fun k ↦ (pf k).2.2.1 k,
    fun k ↦ (pf k).2.2.2 k, hnomd, fun r hr ↦ (hmd_lt r hr).trans_le ht_s_le, hstart_eq,
    isClosedLoopTrajectory_closedLoopPrefix_of_nomd X_plus X_minus U_minus A B K P lam u_max
      hu_max σ θ₀ x₀ hcons hnomd⟩

/-- Counterexample showing why resetting the online state matrix to `x(t)` instead of `x(t + 1)`
upon a stabilization switch trigger at step `t` breaks mode detection: in a controllable 1D 2-mode
system (`A 0 = 0, B 0 = 1, K 0 = 0`, `A 1 = 2, B 1 = 1, K 1 = -2`, `P = 1`, `lam = 1 / 2`), when a
switch to mode `1` triggers at `t = 0` (`x(0) = 1, u(0) = 0, x(1) = 2`) and the first
mode-detection step at `t = 1` applies `u(1) = 0` yielding `x(2) = 4`, resetting `X^{\mathrm{on}}`
to `[x(0)]` produces `[x(0), x(2)] = [1, 4]`, which is incompatible with every mode, whereas
resetting to `[x(1)]` produces `[x(1), x(2)] = [2, 4]`, uniquely identifying mode `1`. -/
theorem alg2_reset_xt_counterexample :
    let T : Fin 2 → ℕ := fun _ ↦ 2
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 0 else (2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 0 else (-2 : ℝ) • 1
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i + 1)) ℝ := fun i ↦ Matrix.of fun _ j ↦
      if j.1 = 0 then (1 : ℝ)
      else if j.1 = 1 then (if i = 0 then 0 else 2)
      else (if i = 0 then 1 else 5)
    let X_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXMinus (X i)
    let X_plus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXPlus (X i)
    let U_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ :=
      fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else 1
    let x : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else if t = 1 then 2 else 4
    let σ_ctrl : ℕ → Fin 2 := fun _ ↦ 0
    let X_bad : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then x 0 0 else x 2 0
    let X_good : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then x 1 0 else x 2 0
    let U_step : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsModeDataInformative X_plus X_minus U_minus (1 / 2) ∧
      HasControllableIncompatibleInit A B X_plus X_minus U_minus ∧
      IsConsistentModeInit A B X_plus X_minus U_minus ∧
      x 1 = A 1 *ᵥ x 0 + B 1 *ᵥ (K (σ_ctrl 0) *ᵥ x 0) ∧
      IsStabilizationTrigger P (1 / 2) x σ_ctrl 0 ∧
      x 2 = A 1 *ᵥ x 1 + B 1 *ᵥ 0 ∧
      (∀ i : Fin 2,
        ¬ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
            (trajXPlus X_bad) (trajXMinus X_bad) U_step) ∧
      IsInformativeForModeDetection X_plus X_minus U_minus
        (trajXPlus X_good) (trajXMinus X_good) U_step := by
  intro T A B K P X X_minus X_plus U_minus x σ_ctrl X_bad X_good U_step
  have hcons : IsConsistentModeInit A B X_plus X_minus U_minus := by
    rw [isConsistentModeInit_iff]
    intro i; rw [mem_consistentSystems_iff]; ext a b
    (fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [T, X_plus, X_minus, X, U_minus, A, B]); norm_num
  have hsys_eq : ∀ (i : Fin 2) (A' B' : Matrix (Fin 1) (Fin 1) ℝ),
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) →
        A' = A i ∧ B' = B i := by
    intro i A' B' hAB
    rw [mem_consistentSystems_iff] at hAB
    have h0 := congrFun₂ hAB 0 0
    have h1 := congrFun₂ hAB 0 1
    fin_cases i
    · simp [T, X_plus, X_minus, X, U_minus, Matrix.mul_apply] at h0 h1
      exact ⟨Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [A]; linarith,
        Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [B]; linarith⟩
    · simp [T, X_plus, X_minus, X, U_minus, Matrix.mul_apply] at h0 h1
      exact ⟨Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [A]; linarith,
        Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [B]; linarith⟩
  have hinit1 : IsModeDataInformative X_plus X_minus U_minus (1 / 2) := by
    rw [isModeDataInformative_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun i ↦ ⟨K i, P i, PosDef.one, fun A' B' hAB' ↦ ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := hsys_eq i A' B' hAB'
    rw [Matrix.le_iff]
    have hz : (A i + B i * K i)ᵀ * P i * (A i + B i * K i) = 0 := by
      ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [A, B, K, P]
    rw [hz, sub_zero]
    exact (PosSemidef.one (R := ℝ)).smul (by norm_num)
  have hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus := by
    rw [hasControllableIncompatibleInit_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ⟨⟨A', B'⟩, hi, hj⟩ ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      have hv : (A i ^ 0 * B i) *ᵥ v = v := by simp [B]
      rw [← hv]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 0 v
    · have hA_eq := congrFun₂ ((hsys_eq i A' B' hi).1.symm.trans (hsys_eq j A' B' hj).1) 0 0
      fin_cases i <;> fin_cases j <;> simp [A] at hA_eq hij
  refine ⟨hinit1, hinit2, hcons, ?_, ?_, ?_, ?_, ?_⟩
  · ext a; fin_cases a; simp [x, A, B, K, σ_ctrl, mulVec, dotProduct]
  · rw [isStabilizationTrigger_iff]; simp [P, x, dotProduct]; norm_num
  · ext a; fin_cases a; simp [x, A, B, mulVec, dotProduct]; norm_num
  · intro i ⟨⟨A', B'⟩, hi, hbad⟩
    have hA := (hsys_eq i A' B' hi).1
    rw [mem_consistentSystems_iff] at hbad
    have hb0 := congrFun₂ hbad 0 0
    fin_cases i <;>
      · simp [X_bad, U_step, x, hA, A] at hb0
  · refine ⟨1, ⟨(A 1, B 1), hcons 1, ?_⟩, fun i ⟨⟨A', B'⟩, hi, hgood⟩ ↦ ?_⟩
    · rw [mem_consistentSystems_iff]; ext a b; fin_cases a; fin_cases b
      simp [X_good, U_step, x, A]; norm_num
    · have hA := (hsys_eq i A' B' hi).1
      rw [mem_consistentSystems_iff] at hgood
      have hg0 := congrFun₂ hgood 0 0
      fin_cases i
      · simp [X_good, U_step, x, hA, A] at hg0
      · rfl

end ClosedLoopTrajectory

end Papers.arxiv_2207_14767
