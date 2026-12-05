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

public import Papers.arxiv_2207_14767.ClosedLoop
public import Papers.arxiv_2207_14767.LyapunovBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Loop Stability Analysis and ISS Guarantee

Formalization of the noncausal controller switching signal `σ_d`, the stability
rate and offset parameters (`\label{eq:a-b}`, `\label{ADT_AAT_condition}`), the extended Lyapunov
function `W = U * V`, the three-case one-step decay inequality, the discrete comparison principle,
the repaired closed-loop ISS-like stability theorem (Theorem 4.1, `\label{thm:stability_control}`,
`\label{ISS-estimate}`), and Problem 1 (`\label{problem}`) from Sections 2 and 4 of Eising, Liu,
Martínez, and Cortés (`arXiv:2207.14767v2`).

## Main declarations

- **Noncausal controller mode**: `Papers.arxiv_2207_14767.noncausalCtrlMode`,
  `Papers.arxiv_2207_14767.noncausalCtrlMode_of_not_isMD`,
  `Papers.arxiv_2207_14767.noncausalCtrlMode_eq_of_isMD_step`,
  `Papers.arxiv_2207_14767.noncausalCtrlMode_mode_eq`.
- **Stability parameters (`a, b`) and rate condition**:
  `Papers.arxiv_2207_14767.effectiveJumpFactor`,
  `Papers.arxiv_2207_14767.stabilityRate`,
  `Papers.arxiv_2207_14767.stabilityOffset`,
  `Papers.arxiv_2207_14767.HasStabilityRateCondition`,
  `Papers.arxiv_2207_14767.stabilityRate_gt_lam`,
  `Papers.arxiv_2207_14767.stabilityRate_lt_one`,
  `Papers.arxiv_2207_14767.stabilityRate_mem_Ioo`,
  `Papers.arxiv_2207_14767.exists_stabilityRateCondition_feasible`.
- **Extended Lyapunov function and discrete comparison**:
  `Papers.arxiv_2207_14767.timerWeight`,
  `Papers.arxiv_2207_14767.timerWeight_bounds`,
  `Papers.arxiv_2207_14767.extendedLyap`,
  `Papers.arxiv_2207_14767.uniform_one_step_inequality_W`,
  `Papers.arxiv_2207_14767.discrete_comparison_linear`.
- **Theorem 4.1 and Problem 1**:
  `Papers.arxiv_2207_14767.SatisfiesISSEstimate`,
  `Papers.arxiv_2207_14767.stability_guarantee_closed_loop_repaired`,
  `Papers.arxiv_2207_14767.stability_guarantee_closed_loop_of_trigger_le`,
  `Papers.arxiv_2207_14767.solves_online_switched_controller_problem`,
  `Papers.arxiv_2207_14767.satisfiesISSEstimate_of_closedLoop`.

## Source correspondence

- Problem 1 (`\label{problem}`, `\label{ISS-estimate_0}`):
  `Papers.arxiv_2207_14767.SatisfiesISSEstimate`,
  `Papers.arxiv_2207_14767.solves_online_switched_controller_problem`,
  `Papers.arxiv_2207_14767.satisfiesISSEstimate_of_closedLoop`.
- Theorem 4.1 (`\label{thm:stability_control}`, `\label{ADT_AAT_condition}`,
  `\label{ISS-estimate}`, `\label{eq:a-b}`):
  `Papers.arxiv_2207_14767.effectiveJumpFactor`,
  `Papers.arxiv_2207_14767.stabilityRate`,
  `Papers.arxiv_2207_14767.stabilityOffset`,
  `Papers.arxiv_2207_14767.HasStabilityRateCondition`,
  `Papers.arxiv_2207_14767.exists_stabilityRateCondition_feasible`,
  `Papers.arxiv_2207_14767.stability_guarantee_closed_loop_repaired`,
  `Papers.arxiv_2207_14767.stability_guarantee_closed_loop_of_trigger_le`.
- Extended Lyapunov analysis for Theorem 4.1:
  `Papers.arxiv_2207_14767.noncausalCtrlMode`,
  `Papers.arxiv_2207_14767.timerWeight`,
  `Papers.arxiv_2207_14767.extendedLyap`,
  `Papers.arxiv_2207_14767.uniform_one_step_inequality_W`,
  `Papers.arxiv_2207_14767.discrete_comparison_linear`.

## Formalization notes

Two omissions in the statement of Theorem 4.1 (`\label{thm:stability_control}`) of
`arXiv:2207.14767v2` are repaired (with closed-loop counterexamples formalized in
`Papers.arxiv_2207_14767.Counterexamples`):
1. Theorem 4.1 only states `\lambda_u > 0` (`\label{LMI_for_MD}`), permitting `\lambda_u < \lambda`.
   Requiring `\lambda \leq \lambda_u` ensures that `timerWeight` is nondecreasing in `\tau_a`,
   `stabilityRate` lies in `(\lambda, 1)`, and mode-detection amplification remains bounded by
   `stabilityOffset`; when `\lambda_u < \lambda`, `\eqref{ISS-estimate}` can fail.
2. During a stabilization trigger step `t` (`isMD t = false`, `isMD (t + 1) = true`), the controller
   applies the stale gain `K_{\sigma_d(t)}` to the newly switched plant mode `(A_{\sigma(t)},
   B_{\sigma(t)})` while `V` jumps to `P_{\sigma_d(t+1)}`; `modeJumpFactor P` (`\label{def:mu}`)
   alone does not bound this one-step jump, whereas `effectiveJumpFactor A B K P =
   max (modeJumpFactor P) (triggerJumpFactor A B K P)` bounds both jumps uniformly.
-/

@[expose] public section

noncomputable section

open Matrix Real
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_14767

/-! ### Noncausal Controller Switching Signal -/

section NoncausalMode

/-- Noncausal controller switching signal `σ_d(t)`: during any stabilization step `isMD t = false`,
it equals `σ_ctrl t`; during any mode-detection step `isMD t = true`, it anticipates the mode
`σ_ctrl t₁` determined at the first subsequent stabilization step `t₁ > t` (defaulting to
`σ_ctrl 0` if mode detection never exits). -/
def noncausalCtrlMode {p : ℕ} (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p) (t : ℕ) : Fin p :=
  if isMD t = false then σ_ctrl t
  else
    @dite (Fin p) (∃ s : ℕ, t < s ∧ isMD s = false) (Classical.propDecidable _)
      (fun h ↦ σ_ctrl (@Nat.find (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) h))
      (fun _ ↦ σ_ctrl 0)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».noncausalCtrlMode`. -/
lemma noncausalCtrlMode_def {p : ℕ} (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p) (t : ℕ) :
    noncausalCtrlMode isMD σ_ctrl t =
      if isMD t = false then σ_ctrl t
      else
        @dite (Fin p) (∃ s : ℕ, t < s ∧ isMD s = false) (Classical.propDecidable _)
          (fun h ↦ σ_ctrl (@Nat.find (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) h))
          (fun _ ↦ σ_ctrl 0) := rfl

/-- During any stabilization step `isMD t = false`, `noncausalCtrlMode` equals `σ_ctrl t`. -/
@[simp, grind =]
lemma noncausalCtrlMode_of_not_isMD {p : ℕ} {isMD : ℕ → Bool} (σ_ctrl : ℕ → Fin p) {t : ℕ}
    (ht : isMD t = false) :
    noncausalCtrlMode isMD σ_ctrl t = σ_ctrl t := by
  rw [noncausalCtrlMode_def, ite_eq_left ht]

/-- Across any mode-detection step `isMD t = true` followed by an eventual stabilization step,
`noncausalCtrlMode` remains constant from `t` to `t + 1`. -/
theorem noncausalCtrlMode_eq_of_isMD_step {p : ℕ} {isMD : ℕ → Bool} (σ_ctrl : ℕ → Fin p) {t : ℕ}
    (ht : isMD t = true) (hex : ∃ s : ℕ, t < s ∧ isMD s = false) :
    noncausalCtrlMode isMD σ_ctrl (t + 1) = noncausalCtrlMode isMD σ_ctrl t := by
  classical
  have ht_ne : isMD t ≠ false := by simp [ht]
  have hfind_t :
      noncausalCtrlMode isMD σ_ctrl t =
        σ_ctrl (@Nat.find (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex) := by
    rw [noncausalCtrlMode_def, ite_eq_right ht_ne, dite_eq_left hex]
  by_cases ht1 : isMD (t + 1) = false
  · rw [noncausalCtrlMode_of_not_isMD σ_ctrl ht1, hfind_t]
    congr 1
    have hspec := @Nat.find_spec (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
    have hmin := @Nat.find_min' (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
      (t + 1) ⟨Nat.lt_succ_self t, ht1⟩
    omega
  · have ht1_true : isMD (t + 1) = true := Bool.eq_true_of_not_eq_false ht1
    have hex1 : ∃ s : ℕ, t + 1 < s ∧ isMD s = false := by
      obtain ⟨s, hts, hs⟩ := hex
      refine ⟨s, ?_, hs⟩
      by_cases hseq : s = t + 1
      · subst hseq; simp [ht1_true] at hs
      · omega
    have hfind_t1 :
        noncausalCtrlMode isMD σ_ctrl (t + 1) =
          σ_ctrl (@Nat.find (fun s ↦ t + 1 < s ∧ isMD s = false) (Classical.decPred _) hex1) := by
      rw [noncausalCtrlMode_def, ite_eq_right ht1, dite_eq_left hex1]
    rw [hfind_t1, hfind_t]
    congr 1
    set s₀ := @Nat.find (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
    set s₁ := @Nat.find (fun s ↦ t + 1 < s ∧ isMD s = false) (Classical.decPred _) hex1
    have hs₀_spec := @Nat.find_spec (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
    have hs₁_spec := @Nat.find_spec (fun s ↦ t + 1 < s ∧ isMD s = false) (Classical.decPred _) hex1
    have hs₀_gt : t + 1 < s₀ := by
      by_cases hseq : s₀ = t + 1
      · have : isMD (t + 1) = false := hseq ▸ hs₀_spec.2
        simp [ht1_true] at this
      · omega
    have hle1 : s₁ ≤ s₀ :=
      @Nat.find_min' (fun s ↦ t + 1 < s ∧ isMD s = false) (Classical.decPred _) hex1
        s₀ ⟨hs₀_gt, hs₀_spec.2⟩
    have hle2 : s₀ ≤ s₁ :=
      @Nat.find_min' (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
        s₁ ⟨by omega, hs₁_spec.2⟩
    omega

/-- Along a closed-loop trajectory under `IsConsistentModeInit` and `HasNoMDModeSwitch`, at any
mode-detection step `isMD t = true` followed by an eventual stabilization step, the plant mode
`σ t` coincides with `noncausalCtrlMode isMD σ_ctrl t`. -/
theorem noncausalCtrlMode_mode_eq {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam u_max : ℝ} {σ : ℕ → Fin p} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {isMD : ℕ → Bool} {σ_ctrl : ℕ → Fin p}
    (htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hnomd : HasNoMDModeSwitch σ isMD)
    {t : ℕ} (ht : isMD t = true) (hex : ∃ s : ℕ, t < s ∧ isMD s = false) :
    σ t = noncausalCtrlMode isMD σ_ctrl t := by
  classical
  have ht_ne : isMD t ≠ false := by simp [ht]
  rw [noncausalCtrlMode_def, ite_eq_right ht_ne, dite_eq_left hex]
  set t₁ := @Nat.find (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
  have ht₁_spec := @Nat.find_spec (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
  have hmd_Icc : ∀ s, t ≤ s → s ≤ t₁ - 1 → isMD s = true := by
    intro s hts hs1
    rcases eq_or_lt_of_le hts with rfl | hlt
    · exact ht
    · by_contra hnot
      have hfalse : isMD s = false := Bool.eq_false_iff.mpr hnot
      have hmin := @Nat.find_min' (fun s ↦ t < s ∧ isMD s = false) (Classical.decPred _) hex
        s ⟨hlt, hfalse⟩
      omega
  have hprev_true : isMD (t₁ - 1) = true := hmd_Icc (t₁ - 1) (by omega) le_rfl
  have hsucc_eq : t₁ - 1 + 1 = t₁ := by omega
  have hdet : σ_ctrl t₁ = σ (t₁ - 1) := by
    have hd := htraj.detected_mode_eq hcons hnomd hprev_true (by simpa [hsucc_eq] using ht₁_spec.2)
    simpa [hsucc_eq] using hd
  have ht_le : t ≤ t₁ - 1 := by omega
  have hσ_const : σ (t₁ - 1) = σ t := hnomd.const_on_Icc ht_le hmd_Icc
  exact hσ_const.symm.trans hdet.symm

end NoncausalMode

/-! ### Stability Rate, Offset, and ADT/AAT Trade-off Condition -/

section StabilityParameters

/-- Effective one-step Lyapunov jump factor `max (modeJumpFactor P) (triggerJumpFactor A B K P)`,
uniformly bounding both mode-switch matrix ratios and stale-gain trigger steps. -/
def effectiveJumpFactor {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (modeJumpFactor P) (triggerJumpFactor A B K P)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».effectiveJumpFactor`. -/
lemma effectiveJumpFactor_def {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    effectiveJumpFactor A B K P = max (modeJumpFactor P) (triggerJumpFactor A B K P) := rfl

/-- `Papers.«arxiv-2207.14767».effectiveJumpFactor` is always at least `1`. -/
lemma one_le_effectiveJumpFactor {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    1 ≤ effectiveJumpFactor A B K P :=
  (one_le_triggerJumpFactor A B K P).trans (le_max_right _ _)

/-- Closed-loop contraction rate `a := λ * (μ / λ)^(1 / τ) * (λ_u / λ)^η`. -/
def stabilityRate (lam lam_u μ τ η : ℝ) : ℝ :=
  lam * (μ / lam) ^ (1 / τ) * (lam_u / lam) ^ η

/-- Definitional expansion of `Papers.«arxiv-2207.14767».stabilityRate`. -/
lemma stabilityRate_def (lam lam_u μ τ η : ℝ) :
    stabilityRate lam lam_u μ τ η = lam * (μ / lam) ^ (1 / τ) * (lam_u / lam) ^ η := rfl

/-- Closed-loop transient/disturbance amplification factor
`b := (μ / λ)^(1 / τ + N₀) * (λ_u / λ)^(η + T₀)`. -/
def stabilityOffset (lam lam_u μ N₀ τ T₀ η : ℝ) : ℝ :=
  (μ / lam) ^ (1 / τ + N₀) * (lam_u / lam) ^ (η + T₀)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».stabilityOffset`. -/
lemma stabilityOffset_def (lam lam_u μ N₀ τ T₀ η : ℝ) :
    stabilityOffset lam lam_u μ N₀ τ T₀ η =
      (μ / lam) ^ (1 / τ + N₀) * (lam_u / lam) ^ (η + T₀) := rfl

/-- ADT/AAT stability trade-off inequality:
`(1 - log λ_u / log λ) * η + (1 - log μ / log λ) * (1 / τ) < 1`. -/
def HasStabilityRateCondition (lam lam_u μ τ η : ℝ) : Prop :=
  (1 - Real.log lam_u / Real.log lam) * η + (1 - Real.log μ / Real.log lam) * (1 / τ) < 1

/-- Definitional expansion of `Papers.«arxiv-2207.14767».HasStabilityRateCondition`. -/
lemma hasStabilityRateCondition_def (lam lam_u μ τ η : ℝ) :
    HasStabilityRateCondition lam lam_u μ τ η =
      ((1 - Real.log lam_u / Real.log lam) * η +
        (1 - Real.log μ / Real.log lam) * (1 / τ) < 1) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».HasStabilityRateCondition`. -/
@[simp, grind =]
lemma hasStabilityRateCondition_iff (lam lam_u μ τ η : ℝ) :
    HasStabilityRateCondition lam lam_u μ τ η ↔
      (1 - Real.log lam_u / Real.log lam) * η +
        (1 - Real.log μ / Real.log lam) * (1 / τ) < 1 := Iff.rfl

/-- Strict positivity of `Papers.«arxiv-2207.14767».stabilityRate`. -/
lemma stabilityRate_pos {lam lam_u μ : ℝ} (hlam : 0 < lam) (hlam_u : 0 < lam_u) (hμ : 0 < μ)
    (τ η : ℝ) : 0 < stabilityRate lam lam_u μ τ η :=
  mul_pos (mul_pos hlam (rpow_pos_of_pos (div_pos hμ hlam) _))
    (rpow_pos_of_pos (div_pos hlam_u hlam) _)

/-- Strict positivity of `Papers.«arxiv-2207.14767».stabilityOffset`. -/
lemma stabilityOffset_pos {lam lam_u μ : ℝ} (hlam : 0 < lam) (hlam_u : 0 < lam_u) (hμ : 0 < μ)
    (N₀ τ T₀ η : ℝ) : 0 < stabilityOffset lam lam_u μ N₀ τ T₀ η :=
  mul_pos (rpow_pos_of_pos (div_pos hμ hlam) _) (rpow_pos_of_pos (div_pos hlam_u hlam) _)

/-- Lower bound `lam < stabilityRate lam lam_u μ τ η` under `lam ∈ (0, 1)`, `lam ≤ lam_u`,
`1 ≤ μ`, `0 < τ`, and `0 ≤ η`. -/
theorem stabilityRate_gt_lam {lam lam_u μ τ η : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_u : lam ≤ lam_u) (hμ : 1 ≤ μ) (hτ : 0 < τ) (hη : 0 ≤ η) :
    lam < stabilityRate lam lam_u μ τ η := by
  have hμ_gt : 1 < μ / lam := (one_lt_div hlam0).mpr (hlam1.trans_le hμ)
  have hlamu_ge : 1 ≤ lam_u / lam := (one_le_div hlam0).mpr hlam_u
  have hpow1 : 1 < (μ / lam) ^ (1 / τ) := Real.one_lt_rpow hμ_gt (one_div_pos.mpr hτ)
  have hpow2 : 1 ≤ (lam_u / lam) ^ η := Real.one_le_rpow hlamu_ge hη
  have hprod : 1 < (μ / lam) ^ (1 / τ) * (lam_u / lam) ^ η :=
    lt_of_lt_of_le hpow1 (le_mul_of_one_le_right (zero_le_one.trans hpow1.le) hpow2)
  rw [stabilityRate_def, mul_assoc]
  exact lt_mul_of_one_lt_right hlam0 hprod

/-- Upper bound `stabilityRate lam lam_u μ τ η < 1` under `lam ∈ (0, 1)`, `0 < lam_u`, `0 < μ`,
and `HasStabilityRateCondition lam lam_u μ τ η`. -/
theorem stabilityRate_lt_one {lam lam_u μ τ η : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_u : 0 < lam_u) (hμ : 0 < μ) (hcond : HasStabilityRateCondition lam lam_u μ τ η) :
    stabilityRate lam lam_u μ τ η < 1 := by
  have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  have hlog_ne : Real.log lam ≠ 0 := hlog_neg.ne
  have ha_pos : 0 < stabilityRate lam lam_u μ τ η := stabilityRate_pos hlam0 hlam_u hμ τ η
  have hlog_a :
      Real.log (stabilityRate lam lam_u μ τ η) =
        Real.log lam *
          (1 - ((1 - Real.log lam_u / Real.log lam) * η +
            (1 - Real.log μ / Real.log lam) * (1 / τ))) := by
    rw [stabilityRate_def,
      Real.log_mul (mul_ne_zero hlam0.ne' (rpow_pos_of_pos (div_pos hμ hlam0) _).ne')
        (rpow_pos_of_pos (div_pos hlam_u hlam0) _).ne',
      Real.log_mul hlam0.ne' (rpow_pos_of_pos (div_pos hμ hlam0) _).ne',
      Real.log_rpow (div_pos hμ hlam0), Real.log_rpow (div_pos hlam_u hlam0),
      Real.log_div hμ.ne' hlam0.ne', Real.log_div hlam_u.ne' hlam0.ne']
    field_simp [hlog_ne]
    ring
  have hlog_a_neg : Real.log (stabilityRate lam lam_u μ τ η) < 0 := by
    rw [hlog_a]
    exact mul_neg_of_neg_of_pos hlog_neg (sub_pos.mpr hcond)
  rw [← Real.exp_zero]
  exact (Real.log_lt_iff_lt_exp ha_pos).mp (by simpa using hlog_a_neg)

/-- Membership `stabilityRate lam lam_u μ τ η ∈ Set.Ioo lam 1`. -/
theorem stabilityRate_mem_Ioo {lam lam_u μ τ η : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_u : lam ≤ lam_u) (hμ : 1 ≤ μ) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hcond : HasStabilityRateCondition lam lam_u μ τ η) :
    stabilityRate lam lam_u μ τ η ∈ Set.Ioo lam 1 :=
  ⟨stabilityRate_gt_lam hlam0 hlam1 hlam_u hμ hτ hη,
    stabilityRate_lt_one hlam0 hlam1 (hlam0.trans_le hlam_u) (zero_lt_one.trans_le hμ) hcond⟩

/-- Uniform feasibility of `Papers.«arxiv-2207.14767».HasStabilityRateCondition` (and hence
`stabilityRate lam lam_u μ τ η < 1`) for sufficiently large average dwell time `τ` and sufficiently
small average activation fraction `η` when `0 < lam < 1`, `0 < lam_u`, and `1 ≤ μ`. -/
theorem exists_stabilityRateCondition_feasible {lam lam_u μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_u : 0 < lam_u) (hμ : 1 ≤ μ) :
    ∃ τ₀ η₀ : ℝ, 1 ≤ τ₀ ∧ 0 < η₀ ∧ η₀ < 1 ∧
      ∀ τ η : ℝ, τ₀ ≤ τ → 0 ≤ η → η ≤ η₀ →
        HasStabilityRateCondition lam lam_u μ τ η ∧ stabilityRate lam lam_u μ τ η < 1 := by
  let c₁ : ℝ := |1 - Real.log lam_u / Real.log lam| + 1
  let c₂ : ℝ := |1 - Real.log μ / Real.log lam| + 1
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  let τ₀ : ℝ := max 1 (3 * c₂)
  let η₀ : ℝ := min (1 / 2) (1 / (3 * c₁))
  refine ⟨τ₀, η₀, le_max_left _ _, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), fun τ η hτ hη0 hη1 ↦ ?_⟩
  have hcond : HasStabilityRateCondition lam lam_u μ τ η := by
    rw [hasStabilityRateCondition_iff]
    have hτ_pos : 0 < τ := (lt_of_lt_of_le zero_lt_one (le_max_left 1 (3 * c₂))).trans_le hτ
    have h1 : (1 - Real.log lam_u / Real.log lam) * η ≤ 1 / 3 := by
      have habs : 1 - Real.log lam_u / Real.log lam ≤ c₁ :=
        (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      calc (1 - Real.log lam_u / Real.log lam) * η
          ≤ c₁ * η := mul_le_mul_of_nonneg_right habs hη0
        _ ≤ c₁ * (1 / (3 * c₁)) :=
            mul_le_mul_of_nonneg_left (hη1.trans (min_le_right _ _)) hc₁_pos.le
        _ = 1 / 3 := by field_simp [hc₁_pos.ne']
    have h2 : (1 - Real.log μ / Real.log lam) * (1 / τ) ≤ 1 / 3 := by
      have habs : 1 - Real.log μ / Real.log lam ≤ c₂ :=
        (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      have hinv : 1 / τ ≤ 1 / (3 * c₂) :=
        one_div_le_one_div_of_le (by positivity) ((le_max_right 1 (3 * c₂)).trans hτ)
      calc (1 - Real.log μ / Real.log lam) * (1 / τ)
          ≤ c₂ * (1 / τ) := mul_le_mul_of_nonneg_right habs (one_div_nonneg.mpr hτ_pos.le)
        _ ≤ c₂ * (1 / (3 * c₂)) := mul_le_mul_of_nonneg_left hinv hc₂_pos.le
        _ = 1 / 3 := by field_simp [hc₂_pos.ne']
    linarith
  exact ⟨hcond, stabilityRate_lt_one hlam0 hlam1 hlam_u (zero_lt_one.trans_le hμ) hcond⟩

end StabilityParameters

/-! ### Extended Lyapunov Function and Discrete Comparison Principle -/

section ExtendedLyapunov

/-- Timer-dependent exponential weight `U(τ_d, τ_a) := (μ / λ)^τ_d * (λ_u / λ)^τ_a`. -/
def timerWeight (lam lam_u μ τ_d τ_a : ℝ) : ℝ :=
  (μ / lam) ^ τ_d * (lam_u / lam) ^ τ_a

/-- Definitional expansion of `Papers.«arxiv-2207.14767».timerWeight`. -/
lemma timerWeight_def (lam lam_u μ τ_d τ_a : ℝ) :
    timerWeight lam lam_u μ τ_d τ_a = (μ / lam) ^ τ_d * (lam_u / lam) ^ τ_a := rfl

/-- Uniform bounds `1 ≤ timerWeight lam lam_u μ τ_d τ_a ≤ (lam * b) / a` when `τ_d ∈ [0, N₀]` and
`τ_a ∈ [0, T₀]`. -/
theorem timerWeight_bounds {lam lam_u μ N₀ τ T₀ η τ_d τ_a : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_u : lam ≤ lam_u) (hμ : 1 ≤ μ)
    (hd : τ_d ∈ Set.Icc 0 N₀) (ha : τ_a ∈ Set.Icc 0 T₀) :
    1 ≤ timerWeight lam lam_u μ τ_d τ_a ∧
      timerWeight lam lam_u μ τ_d τ_a ≤
        (lam * stabilityOffset lam lam_u μ N₀ τ T₀ η) / stabilityRate lam lam_u μ τ η := by
  have hμ_ge : 1 ≤ μ / lam := (one_le_div hlam0).mpr (hlam1.le.trans hμ)
  have hlamu_ge : 1 ≤ lam_u / lam := (one_le_div hlam0).mpr hlam_u
  have hlow : 1 ≤ timerWeight lam lam_u μ τ_d τ_a :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hμ_ge hd.1) (Real.one_le_rpow hlamu_ge ha.1)
  have htop : timerWeight lam lam_u μ τ_d τ_a ≤ (μ / lam) ^ N₀ * (lam_u / lam) ^ T₀ :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le hμ_ge hd.2)
      (Real.rpow_le_rpow_of_exponent_le hlamu_ge ha.2)
      (rpow_nonneg (zero_le_one.trans hlamu_ge) _)
      (rpow_nonneg (zero_le_one.trans hμ_ge) _)
  have hid :
      (μ / lam) ^ N₀ * (lam_u / lam) ^ T₀ =
        (lam * stabilityOffset lam lam_u μ N₀ τ T₀ η) / stabilityRate lam lam_u μ τ η := by
    have hμ_pos : 0 < μ / lam := zero_lt_one.trans_le hμ_ge
    have hlamu_pos : 0 < lam_u / lam := zero_lt_one.trans_le hlamu_ge
    rw [stabilityOffset_def, stabilityRate_def, Real.rpow_add hμ_pos, Real.rpow_add hlamu_pos]
    have ha_ne : stabilityRate lam lam_u μ τ η ≠ 0 :=
      (stabilityRate_pos hlam0 (hlam0.trans_le hlam_u) (zero_lt_one.trans_le hμ) τ η).ne'
    rw [stabilityRate_def] at ha_ne
    field_simp [ha_ne]
  exact ⟨hlow, hid ▸ htop⟩

/-- Extended Lyapunov function `W(x, σ_d, τ_d, τ_a) := U(τ_d, τ_a) * (xᵀ P_{σ_d} x)`. -/
def extendedLyap {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam lam_u μ : ℝ) (x : Fin n → ℝ) (σ_d : Fin p) (τ_d τ_a : ℝ) : ℝ :=
  timerWeight lam lam_u μ τ_d τ_a * (x ⬝ᵥ P σ_d *ᵥ x)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».extendedLyap`. -/
lemma extendedLyap_def {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (lam lam_u μ : ℝ) (x : Fin n → ℝ) (σ_d : Fin p) (τ_d τ_a : ℝ) :
    extendedLyap P lam lam_u μ x σ_d τ_d τ_a =
      timerWeight lam lam_u μ τ_d τ_a * (x ⬝ᵥ P σ_d *ᵥ x) := rfl

private lemma timerWeight_trigger_step {lam lam_u μ τ η τ_d τ_a τ_d' τ_a' : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_u : lam ≤ lam_u) (hμ : 1 ≤ μ)
    (hd : τ_d' = τ_d + 1 / τ - 1) (ha_hi : τ_a' ≤ τ_a + η) :
    timerWeight lam lam_u μ τ_d' τ_a' ≤
      (stabilityRate lam lam_u μ τ η / μ) * timerWeight lam lam_u μ τ_d τ_a := by
  have hμ_ge : 1 ≤ μ / lam := (one_le_div hlam0).mpr (hlam1.le.trans hμ)
  have hlamu_ge : 1 ≤ lam_u / lam := (one_le_div hlam0).mpr hlam_u
  have hμ_pos : 0 < μ / lam := zero_lt_one.trans_le hμ_ge
  have hlamu_pos : 0 < lam_u / lam := zero_lt_one.trans_le hlamu_ge
  have ha_pow : (lam_u / lam) ^ τ_a' ≤ (lam_u / lam) ^ (τ_a + η) :=
    Real.rpow_le_rpow_of_exponent_le hlamu_ge ha_hi
  have hd_eq : τ_d' = τ_d + (1 / τ - 1) := by linarith
  calc timerWeight lam lam_u μ τ_d' τ_a'
      = (μ / lam) ^ (τ_d + (1 / τ - 1)) * (lam_u / lam) ^ τ_a' := by
          rw [timerWeight_def, hd_eq]
    _ ≤ (μ / lam) ^ (τ_d + (1 / τ - 1)) * (lam_u / lam) ^ (τ_a + η) :=
          mul_le_mul_of_nonneg_left ha_pow (rpow_nonneg hμ_pos.le _)
    _ = ((μ / lam) ^ τ_d * ((μ / lam) ^ (1 / τ) / (μ / lam))) *
          ((lam_u / lam) ^ τ_a * (lam_u / lam) ^ η) := by
          rw [Real.rpow_add hμ_pos, Real.rpow_sub hμ_pos, Real.rpow_one, Real.rpow_add hlamu_pos]
    _ = (stabilityRate lam lam_u μ τ η / μ) * timerWeight lam lam_u μ τ_d τ_a := by
          rw [stabilityRate_def, timerWeight_def]
          have hμ0 : μ ≠ 0 := (zero_lt_one.trans_le hμ).ne'
          field_simp [hlam0.ne', hμ0]

private lemma timerWeight_md_step {lam lam_u μ τ η τ_d τ_a τ_d' τ_a' : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_u : lam ≤ lam_u) (hμ : 1 ≤ μ)
    (hd_hi : τ_d' ≤ τ_d + 1 / τ) (ha : τ_a' = τ_a + η - 1) :
    timerWeight lam lam_u μ τ_d' τ_a' ≤
      (stabilityRate lam lam_u μ τ η / lam_u) * timerWeight lam lam_u μ τ_d τ_a := by
  have hμ_ge : 1 ≤ μ / lam := (one_le_div hlam0).mpr (hlam1.le.trans hμ)
  have hlamu_ge : 1 ≤ lam_u / lam := (one_le_div hlam0).mpr hlam_u
  have hμ_pos : 0 < μ / lam := zero_lt_one.trans_le hμ_ge
  have hlamu_pos : 0 < lam_u / lam := zero_lt_one.trans_le hlamu_ge
  have hd_pow : (μ / lam) ^ τ_d' ≤ (μ / lam) ^ (τ_d + 1 / τ) :=
    Real.rpow_le_rpow_of_exponent_le hμ_ge hd_hi
  have ha_eq : τ_a' = τ_a + (η - 1) := by linarith
  calc timerWeight lam lam_u μ τ_d' τ_a'
      = (μ / lam) ^ τ_d' * (lam_u / lam) ^ (τ_a + (η - 1)) := by
          rw [timerWeight_def, ha_eq]
    _ ≤ (μ / lam) ^ (τ_d + 1 / τ) * (lam_u / lam) ^ (τ_a + (η - 1)) :=
          mul_le_mul_of_nonneg_right hd_pow (rpow_nonneg hlamu_pos.le _)
    _ = ((μ / lam) ^ τ_d * (μ / lam) ^ (1 / τ)) *
          ((lam_u / lam) ^ τ_a * ((lam_u / lam) ^ η / (lam_u / lam))) := by
          rw [Real.rpow_add hμ_pos, Real.rpow_add hlamu_pos, Real.rpow_sub hlamu_pos,
            Real.rpow_one]
    _ = (stabilityRate lam lam_u μ τ η / lam_u) * timerWeight lam lam_u μ τ_d τ_a := by
          rw [stabilityRate_def, timerWeight_def]
          have hlamu0 : lam_u ≠ 0 := (hlam0.trans_le hlam_u).ne'
          field_simp [hlam0.ne', hlamu0]

private lemma timerWeight_stab_step {lam lam_u μ τ η τ_d τ_a τ_d' τ_a' : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_u : lam ≤ lam_u) (hμ : 1 ≤ μ)
    (hd_hi : τ_d' ≤ τ_d + 1 / τ) (ha_hi : τ_a' ≤ τ_a + η) :
    timerWeight lam lam_u μ τ_d' τ_a' ≤
      (stabilityRate lam lam_u μ τ η / lam) * timerWeight lam lam_u μ τ_d τ_a := by
  have hμ_ge : 1 ≤ μ / lam := (one_le_div hlam0).mpr (hlam1.le.trans hμ)
  have hlamu_ge : 1 ≤ lam_u / lam := (one_le_div hlam0).mpr hlam_u
  have hμ_pos : 0 < μ / lam := zero_lt_one.trans_le hμ_ge
  have hlamu_pos : 0 < lam_u / lam := zero_lt_one.trans_le hlamu_ge
  have hd_pow : (μ / lam) ^ τ_d' ≤ (μ / lam) ^ (τ_d + 1 / τ) :=
    Real.rpow_le_rpow_of_exponent_le hμ_ge hd_hi
  have ha_pow : (lam_u / lam) ^ τ_a' ≤ (lam_u / lam) ^ (τ_a + η) :=
    Real.rpow_le_rpow_of_exponent_le hlamu_ge ha_hi
  calc timerWeight lam lam_u μ τ_d' τ_a'
      ≤ (μ / lam) ^ (τ_d + 1 / τ) * (lam_u / lam) ^ (τ_a + η) :=
        mul_le_mul hd_pow ha_pow (rpow_nonneg hlamu_pos.le _) (rpow_nonneg hμ_pos.le _)
    _ = ((μ / lam) ^ τ_d * (μ / lam) ^ (1 / τ)) *
          ((lam_u / lam) ^ τ_a * (lam_u / lam) ^ η) := by
        rw [Real.rpow_add hμ_pos, Real.rpow_add hlamu_pos]
    _ = (stabilityRate lam lam_u μ τ η / lam) * timerWeight lam lam_u μ τ_d τ_a := by
        rw [stabilityRate_def, timerWeight_def]
        field_simp [hlam0.ne']

/-- Three-case one-step dissipation inequality for the extended Lyapunov function
`W(t) = extendedLyap P lam lam_u μ (x t) (σ_d t) (τ_d t) (τ_a t)`:
`W (t + 1) ≤ a * W t + b * (k * u_max ^ 2)` for every `t : ℕ`. -/
theorem uniform_one_step_inequality_W {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam lam_u k u_max N₀ τ T₀ η : ℝ} {σ : ℕ → Fin p} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {isMD : ℕ → Bool} {σ_ctrl : ℕ → Fin p} {τ_d τ_a : ℕ → ℝ}
    (htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hnomd : HasNoMDModeSwitch σ isMD)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_u : lam ≤ lam_u) (hk : 0 < k) (hu_max : 0 ≤ u_max)
    (hP : ∀ i, (P i).PosDef)
    (hLMI : ∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k)
    (hτ_d : IsADTTimer (shiftedTriggerSet (mdStartSet isMD)) N₀ τ τ_d)
    (hτ_a : IsAATTimer (mdPhaseSet isMD) T₀ η τ_a) (t : ℕ) :
    let μ := effectiveJumpFactor A B K P
    let a := stabilityRate lam lam_u μ τ η
    let b := stabilityOffset lam lam_u μ N₀ τ T₀ η
    let σ_d := noncausalCtrlMode isMD σ_ctrl
    extendedLyap P lam lam_u μ (x (t + 1)) (σ_d (t + 1)) (τ_d (t + 1)) (τ_a (t + 1)) ≤
      a * extendedLyap P lam lam_u μ (x t) (σ_d t) (τ_d t) (τ_a t) + b * (k * u_max ^ 2) := by
  intro μ a b σ_d
  have hμ : 1 ≤ μ := one_le_effectiveJumpFactor A B K P
  have ha_pos : 0 < a :=
    stabilityRate_pos hlam0 (hlam0.trans_le hlam_u) (zero_lt_one.trans_le hμ) τ η
  have hb_pos : 0 < b :=
    stabilityOffset_pos hlam0 (hlam0.trans_le hlam_u) (zero_lt_one.trans_le hμ) N₀ τ T₀ η
  have hr_nn : 0 ≤ b * (k * u_max ^ 2) := mul_nonneg hb_pos.le (mul_nonneg hk.le (sq_nonneg _))
  have hU_bds := timerWeight_bounds (N₀ := N₀) (τ := τ) (T₀ := T₀) (η := η)
    hlam0 hlam1 hlam_u hμ (hτ_d.1 t) (hτ_a.1 t)
  have hU_nn : 0 ≤ timerWeight lam lam_u μ (τ_d t) (τ_a t) := zero_le_one.trans hU_bds.1
  have hU1_nn : 0 ≤ timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) :=
    zero_le_one.trans
      (timerWeight_bounds (N₀ := N₀) (τ := τ) (T₀ := T₀) (η := η)
        hlam0 hlam1 hlam_u hμ (hτ_d.1 (t + 1)) (hτ_a.1 (t + 1))).1
  have hV_nn : 0 ≤ x t ⬝ᵥ P (σ_d t) *ᵥ x t := by
    simpa only [star_trivial] using (hP (σ_d t)).posSemidef.dotProduct_mulVec_nonneg (x t)
  cases hmdt : isMD t
  · -- Stabilization step `isMD t = false`
    have hnot_md : t ∉ mdPhaseSet isMD := by simp [hmdt]
    have ha_flow := hτ_a.2.2 t hnot_md
    have hσd_t : σ_d t = σ_ctrl t := noncausalCtrlMode_of_not_isMD σ_ctrl hmdt
    cases hmdt1 : isMD (t + 1)
    · -- Case 3: stays in stabilization (`isMD t = false`, `isMD (t + 1) = false`)
      have hnot_trig : t ∉ shiftedTriggerSet (mdStartSet isMD) := by
        simp [hmdt1]
      have hd_flow := hτ_d.2.2 t hnot_trig
      obtain ⟨hctrl_eq, hdec⟩ := htraj.decay_of_stab_stay hmdt hmdt1
      have hσd_t1 : σ_d (t + 1) = σ_ctrl t := by
        dsimp only [σ_d]
        rw [noncausalCtrlMode_of_not_isMD σ_ctrl hmdt1, hctrl_eq]
      have hV_step : x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1) ≤
          lam * (x t ⬝ᵥ P (σ_d t) *ᵥ x t) := by
        rw [hσd_t1, hσd_t]
        exact hdec
      have hU_step :
          timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) ≤
            (a / lam) * timerWeight lam lam_u μ (τ_d t) (τ_a t) :=
        timerWeight_stab_step hlam0 hlam1 hlam_u hμ hd_flow.2 ha_flow.2
      have hW_step :
          extendedLyap P lam lam_u μ (x (t + 1)) (σ_d (t + 1)) (τ_d (t + 1)) (τ_a (t + 1)) ≤
            a * extendedLyap P lam lam_u μ (x t) (σ_d t) (τ_d t) (τ_a t) := by
        rw [extendedLyap_def, extendedLyap_def]
        calc timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) *
                (x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1))
            ≤ ((a / lam) * timerWeight lam lam_u μ (τ_d t) (τ_a t)) *
                (lam * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) :=
              mul_le_mul hU_step hV_step
                (by simpa only [star_trivial] using
                  (hP (σ_d (t + 1))).posSemidef.dotProduct_mulVec_nonneg _)
                (mul_nonneg (div_nonneg ha_pos.le hlam0.le) hU_nn)
          _ = a * (timerWeight lam lam_u μ (τ_d t) (τ_a t) * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) := by
              field_simp [hlam0.ne']
      linarith
    · -- Case 1: stabilization trigger step (`isMD t = false`, `isMD (t + 1) = true`)
      have htrig : t ∈ shiftedTriggerSet (mdStartSet isMD) := by
        rw [mem_shiftedTriggerSet_iff, mem_mdStartSet_iff]
        exact Or.inr ⟨t, rfl, hmdt, hmdt1⟩
      have hd_jump := hτ_d.2.1 t htrig
      have hu_t : u t = K (σ_ctrl t) *ᵥ x t := htraj.u_eq_of_not_isMD hmdt
      have hx_t1 : x (t + 1) = A (σ t) *ᵥ x t + B (σ t) *ᵥ (K (σ_ctrl t) *ᵥ x t) := by
        rw [htraj.state_succ t, hu_t]
      have hV_trig :
          x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1) ≤
            μ * (x t ⬝ᵥ P (σ_d t) *ᵥ x t) := by
        rw [hx_t1, hσd_t]
        have hq :=
          @quad_trigger_le_triggerJumpFactor_mul n m p A B K P hP
            (σ_ctrl t) (σ t) (σ_d (t + 1)) (x t)
        have htrig_le : triggerJumpFactor A B K P ≤ μ := le_max_right _ _
        exact hq.trans (mul_le_mul_of_nonneg_right htrig_le
          (by simpa only [star_trivial] using
            (hP (σ_ctrl t)).posSemidef.dotProduct_mulVec_nonneg (x t)))
      have hU_step :
          timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) ≤
            (a / μ) * timerWeight lam lam_u μ (τ_d t) (τ_a t) :=
        timerWeight_trigger_step hlam0 hlam1 hlam_u hμ hd_jump ha_flow.2
      have hW_step :
          extendedLyap P lam lam_u μ (x (t + 1)) (σ_d (t + 1)) (τ_d (t + 1)) (τ_a (t + 1)) ≤
            a * extendedLyap P lam lam_u μ (x t) (σ_d t) (τ_d t) (τ_a t) := by
        rw [extendedLyap_def, extendedLyap_def]
        have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ
        calc timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) *
                (x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1))
            ≤ ((a / μ) * timerWeight lam lam_u μ (τ_d t) (τ_a t)) *
                (μ * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) :=
              mul_le_mul hU_step hV_trig
                (by simpa only [star_trivial] using
                  (hP (σ_d (t + 1))).posSemidef.dotProduct_mulVec_nonneg _)
                (mul_nonneg (div_nonneg ha_pos.le hμ_pos.le) hU_nn)
          _ = a * (timerWeight lam lam_u μ (τ_d t) (τ_a t) * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) := by
              field_simp [hμ_pos.ne']
      linarith
  · -- Case 2: mode-detection step (`isMD t = true`)
    have hmd_mem : t ∈ mdPhaseSet isMD := by simp [hmdt]
    have hnot_trig : t ∉ shiftedTriggerSet (mdStartSet isMD) := by
      rw [mem_shiftedTriggerSet_iff, mem_mdStartSet_iff]
      rintro (⟨h0, _⟩ | ⟨t', ht', hfalse, _⟩)
      · omega
      · have : t' = t := by omega
        subst this
        simp [hmdt] at hfalse
    have hd_flow := hτ_d.2.2 t hnot_trig
    have ha_jump := hτ_a.2.1 t hmd_mem
    obtain ⟨t₁, ht_lt, _, ht₁_false⟩ :=
      htraj.md_duration_le_n_add_m_add_one hinit2 hcons hnomd hmdt
    have hex : ∃ s : ℕ, t < s ∧ isMD s = false := ⟨t₁, ht_lt, ht₁_false⟩
    have hσd_eq : σ_d (t + 1) = σ_d t := noncausalCtrlMode_eq_of_isMD_step σ_ctrl hmdt hex
    have hσ_eq : σ t = σ_d t := noncausalCtrlMode_mode_eq htraj hcons hnomd hmdt hex
    have hu_norm : ‖WithLp.toLp 2 (u t)‖ ≤ u_max := htraj.norm_u_le_of_isMD hmdt hu_max
    have hu_sq : ‖WithLp.toLp 2 (u t)‖ ^ 2 ≤ u_max ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (u t))]
    have hV_step :
        x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1) ≤
          lam_u * (x t ⬝ᵥ P (σ_d t) *ᵥ x t) + k * u_max ^ 2 := by
      rw [hσd_eq, htraj.state_succ t, hσ_eq]
      have hq := md_quad_le_of_mdLMI (hP (σ_d t)) (hLMI (σ_d t)) (x t) (u t)
      have hk_bd : k * ‖WithLp.toLp 2 (u t)‖ ^ 2 ≤ k * u_max ^ 2 :=
        mul_le_mul_of_nonneg_left hu_sq hk.le
      linarith
    have hU_step :
        timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) ≤
          (a / lam_u) * timerWeight lam lam_u μ (τ_d t) (τ_a t) :=
      timerWeight_md_step hlam0 hlam1 hlam_u hμ hd_flow.2 ha_jump
    have hU_coeff :
        timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) ≤ b := by
      have hlamu_pos : 0 < lam_u := hlam0.trans_le hlam_u
      calc timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1))
          ≤ (a / lam_u) * timerWeight lam lam_u μ (τ_d t) (τ_a t) := hU_step
        _ ≤ (a / lam_u) * ((lam * b) / a) :=
            mul_le_mul_of_nonneg_left hU_bds.2 (div_nonneg ha_pos.le hlamu_pos.le)
        _ = (lam / lam_u) * b := by
            field_simp [ha_pos.ne', hlamu_pos.ne']
        _ ≤ 1 * b :=
            mul_le_mul_of_nonneg_right ((div_le_one hlamu_pos).mpr hlam_u) hb_pos.le
        _ = b := one_mul b
    have hlamu_pos : 0 < lam_u := hlam0.trans_le hlam_u
    have hV1_nn : 0 ≤ x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1) := by
      simpa only [star_trivial] using (hP (σ_d (t + 1))).posSemidef.dotProduct_mulVec_nonneg _
    rw [extendedLyap_def, extendedLyap_def]
    calc timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) *
            (x (t + 1) ⬝ᵥ P (σ_d (t + 1)) *ᵥ x (t + 1))
        ≤ timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) *
            (lam_u * (x t ⬝ᵥ P (σ_d t) *ᵥ x t) + k * u_max ^ 2) :=
          mul_le_mul_of_nonneg_left hV_step hU1_nn
      _ = timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) *
            (lam_u * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) +
            timerWeight lam lam_u μ (τ_d (t + 1)) (τ_a (t + 1)) * (k * u_max ^ 2) := by ring
      _ ≤ ((a / lam_u) * timerWeight lam lam_u μ (τ_d t) (τ_a t)) *
            (lam_u * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) +
            b * (k * u_max ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hU_step (mul_nonneg hlamu_pos.le hV_nn))
            (mul_le_mul_of_nonneg_right hU_coeff (mul_nonneg hk.le (sq_nonneg _)))
      _ = a * (timerWeight lam lam_u μ (τ_d t) (τ_a t) * (x t ⬝ᵥ P (σ_d t) *ᵥ x t)) +
            b * (k * u_max ^ 2) := by
          field_simp [hlamu_pos.ne']

/-- Discrete linear comparison lemma: if `0 ≤ a < 1`, `0 ≤ c`, and `W (t + 1) ≤ a * W t + c` for
all `t : ℕ`, then `W t ≤ a ^ t * W 0 + (1 / (1 - a)) * c` for all `t : ℕ`. -/
theorem discrete_comparison_linear {W : ℕ → ℝ} {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, W (t + 1) ≤ a * W t + c) (t : ℕ) :
    W t ≤ a ^ t * W 0 + (1 / (1 - a)) * c := by
  have hgeom : ∀ s : ℕ, W s ≤ a ^ s * W 0 + ((1 - a ^ s) / (1 - a)) * c := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h1a : 1 - a ≠ 0 := by linarith
      calc W (s + 1) ≤ a * W s + c := hstep s
        _ ≤ a * (a ^ s * W 0 + ((1 - a ^ s) / (1 - a)) * c) + c :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih ha0) c
        _ = a ^ (s + 1) * W 0 + ((1 - a ^ (s + 1)) / (1 - a)) * c := by
            rw [pow_succ']
            field_simp [h1a]
            ring
  have hat_nn : 0 ≤ a ^ t := pow_nonneg ha0 t
  have h1a_pos : 0 < 1 - a := by linarith
  have hfrac : (1 - a ^ t) / (1 - a) ≤ 1 / (1 - a) :=
    div_le_div_of_nonneg_right (by linarith) h1a_pos.le
  exact (hgeom t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hfrac hc) _)

end ExtendedLyapunov

/-! ### Closed-Loop ISS-Like Stability Guarantee -/

section MainStabilityTheorem

/-- Input-to-state stability (ISS)-like trajectory property: there exist constants `c > 0`,
`ζ ∈ (0, 1)`, and `r ≥ 0` such that `‖x(t)‖ ≤ c * ζ ^ t * ‖x(0)‖ + r` for all `t : ℕ`. -/
def SatisfiesISSEstimate {n : ℕ} (x : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) : Prop :=
  ∃ (c ζ r : ℝ), 0 < c ∧ ζ ∈ Set.Ioo 0 1 ∧ 0 ≤ r ∧
    ∀ t : ℕ, ‖WithLp.toLp 2 (x t)‖ ≤ c * ζ ^ t * ‖WithLp.toLp 2 x₀‖ + r

/-- Definitional expansion of `Papers.«arxiv-2207.14767».SatisfiesISSEstimate`. -/
lemma satisfiesISSEstimate_def {n : ℕ} (x : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    SatisfiesISSEstimate x x₀ =
      (∃ (c ζ r : ℝ), 0 < c ∧ ζ ∈ Set.Ioo 0 1 ∧ 0 ≤ r ∧
        ∀ t : ℕ, ‖WithLp.toLp 2 (x t)‖ ≤ c * ζ ^ t * ‖WithLp.toLp 2 x₀‖ + r) := rfl

/-- Closed-loop ISS-like stability guarantee: under the multi-mode initialization assumptions
(`IsModeDataInformative`, `HasControllableIncompatibleInit`, `IsConsistentModeInit`),
mode-detection LMI feasibility (`0 ≤ mdLMI` with `lam ≤ lam_u` and `0 < k`), switching-frequency
conditions (`HasNoMDModeSwitch`, `HasADT`, `HasAAT`), and the ADT/AAT trade-off inequality
`HasStabilityRateCondition` with `μ = effectiveJumpFactor A B K P`, every closed-loop trajectory
satisfies the explicit ISS-like bound
`‖x(t)‖ ≤ √((maxEig * lam * b) / (minEig * a)) * a ^ (t / 2) * ‖x(0)‖ +
u_max * √((b * k) / (minEig * (1 - a)))` for all `t : ℕ`. -/
theorem stability_guarantee_closed_loop_repaired {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam lam_u k u_max N₀ τ T₀ η : ℝ} {σ : ℕ → Fin p} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {isMD : ℕ → Bool} {σ_ctrl : ℕ → Fin p}
    (hinit1 : IsModeDataInformative X_plus X_minus U_minus lam)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hu_max : 0 < u_max)
    (hP : ∀ i, (P i).PosDef)
    (hLMI : ∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k)
    (hlam_u : lam ≤ lam_u) (hk : 0 < k)
    (hnomd : HasNoMDModeSwitch σ isMD)
    (hadt : HasADT (mdStartSet isMD) N₀ τ)
    (haat : HasAAT (mdPhaseSet isMD) T₀ η)
    (hcond : HasStabilityRateCondition lam lam_u (effectiveJumpFactor A B K P) τ η)
    (htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (t : ℕ) :
    let μ := effectiveJumpFactor A B K P
    let a := stabilityRate lam lam_u μ τ η
    let b := stabilityOffset lam lam_u μ N₀ τ T₀ η
    ‖WithLp.toLp 2 (x t)‖ ≤
      Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
        a ^ ((t : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
      u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) := by
  intro μ a b
  have hlam0 : 0 < lam := hinit1.1.1
  have hlam1 : lam < 1 := hinit1.1.2
  have hμ : 1 ≤ μ := one_le_effectiveJumpFactor A B K P
  have hτ : 0 < τ := zero_lt_one.trans_le hadt.2.1
  have hη : 0 ≤ η := haat.2.1.1
  have ha_mem : a ∈ Set.Ioo lam 1 :=
    stabilityRate_mem_Ioo hlam0 hlam1 hlam_u hμ hτ hη hcond
  have ha0 : 0 < a := hlam0.trans ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have hb0 : 0 < b :=
    stabilityOffset_pos hlam0 (hlam0.trans_le hlam_u) (zero_lt_one.trans_le hμ) N₀ τ T₀ η
  obtain ⟨τ_d, hτ_d⟩ := exists_adt_timer (shiftedTriggerSet_hasADT hadt)
  obtain ⟨τ_a, hτ_a⟩ := exists_aat_timer haat
  let σ_d := noncausalCtrlMode isMD σ_ctrl
  let W : ℕ → ℝ := fun s ↦ extendedLyap P lam lam_u μ (x s) (σ_d s) (τ_d s) (τ_a s)
  have hW_step : ∀ s : ℕ, W (s + 1) ≤ a * W s + b * (k * u_max ^ 2) := fun s ↦
    uniform_one_step_inequality_W htraj hinit2 hcons hnomd hlam0 hlam1 hlam_u hk hu_max.le
      hP hLMI hτ_d hτ_a s
  have hc_nn : 0 ≤ b * (k * u_max ^ 2) := mul_nonneg hb0.le (mul_nonneg hk.le (sq_nonneg _))
  have hW_t : W t ≤ a ^ t * W 0 + (1 / (1 - a)) * (b * (k * u_max ^ 2)) :=
    discrete_comparison_linear ha0.le ha1 hc_nn hW_step t
  have hU_t_ge : 1 ≤ timerWeight lam lam_u μ (τ_d t) (τ_a t) :=
    (timerWeight_bounds (N₀ := N₀) (τ := τ) (T₀ := T₀) (η := η)
      hlam0 hlam1 hlam_u hμ (hτ_d.1 t) (hτ_a.1 t)).1
  have hU_0_le : timerWeight lam lam_u μ (τ_d 0) (τ_a 0) ≤ (lam * b) / a :=
    (timerWeight_bounds (N₀ := N₀) (τ := τ) (T₀ := T₀) (η := η)
      hlam0 hlam1 hlam_u hμ (hτ_d.1 0) (hτ_a.1 0)).2
  have hVt_nn : 0 ≤ x t ⬝ᵥ P (σ_d t) *ᵥ x t := by
    simpa only [star_trivial] using (hP (σ_d t)).posSemidef.dotProduct_mulVec_nonneg (x t)
  have hV0_nn : 0 ≤ x 0 ⬝ᵥ P (σ_d 0) *ᵥ x 0 := by
    simpa only [star_trivial] using (hP (σ_d 0)).posSemidef.dotProduct_mulVec_nonneg (x 0)
  have hmin_pos : 0 < minEigenvalue P := minEigenvalue_pos hP
  have hmax_pos : 0 < maxEigenvalue P := maxEigenvalue_pos hP
  have hW0_le : W 0 ≤ ((lam * b) / a) * (maxEigenvalue P * ‖WithLp.toLp 2 x₀‖ ^ 2) := by
    dsimp only [W]
    rw [extendedLyap_def, htraj.init_state]
    exact mul_le_mul hU_0_le (quad_le_maxEigenvalue_mul_norm_sq hP (σ_d 0) x₀)
      (by simpa only [star_trivial] using (hP (σ_d 0)).posSemidef.dotProduct_mulVec_nonneg x₀)
      (div_nonneg (mul_nonneg hlam0.le hb0.le) ha0.le)
  have hVt_le_Wt : x t ⬝ᵥ P (σ_d t) *ᵥ x t ≤ W t := by
    dsimp only [W]
    rw [extendedLyap_def]
    exact le_mul_of_one_le_left hVt_nn hU_t_ge
  have hnorm_sq_le :
      ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
        ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) * a ^ t *
            ‖WithLp.toLp 2 x₀‖ ^ 2 +
          ((b * k) / (minEigenvalue P * (1 - a))) * u_max ^ 2 := by
    have h1 : minEigenvalue P * ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤ W t :=
      (minEigenvalue_mul_norm_sq_le hP (σ_d t) (x t)).trans hVt_le_Wt
    have h2 :
        W t ≤
          a ^ t * (((lam * b) / a) * (maxEigenvalue P * ‖WithLp.toLp 2 x₀‖ ^ 2)) +
            (1 / (1 - a)) * (b * (k * u_max ^ 2)) :=
      hW_t.trans (add_le_add_left (mul_le_mul_of_nonneg_left hW0_le (pow_nonneg ha0.le t)) _)
    have h3 : minEigenvalue P * ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
        minEigenvalue P *
          (((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) * a ^ t *
              ‖WithLp.toLp 2 x₀‖ ^ 2 +
            ((b * k) / (minEigenvalue P * (1 - a))) * u_max ^ 2) := by
      have h1a : 1 - a ≠ 0 := by linarith
      have hident :
          minEigenvalue P *
            (((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) * a ^ t *
                ‖WithLp.toLp 2 x₀‖ ^ 2 +
              ((b * k) / (minEigenvalue P * (1 - a))) * u_max ^ 2) =
            a ^ t * (((lam * b) / a) * (maxEigenvalue P * ‖WithLp.toLp 2 x₀‖ ^ 2)) +
              (1 / (1 - a)) * (b * (k * u_max ^ 2)) := by
        field_simp [hmin_pos.ne', ha0.ne', h1a]
      rw [hident]
      exact h1.trans h2
    exact le_of_mul_le_mul_left h3 hmin_pos
  have h1a_pos : 0 < 1 - a := by linarith
  have hc1_nn : 0 ≤ (maxEigenvalue P * lam * b) / (minEigenvalue P * a) :=
    div_nonneg (mul_nonneg (mul_nonneg hmax_pos.le hlam0.le) hb0.le)
      (mul_nonneg hmin_pos.le ha0.le)
  have hc2_nn : 0 ≤ (b * k) / (minEigenvalue P * (1 - a)) :=
    div_nonneg (mul_nonneg hb0.le hk.le) (mul_nonneg hmin_pos.le h1a_pos.le)
  have hsqrt1 :
      Real.sqrt (((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) * a ^ t *
          ‖WithLp.toLp 2 x₀‖ ^ 2) =
        Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
          a ^ ((t : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ := by
    have ha_half : (a ^ ((t : ℝ) / 2)) ^ 2 = a ^ t := by
      have h1 : (a ^ ((t : ℝ) / 2)) ^ (2 : ℝ) = a ^ (t : ℝ) := by
        rw [← Real.rpow_mul ha0.le]
        congr 1
        norm_num
      simpa [Real.rpow_natCast] using h1
    rw [← ha_half, mul_assoc ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)),
      ← mul_pow,
      Real.sqrt_mul hc1_nn,
      Real.sqrt_sq (mul_nonneg (rpow_nonneg ha0.le _) (norm_nonneg _))]
    ring
  have hsqrt2 :
      Real.sqrt (((b * k) / (minEigenvalue P * (1 - a))) * u_max ^ 2) =
        u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) := by
    rw [Real.sqrt_mul hc2_nn, Real.sqrt_sq hu_max.le, mul_comm]
  calc ‖WithLp.toLp 2 (x t)‖
      = Real.sqrt (‖WithLp.toLp 2 (x t)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt
          (((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) * a ^ t *
              ‖WithLp.toLp 2 x₀‖ ^ 2 +
            ((b * k) / (minEigenvalue P * (1 - a))) * u_max ^ 2) :=
        Real.sqrt_le_sqrt hnorm_sq_le
    _ ≤ Real.sqrt (((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) * a ^ t *
            ‖WithLp.toLp 2 x₀‖ ^ 2) +
          Real.sqrt (((b * k) / (minEigenvalue P * (1 - a))) * u_max ^ 2) :=
        Real.sqrt_add_le_add_sqrt _ _
    _ = Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
          a ^ ((t : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
        u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) := by
        rw [hsqrt1, hsqrt2]

/-- Specialization of `Papers.«arxiv-2207.14767».stability_guarantee_closed_loop_repaired` using
the static matrix ratio `μ = modeJumpFactor P` whenever the trigger-step jump factor satisfies
`triggerJumpFactor A B K P ≤ modeJumpFactor P`. -/
theorem stability_guarantee_closed_loop_of_trigger_le {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam lam_u k u_max N₀ τ T₀ η : ℝ} {σ : ℕ → Fin p} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {isMD : ℕ → Bool} {σ_ctrl : ℕ → Fin p}
    (hinit1 : IsModeDataInformative X_plus X_minus U_minus lam)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hu_max : 0 < u_max)
    (hP : ∀ i, (P i).PosDef)
    (hLMI : ∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k)
    (hlam_u : lam ≤ lam_u) (hk : 0 < k)
    (hnomd : HasNoMDModeSwitch σ isMD)
    (hadt : HasADT (mdStartSet isMD) N₀ τ)
    (haat : HasAAT (mdPhaseSet isMD) T₀ η)
    (htrig_le : triggerJumpFactor A B K P ≤ modeJumpFactor P)
    (hcond : HasStabilityRateCondition lam lam_u (modeJumpFactor P) τ η)
    (htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl)
    (t : ℕ) :
    let μ := modeJumpFactor P
    let a := stabilityRate lam lam_u μ τ η
    let b := stabilityOffset lam lam_u μ N₀ τ T₀ η
    ‖WithLp.toLp 2 (x t)‖ ≤
      Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
        a ^ ((t : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
      u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) := by
  have heff : effectiveJumpFactor A B K P = modeJumpFactor P := max_eq_left htrig_le
  have hcond' : HasStabilityRateCondition lam lam_u (effectiveJumpFactor A B K P) τ η := by
    rwa [heff]
  simpa only [heff] using
    stability_guarantee_closed_loop_repaired hinit1 hinit2 hcons hu_max hP hLMI
      hlam_u hk hnomd hadt haat hcond' htraj t

/-- Uniform resolution of the online switched controller design problem: there exist constants
`c > 0`, `ζ ∈ (0, 1)`, and `r ≥ 0` (independent of `x₀` and the trajectory) such that every
closed-loop trajectory under admissible switching satisfies
`‖x(t)‖ ≤ c * ζ ^ t * ‖x₀‖ + r` for all initial states `x₀` and all `t : ℕ`. -/
theorem solves_online_switched_controller_problem {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam lam_u k u_max : ℝ} (N₀ : ℝ) {τ : ℝ} (T₀ : ℝ) {η : ℝ}
    (hinit1 : IsModeDataInformative X_plus X_minus U_minus lam)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hu_max : 0 < u_max)
    (hP : ∀ i, (P i).PosDef)
    (hLMI : ∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k)
    (hlam_u : lam ≤ lam_u) (hk : 0 < k)
    (hτ : 1 ≤ τ) (hη : 0 ≤ η)
    (hcond : HasStabilityRateCondition lam lam_u (effectiveJumpFactor A B K P) τ η) :
    ∃ (c ζ r : ℝ), 0 < c ∧ ζ ∈ Set.Ioo 0 1 ∧ 0 ≤ r ∧
      ∀ (x₀ : Fin n → ℝ) (σ : ℕ → Fin p) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
        (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin p),
        HasNoMDModeSwitch σ isMD →
        HasADT (mdStartSet isMD) N₀ τ →
        HasAAT (mdPhaseSet isMD) T₀ η →
        IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl →
        ∀ t : ℕ, ‖WithLp.toLp 2 (x t)‖ ≤ c * ζ ^ t * ‖WithLp.toLp 2 x₀‖ + r := by
  have hlam0 : 0 < lam := hinit1.1.1
  have hlam1 : lam < 1 := hinit1.1.2
  let μ := effectiveJumpFactor A B K P
  let a := stabilityRate lam lam_u μ τ η
  let b := stabilityOffset lam lam_u μ N₀ τ T₀ η
  have hμ : 1 ≤ μ := one_le_effectiveJumpFactor A B K P
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have ha_mem : a ∈ Set.Ioo lam 1 :=
    stabilityRate_mem_Ioo hlam0 hlam1 hlam_u hμ hτ_pos hη hcond
  have ha0 : 0 < a := hlam0.trans ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have hb0 : 0 < b :=
    stabilityOffset_pos hlam0 (hlam0.trans_le hlam_u) (zero_lt_one.trans_le hμ) N₀ τ T₀ η
  have hmin_pos : 0 < minEigenvalue P := minEigenvalue_pos hP
  have hmax_pos : 0 < maxEigenvalue P := maxEigenvalue_pos hP
  refine ⟨Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)),
    Real.sqrt a,
    u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))),
    Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hmax_pos hlam0) hb0)
      (mul_pos hmin_pos ha0)),
    ⟨Real.sqrt_pos.mpr ha0, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ha1)⟩,
    mul_nonneg hu_max.le (Real.sqrt_nonneg _),
    fun x₀ σ x u isMD σ_ctrl hnomd hadt haat htraj t ↦ ?_⟩
  have hbound := stability_guarantee_closed_loop_repaired hinit1 hinit2 hcons hu_max
    hP hLMI hlam_u hk hnomd hadt haat hcond htraj t
  have hzeta_pow : (Real.sqrt a) ^ t = a ^ ((t : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ t, ← Real.rpow_mul ha0.le]
    congr 1
    ring
  simpa only [μ, a, b, hzeta_pow] using hbound

/-- Trajectory-level corollary: every closed-loop trajectory satisfying the hypotheses of
`Papers.«arxiv-2207.14767».stability_guarantee_closed_loop_repaired` satisfies
`Papers.«arxiv-2207.14767».SatisfiesISSEstimate x x₀`. -/
theorem satisfiesISSEstimate_of_closedLoop {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {lam lam_u k u_max N₀ τ T₀ η : ℝ} {σ : ℕ → Fin p} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {isMD : ℕ → Bool} {σ_ctrl : ℕ → Fin p}
    (hinit1 : IsModeDataInformative X_plus X_minus U_minus lam)
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hu_max : 0 < u_max)
    (hP : ∀ i, (P i).PosDef)
    (hLMI : ∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k)
    (hlam_u : lam ≤ lam_u) (hk : 0 < k)
    (hnomd : HasNoMDModeSwitch σ isMD)
    (hadt : HasADT (mdStartSet isMD) N₀ τ)
    (haat : HasAAT (mdPhaseSet isMD) T₀ η)
    (hcond : HasStabilityRateCondition lam lam_u (effectiveJumpFactor A B K P) τ η)
    (htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl) :
    SatisfiesISSEstimate x x₀ := by
  obtain ⟨c, ζ, r, hc, hζ, hr, hall⟩ :=
    solves_online_switched_controller_problem N₀ T₀ hinit1 hinit2 hcons hu_max hP hLMI
      hlam_u hk hadt.2.1 haat.2.1.1 hcond
  exact ⟨c, ζ, r, hc, hζ, hr, hall x₀ σ x u isMD σ_ctrl hnomd hadt haat htraj⟩

end MainStabilityTheorem

end Papers.arxiv_2207_14767
