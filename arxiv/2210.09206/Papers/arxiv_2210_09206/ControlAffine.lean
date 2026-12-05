module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# Control-Affine Dynamics, Incremental ISS, and Trajectory Perturbation Bounds

Formalization of Section 2 (control-affine dynamics and trajectories under open-loop,
time-varying feedback, stationary feedback, and additive state disturbances) and Appendix B
(incremental input-to-state stability, closed-loop disturbance reduction, deterministic trajectory
perturbation bound, and Jensen expectation bridges) from arXiv:2210.09206v1.

## Main declarations

- `Papers.arxiv_2210_09206.controlAffineTraj`, `Papers.arxiv_2210_09206.controlAffineTraj_def`,
  `Papers.arxiv_2210_09206.controlAffineTraj_zero`,
  `Papers.arxiv_2210_09206.controlAffineTraj_succ`,
  `Papers.arxiv_2210_09206.controlAffineTraj_eq_stateRollout`.
- `Papers.arxiv_2210_09206.feedbackTraj`, `Papers.arxiv_2210_09206.feedbackTraj_def`,
  `Papers.arxiv_2210_09206.feedbackTraj_zero`, `Papers.arxiv_2210_09206.feedbackTraj_succ`,
  `Papers.arxiv_2210_09206.feedbackTraj_congr`,
  `Papers.arxiv_2210_09206.feedbackTraj_congr_policy`,
  `Papers.arxiv_2210_09206.stationaryFeedbackTraj`,
  `Papers.arxiv_2210_09206.stationaryFeedbackTraj_def`,
  `Papers.arxiv_2210_09206.stationaryFeedbackTraj_zero`,
  `Papers.arxiv_2210_09206.stationaryFeedbackTraj_succ`,
  `Papers.arxiv_2210_09206.closedLoopMap`, `Papers.arxiv_2210_09206.closedLoopMap_def`,
  `Papers.arxiv_2210_09206.closedLoopMap_apply`,
  `Papers.arxiv_2210_09206.stationaryFeedbackTraj_eq_feedbackTraj`.
- `Papers.arxiv_2210_09206.disturbedTraj`, `Papers.arxiv_2210_09206.disturbedTraj_def`,
  `Papers.arxiv_2210_09206.disturbedTraj_zero`, `Papers.arxiv_2210_09206.disturbedTraj_succ`,
  `Papers.arxiv_2210_09206.disturbedTraj_congr`,
  `Papers.arxiv_2210_09206.disturbedTraj_closedLoopMap_zero_eq_stationaryFeedbackTraj`.
- `Papers.arxiv_2210_09206.imitationDisturbance`,
  `Papers.arxiv_2210_09206.imitationDisturbance_def`,
  `Papers.arxiv_2210_09206.imitationDisturbance_apply`,
  `Papers.arxiv_2210_09206.disturbedTraj_closedLoopMap_eq_feedbackTraj`.
- `Papers.arxiv_2210_09206.IsIncrementallyISS`,
  `Papers.arxiv_2210_09206.IsIncrementallyISS_def`,
  `Papers.arxiv_2210_09206.isIncrementallyISS_iff`.
- `Papers.arxiv_2210_09206.sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS`.
- `Papers.arxiv_2210_09206.integral_sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS`,
  `Papers.arxiv_2210_09206.integral_avg_norm_feedbackTraj_sub_le`.
- `Papers.arxiv_2210_09206.exists_isIncrementallyISS_linear_contraction_witness`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 2: `controlAffineTraj`, `feedbackTraj`,
  `stationaryFeedbackTraj`, `closedLoopMap`.
- Appendix B: `IsIncrementallyISS`, `IsIncrementallyISS_def`,
  `isIncrementallyISS_iff`, `disturbedTraj`.
- Appendix B: `sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS`.
- Appendix B: `imitationDisturbance`,
  `disturbedTraj_closedLoopMap_eq_feedbackTraj`.
- Appendix B (`(B.2)` /  expectation bridge):
  `integral_sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS`,
  `integral_avg_norm_feedbackTraj_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open PaperLib.Dynamics (stateRollout stateRollout_succ)

/-! ### Control-affine open-loop and feedback trajectories -/

section ControlAffineTraj

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Discrete-time open-loop control-affine trajectory `t ↦ x_t` starting from `x₀ : X` under
input sequence `u : ℕ → U`, evolving via `x_{t+1} = f x_t + g x_t (u t)`. -/
def controlAffineTraj (f : X → X) (g : X → U →L[ℝ] X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | t + 1 => f (controlAffineTraj f g x₀ u t) + g (controlAffineTraj f g x₀ u t) (u t)

/-- Structural `Nat.rec` characterization of `controlAffineTraj`. -/
theorem controlAffineTraj_def (f : X → X) (g : X → U →L[ℝ] X) (x₀ : X) (u : ℕ → U) :
    controlAffineTraj f g x₀ u = Nat.rec x₀ (fun t xt ↦ f xt + g xt (u t)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [controlAffineTraj, ih]

/-- At step `0`, `controlAffineTraj f g x₀ u 0` equals `x₀`. -/
@[simp, grind =]
lemma controlAffineTraj_zero (f : X → X) (g : X → U →L[ℝ] X) (x₀ : X) (u : ℕ → U) :
    controlAffineTraj f g x₀ u 0 = x₀ := rfl

/-- One-step control-affine recurrence for `controlAffineTraj`. -/
@[simp, grind =]
lemma controlAffineTraj_succ (f : X → X) (g : X → U →L[ℝ] X) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    controlAffineTraj f g x₀ u (t + 1) =
      f (controlAffineTraj f g x₀ u t) + g (controlAffineTraj f g x₀ u t) (u t) := rfl

/-- Bridge theorem identifying `controlAffineTraj` with `Dynamics.stateRollout` for
time-invariant control-affine transition map `fun _ x v ↦ f x + g x v`. -/
theorem controlAffineTraj_eq_stateRollout (f : X → X) (g : X → U →L[ℝ] X) (x₀ : X)
    (u : ℕ → U) :
    controlAffineTraj f g x₀ u = stateRollout (fun _ x v ↦ f x + g x v) x₀ u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [controlAffineTraj_succ, stateRollout_succ, ih]

/-- Discrete-time closed-loop trajectory starting from `x₀ : X` under time-varying feedback
controller `π : ℕ → X → U`, evolving via `x_{t+1} = f x_t + g x_t (π t x_t)`. -/
def feedbackTraj (f : X → X) (g : X → U →L[ℝ] X) (π : ℕ → X → U) (x₀ : X) : ℕ → X
  | 0 => x₀
  | t + 1 =>
    f (feedbackTraj f g π x₀ t) + g (feedbackTraj f g π x₀ t) (π t (feedbackTraj f g π x₀ t))

/-- Structural `Nat.rec` characterization of `feedbackTraj`. -/
theorem feedbackTraj_def (f : X → X) (g : X → U →L[ℝ] X) (π : ℕ → X → U) (x₀ : X) :
    feedbackTraj f g π x₀ = Nat.rec x₀ (fun t xt ↦ f xt + g xt (π t xt)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [feedbackTraj, ih]

/-- At step `0`, `feedbackTraj f g π x₀ 0` equals `x₀`. -/
@[simp, grind =]
lemma feedbackTraj_zero (f : X → X) (g : X → U →L[ℝ] X) (π : ℕ → X → U) (x₀ : X) :
    feedbackTraj f g π x₀ 0 = x₀ := rfl

/-- One-step recurrence for `feedbackTraj`. -/
@[simp, grind =]
lemma feedbackTraj_succ (f : X → X) (g : X → U →L[ℝ] X) (π : ℕ → X → U) (x₀ : X) (t : ℕ) :
    feedbackTraj f g π x₀ (t + 1) =
      f (feedbackTraj f g π x₀ t) + g (feedbackTraj f g π x₀ t) (π t (feedbackTraj f g π x₀ t)) :=
  rfl

/-- Strict causality of `feedbackTraj`: the state at time `k` depends only on the
dynamics `(f, g)` and policies `π t` for strictly earlier steps `t < k`. -/
theorem feedbackTraj_congr {f₁ f₂ : X → X} {g₁ g₂ : X → U →L[ℝ] X} {π₁ π₂ : ℕ → X → U}
    {x₀ : X} {k : ℕ} (hf : f₁ = f₂) (hg : g₁ = g₂) (hπ : ∀ t < k, π₁ t = π₂ t) :
    feedbackTraj f₁ g₁ π₁ x₀ k = feedbackTraj f₂ g₂ π₂ x₀ k := by
  subst hf hg
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [feedbackTraj_succ, feedbackTraj_succ, ih (fun t ht ↦ hπ t (Nat.lt_succ_of_lt ht)),
      hπ k (Nat.lt_succ_self k)]

/-- Policy-only strict causality of `feedbackTraj`. -/
theorem feedbackTraj_congr_policy {f : X → X} {g : X → U →L[ℝ] X} {π₁ π₂ : ℕ → X → U}
    {x₀ : X} {k : ℕ} (hπ : ∀ t < k, π₁ t = π₂ t) :
    feedbackTraj f g π₁ x₀ k = feedbackTraj f g π₂ x₀ k :=
  feedbackTraj_congr rfl rfl hπ

/-- Discrete-time closed-loop trajectory starting from `x₀ : X` under stationary feedback
controller `π : X → U`, evolving via `x_{t+1} = f x_t + g x_t (π x_t)`. -/
def stationaryFeedbackTraj (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) (x₀ : X) : ℕ → X
  | 0 => x₀
  | t + 1 =>
    f (stationaryFeedbackTraj f g π x₀ t) +
      g (stationaryFeedbackTraj f g π x₀ t) (π (stationaryFeedbackTraj f g π x₀ t))

/-- Structural `Nat.rec` characterization of `stationaryFeedbackTraj`. -/
theorem stationaryFeedbackTraj_def (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) (x₀ : X) :
    stationaryFeedbackTraj f g π x₀ = Nat.rec x₀ (fun _ xt ↦ f xt + g xt (π xt)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stationaryFeedbackTraj, ih]

/-- At step `0`, `stationaryFeedbackTraj f g π x₀ 0` equals `x₀`. -/
@[simp, grind =]
lemma stationaryFeedbackTraj_zero (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) (x₀ : X) :
    stationaryFeedbackTraj f g π x₀ 0 = x₀ := rfl

/-- One-step recurrence for `stationaryFeedbackTraj`. -/
@[simp, grind =]
lemma stationaryFeedbackTraj_succ (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) (x₀ : X)
    (t : ℕ) :
    stationaryFeedbackTraj f g π x₀ (t + 1) =
      f (stationaryFeedbackTraj f g π x₀ t) +
        g (stationaryFeedbackTraj f g π x₀ t) (π (stationaryFeedbackTraj f g π x₀ t)) := rfl

/-- Closed-loop one-step transition map `x ↦ f x + g x (π x)` induced by stationary controller
`π : X → U`. -/
def closedLoopMap (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) (x : X) : X :=
  f x + g x (π x)

/-- Function-level definitional identity for `closedLoopMap`. -/
theorem closedLoopMap_def (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) :
    closedLoopMap f g π = fun x ↦ f x + g x (π x) := rfl

/-- Pointwise evaluation of `closedLoopMap`. -/
@[simp, grind =]
lemma closedLoopMap_apply (f : X → X) (g : X → U →L[ℝ] X) (π : X → U) (x : X) :
    closedLoopMap f g π x = f x + g x (π x) := rfl

/-- `stationaryFeedbackTraj` coincides with `feedbackTraj` for the constant
time-varying policy `fun _ ↦ π`. -/
theorem stationaryFeedbackTraj_eq_feedbackTraj (f : X → X) (g : X → U →L[ℝ] X) (π : X → U)
    (x₀ : X) :
    stationaryFeedbackTraj f g π x₀ = feedbackTraj f g (fun _ ↦ π) x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stationaryFeedbackTraj_succ, feedbackTraj_succ, ih]

end ControlAffineTraj

/-! ### Disturbed trajectories and imitation perturbation representation -/

section DisturbedTraj

variable {X : Type*} [NormedAddCommGroup X]

/-- Discrete-time disturbed trajectory `t ↦ x_t` starting from `x₀ : X` under autonomous map
`f : X → X` and additive disturbance sequence `w : ℕ → X`, evolving via `x_{t+1} = f x_t + w t`. -/
def disturbedTraj (f : X → X) (x₀ : X) (w : ℕ → X) : ℕ → X
  | 0 => x₀
  | t + 1 => f (disturbedTraj f x₀ w t) + w t

/-- Structural `Nat.rec` characterization of `disturbedTraj`. -/
theorem disturbedTraj_def (f : X → X) (x₀ : X) (w : ℕ → X) :
    disturbedTraj f x₀ w = Nat.rec x₀ (fun t xt ↦ f xt + w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [disturbedTraj, ih]

/-- At step `0`, `disturbedTraj f x₀ w 0` equals `x₀`. -/
@[simp, grind =]
lemma disturbedTraj_zero (f : X → X) (x₀ : X) (w : ℕ → X) :
    disturbedTraj f x₀ w 0 = x₀ := rfl

/-- One-step recurrence for `disturbedTraj`. -/
@[simp, grind =]
lemma disturbedTraj_succ (f : X → X) (x₀ : X) (w : ℕ → X) (t : ℕ) :
    disturbedTraj f x₀ w (t + 1) = f (disturbedTraj f x₀ w t) + w t := rfl

/-- Strict causality of `disturbedTraj`: the state at step `k` depends only on
disturbances `w t` at strictly earlier steps `t < k`. -/
theorem disturbedTraj_congr {f : X → X} {x₀ : X} {w₁ w₂ : ℕ → X} {k : ℕ}
    (hw : ∀ t < k, w₁ t = w₂ t) :
    disturbedTraj f x₀ w₁ k = disturbedTraj f x₀ w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [disturbedTraj_succ, disturbedTraj_succ, ih (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)),
      hw k (Nat.lt_succ_self k)]

end DisturbedTraj

section ImitationDisturbance

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Zero-disturbance trajectory under `closedLoopMap f g π` equals `stationaryFeedbackTraj`. -/
theorem disturbedTraj_closedLoopMap_zero_eq_stationaryFeedbackTraj (f : X → X)
    (g : X → U →L[ℝ] X) (π : X → U) (x₀ : X) :
    disturbedTraj (closedLoopMap f g π) x₀ 0 = stationaryFeedbackTraj f g π x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [disturbedTraj_succ, Pi.zero_apply, add_zero, closedLoopMap_apply,
      stationaryFeedbackTraj_succ, ih]

/-- Effective additive state disturbance `g (x_t) (πHat t x_t - πStar x_t)` along the
time-varying feedback trajectory `x_t = feedbackTraj f g πHat x₀ t`. -/
def imitationDisturbance (f : X → X) (g : X → U →L[ℝ] X) (πStar : X → U)
    (πHat : ℕ → X → U) (x₀ : X) (t : ℕ) : X :=
  g (feedbackTraj f g πHat x₀ t)
    (πHat t (feedbackTraj f g πHat x₀ t) - πStar (feedbackTraj f g πHat x₀ t))

/-- Function-level definitional identity for `imitationDisturbance`. -/
theorem imitationDisturbance_def (f : X → X) (g : X → U →L[ℝ] X) (πStar : X → U)
    (πHat : ℕ → X → U) (x₀ : X) :
    imitationDisturbance f g πStar πHat x₀ = fun t ↦
      g (feedbackTraj f g πHat x₀ t)
        (πHat t (feedbackTraj f g πHat x₀ t) - πStar (feedbackTraj f g πHat x₀ t)) := rfl

/-- Pointwise evaluation of `imitationDisturbance`. -/
@[simp, grind =]
lemma imitationDisturbance_apply (f : X → X) (g : X → U →L[ℝ] X) (πStar : X → U)
    (πHat : ℕ → X → U) (x₀ : X) (t : ℕ) :
    imitationDisturbance f g πStar πHat x₀ t =
      g (feedbackTraj f g πHat x₀ t)
        (πHat t (feedbackTraj f g πHat x₀ t) - πStar (feedbackTraj f g πHat x₀ t)) := rfl

/-- Perturbed closed-loop trajectory representation: running `closedLoopMap f g πStar` with
additive disturbances `imitationDisturbance f g πStar πHat x₀` reproduces
`feedbackTraj f g πHat`. -/
theorem disturbedTraj_closedLoopMap_eq_feedbackTraj (f : X → X) (g : X → U →L[ℝ] X)
    (πStar : X → U) (πHat : ℕ → X → U) (x₀ : X) (t : ℕ) :
    disturbedTraj (closedLoopMap f g πStar) x₀ (imitationDisturbance f g πStar πHat x₀) t =
      feedbackTraj f g πHat x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [disturbedTraj_succ, ih, closedLoopMap_apply, imitationDisturbance_apply, feedbackTraj_succ,
      map_sub, add_assoc, add_sub_cancel]

end ImitationDisturbance

/-! ### Incremental input-to-state stability and deterministic trajectory bound -/

section IncrementalISS

variable {X : Type*} [NormedAddCommGroup X]

/-- Incremental input-to-state stability (`(a, b, γ)`-$\delta$ISS) of `f : X → X` on initial
state set `𝕏` and disturbance set `𝕎`: `1 ≤ a`, `1 ≤ b`, `0 < γ`, and for all `T : ℕ`,
`x₀ ∈ 𝕏`, and disturbances `w` taking values in `𝕎` on `t < T`,
`∑ t ∈ Finset.range (T + 1), ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖ ^ a ≤`
`γ * ∑ t ∈ Finset.range T, ‖w t‖ ^ b`. -/
def IsIncrementallyISS (f : X → X) (𝕏 𝕎 : Set X) (a b γ : ℝ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 0 < γ ∧
    ∀ (T : ℕ) (x₀ : X), x₀ ∈ 𝕏 → ∀ (w : ℕ → X), (∀ t < T, w t ∈ 𝕎) →
      ∑ t ∈ Finset.range (T + 1), ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖ ^ a ≤
        γ * ∑ t ∈ Finset.range T, ‖w t‖ ^ b

/-- Definitional equality for `IsIncrementallyISS`. -/
theorem IsIncrementallyISS_def (f : X → X) (𝕏 𝕎 : Set X) (a b γ : ℝ) :
    IsIncrementallyISS f 𝕏 𝕎 a b γ =
      (1 ≤ a ∧ 1 ≤ b ∧ 0 < γ ∧
        ∀ (T : ℕ) (x₀ : X), x₀ ∈ 𝕏 → ∀ (w : ℕ → X), (∀ t < T, w t ∈ 𝕎) →
          ∑ t ∈ Finset.range (T + 1), ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖ ^ a ≤
            γ * ∑ t ∈ Finset.range T, ‖w t‖ ^ b) := rfl

/-- Characterization of `IsIncrementallyISS`. -/
@[simp, grind =]
theorem isIncrementallyISS_iff (f : X → X) (𝕏 𝕎 : Set X) (a b γ : ℝ) :
    IsIncrementallyISS f 𝕏 𝕎 a b γ ↔
      1 ≤ a ∧ 1 ≤ b ∧ 0 < γ ∧
        ∀ (T : ℕ) (x₀ : X), x₀ ∈ 𝕏 → ∀ (w : ℕ → X), (∀ t < T, w t ∈ 𝕎) →
          ∑ t ∈ Finset.range (T + 1), ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖ ^ a ≤
            γ * ∑ t ∈ Finset.range T, ‖w t‖ ^ b := Iff.rfl

/-- Finite-sum $\ell^1 \to \ell^r$ power inequality `∑ i ∈ s, c i ^ r ≤ (∑ i ∈ s, c i) ^ r` for
nonnegative terms `c i` and `1 ≤ r`. -/
private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, c i ^ r ≤ (∑ i ∈ s, c i) ^ r := by
  have hS : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg hc
  rcases hS.eq_or_lt with hS0 | hSpos
  · have hc0 : ∀ i ∈ s, c i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg hc).mp hS0.symm i hi
    rw [← hS0, Real.zero_rpow (by linarith)]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hc0 i hi, Real.zero_rpow (by linarith)]).le
  · have hdiv : ∑ i ∈ s, (c i / ∑ j ∈ s, c j) ^ r ≤ 1 := by
      calc
        ∑ i ∈ s, (c i / ∑ j ∈ s, c j) ^ r
            ≤ ∑ i ∈ s, c i / ∑ j ∈ s, c j := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have h0 : 0 ≤ c i / ∑ j ∈ s, c j := div_nonneg (hc i hi) hSpos.le
              have h1 : c i / ∑ j ∈ s, c j ≤ 1 :=
                (div_le_one hSpos).mpr (Finset.single_le_sum hc hi)
              rcases h0.eq_or_lt with h0' | hpos
              · rw [← h0', Real.zero_rpow (by linarith)]
              · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hr
        _ = (∑ i ∈ s, c i) / ∑ j ∈ s, c j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hSpos.ne'
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hSpos.le r)
    rw [one_mul, Finset.sum_mul] at hmul
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) hmul
    rw [Real.div_rpow (hc i hi) hSpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSpos r).ne']

/-- Deterministic trajectory perturbation bound from `(a, b, γ)`-$\delta$ISS:
if `IsIncrementallyISS f 𝕏 𝕎 a b γ`, `x₀ ∈ 𝕏`, and `∀ t < T, w t ∈ 𝕎`, then
`∑ t ∈ Finset.range (T + 1), ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖ ≤`
`γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (∑ t ∈ Finset.range T, ‖w t‖) ^ (b / a)`. -/
theorem sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS {f : X → X} {𝕏 𝕎 : Set X}
    {a b γ : ℝ} (hf : IsIncrementallyISS f 𝕏 𝕎 a b γ) {T : ℕ} {x₀ : X}
    (hx₀ : x₀ ∈ 𝕏) {w : ℕ → X} (hw : ∀ t < T, w t ∈ 𝕎) :
    ∑ t ∈ Finset.range (T + 1), ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖ ≤
      γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (∑ t ∈ Finset.range T, ‖w t‖) ^ (b / a) := by
  rcases hf with ⟨ha1, hb1, hγ, hbound⟩
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hiss := hbound T x₀ hx₀ w hw
  set d : ℕ → ℝ := fun t ↦ ‖disturbedTraj f x₀ w t - disturbedTraj f x₀ 0 t‖
  have hd0 : d 0 = 0 := by simp [d]
  have hd_nn : ∀ t, 0 ≤ d t := fun t ↦ norm_nonneg _
  have hsum_shift : ∑ t ∈ Finset.range (T + 1), d t = ∑ t ∈ Finset.range T, d (t + 1) := by
    rw [Finset.sum_range_succ', hd0, add_zero]
  have hpow_shift :
      ∑ t ∈ Finset.range (T + 1), d t ^ a = ∑ t ∈ Finset.range T, d (t + 1) ^ a := by
    rw [Finset.sum_range_succ', hd0, Real.zero_rpow ha0.ne', add_zero]
  have hrpow_sum :
      (∑ t ∈ Finset.range T, d (t + 1)) ^ a ≤
        (T : ℝ) ^ (a - 1) * ∑ t ∈ Finset.range T, d (t + 1) ^ a := by
    simpa [Finset.card_range] using
      Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.range T) (f := fun t ↦ d (t + 1))
        ha1 (fun t _ ↦ hd_nn (t + 1))
  have hw_rpow :
      ∑ t ∈ Finset.range T, ‖w t‖ ^ b ≤ (∑ t ∈ Finset.range T, ‖w t‖) ^ b :=
    sum_rpow_le_rpow_sum (Finset.range T) (fun t _ ↦ norm_nonneg _) hb1
  have hstep1 :
      (∑ t ∈ Finset.range (T + 1), d t) ^ a ≤
        (T : ℝ) ^ (a - 1) * (γ * (∑ t ∈ Finset.range T, ‖w t‖) ^ b) := by
    rw [hsum_shift]
    refine hrpow_sum.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    rw [← hpow_shift]
    exact hiss.trans (mul_le_mul_of_nonneg_left hw_rpow hγ.le)
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), d t :=
    Finset.sum_nonneg fun t _ ↦ hd_nn t
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn a) hstep1 (one_div_nonneg.mpr ha0.le)
  rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel ha0.ne', Real.rpow_one] at hroot
  have hwsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ‖w t‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hrhs_eq :
      ((T : ℝ) ^ (a - 1) * (γ * (∑ t ∈ Finset.range T, ‖w t‖) ^ b)) ^ (1 / a) =
        γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (∑ t ∈ Finset.range T, ‖w t‖) ^ (b / a) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg T) _)
      (mul_nonneg hγ.le (Real.rpow_nonneg hwsum_nn b))]
    rw [Real.mul_rpow hγ.le (Real.rpow_nonneg hwsum_nn b)]
    rw [← Real.rpow_mul (Nat.cast_nonneg T), ← Real.rpow_mul hwsum_nn]
    have hTexp : (a - 1) * (1 / a) = 1 - 1 / a := by field_simp [ha0.ne']
    have hbexp : b * (1 / a) = b / a := by ring
    rw [hTexp, hbexp]
    ring
  rw [hrhs_eq] at hroot
  exact hroot

end IncrementalISS

/-! ### Jensen expectation trajectory bounds -/

section ExpectationBounds

open MeasureTheory

section DisturbedExpectation

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]

/-- Expectation bound on disturbed trajectories under `(a, b, γ)`-$\delta$ISS with `b ≤ a`:
applying `sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS` pointwise and Jensen's inequality
for the concave map `r ↦ r ^ (b / a)` on `[0, ∞)`. -/
theorem integral_sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : X → X} {𝕏 𝕎 : Set X} {a b γ : ℝ} (hf : IsIncrementallyISS f 𝕏 𝕎 a b γ)
    (hba : b ≤ a) {T : ℕ} {x₀ : Ω → X} {w : Ω → ℕ → X}
    (hx₀ : ∀ᵐ ω ∂μ, x₀ ω ∈ 𝕏) (hw : ∀ᵐ ω ∂μ, ∀ t < T, w ω t ∈ 𝕎)
    (hIntDist : Integrable (fun ω ↦
      ∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj f (x₀ ω) (w ω) t - disturbedTraj f (x₀ ω) 0 t‖) μ)
    (hIntW : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ‖w ω t‖) μ)
    (hIntWpow : Integrable (fun ω ↦ (∑ t ∈ Finset.range T, ‖w ω t‖) ^ (b / a)) μ) :
    ∫ ω, (∑ t ∈ Finset.range (T + 1),
      ‖disturbedTraj f (x₀ ω) (w ω) t - disturbedTraj f (x₀ ω) 0 t‖) ∂μ ≤
      γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) *
        (∑ t ∈ Finset.range T, ∫ ω, ‖w ω t‖ ∂μ) ^ (b / a) := by
  have ha1 : 1 ≤ a := hf.1
  have hb1 : 1 ≤ b := hf.2.1
  have hγ : 0 < γ := hf.2.2.1
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hp0 : 0 ≤ b / a := div_nonneg (by linarith) ha0.le
  have hp1 : b / a ≤ 1 := (div_le_one ha0).mpr hba
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ‖w ω t‖
  have hIntS : Integrable S μ := integrable_finsetSum _ fun t ht ↦ hIntW t ht
  have hC_nn : 0 ≤ γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) :=
    mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg (Nat.cast_nonneg T) _)
  have hIntRHS : Integrable (fun ω ↦ γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (S ω) ^ (b / a)) μ :=
    hIntWpow.const_mul (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a))
  have h_ae_le : ∀ᵐ ω ∂μ,
      (∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj f (x₀ ω) (w ω) t - disturbedTraj f (x₀ ω) 0 t‖) ≤
        γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (S ω) ^ (b / a) := by
    filter_upwards [hx₀, hw] with ω hωx hωw
    exact sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS hf hωx hωw
  have hint_mono :
      ∫ ω, (∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj f (x₀ ω) (w ω) t - disturbedTraj f (x₀ ω) 0 t‖) ∂μ ≤
        ∫ ω, (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (S ω) ^ (b / a)) ∂μ :=
    integral_mono_ae hIntDist hIntRHS h_ae_le
  have hconst_out :
      ∫ ω, (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (S ω) ^ (b / a)) ∂μ =
        γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * ∫ ω, (S ω) ^ (b / a) ∂μ :=
    integral_const_mul _ _
  have hjensen :
      ∫ ω, (S ω) ^ (b / a) ∂μ ≤ (∫ ω, S ω ∂μ) ^ (b / a) := by
    have hconc := Real.concaveOn_rpow hp0 hp1
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (b / a)) (Set.Ici 0) :=
      (Real.continuous_rpow_const hp0).continuousOn
    have hS_nonneg : ∀ᵐ ω ∂μ, S ω ∈ Set.Ici (0 : ℝ) :=
      Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    exact hconc.le_map_integral hcont isClosed_Ici hS_nonneg hIntS hIntWpow
  have hS_int : ∫ ω, S ω ∂μ = ∑ t ∈ Finset.range T, ∫ ω, ‖w ω t‖ ∂μ :=
    integral_finsetSum _ fun t ht ↦ hIntW t ht
  calc
    ∫ ω, (∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj f (x₀ ω) (w ω) t - disturbedTraj f (x₀ ω) 0 t‖) ∂μ
        ≤ γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * ∫ ω, (S ω) ^ (b / a) ∂μ := by
          rw [← hconst_out]; exact hint_mono
    _ ≤ γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * (∫ ω, S ω ∂μ) ^ (b / a) :=
          mul_le_mul_of_nonneg_left hjensen hC_nn
    _ = γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) *
          (∑ t ∈ Finset.range T, ∫ ω, ‖w ω t‖ ∂μ) ^ (b / a) := by
          rw [hS_int]

end DisturbedExpectation

section FeedbackExpectation

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Specialized expectation trajectory bound for control-affine systems under
`(a, b, γ)`-$\delta$ISS of `closedLoopMap f g πStar` with `‖g x‖ ≤ Lg`: bounds the expected
time-averaged deviation
`(1 / T) * ∑ t = 0..T ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖` in
terms of the expected policy errors along `feedbackTraj f g πHat`. -/
theorem integral_avg_norm_feedbackTraj_sub_le [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D]
    {f : X → X} {g : X → U →L[ℝ] X} {πStar : X → U} {πHat : ℕ → X → U}
    {𝕏 𝕎 : Set X} {a b γ Lg : ℝ} (hf : IsIncrementallyISS (closedLoopMap f g πStar) 𝕏 𝕎 a b γ)
    (hba : b ≤ a) (hg : ∀ x, ‖g x‖ ≤ Lg)
    {T : ℕ} (hT : 1 ≤ T) (hx₀ : ∀ᵐ x₀ ∂D, x₀ ∈ 𝕏)
    (hw : ∀ᵐ x₀ ∂D, ∀ t < T, imitationDisturbance f g πStar πHat x₀ t ∈ 𝕎)
    (hIntTraj : Integrable (fun x₀ ↦
      ∑ t ∈ Finset.range (T + 1),
        ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖) D)
    (hIntDis : ∀ t ∈ Finset.range T,
      Integrable (fun x₀ ↦ ‖imitationDisturbance f g πStar πHat x₀ t‖) D)
    (hIntDisPow : Integrable (fun x₀ ↦
      (∑ t ∈ Finset.range T, ‖imitationDisturbance f g πStar πHat x₀ t‖) ^ (b / a)) D)
    (hIntPol : ∀ t ∈ Finset.range T,
      Integrable (fun x₀ ↦
        ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖) D) :
    ∫ x₀, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range (T + 1),
      ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖) ∂D ≤
      (γ / (T : ℝ)) ^ (1 / a) *
        (Lg * ∑ t ∈ Finset.range T,
          ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D) ^
          (b / a) := by
  have ha1 : 1 ≤ a := hf.1
  have hb1 : 1 ≤ b := hf.2.1
  have hγ : 0 < γ := hf.2.2.1
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have h_traj_eq : ∀ x₀ : X,
      (∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj (closedLoopMap f g πStar) x₀ (imitationDisturbance f g πStar πHat x₀) t -
          disturbedTraj (closedLoopMap f g πStar) x₀ 0 t‖) =
      ∑ t ∈ Finset.range (T + 1),
        ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖ := by
    intro x₀
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [disturbedTraj_closedLoopMap_eq_feedbackTraj,
      disturbedTraj_closedLoopMap_zero_eq_stationaryFeedbackTraj, norm_sub_rev]
  have hIntDist' : Integrable (fun x₀ ↦
      ∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj (closedLoopMap f g πStar) x₀ (imitationDisturbance f g πStar πHat x₀) t -
          disturbedTraj (closedLoopMap f g πStar) x₀ 0 t‖) D :=
    hIntTraj.congr (Filter.Eventually.of_forall fun x₀ ↦ (h_traj_eq x₀).symm)
  have hbase := integral_sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS
    (μ := D) hf hba hx₀ hw hIntDist' hIntDis hIntDisPow
  have hbase' :
      ∫ x₀, ∑ t ∈ Finset.range (T + 1),
        ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖ ∂D ≤
      γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) *
        (∑ t ∈ Finset.range T, ∫ x₀, ‖imitationDisturbance f g πStar πHat x₀ t‖ ∂D) ^ (b / a) := by
    simpa only [h_traj_eq] using hbase
  have hdis_le : ∀ t ∈ Finset.range T,
      ∫ x₀, ‖imitationDisturbance f g πStar πHat x₀ t‖ ∂D ≤
        Lg * ∫ x₀,
          ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D := by
    intro t ht
    have hpt : ∀ x₀ : X,
        ‖imitationDisturbance f g πStar πHat x₀ t‖ ≤
          Lg * ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ := by
      intro x₀
      rw [imitationDisturbance_apply, norm_sub_rev (πStar _) (πHat t _)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _))
    calc
      ∫ x₀, ‖imitationDisturbance f g πStar πHat x₀ t‖ ∂D
          ≤ ∫ x₀,
              Lg * ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D :=
            integral_mono (hIntDis t ht) ((hIntPol t ht).const_mul Lg) hpt
      _ = Lg * ∫ x₀,
            ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D :=
          integral_const_mul _ _
  have hsum_dis_le :
      ∑ t ∈ Finset.range T, ∫ x₀, ‖imitationDisturbance f g πStar πHat x₀ t‖ ∂D ≤
        Lg * ∑ t ∈ Finset.range T,
          ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hdis_le
  have hsum_dis_nn :
      0 ≤ ∑ t ∈ Finset.range T, ∫ x₀, ‖imitationDisturbance f g πStar πHat x₀ t‖ ∂D :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hba_nn : 0 ≤ b / a := div_nonneg (by linarith) ha0.le
  have hrpow_dis_le :
      (∑ t ∈ Finset.range T, ∫ x₀, ‖imitationDisturbance f g πStar πHat x₀ t‖ ∂D) ^ (b / a) ≤
        (Lg * ∑ t ∈ Finset.range T,
          ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D) ^
          (b / a) :=
    Real.rpow_le_rpow hsum_dis_nn hsum_dis_le hba_nn
  have hC_nn : 0 ≤ γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) :=
    mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg (Nat.cast_nonneg T) _)
  have hcomb :
      ∫ x₀, ∑ t ∈ Finset.range (T + 1),
        ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖ ∂D ≤
      γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) *
        (Lg * ∑ t ∈ Finset.range T,
          ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D) ^
          (b / a) :=
    hbase'.trans (mul_le_mul_of_nonneg_left hrpow_dis_le hC_nn)
  have hdiv := mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.mpr hT_pos.le)
  rw [← integral_const_mul] at hdiv
  have hcoeff :
      (1 / (T : ℝ)) * (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a)) = (γ / (T : ℝ)) ^ (1 / a) := by
    rw [Real.div_rpow hγ.le hT_pos.le]
    have hTpow : (1 / (T : ℝ)) * (T : ℝ) ^ (1 - 1 / a) = ((T : ℝ) ^ (1 / a))⁻¹ := by
      rw [one_div, ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hT_pos]
      rw [show (-1 : ℝ) + (1 - 1 / a) = -(1 / a) by ring, Real.rpow_neg hT_pos.le]
    calc
      (1 / (T : ℝ)) * (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a))
          = γ ^ (1 / a) * ((1 / (T : ℝ)) * (T : ℝ) ^ (1 - 1 / a)) := by ring
      _ = γ ^ (1 / a) * ((T : ℝ) ^ (1 / a))⁻¹ := by rw [hTpow]
      _ = γ ^ (1 / a) / (T : ℝ) ^ (1 / a) := (div_eq_mul_inv _ _).symm
  calc
    ∫ x₀, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range (T + 1),
        ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πHat x₀ t‖) ∂D
        ≤ (1 / (T : ℝ)) * (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) *
            (Lg * ∑ t ∈ Finset.range T,
              ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D) ^
              (b / a)) := hdiv
    _ = ((1 / (T : ℝ)) * (γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a))) *
          (Lg * ∑ t ∈ Finset.range T,
            ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D) ^
            (b / a) := by ring
    _ = (γ / (T : ℝ)) ^ (1 / a) *
          (Lg * ∑ t ∈ Finset.range T,
            ∫ x₀, ‖πStar (feedbackTraj f g πHat x₀ t) - πHat t (feedbackTraj f g πHat x₀ t)‖ ∂D) ^
            (b / a) := by rw [hcoeff]

end FeedbackExpectation

end ExpectationBounds

/-! ### Concrete intended-domain witness -/

section ConcreteWitness

private lemma norm_disturbedTraj_half_sub_le (x₀ : EuclideanSpace ℝ (Fin 2))
    (w : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ∀ t : ℕ, ‖disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ w t -
      disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ 0 t‖ ≤
      ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - 1 - k) * ‖w k‖ := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [disturbedTraj_succ, disturbedTraj_succ]
    simp only [Pi.zero_apply, add_zero]
    set d_t :=
      disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ w t -
        disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ 0 t
    have hsplit :
        ((1 / 2 : ℝ) • disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ w t +
            w t) -
          (1 / 2 : ℝ) • disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ 0 t =
          (1 / 2 : ℝ) • d_t + w t := by
      simp only [d_t, smul_sub]
      abel
    rw [hsplit]
    have htri : ‖(1 / 2 : ℝ) • d_t + w t‖ ≤ (1 / 2 : ℝ) * ‖d_t‖ + ‖w t‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hstep :
        (1 / 2 : ℝ) * ‖d_t‖ + ‖w t‖ ≤
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - 1 - k) * ‖w k‖) + ‖w t‖ :=
      add_le_add_left (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2)) _
    refine htri.trans (hstep.trans_eq ?_)
    rw [Finset.sum_range_succ, Finset.mul_sum, Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have hexp : t - k = (t - 1 - k) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]

private lemma sum_geom_half_le_two (T k : ℕ) (hk : k < T) :
    ∑ t ∈ Finset.Ico (k + 1) (T + 1), (1 / 2 : ℝ) ^ (t - 1 - k) ≤ 2 := by
  have hshift :
      ∑ t ∈ Finset.Ico (k + 1) (T + 1), (1 / 2 : ℝ) ^ (t - 1 - k) =
        ∑ j ∈ Finset.range (T - k), (1 / 2 : ℝ) ^ j := by
    refine Finset.sum_bij (fun t _ ↦ t - (k + 1)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_Ico] at ht₁ ht₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Ico] at ht
      congr 1
      omega
  rw [hshift, geom_sum_eq (by norm_num)]
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (T - k) := pow_nonneg (by norm_num) _
  have hnum : (1 / 2 : ℝ) ^ (T - k) - 1 = -(1 - (1 / 2 : ℝ) ^ (T - k)) := by ring
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hnum, neg_div_neg_eq]
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- Concrete non-degenerate intended-domain witness of `IsIncrementallyISS`: on
`EuclideanSpace ℝ (Fin 2)`, the linear contraction `f x = (1 / 2 : ℝ) • x` satisfies
`(1, 1, 2)`-$\delta$ISS on `Set.univ × Set.univ`. -/
theorem exists_isIncrementallyISS_linear_contraction_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (𝕏 𝕎 : Set (EuclideanSpace ℝ (Fin 2))) (a b γ : ℝ),
      𝕏 = Set.univ ∧ 𝕎 = Set.univ ∧
      IsIncrementallyISS f 𝕏 𝕎 a b γ ∧ a = 1 ∧ b = 1 ∧ γ = 2 := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) • x, Set.univ, Set.univ, 1, 1, 2, rfl, rfl, ?_, rfl, rfl, rfl⟩
  refine ⟨le_rfl, le_rfl, by norm_num, fun T x₀ _ w _ ↦ ?_⟩
  simp only [Real.rpow_one]
  calc
    ∑ t ∈ Finset.range (T + 1),
        ‖disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ w t -
          disturbedTraj (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) x₀ 0 t‖
        ≤ ∑ t ∈ Finset.range (T + 1), ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - 1 - k) * ‖w k‖ :=
          Finset.sum_le_sum fun t _ ↦ norm_disturbedTraj_half_sub_le x₀ w t
    _ = ∑ k ∈ Finset.range T,
          (∑ t ∈ Finset.Ico (k + 1) (T + 1), (1 / 2 : ℝ) ^ (t - 1 - k)) * ‖w k‖ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, Sigma.forall] <;>
          omega
    _ ≤ ∑ k ∈ Finset.range T, 2 * ‖w k‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (sum_geom_half_le_two T k (Finset.mem_range.mp hk)) (norm_nonneg _)
    _ = 2 * ∑ k ∈ Finset.range T, ‖w k‖ := (Finset.mul_sum _ _ _).symm

end ConcreteWitness

end Papers.arxiv_2210_09206
