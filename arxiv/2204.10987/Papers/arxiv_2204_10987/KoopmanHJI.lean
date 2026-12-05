module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya, "Koopman-based Policy Iteration for Robust
Optimal Control", arXiv:2204.10987 (v1), https://arxiv.org/abs/2204.10987v1. Original paper
copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2204_10987.EDMD
public import Papers.arxiv_2204_10987.KoopmanGenerator

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Koopman Hamilton–Jacobi–Isaacs Equation, Isaacs Hamiltonian, and Necessity

Continuous-time control- and disturbance-affine dynamics, two-player zero-sum differential game
performance index, classical and Koopman Hamilton–Jacobi–Isaacs equations (HJIE), Isaacs
completion of squares, and the Koopman derivation of the HJIE from open-loop saddle-point
optimality in Krolicki, Sutavani, and Vaidya, *Koopman-based Policy Iteration for Robust Optimal
Control* (`arXiv:2204.10987v1`).

## Main declarations

- `Papers.arxiv_2204_10987.controlAffineField`,
  `Papers.arxiv_2204_10987.IsControlAffineTrajectory`,
  `Papers.arxiv_2204_10987.closedLoopField`,
  `Papers.arxiv_2204_10987.IsSmoothEquilibriumDynamics`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.equilibrium_zero`: control-affine dynamics and
  equilibrium flows.
- `Papers.arxiv_2204_10987.gameStageCost`, `Papers.arxiv_2204_10987.feedbackStageCost`,
  `Papers.arxiv_2204_10987.gamePerformanceIndex`,
  `Papers.arxiv_2204_10987.feedbackValueIntegral`,
  `Papers.arxiv_2204_10987.optimalControlLaw`, `Papers.arxiv_2204_10987.optimalAdversaryLaw`,
  `Papers.arxiv_2204_10987.origin_equilibrium_of_nonneg`: stage costs, Koopman value integrals,
  and optimal feedback laws.
- `Papers.arxiv_2204_10987.classicalHJIResidual`,
  `Papers.arxiv_2204_10987.IsClassicalHJISol`,
  `Papers.arxiv_2204_10987.IsKoopmanPolicyEvalSol`, `Papers.arxiv_2204_10987.IsKoopmanHJISol`,
  `Papers.arxiv_2204_10987.isaacsHamiltonian`,
  `Papers.arxiv_2204_10987.isaacsHamiltonian_eq_completion_of_squares`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_and_zero_iff_isClassicalHJISol`,
  `Papers.arxiv_2204_10987.isSaddlePointOn_isaacsHamiltonian_iff`,
  `Papers.arxiv_2204_10987.deriv_isaacsHamiltonian_eq_zero_iff`: Isaacs completion of squares,
  Koopman–HJIE equivalence, and pointwise saddle/critical-point characterizations.
- `Papers.arxiv_2204_10987.isKoopmanPolicyEvalSol_feedbackValueIntegral`,
  `Papers.arxiv_2204_10987.koopmanHJI_of_openLoop_saddlePoint`: Koopman policy-evaluation PDE and
  necessity of the Koopman HJIE for an open-loop saddle point.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2204.10987v1`):
- Section III, `\eqref{System_dynamics}`, `\eqref{minmax_prob2}`
  (lines 191--201, 239--243): `Papers.arxiv_2204_10987.controlAffineField`,
  `Papers.arxiv_2204_10987.IsControlAffineTrajectory`,
  `Papers.arxiv_2204_10987.closedLoopField`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.isControlAffineTrajectory`,
  `Papers.arxiv_2204_10987.koopmanGen_controlAffineField`,
  `Papers.arxiv_2204_10987.koopmanGen_closedLoopField`,
  `Papers.arxiv_2204_10987.IsSmoothEquilibriumDynamics`,
  `Papers.arxiv_2204_10987.IsSmoothEquilibriumDynamics.contDiff_closedLoopField`,
  `Papers.arxiv_2204_10987.IsSmoothEquilibriumDynamics.closedLoopField_zero`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.equilibrium_zero`.
- Section III, `\eqref{perf_cost}`, `(8)`, `\eqref{integral}`, `\eqref{control_form}`
  (lines 202--228, 258--260, 271--274): `Papers.arxiv_2204_10987.gameStageCost`,
  `Papers.arxiv_2204_10987.feedbackStageCost`,
  `Papers.arxiv_2204_10987.costRegressionTarget_apply_eq_neg_feedbackStageCost`,
  `Papers.arxiv_2204_10987.gamePerformanceIndex`,
  `Papers.arxiv_2204_10987.feedbackValueIntegral`,
  `Papers.arxiv_2204_10987.feedbackValueIntegral_eq_gamePerformanceIndex`,
  `Papers.arxiv_2204_10987.optimalControlLaw`, `Papers.arxiv_2204_10987.optimalAdversaryLaw`,
  `Papers.arxiv_2204_10987.kpiControlUpdate_eq_optimalControlLaw`,
  `Papers.arxiv_2204_10987.kpiAdversaryUpdate_eq_optimalAdversaryLaw`,
  `Papers.arxiv_2204_10987.origin_equilibrium_of_nonneg`.
- Section III, `\eqref{HJI_orig}`, Theorem 1, and `\eqref{ee}`
  (lines 219--228, 246--276): `Papers.arxiv_2204_10987.classicalHJIResidual`,
  `Papers.arxiv_2204_10987.inner_gradient_smul_self_eq_koopmanGen_sq`,
  `Papers.arxiv_2204_10987.IsClassicalHJISol`,
  `Papers.arxiv_2204_10987.IsKoopmanPolicyEvalSol`, `Papers.arxiv_2204_10987.IsKoopmanHJISol`,
  `Papers.arxiv_2204_10987.isaacsHamiltonian`,
  `Papers.arxiv_2204_10987.isaacsHamiltonian_eq_completion_of_squares`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_iff_forall_classicalHJIResidual_eq_zero`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_and_zero_iff_isClassicalHJISol`,
  `Papers.arxiv_2204_10987.isSaddlePointOn_isaacsHamiltonian_iff`,
  `Papers.arxiv_2204_10987.deriv_isaacsHamiltonian_eq_zero_iff`,
  `Papers.arxiv_2204_10987.isKoopmanPolicyEvalSol_feedbackValueIntegral`,
  `Papers.arxiv_2204_10987.koopmanHJI_of_openLoop_saddlePoint`.

## Formalization Notes

In Section III (`arXiv:2204.10987v1`, line 269), the Barbalat proof step asserts time-uniform
continuity of the closed-loop orbit on $[0, \infty)$ without a boundedness condition;
`Papers.arxiv_2204_10987.isKoopmanPolicyEvalSol_feedbackValueIntegral` proves `\eqref{ee}`
directly via the semiflow integral-shift identity (note also that the inline definition of
$\varphi$ on line 261 omits the exponent $2$ on $\ell$ present in `\eqref{perf_cost}` and
`\eqref{ee}`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2204_10987

/-! ### 1. Control- and disturbance-affine dynamics and smooth equilibrium assumption -/

section ControlAffineDynamics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Control- and disturbance-affine vector field `f(x) + u • g(x) + w • h(x)`. -/
def controlAffineField (f g h : E → E) (x : E) (u w : ℝ) : E := f x + u • g x + w • h x

/-- Definitional formula for `Papers.arxiv_2204_10987.controlAffineField`. -/
theorem controlAffineField_def (f g h : E → E) (x : E) (u w : ℝ) :
    controlAffineField f g h x u w = f x + u • g x + w • h x := by rfl

@[simp, grind =]
theorem controlAffineField_apply (f g h : E → E) (x : E) (u w : ℝ) :
    controlAffineField f g h x u w = f x + u • g x + w • h x := by rfl

/-- At zero control and zero disturbance, `controlAffineField` reduces to the drift `f x`. -/
theorem controlAffineField_zero (f g h : E → E) (x : E) :
    controlAffineField f g h x 0 0 = f x := by simp

/-- Forward trajectory predicate for `(f, g, h)` from `x₀` under open-loop inputs `(u, w)`. -/
def IsControlAffineTrajectory (f g h : E → E) (x₀ : E) (u w : ℝ → ℝ) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Ici (0 : ℝ)) ∧
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (controlAffineField f g h (x t) (u t) (w t)) (Ici t) t

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsControlAffineTrajectory`. -/
theorem isControlAffineTrajectory_def (f g h : E → E) (x₀ : E) (u w : ℝ → ℝ) (x : ℝ → E) :
    IsControlAffineTrajectory f g h x₀ u w x = (x 0 = x₀ ∧ ContinuousOn x (Ici (0 : ℝ)) ∧
      ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt x (controlAffineField f g h (x t) (u t) (w t)) (Ici t) t) := by
  rfl

@[simp, grind =]
theorem isControlAffineTrajectory_iff {f g h : E → E} {x₀ : E} {u w : ℝ → ℝ} {x : ℝ → E} :
    IsControlAffineTrajectory f g h x₀ u w x ↔ x 0 = x₀ ∧ ContinuousOn x (Ici (0 : ℝ)) ∧
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (controlAffineField f g h (x t) (u t) (w t)) (Ici t) t := by
  rfl

/-- Initial-state projection for `IsControlAffineTrajectory`. -/
theorem IsControlAffineTrajectory.init {f g h : E → E} {x₀ : E} {u w : ℝ → ℝ} {x : ℝ → E}
    (hx : IsControlAffineTrajectory f g h x₀ u w x) : x 0 = x₀ := hx.1

/-- Continuity on `[0, ∞)` of a control-affine trajectory. -/
theorem IsControlAffineTrajectory.continuousOn {f g h : E → E} {x₀ : E} {u w : ℝ → ℝ} {x : ℝ → E}
    (hx : IsControlAffineTrajectory f g h x₀ u w x) : ContinuousOn x (Ici (0 : ℝ)) := hx.2.1

/-- Right-derivative law along a control-affine trajectory at `t ≥ 0`. -/
theorem IsControlAffineTrajectory.hasDerivWithinAt {f g h : E → E} {x₀ : E} {u w : ℝ → ℝ}
    {x : ℝ → E} (hx : IsControlAffineTrajectory f g h x₀ u w x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (controlAffineField f g h (x t) (u t) (w t)) (Ici t) t := hx.2.2 t ht

/-- Closed-loop vector field `f(x) + k(x) • g(x) + l(x) • h(x)` under feedback policies `(k, l)`. -/
def closedLoopField (f g h : E → E) (k l : E → ℝ) (x : E) : E :=
  controlAffineField f g h x (k x) (l x)

/-- Definitional formula for `Papers.arxiv_2204_10987.closedLoopField`. -/
theorem closedLoopField_def (f g h : E → E) (k l : E → ℝ) (x : E) :
    closedLoopField f g h k l x = controlAffineField f g h x (k x) (l x) := by rfl

@[simp, grind =]
theorem closedLoopField_apply (f g h : E → E) (k l : E → ℝ) (x : E) :
    closedLoopField f g h k l x = f x + k x • g x + l x • h x := by rfl

/-- Every forward orbit of an autonomous flow `s` of `closedLoopField f g h k l` is a
control-affine trajectory under `t ↦ k (s t x₀)` and `t ↦ l (s t x₀)`. -/
theorem IsAutonomousFlow.isControlAffineTrajectory {f g h : E → E} {k l : E → ℝ} {s : ℝ → E → E}
    (hs : IsAutonomousFlow (closedLoopField f g h k l) s) (x₀ : E) :
    IsControlAffineTrajectory f g h x₀ (fun t ↦ k (s t x₀)) (fun t ↦ l (s t x₀))
      (fun t ↦ s t x₀) := by
  refine ⟨hs.isSemiflow.map_zero x₀, hs.continuousOn_orbit x₀, fun t ht ↦ ?_⟩
  simpa only [closedLoopField_apply, controlAffineField_apply] using
    (hs.hasDerivWithinAt x₀ ht).mono (Ici_subset_Ici.mpr ht)

/-- Standing smooth equilibrium dynamics assumption: `f`, `g`, `h` are `C¹` and `f 0 = 0`. -/
def IsSmoothEquilibriumDynamics (f g h : E → E) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h ∧ f 0 = 0

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsSmoothEquilibriumDynamics`. -/
theorem isSmoothEquilibriumDynamics_def (f g h : E → E) : IsSmoothEquilibriumDynamics f g h =
    (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h ∧ f 0 = 0) := by rfl

@[simp, grind =]
theorem isSmoothEquilibriumDynamics_iff {f g h : E → E} :
    IsSmoothEquilibriumDynamics f g h ↔
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h ∧ f 0 = 0 := by rfl

/-- Under `IsSmoothEquilibriumDynamics f g h` and `C¹` policies `k, l`, `closedLoopField` is
`C¹`. -/
theorem IsSmoothEquilibriumDynamics.contDiff_closedLoopField {f g h : E → E} {k l : E → ℝ}
    (hdyn : IsSmoothEquilibriumDynamics f g h) (hk : ContDiff ℝ 1 k) (hl : ContDiff ℝ 1 l) :
    ContDiff ℝ 1 (closedLoopField f g h k l) :=
  (hdyn.1.add (hk.smul hdyn.2.1)).add (hl.smul hdyn.2.2.1)

/-- Under `IsSmoothEquilibriumDynamics f g h`, if `k 0 = 0` and `l 0 = 0`, then
`closedLoopField f g h k l 0 = 0`. -/
theorem IsSmoothEquilibriumDynamics.closedLoopField_zero {f g h : E → E} {k l : E → ℝ}
    (hdyn : IsSmoothEquilibriumDynamics f g h) (hk : k 0 = 0) (hl : l 0 = 0) :
    closedLoopField f g h k l 0 = 0 := by simp [hdyn.2.2.2, hk, hl]

private lemma iterate_zero_of_map_zero {X : Type*} [Zero X] {φ : X → X} (h0 : φ 0 = 0) :
    ∀ m : ℕ, φ^[m] 0 = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_zero_of_map_zero h0 m, h0]

/-- For any `C¹` vector field `F : E → E` with `F 0 = 0`, every autonomous flow `s` of `F` leaves
the equilibrium `0` invariant for all `t ≥ 0`. -/
theorem IsAutonomousFlow.equilibrium_zero {F : E → E} {s : ℝ → E → E}
    (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0) (hs : IsAutonomousFlow F s) {t : ℝ} (ht : 0 ≤ t) :
    s t 0 = 0 := by
  obtain ⟨K, U, hU, hlip⟩ := hF.locallyLipschitz (0 : E)
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hmem0 : (fun τ : ℝ ↦ s τ (0 : E)) 0 ∈ Metric.ball (0 : E) r := by
    simpa only [hs.isSemiflow.map_zero] using Metric.mem_ball_self hr_pos
  obtain ⟨V, hV_open, h0V, hV_sub⟩ := mem_nhdsWithin.mp
    ((hs.continuousOn_orbit 0 0 le_rfl).preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds hmem0))
  obtain ⟨δ, hδ_pos, hδV⟩ := Metric.mem_nhds_iff.mp (hV_open.mem_nhds h0V)
  have hδ'_pos : 0 < δ / 2 := half_pos hδ_pos
  have hsmall : ∀ τ ∈ Icc (0 : ℝ) (δ / 2), s τ 0 = 0 := fun τ hτ ↦
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ Metric.ball (0 : E) r)
      (K := K) (f := fun τ ↦ s τ 0) (g := fun _ ↦ (0 : E)) (fun _ _ ↦ hlip.mono hrU)
      ((hs.continuousOn_orbit 0).mono Icc_subset_Ici_self)
      (fun τ hτ' ↦ (hs.hasDerivWithinAt 0 hτ'.1).mono (Ici_subset_Ici.mpr hτ'.1))
      (fun τ hτ' ↦ hV_sub ⟨hδV (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ'.1]; linarith [hτ'.2]),
        hτ'.1⟩)
      continuousOn_const (fun τ _ ↦ by simpa only [hF0] using hasDerivWithinAt_const τ (Ici τ) 0)
      (fun _ _ ↦ Metric.mem_ball_self hr_pos) (hs.isSemiflow.map_zero 0) hτ
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (δ / 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (div_nonneg ht hδ'_pos.le) hn
  have hτ_nn : 0 ≤ t / (n : ℝ) := div_nonneg ht hn_pos.le
  have hτ_le : t / (n : ℝ) ≤ δ / 2 := (div_le_iff₀ hn_pos).mpr
    (((div_lt_iff₀ hδ'_pos).mp hn).le.trans_eq (mul_comm _ _))
  rw [← mul_div_cancel₀ t hn_pos.ne', hs.isSemiflow.iterate_eq n hτ_nn 0]
  exact iterate_zero_of_map_zero (hsmall _ ⟨hτ_nn, hτ_le⟩) n
end ControlAffineDynamics

section ControlAffineGenerator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Affine decomposition of `koopmanGen` for `controlAffineField` at fixed `(u, w)`. -/
theorem koopmanGen_controlAffineField (f g h : E → E) (u w : ℝ) (V : E → ℝ) (x : E) :
    koopmanGen (fun y ↦ controlAffineField f g h y u w) V x =
      koopmanGen f V x + u * koopmanGen g V x + w * koopmanGen h V x := by
  simp only [controlAffineField_apply]
  rw [koopmanGen_add_field, koopmanGen_add_field,
    koopmanGen_smul_field (fun _ ↦ u), koopmanGen_smul_field (fun _ ↦ w)]

/-- Affine decomposition of `koopmanGen` for `closedLoopField` under policies `(k, l)`. -/
theorem koopmanGen_closedLoopField (f g h : E → E) (k l V : E → ℝ) (x : E) :
    koopmanGen (closedLoopField f g h k l) V x =
      koopmanGen f V x + k x * koopmanGen g V x + l x * koopmanGen h V x := by
  rw [funext (closedLoopField_apply f g h k l), koopmanGen_add_field, koopmanGen_add_field,
    koopmanGen_smul_field, koopmanGen_smul_field]
end ControlAffineGenerator

/-! ### 2. Performance index, Koopman value integral, and optimal feedback laws -/

section PerformanceIndex
variable {E : Type*}

/-- Instantaneous differential-game running cost `q(x) + r * u ^ 2 - γ ^ 2 * w ^ 2`. -/
def gameStageCost (q : E → ℝ) (r γ : ℝ) (x : E) (u w : ℝ) : ℝ := q x + r * u ^ 2 - γ ^ 2 * w ^ 2

/-- Definitional formula for `Papers.arxiv_2204_10987.gameStageCost`. -/
theorem gameStageCost_def (q : E → ℝ) (r γ : ℝ) (x : E) (u w : ℝ) :
    gameStageCost q r γ x u w = q x + r * u ^ 2 - γ ^ 2 * w ^ 2 := by rfl

@[simp, grind =]
theorem gameStageCost_apply (q : E → ℝ) (r γ : ℝ) (x : E) (u w : ℝ) :
    gameStageCost q r γ x u w = q x + r * u ^ 2 - γ ^ 2 * w ^ 2 := by rfl

/-- Closed-loop stage cost `q(x) + r * k(x) ^ 2 - γ ^ 2 * l(x) ^ 2` under policies `(k, l)`. -/
def feedbackStageCost (q : E → ℝ) (r γ : ℝ) (k l : E → ℝ) (x : E) : ℝ :=
  gameStageCost q r γ x (k x) (l x)

/-- Definitional formula for `Papers.arxiv_2204_10987.feedbackStageCost`. -/
theorem feedbackStageCost_def (q : E → ℝ) (r γ : ℝ) (k l : E → ℝ) (x : E) :
    feedbackStageCost q r γ k l x = gameStageCost q r γ x (k x) (l x) := by rfl

@[simp, grind =]
theorem feedbackStageCost_apply (q : E → ℝ) (r γ : ℝ) (k l : E → ℝ) (x : E) :
    feedbackStageCost q r γ k l x = q x + r * (k x) ^ 2 - γ ^ 2 * (l x) ^ 2 := by rfl

/-- Each entry of `costRegressionTarget` equals `-feedbackStageCost q r γ k l (xs m)`. -/
theorem costRegressionTarget_apply_eq_neg_feedbackStageCost {M : Type*} (q k l : E → ℝ) (r γ : ℝ)
    (xs : M → E) (m : M) :
    costRegressionTarget q k l r γ xs m = -feedbackStageCost q r γ k l (xs m) := by
  rw [costRegressionTarget_apply, feedbackStageCost_apply]; ring

/-- Infinite-horizon differential-game performance index
`J(x, u, w) = ∫_{(0, ∞)} gameStageCost q r γ (x t) (u t) (w t) dt`. -/
noncomputable def gamePerformanceIndex (q : E → ℝ) (r γ : ℝ) (x : ℝ → E) (u w : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), gameStageCost q r γ (x t) (u t) (w t)

/-- Definitional formula for `Papers.arxiv_2204_10987.gamePerformanceIndex`. -/
theorem gamePerformanceIndex_def (q : E → ℝ) (r γ : ℝ) (x : ℝ → E) (u w : ℝ → ℝ) :
    gamePerformanceIndex q r γ x u w =
      ∫ t in Ioi (0 : ℝ), gameStageCost q r γ (x t) (u t) (w t) := by
  rfl

/-- Infinite-horizon Koopman value integral
`V(x) = ∫_{(0, ∞)} (U_t (feedbackStageCost q r γ k l))(x) dt` along a closed-loop flow `s`. -/
noncomputable def feedbackValueIntegral (s : ℝ → E → E) (q : E → ℝ) (r γ : ℝ) (k l : E → ℝ)
    (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t (feedbackStageCost q r γ k l) x

/-- Definitional formula for `Papers.arxiv_2204_10987.feedbackValueIntegral`. -/
theorem feedbackValueIntegral_def (s : ℝ → E → E) (q : E → ℝ) (r γ : ℝ) (k l : E → ℝ) (x : E) :
    feedbackValueIntegral s q r γ k l x =
      ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t (feedbackStageCost q r γ k l) x := by
  rfl

/-- `feedbackValueIntegral` coincides with `gamePerformanceIndex` along `t ↦ s t x` and
feedback signals `t ↦ k (s t x)`, `t ↦ l (s t x)`. -/
theorem feedbackValueIntegral_eq_gamePerformanceIndex (s : ℝ → E → E) (q : E → ℝ) (r γ : ℝ)
    (k l : E → ℝ) (x : E) :
    feedbackValueIntegral s q r γ k l x =
      gamePerformanceIndex q r γ (fun t ↦ s t x) (fun t ↦ k (s t x)) (fun t ↦ l (s t x)) := by
  simp only [feedbackValueIntegral_def, gamePerformanceIndex_def,
    Dynamics.Semigroup.koopmanOp_apply, feedbackStageCost_apply, gameStageCost_apply]
end PerformanceIndex

section OptimalFeedbackLaws
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Optimal state-feedback control law `k*(x) = -(1 / 2) * r⁻¹ * (K_g V)(x)`. -/
noncomputable def optimalControlLaw (r : ℝ) (g : E → E) (V : E → ℝ) (x : E) : ℝ :=
  -(1 / 2 : ℝ) * r⁻¹ * koopmanGen g V x

/-- Definitional formula for `Papers.arxiv_2204_10987.optimalControlLaw`. -/
theorem optimalControlLaw_def (r : ℝ) (g : E → E) (V : E → ℝ) (x : E) :
    optimalControlLaw r g V x = -(1 / 2 : ℝ) * r⁻¹ * koopmanGen g V x := by rfl

@[simp, grind =]
theorem optimalControlLaw_apply (r : ℝ) (g : E → E) (V : E → ℝ) (x : E) :
    optimalControlLaw r g V x = -(1 / 2 : ℝ) * r⁻¹ * koopmanGen g V x := by rfl

/-- Optimal adversarial state-feedback law `l*(x) = (1 / (2 * γ ^ 2)) * (K_h V)(x)`. -/
noncomputable def optimalAdversaryLaw (γ : ℝ) (h : E → E) (V : E → ℝ) (x : E) : ℝ :=
  (1 / (2 * γ ^ 2)) * koopmanGen h V x

/-- Definitional formula for `Papers.arxiv_2204_10987.optimalAdversaryLaw`. -/
theorem optimalAdversaryLaw_def (γ : ℝ) (h : E → E) (V : E → ℝ) (x : E) :
    optimalAdversaryLaw γ h V x = (1 / (2 * γ ^ 2)) * koopmanGen h V x := by rfl

@[simp, grind =]
theorem optimalAdversaryLaw_apply (γ : ℝ) (h : E → E) (V : E → ℝ) (x : E) :
    optimalAdversaryLaw γ h V x = (1 / (2 * γ ^ 2)) * koopmanGen h V x := by rfl

/-- `kpiControlUpdate r g Ψ v` equals `optimalControlLaw r g (basisApprox Ψ v)`. -/
theorem kpiControlUpdate_eq_optimalControlLaw {N : Type*} [Fintype N] (r : ℝ) (g : E → E)
    (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    kpiControlUpdate r g Ψ v x = optimalControlLaw r g (basisApprox Ψ v) x := by
  rw [kpiControlUpdate_apply, optimalControlLaw_apply, koopmanGen_apply]

/-- `kpiAdversaryUpdate γ h Ψ v` equals `optimalAdversaryLaw γ h (basisApprox Ψ v)`. -/
theorem kpiAdversaryUpdate_eq_optimalAdversaryLaw {N : Type*} [Fintype N] (γ : ℝ) (h : E → E)
    (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    kpiAdversaryUpdate γ h Ψ v x = optimalAdversaryLaw γ h (basisApprox Ψ v) x := by
  rw [kpiAdversaryUpdate_apply, optimalAdversaryLaw_apply, koopmanGen_apply]

/-- If `V : E → ℝ` is nonnegative everywhere, vanishes at `0`, and is differentiable at `0`, then
`HasGradientAt V 0 0`, `gradient V 0 = 0`, `optimalControlLaw r g V 0 = 0`, and
`optimalAdversaryLaw γ h V 0 = 0`. -/
theorem origin_equilibrium_of_nonneg (r γ : ℝ) (g h : E → E) {V : E → ℝ}
    (hV0 : V 0 = 0) (hV_nonneg : ∀ x : E, 0 ≤ V x) (hV_diff : DifferentiableAt ℝ V 0) :
    HasGradientAt V 0 0 ∧ gradient V 0 = 0 ∧
      optimalControlLaw r g V 0 = 0 ∧ optimalAdversaryLaw γ h V 0 = 0 := by
  have hmin : IsLocalMin V 0 := Eventually.of_forall fun x ↦ by rw [hV0]; exact hV_nonneg x
  have hfderiv0 : fderiv ℝ V 0 = 0 := hmin.hasFDerivAt_eq_zero hV_diff.hasFDerivAt
  have hhasF : HasFDerivAt V (0 : StrongDual ℝ E) 0 := by
    simpa only [hfderiv0] using hV_diff.hasFDerivAt
  have hgrad0 : HasGradientAt V 0 0 := by rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hhasF
  have hg_eq : gradient V 0 = 0 := hgrad0.gradient
  refine ⟨hgrad0, hg_eq, ?_, ?_⟩ <;> simp [koopmanGen_apply, hg_eq]
end OptimalFeedbackLaws

/-! ### 3. Classical HJIE, Koopman policy evaluation, Koopman HJIE, and Isaacs Hamiltonian -/

section IsaacsAndHJI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Classical Hamilton–Jacobi–Isaacs PDE residual at state `x`:
`q(x) + (K_f V)(x) - (r⁻¹ / 4) * ((K_g V)(x)) ^ 2 + (1 / (4 * γ ^ 2)) * ((K_h V)(x)) ^ 2`. -/
noncomputable def classicalHJIResidual (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ)
    (x : E) : ℝ :=
  q x + koopmanGen f V x - (r⁻¹ / 4) * (koopmanGen g V x) ^ 2 +
    (1 / (4 * γ ^ 2)) * (koopmanGen h V x) ^ 2

/-- Definitional formula for `Papers.arxiv_2204_10987.classicalHJIResidual`. -/
theorem classicalHJIResidual_def (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) (x : E) :
    classicalHJIResidual f g h q r γ V x =
      q x + koopmanGen f V x - (r⁻¹ / 4) * (koopmanGen g V x) ^ 2 +
        (1 / (4 * γ ^ 2)) * (koopmanGen h V x) ^ 2 := by rfl

@[simp, grind =]
theorem classicalHJIResidual_apply (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) (x : E) :
    classicalHJIResidual f g h q r γ V x =
      q x + koopmanGen f V x - (r⁻¹ / 4) * (koopmanGen g V x) ^ 2 +
        (1 / (4 * γ ^ 2)) * (koopmanGen h V x) ^ 2 := by rfl

/-- Rank-one quadratic form identity `⟪∇V(x), ⟪g(x), ∇V(x)⟫ • g(x)⟫ = ((K_g V)(x)) ^ 2`. -/
theorem inner_gradient_smul_self_eq_koopmanGen_sq (g : E → E) (V : E → ℝ) (x : E) :
    ⟪gradient V x, ⟪g x, gradient V x⟫_ℝ • g x⟫_ℝ = (koopmanGen g V x) ^ 2 := by
  rw [inner_smul_right, real_inner_comm (g x) (gradient V x), koopmanGen_apply, sq]

/-- Classical HJIE solution predicate: `V 0 = 0` and `classicalHJIResidual = 0` everywhere. -/
def IsClassicalHJISol (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ x : E, classicalHJIResidual f g h q r γ V x = 0

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsClassicalHJISol`. -/
theorem isClassicalHJISol_def (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) :
    IsClassicalHJISol f g h q r γ V =
      (V 0 = 0 ∧ ∀ x : E, classicalHJIResidual f g h q r γ V x = 0) := by rfl

@[simp, grind =]
theorem isClassicalHJISol_iff {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} :
    IsClassicalHJISol f g h q r γ V ↔
      V 0 = 0 ∧ ∀ x : E, classicalHJIResidual f g h q r γ V x = 0 := by
  rfl

/-- Koopman policy-evaluation PDE for a fixed policy pair `(k, l)`. -/
def IsKoopmanPolicyEvalSol (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (k l V : E → ℝ) : Prop :=
  ∀ x : E, koopmanGen (closedLoopField f g h k l) V x = -q x - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsKoopmanPolicyEvalSol`. -/
theorem isKoopmanPolicyEvalSol_def (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (k l V : E → ℝ) :
    IsKoopmanPolicyEvalSol f g h q r γ k l V =
      ∀ x : E, koopmanGen (closedLoopField f g h k l) V x =
        -q x - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2 := by rfl

@[simp, grind =]
theorem isKoopmanPolicyEvalSol_iff {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {k l V : E → ℝ} :
    IsKoopmanPolicyEvalSol f g h q r γ k l V ↔
      ∀ x : E, koopmanGen (closedLoopField f g h k l) V x =
        -q x - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2 := by rfl

/-- Koopman HJIE predicate: `V` satisfies `IsKoopmanPolicyEvalSol` under
`(optimalControlLaw r g V, optimalAdversaryLaw γ h V)`. -/
def IsKoopmanHJISol (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) : Prop :=
  IsKoopmanPolicyEvalSol f g h q r γ (optimalControlLaw r g V) (optimalAdversaryLaw γ h V) V

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsKoopmanHJISol`. -/
theorem isKoopmanHJISol_def (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) :
    IsKoopmanHJISol f g h q r γ V =
      IsKoopmanPolicyEvalSol f g h q r γ
        (optimalControlLaw r g V) (optimalAdversaryLaw γ h V) V := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2204_10987.IsKoopmanHJISol`. -/
theorem isKoopmanHJISol_iff {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} :
    IsKoopmanHJISol f g h q r γ V ↔
      IsKoopmanPolicyEvalSol f g h q r γ
        (optimalControlLaw r g V) (optimalAdversaryLaw γ h V) V := by
  rfl

/-- Pointwise Isaacs pre-Hamiltonian
`H(x, u, w) = gameStageCost q r γ x u w + (K_{f + u g + w h} V)(x)`. -/
noncomputable def isaacsHamiltonian (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) (x : E)
    (u w : ℝ) : ℝ :=
  gameStageCost q r γ x u w + koopmanGen (fun y ↦ controlAffineField f g h y u w) V x

/-- Definitional formula for `Papers.arxiv_2204_10987.isaacsHamiltonian`. -/
theorem isaacsHamiltonian_def (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) (x : E)
    (u w : ℝ) :
    isaacsHamiltonian f g h q r γ V x u w =
      gameStageCost q r γ x u w + koopmanGen (fun y ↦ controlAffineField f g h y u w) V x := by
  rfl

@[simp, grind =]
theorem isaacsHamiltonian_apply (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ) (x : E)
    (u w : ℝ) :
    isaacsHamiltonian f g h q r γ V x u w =
      gameStageCost q r γ x u w + koopmanGen (fun y ↦ controlAffineField f g h y u w) V x := by
  rfl

/-- `IsKoopmanPolicyEvalSol` holds iff `isaacsHamiltonian` vanishes along `(k x, l x)`. -/
theorem isKoopmanPolicyEvalSol_iff_forall_isaacsHamiltonian_eq_zero {f g h : E → E} {q : E → ℝ}
    {r γ : ℝ} {k l V : E → ℝ} :
    IsKoopmanPolicyEvalSol f g h q r γ k l V ↔
      ∀ x : E, isaacsHamiltonian f g h q r γ V x (k x) (l x) = 0 := by
  rw [isKoopmanPolicyEvalSol_iff]
  refine forall_congr' fun x ↦ ?_
  rw [isaacsHamiltonian_apply, gameStageCost_apply, koopmanGen_controlAffineField,
    koopmanGen_closedLoopField]
  exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩

/-- **Pointwise completion of squares for the Isaacs Hamiltonian** (`r ≠ 0`, `γ ≠ 0`). -/
theorem isaacsHamiltonian_eq_completion_of_squares {r γ : ℝ} (hr : r ≠ 0) (hγ : γ ≠ 0)
    (f g h : E → E) (q : E → ℝ) (V : E → ℝ) (x : E) (u w : ℝ) :
    isaacsHamiltonian f g h q r γ V x u w =
      classicalHJIResidual f g h q r γ V x + r * (u - optimalControlLaw r g V x) ^ 2 -
        γ ^ 2 * (w - optimalAdversaryLaw γ h V x) ^ 2 := by
  rw [isaacsHamiltonian_apply, gameStageCost_apply, koopmanGen_controlAffineField,
    classicalHJIResidual_apply, optimalControlLaw_apply, optimalAdversaryLaw_apply]
  field_simp [hr, hγ]; ring

/-- For `r ≠ 0` and `γ ≠ 0`, `IsKoopmanHJISol` holds iff `classicalHJIResidual = 0` everywhere. -/
theorem isKoopmanHJISol_iff_forall_classicalHJIResidual_eq_zero {f g h : E → E} {q : E → ℝ}
    {r γ : ℝ} (hr : r ≠ 0) (hγ : γ ≠ 0) {V : E → ℝ} :
    IsKoopmanHJISol f g h q r γ V ↔ ∀ x : E, classicalHJIResidual f g h q r γ V x = 0 := by
  rw [isKoopmanHJISol_iff, isKoopmanPolicyEvalSol_iff_forall_isaacsHamiltonian_eq_zero]
  exact forall_congr' fun x ↦ by rw [isaacsHamiltonian_eq_completion_of_squares hr hγ]; simp

/-- **Exact equivalence between the Koopman HJIE (anchored at `V 0 = 0`) and the classical
HJIE.** -/
theorem isKoopmanHJISol_and_zero_iff_isClassicalHJISol {f g h : E → E} {q : E → ℝ} {r γ : ℝ}
    (hr : r ≠ 0) (hγ : γ ≠ 0) {V : E → ℝ} :
    (IsKoopmanHJISol f g h q r γ V ∧ V 0 = 0) ↔ IsClassicalHJISol f g h q r γ V := by
  rw [isKoopmanHJISol_iff_forall_classicalHJIResidual_eq_zero hr hγ, isClassicalHJISol_iff,
    and_comm]

/-- **Unique pointwise saddle-point characterization of the Isaacs Hamiltonian** (`0 < r`,
`0 < γ`). -/
theorem isSaddlePointOn_isaacsHamiltonian_iff {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (f g h : E → E) (q : E → ℝ) (V : E → ℝ) (x : E) (u w : ℝ) :
    IsSaddlePointOn Set.univ Set.univ (isaacsHamiltonian f g h q r γ V x) u w ↔
      u = optimalControlLaw r g V x ∧ w = optimalAdversaryLaw γ h V x := by
  constructor
  · intro hs
    have hineq := hs (optimalControlLaw r g V x) (mem_univ _)
      (optimalAdversaryLaw γ h V x) (mem_univ _)
    rw [isaacsHamiltonian_eq_completion_of_squares hr.ne' hγ.ne',
      isaacsHamiltonian_eq_completion_of_squares hr.ne' hγ.ne'] at hineq
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero] at hineq
    have hu_nn : 0 ≤ r * (u - optimalControlLaw r g V x) ^ 2 := mul_nonneg hr.le (sq_nonneg _)
    have hw_nn : 0 ≤ γ ^ 2 * (w - optimalAdversaryLaw γ h V x) ^ 2 :=
      mul_nonneg (sq_nonneg γ) (sq_nonneg _)
    have hu_mul : r * (u - optimalControlLaw r g V x) ^ 2 = 0 := by linarith
    have hw_mul : γ ^ 2 * (w - optimalAdversaryLaw γ h V x) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu_mul).resolve_left hr.ne')),
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hw_mul).resolve_left (pow_ne_zero 2 hγ.ne')))⟩
  · rintro ⟨rfl, rfl⟩ u' _ w' _
    rw [isaacsHamiltonian_eq_completion_of_squares hr.ne' hγ.ne',
      isaacsHamiltonian_eq_completion_of_squares hr.ne' hγ.ne']
    have hu_nn : 0 ≤ r * (u' - optimalControlLaw r g V x) ^ 2 := mul_nonneg hr.le (sq_nonneg _)
    have hw_nn : 0 ≤ γ ^ 2 * (w' - optimalAdversaryLaw γ h V x) ^ 2 :=
      mul_nonneg (sq_nonneg γ) (sq_nonneg _)
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero]; linarith

/-- Partial derivative of `isaacsHamiltonian` with respect to the control input `u`. -/
theorem hasDerivAt_isaacsHamiltonian_control (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ)
    (x : E) (u w : ℝ) :
    HasDerivAt (fun u' ↦ isaacsHamiltonian f g h q r γ V x u' w)
      (2 * r * u + koopmanGen g V x) u := by
  have heq : (fun u' ↦ isaacsHamiltonian f g h q r γ V x u' w) =
      fun u' ↦ r * u' ^ 2 + u' * koopmanGen g V x +
        (q x - γ ^ 2 * w ^ 2 + koopmanGen f V x + w * koopmanGen h V x) := by
    ext u'; rw [isaacsHamiltonian_apply, gameStageCost_apply, koopmanGen_controlAffineField]; ring
  rw [heq]
  refine ((((hasDerivAt_pow 2 u).const_mul r).add
    ((hasDerivAt_id u).mul_const (koopmanGen g V x))).add_const _).congr_deriv ?_
  push_cast; ring

/-- Partial derivative of `isaacsHamiltonian` with respect to the adversary input `w`. -/
theorem hasDerivAt_isaacsHamiltonian_adversary (f g h : E → E) (q : E → ℝ) (r γ : ℝ) (V : E → ℝ)
    (x : E) (u w : ℝ) :
    HasDerivAt (fun w' ↦ isaacsHamiltonian f g h q r γ V x u w')
      (-2 * γ ^ 2 * w + koopmanGen h V x) w := by
  have heq : (fun w' ↦ isaacsHamiltonian f g h q r γ V x u w') =
      fun w' ↦ -(γ ^ 2) * w' ^ 2 + w' * koopmanGen h V x +
        (q x + r * u ^ 2 + koopmanGen f V x + u * koopmanGen g V x) := by
    ext w'; rw [isaacsHamiltonian_apply, gameStageCost_apply, koopmanGen_controlAffineField]; ring
  rw [heq]
  refine ((((hasDerivAt_pow 2 w).const_mul (-(γ ^ 2))).add
    ((hasDerivAt_id w).mul_const (koopmanGen h V x))).add_const _).congr_deriv ?_
  push_cast; ring

/-- **First-order critical-point characterization of the Isaacs Hamiltonian** (`0 < r`, `0 < γ`). -/
theorem deriv_isaacsHamiltonian_eq_zero_iff {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (f g h : E → E) (q : E → ℝ) (V : E → ℝ) (x : E) (u w : ℝ) :
    deriv (fun u' ↦ isaacsHamiltonian f g h q r γ V x u' w) u = 0 ∧
      deriv (fun w' ↦ isaacsHamiltonian f g h q r γ V x u w') w = 0 ↔
      u = optimalControlLaw r g V x ∧ w = optimalAdversaryLaw γ h V x := by
  rw [(hasDerivAt_isaacsHamiltonian_control f g h q r γ V x u w).deriv,
    (hasDerivAt_isaacsHamiltonian_adversary f g h q r γ V x u w).deriv,
    optimalControlLaw_apply, optimalAdversaryLaw_apply]
  have hr0 : r ≠ 0 := hr.ne'; have hγ0 : γ ≠ 0 := hγ.ne'
  refine ⟨fun ⟨hu, hw⟩ ↦ ⟨by field_simp [hr0]; linarith, by field_simp [hγ0]; linarith⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; constructor <;> · field_simp [hr0, hγ0]; ring
end IsaacsAndHJI

/-! ### 4. Koopman policy evaluation and necessity of the Koopman HJIE -/

private lemma continuous_feedbackStageCost {X : Type*} [TopologicalSpace X] {q k l : X → ℝ}
    (hq : Continuous q) (hk : Continuous k) (hl : Continuous l) (r γ : ℝ) :
    Continuous (feedbackStageCost q r γ k l) := by
  rw [funext (feedbackStageCost_apply q r γ k l)]
  exact (hq.add (continuous_const.mul (hk.pow 2))).sub (continuous_const.mul (hl.pow 2))

section Necessity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Koopman policy-evaluation theorem.** If `s` is an autonomous flow for
`closedLoopField f g h k l`, `q`, `k`, `l` are continuous, `feedbackStageCost` is integrable along
every forward orbit, and `feedbackValueIntegral` is differentiable, then `feedbackValueIntegral`
solves `IsKoopmanPolicyEvalSol`. -/
theorem isKoopmanPolicyEvalSol_feedbackValueIntegral {f g h : E → E} {q k l : E → ℝ}
    {r γ : ℝ} {s : ℝ → E → E} (hs : IsAutonomousFlow (closedLoopField f g h k l) s)
    (hq : Continuous q) (hk : Continuous k) (hl : Continuous l)
    (hint : ∀ x : E, IntegrableOn
      (fun t ↦ Dynamics.Semigroup.koopmanOp s t (feedbackStageCost q r γ k l) x)
      (Ioi (0 : ℝ)) volume)
    (hV : Differentiable ℝ (feedbackValueIntegral s q r γ k l)) :
    IsKoopmanPolicyEvalSol f g h q r γ k l (feedbackValueIntegral s q r γ k l) := by
  rw [isKoopmanPolicyEvalSol_iff]; intro x
  have hcont_orb := (continuous_feedbackStageCost hq hk hl r γ).comp_continuousOn
    (hs.continuousOn_orbit x)
  have hgen := hs.koopmanGen_integral_koopmanOp hcont_orb (hint x) (hV x)
  have hV_eq : (fun y ↦ ∫ t in Ioi (0 : ℝ),
      Dynamics.Semigroup.koopmanOp s t (feedbackStageCost q r γ k l) y) =
      feedbackValueIntegral s q r γ k l :=
    funext fun y ↦ (feedbackValueIntegral_def s q r γ k l y).symm
  rw [hV_eq, feedbackStageCost_apply] at hgen; linarith

private lemma dynamic_programming_variation_deriv
    {f g h : E → E} {q kStar lStar : E → ℝ} {r γ : ℝ} {sStar : ℝ → E → E}
    (hdyn : IsSmoothEquilibriumDynamics f g h) (hq : ContDiff ℝ 1 q)
    (hs : IsAutonomousFlow (closedLoopField f g h kStar lStar) sStar)
    (hint : ∀ x : E, IntegrableOn
      (fun t ↦ Dynamics.Semigroup.koopmanOp sStar t (feedbackStageCost q r γ kStar lStar) x)
      (Ioi (0 : ℝ)) volume)
    (hV : Differentiable ℝ (feedbackValueIntegral sStar q r γ kStar lStar))
    {u_var w_var : E → ℝ} (hu_var : ContDiff ℝ 1 u_var) (hw_var : ContDiff ℝ 1 w_var) (x₀ : E) :
    ∃ ε > (0 : ℝ), ∃ η : ℝ → E, η 0 = x₀ ∧
      (∀ δ ∈ Ioo (0 : ℝ) ε,
        let x_δ : ℝ → E := fun t ↦ if t < δ then η t else sStar (t - δ) (η δ)
        let u_δ : ℝ → ℝ := fun t ↦ if t < δ then u_var (x_δ t) else kStar (x_δ t)
        let w_δ : ℝ → ℝ := fun t ↦ if t < δ then w_var (x_δ t) else lStar (x_δ t)
        (∀ t, u_var (x_δ t) = kStar (x_δ t) → u_δ t = kStar (x_δ t)) ∧
        (∀ t, w_var (x_δ t) = lStar (x_δ t) → w_δ t = lStar (x_δ t)) ∧
        IsControlAffineTrajectory f g h x₀ u_δ w_δ x_δ ∧
        IntegrableOn (fun t ↦ gameStageCost q r γ (x_δ t) (u_δ t) (w_δ t)) (Ioi 0) volume ∧
        gamePerformanceIndex q r γ x_δ u_δ w_δ =
          (∫ t in (0 : ℝ)..δ, gameStageCost q r γ (η t) (u_var (η t)) (w_var (η t))) +
            feedbackValueIntegral sStar q r γ kStar lStar (η δ)) ∧
      HasDerivAt
        (fun δ ↦ (∫ t in (0 : ℝ)..δ, gameStageCost q r γ (η t) (u_var (η t)) (w_var (η t))) +
          feedbackValueIntegral sStar q r γ kStar lStar (η δ))
        (isaacsHamiltonian f g h q r γ (feedbackValueIntegral sStar q r γ kStar lStar)
          x₀ (u_var x₀) (w_var x₀)) 0 := by
  let F : E → E := fun y ↦ controlAffineField f g h y (u_var y) (w_var y)
  have hF_cd : ContDiff ℝ 1 F := (hdyn.1.add (hu_var.smul hdyn.2.1)).add (hw_var.smul hdyn.2.2.1)
  obtain ⟨η, hη0, ε, hε, hη_deriv⟩ :=
    (hF_cd.contDiffAt (x := x₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hη_deriv
  have hη_cont_Ioo : ContinuousOn η (Ioo (-ε) ε) :=
    fun t ht ↦ (hη_deriv t ht).continuousAt.continuousWithinAt
  refine ⟨ε, hε, η, hη0, ?_, ?_⟩
  · intro δ ⟨hδ0, hδε⟩; dsimp only
    let x_δ : ℝ → E := fun t ↦ if t < δ then η t else sStar (t - δ) (η δ)
    let u_δ : ℝ → ℝ := fun t ↦ if t < δ then u_var (x_δ t) else kStar (x_δ t)
    let w_δ : ℝ → ℝ := fun t ↦ if t < δ then w_var (x_δ t) else lStar (x_δ t)
    have hη_cont_Iic : ContinuousOn η (Icc (0 : ℝ) δ) :=
      hη_cont_Ioo.mono fun t ht ↦ ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hδε⟩
    have hx_cont : ContinuousOn x_δ (Ici (0 : ℝ)) := by
      have hleft : ContinuousOn x_δ (Icc (0 : ℝ) δ) := hη_cont_Iic.congr fun t ht ↦ by
        rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · exact ite_eq_left hlt
        · simp [x_δ, hs.isSemiflow.map_zero]
      have hright : ContinuousOn x_δ (Ici δ) :=
        ((hs.continuousOn_orbit (η δ)).comp (continuousOn_id.sub continuousOn_const)
          fun _ ht ↦ sub_nonneg.mpr ht).congr fun _ ht ↦ ite_eq_right (not_lt.mpr ht)
      rw [← Icc_union_Ici_eq_Ici hδ0.le]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Ici
    have hx_traj : IsControlAffineTrajectory f g h x₀ u_δ w_δ x_δ := by
      refine ⟨by simp [x_δ, hδ0, hη0], hx_cont, fun t ht ↦ ?_⟩
      rcases lt_or_ge t δ with hlt | hge
      · have hmem : Iio δ ∈ 𝓝[Ici t] t :=
          mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hlt, fun _ hu ↦ hu.1⟩
        have hd' : HasDerivWithinAt x_δ (F (η t)) (Ici t) t :=
          ((hη_deriv t ⟨by linarith, lt_trans hlt hδε⟩).hasDerivWithinAt
            (s := Ici t)).congr_of_eventuallyEq
            (eventually_of_mem hmem fun τ (hτ : τ < δ) ↦ ite_eq_left hτ) (ite_eq_left hlt)
        simpa only [F, x_δ, u_δ, w_δ, ite_eq_left hlt] using hd'
      · have hcomp := (hs.hasDerivWithinAt (η δ) (sub_nonneg.mpr hge)).scomp t
          ((hasDerivWithinAt_id t (Ici t)).sub_const δ) fun _ hτ ↦ sub_nonneg.mpr (hge.trans hτ)
        simp only [one_smul] at hcomp
        have hd' : HasDerivWithinAt x_δ
            (closedLoopField f g h kStar lStar (sStar (t - δ) (η δ))) (Ici t) t :=
          hcomp.congr (fun _ hτ ↦ ite_eq_right (not_lt.mpr (hge.trans hτ)))
            (ite_eq_right (not_lt.mpr hge))
        simpa only [closedLoopField_apply, controlAffineField_apply, x_δ, u_δ, w_δ,
          ite_eq_right (not_lt.mpr hge)] using hd'
    let g_head : ℝ → ℝ := fun t ↦ gameStageCost q r γ (η t) (u_var (η t)) (w_var (η t))
    let g_tail : ℝ → ℝ :=
      fun t ↦ Dynamics.Semigroup.koopmanOp sStar t (feedbackStageCost q r γ kStar lStar) (η δ)
    let g_all : ℝ → ℝ := fun t ↦ gameStageCost q r γ (x_δ t) (u_δ t) (w_δ t)
    have hint_head_Ioc : IntegrableOn g_all (Ioc (0 : ℝ) δ) volume := by
      have hg_c : ContinuousOn g_head (Icc (0 : ℝ) δ) :=
        (continuous_feedbackStageCost hq.continuous hu_var.continuous hw_var.continuous
          r γ).comp_continuousOn hη_cont_Iic
      refine (hg_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
        (ae_restrict_mem measurableSet_Ioo)] with t ht
      simp only [g_head, g_all, x_δ, u_δ, w_δ, ite_eq_left ht.2]
    have hme : MeasurableEmbedding (fun t : ℝ ↦ t - δ) :=
      (Homeomorph.subRight δ).isClosedEmbedding.measurableEmbedding
    have hpre : (fun t : ℝ ↦ t - δ) ⁻¹' Ioi (0 : ℝ) = Ioi δ := by ext t; simp
    have hmap_vol : Measure.map (fun t : ℝ ↦ t - δ) volume = volume := by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self volume (-δ)
    have heq_tail : EqOn (fun t ↦ g_tail (t - δ)) g_all (Ioi δ) := fun t ht ↦ by
      simp only [g_tail, g_all, Dynamics.Semigroup.koopmanOp_apply, feedbackStageCost_def,
        x_δ, u_δ, w_δ, ite_eq_right (not_lt.mpr (le_of_lt ht))]
    have hint_tail_Ioi : IntegrableOn g_all (Ioi δ) volume := by
      have h1 : IntegrableOn g_tail (Ioi (0 : ℝ)) (Measure.map (fun t : ℝ ↦ t - δ) volume) := by
        rw [hmap_vol]; exact hint (η δ)
      rw [hme.integrableOn_map_iff, hpre] at h1
      exact h1.congr_fun heq_tail measurableSet_Ioi
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) δ ∪ Ioi δ := (Ioc_union_Ioi_eq_Ioi hδ0.le).symm
    have hval_eq : gamePerformanceIndex q r γ x_δ u_δ w_δ =
        (∫ t in (0 : ℝ)..δ, g_head t) + feedbackValueIntegral sStar q r γ kStar lStar (η δ) := by
      rw [gamePerformanceIndex_def]; change ∫ t in Ioi (0 : ℝ), g_all t = _
      rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_head_Ioc hint_tail_Ioi]
      have hhead_eq : ∫ t in Ioc (0 : ℝ) δ, g_all t = ∫ t in (0 : ℝ)..δ, g_head t := by
        rw [intervalIntegral.integral_of_le hδ0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          simp only [g_all, g_head, x_δ, u_δ, w_δ, ite_eq_left ht.2]
      have htail_eq : ∫ t in Ioi δ, g_all t =
          feedbackValueIntegral sStar q r γ kStar lStar (η δ) := by
        rw [← setIntegral_congr_fun measurableSet_Ioi heq_tail, ← hpre, ← hme.setIntegral_map,
          hmap_vol, feedbackValueIntegral_def]
      rw [hhead_eq, htail_eq]
    refine ⟨fun t ht ↦ by
        by_cases hlt : t < δ <;> [exact (ite_eq_left hlt).trans ht; exact ite_eq_right hlt],
      fun t ht ↦ by
        by_cases hlt : t < δ <;> [exact (ite_eq_left hlt).trans ht; exact ite_eq_right hlt],
      hx_traj, by rw [hsplit]; exact hint_head_Ioc.union hint_tail_Ioi, hval_eq⟩
  · let g_fn : ℝ → ℝ := fun t ↦ gameStageCost q r γ (η t) (u_var (η t)) (w_var (η t))
    have hg_cont := (continuous_feedbackStageCost hq.continuous hu_var.continuous hw_var.continuous
      r γ).comp_continuousOn hη_cont_Ioo
    have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hd_int := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ))
      IntervalIntegrable.refl (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo 0 h0_mem)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds h0_mem))
    let VStar := feedbackValueIntegral sStar q r γ kStar lStar
    have hd_V := hasDerivAt_comp_of_hasDerivAt (hη_deriv 0 h0_mem) (hV (η 0))
    refine (hd_int.add hd_V).congr_deriv ?_
    change g_fn 0 + koopmanGen F VStar (η 0) = isaacsHamiltonian f g h q r γ VStar x₀ _ _
    rw [isaacsHamiltonian_apply, koopmanGen_controlAffineField]
    have hF_gen := koopmanGen_closedLoopField f g h u_var w_var VStar x₀
    dsimp only [g_fn]; rw [hη0]; exact congrArg (gameStageCost q r γ x₀ _ _ + ·) hF_gen

private lemma deriv_nonneg_of_le_on_Ioo {Φ : ℝ → ℝ} {d ε : ℝ} (hε : 0 < ε)
    (hd : HasDerivAt Φ d 0) (hle : ∀ δ ∈ Ioo (0 : ℝ) ε, Φ 0 ≤ Φ δ) : 0 ≤ d := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ⟨le_of_lt ht, ne_of_gt ht⟩ : Ioi (0 : ℝ) ⊆ Ici 0 \ {0}))
  refine ge_of_tendsto hslope ?_
  have hmem : Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio ε, isOpen_Iio, hε, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
  filter_upwards [hmem] with δ hδ
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hle δ hδ)) (sub_nonneg.mpr hδ.1.le)

/-- **Koopman derivation of the HJIE from open-loop saddle-point optimality (Necessity).**
Suppose `(f, g, h)` satisfies `IsSmoothEquilibriumDynamics`, `q`, `kStar`, `lStar` are `C¹`,
`0 < r`, `0 < γ`, `sStar` is an autonomous flow for the closed-loop system under `(kStar, lStar)`
with integrable closed-loop stage cost and differentiable value integral `VStar`, and `(kStar,
lStar)` is a saddle point against open-loop controls and disturbances from every initial state `x₀`.
Then `kStar = optimalControlLaw r g VStar`, `lStar = optimalAdversaryLaw γ h VStar`, and `VStar`
solves `IsKoopmanHJISol f g h q r γ VStar`. -/
theorem koopmanHJI_of_openLoop_saddlePoint
    {f g h : E → E} {q kStar lStar : E → ℝ} {r γ : ℝ} {sStar : ℝ → E → E}
    (hdyn : IsSmoothEquilibriumDynamics f g h) (hq : ContDiff ℝ 1 q) (hr : 0 < r) (hγ : 0 < γ)
    (hk : ContDiff ℝ 1 kStar) (hl : ContDiff ℝ 1 lStar)
    (hs : IsAutonomousFlow (closedLoopField f g h kStar lStar) sStar)
    (hint : ∀ x : E, IntegrableOn
      (fun t ↦ Dynamics.Semigroup.koopmanOp sStar t (feedbackStageCost q r γ kStar lStar) x)
      (Ioi (0 : ℝ)) volume)
    (hV : Differentiable ℝ (feedbackValueIntegral sStar q r γ kStar lStar))
    (hmin_u : ∀ (x₀ : E) (x : ℝ → E) (u : ℝ → ℝ),
      IsControlAffineTrajectory f g h x₀ u (fun t ↦ lStar (x t)) x →
      IntegrableOn (fun t ↦ gameStageCost q r γ (x t) (u t) (lStar (x t))) (Ioi (0 : ℝ)) volume →
      feedbackValueIntegral sStar q r γ kStar lStar x₀ ≤
        gamePerformanceIndex q r γ x u (fun t ↦ lStar (x t)))
    (hmax_w : ∀ (x₀ : E) (x : ℝ → E) (w : ℝ → ℝ),
      IsControlAffineTrajectory f g h x₀ (fun t ↦ kStar (x t)) w x →
      IntegrableOn (fun t ↦ gameStageCost q r γ (x t) (kStar (x t)) (w t)) (Ioi (0 : ℝ)) volume →
      gamePerformanceIndex q r γ x (fun t ↦ kStar (x t)) w ≤
        feedbackValueIntegral sStar q r γ kStar lStar x₀) :
    let VStar := feedbackValueIntegral sStar q r γ kStar lStar
    kStar = optimalControlLaw r g VStar ∧ lStar = optimalAdversaryLaw γ h VStar ∧
      IsKoopmanHJISol f g h q r γ VStar := by
  let VStar := feedbackValueIntegral sStar q r γ kStar lStar
  have hpe := isKoopmanPolicyEvalSol_feedbackValueIntegral hs hq.continuous hk.continuous
    hl.continuous hint hV
  have hH_u : ∀ (x₀ : E) (u₀ : ℝ), 0 ≤ isaacsHamiltonian f g h q r γ VStar x₀ u₀ (lStar x₀) :=
    fun x₀ u₀ ↦ by
      obtain ⟨ε, hε, η, hη0, hglue, hd⟩ := dynamic_programming_variation_deriv hdyn hq hs
        hint hV (contDiff_const (c := u₀)) hl x₀
      refine deriv_nonneg_of_le_on_Ioo hε hd fun δ hδ ↦ ?_
      obtain ⟨_, hw_eq, hx_traj, hint_δ, hval_eq⟩ := hglue δ hδ
      have hw_fun := funext fun t ↦ hw_eq t rfl
      rw [hw_fun] at hx_traj hint_δ hval_eq
      have hineq := hmin_u x₀ _ _ hx_traj hint_δ
      rw [intervalIntegral.integral_same, zero_add, hη0]; linarith [hineq, hval_eq]
  have hH_w : ∀ (x₀ : E) (w₀ : ℝ), isaacsHamiltonian f g h q r γ VStar x₀ (kStar x₀) w₀ ≤ 0 :=
    fun x₀ w₀ ↦ by
      obtain ⟨ε, hε, η, hη0, hglue, hd0⟩ := dynamic_programming_variation_deriv hdyn hq hs
        hint hV hk (contDiff_const (c := w₀)) x₀
      have hneg_nn : 0 ≤ -isaacsHamiltonian f g h q r γ VStar x₀ (kStar x₀) w₀ := by
        refine deriv_nonneg_of_le_on_Ioo hε hd0.neg fun δ hδ ↦ ?_
        obtain ⟨hu_eq, _, hx_traj, hint_δ, hval_eq⟩ := hglue δ hδ
        have hu_fun := funext fun t ↦ hu_eq t rfl
        rw [hu_fun] at hx_traj hint_δ hval_eq
        have hineq := hmax_w x₀ _ _ hx_traj hint_δ
        simp only [Pi.neg_apply, intervalIntegral.integral_same, zero_add, hη0]
        linarith [hineq, hval_eq]
      linarith
  have hkl : ∀ x₀ : E, kStar x₀ = optimalControlLaw r g VStar x₀ ∧
      lStar x₀ = optimalAdversaryLaw γ h VStar x₀ := fun x₀ ↦
    (isSaddlePointOn_isaacsHamiltonian_iff hr hγ f g h q VStar x₀ _ _).mp
      fun u₀ _ w₀ _ ↦ (hH_w x₀ w₀).trans (hH_u x₀ u₀)
  have hk_eq : kStar = optimalControlLaw r g VStar := funext fun x₀ ↦ (hkl x₀).1
  have hl_eq : lStar = optimalAdversaryLaw γ h VStar := funext fun x₀ ↦ (hkl x₀).2
  refine ⟨hk_eq, hl_eq, ?_⟩; rw [isKoopmanHJISol_iff, ← hk_eq, ← hl_eq]; exact hpe
end Necessity

end Papers.arxiv_2204_10987
