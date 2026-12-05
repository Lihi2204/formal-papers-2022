module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2204_07766.Stability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Programmable Oscillator (`arXiv:2204.07766v1`, Section 5 & Appendix A.1–A.2)

This module formalizes the $(2n+1)$-dimensional programmable oscillator, its global forward ODE
well-posedness, Lyapunov stability and Barbalat convergence (`thm:stabilityOfProgrammableOscillator`
Parts 1–2), and constant-trajectory equilibrium simplification (Remark 1). Part 3 and its sharp
limit-cycle repairs are formalized in `Papers.arxiv_2204_07766.ProgrammableOscillatorLimitCycle`.

## Main declarations

* `mdvoTarget`, `mdvoShapeErr`, `mdvoVelErr`, `mdvoPhaseFeedback`, `mdvoVectorField`: target curve
  $\boldsymbol{q}_d(\varphi) = [\boldsymbol{f}^\top(\varphi),
  \boldsymbol{f}^{\prime\top}(\varphi)]^\top$,
  shape and velocity errors, phase feedback, and autonomous $(2n+1)$-dimensional vector field.
* `lyapunovV1`, `lyapunovV1Deriv`, `mdvoDist`, `mdvoDistPhi`, `mdvoDistPhiPhi`: Lyapunov function
  $V_1$, its dissipation rate $\dot{V}_1$, and phase derivatives of point-to-point distance.
* `exists_shift_mem_Ico`, `periodic_add_int_mul`, `periodic_deriv_of_periodic`,
  `periodic_bounded_norm`, `eqOn_Icc_of_isForwardSolution`: shared periodicity and compact-interval
  ODE uniqueness helpers.
* `periodic_mdvoTarget`, `periodic_phase_mdvoVectorField`, `contDiff_mdvoVectorField`,
  `norm_mdvoTarget_sub_le`, `lyapunovV1_nonneg`, `lyapunovV1_quadratic_bounds`,
  `lyapunovV1_eq_zero_iff`, `lyapunovV1Deriv_nonpos`, `hasDerivWithinAt_mdvo_errors`,
  `hasDerivWithinAt_lyapunovV1`, `lyapunovV1_antitone_of_forward`,
  `mdvo_exists_unique_forward_solution`.
* `programmableOscillator_bounded_and_converges`: global boundedness of shape states and convergence
  $\boldsymbol{x}(t) - \boldsymbol{q}_d(\varphi(t)) \to \mathbf{0}$ for all $\gamma \ge 0$.
* `programmableOscillator_as_of_gamma_zero`: full-state trajectory stability and global trajectory
  convergence for $\gamma = 0$.
* `programmableOscillator_constant_trajectory`: linear simplification and global convergence for
  constant desired trajectories.

## Source correspondence

* Section 5, Eq.:
  `mdvoTarget`, `mdvoPhaseFeedback`, `mdvoVectorField`.
* Section 5 ( Parts 1–2) & Appendix A.1–A.2:
  `lyapunovV1`, `lyapunovV1Deriv`, `programmableOscillator_bounded_and_converges`,
  `programmableOscillator_as_of_gamma_zero`.
* Section 5 Remark 1: `programmableOscillator_constant_trajectory`.

## Formalization Notes

None in Parts 1–2 or Remark 1. See `README.md#formalization-notes` (Erratum 1) and
`Papers/arxiv_2204_07766/ProgrammableOscillatorLimitCycle.lean` for Part 3.
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma shapeFst_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

private lemma stateShape_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (z₁ - z₂) = stateShape z₁ - stateShape z₂ :=
  stateShapeCLM.map_sub z₁ z₂

private lemma statePhase_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (z₁ - z₂) = statePhase z₁ - statePhase z₂ :=
  statePhaseCLM.map_sub z₁ z₂

private lemma norm_matMulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec A x‖ ≤ ‖matMulVecCLM A‖ * ‖x‖ :=
  (matMulVecCLM A).le_opNorm x

section ProgrammableOscillatorDefs

/-- Instantaneous target shape vector
$\boldsymbol{q}_d(\varphi) = [\boldsymbol{f}^\top(\varphi),
\boldsymbol{f}^{\prime\top}(\varphi)]^\top \in \mathbb{R}^{2n}$. -/
noncomputable def mdvoTarget {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  mkShape (f φ) (deriv f φ)

/-- Definitional equation for `mdvoTarget`. -/
lemma mdvoTarget_def {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    mdvoTarget f φ = mkShape (f φ) (deriv f φ) := rfl

@[simp]
lemma shapeFst_mdvoTarget {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    shapeFst (mdvoTarget f φ) = f φ :=
  shapeFst_mkShape (f φ) (deriv f φ)

@[simp]
lemma shapeSnd_mdvoTarget {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    shapeSnd (mdvoTarget f φ) = deriv f φ :=
  shapeSnd_mkShape (f φ) (deriv f φ)

/-- Shape position error
$\boldsymbol{e}_{\boldsymbol{s}} = \boldsymbol{s} - \boldsymbol{f}(\varphi)$. -/
noncomputable def mdvoShapeErr {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : EuclideanSpace ℝ (Fin n) :=
  shapeFst (stateShape z) - f (statePhase z)

/-- Definitional equation for `mdvoShapeErr`. -/
lemma mdvoShapeErr_def {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoShapeErr f z = shapeFst (stateShape z) - f (statePhase z) := rfl

@[simp]
lemma mdvoShapeErr_mkState {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    mdvoShapeErr f (mkState x φ) = shapeFst x - f φ := by
  simp [mdvoShapeErr_def]

/-- Shape velocity error
$\boldsymbol{e}_{\dot{\boldsymbol{s}}} = \dot{\boldsymbol{s}} - \boldsymbol{f}^\prime(\varphi)$. -/
noncomputable def mdvoVelErr {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : EuclideanSpace ℝ (Fin n) :=
  shapeSnd (stateShape z) - deriv f (statePhase z)

/-- Definitional equation for `mdvoVelErr`. -/
lemma mdvoVelErr_def {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoVelErr f z = shapeSnd (stateShape z) - deriv f (statePhase z) := rfl

@[simp]
lemma mdvoVelErr_mkState {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    mdvoVelErr f (mkState x φ) = shapeSnd x - deriv f φ := by
  simp [mdvoVelErr_def]

/-- Phase feedback inner product
$W_1(\boldsymbol{x}, \varphi) = \boldsymbol{e}_{\boldsymbol{s}}^\top K
\boldsymbol{f}^\prime(\varphi) + \boldsymbol{e}_{\dot{\boldsymbol{s}}}^\top
\boldsymbol{f}^{\prime\prime}(\varphi)$. -/
noncomputable def mdvoPhaseFeedback {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  ⟪mdvoShapeErr f z, matMulVec K (deriv f (statePhase z))⟫ +
    ⟪mdvoVelErr f z, deriv (deriv f) (statePhase z)⟫

/-- Definitional equation for `mdvoPhaseFeedback`. -/
lemma mdvoPhaseFeedback_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoPhaseFeedback K f z =
      ⟪mdvoShapeErr f z, matMulVec K (deriv f (statePhase z))⟫ +
        ⟪mdvoVelErr f z, deriv (deriv f) (statePhase z)⟫ := rfl

@[simp]
lemma mdvoPhaseFeedback_target {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    mdvoPhaseFeedback K f (mkState (mdvoTarget f φ) φ) = 0 := by
  simp [mdvoPhaseFeedback_def]

/-- Autonomous $(2n+1)$-dimensional programmable oscillator vector field. -/
noncomputable def mdvoVectorField {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  mkState
    (mkShape (shapeSnd (stateShape z))
      (deriv (deriv f) (statePhase z) - matMulVec B (mdvoVelErr f z) -
        matMulVec K (mdvoShapeErr f z)))
    (1 + γ * mdvoPhaseFeedback K f z)

/-- Definitional equation for `mdvoVectorField`. -/
lemma mdvoVectorField_def {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoVectorField B K γ f z =
      mkState
        (mkShape (shapeSnd (stateShape z))
          (deriv (deriv f) (statePhase z) - matMulVec B (mdvoVelErr f z) -
            matMulVec K (mdvoShapeErr f z)))
        (1 + γ * mdvoPhaseFeedback K f z) := rfl

@[simp]
lemma stateShape_mdvoVectorField {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (mdvoVectorField B K γ f z) =
      mkShape (shapeSnd (stateShape z))
        (deriv (deriv f) (statePhase z) - matMulVec B (mdvoVelErr f z) -
          matMulVec K (mdvoShapeErr f z)) := by
  simp [mdvoVectorField_def]

@[simp]
lemma statePhase_mdvoVectorField {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (mdvoVectorField B K γ f z) = 1 + γ * mdvoPhaseFeedback K f z := by
  simp [mdvoVectorField_def]

/-- Lyapunov function
$V_1(\boldsymbol{x}, \varphi) = \frac{1}{2} \boldsymbol{e}_{\boldsymbol{s}}^\top K
\boldsymbol{e}_{\boldsymbol{s}} + \frac{1}{2} \|\boldsymbol{e}_{\dot{\boldsymbol{s}}}\|^2$. -/
noncomputable def lyapunovV1 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  (1 / 2 : ℝ) * ⟪mdvoShapeErr f z, matMulVec K (mdvoShapeErr f z)⟫ +
    (1 / 2 : ℝ) * ‖mdvoVelErr f z‖ ^ 2

/-- Definitional equation for `lyapunovV1`. -/
lemma lyapunovV1_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV1 K f z =
      (1 / 2 : ℝ) * ⟪mdvoShapeErr f z, matMulVec K (mdvoShapeErr f z)⟫ +
        (1 / 2 : ℝ) * ‖mdvoVelErr f z‖ ^ 2 := rfl

@[simp]
lemma lyapunovV1_target {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    lyapunovV1 K f (mkState (mdvoTarget f φ) φ) = 0 := by
  simp [lyapunovV1_def]

/-- Time derivative expression
$\dot{V}_1 = -\gamma W_1(\boldsymbol{x}, \varphi)^2 - \boldsymbol{e}_{\dot{\boldsymbol{s}}}^\top B
\boldsymbol{e}_{\dot{\boldsymbol{s}}}$. -/
noncomputable def lyapunovV1Deriv {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  -(γ * mdvoPhaseFeedback K f z ^ 2 + ⟪mdvoVelErr f z, matMulVec B (mdvoVelErr f z)⟫)

/-- Definitional equation for `lyapunovV1Deriv`. -/
lemma lyapunovV1Deriv_def {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV1Deriv B K γ f z =
      -(γ * mdvoPhaseFeedback K f z ^ 2 + ⟪mdvoVelErr f z, matMulVec B (mdvoVelErr f z)⟫) := rfl

/-- Weighted point-to-point distance
$\mathrm{d}(\boldsymbol{x}, \boldsymbol{q}_d(\tau)) = V_1(\boldsymbol{x}, \tau)$. -/
noncomputable def mdvoDist {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) : ℝ :=
  lyapunovV1 K f (mkState x τ)

/-- Definitional equation for `mdvoDist`. -/
lemma mdvoDist_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) :
    mdvoDist K f x τ = lyapunovV1 K f (mkState x τ) := rfl

/-- First phase derivative $\mathrm{d}_\varphi = -W_1(\boldsymbol{x}, \varphi)$. -/
noncomputable def mdvoDistPhi {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  -mdvoPhaseFeedback K f z

/-- Definitional equation for `mdvoDistPhi`. -/
lemma mdvoDistPhi_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoDistPhi K f z = -mdvoPhaseFeedback K f z := rfl

/-- Second phase derivative
$\mathrm{d}_{\varphi\varphi} = \boldsymbol{f}^{\prime\top} K \boldsymbol{f}^\prime +
\|\boldsymbol{f}^{\prime\prime}\|^2 -
\boldsymbol{e}_{\boldsymbol{s}}^\top K \boldsymbol{f}^{\prime\prime}
- \boldsymbol{e}_{\dot{\boldsymbol{s}}}^\top \boldsymbol{f}^{\prime\prime\prime}$. -/
noncomputable def mdvoDistPhiPhi {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  ⟪deriv f (statePhase z), matMulVec K (deriv f (statePhase z))⟫ +
    ‖deriv (deriv f) (statePhase z)‖ ^ 2 -
    ⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫ -
    ⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase z)⟫

/-- Definitional equation for `mdvoDistPhiPhi`. -/
lemma mdvoDistPhiPhi_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoDistPhiPhi K f z =
      ⟪deriv f (statePhase z), matMulVec K (deriv f (statePhase z))⟫ +
        ‖deriv (deriv f) (statePhase z)‖ ^ 2 -
        ⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫ -
        ⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase z)⟫ := rfl

end ProgrammableOscillatorDefs


section PeriodicAndODEHelpers

/-- Every real number shifts by an integer multiple of `T > 0` into `[0, T)`. -/
theorem exists_shift_mem_Ico {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ τ ∈ Ico (0 : ℝ) T, ∃ k : ℤ, x + (k : ℝ) * T = τ := by
  let q : ℝ := x / T
  let k : ℤ := -⌊q⌋
  have hk : x + (k : ℝ) * T = (q - (⌊q⌋ : ℝ)) * T := by
    have hq : x = q * T := (div_mul_cancel₀ x hT.ne').symm
    calc x + (k : ℝ) * T = q * T + (-(⌊q⌋ : ℝ)) * T := by rw [hq, Int.cast_neg]
      _ = (q - (⌊q⌋ : ℝ)) * T := by ring
  refine ⟨x + (k : ℝ) * T, ⟨?_, ?_⟩, k, rfl⟩
  · rw [hk]
    exact mul_nonneg (sub_nonneg.mpr (Int.floor_le q)) hT.le
  · rw [hk]
    nlinarith [Int.lt_floor_add_one q]

/-- Shifting a `T`-periodic function by an integer multiple of `T`. -/
theorem periodic_add_int_mul {E : Type*} {g : ℝ → E} {T : ℝ}
    (hg : Function.Periodic g T) (r : ℝ) (m : ℤ) :
    g (r + (m : ℝ) * T) = g r := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, ← add_assoc]
      exact (hg _).trans ih
  | pred k ih =>
      have h1 := hg (r + ((-↑k - 1 : ℤ) : ℝ) * T)
      have heq : r + (((-↑k - 1 : ℤ) : ℝ)) * T + T = r + (((-↑k : ℤ) : ℝ)) * T := by
        push_cast; ring
      rw [heq] at h1
      exact h1.symm.trans ih

/-- The derivative of a `T`-periodic function is `T`-periodic. -/
theorem periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (deriv g) T := fun t ↦ by
  have heq : (fun s ↦ g (s + T)) = g := funext hg
  calc deriv g (t + T) = deriv (fun s ↦ g (s + T)) t := (deriv_comp_add_const g T t).symm
    _ = deriv g t := by rw [heq]

/-- Every continuous `T`-periodic function (`T > 0`) is globally norm-bounded. -/
theorem periodic_bounded_norm {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg_cont : Continuous g) {T : ℝ} (hT : 0 < T) (hg_per : Function.Periodic g T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖g t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn :
    ∃ M, ∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ ≤ M)
  refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_⟩
  obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT t
  have hper_eq : g τ = g t := hk_eq ▸ periodic_add_int_mul hg_per t k
  exact (hper_eq ▸ hM τ (Ico_subset_Icc_self hτ)).trans (le_max_left M 0)

/-- Uniqueness on compact intervals `[t₀, t₁]` for forward ODE solutions of `C¹` vector fields. -/
theorem eqOn_Icc_of_isForwardSolution {m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hh : ContDiff ℝ 1 h)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ t₁ : ℝ}
    (hz₁ : IsForwardSolutionOn h z₁ t₀)
    (hz₂_cont : ContinuousOn z₂ (Icc t₀ t₁))
    (hz₂_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z₂ (h (z₂ t)) (Icc t₀ t₁) t)
    (hinit : z₁ t₀ = z₂ t₀) :
    Set.EqOn z₁ z₂ (Icc t₀ t₁) := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
    (hz₁.1.mono Icc_subset_Ici_self)).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hz₂_cont).exists_bound_of_continuousOn
    continuousOn_id
  let R : ℝ := max (max M₁ M₂) 0 + 1
  have hR : 0 < R := by positivity
  obtain ⟨L, hL⟩ := hh.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R) (isCompact_closedBall 0 R)
  let hClamp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ h (radialClamp R z)
  have hhClamp : LipschitzWith L hClamp := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : radialClamp R x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using norm_radialClamp_le hR.le x)
    have hy : radialClamp R y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using norm_radialClamp_le hR.le y)
    have h1 := hL.dist_le_mul _ hx _ hy
    have h2 := (lipschitzWith_radialClamp hR.le).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  let w₁ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ z₁ (t₀ + s)
  let w₂ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ z₂ (t₀ + s)
  have hw₁_curve : IsIntegralCurveOn w₁ (fun _ y ↦ hClamp y) (Icc 0 (t₁ - t₀)) := fun s hs ↦ by
    have hts : t₀ + s ∈ Icc t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnorm : ‖w₁ s‖ ≤ R := by
      have := hM₁ (z₁ (t₀ + s)) ⟨t₀ + s, hts, rfl⟩
      simp only [id_eq] at this
      exact this.trans ((le_max_left M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
    have hclamp_eq : hClamp (w₁ s) = h (w₁ s) := by
      dsimp [hClamp]; rw [radialClamp_eq_self hnorm]
    change HasDerivWithinAt w₁ (hClamp (w₁ s)) (Icc 0 (t₁ - t₀)) s
    rw [hclamp_eq]
    exact (hz₁.shift.2 s hs.1).mono Icc_subset_Ici_self
  have hw₂_curve : IsIntegralCurveOn w₂ (fun _ y ↦ hClamp y) (Icc 0 (t₁ - t₀)) := fun s hs ↦ by
    have hts : t₀ + s ∈ Icc t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnorm : ‖w₂ s‖ ≤ R := by
      have := hM₂ (z₂ (t₀ + s)) ⟨t₀ + s, hts, rfl⟩
      simp only [id_eq] at this
      exact this.trans ((le_max_right M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
    have hclamp_eq : hClamp (w₂ s) = h (w₂ s) := by
      dsimp [hClamp]; rw [radialClamp_eq_self hnorm]
    change HasDerivWithinAt w₂ (hClamp (w₂ s)) (Icc 0 (t₁ - t₀)) s
    rw [hclamp_eq]
    have hmaps : MapsTo (fun r : ℝ ↦ t₀ + r) (Icc 0 (t₁ - t₀)) (Icc t₀ t₁) := fun r hr ↦
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hf : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) (1 : ℝ) (Icc 0 (t₁ - t₀)) s := by
      simpa using ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    simpa [Function.comp_def, one_smul] using (hz₂_deriv (t₀ + s) hts).scomp s hf hmaps
  intro t ht
  have hmem : t - t₀ ∈ Icc 0 (t₁ - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huicc : uIcc 0 (t - t₀) ⊆ Icc 0 (t₁ - t₀) := by
    rw [uIcc_of_le (sub_nonneg.mpr ht.1)]
    exact Icc_subset_Icc_right (sub_le_sub_right ht.2 t₀)
  have heq₁ := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hhClamp hw₁_curve huicc
  have heq₂ := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hhClamp hw₂_curve huicc
  have hw_init : w₁ 0 = w₂ 0 := by simpa [w₁, w₂] using hinit
  have hw_eq : w₁ (t - t₀) = w₂ (t - t₀) := by rw [heq₁, heq₂, hw_init]
  simpa [w₁, w₂] using hw_eq


end PeriodicAndODEHelpers

section ProgrammableOscillatorAnalysis

private lemma contDiff_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 f :=
  hf.of_le (by decide)

private lemma contDiff_deriv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2

private lemma contDiff_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_deriv1 hf)).2.2

private lemma continuous_deriv3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : Continuous (deriv (deriv (deriv f))) :=
  contDiff_zero.mp ((contDiff_succ_iff_deriv (n := 0)).mp (contDiff_deriv2 hf)).2.2

private lemma hasDerivAt_f {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) : HasDerivAt f (deriv f φ) φ :=
  ((hf.differentiable (by decide)) φ).hasDerivAt

private lemma hasDerivAt_deriv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) φ) φ :=
  (((contDiff_deriv1 hf).differentiable (by decide)) φ).hasDerivAt

private lemma hasDerivAt_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) φ) φ :=
  (((contDiff_deriv2 hf).differentiable (by decide)) φ).hasDerivAt


/-- Global Lipschitz bound and derivative bounds on `mdvoTarget f` for `T`-periodic `C³` curves. -/
theorem norm_mdvoTarget_sub_le {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ φ : ℝ, ‖deriv f φ‖ ≤ L ∧ ‖deriv (deriv f) φ‖ ≤ L) ∧
      ∀ a b : ℝ, ‖mdvoTarget f a - mdvoTarget f b‖ ≤ L * |a - b| := by
  have hd1_per := periodic_deriv_of_periodic hf_per
  have hd2_per := periodic_deriv_of_periodic hd1_per
  obtain ⟨Mdf, hMdf_nn, hMdf⟩ := periodic_bounded_norm (contDiff_deriv1 hf).continuous hT hd1_per
  obtain ⟨Md2f, hMd2f_nn, hMd2f⟩ := periodic_bounded_norm (contDiff_deriv2 hf).continuous hT hd2_per
  refine ⟨Mdf + Md2f, add_nonneg hMdf_nn hMd2f_nn,
    fun φ ↦ ⟨by linarith [hMdf φ, hMd2f_nn], by linarith [hMd2f φ, hMdf_nn]⟩,
    fun a b ↦ ?_⟩
  have hf_ab : ‖f a - f b‖ ≤ Mdf * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hasDerivAt_f hf r).hasDerivWithinAt) (fun r _ ↦ hMdf r) trivial trivial
  have hdf_ab : ‖deriv f a - deriv f b‖ ≤ Md2f * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hasDerivAt_deriv1 hf r).hasDerivWithinAt) (fun r _ ↦ hMd2f r) trivial trivial
  refine le_of_sq_le_sq ?_ (by positivity)
  have hdiff : mdvoTarget f a - mdvoTarget f b = mkShape (f a - f b) (deriv f a - deriv f b) := by
    apply shape_ext <;> simp [shapeFst_sub, shapeSnd_sub]
  rw [hdiff, norm_sq_mkShape]
  have h1 : ‖f a - f b‖ ^ 2 ≤ (Mdf * |a - b|) ^ 2 := by
    nlinarith [norm_nonneg (f a - f b), mul_nonneg hMdf_nn (abs_nonneg (a - b))]
  have h2 : ‖deriv f a - deriv f b‖ ^ 2 ≤ (Md2f * |a - b|) ^ 2 := by
    nlinarith [norm_nonneg (deriv f a - deriv f b), mul_nonneg hMd2f_nn (abs_nonneg (a - b))]
  nlinarith [mul_nonneg (mul_nonneg hMdf_nn (abs_nonneg (a - b)))
    (mul_nonneg hMd2f_nn (abs_nonneg (a - b)))]

theorem periodic_mdvoTarget {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hf_per : Function.Periodic f T) :
    Function.Periodic (mdvoTarget f) T := fun φ ↦ by
  rw [mdvoTarget_def, mdvoTarget_def, hf_per φ, periodic_deriv_of_periodic hf_per φ]

/-- Phase-shift invariance of `mdvoVectorField B K γ f` for `T`-periodic `f`. -/
theorem periodic_phase_mdvoVectorField {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mdvoVectorField B K γ f (mkState (stateShape z) (statePhase z + T)) =
      mdvoVectorField B K γ f z := by
  have h1 := periodic_deriv_of_periodic hf_per
  have h2 := periodic_deriv_of_periodic h1
  simp only [mdvoVectorField_def, mdvoPhaseFeedback_def, mdvoShapeErr_def, mdvoVelErr_def,
    stateShape_mkState, statePhase_mkState]
  rw [hf_per, h1, h2]

/-- Smoothness (`ContDiff ℝ 1`) of `mdvoVectorField B K γ f` for `C³` curves `f`. -/
theorem contDiff_mdvoVectorField {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 1 (mdvoVectorField B K γ f) := by
  have hf1 : ContDiff ℝ 1 f := contDiff_deriv_one hf
  have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_deriv1 hf).of_le (by decide)
  have hd2 : ContDiff ℝ 1 (deriv (deriv f)) := contDiff_deriv2 hf
  have hs1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      shapeFst (stateShape z)) :=
    (shapeFstCLM.contDiff.comp stateShapeCLM.contDiff).of_le le_top
  have hs2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      shapeSnd (stateShape z)) :=
    (shapeSndCLM.contDiff.comp stateShapeCLM.contDiff).of_le le_top
  have hph : ContDiff ℝ 1 (statePhase (n := n)) := statePhaseCLM.contDiff.of_le le_top
  have hes : ContDiff ℝ 1 (mdvoShapeErr f) := hs1.sub (hf1.comp hph)
  have heds : ContDiff ℝ 1 (mdvoVelErr f) := hs2.sub (hd1.comp hph)
  have hfb : ContDiff ℝ 1 (mdvoPhaseFeedback K f) :=
    (hes.inner ℝ ((matMulVecCLM K).contDiff.of_le le_top |>.comp (hd1.comp hph))).add
      (heds.inner ℝ (hd2.comp hph))
  have hacc : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      deriv (deriv f) (statePhase z) - matMulVec B (mdvoVelErr f z) -
        matMulVec K (mdvoShapeErr f z)) :=
    ((hd2.comp hph).sub ((matMulVecCLM B).contDiff.of_le le_top |>.comp heds)).sub
      ((matMulVecCLM K).contDiff.of_le le_top |>.comp hes)
  have hshape : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      mkShape (shapeSnd (stateShape z))
        (deriv (deriv f) (statePhase z) - matMulVec B (mdvoVelErr f z) -
          matMulVec K (mdvoShapeErr f z))) :=
    (mkShapeCLM.contDiff.of_le le_top).comp (hs2.prodMk hacc)
  have hphase_dyn : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      1 + γ * mdvoPhaseFeedback K f z) :=
    contDiff_const.add (contDiff_const.mul hfb)
  exact (mkStateCLM.contDiff.of_le le_top).comp (hshape.prodMk hphase_dyn)

/-- Nonnegativity of `lyapunovV1 K f z` for positive definite `K`. -/
theorem lyapunovV1_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    0 ≤ lyapunovV1 K f z := by
  rw [lyapunovV1_def]
  have h1 := inner_matMulVec_nonneg hK (mdvoShapeErr f z)
  have h2 := sq_nonneg ‖mdvoVelErr f z‖
  linarith

/-- Quadratic equivalence between `lyapunovV1 K f z` and
`‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2`. -/
theorem lyapunovV1_quadratic_bounds {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ 0 < m₂ ∧ ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
      m₁ * ‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2 ≤ lyapunovV1 K f z ∧
        lyapunovV1 K f z ≤ m₂ * ‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_pos_quadratic_bounds hK
  refine ⟨min (c₁ / 2) (1 / 2), max (c₂ / 2) (1 / 2), by positivity, by positivity, fun z ↦ ?_⟩
  have hdiff : stateShape z - mdvoTarget f (statePhase z) =
      mkShape (mdvoShapeErr f z) (mdvoVelErr f z) := by
    apply shape_ext
    · rw [← shapeFstCLM_apply, shapeFstCLM.map_sub, shapeFstCLM_apply, shapeFstCLM_apply,
        shapeFst_mdvoTarget, shapeFst_mkShape, mdvoShapeErr_def]
    · rw [← shapeSndCLM_apply, shapeSndCLM.map_sub, shapeSndCLM_apply, shapeSndCLM_apply,
        shapeSnd_mdvoTarget, shapeSnd_mkShape, mdvoVelErr_def]
  rw [hdiff, norm_sq_mkShape, lyapunovV1_def]
  obtain ⟨hlo, hhi⟩ := hbd (mdvoShapeErr f z)
  have hm1_l : min (c₁ / 2) (1 / 2) ≤ c₁ / 2 := min_le_left _ _
  have hm1_r : min (c₁ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm2_l : c₂ / 2 ≤ max (c₂ / 2) (1 / 2) := le_max_left _ _
  have hm2_r : 1 / 2 ≤ max (c₂ / 2) (1 / 2) := le_max_right _ _
  constructor
  · calc min (c₁ / 2) (1 / 2) * (‖mdvoShapeErr f z‖ ^ 2 + ‖mdvoVelErr f z‖ ^ 2)
        = min (c₁ / 2) (1 / 2) * ‖mdvoShapeErr f z‖ ^ 2 +
            min (c₁ / 2) (1 / 2) * ‖mdvoVelErr f z‖ ^ 2 := by ring
      _ ≤ (c₁ / 2) * ‖mdvoShapeErr f z‖ ^ 2 + (1 / 2) * ‖mdvoVelErr f z‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hm1_l (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hm1_r (sq_nonneg _))
      _ ≤ (1 / 2 : ℝ) * ⟪mdvoShapeErr f z, matMulVec K (mdvoShapeErr f z)⟫ +
            (1 / 2 : ℝ) * ‖mdvoVelErr f z‖ ^ 2 := by linarith
  · calc (1 / 2 : ℝ) * ⟪mdvoShapeErr f z, matMulVec K (mdvoShapeErr f z)⟫ +
          (1 / 2 : ℝ) * ‖mdvoVelErr f z‖ ^ 2
        ≤ (c₂ / 2) * ‖mdvoShapeErr f z‖ ^ 2 + (1 / 2) * ‖mdvoVelErr f z‖ ^ 2 := by linarith
      _ ≤ max (c₂ / 2) (1 / 2) * ‖mdvoShapeErr f z‖ ^ 2 +
            max (c₂ / 2) (1 / 2) * ‖mdvoVelErr f z‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hm2_l (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hm2_r (sq_nonneg _))
      _ = max (c₂ / 2) (1 / 2) * (‖mdvoShapeErr f z‖ ^ 2 + ‖mdvoVelErr f z‖ ^ 2) := by ring

/-- `lyapunovV1 K f z = 0` iff `stateShape z = mdvoTarget f (statePhase z)`. -/
theorem lyapunovV1_eq_zero_iff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV1 K f z = 0 ↔ stateShape z = mdvoTarget f (statePhase z) := by
  obtain ⟨m₁, m₂, hm₁, _, hbd⟩ := lyapunovV1_quadratic_bounds hK f
  obtain ⟨hlo, hhi⟩ := hbd z
  constructor
  · intro hz
    have hsq : ‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm : ‖stateShape z - mdvoTarget f (statePhase z)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (stateShape z - mdvoTarget f (statePhase z))])
        (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro heq
    have hzero : ‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2 = 0 := by simp [heq]
    rw [hzero, mul_zero] at hhi
    exact le_antisymm hhi (lyapunovV1_nonneg hK f z)

/-- Nonpositivity `lyapunovV1Deriv B K γ f z ≤ 0` for positive definite `B` and `γ ≥ 0`. -/
theorem lyapunovV1Deriv_nonpos {n : ℕ} {B K : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV1Deriv B K γ f z ≤ 0 := by
  rw [lyapunovV1Deriv_def]
  have h1 : 0 ≤ γ * mdvoPhaseFeedback K f z ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have h2 : 0 ≤ ⟪mdvoVelErr f z, matMulVec B (mdvoVelErr f z)⟫ :=
    inner_matMulVec_nonneg hB (mdvoVelErr f z)
  linarith

/-- Time derivatives of `mdvoShapeErr` and `mdvoVelErr` along `mdvoVectorField`. -/
theorem hasDerivWithinAt_mdvo_errors {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (mdvoVectorField B K γ f (z t)) s t) :
    HasDerivWithinAt (fun u ↦ mdvoShapeErr f (z u))
      (mdvoVelErr f (z t) - (γ * mdvoPhaseFeedback K f (z t)) • deriv f (statePhase (z t))) s t ∧
    HasDerivWithinAt (fun u ↦ mdvoVelErr f (z u))
      (-matMulVec B (mdvoVelErr f (z t)) - matMulVec K (mdvoShapeErr f (z t)) -
        (γ * mdvoPhaseFeedback K f (z t)) • deriv (deriv f) (statePhase (z t))) s t := by
  have hs1 : HasDerivWithinAt (fun u ↦ shapeFst (stateShape (z u)))
      (shapeSnd (stateShape (z t))) s t := by
    have h := shapeFstCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt t hz)
    simpa only [Function.comp_def, stateShapeCLM_apply, shapeFstCLM_apply,
      stateShape_mdvoVectorField, shapeFst_mkShape] using h
  have hs2 : HasDerivWithinAt (fun u ↦ shapeSnd (stateShape (z u)))
      (deriv (deriv f) (statePhase (z t)) - matMulVec B (mdvoVelErr f (z t)) -
        matMulVec K (mdvoShapeErr f (z t))) s t := by
    have h := shapeSndCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt t hz)
    simpa only [Function.comp_def, stateShapeCLM_apply, shapeSndCLM_apply,
      stateShape_mdvoVectorField, shapeSnd_mkShape] using h
  have hph : HasDerivWithinAt (fun u ↦ statePhase (z u))
      (1 + γ * mdvoPhaseFeedback K f (z t)) s t := by
    have h := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
    simpa only [Function.comp_def, statePhaseCLM_apply, statePhase_mdvoVectorField] using h
  have hf_comp : HasDerivWithinAt (fun u ↦ f (statePhase (z u)))
      ((1 + γ * mdvoPhaseFeedback K f (z t)) • deriv f (statePhase (z t))) s t := by
    have h := (hasDerivAt_f hf (statePhase (z t))).hasFDerivAt.comp_hasDerivWithinAt t hph
    exact h.congr_deriv (by simp)
  have hdf_comp : HasDerivWithinAt (fun u ↦ deriv f (statePhase (z u)))
      ((1 + γ * mdvoPhaseFeedback K f (z t)) • deriv (deriv f) (statePhase (z t))) s t := by
    have h := (hasDerivAt_deriv1 hf (statePhase (z t))).hasFDerivAt.comp_hasDerivWithinAt t hph
    exact h.congr_deriv (by simp)
  refine ⟨?_, ?_⟩
  · refine (hs1.sub hf_comp).congr_deriv ?_
    rw [mdvoVelErr_def, add_smul, one_smul]
    abel
  · refine (hs2.sub hdf_comp).congr_deriv ?_
    rw [add_smul, one_smul]
    abel

/-- Lyapunov derivative identity along `mdvoVectorField`. -/
theorem hasDerivWithinAt_lyapunovV1 {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosDef)
    (γ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (mdvoVectorField B K γ f (z t)) s t) :
    HasDerivWithinAt (fun u ↦ lyapunovV1 K f (z u)) (lyapunovV1Deriv B K γ f (z t)) s t := by
  obtain ⟨hes, heds⟩ := hasDerivWithinAt_mdvo_errors B K γ hf hz
  have hKes : HasDerivWithinAt (fun u ↦ matMulVec K (mdvoShapeErr f (z u)))
      (matMulVec K (mdvoVelErr f (z t) -
        (γ * mdvoPhaseFeedback K f (z t)) • deriv f (statePhase (z t)))) s t := by
    have h := (matMulVecCLM K).hasFDerivAt.comp_hasDerivWithinAt t hes
    simpa only [Function.comp_def, matMulVecCLM_apply] using h
  have hterm1 : HasDerivWithinAt
      (fun u ↦ (1 / 2 : ℝ) * ⟪mdvoShapeErr f (z u), matMulVec K (mdvoShapeErr f (z u))⟫)
      ⟪mdvoShapeErr f (z t), matMulVec K (mdvoVelErr f (z t) -
        (γ * mdvoPhaseFeedback K f (z t)) • deriv f (statePhase (z t)))⟫ s t := by
    have h := (hes.inner ℝ hKes).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    rw [← inner_matMulVec_symm hK.1.isSymm _ (mdvoShapeErr f (z t)),
      real_inner_comm (matMulVec K _) (mdvoShapeErr f (z t))]
    ring
  have hterm2 : HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * ‖mdvoVelErr f (z u)‖ ^ 2)
      ⟪mdvoVelErr f (z t), -matMulVec B (mdvoVelErr f (z t)) - matMulVec K (mdvoShapeErr f (z t)) -
        (γ * mdvoPhaseFeedback K f (z t)) • deriv (deriv f) (statePhase (z t))⟫ s t := by
    have hsq : (fun u ↦ (1 / 2 : ℝ) * ‖mdvoVelErr f (z u)‖ ^ 2) =
        fun u ↦ (1 / 2 : ℝ) * ⟪mdvoVelErr f (z u), mdvoVelErr f (z u)⟫ := by
      ext u; rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    have h := (heds.inner ℝ heds).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    rw [real_inner_comm _ (mdvoVelErr f (z t))]
    ring
  refine (hterm1.add hterm2).congr_deriv ?_
  rw [matMulVec_sub, matMulVec_smul, inner_sub_right, inner_smul_right,
    inner_sub_right, inner_sub_right, inner_neg_right, inner_smul_right,
    ← inner_matMulVec_symm hK.1.isSymm (mdvoShapeErr f (z t)) (mdvoVelErr f (z t)),
    real_inner_comm (mdvoVelErr f (z t)) (matMulVec K (mdvoShapeErr f (z t)))]
  rw [lyapunovV1Deriv_def, mdvoPhaseFeedback_def]
  ring

/-- Monotonic non-increase of `lyapunovV1` along forward solutions of `mdvoVectorField`. -/
theorem lyapunovV1_antitone_of_forward {n : ℕ} {B K : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hK : K.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {t₀ : ℝ}
    (hz : IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀) :
    AntitoneOn (fun t ↦ lyapunovV1 K f (z t)) (Ici t₀) := by
  have hcont : ContinuousOn (fun t ↦ lyapunovV1 K f (z t)) (Ici t₀) := by
    have hes : ContinuousOn (fun t ↦ mdvoShapeErr f (z t)) (Ici t₀) :=
      (shapeFstCLM.continuous.comp_continuousOn
        (stateShapeCLM.continuous.comp_continuousOn hz.1)).sub
        (hf.continuous.comp_continuousOn (statePhaseCLM.continuous.comp_continuousOn hz.1))
    have heds : ContinuousOn (fun t ↦ mdvoVelErr f (z t)) (Ici t₀) :=
      (shapeSndCLM.continuous.comp_continuousOn
        (stateShapeCLM.continuous.comp_continuousOn hz.1)).sub
        ((contDiff_deriv1 hf).continuous.comp_continuousOn
          (statePhaseCLM.continuous.comp_continuousOn hz.1))
    have h1 : ContinuousOn (fun t ↦
        ⟪mdvoShapeErr f (z t), matMulVec K (mdvoShapeErr f (z t))⟫) (Ici t₀) :=
      hes.inner ((matMulVecCLM K).continuous.comp_continuousOn hes)
    exact (continuousOn_const.mul h1).add
      (continuousOn_const.mul (heds.norm.pow 2))
  intro a ha b hb hab
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hcont.mono (fun _ hr ↦ (ha : t₀ ≤ a).trans hr))
    (fun s hs ↦ hasDerivWithinAt_lyapunovV1 B K hK γ hf
      ((hz.2 s (le_trans ha hs)).mono (Ici_subset_Ici.mpr (le_trans ha hs))))
    (fun s _ ↦ by simpa using lyapunovV1Deriv_nonpos hB hγ f (z s)) hab
  simpa using hle

/-- Global forward ODE existence and uniqueness on `[t₀, ∞)` for `mdvoVectorField B K γ f`. -/
theorem mdvo_exists_unique_forward_solution {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (γ : ℝ) (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      z t₀ = z₀ ∧ IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀ ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (mdvoVectorField B K γ f) w t₀ → w t₀ = z₀ →
          Set.EqOn w z (Ici t₀) := by
  have hh : ContDiff ℝ 1 (mdvoVectorField B K γ f) := contDiff_mdvoVectorField B K γ hf
  have hV_cont : Continuous (lyapunovV1 K f) := by
    have hes : Continuous (mdvoShapeErr f) :=
      (shapeFstCLM.continuous.comp stateShapeCLM.continuous).sub
        (hf.continuous.comp statePhaseCLM.continuous)
    have heds : Continuous (mdvoVelErr f) :=
      (shapeSndCLM.continuous.comp stateShapeCLM.continuous).sub
        ((contDiff_deriv1 hf).continuous.comp statePhaseCLM.continuous)
    exact (continuous_const.mul (hes.inner ((matMulVecCLM K).continuous.comp hes))).add
      (continuous_const.mul (heds.norm.pow 2))
  obtain ⟨Mf, _, hMf⟩ := periodic_bounded_norm hf.continuous hT hf_per
  obtain ⟨Mdf, _, hMdf⟩ := periodic_bounded_norm (contDiff_deriv1 hf).continuous hT
    (periodic_deriv_of_periodic hf_per)
  obtain ⟨m₁, _, hm₁, _, hbdV⟩ := lyapunovV1_quadratic_bounds hK f
  have hcoercive : ∀ C : ℝ, ∃ R : ℝ, ∀ z, lyapunovV1 K f z ≤ C → ‖stateShape z‖ ≤ R := by
    intro C
    refine ⟨Real.sqrt (max C 0 / m₁) + (Mf + Mdf), fun z hzC ↦ ?_⟩
    have hdiff_sq : ‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2 ≤ max C 0 / m₁ := by
      have h1 := (hbdV z).1
      have h2 : lyapunovV1 K f z ≤ max C 0 := hzC.trans (le_max_left C 0)
      rw [le_div_iff₀ hm₁]
      linarith
    have hdiff : ‖stateShape z - mdvoTarget f (statePhase z)‖ ≤ Real.sqrt (max C 0 / m₁) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      calc ‖stateShape z - mdvoTarget f (statePhase z)‖ ^ 2 ≤ max C 0 / m₁ := hdiff_sq
        _ = Real.sqrt (max C 0 / m₁) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (le_max_right C 0) hm₁.le)).symm
    have htarg : ‖mdvoTarget f (statePhase z)‖ ≤ Mf + Mdf := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mdvoTarget_def, norm_sq_mkShape]
      nlinarith [hMf (statePhase z), hMdf (statePhase z), norm_nonneg (f (statePhase z)),
        norm_nonneg (deriv f (statePhase z))]
    calc ‖stateShape z‖ = ‖(stateShape z - mdvoTarget f (statePhase z)) +
          mdvoTarget f (statePhase z)‖ := by abel_nf
      _ ≤ ‖stateShape z - mdvoTarget f (statePhase z)‖ + ‖mdvoTarget f (statePhase z)‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt (max C 0 / m₁) + (Mf + Mdf) := add_le_add hdiff htarg
  obtain ⟨z, hz0, hzderiv⟩ := exists_forward_solution_of_barrier hh hT
    (periodic_phase_mdvoVectorField B K γ hf_per) hV_cont
    (fun u t hu ↦ (hasDerivWithinAt_lyapunovV1 B K hK γ hf hu.hasDerivWithinAt).hasDerivAt
      Filter.univ_mem)
    (fun u ↦ lyapunovV1Deriv_nonpos hB hγ f u) hcoercive t₀ z₀
  have hfwd : IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀ :=
    ⟨fun t ht ↦ (hzderiv t ht).continuousAt.continuousWithinAt,
      fun t ht ↦ (hzderiv t ht).hasDerivWithinAt⟩
  refine ⟨z, hz0, hfwd, fun w hw hw0 ↦
    eqOn_Ici_of_isForwardSolution_of_barrier hh hw hfwd (hw0.trans hz0.symm)⟩

private lemma uniformContinuousOn_periodic_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) {T : ℝ} (hT : 0 < T) (hg_per : Function.Periodic g T)
    {φ : ℝ → ℝ} (hφ_uc : UniformContinuousOn φ (Ici (0 : ℝ))) :
    UniformContinuousOn (fun u ↦ g (φ u)) (Ici (0 : ℝ)) := by
  have hlip : ∃ L : ℝ≥0, LipschitzWith L g := by
    obtain ⟨L, hL⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_Icc (-T) (2 * T)) isCompact_Icc
    obtain ⟨M, hM⟩ := (isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn :
      ∃ M, ∀ t ∈ Icc (-T) (2 * T), ‖g t‖ ≤ M)
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
    have hM_all : ∀ r : ℝ, ‖g r‖ ≤ M := fun r ↦ by
      obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT r
      rw [← periodic_add_int_mul hg_per r k, hk_eq]
      exact hM τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    let L₂ : ℝ≥0 := ⟨2 * M / T, by positivity⟩
    refine ⟨max L L₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rcases le_total |x - y| T with hgap | hgap
    · obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT x
      have hshift : ∀ (r : ℝ) (m : ℤ), g (r + m * T) = g r := periodic_add_int_mul hg_per
      have hxK : x + (k : ℝ) * T ∈ Icc (-T) (2 * T) := by
        rw [hk_eq]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hyK : y + (k : ℝ) * T ∈ Icc (-T) (2 * T) := by
        have habs : |y - x| ≤ T := by rwa [abs_sub_comm]
        rw [show y + (k : ℝ) * T = (x + (k : ℝ) * T) + (y - x) by ring, hk_eq]
        exact ⟨by linarith [(abs_le.mp habs).1, hτ.1], by linarith [(abs_le.mp habs).2, hτ.2]⟩
      have h1 := hL.dist_le_mul _ hxK _ hyK
      rw [hshift x k, hshift y k, Real.dist_eq,
        show x + (k : ℝ) * T - (y + (k : ℝ) * T) = x - y by ring, ← Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · calc dist (g x) (g y) = ‖g x - g y‖ := dist_eq_norm _ _
        _ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith [hM_all x, hM_all y]
        _ = (2 * M / T) * T := by field_simp [hT.ne']
        _ ≤ (2 * M / T) * |x - y| := mul_le_mul_of_nonneg_left hgap (by positivity)
        _ ≤ (max L L₂ : ℝ) * dist x y := by
            rw [Real.dist_eq]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  exact hlip.choose_spec.uniformContinuous.comp_uniformContinuousOn hφ_uc

private lemma uniformContinuousOn_inner_of_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ → E} {Ma Mb : ℝ} (ha_bd : ∀ u ≥ (0 : ℝ), ‖a u‖ ≤ Ma)
    (hb_bd : ∀ u ≥ (0 : ℝ), ‖b u‖ ≤ Mb) (ha_uc : UniformContinuousOn a (Ici (0 : ℝ)))
    (hb_uc : UniformContinuousOn b (Ici (0 : ℝ))) :
    UniformContinuousOn (fun u ↦ ⟪a u, b u⟫) (Ici (0 : ℝ)) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hMa_pos : 0 < Ma + 1 := by linarith [norm_nonneg (a 0), ha_bd 0 le_rfl]
  have hMb_pos : 0 < Mb + 1 := by linarith [norm_nonneg (b 0), hb_bd 0 le_rfl]
  obtain ⟨δ₁, hδ₁, ha_m⟩ := Metric.uniformContinuousOn_iff.mp ha_uc
    (ε / (2 * (Mb + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hb_m⟩ := Metric.uniformContinuousOn_iff.mp hb_uc
    (ε / (2 * (Ma + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu v hv huv ↦ ?_⟩
  have h1 := ha_m u hu v hv (lt_of_lt_of_le huv (min_le_left _ _))
  have h2 := hb_m u hu v hv (lt_of_lt_of_le huv (min_le_right _ _))
  rw [Real.dist_eq, show ⟪a u, b u⟫ - ⟪a v, b v⟫ =
    ⟪a u - a v, b u⟫ + ⟪a v, b u - b v⟫ by rw [inner_sub_left, inner_sub_right]; ring]
  calc |⟪a u - a v, b u⟫ + ⟪a v, b u - b v⟫|
      ≤ |⟪a u - a v, b u⟫| + |⟪a v, b u - b v⟫| := abs_add_le _ _
    _ ≤ ‖a u - a v‖ * ‖b u‖ + ‖a v‖ * ‖b u - b v‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ < (ε / (2 * (Mb + 1))) * (Mb + 1) + (Ma + 1) * (ε / (2 * (Ma + 1))) := by
        have ha1 : ‖a u - a v‖ < ε / (2 * (Mb + 1)) := by simpa [dist_eq_norm] using h1
        have hb1 : ‖b u - b v‖ < ε / (2 * (Ma + 1)) := by simpa [dist_eq_norm] using h2
        have hbu : ‖b u‖ < Mb + 1 := lt_of_le_of_lt (hb_bd u hu) (lt_add_one Mb)
        have hav : ‖a v‖ < Ma + 1 := lt_of_le_of_lt (ha_bd v hv) (lt_add_one Ma)
        exact add_lt_add
          (mul_lt_mul'' ha1 hbu (norm_nonneg _) (norm_nonneg _))
          (mul_lt_mul'' hav hb1 (norm_nonneg _) (norm_nonneg _))
    _ = ε := by field_simp [hMa_pos.ne', hMb_pos.ne']; ring

private lemma uniformContinuousOn_sub {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ → E} {s : Set ℝ} (ha : UniformContinuousOn a s)
    (hb : UniformContinuousOn b s) : UniformContinuousOn (fun u ↦ a u - b u) s := by
  rw [Metric.uniformContinuousOn_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, ha'⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb'⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu v hv huv ↦ ?_⟩
  have h1 : ‖a u - a v‖ < ε / 2 := by
    simpa [dist_eq_norm] using ha' u hu v hv (lt_of_lt_of_le huv (min_le_left _ _))
  have h2 : ‖b u - b v‖ < ε / 2 := by
    simpa [dist_eq_norm] using hb' u hu v hv (lt_of_lt_of_le huv (min_le_right _ _))
  rw [dist_eq_norm, show (a u - b u) - (a v - b v) = (a u - a v) - (b u - b v) by abel]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

private lemma uniformContinuousOn_neg {E : Type*} [NormedAddCommGroup E]
    {a : ℝ → E} {s : Set ℝ} (ha : UniformContinuousOn a s) :
    UniformContinuousOn (fun u ↦ -a u) s := by
  rw [Metric.uniformContinuousOn_iff] at ha ⊢
  intro ε hε
  obtain ⟨δ, hδ, ha'⟩ := ha ε hε
  refine ⟨δ, hδ, fun u hu v hv huv ↦ ?_⟩
  rw [dist_eq_norm, neg_sub_neg, norm_sub_rev, ← dist_eq_norm]
  exact ha' u hu v hv huv

private lemma uniformContinuousOn_add {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ → E} {s : Set ℝ} (ha : UniformContinuousOn a s)
    (hb : UniformContinuousOn b s) : UniformContinuousOn (fun u ↦ a u + b u) s := by
  simpa only [sub_neg_eq_add] using uniformContinuousOn_sub ha (uniformContinuousOn_neg hb)

private lemma tendsto_mdvoErrors_zero {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    {Mdf Md2f M_err : ℝ} (hMdf : ∀ r : ℝ, ‖deriv f r‖ ≤ Mdf)
    (hMd2f : ∀ r : ℝ, ‖deriv (deriv f) r‖ ≤ Md2f)
    {w : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hw_deriv : ∀ u ≥ (0 : ℝ), HasDerivAt w (mdvoVectorField B K γ f (w u)) u)
    (hw_uc : UniformContinuousOn w (Ici (0 : ℝ)))
    (hes_bd : ∀ u ≥ (0 : ℝ), ‖mdvoShapeErr f (w u)‖ ≤ M_err)
    (heds_bd : ∀ u ≥ (0 : ℝ), ‖mdvoVelErr f (w u)‖ ≤ M_err) :
    Tendsto (fun u ↦ mdvoShapeErr f (w u)) atTop (𝓝 0) ∧
      Tendsto (fun u ↦ mdvoVelErr f (w u)) atTop (𝓝 0) := by
  have hd1_per := periodic_deriv_of_periodic hf_per
  have hd2_per := periodic_deriv_of_periodic hd1_per
  have hph_uc : UniformContinuousOn (fun u ↦ statePhase (w u)) (Ici (0 : ℝ)) :=
    statePhaseCLM.uniformContinuous.comp_uniformContinuousOn hw_uc
  have hf_uc := uniformContinuousOn_periodic_comp (contDiff_deriv_one hf) hT hf_per hph_uc
  have hdf_uc :=
    uniformContinuousOn_periodic_comp ((contDiff_deriv1 hf).of_le one_le_two) hT hd1_per hph_uc
  have hes_uc : UniformContinuousOn (fun u ↦ mdvoShapeErr f (w u)) (Ici (0 : ℝ)) :=
    uniformContinuousOn_sub
      (shapeFstCLM.uniformContinuous.comp_uniformContinuousOn
        (stateShapeCLM.uniformContinuous.comp_uniformContinuousOn hw_uc))
      hf_uc
  have heds_uc : UniformContinuousOn (fun u ↦ mdvoVelErr f (w u)) (Ici (0 : ℝ)) :=
    uniformContinuousOn_sub
      (shapeSndCLM.uniformContinuous.comp_uniformContinuousOn
        (stateShapeCLM.uniformContinuous.comp_uniformContinuousOn hw_uc))
      hdf_uc
  have hV_deriv_u : ∀ u ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ lyapunovV1 K f (w r)) (lyapunovV1Deriv B K γ f (w u)) u := fun u hu ↦
    hasDerivWithinAt_univ.mp
      (hasDerivWithinAt_lyapunovV1 B K hK γ hf (hw_deriv u hu).hasDerivWithinAt)
  have hV'_cont : ContinuousOn (fun u ↦ lyapunovV1Deriv B K γ f (w u)) (Ici (0 : ℝ)) := by
    have hes_c := hes_uc.continuousOn
    have heds_c := heds_uc.continuousOn
    have hph_c := hph_uc.continuousOn
    have hfb_c : ContinuousOn (fun u ↦ mdvoPhaseFeedback K f (w u)) (Ici (0 : ℝ)) :=
      (hes_c.inner ((matMulVecCLM K).continuous.comp_continuousOn
        ((contDiff_deriv1 hf).continuous.comp_continuousOn hph_c))).add
        (heds_c.inner ((contDiff_deriv2 hf).continuous.comp_continuousOn hph_c))
    exact ((continuousOn_const.mul (hfb_c.pow 2)).add
      (heds_c.inner ((matMulVecCLM B).continuous.comp_continuousOn heds_c))).neg
  obtain ⟨cB₁, _, hcB₁, _, hbdB⟩ := exists_pos_quadratic_bounds hB
  have heds_lim : Tendsto (fun u ↦ mdvoVelErr f (w u)) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivAt_le_neg_sq hcB₁
      (fun u _ ↦ lyapunovV1_nonneg hK f (w u)) hV_deriv_u hV'_cont (fun u _ ↦ ?_) heds_uc
    rw [lyapunovV1Deriv_def]
    have h1 : 0 ≤ γ * mdvoPhaseFeedback K f (w u) ^ 2 := mul_nonneg hγ (sq_nonneg _)
    linarith [(hbdB (mdvoVelErr f (w u))).1]
  have hgfb_lim : Tendsto (fun u ↦ γ * mdvoPhaseFeedback K f (w u)) atTop (𝓝 0) := by
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · simp
    · have hd2_uc := uniformContinuousOn_periodic_comp (contDiff_deriv2 hf) hT hd2_per hph_uc
      have hKdf_uc := (matMulVecCLM K).uniformContinuous.comp_uniformContinuousOn hdf_uc
      have hterm1_uc := uniformContinuousOn_inner_of_bounded hes_bd
        (fun u _ ↦ (norm_matMulVec_le K _).trans
          (mul_le_mul_of_nonneg_left (hMdf _) (norm_nonneg _)))
        hes_uc hKdf_uc
      have hterm2_uc := uniformContinuousOn_inner_of_bounded heds_bd
        (fun u _ ↦ hMd2f _) heds_uc hd2_uc
      have hfb_uc : UniformContinuousOn (fun u ↦ mdvoPhaseFeedback K f (w u)) (Ici (0 : ℝ)) :=
        uniformContinuousOn_add hterm1_uc hterm2_uc
      have hfb_lim : Tendsto (fun u ↦ mdvoPhaseFeedback K f (w u)) atTop (𝓝 0) := by
        refine tendsto_zero_of_hasDerivAt_le_neg_sq hγ_pos
          (fun u _ ↦ lyapunovV1_nonneg hK f (w u)) hV_deriv_u hV'_cont (fun u _ ↦ ?_) hfb_uc
        rw [lyapunovV1Deriv_def, Real.norm_eq_abs, sq_abs]
        have h2 : 0 ≤ ⟪mdvoVelErr f (w u), matMulVec B (mdvoVelErr f (w u))⟫ :=
          inner_matMulVec_nonneg hB _
        linarith
      simpa using hfb_lim.const_mul γ
  have hKes_lim : Tendsto (fun u ↦ -matMulVec K (mdvoShapeErr f (w u))) atTop (𝓝 0) := by
    let η : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
      -matMulVec B (mdvoVelErr f (w u)) -
        (γ * mdvoPhaseFeedback K f (w u)) • deriv (deriv f) (statePhase (w u))
    have hη_cont : ContinuousOn η (Ici (0 : ℝ)) := by
      have heds_c := heds_uc.continuousOn
      have hph_c := hph_uc.continuousOn
      have hfb_c : ContinuousOn (fun u ↦ mdvoPhaseFeedback K f (w u)) (Ici (0 : ℝ)) :=
        (hes_uc.continuousOn.inner ((matMulVecCLM K).continuous.comp_continuousOn
          ((contDiff_deriv1 hf).continuous.comp_continuousOn hph_c))).add
          (heds_c.inner ((contDiff_deriv2 hf).continuous.comp_continuousOn hph_c))
      exact (((matMulVecCLM B).continuous.comp_continuousOn heds_c).neg).sub
        ((continuousOn_const.mul hfb_c).smul
          ((contDiff_deriv2 hf).continuous.comp_continuousOn hph_c))
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      have h1 : Tendsto (fun u ↦ -matMulVec B (mdvoVelErr f (w u))) atTop (𝓝 0) := by
        simpa using ((matMulVecCLM B).continuous.tendsto 0 |>.comp heds_lim).neg
      have h2 : Tendsto (fun u ↦
          (γ * mdvoPhaseFeedback K f (w u)) • deriv (deriv f) (statePhase (w u)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
          (by simpa only [abs_zero, zero_mul] using hgfb_lim.abs.mul_const Md2f)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMd2f _) (abs_nonneg _)
      simpa [η] using h1.sub h2
    have hKes_uc :
        UniformContinuousOn (fun u ↦ -matMulVec K (mdvoShapeErr f (w u))) (Ici (0 : ℝ)) :=
      uniformContinuousOn_neg ((matMulVecCLM K).uniformContinuous.comp_uniformContinuousOn hes_uc)
    refine tendsto_zero_of_hasDerivAt_add_of_uniformContinuousOn heds_lim (fun u hu ↦ ?_)
      hη_cont hη_lim hKes_uc
    have hderiv := hasDerivWithinAt_univ.mp
      (hasDerivWithinAt_mdvo_errors B K γ hf (hw_deriv u hu).hasDerivWithinAt).2
    refine hderiv.congr_deriv ?_
    dsimp [η]
    abel
  obtain ⟨cK₁, _, hcK₁, _, hbdK⟩ := exists_pos_quadratic_bounds hK
  have hes_lim : Tendsto (fun u ↦ mdvoShapeErr f (w u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_lim : Tendsto (fun u ↦ ‖-matMulVec K (mdvoShapeErr f (w u))‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hKes_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
      (by simpa using hnorm_lim.const_mul cK₁⁻¹)
    have hlo := (hbdK (mdvoShapeErr f (w u))).1
    have hcs : ⟪mdvoShapeErr f (w u), matMulVec K (mdvoShapeErr f (w u))⟫ ≤
        ‖mdvoShapeErr f (w u)‖ * ‖-matMulVec K (mdvoShapeErr f (w u))‖ := by
      rw [norm_neg]
      exact real_inner_le_norm _ _
    have hle : cK₁ * ‖mdvoShapeErr f (w u)‖ ≤ ‖-matMulVec K (mdvoShapeErr f (w u))‖ := by
      by_cases h0 : ‖mdvoShapeErr f (w u)‖ = 0
      · simp [h0]
      · have hpos : 0 < ‖mdvoShapeErr f (w u)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    rw [norm_neg] at hle
    rw [← div_eq_inv_mul, le_div_iff₀ hcK₁]
    nlinarith
  exact ⟨hes_lim, heds_lim⟩

/-- Theorem 1, Part 1:
for all $B \succ 0$, $K \succ 0$, $\gamma \ge 0$, and $T$-periodic $\mathcal{C}^3$ curve
$\boldsymbol{f}$,
every forward solution $\boldsymbol{z}(t) = [\boldsymbol{x}^\top(t), \varphi(t)]^\top$ has uniformly
bounded shape state $\boldsymbol{x}(t)$ and satisfies
$\boldsymbol{x}(t) - \boldsymbol{q}_d(\varphi(t)) \to \mathbf{0}$
as $t \to \infty$. -/
theorem programmableOscillator_bounded_and_converges {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀) :
    (∃ R : ℝ, ∀ t ≥ t₀, ‖stateShape (z t)‖ ≤ R) ∧
      Tendsto (fun t ↦ ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖) atTop (𝓝 0) := by
  obtain ⟨Mf, hMf_nn, hMf⟩ := periodic_bounded_norm hf.continuous hT hf_per
  have hd1_per := periodic_deriv_of_periodic hf_per
  have hd2_per := periodic_deriv_of_periodic hd1_per
  obtain ⟨Mdf, hMdf_nn, hMdf⟩ := periodic_bounded_norm (contDiff_deriv1 hf).continuous hT hd1_per
  obtain ⟨Md2f, hMd2f_nn, hMd2f⟩ := periodic_bounded_norm (contDiff_deriv2 hf).continuous hT hd2_per
  obtain ⟨m₁, _, hm₁, _, hbdV⟩ := lyapunovV1_quadratic_bounds hK f
  have hanti := lyapunovV1_antitone_of_forward hB hK hγ hf hz
  have hV_le : ∀ t ≥ t₀, lyapunovV1 K f (z t) ≤ lyapunovV1 K f (z t₀) :=
    fun t ht ↦ hanti le_rfl ht ht
  have herr_bd : ∃ M_err : ℝ, 0 ≤ M_err ∧
      ∀ t ≥ t₀, ‖mdvoShapeErr f (z t)‖ ≤ M_err ∧ ‖mdvoVelErr f (z t)‖ ≤ M_err := by
    let M_err : ℝ := Real.sqrt (max (lyapunovV1 K f (z t₀)) 0 / m₁)
    refine ⟨M_err, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
    have hdiff_sq : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 ≤
        max (lyapunovV1 K f (z t₀)) 0 / m₁ := by
      have h1 := (hbdV (z t)).1
      have h2 := (hV_le t ht).trans (le_max_left _ 0)
      rw [le_div_iff₀ hm₁]
      linarith
    have hdiff : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ≤ M_err := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      calc ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2
          ≤ max (lyapunovV1 K f (z t₀)) 0 / m₁ := hdiff_sq
        _ = M_err ^ 2 := (Real.sq_sqrt (div_nonneg (le_max_right _ 0) hm₁.le)).symm
    have hsplit : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 =
        ‖mdvoShapeErr f (z t)‖ ^ 2 + ‖mdvoVelErr f (z t)‖ ^ 2 := by
      have heq : stateShape (z t) - mdvoTarget f (statePhase (z t)) =
          mkShape (mdvoShapeErr f (z t)) (mdvoVelErr f (z t)) := by
        apply shape_ext <;> simp [shapeFst_sub, shapeSnd_sub, mdvoShapeErr_def, mdvoVelErr_def]
      rw [heq, norm_sq_mkShape]
    have hdiff2 : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 ≤ M_err ^ 2 := by
      nlinarith [norm_nonneg (stateShape (z t) - mdvoTarget f (statePhase (z t))),
        Real.sqrt_nonneg (max (lyapunovV1 K f (z t₀)) 0 / m₁)]
    refine ⟨?_, ?_⟩
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ‖mdvoVelErr f (z t)‖]
    · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg ‖mdvoShapeErr f (z t)‖]
  obtain ⟨M_err, hM_err_nn, herr_bd⟩ := herr_bd
  have hshape_bd : ∃ R : ℝ, ∀ t ≥ t₀, ‖stateShape (z t)‖ ≤ R := by
    refine ⟨(M_err + Mf) + (M_err + Mdf), fun t ht ↦ ?_⟩
    have hs1 : ‖shapeFst (stateShape (z t))‖ ≤ M_err + Mf := by
      have heq : shapeFst (stateShape (z t)) = mdvoShapeErr f (z t) + f (statePhase (z t)) := by
        rw [mdvoShapeErr_def]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (herr_bd t ht).1 (hMf _))
    have hs2 : ‖shapeSnd (stateShape (z t))‖ ≤ M_err + Mdf := by
      have heq : shapeSnd (stateShape (z t)) = mdvoVelErr f (z t) + deriv f (statePhase (z t)) := by
        rw [mdvoVelErr_def]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (herr_bd t ht).2 (hMdf _))
    have hRnn : 0 ≤ (M_err + Mf) + (M_err + Mdf) := by linarith [hM_err_nn, hMf_nn, hMdf_nn]
    refine le_of_sq_le_sq ?_ hRnn
    rw [← mkShape_shapeFst_shapeSnd (stateShape (z t)), norm_sq_mkShape]
    have hsum_le : ‖shapeFst (stateShape (z t))‖ + ‖shapeSnd (stateShape (z t))‖ ≤
        (M_err + Mf) + (M_err + Mdf) := add_le_add hs1 hs2
    have hsum_nn : 0 ≤ ‖shapeFst (stateShape (z t))‖ + ‖shapeSnd (stateShape (z t))‖ := by
      positivity
    have hsq_sum : (‖shapeFst (stateShape (z t))‖ + ‖shapeSnd (stateShape (z t))‖) ^ 2 ≤
        ((M_err + Mf) + (M_err + Mdf)) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (shapeFst (stateShape (z t))),
      norm_nonneg (shapeSnd (stateShape (z t)))]
  refine ⟨hshape_bd, ?_⟩
  let w : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)) := fun u ↦ z (t₀ + 1 + u)
  have hw_deriv : ∀ u ≥ (0 : ℝ), HasDerivAt w (mdvoVectorField B K γ f (w u)) u := fun u hu ↦ by
    have ht1 : t₀ + 1 + u ≥ t₀ := by linarith
    have hnhds : Ici t₀ ∈ 𝓝 (t₀ + 1 + u) := Ici_mem_nhds (by linarith)
    have hzd : HasDerivAt z (mdvoVectorField B K γ f (w u)) (t₀ + 1 + u) :=
      (hz.2 (t₀ + 1 + u) ht1).hasDerivAt hnhds
    have hshift : HasDerivAt (fun r : ℝ ↦ t₀ + 1 + r) (1 : ℝ) u := by
      simpa using ((hasDerivAt_id u).const_add (t₀ + 1))
    exact (hzd.scomp u hshift).congr_deriv (one_smul ℝ _)
  have hw_vf_bd : ∃ M_vf : ℝ, 0 ≤ M_vf ∧
      ∀ u ≥ (0 : ℝ), ‖mdvoVectorField B K γ f (w u)‖ ≤ M_vf := by
    obtain ⟨R, hR⟩ := hshape_bd
    have hRnn : 0 ≤ R := (norm_nonneg (stateShape (z t₀))).trans (hR t₀ le_rfl)
    let opB : ℝ := ‖matMulVecCLM B‖
    let opK : ℝ := ‖matMulVecCLM K‖
    have hopB : 0 ≤ opB := norm_nonneg _
    have hopK : 0 ≤ opK := norm_nonneg _
    let M_sh : ℝ := R + (Md2f + opB * M_err + opK * M_err)
    let M_ph : ℝ := 1 + γ * (M_err * (opK * Mdf) + M_err * Md2f)
    have hMsh_nn : 0 ≤ M_sh := by dsimp [M_sh]; positivity
    have hMph_nn : 0 ≤ M_ph := by dsimp [M_ph]; positivity
    refine ⟨M_sh + M_ph, add_nonneg hMsh_nn hMph_nn, fun u hu ↦ ?_⟩
    have ht1 : t₀ + 1 + u ≥ t₀ := by linarith
    have hes_u := (herr_bd (t₀ + 1 + u) ht1).1
    have heds_u := (herr_bd (t₀ + 1 + u) ht1).2
    have hfb_u : |mdvoPhaseFeedback K f (w u)| ≤ M_err * (opK * Mdf) + M_err * Md2f := by
      rw [mdvoPhaseFeedback_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |⟪mdvoShapeErr f (w u), matMulVec K (deriv f (statePhase (w u)))⟫|
            ≤ ‖mdvoShapeErr f (w u)‖ * ‖matMulVec K (deriv f (statePhase (w u)))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ M_err * (opK * Mdf) := by
              gcongr
              exact (norm_matMulVec_le K _).trans
                (mul_le_mul_of_nonneg_left (hMdf _) hopK)
      · calc |⟪mdvoVelErr f (w u), deriv (deriv f) (statePhase (w u))⟫|
            ≤ ‖mdvoVelErr f (w u)‖ * ‖deriv (deriv f) (statePhase (w u))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ M_err * Md2f := by gcongr; exact hMd2f _
    have hsnd_u : ‖shapeSnd (stateShape (w u))‖ ≤ R := by
      have hsnd_le : ‖shapeSnd (stateShape (w u))‖ ≤ ‖stateShape (w u)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        conv_rhs => rw [← mkShape_shapeFst_shapeSnd (stateShape (w u)), norm_sq_mkShape]
        nlinarith [sq_nonneg ‖shapeFst (stateShape (w u))‖]
      exact hsnd_le.trans (hR _ ht1)
    have hacc_u : ‖deriv (deriv f) (statePhase (w u)) - matMulVec B (mdvoVelErr f (w u)) -
        matMulVec K (mdvoShapeErr f (w u))‖ ≤ Md2f + opB * M_err + opK * M_err := by
      calc ‖deriv (deriv f) (statePhase (w u)) - matMulVec B (mdvoVelErr f (w u)) -
            matMulVec K (mdvoShapeErr f (w u))‖
          ≤ ‖deriv (deriv f) (statePhase (w u)) - matMulVec B (mdvoVelErr f (w u))‖ +
              ‖matMulVec K (mdvoShapeErr f (w u))‖ := norm_sub_le _ _
        _ ≤ (‖deriv (deriv f) (statePhase (w u))‖ + ‖matMulVec B (mdvoVelErr f (w u))‖) +
              ‖matMulVec K (mdvoShapeErr f (w u))‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ Md2f + opB * M_err + opK * M_err := by
            gcongr
            · exact hMd2f _
            · exact (norm_matMulVec_le B _).trans
                (mul_le_mul_of_nonneg_left heds_u hopB)
            · exact (norm_matMulVec_le K _).trans
                (mul_le_mul_of_nonneg_left hes_u hopK)
    have hsh_u : ‖stateShape (mdvoVectorField B K γ f (w u))‖ ≤ M_sh := by
      rw [stateShape_mdvoVectorField]
      refine le_of_sq_le_sq ?_ hMsh_nn
      rw [norm_sq_mkShape]
      have h1 : ‖shapeSnd (stateShape (w u))‖ ^ 2 ≤ R ^ 2 := by
        nlinarith [norm_nonneg (shapeSnd (stateShape (w u)))]
      have h2 : ‖deriv (deriv f) (statePhase (w u)) - matMulVec B (mdvoVelErr f (w u)) -
          matMulVec K (mdvoShapeErr f (w u))‖ ^ 2 ≤ (Md2f + opB * M_err + opK * M_err) ^ 2 := by
        nlinarith [norm_nonneg (deriv (deriv f) (statePhase (w u)) -
          matMulVec B (mdvoVelErr f (w u)) - matMulVec K (mdvoShapeErr f (w u)))]
      have h3 : 0 ≤ Md2f + opB * M_err + opK * M_err := by positivity
      dsimp [M_sh]
      nlinarith
    have hph_u : |statePhase (mdvoVectorField B K γ f (w u))| ≤ M_ph := by
      rw [statePhase_mdvoVectorField]
      exact (abs_add_le _ _).trans (by
        rw [abs_one, abs_mul, abs_of_nonneg hγ]
        dsimp [M_ph]
        gcongr)
    refine le_of_sq_le_sq ?_ (add_nonneg hMsh_nn hMph_nn)
    rw [← mkState_stateShape_statePhase (mdvoVectorField B K γ f (w u)), norm_sq_mkState,
      ← sq_abs (statePhase (mdvoVectorField B K γ f (w u)))]
    have h1 : ‖stateShape (mdvoVectorField B K γ f (w u))‖ ^ 2 ≤ M_sh ^ 2 := by
      nlinarith [norm_nonneg (stateShape (mdvoVectorField B K γ f (w u)))]
    have h2 : |statePhase (mdvoVectorField B K γ f (w u))| ^ 2 ≤ M_ph ^ 2 := by
      nlinarith [abs_nonneg (statePhase (mdvoVectorField B K γ f (w u)))]
    nlinarith
  obtain ⟨M_vf, hM_vf_nn, hw_vf_bd⟩ := hw_vf_bd
  have hw_uc : UniformContinuousOn w (Ici (0 : ℝ)) :=
    uniformContinuousOn_of_norm_hasDerivAt_le hw_deriv hw_vf_bd
  obtain ⟨hes_lim, heds_lim⟩ := tendsto_mdvoErrors_zero B K hB hK γ hγ hf hT hf_per hMdf hMd2f
    hw_deriv hw_uc (fun u hu ↦ (herr_bd (t₀ + 1 + u) (by linarith)).1)
    (fun u hu ↦ (herr_bd (t₀ + 1 + u) (by linarith)).2)
  have hw_diff_lim : Tendsto (fun u ↦ ‖stateShape (w u) - mdvoTarget f (statePhase (w u))‖)
      atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun u ↦ ‖stateShape (w u) - mdvoTarget f (statePhase (w u))‖ ^ 2)
        atTop (𝓝 0) := by
      have heq : (fun u ↦ ‖stateShape (w u) - mdvoTarget f (statePhase (w u))‖ ^ 2) =
          fun u ↦ ‖mdvoShapeErr f (w u)‖ ^ 2 + ‖mdvoVelErr f (w u)‖ ^ 2 := by
        ext u
        have hsh : stateShape (w u) - mdvoTarget f (statePhase (w u)) =
            mkShape (mdvoShapeErr f (w u)) (mdvoVelErr f (w u)) := by
          apply shape_ext <;> simp [shapeFst_sub, shapeSnd_sub, mdvoShapeErr_def, mdvoVelErr_def]
        rw [hsh, norm_sq_mkShape]
      rw [heq]
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp hes_lim).pow 2
      have h2 := (tendsto_zero_iff_norm_tendsto_zero.mp heds_lim).pow 2
      simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
      (by simpa only [Real.sqrt_zero] using hsq_lim.sqrt)
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hshift_back : (fun t ↦ ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖) =
      (fun u ↦ ‖stateShape (w u) - mdvoTarget f (statePhase (w u))‖) ∘
        (fun t ↦ t - (t₀ + 1)) := by
    ext t
    simp [w, add_sub_cancel]
  rw [hshift_back]
  exact hw_diff_lim.comp (tendsto_atTop_add_const_right atTop (-(t₀ + 1)) tendsto_id)

private lemma phase_eq_of_gamma_zero {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) {t₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (mdvoVectorField B K 0 f) z t₀) {t : ℝ} (ht : t₀ ≤ t) :
    statePhase (z t) = statePhase (z t₀) + (t - t₀) := by
  have hph : ∀ s ∈ Ico t₀ t,
      HasDerivWithinAt (fun r ↦ statePhase (z r) - (statePhase (z t₀) + (r - t₀)))
      (0 : ℝ) (Ici s) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt (fun r ↦ statePhase (z r)) (1 : ℝ) (Ici t₀) s := by
      have h := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt s (hz.2 s hs.1)
      simpa only [Function.comp_def, statePhaseCLM_apply, statePhase_mdvoVectorField,
        zero_mul, add_zero] using h
    have h2 : HasDerivWithinAt (fun r : ℝ ↦ statePhase (z t₀) + (r - t₀)) (1 : ℝ) (Ici t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_add (statePhase (z t₀)) |>.hasDerivWithinAt
    exact ((h1.sub h2).congr_deriv (sub_self 1)).mono (Ici_subset_Ici.mpr hs.1)
  have hcont :
      ContinuousOn (fun r ↦ statePhase (z r) - (statePhase (z t₀) + (r - t₀))) (Icc t₀ t) :=
    ((statePhaseCLM.continuous.comp_continuousOn hz.1).sub
      (continuous_const.add (continuous_id.sub continuous_const)).continuousOn).mono
      Icc_subset_Ici_self
  have hconst := constant_of_has_deriv_right_zero hcont hph t (right_mem_Icc.mpr ht)
  simp only [sub_self, add_zero, sub_eq_zero] at hconst
  exact hconst

/-- Theorem 1, Part 2:
when $\gamma = 0$, the reference trajectory
$\boldsymbol{z}^*(t) = [\boldsymbol{q}_d^\top(t + \varphi_0),
t + \varphi_0]^\top$ is Lyapunov stable in full state space $\mathbb{R}^{2n+1}$, and every forward
solution converges globally to its phase-matched reference trajectory. -/
theorem programmableOscillator_as_of_gamma_zero {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T) (φ₀ : ℝ) :
    IsTrajStable (mdvoVectorField B K 0 f) (fun t ↦ mkState (mdvoTarget f (t + φ₀)) (t + φ₀)) ∧
      (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (mdvoVectorField B K 0 f) z t₀ →
          statePhase (z t₀) = t₀ + φ₀ →
          Tendsto (fun t ↦ ‖z t - mkState (mdvoTarget f (t + φ₀)) (t + φ₀)‖) atTop (𝓝 0)) ∧
      (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (mdvoVectorField B K 0 f) z t₀ →
          Tendsto (fun t ↦ ‖stateShape (z t) - mdvoTarget f (t + (statePhase (z t₀) - t₀))‖)
            atTop (𝓝 0)) := by
  obtain ⟨L_q, hL_q_nn, hL_q_der, hq_lip⟩ := norm_mdvoTarget_sub_le hf hT hf_per
  have hMdf : ∀ φ : ℝ, ‖deriv f φ‖ ≤ L_q := fun φ ↦ (hL_q_der φ).1
  have hMd2f : ∀ φ : ℝ, ‖deriv (deriv f) φ‖ ≤ L_q := fun φ ↦ (hL_q_der φ).2
  let Mdf : ℝ := L_q
  let Md2f : ℝ := L_q
  obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV1_quadratic_bounds hK f
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε t₀ _
    let C : ℝ := Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun z hz hinit t ht ↦ ?_⟩
    have hanti := lyapunovV1_antitone_of_forward hB hK le_rfl hf hz
    have hph_eq : statePhase (z t) - (t + φ₀) = statePhase (z t₀) - (t₀ + φ₀) := by
      rw [phase_eq_of_gamma_zero B K f hz ht]
      ring
    have hph_lt : |statePhase (z t₀) - (t₀ + φ₀)| < ε / C := by
      have hcoord : |statePhase (z t₀) - (t₀ + φ₀)| ≤
          ‖z t₀ - mkState (mdvoTarget f (t₀ + φ₀)) (t₀ + φ₀)‖ := by
        rw [← Real.norm_eq_abs]
        have hsub : statePhase (z t₀) - (t₀ + φ₀) =
            (z t₀ - mkState (mdvoTarget f (t₀ + φ₀)) (t₀ + φ₀)) ⟨2 * n, by omega⟩ := by
          simp [statePhase_def, mkState_def]
        rw [hsub]
        exact PiLp.norm_apply_le _ _
      exact hcoord.trans_lt hinit
    have hsh0_lt : ‖stateShape (z t₀) - mdvoTarget f (t₀ + φ₀)‖ < ε / C := by
      have hsub : ‖stateShape (z t₀) - mdvoTarget f (t₀ + φ₀)‖ ≤
          ‖z t₀ - mkState (mdvoTarget f (t₀ + φ₀)) (t₀ + φ₀)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have hdecomp : z t₀ - mkState (mdvoTarget f (t₀ + φ₀)) (t₀ + φ₀) =
            mkState (stateShape (z t₀) - mdvoTarget f (t₀ + φ₀))
              (statePhase (z t₀) - (t₀ + φ₀)) := by
          apply state_ext <;> simp [stateShape_sub, statePhase_sub]
        rw [hdecomp, norm_sq_mkState]
        nlinarith [sq_nonneg (statePhase (z t₀) - (t₀ + φ₀))]
      exact hsub.trans_lt hinit
    have hmatch0 : ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ≤
        (1 + L_q) * (ε / C) := by
      calc ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖
          = ‖(stateShape (z t₀) - mdvoTarget f (t₀ + φ₀)) +
              (mdvoTarget f (t₀ + φ₀) - mdvoTarget f (statePhase (z t₀)))‖ := by abel_nf
        _ ≤ ‖stateShape (z t₀) - mdvoTarget f (t₀ + φ₀)‖ +
              ‖mdvoTarget f (t₀ + φ₀) - mdvoTarget f (statePhase (z t₀))‖ := norm_add_le _ _
        _ ≤ ‖stateShape (z t₀) - mdvoTarget f (t₀ + φ₀)‖ +
              L_q * |(t₀ + φ₀) - statePhase (z t₀)| :=
            add_le_add le_rfl (hq_lip _ _)
        _ ≤ ε / C + L_q * (ε / C) := by
            rw [abs_sub_comm]
            gcongr
        _ = (1 + L_q) * (ε / C) := by ring
    have hmatch_t : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ≤
        Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hVt : lyapunovV1 K f (z t) ≤ lyapunovV1 K f (z t₀) := hanti le_rfl ht ht
      have h1 := (hbdV (z t)).1
      have h2 := (hbdV (z t₀)).2
      have hsq : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 ≤
          (m₂ / m₁) * ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
        linarith
      have hsq0 : ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ^ 2 ≤
          ((1 + L_q) * (ε / C)) ^ 2 := by
        nlinarith [norm_nonneg (stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))),
          show 0 ≤ (1 + L_q) * (ε / C) by positivity]
      calc ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2
          ≤ (m₂ / m₁) * ((1 + L_q) * (ε / C)) ^ 2 :=
            hsq.trans (mul_le_mul_of_nonneg_left hsq0 (div_pos hm₂ hm₁).le)
        _ = (Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le, mul_assoc]
    have hsh_t : ‖stateShape (z t) - mdvoTarget f (t + φ₀)‖ ≤
        (Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q) * (ε / C) := by
      calc ‖stateShape (z t) - mdvoTarget f (t + φ₀)‖
          = ‖(stateShape (z t) - mdvoTarget f (statePhase (z t))) +
              (mdvoTarget f (statePhase (z t)) - mdvoTarget f (t + φ₀))‖ := by abel_nf
        _ ≤ ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ +
              ‖mdvoTarget f (statePhase (z t)) - mdvoTarget f (t + φ₀)‖ := norm_add_le _ _
        _ ≤ Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) +
              L_q * |statePhase (z t) - (t + φ₀)| :=
            add_le_add hmatch_t (hq_lip _ _)
        _ ≤ Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) +
              L_q * (ε / C) := by
            rw [hph_eq]
            gcongr
        _ = (Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q) * (ε / C) := by ring
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have hdecomp : z t - mkState (mdvoTarget f (t + φ₀)) (t + φ₀) =
        mkState (stateShape (z t) - mdvoTarget f (t + φ₀)) (statePhase (z t) - (t + φ₀)) := by
      apply state_ext <;> simp [stateShape_sub, statePhase_sub]
    rw [hdecomp, norm_sq_mkState]
    have hA : ‖stateShape (z t) - mdvoTarget f (t + φ₀)‖ ≤ (C - 1) * (ε / C) := by
      dsimp [C]; linarith
    have hB_lt : |statePhase (z t) - (t + φ₀)| < 1 * (ε / C) := by
      rw [hph_eq, one_mul]; exact hph_lt
    have hsqA : ‖stateShape (z t) - mdvoTarget f (t + φ₀)‖ ^ 2 ≤ ((C - 1) * (ε / C)) ^ 2 := by
      have hC1 : 0 ≤ C - 1 := by
        have hLq : 0 ≤ L_q := hL_q_nn
        dsimp [C]; ring_nf; positivity
      nlinarith [norm_nonneg (stateShape (z t) - mdvoTarget f (t + φ₀)),
        mul_nonneg hC1 (div_pos hε hC_pos).le]
    have hsqB : (statePhase (z t) - (t + φ₀)) ^ 2 ≤ (ε / C) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (statePhase (z t) - (t + φ₀)), div_pos hε hC_pos]
    have hsum_le : ((C - 1) * (ε / C)) ^ 2 + (ε / C) ^ 2 < ε ^ 2 := by
      have hC_gt : 1 < C := by
        have hLq : 0 ≤ L_q := hL_q_nn
        have hpos : 0 < Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q := by positivity
        dsimp [C]; linarith
      have h1 : ((C - 1) ^ 2 + 1) * (ε / C) ^ 2 = ((C ^ 2 - 2 * C + 2) / C ^ 2) * ε ^ 2 := by
        field_simp [hC_pos.ne']; ring
      have h2 : (C ^ 2 - 2 * C + 2) / C ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hC_pos)]
        nlinarith
      calc ((C - 1) * (ε / C)) ^ 2 + (ε / C) ^ 2
          = ((C - 1) ^ 2 + 1) * (ε / C) ^ 2 := by ring
        _ = ((C ^ 2 - 2 * C + 2) / C ^ 2) * ε ^ 2 := h1
        _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hε)
        _ = ε ^ 2 := one_mul _
    linarith
  · intro t₀ ht₀ z hz hph₀
    have hconv :=
      (programmableOscillator_bounded_and_converges B K hB hK 0 le_rfl hf hT hf_per hz).2
    refine hconv.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
    have hph : statePhase (z t) = t + φ₀ := by
      rw [phase_eq_of_gamma_zero B K f hz ht, hph₀]
      ring
    have heq : z t - mkState (mdvoTarget f (t + φ₀)) (t + φ₀) =
        mkState (stateShape (z t) - mdvoTarget f (statePhase (z t))) 0 := by
      apply state_ext <;> simp [stateShape_sub, statePhase_sub, hph]
    dsimp only
    rw [heq]
    refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _))
    · rw [norm_sq_mkState]; simp
    · rw [norm_sq_mkState]; simp
  · intro t₀ ht₀ z hz
    have hconv :=
      (programmableOscillator_bounded_and_converges B K hB hK 0 le_rfl hf hT hf_per hz).2
    refine hconv.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
    have hph : statePhase (z t) = t + (statePhase (z t₀) - t₀) := by
      rw [phase_eq_of_gamma_zero B K f hz ht]
      ring
    rw [hph]

/-- Remark 1: for a constant desired trajectory $\boldsymbol{f}(\varphi) = \boldsymbol{c}$, the
programmable oscillator reduces to a linear autonomous system whose equilibrium
$[\boldsymbol{c}^\top, \mathbf{0}_n^\top]^\top$ in shape space is globally asymptotically stable and
whose full-state trajectory $[\boldsymbol{c}^\top, \mathbf{0}_n^\top, t + \varphi_0]^\top$ is
Lyapunov stable and globally asymptotically attractive for every $\gamma \ge 0$. -/
theorem programmableOscillator_constant_trajectory {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ) (c : EuclideanSpace ℝ (Fin n)) :
    (∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
      mdvoVectorField B K γ (fun _ ↦ c) z =
        mkState
          (mkShape (shapeSnd (stateShape z))
            (-matMulVec B (shapeSnd (stateShape z)) -
              matMulVec K (shapeFst (stateShape z) - c)))
          1) ∧
      (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (mdvoVectorField B K γ (fun _ ↦ c)) z t₀ →
          Tendsto (fun t ↦ ‖stateShape (z t) - mkShape c 0‖) atTop (𝓝 0)) ∧
      (∀ φ₀ : ℝ,
        IsTrajStable (mdvoVectorField B K γ (fun _ ↦ c))
          (fun t ↦ mkState (mkShape c 0) (t + φ₀)) ∧
        (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
          IsForwardSolutionOn (mdvoVectorField B K γ (fun _ ↦ c)) z t₀ →
            statePhase (z t₀) = t₀ + φ₀ →
            Tendsto (fun t ↦ ‖z t - mkState (mkShape c 0) (t + φ₀)‖) atTop (𝓝 0))) := by
  have hf_const : ContDiff ℝ 3 (fun _ : ℝ ↦ c) := contDiff_const
  have hf_per : Function.Periodic (fun _ : ℝ ↦ c) 1 := fun _ ↦ rfl
  have hd1 : deriv (fun _ : ℝ ↦ c) = 0 := by ext φ; simp
  have hvf : ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
      mdvoVectorField B K γ (fun _ ↦ c) z =
        mkState
          (mkShape (shapeSnd (stateShape z))
            (-matMulVec B (shapeSnd (stateShape z)) -
              matMulVec K (shapeFst (stateShape z) - c)))
          1 := fun z ↦ by
    simp [mdvoVectorField_def, mdvoPhaseFeedback_def, mdvoShapeErr_def, mdvoVelErr_def, hd1]
  have hvf_zero : mdvoVectorField B K γ (fun _ ↦ c) = mdvoVectorField B K 0 (fun _ ↦ c) := by
    funext z
    simp [mdvoVectorField_def, mdvoPhaseFeedback_def, mdvoShapeErr_def, mdvoVelErr_def, hd1]
  have htarg : ∀ φ : ℝ, mdvoTarget (fun _ : ℝ ↦ c) φ = mkShape c 0 := fun φ ↦ by
    simp [mdvoTarget_def, hd1]
  refine ⟨hvf, ?_, fun φ₀ ↦ ?_⟩
  · intro t₀ ht₀ z hz
    have hconv := (programmableOscillator_bounded_and_converges B K hB hK γ hγ
      hf_const zero_lt_one hf_per hz).2
    simpa [htarg] using hconv
  · obtain ⟨hstab, hconv, _⟩ :=
      programmableOscillator_as_of_gamma_zero B K hB hK hf_const zero_lt_one hf_per φ₀
    simp only [htarg, ← hvf_zero] at hstab hconv
    exact ⟨hstab, hconv⟩

end ProgrammableOscillatorAnalysis

end Papers.arxiv_2204_07766

end
