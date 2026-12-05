module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.BoundaryControl
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2204_03292.Defs

import PaperLib.Analysis.Semigroups.HilbertComplexification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Dynamic Error Feedback, Internal Model Tracking, and Passive Controller

Formalizes the robust output regulation problem and passive internal-model controller for the
flexible satellite model of Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`) under standard
Lean axioms: multi-harmonic reference and disturbance signals; dynamic error feedback and
closed-loop semigroups; exponential regulation error decay; passive internal-model controller
stability and regulation; and bounded perturbation stability margins.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 4 — `FrequencySchedule`, `IsReferenceSignal`, `IsDisturbanceSignal`,
    `FeedbackController`, `ExtendedSpace`, `closedLoopCouplingCLM`, `closedLoopGenerator`,
    `closedLoopSemigroup`, `closedLoopExogenousOp`, `closedLoopTrajectory`, `closedLoopError`,
    `FeedbackController.blocksExosystemError`, `exponential_tracking_of_blocksExosystemError`,
    `SolvesRobustOutputRegulation`.
  - Section 4.1.1 — `PassiveCtrlSpace`,
    `passiveController`, `passiveController_blocksExosystemError`,
    `passiveController_closedLoop_exponentiallyStable`,
    `passiveController_solvesRobustOutputRegulation`.
  - Section 4.2 — `perturbed_semigroup_hasGrowthBound_and_stable`.
  - Section 4.3 — `simFrequencySchedule`, `simReferenceSignal`, `simDisturbanceSignal`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2204_03292

universe u v
local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)

/-! ### 1. Multi-Harmonic Exosystem Reference and Disturbance Signals -/

/-- Strictly increasing schedule `0 < ω₁ < ω₂ < ⋯ < ω_q` of positive exosystem frequencies. -/
structure FrequencySchedule (q : ℕ) where
  /-- Nonzero positive harmonic frequencies `ω_k`. -/
  freq : Fin q → ℝ
  /-- Positivity `0 < ω_k` of each harmonic frequency. -/
  freq_pos : ∀ k : Fin q, 0 < freq k
  /-- Strict monotonicity `ω_j < ω_k` for `j < k`. -/
  freq_strictMono : StrictMono freq

/-- Nonvanishing of each harmonic frequency `ω_k`. -/
theorem FrequencySchedule.freq_ne_zero {q : ℕ} (sched : FrequencySchedule q) (k : Fin q) :
    sched.freq k ≠ 0 := (sched.freq_pos k).ne'

/-- Injectivity of the harmonic frequency map `k ↦ ω_k`. -/
theorem FrequencySchedule.freq_injective {q : ℕ} (sched : FrequencySchedule q) :
    Function.Injective sched.freq := sched.freq_strictMono.injective

/-- Concrete three-harmonic frequency schedule `{1, 2, 5}` used in the tracking simulations. -/
def simFrequencySchedule : FrequencySchedule 3 where
  freq := ![1, 2, 5]
  freq_pos k := by fin_cases k <;> norm_num
  freq_strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num

/-- Multi-harmonic reference signal `y_ref(t) = a₀ + ∑_k (cos(ω_k t) a_k + sin(ω_k t) b_k)`. -/
def IsReferenceSignal {q : ℕ} (sched : FrequencySchedule q) (yRef : ℝ → ControlSpace) : Prop :=
  ∃ (a₀ : ControlSpace) (a b : Fin q → ControlSpace), ∀ t : ℝ,
    yRef t = a₀ + ∑ k, (Real.cos (sched.freq k * t) • a k + Real.sin (sched.freq k * t) • b k)

@[simp] theorem isReferenceSignal_iff {q : ℕ} (sched : FrequencySchedule q)
    (yRef : ℝ → ControlSpace) : IsReferenceSignal sched yRef ↔
      ∃ (a₀ : ControlSpace) (a b : Fin q → ControlSpace), ∀ t : ℝ, yRef t = a₀ +
        ∑ k, (Real.cos (sched.freq k * t) • a k + Real.sin (sched.freq k * t) • b k) := by rfl

/-- Multi-harmonic disturbance signal `w_d(t) = c₀ + ∑_k (cos(ω_k t) c_k + sin(ω_k t) d_k)`. -/
def IsDisturbanceSignal {q : ℕ} (sched : FrequencySchedule q)
    (wDist : ℝ → DisturbanceSpace) : Prop :=
  ∃ (c₀ : DisturbanceSpace) (c d : Fin q → DisturbanceSpace), ∀ t : ℝ,
    wDist t = c₀ + ∑ k, (Real.cos (sched.freq k * t) • c k + Real.sin (sched.freq k * t) • d k)

@[simp] theorem isDisturbanceSignal_iff {q : ℕ} (sched : FrequencySchedule q)
    (wDist : ℝ → DisturbanceSpace) : IsDisturbanceSignal sched wDist ↔
      ∃ (c₀ : DisturbanceSpace) (c d : Fin q → DisturbanceSpace), ∀ t : ℝ, wDist t = c₀ +
        ∑ k, (Real.cos (sched.freq k * t) • c k + Real.sin (sched.freq k * t) • d k) := by rfl

/-- Concrete simulation reference signal `t ↦ [1 + 3 cos t, 2 - sin(5t) + 1.5 cos(2t)]ᵀ`. -/
def simReferenceSignal (t : ℝ) : ControlSpace :=
  mkControl (1 + 3 * Real.cos t) (2 - Real.sin (5 * t) + (3 / 2 : ℝ) * Real.cos (2 * t))

/-- Concrete constant simulation disturbance signal `t ↦ [0, 0, 10, 15]ᵀ`. -/
def simDisturbanceSignal (_ : ℝ) : DisturbanceSpace := mkDisturbance 0 0 10 15

/-- The simulation reference signal belongs to `IsReferenceSignal simFrequencySchedule`. -/
theorem isReferenceSignal_simReferenceSignal :
    IsReferenceSignal simFrequencySchedule simReferenceSignal := by
  refine ⟨mkControl 1 2, ![mkControl 3 0, mkControl 0 (3 / 2), 0], ![0, 0, mkControl 0 (-1)],
    fun t ↦ ofLp_injective 2 (funext fun i ↦ ?_)⟩
  simp only [Fin.sum_univ_three, simFrequencySchedule, simReferenceSignal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, one_mul]
  fin_cases i <;> simp <;> ring

/-- The simulation disturbance signal belongs to `IsDisturbanceSignal simFrequencySchedule`. -/
theorem isDisturbanceSignal_simDisturbanceSignal :
    IsDisturbanceSignal simFrequencySchedule simDisturbanceSignal :=
  ⟨mkDisturbance 0 0 10 15, 0, 0, fun _ ↦ by simp [simDisturbanceSignal]⟩

/-! ### 2. Dynamic Error Feedback Controller and Closed-Loop Semigroup -/

private def l2Fst (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : WithLp 2 (E × F) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
private def l2Snd (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : WithLp 2 (E × F) →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
private def l2Pair {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G →L[ℝ] E) (g : G →L[ℝ] F) : G →L[ℝ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (f.prod g)

@[simp] private lemma l2Fst_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : WithLp 2 (E × F)) : l2Fst E F p = p.fst := rfl
@[simp] private lemma l2Snd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : WithLp 2 (E × F)) : l2Snd E F p = p.snd := rfl
@[simp] private lemma l2Pair_apply {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G →L[ℝ] E) (g : G →L[ℝ] F) (x : G) : l2Pair f g x = toLp 2 (f x, g x) := rfl

private lemma norm_fst_le_l2 {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (p : WithLp 2 (E × F)) : ‖p.fst‖ ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖])
    (norm_nonneg p)

private def perturbSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (B : E →L[ℝ] E) : StronglyContinuousSemigroup E :=
  (S.exists_generator_eq_vadd S.canonicalGrowthBound B).choose

private lemma perturbSemigroup_generator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : StronglyContinuousSemigroup E) (B : E →L[ℝ] E) :
    (perturbSemigroup S B).generator = (B : E →ₗ[ℝ] E) +ᵥ S.generator :=
  (S.exists_generator_eq_vadd S.canonicalGrowthBound B).choose_spec.1

/-- Dynamic error feedback controller `(𝒢₁, 𝒢₂, K, κ)` on a real Hilbert state space `Z`. -/
structure FeedbackController (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] where
  /-- Strongly continuous semigroup on `Z` generated by the internal controller operator `𝒢₁`. -/
  semigroup : StronglyContinuousSemigroup Z
  /-- Error input operator `𝒢₂ : ℝ² →L[ℝ] Z`. -/
  inputOp : ControlSpace →L[ℝ] Z
  /-- State feedback gain operator `K : Z →L[ℝ] ℝ²`. -/
  gainOp : Z →L[ℝ] ControlSpace
  /-- Direct error feedthrough operator `κ : ℝ² →L[ℝ] ℝ²`. -/
  feedthroughOp : ControlSpace →L[ℝ] ControlSpace

/-- Extended plant-controller Hilbert state space `X_e = X × Z` with the `ℓ²` inner product. -/
abbrev ExtendedSpace (X Z : Type*) : Type _ := WithLp 2 (X × Z)

section ClosedLoop
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
  (B_d : DisturbanceSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace) (ctrl : FeedbackController Z)

/-- Bounded closed-loop coupling `[[ -B κ C, B K ], [ 𝒢₂ C, 0 ]]` on `ExtendedSpace X Z`. -/
def closedLoopCouplingCLM : ExtendedSpace X Z →L[ℝ] ExtendedSpace X Z :=
  l2Pair (-(B.comp (ctrl.feedthroughOp.comp (C.comp (l2Fst X Z)))) +
    B.comp (ctrl.gainOp.comp (l2Snd X Z))) (ctrl.inputOp.comp (C.comp (l2Fst X Z)))

@[simp] theorem closedLoopCouplingCLM_apply (p : ExtendedSpace X Z) :
    closedLoopCouplingCLM B C ctrl p = toLp 2 (-(B (ctrl.feedthroughOp (C p.fst))) +
      B (ctrl.gainOp p.snd), ctrl.inputOp (C p.fst)) := by rfl

/-- Unbounded closed-loop operator `A_e = [[ A - B κ C, B K ], [ 𝒢₂ C, 𝒢₁ ]]`. -/
def closedLoopGenerator : ExtendedSpace X Z →ₗ.[ℝ] ExtendedSpace X Z :=
  (closedLoopCouplingCLM B C ctrl : ExtendedSpace X Z →ₗ[ℝ] ExtendedSpace X Z) +ᵥ
    (S_plant.prodL2 ctrl.semigroup).generator

theorem closedLoopGenerator_def : closedLoopGenerator S_plant B C ctrl =
    (closedLoopCouplingCLM B C ctrl : ExtendedSpace X Z →ₗ[ℝ] ExtendedSpace X Z) +ᵥ
      (S_plant.prodL2 ctrl.semigroup).generator := by rfl

@[simp] theorem mem_closedLoopGenerator_domain_iff (p : ExtendedSpace X Z) :
    p ∈ (closedLoopGenerator S_plant B C ctrl).domain ↔
      p.fst ∈ S_plant.generator.domain ∧ p.snd ∈ ctrl.semigroup.generator.domain := by
  rw [closedLoopGenerator_def, LinearPMap.vadd_domain,
    (S_plant.prodL2 ctrl.semigroup).generator_domain,
    StronglyContinuousSemigroup.mem_prodL2_domain_iff, S_plant.generator_domain,
    ctrl.semigroup.generator_domain]

theorem closedLoopGenerator_apply (p : (closedLoopGenerator S_plant B C ctrl).domain) :
    closedLoopGenerator S_plant B C ctrl p =
      toLp 2 (S_plant.generator ⟨(p : ExtendedSpace X Z).fst,
          ((mem_closedLoopGenerator_domain_iff S_plant B C ctrl p).mp p.2).1⟩ -
        B (ctrl.feedthroughOp (C (p : ExtendedSpace X Z).fst)) +
        B (ctrl.gainOp (p : ExtendedSpace X Z).snd),
      ctrl.semigroup.generator ⟨(p : ExtendedSpace X Z).snd,
          ((mem_closedLoopGenerator_domain_iff S_plant B C ctrl p).mp p.2).2⟩ +
        ctrl.inputOp (C (p : ExtendedSpace X Z).fst)) := by
  have hp : (p : ExtendedSpace X Z) ∈ (S_plant.prodL2 ctrl.semigroup).generator.domain := p.2
  change closedLoopCouplingCLM B C ctrl (p : ExtendedSpace X Z) +
    (S_plant.prodL2 ctrl.semigroup).generator ⟨(p : ExtendedSpace X Z), hp⟩ = _
  rw [closedLoopCouplingCLM_apply, StronglyContinuousSemigroup.prodL2_generator_apply]
  apply ofLp_injective 2; ext <;> dsimp <;> abel

/-- Closed-loop exogenous input operator `B_e (w_d, y_ref) = (B_d w_d + B κ y_ref, -𝒢₂ y_ref)`. -/
def closedLoopExogenousOp : (DisturbanceSpace × ControlSpace) →L[ℝ] ExtendedSpace X Z :=
  l2Pair (B_d.comp (ContinuousLinearMap.fst ℝ DisturbanceSpace ControlSpace) +
    B.comp (ctrl.feedthroughOp.comp (ContinuousLinearMap.snd ℝ DisturbanceSpace ControlSpace)))
    (-ctrl.inputOp.comp (ContinuousLinearMap.snd ℝ DisturbanceSpace ControlSpace))

@[simp] theorem closedLoopExogenousOp_apply (u_e : DisturbanceSpace × ControlSpace) :
    closedLoopExogenousOp B B_d ctrl u_e =
      toLp 2 (B_d u_e.1 + B (ctrl.feedthroughOp u_e.2), -(ctrl.inputOp u_e.2)) := by rfl

section CompletePlant
variable [CompleteSpace X]

/-- Strongly continuous closed-loop semigroup `T_e(t)` generated by `closedLoopGenerator`. -/
def closedLoopSemigroup : StronglyContinuousSemigroup (ExtendedSpace X Z) :=
  perturbSemigroup (S_plant.prodL2 ctrl.semigroup) (closedLoopCouplingCLM B C ctrl)

@[simp] theorem closedLoopSemigroup_generator :
    (closedLoopSemigroup S_plant B C ctrl).generator = closedLoopGenerator S_plant B C ctrl :=
  perturbSemigroup_generator (S_plant.prodL2 ctrl.semigroup) (closedLoopCouplingCLM B C ctrl)

/-- Closed-loop mild state trajectory `x_e(t)` starting at `x_e0` under `(w_d, y_ref)`. -/
def closedLoopTrajectory (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
    (y_ref : ℝ → ControlSpace) (t : ℝ) : ExtendedSpace X Z :=
  (closedLoopSemigroup S_plant B C ctrl).duhamel
    (fun s ↦ closedLoopExogenousOp B B_d ctrl (w_d s, y_ref s)) x_e0 t

theorem closedLoopTrajectory_def (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
    (y_ref : ℝ → ControlSpace) (t : ℝ) :
    closedLoopTrajectory S_plant B B_d C ctrl x_e0 w_d y_ref t =
      (closedLoopSemigroup S_plant B C ctrl).duhamel
        (fun s ↦ closedLoopExogenousOp B B_d ctrl (w_d s, y_ref s)) x_e0 t := by rfl

/-- Plant output `y(t) = C x(t)` along the closed-loop mild trajectory. -/
def closedLoopOutput (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
    (y_ref : ℝ → ControlSpace) (t : ℝ) : ControlSpace :=
  C (closedLoopTrajectory S_plant B B_d C ctrl x_e0 w_d y_ref t).fst

/-- Regulation error `e(t) = y(t) - y_ref(t)` along the closed-loop mild trajectory. -/
def closedLoopError (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
    (y_ref : ℝ → ControlSpace) (t : ℝ) : ControlSpace :=
  closedLoopOutput S_plant B B_d C ctrl x_e0 w_d y_ref t - y_ref t

@[simp] theorem closedLoopError_apply (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
    (y_ref : ℝ → ControlSpace) (t : ℝ) :
    closedLoopError S_plant B B_d C ctrl x_e0 w_d y_ref t =
      C (closedLoopTrajectory S_plant B B_d C ctrl x_e0 w_d y_ref t).fst - y_ref t := by rfl

end CompletePlant
end ClosedLoop

/-! ### 3. Internal-Model Condition and Exponential Output Regulation -/

/-- Internal-model blocking property of `ctrl` for `sched`: at `ω = 0` and every signed harmonic
frequency `±ω_k`, the equation `(iω I - 𝒢₁) ζ = 𝒢₂ ê` forces `ê = 0`. -/
def FeedbackController.blocksExosystemError {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {q : ℕ} (ctrl : FeedbackController Z)
    (sched : FrequencySchedule q) : Prop :=
  ∀ ω : ℝ, (ω = 0 ∨ (∃ k : Fin q, ω = sched.freq k) ∨ (∃ k : Fin q, ω = -sched.freq k)) →
    ∀ (ζ : ctrl.semigroup.generator.complexifyL2.domain) (eHat : ℂ₂[ControlSpace]),
      ((ω : ℂ) * Complex.I) • (ζ : ℂ₂[Z]) - ctrl.semigroup.generator.complexifyL2 ζ =
        ctrl.inputOp.complexifyL2 eHat → eHat = 0

/-- Equivalence characterizing `FeedbackController.blocksExosystemError` for downstream callers. -/
theorem FeedbackController.blocksExosystemError_iff {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {q : ℕ} (ctrl : FeedbackController Z)
    (sched : FrequencySchedule q) :
    ctrl.blocksExosystemError sched ↔
      ∀ ω : ℝ, (ω = 0 ∨ (∃ k : Fin q, ω = sched.freq k) ∨ (∃ k : Fin q, ω = -sched.freq k)) →
        ∀ (ζ : ctrl.semigroup.generator.complexifyL2.domain) (eHat : ℂ₂[ControlSpace]),
          ((ω : ℂ) * Complex.I) • (ζ : ℂ₂[Z]) - ctrl.semigroup.generator.complexifyL2 ζ =
            ctrl.inputOp.complexifyL2 eHat → eHat = 0 := by rfl

private lemma imag_mem_resolventSet_complexifyL2_of_stable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : StronglyContinuousSemigroup E}
    (hS : S.IsUniformlyExponentiallyStable) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ S.generator.complexifyL2.resolventSet := by
  have hSc := S.isUniformlyExponentiallyStable_complexifyL2_iff.mpr hS
  rw [← S.complexGenerator_complexifyL2]
  exact hSc.mem_resolventSet_complexGenerator_of_re_nonneg
    S.isComplexLinear_complexifyL2 (by simp)

private lemma isInhomogeneousClassicalSolution_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →ₗ.[ℝ] E) (s : Finset ι) (f : ι → ℝ → E) (u : ι → ℝ → E)
    (h : ∀ i ∈ s, IsInhomogeneousClassicalSolution A (f i) (u i 0) (u i)) :
    IsInhomogeneousClassicalSolution A (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, u i 0)
      (fun t ↦ ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isInhomogeneousClassicalSolution_iff.mpr ⟨rfl, fun _ ↦ 0, continuousOn_const, fun t _ ↦
      ⟨A.domain.zero_mem, (hasDerivAt_const t (0 : E)).hasDerivWithinAt,
        by change (0 : E) = A 0 + 0; simp⟩⟩
  | @insert j s hj ih =>
    have hsum := (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hj]
    exact hsum.congr (fun t _ ↦ by simp [Finset.sum_insert hj])
      (fun t _ ↦ by simp [Finset.sum_insert hj])

section InternalModelTracking
variable {X : Type u} {Z : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] {q : ℕ}

private lemma exists_steady_harmonic {sched : FrequencySchedule q}
    {S_plant : StronglyContinuousSemigroup X} {B : ControlSpace →L[ℝ] X}
    {B_d : DisturbanceSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} {ctrl : FeedbackController Z}
    (hIM : ctrl.blocksExosystemError sched)
    (hStab : (closedLoopSemigroup S_plant B C ctrl).IsUniformlyExponentiallyStable)
    (ω : ℝ) (hω : ω = 0 ∨ (∃ k : Fin q, ω = sched.freq k))
    (c d : DisturbanceSpace) (a b : ControlSpace) :
    ∃ u : ℝ → ExtendedSpace X Z,
      IsInhomogeneousClassicalSolution (closedLoopGenerator S_plant B C ctrl)
        (fun t ↦ closedLoopExogenousOp B B_d ctrl
          (Real.cos (ω * t) • c + Real.sin (ω * t) • d,
           Real.cos (ω * t) • a + Real.sin (ω * t) • b)) (u 0) u ∧
      ∀ t : ℝ, C (u t).fst = Real.cos (ω * t) • a + Real.sin (ω * t) • b := by
  let A_e := closedLoopGenerator S_plant B C ctrl; let B_e := closedLoopExogenousOp B B_d ctrl
  have hlam : ((ω : ℂ) * Complex.I) ∈ A_e.complexifyL2.resolventSet := by
    dsimp only [A_e]; rw [← closedLoopSemigroup_generator S_plant B C ctrl]
    exact imag_mem_resolventSet_complexifyL2_of_stable hStab ω
  let fC : ℂ₂[ExtendedSpace X Z] := toLp 2 ⟨B_e (c, a), B_e (-d, -b)⟩
  let ξ := A_e.complexifyL2.resolvent ((ω : ℂ) * Complex.I) fC
  obtain ⟨hre_dom, him_dom⟩ :=
    (LinearPMap.mem_complexifyL2_domain A_e ξ).mp (LinearPMap.resolvent_mem_domain hlam fC)
  have hres_eq := LinearPMap.smul_sub_apply_resolvent hlam fC
  have hre_eq : -ω • ξ.ofLp.im - A_e ⟨ξ.ofLp.re, hre_dom⟩ = B_e (c, a) := by
    simpa [LinearPMap.complexifyL2_apply_re, Complexification.smul_re, fC, ξ] using
      congrArg (·.ofLp.re) hres_eq
  have him_eq : ω • ξ.ofLp.re - A_e ⟨ξ.ofLp.im, him_dom⟩ = B_e (-d, -b) := by
    simpa [LinearPMap.complexifyL2_apply_im, Complexification.smul_im, fC, ξ] using
      congrArg (·.ofLp.im) hres_eq
  have hA_re_add : A_e ⟨ξ.ofLp.re, hre_dom⟩ + B_e (c, a) = -ω • ξ.ofLp.im :=
    (add_comm _ _).trans (sub_eq_iff_eq_add.mp hre_eq).symm
  have hA_im_sub : A_e ⟨ξ.ofLp.im, him_dom⟩ - B_e (d, b) = ω • ξ.ofLp.re := by
    rw [show B_e (-d, -b) = -B_e (d, b) by simpa [Prod.neg_mk] using B_e.map_neg (d, b),
      ← sub_eq_zero] at him_eq
    exact sub_eq_zero.mp (by convert neg_eq_zero.mpr him_eq using 1; abel)
  obtain ⟨_, hre_Z⟩ := (mem_closedLoopGenerator_domain_iff _ _ _ _ ξ.ofLp.re).mp hre_dom
  obtain ⟨_, him_Z⟩ := (mem_closedLoopGenerator_domain_iff _ _ _ _ ξ.ofLp.im).mp him_dom
  let ζ : ctrl.semigroup.generator.complexifyL2.domain :=
    ⟨toLp 2 ⟨ξ.ofLp.re.snd, ξ.ofLp.im.snd⟩,
      (LinearPMap.mem_complexifyL2_domain _ _).mpr ⟨hre_Z, him_Z⟩⟩
  let eHat : ℂ₂[ControlSpace] := toLp 2 ⟨C ξ.ofLp.re.fst - a, C ξ.ofLp.im.fst + b⟩
  have hZ_eq : ((ω : ℂ) * Complex.I) • (ζ : ℂ₂[Z]) - ctrl.semigroup.generator.complexifyL2 ζ =
      ctrl.inputOp.complexifyL2 eHat := by
    have hs_re := congrArg WithLp.snd hre_eq; have hs_im := congrArg WithLp.snd him_eq
    dsimp only [A_e, B_e] at hs_re hs_im
    rw [WithLp.sub_snd, closedLoopGenerator_apply, closedLoopExogenousOp_apply] at hs_re hs_im
    dsimp only [WithLp.toLp_snd, WithLp.smul_snd, WithLp.neg_snd] at hs_re hs_im
    refine ofLp_injective 2 (Complexification.ext ?_ ?_)
    · simp only [WithLp.ofLp_sub, Complexification.sub_re, LinearPMap.complexifyL2_apply_re,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        WithLp.ofLp_smul, Complexification.smul_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_smul,
        zero_sub, Complex.mul_im, add_zero, ζ, eHat, map_sub]
      rw [neg_smul] at hs_re
      exact sub_eq_iff_eq_add.mpr (by convert sub_eq_iff_eq_add.mp hs_re using 1; abel)
    · simp only [WithLp.ofLp_sub, Complexification.sub_im, LinearPMap.complexifyL2_apply_im,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
        WithLp.ofLp_smul, Complexification.smul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.mul_im,
        add_zero, zero_smul, ζ, eHat, map_add]
      rw [map_neg, neg_neg] at hs_im
      exact sub_eq_iff_eq_add.mpr (by convert sub_eq_iff_eq_add.mp hs_im using 1; abel)
  have heHat0 : eHat = 0 := hIM ω (hω.imp_right Or.inl) ζ eHat hZ_eq
  have hC_re : C ξ.ofLp.re.fst = a :=
    sub_eq_zero.mp (by simpa [eHat] using congrArg (·.ofLp.re) heHat0)
  have hC_im : C ξ.ofLp.im.fst = -b :=
    eq_neg_of_add_eq_zero_left (by simpa [eHat] using congrArg (·.ofLp.im) heHat0)
  let u : ℝ → ExtendedSpace X Z := fun t ↦ Real.cos (ω * t) • ξ.ofLp.re -
    Real.sin (ω * t) • ξ.ofLp.im
  let u' : ℝ → ExtendedSpace X Z := fun t ↦ (-ω * Real.sin (ω * t)) • ξ.ofLp.re -
    (ω * Real.cos (ω * t)) • ξ.ofLp.im
  refine ⟨u, isInhomogeneousClassicalSolution_iff.mpr ⟨rfl, u', by fun_prop, fun t _ ↦ ?_⟩,
    fun t ↦ ?_⟩
  · have hu_dom : u t ∈ A_e.domain :=
      A_e.domain.sub_mem (A_e.domain.smul_mem _ hre_dom) (A_e.domain.smul_mem _ him_dom)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id' t).const_mul ω).cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ω).sin
    have hAe_u : A_e ⟨u t, hu_dom⟩ = Real.cos (ω * t) • A_e ⟨ξ.ofLp.re, hre_dom⟩ -
        Real.sin (ω * t) • A_e ⟨ξ.ofLp.im, him_dom⟩ := by
      change A_e (Real.cos (ω * t) • ⟨ξ.ofLp.re, hre_dom⟩ -
        Real.sin (ω * t) • ⟨ξ.ofLp.im, him_dom⟩) = _
      rw [LinearPMap.map_sub, LinearPMap.map_smul, LinearPMap.map_smul]
    have hBe_t : B_e (Real.cos (ω * t) • c + Real.sin (ω * t) • d,
        Real.cos (ω * t) • a + Real.sin (ω * t) • b) =
        Real.cos (ω * t) • B_e (c, a) + Real.sin (ω * t) • B_e (d, b) := by
      rw [show (Real.cos (ω * t) • c + Real.sin (ω * t) • d,
          Real.cos (ω * t) • a + Real.sin (ω * t) • b) =
          Real.cos (ω * t) • (c, a) + Real.sin (ω * t) • (d, b) from rfl,
        map_add, map_smul, map_smul]
    refine ⟨hu_dom, ((hcos.smul_const ξ.ofLp.re).sub (hsin.smul_const ξ.ofLp.im)).hasDerivWithinAt,
      ?_⟩
    have hgrp : Real.cos (ω * t) • A_e ⟨ξ.ofLp.re, hre_dom⟩ -
        Real.sin (ω * t) • A_e ⟨ξ.ofLp.im, him_dom⟩ +
        (Real.cos (ω * t) • B_e (c, a) + Real.sin (ω * t) • B_e (d, b)) =
      Real.cos (ω * t) • (A_e ⟨ξ.ofLp.re, hre_dom⟩ + B_e (c, a)) -
        Real.sin (ω * t) • (A_e ⟨ξ.ofLp.im, him_dom⟩ - B_e (d, b)) := by
      rw [smul_add, smul_sub]; abel
    rw [hAe_u, hBe_t, hgrp, hA_re_add, hA_im_sub, smul_smul, smul_smul]
    dsimp only [u']; rw [mul_comm (Real.cos (ω * t)) (-ω), mul_comm (Real.sin (ω * t)) ω]
    simp [neg_mul, neg_smul]; abel
  · change C (Real.cos (ω * t) • ξ.ofLp.re.fst - Real.sin (ω * t) • ξ.ofLp.im.fst) = _
    rw [map_sub, map_smul, map_smul, hC_re, hC_im, smul_neg, sub_neg_eq_add]

/-- **Internal-model exponential tracking with explicit decay rate**: if `ctrl` blocks exosystem
errors on `sched` and `closedLoopSemigroup` has growth bound `(-ε, M)` with `0 < ε` and `α₁ < ε`,
then `e^{α₁ t} ‖e(t)‖ → 0` as `t → ∞` for all initial states, references, and disturbances. -/
theorem exponential_tracking_of_hasGrowthBound {sched : FrequencySchedule q}
    {S_plant : StronglyContinuousSemigroup X} {B : ControlSpace →L[ℝ] X}
    {B_d : DisturbanceSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} {ctrl : FeedbackController Z}
    (hIM : ctrl.blocksExosystemError sched) {ε M α₁ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < ε)
    (hb : (closedLoopSemigroup S_plant B C ctrl).HasGrowthBound (-ε) M)
    (x_e0 : ExtendedSpace X Z) {w_d : ℝ → DisturbanceSpace} {y_ref : ℝ → ControlSpace}
    (hw : IsDisturbanceSignal sched w_d) (hy : IsReferenceSignal sched y_ref) :
    Tendsto (fun t : ℝ ↦ Real.exp (α₁ * t) *
      ‖closedLoopError S_plant B B_d C ctrl x_e0 w_d y_ref t‖) atTop (𝓝 0) := by
  let T_e := closedLoopSemigroup S_plant B C ctrl; let B_e := closedLoopExogenousOp B B_d ctrl
  have hStab : T_e.IsUniformlyExponentiallyStable :=
    (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff T_e).mpr ⟨ε, hε, M, hb⟩
  obtain ⟨c₀, c, d, hw_eq⟩ := hw; obtain ⟨a₀, a, b, hy_eq⟩ := hy
  obtain ⟨u₀, hu₀_sol, hu₀_out⟩ :=
    exists_steady_harmonic (B_d := B_d) hIM hStab 0 (Or.inl rfl) c₀ 0 a₀ 0
  choose u_k hu_k_sol hu_k_out using fun k : Fin q ↦ exists_steady_harmonic (B_d := B_d) hIM hStab
    (sched.freq k) (Or.inr ⟨k, rfl⟩) (c k) (d k) (a k) (b k)
  let f : ℝ → ExtendedSpace X Z := fun s ↦ B_e (w_d s, y_ref s)
  let u_ss : ℝ → ExtendedSpace X Z := fun t ↦ u₀ t + ∑ k : Fin q, u_k k t
  have hf_cont : Continuous f := B_e.continuous.comp
    ((by rw [funext hw_eq]; fun_prop : Continuous w_d).prodMk (by rw [funext hy_eq]; fun_prop))
  have hu_sum := hu₀_sol.add (isInhomogeneousClassicalSolution_finset_sum
    (closedLoopGenerator S_plant B C ctrl) Finset.univ _ u_k fun k _ ↦ hu_k_sol k)
  have hu_ss_sol : IsInhomogeneousClassicalSolution T_e.generator f (u_ss 0) u_ss := by
    dsimp only [T_e]; rw [closedLoopSemigroup_generator]
    refine hu_sum.congr (fun t _ ↦ ?_) (fun _ _ ↦ rfl)
    dsimp only [Pi.add_apply, f, B_e]
    rw [hw_eq t, hy_eq t, show (c₀ + ∑ k, (Real.cos (sched.freq k * t) • c k +
          Real.sin (sched.freq k * t) • d k), a₀ + ∑ k, (Real.cos (sched.freq k * t) • a k +
          Real.sin (sched.freq k * t) • b k)) = (c₀, a₀) + ∑ k,
        (Real.cos (sched.freq k * t) • c k + Real.sin (sched.freq k * t) • d k,
         Real.cos (sched.freq k * t) • a k + Real.sin (sched.freq k * t) • b k) from
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]), map_add, map_sum]
    simp
  have hu_ss_out (t : ℝ) : C (u_ss t).fst = y_ref t := by
    have hfst : (u_ss t).fst = (u₀ t).fst + ∑ k : Fin q, (u_k k t).fst := by
      change l2Fst X Z (u₀ t + ∑ k : Fin q, u_k k t) = _; rw [map_add, map_sum]; rfl
    rw [hfst, map_add, map_sum, hu₀_out t]
    simp [hu_k_out, hy_eq t]
  have herr_eq (t : ℝ) (ht : 0 ≤ t) :
      closedLoopError S_plant B B_d C ctrl x_e0 w_d y_ref t =
        C (T_e.realOperator t (x_e0 - u_ss 0)).fst := by
    have hdiff : closedLoopTrajectory S_plant B B_d C ctrl x_e0 w_d y_ref t - u_ss t =
        T_e.realOperator t (x_e0 - u_ss 0) := by
      rw [closedLoopTrajectory_def, hu_ss_sol.eq_duhamel hf_cont.continuousOn ht,
        ← T_e.duhamel_sub hf_cont.continuousOn hf_cont.continuousOn x_e0 (u_ss 0) t,
        sub_self, T_e.duhamel_zero_forcing]
    rw [closedLoopError_apply, ← hu_ss_out t]
    exact (C.map_sub _ _).symm.trans (congrArg C (congrArg WithLp.fst hdiff))
  let K_const : ℝ := ‖C‖ * M * ‖x_e0 - u_ss 0‖
  have hlim_rhs : Tendsto (fun t : ℝ ↦ K_const * Real.exp ((α₁ - ε) * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hα₁))).const_mul K_const
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [herr_eq t ht]
  have h1 : ‖C (T_e.realOperator t (x_e0 - u_ss 0)).fst‖ ≤
      ‖C‖ * (M * Real.exp (-ε * t) * ‖x_e0 - u_ss 0‖) :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le_l2 _).trans
      ((T_e.realOperator t).le_opNorm (x_e0 - u_ss 0) |>.trans
        (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg _)))) (norm_nonneg C))
  calc Real.exp (α₁ * t) * ‖C (T_e.realOperator t (x_e0 - u_ss 0)).fst‖
      ≤ Real.exp (α₁ * t) * (‖C‖ * (M * Real.exp (-ε * t) * ‖x_e0 - u_ss 0‖)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = K_const * Real.exp ((α₁ - ε) * t) := by
        dsimp [K_const]; rw [show α₁ - ε = α₁ + -ε from rfl, add_mul, Real.exp_add]; ring

/-- **Internal-model exponential tracking theorem**: if `ctrl` blocks exosystem errors on `sched`
and `closedLoopSemigroup` is uniformly exponentially stable, there exists `α₁ > 0` such that
`e^{α₁ t} ‖e(t)‖ → 0` as `t → ∞` for all initial states, references, and disturbances. -/
theorem exponential_tracking_of_blocksExosystemError {sched : FrequencySchedule q}
    {S_plant : StronglyContinuousSemigroup X} {B : ControlSpace →L[ℝ] X}
    (B_d : DisturbanceSpace →L[ℝ] X) {C : X →L[ℝ] ControlSpace} {ctrl : FeedbackController Z}
    (hIM : ctrl.blocksExosystemError sched)
    (hStab : (closedLoopSemigroup S_plant B C ctrl).IsUniformlyExponentiallyStable) :
    ∃ α₁ > 0, ∀ (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
      (y_ref : ℝ → ControlSpace), IsDisturbanceSignal sched w_d → IsReferenceSignal sched y_ref →
        Tendsto (fun t : ℝ ↦ Real.exp (α₁ * t) *
          ‖closedLoopError S_plant B B_d C ctrl x_e0 w_d y_ref t‖) atTop (𝓝 0) := by
  obtain ⟨ε, hε, M, hb⟩ :=
    (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff _).mp hStab
  exact ⟨ε / 2, half_pos hε, fun x_e0 _ _ hw hy ↦
    exponential_tracking_of_hasGrowthBound hIM hε (half_lt_self hε) hb x_e0 hw hy⟩

/-- Complete statement of **the Robust Output Regulation Problem** for `(S_plant, B, B_d, C)` and
frequency schedule `sched`: closed-loop exponential stability, exponential regulation error decay,
and robustness under arbitrary plant perturbations preserving closed-loop stability. -/
def SolvesRobustOutputRegulation (sched : FrequencySchedule q)
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (B_d : DisturbanceSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace) (ctrl : FeedbackController Z) :
    Prop :=
  (closedLoopSemigroup S_plant B C ctrl).IsUniformlyExponentiallyStable ∧
    (∃ α₁ > 0, ∀ (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
      (y_ref : ℝ → ControlSpace), IsDisturbanceSignal sched w_d → IsReferenceSignal sched y_ref →
        Tendsto (fun t : ℝ ↦ Real.exp (α₁ * t) *
          ‖closedLoopError S_plant B B_d C ctrl x_e0 w_d y_ref t‖) atTop (𝓝 0)) ∧
    (∀ {X_tilde : Type u} [NormedAddCommGroup X_tilde] [InnerProductSpace ℝ X_tilde]
      [CompleteSpace X_tilde] (S_tilde : StronglyContinuousSemigroup X_tilde)
      (B_tilde : ControlSpace →L[ℝ] X_tilde) (B_d_tilde : DisturbanceSpace →L[ℝ] X_tilde)
      (C_tilde : X_tilde →L[ℝ] ControlSpace),
      (closedLoopSemigroup S_tilde B_tilde C_tilde ctrl).IsUniformlyExponentiallyStable →
      ∃ α_tilde > 0, ∀ (x_e0 : ExtendedSpace X_tilde Z) (w_d : ℝ → DisturbanceSpace)
        (y_ref : ℝ → ControlSpace), IsDisturbanceSignal sched w_d →
          IsReferenceSignal sched y_ref →
          Tendsto (fun t : ℝ ↦ Real.exp (α_tilde * t) *
            ‖closedLoopError S_tilde B_tilde B_d_tilde C_tilde ctrl x_e0 w_d y_ref t‖)
            atTop (𝓝 0))

theorem solvesRobustOutputRegulation_iff {sched : FrequencySchedule q}
    {S_plant : StronglyContinuousSemigroup X} {B : ControlSpace →L[ℝ] X}
    {B_d : DisturbanceSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} {ctrl : FeedbackController Z} :
    SolvesRobustOutputRegulation sched S_plant B B_d C ctrl ↔
      (closedLoopSemigroup S_plant B C ctrl).IsUniformlyExponentiallyStable ∧
        (∃ α₁ > 0, ∀ (x_e0 : ExtendedSpace X Z) (w_d : ℝ → DisturbanceSpace)
          (y_ref : ℝ → ControlSpace),
          IsDisturbanceSignal sched w_d → IsReferenceSignal sched y_ref →
            Tendsto (fun t : ℝ ↦ Real.exp (α₁ * t) *
              ‖closedLoopError S_plant B B_d C ctrl x_e0 w_d y_ref t‖) atTop (𝓝 0)) ∧
        (∀ {X_tilde : Type u} [NormedAddCommGroup X_tilde] [InnerProductSpace ℝ X_tilde]
          [CompleteSpace X_tilde] (S_tilde : StronglyContinuousSemigroup X_tilde)
          (B_tilde : ControlSpace →L[ℝ] X_tilde) (B_d_tilde : DisturbanceSpace →L[ℝ] X_tilde)
          (C_tilde : X_tilde →L[ℝ] ControlSpace),
          (closedLoopSemigroup S_tilde B_tilde C_tilde ctrl).IsUniformlyExponentiallyStable →
          ∃ α_tilde > 0, ∀ (x_e0 : ExtendedSpace X_tilde Z) (w_d : ℝ → DisturbanceSpace)
            (y_ref : ℝ → ControlSpace), IsDisturbanceSignal sched w_d →
              IsReferenceSignal sched y_ref →
              Tendsto (fun t : ℝ ↦ Real.exp (α_tilde * t) *
                ‖closedLoopError S_tilde B_tilde B_d_tilde C_tilde ctrl x_e0 w_d y_ref t‖)
                atTop (𝓝 0)) := by rfl

/-- Any controller satisfying `blocksExosystemError sched` and stabilizing the nominal closed-loop
semigroup solves the robust output regulation problem. -/
theorem solvesRobustOutputRegulation_of_blocksExosystemError {sched : FrequencySchedule q}
    {S_plant : StronglyContinuousSemigroup X} {B : ControlSpace →L[ℝ] X}
    (B_d : DisturbanceSpace →L[ℝ] X) {C : X →L[ℝ] ControlSpace} {ctrl : FeedbackController Z}
    (hIM : ctrl.blocksExosystemError sched)
    (hStab : (closedLoopSemigroup S_plant B C ctrl).IsUniformlyExponentiallyStable) :
    SolvesRobustOutputRegulation sched S_plant B B_d C ctrl :=
  ⟨hStab, exponential_tracking_of_blocksExosystemError B_d hIM hStab, fun _ _ B_d_tilde _ hStab' ↦
    exponential_tracking_of_blocksExosystemError B_d_tilde hIM hStab'⟩

end InternalModelTracking

/-! ### 4. Passive Internal-Model Controller -/

private lemma ofBounded_generator_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E)
    (x : (StronglyContinuousSemigroup.ofBounded A).generator.domain) :
    (StronglyContinuousSemigroup.ofBounded A).generator x = A (x : E) :=
  (LinearPMap.ext_iff.mp (StronglyContinuousSemigroup.ofBounded_generator A)).2
    (hf := x.2) (hg := trivial)

private lemma ofBounded_generator_complexifyL2_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (z : (StronglyContinuousSemigroup.ofBounded A).generator.complexifyL2.domain) :
    (StronglyContinuousSemigroup.ofBounded A).generator.complexifyL2 z =
      A.complexifyL2 (z : ℂ₂[E]) := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_im,
      ofBounded_generator_apply_eq, ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma isUniformlyExponentiallyStable_of_dissipative_and_highFreq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (hD : IsDissipative T.generator)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ T.generator.complexifyL2.resolventSet)
    (hhigh : ∃ Ω K : ℝ, ∀ ω : ℝ, Ω ≤ |ω| →
      ‖T.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K) :
    T.IsUniformlyExponentiallyStable := by
  have hMD := hD.isMDissipative (lt_max_of_lt_left zero_lt_one)
    (T.smul_sub_generator_surjective T.canonicalGrowthBound
      (lt_of_lt_of_le (lt_add_one T.canonicalGrowthOmega) (le_max_right 1 _)))
  let Tc := hMD.yosidaLimitSemigroup (T.generator_domain ▸ T.dense_domain)
  have hTc : Tc.toStronglyContinuousSemigroup = T :=
    StronglyContinuousSemigroup.eq_of_generator_eq (hMD.yosidaLimitSemigroup_generator _)
  rw [← hTc,
    OperatorSemigroup.contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag]
  rw [hTc]; obtain ⟨Ω, K, hK⟩ := hhigh; let R := max Ω 0
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((LinearPMap.analyticOnNhd_resolvent T.generator.complexifyL2).continuousOn.comp
      (f := fun ω : ℝ ↦ (ω : ℂ) * Complex.I) (by fun_prop) fun ω _ ↦ hmem ω).norm
        (s := Icc (-R) R))
  refine ⟨hmem, max C₀ K, fun ω ↦ ?_⟩
  by_cases hω : |ω| ≤ R
  · exact (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm).trans
      ((hC₀ ω (abs_le.mp hω)).trans (le_max_left _ _))
  · exact (hK ω ((le_max_left Ω 0).trans (le_of_lt (not_le.mp hω)))).trans (le_max_right _ _)

private def clmEquivOfInjective {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : ℂ₂[V] →L[ℂ] ℂ₂[V]) (hf : Function.Injective f) :
    ℂ₂[V] ≃L[ℂ] ℂ₂[V] := by
  have : Module.Finite ℝ ℂ₂[V] :=
    Module.Finite.equiv (WithLp.complexificationEquivProd V).symm.toLinearEquiv
  have : FiniteDimensional ℂ ℂ₂[V] := Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[V]
  exact (LinearEquiv.ofBijective f.toLinearMap
    ⟨hf, LinearMap.injective_iff_surjective.mp hf⟩).toContinuousLinearEquiv

private lemma norm_clmEquivOfInjective_symm_le_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω C_B : ℝ} (B : ℂ₂[V] →L[ℂ] ℂ₂[V])
    (hB : ‖B‖ ≤ C_B) (hω : C_B + 1 ≤ |ω|)
    (hinj : Function.Injective (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B)) :
    ‖(clmEquivOfInjective _ hinj).symm.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  let e := clmEquivOfInjective _ hinj; let z := e.symm y
  have hz_eq : (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B) z = y :=
    e.apply_symm_apply y
  have h1 : |ω| * ‖z‖ ≤ ‖y‖ + C_B * ‖z‖ := by
    calc |ω| * ‖z‖ = ‖(((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B) z + B z‖ := by
          rw [show (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[V] - B) z + B z =
            ((ω : ℂ) * Complex.I) • z by simp]; simp [norm_smul]
      _ ≤ ‖y‖ + ‖B z‖ := by rw [← hz_eq]; exact norm_add_le _ _
      _ ≤ ‖y‖ + C_B * ‖z‖ := add_le_add le_rfl
          ((B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg z)))
  have h2 : 1 * ‖z‖ ≤ (|ω| - C_B) * ‖z‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  change ‖z‖ ≤ 1 * ‖y‖; linarith

private lemma complexifyL2_neg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) :
    (-T).complexifyL2 = -T.complexifyL2 := by
  ext z; refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma re_inner_imag_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω : ℝ) (w : ℂ₂[E]) : (⟪((ω : ℂ) * Complex.I) • w, w⟫_ℂ).re = 0 := by
  rw [WithLp.complexification_re_inner]
  have hre : (((ω : ℂ) * Complex.I) • w).ofLp.re = -ω • w.ofLp.im := by
    simp [Complexification.smul_re]
  have him : (((ω : ℂ) * Complex.I) • w).ofLp.im = ω • w.ofLp.re := by
    simp [Complexification.smul_im]
  rw [hre, him, real_inner_smul_left, real_inner_smul_left, real_inner_comm w.ofLp.re]; ring

private def blkFstC (X Z : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] : ℂ₂[ExtendedSpace X Z] →L[ℂ] ℂ₂[X] :=
  (l2Fst X Z).complexifyL2
private def blkSndC (X Z : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] : ℂ₂[ExtendedSpace X Z] →L[ℂ] ℂ₂[Z] :=
  (l2Snd X Z).complexifyL2
private def blkInlC (X Z : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] : ℂ₂[X] →L[ℂ] ℂ₂[ExtendedSpace X Z] :=
  (l2Pair (ContinuousLinearMap.id ℝ X) (0 : X →L[ℝ] Z)).complexifyL2
private def blkInrC (X Z : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] : ℂ₂[Z] →L[ℂ] ℂ₂[ExtendedSpace X Z] :=
  (l2Pair (0 : Z →L[ℝ] X) (ContinuousLinearMap.id ℝ Z)).complexifyL2

section BlockComplexify
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

@[simp] private lemma blkFstC_inlC (x : ℂ₂[X]) : blkFstC X Z (blkInlC X Z x) = x := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [blkFstC, blkInlC, ContinuousLinearMap.ofLp_complexifyL2_apply]
@[simp] private lemma blkFstC_inrC (z : ℂ₂[Z]) : blkFstC X Z (blkInrC X Z z) = 0 := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [blkFstC, blkInrC, ContinuousLinearMap.ofLp_complexifyL2_apply]
@[simp] private lemma blkSndC_inlC (x : ℂ₂[X]) : blkSndC X Z (blkInlC X Z x) = 0 := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [blkSndC, blkInlC, ContinuousLinearMap.ofLp_complexifyL2_apply]
@[simp] private lemma blkSndC_inrC (z : ℂ₂[Z]) : blkSndC X Z (blkInrC X Z z) = z := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [blkSndC, blkInrC, ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma blkInlC_fstC_add_blkInrC_sndC (w : ℂ₂[ExtendedSpace X Z]) :
    blkInlC X Z (blkFstC X Z w) + blkInrC X Z (blkSndC X Z w) = w := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    (apply ofLp_injective 2; ext <;>
      simp [blkInlC, blkInrC, blkFstC, blkSndC, ContinuousLinearMap.ofLp_complexifyL2_apply])

private lemma closedLoop_complexifyL2_blocks [CompleteSpace Z]
    (S₀ : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    (ctrl : FeedbackController Z) (G₁ : Z →L[ℝ] Z)
    (hG₁ : ctrl.semigroup = StronglyContinuousSemigroup.ofBounded G₁) :
    (∀ w : ℂ₂[ExtendedSpace X Z], w ∈ (closedLoopGenerator S₀ B C ctrl).complexifyL2.domain ↔
      blkFstC X Z w ∈ S₀.generator.complexifyL2.domain) ∧
    (∀ (lam : ℂ) (w : (closedLoopGenerator S₀ B C ctrl).complexifyL2.domain)
      (hx : blkFstC X Z w.1 ∈ S₀.generator.complexifyL2.domain),
      lam • w.1 - (closedLoopGenerator S₀ B C ctrl).complexifyL2 w =
        blkInlC X Z (lam • blkFstC X Z w.1 - S₀.generator.complexifyL2 ⟨blkFstC X Z w.1, hx⟩ +
          B.complexifyL2 (ctrl.feedthroughOp.complexifyL2 (C.complexifyL2 (blkFstC X Z w.1)) -
            ctrl.gainOp.complexifyL2 (blkSndC X Z w.1))) +
        blkInrC X Z (lam • blkSndC X Z w.1 - G₁.complexifyL2 (blkSndC X Z w.1) -
          ctrl.inputOp.complexifyL2 (C.complexifyL2 (blkFstC X Z w.1)))) := by
  cases ctrl with | mk sem inp gain feed =>
  dsimp only at hG₁; subst hG₁
  have htop (z : Z) : z ∈ (StronglyContinuousSemigroup.ofBounded G₁).generator.domain := by
    rw [StronglyContinuousSemigroup.ofBounded_generator]; trivial
  refine ⟨fun w ↦ ?_, fun lam w hx ↦ ?_⟩
  · rw [LinearPMap.mem_complexifyL2_domain, LinearPMap.mem_complexifyL2_domain,
      mem_closedLoopGenerator_domain_iff, mem_closedLoopGenerator_domain_iff]
    simp only [blkFstC, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im, l2Fst_apply,
      htop, and_true]
  · refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
      (apply ofLp_injective 2; ext <;>
        simp [blkInlC, blkInrC, blkFstC, blkSndC, closedLoopGenerator_apply,
          ofBounded_generator_apply_eq, LinearPMap.complexifyL2_apply_re,
          LinearPMap.complexifyL2_apply_im, ContinuousLinearMap.ofLp_complexifyL2_apply] <;>
        abel)
end BlockComplexify

/-- Two-block harmonic oscillator state space `ℝ² × ℝ²` for a single nonzero frequency `±ω_k`. -/
abbrev HarmonicBlock : Type := WithLp 2 (ControlSpace × ControlSpace)

/-- Finite-dimensional Hilbert controller state space `ℝ² × ∏_{k=1}^q (ℝ² × ℝ²)` isomorphic to
`(ℝ²)^{2q+1}` for the passive internal-model controller. -/
abbrev PassiveCtrlSpace (q : ℕ) : Type :=
  WithLp 2 (ControlSpace × PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))

private def piLpProj {q : ℕ} (k : Fin q) :
    PiLp 2 (fun _ : Fin q ↦ HarmonicBlock) →L[ℝ] HarmonicBlock :=
  (ContinuousLinearMap.proj k).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap

private def piLpMk {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : ℕ}
    (f : Fin q → G →L[ℝ] HarmonicBlock) : G →L[ℝ] PiLp 2 (fun _ : Fin q ↦ HarmonicBlock) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f)

/-- Skew-adjoint block-diagonal internal-model generator `𝒢₁ = \mathrm{diag}(0, G₁, …, G_q)` on
`PassiveCtrlSpace q` with `G_k (u, v) = (ω_k v, -ω_k u)`. -/
def passiveG1 {q : ℕ} (sched : FrequencySchedule q) :
    PassiveCtrlSpace q →L[ℝ] PassiveCtrlSpace q :=
  l2Pair 0 (piLpMk fun k ↦ l2Pair
    (sched.freq k • (l2Snd ControlSpace ControlSpace).comp ((piLpProj k).comp (l2Snd _ _)))
    ((-sched.freq k) • (l2Fst ControlSpace ControlSpace).comp ((piLpProj k).comp (l2Snd _ _))))

/-- Input operator `𝒢₂ e = (-e, (-c₁ e, 0)_{k=1}^q)` of the passive internal-model controller. -/
def passiveG2 (q : ℕ) (c₁ : ℝ) : ControlSpace →L[ℝ] PassiveCtrlSpace q :=
  l2Pair (-ContinuousLinearMap.id ℝ ControlSpace)
    (piLpMk fun _ ↦ l2Pair ((-c₁) • ContinuousLinearMap.id ℝ ControlSpace) 0)

/-- Passive internal-model dynamic error feedback controller `(𝒢₁, 𝒢₂, -𝒢₂*, c₂ I)`. -/
def passiveController {q : ℕ} (sched : FrequencySchedule q) (c₁ c₂ : ℝ) :
    FeedbackController (PassiveCtrlSpace q) where
  semigroup := StronglyContinuousSemigroup.ofBounded (passiveG1 sched)
  inputOp := passiveG2 q c₁
  gainOp := -(passiveG2 q c₁).adjoint
  feedthroughOp := c₂ • ContinuousLinearMap.id ℝ ControlSpace

@[simp] theorem passiveG1_fst {q : ℕ} (sched : FrequencySchedule q) (z : PassiveCtrlSpace q) :
    (passiveG1 sched z).fst = 0 := by rfl
@[simp] theorem passiveG1_snd_apply {q : ℕ} (sched : FrequencySchedule q)
    (z : PassiveCtrlSpace q) (k : Fin q) : (passiveG1 sched z).snd.ofLp k =
      toLp 2 (sched.freq k • (z.snd.ofLp k).snd, (-sched.freq k) • (z.snd.ofLp k).fst) := by
  simp [passiveG1, piLpMk, piLpProj]
@[simp] theorem passiveG2_fst (q : ℕ) (c₁ : ℝ) (e : ControlSpace) :
    (passiveG2 q c₁ e).fst = -e := by rfl
@[simp] theorem passiveG2_snd_apply (q : ℕ) (c₁ : ℝ) (e : ControlSpace) (k : Fin q) :
    (passiveG2 q c₁ e).snd.ofLp k = toLp 2 ((-c₁) • e, 0) := by simp [passiveG2, piLpMk]
@[simp] theorem passiveController_feedthroughOp_apply {q : ℕ} (sched : FrequencySchedule q)
    (c₁ c₂ : ℝ) (e : ControlSpace) :
    (passiveController sched c₁ c₂).feedthroughOp e = c₂ • e := by rfl

private lemma passiveG1_inner_self {q : ℕ} (sched : FrequencySchedule q)
    (z : PassiveCtrlSpace q) : ⟪passiveG1 sched z, z⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply, show (passiveG1 sched z).ofLp.1 = 0 from rfl, inner_zero_left,
    zero_add, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change ⟪(passiveG1 sched z).snd.ofLp k, z.snd.ofLp k⟫_ℝ = 0
  rw [passiveG1_snd_apply, WithLp.prod_inner_apply]
  change ⟪sched.freq k • (z.snd.ofLp k).snd, (z.snd.ofLp k).fst⟫_ℝ +
    ⟪(-sched.freq k) • (z.snd.ofLp k).fst, (z.snd.ofLp k).snd⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm (z.snd.ofLp k).fst]; ring

private lemma passiveG2_adjoint_apply (q : ℕ) (c₁ : ℝ) (z : PassiveCtrlSpace q) :
    (passiveG2 q c₁).adjoint z = -z.fst - ∑ k : Fin q, c₁ • (z.snd.ofLp k).fst := by
  refine ext_inner_left ℝ fun e ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply,
    show (passiveG2 q c₁ e).ofLp.1 = -e from rfl, inner_neg_left,
    PiLp.inner_apply ((passiveG2 q c₁ e).ofLp.2) z.ofLp.2, inner_sub_right, inner_neg_right,
    inner_sum]
  have hk (k : Fin q) : ⟪(passiveG2 q c₁ e).ofLp.2.ofLp k, z.ofLp.2.ofLp k⟫_ℝ =
      -⟪e, c₁ • (z.snd.ofLp k).fst⟫_ℝ := by
    change ⟪(passiveG2 q c₁ e).snd.ofLp k, z.snd.ofLp k⟫_ℝ = _
    rw [passiveG2_snd_apply, WithLp.prod_inner_apply]
    change ⟪(-c₁) • e, (z.snd.ofLp k).fst⟫_ℝ + ⟪(0 : ControlSpace), (z.snd.ofLp k).snd⟫_ℝ = _
    rw [inner_zero_left, add_zero, real_inner_smul_left, real_inner_smul_right]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_neg_distrib]
  change -⟪e, z.fst⟫_ℝ - _ = _; ring

@[simp] theorem passiveController_gainOp_apply {q : ℕ} (sched : FrequencySchedule q) (c₁ c₂ : ℝ)
    (z : PassiveCtrlSpace q) :
    (passiveController sched c₁ c₂).gainOp z = z.fst + ∑ k : Fin q, c₁ • (z.snd.ofLp k).fst := by
  change -((passiveG2 q c₁).adjoint z) = _; rw [passiveG2_adjoint_apply]; abel

private lemma passiveG1_blocks {q : ℕ} {sched : FrequencySchedule q} {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {ω : ℝ} (hω : ω = 0 ∨ (∃ k : Fin q, ω = sched.freq k) ∨ (∃ k : Fin q, ω = -sched.freq k))
    (z : ℂ₂[PassiveCtrlSpace q]) (eHat : ℂ₂[ControlSpace])
    (heq : ((ω : ℂ) * Complex.I) • z - (passiveG1 sched).complexifyL2 z =
      (passiveG2 q c₁).complexifyL2 eHat) : eHat = 0 := by
  have hre : -ω • z.ofLp.im - passiveG1 sched z.ofLp.re = passiveG2 q c₁ eHat.ofLp.re := by
    simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, Complexification.smul_re] using
      congrArg (·.ofLp.re) heq
  have him : ω • z.ofLp.re - passiveG1 sched z.ofLp.im = passiveG2 q c₁ eHat.ofLp.im := by
    simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, Complexification.smul_im] using
      congrArg (·.ofLp.im) heq
  rcases hω with rfl | hnz
  · exact ofLp_injective 2 (Complexification.ext
      (neg_eq_zero.mp (by simpa using (congrArg WithLp.fst hre).symm))
      (neg_eq_zero.mp (by simpa using (congrArg WithLp.fst him).symm)))
  · have ⟨j, hj_sq⟩ : ∃ j : Fin q, ω ^ 2 = (sched.freq j) ^ 2 := by
      rcases hnz with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact ⟨j, by ring⟩
    let ωj := sched.freq j; have hmul_ne : ωj * c₁ ≠ 0 := mul_ne_zero (sched.freq_ne_zero j) hc₁
    have hstep (a b : PassiveCtrlSpace q) (e e' : ControlSpace) (s : ℝ) (hs : s ^ 2 = ωj ^ 2)
        (ha : s • a - passiveG1 sched b = passiveG2 q c₁ e)
        (hb : -s • b - passiveG1 sched a = passiveG2 q c₁ e') : e = 0 := by
      have h1 : s • (a.snd.ofLp j).fst - ωj • (b.snd.ofLp j).snd = (-c₁) • e := by
        simpa [ωj] using congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).fst) ha
      have h2 : (-s) • (b.snd.ofLp j).snd + ωj • (a.snd.ofLp j).fst = 0 := by
        simpa [ωj, neg_smul, sub_neg_eq_add] using
          congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).snd) hb
      have hu : ωj • (a.snd.ofLp j).fst = s • (b.snd.ofLp j).snd :=
        eq_of_sub_eq_zero (by convert h2 using 1; simp [neg_smul]; abel)
      have hc := congrArg (ωj • ·) h1
      rw [smul_sub, smul_comm ωj s, hu, smul_smul, smul_smul, ← sub_smul, ← sq, ← sq, hs,
        sub_self, zero_smul, smul_smul, mul_neg, neg_smul, zero_eq_neg] at hc
      exact (smul_eq_zero.mp hc).resolve_left hmul_ne
    exact ofLp_injective 2 (Complexification.ext
      (hstep z.ofLp.im z.ofLp.re eHat.ofLp.re eHat.ofLp.im (-ω) (by linear_combination hj_sq)
        (by simpa [neg_smul] using hre) (by simpa [neg_smul] using him))
      (hstep z.ofLp.re z.ofLp.im eHat.ofLp.im eHat.ofLp.re ω hj_sq him
        (by simpa [neg_smul] using hre)))

/-- The passive internal-model controller satisfies `blocksExosystemError sched` for all `c₁ > 0`
and `c₂ : ℝ`. -/
theorem passiveController_blocksExosystemError {q : ℕ} (sched : FrequencySchedule q) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (c₂ : ℝ) : (passiveController sched c₁ c₂).blocksExosystemError sched := by
  intro ω hω ζ eHat heq
  rw [show (passiveController sched c₁ c₂).semigroup.generator.complexifyL2 ζ =
      (passiveG1 sched).complexifyL2 (ζ : ℂ₂[PassiveCtrlSpace q]) from
      ofBounded_generator_complexifyL2_apply (passiveG1 sched) ζ] at heq
  exact passiveG1_blocks hc₁.ne' hω ζ eHat heq

private lemma passiveG1_eig_offResonance {q : ℕ} {sched : FrequencySchedule q} {ω : ℝ}
    {a b : PassiveCtrlSpace q} (ha : -ω • b = passiveG1 sched a) (hb : ω • a = passiveG1 sched b)
    (k : Fin q) (hsq : (sched.freq k) ^ 2 ≠ ω ^ 2) :
    a.snd.ofLp k = 0 ∧ b.snd.ofLp k = 0 := by
  let ωk := sched.freq k; have hd : ωk ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hpair (p r : PassiveCtrlSpace q) (s : ℝ) (hs : s ^ 2 = ω ^ 2)
      (hp : s • r = passiveG1 sched p) (hr : -s • p = passiveG1 sched r) : p.snd.ofLp k = 0 := by
    have h1 : s • (r.snd.ofLp k).fst = ωk • (p.snd.ofLp k).snd := by
      simpa [ωk] using congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).fst) hp
    have h2 : s • (r.snd.ofLp k).snd = (-ωk) • (p.snd.ofLp k).fst := by
      simpa [ωk] using congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).snd) hp
    have h3 : (-s) • (p.snd.ofLp k).fst = ωk • (r.snd.ofLp k).snd := by
      simpa [ωk] using congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).fst) hr
    have h4' : ωk • (r.snd.ofLp k).fst = s • (p.snd.ofLp k).snd := by
      simpa [ωk, neg_smul] using neg_inj.mpr
        (congrArg (fun x : PassiveCtrlSpace q ↦ (x.snd.ofLp k).snd) hr).symm
    have hu : (ωk ^ 2 - ω ^ 2) • (p.snd.ofLp k).fst = 0 := by
      have c := congrArg (ωk • ·) h2; rw [smul_comm ωk s, ← h3, smul_smul, smul_smul] at c
      rw [show ωk ^ 2 - ω ^ 2 = -(ωk * -ωk - s * -s) by linear_combination hs,
        neg_smul, sub_smul, ← c, sub_self, neg_zero]
    have hv : (ωk ^ 2 - ω ^ 2) • (p.snd.ofLp k).snd = 0 := by
      have c := congrArg (ωk • ·) h1; rw [smul_comm ωk s, h4', smul_smul, smul_smul] at c
      rw [show ωk ^ 2 - ω ^ 2 = ωk * ωk - s * s by linear_combination hs, sub_smul, c, sub_self]
    exact ofLp_injective 2 (Prod.ext ((smul_eq_zero.mp hu).resolve_left hd)
      ((smul_eq_zero.mp hv).resolve_left hd))
  exact ⟨hpair a b (-ω) (by ring) (by simpa [neg_smul] using ha) (by simpa [neg_smul] using hb),
    hpair b a ω rfl hb (by simpa [neg_smul] using ha)⟩

private lemma passiveG1_observable {q : ℕ} {sched : FrequencySchedule q} {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (ω : ℝ) (z : ℂ₂[PassiveCtrlSpace q])
    (heig : ((ω : ℂ) * Complex.I) • z - (passiveG1 sched).complexifyL2 z = 0)
    (hobs : (passiveG2 q c₁).adjoint.complexifyL2 z = 0) : z = 0 := by
  have hre : -ω • z.ofLp.im = passiveG1 sched z.ofLp.re := sub_eq_zero.mp
    (by simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, Complexification.smul_re] using
      congrArg (·.ofLp.re) heig)
  have him : ω • z.ofLp.re = passiveG1 sched z.ofLp.im := sub_eq_zero.mp
    (by simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, Complexification.smul_im] using
      congrArg (·.ofLp.im) heig)
  have hobs_re : (passiveG2 q c₁).adjoint z.ofLp.re = 0 := by
    simpa [ContinuousLinearMap.ofLp_complexifyL2_apply] using congrArg (·.ofLp.re) hobs
  have hobs_im : (passiveG2 q c₁).adjoint z.ofLp.im = 0 := by
    simpa [ContinuousLinearMap.ofLp_complexifyL2_apply] using congrArg (·.ofLp.im) hobs
  by_cases hω0 : ω = 0
  · subst hω0
    have hsnd (k : Fin q) := passiveG1_eig_offResonance hre him k
      (by simpa using pow_ne_zero 2 (sched.freq_ne_zero k))
    have hre_snd : z.ofLp.re.snd = 0 := ofLp_injective 2 (funext fun k ↦ (hsnd k).1)
    have him_snd : z.ofLp.im.snd = 0 := ofLp_injective 2 (funext fun k ↦ (hsnd k).2)
    rw [passiveG2_adjoint_apply, hre_snd] at hobs_re
    rw [passiveG2_adjoint_apply, him_snd] at hobs_im
    exact ofLp_injective 2 (Complexification.ext
      (ofLp_injective 2 (Prod.ext (neg_eq_zero.mp (by simpa using hobs_re)) hre_snd))
      (ofLp_injective 2 (Prod.ext (neg_eq_zero.mp (by simpa using hobs_im)) him_snd)))
  · have hre_fst : z.ofLp.re.fst = 0 :=
      (smul_eq_zero.mp (by simpa using congrArg WithLp.fst him)).resolve_left hω0
    have him_fst : z.ofLp.im.fst = 0 := (smul_eq_zero.mp
      (neg_eq_zero.mp (by simpa [neg_smul] using congrArg WithLp.fst hre))).resolve_left hω0
    by_cases hex : ∃ j : Fin q, (sched.freq j) ^ 2 = ω ^ 2
    · obtain ⟨j, hj⟩ := hex
      have hoff (k : Fin q) (hk : k ≠ j) := passiveG1_eig_offResonance hre him k fun hsq ↦
        hk (sched.freq_injective ((sq_eq_sq₀ (sched.freq_pos k).le (sched.freq_pos j).le).mp
          (hsq.trans hj.symm)))
      rw [passiveG2_adjoint_apply, hre_fst, neg_zero, zero_sub, neg_eq_zero, Finset.sum_eq_single j
        (fun k _ hk ↦ by simp [(hoff k hk).1]) (fun h ↦ absurd (Finset.mem_univ j) h)] at hobs_re
      rw [passiveG2_adjoint_apply, him_fst, neg_zero, zero_sub, neg_eq_zero, Finset.sum_eq_single j
        (fun k _ hk ↦ by simp [(hoff k hk).2]) (fun h ↦ absurd (Finset.mem_univ j) h)] at hobs_im
      have hu_re := (smul_eq_zero.mp hobs_re).resolve_left hc₁
      have hu_im := (smul_eq_zero.mp hobs_im).resolve_left hc₁
      have hv_re : (z.ofLp.re.snd.ofLp j).snd = 0 := (smul_eq_zero.mp (by
        have h1 : -ω • (z.ofLp.im.snd.ofLp j).fst = sched.freq j • (z.ofLp.re.snd.ofLp j).snd := by
          simpa using congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).fst) hre
        simpa [hu_im] using h1.symm)).resolve_left (sched.freq_ne_zero j)
      have hv_im : (z.ofLp.im.snd.ofLp j).snd = 0 := (smul_eq_zero.mp (by
        have h3 : ω • (z.ofLp.re.snd.ofLp j).fst = sched.freq j • (z.ofLp.im.snd.ofLp j).snd := by
          simpa using congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).fst) him
        simpa [hu_re] using h3.symm)).resolve_left (sched.freq_ne_zero j)
      exact ofLp_injective 2 (Complexification.ext
        (ofLp_injective 2 (Prod.ext hre_fst (ofLp_injective 2 (funext fun k ↦
          if hk : k = j then hk ▸ ofLp_injective 2 (Prod.ext hu_re hv_re) else (hoff k hk).1))))
        (ofLp_injective 2 (Prod.ext him_fst (ofLp_injective 2 (funext fun k ↦
          if hk : k = j then hk ▸ ofLp_injective 2 (Prod.ext hu_im hv_im) else (hoff k hk).2)))))
    · push Not at hex
      exact ofLp_injective 2 (Complexification.ext
        (ofLp_injective 2 (Prod.ext hre_fst (ofLp_injective 2 (funext fun k ↦
          (passiveG1_eig_offResonance hre him k (hex k)).1))))
        (ofLp_injective 2 (Prod.ext him_fst (ofLp_injective 2 (funext fun k ↦
          (passiveG1_eig_offResonance hre him k (hex k)).2)))))

section CNorm
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
private lemma cNorm_comp_right (f : ℂ₂[F] →L[ℂ] ℂ₂[G]) {g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {b : ℝ}
    (hg : ‖g‖ ≤ b) : ‖f.comp g‖ ≤ ‖f‖ * b :=
  (f.opNorm_comp_le g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg f))
private lemma cNorm_comp_left {f : ℂ₂[F] →L[ℂ] ℂ₂[G]} (g : ℂ₂[E] →L[ℂ] ℂ₂[F]) {a : ℝ}
    (hf : ‖f‖ ≤ a) : ‖f.comp g‖ ≤ a * ‖g‖ :=
  (f.opNorm_comp_le g).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg g))
private lemma cNorm_comp_one {f : ℂ₂[F] →L[ℂ] ℂ₂[G]} {g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {b : ℝ}
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ b) : ‖f.comp g‖ ≤ b := by
  simpa only [one_mul] using
    (f.opNorm_comp_le g).trans (mul_le_mul hf hg (norm_nonneg g) zero_le_one)
private lemma cNorm_comp_both {f : ℂ₂[F] →L[ℂ] ℂ₂[G]} {g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {a b : ℝ}
    (ha : 0 ≤ a) (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) : ‖f.comp g‖ ≤ a * b :=
  (f.opNorm_comp_le g).trans (mul_le_mul hf hg (norm_nonneg g) ha)
private lemma cNorm_add_right (f : ℂ₂[E] →L[ℂ] ℂ₂[F]) {g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {b : ℝ}
    (hg : ‖g‖ ≤ b) : ‖f + g‖ ≤ ‖f‖ + b := (norm_add_le f g).trans (add_le_add le_rfl hg)
private lemma cNorm_sub_right (f : ℂ₂[E] →L[ℂ] ℂ₂[F]) {g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {b : ℝ}
    (hg : ‖g‖ ≤ b) : ‖f - g‖ ≤ ‖f‖ + b := (norm_sub_le f g).trans (add_le_add le_rfl hg)
private lemma cNorm_add_both {f g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {a b : ℝ} (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) :
    ‖f + g‖ ≤ a + b := (norm_add_le f g).trans (add_le_add hf hg)
private lemma cNorm_sub_both {f g : ℂ₂[E] →L[ℂ] ℂ₂[F]} {a b : ℝ} (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) :
    ‖f - g‖ ≤ a + b := (norm_sub_le f g).trans (add_le_add hf hg)
end CNorm

section PassiveStabilityProof
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private lemma passive_feedthrough_inv (S_plant : ContractionSemigroup X)
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} (hBC : B.adjoint = C) {c₂ : ℝ}
    (hc₂ : 0 < c₂) {ω : ℝ} (hmem : ((ω : ℂ) * Complex.I) ∈
      S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolventSet) :
    ∃ Q_inv : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace],
      (∀ u, (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + (c₂ : ℂ) • (C.complexifyL2.comp
        ((S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent
          ((ω : ℂ) * Complex.I)).comp B.complexifyL2))) (Q_inv u) = u) ∧ ‖Q_inv‖ ≤ 1 := by
  let R_A :=
    S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
  let P_ω := C.complexifyL2.comp (R_A.comp B.complexifyL2)
  let Q_ω := ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + (c₂ : ℂ) • P_ω
  have hBC_C : B.complexifyL2.adjoint = C.complexifyL2 := by
    rw [ContinuousLinearMap.adjoint_complexifyL2, hBC]
  have hlower (u : ℂ₂[ControlSpace]) : ‖u‖ ≤ ‖Q_ω u‖ := by
    by_cases hu : u = 0; · simp [hu]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu; let x := R_A (B.complexifyL2 u)
    obtain ⟨hx_re, hx_im⟩ := (LinearPMap.mem_complexifyL2_domain _ x).mp
      (LinearPMap.resolvent_mem_domain hmem (B.complexifyL2 u))
    have hP_re : 0 ≤ (⟪u, P_ω u⟫_ℂ).re := by
      change 0 ≤ (⟪u, C.complexifyL2 x⟫_ℂ).re
      rw [← hBC_C, ContinuousLinearMap.adjoint_inner_right,
        ← LinearPMap.smul_sub_apply_resolvent hmem (B.complexifyL2 u), inner_sub_left,
        Complex.sub_re, re_inner_imag_smul_self, zero_sub, WithLp.complexification_re_inner,
        LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_im]
      linarith [S_plant.real_inner_generator_nonpos ⟨x.ofLp.re, hx_re⟩,
        S_plant.real_inner_generator_nonpos ⟨x.ofLp.im, hx_im⟩]
    have huu_re : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [WithLp.complexification_re_inner, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, ← WithLp.complexification_norm_sq_eq]
    have hQ_re : ‖u‖ ^ 2 ≤ (⟪u, Q_ω u⟫_ℂ).re := by
      change ‖u‖ ^ 2 ≤ (⟪u, u + (c₂ : ℂ) • P_ω u⟫_ℂ).re
      rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, huu_re]; nlinarith
    nlinarith [(Complex.re_le_norm _).trans (norm_inner_le_norm u (Q_ω u))]
  have hQ_inj : Function.Injective Q_ω := fun u₁ u₂ h ↦ sub_eq_zero.mp <| norm_eq_zero.mp
    (le_antisymm (by simpa [sub_eq_zero.mpr h] using hlower (u₁ - u₂)) (norm_nonneg _))
  let eQ := clmEquivOfInjective Q_ω hQ_inj
  refine ⟨eQ.symm.toContinuousLinearMap, eQ.apply_symm_apply,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_⟩
  simpa [one_mul, show Q_ω (eQ.symm v) = v from eQ.apply_symm_apply v] using hlower (eQ.symm v)

private def passiveFeedbackCtrl (G₁ : Z →L[ℝ] Z) (G₂ : ControlSpace →L[ℝ] Z) (c₂ : ℝ) :
    FeedbackController Z :=
  ⟨StronglyContinuousSemigroup.ofBounded G₁, G₂, -G₂.adjoint,
    c₂ • ContinuousLinearMap.id ℝ ControlSpace⟩

private lemma passiveAbstract_dissipative_ker (S_plant : ContractionSemigroup X)
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} (hBC : B.adjoint = C)
    (hmem_A : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolventSet)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
    (G₁ : Z →L[ℝ] Z) (G₂ : ControlSpace →L[ℝ] Z) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hG₁_skew : ∀ z : Z, ⟪G₁ z, z⟫_ℝ = 0) (hG₁_obs : ∀ (ω : ℝ) (z : ℂ₂[Z]),
      ((ω : ℂ) * Complex.I) • z - G₁.complexifyL2 z = 0 → G₂.adjoint.complexifyL2 z = 0 → z = 0) :
    IsDissipative (closedLoopSemigroup S_plant.toStronglyContinuousSemigroup B C
      (passiveFeedbackCtrl G₁ G₂ c₂)).generator ∧
    (∀ (ω : ℝ) (w : (closedLoopGenerator S_plant.toStronglyContinuousSemigroup B C
        (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.domain),
      ((ω : ℂ) * Complex.I) • w.1 - (closedLoopGenerator S_plant.toStronglyContinuousSemigroup B C
        (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 w = 0 → w.1 = 0) := by
  let S₀ := S_plant.toStronglyContinuousSemigroup; let ctrl := passiveFeedbackCtrl G₁ G₂ c₂
  have hDiss_ineq (p : (closedLoopGenerator S₀ B C ctrl).domain) :
      ⟪closedLoopGenerator S₀ B C ctrl p, (p : ExtendedSpace X Z)⟫_ℝ ≤ -c₂ * ‖C p.1.fst‖ ^ 2 := by
    have hx_dom := ((mem_closedLoopGenerator_domain_iff S₀ B C ctrl p.1).mp p.2).1
    rw [closedLoopGenerator_apply S₀ B C ctrl p]; dsimp only [ctrl, passiveFeedbackCtrl]
    rw [ofBounded_generator_apply_eq G₁ _, WithLp.prod_inner_apply]
    change ⟪S₀.generator ⟨p.1.fst, hx_dom⟩ - B (c₂ • C p.1.fst) +
      B (-(G₂.adjoint p.1.snd)), p.1.fst⟫_ℝ + ⟪G₁ p.1.snd + G₂ (C p.1.fst), p.1.snd⟫_ℝ ≤ _
    have hB1 : ⟪B (c₂ • C p.1.fst), p.1.fst⟫_ℝ = c₂ * ‖C p.1.fst‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hBC, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hB2 : ⟪B (-(G₂.adjoint p.1.snd)), p.1.fst⟫_ℝ = -⟪G₂ (C p.1.fst), p.1.snd⟫_ℝ := by
      rw [map_neg, inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hBC,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [inner_add_left, inner_sub_left, inner_add_left, hB1, hB2, hG₁_skew]
    linarith [S_plant.real_inner_generator_nonpos ⟨p.1.fst, hx_dom⟩]
  refine ⟨by rw [closedLoopSemigroup_generator, isDissipative_iff_real_inner_nonpos]
             exact fun p ↦ (hDiss_ineq p).trans (by nlinarith [sq_nonneg ‖C p.1.fst‖]),
    fun ω w hw ↦ ?_⟩
  obtain ⟨hdom_iff, hblk_apply⟩ := closedLoop_complexifyL2_blocks S₀ B C ctrl G₁ rfl
  obtain ⟨hre_d, him_d⟩ := (LinearPMap.mem_complexifyL2_domain _ w.1).mp w.2
  have hre_in : (⟪((ω : ℂ) * Complex.I) • w.1 -
      (closedLoopGenerator S₀ B C ctrl).complexifyL2 w, w.1⟫_ℂ).re = 0 := by rw [hw]; simp
  rw [inner_sub_left, Complex.sub_re, re_inner_imag_smul_self, zero_sub,
    WithLp.complexification_re_inner, LinearPMap.complexifyL2_apply_re,
    LinearPMap.complexifyL2_apply_im] at hre_in
  have hC_re0 : C w.1.ofLp.re.fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by nlinarith [hDiss_ineq ⟨w.1.ofLp.re, hre_d⟩, hDiss_ineq ⟨w.1.ofLp.im, him_d⟩,
      sq_nonneg ‖C w.1.ofLp.im.fst‖]) (sq_nonneg _)))
  have hC_im0 : C w.1.ofLp.im.fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by nlinarith [hDiss_ineq ⟨w.1.ofLp.re, hre_d⟩, hDiss_ineq ⟨w.1.ofLp.im, him_d⟩,
      sq_nonneg ‖C w.1.ofLp.re.fst‖]) (sq_nonneg _)))
  have hCCx : C.complexifyL2 (blkFstC X Z w.1) = 0 := ofLp_injective 2 (Complexification.ext
    (by simpa [blkFstC, ContinuousLinearMap.ofLp_complexifyL2_apply] using hC_re0)
    (by simpa [blkFstC, ContinuousLinearMap.ofLp_complexifyL2_apply] using hC_im0))
  have hx_dom : blkFstC X Z w.1 ∈ S₀.generator.complexifyL2.domain := (hdom_iff w.1).mp w.2
  have hblk := (hblk_apply ((ω : ℂ) * Complex.I) w hx_dom).symm.trans hw
  have hw_fst : ((ω : ℂ) * Complex.I) • blkFstC X Z w.1 -
      S₀.generator.complexifyL2 ⟨blkFstC X Z w.1, hx_dom⟩ +
      B.complexifyL2 (G₂.adjoint.complexifyL2 (blkSndC X Z w.1)) = 0 := by
    have hf := congrArg (blkFstC X Z) hblk
    simp only [map_add, blkFstC_inlC, blkFstC_inrC, add_zero, map_zero, hCCx] at hf
    simpa [ctrl, passiveFeedbackCtrl, complexifyL2_neg, zero_sub, map_neg] using hf
  have hw_snd :
      ((ω : ℂ) * Complex.I) • blkSndC X Z w.1 - G₁.complexifyL2 (blkSndC X Z w.1) = 0 := by
    simpa only [map_add, blkSndC_inlC, blkSndC_inrC, zero_add, map_zero, hCCx, sub_zero] using
      congrArg (blkSndC X Z) hblk
  have hx_eq : blkFstC X Z w.1 = -(S₀.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
      (B.complexifyL2 (G₂.adjoint.complexifyL2 (blkSndC X Z w.1)))) := by
    have hres := LinearPMap.resolvent_smul_sub_apply (hmem_A ω) ⟨blkFstC X Z w.1, hx_dom⟩
    rw [eq_neg_of_add_eq_zero_left hw_fst, map_neg] at hres; exact hres.symm
  have hG2z : G₂.adjoint.complexifyL2 (blkSndC X Z w.1) = 0 := (hP_bij ω).1
    ((neg_eq_zero.mp (by simpa [hx_eq] using hCCx.symm)).trans (map_zero _).symm)
  have hz0 : blkSndC X Z w.1 = 0 := hG₁_obs ω _ hw_snd hG2z
  rw [← blkInlC_fstC_add_blkInrC_sndC w.1, show blkFstC X Z w.1 = 0 by simp [hx_eq, hz0], hz0,
    map_zero, map_zero, add_zero]

omit [CompleteSpace X] in
private lemma passiveAbstract_pair_apply (S₀ : StronglyContinuousSemigroup X)
    (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace) (G₁ : Z →L[ℝ] Z)
    (G₂ : ControlSpace →L[ℝ] Z) (c₂ : ℝ) (lam : ℂ) (x : ℂ₂[X])
    (hx : x ∈ S₀.generator.complexifyL2.domain) (z : ℂ₂[Z]) :
    blkInlC X Z x + blkInrC X Z z ∈
      (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.domain ∧
    ∀ hw, lam • (blkInlC X Z x + blkInrC X Z z) -
        (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2
          ⟨blkInlC X Z x + blkInrC X Z z, hw⟩ =
      blkInlC X Z (lam • x - S₀.generator.complexifyL2 ⟨x, hx⟩ +
        B.complexifyL2 ((c₂ : ℂ) • C.complexifyL2 x + G₂.adjoint.complexifyL2 z)) +
      blkInrC X Z (lam • z - G₁.complexifyL2 z - G₂.complexifyL2 (C.complexifyL2 x)) := by
  obtain ⟨hdom_iff, hblk_apply⟩ :=
    closedLoop_complexifyL2_blocks S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂) G₁ rfl
  have hfx : blkFstC X Z (blkInlC X Z x + blkInrC X Z z) = x := by simp
  have hsz : blkSndC X Z (blkInlC X Z x + blkInrC X Z z) = z := by simp
  have hx' : blkFstC X Z (blkInlC X Z x + blkInrC X Z z) ∈ S₀.generator.complexifyL2.domain :=
    hfx.symm ▸ hx
  refine ⟨(hdom_iff _).mpr hx', fun hw ↦ ?_⟩
  rw [hblk_apply lam ⟨_, hw⟩ hx', show S₀.generator.complexifyL2 ⟨_, hx'⟩ =
      S₀.generator.complexifyL2 ⟨x, hx⟩ from congrArg S₀.generator.complexifyL2 (Subtype.ext hfx),
    hfx, hsz]
  dsimp only [passiveFeedbackCtrl]; congr 2; congr 1; congr 1
  simp [ContinuousLinearMap.complexifyL2_smul, ContinuousLinearMap.complexifyL2_id,
    complexifyL2_neg]

omit [CompleteSpace X] in
private def passiveSchurR (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    (G₂ : ControlSpace →L[ℝ] Z) (c₂ : ℝ) (R_A : ℂ₂[X] →L[ℂ] ℂ₂[X])
    (Q_inv : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace]) (M_inv : ℂ₂[Z] →L[ℂ] ℂ₂[Z]) :
    ℂ₂[ExtendedSpace X Z] →L[ℂ] ℂ₂[ExtendedSpace X Z] :=
  let P_ω := C.complexifyL2.comp (R_A.comp B.complexifyL2)
  let R₂ := M_inv.comp (blkSndC X Z + G₂.complexifyL2.comp (Q_inv.comp (C.complexifyL2.comp
    (R_A.comp (blkFstC X Z)))))
  let V_op := Q_inv.comp (C.complexifyL2.comp (R_A.comp (blkFstC X Z)) -
    P_ω.comp (G₂.adjoint.complexifyL2.comp R₂))
  let U_op := (c₂ : ℂ) • V_op + G₂.adjoint.complexifyL2.comp R₂
  (blkInlC X Z).comp (R_A.comp (blkFstC X Z - B.complexifyL2.comp U_op)) + (blkInrC X Z).comp R₂

omit [CompleteSpace X] in
private lemma passiveSchurR_isResolventAt (S₀ : StronglyContinuousSemigroup X)
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} (G₁ : Z →L[ℝ] Z)
    (G₂ : ControlSpace →L[ℝ] Z) (c₂ ω : ℝ)
    (hmem : ((ω : ℂ) * Complex.I) ∈ S₀.generator.complexifyL2.resolventSet)
    (hker : ∀ w : (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.domain,
      ((ω : ℂ) * Complex.I) • w.1 -
        (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 w = 0 → w.1 = 0)
    {Q_inv : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace]}
    (hQ_R : ∀ u, (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + (c₂ : ℂ) • (C.complexifyL2.comp
      ((S₀.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
        (Q_inv u) = u) {M_inv : ℂ₂[Z] →L[ℂ] ℂ₂[Z]}
    (hM_R : ∀ w, (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[Z] -
      (G₁.complexifyL2 - G₂.complexifyL2.comp (Q_inv.comp ((C.complexifyL2.comp
        ((S₀.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp B.complexifyL2)).comp
        G₂.adjoint.complexifyL2)))) (M_inv w) = w) :
    LinearPMap.IsResolventAt
      (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 ((ω : ℂ) * Complex.I)
      (passiveSchurR B C G₂ c₂ (S₀.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I))
        Q_inv M_inv) := by
  let R_A := S₀.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
  let P_ω := C.complexifyL2.comp (R_A.comp B.complexifyL2)
  let R₂ := M_inv.comp (blkSndC X Z + G₂.complexifyL2.comp (Q_inv.comp (C.complexifyL2.comp
    (R_A.comp (blkFstC X Z)))))
  let V_op := Q_inv.comp (C.complexifyL2.comp (R_A.comp (blkFstC X Z)) -
    P_ω.comp (G₂.adjoint.complexifyL2.comp R₂))
  let U_op := (c₂ : ℂ) • V_op + G₂.adjoint.complexifyL2.comp R₂
  let R₁ := R_A.comp (blkFstC X Z - B.complexifyL2.comp U_op)
  let R_e := passiveSchurR B C G₂ c₂ R_A Q_inv M_inv
  have hsmul_sub (y : ℂ₂[ExtendedSpace X Z]) :
      R_e y ∈ (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.domain ∧
      ∀ hy, ((ω : ℂ) * Complex.I) • R_e y -
        (closedLoopGenerator S₀ B C
          (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 ⟨R_e y, hy⟩ = y := by
    let f₁ := blkFstC X Z y - B.complexifyL2 (U_op y); have hR₁ : R₁ y = R_A f₁ := rfl
    have hx_dom : R₁ y ∈ S₀.generator.complexifyL2.domain := LinearPMap.resolvent_mem_domain hmem f₁
    obtain ⟨hdom, heq_y⟩ := passiveAbstract_pair_apply S₀ B C G₁ G₂ c₂ ((ω : ℂ) * Complex.I)
      (R₁ y) hx_dom (R₂ y)
    refine ⟨hdom, fun hy ↦ ?_⟩
    rw [show (⟨R_e y, hy⟩ :
          (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.domain) =
        ⟨blkInlC X Z (R₁ y) + blkInrC X Z (R₂ y), hdom⟩ from Subtype.ext rfl,
      show R_e y = blkInlC X Z (R₁ y) + blkInrC X Z (R₂ y) from rfl, heq_y hdom]
    have hCx : C.complexifyL2 (R₁ y) = V_op y := by
      have hQv : V_op y + (c₂ : ℂ) • P_ω (V_op y) =
          C.complexifyL2 (R_A (blkFstC X Z y)) - P_ω (G₂.adjoint.complexifyL2 (R₂ y)) := hQ_R _
      change C.complexifyL2 (R_A (blkFstC X Z y -
        B.complexifyL2 ((c₂ : ℂ) • V_op y + G₂.adjoint.complexifyL2 (R₂ y)))) = V_op y
      rw [map_sub, map_sub, map_add, map_smul, map_add, map_smul, map_add, map_smul]
      change C.complexifyL2 (R_A (blkFstC X Z y)) -
        ((c₂ : ℂ) • P_ω (V_op y) + P_ω (G₂.adjoint.complexifyL2 (R₂ y))) = V_op y
      exact sub_eq_of_eq_add (by rw [← add_assoc, hQv, sub_add_cancel])
    have h1 : ((ω : ℂ) * Complex.I) • R₁ y - S₀.generator.complexifyL2 ⟨R₁ y, hx_dom⟩ +
        B.complexifyL2 ((c₂ : ℂ) • C.complexifyL2 (R₁ y) + G₂.adjoint.complexifyL2 (R₂ y)) =
        blkFstC X Z y := by
      rw [hCx, show (c₂ : ℂ) • V_op y + G₂.adjoint.complexifyL2 (R₂ y) = U_op y from rfl,
        show (⟨R₁ y, hx_dom⟩ : S₀.generator.complexifyL2.domain) =
          ⟨R_A f₁, LinearPMap.resolvent_mem_domain hmem f₁⟩ from Subtype.ext hR₁, hR₁]
      dsimp only [R_A]; rw [LinearPMap.smul_sub_apply_resolvent hmem f₁]; exact sub_add_cancel _ _
    have h2 : ((ω : ℂ) * Complex.I) • R₂ y - G₁.complexifyL2 (R₂ y) -
        G₂.complexifyL2 (C.complexifyL2 (R₁ y)) = blkSndC X Z y := by
      rw [hCx]
      have hMR2 :=
        hM_R (blkSndC X Z y + G₂.complexifyL2 (Q_inv (C.complexifyL2 (R_A (blkFstC X Z y)))))
      change (((ω : ℂ) * Complex.I) • R₂ y - (G₁.complexifyL2 (R₂ y) -
        G₂.complexifyL2 (Q_inv (P_ω (G₂.adjoint.complexifyL2 (R₂ y)))))) = _ at hMR2
      change ((ω : ℂ) * Complex.I) • R₂ y - G₁.complexifyL2 (R₂ y) -
        G₂.complexifyL2 (Q_inv (C.complexifyL2 (R_A (blkFstC X Z y)) -
          P_ω (G₂.adjoint.complexifyL2 (R₂ y)))) = blkSndC X Z y
      rw [map_sub, map_sub]
      exact (by abel : _ = (((ω : ℂ) * Complex.I) • R₂ y - (G₁.complexifyL2 (R₂ y) -
        G₂.complexifyL2 (Q_inv (P_ω (G₂.adjoint.complexifyL2 (R₂ y)))))) -
        G₂.complexifyL2 (Q_inv (C.complexifyL2 (R_A (blkFstC X Z y))))).trans (by rw [hMR2]; abel)
    rw [h1, h2]; exact blkInlC_fstC_add_blkInrC_sndC y
  exact { mem_domain := fun y ↦ (hsmul_sub y).1
          smul_sub_apply := fun y ↦ (hsmul_sub y).2 _
          apply_smul_sub := fun w ↦ by
            let y := ((ω : ℂ) * Complex.I) • w.1 -
              (closedLoopGenerator S₀ B C (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 w
            let w' : (closedLoopGenerator S₀ B C
                (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.domain := ⟨R_e y, (hsmul_sub y).1⟩
            have hdiff : ((ω : ℂ) * Complex.I) • (w' - w).1 - (closedLoopGenerator S₀ B C
                (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 (w' - w) = 0 := by
              change ((ω : ℂ) * Complex.I) • (w'.1 - w.1) - _ = 0
              rw [smul_sub, LinearPMap.map_sub, sub_sub_sub_comm,
                sub_eq_zero.mpr ((hsmul_sub y).2 w'.2)]
            have hsub0 : R_e y - w.1 = 0 := hker (w' - w) hdiff
            exact sub_eq_zero.mp hsub0 }

omit [CompleteSpace X] [CompleteSpace Z] in
private def passiveSchurRBound (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    (G₂ : ControlSpace →L[ℝ] Z) (c₂ M_A : ℝ) : ℝ :=
  let C_P := ‖C.complexifyL2‖ * (M_A * ‖B.complexifyL2‖)
  let C_F := ‖C.complexifyL2‖ * (M_A * ‖blkFstC X Z‖)
  let K₂ := ‖blkSndC X Z‖ + ‖G₂.complexifyL2‖ * C_F
  let K_V := C_F + C_P * (‖G₂.adjoint.complexifyL2‖ * K₂)
  let K_U := c₂ * K_V + ‖G₂.adjoint.complexifyL2‖ * K₂
  ‖blkInlC X Z‖ * (M_A * (‖blkFstC X Z‖ + ‖B.complexifyL2‖ * K_U)) + ‖blkInrC X Z‖ * K₂

omit [CompleteSpace X] in
private lemma passiveSchurR_norm_le (B : ControlSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    (G₂ : ControlSpace →L[ℝ] Z) {c₂ M_A : ℝ} (hc₂ : 0 ≤ c₂) (hMA0 : 0 ≤ M_A)
    {R_A : ℂ₂[X] →L[ℂ] ℂ₂[X]} (hRA : ‖R_A‖ ≤ M_A)
    {Q_inv : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace]} (hQ : ‖Q_inv‖ ≤ 1)
    {M_inv : ℂ₂[Z] →L[ℂ] ℂ₂[Z]} (hM : ‖M_inv‖ ≤ 1) :
    ‖passiveSchurR B C G₂ c₂ R_A Q_inv M_inv‖ ≤ passiveSchurRBound B C G₂ c₂ M_A := by
  let C_P := ‖C.complexifyL2‖ * (M_A * ‖B.complexifyL2‖)
  let C_F := ‖C.complexifyL2‖ * (M_A * ‖blkFstC X Z‖)
  let K₂ := ‖blkSndC X Z‖ + ‖G₂.complexifyL2‖ * C_F
  let K_V := C_F + C_P * (‖G₂.adjoint.complexifyL2‖ * K₂)
  let K_U := c₂ * K_V + ‖G₂.adjoint.complexifyL2‖ * K₂
  have hCP0 : 0 ≤ C_P := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (mul_nonneg hMA0 (ContinuousLinearMap.opNorm_nonneg _))
  have hP : ‖C.complexifyL2.comp (R_A.comp B.complexifyL2)‖ ≤ C_P :=
    cNorm_comp_right _ (cNorm_comp_left _ hRA)
  have hCF : ‖C.complexifyL2.comp (R_A.comp (blkFstC X Z))‖ ≤ C_F :=
    cNorm_comp_right _ (cNorm_comp_left _ hRA)
  let R₂ := M_inv.comp (blkSndC X Z + G₂.complexifyL2.comp (Q_inv.comp (C.complexifyL2.comp
    (R_A.comp (blkFstC X Z)))))
  have hR2 : ‖R₂‖ ≤ K₂ := cNorm_comp_one hM
    (cNorm_add_right _ (cNorm_comp_right _ (cNorm_comp_one hQ hCF)))
  have hGR2 : ‖G₂.adjoint.complexifyL2.comp R₂‖ ≤ ‖G₂.adjoint.complexifyL2‖ * K₂ :=
    cNorm_comp_right _ hR2
  let V_op := Q_inv.comp (C.complexifyL2.comp (R_A.comp (blkFstC X Z)) -
    (C.complexifyL2.comp (R_A.comp B.complexifyL2)).comp (G₂.adjoint.complexifyL2.comp R₂))
  have hV : ‖V_op‖ ≤ K_V := cNorm_comp_one hQ (cNorm_sub_both hCF (cNorm_comp_both hCP0 hP hGR2))
  let U_op := (c₂ : ℂ) • V_op + G₂.adjoint.complexifyL2.comp R₂
  have hU : ‖U_op‖ ≤ K_U := cNorm_add_both ((V_op.opNorm_smul_le (c₂ : ℂ)).trans (by
    rw [Complex.norm_real, Real.norm_of_nonneg hc₂]; exact mul_le_mul_of_nonneg_left hV hc₂)) hGR2
  have hR1 : ‖R_A.comp (blkFstC X Z - B.complexifyL2.comp U_op)‖ ≤
      M_A * (‖blkFstC X Z‖ + ‖B.complexifyL2‖ * K_U) :=
    cNorm_comp_both hMA0 hRA (cNorm_sub_right _ (cNorm_comp_right _ hU))
  exact cNorm_add_both (cNorm_comp_right _ hR1) (cNorm_comp_right _ hR2)

private lemma passiveAbstract_closedLoop_stable [FiniteDimensional ℝ Z]
    (S_plant : ContractionSemigroup X)
    (hS : S_plant.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable)
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} (hBC : B.adjoint = C)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
    (G₁ : Z →L[ℝ] Z) (G₂ : ControlSpace →L[ℝ] Z) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hG₁_skew : ∀ z : Z, ⟪G₁ z, z⟫_ℝ = 0) (hG₁_obs : ∀ (ω : ℝ) (z : ℂ₂[Z]),
      ((ω : ℂ) * Complex.I) • z - G₁.complexifyL2 z = 0 → G₂.adjoint.complexifyL2 z = 0 → z = 0) :
    (closedLoopSemigroup S_plant.toStronglyContinuousSemigroup B C
      (passiveFeedbackCtrl G₁ G₂ c₂)).IsUniformlyExponentiallyStable := by
  obtain ⟨hmem_A, M_A, hMA⟩ :=
    (OperatorSemigroup.contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
      S_plant).mp hS
  have hMA0 : 0 ≤ M_A := (ContinuousLinearMap.opNorm_nonneg _).trans (hMA 0)
  obtain ⟨hD, hker_Ae⟩ := passiveAbstract_dissipative_ker S_plant hBC hmem_A hP_bij G₁ G₂ hc₂
    hG₁_skew hG₁_obs
  let C_P := ‖C.complexifyL2‖ * (M_A * ‖B.complexifyL2‖)
  let C_B := ‖G₁.complexifyL2‖ + ‖G₂.complexifyL2‖ * (C_P * ‖G₂.adjoint.complexifyL2‖)
  have hRe_all (ω : ℝ) :
      ((ω : ℂ) * Complex.I) ∈ (closedLoopGenerator S_plant.toStronglyContinuousSemigroup B C
        (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.resolventSet ∧
      (C_B + 1 ≤ |ω| → ‖(closedLoopGenerator S_plant.toStronglyContinuousSemigroup B C
        (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤
          passiveSchurRBound B C G₂ c₂ M_A) := by
    let R_A :=
      S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
    let P_ω := C.complexifyL2.comp (R_A.comp B.complexifyL2)
    obtain ⟨Q_inv, hQ_R, hQ_norm⟩ := passive_feedthrough_inv S_plant hBC hc₂ (hmem_A ω)
    let B_ω :=
      G₁.complexifyL2 - G₂.complexifyL2.comp (Q_inv.comp (P_ω.comp G₂.adjoint.complexifyL2))
    let M_ω := ((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[Z] - B_ω
    have hM_inj : Function.Injective M_ω := by
      intro z₁ z₂ hz_eq; set z := z₁ - z₂
      have hz0 : M_ω z = 0 := by simp [z, sub_eq_zero.mpr hz_eq]
      let v := Q_inv (-(P_ω (G₂.adjoint.complexifyL2 z)))
      let u := (c₂ : ℂ) • v + G₂.adjoint.complexifyL2 z; let x := -(R_A (B.complexifyL2 u))
      have hx_dom : x ∈ S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.domain :=
        Submodule.neg_mem _ (LinearPMap.resolvent_mem_domain (hmem_A ω) _)
      have hCx : C.complexifyL2 x = v := by
        have hQv : v + (c₂ : ℂ) • P_ω v = -(P_ω (G₂.adjoint.complexifyL2 z)) := hQ_R _
        change C.complexifyL2 (-(R_A (B.complexifyL2 ((c₂ : ℂ) • v +
          G₂.adjoint.complexifyL2 z)))) = v
        rw [map_neg, map_add, map_smul, map_add, map_smul, map_add, map_smul]
        change -((c₂ : ℂ) • P_ω v + P_ω (G₂.adjoint.complexifyL2 z)) = v; rw [neg_add, ← hQv]; abel
      obtain ⟨hdom, heq_w⟩ := passiveAbstract_pair_apply S_plant.toStronglyContinuousSemigroup B C
        G₁ G₂ c₂ ((ω : ℂ) * Complex.I) x hx_dom z
      have hw0 : ((ω : ℂ) * Complex.I) • (blkInlC X Z x + blkInrC X Z z) -
          (closedLoopGenerator S_plant.toStronglyContinuousSemigroup B C
            (passiveFeedbackCtrl G₁ G₂ c₂)).complexifyL2 ⟨_, hdom⟩ = 0 := by
        rw [heq_w hdom, hCx]
        have h1 : ((ω : ℂ) * Complex.I) • x -
            S_plant.toStronglyContinuousSemigroup.generator.complexifyL2 ⟨x, hx_dom⟩ +
              B.complexifyL2 u = 0 := by
          have hr := LinearPMap.smul_sub_apply_resolvent (hmem_A ω) (B.complexifyL2 u)
          have hnx : (⟨x, hx_dom⟩ :
              S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.domain) =
              -⟨R_A (B.complexifyL2 u), LinearPMap.resolvent_mem_domain (hmem_A ω) _⟩ := rfl
          rw [hnx, LinearPMap.map_neg, show x = -(R_A (B.complexifyL2 u)) from rfl,
            smul_neg, sub_neg_eq_add]
          exact sub_eq_zero.mp (by convert neg_eq_zero.mpr (sub_eq_zero.mpr hr) using 1; abel)
        have h2 : ((ω : ℂ) * Complex.I) • z - G₁.complexifyL2 z - G₂.complexifyL2 v = M_ω z := by
          simp only [M_ω, B_ω, v, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.comp_apply, map_neg]; abel
        rw [h1, h2, hz0, map_zero, map_zero, add_zero]
      exact sub_eq_zero.mp (by
        simpa only [map_add, blkSndC_inlC, blkSndC_inrC, zero_add, map_zero] using
          congrArg (blkSndC X Z) (hker_Ae ω ⟨blkInlC X Z x + blkInrC X Z z, hdom⟩ hw0))
    let M_inv := (clmEquivOfInjective M_ω hM_inj).symm.toContinuousLinearMap
    have hIsRes := passiveSchurR_isResolventAt S_plant.toStronglyContinuousSemigroup G₁ G₂ c₂ ω
      (hmem_A ω) (hker_Ae ω) (Q_inv := Q_inv) hQ_R (M_inv := M_inv)
      fun w ↦ (clmEquivOfInjective M_ω hM_inj).apply_symm_apply w
    refine ⟨hIsRes.mem_resolventSet, fun hω_big ↦ ?_⟩
    rw [LinearPMap.resolvent_eq_of_isResolventAt hIsRes]
    have hP : ‖P_ω‖ ≤ C_P := cNorm_comp_right _ (cNorm_comp_left _ (hMA ω))
    have hBn : ‖B_ω‖ ≤ C_B := cNorm_sub_right _
      (cNorm_comp_right _ (cNorm_comp_one hQ_norm (cNorm_comp_left _ hP)))
    exact passiveSchurR_norm_le B C G₂ hc₂.le hMA0 (hMA ω) hQ_norm
      (norm_clmEquivOfInjective_symm_le_one B_ω hBn hω_big hM_inj)
  exact isUniformlyExponentiallyStable_of_dissipative_and_highFreq _ hD
    (fun ω ↦ by rw [closedLoopSemigroup_generator]; exact (hRe_all ω).1)
    ⟨C_B + 1, passiveSchurRBound B C G₂ c₂ M_A, fun ω hω ↦ by
      rw [closedLoopSemigroup_generator]; exact (hRe_all ω).2 hω⟩
end PassiveStabilityProof

/-- **Closed-loop exponential stability of the passive internal-model controller**: for a uniformly
exponentially stable contraction plant `S_plant` with collocated bounded input-output pair `B* = C`
whose transfer operator `P(iω) = C R(iω, A) B` is bijective for all `ω : ℝ`, the closed-loop
semigroup under `passiveController sched c₁ c₂` is uniformly exponentially stable for `c₁, c₂ > 0`.
-/
theorem passiveController_closedLoop_exponentiallyStable {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {q : ℕ} (sched : FrequencySchedule q)
    (S_plant : ContractionSemigroup X)
    (hS : S_plant.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable)
    {B : ControlSpace →L[ℝ] X} {C : X →L[ℝ] ControlSpace} (hBC : B.adjoint = C)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (closedLoopSemigroup S_plant.toStronglyContinuousSemigroup B C
      (passiveController sched c₁ c₂)).IsUniformlyExponentiallyStable :=
  passiveAbstract_closedLoop_stable S_plant hS hBC hP_bij (passiveG1 sched) (passiveG2 q c₁) hc₂
    (passiveG1_inner_self sched) (passiveG1_observable hc₁.ne')

/-- **Passive controller solves the Robust Output Regulation Problem**: under the collocated
passivity and non-zeros hypotheses on `(S_plant, B, C)`, `passiveController sched c₁ c₂` solves
`SolvesRobustOutputRegulation` for all `c₁ > 0` and `c₂ > 0`. -/
theorem passiveController_solvesRobustOutputRegulation {X : Type u} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {q : ℕ} (sched : FrequencySchedule q)
    (S_plant : ContractionSemigroup X)
    (hS : S_plant.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable)
    {B : ControlSpace →L[ℝ] X} (B_d : DisturbanceSpace →L[ℝ] X) {C : X →L[ℝ] ControlSpace}
    (hBC : B.adjoint = C)
    (hP_bij : ∀ ω : ℝ, Function.Bijective (C.complexifyL2.comp
      ((S_plant.toStronglyContinuousSemigroup.generator.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I)).comp B.complexifyL2)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    SolvesRobustOutputRegulation sched S_plant.toStronglyContinuousSemigroup B B_d C
      (passiveController sched c₁ c₂) :=
  solvesRobustOutputRegulation_of_blocksExosystemError B_d
    (passiveController_blocksExosystemError sched hc₁ c₂)
    (passiveController_closedLoop_exponentiallyStable sched S_plant hS hBC hP_bij hc₁ hc₂)

/-! ### 6. Bounded Perturbation Stability Margin -/

/-- **Bounded perturbation stability margin**: if `S_e` has growth bound `(-α₁, M_e)` and
`‖Δ‖ < α₁ / M_e`, then `(Δ : E →ₗ[ℝ] E) +ᵥ S_e.generator` generates a unique strongly continuous
semigroup `T_tilde` with growth bound `(-(α₁ - M_e * ‖Δ‖), M_e)`, which is uniformly exponentially
stable. -/
theorem perturbed_semigroup_hasGrowthBound_and_stable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S_e : StronglyContinuousSemigroup E) {α₁ M_e : ℝ}
    (hb : S_e.HasGrowthBound (-α₁) M_e) (Δ : E →L[ℝ] E) (hΔ : ‖Δ‖ < α₁ / M_e) :
    ∃! T_tilde : StronglyContinuousSemigroup E,
      T_tilde.generator = (Δ : E →ₗ[ℝ] E) +ᵥ S_e.generator ∧
        T_tilde.HasGrowthBound (-(α₁ - M_e * ‖Δ‖)) M_e ∧
        T_tilde.IsUniformlyExponentiallyStable := by
  have hMe_pos : 0 < M_e := lt_of_lt_of_le zero_lt_one hb.one_le
  have hmargin : 0 < α₁ - M_e * ‖Δ‖ := by linarith [(lt_div_iff₀' hMe_pos).mp hΔ]
  obtain ⟨T, hgen, hbT⟩ := S_e.exists_generator_eq_vadd hb Δ
  have hbT' : T.HasGrowthBound (-(α₁ - M_e * ‖Δ‖)) M_e := by convert hbT using 1; ring
  refine ⟨T, ⟨hgen, hbT', (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff T).mpr
    ⟨α₁ - M_e * ‖Δ‖, hmargin, M_e, hbT'⟩⟩, fun T' ⟨hgen', _, _⟩ ↦
      StronglyContinuousSemigroup.eq_of_generator_eq (hgen'.trans hgen.symm)⟩

end Papers.arxiv_2204_03292
end
