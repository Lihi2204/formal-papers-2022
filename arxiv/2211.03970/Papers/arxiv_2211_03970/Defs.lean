module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2211_03970.RiskGeneralization

import Mathlib.Analysis.PSeries

/-!
# Adaptive Optimization Trajectories, Conditional Distances, Standing Assumptions, and Constants

Discrete and continuous-time adaptive optimization dynamics, stochastic index-stream trajectories,
conditional parameter and second-moment distances, standing smoothness/boundedness assumptions, and
recurrence matrices/constants for `arXiv:2211.03970v1` (*On the Algorithmic Stability and
Generalization of Adaptive Optimization Methods*, Nguyen, Pham, Reddi, and Póczos).

## Main declarations

- **Coordinatewise Euclidean operations & general AOM**: `vecSq`, `vecInvSqrtEps`,
  `vecAdaptiveDir`, `AOMFullState`, `aomGeneralStep`, `IsAOMODESolution`.
- **Stochastic AOM (`α_t = 0`) & AdamW trajectories**: `aomStep`, `aomTraj`, `adamwStep`,
  `adamwTraj`, `aomIndexMeasure`, `DifferAtOne`.
- **State distances & conditional expectations**: `paramDist`, `secondMomentDist`,
  `zeroParamDistEvent`, `zeroStateDistEvent`, `noHitEvent`, `condParamDist`,
  `condSecondMomentDist`, `stateCondParamDist`, `stateCondSecondMomentDist`,
  `noHitCondParamDist`, `noHitCondSecondMomentDist`.
- **Standing assumptions**: `IsSmoothLipschitzLoss`, `IsSmoothLipschitzLoss.norm_gradient_le`,
  `IsBoundedLoss`, `IsUpperBoundedLoss`, `HasSecondMomentBounds`, `HasAdamWSecondMomentBounds`,
  `hasSecondMomentBounds_aomTraj_zero`.
- **Recurrence matrices & constants**: `constUt`, `constU`, `constVt`, `constV`, `constW`,
  `constY`, `constZ`, `aomMatrix`, `constD1`, `constD2`, `zetaTwoConst`, `summable_inv_succ_sq`,
  `zetaTwoConst_pos`.

## Source correspondence

Read against `main.tex` (`arXiv:2211.03970v1`):
- Section 3.3 (`\label{eq:ada1}`–`\label{eq:ada3}`, `\label{eq:ode1}`–`\label{eq:ode3}`):
  `aomGeneralStep`, `IsAOMODESolution`.
- Section 4 (`main.tex` lines 515–534, 710–795): `aomStep`, `aomTraj`, `aomIndexMeasure`,
  `condParamDist`, `condSecondMomentDist`, `IsSmoothLipschitzLoss`, `IsBoundedLoss`,
  `HasSecondMomentBounds`, `constUt`, `constU`, `constVt`, `constV`, `constW`, `constY`, `constZ`,
  `aomMatrix`, `constD1`, `constD2`, `zetaTwoConst`.
- Section 5 (`\label{sec:stability}`, `main.tex` lines 900–940): `adamwStep`, `adamwTraj`,
  `HasAdamWSecondMomentBounds`.

## Formalization Notes

Assumption (2) in Section 4 (`main.tex` line 524) is printed as the one-sided bound `f(x, z) ≤ M`,
whereas Appendix B (`main.tex` line 2037) uses `sup_{x, z} |f(x; z)| ≤ M`. Both `IsBoundedLoss`
(`|f(x, z)| ≤ M`) and `IsUpperBoundedLoss` (`f(x, z) ≤ M`) are defined here; see
`README.md#formalization-notes` and `Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset Set BigOperators

/-! ### Section 3.3: Coordinatewise Euclidean operations, discrete AOM, and ODE system -/

section AOMDefs

variable {Z : Type*} {d : ℕ}

/-- Coordinatewise square $u^2 \in \mathbb{R}^d$ on `EuclideanSpace ℝ (Fin d)`. -/
def vecSq (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (u.ofLp j) ^ 2)

/-- Unfolding identity for `vecSq`. -/
theorem vecSq_def (u : EuclideanSpace ℝ (Fin d)) :
    vecSq u = WithLp.toLp 2 (fun j ↦ (u.ofLp j) ^ 2) := rfl

@[simp, grind =]
theorem vecSq_ofLp (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (vecSq u).ofLp j = (u.ofLp j) ^ 2 := rfl

/-- Coordinatewise inverse square-root vector $(v + \epsilon)^{-1/2} \in \mathbb{R}^d$. -/
noncomputable def vecInvSqrtEps (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ 1 / Real.sqrt (v.ofLp j + ε))

/-- Unfolding identity for `vecInvSqrtEps`. -/
theorem vecInvSqrtEps_def (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    vecInvSqrtEps ε v = WithLp.toLp 2 (fun j ↦ 1 / Real.sqrt (v.ofLp j + ε)) := rfl

@[simp, grind =]
theorem vecInvSqrtEps_ofLp (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (vecInvSqrtEps ε v).ofLp j = 1 / Real.sqrt (v.ofLp j + ε) := rfl

/-- Coordinatewise preconditioned direction $m / \sqrt{v + \epsilon} \in \mathbb{R}^d$. -/
noncomputable def vecAdaptiveDir (ε : ℝ) (m v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ m.ofLp j / Real.sqrt (v.ofLp j + ε))

/-- Unfolding identity for `vecAdaptiveDir`. -/
theorem vecAdaptiveDir_def (ε : ℝ) (m v : EuclideanSpace ℝ (Fin d)) :
    vecAdaptiveDir ε m v = WithLp.toLp 2 (fun j ↦ m.ofLp j / Real.sqrt (v.ofLp j + ε)) := rfl

@[simp, grind =]
theorem vecAdaptiveDir_ofLp (ε : ℝ) (m v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (vecAdaptiveDir ε m v).ofLp j = m.ofLp j / Real.sqrt (v.ofLp j + ε) := rfl

/-- State `(x, m, v)` of a general discrete adaptive optimization method with first and second
moment accumulators. -/
@[ext]
structure AOMFullState (d : ℕ) where
  /-- Parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- First-moment iterate $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Second-moment iterate $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)

/-- General one-step discrete adaptive optimization update:
$m' = \alpha m + (1 - \alpha)\nabla f(x, z)$,
$v' = \beta v + (1 - \beta)\nabla f(x, z)^2$,
$x' = x - \eta m' / \sqrt{v' + \epsilon}$. -/
noncomputable def aomGeneralStep (α β η ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (z : Z)
    (st : AOMFullState d) : AOMFullState d :=
  let g := gradient (fun y ↦ f y z) st.x
  let mNext := α • st.m + (1 - α) • g
  let vNext := β • st.v + (1 - β) • vecSq g
  { x := st.x - η • vecAdaptiveDir ε mNext vNext
    m := mNext
    v := vNext }

/-- Unfolding identity for `aomGeneralStep`. -/
theorem aomGeneralStep_def (α β η ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (z : Z)
    (st : AOMFullState d) :
    aomGeneralStep α β η ε f z st =
      let g := gradient (fun y ↦ f y z) st.x
      let mNext := α • st.m + (1 - α) • g
      let vNext := β • st.v + (1 - β) • vecSq g
      { x := st.x - η • vecAdaptiveDir ε mNext vNext, m := mNext, v := vNext } := rfl

/-- Continuous-time ordinary differential equation system associated with adaptive optimization:
$\dot{m}(t) = p(t)(\nabla F(x(t)) - m(t))$,
$\dot{v}(t) = q(t)((\nabla F(x(t)))^2 - v(t))$,
$\dot{x}(t) = -m(t) / \sqrt{v(t) + \epsilon}$. -/
def IsAOMODESolution [MeasurableSpace Z] (P : Measure Z) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (p q : ℝ → ℝ) (ε : ℝ) (x m v : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℝ,
    HasDerivAt m (p t • (gradient (populationRisk P f) (x t) - m t)) t ∧
    HasDerivAt v (q t • (vecSq (gradient (populationRisk P f) (x t)) - v t)) t ∧
    HasDerivAt x (- vecAdaptiveDir ε (m t) (v t)) t

@[simp, grind =]
theorem isAOMODESolution_iff [MeasurableSpace Z] (P : Measure Z)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (p q : ℝ → ℝ) (ε : ℝ)
    (x m v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAOMODESolution P f p q ε x m v ↔
      ∀ t : ℝ,
        HasDerivAt m (p t • (gradient (populationRisk P f) (x t) - m t)) t ∧
        HasDerivAt v (q t • (vecSq (gradient (populationRisk P f) (x t)) - v t)) t ∧
        HasDerivAt x (- vecAdaptiveDir ε (m t) (v t)) t := Iff.rfl

/-! ### Section 4 & Section 5: Stochastic AOM (`α_t = 0`) and AdamW trajectories -/

/-- One-step update of stochastic adaptive optimization without heavy-ball momentum (`α_t = 0`) on
state `(x, v)`:
$v' = \beta v + (1 - \beta)\nabla f(x, z)^2$,
$x' = x - \eta \nabla f(x, z) / \sqrt{v' + \epsilon}$. -/
noncomputable def aomStep (η β ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (z : Z)
    (xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let g := gradient (fun y ↦ f y z) xv.1
  let vNext := β • xv.2 + (1 - β) • vecSq g
  (xv.1 - η • vecAdaptiveDir ε g vNext, vNext)

/-- Unfolding identity for `aomStep`. -/
theorem aomStep_def (η β ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (z : Z)
    (xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    aomStep η β ε f z xv =
      let g := gradient (fun y ↦ f y z) xv.1
      let vNext := β • xv.2 + (1 - β) • vecSq g
      (xv.1 - η • vecAdaptiveDir ε g vNext, vNext) := rfl

/-- Trajectory `(x_t, v_t)` of stochastic adaptive optimization (`α_t = 0`) starting from
`init = (x_0, v_0)` over sample `S` and random index stream `ω : ℕ → Fin n`. Transition `t ↦ t + 1`
applies 1-indexed schedule parameters `η (t + 1)` and `β (t + 1)`. -/
noncomputable def aomTraj {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (ω : ℕ → Fin n) : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => init
  | t + 1 => aomStep (η (t + 1)) (β (t + 1)) ε f (S (ω t)) (aomTraj η β ε f init S ω t)

@[simp, grind =]
theorem aomTraj_zero {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (ω : ℕ → Fin n) :
    aomTraj η β ε f init S ω 0 = init := rfl

@[simp, grind =]
theorem aomTraj_succ {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (ω : ℕ → Fin n) (t : ℕ) :
    aomTraj η β ε f init S ω (t + 1) =
      aomStep (η (t + 1)) (β (t + 1)) ε f (S (ω t)) (aomTraj η β ε f init S ω t) := rfl

/-- One-step update of AdamW (`α_t = 0` with decoupled weight decay parameter `lam`):
$v' = \beta v + (1 - \beta)\nabla f(x, z)^2$,
$x' = (1 - \eta \cdot \mathrm{lam}) x - \eta \nabla f(x, z) / \sqrt{v' + \epsilon}$. -/
noncomputable def adamwStep (η β lam ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (z : Z)
    (xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let g := gradient (fun y ↦ f y z) xv.1
  let vNext := β • xv.2 + (1 - β) • vecSq g
  ((1 - η * lam) • xv.1 - η • vecAdaptiveDir ε g vNext, vNext)

/-- Unfolding identity for `adamwStep`. -/
theorem adamwStep_def (η β lam ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (z : Z)
    (xv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    adamwStep η β lam ε f z xv =
      let g := gradient (fun y ↦ f y z) xv.1
      let vNext := β • xv.2 + (1 - β) • vecSq g
      ((1 - η * lam) • xv.1 - η • vecAdaptiveDir ε g vNext, vNext) := rfl

/-- Trajectory `(x_t, v_t)` of AdamW starting from `init = (x_0, v_0)` over sample `S` and random
index stream `ω : ℕ → Fin n`. -/
noncomputable def adamwTraj {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (ω : ℕ → Fin n) : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => init
  | t + 1 => adamwStep (η (t + 1)) (β (t + 1)) lam ε f (S (ω t))
      (adamwTraj η β lam ε f init S ω t)

@[simp, grind =]
theorem adamwTraj_zero {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (ω : ℕ → Fin n) :
    adamwTraj η β lam ε f init S ω 0 = init := rfl

@[simp, grind =]
theorem adamwTraj_succ {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (ω : ℕ → Fin n) (t : ℕ) :
    adamwTraj η β lam ε f init S ω (t + 1) =
      adamwStep (η (t + 1)) (β (t + 1)) lam ε f (S (ω t))
        (adamwTraj η β lam ε f init S ω t) := rfl

/-- Infinite product probability law on `ℕ → Fin n` drawing each step index uniformly and
independently from `Fin n`. -/
noncomputable def aomIndexMeasure (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n)))

/-- Unfolding identity for `aomIndexMeasure`. -/
theorem aomIndexMeasure_def (n : ℕ) :
    aomIndexMeasure n =
      Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n))) := rfl

/-- Instance certifying that `aomIndexMeasure n` is a probability measure for positive `n`. -/
instance instIsProbabilityMeasureAomIndexMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (aomIndexMeasure n) := by
  rw [aomIndexMeasure_def]
  infer_instance

/-- Two samples `S, S' : Fin n → Z` differ in at most the single coordinate `iStar : Fin n`. -/
def DifferAtOne {n : ℕ} (S S' : Fin n → Z) (iStar : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ iStar → S j = S' j

@[simp, grind =]
theorem differAtOne_iff {n : ℕ} (S S' : Fin n → Z) (iStar : Fin n) :
    DifferAtOne S S' iStar ↔ ∀ j : Fin n, j ≠ iStar → S j = S' j := Iff.rfl

/-- Parameter distance $\delta_t(\omega) = \|x_t(\omega) - x'_t(\omega)\|_2$ for state trajectories
`traj, traj'`. -/
noncomputable def paramDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Fin n) (t : ℕ) : ℝ :=
  ‖(traj ω t).1 - (traj' ω t).1‖

/-- Unfolding identity for `paramDist`. -/
theorem paramDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Fin n) (t : ℕ) :
    paramDist traj traj' ω t = ‖(traj ω t).1 - (traj' ω t).1‖ := rfl

/-- Second-moment distance $\sigma_t(\omega) = \|v_t(\omega) - v'_t(\omega)\|_2$ for state
trajectories `traj, traj'`. -/
noncomputable def secondMomentDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Fin n) (t : ℕ) : ℝ :=
  ‖(traj ω t).2 - (traj' ω t).2‖

/-- Unfolding identity for `secondMomentDist`. -/
theorem secondMomentDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Fin n) (t : ℕ) :
    secondMomentDist traj traj' ω t = ‖(traj ω t).2 - (traj' ω t).2‖ := rfl

/-- Event $\{\delta_{t_0} = 0\}$ where the parameter iterates coincide at step `t₀`. -/
def zeroParamDistEvent {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ : ℕ) : Set (ℕ → Fin n) :=
  {ω | paramDist traj traj' ω t₀ = 0}

/-- Event $\{\delta_{t_0} = 0 \wedge \sigma_{t_0} = 0\}$ where the full `(x, v)` states coincide at
step `t₀`. -/
def zeroStateDistEvent {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ : ℕ) : Set (ℕ → Fin n) :=
  {ω | paramDist traj traj' ω t₀ = 0 ∧ secondMomentDist traj traj' ω t₀ = 0}

/-- Event $\{I > t_0\}$ where none of the first `t₀` sampled indices `ω 0, ..., ω (t₀ - 1)` hits
the differing sample coordinate `iStar`. -/
def noHitEvent {n : ℕ} (iStar : Fin n) (t₀ : ℕ) : Set (ℕ → Fin n) :=
  {ω | ∀ s < t₀, ω s ≠ iStar}

/-- Conditional parameter distance $\Delta_t = \mathbb{E}[\delta_t \mid \delta_{t_0} = 0]$. -/
noncomputable def condParamDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : ℝ :=
  ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|zeroParamDistEvent traj traj' t₀]

/-- Unfolding identity for `condParamDist`. -/
theorem condParamDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) :
    condParamDist traj traj' t₀ t =
      ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|zeroParamDistEvent traj traj' t₀] := rfl

/-- Conditional second-moment distance $\Sigma_t = \mathbb{E}[\sigma_t \mid \delta_{t_0} = 0]$. -/
noncomputable def condSecondMomentDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : ℝ :=
  ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|zeroParamDistEvent traj traj' t₀]

/-- Unfolding identity for `condSecondMomentDist`. -/
theorem condSecondMomentDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) :
    condSecondMomentDist traj traj' t₀ t =
      ∫ ω, secondMomentDist traj traj' ω t
        ∂(aomIndexMeasure n)[|zeroParamDistEvent traj traj' t₀] := rfl

/-- Conditional parameter distance given full state coincidence `zeroStateDistEvent traj traj' t₀`.
-/
noncomputable def stateCondParamDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : ℝ :=
  ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|zeroStateDistEvent traj traj' t₀]

/-- Unfolding identity for `stateCondParamDist`. -/
theorem stateCondParamDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) :
    stateCondParamDist traj traj' t₀ t =
      ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|zeroStateDistEvent traj traj' t₀] := rfl

/-- Conditional second-moment distance given full state coincidence
`zeroStateDistEvent traj traj' t₀`. -/
noncomputable def stateCondSecondMomentDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) : ℝ :=
  ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|zeroStateDistEvent traj traj' t₀]

/-- Unfolding identity for `stateCondSecondMomentDist`. -/
theorem stateCondSecondMomentDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (t₀ t : ℕ) :
    stateCondSecondMomentDist traj traj' t₀ t =
      ∫ ω, secondMomentDist traj traj' ω t
        ∂(aomIndexMeasure n)[|zeroStateDistEvent traj traj' t₀] := rfl

/-- Conditional parameter distance given `noHitEvent iStar t₀`. -/
noncomputable def noHitCondParamDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (t₀ t : ℕ) : ℝ :=
  ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|noHitEvent iStar t₀]

/-- Unfolding identity for `noHitCondParamDist`. -/
theorem noHitCondParamDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (t₀ t : ℕ) :
    noHitCondParamDist traj traj' iStar t₀ t =
      ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|noHitEvent iStar t₀] := rfl

/-- Conditional second-moment distance given `noHitEvent iStar t₀`. -/
noncomputable def noHitCondSecondMomentDist {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (t₀ t : ℕ) : ℝ :=
  ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|noHitEvent iStar t₀]

/-- Unfolding identity for `noHitCondSecondMomentDist`. -/
theorem noHitCondSecondMomentDist_def {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (t₀ t : ℕ) :
    noHitCondSecondMomentDist traj traj' iStar t₀ t =
      ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|noHitEvent iStar t₀] := rfl

/-! ### Standing assumptions and Section 4/5 constants -/

/-- Smoothness and Lipschitz condition on per-example loss: for every `z`, `x ↦ f x z` is
differentiable, `μ`-Lipschitz in function value, and `L`-smooth in gradient. -/
def IsSmoothLipschitzLoss (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ L : ℝ) : Prop :=
  0 ≤ μ ∧ 0 ≤ L ∧
    (∀ z, Differentiable ℝ (fun x ↦ f x z)) ∧
    (∀ z x y, |f x z - f y z| ≤ μ * ‖x - y‖) ∧
    (∀ z x y, ‖gradient (fun x ↦ f x z) x - gradient (fun x ↦ f x z) y‖ ≤ L * ‖x - y‖)

@[simp, grind =]
theorem isSmoothLipschitzLoss_iff (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ L : ℝ) :
    IsSmoothLipschitzLoss f μ L ↔
      0 ≤ μ ∧ 0 ≤ L ∧
        (∀ z, Differentiable ℝ (fun x ↦ f x z)) ∧
        (∀ z x y, |f x z - f y z| ≤ μ * ‖x - y‖) ∧
        (∀ z x y, ‖gradient (fun x ↦ f x z) x - gradient (fun x ↦ f x z) y‖ ≤ L * ‖x - y‖) :=
  Iff.rfl

/-- `μ`-Lipschitz continuity of a differentiable loss `x ↦ f x z` implies uniform gradient norm
bound `‖gradient (fun y ↦ f y z) x‖ ≤ μ`. -/
theorem IsSmoothLipschitzLoss.norm_gradient_le {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (z : Z) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun y ↦ f y z) x‖ ≤ μ := by
  rcases hf with ⟨hμ, _, _, hlip, _⟩
  have hlip' : LipschitzWith (Real.toNNReal μ) (fun y ↦ f y z) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal μ hμ]
      exact hlip z a b
  have hfnorm : ‖fderiv ℝ (fun y ↦ f y z) x‖ ≤ μ := by
    simpa [Real.coe_toNNReal μ hμ] using norm_fderiv_le_of_lipschitz ℝ hlip'
  simpa [gradient, LinearIsometryEquiv.norm_map] using hfnorm

/-- Two-sided uniform boundedness condition on loss values: `0 < M` and `∀ x z, |f x z| ≤ M`. -/
def IsBoundedLoss (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ x z, |f x z| ≤ M

@[simp, grind =]
theorem isBoundedLoss_iff (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (M : ℝ) :
    IsBoundedLoss f M ↔ 0 < M ∧ ∀ x z, |f x z| ≤ M := Iff.rfl

/-- One-sided upper-bounded loss predicate: `0 < M` and `∀ x z, f x z ≤ M`. -/
def IsUpperBoundedLoss (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ x z, f x z ≤ M

@[simp, grind =]
theorem isUpperBoundedLoss_iff (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (M : ℝ) :
    IsUpperBoundedLoss f M ↔ 0 < M ∧ ∀ x z, f x z ≤ M := Iff.rfl

/-- Coordinatewise second-moment enclosure condition on two trajectories `traj, traj'`: for every
step `t ≥ 1`, all coordinates of the second-moment iterates lie in `[lam1, lam2]` with
`0 ≤ lam1, lam2`. -/
def HasSecondMomentBounds {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (lam1 lam2 : ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧
    ∀ (ω : ℕ → Fin n) (t : ℕ) (j : Fin d), 1 ≤ t →
      lam1 ≤ ((traj ω t).2).ofLp j ∧ ((traj ω t).2).ofLp j ≤ lam2 ∧
      lam1 ≤ ((traj' ω t).2).ofLp j ∧ ((traj' ω t).2).ofLp j ≤ lam2

@[simp, grind =]
theorem hasSecondMomentBounds_iff {n : ℕ}
    (traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (lam1 lam2 : ℝ) :
    HasSecondMomentBounds traj traj' lam1 lam2 ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧
        ∀ (ω : ℕ → Fin n) (t : ℕ) (j : Fin d), 1 ≤ t →
          lam1 ≤ ((traj ω t).2).ofLp j ∧ ((traj ω t).2).ofLp j ≤ lam2 ∧
          lam1 ≤ ((traj' ω t).2).ofLp j ∧ ((traj' ω t).2).ofLp j ≤ lam2 := Iff.rfl

/-- Specialization of `HasSecondMomentBounds` to `adamwTraj` trajectories. -/
abbrev HasAdamWSecondMomentBounds {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S S' : Fin n → Z)
    (lam1 lam2 : ℝ) : Prop :=
  HasSecondMomentBounds (adamwTraj η β lam ε f init S) (adamwTraj η β lam ε f init S') lam1 lam2

/-- Whenever `init.2` has coordinates in `[0, B]` and `β t ∈ [0, 1]` for all `t ≥ 1`, `aomTraj`
automatically maintains second-moment iterates inside `[0, max B (μ ^ 2)]`. -/
theorem hasSecondMomentBounds_aomTraj_zero {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L B : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (hB : 0 ≤ B)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit0 : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hinitB : ∀ j : Fin d, init.2.ofLp j ≤ B)
    (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1) (S S' : Fin n → Z) :
    HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S')
      0 (max B (μ ^ 2)) := by
  have hall : ∀ (S₀ : Fin n → Z) (ω : ℕ → Fin n) (t : ℕ) (j : Fin d),
      0 ≤ ((aomTraj η β ε f init S₀ ω t).2).ofLp j ∧
        ((aomTraj η β ε f init S₀ ω t).2).ofLp j ≤ max B (μ ^ 2) := by
    intro S₀ ω t
    induction t with
    | zero =>
      intro j
      exact ⟨hinit0 j, (hinitB j).trans (le_max_left _ _)⟩
    | succ t ih =>
      intro j
      obtain ⟨hβ0, hβ1⟩ := hβ (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
      obtain ⟨hv0, hvB⟩ := ih j
      have hgrad_le : ‖gradient (fun y ↦ f y (S₀ (ω t))) (aomTraj η β ε f init S₀ ω t).1‖ ≤ μ :=
        hf.norm_gradient_le _ _
      have hcoord_le :
          |(gradient (fun y ↦ f y (S₀ (ω t))) (aomTraj η β ε f init S₀ ω t).1).ofLp j| ≤ μ :=
        (PiLp.norm_apply_le _ j).trans hgrad_le
      have hsq_le :
          ((gradient (fun y ↦ f y (S₀ (ω t))) (aomTraj η β ε f init S₀ ω t).1).ofLp j) ^ 2 ≤
            max B (μ ^ 2) := by
        have h1 : ((gradient (fun y ↦ f y (S₀ (ω t)))
            (aomTraj η β ε f init S₀ ω t).1).ofLp j) ^ 2 ≤ μ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hf.1])
        exact h1.trans (le_max_right _ _)
      simp only [aomTraj_succ, aomStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecSq_ofLp]
      refine ⟨add_nonneg (mul_nonneg hβ0 hv0) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _)), ?_⟩
      calc β (t + 1) * ((aomTraj η β ε f init S₀ ω t).2).ofLp j +
            (1 - β (t + 1)) *
              ((gradient (fun y ↦ f y (S₀ (ω t))) (aomTraj η β ε f init S₀ ω t).1).ofLp j) ^ 2
        _ ≤ β (t + 1) * max B (μ ^ 2) + (1 - β (t + 1)) * max B (μ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hvB hβ0)
              (mul_le_mul_of_nonneg_left hsq_le (sub_nonneg.mpr hβ1))
        _ = max B (μ ^ 2) := by ring
  refine ⟨le_rfl, le_max_of_le_left hB, fun ω t j _ ↦ ?_⟩
  exact ⟨(hall S ω t j).1, (hall S ω t j).2, (hall S' ω t j).1, (hall S' ω t j).2⟩

/-- Time-dependent parameter-drift coefficient
$U_t = (1 - 1/n)\frac{L}{\sqrt{\mathrm{lam1} + \epsilon}}
  \left(1 + \frac{\mu^2(1 - \beta_t)}{\mathrm{lam1} + \epsilon}\right)$. -/
noncomputable def constUt (n : ℕ) (L μ lam1 ε βt : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - βt) / (lam1 + ε))

/-- Unfolding identity for `constUt`. -/
theorem constUt_def (n : ℕ) (L μ lam1 ε βt : ℝ) :
    constUt n L μ lam1 ε βt =
      (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - βt) / (lam1 + ε)) := rfl

/-- Time-independent upper parameter-drift coefficient
$U = (1 - 1/n)\frac{L}{\sqrt{\mathrm{lam1} + \epsilon}}
  \left(1 + \frac{\mu^2}{\mathrm{lam1} + \epsilon}\right)$. -/
noncomputable def constU (n : ℕ) (L μ lam1 ε : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 / (lam1 + ε))

/-- Unfolding identity for `constU`. -/
theorem constU_def (n : ℕ) (L μ lam1 ε : ℝ) :
    constU n L μ lam1 ε =
      (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 / (lam1 + ε)) := rfl

/-- Time-dependent second-moment-to-parameter coupling coefficient
$V_t = (1 - 1/n)\frac{\mu \beta_t}{2\sqrt{\mathrm{lam1} + \epsilon}(\mathrm{lam1} + \epsilon)}$. -/
noncomputable def constVt (n : ℕ) (μ lam1 ε βt : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * (μ * βt / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε)))

/-- Unfolding identity for `constVt`. -/
theorem constVt_def (n : ℕ) (μ lam1 ε βt : ℝ) :
    constVt n μ lam1 ε βt =
      (1 - 1 / (n : ℝ)) * (μ * βt / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) := rfl

/-- Time-independent upper second-moment-to-parameter coupling coefficient
$V = (1 - 1/n)\frac{\mu}{2\sqrt{\mathrm{lam1} + \epsilon}(\mathrm{lam1} + \epsilon)}$. -/
noncomputable def constV (n : ℕ) (μ lam1 ε : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * (μ / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε)))

/-- Unfolding identity for `constV`. -/
theorem constV_def (n : ℕ) (μ lam1 ε : ℝ) :
    constV n μ lam1 ε =
      (1 - 1 / (n : ℝ)) * (μ / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) := rfl

/-- Parameter-to-second-moment coupling coefficient $W = 2(1 - 1/n) L \mu$. -/
noncomputable def constW (n : ℕ) (L μ : ℝ) : ℝ :=
  2 * (1 - 1 / (n : ℝ)) * L * μ

/-- Unfolding identity for `constW`. -/
theorem constW_def (n : ℕ) (L μ : ℝ) : constW n L μ = 2 * (1 - 1 / (n : ℝ)) * L * μ := rfl

/-- Step-perturbation numerator $Y = 2\mu / \sqrt{\mathrm{lam1} + \epsilon}$. -/
noncomputable def constY (μ lam1 ε : ℝ) : ℝ :=
  2 * μ / Real.sqrt (lam1 + ε)

/-- Unfolding identity for `constY`. -/
theorem constY_def (μ lam1 ε : ℝ) : constY μ lam1 ε = 2 * μ / Real.sqrt (lam1 + ε) := rfl

/-- Second-moment step-perturbation numerator $Z = 2\mu^2$. -/
def constZ (μ : ℝ) : ℝ :=
  2 * μ ^ 2

/-- Unfolding identity for `constZ`. -/
theorem constZ_def (μ : ℝ) : constZ μ = 2 * μ ^ 2 := rfl

/-- Two-by-two state-distance transition matrix
$A_t = \begin{bmatrix} 1 + \eta_t U_t & \eta_t V_t \\ (1 - \beta_t) W & \beta_t \end{bmatrix}$. -/
noncomputable def aomMatrix (n : ℕ) (L μ lam1 ε ηt βt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 + ηt * constUt n L μ lam1 ε βt
    | 0, 1 => ηt * constVt n μ lam1 ε βt
    | 1, 0 => (1 - βt) * constW n L μ
    | 1, 1 => βt

@[simp, grind =]
theorem aomMatrix_00 (n : ℕ) (L μ lam1 ε ηt βt : ℝ) :
    aomMatrix n L μ lam1 ε ηt βt 0 0 = 1 + ηt * constUt n L μ lam1 ε βt := rfl

@[simp, grind =]
theorem aomMatrix_01 (n : ℕ) (L μ lam1 ε ηt βt : ℝ) :
    aomMatrix n L μ lam1 ε ηt βt 0 1 = ηt * constVt n μ lam1 ε βt := rfl

@[simp, grind =]
theorem aomMatrix_10 (n : ℕ) (L μ lam1 ε ηt βt : ℝ) :
    aomMatrix n L μ lam1 ε ηt βt 1 0 = (1 - βt) * constW n L μ := rfl

@[simp, grind =]
theorem aomMatrix_11 (n : ℕ) (L μ lam1 ε ηt βt : ℝ) :
    aomMatrix n L μ lam1 ε ηt βt 1 1 = βt := rfl

/-- Quadratic matrix-norm constant $D_1 = U^2 + V^2$. -/
noncomputable def constD1 (n : ℕ) (L μ lam1 ε : ℝ) : ℝ :=
  (constU n L μ lam1 ε) ^ 2 + (constV n μ lam1 ε) ^ 2

/-- Unfolding identity for `constD1`. -/
theorem constD1_def (n : ℕ) (L μ lam1 ε : ℝ) :
    constD1 n L μ lam1 ε = (constU n L μ lam1 ε) ^ 2 + (constV n μ lam1 ε) ^ 2 := rfl

/-- Momentum matrix-norm constant $D_2 = \sqrt{W^2 + 1} + \frac{1}{2}(W^2 + 1)$. -/
noncomputable def constD2 (n : ℕ) (L μ : ℝ) : ℝ :=
  Real.sqrt ((constW n L μ) ^ 2 + 1) + ((constW n L μ) ^ 2 + 1) / 2

/-- Unfolding identity for `constD2`. -/
theorem constD2_def (n : ℕ) (L μ : ℝ) :
    constD2 n L μ = Real.sqrt ((constW n L μ) ^ 2 + 1) + ((constW n L μ) ^ 2 + 1) / 2 := rfl

/-- Convergent reciprocal-square constant $\gamma = \sum_{k=1}^\infty \frac{1}{k^2}$. -/
noncomputable def zetaTwoConst : ℝ :=
  ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2)

/-- Unfolding identity for `zetaTwoConst`. -/
theorem zetaTwoConst_def : zetaTwoConst = ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) := rfl

/-- Summability of the reciprocal-square series defining `zetaTwoConst`. -/
theorem summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) := by
  have h : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine ((summable_nat_add_iff 1).mpr h).congr fun k ↦ ?_
  push_cast
  rfl

/-- Strict positivity of `zetaTwoConst`. -/
theorem zetaTwoConst_pos : 0 < zetaTwoConst := by
  rw [zetaTwoConst_def]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((((0 : ℕ) : ℝ) + 1) ^ 2))
    (summable_inv_succ_sq.le_tsum 0 fun k _ ↦ by positivity)

end AOMDefs

end Papers.arxiv_2211_03970
