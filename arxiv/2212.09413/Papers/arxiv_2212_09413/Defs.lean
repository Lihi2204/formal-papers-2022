/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Marten van Dijk, "Gradient
   Descent-Type Methods: Background and Simple Unified Convergence Analysis", arXiv:2212.09413,
   https://arxiv.org/abs/2212.09413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# Shared Definitions for Gradient Descent-Type Methods and Unified Convergence Analysis

Core definitions, structural predicates, iterative templates, stochastic variance-reduced gradient
estimators, concrete optimization models, and API lemmas for Tran-Dinh and van Dijk, *Gradient
Descent-Type Methods -- Background and Simple Unified Convergence Analysis* (`arXiv:2212.09413`).

## Main declarations

- **Structure assumptions**: `IsLipschitzObj`, `IsMuConvex`, `IsHolderUniformConvex`,
  `IsStarStronglyConvex`, `IsSharpAt`, `HasQuadraticGrowth`, `HasErrorBound`,
  `IsDescentDirection`, `IsStrictlyDescent`, `IsApproxNewtonDir`.
- **Algorithmic schemes**: `gdIter`, `steepestDescentSeq`, `momentumPair`, `momentumIter`,
  `nesterovThreeStep`, `nesterovThreeSeq`, `nagW`, `nagZ`, `nagU`, `nesterovMomentumState`,
  `nesterovMomentumW`, `nesterovMomentumZ`, `dualAvgObj`, `dualAvgClosedForm`, `weightedAvg`,
  `uniformAvg`, `oracleComplexity`.
- **Unified recursive frameworks**: `IsRecursiveEst`, `IsStochRecursiveEst`.
- **Stochastic methods & estimators**: `IsAvgSmoothStoch`, `minibatchGrad`, `svrgEst`,
  `sarahEst`, `hybridEst`, `sgdIter`, `doubleToSingleIndex`.
- **Concrete objective models**: `leastSquaresObj`, `leastSquaresGrad`, `logisticRegObj`,
  `logisticRegGrad`, `quadFormObj`, `quadFormGrad`, `smoothedNormObj`, `coerciveLipObj`,
  `glmFiniteSumObj`.

## Source correspondence

Corresponds to definitions and algorithmic equations in `main.tex`
(`arXiv:2212.09413`):
- Section 1: optimization models (`leastSquaresObj`, `logisticRegObj`,
  `quadFormObj`, `coerciveLipObj`), coercivity (`TauCeti.IsCoercive`).
- Section 2: `\eqref{eq:gd_main_iter}`,
  `\eqref{eq:gd_scheme0}`, `\eqref{eq:prox_oper}`, `\eqref{eq:momentum_scheme}`,
  `\eqref{eq:nest_scheme}`, `\eqref{eq:dual_averg}`, `\eqref{eq:Lipschitz_continuity}`,
  `\eqref{eq:L_smoothness}`, `\eqref{eq:convexity}`, `\eqref{eq:averaging_sq}`,
  `\eqref{eq:recursive_est}`, `\eqref{eq:oracle_complexity}`.
- Section 3: Algorithm `\ref{alg:A1}`,
  `\eqref{eq:sgd_update}`, `\eqref{eq:svrg_estimator}`, `\eqref{eq:sarah_estimator}`,
  `\eqref{eq:hybrid_estimator}`, `\eqref{eq:recursive_est2}`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for source discrepancies
documented and repaired in the analysis modules.
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_09413

/-! ### 1. Structural assumptions and search-direction predicates -/

section NormedStructures

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Global `M`-Lipschitz continuity of an objective `F`: `|F w - F w'| ≤ M * ‖w - w'‖`
for all `w, w' : E` (equation `\eqref{eq:Lipschitz_continuity}`). -/
def IsLipschitzObj (M : ℝ) (F : E → ℝ) : Prop :=
  ∀ w w' : E, |F w - F w'| ≤ M * ‖w - w'‖

/-- Definitional unfolding of `IsLipschitzObj`. -/
theorem isLipschitzObj_def (M : ℝ) (F : E → ℝ) :
    IsLipschitzObj M F = ∀ w w' : E, |F w - F w'| ≤ M * ‖w - w'‖ := by
  rfl

/-- Characterization of `IsLipschitzObj`. -/
@[simp]
theorem isLipschitzObj_iff {M : ℝ} {F : E → ℝ} :
    IsLipschitzObj M F ↔ ∀ w w' : E, |F w - F w'| ≤ M * ‖w - w'‖ := by
  rw [isLipschitzObj_def]

/-- Order-`ν` growth/sharpness condition at `wStar`: `γ / ν * ‖w - wStar‖ ^ ν ≤ F w - F wStar`
(`ν = 1` gives sharpness; `ν = 2` gives quadratic growth). -/
def IsSharpAt (γ ν : ℝ) (F : E → ℝ) (wStar : E) : Prop :=
  ∀ w : E, γ / ν * ‖w - wStar‖ ^ ν ≤ F w - F wStar

/-- Definitional unfolding of `IsSharpAt`. -/
theorem isSharpAt_def (γ ν : ℝ) (F : E → ℝ) (wStar : E) :
    IsSharpAt γ ν F wStar = ∀ w : E, γ / ν * ‖w - wStar‖ ^ ν ≤ F w - F wStar := by
  rfl

/-- Characterization of `IsSharpAt`. -/
@[simp]
theorem isSharpAt_iff {γ ν : ℝ} {F : E → ℝ} {wStar : E} :
    IsSharpAt γ ν F wStar ↔ ∀ w : E, γ / ν * ‖w - wStar‖ ^ ν ≤ F w - F wStar := by
  rw [isSharpAt_def]

/-- Quadratic growth property with parameter `γ`: `γ / 2 * ‖w - wStar‖ ^ 2 ≤ F w - F wStar`. -/
def HasQuadraticGrowth (γ : ℝ) (F : E → ℝ) (wStar : E) : Prop :=
  ∀ w : E, γ / 2 * ‖w - wStar‖ ^ 2 ≤ F w - F wStar

/-- Definitional unfolding of `HasQuadraticGrowth`. -/
theorem hasQuadraticGrowth_def (γ : ℝ) (F : E → ℝ) (wStar : E) :
    HasQuadraticGrowth γ F wStar =
      ∀ w : E, γ / 2 * ‖w - wStar‖ ^ 2 ≤ F w - F wStar := by
  rfl

/-- Characterization of `HasQuadraticGrowth`. -/
@[simp]
theorem hasQuadraticGrowth_iff {γ : ℝ} {F : E → ℝ} {wStar : E} :
    HasQuadraticGrowth γ F wStar ↔
      ∀ w : E, γ / 2 * ‖w - wStar‖ ^ 2 ≤ F w - F wStar := by
  rw [hasQuadraticGrowth_def]

/-- Error bound condition at `wStar`: `‖w - wStar‖ ≤ γ * ‖g w‖` for all `w : E`. -/
def HasErrorBound (γ : ℝ) (g : E → E) (wStar : E) : Prop :=
  ∀ w : E, ‖w - wStar‖ ≤ γ * ‖g w‖

/-- Definitional unfolding of `HasErrorBound`. -/
theorem hasErrorBound_def (γ : ℝ) (g : E → E) (wStar : E) :
    HasErrorBound γ g wStar = ∀ w : E, ‖w - wStar‖ ≤ γ * ‖g w‖ := by
  rfl

/-- Characterization of `HasErrorBound`. -/
@[simp]
theorem hasErrorBound_iff {γ : ℝ} {g : E → E} {wStar : E} :
    HasErrorBound γ g wStar ↔ ∀ w : E, ‖w - wStar‖ ≤ γ * ‖g w‖ := by
  rw [hasErrorBound_def]

end NormedStructures

section InnerStructures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General `μ`-convexity of `F` with gradient/subgradient field `g` (covering convex `μ = 0`,
strongly convex `μ > 0`, and weakly convex `μ < 0`; equation `\eqref{eq:convexity}`). -/
def IsMuConvex (μ : ℝ) (F : E → ℝ) (g : E → E) : Prop :=
  ∀ w wHat : E, F w + ⟪g w, wHat - w⟫_ℝ + μ / 2 * ‖wHat - w‖ ^ 2 ≤ F wHat

/-- Definitional unfolding of `IsMuConvex`. -/
theorem isMuConvex_def (μ : ℝ) (F : E → ℝ) (g : E → E) :
    IsMuConvex μ F g =
      ∀ w wHat : E, F w + ⟪g w, wHat - w⟫_ℝ + μ / 2 * ‖wHat - w‖ ^ 2 ≤ F wHat := by
  rfl

/-- Characterization of `IsMuConvex`. -/
@[simp]
theorem isMuConvex_iff {μ : ℝ} {F : E → ℝ} {g : E → E} :
    IsMuConvex μ F g ↔
      ∀ w wHat : E, F w + ⟪g w, wHat - w⟫_ℝ + μ / 2 * ‖wHat - w‖ ^ 2 ≤ F wHat := by
  rw [isMuConvex_def]

/-- `μ`-Hölder uniform convexity of order `ν` (`ν ≥ 1`). -/
def IsHolderUniformConvex (μ ν : ℝ) (F : E → ℝ) (g : E → E) : Prop :=
  ∀ w w' : E, F w + ⟪g w, w' - w⟫_ℝ + μ / ν * ‖w' - w‖ ^ ν ≤ F w'

/-- Definitional unfolding of `IsHolderUniformConvex`. -/
theorem isHolderUniformConvex_def (μ ν : ℝ) (F : E → ℝ) (g : E → E) :
    IsHolderUniformConvex μ ν F g =
      ∀ w w' : E, F w + ⟪g w, w' - w⟫_ℝ + μ / ν * ‖w' - w‖ ^ ν ≤ F w' := by
  rfl

/-- Characterization of `IsHolderUniformConvex`. -/
@[simp]
theorem isHolderUniformConvex_iff {μ ν : ℝ} {F : E → ℝ} {g : E → E} :
    IsHolderUniformConvex μ ν F g ↔
      ∀ w w' : E, F w + ⟪g w, w' - w⟫_ℝ + μ / ν * ‖w' - w‖ ^ ν ≤ F w' := by
  rw [isHolderUniformConvex_def]

/-- `μ`-star strong convexity at a reference minimizer `wStar`. -/
def IsStarStronglyConvex (μ : ℝ) (F : E → ℝ) (g : E → E) (wStar : E) : Prop :=
  ∀ w' : E, F wStar + ⟪g wStar, w' - wStar⟫_ℝ + μ / 2 * ‖w' - wStar‖ ^ 2 ≤ F w'

/-- Definitional unfolding of `IsStarStronglyConvex`. -/
theorem isStarStronglyConvex_def (μ : ℝ) (F : E → ℝ) (g : E → E) (wStar : E) :
    IsStarStronglyConvex μ F g wStar =
      ∀ w' : E, F wStar + ⟪g wStar, w' - wStar⟫_ℝ + μ / 2 * ‖w' - wStar‖ ^ 2 ≤ F w' := by
  rfl

/-- Characterization of `IsStarStronglyConvex`. -/
@[simp]
theorem isStarStronglyConvex_iff {μ : ℝ} {F : E → ℝ} {g : E → E} {wStar : E} :
    IsStarStronglyConvex μ F g wStar ↔
      ∀ w' : E, F wStar + ⟪g wStar, w' - wStar⟫_ℝ + μ / 2 * ‖w' - wStar‖ ^ 2 ≤ F w' := by
  rw [isStarStronglyConvex_def]

/-- Descent direction at `w`: `⟪g w, d⟫_ℝ < 0`. -/
def IsDescentDirection (g : E → E) (w d : E) : Prop :=
  ⟪g w, d⟫_ℝ < 0

/-- Definitional unfolding of `IsDescentDirection`. -/
theorem isDescentDirection_def (g : E → E) (w d : E) :
    IsDescentDirection g w d = (⟪g w, d⟫_ℝ < 0) := by
  rfl

/-- Characterization of `IsDescentDirection`. -/
@[simp]
theorem isDescentDirection_iff {g : E → E} {w d : E} :
    IsDescentDirection g w d ↔ ⟪g w, d⟫_ℝ < 0 := by
  rw [isDescentDirection_def]

/-- Strictly descent direction at `w` with constant `c > 0`:
`0 < c ∧ ⟪g w, d⟫_ℝ ≤ -c * ‖g w‖ ^ 2`. -/
def IsStrictlyDescent (g : E → E) (w d : E) (c : ℝ) : Prop :=
  0 < c ∧ ⟪g w, d⟫_ℝ ≤ -c * ‖g w‖ ^ 2

/-- Definitional unfolding of `IsStrictlyDescent`. -/
theorem isStrictlyDescent_def (g : E → E) (w d : E) (c : ℝ) :
    IsStrictlyDescent g w d c = (0 < c ∧ ⟪g w, d⟫_ℝ ≤ -c * ‖g w‖ ^ 2) := by
  rfl

/-- Characterization of `IsStrictlyDescent`. -/
@[simp]
theorem isStrictlyDescent_iff {g : E → E} {w d : E} {c : ℝ} :
    IsStrictlyDescent g w d c ↔ 0 < c ∧ ⟪g w, d⟫_ℝ ≤ -c * ‖g w‖ ^ 2 := by
  rw [isStrictlyDescent_def]

/-- Inexact Newton-type residual criterion `‖B d + g w‖ ≤ c * ‖d‖` with `0 < c`. -/
def IsApproxNewtonDir (B : E →L[ℝ] E) (g : E → E) (w d : E) (c : ℝ) : Prop :=
  0 < c ∧ ‖B d + g w‖ ≤ c * ‖d‖

/-- Definitional unfolding of `IsApproxNewtonDir`. -/
theorem isApproxNewtonDir_def (B : E →L[ℝ] E) (g : E → E) (w d : E) (c : ℝ) :
    IsApproxNewtonDir B g w d c = (0 < c ∧ ‖B d + g w‖ ≤ c * ‖d‖) := by
  rfl

/-- Characterization of `IsApproxNewtonDir`. -/
@[simp]
theorem isApproxNewtonDir_iff {B : E →L[ℝ] E} {g : E → E} {w d : E} {c : ℝ} :
    IsApproxNewtonDir B g w d c ↔ 0 < c ∧ ‖B d + g w‖ ≤ c * ‖d‖ := by
  rw [isApproxNewtonDir_def]

end InnerStructures

/-! ### 2. General GD-type schemes, momentum, Nesterov acceleration, and dual averaging -/

section VectorSchemes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General projected gradient-type update sequence `w^{t+1} = P (w^t + η_t • d_t)`
(equation `\eqref{eq:gd_main_iter}`). -/
def gdIter (P : E → E) (η : ℕ → ℝ) (d : ℕ → E → E) (w0 : E) : ℕ → E
  | 0 => w0
  | t + 1 => P (gdIter P η d w0 t + η t • d t (gdIter P η d w0 t))

/-- Initial iterate of `gdIter`. -/
@[simp]
theorem gdIter_zero (P : E → E) (η : ℕ → ℝ) (d : ℕ → E → E) (w0 : E) :
    gdIter P η d w0 0 = w0 := by
  rfl

/-- Successor step of `gdIter`. -/
@[simp]
theorem gdIter_succ (P : E → E) (η : ℕ → ℝ) (d : ℕ → E → E) (w0 : E) (t : ℕ) :
    gdIter P η d w0 (t + 1) =
      P (gdIter P η d w0 t + η t • d t (gdIter P η d w0 t)) := by
  rfl

/-- Unfolding definition of `gdIter`. -/
theorem gdIter_def (P : E → E) (η : ℕ → ℝ) (d : ℕ → E → E) (w0 : E) (t : ℕ) :
    gdIter P η d w0 t =
      Nat.casesOn t w0 (fun k ↦ P (gdIter P η d w0 k + η k • d k (gdIter P η d w0 k))) := by
  cases t <;> rfl

/-- Unconstrained steepest descent sequence `w^{t+1} = w^t - η_t • g(w^t)`
(equation `\eqref{eq:gd_scheme0}`). -/
def steepestDescentSeq (g : E → E) (η : ℕ → ℝ) (w0 : E) : ℕ → E
  | 0 => w0
  | t + 1 => steepestDescentSeq g η w0 t - η t • g (steepestDescentSeq g η w0 t)

/-- Initial iterate of `steepestDescentSeq`. -/
@[simp]
theorem steepestDescentSeq_zero (g : E → E) (η : ℕ → ℝ) (w0 : E) :
    steepestDescentSeq g η w0 0 = w0 := by
  rfl

/-- Successor step of `steepestDescentSeq`. -/
@[simp]
theorem steepestDescentSeq_succ (g : E → E) (η : ℕ → ℝ) (w0 : E) (t : ℕ) :
    steepestDescentSeq g η w0 (t + 1) =
      steepestDescentSeq g η w0 t - η t • g (steepestDescentSeq g η w0 t) := by
  rfl

/-- Unfolding definition of `steepestDescentSeq`. -/
theorem steepestDescentSeq_def (g : E → E) (η : ℕ → ℝ) (w0 : E) (t : ℕ) :
    steepestDescentSeq g η w0 t =
      Nat.casesOn t w0
        (fun k ↦ steepestDescentSeq g η w0 k - η k • g (steepestDescentSeq g η w0 k)) := by
  cases t <;> rfl

/-- Heavy-ball / inertial pair `(w^t, w^{t-1})` for the momentum update
`w^{t+1} = w^t + η_t • d_t + β_t • (w^t - w^{t-1})` (equation `\eqref{eq:momentum_scheme}`). -/
def momentumPair (η β : ℕ → ℝ) (d : ℕ → E → E) (w0 wNeg1 : E) : ℕ → E × E
  | 0 => (w0, wNeg1)
  | t + 1 =>
    let p := momentumPair η β d w0 wNeg1 t
    (p.1 + η t • d t p.1 + β t • (p.1 - p.2), p.1)

/-- Initial pair of `momentumPair`. -/
@[simp]
theorem momentumPair_zero (η β : ℕ → ℝ) (d : ℕ → E → E) (w0 wNeg1 : E) :
    momentumPair η β d w0 wNeg1 0 = (w0, wNeg1) := by
  rfl

/-- Successor pair of `momentumPair`. -/
@[simp]
theorem momentumPair_succ (η β : ℕ → ℝ) (d : ℕ → E → E) (w0 wNeg1 : E) (t : ℕ) :
    momentumPair η β d w0 wNeg1 (t + 1) =
      ((momentumPair η β d w0 wNeg1 t).1 +
          η t • d t (momentumPair η β d w0 wNeg1 t).1 +
          β t • ((momentumPair η β d w0 wNeg1 t).1 - (momentumPair η β d w0 wNeg1 t).2),
        (momentumPair η β d w0 wNeg1 t).1) := by
  rfl

/-- Iterate `w^t` of the momentum scheme `\eqref{eq:momentum_scheme}`. -/
def momentumIter (η β : ℕ → ℝ) (d : ℕ → E → E) (w0 wNeg1 : E) (t : ℕ) : E :=
  (momentumPair η β d w0 wNeg1 t).1

/-- Definitional unfolding of `momentumIter`. -/
theorem momentumIter_def (η β : ℕ → ℝ) (d : ℕ → E → E) (w0 wNeg1 : E) (t : ℕ) :
    momentumIter η β d w0 wNeg1 t = (momentumPair η β d w0 wNeg1 t).1 := by
  rfl

/-- Initial iterate of `momentumIter`. -/
@[simp]
theorem momentumIter_zero (η β : ℕ → ℝ) (d : ℕ → E → E) (w0 wNeg1 : E) :
    momentumIter η β d w0 wNeg1 0 = w0 := by
  rfl

/-- One-step update of Nesterov's three-sequence `(w, z, u)` scheme in Section 2.7(e):
`z^t = (1 - 1/θ_t) w^t + (1/θ_t) u^t`, `w^{t+1} = z^t - (1/L) g(z^t)`,
`u^{t+1} = u^t - (θ_t/L) g(z^t)`. -/
def nesterovThreeStep (g : E → E) (L θt : ℝ) (w u : E) : E × E × E :=
  let z := (1 - 1 / θt) • w + (1 / θt) • u
  let wNext := z - (1 / L) • g z
  let uNext := u - (θt / L) • g z
  (wNext, z, uNext)

/-- Definitional unfolding of `nesterovThreeStep`. -/
theorem nesterovThreeStep_def (g : E → E) (L θt : ℝ) (w u : E) :
    nesterovThreeStep g L θt w u =
      ((1 - 1 / θt) • w + (1 / θt) • u - (1 / L) • g ((1 - 1 / θt) • w + (1 / θt) • u),
       (1 - 1 / θt) • w + (1 / θt) • u,
       u - (θt / L) • g ((1 - 1 / θt) • w + (1 / θt) • u)) := by
  rfl

/-- Three-sequence Nesterov trajectory storing `(w^t, u^t)`. -/
def nesterovThreeSeq (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) : ℕ → E × E
  | 0 => (w0, u0)
  | t + 1 =>
    let cur := nesterovThreeSeq g L θ w0 u0 t
    let step := nesterovThreeStep g L (θ t) cur.1 cur.2
    (step.1, step.2.2)

/-- Initial pair of `nesterovThreeSeq`. -/
@[simp]
theorem nesterovThreeSeq_zero (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) :
    nesterovThreeSeq g L θ w0 u0 0 = (w0, u0) := by
  rfl

/-- Successor pair of `nesterovThreeSeq`. -/
@[simp]
theorem nesterovThreeSeq_succ (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) :
    nesterovThreeSeq g L θ w0 u0 (t + 1) =
      let cur := nesterovThreeSeq g L θ w0 u0 t
      let step := nesterovThreeStep g L (θ t) cur.1 cur.2
      (step.1, step.2.2) := by
  rfl

/-- Primary iterate `w^t` of the three-sequence Nesterov scheme. -/
def nagW (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) : E :=
  (nesterovThreeSeq g L θ w0 u0 t).1

/-- Definitional unfolding of `nagW`. -/
theorem nagW_def (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) :
    nagW g L θ w0 u0 t = (nesterovThreeSeq g L θ w0 u0 t).1 := by
  rfl

/-- Auxiliary iterate `u^t` of the three-sequence Nesterov scheme. -/
def nagU (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) : E :=
  (nesterovThreeSeq g L θ w0 u0 t).2

/-- Definitional unfolding of `nagU`. -/
theorem nagU_def (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) :
    nagU g L θ w0 u0 t = (nesterovThreeSeq g L θ w0 u0 t).2 := by
  rfl

/-- Extrapolated point `z^t = (1 - 1/θ_t) w^t + (1/θ_t) u^t` of three-sequence Nesterov. -/
def nagZ (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) : E :=
  (1 - 1 / θ t) • nagW g L θ w0 u0 t + (1 / θ t) • nagU g L θ w0 u0 t

/-- Definitional unfolding of `nagZ`. -/
theorem nagZ_def (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) :
    nagZ g L θ w0 u0 t =
      (1 - 1 / θ t) • nagW g L θ w0 u0 t + (1 / θ t) • nagU g L θ w0 u0 t := by
  rfl

/-- Initial `w^0` of `nagW`. -/
@[simp]
theorem nagW_zero (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) :
    nagW g L θ w0 u0 0 = w0 := by
  rfl

/-- Initial `u^0` of `nagU`. -/
@[simp]
theorem nagU_zero (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) :
    nagU g L θ w0 u0 0 = u0 := by
  rfl

/-- Gradient update `w^{t+1} = z^t - (1/L) g(z^t)` for `nagW`. -/
@[simp]
theorem nagW_succ (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) :
    nagW g L θ w0 u0 (t + 1) = nagZ g L θ w0 u0 t - (1 / L) • g (nagZ g L θ w0 u0 t) := by
  rfl

/-- Auxiliary update `u^{t+1} = u^t - (θ_t/L) g(z^t)` for `nagU`. -/
@[simp]
theorem nagU_succ (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (w0 u0 : E) (t : ℕ) :
    nagU g L θ w0 u0 (t + 1) = nagU g L θ w0 u0 t - (θ t / L) • g (nagZ g L θ w0 u0 t) := by
  rfl

/-- Momentum state `(w^t, z^t)` of Nesterov's accelerated gradient scheme
`\eqref{eq:acc_gd_scheme}`: `z^0 = w^0`, `w^{t+1} = z^t - (1/L) g(z^t)`,
`z^{t+1} = w^{t+1} + β_{t+1} (w^{t+1} - w^t)`. -/
def nesterovMomentumState (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) : ℕ → E × E
  | 0 => (w0, w0)
  | t + 1 =>
    let cur := nesterovMomentumState g L β w0 t
    let wNext := cur.2 - (1 / L) • g cur.2
    let zNext := wNext + β (t + 1) • (wNext - cur.1)
    (wNext, zNext)

/-- Initial state of `nesterovMomentumState`. -/
@[simp]
theorem nesterovMomentumState_zero (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) :
    nesterovMomentumState g L β w0 0 = (w0, w0) := by
  rfl

/-- Primary iterate `w^t` of `nesterovMomentumState`. -/
def nesterovMomentumW (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) (t : ℕ) : E :=
  (nesterovMomentumState g L β w0 t).1

/-- Definitional unfolding of `nesterovMomentumW`. -/
theorem nesterovMomentumW_def (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) (t : ℕ) :
    nesterovMomentumW g L β w0 t = (nesterovMomentumState g L β w0 t).1 := by
  rfl

/-- Extrapolated iterate `z^t` of `nesterovMomentumState`. -/
def nesterovMomentumZ (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) (t : ℕ) : E :=
  (nesterovMomentumState g L β w0 t).2

/-- Definitional unfolding of `nesterovMomentumZ`. -/
theorem nesterovMomentumZ_def (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) (t : ℕ) :
    nesterovMomentumZ g L β w0 t = (nesterovMomentumState g L β w0 t).2 := by
  rfl

/-- Initial `w^0` of `nesterovMomentumW`. -/
@[simp]
theorem nesterovMomentumW_zero (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) :
    nesterovMomentumW g L β w0 0 = w0 := by
  rfl

/-- Initial `z^0` of `nesterovMomentumZ`. -/
@[simp]
theorem nesterovMomentumZ_zero (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) :
    nesterovMomentumZ g L β w0 0 = w0 := by
  rfl

/-- Successor `w^{t+1}` of `nesterovMomentumW`. -/
@[simp]
theorem nesterovMomentumW_succ (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) (t : ℕ) :
    nesterovMomentumW g L β w0 (t + 1) =
      nesterovMomentumZ g L β w0 t - (1 / L) • g (nesterovMomentumZ g L β w0 t) := by
  rfl

/-- Successor `z^{t+1}` of `nesterovMomentumZ`. -/
@[simp]
theorem nesterovMomentumZ_succ (g : E → E) (L : ℝ) (β : ℕ → ℝ) (w0 : E) (t : ℕ) :
    nesterovMomentumZ g L β w0 (t + 1) =
      nesterovMomentumW g L β w0 (t + 1) +
        β (t + 1) • (nesterovMomentumW g L β w0 (t + 1) - nesterovMomentumW g L β w0 t) := by
  rfl

/-- Euclidean closed-form dual averaging iterate `w^{t+1} = w^0 - η_t • ∑_{j=0}^t γ_j • g^j`
(Section 2.5, line 348). -/
def dualAvgClosedForm (w0 : E) (g : ℕ → E) (γ η : ℕ → ℝ) (t : ℕ) : E :=
  w0 - η t • ∑ j ∈ Finset.range (t + 1), γ j • g j

/-- Definitional unfolding of `dualAvgClosedForm`. -/
theorem dualAvgClosedForm_def (w0 : E) (g : ℕ → E) (γ η : ℕ → ℝ) (t : ℕ) :
    dualAvgClosedForm w0 g γ η t =
      w0 - η t • ∑ j ∈ Finset.range (t + 1), γ j • g j := by
  rfl

/-- Weighted iterate average `(∑_{t=0}^T γ_t)⁻¹ • ∑_{t=0}^T γ_t • w_t`
(equation `\eqref{eq:averaging_sq}`). -/
def weightedAvg (w : ℕ → E) (γ : ℕ → ℝ) (T : ℕ) : E :=
  (∑ t ∈ Finset.range (T + 1), γ t)⁻¹ • ∑ t ∈ Finset.range (T + 1), γ t • w t

/-- Definitional unfolding of `weightedAvg`. -/
theorem weightedAvg_def (w : ℕ → E) (γ : ℕ → ℝ) (T : ℕ) :
    weightedAvg w γ T =
      (∑ t ∈ Finset.range (T + 1), γ t)⁻¹ • ∑ t ∈ Finset.range (T + 1), γ t • w t := by
  rfl

/-- Uniform iterate average `((T + 1 : ℝ))⁻¹ • ∑_{t=0}^T w_t`
(equation `\eqref{eq:averaging_sq}`). -/
def uniformAvg (w : ℕ → E) (T : ℕ) : E :=
  ((T + 1 : ℝ))⁻¹ • ∑ t ∈ Finset.range (T + 1), w t

/-- Definitional unfolding of `uniformAvg`. -/
theorem uniformAvg_def (w : ℕ → E) (T : ℕ) :
    uniformAvg w T = ((T + 1 : ℝ))⁻¹ • ∑ t ∈ Finset.range (T + 1), w t := by
  rfl

end VectorSchemes

section InnerDualAvg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dual averaging surrogate objective minimized at step `t` in `\eqref{eq:dual_averg}`:
`∑_{j=0}^t γ_j ⟨g^j, w⟩ + (1 / (2 η_t)) ‖w - w^0‖^2`. -/
def dualAvgObj (w0 : E) (g : ℕ → E) (γ : ℕ → ℝ) (ηt : ℝ) (t : ℕ) (w : E) : ℝ :=
  (∑ j ∈ Finset.range (t + 1), γ j * ⟪g j, w⟫_ℝ) + 1 / (2 * ηt) * ‖w - w0‖ ^ 2

/-- Definitional unfolding of `dualAvgObj`. -/
theorem dualAvgObj_def (w0 : E) (g : ℕ → E) (γ : ℕ → ℝ) (ηt : ℝ) (t : ℕ) (w : E) :
    dualAvgObj w0 g γ ηt t w =
      (∑ j ∈ Finset.range (t + 1), γ j * ⟪g j, w⟫_ℝ) + 1 / (2 * ηt) * ‖w - w0‖ ^ 2 := by
  rfl

end InnerDualAvg

/-- Oracle complexity accumulated over iterations `0, …, T`: `∑_{t=0}^T perIter t`
(equation `\eqref{eq:oracle_complexity}`). -/
def oracleComplexity (perIter : ℕ → ℕ) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (T + 1), perIter t

/-- Definitional unfolding of `oracleComplexity`. -/
theorem oracleComplexity_def (perIter : ℕ → ℕ) (T : ℕ) :
    oracleComplexity perIter T = ∑ t ∈ Finset.range (T + 1), perIter t := by
  rfl

/-! ### 3. Unified deterministic and stochastic recursive frameworks -/

section UnifiedFrameworks

/-- Unified deterministic recursive inequality `\eqref{eq:recursive_est}`:
`D_{t+1} + Δ_t ≤ ω_t D_t + E_t` for all `t : ℕ`. -/
def IsRecursiveEst (D Δ ω E_err : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, D (t + 1) + Δ t ≤ ω t * D t + E_err t

/-- Definitional unfolding of `IsRecursiveEst`. -/
theorem isRecursiveEst_def (D Δ ω E_err : ℕ → ℝ) :
    IsRecursiveEst D Δ ω E_err = ∀ t : ℕ, D (t + 1) + Δ t ≤ ω t * D t + E_err t := by
  rfl

/-- Characterization of `IsRecursiveEst`. -/
@[simp]
theorem isRecursiveEst_iff {D Δ ω E_err : ℕ → ℝ} :
    IsRecursiveEst D Δ ω E_err ↔ ∀ t : ℕ, D (t + 1) + Δ t ≤ ω t * D t + E_err t := by
  rw [isRecursiveEst_def]

/-- Unified stochastic conditional-expectation recursive inequality `\eqref{eq:recursive_est2}`:
`𝔼[D_{t+1} | ℱ_t] + Δ_t ≤ ω_t D_t + E_t` almost everywhere for every `t : ℕ`. -/
def IsStochRecursiveEst {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (D Δ : ℕ → Ω → ℝ) (ω : ℕ → ℝ) (E_err : ℕ → Ω → ℝ) : Prop :=
  ∀ t : ℕ, (fun a ↦ μ[D (t + 1) | ℱ t] a + Δ t a) ≤ᵐ[μ] (fun a ↦ ω t * D t a + E_err t a)

/-- Definitional unfolding of `IsStochRecursiveEst`. -/
theorem isStochRecursiveEst_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (D Δ : ℕ → Ω → ℝ) (ω : ℕ → ℝ) (E_err : ℕ → Ω → ℝ) :
    IsStochRecursiveEst μ ℱ D Δ ω E_err =
      ∀ t : ℕ,
        (fun a ↦ μ[D (t + 1) | ℱ t] a + Δ t a) ≤ᵐ[μ] (fun a ↦ ω t * D t a + E_err t a) := by
  rfl

/-- Characterization of `IsStochRecursiveEst`. -/
@[simp]
theorem isStochRecursiveEst_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {D Δ : ℕ → Ω → ℝ} {ω : ℕ → ℝ} {E_err : ℕ → Ω → ℝ} :
    IsStochRecursiveEst μ ℱ D Δ ω E_err ↔
      ∀ t : ℕ,
        (fun a ↦ μ[D (t + 1) | ℱ t] a + Δ t a) ≤ᵐ[μ] (fun a ↦ ω t * D t a + E_err t a) := by
  rw [isStochRecursiveEst_def]

end UnifiedFrameworks

/-! ### 4. Stochastic gradient estimators and SGD iterations (Section 3) -/

section Stochastic

/-- Stochastic `L`-average smoothness of a random gradient map `G : E → Ω → E` on a measure space
`(Ω, μ)`: `0 ≤ L` and `∫ ω, ‖G w ω - G w' ω‖ ^ 2 ∂μ ≤ L ^ 2 * ‖w - w'‖ ^ 2`
(Section 2.6, line 374). -/
def IsAvgSmoothStoch {E Ω : Type*} [SeminormedAddCommGroup E] [MeasurableSpace Ω]
    (μ : Measure Ω) (G : E → Ω → E) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ w w' : E, ∫ ω, ‖G w ω - G w' ω‖ ^ 2 ∂μ ≤ L ^ 2 * ‖w - w'‖ ^ 2

/-- Definitional unfolding of `IsAvgSmoothStoch`. -/
theorem isAvgSmoothStoch_def {E Ω : Type*} [SeminormedAddCommGroup E] [MeasurableSpace Ω]
    (μ : Measure Ω) (G : E → Ω → E) (L : ℝ) :
    IsAvgSmoothStoch μ G L =
      (0 ≤ L ∧ ∀ w w' : E, ∫ ω, ‖G w ω - G w' ω‖ ^ 2 ∂μ ≤ L ^ 2 * ‖w - w'‖ ^ 2) := by
  rfl

/-- Characterization of `IsAvgSmoothStoch`. -/
@[simp]
theorem isAvgSmoothStoch_iff {E Ω : Type*} [SeminormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} {G : E → Ω → E} {L : ℝ} :
    IsAvgSmoothStoch μ G L ↔
      0 ≤ L ∧ ∀ w w' : E, ∫ ω, ‖G w ω - G w' ω‖ ^ 2 ∂μ ≤ L ^ 2 * ‖w - w'‖ ^ 2 := by
  rw [isAvgSmoothStoch_def]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Mini-batch stochastic gradient average `b⁻¹ • ∑ i : Fin b, G w (S i)` (line 775). -/
def minibatchGrad {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω) (w : E) : E :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, G w (S i)

/-- Definitional unfolding of `minibatchGrad`. -/
theorem minibatchGrad_def {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω) (w : E) :
    minibatchGrad G S w = (b : ℝ)⁻¹ • ∑ i : Fin b, G w (S i) := by
  rfl

/-- Single-sample specialization of `minibatchGrad` (`b = 1`). -/
@[simp]
theorem minibatchGrad_finOne {Ω : Type*} (G : E → Ω → E) (S : Fin 1 → Ω) (w : E) :
    minibatchGrad G S w = G w (S 0) := by
  rw [minibatchGrad_def]
  simp

/-- SVRG stochastic gradient estimator `\eqref{eq:svrg_estimator}`:
`vHat + (minibatchGrad G S w - minibatchGrad G S wSnap)`. -/
def svrgEst {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (vHat w wSnap : E) : E :=
  vHat + (minibatchGrad G S w - minibatchGrad G S wSnap)

/-- Definitional unfolding of `svrgEst`. -/
theorem svrgEst_def {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (vHat w wSnap : E) :
    svrgEst G S vHat w wSnap = vHat + (minibatchGrad G S w - minibatchGrad G S wSnap) := by
  rfl

/-- SARAH stochastic recursive gradient estimator `\eqref{eq:sarah_estimator}`:
`vPrev + (minibatchGrad G S w - minibatchGrad G S wPrev)`. -/
def sarahEst {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (vPrev w wPrev : E) : E :=
  vPrev + (minibatchGrad G S w - minibatchGrad G S wPrev)

/-- Definitional unfolding of `sarahEst`. -/
theorem sarahEst_def {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (vPrev w wPrev : E) :
    sarahEst G S vPrev w wPrev = vPrev + (minibatchGrad G S w - minibatchGrad G S wPrev) := by
  rfl

/-- Hybrid variance-reduced gradient estimator `\eqref{eq:hybrid_estimator}`:
`(1 - β) • sarahEst G S vPrev w wPrev + β • u`. -/
def hybridEst {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (β : ℝ) (u vPrev w wPrev : E) : E :=
  (1 - β) • sarahEst G S vPrev w wPrev + β • u

/-- Definitional unfolding of `hybridEst`. -/
theorem hybridEst_def {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (β : ℝ) (u vPrev w wPrev : E) :
    hybridEst G S β u vPrev w wPrev =
      (1 - β) • sarahEst G S vPrev w wPrev + β • u := by
  rfl

/-- Evaluation of `hybridEst` at `β = 0` recovers `sarahEst`. -/
@[simp]
theorem hybridEst_zero {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (u vPrev w wPrev : E) :
    hybridEst G S 0 u vPrev w wPrev = sarahEst G S vPrev w wPrev := by
  rw [hybridEst_def]
  simp

/-- Evaluation of `hybridEst` at `β = 1` recovers `u`. -/
@[simp]
theorem hybridEst_one {Ω : Type*} (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω)
    (u vPrev w wPrev : E) :
    hybridEst G S 1 u vPrev w wPrev = u := by
  rw [hybridEst_def]
  simp

/-- Stochastic gradient descent iterate sequence `w^{t+1} = w^t - η_t • v^t`
(equation `\eqref{eq:sgd_update}`). -/
def sgdIter (v : ℕ → E) (η : ℕ → ℝ) (w0 : E) : ℕ → E
  | 0 => w0
  | t + 1 => sgdIter v η w0 t - η t • v t

/-- Initial iterate of `sgdIter`. -/
@[simp]
theorem sgdIter_zero (v : ℕ → E) (η : ℕ → ℝ) (w0 : E) : sgdIter v η w0 0 = w0 := by
  rfl

/-- Successor iterate of `sgdIter`. -/
@[simp]
theorem sgdIter_succ (v : ℕ → E) (η : ℕ → ℝ) (w0 : E) (t : ℕ) :
    sgdIter v η w0 (t + 1) = sgdIter v η w0 t - η t • v t := by
  rfl

/-- Single-loop iteration counter `k = s * T + t` for fixed stage length `T_s = T`
(Section 3.1, lines 742–743). -/
def doubleToSingleIndex (T s t : ℕ) : ℕ := s * T + t

/-- Definitional unfolding of `doubleToSingleIndex`. -/
theorem doubleToSingleIndex_def (T s t : ℕ) :
    doubleToSingleIndex T s t = s * T + t := by
  rfl

end Stochastic

/-! ### 5. Concrete optimization models (Sections 1 and 2.6) -/

section ConcreteModels

/-- Least-squares objective `F(w) = 1/2 * ‖Xᵀ w - y‖^2` (Section 1, line 123). -/
def leastSquaresObj {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  1 / 2 * ‖Matrix.toEuclideanLin (Xᵀ) w - y‖ ^ 2

/-- Definitional unfolding of `leastSquaresObj`. -/
theorem leastSquaresObj_def {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin p)) :
    leastSquaresObj X y w = 1 / 2 * ‖Matrix.toEuclideanLin (Xᵀ) w - y‖ ^ 2 := by
  rfl

/-- Exact gradient of `leastSquaresObj`: `X (Xᵀ w - y)`. -/
def leastSquaresGrad {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin X (Matrix.toEuclideanLin (Xᵀ) w - y)

/-- Definitional unfolding of `leastSquaresGrad`. -/
theorem leastSquaresGrad_def {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin p)) :
    leastSquaresGrad X y w = Matrix.toEuclideanLin X (Matrix.toEuclideanLin (Xᵀ) w - y) := by
  rfl

/-- Logistic regression objective `F(w) = ∑_{i=1}^n log(1 + exp(y_i ⟨X_i, w⟩))`
(Section 1, lines 118 and 124). -/
def logisticRegObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (X : Fin n → E) (y : Fin n → ℝ) (w : E) : ℝ :=
  ∑ i : Fin n, Real.log (1 + Real.exp (y i * ⟪X i, w⟫_ℝ))

/-- Definitional unfolding of `logisticRegObj`. -/
theorem logisticRegObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (X : Fin n → E) (y : Fin n → ℝ) (w : E) :
    logisticRegObj X y w = ∑ i : Fin n, Real.log (1 + Real.exp (y i * ⟪X i, w⟫_ℝ)) := by
  rfl

/-- Exact gradient of `logisticRegObj`:
`∑ i, (y i * exp (y i * ⟨X i, w⟩) / (1 + exp (y i * ⟨X i, w⟩))) • X i`. -/
def logisticRegGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (X : Fin n → E) (y : Fin n → ℝ) (w : E) : E :=
  ∑ i : Fin n,
    (y i * Real.exp (y i * ⟪X i, w⟫_ℝ) / (1 + Real.exp (y i * ⟪X i, w⟫_ℝ))) • X i

/-- Definitional unfolding of `logisticRegGrad`. -/
theorem logisticRegGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (X : Fin n → E) (y : Fin n → ℝ) (w : E) :
    logisticRegGrad X y w =
      ∑ i : Fin n,
        (y i * Real.exp (y i * ⟪X i, w⟫_ℝ) / (1 + Real.exp (y i * ⟪X i, w⟫_ℝ))) • X i := by
  rfl

/-- Quadratic objective `F(w) = 1/2 * ⟨w, Q w⟩ + ⟨q, w⟩` (Section 1, line 131). -/
def quadFormObj {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (q w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  1 / 2 * ⟪w, Matrix.toEuclideanLin Q w⟫_ℝ + ⟪q, w⟫_ℝ

/-- Definitional unfolding of `quadFormObj`. -/
theorem quadFormObj_def {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (q w : EuclideanSpace ℝ (Fin p)) :
    quadFormObj Q q w = 1 / 2 * ⟪w, Matrix.toEuclideanLin Q w⟫_ℝ + ⟪q, w⟫_ℝ := by
  rfl

/-- Exact gradient `Q w + q` of `quadFormObj` for symmetric `Q`. -/
def quadFormGrad {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (q w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin Q w + q

/-- Definitional unfolding of `quadFormGrad`. -/
theorem quadFormGrad_def {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (q w : EuclideanSpace ℝ (Fin p)) :
    quadFormGrad Q q w = Matrix.toEuclideanLin Q w + q := by
  rfl

/-- Smoothed `ℓ₁`-norm approximation `∑_{j=1}^p √(w_j^2 + ε^2)` (Section 2.6, line 363). -/
def smoothedNormObj {p : ℕ} (ε : ℝ) (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin p, Real.sqrt ((w j) ^ 2 + ε ^ 2)

/-- Definitional unfolding of `smoothedNormObj`. -/
theorem smoothedNormObj_def {p : ℕ} (ε : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    smoothedNormObj ε w = ∑ j : Fin p, Real.sqrt ((w j) ^ 2 + ε ^ 2) := by
  rfl

/-- Coercive `ℓ₂`-regularized loss `L(w) + (λ / 2) * ‖w‖^2` (Section 1, line 157). -/
def coerciveLipObj {E : Type*} [SeminormedAddCommGroup E]
    (Lfun : E → ℝ) (lam : ℝ) (w : E) : ℝ :=
  Lfun w + lam / 2 * ‖w‖ ^ 2

/-- Definitional unfolding of `coerciveLipObj`. -/
theorem coerciveLipObj_def {E : Type*} [SeminormedAddCommGroup E]
    (Lfun : E → ℝ) (lam : ℝ) (w : E) :
    coerciveLipObj Lfun lam w = Lfun w + lam / 2 * ‖w‖ ^ 2 := by
  rfl

/-- Generalized linear model finite-sum objective `n⁻¹ * ∑ i, ℓ_i(⟨X_i, w⟩ - y_i)`
(Section 2.6, line 378). -/
def glmFiniteSumObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (ell : Fin n → ℝ → ℝ) (X : Fin n → E) (y : Fin n → ℝ) (w : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ell i (⟪X i, w⟫_ℝ - y i)

/-- Definitional unfolding of `glmFiniteSumObj`. -/
theorem glmFiniteSumObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (ell : Fin n → ℝ → ℝ) (X : Fin n → E) (y : Fin n → ℝ) (w : E) :
    glmFiniteSumObj ell X y w = (n : ℝ)⁻¹ * ∑ i : Fin n, ell i (⟪X i, w⟫_ℝ - y i) := by
  rfl

end ConcreteModels

end Papers.arxiv_2212_09413

end
