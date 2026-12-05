module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12158.TubeConstraints
public import Papers.arxiv_2202_12158.TubeDynamics
public import Papers.arxiv_2202_12158.TubeObjective

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tube Stochastic Optimal Control Problem and Benchmark Feasibility Bridges

This module formalizes the complete deterministic Tube Stochastic Optimal Control (TSOC) problem
from Section 3.6 of Ozaki, Campagnola, and Funase (`arXiv:2202.12158v1`) and constructs concrete
intended-domain feasibility and exactness witnesses on both numerical benchmarks:

* `Papers.arxiv_2202_12158.IsTSOCFeasible`, `Papers.arxiv_2202_12158.IsTSOCOptimal`,
  `Papers.arxiv_2202_12158.tsocObjective_eq_of_isTSOCOptimal`: full deterministic TSOC
  feasibility, optimality, and optimal objective uniqueness.
* `Papers.arxiv_2202_12158.exists_tsoc_feasible_doubleInteg`: Section 4 Double Integrator TSOC
  feasibility witness (`N = 39`, `81%` duty cycle, positive-definite terminal covariance, exact
  terminal covariance trace penalty).
* `Papers.arxiv_2202_12158.lowThrust_tsoc_stageCost_exact_at_zero_cov`,
  `Papers.arxiv_2202_12158.lowThrust_tsoc_terminalCost_exact`,
  `Papers.arxiv_2202_12158.exists_tsoc_feasible_lowThrust`: Section 5 Earth–Mars low-thrust
  TSOC cost exactness and nonzero-thrust feasibility witness (`N = 40`, `κ = 2`).
* `Papers.arxiv_2202_12158.exists_nonconstant_sigmaControl_feasible`: non-constant state-dependent
  control ensemble witness with strictly positive control norm-squared variance, `3σ` feasibility,
  and smooth sigma-point interpolation.

## Source correspondence

Anchored to `arXiv:2202.12158v1`:
- `contents/3_tsoc_by_ut.tex`.
- `contents/4_num_example_double_integ.tex`.
- `contents/5_num_example_low_thrust.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open Matrix
open scoped MatrixOrder

/-! ### Full TSOC problem and Section 4 / Section 5 benchmark bridges -/

section FullTSOCAndBenchmarks

/-- Feasibility predicate for the deterministic TSOC optimal control problem: initial ensemble
`X 0 = utSigmaEnsemble κx xbar₀ P₀`, sigma-point dynamics recurrence `X (k+1) = F_k(X_k, U_k, W_k)`,
and smoothed $3\sigma$ control constraint `C_k(U_k) ≤ 0` for all `k < N`. -/
def IsTSOCFeasible (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) : Prop :=
  X 0 = utSigmaEnsemble κx xbar₀ P₀ ∧
    (∀ k < N, X (k + 1) = tsocDynamicsStep κx κw κres (f k) (X k) (U k)
      (utNoiseEnsemble κw (R k))) ∧
    (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0)

/-- Definitional unfolding of `IsTSOCFeasible`. -/
theorem isTSOCFeasible_def (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) :
    IsTSOCFeasible N κx κw κres ε uUB f xbar₀ P₀ R X U ↔
      X 0 = utSigmaEnsemble κx xbar₀ P₀ ∧
        (∀ k < N, X (k + 1) = tsocDynamicsStep κx κw κres (f k) (X k) (U k)
          (utNoiseEnsemble κw (R k))) ∧
        (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0) :=
  Iff.rfl

@[simp, grind =]
lemma isTSOCFeasible_iff (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) :
    IsTSOCFeasible N κx κw κres ε uUB f xbar₀ P₀ R X U ↔
      X 0 = utSigmaEnsemble κx xbar₀ P₀ ∧
        (∀ k < N, X (k + 1) = tsocDynamicsStep κx κw κres (f k) (X k) (U k)
          (utNoiseEnsemble κw (R k))) ∧
        (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0) :=
  Iff.rfl

/-- Equivalence characterizing `IsTSOCFeasible` via agreement with `tsocRollout` on `0 ≤ k ≤ N`
and control-constraint feasibility for `k < N`. -/
theorem isTSOCFeasible_iff_tsocRollout (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) :
    IsTSOCFeasible N κx κw κres ε uUB f xbar₀ P₀ R X U ↔
      (∀ k ≤ N, X k = tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U
        (fun t ↦ utNoiseEnsemble κw (R t)) k) ∧
        (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0) := by
  rw [isTSOCFeasible_iff]
  constructor
  · rintro ⟨h0, hstep, hcon⟩
    exact ⟨fun k hk ↦ eq_tsocRollout_of_recurrence κx κw κres h0 hstep hk, hcon⟩
  · rintro ⟨hroll, hcon⟩
    refine ⟨hroll 0 (Nat.zero_le N), fun k hk ↦ ?_, hcon⟩
    rw [hroll (k + 1) hk, hroll k hk.le, tsocRollout_succ]

/-- For the rolled-out trajectory `X = tsocRollout ...`, `IsTSOCFeasible` reduces to checking the
smoothed control constraints for `k < N`. -/
theorem isTSOCFeasible_tsocRollout_iff (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ) (U : ℕ → SigmaControl nx nu) :
    IsTSOCFeasible N κx κw κres ε uUB f xbar₀ P₀ R
        (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U
          (fun t ↦ utNoiseEnsemble κw (R t))) U ↔
      ∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0 := by
  rw [isTSOCFeasible_iff_tsocRollout]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ ↦ rfl, h⟩⟩

/-- Optimality predicate for the deterministic TSOC problem: `U` satisfies all stage control
constraints `C_k(U_k) ≤ 0` and minimizes `J_D(X_0, Π)` over all constraint-feasible control
sequences `U'`. -/
def IsTSOCOptimal (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (U : ℕ → SigmaControl nx nu) : Prop :=
  let W := fun t ↦ utNoiseEnsemble κw (R t)
  let X₀ := utSigmaEnsemble κx xbar₀ P₀
  let X := tsocRollout κx κw κres f X₀ U W
  (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0) ∧
    ∀ U', (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U' k) ≤ 0) →
      tsocObjective N κx κw l φ X U W ≤
        tsocObjective N κx κw l φ (tsocRollout κx κw κres f X₀ U' W) U' W

/-- Definitional unfolding of `IsTSOCOptimal`. -/
theorem isTSOCOptimal_def (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (U : ℕ → SigmaControl nx nu) :
    IsTSOCOptimal N κx κw κres ε uUB f l φ xbar₀ P₀ R U ↔
      (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0) ∧
        ∀ U', (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U' k) ≤ 0) →
          tsocObjective N κx κw l φ
              (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U
                (fun t ↦ utNoiseEnsemble κw (R t)))
              U (fun t ↦ utNoiseEnsemble κw (R t)) ≤
            tsocObjective N κx κw l φ
              (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U'
                (fun t ↦ utNoiseEnsemble κw (R t)))
              U' (fun t ↦ utNoiseEnsemble κw (R t)) :=
  Iff.rfl

@[simp, grind =]
lemma isTSOCOptimal_iff (N : ℕ) {nx nu nw : ℕ} (κx κw κres ε uUB : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ))
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    (xbar₀ : Fin nx → ℝ) (P₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (U : ℕ → SigmaControl nx nu) :
    IsTSOCOptimal N κx κw κres ε uUB f l φ xbar₀ P₀ R U ↔
      (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U k) ≤ 0) ∧
        ∀ U', (∀ k < N, tsocControlConstraintSmooth κx ε uUB (U' k) ≤ 0) →
          tsocObjective N κx κw l φ
              (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U
                (fun t ↦ utNoiseEnsemble κw (R t)))
              U (fun t ↦ utNoiseEnsemble κw (R t)) ≤
            tsocObjective N κx κw l φ
              (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U'
                (fun t ↦ utNoiseEnsemble κw (R t)))
              U' (fun t ↦ utNoiseEnsemble κw (R t)) :=
  Iff.rfl

/-- An optimal control sequence `U` together with its rolled-out trajectory is `IsTSOCFeasible`. -/
theorem IsTSOCOptimal.isTSOCFeasible {N : ℕ} {nx nu nw : ℕ} {κx κw κres ε uUB : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ)}
    {l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ}
    {φ : (Fin nx → ℝ) → ℝ}
    {xbar₀ : Fin nx → ℝ} {P₀ : Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin nw) (Fin nw) ℝ} {U : ℕ → SigmaControl nx nu}
    (hopt : IsTSOCOptimal N κx κw κres ε uUB f l φ xbar₀ P₀ R U) :
    IsTSOCFeasible N κx κw κres ε uUB f xbar₀ P₀ R
      (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U
        (fun t ↦ utNoiseEnsemble κw (R t))) U :=
  (isTSOCFeasible_tsocRollout_iff N κx κw κres ε uUB f xbar₀ P₀ R U).mpr hopt.1

/-- Any two `IsTSOCOptimal` control sequences achieve the same deterministic objective value. -/
theorem tsocObjective_eq_of_isTSOCOptimal {N : ℕ} {nx nu nw : ℕ} {κx κw κres ε uUB : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → (Fin nx → ℝ)}
    {l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ}
    {φ : (Fin nx → ℝ) → ℝ}
    {xbar₀ : Fin nx → ℝ} {P₀ : Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin nw) (Fin nw) ℝ} {U₁ U₂ : ℕ → SigmaControl nx nu}
    (h₁ : IsTSOCOptimal N κx κw κres ε uUB f l φ xbar₀ P₀ R U₁)
    (h₂ : IsTSOCOptimal N κx κw κres ε uUB f l φ xbar₀ P₀ R U₂) :
    tsocObjective N κx κw l φ
        (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U₁
          (fun t ↦ utNoiseEnsemble κw (R t)))
        U₁ (fun t ↦ utNoiseEnsemble κw (R t)) =
      tsocObjective N κx κw l φ
        (tsocRollout κx κw κres f (utSigmaEnsemble κx xbar₀ P₀) U₂
          (fun t ↦ utNoiseEnsemble κw (R t)))
        U₂ (fun t ↦ utNoiseEnsemble κw (R t)) :=
  le_antisymm (h₁.2 U₂ h₂.1) (h₂.2 U₁ h₁.1)

/-- Section 4 Double Integrator benchmark feasibility and exact tube bridge: for Table 1
parameters (`N = 39`, `P₀ = 0`, `R = doubleIntegCovR`, `κ = 1`, `ε = 1e-4`, `uUB = 1`), there
exist a rolled-out sigma-point state trajectory `X` and bang-coast-bang control sequence `U` from
`exists_doubleInteg_feasible_bangCoastBang` such that `IsTSOCFeasible` holds, the smoothed
control constraint stays strictly within the `81%` duty cycle (`≤ (81/100)^2 - 1`), the nominal
mean sigma point hits `doubleIntegFinalState = ![0, 0]` at stage `39`, and the propagated state
covariance at stage `39` is strictly positive definite. -/
theorem exists_tsoc_feasible_doubleInteg :
    ∃ (X : ℕ → SigmaState 2) (U : ℕ → SigmaControl 2 1) (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      IsTSOCFeasible doubleIntegHorizon 1 1 1 (1e-4) 1
        (fun _ x u w ↦ doubleIntegStep doubleIntegDt doubleIntegAccel x (u 0) w)
        doubleIntegInitState 0 (fun _ ↦ doubleIntegCovR) X U ∧
      (∀ k < doubleIntegHorizon,
        tsocControlConstraintSmooth 1 (1e-4) 1 (U k) ≤ (81 / 100 : ℝ) ^ 2 - 1) ∧
      X doubleIntegHorizon 0 = doubleIntegFinalState ∧
      (∀ k, X k = utSigmaEnsemble 1
        (doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState
          (fun t ↦ U t 0 0) 0 k) (P k)) ∧
      (P doubleIntegHorizon).PosDef ∧
      tsocTerminalCost 1 (doubleIntegTerminalCost doubleIntegFinalWeight doubleIntegFinalState)
        (X doubleIntegHorizon) = doubleIntegFinalWeight * (P doubleIntegHorizon).trace := by
  obtain ⟨u, hu_bound, _, hreach⟩ := exists_doubleInteg_feasible_bangCoastBang
  let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    Nat.rec 0 (fun _ Pk ↦ doubleIntegA doubleIntegDt * Pk *
      Matrix.transpose (doubleIntegA doubleIntegDt) + doubleIntegCovR)
  let U : ℕ → SigmaControl 2 1 := fun k _ _ ↦ u k
  let f : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun _ x v w ↦ doubleIntegStep doubleIntegDt doubleIntegAccel x (v 0) w
  let X : ℕ → SigmaState 2 := tsocRollout 1 1 1 f
    (utSigmaEnsemble 1 doubleIntegInitState 0) U (fun _ ↦ utNoiseEnsemble 1 doubleIntegCovR)
  refine ⟨X, U, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (isTSOCFeasible_tsocRollout_iff doubleIntegHorizon 1 1 1 (1e-4) 1 f
      doubleIntegInitState 0 (fun _ ↦ doubleIntegCovR) U).mpr fun k hk ↦ ?_
    have hx : ((2 : ℕ) : ℝ) + (1 : ℝ) ≠ 0 := by norm_num
    rw [show U k = fun _ ↦ (fun _ : Fin 1 ↦ u k) from rfl, tsocControlConstraintSmooth_const hx]
    have hdot : ((fun _ : Fin 1 ↦ u k) ⬝ᵥ fun _ : Fin 1 ↦ u k) = u k ^ 2 := by
      simp [dotProduct, sq]
    have habs : u k ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (u k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_bound k hk) 2
    rw [hdot]
    linarith
  · intro k hk
    have hx : ((2 : ℕ) : ℝ) + (1 : ℝ) ≠ 0 := by norm_num
    rw [show U k = fun _ ↦ (fun _ : Fin 1 ↦ u k) from rfl, tsocControlConstraintSmooth_const hx]
    have hdot : ((fun _ : Fin 1 ↦ u k) ⬝ᵥ fun _ : Fin 1 ↦ u k) = u k ^ 2 := by
      simp [dotProduct, sq]
    have habs : u k ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (u k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_bound k hk) 2
    rw [hdot]
    linarith
  · have hxbar_eq : ∀ k,
        doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState
          (fun t ↦ U t 0 0) 0 k =
        doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0 k :=
      fun _ ↦ rfl
    have htube := tsocRollout_affine_eq_utSigmaEnsemble (nx := 2) (nu := 1) (nw := 2)
      (κx := 1) (κw := 1) (by norm_num) (by norm_num)
      (fun _ ↦ doubleIntegA doubleIntegDt) (fun _ ↦ doubleIntegB doubleIntegAccel)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 2) ℝ)) (fun k _ ↦ u k)
      (fun k ↦ doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0 k)
      P (fun _ ↦ doubleIntegCovR)
      (fun k ↦ by
        simp only [Matrix.mul_zero, add_zero, doubleIntegRollout_succ, doubleIntegStep_def,
          Pi.zero_apply]
        have hB : doubleIntegB doubleIntegAccel *ᵥ (fun _ : Fin 1 ↦ u k) =
            u k • doubleIntegBVec doubleIntegAccel := doubleIntegB_mulVec_const _ _
        rw [hB])
      (fun k ↦ by simp [P])
      Matrix.PosSemidef.zero
      (fun _ ↦ posDef_doubleIntegCovR.posSemidef)
      U
      (fun k ↦ by ext i j; simp [U, evalPolicyOnSigma_apply])
    have hX_eq : ∀ k, X k = utSigmaEnsemble 1
        (doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0 k) (P k) := by
      intro k
      have hf_eq : f = fun _ x (v : Fin 1 → ℝ) w ↦
          doubleIntegA doubleIntegDt *ᵥ x + doubleIntegB doubleIntegAccel *ᵥ v +
            (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w + 0 := by
        funext _ x v w
        have hv : v = fun _ : Fin 1 ↦ v 0 := by ext j; fin_cases j; rfl
        rw [show f 0 x v w = doubleIntegStep doubleIntegDt doubleIntegAccel x (v 0) w from rfl,
          doubleIntegStep_def, add_zero, Matrix.one_mulVec]
        conv_rhs => rw [hv, doubleIntegB_mulVec_const]
      have hkt := (htube k).2
      rw [← hf_eq] at hkt
      exact hkt
    rw [hX_eq doubleIntegHorizon, utSigmaEnsemble_zero, hreach]
  · intro k
    have htube := tsocRollout_affine_eq_utSigmaEnsemble (nx := 2) (nu := 1) (nw := 2)
      (κx := 1) (κw := 1) (by norm_num) (by norm_num)
      (fun _ ↦ doubleIntegA doubleIntegDt) (fun _ ↦ doubleIntegB doubleIntegAccel)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 2) ℝ)) (fun k _ ↦ u k)
      (fun k ↦ doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0 k)
      P (fun _ ↦ doubleIntegCovR)
      (fun k ↦ by
        simp only [Matrix.mul_zero, add_zero, doubleIntegRollout_succ, doubleIntegStep_def,
          Pi.zero_apply]
        have hB : doubleIntegB doubleIntegAccel *ᵥ (fun _ : Fin 1 ↦ u k) =
            u k • doubleIntegBVec doubleIntegAccel := doubleIntegB_mulVec_const _ _
        rw [hB])
      (fun k ↦ by simp [P])
      Matrix.PosSemidef.zero
      (fun _ ↦ posDef_doubleIntegCovR.posSemidef)
      U
      (fun k ↦ by ext i j; simp [U, evalPolicyOnSigma_apply]) k
    have hf_eq : f = fun _ x (v : Fin 1 → ℝ) w ↦
        doubleIntegA doubleIntegDt *ᵥ x + doubleIntegB doubleIntegAccel *ᵥ v +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w + 0 := by
      funext _ x v w
      have hv : v = fun _ : Fin 1 ↦ v 0 := by ext j; fin_cases j; rfl
      rw [show f 0 x v w = doubleIntegStep doubleIntegDt doubleIntegAccel x (v 0) w from rfl,
        doubleIntegStep_def, add_zero, Matrix.one_mulVec]
      conv_rhs => rw [hv, doubleIntegB_mulVec_const]
    rw [← hf_eq] at htube
    exact htube.2
  · have hPs : ∀ k, (P k).PosSemidef := by
      intro k
      induction k with
      | zero => exact Matrix.PosSemidef.zero
      | succ k ih =>
        have h1 :
            (doubleIntegA doubleIntegDt * P k *
              Matrix.transpose (doubleIntegA doubleIntegDt)).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            ih.mul_mul_conjTranspose_same (doubleIntegA doubleIntegDt)
        exact h1.add posDef_doubleIntegCovR.posSemidef
    rw [doubleIntegHorizon_def]
    change (doubleIntegA doubleIntegDt * P 38 * Matrix.transpose (doubleIntegA doubleIntegDt) +
      doubleIntegCovR).PosDef
    have h1 : (doubleIntegA doubleIntegDt * P 38 *
        Matrix.transpose (doubleIntegA doubleIntegDt)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hPs 38).mul_mul_conjTranspose_same (doubleIntegA doubleIntegDt)
    exact posDef_doubleIntegCovR.posSemidef_add h1
  · have hPs : ∀ k, (P k).PosSemidef := by
      intro k
      induction k with
      | zero => exact Matrix.PosSemidef.zero
      | succ k ih =>
        have h1 :
            (doubleIntegA doubleIntegDt * P k *
              Matrix.transpose (doubleIntegA doubleIntegDt)).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            ih.mul_mul_conjTranspose_same (doubleIntegA doubleIntegDt)
        exact h1.add posDef_doubleIntegCovR.posSemidef
    have htube := tsocRollout_affine_eq_utSigmaEnsemble (nx := 2) (nu := 1) (nw := 2)
      (κx := 1) (κw := 1) (by norm_num) (by norm_num)
      (fun _ ↦ doubleIntegA doubleIntegDt) (fun _ ↦ doubleIntegB doubleIntegAccel)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 2) ℝ)) (fun k _ ↦ u k)
      (fun k ↦ doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0 k)
      P (fun _ ↦ doubleIntegCovR)
      (fun k ↦ by
        simp only [Matrix.mul_zero, add_zero, doubleIntegRollout_succ, doubleIntegStep_def,
          Pi.zero_apply]
        have hB : doubleIntegB doubleIntegAccel *ᵥ (fun _ : Fin 1 ↦ u k) =
            u k • doubleIntegBVec doubleIntegAccel := doubleIntegB_mulVec_const _ _
        rw [hB])
      (fun k ↦ by simp [P])
      Matrix.PosSemidef.zero
      (fun _ ↦ posDef_doubleIntegCovR.posSemidef)
      U
      (fun k ↦ by ext i j; simp [U, evalPolicyOnSigma_apply]) doubleIntegHorizon
    have hf_eq : f = fun _ x (v : Fin 1 → ℝ) w ↦
        doubleIntegA doubleIntegDt *ᵥ x + doubleIntegB doubleIntegAccel *ᵥ v +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w + 0 := by
      funext _ x v w
      have hv : v = fun _ : Fin 1 ↦ v 0 := by ext j; fin_cases j; rfl
      rw [show f 0 x v w = doubleIntegStep doubleIntegDt doubleIntegAccel x (v 0) w from rfl,
        doubleIntegStep_def, add_zero, Matrix.one_mulVec]
      conv_rhs => rw [hv, doubleIntegB_mulVec_const]
    rw [← hf_eq] at htube
    have hXN :
        X doubleIntegHorizon = utSigmaEnsemble 1 doubleIntegFinalState (P doubleIntegHorizon) :=
      htube.2.trans (by rw [hreach])
    have hphi :
        doubleIntegTerminalCost doubleIntegFinalWeight doubleIntegFinalState =
          fun x ↦ doubleIntegFinalWeight *
            ((x - doubleIntegFinalState) ⬝ᵥ (x - doubleIntegFinalState)) := by
      funext x
      exact doubleIntegTerminalCost_eq_dotProduct doubleIntegFinalWeight doubleIntegFinalState x
    rw [hXN, hphi, tsocTerminalCost_quadratic_eq (by norm_num) doubleIntegFinalWeight
      doubleIntegFinalState doubleIntegFinalState (hPs doubleIntegHorizon)]
    simp

/-- At zero state covariance (`P = 0`), the deterministic TSOC stage cost for the Section 5
low-thrust problem equals `lowThrustStageCost eps (μ xbar)` for every noise covariance `R`. -/
theorem lowThrust_tsoc_stageCost_exact_at_zero_cov {κx κw : ℝ}
    (hx : (4 : ℝ) + κx ≠ 0) (hw : (4 : ℝ) + κw ≠ 0)
    (eps : ℝ) (μ : (Fin 4 → ℝ) → (Fin 2 → ℝ))
    (xbar : Fin 4 → ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    tsocStageCost κx κw (fun _ u _ ↦ lowThrustStageCost eps u)
        (utSigmaEnsemble κx xbar 0)
        (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar 0)) (utNoiseEnsemble κw R) =
      lowThrustStageCost eps (μ xbar) := by
  rw [tsocStageCost_eq_utScalarMean_of_indep hw (fun _ u ↦ lowThrustStageCost eps u) μ xbar 0
    (utNoiseEnsemble κw R), utScalarMean_def]
  have hterm : ∀ i : Fin (2 * 4 + 1),
      utWeight 4 κx i * lowThrustStageCost eps (μ (utSigmaPoint κx xbar 0 i)) =
        utWeight 4 κx i * lowThrustStageCost eps (μ xbar) := by
    intro i
    rw [utSigmaPoint_zero_cov]
  simp_rw [hterm, ← Finset.sum_mul, sum_utWeight 4 hx, one_mul]

/-- Exact TSOC terminal cost identity for Section 5 `lowThrustTerminalCost`: for any
positive-semidefinite covariance `P` and `4 + κx > 0`, `tsocTerminalCost` equals
`lowThrustTerminalCost cf xTarget xbar + cf * P.trace`. -/
theorem lowThrust_tsoc_terminalCost_exact {κx : ℝ} (hx : 0 < (4 : ℝ) + κx)
    (cf : ℝ) (xTarget xbar : Fin 4 → ℝ) {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.PosSemidef) :
    tsocTerminalCost κx (lowThrustTerminalCost cf xTarget) (utSigmaEnsemble κx xbar P) =
      lowThrustTerminalCost cf xTarget xbar + cf * P.trace := by
  have hphi : lowThrustTerminalCost cf xTarget =
      fun x ↦ cf * ((x - xTarget) ⬝ᵥ (x - xTarget)) := by
    funext x
    rw [lowThrustTerminalCost_apply, vecNormSq2_eq_dotProduct, vecNormSq2_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, lowThrustPos_zero,
      lowThrustPos_one, lowThrustVel_zero, lowThrustVel_one, Pi.sub_apply]
    ring
  rw [hphi, tsocTerminalCost_quadratic_eq hx cf xTarget xbar hP]

/-- Section 5 Low-Thrust Earth–Mars benchmark feasibility witness: for Table 2 parameters (`N = 40`,
`κ = 2`, `uUB = 1e-6`, `ε = 1e-4`, `P₀ = 0`,
`R = lowThrustCovR earthMarsSigmaRSq earthMarsSigmaVSq`,
and RK4 two-body dynamics), there exists an explicit nonzero thrust trajectory `(X, U)` satisfying
`IsTSOCFeasible` with strictly negative smoothed control constraints, exact stage-`0` cost, and
positive-semidefinite propagated covariances at every step. -/
theorem exists_tsoc_feasible_lowThrust :
    ∃ (X : ℕ → SigmaState 4) (U : ℕ → SigmaControl 4 2),
      let f : ℕ → (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
        fun _ x u w ↦ lowThrustStochasticStep sunGM earthMarsDt x u w
      let R : ℕ → Matrix (Fin 4) (Fin 4) ℝ :=
        fun _ ↦ lowThrustCovR earthMarsSigmaRSq earthMarsSigmaVSq
      let xbar₀ := lowThrustState earthInitPos earthInitVel
      IsTSOCFeasible earthMarsHorizon earthMarsKappa earthMarsKappa earthMarsKappa
        (1e-4) earthMarsUUB f xbar₀ 0 R X U ∧
      (∀ k < earthMarsHorizon, U k ≠ 0) ∧
      (∀ k < earthMarsHorizon,
        tsocControlConstraintSmooth earthMarsKappa (1e-4) earthMarsUUB (U k) < 0) ∧
      tsocStageCost earthMarsKappa earthMarsKappa
        (fun _ u _ ↦ lowThrustStageCost earthMarsMassLeakEps u) (X 0) (U 0)
        (utNoiseEnsemble earthMarsKappa (R 0)) =
        lowThrustStageCost earthMarsMassLeakEps ![earthMarsUUB / 2, 0] ∧
      (∀ k < earthMarsHorizon,
        (tsocNextCov earthMarsKappa earthMarsKappa
          (tsocPropagateCloud (f k) (X k) (U k)
            (utNoiseEnsemble earthMarsKappa (R k)))).PosSemidef) := by
  let f : ℕ → (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun _ x u w ↦ lowThrustStochasticStep sunGM earthMarsDt x u w
  let R : ℕ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun _ ↦ lowThrustCovR earthMarsSigmaRSq earthMarsSigmaVSq
  let xbar₀ := lowThrustState earthInitPos earthInitVel
  let u₀ : Fin 2 → ℝ := ![earthMarsUUB / 2, 0]
  let U : ℕ → SigmaControl 4 2 := fun _ _ ↦ u₀
  let X : ℕ → SigmaState 4 := tsocRollout earthMarsKappa earthMarsKappa earthMarsKappa f
    (utSigmaEnsemble earthMarsKappa xbar₀ 0) U (fun t ↦ utNoiseEnsemble earthMarsKappa (R t))
  have hx : 0 < ((4 : ℕ) : ℝ) + earthMarsKappa := by
    rw [earthMarsKappa_def]
    norm_num
  have hκ : 0 ≤ earthMarsKappa := by
    rw [earthMarsKappa_def]
    norm_num
  have hlt : tsocControlConstraintSmooth earthMarsKappa (1e-4) earthMarsUUB
      ((fun _ ↦ u₀) : SigmaControl 4 2) < 0 := by
    rw [tsocControlConstraintSmooth_const hx.ne']
    have hdot : u₀ ⬝ᵥ u₀ = (earthMarsUUB / 2) ^ 2 := by
      simp [u₀, dotProduct, Fin.sum_univ_two, sq]
    have hu : 0 < earthMarsUUB := by
      rw [earthMarsUUB_def]
      norm_num
    rw [hdot]
    nlinarith
  refine ⟨X, U, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isTSOCFeasible_tsocRollout_iff earthMarsHorizon earthMarsKappa earthMarsKappa
      earthMarsKappa (1e-4) earthMarsUUB f xbar₀ 0 R U).mpr fun _ _ ↦ hlt.le
  · intro _ _ heq
    have h0 := congr_fun (congr_fun heq 0) 0
    simp only [U, u₀, Matrix.cons_val_zero, Pi.zero_apply] at h0
    rw [earthMarsUUB_def] at h0
    norm_num at h0
  · exact fun _ _ ↦ hlt
  · rw [show X 0 = utSigmaEnsemble earthMarsKappa xbar₀ 0 from rfl]
    have hU0 : U 0 = evalPolicyOnSigma (fun _ ↦ u₀) (utSigmaEnsemble earthMarsKappa xbar₀ 0) := rfl
    rw [hU0]
    exact lowThrust_tsoc_stageCost_exact_at_zero_cov hx.ne' hx.ne' earthMarsMassLeakEps
      (fun _ ↦ u₀) xbar₀ (R 0)
  · intro k _
    exact tsocNextCov_posSemidef hx hκ hx hκ _

/-- Non-constant control sigma-point witness on the Earth–Mars state/control dimensions: a control
ensemble varying across sigma points has strictly positive variance `tsocControlNormSqVar > 0`,
satisfies both the exact and smoothed $3\sigma$ control constraints (`≤ 0`), and extends to an
exact interpolating policy on `utSigmaEnsemble` around `earthMarsCovR`. -/
theorem exists_nonconstant_sigmaControl_feasible :
    ∃ (U : SigmaControl 4 2) (μ : (Fin 4 → ℝ) → (Fin 2 → ℝ)),
      0 < tsocControlNormSqVar earthMarsKappa U ∧
      tsocControlConstraint earthMarsKappa earthMarsUUB U ≤ 0 ∧
      tsocControlConstraintSmooth earthMarsKappa (1e-4) earthMarsUUB U ≤ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) μ ∧
      evalPolicyOnSigma μ
        (utSigmaEnsemble earthMarsKappa (lowThrustState earthInitPos earthInitVel)
          (lowThrustCovR earthMarsSigmaRSq earthMarsSigmaVSq)) = U := by
  let u₀ : Fin 2 → ℝ := ![earthMarsUUB / 2, 0]
  let U : SigmaControl 4 2 := fun i ↦ if i = 0 then u₀ else 0
  let xbar₀ := lowThrustState earthInitPos earthInitVel
  let R₀ := lowThrustCovR earthMarsSigmaRSq earthMarsSigmaVSq
  let μ := sigmaPointInterpolatingPolicy earthMarsKappa xbar₀ R₀ U
  have hx : 0 < ((4 : ℕ) : ℝ) + earthMarsKappa := by
    rw [earthMarsKappa_def]
    norm_num
  have hκ : 0 ≤ earthMarsKappa := by
    rw [earthMarsKappa_def]
    norm_num
  have hbounds : ∀ i : Fin (2 * 4 + 1),
      0 ≤ U i ⬝ᵥ U i ∧ U i ⬝ᵥ U i ≤ earthMarsUUB ^ 2 / 4 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hdot : U 0 ⬝ᵥ U 0 = earthMarsUUB ^ 2 / 4 := by
        simp [U, u₀, dotProduct, Fin.sum_univ_two]
        ring
      rw [hdot]
      exact ⟨by positivity, le_rfl⟩
    · have hdot : U i ⬝ᵥ U i = 0 := by simp [U, hi]
      rw [hdot]
      exact ⟨le_rfl, by positivity⟩
  have hvar_pos : 0 < tsocControlNormSqVar earthMarsKappa U := by
    have hnn := tsocControlNormSqVar_nonneg hx hκ U
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    rw [tsocControlNormSqVar_def] at hzero
    have hterm_nn : ∀ i : Fin (2 * 4 + 1),
        0 ≤ utWeight 4 earthMarsKappa i *
          ((U i ⬝ᵥ U i) - tsocControlNormSqMean earthMarsKappa U) ^ 2 := fun i ↦
      mul_nonneg (utWeight_nonneg_of_nonneg hx hκ i) (sq_nonneg _)
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hzero.symm
    have hκ_pos : 0 < earthMarsKappa := by
      rw [earthMarsKappa_def]
      norm_num
    have h0 := hsum0 0 (Finset.mem_univ 0)
    have h1 := hsum0 1 (Finset.mem_univ 1)
    have hw0 := (utWeight_pos_of_pos 4 hκ_pos 0).ne'
    have hw1 := (utWeight_pos_of_pos 4 hκ_pos 1).ne'
    have hm0 : U 0 ⬝ᵥ U 0 = tsocControlNormSqMean earthMarsKappa U :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hw0))
    have hm1 : U 1 ⬝ᵥ U 1 = tsocControlNormSqMean earthMarsKappa U :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hw1))
    have h0dot : U 0 ⬝ᵥ U 0 = earthMarsUUB ^ 2 / 4 := by
      simp [U, u₀, dotProduct, Fin.sum_univ_two]
      ring
    have h1dot : U 1 ⬝ᵥ U 1 = 0 := by simp [U]
    have hsq0 : earthMarsUUB ^ 2 / 4 = 0 := by linarith
    rw [earthMarsUUB_def] at hsq0
    norm_num at hsq0
  have hcons := tsocControlConstraint_le_of_bounds hx hκ earthMarsUUB hbounds
  have hcons_le : tsocControlConstraint earthMarsKappa earthMarsUUB U ≤ 0 := by
    linarith
  have hsmooth_le : tsocControlConstraintSmooth earthMarsKappa (1e-4) earthMarsUUB U ≤ 0 :=
    (tsocControlConstraintSmooth_le hx hκ (by norm_num) earthMarsUUB U).trans hcons_le
  refine ⟨U, μ, hvar_pos, hcons_le, hsmooth_le,
    contDiff_sigmaPointInterpolatingPolicy earthMarsKappa xbar₀ R₀ U,
    evalPolicyOnSigma_sigmaPointInterpolatingPolicy hx xbar₀ posDef_earthMarsCovR U⟩

end FullTSOCAndBenchmarks

end Papers.arxiv_2202_12158
