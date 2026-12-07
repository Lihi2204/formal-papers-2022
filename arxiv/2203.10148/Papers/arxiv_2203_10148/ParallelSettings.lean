module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kamel Riahi, "PiTSBiCG: Parallel in
   Time Stable Bi-Conjugate Gradient Algorithm", arXiv:2203.10148,
   https://arxiv.org/abs/2203.10148. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.MultipleShooting
public import TauCeti.Analysis.Semigroups.CauchyProblem.Inhomogeneous

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel-in-Time Multiple-Shooting Settings for PiTSBiCG

Formalization of the parallel-in-time multiple-shooting problem and algebraic Parareal recurrence
from Section 2 of Mohamed Kamel Riahi, *PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient
Algorithm* (`arXiv:2203.10148v1`), under standard Lean axioms over arbitrary real inner-product
and Hilbert spaces $H$.

## Main declarations

- `Papers.arxiv_2203_10148.subintervalStep`,
  `Papers.arxiv_2203_10148.subintervalStepNNReal`,
  `Papers.arxiv_2203_10148.timeBreakpoint`: uniform time-grid step size $\Delta t = T / N$ and
  breakpoints $T_n = n \Delta t$.
- `Papers.arxiv_2203_10148.fineSystemOp`,
  `Papers.arxiv_2203_10148.coarseSystemOp`,
  `Papers.arxiv_2203_10148.coarseSystemInvOp`,
  `Papers.arxiv_2203_10148.systemRHS`,
  `Papers.arxiv_2203_10148.forcedSystemRHS`,
  `Papers.arxiv_2203_10148.forcedSubintervalSource`: block lower-bidiagonal fine and coarse
  time-stepping operators $\mathbfcal{F}$ and $\mathbfcal{G}$ on $\ell^2(\mathrm{Fin}\ N; H)$,
  lower-triangular preconditioner inverse $\mathbfcal{G}^{-1}$, and unforced/forced shooting
  right-hand sides.
- `Papers.arxiv_2203_10148.IsContinuityCondition`,
  `Papers.arxiv_2203_10148.IsForcedContinuityCondition`,
  `Papers.arxiv_2203_10148.isContinuityCondition_iff_fineSystemOp`,
  `Papers.arxiv_2203_10148.isContinuityCondition_iff_pow`,
  `Papers.arxiv_2203_10148.isForcedContinuityCondition_iff_fineSystemOp`: equivalence between
  sub-interval continuity across $[T_n, T_{n+1}]$ and the block lower-bidiagonal linear system.
- `Papers.arxiv_2203_10148.mildSolution_solves_fineSystemOp`,
  `Papers.arxiv_2203_10148.classicalSolution_solves_fineSystemOp`,
  `Papers.arxiv_2203_10148.forcedMildSolution_solves_fineSystemOp`,
  `Papers.arxiv_2203_10148.subintervalMildSolution_continuity_iff_fineSystemOp`,
  `Papers.arxiv_2203_10148.IsEvolutionFamily`,
  `Papers.arxiv_2203_10148.evolutionFamily_solves_fineSystemOp`: unique satisfaction of the
  multiple-shooting linear system by homogeneous, forced/inhomogeneous, sub-interval, and
  two-parameter evolution-family Cauchy problem solutions.
- `Papers.arxiv_2203_10148.pararealSchemeStep`,
  `Papers.arxiv_2203_10148.pararealAlgebraicStep`,
  `Papers.arxiv_2203_10148.pararealSchemeStep_eq_pararealAlgebraicStep`,
  `Papers.arxiv_2203_10148.pararealAlgebraicStep_iterate_eq_exact`: algebraic equivalence between
  the Parareal predictor–corrector recurrence and preconditioned Richardson iteration, with exact
  convergence in at most $N$ steps.
- `Papers.arxiv_2203_10148.literalPrintedPararealStep`,
  `Papers.arxiv_2203_10148.literalPrintedPararealStep_eq_pow`,
  `Papers.arxiv_2203_10148.literalPrintedPararealStep_ne_algebraic`,
  `Papers.arxiv_2203_10148.exists_literalPrintedPararealStep_ne_algebraic`: analysis of the
  literal printed Parareal update showing collapse to sequential fine propagation and explicit
  separation from `pararealAlgebraicStep`.

## Source correspondence

- `pitsbicg-riahi2021.tex`, Section 2 (*Parallel in time settings*):
  - Time-interval decomposition $[T_n, T_{n+1}]$: `subintervalStep`, `subintervalStepNNReal`,
    `timeBreakpoint` and its monotonicity/endpoint properties.
  - Global Cauchy problem Eq. (1), sub-interval Cauchy problems Eq. (2), continuity condition
    Eq. (3), and block linear system Eq. (4): `IsContinuityCondition`,
    `IsForcedContinuityCondition`, `fineSystemOp`, `systemRHS`, `forcedSystemRHS`,
    `forcedSubintervalSource`, `isContinuityCondition_iff_fineSystemOp`,
    `isContinuityCondition_iff_pow`, `isForcedContinuityCondition_iff_fineSystemOp`,
    `mildSolution_solves_fineSystemOp`, `classicalSolution_solves_fineSystemOp`,
    `forcedMildSolution_solves_fineSystemOp`, `subintervalMildSolution_continuity_iff_fineSystemOp`,
    `IsEvolutionFamily`, `evolutionFamily_solves_fineSystemOp`.
  - Parareal predictor–corrector update Eq. (5) and preconditioned algebraic form Eq. (6):
    `pararealSchemeStep`, `pararealAlgebraicStep`, `coarseSystemOp`, `coarseSystemInvOp`,
    `pararealSchemeStep_eq_pararealAlgebraicStep`, `pararealAlgebraicStep_iterate_eq_exact`,
    together with `literalPrintedPararealStep` and its counterexample
    `exists_literalPrintedPararealStep_ne_algebraic`.

## Formalization Notes

- Typographical discrepancy in `pitsbicg-riahi2021.tex`, Section 2, Eq. (5): the
  printed Parareal recurrence writes
  $\lambda_{n+1}^{k+1} = \mathcal{G}_\Delta(\lambda_n^{k+1}) + \mathcal{F}_\Delta(\lambda_n^{k+1})
  - \mathcal{G}_\Delta(\lambda_n^{k+1})$ with superscript $k+1$ on all three right-hand side
  terms instead of $\mathcal{F}_\Delta(\lambda_n^k) - \mathcal{G}_\Delta(\lambda_n^k)$. As
  proved in `literalPrintedPararealStep_eq_pow` and
  `exists_literalPrintedPararealStep_ne_algebraic`, the literal printed formula cancels
  $\mathcal{G}_\Delta(\lambda_n^{k+1})$ and collapses to sequential fine propagation
  $\lambda_n^{k+1} = \mathcal{F}_\Delta^n(\lambda_0)$, whereas the standard Parareal update
  `pararealSchemeStep` agrees with the preconditioned algebraic update `pararealAlgebraicStep`.
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2203_10148

section TimeGrid

/-- Uniform sub-interval step size `Δt = T / N` for partitioning `[0, T]` into `N`
sub-intervals. -/
@[expose]
def subintervalStep (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

/-- Definitional expansion of `subintervalStep`. -/
theorem subintervalStep_def (T : ℝ) (N : ℕ) :
    subintervalStep T N = T / (N : ℝ) :=
  rfl

/-- Evaluation of `subintervalStep` at `T = 0`. -/
@[simp, grind =]
theorem subintervalStep_zero_left (N : ℕ) :
    subintervalStep 0 N = 0 := by
  rw [subintervalStep_def, zero_div]

/-- Evaluation of `subintervalStep` at `N = 0`. -/
@[simp, grind =]
theorem subintervalStep_zero_right (T : ℝ) :
    subintervalStep T 0 = 0 := by
  rw [subintervalStep_def, Nat.cast_zero, div_zero]

/-- Nonnegativity of `subintervalStep T N` whenever `0 ≤ T`. -/
theorem subintervalStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    0 ≤ subintervalStep T N := by
  rw [subintervalStep_def]
  exact div_nonneg hT (Nat.cast_nonneg N)

/-- Positivity of `subintervalStep T N` whenever `0 < T` and `N ≠ 0`. -/
theorem subintervalStep_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : N ≠ 0) :
    0 < subintervalStep T N := by
  rw [subintervalStep_def]
  exact div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

/-- Nonnegative real sub-interval step size `Δt = T / N` for `T : ℝ≥0`. -/
@[expose]
def subintervalStepNNReal (T : ℝ≥0) (N : ℕ) : ℝ≥0 :=
  T / (N : ℝ≥0)

/-- Definitional expansion of `subintervalStepNNReal`. -/
theorem subintervalStepNNReal_def (T : ℝ≥0) (N : ℕ) :
    subintervalStepNNReal T N = T / (N : ℝ≥0) :=
  rfl

/-- Real coercion of `subintervalStepNNReal T N` agrees with `subintervalStep (T : ℝ) N`. -/
@[simp, grind =]
theorem coe_subintervalStepNNReal (T : ℝ≥0) (N : ℕ) :
    (subintervalStepNNReal T N : ℝ) = subintervalStep (T : ℝ) N := by
  rw [subintervalStepNNReal_def, subintervalStep_def, NNReal.coe_div, NNReal.coe_natCast]

/-- Uniform time-grid breakpoint `T_n = n * Δt` on `[0, T]` with `N` sub-intervals. -/
@[expose]
def timeBreakpoint (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * subintervalStep T N

/-- Definitional expansion of `timeBreakpoint`. -/
theorem timeBreakpoint_def (T : ℝ) (N n : ℕ) :
    timeBreakpoint T N n = (n : ℝ) * subintervalStep T N :=
  rfl

/-- Initial time breakpoint `T_0 = 0`. -/
@[simp, grind =]
theorem timeBreakpoint_zero (T : ℝ) (N : ℕ) :
    timeBreakpoint T N 0 = 0 := by
  rw [timeBreakpoint_def, Nat.cast_zero, zero_mul]

/-- Successor recurrence `T_{n + 1} = T_n + Δt` for uniform time breakpoints. -/
@[simp, grind =]
theorem timeBreakpoint_succ (T : ℝ) (N n : ℕ) :
    timeBreakpoint T N (n + 1) = timeBreakpoint T N n + subintervalStep T N := by
  rw [timeBreakpoint_def, timeBreakpoint_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Terminal time breakpoint `T_N = T` whenever `N ≠ 0`. -/
theorem timeBreakpoint_self (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    timeBreakpoint T N N = T := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [timeBreakpoint_def, subintervalStep_def, mul_div_cancel₀ _ hN']

/-- Strict monotonicity of the time grid `n ↦ T_n` when `0 < T` and `N ≠ 0`. -/
theorem timeBreakpoint_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : N ≠ 0) :
    StrictMono (timeBreakpoint T N) := by
  intro m n hmn
  rw [timeBreakpoint_def, timeBreakpoint_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) (subintervalStep_pos hT hN)

/-- Nonnegativity of time breakpoints `0 ≤ T_n` when `0 ≤ T`. -/
theorem timeBreakpoint_nonneg {T : ℝ} (hT : 0 ≤ T) (N n : ℕ) :
    0 ≤ timeBreakpoint T N n := by
  rw [timeBreakpoint_def]
  exact mul_nonneg (Nat.cast_nonneg n) (subintervalStep_nonneg hT N)

/-- Upper endpoint bound `T_n ≤ T` for `0 ≤ T` and `n ≤ N`. -/
theorem timeBreakpoint_le {T : ℝ} (hT : 0 ≤ T) {N n : ℕ} (hn : n ≤ N) :
    timeBreakpoint T N n ≤ T := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : n = 0 := Nat.le_zero.mp hn
    simpa [timeBreakpoint_zero] using hT
  · calc
      timeBreakpoint T N n = (n : ℝ) * subintervalStep T N := timeBreakpoint_def T N n
      _ ≤ (N : ℝ) * subintervalStep T N :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (subintervalStep_nonneg hT N)
      _ = timeBreakpoint T N N := (timeBreakpoint_def T N N).symm
      _ = T := timeBreakpoint_self T hN

end TimeGrid

section ShootingRHS

/-- Forced multiple-shooting right-hand side `(y0, fStep 0, ..., fStep (N - 2))` in
`PiLp 2 (fun _ : Fin N ↦ H)`. -/
@[expose]
def forcedSystemRHS {H : Type*} (N : ℕ) (y0 : H) (fStep : Fin (N - 1) → H) :
    PiLp 2 (fun _ : Fin N ↦ H) :=
  NumericalAnalysis.MultipleShooting.forcedShootingRHS N y0 fStep

/-- Definitional expansion of `forcedSystemRHS`. -/
theorem forcedSystemRHS_def {H : Type*} (N : ℕ) (y0 : H) (fStep : Fin (N - 1) → H) :
    forcedSystemRHS N y0 fStep = NumericalAnalysis.MultipleShooting.forcedShootingRHS N y0 fStep :=
  rfl

/-- Initial coordinate evaluation of `forcedSystemRHS` at `0 : Fin N`. -/
@[simp, grind =]
theorem forcedSystemRHS_zero {H : Type*} (N : ℕ) [NeZero N] (y0 : H)
    (fStep : Fin (N - 1) → H) :
    forcedSystemRHS N y0 fStep 0 = y0 :=
  NumericalAnalysis.MultipleShooting.forcedShootingRHS_zero N y0 fStep

/-- Successor coordinate evaluation of `forcedSystemRHS` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem forcedSystemRHS_succ {H : Type*} {n : ℕ} (y0 : H) (fStep : Fin n → H) (i : Fin n) :
    forcedSystemRHS (n + 1) y0 fStep i.succ = fStep i :=
  NumericalAnalysis.MultipleShooting.forcedShootingRHS_succ y0 fStep i

/-- Index-constructor successor evaluation of `forcedSystemRHS`. -/
@[simp, grind =]
theorem forcedSystemRHS_mk_succ {H : Type*} {N : ℕ} (y0 : H) (fStep : Fin (N - 1) → H) (k : ℕ)
    (hk : k + 1 < N) :
    forcedSystemRHS N y0 fStep ⟨k + 1, hk⟩ = fStep ⟨k, Nat.lt_pred_of_succ_lt hk⟩ :=
  NumericalAnalysis.MultipleShooting.forcedShootingRHS_mk_succ y0 fStep k hk

/-- Unforced multiple-shooting right-hand side `(y0, 0, ..., 0)` in
`PiLp 2 (fun _ : Fin N ↦ H)`. -/
@[expose]
def systemRHS {H : Type*} [Zero H] (N : ℕ) (y0 : H) : PiLp 2 (fun _ : Fin N ↦ H) :=
  NumericalAnalysis.MultipleShooting.shootingRHS N y0

/-- Definitional expansion of `systemRHS`. -/
theorem systemRHS_def {H : Type*} [Zero H] (N : ℕ) (y0 : H) :
    systemRHS N y0 = NumericalAnalysis.MultipleShooting.shootingRHS N y0 :=
  rfl

/-- Coordinatewise evaluation of `systemRHS`. -/
@[simp, grind =]
theorem systemRHS_apply {H : Type*} [Zero H] (N : ℕ) (y0 : H) (i : Fin N) :
    systemRHS N y0 i = if (i : ℕ) = 0 then y0 else 0 :=
  NumericalAnalysis.MultipleShooting.shootingRHS_apply N y0 i

/-- Vanishing sub-interval forcing reduces `forcedSystemRHS` to `systemRHS`. -/
@[simp, grind =]
theorem forcedSystemRHS_zero_right {H : Type*} [Zero H] (N : ℕ) (y0 : H) :
    forcedSystemRHS N y0 0 = systemRHS N y0 :=
  NumericalAnalysis.MultipleShooting.forcedShootingRHS_zero_right N y0

end ShootingRHS

section MultipleShootingSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Block lower-bidiagonal fine time-stepping operator `F` on `PiLp 2 (fun _ : Fin N ↦ H)`. -/
@[expose]
def fineSystemOp (N : ℕ) (F : H →L[ℝ] H) :
    PiLp 2 (fun _ : Fin N ↦ H) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ H) :=
  NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F

/-- Definitional expansion of `fineSystemOp`. -/
theorem fineSystemOp_def (N : ℕ) (F : H →L[ℝ] H) :
    fineSystemOp N F = NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F :=
  rfl

/-- Coordinatewise evaluation of `fineSystemOp`. -/
@[simp, grind =]
theorem fineSystemOp_apply (N : ℕ) (F : H →L[ℝ] H)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) (i : Fin N) :
    fineSystemOp N F x i = NumericalAnalysis.MultipleShooting.blockLowerBidiag N F x i :=
  NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply N F x i

/-- Block lower-bidiagonal coarse time-stepping operator `G` on `PiLp 2 (fun _ : Fin N ↦ H)`. -/
@[expose]
def coarseSystemOp (N : ℕ) (G : H →L[ℝ] H) :
    PiLp 2 (fun _ : Fin N ↦ H) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ H) :=
  NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N G

/-- Definitional expansion of `coarseSystemOp`. -/
theorem coarseSystemOp_def (N : ℕ) (G : H →L[ℝ] H) :
    coarseSystemOp N G = NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N G :=
  rfl

/-- Coordinatewise evaluation of `coarseSystemOp`. -/
@[simp, grind =]
theorem coarseSystemOp_apply (N : ℕ) (G : H →L[ℝ] H)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) (i : Fin N) :
    coarseSystemOp N G x i = NumericalAnalysis.MultipleShooting.blockLowerBidiag N G x i :=
  NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply N G x i

/-- Explicit lower-triangular power inverse `G⁻¹` of the coarse operator `coarseSystemOp N G`. -/
@[expose]
def coarseSystemInvOp (N : ℕ) (G : H →L[ℝ] H) :
    PiLp 2 (fun _ : Fin N ↦ H) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ H) :=
  NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp N G

/-- Definitional expansion of `coarseSystemInvOp`. -/
theorem coarseSystemInvOp_def (N : ℕ) (G : H →L[ℝ] H) :
    coarseSystemInvOp N G = NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp N G :=
  rfl

/-- Coordinatewise evaluation of `coarseSystemInvOp`. -/
@[simp, grind =]
theorem coarseSystemInvOp_apply (N : ℕ) (G : H →L[ℝ] H)
    (y : PiLp 2 (fun _ : Fin N ↦ H)) (i : Fin N) :
    coarseSystemInvOp N G y i = NumericalAnalysis.MultipleShooting.blockLowerTriPowers N G y i :=
  NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_apply N G y i

/-- Right-inverse identity `coarseSystemOp N G ∘L coarseSystemInvOp N G = id`. -/
@[simp, grind =]
theorem coarseSystemOp_comp_coarseSystemInvOp (N : ℕ) (G : H →L[ℝ] H) :
    coarseSystemOp N G ∘L coarseSystemInvOp N G =
      ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ H)) :=
  NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_comp_blockLowerTriPowersOp N G

/-- Left-inverse identity `coarseSystemInvOp N G ∘L coarseSystemOp N G = id`. -/
@[simp, grind =]
theorem coarseSystemInvOp_comp_coarseSystemOp (N : ℕ) (G : H →L[ℝ] H) :
    coarseSystemInvOp N G ∘L coarseSystemOp N G =
      ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ H)) :=
  NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_comp_blockLowerBidiagOp N G

/-- Continuity condition across the sub-intervals `[T_n, T_{n+1}]` for the homogeneous Cauchy
problem: `lam 0 = y0` (when `0 < N`) and `lam (n + 1) = F (lam n)` for all `n + 1 < N`. -/
@[expose]
def IsContinuityCondition (N : ℕ) (F : H →L[ℝ] H) (y0 : H) (lam : Fin N → H) : Prop :=
  (∀ h0 : 0 < N, lam ⟨0, h0⟩ = y0) ∧
    (∀ n : Fin N, ∀ hn : n.1 + 1 < N, lam ⟨n.1 + 1, hn⟩ = F (lam n))

/-- Definitional characterization of `IsContinuityCondition`. -/
theorem isContinuityCondition_def (N : ℕ) (F : H →L[ℝ] H) (y0 : H) (lam : Fin N → H) :
    IsContinuityCondition N F y0 lam ↔
      (∀ h0 : 0 < N, lam ⟨0, h0⟩ = y0) ∧
        (∀ n : Fin N, ∀ hn : n.1 + 1 < N, lam ⟨n.1 + 1, hn⟩ = F (lam n)) :=
  Iff.rfl

/-- Forced continuity condition across the sub-intervals `[T_n, T_{n+1}]` with sub-interval
source contributions `fStep`: `lam 0 = y0` (when `0 < N`) and
`lam (n + 1) = F (lam n) + fStep n` for all `n + 1 < N`. -/
@[expose]
def IsForcedContinuityCondition (N : ℕ) (F : H →L[ℝ] H) (y0 : H)
    (fStep : Fin (N - 1) → H) (lam : Fin N → H) : Prop :=
  (∀ h0 : 0 < N, lam ⟨0, h0⟩ = y0) ∧
    (∀ n : Fin N, ∀ hn : n.1 + 1 < N,
      lam ⟨n.1 + 1, hn⟩ = F (lam n) + fStep ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩)

/-- Definitional characterization of `IsForcedContinuityCondition`. -/
theorem isForcedContinuityCondition_def (N : ℕ) (F : H →L[ℝ] H) (y0 : H)
    (fStep : Fin (N - 1) → H) (lam : Fin N → H) :
    IsForcedContinuityCondition N F y0 fStep lam ↔
      (∀ h0 : 0 < N, lam ⟨0, h0⟩ = y0) ∧
        (∀ n : Fin N, ∀ hn : n.1 + 1 < N,
          lam ⟨n.1 + 1, hn⟩ = F (lam n) + fStep ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩) :=
  Iff.rfl

/-- Vanishing forcing reduces `IsForcedContinuityCondition` to `IsContinuityCondition`. -/
@[simp, grind =]
theorem isForcedContinuityCondition_zero (N : ℕ) (F : H →L[ℝ] H) (y0 : H)
    (lam : Fin N → H) :
    IsForcedContinuityCondition N F y0 0 lam ↔ IsContinuityCondition N F y0 lam := by
  simp [isForcedContinuityCondition_def, isContinuityCondition_def]

/-- Equivalence between the homogeneous sub-interval continuity condition `IsContinuityCondition`
and the block lower-bidiagonal linear system `fineSystemOp N F x = systemRHS N y0`. -/
theorem isContinuityCondition_iff_fineSystemOp (N : ℕ) (F : H →L[ℝ] H) (y0 : H)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    IsContinuityCondition N F y0 (WithLp.ofLp x) ↔ fineSystemOp N F x = systemRHS N y0 := by
  rw [fineSystemOp_def, systemRHS_def,
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_shootingRHS_iff,
    isContinuityCondition_def]
  constructor
  · rintro ⟨h0, hstep⟩
    exact ⟨h0, fun k hk ↦ hstep ⟨k, Nat.lt_of_succ_lt hk⟩ hk⟩
  · rintro ⟨h0, hstep⟩
    exact ⟨h0, fun n hn ↦ hstep n.1 hn⟩

/-- Closed-form power characterization of `IsContinuityCondition`: `lam` satisfies the
sub-interval continuity condition if and only if `x n = (F ^ n.1) y0` for all `n : Fin N`. -/
theorem isContinuityCondition_iff_pow (N : ℕ) (F : H →L[ℝ] H) (y0 : H)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    IsContinuityCondition N F y0 (WithLp.ofLp x) ↔ ∀ n : Fin N, x n = (F ^ n.1) y0 := by
  rw [isContinuityCondition_iff_fineSystemOp, fineSystemOp_def, systemRHS_def,
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_shootingRHS_iff_pow]

/-- Equivalence between the forced sub-interval continuity condition
`IsForcedContinuityCondition` and the forced block lower-bidiagonal system
`fineSystemOp N F x = forcedSystemRHS N y0 fStep`. -/
theorem isForcedContinuityCondition_iff_fineSystemOp (N : ℕ) (F : H →L[ℝ] H) (y0 : H)
    (fStep : Fin (N - 1) → H) (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    IsForcedContinuityCondition N F y0 fStep (WithLp.ofLp x) ↔
      fineSystemOp N F x = forcedSystemRHS N y0 fStep := by
  rw [fineSystemOp_def, forcedSystemRHS_def,
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_forcedShootingRHS_iff,
    isForcedContinuityCondition_def]
  constructor
  · rintro ⟨h0, hstep⟩
    exact ⟨h0, fun k hk ↦ hstep ⟨k, Nat.lt_of_succ_lt hk⟩ hk⟩
  · rintro ⟨h0, hstep⟩
    exact ⟨h0, fun n hn ↦ hstep n.1 hn⟩

private lemma orbit_solves_fineSystemOp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (y0 : H) {u : ℝ → H}
    (horbit : ∀ t : ℝ, 0 ≤ t → u t = S.realOperator t y0) :
    WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n)) =
        WithLp.toLp 2 (fun n : Fin N ↦ S ((n : ℕ) * subintervalStepNNReal T N) y0) ∧
      fineSystemOp N (S (subintervalStepNNReal T N))
          (WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n))) =
        systemRHS N y0 ∧
      ∀ z : PiLp 2 (fun _ : Fin N ↦ H),
        fineSystemOp N (S (subintervalStepNNReal T N)) z = systemRHS N y0 →
          z = WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n)) := by
  set Δt : ℝ≥0 := subintervalStepNNReal T N
  set F : H →L[ℝ] H := S Δt
  set x : PiLp 2 (fun _ : Fin N ↦ H) :=
    WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n))
  have hx_eq : x = WithLp.toLp 2 (fun n : Fin N ↦ S ((n : ℕ) * Δt) y0) := by
    ext n
    have hnonneg : 0 ≤ timeBreakpoint (T : ℝ) N n := timeBreakpoint_nonneg T.coe_nonneg N n
    have htime : timeBreakpoint (T : ℝ) N n = (((n : ℕ) * Δt : ℝ≥0) : ℝ) := by
      rw [timeBreakpoint_def, NNReal.coe_mul, NNReal.coe_natCast, coe_subintervalStepNNReal]
    change u (timeBreakpoint (T : ℝ) N n) = S ((n : ℕ) * Δt) y0
    rw [horbit _ hnonneg, htime, S.realOperator_coe]
  have hsolve : fineSystemOp N F x = systemRHS N y0 := by
    rw [hx_eq, fineSystemOp_def, systemRHS_def,
      NumericalAnalysis.MultipleShooting.semigroup_orbit_eq_shootingRHS]
    intro n
    rfl
  refine ⟨hx_eq, hsolve, fun z hz ↦ ?_⟩
  obtain ⟨_, _, hw_uniq⟩ :=
    NumericalAnalysis.MultipleShooting.existsUnique_semigroup_orbit_shootingRHS N S Δt y0
  rw [fineSystemOp_def, systemRHS_def] at hz hsolve
  exact (hw_uniq z hz).trans (hw_uniq x hsolve).symm

/-- For any mild solution `u` of the autonomous Cauchy problem associated with a strongly
continuous semigroup `S`, the time-grid evaluation vector `x` at `timeBreakpoint T N n` equals
the discrete semigroup orbit `n ↦ S (n * Δt) y0` and is the unique solution of the fine
multiple-shooting system `fineSystemOp N (S Δt) x = systemRHS N y0`. -/
theorem mildSolution_solves_fineSystemOp [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (y0 : H) {u : ℝ → H}
    (hu : TauCeti.Semigroups.IsMildSolution S.generator y0 u) :
    let Δt : ℝ≥0 := subintervalStepNNReal T N
    let F : H →L[ℝ] H := S Δt
    let x : PiLp 2 (fun _ : Fin N ↦ H) :=
      WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n))
    x = WithLp.toLp 2 (fun n : Fin N ↦ S ((n : ℕ) * Δt) y0) ∧
      fineSystemOp N F x = systemRHS N y0 ∧
      ∀ z : PiLp 2 (fun _ : Fin N ↦ H), fineSystemOp N F z = systemRHS N y0 → z = x :=
  orbit_solves_fineSystemOp S T N y0 fun _ ht ↦ hu.eq_realOperator ht

/-- For any classical solution `u` of the autonomous Cauchy problem associated with a strongly
continuous semigroup `S`, the time-grid evaluation vector `x` at `timeBreakpoint T N n` equals
the discrete semigroup orbit `n ↦ S (n * Δt) y0` and is the unique solution of the fine
multiple-shooting system `fineSystemOp N (S Δt) x = systemRHS N y0`. -/
theorem classicalSolution_solves_fineSystemOp [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (y0 : H) {u : ℝ → H}
    (hu : TauCeti.Semigroups.IsClassicalSolution S.generator y0 u) :
    let Δt : ℝ≥0 := subintervalStepNNReal T N
    let F : H →L[ℝ] H := S Δt
    let x : PiLp 2 (fun _ : Fin N ↦ H) :=
      WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n))
    x = WithLp.toLp 2 (fun n : Fin N ↦ S ((n : ℕ) * Δt) y0) ∧
      fineSystemOp N F x = systemRHS N y0 ∧
      ∀ z : PiLp 2 (fun _ : Fin N ↦ H), fineSystemOp N F z = systemRHS N y0 → z = x :=
  orbit_solves_fineSystemOp S T N y0 fun _ ht ↦ hu.eq_realOperator ht

/-- Sub-interval Duhamel source vector `fStep : Fin (N - 1) → H` associated with a strongly
continuous semigroup `S` and forcing term `f : ℝ → H` on `[0, T]`:
`fStep n = ∫ s in Ioc (T_n) (T_{n+1}), S.realOperator (T_{n+1} - s) (f s)`. -/
@[expose]
def forcedSubintervalSource (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (f : ℝ → H) (n : Fin (N - 1)) : H :=
  ∫ s in Set.Ioc (timeBreakpoint (T : ℝ) N n.1) (timeBreakpoint (T : ℝ) N (n.1 + 1)),
    S.realOperator (timeBreakpoint (T : ℝ) N (n.1 + 1) - s) (f s)

/-- Definitional expansion of `forcedSubintervalSource`. -/
theorem forcedSubintervalSource_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (f : ℝ → H) (n : Fin (N - 1)) :
    forcedSubintervalSource S T N f n =
      ∫ s in Set.Ioc (timeBreakpoint (T : ℝ) N n.1) (timeBreakpoint (T : ℝ) N (n.1 + 1)),
        S.realOperator (timeBreakpoint (T : ℝ) N (n.1 + 1) - s) (f s) :=
  rfl

/-- Vanishing forcing gives zero sub-interval Duhamel source. -/
@[simp, grind =]
theorem forcedSubintervalSource_zero (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) :
    forcedSubintervalSource S T N 0 = 0 := by
  ext n
  simp [forcedSubintervalSource_def]

private lemma duhamel_timeBreakpoint_succ [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) {f : ℝ → H}
    (hf : MeasureTheory.LocallyIntegrableOn f (Set.Ici 0))
    (n : ℕ) (hn : n + 1 < N) :
    S.duhamel f (timeBreakpoint (T : ℝ) N (n + 1)) =
      S (subintervalStepNNReal T N) (S.duhamel f (timeBreakpoint (T : ℝ) N n)) +
        forcedSubintervalSource S T N f ⟨n, Nat.lt_pred_of_succ_lt hn⟩ := by
  set t0 := timeBreakpoint (T : ℝ) N n
  set t1 := timeBreakpoint (T : ℝ) N (n + 1)
  set Δt : ℝ≥0 := subintervalStepNNReal T N
  have ht0 : 0 ≤ t0 := timeBreakpoint_nonneg T.coe_nonneg N n
  have hdt : 0 ≤ (Δt : ℝ) := Δt.coe_nonneg
  have ht1_eq : t1 = t0 + (Δt : ℝ) := by
    simp [t1, t0, Δt, timeBreakpoint_succ, coe_subintervalStepNNReal]
  have ht01 : t0 ≤ t1 := by linarith
  have hf_int1 : MeasureTheory.IntegrableOn f (Set.Ioc 0 t1) :=
    (hf.integrableOn_compact_subset
      (Set.Icc_subset_Ici_self : Set.Icc 0 t1 ⊆ Set.Ici 0) isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hf_int0 : MeasureTheory.IntegrableOn f (Set.Ioc 0 t0) :=
    hf_int1.mono_set (Set.Ioc_subset_Ioc_right ht01)
  have hduhamel1 :
      MeasureTheory.IntegrableOn (fun s ↦ S.realOperator (t1 - s) (f s)) (Set.Ioc 0 t1) :=
    S.integrableOn_realOperator_sub_apply hf_int1
  have hduhamel0 :
      MeasureTheory.IntegrableOn (fun s ↦ S.realOperator (t0 - s) (f s)) (Set.Ioc 0 t0) :=
    S.integrableOn_realOperator_sub_apply hf_int0
  have hint_0t0 :
      MeasureTheory.IntegrableOn (fun s ↦ S.realOperator (t1 - s) (f s)) (Set.Ioc 0 t0) :=
    hduhamel1.mono_set (Set.Ioc_subset_Ioc_right ht01)
  have hint_t0t1 :
      MeasureTheory.IntegrableOn (fun s ↦ S.realOperator (t1 - s) (f s)) (Set.Ioc t0 t1) :=
    hduhamel1.mono_set (Set.Ioc_subset_Ioc_left ht0)
  have hsplit : S.duhamel f t1 =
      (∫ s in Set.Ioc 0 t0, S.realOperator (t1 - s) (f s)) +
        ∫ s in Set.Ioc t0 t1, S.realOperator (t1 - s) (f s) := by
    rw [S.duhamel_def,
      ← Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ t0 by linarith) ht01]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hint_0t0 hint_t0t1
  have hleft :
      (∫ s in Set.Ioc 0 t0, S.realOperator (t1 - s) (f s)) =
        S Δt (S.duhamel f t0) := by
    have hcongr :
        (∫ s in Set.Ioc 0 t0, S.realOperator (t1 - s) (f s)) =
          ∫ s in Set.Ioc 0 t0, S Δt (S.realOperator (t0 - s) (f s)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hts : 0 ≤ t0 - s := sub_nonneg.mpr hs.2
      rw [show t1 - s = (Δt : ℝ) + (t0 - s) by linarith [ht1_eq],
        S.realOperator_add (Δt : ℝ) (t0 - s) hdt hts, ContinuousLinearMap.comp_apply,
        S.realOperator_coe]
    rw [hcongr, (S Δt).integral_comp_comm hduhamel0.integrable, S.duhamel_def]
  rw [hsplit, hleft, forcedSubintervalSource_def]

/-- For any mild solution `u` of the inhomogeneous (forced) autonomous Cauchy problem
`∂ₜu - A u = f`, `u(0) = y0` (`TauCeti.Semigroups.IsForcedMildSolution`), the time-grid
evaluation vector `x` at `timeBreakpoint T N n` equals Duhamel's formula on the grid, satisfies
`IsForcedContinuityCondition`, and is the unique solution of the forced multiple-shooting
linear system `fineSystemOp N (S Δt) x = forcedSystemRHS N y0 (forcedSubintervalSource S T N f)`.
-/
theorem forcedMildSolution_solves_fineSystemOp [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (y0 : H) {f u : ℝ → H}
    (hu : TauCeti.Semigroups.IsForcedMildSolution S.generator f y0 u) :
    let Δt : ℝ≥0 := subintervalStepNNReal T N
    let F : H →L[ℝ] H := S Δt
    let fStep : Fin (N - 1) → H := forcedSubintervalSource S T N f
    let x : PiLp 2 (fun _ : Fin N ↦ H) :=
      WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n))
    (∀ n : Fin N, x n = S ((n : ℕ) * Δt) y0 + S.duhamel f (timeBreakpoint (T : ℝ) N n)) ∧
      IsForcedContinuityCondition N F y0 fStep (WithLp.ofLp x) ∧
      fineSystemOp N F x = forcedSystemRHS N y0 fStep ∧
      ∀ z : PiLp 2 (fun _ : Fin N ↦ H),
        fineSystemOp N F z = forcedSystemRHS N y0 fStep → z = x := by
  set Δt : ℝ≥0 := subintervalStepNNReal T N
  set F : H →L[ℝ] H := S Δt
  set fStep : Fin (N - 1) → H := forcedSubintervalSource S T N f
  set x : PiLp 2 (fun _ : Fin N ↦ H) :=
    WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint (T : ℝ) N n))
  have hx_eq : ∀ n : Fin N,
      x n = S ((n : ℕ) * Δt) y0 + S.duhamel f (timeBreakpoint (T : ℝ) N n) := fun n ↦ by
    have hnonneg : 0 ≤ timeBreakpoint (T : ℝ) N n := timeBreakpoint_nonneg T.coe_nonneg N n
    have htime : timeBreakpoint (T : ℝ) N n = (((n : ℕ) * Δt : ℝ≥0) : ℝ) := by
      rw [timeBreakpoint_def, NNReal.coe_mul, NNReal.coe_natCast, coe_subintervalStepNNReal]
    change u (timeBreakpoint (T : ℝ) N n) =
      S ((n : ℕ) * Δt) y0 + S.duhamel f (timeBreakpoint (T : ℝ) N n)
    rw [hu.eq_realOperator_add_duhamel hnonneg, htime, S.realOperator_coe]
  have hcont : IsForcedContinuityCondition N F y0 fStep (WithLp.ofLp x) := by
    refine ⟨fun h0 ↦ ?_, fun n hn ↦ ?_⟩
    · change u (timeBreakpoint (T : ℝ) N 0) = y0
      rw [timeBreakpoint_zero]
      exact hu.apply_zero
    · change x ⟨n.1 + 1, hn⟩ = F (x n) + fStep ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩
      rw [hx_eq ⟨n.1 + 1, hn⟩, hx_eq n]
      have hsem : S (((n.1 + 1 : ℕ) : ℝ≥0) * Δt) y0 = F (S ((n.1 : ℝ≥0) * Δt) y0) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((n.1 : ℝ≥0) * Δt) Δt,
          S.map_add, ContinuousLinearMap.comp_apply]
      have hdu :
          S.duhamel f (timeBreakpoint (T : ℝ) N (n.1 + 1)) =
            F (S.duhamel f (timeBreakpoint (T : ℝ) N n.1)) +
              fStep ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩ :=
        duhamel_timeBreakpoint_succ S T N hu.locallyIntegrableOn n.1 hn
      dsimp only [Fin.val_mk]
      rw [hsem, hdu, map_add]
      abel
  have hsolve : fineSystemOp N F x = forcedSystemRHS N y0 fStep :=
    (isForcedContinuityCondition_iff_fineSystemOp N F y0 fStep x).mp hcont
  refine ⟨hx_eq, hcont, hsolve, fun z hz ↦ ?_⟩
  have hinv := DFunLike.congr_fun (coarseSystemInvOp_comp_coarseSystemOp N F)
  have hzx : coarseSystemInvOp N F (fineSystemOp N F z) =
      coarseSystemInvOp N F (fineSystemOp N F x) := by
    rw [hz, hsolve]
  simpa [coarseSystemOp_def, fineSystemOp_def] using
    (hinv z).symm.trans (hzx.trans (hinv x))

/-- Sub-interval Cauchy formulation (Eqs. (2) and (3) in Section 2): given sub-interval
mild solutions `y n` on `[T_n, T_{n+1}]` of `∂ₜy_n - A y_n = f` with initial values
`y n (T_n) = lam n`, the sub-interval continuity condition (`lam 0 = y0` and
`lam (n + 1) = y n (T_{n+1})`) holds if and only if `WithLp.toLp 2 lam` solves
`fineSystemOp N (S Δt) x = forcedSystemRHS N y0 (forcedSubintervalSource S T N f)`. -/
theorem subintervalMildSolution_continuity_iff_fineSystemOp [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (T : ℝ≥0) (N : ℕ) (y0 : H) {f : ℝ → H}
    (hf : MeasureTheory.LocallyIntegrableOn f (Set.Ici 0))
    (lam : Fin N → H) (y : Fin (N - 1) → ℝ → H)
    (hy_cont : ∀ n : Fin (N - 1),
      ContinuousOn (y n) (Set.Icc (timeBreakpoint (T : ℝ) N n.1)
        (timeBreakpoint (T : ℝ) N (n.1 + 1))))
    (hy_init : ∀ n : Fin (N - 1), y n (timeBreakpoint (T : ℝ) N n.1) = lam ⟨n.1, by omega⟩)
    (hy_mild : ∀ n : Fin (N - 1),
      ∀ t ∈ Set.Icc (timeBreakpoint (T : ℝ) N n.1) (timeBreakpoint (T : ℝ) N (n.1 + 1)),
        ∃ hdom :
          (∫ s in Set.Ioc (timeBreakpoint (T : ℝ) N n.1) t, y n s) ∈ S.generator.domain,
          S.generator ⟨∫ s in Set.Ioc (timeBreakpoint (T : ℝ) N n.1) t, y n s, hdom⟩ =
            y n t - y n (timeBreakpoint (T : ℝ) N n.1) -
              ∫ s in Set.Ioc (timeBreakpoint (T : ℝ) N n.1) t, f s) :
    ((∀ h0 : 0 < N, lam ⟨0, h0⟩ = y0) ∧
      ∀ n : Fin N, ∀ hn : n.1 + 1 < N,
        lam ⟨n.1 + 1, hn⟩ =
          y ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩ (timeBreakpoint (T : ℝ) N (n.1 + 1))) ↔
      fineSystemOp N (S (subintervalStepNNReal T N)) (WithLp.toLp 2 lam) =
        forcedSystemRHS N y0 (forcedSubintervalSource S T N f) := by
  set Δt : ℝ≥0 := subintervalStepNNReal T N
  set F : H →L[ℝ] H := S Δt
  set fStep : Fin (N - 1) → H := forcedSubintervalSource S T N f
  have hy_end : ∀ (n : Fin N) (hn : n.1 + 1 < N),
      y ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩ (timeBreakpoint (T : ℝ) N (n.1 + 1)) =
        F (lam n) + fStep ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩ := fun n hn ↦ by
    set k : Fin (N - 1) := ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩
    set t0 := timeBreakpoint (T : ℝ) N k.1
    set t1 := timeBreakpoint (T : ℝ) N (k.1 + 1)
    have ht0 : 0 ≤ t0 := timeBreakpoint_nonneg T.coe_nonneg N k.1
    have ht1_eq : t1 = t0 + (Δt : ℝ) := by
      simp [t1, t0, Δt, timeBreakpoint_succ, coe_subintervalStepNNReal]
    have ht01 : t0 ≤ t1 := by linarith [Δt.coe_nonneg]
    have hf_int : MeasureTheory.IntegrableOn f (Set.Ioc t0 t1) :=
      (hf.integrableOn_compact_subset
        (fun _ hx ↦ ht0.trans hx.1 : Set.Icc t0 t1 ⊆ Set.Ici 0) isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hduh := S.eqOn_realOperator_sub_add_setIntegral_of_generator_setIntegral_eq
      hf_int (hy_cont k) (hy_mild k) (⟨ht01, le_rfl⟩ : t1 ∈ Set.Icc t0 t1)
    dsimp only at hduh
    rw [hduh, show t1 - t0 = (Δt : ℝ) by linarith [ht1_eq], S.realOperator_coe,
      hy_init k]
    rfl
  rw [← isForcedContinuityCondition_iff_fineSystemOp N F y0 fStep (WithLp.toLp 2 lam),
    isForcedContinuityCondition_def]
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun n hn ↦ ?_⟩
    rw [WithLp.ofLp_toLp, hstep n hn, hy_end n hn]
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun n hn ↦ ?_⟩
    have hs := hstep n hn
    rw [WithLp.ofLp_toLp, ← hy_end n hn] at hs
    exact hs

/-- Two-parameter evolution family `U : ℝ → ℝ → H →L[ℝ] H` generated by a possibly
time-dependent linear differential operator `A(t, ·)` in Eq. (1): `U t t = id` and
`U t r ∘L U r s = U t s` for all `s ≤ r ≤ t`. -/
@[expose]
def IsEvolutionFamily (U : ℝ → ℝ → H →L[ℝ] H) : Prop :=
  (∀ t : ℝ, U t t = ContinuousLinearMap.id ℝ H) ∧
    ∀ s r t : ℝ, s ≤ r → r ≤ t → U t r ∘L U r s = U t s

/-- Definitional expansion of `IsEvolutionFamily`. -/
theorem isEvolutionFamily_def (U : ℝ → ℝ → H →L[ℝ] H) :
    IsEvolutionFamily U ↔
      (∀ t : ℝ, U t t = ContinuousLinearMap.id ℝ H) ∧
        ∀ s r t : ℝ, s ≤ r → r ≤ t → U t r ∘L U r s = U t s :=
  Iff.rfl

/-- Every strongly continuous semigroup `S` induces a two-parameter evolution family
`(t, s) ↦ S.realOperator (t - s)`. -/
theorem isEvolutionFamily_realOperator
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) :
    IsEvolutionFamily (fun t s ↦ S.realOperator (t - s)) := by
  refine ⟨fun t ↦ by simp, fun s r t hsr hrt ↦ ?_⟩
  rw [← S.realOperator_add (t - r) (r - s) (sub_nonneg.mpr hrt) (sub_nonneg.mpr hsr),
    sub_add_sub_cancel]

/-- For a two-parameter evolution family `U` generated by `A(t, ·)` on `[0, T]` (`0 ≤ T`) whose
sub-interval propagators `U (T_{n+1}) (T_n)` agree with a single step propagator `F` (the
autonomous / shift-invariant reduction in Section 2), `U (T_m) (T_n) = F ^ (m - n)` for all
`n ≤ m < N`, and any trajectory `u` satisfying the sub-interval Duhamel variation-of-constants
relation `u (T_{n+1}) = U (T_{n+1}) (T_n) (u (T_n)) + fStep n` with `u 0 = y0` uniquely solves
`fineSystemOp N F x = forcedSystemRHS N y0 fStep`. -/
theorem evolutionFamily_solves_fineSystemOp
    (U : ℝ → ℝ → H →L[ℝ] H) (hU : IsEvolutionFamily U)
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (F : H →L[ℝ] H)
    (hstep_eq : ∀ n : ℕ, n + 1 < N →
      U (timeBreakpoint T N (n + 1)) (timeBreakpoint T N n) = F)
    (y0 : H) (fStep : Fin (N - 1) → H) (u : ℝ → H)
    (hu0 : u 0 = y0)
    (hvar : ∀ (n : ℕ) (hn : n + 1 < N),
      u (timeBreakpoint T N (n + 1)) =
        U (timeBreakpoint T N (n + 1)) (timeBreakpoint T N n) (u (timeBreakpoint T N n)) +
          fStep ⟨n, Nat.lt_pred_of_succ_lt hn⟩) :
    let x : PiLp 2 (fun _ : Fin N ↦ H) :=
      WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint T N n))
    (∀ n m : ℕ, n ≤ m → m < N →
      U (timeBreakpoint T N m) (timeBreakpoint T N n) = F ^ (m - n)) ∧
      IsForcedContinuityCondition N F y0 fStep (WithLp.ofLp x) ∧
      fineSystemOp N F x = forcedSystemRHS N y0 fStep ∧
      ∀ z : PiLp 2 (fun _ : Fin N ↦ H),
        fineSystemOp N F z = forcedSystemRHS N y0 fStep → z = x := by
  have hcomp : ∀ n m : ℕ, n ≤ m → m < N →
      U (timeBreakpoint T N m) (timeBreakpoint T N n) = F ^ (m - n) := by
    intro n m hnm
    refine Nat.le_induction ?_ ?_ m hnm
    · intro _
      rw [Nat.sub_self, pow_zero, hU.1 (timeBreakpoint T N n)]
      rfl
    · intro k hnk ih hk1
      have hkN : k < N := Nat.lt_of_succ_lt hk1
      have hle1 : timeBreakpoint T N n ≤ timeBreakpoint T N k := by
        rw [timeBreakpoint_def, timeBreakpoint_def]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) (subintervalStep_nonneg hT N)
      have hle2 : timeBreakpoint T N k ≤ timeBreakpoint T N (k + 1) := by
        rw [timeBreakpoint_def, timeBreakpoint_def]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
          (subintervalStep_nonneg hT N)
      rw [← hU.2 _ _ _ hle1 hle2, hstep_eq k hk1, ih hkN,
        show k + 1 - n = (k - n) + 1 by omega, pow_succ']
      rfl
  set x : PiLp 2 (fun _ : Fin N ↦ H) :=
    WithLp.toLp 2 (fun n : Fin N ↦ u (timeBreakpoint T N n))
  have hcont : IsForcedContinuityCondition N F y0 fStep (WithLp.ofLp x) := by
    refine ⟨fun _ ↦ by change u (timeBreakpoint T N 0) = y0; rw [timeBreakpoint_zero, hu0],
      fun n hn ↦ ?_⟩
    change u (timeBreakpoint T N (n.1 + 1)) =
      F (u (timeBreakpoint T N n.1)) + fStep ⟨n.1, Nat.lt_pred_of_succ_lt hn⟩
    rw [hvar n.1 hn, hstep_eq n.1 hn]
  have hsolve : fineSystemOp N F x = forcedSystemRHS N y0 fStep :=
    (isForcedContinuityCondition_iff_fineSystemOp N F y0 fStep x).mp hcont
  refine ⟨hcomp, hcont, hsolve, fun z hz ↦ ?_⟩
  have hinv := DFunLike.congr_fun (coarseSystemInvOp_comp_coarseSystemOp N F)
  have hzx : coarseSystemInvOp N F (fineSystemOp N F z) =
      coarseSystemInvOp N F (fineSystemOp N F x) := by
    rw [hz, hsolve]
  simpa [coarseSystemOp_def, fineSystemOp_def] using
    (hinv z).symm.trans (hzx.trans (hinv x))

end MultipleShootingSystem

section PararealRecurrence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinatewise Parareal predictor–corrector update mapping `u` to `uNext` with `uNext 0 = y0`
and `uNext (n + 1) = G (uNext n) + F (u n) - G (u n)`. -/
@[expose]
def pararealSchemeStep (F G : H →L[ℝ] H) (y0 : H) {N : ℕ} (u : Fin N → H) : Fin N → H :=
  NumericalAnalysis.MultipleShooting.pararealStep F G y0 u

/-- Definitional expansion of `pararealSchemeStep`. -/
theorem pararealSchemeStep_def (F G : H →L[ℝ] H) (y0 : H) {N : ℕ} (u : Fin N → H) :
    pararealSchemeStep F G y0 u = NumericalAnalysis.MultipleShooting.pararealStep F G y0 u :=
  rfl

/-- Initial coordinate evaluation of `pararealSchemeStep` at `0 : Fin N`. -/
@[simp, grind =]
theorem pararealSchemeStep_zero (F G : H →L[ℝ] H) (y0 : H) {N : ℕ} [NeZero N]
    (u : Fin N → H) :
    pararealSchemeStep F G y0 u 0 = y0 :=
  NumericalAnalysis.MultipleShooting.pararealStep_zero F G y0 u

/-- Successor coordinate evaluation of `pararealSchemeStep` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem pararealSchemeStep_succ (F G : H →L[ℝ] H) (y0 : H) {n : ℕ}
    (u : Fin (n + 1) → H) (i : Fin n) :
    pararealSchemeStep F G y0 u i.succ =
      G (pararealSchemeStep F G y0 u i.castSucc) + F (u i.castSucc) - G (u i.castSucc) :=
  NumericalAnalysis.MultipleShooting.pararealStep_succ F G y0 u i

/-- Index-constructor successor evaluation of `pararealSchemeStep`. -/
@[simp, grind =]
theorem pararealSchemeStep_mk_succ (F G : H →L[ℝ] H) (y0 : H) {N : ℕ}
    (u : Fin N → H) (k : ℕ) (hk : k + 1 < N) :
    pararealSchemeStep F G y0 u ⟨k + 1, hk⟩ =
      G (pararealSchemeStep F G y0 u ⟨k, Nat.lt_of_succ_lt hk⟩) +
        F (u ⟨k, Nat.lt_of_succ_lt hk⟩) -
        G (u ⟨k, Nat.lt_of_succ_lt hk⟩) :=
  NumericalAnalysis.MultipleShooting.pararealStep_mk_succ F G y0 u k hk

/-- Preconditioned Richardson algebraic Parareal step
`x ↦ x + coarseSystemInvOp N G (rhs - fineSystemOp N F x)` on `PiLp 2 (fun _ : Fin N ↦ H)`. -/
@[expose]
def pararealAlgebraicStep (N : ℕ) (F G : H →L[ℝ] H)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ H)) : PiLp 2 (fun _ : Fin N ↦ H) :=
  NumericalAnalysis.MultipleShooting.pararealPrecondStep N F G rhs x

/-- Definitional expansion of `pararealAlgebraicStep`. -/
theorem pararealAlgebraicStep_def (N : ℕ) (F G : H →L[ℝ] H)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ H)) :
    pararealAlgebraicStep N F G rhs x =
      NumericalAnalysis.MultipleShooting.pararealPrecondStep N F G rhs x :=
  rfl

/-- Expansion of `pararealAlgebraicStep` in terms of `coarseSystemInvOp` and `fineSystemOp`. -/
@[simp, grind =]
theorem pararealAlgebraicStep_apply (N : ℕ) (F G : H →L[ℝ] H)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ H)) :
    pararealAlgebraicStep N F G rhs x =
      x + coarseSystemInvOp N G (rhs - fineSystemOp N F x) :=
  NumericalAnalysis.MultipleShooting.pararealPrecondStep_apply N F G rhs x

/-- Algebraic equivalence between the coordinate Parareal predictor–corrector sweep
`pararealSchemeStep` and the preconditioned Richardson step `pararealAlgebraicStep` at
`rhs = systemRHS N y0`. -/
theorem pararealSchemeStep_eq_pararealAlgebraicStep (N : ℕ) (F G : H →L[ℝ] H) (y0 : H)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    WithLp.toLp 2 (pararealSchemeStep F G y0 (WithLp.ofLp x)) =
      pararealAlgebraicStep N F G (systemRHS N y0) x := by
  rw [pararealSchemeStep_def, pararealAlgebraicStep_def, systemRHS_def]
  exact NumericalAnalysis.MultipleShooting.pararealStep_eq_pararealPrecondStep N F G y0 x

/-- Finite-step convergence of `pararealAlgebraicStep`: for any initial vector `x` and step count
`k ≥ N`, `(pararealAlgebraicStep N F G (systemRHS N y0))^[k] x` equals the exact fine orbit
`WithLp.toLp 2 (fun n : Fin N ↦ (F ^ n.1) y0)`. -/
theorem pararealAlgebraicStep_iterate_eq_exact (N : ℕ) (F G : H →L[ℝ] H) (y0 : H)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) {k : ℕ} (hk : N ≤ k) :
    (pararealAlgebraicStep N F G (systemRHS N y0))^[k] x =
      WithLp.toLp 2 (fun n : Fin N ↦ (F ^ n.1) y0) := by
  have hfun : pararealAlgebraicStep N F G (systemRHS N y0) =
      NumericalAnalysis.MultipleShooting.pararealPrecondStep N F G
        (NumericalAnalysis.MultipleShooting.shootingRHS N y0) := by
    ext z i
    rw [pararealAlgebraicStep_def, systemRHS_def]
  rw [hfun, NumericalAnalysis.MultipleShooting.pararealPrecondStep_iterate_eq_of_le N F G _ x hk]
  ext n
  rw [NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_apply]
  have hexact :
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
          (WithLp.toLp 2 fun j : Fin N ↦ (F ^ j.1) y0) =
        NumericalAnalysis.MultipleShooting.shootingRHS N y0 :=
    (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_shootingRHS_iff_pow N F y0 _).mpr
      fun _ ↦ rfl
  have hid := DFunLike.congr_fun
    (NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_comp_blockLowerBidiagOp N F)
    (WithLp.toLp 2 fun j : Fin N ↦ (F ^ j.1) y0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
  rw [← hexact]
  exact congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ H) ↦ z n) hid

/-- Literal printed Parareal recurrence in which all three right-hand side terms carry the
updated iterate `uNext n`: `uNext 0 = y0` and
`uNext (n + 1) = G (uNext n) + F (uNext n) - G (uNext n)`. -/
@[expose]
def literalPrintedPararealStep (F G : H →L[ℝ] H) (y0 : H) :
    ∀ {N : ℕ}, (Fin N → H) → (Fin N → H)
  | _, _, i => Nat.rec y0 (fun _ acc ↦ G acc + F acc - G acc) (i : ℕ)

/-- Definitional recursive characterization of `literalPrintedPararealStep`. -/
theorem literalPrintedPararealStep_def (F G : H →L[ℝ] H) (y0 : H) {N : ℕ}
    (u : Fin N → H) (i : Fin N) :
    literalPrintedPararealStep F G y0 u i =
      if (i : ℕ) = 0 then y0
      else
        let prev : Fin N := ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩
        G (literalPrintedPararealStep F G y0 u prev) +
          F (literalPrintedPararealStep F G y0 u prev) -
          G (literalPrintedPararealStep F G y0 u prev) := by
  by_cases h : (i : ℕ) = 0
  · dsimp only [literalPrintedPararealStep]
    simp only [h, ↓reduceIte]
    rfl
  · set k := (i : ℕ) - 1
    have hik : (i : ℕ) = k + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm
    dsimp only [literalPrintedPararealStep]
    simp only [h, ↓reduceIte]
    conv_lhs => rw [hik]

/-- Evaluation of `literalPrintedPararealStep` at an index `i : Fin N` with `(i : ℕ) = 0`. -/
theorem literalPrintedPararealStep_of_val_eq_zero (F G : H →L[ℝ] H) (y0 : H) {N : ℕ}
    (u : Fin N → H) {i : Fin N} (hi : (i : ℕ) = 0) :
    literalPrintedPararealStep F G y0 u i = y0 := by
  rw [literalPrintedPararealStep_def]
  simp only [hi, ↓reduceIte]

/-- Evaluation of `literalPrintedPararealStep` at an index `i : Fin N` with `0 < (i : ℕ)`. -/
theorem literalPrintedPararealStep_of_pos (F G : H →L[ℝ] H) (y0 : H) {N : ℕ}
    (u : Fin N → H) {i : Fin N} (hi : 0 < (i : ℕ)) :
    literalPrintedPararealStep F G y0 u i =
      let prev : Fin N := ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩
      G (literalPrintedPararealStep F G y0 u prev) +
        F (literalPrintedPararealStep F G y0 u prev) -
        G (literalPrintedPararealStep F G y0 u prev) := by
  rw [literalPrintedPararealStep_def]
  simp only [hi.ne', ↓reduceIte]

/-- Initial coordinate evaluation of `literalPrintedPararealStep` at `0 : Fin N`. -/
@[simp, grind =]
theorem literalPrintedPararealStep_zero (F G : H →L[ℝ] H) (y0 : H) {N : ℕ} [NeZero N]
    (u : Fin N → H) :
    literalPrintedPararealStep F G y0 u 0 = y0 :=
  literalPrintedPararealStep_of_val_eq_zero F G y0 u (Fin.val_zero N)

/-- Successor coordinate evaluation of `literalPrintedPararealStep` on `Fin (n + 1)`. -/
theorem literalPrintedPararealStep_succ (F G : H →L[ℝ] H) (y0 : H) {n : ℕ}
    (u : Fin (n + 1) → H) (i : Fin n) :
    literalPrintedPararealStep F G y0 u i.succ =
      G (literalPrintedPararealStep F G y0 u i.castSucc) +
        F (literalPrintedPararealStep F G y0 u i.castSucc) -
        G (literalPrintedPararealStep F G y0 u i.castSucc) := by
  rw [literalPrintedPararealStep_of_pos F G y0 u (Nat.succ_pos _)]
  have hprev :
      (⟨(i.succ : ℕ) - 1, (Nat.sub_le (i.succ : ℕ) 1).trans_lt i.succ.isLt⟩ :
        Fin (n + 1)) = i.castSucc := by
    ext
    simp
  rw [hprev]

/-- Index-constructor successor evaluation of `literalPrintedPararealStep`. -/
theorem literalPrintedPararealStep_mk_succ (F G : H →L[ℝ] H) (y0 : H) {N : ℕ}
    (u : Fin N → H) (k : ℕ) (hk : k + 1 < N) :
    literalPrintedPararealStep F G y0 u ⟨k + 1, hk⟩ =
      G (literalPrintedPararealStep F G y0 u ⟨k, Nat.lt_of_succ_lt hk⟩) +
        F (literalPrintedPararealStep F G y0 u ⟨k, Nat.lt_of_succ_lt hk⟩) -
        G (literalPrintedPararealStep F G y0 u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [literalPrintedPararealStep_of_pos F G y0 u (Nat.succ_pos k)]
  rfl

/-- Collapse of the literal printed Parareal recurrence: because the coarse terms cancel at each
step, `literalPrintedPararealStep F G y0 u n = (F ^ n.1) y0` independently of `G` and `u`. -/
theorem literalPrintedPararealStep_eq_pow (F G : H →L[ℝ] H) (y0 : H) {N : ℕ}
    (u : Fin N → H) (n : Fin N) :
    literalPrintedPararealStep F G y0 u n = (F ^ n.1) y0 := by
  have aux : ∀ (k : ℕ) (hk : k < N),
      literalPrintedPararealStep F G y0 u ⟨k, hk⟩ = (F ^ k) y0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [literalPrintedPararealStep_of_val_eq_zero F G y0 u rfl, pow_zero]
      rfl
    | succ k ih =>
      intro hk
      rw [literalPrintedPararealStep_mk_succ, ih (Nat.lt_of_succ_lt hk),
        add_comm (G ((F ^ k) y0)) (F ((F ^ k) y0)), add_sub_cancel_right,
        pow_succ', mul_apply_eq_comp]
  exact aux n.1 n.isLt

end PararealRecurrence

section Counterexamples

/-- Separation between the literal printed Parareal recurrence and `pararealAlgebraicStep` over
any real Hilbert space `H` and any nonzero initial condition `y0 : H`, for `N = 3`,
`F = (1 / 2) • id`, `G = (1 / 4) • id`, and `x = 0`. -/
theorem literalPrintedPararealStep_ne_algebraic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y0 : H} (hy0 : y0 ≠ 0) :
    let F : H →L[ℝ] H := ((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ H
    let G : H →L[ℝ] H := ((1 : ℝ) / 4) • ContinuousLinearMap.id ℝ H
    let x : PiLp 2 (fun _ : Fin 3 ↦ H) := 0
    WithLp.toLp 2 (literalPrintedPararealStep F G y0 (WithLp.ofLp x)) ≠
      pararealAlgebraicStep 3 F G (systemRHS 3 y0) x := by
  dsimp only
  set F : H →L[ℝ] H := ((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ H
  set G : H →L[ℝ] H := ((1 : ℝ) / 4) • ContinuousLinearMap.id ℝ H
  set x : PiLp 2 (fun _ : Fin 3 ↦ H) := 0
  intro heq
  rw [← pararealSchemeStep_eq_pararealAlgebraicStep 3 F G y0 x] at heq
  have hcoord := congr_arg
    (fun z : PiLp 2 (fun _ : Fin 3 ↦ H) ↦ z (0 : Fin 2).succ) heq
  have hlhs :
      WithLp.toLp 2 (literalPrintedPararealStep F G y0 (WithLp.ofLp x)) (0 : Fin 2).succ =
        ((1 : ℝ) / 2) • y0 := by
    change literalPrintedPararealStep F G y0 (WithLp.ofLp x) (0 : Fin 2).succ = _
    rw [literalPrintedPararealStep_eq_pow]
    simp [F]
  have hrhs :
      WithLp.toLp 2 (pararealSchemeStep F G y0 (WithLp.ofLp x)) (0 : Fin 2).succ =
        ((1 : ℝ) / 4) • y0 := by
    change pararealSchemeStep F G y0 (WithLp.ofLp x) (0 : Fin 2).succ = _
    rw [pararealSchemeStep_succ]
    simp [F, G, x]
  rw [hlhs, hrhs] at hcoord
  have hzero : y0 = 0 := by
    have hsub : ((1 : ℝ) / 2) • y0 - ((1 : ℝ) / 4) • y0 = 0 := sub_eq_zero.mpr hcoord
    rw [← sub_smul] at hsub
    norm_num at hsub
    exact hsub
  exact hy0 hzero

/-- Existence of a real Hilbert space `H` and nonzero initial state `y0 : H` witnessing that
the literal printed Parareal recurrence (`N = 3`, `F = (1 / 2) • id`, `G = (1 / 4) • id`, `x = 0`)
differs from the preconditioned algebraic Parareal update `pararealAlgebraicStep`. -/
theorem exists_literalPrintedPararealStep_ne_algebraic :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (y0 : H),
      let F : H →L[ℝ] H := ((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ H
      let G : H →L[ℝ] H := ((1 : ℝ) / 4) • ContinuousLinearMap.id ℝ H
      let x : PiLp 2 (fun _ : Fin 3 ↦ H) := 0
      y0 ≠ 0 ∧
        WithLp.toLp 2 (literalPrintedPararealStep F G y0 (WithLp.ofLp x)) ≠
          pararealAlgebraicStep 3 F G (systemRHS 3 y0) x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, 1, one_ne_zero,
    literalPrintedPararealStep_ne_algebraic one_ne_zero⟩

end Counterexamples

end Papers.arxiv_2203_10148
