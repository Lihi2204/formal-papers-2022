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

public import Papers.arxiv_2203_10148.PreconditionedSystem
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiCGSTAB

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PiTSBiCG Algorithm, Algebraic Properties, and Convergence Analysis

Formalization of the Parallel-in-Time Stable Bi-Conjugate Gradient (`PiTSBiCG`) iterative
solver from Section 3 of Mohamed Kamel Riahi, *PiTSBiCG: Parallel in Time Stable
Bi-Conjugate Gradient Algorithm* (`arXiv:2203.10148v1`), under standard Lean axioms over arbitrary
real inner-product and Hilbert spaces $H$.

## Main declarations

- `Papers.arxiv_2203_10148.PiTSBiCGState`,
  `Papers.arxiv_2203_10148.pitsbicgInit`,
  `Papers.arxiv_2203_10148.pitsbicgInit_r_eq_forwardSubSolve`: solver state on
  `BlockHilbert H N`, initialization from `x0`, and matrix-free forward-substitution residual
  initialization.
- `Papers.arxiv_2203_10148.pitsbicgDirImage`,
  `Papers.arxiv_2203_10148.pitsbicgAlpha`,
  `Papers.arxiv_2203_10148.pitsbicgHalfVec`,
  `Papers.arxiv_2203_10148.pitsbicgHalfImage`,
  `Papers.arxiv_2203_10148.pitsbicgOmega`,
  `Papers.arxiv_2203_10148.pitsbicgNextX`,
  `Papers.arxiv_2203_10148.pitsbicgNextR`,
  `Papers.arxiv_2203_10148.pitsbicgBeta`,
  `Papers.arxiv_2203_10148.pitsbicgNextP`,
  `Papers.arxiv_2203_10148.pitsbicgStep`: single shadow-restarted PiTSBiCG iteration step,
  projection and branch lemmas, and matrix-free forward-substitution characterizations.
- `Papers.arxiv_2203_10148.pitsbicgUnrestartedRun`,
  `Papers.arxiv_2203_10148.pitsbicgRun`,
  `Papers.arxiv_2203_10148.PitsbicgTerminates`,
  `Papers.arxiv_2203_10148.pitsbicgStopIndex`,
  `Papers.arxiv_2203_10148.pitsbicgWhile`,
  `Papers.arxiv_2203_10148.pitsbicgWhile_stopping_le`,
  `Papers.arxiv_2203_10148.pitsbicgWhile_exact_precond`,
  `Papers.arxiv_2203_10148.pitsbicgExecute`,
  `Papers.arxiv_2203_10148.pitsbicgExecute_stopping_le`,
  `Papers.arxiv_2203_10148.pitsbicgExecute_fixedPoint_of_r_eq_zero`: unrestarted and
  shadow-restarted iterate sequences, exact unbounded `while`-loop semantics (`pitsbicgWhile`),
  and fuel-bounded `blockInfNorm` stopping loop (`pitsbicgExecute`).
- `Papers.arxiv_2203_10148.pitsbicgRun_residual_invariant`,
  `Papers.arxiv_2203_10148.pitsbicgRun_shooting_residual`,
  `Papers.arxiv_2203_10148.pitsbicgStep_eq_self_of_r_eq_zero`,
  `Papers.arxiv_2203_10148.pitsbicgStep_eq_self_of_blockInfNorm_eq_zero`,
  `Papers.arxiv_2203_10148.pitsbicg_omega_orthogonal`,
  `Papers.arxiv_2203_10148.pitsbicg_omega_optimal`,
  `Papers.arxiv_2203_10148.pitsbicg_stopping_norm_le`,
  `Papers.arxiv_2203_10148.pitsbicgRun_mem_primalKrylov`,
  `Papers.arxiv_2203_10148.pitsbicgRun_exact_precond_one_step`,
  `Papers.arxiv_2203_10148.pitsbicgUnrestartedRun_exact_of_le`,
  `Papers.arxiv_2203_10148.pitsbicgRun_contraction_of_coarse_defect`,
  `Papers.arxiv_2203_10148.pitsbicg_coercive_residual_drop`: residual invariance, zero-residual
  fixed-point property, steepest-descent orthogonality and optimality, Krylov containment, exact
  one-step preconditioning, finite-step termination, and contraction bounds.
- `Papers.arxiv_2203_10148.literalPrintedPiTSBiCGStep`,
  `Papers.arxiv_2203_10148.exists_literalPrintedPiTSBiCGStep_ne_repaired`,
  `Papers.arxiv_2203_10148.literalPrintedPiTSBiCGResult`,
  `Papers.arxiv_2203_10148.exists_literalPrintedPiTSBiCGResult_ne_stopping`: formal models and
  infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ counterexamples for the two printed
  pseudocode discrepancies in Algorithm 1.

## Source correspondence

- `pitsbicg-riahi2021.tex`, Section 3 (Algorithm 1):
  - Initialization (lines 2–5): `PiTSBiCGState`, `pitsbicgInit`,
    `pitsbicgInit_r_eq_forwardSubSolve`.
  - Inner loop body and shadow restart (lines 6–18): `pitsbicgDirImage`, `pitsbicgAlpha`,
    `pitsbicgHalfVec`, `pitsbicgHalfImage`, `pitsbicgOmega`, `pitsbicgNextX`, `pitsbicgNextR`,
    `pitsbicgBeta`, `pitsbicgNextP`, `pitsbicgStep`, `pitsbicgUnrestartedRun`, `pitsbicgRun`.
  - Unbounded stopping criterion `‖R^k‖_{N,∞} ≤ ε` and output (lines 6, 19):
    `PitsbicgTerminates`, `pitsbicgStopIndex`, `pitsbicgWhile`, `pitsbicgWhile_stopping_le`,
    `pitsbicgWhile_exact_precond`, `pitsbicgExecute`, `pitsbicgExecute_stopping_le`,
    `pitsbicgExecute_fixedPoint_of_r_eq_zero`.

## Formalization Notes

- In Algorithm 1 (`arXiv:2203.10148`, Section 3), the shadow-restart branch writes
  $\mathbfcal{P}^k \gets \mathbfcal{R}^{k+1}$ rather than
  $\mathbfcal{P}^{k+1} \gets \mathbfcal{R}^{k+1}$; `exists_literalPrintedPiTSBiCGStep_ne_repaired`
  exhibits an explicit counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ separating
  `literalPrintedPiTSBiCGStep` from `pitsbicgStep`.
- In Algorithm 1 (`arXiv:2203.10148`, Section 3), the return line after the `while` loop writes
  $\mathbfcal{X}^\star = \mathbfcal{X}^{k+1}$ after $k \gets k + 1$ rather than the stopping
  iterate $\mathbfcal{X}^k$; `exists_literalPrintedPiTSBiCGResult_ne_stopping` exhibits an
  explicit counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ where the loop terminates at $k = 0$
  with $\mathbfcal{X}^1 \neq \mathbfcal{X}^0$.
-/

public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2203_10148

/-! ### 1. PiTSBiCG State, Initialization, and Sub-Step Operators -/

section AlgorithmDefinitions

/-- State of the PiTSBiCG solver on `BlockHilbert H N`, storing approximate solution `x`,
preconditioned residual `r`, search direction `p`, and shadow residual `rTilde`. -/
abbrev PiTSBiCGState (H : Type*) (N : ℕ) :=
  NumericalAnalysis.BiCGSTABState (BlockHilbert H N)

private lemma blockLowerTriInvOp_eq_forwardSubSolve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (G : H →L[ℝ] H) (y : BlockHilbert H N) :
    blockLowerTriInvOp N G y = WithLp.toLp 2 (forwardSubSolve G (WithLp.ofLp y)) := by
  ext n
  exact (forwardSubSolve_eq_blockLowerTriInvOp G y n).symm

/-- Initial PiTSBiCG state for solving the left-preconditioned Parareal system with propagators
`F`, `G`, right-hand side `b`, and initial guess `x0`. -/
@[expose]
noncomputable def pitsbicgInit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) : PiTSBiCGState H N :=
  NumericalAnalysis.bicgstabInit (precondOp N F G) (precondRHS N G b) x0

/-- Definitional expansion of `pitsbicgInit`. -/
theorem pitsbicgInit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    pitsbicgInit N F G b x0 =
      NumericalAnalysis.bicgstabInit (precondOp N F G) (precondRHS N G b) x0 := rfl

/-- Initial solution vector `(pitsbicgInit N F G b x0).x`. -/
@[simp, grind =]
theorem pitsbicgInit_x {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    (pitsbicgInit N F G b x0).x = x0 :=
  NumericalAnalysis.bicgstabInit_x (precondOp N F G) (precondRHS N G b) x0

/-- Initial preconditioned residual `(pitsbicgInit N F G b x0).r`. -/
@[simp, grind =]
theorem pitsbicgInit_r {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    (pitsbicgInit N F G b x0).r = precondRHS N G b - precondOp N F G x0 :=
  NumericalAnalysis.bicgstabInit_r (precondOp N F G) (precondRHS N G b) x0

/-- Initial search direction `(pitsbicgInit N F G b x0).p`. -/
@[simp, grind =]
theorem pitsbicgInit_p {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    (pitsbicgInit N F G b x0).p = precondRHS N G b - precondOp N F G x0 :=
  NumericalAnalysis.bicgstabInit_p (precondOp N F G) (precondRHS N G b) x0

/-- Initial shadow residual `(pitsbicgInit N F G b x0).rTilde`. -/
@[simp, grind =]
theorem pitsbicgInit_rTilde {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    (pitsbicgInit N F G b x0).rTilde = precondRHS N G b - precondOp N F G x0 :=
  NumericalAnalysis.bicgstabInit_rTilde (precondOp N F G) (precondRHS N G b) x0

/-- Matrix-free sequential forward-substitution characterization of the initial residual
`(pitsbicgInit N F G b x0).r`. -/
theorem pitsbicgInit_r_eq_forwardSubSolve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    (pitsbicgInit N F G b x0).r =
      WithLp.toLp 2 (forwardSubSolve G
        (WithLp.ofLp (b - NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F x0))) := by
  rw [pitsbicgInit_r, precondRHS_def, precondOp_apply, ← map_sub,
    blockLowerTriInvOp_eq_forwardSubSolve]

/-- Preconditioned search-direction image
$\mathbfcal{D}^k = \mathbfcal{G}^{-1} \mathbfcal{F} \mathbfcal{P}^k$ at state `st`. -/
@[expose]
noncomputable def pitsbicgDirImage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : BlockHilbert H N :=
  precondOp N F G st.p

/-- Definitional expansion of `pitsbicgDirImage`. -/
theorem pitsbicgDirImage_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgDirImage N F G st = precondOp N F G st.p := rfl

/-- Matrix-free sequential forward-substitution characterization of `pitsbicgDirImage`. -/
theorem pitsbicgDirImage_eq_forwardSubSolve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgDirImage N F G st =
      WithLp.toLp 2 (forwardSubSolve G
        (WithLp.ofLp (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F st.p))) := by
  rw [pitsbicgDirImage_def, precondOp_apply, blockLowerTriInvOp_eq_forwardSubSolve]

/-- BiCG step length
$\alpha_k = \langle \mathbfcal{R}^k, \tilde{\mathbfcal{R}} \rangle /
\langle \mathbfcal{D}^k, \tilde{\mathbfcal{R}} \rangle$ at state `st`. -/
@[expose]
noncomputable def pitsbicgAlpha {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : ℝ :=
  NumericalAnalysis.bicgstabAlpha (precondOp N F G) st

/-- Definitional expansion of `pitsbicgAlpha`. -/
theorem pitsbicgAlpha_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgAlpha N F G st = NumericalAnalysis.bicgstabAlpha (precondOp N F G) st := rfl

/-- Ratio formula for `pitsbicgAlpha` in terms of `pitsbicgDirImage`. -/
theorem pitsbicgAlpha_eq_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgAlpha N F G st = ⟪st.r, st.rTilde⟫_ℝ / ⟪pitsbicgDirImage N F G st, st.rTilde⟫_ℝ := by
  rw [pitsbicgAlpha_def, NumericalAnalysis.bicgstabAlpha_def, pitsbicgDirImage_def]

/-- BiCG half-step residual $\mathbfcal{S}^k = \mathbfcal{R}^k - \alpha_k \mathbfcal{D}^k$ at
state `st`. -/
@[expose]
noncomputable def pitsbicgHalfVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : BlockHilbert H N :=
  NumericalAnalysis.bicgstabHalfVec (precondOp N F G) st

/-- Definitional expansion of `pitsbicgHalfVec`. -/
theorem pitsbicgHalfVec_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgHalfVec N F G st = NumericalAnalysis.bicgstabHalfVec (precondOp N F G) st := rfl

/-- Explicit vector formula for `pitsbicgHalfVec`. -/
theorem pitsbicgHalfVec_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgHalfVec N F G st = st.r - pitsbicgAlpha N F G st • pitsbicgDirImage N F G st := by
  rw [pitsbicgHalfVec_def, NumericalAnalysis.bicgstabHalfVec_def, pitsbicgAlpha_def,
    pitsbicgDirImage_def]

/-- Preconditioned half-step image
$\mathbfcal{K}^k = \mathbfcal{G}^{-1} \mathbfcal{F} \mathbfcal{S}^k$ at state `st`. -/
@[expose]
noncomputable def pitsbicgHalfImage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : BlockHilbert H N :=
  precondOp N F G (pitsbicgHalfVec N F G st)

/-- Definitional expansion of `pitsbicgHalfImage`. -/
theorem pitsbicgHalfImage_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgHalfImage N F G st = precondOp N F G (pitsbicgHalfVec N F G st) := rfl

/-- Matrix-free sequential forward-substitution characterization of `pitsbicgHalfImage`. -/
theorem pitsbicgHalfImage_eq_forwardSubSolve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgHalfImage N F G st =
      WithLp.toLp 2 (forwardSubSolve G
        (WithLp.ofLp (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
          (pitsbicgHalfVec N F G st)))) := by
  rw [pitsbicgHalfImage_def, precondOp_apply, blockLowerTriInvOp_eq_forwardSubSolve]

/-- One-dimensional stabilization parameter
$\omega_k = \langle \mathbfcal{K}^k, \mathbfcal{S}^k \rangle /
\langle \mathbfcal{K}^k, \mathbfcal{K}^k \rangle$ at state `st`. -/
@[expose]
noncomputable def pitsbicgOmega {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : ℝ :=
  NumericalAnalysis.bicgstabOmega (precondOp N F G) (pitsbicgHalfVec N F G st)

/-- Definitional expansion of `pitsbicgOmega`. -/
theorem pitsbicgOmega_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgOmega N F G st =
      NumericalAnalysis.bicgstabOmega (precondOp N F G) (pitsbicgHalfVec N F G st) := rfl

/-- Ratio formula for `pitsbicgOmega` in terms of `pitsbicgHalfImage` and `pitsbicgHalfVec`. -/
theorem pitsbicgOmega_eq_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgOmega N F G st =
      ⟪pitsbicgHalfImage N F G st, pitsbicgHalfVec N F G st⟫_ℝ /
        ⟪pitsbicgHalfImage N F G st, pitsbicgHalfImage N F G st⟫_ℝ := by
  rw [pitsbicgOmega_def, NumericalAnalysis.bicgstabOmega_def, pitsbicgHalfImage_def]

/-- Next approximate solution
$\mathbfcal{X}^{k+1} = \mathbfcal{X}^k + \alpha_k \mathbfcal{P}^k + \omega_k \mathbfcal{S}^k$ at
state `st`. -/
@[expose]
noncomputable def pitsbicgNextX {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : BlockHilbert H N :=
  NumericalAnalysis.bicgstabNextIterate (precondOp N F G) st

/-- Definitional expansion of `pitsbicgNextX`. -/
theorem pitsbicgNextX_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgNextX N F G st = NumericalAnalysis.bicgstabNextIterate (precondOp N F G) st := rfl

/-- Explicit vector formula for `pitsbicgNextX`. -/
theorem pitsbicgNextX_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgNextX N F G st =
      st.x + pitsbicgAlpha N F G st • st.p + pitsbicgOmega N F G st • pitsbicgHalfVec N F G st := by
  rw [pitsbicgNextX_def, NumericalAnalysis.bicgstabNextIterate_def, pitsbicgAlpha_def,
    pitsbicgOmega_def, pitsbicgHalfVec_def]

/-- Next preconditioned residual
$\mathbfcal{R}^{k+1} = \mathbfcal{S}^k - \omega_k \mathbfcal{K}^k$ at state `st`. -/
@[expose]
noncomputable def pitsbicgNextR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : BlockHilbert H N :=
  NumericalAnalysis.bicgstabNextResidual (precondOp N F G) st

/-- Definitional expansion of `pitsbicgNextR`. -/
theorem pitsbicgNextR_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgNextR N F G st = NumericalAnalysis.bicgstabNextResidual (precondOp N F G) st := rfl

/-- Explicit vector formula for `pitsbicgNextR`. -/
theorem pitsbicgNextR_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgNextR N F G st =
      pitsbicgHalfVec N F G st - pitsbicgOmega N F G st • pitsbicgHalfImage N F G st := by
  rw [pitsbicgNextR_def, NumericalAnalysis.bicgstabNextResidual_def, ← pitsbicgHalfVec_def,
    pitsbicgOmega_def, pitsbicgHalfImage_def]

/-- BiCG search-direction update scalar
$\beta_k = (\alpha_k / \omega_k)(\langle \mathbfcal{R}^{k+1}, \tilde{\mathbfcal{R}} \rangle /
\langle \mathbfcal{R}^k, \tilde{\mathbfcal{R}} \rangle)$ at state `st`. -/
@[expose]
noncomputable def pitsbicgBeta {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : ℝ :=
  NumericalAnalysis.bicgstabBeta (precondOp N F G) st

/-- Definitional expansion of `pitsbicgBeta`. -/
theorem pitsbicgBeta_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgBeta N F G st = NumericalAnalysis.bicgstabBeta (precondOp N F G) st := rfl

/-- Ratio formula for `pitsbicgBeta`. -/
theorem pitsbicgBeta_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgBeta N F G st =
      (pitsbicgAlpha N F G st / pitsbicgOmega N F G st) *
        (⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ / ⟪st.r, st.rTilde⟫_ℝ) := by
  rw [pitsbicgBeta_def, NumericalAnalysis.bicgstabBeta_def, pitsbicgAlpha_def, pitsbicgOmega_def,
    pitsbicgNextR_def, pitsbicgHalfVec_def]

/-- Unrestarted next search direction
$\mathbfcal{P}^{k+1}_{\mathrm{next}} = \mathbfcal{R}^{k+1} +
\beta_k (\mathbfcal{P}^k - \omega_k \mathbfcal{D}^k)$ at state `st`. -/
@[expose]
noncomputable def pitsbicgNextP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) : BlockHilbert H N :=
  NumericalAnalysis.bicgstabNextDir (precondOp N F G) st

/-- Definitional expansion of `pitsbicgNextP`. -/
theorem pitsbicgNextP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgNextP N F G st = NumericalAnalysis.bicgstabNextDir (precondOp N F G) st := rfl

/-- Explicit vector formula for `pitsbicgNextP`. -/
theorem pitsbicgNextP_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    pitsbicgNextP N F G st =
      pitsbicgNextR N F G st +
        pitsbicgBeta N F G st • (st.p - pitsbicgOmega N F G st • pitsbicgDirImage N F G st) := by
  rw [pitsbicgNextP_def, NumericalAnalysis.bicgstabNextDir_def, pitsbicgNextR_def, pitsbicgBeta_def,
    pitsbicgOmega_def, pitsbicgHalfVec_def, pitsbicgDirImage_def]

/-- One shadow-restarted PiTSBiCG step with restart threshold `eps0`: resets both `rTilde` and
`p` to `pitsbicgNextR N F G st` whenever `|⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0`, and
otherwise preserves `st.rTilde` and sets `p` to `pitsbicgNextP N F G st`. -/
@[expose]
noncomputable def pitsbicgStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N) : PiTSBiCGState H N :=
  NumericalAnalysis.bicgstabRestartedStep (precondOp N F G) eps0 st

/-- Definitional expansion of `pitsbicgStep`. -/
theorem pitsbicgStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N) :
    pitsbicgStep N F G eps0 st =
      NumericalAnalysis.bicgstabRestartedStep (precondOp N F G) eps0 st := rfl

/-- Solution coordinate `(pitsbicgStep N F G eps0 st).x` of one PiTSBiCG step. -/
@[simp, grind =]
theorem pitsbicgStep_x {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N) :
    (pitsbicgStep N F G eps0 st).x = pitsbicgNextX N F G st :=
  NumericalAnalysis.bicgstabRestartedStep_x (precondOp N F G) eps0 st

/-- Residual coordinate `(pitsbicgStep N F G eps0 st).r` of one PiTSBiCG step. -/
@[simp, grind =]
theorem pitsbicgStep_r {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N) :
    (pitsbicgStep N F G eps0 st).r = pitsbicgNextR N F G st :=
  NumericalAnalysis.bicgstabRestartedStep_r (precondOp N F G) eps0 st

/-- Shadow-restart branch of `pitsbicgStep`: when
`|⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0`, both `p` and `rTilde` reset to
`pitsbicgNextR N F G st`. -/
@[simp, grind =]
theorem pitsbicgStep_restart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N)
    (h : |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0) :
    pitsbicgStep N F G eps0 st =
      ⟨pitsbicgNextX N F G st, pitsbicgNextR N F G st,
        pitsbicgNextR N F G st, pitsbicgNextR N F G st⟩ := by
  rw [pitsbicgStep_def, NumericalAnalysis.bicgstabRestartedStep_def, pitsbicgNextX_def,
    pitsbicgNextR_def]
  split_ifs with hnot
  · rfl
  · exact False.elim (hnot h)

/-- Non-restart branch of `pitsbicgStep`: when
`eps0 < |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ|`, `p` becomes `pitsbicgNextP N F G st` and
`st.rTilde` is preserved. -/
@[simp, grind =]
theorem pitsbicgStep_no_restart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N)
    (h : eps0 < |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ|) :
    pitsbicgStep N F G eps0 st =
      ⟨pitsbicgNextX N F G st, pitsbicgNextR N F G st, pitsbicgNextP N F G st, st.rTilde⟩ := by
  rw [pitsbicgStep_def, NumericalAnalysis.bicgstabRestartedStep_def, pitsbicgNextX_def,
    pitsbicgNextR_def, pitsbicgNextP_def]
  split_ifs with hle
  · exact False.elim ((not_le_of_gt h) hle)
  · rfl

/-- Search-direction projection on the shadow-restart branch of `pitsbicgStep`. -/
theorem pitsbicgStep_p_restart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N)
    (h : |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0) :
    (pitsbicgStep N F G eps0 st).p = pitsbicgNextR N F G st := by
  rw [pitsbicgStep_restart N F G eps0 st h]

/-- Shadow-residual projection on the shadow-restart branch of `pitsbicgStep`. -/
theorem pitsbicgStep_rTilde_restart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N)
    (h : |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0) :
    (pitsbicgStep N F G eps0 st).rTilde = pitsbicgNextR N F G st := by
  rw [pitsbicgStep_restart N F G eps0 st h]

/-- Search-direction projection on the non-restart branch of `pitsbicgStep`. -/
theorem pitsbicgStep_p_no_restart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N)
    (h : eps0 < |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ|) :
    (pitsbicgStep N F G eps0 st).p = pitsbicgNextP N F G st := by
  rw [pitsbicgStep_no_restart N F G eps0 st h]

/-- Shadow-residual projection on the non-restart branch of `pitsbicgStep`. -/
theorem pitsbicgStep_rTilde_no_restart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (st : PiTSBiCGState H N)
    (h : eps0 < |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ|) :
    (pitsbicgStep N F G eps0 st).rTilde = st.rTilde := by
  rw [pitsbicgStep_no_restart N F G eps0 st h]

/-- Unrestarted PiTSBiCG state sequence `k ↦ X^k` starting from `pitsbicgInit N F G b x0`. -/
@[expose]
noncomputable def pitsbicgUnrestartedRun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H)
    (b x0 : BlockHilbert H N) : ℕ → PiTSBiCGState H N :=
  NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0

/-- Definitional expansion of `pitsbicgUnrestartedRun`. -/
theorem pitsbicgUnrestartedRun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) (k : ℕ) :
    pitsbicgUnrestartedRun N F G b x0 k =
      NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 k := rfl

/-- Initial state of `pitsbicgUnrestartedRun`. -/
@[simp, grind =]
theorem pitsbicgUnrestartedRun_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) :
    pitsbicgUnrestartedRun N F G b x0 0 = pitsbicgInit N F G b x0 :=
  NumericalAnalysis.bicgstabIterate_zero (precondOp N F G) (precondRHS N G b) x0

/-- Successor recurrence for `pitsbicgUnrestartedRun`. -/
@[simp, grind =]
theorem pitsbicgUnrestartedRun_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N) (k : ℕ) :
    pitsbicgUnrestartedRun N F G b x0 (k + 1) =
      NumericalAnalysis.bicgstabStep (precondOp N F G) (pitsbicgUnrestartedRun N F G b x0 k) :=
  NumericalAnalysis.bicgstabIterate_succ (precondOp N F G) (precondRHS N G b) x0 k

/-- Shadow-restarted PiTSBiCG state sequence `k ↦ X^k` with restart tolerance `eps0` starting
from `pitsbicgInit N F G b x0`. -/
@[expose]
noncomputable def pitsbicgRun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (b x0 : BlockHilbert H N) :
    ℕ → PiTSBiCGState H N :=
  NumericalAnalysis.bicgstabRestartedIterate (precondOp N F G) eps0 (precondRHS N G b) x0

/-- Definitional expansion of `pitsbicgRun`. -/
theorem pitsbicgRun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (b x0 : BlockHilbert H N) (k : ℕ) :
    pitsbicgRun N F G eps0 b x0 k =
      NumericalAnalysis.bicgstabRestartedIterate (precondOp N F G) eps0 (precondRHS N G b) x0 k :=
  rfl

/-- Initial state of `pitsbicgRun`. -/
@[simp, grind =]
theorem pitsbicgRun_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (b x0 : BlockHilbert H N) :
    pitsbicgRun N F G eps0 b x0 0 = pitsbicgInit N F G b x0 :=
  NumericalAnalysis.bicgstabRestartedIterate_zero (precondOp N F G) eps0 (precondRHS N G b) x0

/-- Successor recurrence for `pitsbicgRun`. -/
@[simp, grind =]
theorem pitsbicgRun_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (b x0 : BlockHilbert H N) (k : ℕ) :
    pitsbicgRun N F G eps0 b x0 (k + 1) =
      pitsbicgStep N F G eps0 (pitsbicgRun N F G eps0 b x0 k) :=
  NumericalAnalysis.bicgstabRestartedIterate_succ (precondOp N F G) eps0 (precondRHS N G b) x0 k

/-- Bounded `while`-loop execution of PiTSBiCG: advances `pitsbicgRun N F G eps0 b x0 k` from
`k = 0` while `blockInfNorm r_k > eps` for at most `maxIter` iterations, returning the stopping
state `X^k`. -/
@[expose]
noncomputable def pitsbicgExecute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) (maxIter : ℕ) :
    PiTSBiCGState H N :=
  let stepIdx : ℕ → ℕ → ℕ := Nat.rec (fun k ↦ k)
    (fun _ rec k ↦
      if blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps then k else rec (k + 1))
  pitsbicgRun N F G eps0 b x0 (stepIdx maxIter 0)

/-- Definitional expansion of `pitsbicgExecute`. -/
theorem pitsbicgExecute_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) (maxIter : ℕ) :
    pitsbicgExecute N F G eps eps0 b x0 maxIter =
      pitsbicgRun N F G eps0 b x0
        ((Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun k ↦ k)
          (fun _ rec k ↦
            if blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps then k else rec (k + 1))
          maxIter) 0) := rfl

private noncomputable def pitsbicgLoopIndex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k ↦ k)
    (fun _ rec k ↦
      if blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps then k else rec (k + 1))

private lemma pitsbicgLoopIndex_zero_rem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) (k : ℕ) :
    pitsbicgLoopIndex N F G eps eps0 b x0 0 k = k := rfl

private lemma pitsbicgLoopIndex_succ_rem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) (rem k : ℕ) :
    pitsbicgLoopIndex N F G eps eps0 b x0 (rem + 1) k =
      if blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps then k
      else pitsbicgLoopIndex N F G eps eps0 b x0 rem (k + 1) := rfl

private lemma pitsbicgLoopIndex_stopping_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) :
    ∀ rem j k : ℕ, j ≤ rem →
      blockInfNorm (pitsbicgRun N F G eps0 b x0 (k + j)).r ≤ eps →
      blockInfNorm (pitsbicgRun N F G eps0 b x0
        (pitsbicgLoopIndex N F G eps eps0 b x0 rem k)).r ≤ eps
  | 0, j, k, hj, hstop => by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [pitsbicgLoopIndex_zero_rem]
    exact hstop
  | rem + 1, j, k, hj, hstop => by
    rw [pitsbicgLoopIndex_succ_rem]
    split_ifs with hcurr
    · exact hcurr
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact False.elim (hcurr (by simpa using hstop))
        · exact Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      have hj' : j' ≤ rem := Nat.succ_le_succ_iff.mp hj
      have hstop' : blockInfNorm (pitsbicgRun N F G eps0 b x0 ((k + 1) + j')).r ≤ eps := by
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hstop
      exact pitsbicgLoopIndex_stopping_le N F G eps eps0 b x0 rem j' (k + 1) hj' hstop'

/-- Immediate loop termination when the initial residual already satisfies
`blockInfNorm (pitsbicgInit N F G b x0).r ≤ eps`. -/
theorem pitsbicgExecute_eq_init_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) (maxIter : ℕ)
    (h0 : blockInfNorm (pitsbicgInit N F G b x0).r ≤ eps) :
    pitsbicgExecute N F G eps eps0 b x0 maxIter = pitsbicgInit N F G b x0 := by
  change pitsbicgRun N F G eps0 b x0 (pitsbicgLoopIndex N F G eps eps0 b x0 maxIter 0) =
    pitsbicgInit N F G b x0
  cases maxIter with
  | zero => rw [pitsbicgLoopIndex_zero_rem, pitsbicgRun_zero]
  | succ m =>
    rw [pitsbicgLoopIndex_succ_rem]
    have hcond : blockInfNorm (pitsbicgRun N F G eps0 b x0 0).r ≤ eps := by
      simpa [pitsbicgRun_zero] using h0
    split_ifs
    exact pitsbicgRun_zero N F G eps0 b x0

/-- Stopping guarantee for `pitsbicgExecute`: if some iterate `k ≤ maxIter` satisfies
`blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps`, then the state returned by
`pitsbicgExecute` satisfies `blockInfNorm r ≤ eps`. -/
theorem pitsbicgExecute_stopping_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) (maxIter k : ℕ)
    (hk : k ≤ maxIter) (hstop : blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps) :
    blockInfNorm (pitsbicgExecute N F G eps eps0 b x0 maxIter).r ≤ eps := by
  change blockInfNorm (pitsbicgRun N F G eps0 b x0
    (pitsbicgLoopIndex N F G eps eps0 b x0 maxIter 0)).r ≤ eps
  exact pitsbicgLoopIndex_stopping_le N F G eps eps0 b x0 maxIter k 0 hk (by simpa using hstop)

/-- Exact unbounded `while`-loop termination predicate for Algorithm 1: holds when some iterate
`k : ℕ` satisfies the stopping criterion `blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps`.
-/
@[expose]
def PitsbicgTerminates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) : Prop :=
  ∃ k : ℕ, blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps

/-- Definitional expansion of `PitsbicgTerminates`. -/
theorem pitsbicgTerminates_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) :
    PitsbicgTerminates N F G eps eps0 b x0 ↔
      ∃ k : ℕ, blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps := Iff.rfl

/-- Exact unbounded `while`-loop stopping index of Algorithm 1: the least `k : ℕ` with
`blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps`, packaged as `Option ℕ` (`none` if the
loop diverges). -/
@[expose]
noncomputable def pitsbicgStopIndex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) : Option ℕ := by
  classical
  exact if h : PitsbicgTerminates N F G eps eps0 b x0 then some (Nat.find h) else none

/-- Exact unbounded `while`-loop execution of PiTSBiCG (Algorithm 1): advances
`pitsbicgRun N F G eps0 b x0 k` from `k = 0` while `blockInfNorm r_k > eps`, returning `some st`
at the first iterate satisfying `blockInfNorm st.r ≤ eps` and `none` if the loop diverges. -/
@[expose]
noncomputable def pitsbicgWhile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) :
    Option (PiTSBiCGState H N) :=
  (pitsbicgStopIndex N F G eps eps0 b x0).map (pitsbicgRun N F G eps0 b x0)

/-- Characterization of `pitsbicgStopIndex N F G eps eps0 b x0 = some k`: `k` is the least
iterate satisfying `blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps`. -/
theorem pitsbicgStopIndex_eq_some_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) (k : ℕ) :
    pitsbicgStopIndex N F G eps eps0 b x0 = some k ↔
      blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps ∧
        ∀ j < k, eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 j).r := by
  classical
  unfold pitsbicgStopIndex
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun j hj ↦ lt_of_not_ge (Nat.find_min h hj)⟩
    · rintro ⟨hk, hmin⟩
      exact le_antisymm (Nat.find_le hk)
        (le_of_not_gt fun hlt ↦ (Nat.find_spec h).not_gt (hmin _ hlt))
  · simp only [false_iff, not_and]
    intro hk
    exact False.elim (h ⟨k, hk⟩)

/-- Characterization of `pitsbicgStopIndex N F G eps eps0 b x0 = none`: no iterate ever meets
the stopping criterion. -/
theorem pitsbicgStopIndex_eq_none_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) :
    pitsbicgStopIndex N F G eps eps0 b x0 = none ↔
      ∀ k : ℕ, eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r := by
  classical
  unfold pitsbicgStopIndex PitsbicgTerminates
  split_ifs with h
  · simp only [false_iff, not_forall, not_lt]
    exact h
  · simp only [true_iff]
    intro k
    exact lt_of_not_ge fun hk ↦ h ⟨k, hk⟩

/-- Exact operational semantics of `pitsbicgWhile`: `pitsbicgWhile ... = some st` if and only
if `st` is the first iterate along `pitsbicgRun` satisfying `blockInfNorm st.r ≤ eps`. -/
theorem pitsbicgWhile_eq_some_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N)
    (st : PiTSBiCGState H N) :
    pitsbicgWhile N F G eps eps0 b x0 = some st ↔
      ∃ k : ℕ,
        blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps ∧
        (∀ j < k, eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 j).r) ∧
        st = pitsbicgRun N F G eps0 b x0 k := by
  unfold pitsbicgWhile
  cases hidx : pitsbicgStopIndex N F G eps eps0 b x0 with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
    intro k hk
    have := (pitsbicgStopIndex_eq_none_iff N F G eps eps0 b x0).mp hidx k
    linarith
  | some k =>
    obtain ⟨hk, hmin⟩ := (pitsbicgStopIndex_eq_some_iff N F G eps eps0 b x0 k).mp hidx
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro hst
      exact ⟨k, hk, hmin, hst.symm⟩
    · rintro ⟨m, hm, hm_min, rfl⟩
      have hmk : m = k := le_antisymm
        (le_of_not_gt fun hlt ↦ hk.not_gt (hm_min k hlt))
        (le_of_not_gt fun hlt ↦ hm.not_gt (hmin m hlt))
      rw [hmk]

/-- Divergence characterization of `pitsbicgWhile`. -/
theorem pitsbicgWhile_eq_none_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) :
    pitsbicgWhile N F G eps eps0 b x0 = none ↔
      ∀ k : ℕ, eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r := by
  unfold pitsbicgWhile
  rw [Option.map_eq_none_iff, pitsbicgStopIndex_eq_none_iff]

/-- Immediate termination of `pitsbicgWhile` at `k = 0` when the initial residual satisfies
`blockInfNorm (pitsbicgInit N F G b x0).r ≤ eps`. -/
theorem pitsbicgWhile_eq_init_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N)
    (h0 : blockInfNorm (pitsbicgInit N F G b x0).r ≤ eps) :
    pitsbicgWhile N F G eps eps0 b x0 = some (pitsbicgInit N F G b x0) := by
  rw [pitsbicgWhile_eq_some_iff]
  refine ⟨0, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j), (pitsbicgRun_zero N F G eps0 b x0).symm⟩
  simpa [pitsbicgRun_zero] using h0

/-- Unconditional stopping guarantee for `pitsbicgWhile`: any returned state `st` satisfies
`blockInfNorm st.r ≤ eps`. -/
theorem pitsbicgWhile_stopping_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N)
    {st : PiTSBiCGState H N} (hst : pitsbicgWhile N F G eps eps0 b x0 = some st) :
    blockInfNorm st.r ≤ eps := by
  obtain ⟨k, hk, _, rfl⟩ := (pitsbicgWhile_eq_some_iff N F G eps eps0 b x0 st).mp hst
  exact hk

/-- Unconditional existence of a terminating state for `pitsbicgWhile` whenever any iterate
satisfies `blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps`. -/
theorem pitsbicgWhile_eq_some_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N) {k : ℕ}
    (hstop : blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps) :
    ∃ st : PiTSBiCGState H N,
      pitsbicgWhile N F G eps eps0 b x0 = some st ∧ blockInfNorm st.r ≤ eps := by
  classical
  have hterm : PitsbicgTerminates N F G eps eps0 b x0 := ⟨k, hstop⟩
  refine ⟨pitsbicgRun N F G eps0 b x0 (Nat.find hterm), ?_, Nat.find_spec hterm⟩
  unfold pitsbicgWhile pitsbicgStopIndex
  simp [hterm]

private lemma pitsbicgLoopIndex_eq_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) :
    ∀ rem k j : ℕ, k ≤ rem →
      blockInfNorm (pitsbicgRun N F G eps0 b x0 (j + k)).r ≤ eps →
      (∀ i < k, eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 (j + i)).r) →
      pitsbicgLoopIndex N F G eps eps0 b x0 rem j = j + k
  | rem, 0, j, _, hstop, _ => by
    cases rem with
    | zero => rw [pitsbicgLoopIndex_zero_rem, add_zero]
    | succ rem =>
      rw [pitsbicgLoopIndex_succ_rem]
      have hj : blockInfNorm (pitsbicgRun N F G eps0 b x0 j).r ≤ eps := by simpa using hstop
      simp [hj]
  | 0, k + 1, j, hk, _, _ => by omega
  | rem + 1, k + 1, j, hk, hstop, hmin => by
    rw [pitsbicgLoopIndex_succ_rem]
    have hj_gt : eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 j).r := by
      simpa using hmin 0 (Nat.zero_lt_succ k)
    have hnot : ¬ blockInfNorm (pitsbicgRun N F G eps0 b x0 j).r ≤ eps := not_le.mpr hj_gt
    simp only [hnot, ↓reduceIte]
    have hstop' : blockInfNorm (pitsbicgRun N F G eps0 b x0 ((j + 1) + k)).r ≤ eps := by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstop
    have hmin' : ∀ i < k, eps < blockInfNorm (pitsbicgRun N F G eps0 b x0 ((j + 1) + i)).r :=
      fun i hi ↦ by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmin (i + 1) (Nat.succ_lt_succ hi)
    have ih := pitsbicgLoopIndex_eq_of_le N F G eps eps0 b x0 rem k (j + 1)
      (Nat.succ_le_succ_iff.mp hk) hstop' hmin'
    linarith

/-- Equivalence between bounded `pitsbicgExecute` and exact unbounded `pitsbicgWhile` whenever
the stopping index is within `maxIter`. -/
theorem pitsbicgExecute_eq_of_pitsbicgStopIndex_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) (maxIter k : ℕ)
    (hidx : pitsbicgStopIndex N F G eps eps0 b x0 = some k) (hk : k ≤ maxIter) :
    some (pitsbicgExecute N F G eps eps0 b x0 maxIter) =
      pitsbicgWhile N F G eps eps0 b x0 := by
  obtain ⟨hstop, hmin⟩ := (pitsbicgStopIndex_eq_some_iff N F G eps eps0 b x0 k).mp hidx
  have hloop : pitsbicgLoopIndex N F G eps eps0 b x0 maxIter 0 = k := by
    have := pitsbicgLoopIndex_eq_of_le N F G eps eps0 b x0 maxIter k 0 hk
      (by simpa using hstop) (fun i hi ↦ by simpa using hmin i hi)
    simpa using this
  have hexec : pitsbicgExecute N F G eps eps0 b x0 maxIter =
      pitsbicgRun N F G eps0 b x0 k := by
    change pitsbicgRun N F G eps0 b x0 (pitsbicgLoopIndex N F G eps eps0 b x0 maxIter 0) =
      pitsbicgRun N F G eps0 b x0 k
    rw [hloop]
  rw [hexec]
  symm
  exact (pitsbicgWhile_eq_some_iff N F G eps eps0 b x0 _).mpr ⟨k, hstop, hmin, rfl⟩

end AlgorithmDefinitions

/-! ### 2. Algebraic Invariants, Optimality, Termination, and Contraction Bounds -/

section MainTheorems

/-- Unconditional preconditioned residual invariant along `pitsbicgRun`:
`(pitsbicgRun N F G eps0 b x0 k).r = precondRHS N G b - precondOp N F G (.x)` for all `k`. -/
theorem pitsbicgRun_residual_invariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (b x0 : BlockHilbert H N) (k : ℕ) :
    (pitsbicgRun N F G eps0 b x0 k).r =
      precondRHS N G b - precondOp N F G (pitsbicgRun N F G eps0 b x0 k).x := by
  rw [pitsbicgRun_def]
  exact NumericalAnalysis.bicgstabRestartedIterate_residual_eq
    (precondOp N F G) eps0 (precondRHS N G b) x0 k

/-- Unconditional multiple-shooting residual identity along `pitsbicgRun`:
`blockLowerBidiagOp N G (pitsbicgRun N F G eps0 b x0 k).r =
  b - blockLowerBidiagOp N F (pitsbicgRun N F G eps0 b x0 k).x` for all `k`. -/
theorem pitsbicgRun_shooting_residual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (b x0 : BlockHilbert H N) (k : ℕ) :
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N G
        (pitsbicgRun N F G eps0 b x0 k).r =
      b - NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
        (pitsbicgRun N F G eps0 b x0 k).x := by
  rw [pitsbicgRun_residual_invariant, map_sub, precondRHS_def, precondOp_apply]
  have h1 := DFunLike.congr_fun (blockLowerTriInvOp_comp_right N G) b
  have h2 := DFunLike.congr_fun (blockLowerTriInvOp_comp_right N G)
    (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F (pitsbicgRun N F G eps0 b x0 k).x)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2]

/-- Zero-residual fixed-point property for `pitsbicgStep`: if `st.r = 0`, then
`(pitsbicgStep N F G eps0 st).x = st.x` and `(pitsbicgStep N F G eps0 st).r = 0`. -/
theorem pitsbicgStep_eq_self_of_r_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    {st : PiTSBiCGState H N} (hr : st.r = 0) :
    (pitsbicgStep N F G eps0 st).x = st.x ∧ (pitsbicgStep N F G eps0 st).r = 0 := by
  rw [pitsbicgStep_def]
  exact NumericalAnalysis.bicgstabRestartedStep_eq_self_of_r_eq_zero (precondOp N F G) eps0 hr

/-- Stopping-norm zero fixed-point property for `pitsbicgStep`: if `blockInfNorm st.r = 0`,
then `(pitsbicgStep N F G eps0 st).x = st.x` and `(pitsbicgStep N F G eps0 st).r = 0`. -/
theorem pitsbicgStep_eq_self_of_blockInfNorm_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    {st : PiTSBiCGState H N} (hr : blockInfNorm st.r = 0) :
    (pitsbicgStep N F G eps0 st).x = st.x ∧ (pitsbicgStep N F G eps0 st).r = 0 :=
  pitsbicgStep_eq_self_of_r_eq_zero N F G eps0 ((blockInfNorm_eq_zero_iff st.r).mp hr)

/-- Fixed-point property for `pitsbicgExecute` at zero initial residual: if
`(pitsbicgInit N F G b x0).r = 0`, then `(pitsbicgExecute N F G eps eps0 b x0 maxIter).x = x0`
and `(pitsbicgExecute N F G eps eps0 b x0 maxIter).r = 0`. -/
theorem pitsbicgExecute_fixedPoint_of_r_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) (maxIter : ℕ)
    (hr : (pitsbicgInit N F G b x0).r = 0) :
    (pitsbicgExecute N F G eps eps0 b x0 maxIter).x = x0 ∧
      (pitsbicgExecute N F G eps eps0 b x0 maxIter).r = 0 := by
  have hrun : ∀ m : ℕ,
      (pitsbicgRun N F G eps0 b x0 m).x = x0 ∧ (pitsbicgRun N F G eps0 b x0 m).r = 0 := by
    intro m
    induction m with
    | zero =>
      rw [pitsbicgRun_zero]
      exact ⟨pitsbicgInit_x N F G b x0, hr⟩
    | succ m ih =>
      rw [pitsbicgRun_succ]
      obtain ⟨hx, hr0⟩ := pitsbicgStep_eq_self_of_r_eq_zero N F G eps0 ih.2
      exact ⟨hx.trans ih.1, hr0⟩
  exact hrun (pitsbicgLoopIndex N F G eps eps0 b x0 maxIter 0)

/-- Petrov--Galerkin steepest-descent orthogonality:
`⟪pitsbicgHalfImage N F G st, pitsbicgNextR N F G st⟫_ℝ = 0`. -/
theorem pitsbicg_omega_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    ⟪pitsbicgHalfImage N F G st, pitsbicgNextR N F G st⟫_ℝ = 0 := by
  by_cases hK : pitsbicgHalfImage N F G st = 0
  · rw [hK, inner_zero_left]
  · rw [pitsbicgHalfImage_def, pitsbicgNextR_def, pitsbicgHalfVec_def]
    exact NumericalAnalysis.inner_bicgstabNextResidual_eq_zero (precondOp N F G) st hK

/-- Global 1D steepest-descent optimality of `pitsbicgOmega`: for every `ω' : ℝ`,
`‖pitsbicgNextR N F G st‖ ≤ ‖pitsbicgHalfVec N F G st - ω' • pitsbicgHalfImage N F G st‖`. -/
theorem pitsbicg_omega_optimal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N)
    (ω' : ℝ) :
    ‖pitsbicgNextR N F G st‖ ≤
      ‖pitsbicgHalfVec N F G st - ω' • pitsbicgHalfImage N F G st‖ := by
  by_cases hK : pitsbicgHalfImage N F G st = 0
  · rw [pitsbicgNextR_eq, hK, smul_zero, sub_zero, smul_zero, sub_zero]
  · rw [pitsbicgNextR_def, pitsbicgHalfVec_def, pitsbicgHalfImage_def]
    exact NumericalAnalysis.norm_bicgstabNextResidual_le (precondOp N F G) st hK ω'

/-- Upper bound on the stopping norm of `pitsbicgNextR` by its block $\ell^2$ norm:
`blockInfNorm (pitsbicgNextR N F G st) ≤ ‖pitsbicgNextR N F G st‖`. -/
theorem pitsbicg_stopping_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (st : PiTSBiCGState H N) :
    blockInfNorm (pitsbicgNextR N F G st) ≤ ‖pitsbicgNextR N F G st‖ :=
  blockInfNorm_le_norm (pitsbicgNextR N F G st)

/-- Primal Krylov subspace containment along `pitsbicgRun`: for all `k`, `.r` and `.p` belong
to `primalKrylov (precondOp N F G) r0 (2 * k + 1)` and `.x - x0` belongs to
`primalKrylov (precondOp N F G) r0 (2 * k)`, where `r0 = precondRHS N G b - precondOp N F G x0`. -/
theorem pitsbicgRun_mem_primalKrylov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (b x0 : BlockHilbert H N) (k : ℕ) :
    let r0 := precondRHS N G b - precondOp N F G x0
    (pitsbicgRun N F G eps0 b x0 k).r ∈ primalKrylov (precondOp N F G) r0 (2 * k + 1) ∧
      (pitsbicgRun N F G eps0 b x0 k).p ∈ primalKrylov (precondOp N F G) r0 (2 * k + 1) ∧
      (pitsbicgRun N F G eps0 b x0 k).x - x0 ∈ primalKrylov (precondOp N F G) r0 (2 * k) := by
  intro r0
  rw [pitsbicgRun_def, primalKrylov_def]
  exact NumericalAnalysis.bicgstabRestartedIterate_mem_krylovSubspace
    (precondOp N F G) eps0 (precondRHS N G b) x0 k

/-- Stabilized primal Krylov containment for `.r` and `.p` when `N ≤ 2 * k + 1`. -/
theorem pitsbicgRun_r_p_mem_primalKrylov_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (b x0 : BlockHilbert H N) {k : ℕ} (hk : N ≤ 2 * k + 1) :
    let r0 := precondRHS N G b - precondOp N F G x0
    (pitsbicgRun N F G eps0 b x0 k).r ∈ primalKrylov (precondOp N F G) r0 N ∧
      (pitsbicgRun N F G eps0 b x0 k).p ∈ primalKrylov (precondOp N F G) r0 N := by
  intro r0
  obtain ⟨hr, hp, _⟩ := pitsbicgRun_mem_primalKrylov N F G eps0 b x0 k
  rw [← primalKrylov_stabilizes N F G r0 hk]
  exact ⟨hr, hp⟩

/-- Stabilized primal Krylov containment for `.x - x0` when `N ≤ 2 * k`. -/
theorem pitsbicgRun_x_sub_mem_primalKrylov_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (b x0 : BlockHilbert H N) {k : ℕ} (hk : N ≤ 2 * k) :
    let r0 := precondRHS N G b - precondOp N F G x0
    (pitsbicgRun N F G eps0 b x0 k).x - x0 ∈ primalKrylov (precondOp N F G) r0 N := by
  intro r0
  obtain ⟨_, _, hx⟩ := pitsbicgRun_mem_primalKrylov N F G eps0 b x0 k
  rw [← primalKrylov_stabilizes N F G r0 hk]
  exact hx

/-- Exact one-step termination under exact coarse preconditioning `G = F`:
`(pitsbicgRun N F F eps0 b x0 1).r = 0` and
`blockLowerBidiagOp N F (pitsbicgRun N F F eps0 b x0 1).x = b` unconditionally. -/
theorem pitsbicgRun_exact_precond_one_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F : H →L[ℝ] H) (eps0 : ℝ)
    (b x0 : BlockHilbert H N) :
    (pitsbicgRun N F F eps0 b x0 1).r = 0 ∧
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
        (pitsbicgRun N F F eps0 b x0 1).x = b := by
  rw [pitsbicgRun_def, precondOp_self]
  obtain ⟨hr, hx⟩ := NumericalAnalysis.bicgstabRestartedIterate_id_one eps0 (precondRHS N F b) x0
  refine ⟨hr, ?_⟩
  rw [hx, precondRHS_def]
  have hid := DFunLike.congr_fun (blockLowerTriInvOp_comp_right N F) b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
  exact hid

/-- Unbounded `while`-loop termination under exact coarse preconditioning `G = F`: for any
`0 ≤ eps`, `pitsbicgWhile N F F eps eps0 b x0` terminates in at most one step (`some st`) with
`blockInfNorm st.r ≤ eps`, shooting residual identity, and exact solution when `eps = 0`. -/
theorem pitsbicgWhile_exact_precond {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F : H →L[ℝ] H) {eps : ℝ} (heps : 0 ≤ eps)
    (eps0 : ℝ) (b x0 : BlockHilbert H N) :
    ∃ st : PiTSBiCGState H N,
      pitsbicgWhile N F F eps eps0 b x0 = some st ∧
        blockInfNorm st.r ≤ eps ∧
        NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F st.r =
          b - NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F st.x ∧
        (eps = 0 → NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F st.x = b) := by
  have hr1 : blockInfNorm (pitsbicgRun N F F eps0 b x0 1).r ≤ eps := by
    rw [(pitsbicgRun_exact_precond_one_step N F eps0 b x0).1, blockInfNorm_zero]
    exact heps
  obtain ⟨st, hwhile, hle⟩ := pitsbicgWhile_eq_some_of_le N F F eps eps0 b x0 hr1
  obtain ⟨k, _, _, rfl⟩ := (pitsbicgWhile_eq_some_iff N F F eps eps0 b x0 st).mp hwhile
  have hres := pitsbicgRun_shooting_residual N F F eps0 b x0 k
  refine ⟨pitsbicgRun N F F eps0 b x0 k, hwhile, hle, hres, fun h0 ↦ ?_⟩
  have hbn : blockInfNorm (pitsbicgRun N F F eps0 b x0 k).r = 0 :=
    le_antisymm (h0 ▸ hle) (blockInfNorm_nonneg _)
  rw [(blockInfNorm_eq_zero_iff _).mp hbn, map_zero] at hres
  exact (sub_eq_zero.mp hres.symm).symm

/-- Finite-step exact termination of `pitsbicgUnrestartedRun` in at most `N` steps: under
early-termination-guarded non-breakdown for all `j < N`, every iterate `k ≥ N` satisfies
`(pitsbicgUnrestartedRun N F G b x0 k).r = 0`,
`blockInfNorm (pitsbicgUnrestartedRun N F G b x0 k).r = 0`, and
`blockLowerBidiagOp N F (pitsbicgUnrestartedRun N F G b x0 k).x = b`. -/
theorem pitsbicgUnrestartedRun_exact_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N)
    (hnb : ∀ j < N,
      let st := pitsbicgUnrestartedRun N F G b x0 j
      (st.r ≠ 0 →
        ⟪st.r, (pitsbicgInit N F G b x0).rTilde⟫_ℝ ≠ 0 ∧
        ⟪pitsbicgDirImage N F G st, (pitsbicgInit N F G b x0).rTilde⟫_ℝ ≠ 0) ∧
      (pitsbicgHalfVec N F G st ≠ 0 →
        ⟪pitsbicgHalfImage N F G st, pitsbicgHalfVec N F G st⟫_ℝ ≠ 0))
    {k : ℕ} (hk : N ≤ k) :
    (pitsbicgUnrestartedRun N F G b x0 k).r = 0 ∧
      blockInfNorm (pitsbicgUnrestartedRun N F G b x0 k).r = 0 ∧
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
        (pitsbicgUnrestartedRun N F G b x0 k).x = b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hnb' : ∀ j < N,
      ((NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j).r ≠ 0 →
        ⟪(NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j).r,
          precondRHS N G b - precondOp N F G x0⟫_ℝ ≠ 0 ∧
        ⟪precondOp N F G
            (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j).p,
          precondRHS N G b - precondOp N F G x0⟫_ℝ ≠ 0) ∧
      (NumericalAnalysis.bicgstabHalfVec (precondOp N F G)
          (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j) ≠ 0 →
        ⟪precondOp N F G (NumericalAnalysis.bicgstabHalfVec (precondOp N F G)
            (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j)),
          NumericalAnalysis.bicgstabHalfVec (precondOp N F G)
            (NumericalAnalysis.bicgstabIterate (precondOp N F G)
              (precondRHS N G b) x0 j)⟫_ℝ ≠ 0) := by
    intro j hj
    have h := hnb j hj
    dsimp only at h
    rwa [pitsbicgUnrestartedRun_def, pitsbicgInit_rTilde, pitsbicgDirImage_def,
      pitsbicgHalfImage_def, pitsbicgHalfVec_def] at h
  have hN : (pitsbicgUnrestartedRun N F G b x0 N).r = 0 ∧
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
        (pitsbicgUnrestartedRun N F G b x0 N).x = b :=
    precond_bicgstabIterate_exact N F G b x0 hnb'
  have hm : ∀ t : ℕ, (pitsbicgUnrestartedRun N F G b x0 (N + t)).r = 0 ∧
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
        (pitsbicgUnrestartedRun N F G b x0 (N + t)).x = b := by
    intro t
    induction t with
    | zero => simpa using hN
    | succ t iht =>
      rw [← Nat.add_assoc, pitsbicgUnrestartedRun_succ]
      set st := pitsbicgUnrestartedRun N F G b x0 (N + t)
      have hα : NumericalAnalysis.bicgstabAlpha (precondOp N F G) st = 0 := by
        simp [NumericalAnalysis.bicgstabAlpha_def, iht.1]
      have hs : NumericalAnalysis.bicgstabHalfVec (precondOp N F G) st = 0 := by
        simp [NumericalAnalysis.bicgstabHalfVec_def, iht.1, hα]
      have hx : (NumericalAnalysis.bicgstabStep (precondOp N F G) st).x = st.x := by
        simp [NumericalAnalysis.bicgstabStep_x, NumericalAnalysis.bicgstabNextIterate_def, hα, hs]
      have hr : (NumericalAnalysis.bicgstabStep (precondOp N F G) st).r = 0 := by
        simp [NumericalAnalysis.bicgstabStep_r, NumericalAnalysis.bicgstabNextResidual_def, hs]
      exact ⟨hr, by rw [hx, iht.2]⟩
  obtain ⟨hrk, hxk⟩ := hm m
  exact ⟨hrk, (blockInfNorm_eq_zero_iff _).mpr hrk, hxk⟩

/-- First-step non-breakdown and contraction under small coarse-defect bound: if `‖G‖ ≤ 1`,
`‖G - F‖ ≤ η` with `0 ≤ η`, and `δ := Real.sqrt ((N * (N - 1) : ℕ) / 2) * η < 1`, then at any
state `st` satisfying `st.p = st.r`, `st.rTilde = st.r`, and `st.r ≠ 0`, non-breakdown holds
with `0 < (1 - δ) * ‖st.r‖ ^ 2 ≤ ⟪pitsbicgDirImage N F G st, st.rTilde⟫_ℝ`,
`‖(pitsbicgStep N F G eps0 st).r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st.r‖`, and
`blockInfNorm (pitsbicgStep N F G eps0 st).r ≤
  (4 * δ / (1 - δ ^ 2)) * Real.sqrt N * blockInfNorm st.r`. -/
theorem pitsbicgRun_contraction_of_coarse_defect {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) {η : ℝ}
    (hG : ‖G‖ ≤ 1) (hGF : ‖G - F‖ ≤ η) (hη : 0 ≤ η)
    (hδ : Real.sqrt ((N * (N - 1) : ℕ) / 2) * η < 1)
    {st : PiTSBiCGState H N} (hp : st.p = st.r) (hrT : st.rTilde = st.r) (hr : st.r ≠ 0) :
    let δ := Real.sqrt ((N * (N - 1) : ℕ) / 2) * η
    (0 < (1 - δ) * ‖st.r‖ ^ 2 ∧
      (1 - δ) * ‖st.r‖ ^ 2 ≤ ⟪pitsbicgDirImage N F G st, st.rTilde⟫_ℝ) ∧
      ‖(pitsbicgStep N F G eps0 st).r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st.r‖ ∧
      blockInfNorm (pitsbicgStep N F G eps0 st).r ≤
        (4 * δ / (1 - δ ^ 2)) * Real.sqrt N * blockInfNorm st.r := by
  intro δ
  have hA : ‖precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)‖ ≤ δ :=
    norm_precondOp_sub_id_le N F G hG hGF hη
  obtain ⟨⟨hpos, hcoerc⟩, hcontr⟩ :=
    NumericalAnalysis.bicgstabRestartedStep_norm_le_of_norm_sub_id_le
      (precondOp N F G) eps0 hA hδ hp hrT hr
  have hdir : ⟪pitsbicgDirImage N F G st, st.rTilde⟫_ℝ = ⟪precondOp N F G st.r, st.r⟫_ℝ := by
    rw [pitsbicgDirImage_def, hp, hrT]
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hA
  have hfac_nonneg : 0 ≤ 4 * δ / (1 - δ ^ 2) := by
    have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
    positivity
  have hinf : blockInfNorm (pitsbicgStep N F G eps0 st).r ≤
      (4 * δ / (1 - δ ^ 2)) * Real.sqrt N * blockInfNorm st.r := by
    calc
      blockInfNorm (pitsbicgStep N F G eps0 st).r
          ≤ ‖(pitsbicgStep N F G eps0 st).r‖ := blockInfNorm_le_norm _
      _ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st.r‖ := by simpa [pitsbicgStep_def] using hcontr
      _ ≤ (4 * δ / (1 - δ ^ 2)) * (Real.sqrt N * blockInfNorm st.r) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_blockInfNorm st.r) hfac_nonneg
      _ = (4 * δ / (1 - δ ^ 2)) * Real.sqrt N * blockInfNorm st.r := by ring
  exact ⟨⟨hpos, hdir ▸ hcoerc⟩, by simpa [pitsbicgStep_def] using hcontr, hinf⟩

/-- Coercive stabilization contraction: if `precondOp N F G` is coercive with constant `c > 0`
and `‖precondOp N F G‖ ≤ M` (`0 < M`), then whenever `pitsbicgHalfVec N F G st ≠ 0`,
`pitsbicgHalfImage N F G st ≠ 0` and
`‖pitsbicgNextR N F G st‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖pitsbicgHalfVec N F G st‖ ^ 2`. -/
theorem pitsbicg_coercive_residual_drop {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) {c M : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : BlockHilbert H N, c * ‖v‖ ^ 2 ≤ ⟪precondOp N F G v, v⟫_ℝ)
    (hM_norm : ‖precondOp N F G‖ ≤ M) (hM : 0 < M) (st : PiTSBiCGState H N)
    (hs : pitsbicgHalfVec N F G st ≠ 0) :
    pitsbicgHalfImage N F G st ≠ 0 ∧
      ‖pitsbicgNextR N F G st‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖pitsbicgHalfVec N F G st‖ ^ 2 := by
  rw [pitsbicgHalfImage_def, pitsbicgNextR_def, NumericalAnalysis.bicgstabNextResidual_def]
  rw [pitsbicgHalfVec_def] at ⊢ hs
  exact NumericalAnalysis.norm_bicgstabNextResidual_le_of_coercive
    (precondOp N F G) hc hcoerc hM_norm hM hs

end MainTheorems

/-! ### 3. Printed Algorithm Discrepancies and Infinite-Dimensional Counterexamples -/

section DiscrepanciesAndCounterexamples

/-- Literal printed step of the PiTSBiCG pseudocode, in which the shadow-restart
branch updates `rTilde` to `pitsbicgNextR N F G st` while leaving `p` at `pitsbicgNextP N F G st`
due to assigning $\mathbfcal{P}^k \gets \mathbfcal{R}^{k+1}$ rather than
$\mathbfcal{P}^{k+1} \gets \mathbfcal{R}^{k+1}$. -/
@[expose]
noncomputable def literalPrintedPiTSBiCGStep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (st : PiTSBiCGState H N) : PiTSBiCGState H N :=
  if |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0 then
    ⟨pitsbicgNextX N F G st, pitsbicgNextR N F G st,
      pitsbicgNextP N F G st, pitsbicgNextR N F G st⟩
  else
    ⟨pitsbicgNextX N F G st, pitsbicgNextR N F G st,
      pitsbicgNextP N F G st, st.rTilde⟩

/-- Definitional expansion of `literalPrintedPiTSBiCGStep`. -/
theorem literalPrintedPiTSBiCGStep_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (st : PiTSBiCGState H N) :
    literalPrintedPiTSBiCGStep N F G eps0 st =
      if |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0 then
        ⟨pitsbicgNextX N F G st, pitsbicgNextR N F G st,
          pitsbicgNextP N F G st, pitsbicgNextR N F G st⟩
      else
        ⟨pitsbicgNextX N F G st, pitsbicgNextR N F G st,
          pitsbicgNextP N F G st, st.rTilde⟩ := rfl

/-- Solution coordinate of `literalPrintedPiTSBiCGStep`. -/
@[simp, grind =]
theorem literalPrintedPiTSBiCGStep_x {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (st : PiTSBiCGState H N) :
    (literalPrintedPiTSBiCGStep N F G eps0 st).x = pitsbicgNextX N F G st := by
  rw [literalPrintedPiTSBiCGStep_def]
  split_ifs <;> rfl

/-- Residual coordinate of `literalPrintedPiTSBiCGStep`. -/
@[simp, grind =]
theorem literalPrintedPiTSBiCGStep_r {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (st : PiTSBiCGState H N) :
    (literalPrintedPiTSBiCGStep N F G eps0 st).r = pitsbicgNextR N F G st := by
  rw [literalPrintedPiTSBiCGStep_def]
  split_ifs <;> rfl

/-- Search-direction coordinate of `literalPrintedPiTSBiCGStep`: in both branches, `.p` remains
`pitsbicgNextP N F G st`. -/
@[simp, grind =]
theorem literalPrintedPiTSBiCGStep_p {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (st : PiTSBiCGState H N) :
    (literalPrintedPiTSBiCGStep N F G eps0 st).p = pitsbicgNextP N F G st := by
  rw [literalPrintedPiTSBiCGStep_def]
  split_ifs <;> rfl

/-- Separation between `pitsbicgStep` and `literalPrintedPiTSBiCGStep` on the restart branch:
whenever `|⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0`, `pitsbicgBeta N F G st ≠ 0`, and
`st.p - pitsbicgOmega N F G st • pitsbicgDirImage N F G st ≠ 0`, the repaired step resets `.p` to
`pitsbicgNextR N F G st` while the literal printed step leaves `.p ≠ pitsbicgNextR N F G st`. -/
theorem literalPrintedPiTSBiCGStep_p_ne_of_restart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ)
    (st : PiTSBiCGState H N)
    (hrestart : |⟪pitsbicgNextR N F G st, st.rTilde⟫_ℝ| ≤ eps0)
    (hbeta : pitsbicgBeta N F G st ≠ 0)
    (hdir : st.p - pitsbicgOmega N F G st • pitsbicgDirImage N F G st ≠ 0) :
    (pitsbicgStep N F G eps0 st).p = pitsbicgNextR N F G st ∧
      (literalPrintedPiTSBiCGStep N F G eps0 st).p ≠ pitsbicgNextR N F G st := by
  refine ⟨pitsbicgStep_p_restart N F G eps0 st hrestart, ?_⟩
  rw [literalPrintedPiTSBiCGStep_p, pitsbicgNextP_eq]
  intro heq
  have hzero : pitsbicgBeta N F G st •
      (st.p - pitsbicgOmega N F G st • pitsbicgDirImage N F G st) = 0 :=
    add_eq_left.mp heq
  rcases smul_eq_zero.mp hzero with hb | hd
  · exact hbeta hb
  · exact hdir hd

private noncomputable def l2UnitVec (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 m (1 : ℝ)

private lemma inner_l2UnitVec (i j : ℕ) :
    ⟪l2UnitVec i, l2UnitVec j⟫_ℝ = if i = j then 1 else 0 := by
  rw [l2UnitVec, l2UnitVec, lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

private lemma norm_l2UnitVec (m : ℕ) : ‖l2UnitVec m‖ = 1 := by
  rw [l2UnitVec, lp.norm_single (by norm_num), norm_one]

private lemma l2UnitVec_apply (m n : ℕ) :
    (l2UnitVec m) n = if n = m then 1 else 0 := by
  rw [l2UnitVec, lp.single_apply, Pi.single_apply]

private lemma blockLowerTriInvOp_two_id_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : BlockHilbert H 2) :
    blockLowerTriInvOp 2 (ContinuousLinearMap.id ℝ H) y 0 = y 0 := by
  rw [blockLowerTriInvOp_apply]
  have hfilter : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.le_def]
    omega
  rw [hfilter, Finset.sum_singleton]
  simp

private lemma blockLowerTriInvOp_two_id_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : BlockHilbert H 2) :
    blockLowerTriInvOp 2 (ContinuousLinearMap.id ℝ H) y 1 = y 0 + y 1 := by
  rw [blockLowerTriInvOp_apply]
  have hfilter : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [hfilter, Fin.sum_univ_two]
  simp

private lemma precondOp_two_id_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H →L[ℝ] H) (x : BlockHilbert H 2) :
    precondOp 2 F (ContinuousLinearMap.id ℝ H) x 0 = x 0 := by
  rw [precondOp_apply, blockLowerTriInvOp_two_id_zero,
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply,
    NumericalAnalysis.MultipleShooting.blockLowerBidiag_zero]

private lemma precondOp_two_id_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H →L[ℝ] H) (x : BlockHilbert H 2) :
    precondOp 2 F (ContinuousLinearMap.id ℝ H) x 1 = x 0 + (x 1 - F (x 0)) := by
  have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  have hcast : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  rw [precondOp_apply, blockLowerTriInvOp_two_id_one,
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply,
    NumericalAnalysis.MultipleShooting.blockLowerBidiag_zero,
    ← hsucc, NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply,
    NumericalAnalysis.MultipleShooting.blockLowerBidiag_succ, hsucc, hcast]

private lemma precondRHS_two_id_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : BlockHilbert H 2) :
    precondRHS 2 (ContinuousLinearMap.id ℝ H) b 0 = b 0 :=
  blockLowerTriInvOp_two_id_zero b

private lemma precondRHS_two_id_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : BlockHilbert H 2) :
    precondRHS 2 (ContinuousLinearMap.id ℝ H) b 1 = b 0 + b 1 :=
  blockLowerTriInvOp_two_id_one b

private lemma blockHilbert_two_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : BlockHilbert H 2) :
    ⟪u, v⟫_ℝ = ⟪u 0, v 0⟫_ℝ + ⟪u 1, v 1⟫_ℝ := by
  rw [blockHilbert_inner_eq, Fin.sum_univ_two]

/-- Explicit counterexample on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`
(`N = 2`, `F = (1 / 2) • id + (1 / 2) • l2RightShift`, `G = id`, `eps0 = 1 / 5`,
`b = WithLp.toLp 2 (Pi.single 0 (lp.single 2 0 1))`, `x0 = 0`) showing that
`0 < |⟪r_1, r_0⟫_ℝ| = 9 / 70 ≤ eps0` triggers the shadow-restart branch with `r_1 ≠ 0`, where
`(pitsbicgStep 2 F G eps0 st0).p = r_1` while
`(literalPrintedPiTSBiCGStep 2 F G eps0 st0).p ≠ r_1`. -/
theorem exists_literalPrintedPiTSBiCGStep_ne_repaired :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (N : ℕ) (F G : H →L[ℝ] H) (eps0 : ℝ) (b x0 : BlockHilbert H N),
      let st0 := pitsbicgInit N F G b x0
      let r1 := pitsbicgNextR N F G st0
      0 < eps0 ∧
      |⟪r1, st0.rTilde⟫_ℝ| ≤ eps0 ∧
      r1 ≠ 0 ∧
      (pitsbicgStep N F G eps0 st0).p = r1 ∧
      (literalPrintedPiTSBiCGStep N F G eps0 st0).p ≠ r1 := by
  let F : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) +
      (1 / 2 : ℝ) • NumericalAnalysis.l2RightShift
  let G : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let eps0 : ℝ := 1 / 5
  let b : BlockHilbert (lp (fun _ : ℕ ↦ ℝ) 2) 2 := WithLp.toLp 2 (Pi.single 0 (l2UnitVec 0))
  let x0 : BlockHilbert (lp (fun _ : ℕ ↦ ℝ) 2) 2 := 0
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
    2, F, G, eps0, b, x0, ?_⟩
  let st0 := pitsbicgInit 2 F G b x0
  let D0 := pitsbicgDirImage 2 F G st0
  let s0 := pitsbicgHalfVec 2 F G st0
  let K0 := pitsbicgHalfImage 2 F G st0
  let r1 := pitsbicgNextR 2 F G st0
  have hb0 : b 0 = l2UnitVec 0 :=
    Pi.single_eq_same (M := fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) 0 (l2UnitVec 0)
  have hb1 : b 1 = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)
      (by decide : (1 : Fin 2) ≠ 0) (l2UnitVec 0)
  have hr0_0 : st0.r 0 = l2UnitVec 0 := by
    dsimp only [st0]
    rw [pitsbicgInit_r, PiLp.sub_apply, map_zero, PiLp.zero_apply, sub_zero,
      precondRHS_two_id_zero, hb0]
  have hr0_1 : st0.r 1 = l2UnitVec 0 := by
    dsimp only [st0]
    rw [pitsbicgInit_r, PiLp.sub_apply, map_zero, PiLp.zero_apply, sub_zero,
      precondRHS_two_id_one, hb0, hb1, add_zero]
  have hp0 : st0.p = st0.r := by
    dsimp only [st0]
    rw [pitsbicgInit_p, pitsbicgInit_r]
  have hrT0 : st0.rTilde = st0.r := by
    dsimp only [st0]
    rw [pitsbicgInit_rTilde, pitsbicgInit_r]
  have hFe0 : F (l2UnitVec 0) = (1 / 2 : ℝ) • l2UnitVec 0 + (1 / 2 : ℝ) • l2UnitVec 1 := by
    have h1 : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (l2UnitVec 0) =
        (1 / 2 : ℝ) • l2UnitVec 0 := rfl
    have h2 : ((1 / 2 : ℝ) • NumericalAnalysis.l2RightShift) (l2UnitVec 0) =
        (1 / 2 : ℝ) • l2UnitVec 1 := by
      change (1 / 2 : ℝ) • NumericalAnalysis.l2RightShift (l2UnitVec 0) = (1 / 2 : ℝ) • l2UnitVec 1
      rw [l2UnitVec, NumericalAnalysis.l2RightShift_single]
      rfl
    exact congr_arg₂ (· + ·) h1 h2
  have hD0_0 : D0 0 = l2UnitVec 0 := by
    dsimp only [D0]
    rw [pitsbicgDirImage_def, precondOp_two_id_zero, hp0, hr0_0]
  have hD0_1 : D0 1 = (3 / 2 : ℝ) • l2UnitVec 0 - (1 / 2 : ℝ) • l2UnitVec 1 := by
    dsimp only [D0]
    rw [pitsbicgDirImage_def, precondOp_two_id_one, hp0, hr0_1, hr0_0, hFe0]
    module
  have hinner_r0 : ⟪st0.r, st0.rTilde⟫_ℝ = 2 := by
    rw [hrT0, blockHilbert_two_inner, hr0_0, hr0_1, inner_l2UnitVec]
    norm_num
  have hinner_D0 : ⟪D0, st0.rTilde⟫_ℝ = 5 / 2 := by
    rw [hrT0, blockHilbert_two_inner, hD0_0, hD0_1, hr0_0, hr0_1, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, inner_l2UnitVec, inner_l2UnitVec]
    norm_num
  have hα : pitsbicgAlpha 2 F G st0 = 4 / 5 := by
    rw [pitsbicgAlpha_eq_div, hinner_r0, hinner_D0]
    norm_num
  have hs0_0 : s0 0 = (1 / 5 : ℝ) • l2UnitVec 0 := by
    dsimp only [s0]
    rw [pitsbicgHalfVec_eq, PiLp.sub_apply, PiLp.smul_apply, hr0_0, hD0_0, hα]
    module
  have hs0_1 : s0 1 = (-1 / 5 : ℝ) • l2UnitVec 0 + (2 / 5 : ℝ) • l2UnitVec 1 := by
    dsimp only [s0]
    rw [pitsbicgHalfVec_eq, PiLp.sub_apply, PiLp.smul_apply, hr0_1, hD0_1, hα]
    module
  have hK0_0 : K0 0 = (1 / 5 : ℝ) • l2UnitVec 0 := by
    dsimp only [K0]
    rw [pitsbicgHalfImage_def, precondOp_two_id_zero, hs0_0]
  have hK0_1 : K0 1 = (-1 / 10 : ℝ) • l2UnitVec 0 + (3 / 10 : ℝ) • l2UnitVec 1 := by
    dsimp only [K0]
    rw [pitsbicgHalfImage_def, precondOp_two_id_one, hs0_0, hs0_1, map_smul, hFe0]
    module
  have hinner_K0_s0 : ⟪K0, s0⟫_ℝ = 9 / 50 := by
    rw [blockHilbert_two_inner, hK0_0, hs0_0, hK0_1, hs0_1, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, inner_l2UnitVec,
      inner_l2UnitVec, inner_l2UnitVec, inner_l2UnitVec]
    norm_num
  have hinner_K0_K0 : ⟪K0, K0⟫_ℝ = 7 / 50 := by
    rw [blockHilbert_two_inner, hK0_0, hK0_1, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, inner_l2UnitVec, inner_l2UnitVec,
      inner_l2UnitVec, inner_l2UnitVec]
    norm_num
  have hω : pitsbicgOmega 2 F G st0 = 9 / 7 := by
    rw [pitsbicgOmega_eq_div, hinner_K0_s0, hinner_K0_K0]
    norm_num
  have hr1_0 : r1 0 = (-2 / 35 : ℝ) • l2UnitVec 0 := by
    dsimp only [r1]
    rw [pitsbicgNextR_eq, PiLp.sub_apply, PiLp.smul_apply, hs0_0, hK0_0, hω]
    module
  have hr1_1 : r1 1 = (-1 / 14 : ℝ) • l2UnitVec 0 + (1 / 70 : ℝ) • l2UnitVec 1 := by
    dsimp only [r1]
    rw [pitsbicgNextR_eq, PiLp.sub_apply, PiLp.smul_apply, hs0_1, hK0_1, hω]
    module
  have hinner_r1_r0 : ⟪r1, st0.rTilde⟫_ℝ = -9 / 70 := by
    rw [hrT0, blockHilbert_two_inner, hr1_0, hr1_1, hr0_0, hr0_1, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_l2UnitVec,
      inner_l2UnitVec]
    norm_num
  have hrestart : |⟪r1, st0.rTilde⟫_ℝ| ≤ eps0 := by
    rw [hinner_r1_r0]
    norm_num [eps0]
  have hr1_ne : r1 ≠ 0 := by
    intro h0
    have hc := congr_arg (fun z : BlockHilbert (lp (fun _ : ℕ ↦ ℝ) 2) 2 ↦ (z 0) 0) h0
    rw [hr1_0, PiLp.zero_apply, lp.coeFn_zero, lp.coeFn_smul, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, l2UnitVec_apply] at hc
    norm_num at hc
  have hbeta : pitsbicgBeta 2 F G st0 ≠ 0 := by
    rw [pitsbicgBeta_eq, hα, hω, hinner_r1_r0, hinner_r0]
    norm_num
  have hdir : st0.p - pitsbicgOmega 2 F G st0 • D0 ≠ 0 := by
    intro h0
    have hc := congr_arg (fun z : BlockHilbert (lp (fun _ : ℕ ↦ ℝ) 2) 2 ↦ (z 0) 0) h0
    rw [PiLp.sub_apply, PiLp.smul_apply, hp0, hr0_0, hD0_0, hω, PiLp.zero_apply, lp.coeFn_zero,
      lp.coeFn_sub, lp.coeFn_smul, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      l2UnitVec_apply] at hc
    norm_num at hc
  obtain ⟨hp_rep, hp_lit⟩ :=
    literalPrintedPiTSBiCGStep_p_ne_of_restart 2 F G eps0 st0 hrestart hbeta hdir
  exact ⟨by norm_num [eps0], hrestart, hr1_ne, hp_rep, hp_lit⟩

/-- Literal printed return iterate of the PiTSBiCG pseudocode, which returns
`X^{k+1}` after the post-increment `k ← k + 1` upon exit from the `while` loop at index `k`. -/
@[expose]
noncomputable def literalPrintedPiTSBiCGResult {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) (maxIter : ℕ) : BlockHilbert H N :=
  let stepIdx : ℕ → ℕ → ℕ := Nat.rec (fun k ↦ k)
    (fun _ rec k ↦
      if blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps then k else rec (k + 1))
  (pitsbicgRun N F G eps0 b x0 (stepIdx maxIter 0 + 1)).x

/-- Definitional expansion of `literalPrintedPiTSBiCGResult`. -/
theorem literalPrintedPiTSBiCGResult_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ)
    (b x0 : BlockHilbert H N) (maxIter : ℕ) :
    literalPrintedPiTSBiCGResult N F G eps eps0 b x0 maxIter =
      (pitsbicgRun N F G eps0 b x0
        ((Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun k ↦ k)
          (fun _ rec k ↦
            if blockInfNorm (pitsbicgRun N F G eps0 b x0 k).r ≤ eps then k else rec (k + 1))
          maxIter) 0 + 1)).x := rfl

/-- Counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` showing that when
`blockInfNorm (pitsbicgInit 2 F G b x0).r = 1 / 2 ≤ 1 = eps`, the `while` loop terminates at
`k = 0` with stopping iterate `(pitsbicgExecute 2 F G eps eps0 b x0 maxIter).x = x0 = 0`,
whereas `literalPrintedPiTSBiCGResult 2 F G eps eps0 b x0 maxIter` returns `X^1 ≠ X^0`. -/
theorem exists_literalPrintedPiTSBiCGResult_ne_stopping :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (N : ℕ) (F G : H →L[ℝ] H) (eps eps0 : ℝ) (b x0 : BlockHilbert H N),
      blockInfNorm (pitsbicgInit N F G b x0).r = 1 / 2 ∧
      blockInfNorm (pitsbicgInit N F G b x0).r ≤ eps ∧
      ∀ maxIter : ℕ,
        (pitsbicgExecute N F G eps eps0 b x0 maxIter).x = x0 ∧
        literalPrintedPiTSBiCGResult N F G eps eps0 b x0 maxIter ≠
          (pitsbicgExecute N F G eps eps0 b x0 maxIter).x := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let F : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let G : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let eps : ℝ := 1
  let eps0 : ℝ := 0
  let v : H := (1 / 2 : ℝ) • l2UnitVec 0
  let b : BlockHilbert H 2 := WithLp.toLp 2 (Pi.single 0 v)
  let x0 : BlockHilbert H 2 := 0
  refine ⟨H, inferInstance, inferInstance, inferInstance, 2, F, G, eps, eps0, b, x0, ?_⟩
  have hv_norm : ‖v‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_l2UnitVec, mul_one]
  have hb0 : b 0 = v := Pi.single_eq_same (M := fun _ : Fin 2 ↦ H) 0 v
  have hb1 : b 1 = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ H) (by decide : (1 : Fin 2) ≠ 0) v
  have hr0_0 : (pitsbicgInit 2 F G b x0).r 0 = v := by
    rw [pitsbicgInit_r, PiLp.sub_apply, map_zero, PiLp.zero_apply, sub_zero,
      precondRHS_two_id_zero, hb0]
  have hr0_1 : (pitsbicgInit 2 F G b x0).r 1 = v := by
    rw [pitsbicgInit_r, PiLp.sub_apply, map_zero, PiLp.zero_apply, sub_zero,
      precondRHS_two_id_one, hb0, hb1, add_zero]
  have hnorm_coord : ∀ n : Fin 2, ‖(pitsbicgInit 2 F G b x0).r n‖ = 1 / 2 := by
    intro n
    fin_cases n
    · exact (congr_arg norm hr0_0).trans hv_norm
    · exact (congr_arg norm hr0_1).trans hv_norm
  have hinf : blockInfNorm (pitsbicgInit 2 F G b x0).r = 1 / 2 := by
    rw [blockInfNorm_eq_sup']
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ (hnorm_coord n).le
    · exact (hnorm_coord 0).symm.le.trans
        (Finset.le_sup' (fun n : Fin 2 ↦ ‖(pitsbicgInit 2 F G b x0).r n‖)
          (Finset.mem_univ (0 : Fin 2)))
  have hle : blockInfNorm (pitsbicgInit 2 F G b x0).r ≤ eps := by
    rw [hinf]
    norm_num [eps]
  refine ⟨hinf, hle, fun maxIter ↦ ?_⟩
  have hexec : (pitsbicgExecute 2 F G eps eps0 b x0 maxIter).x = x0 := by
    rw [pitsbicgExecute_eq_init_of_le 2 F G eps eps0 b x0 maxIter hle, pitsbicgInit_x]
  refine ⟨hexec, ?_⟩
  rw [hexec]
  have hres1 : literalPrintedPiTSBiCGResult 2 F G eps eps0 b x0 maxIter =
      (pitsbicgRun 2 F G eps0 b x0 1).x := by
    change (pitsbicgRun 2 F G eps0 b x0
      (pitsbicgLoopIndex 2 F G eps eps0 b x0 maxIter 0 + 1)).x =
      (pitsbicgRun 2 F G eps0 b x0 1).x
    cases maxIter with
    | zero => rw [pitsbicgLoopIndex_zero_rem, zero_add]
    | succ m =>
      rw [pitsbicgLoopIndex_succ_rem]
      have hcond : blockInfNorm (pitsbicgRun 2 F G eps0 b x0 0).r ≤ eps := by
        simpa [pitsbicgRun_zero] using hle
      split_ifs
      rw [zero_add]
  rw [hres1]
  intro hx1
  have hsol := (pitsbicgRun_exact_precond_one_step 2 F eps0 b x0).2
  change NumericalAnalysis.MultipleShooting.blockLowerBidiagOp 2 F
      (pitsbicgRun 2 F G eps0 b x0 1).x = b at hsol
  rw [hx1, map_zero] at hsol
  have hc := congr_arg (fun z : BlockHilbert H 2 ↦ (z 0) 0) hsol
  rw [PiLp.zero_apply, lp.coeFn_zero, Pi.zero_apply, hb0, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, l2UnitVec_apply] at hc
  norm_num at hc

end DiscrepanciesAndCounterexamples

end Papers.arxiv_2203_10148
