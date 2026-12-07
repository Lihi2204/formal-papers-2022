module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kozachek, Alexey Bobtsov, and
   Nikolay Nikolaev, "Adaptive observer for a nonlinear system with partially unknown state
   matrix and delayed measurements", arXiv:2211.08827, https://arxiv.org/abs/2211.08827.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2211_08827.DampingODE
public import Papers.arxiv_2211_08827.Plant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.Wronskian
import Papers.arxiv_2211_08827.FreqEstimator
import Papers.arxiv_2211_08827.ParamObserver

/-!
# Finite-Time Convergence GPEBO State Observer and Section 4 Simulation (Sections 3.4 and 4)

Formalization of the generalized parameter estimation-based observer (GPEBO) with finite-time
convergence (FCT-GPEBO) for reconstructing the state vector `x(t)` from delayed measurements
`y(t) = x(t - d)`, together with the Section 4 simulation example and structural errata
counterexamples for Kozachek, Bobtsov, and Nikolaev (`arXiv:2211.08827`, Sections 3.4 and 4):

1. **Auxiliary GPEBO generator and fundamental matrix representation**:
   closed-loop matrix `Papers.arxiv_2211_08827.gpeboClosedLoopMat`, state auxiliary dynamics
   `\dot{\xi}`, fundamental matrix `\dot{\Phi}_A = \mathcal{A}_{cl} \Phi_A` (`\Phi_A(0) = I_n`),
   exact error ODE `\dot{e} = \mathcal{A}_{cl} e`, uniqueness `e(t) = \Phi_A(t) e(0)` on
   `Set.Ici 0` (`Papers.arxiv_2211_08827.eq_fundMat_mulVec_of_error`), and delayed linear
   regression `\mathcal{R}(t) = \mathcal{P}(t) e(0)`
   (`Papers.arxiv_2211_08827.gpeboAdjugate_eq_det_smul_initialError`) for `t \ge d`.
2. **Causal FCT-GPEBO state observer and finite-time exact recovery**:
   damping factor `\dot{w} = -\gamma_3 \mathcal{P}^2 w` (`w(t₀) = 1`), clipped factor
   `w_c(t) = min(w(t), 1 - \mu)` (`0 < \mu < 1`), finite-time initial-condition estimate
   `initErrorEstFT`, and state estimate `stateEstFT`, proving exact recovery `\hat{x}(t) = x(t)`
   once `\int_{t_0}^{t_c} \mathcal{P}(\tau)^2 d\tau \ge -\ln(1 - \mu) / \gamma_3`, as well as
   guaranteed finite-time recovery under persistent excitation of `\mathcal{P}^2`.
3. **Section 4 simulation system and joint intended-domain witness**:
   explicit `2 × 2` plant matrices `simA`, `simAOfInput`, `simB`, `simU`, `simQ`, `simTheta`,
   `simOmega`, verification of Assumptions 1–4, `IsHarmonicParam`, initial conditions
   `\theta_1(0) = 3, \dot{\theta}_1(0) = 1.5, \theta_2(0) = 2, \dot{\theta}_2(0) = 1`, global
   existence of the state trajectory via `TauCeti.existsUnique_hasDerivAt_clm_add`, and an
   intended-domain 2D delayed plant witness satisfying all FCT-GPEBO finite-time recovery
   hypotheses simultaneously.
4. **Source discrepancy counterexamples (Section 3.4)**:
   - Line 527: `\dot{e} = (A(t) - \theta(t) I_n) e` vs `(A(t) + \sum_i \theta_i(t) Q_i) e`;
   - Line 516 & line 506: unconditional `\hat{x}(t) = x(t)` fails without integral growth
     `\int \mathcal{P}^2 \ge -\ln(1-\mu)/\gamma_3`;
   - Lines 488–508: `w(0) = 1` vs starting the delayed FCT-GPEBO regression at `t₀ \ge d`.

## Main declarations

- `Papers.arxiv_2211_08827.gpeboClosedLoopMat`, `Papers.arxiv_2211_08827.gpeboDet`,
  `Papers.arxiv_2211_08827.gpeboErrorSignal`, `Papers.arxiv_2211_08827.gpeboAdjugate`,
  `Papers.arxiv_2211_08827.gpeboClippedWeight`, `Papers.arxiv_2211_08827.initErrorEstFT`,
  `Papers.arxiv_2211_08827.stateEstFT`.
- `Papers.arxiv_2211_08827.hasDerivWithinAt_error_of_plant`,
  `Papers.arxiv_2211_08827.eq_fundMat_mulVec_of_error`,
  `Papers.arxiv_2211_08827.gpeboAdjugate_eq_det_smul_initialError`.
- `Papers.arxiv_2211_08827.fctGpebo_exact_recovery_of_integral_ge`,
  `Papers.arxiv_2211_08827.fctGpebo_finite_time_recovery_of_pe`.
- `Papers.arxiv_2211_08827.simA`, `Papers.arxiv_2211_08827.simAOfInput`,
  `Papers.arxiv_2211_08827.simB`, `Papers.arxiv_2211_08827.simU`, `Papers.arxiv_2211_08827.simQ`,
  `Papers.arxiv_2211_08827.simOmega`, `Papers.arxiv_2211_08827.simTheta`,
  `Papers.arxiv_2211_08827.simInit`, `Papers.arxiv_2211_08827.simQ_isOrthogonalScaledProjFamily`,
  `Papers.arxiv_2211_08827.simTheta_isHarmonicParam`,
  `Papers.arxiv_2211_08827.sim_existsUnique_plant_traj`,
  `Papers.arxiv_2211_08827.exists_fctGpebo_finiteTimeRecovery_witness`.
- Errata counterexamples:
  `Papers.arxiv_2211_08827.exists_counterexample_scalar_error_ode`,
  `Papers.arxiv_2211_08827.exists_counterexample_unconditional_fctGpebo_recovery`,
  `Papers.arxiv_2211_08827.exists_counterexample_gpebo_zero_init_before_delay`.

## Source correspondence

`ifacconf.tex`, Sections 3.4 (lines 459–555) and 4 (lines 556–595):
- Auxiliary dynamics (49a)–(49b), error ODE (55), (57), (58):
  `Papers.arxiv_2211_08827.gpeboClosedLoopMat`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_error_of_plant`,
  `Papers.arxiv_2211_08827.eq_fundMat_mulVec_of_error`.
- Delayed regression (51a), (51b), `g(t)`: `Papers.arxiv_2211_08827.gpeboDet`,
  `Papers.arxiv_2211_08827.gpeboErrorSignal`, `Papers.arxiv_2211_08827.gpeboAdjugate`,
  `Papers.arxiv_2211_08827.gpeboAdjugate_eq_det_smul_initialError`.
- FCT-GPEBO equations (50), (52a)–(54): `Papers.arxiv_2211_08827.gpeboClippedWeight`,
  `Papers.arxiv_2211_08827.initErrorEstFT`, `Papers.arxiv_2211_08827.stateEstFT`,
  `Papers.arxiv_2211_08827.fctGpebo_exact_recovery_of_integral_ge`,
  `Papers.arxiv_2211_08827.fctGpebo_finite_time_recovery_of_pe`.
- Section 4 simulation (`A, B, u, Q_1, Q_2, \theta_1, \theta_2`): `Papers.arxiv_2211_08827.simA`,
  `Papers.arxiv_2211_08827.simAOfInput`, `Papers.arxiv_2211_08827.simB`,
  `Papers.arxiv_2211_08827.simU`, `Papers.arxiv_2211_08827.simQ`,
  `Papers.arxiv_2211_08827.simOmega`, `Papers.arxiv_2211_08827.simTheta`,
  `Papers.arxiv_2211_08827.simInit`, `Papers.arxiv_2211_08827.sim_existsUnique_plant_traj`.

## Formalization Notes

- In `ifacconf.tex` line 527, the error dynamics under `\hat{\theta}(t) = \theta(t)` is printed as
  `\dot{e}(t) = (A(t) - \theta(t) I_n) e(t)` instead of
  `\dot{e}(t) = (A(t) + \sum_{i=1}^n \theta_i(t) Q_i) e(t)` (disproved in
  `Papers.arxiv_2211_08827.exists_counterexample_scalar_error_ode`).
- In `ifacconf.tex` line 506, the weight ODE writes `\gamma` instead of `\gamma_3`, and line 516
  claims `\hat{x}(t) = x(t)` for all `t \ge t_c` unconditionally without requiring `\mathcal{P}^2`
  to accumulate integral `-\ln(1 - \mu) / \gamma_3` (disproved on an exponentially decaying
  2D plant using `Matrix.det_eq_exp_integral_trace_mul` in
  `Papers.arxiv_2211_08827.exists_counterexample_unconditional_fctGpebo_recovery`).
- In `ifacconf.tex` lines 488–508, `\mathcal{R}(t)`, `\mathcal{P}(t)`, and `w(0) = 1` evaluate
  `\Phi_A(t - d)` and `y(t) = x(t - d)` starting from `t = 0`, which leaves the pre-delay
  interval `[0, d)` outside `[0, \infty)` when `d > 0` (`\phi(t) \ge 0` requires `t \ge d`,
  disproved in `Papers.arxiv_2211_08827.exists_counterexample_gpebo_zero_init_before_delay` and
  repaired by starting the estimator from `t_0 \ge d`, matching Section 4 line 593).
-/

public section

namespace Papers.arxiv_2211_08827

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable section

/-! ### 1. Auxiliary GPEBO Generator, Error ODE, and Delayed Linear Regression -/

section GPEBOAlgebra

/-- Closed-loop affine matrix
`\mathcal{A}_{cl}(t) = A(y(t), u(t)) + \sum_{i=1}^n \theta_i(t) Q_i`
driving `\dot{\xi}` and `\dot{\Phi}_A`. -/
@[expose] def gpeboClosedLoopMat {n : ℕ} (A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ → ℝ)
    (y : ℝ → Fin n → ℝ) (u : ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A (y t) (u t) + ∑ i : Fin n, θ i t • Q i

theorem gpeboClosedLoopMat_def {n : ℕ} (A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ → ℝ)
    (y : ℝ → Fin n → ℝ) (u : ℝ → ℝ) :
    gpeboClosedLoopMat A Q θ y u = fun t ↦ A (y t) (u t) + ∑ i : Fin n, θ i t • Q i := rfl

@[simp, grind =]
theorem gpeboClosedLoopMat_apply {n : ℕ} (A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ → ℝ)
    (y : ℝ → Fin n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    gpeboClosedLoopMat A Q θ y u t = A (y t) (u t) + ∑ i : Fin n, θ i t • Q i := rfl

/-- Scalar determinant regressor `\mathcal{P}(t) = \det(\Phi_A(t - d))`. -/
@[expose] def gpeboDet {n : ℕ} (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ) (d t : ℝ) : ℝ :=
  (Φ_A (t - d)).det

theorem gpeboDet_def {n : ℕ} (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    gpeboDet Φ_A d = fun t ↦ (Φ_A (t - d)).det := rfl

@[simp, grind =]
theorem gpeboDet_apply {n : ℕ} (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ) (d t : ℝ) :
    gpeboDet Φ_A d t = (Φ_A (t - d)).det := rfl

/-- Delayed error measurement vector `g(t) = y(t) - \xi(t - d)` (line 551).
Under Assumption 1 (`y(t) = x(t - d)` for `t \ge d`), `g(t) = x(t - d) - \xi(t - d)`. -/
@[expose] def gpeboErrorSignal {n : ℕ} (y ξ : ℝ → Fin n → ℝ) (d t : ℝ) : Fin n → ℝ :=
  y t - ξ (t - d)

theorem gpeboErrorSignal_def {n : ℕ} (y ξ : ℝ → Fin n → ℝ) (d : ℝ) :
    gpeboErrorSignal y ξ d = fun t ↦ y t - ξ (t - d) := rfl

@[simp, grind =]
theorem gpeboErrorSignal_apply {n : ℕ} (y ξ : ℝ → Fin n → ℝ) (d t : ℝ) :
    gpeboErrorSignal y ξ d t = y t - ξ (t - d) := rfl

/-- Adjugate-mixed delayed regression target
`\mathcal{R}(t) = \mathrm{adj}(\Phi_A(t - d)) g(t)`. -/
@[expose] def gpeboAdjugate {n : ℕ} (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y ξ : ℝ → Fin n → ℝ) (d t : ℝ) : Fin n → ℝ :=
  Matrix.mulVec (Φ_A (t - d)).adjugate (gpeboErrorSignal y ξ d t)

theorem gpeboAdjugate_def {n : ℕ} (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y ξ : ℝ → Fin n → ℝ) (d : ℝ) :
    gpeboAdjugate Φ_A y ξ d =
      fun t ↦ Matrix.mulVec (Φ_A (t - d)).adjugate (gpeboErrorSignal y ξ d t) := rfl

@[simp, grind =]
theorem gpeboAdjugate_apply {n : ℕ} (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y ξ : ℝ → Fin n → ℝ) (d t : ℝ) :
    gpeboAdjugate Φ_A y ξ d t =
      Matrix.mulVec (Φ_A (t - d)).adjugate (gpeboErrorSignal y ξ d t) := rfl

/-- Clipped finite-time weight `w_c(t) = \min(w(t), 1 - \mu)`. -/
@[expose] def gpeboClippedWeight (μ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  min (w t) (1 - μ)

theorem gpeboClippedWeight_def (μ : ℝ) (w : ℝ → ℝ) :
    gpeboClippedWeight μ w = fun t ↦ min (w t) (1 - μ) := rfl

@[simp, grind =]
theorem gpeboClippedWeight_apply (μ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    gpeboClippedWeight μ w t = min (w t) (1 - μ) := rfl

/-- Finite-time initial-condition estimate
`\hat{e}_{FT}(t) = \frac{1}{1 - w_c(t)} (\hat{e}(t) - w_c(t) \hat{e}(t_0))`,
parametrized by initialization time `t_0` (taking `t_0 = 0` in the paper formula when delay
history is available or `t_0 \ge d` in causal operation). -/
@[expose] def initErrorEstFT {n : ℕ} (μ t₀ : ℝ) (w : ℝ → ℝ) (e_hat : ℝ → Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  (1 / (1 - gpeboClippedWeight μ w t)) • (e_hat t - gpeboClippedWeight μ w t • e_hat t₀)

theorem initErrorEstFT_def {n : ℕ} (μ t₀ : ℝ) (w : ℝ → ℝ) (e_hat : ℝ → Fin n → ℝ) :
    initErrorEstFT μ t₀ w e_hat =
      fun t ↦ (1 / (1 - gpeboClippedWeight μ w t)) •
        (e_hat t - gpeboClippedWeight μ w t • e_hat t₀) := rfl

@[simp, grind =]
theorem initErrorEstFT_apply {n : ℕ} (μ t₀ : ℝ) (w : ℝ → ℝ) (e_hat : ℝ → Fin n → ℝ) (t : ℝ) :
    initErrorEstFT μ t₀ w e_hat t =
      (1 / (1 - gpeboClippedWeight μ w t)) •
        (e_hat t - gpeboClippedWeight μ w t • e_hat t₀) := rfl

/-- FCT-GPEBO state vector estimate `\hat{x}(t) = \xi(t) + \Phi_A(t) \hat{e}_{FT}(t)`. -/
@[expose] def stateEstFT {n : ℕ} (ξ : ℝ → Fin n → ℝ) (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (μ t₀ : ℝ) (w : ℝ → ℝ) (e_hat : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  ξ t + Matrix.mulVec (Φ_A t) (initErrorEstFT μ t₀ w e_hat t)

theorem stateEstFT_def {n : ℕ} (ξ : ℝ → Fin n → ℝ) (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (μ t₀ : ℝ) (w : ℝ → ℝ) (e_hat : ℝ → Fin n → ℝ) :
    stateEstFT ξ Φ_A μ t₀ w e_hat =
      fun t ↦ ξ t + Matrix.mulVec (Φ_A t) (initErrorEstFT μ t₀ w e_hat t) := rfl

@[simp, grind =]
theorem stateEstFT_apply {n : ℕ} (ξ : ℝ → Fin n → ℝ) (Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (μ t₀ : ℝ) (w : ℝ → ℝ) (e_hat : ℝ → Fin n → ℝ) (t : ℝ) :
    stateEstFT ξ Φ_A μ t₀ w e_hat t =
      ξ t + Matrix.mulVec (Φ_A t) (initErrorEstFT μ t₀ w e_hat t) := rfl

/-- Repaired state estimation error ODE on `Set.Ici 0` under certainty equivalence
`\hat{\theta}_i(t) = \theta_i(t)` and Assumption 4 (`f(x, u) = A(y, u) x + u • B(y, u)`):
`e(t) = x(t) - \xi(t)` satisfies `\dot{e}(t) = \mathcal{A}_{cl}(t) e(t)` (repairing line 527). -/
theorem hasDerivWithinAt_error_of_plant {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ θ_hat : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y ξ : ℝ → Fin n → ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (haff : IsAffineInStateForm A B f y u x (Ici 0))
    (hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hθ_eq : ∀ i : Fin n, θ_hat i t = θ i t) :
    HasDerivWithinAt (fun τ ↦ x τ - ξ τ)
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (x t - ξ t)) (Ici 0) t := by
  have hx := hasDerivWithinAt_plant_of_isAffineInStateForm hsol haff ht
  refine (hx.sub (hξ t ht)).congr_deriv ?_
  have hθ_mat : gpeboClosedLoopMat A Q θ_hat y u t = gpeboClosedLoopMat A Q θ y u t := by
    simp only [gpeboClosedLoopMat_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hθ_eq i]
  rw [hθ_mat, Matrix.mulVec_sub, gpeboClosedLoopMat_apply, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.sum_mulVec, Matrix.sum_mulVec]
  have hθ_sum : ∀ z : Fin n → ℝ,
      ∑ i : Fin n, (θ i t • Q i) *ᵥ z = ∑ i : Fin n, θ i t • (Q i *ᵥ z) := fun z ↦
    Finset.sum_congr rfl fun i _ ↦ Matrix.smul_mulVec (θ i t) (Q i) z
  rw [hθ_sum (x t), hθ_sum (ξ t)]
  module

private lemma hasDerivWithinAt_matrix_mulVec_const_vec {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {M' : Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ Matrix.mulVec (M τ) (v τ))
      (Matrix.mulVec M' (v t) + Matrix.mulVec (M t) v') s t := by
  have hMc : ∀ r c, HasDerivWithinAt (fun τ ↦ M τ r c) (M' r c) s t := fun r c ↦
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hM r) c
  have hvc : ∀ c, HasDerivWithinAt (fun τ ↦ v τ c) (v' c) s t := hasDerivWithinAt_pi.mp hv
  refine hasDerivWithinAt_pi.mpr fun r ↦ ?_
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ c : Fin n, M τ r c * v τ c)
      (∑ c : Fin n, (M' r c * v t c + M t r c * v' c)) s t :=
    HasDerivWithinAt.fun_sum fun c _ ↦ (hMc r c).mul (hvc c)
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rwa [Finset.sum_add_distrib] at hsum

/-- Uniqueness of the GPEBO error representation `e(t) = \Phi_A(t) e(0)` on `Set.Ici 0`: if `M :
ℝ → Matrix (Fin n) (Fin n) ℝ` is continuous on `Set.Ici 0`, `Φ_A` solves
`\dot{\Phi}_A = M \Phi_A` with `\Phi_A(0) = 1`, and `e` solves `\dot{e} = M e` on `Set.Ici 0`,
then `e t = \Phi_A t *ᵥ e 0` for all `t ∈ Set.Ici 0`. -/
theorem eq_fundMat_mulVec_of_error {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {e : ℝ → Fin n → ℝ} (hM : ContinuousOn M (Ici 0))
    (hΦ0 : Φ_A 0 = 1) (hΦ : ∀ t ∈ Ici 0, HasDerivWithinAt Φ_A (M t * Φ_A t) (Ici 0) t)
    (he : ∀ t ∈ Ici 0, HasDerivWithinAt e (Matrix.mulVec (M t) (e t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    e t = Matrix.mulVec (Φ_A t) (e 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · ext i
    exact i.elim0
  let M' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ M (max 0 τ)
  have hM'_cont : Continuous M' :=
    hM.comp_continuous (continuous_const.max continuous_id) fun τ ↦ le_max_left 0 τ
  let w : ℝ → Fin n → ℝ := fun τ ↦ e τ - Matrix.mulVec (Φ_A τ) (e 0)
  have hw : ∀ τ ∈ Ici 0, HasDerivWithinAt w (Matrix.mulVec (M' τ) (w τ)) (Ici 0) τ := by
    intro τ hτ
    have hM'_eq : M' τ = M τ := by simp [M', max_eq_right (mem_Ici.mp hτ)]
    have hΦe : HasDerivWithinAt (fun s ↦ Matrix.mulVec (Φ_A s) (e 0))
        (Matrix.mulVec (M τ * Φ_A τ) (e 0)) (Ici 0) τ := by
      have hconst : HasDerivWithinAt (fun _ : ℝ ↦ e 0) 0 (Ici 0) τ :=
        hasDerivWithinAt_const τ (Ici 0) (e 0)
      simpa only [Matrix.mulVec_zero, add_zero] using
        hasDerivWithinAt_matrix_mulVec_const_vec (hΦ τ hτ) hconst
    refine ((he τ hτ).sub hΦe).congr_deriv ?_
    dsimp [w]
    rw [hM'_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ TauCeti.linearPropagator M' 0 τ
  have hP_deriv : ∀ τ : ℝ, HasDerivAt P (-(P τ * M' τ)) τ :=
    fun τ ↦ TauCeti.hasDerivAt_linearPropagator_right hM'_cont 0 τ
  let z : ℝ → Fin n → ℝ := fun τ ↦ Matrix.mulVec (P τ) (w τ)
  have hz_zero_deriv : ∀ τ ∈ Ici 0, HasDerivWithinAt z 0 (Ici 0) τ := fun τ hτ ↦ by
    have hd := hasDerivWithinAt_matrix_mulVec_const_vec (hP_deriv τ).hasDerivWithinAt (hw τ hτ)
    refine hd.congr_deriv ?_
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    module
  have hz_const : z t = z 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun τ hτ ↦ (hz_zero_deriv τ hτ).differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [(hz_zero_deriv τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 τ hτ)]
      simp)
    ht self_mem_Ici
  have hz0 : z 0 = 0 := by
    simp [z, P, w, hΦ0]
  have hzt : Matrix.mulVec (P t) (w t) = 0 := hz_const.trans hz0
  have hw_zero : w t = 0 := by
    calc
      w t = Matrix.mulVec (TauCeti.linearPropagator M' t 0 * P t) (w t) := by
        dsimp [P]
        rw [TauCeti.linearPropagator_mul_swap hM'_cont t 0, Matrix.one_mulVec]
      _ = Matrix.mulVec (TauCeti.linearPropagator M' t 0) (Matrix.mulVec (P t) (w t)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzt, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hw_zero

/-- Delayed algebraic regression identity:
for `t \ge d`, under Assumption 1 (`y(t) = x(t - d)`), `g(t) = x(t - d) - \xi(t - d)`, and
`e(t) = \Phi_A(t) e(0)` on `Set.Ici 0`, we have
`g(t) = \Phi_A(t - d) e(0)` and `\mathcal{R}(t) = \mathcal{P}(t) • e(0)`. -/
theorem gpeboAdjugate_eq_det_smul_initialError {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    {x y ξ : ℝ → Fin n → ℝ} {Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (herr : ∀ s ∈ Ici 0, x s - ξ s = Matrix.mulVec (Φ_A s) (x 0 - ξ 0))
    {t : ℝ} (ht : d ≤ t) :
    gpeboErrorSignal y ξ d t = Matrix.mulVec (Φ_A (t - d)) (x 0 - ξ 0) ∧
    gpeboAdjugate Φ_A y ξ d t = gpeboDet Φ_A d t • (x 0 - ξ 0) := by
  have hsub_mem : t - d ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
  have hy_eq : y t = x (t - d) := output_eq_of_isDelayedPlantSolOn hsol hC ht
  have hg : gpeboErrorSignal y ξ d t = Matrix.mulVec (Φ_A (t - d)) (x 0 - ξ 0) := by
    rw [gpeboErrorSignal_apply, hy_eq, herr (t - d) hsub_mem]
  refine ⟨hg, ?_⟩
  rw [gpeboAdjugate_apply, hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, gpeboDet_apply]

end GPEBOAlgebra

/-! ### 2. Causal FCT-GPEBO State Observer and Finite-Time Exact Recovery -/

section FCTGPEBO

private lemma closed_form_damping_weight {γ P : ℝ → ℝ} {t₀ : ℝ}
    {w : ℝ → ℝ} (hw0 : w t₀ = 1) (hc_cont : ContinuousOn (fun τ ↦ γ τ * P τ ^ 2) (Ici t₀))
    (hw : ∀ t ∈ Ici t₀, HasDerivWithinAt w (-(γ t * P t ^ 2) * w t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    w t = Real.exp (-∫ τ in t₀..t, γ τ * P τ ^ 2) := by
  have hw_smul : ∀ s ∈ Ici t₀,
      HasDerivWithinAt w ((-(γ s * P s ^ 2)) • w s) (Ici t₀) s := fun s hs ↦ by
    simpa only [smul_eq_mul] using hw s hs
  have hsol := eq_exp_neg_integral_smul_of_damped_hom hc_cont hw_smul ht
  simpa only [hw0, smul_eq_mul, mul_one] using hsol

/-- Unconditional algebraic identity for the gradient estimator `\dot{\hat{e}}` and damping weight
`\dot{w}` on `Set.Ici t₀` when `\mathcal{R}(t) = \mathcal{P}(t) • e_0`:
`w(t) = \exp(-\gamma_3 \int_{t_0}^t \mathcal{P}(\tau)^2 d\tau)` and
`\hat{e}(t) - w(t) \hat{e}(t_0) = (1 - w(t)) e_0`, so whenever `w(t) \le 1 - \mu < 1`,
`initErrorEstFT \mu t₀ w e_hat t = e_0`. -/
theorem initErrorEstFT_eq_of_weight_le {n : ℕ} {P : ℝ → ℝ} {w : ℝ → ℝ}
    {e_hat : ℝ → Fin n → ℝ} {e₀ : Fin n → ℝ} {γ₃ μ t₀ : ℝ}
    (hμ0 : 0 < μ) (hP : ContinuousOn P (Ici t₀))
    (hw0 : w t₀ = 1)
    (hw : ∀ t ∈ Ici t₀, HasDerivWithinAt w (-γ₃ * (P t) ^ 2 * w t) (Ici t₀) t)
    (he_hat : ∀ t ∈ Ici t₀,
      HasDerivWithinAt e_hat (-γ₃ • P t • (P t • e_hat t - P t • e₀)) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) (hw_le : w t ≤ 1 - μ) :
    w t = Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2) ∧
    gpeboClippedWeight μ w t = w t ∧
    initErrorEstFT μ t₀ w e_hat t = e₀ := by
  have hc_cont : ContinuousOn (fun τ ↦ γ₃ * (P τ) ^ 2) (Ici t₀) :=
    continuousOn_const.mul (hP.pow 2)
  have hw_eq : w t = Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2) := by
    have h := closed_form_damping_weight hw0 hc_cont
      (fun s hs ↦ by simpa only [neg_mul, mul_assoc] using hw s hs) ht
    simpa only [intervalIntegral.integral_const_mul, neg_mul] using h
  let z : ℝ → Fin n → ℝ := fun τ ↦ e_hat τ - e₀
  have hz_ode : ∀ τ ∈ Ici t₀, HasDerivWithinAt z (-(γ₃ * (P τ) ^ 2) • z τ) (Ici t₀) τ :=
    fun τ hτ ↦ by
      refine ((he_hat τ hτ).sub_const e₀).congr_deriv ?_
      dsimp [z]
      module
  have hz_eq : e_hat t - e₀ = Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2) • (e_hat t₀ - e₀) := by
    have h := eq_exp_neg_integral_smul_of_damped_hom hc_cont hz_ode ht
    simpa only [z, intervalIntegral.integral_const_mul, neg_mul] using h
  have hz_eq_w : e_hat t - e₀ = w t • (e_hat t₀ - e₀) := by
    simpa only [← hw_eq] using hz_eq
  have hwc : gpeboClippedWeight μ w t = w t := min_eq_left hw_le
  have hden_pos : 0 < 1 - w t := by linarith
  have hden_ne : 1 - w t ≠ 0 := hden_pos.ne'
  have h_est : e_hat t - w t • e_hat t₀ = (1 - w t) • e₀ := by
    calc
      e_hat t - w t • e_hat t₀ = (e₀ + (e_hat t - e₀)) - w t • e_hat t₀ := by abel
      _ = (e₀ + w t • (e_hat t₀ - e₀)) - w t • e_hat t₀ := by rw [hz_eq_w]
      _ = (1 - w t) • e₀ := by module
  refine ⟨hw_eq, hwc, ?_⟩
  rw [initErrorEstFT_apply, hwc, h_est, smul_smul, one_div_mul_cancel hden_ne, one_smul]

/-- **Section 3.4 Finite-Time Exact Recovery Theorem**:
given a solution of the delayed plant on `Set.Ici 0` under Assumptions 1 and 4, exact parameter
estimates `\hat{\theta}_i = \theta_i` (certainty equivalence at line 525),
auxiliary system `(\xi, \Phi_A)` with `\Phi_A(0) = I_n`, causal FCT-GPEBO gradient and damping
equations initialized at `t₀ \ge d` (`w(t₀) = 1`), `0 < \mu < 1`, `\gamma_3 > 0`, if there exists
`t_c \ge t₀` such that `\int_{t_0}^{t_c} \mathcal{P}(\tau)^2 d\tau \ge -\ln(1 - \mu) / \gamma_3`,
then `w(t) \le 1 - \mu < 1` and `\hat{x}(t) = x(t)` identically for all `t \ge t_c`. -/
theorem fctGpebo_exact_recovery_of_integral_ge {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ θ_hat : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d t₀ t_c γ₃ μ : ℝ}
    {x y ξ : ℝ → Fin n → ℝ} {Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {w : ℝ → ℝ} {e_hat : ℝ → Fin n → ℝ}
    (hd : 0 ≤ d) (hdt₀ : d ≤ t₀) (ht₀c : t₀ ≤ t_c) (hγ₃ : 0 < γ₃) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (haff : IsAffineInStateForm A B f y u x (Ici 0))
    (hθ_eq : ∀ i : Fin n, ∀ t ∈ Ici 0, θ_hat i t = θ i t)
    (hM_cont : ContinuousOn (gpeboClosedLoopMat A Q θ y u) (Ici 0))
    (hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t)
    (hΦ0 : Φ_A 0 = 1)
    (hΦ : ∀ t ∈ Ici 0, HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ_hat y u t * Φ_A t) (Ici 0) t)
    (hw0 : w t₀ = 1)
    (hw : ∀ t ∈ Ici t₀, HasDerivWithinAt w (-γ₃ * (gpeboDet Φ_A d t) ^ 2 * w t) (Ici t₀) t)
    (he_hat : ∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
      (-γ₃ • gpeboDet Φ_A d t • (gpeboDet Φ_A d t • e_hat t - gpeboAdjugate Φ_A y ξ d t))
      (Ici t₀) t)
    (hint : -Real.log (1 - μ) / γ₃ ≤ ∫ τ in t₀..t_c, (gpeboDet Φ_A d τ) ^ 2) :
    ∀ t ≥ t_c,
      w t ≤ 1 - μ ∧
      gpeboClippedWeight μ w t < 1 ∧
      stateEstFT ξ Φ_A μ t₀ w e_hat t = x t := by
  have herr_ode : ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ x τ - ξ τ)
        (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (x t - ξ t)) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_error_of_plant hsol haff hξ ht (fun i ↦ hθ_eq i t ht)
  have hΦ_true : ∀ t ∈ Ici 0,
      HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ y u t * Φ_A t) (Ici 0) t := fun t ht ↦ by
    have hMat_eq : gpeboClosedLoopMat A Q θ_hat y u t = gpeboClosedLoopMat A Q θ y u t := by
      simp only [gpeboClosedLoopMat_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hθ_eq i t ht]
    simpa only [hMat_eq] using hΦ t ht
  have herr_rep : ∀ s ∈ Ici 0, x s - ξ s = Matrix.mulVec (Φ_A s) (x 0 - ξ 0) :=
    fun s hs ↦ eq_fundMat_mulVec_of_error hM_cont hΦ0 hΦ_true herr_ode hs
  have hΦ_cont_Ici0 : ContinuousOn Φ_A (Ici 0) :=
    fun t ht ↦ (hΦ_true t ht).continuousWithinAt
  have hΦ_delay_cont : ContinuousOn (fun t ↦ Φ_A (t - d)) (Ici t₀) := by
    refine hΦ_cont_Ici0.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
    change 0 ≤ t - d
    linarith [hdt₀.trans (mem_Ici.mp ht)]
  have hP_cont : ContinuousOn (gpeboDet Φ_A d) (Ici t₀) := by
    refine Continuous.comp_continuousOn ?_ hΦ_delay_cont
    exact Continuous.matrix_det continuous_id
  have he_hat_err : ∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
      (-γ₃ • gpeboDet Φ_A d t •
        (gpeboDet Φ_A d t • e_hat t - gpeboDet Φ_A d t • (x 0 - ξ 0)))
      (Ici t₀) t := fun t ht ↦ by
    have hdt : d ≤ t := hdt₀.trans ht
    have hR := (gpeboAdjugate_eq_det_smul_initialError hsol hC herr_rep hdt).2
    simpa only [hR] using he_hat t ht
  intro t htc
  have ht0 : t₀ ≤ t := ht₀c.trans htc
  have hdt : d ≤ t := hdt₀.trans ht0
  have ht_nonneg : 0 ≤ t := hd.trans hdt
  have hc_cont : ContinuousOn (fun τ ↦ γ₃ * (gpeboDet Φ_A d τ) ^ 2) (Ici t₀) :=
    continuousOn_const.mul (hP_cont.pow 2)
  have hP2_int1 : IntervalIntegrable (fun τ ↦ (gpeboDet Φ_A d τ) ^ 2) volume t₀ t_c :=
    ((hP_cont.pow 2).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))).intervalIntegrable_of_Icc ht₀c
  have hP2_int2 : IntervalIntegrable (fun τ ↦ (gpeboDet Φ_A d τ) ^ 2) volume t_c t :=
    ((hP_cont.pow 2).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀c))).intervalIntegrable_of_Icc htc
  have hrem_nn : 0 ≤ ∫ τ in t_c..t, (gpeboDet Φ_A d τ) ^ 2 :=
    intervalIntegral.integral_nonneg htc fun τ _ ↦ sq_nonneg _
  have hint_t : -Real.log (1 - μ) / γ₃ ≤ ∫ τ in t₀..t, (gpeboDet Φ_A d τ) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hP2_int1 hP2_int2]
    linarith
  have hw_formula : w t = Real.exp (-γ₃ * ∫ τ in t₀..t, (gpeboDet Φ_A d τ) ^ 2) := by
    have h := closed_form_damping_weight hw0 hc_cont
      (fun s hs ↦ by simpa only [neg_mul, mul_assoc] using hw s hs) ht0
    simpa only [intervalIntegral.integral_const_mul, neg_mul] using h
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have hw_le : w t ≤ 1 - μ := by
    have hmul : Real.log (1 - μ) ≥ -γ₃ * ∫ τ in t₀..t, (gpeboDet Φ_A d τ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hint_t hγ₃.le
      rw [mul_div_cancel₀ _ hγ₃.ne'] at h1
      linarith
    rw [hw_formula, ← Real.exp_log h1μ_pos]
    exact Real.exp_le_exp.mpr hmul
  obtain ⟨_, hwc, he_init⟩ :=
    initErrorEstFT_eq_of_weight_le hμ0 hP_cont hw0 hw he_hat_err ht0 hw_le
  refine ⟨hw_le, by linarith, ?_⟩
  rw [stateEstFT_apply, he_init, ← herr_rep t ht_nonneg]
  abel

/-- **Finite-time recovery under persistent excitation of `\mathcal{P}^2`**:
if `t ↦ (\mathcal{P}(t))^2` is persistently exciting on `Set.Ici t₀` (`t₀ \ge d`), then the
integral condition holds at explicit finite time
`t_c = t₀ + (⌈(-ln(1 - \mu) / \gamma_3) / \alpha⌉₊ + 1) * T` (or any `t_c \ge t₀ + ...`), yielding
exact state recovery `\hat{x}(t) = x(t)` for all `t \ge t_c`. -/
theorem fctGpebo_finite_time_recovery_of_pe {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ θ_hat : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d t₀ T α γ₃ μ : ℝ}
    {x y ξ : ℝ → Fin n → ℝ} {Φ_A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {w : ℝ → ℝ} {e_hat : ℝ → Fin n → ℝ}
    (hd : 0 ≤ d) (hdt₀ : d ≤ t₀) (hγ₃ : 0 < γ₃) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (haff : IsAffineInStateForm A B f y u x (Ici 0))
    (hθ_eq : ∀ i : Fin n, ∀ t ∈ Ici 0, θ_hat i t = θ i t)
    (hM_cont : ContinuousOn (gpeboClosedLoopMat A Q θ y u) (Ici 0))
    (hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t)
    (hΦ0 : Φ_A 0 = 1)
    (hΦ : ∀ t ∈ Ici 0, HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ_hat y u t * Φ_A t) (Ici 0) t)
    (hw0 : w t₀ = 1)
    (hw : ∀ t ∈ Ici t₀, HasDerivWithinAt w (-γ₃ * (gpeboDet Φ_A d t) ^ 2 * w t) (Ici t₀) t)
    (he_hat : ∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
      (-γ₃ • gpeboDet Φ_A d t • (gpeboDet Φ_A d t • e_hat t - gpeboAdjugate Φ_A y ξ d t))
      (Ici t₀) t)
    (hpe : IsPersistentlyExcitingOn (fun t ↦ (gpeboDet Φ_A d t) ^ 2) t₀ T α) :
    ∃ t_c > t₀, ∀ t ≥ t_c,
      w t ≤ 1 - μ ∧
      gpeboClippedWeight μ w t < 1 ∧
      stateEstFT ξ Φ_A μ t₀ w e_hat t = x t := by
  have hT : 0 < T := hpe.1
  have hα : 0 < α := hpe.2.1
  set target : ℝ := -Real.log (1 - μ) / γ₃
  have htarget_pos : 0 < target := by
    have hlog_neg : Real.log (1 - μ) < 0 := Real.log_neg (sub_pos.mpr hμ1) (by linarith)
    exact div_pos (neg_pos.mpr hlog_neg) hγ₃
  set N : ℕ := Nat.ceil (target / α) + 1
  have hN_ge : target / α ≤ (N : ℝ) - 1 := by
    have h := Nat.le_ceil (target / α)
    push_cast [N]
    linarith
  set t_c : ℝ := t₀ + (N : ℝ) * T
  have ht_c_gt : t₀ < t_c := by
    have hN_pos : (0 : ℝ) < N := by positivity
    linarith [mul_pos hN_pos hT]
  have hint_ge : target ≤ ∫ τ in t₀..t_c, (gpeboDet Φ_A d τ) ^ 2 := by
    have hpe_lb := integral_ge_of_isPersistentlyExcitingOn hpe le_rfl ht_c_gt.le
    have hlin : target ≤ (α / T) * (t_c - t₀) - α := by
      have hsub : t_c - t₀ = (N : ℝ) * T := by dsimp [t_c]; ring
      rw [hsub]
      calc
        target = α * (target / α) := by field_simp [hα.ne']
        _ ≤ α * ((N : ℝ) - 1) := mul_le_mul_of_nonneg_left hN_ge hα.le
        _ = (α / T) * ((N : ℝ) * T) - α := by field_simp [hT.ne']
    exact hlin.trans hpe_lb
  exact ⟨t_c, ht_c_gt, fctGpebo_exact_recovery_of_integral_ge hd hdt₀ ht_c_gt.le hγ₃ hμ0 hμ1 hsol
    hC haff hθ_eq hM_cont hξ hΦ0 hΦ hw0 hw he_hat hint_ge⟩

end FCTGPEBO

/-! ### 3. Section 4 Simulation Model and Intended-Domain Non-Vacuity Witness -/

section Section4Simulation

/-- Section 4 state matrix `A(y(t), u(t))`:
`[[0, 0.1 - 0.1 sin t], [-1, -1 + 0.5 cos(2t)]]` (`ifacconf.tex` lines 563–566). -/
@[expose] def simA (_y : Fin 2 → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c : Fin 2 ↦
    if r = 0 then if c = 0 then 0 else (1 / 10 : ℝ) - (1 / 10 : ℝ) * Real.sin t
    else if c = 0 then -1 else -1 + (1 / 2 : ℝ) * Real.cos (2 * t)

@[simp, grind =]
theorem simA_apply (y : Fin 2 → ℝ) (t : ℝ) (r c : Fin 2) :
    simA y t r c =
      if r = 0 then if c = 0 then 0 else (1 / 10 : ℝ) - (1 / 10 : ℝ) * Real.sin t
      else if c = 0 then -1 else -1 + (1 / 2 : ℝ) * Real.cos (2 * t) := rfl

/-- Section 4 input vector `B = [-1, 4]^T` (`ifacconf.tex` lines 567–569). -/
@[expose] def simB (_y : Fin 2 → ℝ) (_u : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -1 else 4

@[simp, grind =]
theorem simB_apply (y : Fin 2 → ℝ) (u : ℝ) (i : Fin 2) :
    simB y u i = if i = 0 then -1 else 4 := rfl

/-- Section 4 control input `u(t) = 2 sin t` (`ifacconf.tex` line 570). -/
@[expose] def simU (t : ℝ) : ℝ :=
  2 * Real.sin t

@[simp, grind =]
theorem simU_apply (t : ℝ) : simU t = 2 * Real.sin t := rfl

/-- Section 4 state matrix `A(y, u)` expressed directly as a function of the control input
`u = 2 sin t` (`sin t = u / 2`, `cos(2t) = 1 - u^2 / 2`) so `IsDelayedPlantSolOn` uses `simU`. -/
@[expose] def simAOfInput (_y : Fin 2 → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c : Fin 2 ↦
    if r = 0 then if c = 0 then 0 else (1 / 10 : ℝ) - (1 / 20 : ℝ) * u
    else if c = 0 then -1 else -1 + (1 / 2 : ℝ) * (1 - u ^ 2 / 2)

@[simp, grind =]
theorem simAOfInput_apply (y : Fin 2 → ℝ) (u : ℝ) (r c : Fin 2) :
    simAOfInput y u r c =
      if r = 0 then if c = 0 then 0 else (1 / 10 : ℝ) - (1 / 20 : ℝ) * u
      else if c = 0 then -1 else -1 + (1 / 2 : ℝ) * (1 - u ^ 2 / 2) := rfl

theorem simAOfInput_simU (y : Fin 2 → ℝ) (t : ℝ) :
    simAOfInput y (simU t) = simA y t := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [simAOfInput_apply, simA_apply, simU_apply, Real.cos_two_mul_eq_one_sub] <;> ring

/-- Section 4 projection matrices `Q_1 = diag(1, 0)` and `Q_2 = diag(0, 1)`
(`ifacconf.tex` lines 575–582). -/
@[expose] def simQ (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c : Fin 2 ↦ if r = i ∧ c = i then 1 else 0

@[simp, grind =]
theorem simQ_apply (i r c : Fin 2) :
    simQ i r c = if r = i ∧ c = i then 1 else 0 := rfl

/-- Section 4 unknown parameter frequencies `\omega_1 = \omega_2 = 5` (`ifacconf.tex` line 582). -/
@[expose] def simOmega (_i : Fin 2) : ℝ := 5

@[simp, grind =]
theorem simOmega_apply (i : Fin 2) : simOmega i = 5 := rfl

/-- Section 4 unknown sinusoidal parameters `\theta_1(t) = 0.3 \sin(5t) + 3 \cos(5t)` and
`\theta_2(t) = 0.2 \sin(5t) + 2 \cos(5t)` matching `\theta_1(0) = 3, \dot{\theta}_1(0) = 1.5,
\theta_2(0) = 2, \dot{\theta}_2(0) = 1` (`ifacconf.tex` line 587). -/
@[expose] def simTheta (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then (3 / 10 : ℝ) * Real.sin (5 * t) + 3 * Real.cos (5 * t)
  else (1 / 5 : ℝ) * Real.sin (5 * t) + 2 * Real.cos (5 * t)

@[simp, grind =]
theorem simTheta_apply (i : Fin 2) (t : ℝ) :
    simTheta i t =
      if i = 0 then (3 / 10 : ℝ) * Real.sin (5 * t) + 3 * Real.cos (5 * t)
      else (1 / 5 : ℝ) * Real.sin (5 * t) + 2 * Real.cos (5 * t) := rfl

/-- Section 4 initial state `x(0) = [-5, 5]^T` (`ifacconf.tex` lines 583–586). -/
@[expose] def simInit (i : Fin 2) : ℝ :=
  if i = 0 then -5 else 5

@[simp, grind =]
theorem simInit_apply (i : Fin 2) : simInit i = if i = 0 then -5 else 5 := rfl

/-- Section 4 matrices `simQ` satisfy Assumption 2 with `k = 1`. -/
theorem simQ_isOrthogonalScaledProjFamily : IsOrthogonalScaledProjFamily 1 simQ := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext r c
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp_all [simQ, Matrix.mul_apply]
  · ext r c
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [simQ]
  · ext r c
    fin_cases i <;> fin_cases r <;> fin_cases c <;>
      simp [simQ, Matrix.mul_apply]

/-- Section 4 parameters `simTheta` satisfy `IsHarmonicParam simOmega simTheta` as well as the
exact initial values and derivatives `\theta_1(0) = 3`, `\dot{\theta}_1(0) = 1.5`,
`\theta_2(0) = 2`, `\dot{\theta}_2(0) = 1`. -/
theorem simTheta_isHarmonicParam :
    IsHarmonicParam simOmega simTheta ∧
    simTheta 0 0 = 3 ∧ deriv (simTheta 0) 0 = 3 / 2 ∧
    simTheta 1 0 = 2 ∧ deriv (simTheta 1) 0 = 1 := by
  have hθ : IsHarmonicParam simOmega simTheta := by
    rw [isHarmonicParam_iff_exists_sin_cos]
    intro i
    fin_cases i
    · refine ⟨by norm_num [simOmega], 3 / 10, 3, fun t ↦ by simp [simTheta, simOmega]⟩
    · refine ⟨by norm_num [simOmega], 1 / 5, 2, fun t ↦ by simp [simTheta, simOmega]⟩
  have hd0 : HasDerivAt (simTheta 0) (3 / 2 : ℝ) 0 := by
    have hfun : simTheta 0 = fun t ↦ (3 / 10 : ℝ) * Real.sin (5 * t) + 3 * Real.cos (5 * t) := by
      funext t; simp [simTheta]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ (5 : ℝ) * s) 5 0 := by
      simpa using (hasDerivAt_id 0).const_mul (5 : ℝ)
    have hs := ((Real.hasDerivAt_sin (5 * 0)).comp 0 hlin).const_mul (3 / 10 : ℝ)
    have hc := ((Real.hasDerivAt_cos (5 * 0)).comp 0 hlin).const_mul (3 : ℝ)
    refine (hs.add hc).congr_deriv ?_
    norm_num
  have hd1 : HasDerivAt (simTheta 1) (1 : ℝ) 0 := by
    have hfun : simTheta 1 = fun t ↦ (1 / 5 : ℝ) * Real.sin (5 * t) + 2 * Real.cos (5 * t) := by
      funext t; simp [simTheta]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ (5 : ℝ) * s) 5 0 := by
      simpa using (hasDerivAt_id 0).const_mul (5 : ℝ)
    have hs := ((Real.hasDerivAt_sin (5 * 0)).comp 0 hlin).const_mul (1 / 5 : ℝ)
    have hc := ((Real.hasDerivAt_cos (5 * 0)).comp 0 hlin).const_mul (2 : ℝ)
    refine (hs.add hc).congr_deriv ?_
    norm_num
  refine ⟨hθ, ?_, hd0.deriv, ?_, hd1.deriv⟩ <;> simp [simTheta]

private lemma continuous_fin2_matrix {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : Continuous fun t ↦ M t 0 0) (h01 : Continuous fun t ↦ M t 0 1)
    (h10 : Continuous fun t ↦ M t 1 0) (h11 : Continuous fun t ↦ M t 1 1) : Continuous M := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  fin_cases r <;> fin_cases c <;> [exact h00; exact h01; exact h10; exact h11]

private lemma continuousOn_fin2_matrix {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℝ}
    (h00 : ContinuousOn (fun t ↦ M t 0 0) s) (h01 : ContinuousOn (fun t ↦ M t 0 1) s)
    (h10 : ContinuousOn (fun t ↦ M t 1 0) s) (h11 : ContinuousOn (fun t ↦ M t 1 1) s) :
    ContinuousOn M s := by
  refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
  fin_cases r <;> fin_cases c <;> [exact h00; exact h01; exact h10; exact h11]

private lemma continuous_sim_matrix_clm :
    Continuous (fun t : ℝ ↦
      (Matrix.toLin' (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i) :
        (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ).toContinuousLinearMap) := by
  let φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLin' (R := ℝ) (m := Fin 2) (n := Fin 2)).toLinearMap
  refine φ.continuous_of_finiteDimensional.comp (continuous_fin2_matrix ?_ ?_ ?_ ?_)
  · rw [show (fun t : ℝ ↦ (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i) 0 0) =
      fun t ↦ (3 / 10 : ℝ) * Real.sin (5 * t) + 3 * Real.cos (5 * t) from
      funext fun t ↦ by simp [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two]]; fun_prop
  · rw [show (fun t : ℝ ↦ (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i) 0 1) =
      fun t ↦ (1 / 10 : ℝ) - (1 / 10 : ℝ) * Real.sin t from
      funext fun t ↦ by simp [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two]]; fun_prop
  · rw [show (fun t : ℝ ↦ (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i) 1 0) =
      fun _ ↦ (-1 : ℝ) from
      funext fun t ↦ by simp [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two]]; fun_prop
  · rw [show (fun t : ℝ ↦ (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i) 1 1) =
      fun t ↦ -1 + (1 / 2 : ℝ) * Real.cos (2 * t) +
        ((1 / 5 : ℝ) * Real.sin (5 * t) + 2 * Real.cos (5 * t)) from
      funext fun t ↦ by simp [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two]]; fun_prop

/-- Global existence and uniqueness of the Section 4 closed-loop state trajectory `x` starting
from `x(0) = [-5, 5]^T`, yielding a unique global ODE solution and delayed plant solution on
`Set.Ici 0` with delay `d = 2` and Assumption 1 (`C = I_2`) (`ifacconf.tex` lines 558–588). -/
theorem sim_existsUnique_plant_traj :
    ∃! x : ℝ → Fin 2 → ℝ,
      x 0 = simInit ∧
      (∀ t : ℝ, HasDerivAt x
        (simA (x (t - 2)) t *ᵥ x t + simU t • simB (x (t - 2)) (simU t) +
          ∑ i : Fin 2, simTheta i t • (simQ i *ᵥ x t)) t) ∧
      IsDelayedPlantSolOn 2
        (fun xv uval ↦ simAOfInput xv uval *ᵥ xv + uval • simB xv uval)
        simU simQ simTheta (fun _ ↦ 1) 2 x (fun t ↦ x (t - 2)) (Ici 0) := by
  let M : ℝ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun t ↦
    (Matrix.toLin' (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i)).toContinuousLinearMap
  have hM : Continuous M := continuous_sim_matrix_clm
  let g : ℝ → Fin 2 → ℝ := fun t ↦ simU t • simB simInit (simU t)
  have hg : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun t ↦ g t 0
      rw [show (fun t : ℝ ↦ g t 0) = fun t ↦ -(2 * Real.sin t) from
        funext fun t ↦ by simp [g, simU, simB]]; fun_prop
    · change Continuous fun t ↦ g t 1
      rw [show (fun t : ℝ ↦ g t 1) = fun t ↦ (2 * Real.sin t) * 4 from
        funext fun t ↦ by simp [g, simU, simB]]; fun_prop
  have hrhs : ∀ (z : ℝ → Fin 2 → ℝ) (t : ℝ),
      M t (z t) + g t =
        simA (z (t - 2)) t *ᵥ z t + simU t • simB (z (t - 2)) (simU t) +
          ∑ i : Fin 2, simTheta i t • (simQ i *ᵥ z t) := fun z t ↦ by
    have hMatEq : simA (z (t - 2)) t = simA simInit t := Matrix.ext fun _ _ ↦ rfl
    have hBeq : simB (z (t - 2)) (simU t) = simB simInit (simU t) := rfl
    have hsum : ∑ i : Fin 2, (simTheta i t • simQ i) *ᵥ z t =
        ∑ i : Fin 2, simTheta i t • (simQ i *ᵥ z t) :=
      Finset.sum_congr rfl fun i _ ↦ Matrix.smul_mulVec (simTheta i t) (simQ i) (z t)
    dsimp [M, g]
    change (Matrix.toLin' (simA simInit t + ∑ i : Fin 2, simTheta i t • simQ i) (z t)) +
        simU t • simB simInit (simU t) =
      simA (z (t - 2)) t *ᵥ z t + simU t • simB (z (t - 2)) (simU t) +
        ∑ i : Fin 2, simTheta i t • (simQ i *ᵥ z t)
    rw [Matrix.toLin'_apply, Matrix.add_mulVec, hMatEq, hBeq, Matrix.sum_mulVec, hsum]
    abel
  obtain ⟨x, ⟨hx0, hxd⟩, hx_uniq⟩ := TauCeti.existsUnique_hasDerivAt_clm_add hM hg 0 simInit
  have hx_eq : ∀ t : ℝ, HasDerivAt x
      (simA (x (t - 2)) t *ᵥ x t + simU t • simB (x (t - 2)) (simU t) +
        ∑ i : Fin 2, simTheta i t • (simQ i *ᵥ x t)) t := fun t ↦ by
    simpa only [hrhs x t] using hxd t
  refine ⟨x, ⟨hx0, hx_eq, ?_⟩, ?_⟩
  · refine ⟨fun t _ ↦ ?_, fun t _ ↦ by simp⟩
    simpa only [simAOfInput_simU, show simA (x t) t = simA (x (t - 2)) t from rfl,
      show simB (x t) (simU t) = simB (x (t - 2)) (simU t) from rfl] using
      (hx_eq t).hasDerivWithinAt
  · intro z ⟨hz0, hzd, _⟩
    refine hx_uniq z ⟨hz0, fun t ↦ ?_⟩
    simpa only [← hrhs z t] using hzd t

private lemma simQ_isQuadFormPositive_of_exp {y : ℝ → Fin 2 → ℝ} {J : Set ℝ}
    (hy : ∀ i : Fin 2, ∀ t : ℝ, 0 < y t i) :
    IsQuadFormPositiveOn simQ y J := fun i t _ ↦ by
  have h0 := hy 0 t; have h1 := hy 1 t
  fin_cases i
  · change 0 < dotProduct (y t) (Matrix.mulVec (simQ 0) (y t))
    simpa [simQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.ne'
  · change 0 < dotProduct (y t) (Matrix.mulVec (simQ 1) (y t))
    simpa [simQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.ne'

private lemma hasDerivWithinAt_zero_gpebo_xi {n : ℕ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    {θ_hat : Fin n → ℝ → ℝ} {y : ℝ → Fin n → ℝ} :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun (_ : ℝ) (_ : Fin n) ↦ (0 : ℝ))
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y (fun _ ↦ 0) t) (0 : Fin n → ℝ) +
        (0 : ℝ) • B (y t) 0) (Ici 0) t := fun t _ ↦ by
  refine (hasDerivWithinAt_const t (Ici 0) (0 : Fin n → ℝ)).congr_deriv ?_
  rw [Matrix.mulVec_zero, zero_smul, add_zero]

private lemma hasDerivAt_linear_mul (a t : ℝ) : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
  simpa using (hasDerivAt_id t).const_mul a

private lemma hasDerivAt_exp_cos (a c b ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s + c + b * Real.cos (ω * s)))
      (Real.exp (a * t + c + b * Real.cos (ω * t)) * (a - b * ω * Real.sin (ω * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s + c) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const c
  have hcos : HasDerivAt (fun s : ℝ ↦ b * Real.cos (ω * s)) (-b * ω * Real.sin (ω * t)) t :=
    (((Real.hasDerivAt_cos (ω * t)).comp t (hasDerivAt_linear_mul ω t)).const_mul b).congr_deriv
      (by ring)
  exact ((hlin.add hcos).congr_deriv (by ring)).exp

private lemma hasDerivAt_exp_sin (b ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (b * Real.sin (ω * s)))
      (Real.exp (b * Real.sin (ω * t)) * (b * ω * Real.cos (ω * t))) t := by
  exact ((((Real.hasDerivAt_sin (ω * t)).comp t
    (hasDerivAt_linear_mul ω t)).const_mul b).congr_deriv (by ring)).exp

private lemma hasDerivWithinAt_damping_exp {P : ℝ → ℝ} (γ₃ t₀ : ℝ)
    (hP_cont : Continuous P) :
    ∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ Real.exp (-γ₃ * ∫ τ in t₀..s, (P τ) ^ 2))
      (-γ₃ * (P t) ^ 2 * Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)) (Ici t₀) t := fun t _ ↦ by
  have hi := ((hP_cont.pow 2).integral_hasStrictDerivAt t₀ t).hasDerivAt.const_mul (-γ₃)
  dsimp only [Pi.pow_apply] at hi
  exact (hi.exp.hasDerivWithinAt (s := Ici t₀)).congr_deriv (by ring)

private lemma hasDerivWithinAt_eHat_exp {P : ℝ → ℝ} (γ₃ t₀ : ℝ) (e₀ : Fin 2 → ℝ)
    (hP_cont : Continuous P) :
    ∀ t ∈ Ici t₀, HasDerivWithinAt
      (fun s ↦ (1 - Real.exp (-γ₃ * ∫ τ in t₀..s, (P τ) ^ 2)) • e₀)
      (-γ₃ • P t • (P t • ((1 - Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)) • e₀) -
        P t • e₀)) (Ici t₀) t := fun t _ ↦ by
  have he_coord : ∀ c : Fin 2, HasDerivAt
      (fun s ↦ (1 - Real.exp (-γ₃ * ∫ τ in t₀..s, (P τ) ^ 2)) * e₀ c)
      (-γ₃ * (P t) ^ 2 *
        ((1 - Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)) * e₀ c - e₀ c)) t := fun c ↦ by
    have hi := ((hP_cont.pow 2).integral_hasStrictDerivAt t₀ t).hasDerivAt.const_mul (-γ₃)
    dsimp only [Pi.pow_apply] at hi
    refine (((hasDerivAt_const t (1 : ℝ)).sub hi.exp).mul_const (e₀ c)).congr_deriv ?_
    simp only [zero_sub, neg_mul]; ring
  refine (hasDerivWithinAt_pi.mpr fun c ↦ (he_coord c).hasDerivWithinAt).congr_deriv ?_
  ext c; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma hasDerivAt_exp_cos_scaled (a c b ω d : ℝ) (hω : b * ω = -d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s + c + b * Real.cos (ω * s)))
      (Real.exp (a * t + c + b * Real.cos (ω * t)) * (a + d * Real.sin (ω * t))) t := by
  refine (hasDerivAt_exp_cos a c b ω t).congr_deriv ?_
  have hbd : -(b * ω) = d := by linarith
  calc
    Real.exp (a * t + c + b * Real.cos (ω * t)) * (a - b * ω * Real.sin (ω * t))
        = Real.exp (a * t + c + b * Real.cos (ω * t)) * (a + (-(b * ω)) * Real.sin (ω * t)) := by
          ring
    _ = Real.exp (a * t + c + b * Real.cos (ω * t)) * (a + d * Real.sin (ω * t)) := by rw [hbd]

private lemma hasDerivAt_exp_sin_scaled (b ω d : ℝ) (hω : b * ω = d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (b * Real.sin (ω * s)))
      (Real.exp (b * Real.sin (ω * t)) * (d * Real.cos (ω * t))) t := by
  refine (hasDerivAt_exp_sin b ω t).congr_deriv ?_
  rw [mul_assoc, ← mul_assoc b ω, hω]

private lemma simQ_mulVec_apply (i j : Fin 2) (v : Fin 2 → ℝ) :
    (simQ i *ᵥ v) j = if i = j then v j else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]

private lemma gpeboClosedLoopMat_simQ_mul {A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {θ : Fin 2 → ℝ → ℝ} {y : ℝ → Fin 2 → ℝ} {u : ℝ → ℝ} {c : ℝ}
    (hA : ∀ t, A (y t) (u t) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ : ∀ r c : Fin 2, r ≠ c → ∀ t, Φ_A t r c = 0) (t : ℝ) (j : Fin 2) :
    (gpeboClosedLoopMat A simQ θ y u t * Φ_A t) j j = (c + θ j t) * Φ_A t j j := by
  fin_cases j
  · simp [gpeboClosedLoopMat_apply, hA, Matrix.mul_apply, Fin.sum_univ_two, hΦ 1 0 (by decide)]
  · simp [gpeboClosedLoopMat_apply, hA, Matrix.mul_apply, Fin.sum_univ_two, hΦ 0 1 (by decide)]

private lemma gpeboClosedLoopMat_simQ_mul_off {A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {θ : Fin 2 → ℝ → ℝ} {y : ℝ → Fin 2 → ℝ} {u : ℝ → ℝ} {c : ℝ}
    (hA : ∀ t, A (y t) (u t) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ : ∀ r c : Fin 2, r ≠ c → ∀ t, Φ_A t r c = 0)
    (t : ℝ) {r col : Fin 2} (hrc : r ≠ col) :
    (gpeboClosedLoopMat A simQ θ y u t * Φ_A t) r col = 0 := by
  fin_cases r <;> fin_cases col <;>
    simp_all [gpeboClosedLoopMat_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma isDelayedPlantSolOn_simQ_exp {u : ℝ → ℝ} {θ : Fin 2 → ℝ → ℝ}
    {d : ℝ} {x : ℝ → Fin 2 → ℝ} {c : ℝ}
    {f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)} (hf : ∀ xv t, f xv t = c • xv)
    (h0 : ∀ t, HasDerivAt (fun s ↦ x s 0) (x t 0 * (c + θ 0 t)) t)
    (h1 : ∀ t, HasDerivAt (fun s ↦ x s 1) (x t 1 * (c + θ 1 t)) t) :
    IsDelayedPlantSolOn 2 f u simQ θ (fun _ ↦ 1) d x (fun t ↦ x (t - d)) (Ici 0) := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ by simp⟩
  refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
  have hrhs : (f (x t) (u t) + ∑ i : Fin 2, θ i t • (simQ i *ᵥ x t)) j =
      x t j * (c + θ j t) := by
    fin_cases j <;> simp [hf, Fin.sum_univ_two, simQ_mulVec_apply] <;> ring
  rw [hrhs]
  fin_cases j
  · exact (h0 t).hasDerivWithinAt
  · exact (h1 t).hasDerivWithinAt

private lemma continuousOn_gpeboClosedLoopMat_simQ_diag
    {A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {θ : Fin 2 → ℝ → ℝ} {y : ℝ → Fin 2 → ℝ} {u : ℝ → ℝ} {c : ℝ}
    (hA : ∀ t, A (y t) (u t) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hθ0 : ContinuousOn (fun t ↦ c + θ 0 t) (Ici 0))
    (hθ1 : ContinuousOn (fun t ↦ c + θ 1 t) (Ici 0)) :
    ContinuousOn (gpeboClosedLoopMat A simQ θ y u) (Ici 0) := by
  refine continuousOn_fin2_matrix ?_ ?_ ?_ ?_
  · exact hθ0.congr fun t _ ↦ by simp [gpeboClosedLoopMat_apply, hA, Fin.sum_univ_two]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ by
      simp [gpeboClosedLoopMat_apply, hA, Fin.sum_univ_two]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ by
      simp [gpeboClosedLoopMat_apply, hA, Fin.sum_univ_two]
  · exact hθ1.congr fun t _ ↦ by simp [gpeboClosedLoopMat_apply, hA, Fin.sum_univ_two]

private lemma continuous_gpeboDet_diag_fin2 {Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (h00 : Continuous fun t ↦ Φ_A t 0 0) (h11 : Continuous fun t ↦ Φ_A t 1 1)
    (hoff : ∀ r c : Fin 2, r ≠ c → ∀ t, Φ_A t r c = 0) :
    Continuous (gpeboDet Φ_A d) := by
  have h01 : (fun t ↦ Φ_A t 0 1) = fun _ ↦ 0 := funext fun t ↦ hoff 0 1 (by decide) t
  have h10 : (fun t ↦ Φ_A t 1 0) = fun _ ↦ 0 := funext fun t ↦ hoff 1 0 (by decide) t
  have hΦ_cont : Continuous Φ_A :=
    continuous_fin2_matrix h00 (by rw [h01]; exact continuous_const)
      (by rw [h10]; exact continuous_const) h11
  exact (Continuous.matrix_det continuous_id).comp
    (hΦ_cont.comp (continuous_id.sub continuous_const))

private lemma hasDerivWithinAt_Φ_simQ_diag {A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {θ : Fin 2 → ℝ → ℝ} {y : ℝ → Fin 2 → ℝ} {u : ℝ → ℝ} {c : ℝ}
    (hA : ∀ t, A (y t) (u t) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdiag : ∀ r col : Fin 2, r ≠ col → ∀ t, Φ_A t r col = 0)
    (h0 : ∀ t, HasDerivAt (fun s ↦ Φ_A s 0 0) ((c + θ 0 t) * Φ_A t 0 0) t)
    (h1 : ∀ t, HasDerivAt (fun s ↦ Φ_A s 1 1) ((c + θ 1 t) * Φ_A t 1 1) t) :
    ∀ t ∈ Ici 0, HasDerivWithinAt Φ_A (gpeboClosedLoopMat A simQ θ y u t * Φ_A t) (Ici 0) t := by
  intro t _
  refine hasDerivWithinAt_pi.mpr fun r ↦ hasDerivWithinAt_pi.mpr fun col ↦ ?_
  fin_cases r <;> fin_cases col
  · change HasDerivWithinAt (fun s ↦ Φ_A s 0 0)
      ((gpeboClosedLoopMat A simQ θ y u t * Φ_A t) 0 0) (Ici 0) t
    rw [gpeboClosedLoopMat_simQ_mul hA hdiag t 0]; exact (h0 t).hasDerivWithinAt
  · change HasDerivWithinAt (fun s ↦ Φ_A s 0 1)
      ((gpeboClosedLoopMat A simQ θ y u t * Φ_A t) 0 1) (Ici 0) t
    rw [gpeboClosedLoopMat_simQ_mul_off hA hdiag t (by decide)]
    have hfn : (fun s ↦ Φ_A s 0 1) = fun _ ↦ 0 := funext fun s ↦ hdiag 0 1 (by decide) s
    rw [hfn]; exact hasDerivWithinAt_const t (Ici 0) 0
  · change HasDerivWithinAt (fun s ↦ Φ_A s 1 0)
      ((gpeboClosedLoopMat A simQ θ y u t * Φ_A t) 1 0) (Ici 0) t
    rw [gpeboClosedLoopMat_simQ_mul_off hA hdiag t (by decide)]
    have hfn : (fun s ↦ Φ_A s 1 0) = fun _ ↦ 0 := funext fun s ↦ hdiag 1 0 (by decide) s
    rw [hfn]; exact hasDerivWithinAt_const t (Ici 0) 0
  · change HasDerivWithinAt (fun s ↦ Φ_A s 1 1)
      ((gpeboClosedLoopMat A simQ θ y u t * Φ_A t) 1 1) (Ici 0) t
    rw [gpeboClosedLoopMat_simQ_mul hA hdiag t 1]; exact (h1 t).hasDerivWithinAt

/-- Joint intended-domain non-vacuity witness for Section 3.4 FCT-GPEBO:
there exist a genuine `2`-dimensional delayed nonlinear plant satisfying all Assumptions 1–4,
harmonic parameter dynamics (`\theta(t) = (\sin 5t, 2 \cos 3t)`), known `f(x, u) = A(y, u) x + B u`,
auxiliary dynamics `(\xi, \Phi_A)` with `\Phi_A(0) = I_2`, FCT-GPEBO estimators `(e_hat, w)`
initialized at `t₀ = d = 2` (`w(2) = 1`), and finite time `t_c > d` such that all hypotheses of
`fctGpebo_exact_recovery_of_integral_ge` hold and `\hat{x}(t) = x(t)` identically for all
`t \ge t_c`. -/
theorem exists_fctGpebo_finiteTimeRecovery_witness :
    ∃ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (θ θ_hat : Fin 2 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (d t₀ t_c γ₃ μ : ℝ)
      (x y ξ : ℝ → Fin 2 → ℝ) (Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
      (w : ℝ → ℝ) (e_hat : ℝ → Fin 2 → ℝ)
      (ω : Fin 2 → ℝ) (k : ℤ),
      0 < d ∧ d ≤ t₀ ∧ t₀ < t_c ∧ 0 < γ₃ ∧ 0 < μ ∧ μ < 1 ∧
      IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ i : Fin 2, ∀ t ∈ Ici 0, θ_hat i t = θ i t) ∧
      ContinuousOn (gpeboClosedLoopMat A Q θ y u) (Ici 0) ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt ξ
        (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
        (Ici 0) t) ∧
      Φ_A 0 = 1 ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ_hat y u t * Φ_A t) (Ici 0) t) ∧
      w t₀ = 1 ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt w (-γ₃ * (gpeboDet Φ_A d t) ^ 2 * w t) (Ici t₀) t) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
        (-γ₃ • gpeboDet Φ_A d t • (gpeboDet Φ_A d t • e_hat t - gpeboAdjugate Φ_A y ξ d t))
        (Ici t₀) t) ∧
      x 0 ≠ ξ 0 ∧
      (∀ t ≥ t_c, w t ≤ 1 - μ ∧ gpeboClippedWeight μ w t < 1 ∧
        stateEstFT ξ Φ_A μ t₀ w e_hat t = x t) := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := simQ
  let ω : Fin 2 → ℝ := ![5, 3]
  let θ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then Real.sin (5 * t) else 2 * Real.cos (3 * t)
  let θ_hat : Fin 2 → ℝ → ℝ := θ
  let u : ℝ → ℝ := fun _ ↦ 0
  let A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then Real.exp (0 * t + 0 + -(1 / 5 : ℝ) * Real.cos (5 * t))
    else Real.exp ((2 / 3 : ℝ) * Real.sin (3 * t))
  let d : ℝ := 2
  let t₀ : ℝ := 2
  let y : ℝ → Fin 2 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let ξ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun r c : Fin 2 ↦
      if r = c then
        if r = 0 then Real.exp (0 * t + 1 / 5 + -(1 / 5 : ℝ) * Real.cos (5 * t))
        else Real.exp ((2 / 3 : ℝ) * Real.sin (3 * t))
      else 0
  let γ₃ : ℝ := 1
  let μ : ℝ := 1 / 2
  let P : ℝ → ℝ := gpeboDet Φ_A d
  let w : ℝ → ℝ := fun t ↦ Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)
  let e_hat : ℝ → Fin 2 → ℝ := fun t ↦
    (1 - Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)) • (x 0 - ξ 0)
  have hdiag : ∀ r c : Fin 2, r ≠ c → ∀ s, Φ_A s r c = 0 := fun r c hrc _ ↦ by simp [Φ_A, hrc]
  have hP_cont : Continuous P := continuous_gpeboDet_diag_fin2
    (by dsimp [Φ_A]; fun_prop) (by dsimp [Φ_A]; fun_prop) hdiag
  have hP_lb : ∀ τ : ℝ, Real.exp (-(2 / 3 : ℝ)) ≤ P τ := fun τ ↦ by
    have hdet : P τ = Real.exp (0 * (τ - d) + 1 / 5 + -(1 / 5 : ℝ) * Real.cos (5 * (τ - d))) *
        Real.exp ((2 / 3 : ℝ) * Real.sin (3 * (τ - d))) := by
      simp [P, gpeboDet_apply, Φ_A, Matrix.det_fin_two]
    rw [hdet, ← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by linarith [Real.cos_le_one (5 * (τ - d)), Real.neg_one_le_sin (3 * (τ - d))])
  let t_c : ℝ := t₀ + 10
  have hsol : IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) := by
    refine isDelayedPlantSolOn_simQ_exp (c := 0) (fun _ _ ↦ by simp [f]) (fun t ↦ ?_) (fun t ↦ ?_)
    · simpa [x, θ] using hasDerivAt_exp_cos_scaled 0 0 (-(1 / 5)) 5 1 (by norm_num) t
    · simpa [x, θ] using hasDerivAt_exp_sin_scaled (2 / 3) 3 2 (by norm_num) t
  have hC : ∀ s : ℝ, C s = 1 := fun _ ↦ rfl
  have hQ : IsOrthogonalScaledProjFamily 1 Q := simQ_isOrthogonalScaledProjFamily
  have hθ : IsHarmonicParam ω θ := by
    rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; fin_cases i
    · exact ⟨by norm_num [ω], 1, 0, fun t ↦ by simp [θ, ω]⟩
    · exact ⟨by norm_num [ω], 0, 2, fun t ↦ by simp [θ, ω]⟩
  have hpos : IsQuadFormPositiveOn Q y (Ici d) :=
    simQ_isQuadFormPositive_of_exp fun i t ↦ by fin_cases i <;> simp [y, x, Real.exp_pos]
  have haff : IsAffineInStateForm A B f y u x (Ici 0) := fun t _ ↦ by simp [A, B, f]
  have hM_cont : ContinuousOn (gpeboClosedLoopMat A Q θ y u) (Ici 0) :=
    continuousOn_gpeboClosedLoopMat_simQ_diag (c := 0) (fun _ ↦ by simp [A])
      (by dsimp [θ]; fun_prop) (by dsimp [θ]; fun_prop)
  have hΦ : ∀ t ∈ Ici 0,
      HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ_hat y u t * Φ_A t) (Ici 0) t :=
    hasDerivWithinAt_Φ_simQ_diag (c := 0) (fun _ ↦ by simp [A]) hdiag
      (fun t ↦ by
        simpa [Φ_A, θ_hat, θ, mul_comm] using
          hasDerivAt_exp_cos_scaled 0 (1 / 5) (-(1 / 5)) 5 1 (by norm_num) t)
      (fun t ↦ by
        simpa [Φ_A, θ_hat, θ, mul_comm] using
          hasDerivAt_exp_sin_scaled (2 / 3) 3 2 (by norm_num) t)
  have hΦ0 : Φ_A 0 = 1 := by ext r c; fin_cases r <;> fin_cases c <;> simp [Φ_A]
  have hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t := hasDerivWithinAt_zero_gpebo_xi
  have hw0 : w t₀ = 1 := by simp [w]
  have hw_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt w (-γ₃ * (gpeboDet Φ_A d t) ^ 2 * w t) (Ici t₀) t := fun t ht ↦ by
    simpa [P, w] using hasDerivWithinAt_damping_exp γ₃ t₀ hP_cont t ht
  have herr_ode : ∀ t ∈ Ici 0, HasDerivWithinAt (fun τ ↦ x τ - ξ τ)
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (x t - ξ t)) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_error_of_plant hsol haff hξ ht (fun _ ↦ rfl)
  have herr_rep : ∀ s ∈ Ici 0, x s - ξ s = Matrix.mulVec (Φ_A s) (x 0 - ξ 0) :=
    fun s hs ↦ eq_fundMat_mulVec_of_error hM_cont hΦ0 hΦ herr_ode hs
  have he_hat_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
      (-γ₃ • gpeboDet Φ_A d t • (gpeboDet Φ_A d t • e_hat t - gpeboAdjugate Φ_A y ξ d t))
      (Ici t₀) t := fun t ht ↦ by
    rw [(gpeboAdjugate_eq_det_smul_initialError hsol hC herr_rep ht).2]
    exact hasDerivWithinAt_eHat_exp γ₃ t₀ (x 0 - ξ 0) hP_cont t ht
  have hint_tc : -Real.log (1 - μ) / γ₃ ≤ ∫ τ in t₀..t_c, (gpeboDet Φ_A d τ) ^ 2 := by
    have hP2_lb : ∀ τ ∈ Icc t₀ t_c, Real.exp (-(4 / 3 : ℝ)) ≤ (P τ) ^ 2 := fun τ _ ↦ by
      have hexp : Real.exp (-(4 / 3 : ℝ)) = (Real.exp (-(2 / 3 : ℝ))) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (hP_lb τ) 2
    have hmono : (∫ τ in t₀..t_c, Real.exp (-(4 / 3 : ℝ))) ≤ ∫ τ in t₀..t_c, (P τ) ^ 2 :=
      intervalIntegral.integral_mono_on (by norm_num [t_c, t₀])
        intervalIntegrable_const ((hP_cont.pow 2).intervalIntegrable _ _) hP2_lb
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show t_c - t₀ = 10 by dsimp [t_c]; ring] at hmono
    have hexp_bound : (1 / 9 : ℝ) < Real.exp (-(4 / 3 : ℝ)) := by
      have hexp2 : Real.exp (2 : ℝ) < 9 := by
        have h1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hsq : Real.exp (2 : ℝ) = Real.exp (1 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hinv : (1 / 9 : ℝ) < Real.exp (-2 : ℝ) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]; exact hexp2
      exact hinv.trans_le (Real.exp_le_exp.mpr (by norm_num))
    have hlog_bound : -Real.log (1 - μ) / γ₃ < 1 := by
      have h1μ : (1 - μ : ℝ) = 1 / 2 := by dsimp [μ]; norm_num
      have hlog2_lt : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by positivity)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      rw [h1μ, one_div, Real.log_inv, neg_neg]; dsimp [γ₃]; linarith
    change -Real.log (1 - μ) / γ₃ ≤ ∫ τ in t₀..t_c, (P τ) ^ 2
    linarith
  have hrec := fctGpebo_exact_recovery_of_integral_ge (d := d) (t₀ := t₀) (t_c := t_c) (γ₃ := γ₃)
    (μ := μ) (by norm_num [d]) (by norm_num [d, t₀]) (by norm_num [t₀, t_c])
    (by norm_num [γ₃]) (by norm_num [μ]) (by norm_num [μ]) hsol hC haff
    (fun _ _ _ ↦ rfl) hM_cont hξ hΦ0 hΦ hw0 hw_deriv he_hat_deriv hint_tc
  have hx0_ne : x 0 ≠ ξ 0 := by
    intro h; have h1 := congrFun h 1
    simp only [x, ξ, mul_zero, Real.sin_zero, Real.exp_zero,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
    norm_num at h1
  exact ⟨f, u, Q, θ, θ_hat, C, d, t₀, t_c, γ₃, μ, x, y, ξ, Φ_A, A, B, w, e_hat, ω, 1,
    by norm_num [d], by norm_num [d, t₀], by norm_num [t₀, t_c], by norm_num [γ₃],
    by norm_num [μ], by norm_num [μ], hsol, hθ, hC, hQ, hpos, haff, fun _ _ _ ↦ rfl, hM_cont,
    hξ, hΦ0, hΦ, hw0, hw_deriv, he_hat_deriv, hx0_ne, hrec⟩

end Section4Simulation

/-! ### 4. Source Discrepancy Counterexamples (Section 3.4) -/

section ErrataCounterexamples

/-- Erratum counterexample for `ifacconf.tex` line 527: under certainty equivalence
`\hat{\theta}_i(t) = \theta_i(t)`, the error ODE `\dot{e} = \dot{x} - \dot{\xi}` equals
`(A(t) + \sum_{i=1}^n \theta_i(t) Q_i) e(t)` and does **not** equal
`(A(t) - \theta_0(t) I_n) e(t)` on a genuine `2`-dimensional delayed plant satisfying
Assumptions 1–4. -/
theorem exists_counterexample_scalar_error_ode :
    ∃ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (x y ξ : ℝ → Fin 2 → ℝ)
      (A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
      (ω : Fin 2 → ℝ) (k : ℤ),
      0 < d ∧
      IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt ξ
        (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (ξ t) + u t • B (y t) (u t))
        (Ici 0) t) ∧
      (∃ t ∈ Ici 0, ∃ v : Fin 2 → ℝ,
        HasDerivWithinAt (fun τ ↦ x τ - ξ τ) v (Ici 0) t ∧
        v ≠ Matrix.mulVec (A (y t) (u t) - θ 0 t • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (x t - ξ t)) := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := simQ
  let ω : Fin 2 → ℝ := fun _ ↦ 5
  let θ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then Real.sin (5 * t) else Real.cos (5 * t)
  let u : ℝ → ℝ := fun _ ↦ 0
  let A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then Real.exp (0 * t + 0 + -(1 / 5 : ℝ) * Real.cos (5 * t))
    else Real.exp ((1 / 5 : ℝ) * Real.sin (5 * t))
  let d : ℝ := 2
  let y : ℝ → Fin 2 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let ξ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hsol : IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) := by
    refine isDelayedPlantSolOn_simQ_exp (c := 0) (fun _ _ ↦ by simp [f]) (fun t ↦ ?_) (fun t ↦ ?_)
    · simpa [x, θ] using hasDerivAt_exp_cos_scaled 0 0 (-(1 / 5)) 5 1 (by norm_num) t
    · simpa [x, θ] using hasDerivAt_exp_sin_scaled (1 / 5) 5 1 (by norm_num) t
  have hθ : IsHarmonicParam ω θ := by
    rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; fin_cases i
    · exact ⟨by norm_num [ω], 1, 0, fun t ↦ by simp [θ, ω]⟩
    · exact ⟨by norm_num [ω], 0, 1, fun t ↦ by simp [θ, ω]⟩
  have hpos : IsQuadFormPositiveOn Q y (Ici d) :=
    simQ_isQuadFormPositive_of_exp fun i t ↦ by fin_cases i <;> simp [y, x, Real.exp_pos]
  have haff : IsAffineInStateForm A B f y u x (Ici 0) := fun t _ ↦ by simp [A, B, f]
  have hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t := hasDerivWithinAt_zero_gpebo_xi
  refine ⟨f, u, Q, θ, C, d, x, y, ξ, A, B, ω, 1, by norm_num [d], hsol, hθ, fun _ ↦ rfl,
    simQ_isOrthogonalScaledProjFamily, hpos, haff, hξ, 0, self_mem_Ici,
    Matrix.mulVec (gpeboClosedLoopMat A Q θ y u 0) (x 0 - ξ 0),
    hasDerivWithinAt_error_of_plant hsol haff hξ self_mem_Ici (fun _ ↦ rfl), ?_⟩
  intro h; have h1 := congrFun h 1
  simp [gpeboClosedLoopMat_apply, A, Q, θ, x, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

private lemma exp_neg20_integral_lt_log2 {P : ℝ → ℝ} (γ₃ μ t₀ : ℝ)
    (hγ₃ : γ₃ = 1) (hμ : μ = 1 / 2) (hP_cont : Continuous P)
    (hP_ub : ∀ τ ≥ t₀, |P τ| ≤ Real.exp (-10 * (τ - t₀))) :
    ∀ t ≥ t₀, 1 - μ < Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2) := fun t ht ↦ by
  have hP2_ub : ∀ τ ∈ Icc t₀ t, (P τ) ^ 2 ≤ Real.exp (-20 * (τ - t₀)) := fun τ hτ ↦ by
    rw [← sq_abs (P τ)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hP_ub τ hτ.1) 2).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (-20 * (τ - t₀)) := by fun_prop
  have hmono : (∫ τ in t₀..t, (P τ) ^ 2) ≤ ∫ τ in t₀..t, Real.exp (-20 * (τ - t₀)) :=
    intervalIntegral.integral_mono_on ht ((hP_cont.pow 2).intervalIntegrable _ _)
      (hexp_cont.intervalIntegrable _ _) hP2_ub
  have hint_eval : (∫ τ in t₀..t, Real.exp (-20 * (τ - t₀))) =
      (1 - Real.exp (-20 * (t - t₀))) / 20 := by
    have hderiv : ∀ s ∈ uIcc t₀ t,
        HasDerivAt (fun τ ↦ -(Real.exp (-20 * (τ - t₀)) / 20))
          (Real.exp (-20 * (s - t₀))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -20 * (τ - t₀)) (-20) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-20 : ℝ)
      refine (hlin.exp.div_const 20).neg.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero]; ring
  have hint_lt : ∫ τ in t₀..t, (P τ) ^ 2 < 1 / 2 := by
    have hexp_pos : 0 < Real.exp (-20 * (t - t₀)) := Real.exp_pos _
    rw [hint_eval] at hmono; linarith
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hge; push Not at hge
      nlinarith [hsq, h1, Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hexp_half
  have hmul : Real.log (1 / 2 : ℝ) < -γ₃ * ∫ τ in t₀..t, (P τ) ^ 2 := by
    rw [one_div, Real.log_inv, hγ₃]; linarith
  calc
    1 - μ = 1 / 2 := by rw [hμ]; norm_num
    _ = Real.exp (Real.log (1 / 2 : ℝ)) := (Real.exp_log (by norm_num)).symm
    _ < Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2) := Real.exp_lt_exp.mpr hmul

/-- Erratum counterexample for `ifacconf.tex` line 516: the finite-time recovery claim
`\hat{x}(t) = x(t)` for `t \ge t_c` is false without sufficient excitation / growth of
`\int \mathcal{P}(\tau)^2 d\tau \ge -\ln(1 - \mu) / \gamma_3`. On an exponentially decaying
2D delayed plant satisfying Assumptions 1–4 with `tr(A + \sum \theta_i Q_i) = -10`, `d = 2`,
`\gamma_3 = 1`, `\mu = 1/2`, `Matrix.det_eq_exp_integral_trace_mul` shows
`\mathcal{P}(t) \le \exp(-10(t - 2))` for `t \ge 2`, so `\int_2^t \mathcal{P}^2 < 1/20 < \ln 2`,
meaning `w(t) > 1 - \mu` and `\hat{x}(t) \ne x(t)` for **all** `t \ge d`. -/
theorem exists_counterexample_unconditional_fctGpebo_recovery :
    ∃ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (θ θ_hat : Fin 2 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (d t₀ γ₃ μ : ℝ)
      (x y ξ : ℝ → Fin 2 → ℝ) (Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
      (w : ℝ → ℝ) (e_hat : ℝ → Fin 2 → ℝ)
      (ω : Fin 2 → ℝ) (k : ℤ),
      0 < d ∧ d ≤ t₀ ∧ 0 < γ₃ ∧ 0 < μ ∧ μ < 1 ∧
      IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ i : Fin 2, ∀ t ∈ Ici 0, θ_hat i t = θ i t) ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt ξ
        (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
        (Ici 0) t) ∧
      Φ_A 0 = 1 ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ_hat y u t * Φ_A t) (Ici 0) t) ∧
      w t₀ = 1 ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt w (-γ₃ * (gpeboDet Φ_A d t) ^ 2 * w t) (Ici t₀) t) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
        (-γ₃ • gpeboDet Φ_A d t • (gpeboDet Φ_A d t • e_hat t - gpeboAdjugate Φ_A y ξ d t))
        (Ici t₀) t) ∧
      (∀ t ≥ t₀, 1 - μ < w t ∧ stateEstFT ξ Φ_A μ t₀ w e_hat t ≠ x t) := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := simQ
  let ω : Fin 2 → ℝ := fun _ ↦ 5
  let θ : Fin 2 → ℝ → ℝ := fun _ t ↦ Real.sin (5 * t)
  let θ_hat : Fin 2 → ℝ → ℝ := θ
  let u : ℝ → ℝ := fun _ ↦ 0
  let A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ (-6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun xv _ ↦ (-6 : ℝ) • xv
  let x : ℝ → Fin 2 → ℝ :=
    fun t _ ↦ Real.exp ((-6 : ℝ) * t + 0 + -(1 / 5 : ℝ) * Real.cos (5 * t))
  let d : ℝ := 2
  let t₀ : ℝ := 2
  let y : ℝ → Fin 2 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let ξ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let Φ_A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Real.exp ((-6 : ℝ) * t + 1 / 5 + -(1 / 5 : ℝ) * Real.cos (5 * t)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let γ₃ : ℝ := 1
  let μ : ℝ := 1 / 2
  let P : ℝ → ℝ := gpeboDet Φ_A d
  let w : ℝ → ℝ := fun t ↦ Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)
  let e_hat : ℝ → Fin 2 → ℝ := fun t ↦
    (1 - Real.exp (-γ₃ * ∫ τ in t₀..t, (P τ) ^ 2)) • (x 0 - ξ 0)
  have hx_deriv : ∀ j : Fin 2, ∀ t : ℝ, HasDerivAt (fun s ↦ x s j) (x t j * (-6 + θ j t)) t :=
    fun _ t ↦ by
      simpa [x, θ] using hasDerivAt_exp_cos_scaled (-6) 0 (-(1 / 5)) 5 1 (by norm_num) t
  have hsol : IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) :=
    isDelayedPlantSolOn_simQ_exp (fun _ _ ↦ rfl) (hx_deriv 0) (hx_deriv 1)
  have hC : ∀ s : ℝ, C s = 1 := fun _ ↦ rfl
  have hQ : IsOrthogonalScaledProjFamily 1 Q := simQ_isOrthogonalScaledProjFamily
  have hθ : IsHarmonicParam ω θ := by
    rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; exact ⟨by norm_num [ω], 1, 0, fun t ↦ by simp [θ, ω]⟩
  have hpos : IsQuadFormPositiveOn Q y (Ici d) :=
    simQ_isQuadFormPositive_of_exp fun _ _ ↦ Real.exp_pos _
  have haff : IsAffineInStateForm A B f y u x (Ici 0) := fun t _ ↦ by
    ext j
    simp only [A, B, f, u, Pi.smul_apply, smul_eq_mul, zero_smul, add_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hM_cont : ContinuousOn (gpeboClosedLoopMat A Q θ y u) (Ici 0) :=
    continuousOn_gpeboClosedLoopMat_simQ_diag (c := -6) (fun _ ↦ rfl)
      (by dsimp [θ]; fun_prop) (by dsimp [θ]; fun_prop)
  have hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ_hat y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t := hasDerivWithinAt_zero_gpebo_xi
  have hΦ0 : Φ_A 0 = 1 := by ext r c; fin_cases r <;> fin_cases c <;> simp [Φ_A]
  have hdiag : ∀ r c : Fin 2, r ≠ c → ∀ s, Φ_A s r c = 0 := fun r c hrc s ↦ by
    fin_cases r <;> fin_cases c <;> simp_all [Φ_A]
  have hΦ_diag : ∀ t, HasDerivAt (fun s ↦ Φ_A s 0 0) ((-6 + θ 0 t) * Φ_A t 0 0) t := fun t ↦ by
    have hfn : (fun s ↦ Φ_A s 0 0) =
        fun s ↦ Real.exp ((-6 : ℝ) * s + 1 / 5 + -(1 / 5 : ℝ) * Real.cos (5 * s)) :=
      funext fun s ↦ by simp [Φ_A]
    rw [hfn]
    simpa [Φ_A, θ, mul_comm] using
      hasDerivAt_exp_cos_scaled (-6) (1 / 5) (-(1 / 5)) 5 1 (by norm_num) t
  have hΦ : ∀ t ∈ Ici 0,
      HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ_hat y u t * Φ_A t) (Ici 0) t :=
    hasDerivWithinAt_Φ_simQ_diag (c := -6) (fun _ ↦ rfl) hdiag hΦ_diag fun t ↦ by
      simpa only [show ∀ s, Φ_A s 1 1 = Φ_A s 0 0 from fun s ↦ by simp [Φ_A],
        show θ 1 t = θ 0 t from rfl] using hΦ_diag t
  have hP_cont : Continuous P := continuous_gpeboDet_diag_fin2
    (by simp only [Φ_A, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; fun_prop)
    (by simp only [Φ_A, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; fun_prop)
    hdiag
  have hw0 : w t₀ = 1 := by simp [w]
  have hw_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt w (-γ₃ * (gpeboDet Φ_A d t) ^ 2 * w t) (Ici t₀) t := fun t ht ↦ by
    simpa [P, w] using hasDerivWithinAt_damping_exp γ₃ t₀ hP_cont t ht
  have herr_ode : ∀ t ∈ Ici 0, HasDerivWithinAt (fun τ ↦ x τ - ξ τ)
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (x t - ξ t)) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_error_of_plant hsol haff hξ ht (fun _ ↦ rfl)
  have herr_rep : ∀ s ∈ Ici 0, x s - ξ s = Matrix.mulVec (Φ_A s) (x 0 - ξ 0) :=
    fun s hs ↦ eq_fundMat_mulVec_of_error hM_cont hΦ0 hΦ herr_ode hs
  have he_hat_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt e_hat
      (-γ₃ • gpeboDet Φ_A d t • (gpeboDet Φ_A d t • e_hat t - gpeboAdjugate Φ_A y ξ d t))
      (Ici t₀) t := fun t ht ↦ by
    rw [(gpeboAdjugate_eq_det_smul_initialError hsol hC herr_rep ht).2]
    exact hasDerivWithinAt_eHat_exp γ₃ t₀ (x 0 - ξ 0) hP_cont t ht
  have hP_abs_ub : ∀ τ ≥ t₀, |P τ| ≤ Real.exp (-10 * (τ - t₀)) := fun τ hτ ↦ by
    have hsub_nn : 0 ≤ τ - d := by dsimp [d, t₀] at hτ ⊢; linarith
    rw [abs_of_pos (by simp [P, gpeboDet_apply, Φ_A, Real.exp_pos])]
    change (Φ_A (τ - d)).det ≤ Real.exp (-10 * (τ - t₀))
    have hΦ_true : ∀ t ∈ Ici 0,
        HasDerivWithinAt Φ_A (gpeboClosedLoopMat A Q θ y u t * Φ_A t) (Ici 0) t := hΦ
    have hL := Matrix.det_eq_exp_integral_trace_mul ordConnected_Ici hM_cont hΦ_true
      self_mem_Ici hsub_nn
    simp only [hΦ0, Matrix.det_one, mul_one] at hL
    rw [hL]
    have htr_eq : ∀ s, (gpeboClosedLoopMat A Q θ y u s).trace = -12 + 2 * Real.sin (5 * s) :=
      fun s ↦ by
        simp only [gpeboClosedLoopMat_apply, Matrix.trace, Matrix.diag_apply, Matrix.add_apply,
          Matrix.smul_apply, Fin.sum_univ_two, A, Q, simQ_apply, θ,
          Matrix.one_apply_eq, smul_eq_mul]
        norm_num; ring
    have htr_cont : Continuous (fun s ↦ (gpeboClosedLoopMat A Q θ y u s).trace) := by
      simp_rw [htr_eq]; fun_prop
    have htr_le : ∀ s ∈ Icc 0 (τ - d), (gpeboClosedLoopMat A Q θ y u s).trace ≤ (-10 : ℝ) :=
      fun s _ ↦ by rw [htr_eq]; linarith [Real.sin_le_one (5 * s)]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hsub_nn
      (htr_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (-10 : ℝ))) htr_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact Real.exp_le_exp.mpr (by dsimp [d, t₀] at hmono ⊢; linarith)
  have hw_gt : ∀ t ≥ t₀, 1 - μ < w t :=
    exp_neg20_integral_lt_log2 γ₃ μ t₀ rfl rfl hP_cont hP_abs_ub
  have hne : ∀ t ≥ t₀, stateEstFT ξ Φ_A μ t₀ w e_hat t ≠ x t := fun t ht heq ↦ by
    have hw_gt_t := hw_gt t ht
    have hft : initErrorEstFT μ t₀ w e_hat t = ((1 - w t) / μ) • (x 0 - ξ 0) := by
      rw [initErrorEstFT_apply, gpeboClippedWeight_apply, min_eq_right hw_gt_t.le,
        show (e_hat t₀ : Fin 2 → ℝ) = 0 by simp [e_hat],
        show (e_hat t : Fin 2 → ℝ) = (1 - w t) • (x 0 - ξ 0) by simp [e_hat, w, γ₃]]
      simp only [smul_zero, sub_zero, smul_smul]; congr 1; ring
    have heq0 := congrFun heq 0
    have h0 := congrFun (herr_rep t (mem_Ici.mpr (by dsimp [t₀] at ht; linarith))) 0
    simp only [stateEstFT_apply, Pi.add_apply, hft, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show ξ t 0 = 0 from rfl, zero_add] at heq0
    simp only [Pi.sub_apply, show ξ t 0 = 0 from rfl, sub_zero] at h0
    have hmul : (1 - w t) / μ * (Φ_A t *ᵥ (x 0 - ξ 0)) 0 = (Φ_A t *ᵥ (x 0 - ξ 0)) 0 := by
      rw [heq0, h0]
    have hΦ_ne : (Matrix.mulVec (Φ_A t) (x 0 - ξ 0)) 0 ≠ 0 := by
      simp [Φ_A, x, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.exp_ne_zero]
    have hdiv_eq : (1 - w t) / μ = 1 := mul_right_cancel₀ hΦ_ne (hmul.trans (one_mul _).symm)
    have hdiv_lt : (1 - w t) / μ < 1 := by
      rw [div_lt_one (by dsimp [μ]; norm_num)]; dsimp [μ] at hw_gt_t ⊢; linarith
    linarith
  exact ⟨f, u, Q, θ, θ_hat, C, d, t₀, γ₃, μ, x, y, ξ, Φ_A, A, B, w, e_hat, ω, 1,
    by norm_num [d], by norm_num [d, t₀], by norm_num [γ₃], by norm_num [μ], by norm_num [μ],
    hsol, hθ, hC, hQ, hpos, haff, fun _ _ _ ↦ rfl, hξ, hΦ0, hΦ, hw0, hw_deriv, he_hat_deriv,
    fun t ht ↦ ⟨hw_gt t ht, hne t ht⟩⟩

/-- Counterexample for `ifacconf.tex` lines 488–508: evaluating `\phi(t) = t - d` in
`\mathcal{P}(t) = \det(\Phi_A(\phi(t)))` and `y(t) = C(t) x(\phi(t))` requires `t - d \ge 0` (so
the FCT-GPEBO equations `\dot{w}, w(t_0) = 1` must be initialized at `t_0 \ge d`, matching
Section 4 line 593, rather than at `t = 0` in (53) line 506 when `d > 0`). On a genuine 1D
delayed plant satisfying Assumptions 1–4 with causal pre-delay output `y(t) = 0` for `t < d`,
causal pre-history `ξ(t) = 0` for `t ≤ 0`, and `x(0) ≠ 0`, `g(0) ≠ \Phi_A(-d) e(0)`. -/
theorem exists_counterexample_gpebo_zero_init_before_delay :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d : ℝ) (x y ξ : ℝ → Fin 1 → ℝ)
      (Φ_A : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (ω : Fin 1 → ℝ) (k : ℤ),
      0 < d ∧ IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧ IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧ IsOrthogonalScaledProjFamily k Q ∧ IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧ (∀ t < d, y t = 0) ∧ (∀ t ≤ 0, ξ t = 0) ∧
      x 0 ≠ 0 ∧ (∀ t ∈ Ici 0, HasDerivWithinAt ξ
        (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (ξ t) + u t • B (y t) (u t)) (Ici 0) t) ∧
      Φ_A 0 = 1 ∧ (∀ t : ℝ, HasDerivAt Φ_A (gpeboClosedLoopMat A Q θ y u t * Φ_A t) t) ∧
      delayMap d 0 < 0 ∧
      gpeboErrorSignal y ξ d 0 ≠ Matrix.mulVec (Φ_A (delayMap d 0)) (x 0 - ξ 0) := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1; let ω : Fin 1 → ℝ := fun _ ↦ 5
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin (5 * t); let u : ℝ → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (0 * t + 0 + -(1 / 5 : ℝ) * Real.cos (5 * t))
  let d : ℝ := 2; let y : ℝ → Fin 1 → ℝ := fun t ↦ if d ≤ t then x (t - d) else 0
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1; let ξ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  let Φ_A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦
    Real.exp (0 * t + 1 / 5 + -(1 / 5 : ℝ) * Real.cos (5 * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hξ : ∀ t ∈ Ici 0, HasDerivWithinAt ξ
      (Matrix.mulVec (gpeboClosedLoopMat A Q θ y u t) (ξ t) + u t • B (y t) (u t))
      (Ici 0) t := hasDerivWithinAt_zero_gpebo_xi
  refine ⟨f, u, Q, θ, C, d, x, y, ξ, Φ_A, A, B, ω, 1, by norm_num [d], ?_, ?_, fun _ ↦ rfl,
    ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ by simp [Q], fun _ ↦ by simp [Q]⟩,
    ?_, fun _ _ ↦ by simp [f, A, B], fun t ht ↦ by simp [y, not_le.mpr ht], fun _ _ ↦ rfl,
    fun h ↦ (Real.exp_pos _).ne' (congrFun h 0), hξ,
    by ext r c; fin_cases r; fin_cases c; simp [Φ_A], ?_, by norm_num [d], ?_⟩
  · refine ⟨fun t _ ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_, fun t ht ↦ by simp [y, ht, C]⟩
    fin_cases j
    simpa [f, θ, Q, x, mul_comm] using
      (hasDerivAt_exp_cos_scaled 0 0 (-(1 / 5)) 5 1 (by norm_num) t).hasDerivWithinAt
  · rw [isHarmonicParam_iff_exists_sin_cos]; exact fun _ ↦ ⟨by norm_num [ω], 1, 0, by simp [θ, ω]⟩
  · intro i t ht; fin_cases i
    simp [Q, y, show d ≤ t from ht, x, Matrix.one_mulVec, dotProduct, Real.exp_pos]
  · intro t; refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ ?_
    fin_cases r; fin_cases c
    simpa [gpeboClosedLoopMat_apply, A, θ, Q, Φ_A, mul_comm] using
      hasDerivAt_exp_cos_scaled 0 (1 / 5) (-(1 / 5)) 5 1 (by norm_num) t
  · intro h; have h0 := congrFun h 0
    have hlhs : gpeboErrorSignal y ξ d 0 0 = 0 := by
      simp [gpeboErrorSignal_apply, y, d, ξ]; norm_num
    have hrhs : (Matrix.mulVec (Φ_A (delayMap d 0)) (x 0 - ξ 0)) 0 =
        Real.exp ((1 - Real.cos (5 * (-2))) / 5) * Real.exp (-(1 / 5)) := by
      simp only [delayMap_apply, d, Φ_A, x, ξ, zero_sub, mul_zero, zero_add, Real.cos_zero,
        Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]; ring_nf
    rw [hlhs, hrhs] at h0
    linarith [mul_pos (Real.exp_pos ((1 - Real.cos (5 * (-2))) / 5)) (Real.exp_pos (-(1 / 5)))]

end ErrataCounterexamples
end
end Papers.arxiv_2211_08827
