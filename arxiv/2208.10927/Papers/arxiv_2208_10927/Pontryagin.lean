module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Cook, Suzanne Lenhart, William
   Hager, Guoxun Chen, "Optimally Controlling Nutrition and Propulsion Force in a Long Distance
   Running Race", arXiv:2208.10927, https://arxiv.org/abs/2208.10927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2208_10927.OptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pontryagin Maximum Principle, Singular Arcs, and Generalized Legendre–Clebsch Condition

Pontryagin Lagrangian `\mathcal{L}` connected to `Dynamics.pontryaginHamiltonian`,
adjoint system `\lambda_1`–`\lambda_4` (`\label{lam1}`–`\label{lam4}`), vanishing of `\lambda_2`,
switching function `\phi(t)` and box optimality, boundary singular
control `f_{s,b}` with `V glyc(V) ≠ 0`, switching-function derivative `\phi'` and boundary
multiplier solve for `\eta`, second derivative `\phi''` on interior singular arcs with the
Generalized Legendre–Clebsch (GLC) condition (including strict positivity for `glycVLa`), the
large-horizon non-maximum-force theorem, and a joint short-horizon Kipchoge adjoint witness from
Cook, Lenhart, Hager, and Chen (`arXiv:2208.10927`, Section 4.3).

## Main declarations

* `runnerStateVec`, `runnerDynamicsVec`, `runnerLagrangianRunning`, `runnerLagrangian`,
  `runnerLagrangian_eq_pontryaginHamiltonian`: Pontryagin Lagrangian.
* `runnerSwitchingFnFull`, `runnerSwitchingFn`, `runnerSwitchingFn_zero_velocity`,
  `isMaxOn_runnerLagrangian_Icc_iff`: switching function and first-order box
  optimality.
* `IsRunnerAdjointSystem`, `lam2_eq_zero_on`: adjoint ODEs, complementarity, transversality.
* `boundarySingularForce`, `mul_velocity_mul_glyc_ne_zero`, `hasDerivAt_runnerSwitchingFn`,
  `ae_hasDerivAt_runnerSwitchingFn_of_adjoint`, `boundaryPenaltyMultiplier`,
  `eta_eq_of_switching_deriv_zero`.
* `interiorSingularControlCoeff`, `interiorSingularDriftTerm`, `interiorSingularForce`,
  `hasDerivAt_runnerSwitchingFnDeriv`, `glc_nonneg_of_deriv_deriv_sq_mul_nonneg`,
  `glc_pos_glycVLa`.
* `eta_zero_lam3_terminal_zero_explicit`, `not_admissible_fmax_of_large_horizon`,
  `not_eta_zero_and_lam3_terminal_zero_of_large_horizon`,
  `not_pos_glycogen_Ico_and_lam3_terminal_zero_of_large_horizon`,
  `exists_initial_max_force_subarc`, `kipchoge_not_admissible_fmax`,
  `kipchoge_short_horizon_adjoint_witness`.

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 4.3 (`\label{Lagr}`, `\label{lam1}`–`\label{lam4}`,
    GLC condition, large-horizon summary lines 787–967).
-/

@[expose] public section

namespace Papers.arxiv_2208_10927

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Pontryagin Lagrangian and switching function -/

section Lagrangian

/-- Embeds the four-compartment state `(V, E_F, E_G, N)` (or costate `(λ₁, λ₂, λ₃, λ₄)`) into
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def runnerStateVec (x₀ x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![x₀, x₁, x₂, x₃]

@[simp]
theorem runnerStateVec_apply (x₀ x₁ x₂ x₃ : ℝ) (i : Fin 4) :
    runnerStateVec x₀ x₁ x₂ x₃ i = ![x₀, x₁, x₂, x₃] i := rfl

/-- Vector field of the four-compartment runner ODE on `EuclideanSpace ℝ (Fin 4)` with state order
`(V, E_F, E_G, N)` and control `f`. -/
noncomputable def runnerDynamicsVec (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (f : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  runnerStateVec
    (f - x 0 / τ)
    (-a * f * x 0 * (1 - glyc (x 0)))
    (c₃ * nutritionUptake c₄ (x 3) - a * f * x 0 * glyc (x 0))
    (s t - d * x 3 - nutritionUptake c₄ (x 3))

/-- Componentwise evaluation of `runnerDynamicsVec`. -/
theorem runnerDynamicsVec_apply (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (f : ℝ) (i : Fin 4) :
    runnerDynamicsVec τ a c₃ c₄ d glyc s t x f i =
      ![f - x 0 / τ,
        -a * f * x 0 * (1 - glyc (x 0)),
        c₃ * nutritionUptake c₄ (x 3) - a * f * x 0 * glyc (x 0),
        s t - d * x 3 - nutritionUptake c₄ (x 3)] i := rfl

/-- Running objective + state-constraint penalty `V + η * E_G` in the Pontryagin Lagrangian. -/
def runnerLagrangianRunning (η : ℝ) (_ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (_ : ℝ) : ℝ :=
  x 0 + η * x 2

@[simp]
theorem runnerLagrangianRunning_apply (η t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (f : ℝ) :
    runnerLagrangianRunning η t x f = x 0 + η * x 2 := rfl

/-- Pontryagin Lagrangian `\mathcal{L}` for the maximum distance problem with
glycogen state constraint `E_G ≥ 0` penalized by `η`. -/
noncomputable def runnerLagrangian (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ)
    (t V _E_F E_G N lam₁ lam₂ lam₃ lam₄ η f : ℝ) : ℝ :=
  V + lam₁ * (f - V / τ) + lam₂ * (-a * f * V * (1 - glyc V)) +
    lam₃ * (c₃ * nutritionUptake c₄ N - a * f * V * glyc V) +
    lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G

theorem runnerLagrangian_def (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) :
    runnerLagrangian τ a c₃ c₄ d glyc s =
      fun t V _ E_G N lam₁ lam₂ lam₃ lam₄ η f ↦
        V + lam₁ * (f - V / τ) + lam₂ * (-a * f * V * (1 - glyc V)) +
          lam₃ * (c₃ * nutritionUptake c₄ N - a * f * V * glyc V) +
          lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G := rfl

@[simp, grind =]
theorem runnerLagrangian_apply (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ)
    (t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f =
      V + lam₁ * (f - V / τ) + lam₂ * (-a * f * V * (1 - glyc V)) +
        lam₃ * (c₃ * nutritionUptake c₄ N - a * f * V * glyc V) +
        lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G := rfl

/-- Exact identification of `runnerLagrangian` with the canonical
`Dynamics.pontryaginHamiltonian` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem runnerLagrangian_eq_pontryaginHamiltonian
    (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f =
      Dynamics.pontryaginHamiltonian
        (runnerDynamicsVec τ a c₃ c₄ d glyc s)
        (runnerLagrangianRunning η)
        t (runnerStateVec V E_F E_G N) (runnerStateVec lam₁ lam₂ lam₃ lam₄) f := by
  rw [runnerLagrangian_apply, Dynamics.pontryaginHamiltonian_apply, runnerLagrangianRunning_apply,
    PiLp.inner_apply, Fin.sum_univ_four]
  simp only [runnerStateVec_apply, runnerDynamicsVec_apply, RCLike.inner_apply, conj_trivial,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_fin_one]
  ring

/-- Full switching function `∂L / ∂f = λ₁ - λ₂ a V (1 - glyc V) - λ₃ a V glyc V` before
substituting `λ₂ = 0`. -/
def runnerSwitchingFnFull (a : ℝ) (glyc : ℝ → ℝ) (V lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  lam₁ - lam₂ * a * V * (1 - glyc V) - lam₃ * a * V * glyc V

theorem runnerSwitchingFnFull_def (a : ℝ) (glyc : ℝ → ℝ) :
    runnerSwitchingFnFull a glyc =
      fun V lam₁ lam₂ lam₃ ↦ lam₁ - lam₂ * a * V * (1 - glyc V) - lam₃ * a * V * glyc V := rfl

@[grind =]
theorem runnerSwitchingFnFull_apply (a : ℝ) (glyc : ℝ → ℝ) (V lam₁ lam₂ lam₃ : ℝ) :
    runnerSwitchingFnFull a glyc V lam₁ lam₂ lam₃ =
      lam₁ - lam₂ * a * V * (1 - glyc V) - lam₃ * a * V * glyc V := rfl

/-- Reduced switching function `φ = λ₁ - λ₃ a V glyc(V)` obtained when `λ₂ = 0`. -/
def runnerSwitchingFn (a : ℝ) (glyc : ℝ → ℝ) (V lam₁ lam₃ : ℝ) : ℝ :=
  lam₁ - lam₃ * a * V * glyc V

theorem runnerSwitchingFn_def (a : ℝ) (glyc : ℝ → ℝ) :
    runnerSwitchingFn a glyc = fun V lam₁ lam₃ ↦ lam₁ - lam₃ * a * V * glyc V := rfl

@[grind =]
theorem runnerSwitchingFn_apply (a : ℝ) (glyc : ℝ → ℝ) (V lam₁ lam₃ : ℝ) :
    runnerSwitchingFn a glyc V lam₁ lam₃ = lam₁ - lam₃ * a * V * glyc V := rfl

@[simp]
theorem runnerSwitchingFnFull_zero_lam2 (a : ℝ) (glyc : ℝ → ℝ) (V lam₁ lam₃ : ℝ) :
    runnerSwitchingFnFull a glyc V lam₁ 0 lam₃ = runnerSwitchingFn a glyc V lam₁ lam₃ := by
  simp [runnerSwitchingFnFull_apply, runnerSwitchingFn_apply]

/-- At zero velocity `V = 0`, the switching function reduces to `φ = λ₁` (`V(0) = 0` implies
`φ(0) = λ₁(0)`). -/
@[simp]
theorem runnerSwitchingFn_zero_velocity (a : ℝ) (glyc : ℝ → ℝ) (lam₁ lam₃ : ℝ) :
    runnerSwitchingFn a glyc 0 lam₁ lam₃ = lam₁ := by
  simp [runnerSwitchingFn_apply]

/-- Linearity of `runnerLagrangian` in the control `f`: `L(f) = f * φ_full + rest(f-free)`. -/
theorem runnerLagrangian_eq_switching_add
    (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f =
      f * runnerSwitchingFnFull a glyc V lam₁ lam₂ lam₃ +
        (V - lam₁ * V / τ + lam₃ * c₃ * nutritionUptake c₄ N +
          lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G) := by
  rw [runnerLagrangian_apply, runnerSwitchingFnFull_apply]; ring

/-- Partial derivative `∂L / ∂f` of `runnerLagrangian` equals `runnerSwitchingFnFull`. -/
theorem hasDerivAt_runnerLagrangian_f
    (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f₀ : ℝ) :
    HasDerivAt (fun f ↦ runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f)
      (runnerSwitchingFnFull a glyc V lam₁ lam₂ lam₃) f₀ := by
  have hfun :
      (fun f ↦ runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ lam₂ lam₃ lam₄ η f) =
        fun f ↦ f * runnerSwitchingFnFull a glyc V lam₁ lam₂ lam₃ +
          (V - lam₁ * V / τ + lam₃ * c₃ * nutritionUptake c₄ N +
            lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G) := by
    ext f
    exact runnerLagrangian_eq_switching_add τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ lam₂ lam₃ lam₄
      η f
  rw [hfun]
  simpa using
    (((hasDerivAt_id' f₀).mul_const (runnerSwitchingFnFull a glyc V lam₁ lam₂ lam₃)).add_const
      (V - lam₁ * V / τ + lam₃ * c₃ * nutritionUptake c₄ N +
        lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G))

/-- Partial derivative `-∂L / ∂V` matches the right-hand side of `\label{lam1}`. -/
theorem hasDerivAt_runnerLagrangian_V
    {τ a c₃ c₄ d : ℝ} {glyc s : ℝ → ℝ} {V₀ g' : ℝ}
    (hg : HasDerivAt glyc g' V₀) (t E_F E_G N lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    HasDerivAt (fun v ↦ runnerLagrangian τ a c₃ c₄ d glyc s t v E_F E_G N lam₁ lam₂ lam₃ lam₄ η f)
      (1 - lam₁ / τ - lam₂ * a * f + lam₂ * a * f * V₀ * g' + lam₂ * f * a * glyc V₀ -
        lam₃ * a * f * V₀ * g' - lam₃ * a * f * glyc V₀) V₀ := by
  simp_rw [runnerLagrangian_apply]
  have hid : HasDerivAt (fun v : ℝ ↦ v) 1 V₀ := hasDerivAt_id' V₀
  have h1 : HasDerivAt (fun v ↦ lam₁ * (f - v / τ)) (lam₁ * (0 - 1 / τ)) V₀ :=
    ((hasDerivAt_const V₀ f).sub (hid.div_const τ)).const_mul lam₁
  have h2 : HasDerivAt (fun v ↦ lam₂ * (-a * f * v * (1 - glyc v)))
      (lam₂ * ((-a * f * 1) * (1 - glyc V₀) + (-a * f * V₀) * (0 - g'))) V₀ :=
    (((hid.const_mul (-a * f)).mul ((hasDerivAt_const V₀ 1).sub hg)).const_mul lam₂)
  have h3 : HasDerivAt (fun v ↦ lam₃ * (c₃ * nutritionUptake c₄ N - a * f * v * glyc v))
      (lam₃ * (0 - ((a * f * 1) * glyc V₀ + a * f * V₀ * g'))) V₀ :=
    (((hasDerivAt_const V₀ (c₃ * nutritionUptake c₄ N)).sub
      ((hid.const_mul (a * f)).mul hg)).const_mul lam₃)
  refine ((((hid.add h1).add h2).add h3).add_const
    (lam₄ * (s t - d * N - nutritionUptake c₄ N))).add_const (η * E_G) |>.congr_deriv ?_
  ring

/-- Partial derivative `∂L / ∂E_F` vanishes. -/
theorem hasDerivAt_runnerLagrangian_EF
    (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t V E_F0 E_G N lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    HasDerivAt (fun eF ↦ runnerLagrangian τ a c₃ c₄ d glyc s t V eF E_G N lam₁ lam₂ lam₃ lam₄ η f)
      0 E_F0 := by
  simp_rw [runnerLagrangian_apply]
  exact hasDerivAt_const E_F0 _

/-- Partial derivative `∂L / ∂E_G` equals `η`. -/
theorem hasDerivAt_runnerLagrangian_EG
    (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t V E_F E_G0 N lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    HasDerivAt (fun eG ↦ runnerLagrangian τ a c₃ c₄ d glyc s t V E_F eG N lam₁ lam₂ lam₃ lam₄ η f)
      η E_G0 := by
  simp_rw [runnerLagrangian_apply]
  let c : ℝ := V + lam₁ * (f - V / τ) + lam₂ * (-a * f * V * (1 - glyc V)) +
    lam₃ * (c₃ * nutritionUptake c₄ N - a * f * V * glyc V) +
    lam₄ * (s t - d * N - nutritionUptake c₄ N)
  have h0 : HasDerivAt (fun eG ↦ c + η * eG) (0 + η * 1) E_G0 :=
    (hasDerivAt_const E_G0 c).add ((hasDerivAt_id' E_G0).const_mul η)
  exact h0.congr_deriv (by ring)

/-- Partial derivative `∂L / ∂N` matches the negative of `\label{lam4}`. -/
theorem hasDerivAt_runnerLagrangian_N
    (τ a c₃ c₄ d : ℝ) (glyc s : ℝ → ℝ) (t V E_F E_G N₀ lam₁ lam₂ lam₃ lam₄ η f : ℝ) :
    HasDerivAt (fun n ↦ runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G n lam₁ lam₂ lam₃ lam₄ η f)
      (c₃ * c₄ * lam₃ - lam₄ * d - lam₄ * c₄) N₀ := by
  simp_rw [runnerLagrangian_apply, nutritionUptake_apply]
  have hid : HasDerivAt (fun n : ℝ ↦ n) 1 N₀ := hasDerivAt_id' N₀
  let c₀ : ℝ := V + lam₁ * (f - V / τ) + lam₂ * (-a * f * V * (1 - glyc V))
  have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 N₀ := hasDerivAt_const N₀ c₀
  have h3 : HasDerivAt (fun n ↦ lam₃ * (c₃ * (c₄ * n) - a * f * V * glyc V))
      (lam₃ * (c₃ * (c₄ * 1) - 0)) N₀ :=
    (((hid.const_mul c₄).const_mul c₃).sub
      (hasDerivAt_const N₀ (a * f * V * glyc V))).const_mul lam₃
  have h4 : HasDerivAt (fun n ↦ lam₄ * (s t - d * n - c₄ * n))
      (lam₄ * ((0 - d * 1) - c₄ * 1)) N₀ :=
    (((hasDerivAt_const N₀ (s t)).sub (hid.const_mul d)).sub (hid.const_mul c₄)).const_mul lam₄
  have h5 : HasDerivAt (fun _ : ℝ ↦ η * E_G) 0 N₀ := hasDerivAt_const N₀ (η * E_G)
  have hfun : (fun n : ℝ ↦
      V + lam₁ * (f - V / τ) + lam₂ * (-a * f * V * (1 - glyc V)) +
        lam₃ * (c₃ * (c₄ * n) - a * f * V * glyc V) +
        lam₄ * (s t - d * n - c₄ * n) + η * E_G) =
      fun n ↦ c₀ + lam₃ * (c₃ * (c₄ * n) - a * f * V * glyc V) +
        lam₄ * (s t - d * n - c₄ * n) + η * E_G := by
    ext n; dsimp [c₀]
  rw [hfun]
  exact (((h0.add h3).add h4).add h5).congr_deriv (by ring)

/-! ### Box control optimality -/

/-- Exact characterization of `IsMaxOn` for `f ↦ runnerLagrangian ... f` on `[0, f_max]`
when `0 < f_max` and `λ₂ = 0` (`\label{foc}`, lines 813 & 914–924). -/
theorem isMaxOn_runnerLagrangian_Icc_iff
    {τ a c₃ c₄ d f_max : ℝ} (hf_max : 0 < f_max)
    (glyc s : ℝ → ℝ) (t V E_F E_G N lam₁ lam₃ lam₄ η f : ℝ) :
    let φ := runnerSwitchingFn a glyc V lam₁ lam₃
    IsMaxOn (fun u ↦ runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η u)
        (Icc 0 f_max) f ∧ f ∈ Icc 0 f_max ↔
      (0 < φ → f = f_max) ∧ (φ < 0 → f = 0) ∧ f ∈ Icc 0 f_max := by
  intro φ
  have hlin : ∀ u : ℝ,
      runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η u =
        u * φ + (V - lam₁ * V / τ + lam₃ * c₃ * nutritionUptake c₄ N +
          lam₄ * (s t - d * N - nutritionUptake c₄ N) + η * E_G) := fun u ↦ by
    rw [runnerLagrangian_eq_switching_add, runnerSwitchingFnFull_zero_lam2]
  constructor
  · rintro ⟨hmax, hf_mem⟩
    refine ⟨fun hφ_pos ↦ ?_, fun hφ_neg ↦ ?_, hf_mem⟩
    · have hle : runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η f_max ≤
          runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η f :=
        hmax ⟨hf_max.le, le_rfl⟩
      rw [hlin, hlin] at hle
      have hf_ge : f_max ≤ f := by
        by_contra hlt
        push Not at hlt
        have : (f - f_max) * φ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hφ_pos
        linarith
      exact le_antisymm hf_mem.2 hf_ge
    · have hle : runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η 0 ≤
          runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η f :=
        hmax ⟨le_rfl, hf_max.le⟩
      rw [hlin, hlin] at hle
      have hf_le : f ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have : f * φ < 0 := mul_neg_of_pos_of_neg hgt hφ_neg
        linarith
      exact le_antisymm hf_le hf_mem.1
  · rintro ⟨hpos, hneg, hf_mem⟩
    refine ⟨fun u hu ↦ ?_, hf_mem⟩
    change runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η u ≤
      runnerLagrangian τ a c₃ c₄ d glyc s t V E_F E_G N lam₁ 0 lam₃ lam₄ η f
    rw [hlin, hlin]
    rcases lt_trichotomy φ 0 with hφ_neg | hφ_zero | hφ_pos
    · rw [hneg hφ_neg, zero_mul]
      have : u * φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1 hφ_neg.le
      linarith
    · rw [hφ_zero, mul_zero, mul_zero]
    · rw [hpos hφ_pos]
      have : u * φ ≤ f_max * φ := mul_le_mul_of_nonneg_right hu.2 hφ_pos.le
      linarith

end Lagrangian

/-! ### Adjoint ODE system, transversality, and vanishing of `λ₂` -/

section AdjointSystem

/-- Carathéodory adjoint ODE system (`\label{lam1}`–`\label{lam4}`) with `g'` coupled to the a.e.
derivative of `glyc` along `V`, complementarity (`η ≥ 0` and `η = 0` where `0 < E_G`), and
transversality conditions `λ₁(T) = λ₂(T) = λ₄(T) = 0` (line 909). Note: line 803 additionally
includes `λ₃(T) = 0`, which is studied explicitly below in `eta_zero_lam3_terminal_zero_explicit`.
-/
def IsRunnerAdjointSystem (τ a c₃ c₄ d T : ℝ)
    (glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ) : Prop :=
  0 ≤ T ∧
    AbsolutelyContinuousOnInterval lam₁ 0 T ∧ AbsolutelyContinuousOnInterval lam₂ 0 T ∧
    AbsolutelyContinuousOnInterval lam₃ 0 T ∧ AbsolutelyContinuousOnInterval lam₄ 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt glyc (g' (V t)) (V t)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt lam₁ (-(1 - lam₁ t / τ - lam₂ t * a * f t +
        lam₂ t * a * f t * V t * g' (V t) + lam₂ t * f t * a * glyc (V t) -
        lam₃ t * a * f t * V t * g' (V t) - lam₃ t * a * f t * glyc (V t))) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₂ 0 t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₃ (-η t) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt lam₄ (-(c₃ * c₄ * lam₃ t - lam₄ t * d - lam₄ t * c₄)) t) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ η t) ∧
    (∀ t ∈ Icc 0 T, 0 < E_G t → η t = 0) ∧
    lam₁ T = 0 ∧ lam₂ T = 0 ∧ lam₄ T = 0

theorem isRunnerAdjointSystem_def (τ a c₃ c₄ d T : ℝ)
    (glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ) :
    IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η =
      (0 ≤ T ∧
        AbsolutelyContinuousOnInterval lam₁ 0 T ∧ AbsolutelyContinuousOnInterval lam₂ 0 T ∧
        AbsolutelyContinuousOnInterval lam₃ 0 T ∧ AbsolutelyContinuousOnInterval lam₄ 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt glyc (g' (V t)) (V t)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lam₁ (-(1 - lam₁ t / τ - lam₂ t * a * f t +
            lam₂ t * a * f t * V t * g' (V t) + lam₂ t * f t * a * glyc (V t) -
            lam₃ t * a * f t * V t * g' (V t) - lam₃ t * a * f t * glyc (V t))) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₂ 0 t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₃ (-η t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lam₄ (-(c₃ * c₄ * lam₃ t - lam₄ t * d - lam₄ t * c₄)) t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ η t) ∧
        (∀ t ∈ Icc 0 T, 0 < E_G t → η t = 0) ∧
        lam₁ T = 0 ∧ lam₂ T = 0 ∧ lam₄ T = 0) := rfl

@[simp, grind =]
theorem isRunnerAdjointSystem_iff (τ a c₃ c₄ d T : ℝ)
    (glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ) :
    IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η ↔
      0 ≤ T ∧
        AbsolutelyContinuousOnInterval lam₁ 0 T ∧ AbsolutelyContinuousOnInterval lam₂ 0 T ∧
        AbsolutelyContinuousOnInterval lam₃ 0 T ∧ AbsolutelyContinuousOnInterval lam₄ 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt glyc (g' (V t)) (V t)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lam₁ (-(1 - lam₁ t / τ - lam₂ t * a * f t +
            lam₂ t * a * f t * V t * g' (V t) + lam₂ t * f t * a * glyc (V t) -
            lam₃ t * a * f t * V t * g' (V t) - lam₃ t * a * f t * glyc (V t))) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₂ 0 t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₃ (-η t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lam₄ (-(c₃ * c₄ * lam₃ t - lam₄ t * d - lam₄ t * c₄)) t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ η t) ∧
        (∀ t ∈ Icc 0 T, 0 < E_G t → η t = 0) ∧
        lam₁ T = 0 ∧ lam₂ T = 0 ∧ lam₄ T = 0 := Iff.rfl

private lemma eq_zero_of_ac_ae_hasDerivAt_zero {T : ℝ} {φ : ℝ → ℝ}
    (hT : 0 ≤ T) (hac : AbsolutelyContinuousOnInterval φ 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt φ 0 t)
    (hφT : φ T = 0) : ∀ t ∈ Icc 0 T, φ t = 0 := by
  intro t ht
  have hsub : uIcc t T ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1
  have hftc := (hac.mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with r hr hrt
    rw [uIoc_of_le ht.2] at hrt
    exact hr ⟨ht.1.trans hrt.1.le, hrt.2⟩)
  rw [intervalIntegral.integral_zero, hφT, zero_sub] at hftc
  linarith

/-- Vanishing of the fat-energy adjoint `λ₂ = 0` on `[0, T]` (line 805): since `λ₂' = 0` a.e. and
`λ₂(T) = 0`, `λ₂(t) = 0` for all `t ∈ [0, T]`. -/
theorem lam2_eq_zero_on {τ a c₃ c₄ d T : ℝ} {glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η) :
    ∀ t ∈ Icc 0 T, lam₂ t = 0 := by
  rcases hadj with ⟨hT, _, hlam2_ac, _, _, _, _, hlam2_d, _, _, _, _, _, hlam2T, _⟩
  exact eq_zero_of_ac_ae_hasDerivAt_zero hT hlam2_ac hlam2_d hlam2T

end AdjointSystem

/-! ### Boundary singular arc, switching derivatives, and GLC condition -/

section SingularArcs

/-- Boundary singular propulsive force `f_{s,b} = c₃ * j(N) / (a * V * glyc(V))` obtained by
setting `E_G' = 0` along a tight glycogen constraint `E_G = 0` (lines 815–819). -/
noncomputable def boundarySingularForce (a c₃ c₄ : ℝ) (glyc : ℝ → ℝ) (V N : ℝ) : ℝ :=
  c₃ * nutritionUptake c₄ N / (a * V * glyc V)

theorem boundarySingularForce_def (a c₃ c₄ : ℝ) (glyc : ℝ → ℝ) :
    boundarySingularForce a c₃ c₄ glyc = fun V N ↦ c₃ * nutritionUptake c₄ N / (a * V * glyc V) :=
  rfl

@[simp, grind =]
theorem boundarySingularForce_apply (a c₃ c₄ : ℝ) (glyc : ℝ → ℝ) (V N : ℝ) :
    boundarySingularForce a c₃ c₄ glyc V N = c₃ * nutritionUptake c₄ N / (a * V * glyc V) := rfl

/-- When `a * V * glyc V ≠ 0`, `f = boundarySingularForce a c₃ c₄ glyc V N` makes the glycogen
drift `c₃ * j(N) - a * f * V * glyc(V)` vanish identically. -/
theorem glycogenDrift_eq_zero_of_boundarySingularForce
    {a c₃ c₄ : ℝ} {glyc : ℝ → ℝ} {V N : ℝ} (hden : a * V * glyc V ≠ 0) :
    c₃ * nutritionUptake c₄ N - a * boundarySingularForce a c₃ c₄ glyc V N * V * glyc V = 0 := by
  rw [boundarySingularForce_apply]
  have heq : a * (c₃ * nutritionUptake c₄ N / (a * V * glyc V)) * V * glyc V =
      c₃ * nutritionUptake c₄ N := by
    calc a * (c₃ * nutritionUptake c₄ N / (a * V * glyc V)) * V * glyc V
      _ = (c₃ * nutritionUptake c₄ N) * ((a * V * glyc V) / (a * V * glyc V)) := by ring
      _ = c₃ * nutritionUptake c₄ N := by rw [div_self hden, mul_one]
  linarith

/-- Positivity / nonvanishing of the denominator `a * V(t) * glyc(V(t))` on `[t₀, T]` whenever
`a ≠ 0`, `0 < τ`, `0 ≤ V₀`, `0 < ∫ r in 0..t₀, f r`, and `glyc(V(t)) ≠ 0` (lines 817–819). -/
theorem mul_velocity_mul_glyc_ne_zero
    {a τ V₀ t₀ T : ℝ} {glyc f : ℝ → ℝ}
    (ha : a ≠ 0) (hτ : 0 < τ) (hV₀ : 0 ≤ V₀)
    (hf : IntegrableOn f (Icc 0 T)) (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r)
    (ht₀ : t₀ ∈ Icc 0 T) (hpos : 0 < ∫ r in (0 : ℝ)..t₀, f r)
    (hglyc_ne : ∀ t ∈ Icc t₀ T, glyc (runnerVelocity τ V₀ f t) ≠ 0) :
    ∀ t ∈ Icc t₀ T, a * runnerVelocity τ V₀ f t * glyc (runnerVelocity τ V₀ f t) ≠ 0 := by
  intro t ht
  have hV_pos := runnerVelocity_pos_of_integral_pos hτ hV₀ hf hf₀ ht₀ hpos t ht
  exact mul_ne_zero (mul_ne_zero ha hV_pos.ne') (hglyc_ne t ht)

/-- **First derivative of the switching function `φ(t)`** along a trajectory with `λ₂ = 0`:
exact cancellation of `f_t` yields
`φ'(t) = -1 + λ₁ t / τ + (a * λ₃ t * V t / τ) * (glyc (V t) + V t * g'_t) + a * η_t * V t * g_t`
where `g_t = glyc (V t)` (Section 4.3, lines 822–823). -/
theorem hasDerivAt_runnerSwitchingFn
    {a τ : ℝ} {glyc V lam₁ lam₃ : ℝ → ℝ} {t f_t g'_t η_t : ℝ}
    (hV : HasDerivAt V (f_t - V t / τ) t)
    (hg : HasDerivAt glyc g'_t (V t))
    (hlam1 : HasDerivAt lam₁
      (-(1 - lam₁ t / τ - lam₃ t * a * f_t * V t * g'_t - lam₃ t * a * f_t * glyc (V t))) t)
    (hlam3 : HasDerivAt lam₃ (-η_t) t) :
    HasDerivAt (fun s ↦ runnerSwitchingFn a glyc (V s) (lam₁ s) (lam₃ s))
      (-1 + lam₁ t / τ + (a * lam₃ t * V t / τ) * (glyc (V t) + V t * g'_t) +
        a * η_t * V t * glyc (V t)) t := by
  simp_rw [runnerSwitchingFn_apply]
  have hgV : HasDerivAt (fun s ↦ glyc (V s)) (g'_t * (f_t - V t / τ)) t := hg.comp t hV
  have hVgV : HasDerivAt (fun s ↦ V s * glyc (V s))
      ((f_t - V t / τ) * glyc (V t) + V t * (g'_t * (f_t - V t / τ))) t := hV.mul hgV
  have hprod : HasDerivAt (fun s ↦ lam₃ s * a * V s * glyc (V s))
      (((-η_t * a) * (V t * glyc (V t))) +
        (lam₃ t * a) * ((f_t - V t / τ) * glyc (V t) + V t * (g'_t * (f_t - V t / τ)))) t := by
    have hfun : (fun s ↦ lam₃ s * a * V s * glyc (V s)) =
        fun s ↦ (lam₃ s * a) * (V s * glyc (V s)) := by ext s; ring
    rw [hfun]
    exact (hlam3.mul_const a).mul hVgV
  exact (hlam1.sub hprod).congr_deriv (by ring)

/-- **Almost-everywhere switching-function derivative along an ODE + adjoint process:**
combining `IsRunnerODESolution`, `IsRunnerAdjointSystem`, and `λ₂ ≡ 0` yields the cancellation
formula for `φ'(t)` almost everywhere on `[0, T]` (Section 4.3, lines 822–823). -/
theorem ae_hasDerivAt_runnerSwitchingFn_of_adjoint
    {τ a c₃ c₄ d T : ℝ} {glyc g' s V E_G E_F N f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hode : IsRunnerODESolution τ a c₃ c₄ d T glyc s f V E_G E_F N)
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ runnerSwitchingFn a glyc (V r) (lam₁ r) (lam₃ r))
        (-1 + lam₁ t / τ + (a * lam₃ t * V t / τ) * (glyc (V t) + V t * g' (V t)) +
          a * η t * V t * glyc (V t)) t := by
  have hlam2 := lam2_eq_zero_on hadj
  rcases hode with ⟨_, _, _, _, _, hV_d, _, _, _⟩
  rcases hadj with ⟨_, _, _, _, _, hg_d, hlam1_d, _, hlam3_d, _, _, _, _, _, _⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hV_d, hg_d, hlam1_d, hlam3_d]
    with t ht hVt hgt hlam1t hlam3t
  rw [hlam2 t ht] at hlam1t
  exact hasDerivAt_runnerSwitchingFn hVt hgt (hlam1t.congr_deriv (by ring)) hlam3t

/-- Solved boundary penalty multiplier `η` obtained from `φ'(t) = 0` on a tight boundary subarc
where `a * V * glyc(V) ≠ 0` (Section 4.3, line 823). -/
noncomputable def boundaryPenaltyMultiplier (a τ : ℝ) (glyc : ℝ → ℝ) (V g' lam₁ lam₃ : ℝ) : ℝ :=
  -(-1 + lam₁ / τ + (a * lam₃ * V / τ) * (glyc V + V * g')) / (a * V * glyc V)

@[simp, grind =]
theorem boundaryPenaltyMultiplier_apply (a τ : ℝ) (glyc : ℝ → ℝ) (V g' lam₁ lam₃ : ℝ) :
    boundaryPenaltyMultiplier a τ glyc V g' lam₁ lam₃ =
      -(-1 + lam₁ / τ + (a * lam₃ * V / τ) * (glyc V + V * g')) / (a * V * glyc V) := rfl

/-- Exact solve for `η` from `φ'(t) = 0` whenever `a * V * glyc(V) ≠ 0`. -/
theorem eta_eq_of_switching_deriv_zero
    {a τ V g' lam₁ lam₃ η : ℝ} {glyc : ℝ → ℝ}
    (hden : a * V * glyc V ≠ 0)
    (hzero : -1 + lam₁ / τ + (a * lam₃ * V / τ) * (glyc V + V * g') + a * η * V * glyc V = 0) :
    η = boundaryPenaltyMultiplier a τ glyc V g' lam₁ lam₃ := by
  rw [boundaryPenaltyMultiplier_apply]
  have hlin : a * η * V * glyc V =
      -(-1 + lam₁ / τ + (a * lam₃ * V / τ) * (glyc V + V * g')) := by
    linarith
  calc η = (a * η * V * glyc V) / (a * V * glyc V) := by
        rw [show a * η * V * glyc V = η * (a * V * glyc V) by ring, mul_div_cancel_right₀ _ hden]
    _ = -(-1 + lam₁ / τ + (a * lam₃ * V / τ) * (glyc V + V * g')) / (a * V * glyc V) := by
        rw [hlin]

/-- Drift (control-independent) term in the second derivative `φ''(t)` on an interior singular arc
where `η = 0` and `λ₃` is constant. -/
noncomputable def interiorSingularDriftTerm (a : ℝ) (glyc : ℝ → ℝ) (g' g'' lam₁ lam₃ V τ : ℝ) :
    ℝ :=
  -1 / τ + lam₁ / τ ^ 2 - (a * lam₃ * V / τ ^ 2) * (glyc V + 3 * V * g' + V ^ 2 * g'')

/-- Control coefficient `∂/∂f (d²φ / dt²) = (a * λ₃ / τ) * (2 glyc(V) + 4 V g' + V² g'')` in
`φ''(t)` on an interior singular arc (GLC expression, Section 4.3 lines 880–882). -/
noncomputable def interiorSingularControlCoeff (a : ℝ) (glyc : ℝ → ℝ) (g' g'' lam₃ V τ : ℝ) : ℝ :=
  (a * lam₃ / τ) * (2 * glyc V + 4 * V * g' + V ^ 2 * g'')

/-- Interior singular control `f_singular` solving `φ''(t) = 0` when
`interiorSingularControlCoeff ≠ 0` (Section 4.3, line 822). -/
noncomputable def interiorSingularForce (a : ℝ) (glyc : ℝ → ℝ) (g' g'' lam₁ lam₃ V τ : ℝ) : ℝ :=
  -interiorSingularDriftTerm a glyc g' g'' lam₁ lam₃ V τ /
    interiorSingularControlCoeff a glyc g' g'' lam₃ V τ

@[simp, grind =]
theorem interiorSingularDriftTerm_apply (a : ℝ) (glyc : ℝ → ℝ) (g' g'' lam₁ lam₃ V τ : ℝ) :
    interiorSingularDriftTerm a glyc g' g'' lam₁ lam₃ V τ =
      -1 / τ + lam₁ / τ ^ 2 - (a * lam₃ * V / τ ^ 2) * (glyc V + 3 * V * g' + V ^ 2 * g'') := rfl

@[simp, grind =]
theorem interiorSingularControlCoeff_apply (a : ℝ) (glyc : ℝ → ℝ) (g' g'' lam₃ V τ : ℝ) :
    interiorSingularControlCoeff a glyc g' g'' lam₃ V τ =
      (a * lam₃ / τ) * (2 * glyc V + 4 * V * g' + V ^ 2 * g'') := rfl

@[simp, grind =]
theorem interiorSingularForce_apply (a : ℝ) (glyc : ℝ → ℝ) (g' g'' lam₁ lam₃ V τ : ℝ) :
    interiorSingularForce a glyc g' g'' lam₁ lam₃ V τ =
      -interiorSingularDriftTerm a glyc g' g'' lam₁ lam₃ V τ /
        interiorSingularControlCoeff a glyc g' g'' lam₃ V τ := rfl

/-- **Second derivative `φ''(t)` on an interior arc (`η = 0`, `λ₃` constant):**
computes the exact derivative of `φ'(s)` and identifies its affine dependence on `f_t`. -/
theorem hasDerivAt_runnerSwitchingFnDeriv
    {a τ lam₃₀ : ℝ} (hτ : τ ≠ 0)
    {glyc g' V lam₁ : ℝ → ℝ} {t f_t g''_t : ℝ}
    (hV : HasDerivAt V (f_t - V t / τ) t)
    (hlam1 : HasDerivAt lam₁
      (-(1 - lam₁ t / τ - lam₃₀ * a * f_t * V t * g' (V t) -
        lam₃₀ * a * f_t * glyc (V t))) t)
    (hg : HasDerivAt glyc (g' (V t)) (V t))
    (hg' : HasDerivAt g' g''_t (V t)) :
    HasDerivAt
      (fun s ↦ -1 + lam₁ s / τ + (a * lam₃₀ * V s / τ) * (glyc (V s) + V s * g' (V s)))
      (interiorSingularDriftTerm a glyc (g' (V t)) g''_t (lam₁ t) lam₃₀ (V t) τ +
        interiorSingularControlCoeff a glyc (g' (V t)) g''_t lam₃₀ (V t) τ * f_t) t := by
  have h1 : HasDerivAt (fun s ↦ -1 + lam₁ s / τ)
      ((-(1 - lam₁ t / τ - lam₃₀ * a * f_t * V t * g' (V t) -
        lam₃₀ * a * f_t * glyc (V t))) / τ) t :=
    (hlam1.div_const τ).const_add (-1)
  have hgV : HasDerivAt (fun s ↦ glyc (V s)) (g' (V t) * (f_t - V t / τ)) t := hg.comp t hV
  have hg'V : HasDerivAt (fun s ↦ g' (V s)) (g''_t * (f_t - V t / τ)) t := hg'.comp t hV
  have hVg'V : HasDerivAt (fun s ↦ V s * g' (V s))
      ((f_t - V t / τ) * g' (V t) + V t * (g''_t * (f_t - V t / τ))) t := hV.mul hg'V
  have h2 : HasDerivAt
      (fun s ↦ (a * lam₃₀ * V s / τ) * (glyc (V s) + V s * g' (V s)))
      ((a * lam₃₀ * (f_t - V t / τ) / τ) * (glyc (V t) + V t * g' (V t)) +
        (a * lam₃₀ * V t / τ) *
          (g' (V t) * (f_t - V t / τ) +
            ((f_t - V t / τ) * g' (V t) + V t * (g''_t * (f_t - V t / τ))))) t :=
    (((hV.const_mul (a * lam₃₀)).div_const τ).mul (hgV.add hVg'V))
  refine (h1.add h2).congr_deriv ?_
  rw [interiorSingularDriftTerm_apply, interiorSingularControlCoeff_apply]
  field_simp [hτ]; ring

/-- Identification of the geometric factor `2 glyc(v) + 4 v g'(v) + v² g''(v)` with
`d²/dv² (v² * glyc(v))`. -/
private lemma deriv_deriv_sq_mul_eq {glyc g' : ℝ → ℝ} {v₀ g''_val : ℝ}
    (hg : ∀ v, HasDerivAt glyc (g' v) v) (hg' : HasDerivAt g' g''_val v₀) :
    deriv (deriv (fun v ↦ v ^ 2 * glyc v)) v₀ =
      2 * glyc v₀ + 4 * v₀ * g' v₀ + v₀ ^ 2 * g''_val := by
  have hd1 : ∀ v : ℝ,
      HasDerivAt (fun u ↦ u ^ 2 * glyc u) (2 * v * glyc v + v ^ 2 * g' v) v := fun v ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
    exact (hp.mul (hg v)).congr_deriv (by ring)
  have hfun : deriv (fun v ↦ v ^ 2 * glyc v) = fun v ↦ 2 * v * glyc v + v ^ 2 * g' v := by
    ext v; exact (hd1 v).deriv
  have hd2 : HasDerivAt (fun v ↦ 2 * v * glyc v + v ^ 2 * g' v)
      (((2 * 1) * glyc v₀ + (2 * v₀) * g' v₀) + ((2 * v₀) * g' v₀ + v₀ ^ 2 * g''_val)) v₀ := by
    have hp1 : HasDerivAt (fun v : ℝ ↦ 2 * v) (2 * 1) v₀ := (hasDerivAt_id' v₀).const_mul 2
    have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * v₀) v₀ := by simpa using hasDerivAt_pow 2 v₀
    exact (hp1.mul (hg v₀)).add (hp2.mul hg')
  rw [hfun, hd2.deriv]; ring

/-- **Generalized Legendre–Clebsch (GLC) condition (Section 4.3, lines 880–882):**
if `0 ≤ a`, `0 < τ`, `0 ≤ λ₃`, and `0 ≤ d²/dv² (v² glyc(v))`, then
`0 ≤ ∂/∂f (d²φ/dt²) = interiorSingularControlCoeff`. -/
theorem glc_nonneg_of_deriv_deriv_sq_mul_nonneg
    {a τ lam₃ v₀ : ℝ} {glyc g' : ℝ → ℝ} {g''_val : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ) (hlam3 : 0 ≤ lam₃)
    (hg : ∀ v, HasDerivAt glyc (g' v) v) (hg' : HasDerivAt g' g''_val v₀)
    (hconv : 0 ≤ deriv (deriv (fun v ↦ v ^ 2 * glyc v)) v₀) :
    0 ≤ interiorSingularControlCoeff a glyc (g' v₀) g''_val lam₃ v₀ τ := by
  rw [interiorSingularControlCoeff_apply, ← deriv_deriv_sq_mul_eq hg hg']
  exact mul_nonneg (div_nonneg (mul_nonneg ha hlam3) hτ.le) hconv

/-- **Strict GLC verification for `glycVLa`** (`FuelAndBenchmarks.lean`): for all `0 < α`,
`0 < a`, `0 < τ`, and `0 < λ₃`, the GLC control coefficient satisfies
`0 < a * λ₃ / (5 * τ) ≤ interiorSingularControlCoeff`. -/
theorem glc_pos_glycVLa
    {α a τ lam₃ : ℝ} (hα : 0 < α) (ha : 0 < a) (hτ : 0 < τ) (hlam3 : 0 < lam₃) (vvmax v₀ : ℝ) :
    let g := glycVLa α vvmax
    0 < a * lam₃ / (5 * τ) ∧
      a * lam₃ / (5 * τ) ≤
        interiorSingularControlCoeff a g (deriv g v₀) (deriv (deriv g) v₀) lam₃ v₀ τ := by
  intro g
  have hcd : ContDiff ℝ ⊤ g := contDiff_glycVLa hα vvmax
  have hg : ∀ v, HasDerivAt g (deriv g v) v := fun v ↦
    (hcd.differentiable (by simp) v).hasDerivAt
  have hg' : HasDerivAt (deriv g) (deriv (deriv g) v₀) v₀ :=
    ((hcd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).differentiable_deriv_two v₀).hasDerivAt
  have hlb := one_div_five_le_deriv_deriv_sq_mul_glycVLa hα vvmax v₀
  rw [interiorSingularControlCoeff_apply, ← deriv_deriv_sq_mul_eq hg hg']
  refine ⟨by positivity, ?_⟩
  have hmul : (a * lam₃ / τ) * (1 / 5) ≤
      (a * lam₃ / τ) * deriv (deriv (fun v ↦ v ^ 2 * g v)) v₀ :=
    mul_le_mul_of_nonneg_left hlb (by positivity)
  linarith [show a * lam₃ / (5 * τ) = (a * lam₃ / τ) * (1 / 5) by ring]

/-- Solving `φ''(t) = 0` for `f = interiorSingularForce` when the GLC coefficient is nonzero. -/
theorem interiorSingularForce_eq_zero_iff
    {a : ℝ} {glyc : ℝ → ℝ} {g' g'' lam₁ lam₃ V τ f : ℝ}
    (hcoeff : interiorSingularControlCoeff a glyc g' g'' lam₃ V τ ≠ 0) :
    interiorSingularDriftTerm a glyc g' g'' lam₁ lam₃ V τ +
        interiorSingularControlCoeff a glyc g' g'' lam₃ V τ * f = 0 ↔
      f = interiorSingularForce a glyc g' g'' lam₁ lam₃ V τ := by
  rw [interiorSingularForce_apply]
  constructor
  · intro h
    have hf : interiorSingularControlCoeff a glyc g' g'' lam₃ V τ * f =
        -interiorSingularDriftTerm a glyc g' g'' lam₁ lam₃ V τ := by linarith
    calc f = (interiorSingularControlCoeff a glyc g' g'' lam₃ V τ * f) /
          interiorSingularControlCoeff a glyc g' g'' lam₃ V τ := by field_simp [hcoeff]
      _ = -interiorSingularDriftTerm a glyc g' g'' lam₁ lam₃ V τ /
          interiorSingularControlCoeff a glyc g' g'' lam₃ V τ := by rw [hf]
  · rintro rfl
    field_simp [hcoeff]; ring

end SingularArcs

/-! ### Large-horizon non-maximum-force theorem and Kipchoge short-horizon witness -/

section GlobalStructure

/-- If `η = 0` everywhere on `[0, T]` and `λ₃(T) = 0`, then any solution of
`IsRunnerAdjointSystem` satisfies `λ₃ ≡ 0` and
`φ(t) = λ₁(t) = τ * (1 - exp ((t - T) / τ))`, which is strictly positive on `[0, T)`. -/
private lemma eta_ae_zero_lam3_terminal_zero_explicit
    {τ a c₃ c₄ d T : ℝ} (hτ : 0 < τ)
    {glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η)
    (hη_zero : ∀ᵐ t ∂volume.restrict (Icc 0 T), η t = 0) (hlam3T : lam₃ T = 0) :
    (∀ t ∈ Icc 0 T, lam₃ t = 0) ∧
      (∀ t ∈ Icc 0 T, lam₁ t = τ * (1 - Real.exp ((t - T) / τ)) ∧
        runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t) =
          τ * (1 - Real.exp ((t - T) / τ))) ∧
      (∀ t ∈ Ico 0 T, 0 < runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t)) := by
  have hlam2 := lam2_eq_zero_on hadj
  rcases hadj with ⟨hT, hlam1_ac, _, hlam3_ac, _, _, hlam1_d, _, hlam3_d, _, _, _, hlam1T, _, _⟩
  have hlam3_d0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt lam₃ 0 t := by
    filter_upwards [hlam3_d, hη_zero] with t ht hηt
    simpa only [hηt, neg_zero] using ht
  have hlam3 : ∀ t ∈ Icc 0 T, lam₃ t = 0 :=
    eq_zero_of_ac_ae_hasDerivAt_zero hT hlam3_ac hlam3_d0 hlam3T
  have hexp_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-r / τ)) 0 T :=
    ((LipschitzWith.id.lipschitzOnWith
      (s := uIcc 0 T)).absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := fun r ↦ Real.exp (-r / τ))
      fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_id.neg.div_const τ)).contDiffAt
  have hprod_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-r / τ) * lam₁ r) 0 T :=
    (hexp_ac.prodMk hlam1_ac).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hprod_d : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun u ↦ Real.exp (-u / τ) * lam₁ u) (-Real.exp (-r / τ)) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hlam1_d] with r hr hrm
    have hd_exp : HasDerivAt (fun u ↦ Real.exp (-u / τ)) (Real.exp (-r / τ) * (-1 / τ)) r :=
      (((hasDerivAt_id' r).neg.div_const τ).exp).congr_deriv
        (by dsimp only [Pi.neg_apply])
    have h_lam1_simp : HasDerivAt lam₁ (lam₁ r / τ - 1) r := by
      have h_raw := hr hrm
      rw [hlam2 r hrm, hlam3 r hrm] at h_raw
      exact h_raw.congr_deriv (by ring)
    exact (hd_exp.mul h_lam1_simp).congr_deriv (by ring)
  have hlam1_eq : ∀ t ∈ Icc 0 T, lam₁ t = τ * (1 - Real.exp ((t - T) / τ)) := by
    intro t ht
    have hsub : uIcc t T ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1
    have hftc := (hprod_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hprod_d] with r hr hrt
      rw [uIoc_of_le ht.2] at hrt
      exact hr ⟨ht.1.trans hrt.1.le, hrt.2⟩)
    have hint_eval : ∫ r in t..T, (-Real.exp (-r / τ)) =
        τ * Real.exp (-T / τ) - τ * Real.exp (-t / τ) := by
      have hd_anti : ∀ r ∈ uIcc t T,
          HasDerivAt (fun u ↦ τ * Real.exp (-u / τ)) (-Real.exp (-r / τ)) r := fun r _ ↦ by
        have h1 : HasDerivAt (fun u ↦ Real.exp (-u / τ)) (Real.exp (-r / τ) * (-1 / τ)) r :=
          (((hasDerivAt_id' r).neg.div_const τ).exp).congr_deriv
            (by dsimp only [Pi.neg_apply])
        exact (h1.const_mul τ).congr_deriv (by field_simp [hτ.ne'])
      have hi : IntervalIntegrable (fun r ↦ -Real.exp (-r / τ)) volume t T :=
        ((Real.continuous_exp.comp (continuous_id.neg.div_const τ)).neg).intervalIntegrable t T
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_anti hi
    rw [hlam1T, mul_zero, zero_sub, hint_eval] at hftc
    have hmul : Real.exp (-t / τ) * lam₁ t = τ * Real.exp (-t / τ) - τ * Real.exp (-T / τ) := by
      linarith
    have hexp1 : Real.exp (t / τ) * Real.exp (-t / τ) = 1 := by
      rw [← Real.exp_add, show t / τ + -t / τ = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (t / τ) * Real.exp (-T / τ) = Real.exp ((t - T) / τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc lam₁ t = Real.exp (t / τ) * (Real.exp (-t / τ) * lam₁ t) := by
          rw [← mul_assoc, hexp1, one_mul]
      _ = Real.exp (t / τ) * (τ * Real.exp (-t / τ) - τ * Real.exp (-T / τ)) := by rw [hmul]
      _ = τ * (Real.exp (t / τ) * Real.exp (-t / τ) - Real.exp (t / τ) * Real.exp (-T / τ)) := by
          ring
      _ = τ * (1 - Real.exp ((t - T) / τ)) := by rw [hexp1, hexp2]
  refine ⟨hlam3, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hlam1_eq t ht
    refine ⟨h1, ?_⟩
    rw [runnerSwitchingFn_apply, hlam3 t ht, h1]; ring
  · have htm : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    rw [runnerSwitchingFn_apply, hlam3 t htm, hlam1_eq t htm, zero_mul, zero_mul, zero_mul,
      sub_zero]
    have hlt : Real.exp ((t - T) / τ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr ht.2) hτ)
    exact mul_pos hτ (sub_pos.mpr hlt)

/-- If `η = 0` everywhere on `[0, T]` and `λ₃(T) = 0`, then any solution of
`IsRunnerAdjointSystem` satisfies `λ₃ ≡ 0` and
`φ(t) = λ₁(t) = τ * (1 - exp ((t - T) / τ))`, which is strictly positive on `[0, T)`. -/
theorem eta_zero_lam3_terminal_zero_explicit
    {τ a c₃ c₄ d T : ℝ} (hτ : 0 < τ)
    {glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η)
    (hη_zero : ∀ t ∈ Icc 0 T, η t = 0) (hlam3T : lam₃ T = 0) :
    (∀ t ∈ Icc 0 T, lam₃ t = 0) ∧
      (∀ t ∈ Icc 0 T, lam₁ t = τ * (1 - Real.exp ((t - T) / τ)) ∧
        runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t) =
          τ * (1 - Real.exp ((t - T) / τ))) ∧
      (∀ t ∈ Ico 0 T, 0 < runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t)) :=
  eta_ae_zero_lam3_terminal_zero_explicit hτ hadj
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hη_zero)) hlam3T

/-- **Large-horizon impossibility of constant maximal force `f =ᵐ f_max`** when `0 ≤ T`,
`0 < τ, a, f_max, g_min`, and `glyc ≥ g_min > 0` on `[0, V₀ + f_max * τ]`: for
`T > τ + (E_G0 + c₃ * (N₀ + ∫ 0..T s)) / ((1 / 2) * a * f_max ^ 2 * τ * g_min)`, `f` violates
`E_G(T) ≥ 0` and cannot lie in `admissibleRunnerForces` (Section 4.3, line 964). -/
theorem not_admissible_fmax_of_large_horizon
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max g_min T : ℝ} {glyc s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (ha : 0 < a) (hf_max : 0 < f_max)
    (hc₃ : 0 ≤ c₃) (hd : 0 ≤ d)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀) (hg_pos : 0 < g_min) (hglyc : Continuous glyc)
    (hglyc_lb : ∀ v ∈ Icc 0 (V₀ + f_max * τ), g_min ≤ glyc v)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hT_big : τ + (E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r)) /
        ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) < T)
    (hf_eq : f =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ f_max) :
    f ∉ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s := by
  intro hadm
  rcases lt_or_ge E_G0 0 with hEG0_neg | hEG0_nn
  · have h0 := hadm.2.2.2 0 ⟨le_rfl, hT⟩
    rw [runnerGlycogenEnergy_zero] at h0
    linarith
  have hκ : 0 < (1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min := by positivity
  have hs_int_nn : 0 ≤ ∫ r in (0 : ℝ)..T, s r :=
    intervalIntegral.integral_nonneg_of_ae_restrict hT hs₀
  have hup_nn : 0 ≤ E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r) := by positivity
  have hτ_lt_T : τ < T := by
    have hdiv_nn : 0 ≤ (E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r)) /
        ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) := div_nonneg hup_nn hκ.le
    linarith
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hEG_congr := runnerGlycogenEnergy_congr_ae (τ := τ) (a := a) (c₃ := c₃) (c₄ := c₄) (d := d)
    (V₀ := V₀) (E_G0 := E_G0) (N₀ := N₀) (glyc := glyc) (ae_eq_refl s) hf_eq hT_mem
  have hEG_T_nn : 0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s (fun _ ↦ f_max) T :=
    hEG_congr ▸ hadm.2.2.2 T hT_mem
  let Vc := runnerVelocity τ V₀ (fun _ : ℝ ↦ f_max)
  let N := runnerNutrition d c₄ N₀ s
  have hVc_int : IntegrableOn (fun _ : ℝ ↦ f_max) (Icc 0 T) :=
    (continuousOn_const (c := f_max)).integrableOn_Icc
  have hVc_cont : ContinuousOn Vc (Icc 0 T) := continuousOn_runnerVelocity hT hτ hVc_int
  have hN_cont : ContinuousOn N (Icc 0 T) := continuousOn_runnerNutrition hT hs
  have hVc_range : ∀ r ∈ Icc 0 T, Vc r ∈ Icc 0 (V₀ + f_max * τ) := fun r hr ↦
    ⟨runnerVelocity_nonneg hV₀ (Eventually.of_forall fun _ ↦ hf_max.le) r hr,
      runnerVelocity_le_of_ae_le hτ hV₀ hf_max.le hVc_int
        (Eventually.of_forall fun _ ↦ le_rfl) r hr⟩
  have hW_cont : ContinuousOn (fun r ↦ a * f_max * Vc r * glyc (Vc r)) (Icc 0 T) :=
    ((continuousOn_const (c := a * f_max)).mul hVc_cont).mul
      (hglyc.comp_continuousOn hVc_cont)
  have hi_up : IntervalIntegrable (fun r ↦ c₃ * nutritionUptake c₄ (N r)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul
        hN_cont)).integrableOn_Icc)
  have hi_W : IntervalIntegrable (fun r ↦ a * f_max * Vc r * glyc (Vc r)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hW_cont.integrableOn_Icc
  have hup_bd : ∫ r in (0 : ℝ)..T, c₃ * nutritionUptake c₄ (N r) ≤
      c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_nutritionUptake_le_add_integral_source hT hd hN₀ hs hs₀) hc₃
  have hW_0τ : 0 ≤ ∫ r in (0 : ℝ)..τ, a * f_max * Vc r * glyc (Vc r) := by
    refine intervalIntegral.integral_nonneg hτ.le fun r hr ↦ ?_
    have hrm : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hτ_lt_T.le⟩
    have hVr := hVc_range r hrm
    have hg := hglyc_lb (Vc r) hVr
    exact mul_nonneg (mul_nonneg (mul_nonneg ha.le hf_max.le) hVr.1) (hg_pos.le.trans hg)
  have hexp_n1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (1 / 2 : ℝ)⁻¹ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) h2
  have hW_τT : (T - τ) * ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) ≤
      ∫ r in τ..T, a * f_max * Vc r * glyc (Vc r) := by
    have hi_W_τT : IntervalIntegrable (fun r ↦ a * f_max * Vc r * glyc (Vc r)) volume τ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ_lt_T.le).mpr
        (hW_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_left hτ.le))
    have hmono := intervalIntegral.integral_mono_on hτ_lt_T.le
      (intervalIntegrable_const (c := (1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min)) hi_W_τT
      fun r hr ↦ by
        have hrm : r ∈ Icc 0 T := ⟨hτ.le.trans hr.1, hr.2⟩
        have hVr := hVc_range r hrm
        have hg := hglyc_lb (Vc r) hVr
        have hexp_le : Real.exp (-r / τ) ≤ 1 / 2 := by
          have hdiv : -r / τ ≤ -1 := by rw [div_le_iff₀ hτ]; linarith [hr.1]
          exact (Real.exp_le_exp.mpr hdiv).trans hexp_n1
        have hVc_eq : Vc r = V₀ * Real.exp (-r / τ) + f_max * τ * (1 - Real.exp (-r / τ)) :=
          runnerVelocity_const hτ.ne' V₀ f_max r
        have hVc_lb : (1 / 2 : ℝ) * f_max * τ ≤ Vc r := by
          have h1 : 0 ≤ V₀ * Real.exp (-r / τ) := mul_nonneg hV₀ (Real.exp_nonneg _)
          have h2 : f_max * τ * (1 / 2) ≤ f_max * τ * (1 - Real.exp (-r / τ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hf_max.le hτ.le)
          linarith
        have hstep1 : a * f_max * ((1 / 2 : ℝ) * f_max * τ) * g_min ≤
            a * f_max * Vc r * g_min :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hVc_lb (mul_nonneg ha.le hf_max.le)) hg_pos.le
        have hstep2 : a * f_max * Vc r * g_min ≤ a * f_max * Vc r * glyc (Vc r) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg ha.le hf_max.le) hVr.1)
        linarith [show (1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min =
          a * f_max * ((1 / 2 : ℝ) * f_max * τ) * g_min by ring]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hi_W_0τ : IntervalIntegrable (fun r ↦ a * f_max * Vc r * glyc (Vc r)) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mpr
      (hW_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_right hτ_lt_T.le))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_W_0τ
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ_lt_T.le).mpr
      (hW_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_left hτ.le)))
  rw [runnerGlycogenEnergy_apply, intervalIntegral.integral_sub hi_up hi_W] at hEG_T_nn
  have hT_mul : E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r) <
      (T - τ) * ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) := by
    have h1 : (E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r)) /
        ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) < T - τ := by linarith
    exact (div_lt_iff₀ hκ).mp h1
  linarith

private lemma not_ae_eta_zero_and_lam3_terminal_zero_of_large_horizon
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max g_min T : ℝ}
    {glyc g' s V E_F E_G N f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hf_max : 0 < f_max)
    (hc₃ : 0 ≤ c₃) (hd : 0 ≤ d)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀) (hg_pos : 0 < g_min) (hglyc : Continuous glyc)
    (hglyc_lb : ∀ v ∈ Icc 0 (V₀ + f_max * τ), g_min ≤ glyc v)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hT_big : τ + (E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r)) /
        ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) < T)
    (hf_adm : f ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s)
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMaxOn (fun u ↦ runnerLagrangian τ a c₃ c₄ d glyc s t
        (V t) (E_F t) (E_G t) (N t) (lam₁ t) (lam₂ t) (lam₃ t) (lam₄ t) (η t) u)
        (Icc 0 f_max) (f t))
    (hη_zero : ∀ᵐ t ∂volume.restrict (Icc 0 T), η t = 0) (hlam3T : lam₃ T = 0) : False := by
  have hlam2 := lam2_eq_zero_on hadj
  have hφ_pos := (eta_ae_zero_lam3_terminal_zero_explicit hτ hadj hη_zero hlam3T).2.2
  have hne_T : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≠ T :=
    ae_restrict_of_ae (ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ T} = 0))
  have hf_eq : f =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ f_max := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_T, hf_adm.2.1, hmax]
      with t ht hne hft hmt
    have hco : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    rw [hlam2 t ht] at hmt
    exact ((isMaxOn_runnerLagrangian_Icc_iff hf_max glyc s t (V t) (E_F t) (E_G t) (N t)
      (lam₁ t) (lam₃ t) (lam₄ t) (η t) (f t)).mp ⟨hmt, hft⟩).1 (hφ_pos t hco)
  exact not_admissible_fmax_of_large_horizon hadj.1 hτ ha hf_max hc₃ hd hV₀ hN₀ hg_pos
    hglyc hglyc_lb hs hs₀ hT_big hf_eq hf_adm

/-- **Large-horizon impossibility of `η ≡ 0` with `λ₃(T) = 0` (Section 4.3, lines 803, 909, 964):**
above the glycogen-depletion horizon threshold `hT_big`, no admissible pair `(f, λ, η)` satisfying
`IsRunnerAdjointSystem` and a.e. Lagrangian maximization on `[0, f_max]` can satisfy both
`η ≡ 0` on `[0, T]` and `λ₃(T) = 0`. -/
theorem not_eta_zero_and_lam3_terminal_zero_of_large_horizon
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max g_min T : ℝ}
    {glyc g' s V E_F E_G N f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hf_max : 0 < f_max)
    (hc₃ : 0 ≤ c₃) (hd : 0 ≤ d)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀) (hg_pos : 0 < g_min) (hglyc : Continuous glyc)
    (hglyc_lb : ∀ v ∈ Icc 0 (V₀ + f_max * τ), g_min ≤ glyc v)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hT_big : τ + (E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r)) /
        ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) < T)
    (hf_adm : f ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s)
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMaxOn (fun u ↦ runnerLagrangian τ a c₃ c₄ d glyc s t
        (V t) (E_F t) (E_G t) (N t) (lam₁ t) (lam₂ t) (lam₃ t) (lam₄ t) (η t) u)
        (Icc 0 f_max) (f t)) :
    ¬ ((∀ t ∈ Icc 0 T, η t = 0) ∧ lam₃ T = 0) := fun ⟨hη_zero, hlam3T⟩ ↦
  not_ae_eta_zero_and_lam3_terminal_zero_of_large_horizon hτ ha hf_max hc₃ hd hV₀ hN₀ hg_pos
    hglyc hglyc_lb hs hs₀ hT_big hf_adm hadj hmax
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hη_zero)) hlam3T

/-- **Large-horizon necessity of reaching zero glycogen before terminal time `T` when `λ₃(T) = 0`:**
above the glycogen-depletion horizon threshold `hT_big`, no admissible PMP process can keep
`E_G(t) > 0` on the entire half-open interval `[0, T)` while also having `λ₃(T) = 0`. -/
theorem not_pos_glycogen_Ico_and_lam3_terminal_zero_of_large_horizon
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max g_min T : ℝ}
    {glyc g' s V E_F E_G N f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hf_max : 0 < f_max)
    (hc₃ : 0 ≤ c₃) (hd : 0 ≤ d)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀) (hg_pos : 0 < g_min) (hglyc : Continuous glyc)
    (hglyc_lb : ∀ v ∈ Icc 0 (V₀ + f_max * τ), g_min ≤ glyc v)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hT_big : τ + (E_G0 + c₃ * (N₀ + ∫ r in (0 : ℝ)..T, s r)) /
        ((1 / 2 : ℝ) * a * f_max ^ 2 * τ * g_min) < T)
    (hf_adm : f ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s)
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMaxOn (fun u ↦ runnerLagrangian τ a c₃ c₄ d glyc s t
        (V t) (E_F t) (E_G t) (N t) (lam₁ t) (lam₂ t) (lam₃ t) (lam₄ t) (η t) u)
        (Icc 0 f_max) (f t)) :
    ¬ ((∀ t ∈ Ico 0 T, 0 < E_G t) ∧ lam₃ T = 0) := by
  rintro ⟨hEG_pos, hlam3T⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hcomp, _, _, _⟩ := hadj
  have hne_T : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≠ T :=
    ae_restrict_of_ae (ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ T} = 0))
  have hη_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), η t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_T] with t ht hne
    exact hcomp t ht (hEG_pos t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩)
  exact not_ae_eta_zero_and_lam3_terminal_zero_of_large_horizon hτ ha hf_max hc₃ hd hV₀ hN₀
    hg_pos hglyc hglyc_lb hs hs₀ hT_big hf_adm hadj hmax hη_ae hlam3T

/-- **Initial maximum-force sub-arc (Section 4.3, line 964):** when `V(0) = 0` and `λ₁(0) > 0`,
continuity of `V`, `glyc`, `λ₁`, and `λ₃` on `[0, T]` forces the switching function `φ` to remain
strictly positive on an initial interval `[0, δ]` (`0 < δ ≤ T`), so any a.e. admissible
Lagrangian-maximizing force satisfies `f = f_max` almost everywhere on `[0, δ]`. -/
theorem exists_initial_max_force_subarc
    {τ a c₃ c₄ d f_max T : ℝ}
    {glyc g' s V E_F E_G N f lam₁ lam₂ lam₃ lam₄ η : ℝ → ℝ}
    (hT : 0 < T) (hf_max : 0 < f_max)
    (hglyc : Continuous glyc) (hV_cont : ContinuousOn V (Icc 0 T)) (hV0 : V 0 = 0)
    (hadj : IsRunnerAdjointSystem τ a c₃ c₄ d T glyc g' V E_G f lam₁ lam₂ lam₃ lam₄ η)
    (hlam1_0 : 0 < lam₁ 0)
    (hf_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), f t ∈ Icc 0 f_max)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMaxOn (fun u ↦ runnerLagrangian τ a c₃ c₄ d glyc s t
        (V t) (E_F t) (E_G t) (N t) (lam₁ t) (lam₂ t) (lam₃ t) (lam₄ t) (η t) u)
        (Icc 0 f_max) (f t)) :
    ∃ δ ∈ Ioc 0 T,
      (∀ t ∈ Icc 0 δ, 0 < runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t)) ∧
        f =ᵐ[volume.restrict (Icc 0 δ)] fun _ ↦ f_max := by
  have hlam2 := lam2_eq_zero_on hadj
  have ⟨_, hlam1_ac, _, hlam3_ac, _, _, _, _, _, _, _, _, _, _, _⟩ := hadj
  have hlam1_cont : ContinuousOn lam₁ (Icc 0 T) := uIcc_of_le hT.le ▸ hlam1_ac.continuousOn'
  have hlam3_cont : ContinuousOn lam₃ (Icc 0 T) := uIcc_of_le hT.le ▸ hlam3_ac.continuousOn'
  let φ : ℝ → ℝ := fun t ↦ runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t)
  have hφ_cont : ContinuousOn φ (Icc 0 T) := by
    have hfun : φ = fun t ↦ lam₁ t - lam₃ t * a * V t * glyc (V t) := by
      ext t; exact runnerSwitchingFn_apply a glyc (V t) (lam₁ t) (lam₃ t)
    rw [hfun]
    exact hlam1_cont.sub
      (((hlam3_cont.mul continuousOn_const).mul hV_cont).mul (hglyc.comp_continuousOn hV_cont))
  have hφ0 : φ 0 = lam₁ 0 := by
    dsimp [φ]; rw [hV0, runnerSwitchingFn_zero_velocity]
  have hφ_at0 : ContinuousWithinAt φ (Icc 0 T) 0 := hφ_cont 0 ⟨le_rfl, hT.le⟩
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousWithinAt_iff.mp hφ_at0 (lam₁ 0 / 2) (half_pos hlam1_0)
  let δ : ℝ := min T (r / 2)
  have hδ_pos : 0 < δ := lt_min hT (half_pos hr_pos)
  have hδ_le : δ ≤ T := min_le_left _ _
  have hφ_pos : ∀ t ∈ Icc 0 δ, 0 < runnerSwitchingFn a glyc (V t) (lam₁ t) (lam₃ t) := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hδ_le⟩
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2.trans (min_le_right T (r / 2))]
    have hclose := hr htT hdist
    rw [Real.dist_eq, hφ0, abs_lt] at hclose
    exact show 0 < φ t by linarith [hclose.1]
  refine ⟨δ, ⟨hδ_pos, hδ_le⟩, hφ_pos, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hδ_le) hf_mem,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hδ_le) hmax]
    with t ht hft hmt
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hδ_le⟩
  rw [hlam2 t htT] at hmt
  exact ((isMaxOn_runnerLagrangian_Icc_iff hf_max glyc s t (V t) (E_F t) (E_G t) (N t)
    (lam₁ t) (lam₃ t) (lam₄ t) (η t) (f t)).mp ⟨hmt, hft⟩).1 (hφ_pos t ht)

/-- **Concrete Kipchoge large-horizon impossibility of constant maximal force:** on the full
two-hour Kipchoge horizon `T = 120` min with `glycGood kipchogeVVO2Max` and zero in-race nutrition
`s = 0`, constant maximal propulsive force `f ≡ kipchogeMaxForce` depletes glycogen well before
`T` and is therefore not in `admissibleRunnerForces` (Section 4.3, line 964). -/
theorem kipchoge_not_admissible_fmax :
    (fun _ : ℝ ↦ kipchogeMaxForce) ∉
      admissibleRunnerForces kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0
        kipchogeMaxForce kipchogeHorizon (glycGood kipchogeVVO2Max) 0 := by
  refine not_admissible_fmax_of_large_horizon (g_min := 1 / 10)
    (by norm_num [kipchogeHorizon_def]) (by norm_num [kipchogeTau_def])
    (by norm_num [kipchogeUnitConv_def]) (by norm_num [kipchogeMaxForce_def])
    (by norm_num [kipchogeMassConv_def]) (by norm_num [kipchogeLossRate_def])
    le_rfl le_rfl (by norm_num)
    (by rw [glycGood_def]; exact continuous_glycVLa zero_lt_one kipchogeVVO2Max)
    (fun v _ ↦ (glycVLa_mem_Ico zero_lt_one kipchogeVVO2Max v).1)
    integrableOn_zero (Eventually.of_forall fun _ ↦ le_rfl) ?_ EventuallyEq.rfl
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero, mul_zero]
  norm_num [kipchogeTau_def, kipchogeInitGlycogen_def, kipchogeUnitConv_def,
    kipchogeMaxForce_def, kipchogeHorizon_def]

/-- **Joint short-horizon Kipchoge ODE + PMP adjoint witness (`T = 1 / 240`, `f ≡ 36000`):**
on a short 15-second horizon where glycogen stays strictly positive (`E_G ≥ 54 > 0`), maximal
propulsive force `f ≡ kipchogeMaxForce` and zero nutrition `s = 0` satisfy `IsRunnerODESolution`,
`admissibleRunnerForces`, `IsRunnerAdjointSystem` (with `λ₁(t) = τ (1 - exp((t - T)/τ))`,
`λ₂ = λ₃ = λ₄ = η = 0`), pointwise `runnerLagrangian` maximization, and strictly positive
distance. -/
theorem kipchoge_short_horizon_adjoint_witness :
    let T : ℝ := 1 / 240
    let glyc := glycGood kipchogeVVO2Max
    let f : ℝ → ℝ := fun _ ↦ kipchogeMaxForce
    let s : ℝ → ℝ := 0
    let V := runnerVelocity kipchogeTau 0 f
    let E_G := runnerGlycogenEnergy kipchogeTau kipchogeUnitConv kipchogeMassConv
      kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen 0 glyc s f
    let E_F := runnerFatEnergy kipchogeTau kipchogeUnitConv 0 kipchogeInitFat glyc f
    let N := runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 s
    let lam₁ : ℝ → ℝ := fun t ↦ kipchogeTau * (1 - Real.exp ((t - T) / kipchogeTau))
    IsRunnerODESolution kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate T glyc s f V E_G E_F N ∧
      f ∈ admissibleRunnerForces kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0
        kipchogeMaxForce T glyc s ∧
      IsRunnerAdjointSystem kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate T glyc (deriv glyc) V E_G f lam₁ 0 0 0 0 ∧
      (∀ t ∈ Icc 0 T,
        IsMaxOn (fun u ↦ runnerLagrangian kipchogeTau kipchogeUnitConv kipchogeMassConv
            kipchogeUptakeRate kipchogeLossRate glyc s t
            (V t) (E_F t) (E_G t) (N t) (lam₁ t) 0 0 0 0 u)
          (Icc 0 kipchogeMaxForce) (f t) ∧ f t ∈ Icc 0 kipchogeMaxForce) ∧
      (∀ t ∈ Icc 0 T, 0 < E_G t ∧ 0 < E_F t) ∧
      0 < runnerDistance kipchogeTau 0 T f := by
  intro T glyc f s V E_G E_F N lam₁
  have hT : 0 ≤ T := by norm_num [T]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have ha : 0 ≤ kipchogeUnitConv := by norm_num [kipchogeUnitConv_def]
  have hf_max : 0 < kipchogeMaxForce := by norm_num [kipchogeMaxForce_def]
  have hglyc_cd : ContDiff ℝ ⊤ glyc := by
    dsimp [glyc]; rw [glycGood_def]; exact contDiff_glycVLa zero_lt_one kipchogeVVO2Max
  have hglyc : Continuous glyc := hglyc_cd.continuous
  have hs_int : IntegrableOn s (Icc 0 T) := integrableOn_zero
  have hf_int : IntegrableOn f (Icc 0 T) :=
    (continuousOn_const (c := kipchogeMaxForce)).integrableOn_Icc
  have hV_cont : ContinuousOn V (Icc 0 T) := continuousOn_runnerVelocity hT hτ hf_int
  have hN_cont : ContinuousOn N (Icc 0 T) := continuousOn_runnerNutrition hT hs_int
  have hV_range : ∀ r ∈ Icc 0 T, 0 ≤ V r ∧ V r ≤ 600 := fun r hr ↦ by
    have hnn := runnerVelocity_nonneg (τ := kipchogeTau) le_rfl
      (Eventually.of_forall fun _ ↦ hf_max.le) r hr
    have hle := runnerVelocity_le_of_ae_le hτ le_rfl hf_max.le hf_int
      (Eventually.of_forall fun _ ↦ le_rfl) r hr
    have hle' : V r ≤ 600 := by
      rw [zero_add, kipchogeMaxForce_def, kipchogeTau_def] at hle
      exact hle.trans (by norm_num)
    exact ⟨hnn, by linarith⟩
  have hEG_pos : ∀ t ∈ Icc 0 T, 0 < E_G t := fun t ht ↦ by
    have hi_G := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_glycogenDrift kipchogeUnitConv kipchogeMassConv kipchogeUptakeRate
        hglyc hf_int hV_cont hN_cont).mono_set (Icc_subset_Icc_right ht.2))
    have hpt : ∀ r ∈ Icc 0 t,
        (-21600 : ℝ) ≤ kipchogeMassConv * nutritionUptake kipchogeUptakeRate (N r) -
          kipchogeUnitConv * f r * V r * glyc (V r) := fun r hr ↦ by
      have hrm : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      have hVr := hV_range r hrm
      have hg := glycVLa_mem_Ico zero_lt_one kipchogeVVO2Max (V r)
      have hup : 0 ≤ kipchogeMassConv * nutritionUptake kipchogeUptakeRate (N r) := by
        simp [N, s, runnerNutrition_zero_source, nutritionUptake_apply]
      have hwork : kipchogeUnitConv * f r * V r ≤ 21600 := by
        dsimp [f]; rw [kipchogeUnitConv_def, kipchogeMaxForce_def]; linarith [hVr.2]
      have hburn : kipchogeUnitConv * f r * V r * glyc (V r) ≤ 21600 := by
        dsimp [glyc]
        have hwnn : 0 ≤ kipchogeUnitConv * f r * V r := by
          dsimp [f]; rw [kipchogeUnitConv_def, kipchogeMaxForce_def]; positivity [hVr.1]
        exact (mul_le_of_le_one_right hwnn hg.2.le).trans hwork
      linarith
    have hint := intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_const (c := (-21600 : ℝ))) hi_G hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    dsimp [E_G]; rw [runnerGlycogenEnergy_apply, kipchogeInitGlycogen_def]
    dsimp [T] at ht; linarith [ht.2]
  have hEF_pos : ∀ t ∈ Icc 0 T, 0 < E_F t := fun t ht ↦ by
    have hF_int : IntegrableOn
        (fun r ↦ kipchogeUnitConv * f r * V r * (1 - glyc (V r))) (Icc 0 T) := by
      have hcont : ContinuousOn (fun r ↦ V r * (1 - glyc (V r))) (Icc 0 T) :=
        hV_cont.mul ((continuousOn_const (c := (1 : ℝ))).sub (hglyc.comp_continuousOn hV_cont))
      exact (IntegrableOn.mul_continuousOn (hf_int.const_mul kipchogeUnitConv) hcont
        isCompact_Icc).congr_fun (fun _ _ ↦ by ring) measurableSet_Icc
    have hi_F := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hF_int.mono_set (Icc_subset_Icc_right ht.2))
    have hpt : ∀ r ∈ Icc 0 t,
        kipchogeUnitConv * f r * V r * (1 - glyc (V r)) ≤ 21600 := fun r hr ↦ by
      have hrm : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      have hVr := hV_range r hrm
      have hg := glycVLa_mem_Ico zero_lt_one kipchogeVVO2Max (V r)
      have hwork : kipchogeUnitConv * f r * V r ≤ 21600 := by
        dsimp [f]; rw [kipchogeUnitConv_def, kipchogeMaxForce_def]; linarith [hVr.2]
      have hwnn : 0 ≤ kipchogeUnitConv * f r * V r := by
        dsimp [f]; rw [kipchogeUnitConv_def, kipchogeMaxForce_def]; positivity [hVr.1]
      dsimp [glyc]
      exact (mul_le_of_le_one_right hwnn (by linarith [hg.1])).trans hwork
    have hint := intervalIntegral.integral_mono_on ht.1 hi_F
      (intervalIntegrable_const (c := (21600 : ℝ))) hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    dsimp [E_F]; rw [runnerFatEnergy_apply, kipchogeInitFat_def]
    dsimp [T] at ht; linarith [ht.2]
  have hf_adm : f ∈ admissibleRunnerForces kipchogeTau kipchogeUnitConv kipchogeMassConv
      kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0
      kipchogeMaxForce T glyc s := by
    have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
    refine ⟨MemLp.of_bound aestronglyMeasurable_const kipchogeMaxForce
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg hf_max.le]),
      Eventually.of_forall fun _ ↦ ⟨hf_max.le, le_rfl⟩,
      fun t ht ↦ (hEF_pos t ht).le, fun t ht ↦ (hEG_pos t ht).le⟩
  have hlam1_ac : AbsolutelyContinuousOnInterval lam₁ 0 T :=
    ((LipschitzWith.id.lipschitzOnWith
      (s := uIcc 0 T)).absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := lam₁) fun _ _ ↦ (contDiff_const.mul (contDiff_const.sub
        (Real.contDiff_exp.comp ((contDiff_id.sub contDiff_const).div_const
          kipchogeTau)))).contDiffAt
  have h0_ac : AbsolutelyContinuousOnInterval (0 : ℝ → ℝ) 0 T :=
    ((LipschitzWith.id.lipschitzOnWith
      (s := uIcc 0 T)).absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := (0 : ℝ → ℝ)) fun _ _ ↦ contDiff_const.contDiffAt
  have hadj : IsRunnerAdjointSystem kipchogeTau kipchogeUnitConv kipchogeMassConv
      kipchogeUptakeRate kipchogeLossRate T glyc (deriv glyc) V E_G f lam₁ 0 0 0 0 := by
    refine ⟨hT, hlam1_ac, h0_ac, h0_ac, h0_ac,
      Eventually.of_forall fun t ↦ (hglyc_cd.differentiable (by simp) (V t)).hasDerivAt,
      Eventually.of_forall fun t ↦ ?_,
      Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ),
      Eventually.of_forall fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp),
      Eventually.of_forall fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp),
      fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, ?_, rfl, rfl⟩
    · have h1 : HasDerivAt (fun u ↦ Real.exp ((u - T) / kipchogeTau))
          (Real.exp ((t - T) / kipchogeTau) * (1 / kipchogeTau)) t := by
        simpa only [one_div] using (((hasDerivAt_id' t).sub_const T).div_const kipchogeTau).exp
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub h1).const_mul kipchogeTau
      refine h2.congr_deriv ?_
      dsimp [lam₁]; field_simp [hτ.ne']; ring
    · simp [lam₁]
  have hmax : ∀ t ∈ Icc 0 T,
      IsMaxOn (fun u ↦ runnerLagrangian kipchogeTau kipchogeUnitConv kipchogeMassConv
          kipchogeUptakeRate kipchogeLossRate glyc s t
          (V t) (E_F t) (E_G t) (N t) (lam₁ t) 0 0 0 0 u)
        (Icc 0 kipchogeMaxForce) (f t) ∧ f t ∈ Icc 0 kipchogeMaxForce := by
    intro t ht
    refine (isMaxOn_runnerLagrangian_Icc_iff hf_max glyc s t (V t) (E_F t) (E_G t) (N t)
      (lam₁ t) 0 0 0 (f t)).mpr ⟨fun _ ↦ rfl, fun hφ ↦ ?_, ⟨hf_max.le, le_rfl⟩⟩
    rw [runnerSwitchingFn_apply, zero_mul, zero_mul, zero_mul, sub_zero] at hφ
    have hexp_le : Real.exp ((t - T) / kipchogeTau) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hτ.le)
    have hnn : 0 ≤ lam₁ t := mul_nonneg hτ.le (sub_nonneg.mpr hexp_le)
    linarith
  have hdist : 0 < runnerDistance kipchogeTau 0 T f := by
    rw [runnerDistance_apply]
    have hV_ii : IntervalIntegrable V volume 0 T :=
      (hV_cont.intervalIntegrable_of_Icc (μ := volume) hT)
    have hV_ii1 : IntervalIntegrable V volume 0 (1 / 480 : ℝ) :=
      hV_ii.mono_set (uIcc_subset_uIcc_left (by norm_num [T]))
    have hV_ii2 : IntervalIntegrable V volume (1 / 480 : ℝ) T :=
      hV_ii.mono_set (uIcc_subset_uIcc_right (by norm_num [T]))
    have hV_01 : 0 ≤ ∫ r in (0 : ℝ)..(1 / 480 : ℝ), V r :=
      intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦
        (hV_range r ⟨hr.1, hr.2.trans (by norm_num [T])⟩).1
    have hexp_bound : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
      have h1 : (8 / 9 : ℝ)⁻¹ ≤ Real.exp (1 / 8 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) h1
    have hV_12 : (1 / 480 : ℝ) * 1 ≤ ∫ r in (1 / 480 : ℝ)..T, V r := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num [T])
        (intervalIntegrable_const (c := (1 : ℝ))) hV_ii2 fun r hr ↦ by
          have hVc : V r = 36000 * (1 / 60) * (1 - Real.exp (-r / (1 / 60))) := by
            simpa only [V, f, kipchogeMaxForce_def, kipchogeTau_def] using
              runnerVelocity_const_zero_init (by norm_num : (1 / 60 : ℝ) ≠ 0) 36000 r
          have hexp_r : Real.exp (-r / (1 / 60)) ≤ 8 / 9 := by
            have hle : -r / (1 / 60) ≤ -(1 / 8 : ℝ) := by linarith [hr.1]
            exact (Real.exp_le_exp.mpr hle).trans hexp_bound
          linarith
      simpa only [intervalIntegral.integral_const, smul_eq_mul, T,
        show (1 / 240 : ℝ) - 1 / 480 = 1 / 480 by norm_num] using hmono
    linarith [intervalIntegral.integral_add_adjacent_intervals hV_ii1 hV_ii2]
  exact ⟨isRunnerODESolution_rollout hT hτ hglyc hs_int hf_int, hf_adm, hadj, hmax,
    fun t ht ↦ ⟨hEG_pos t ht, hEF_pos t ht⟩, hdist⟩

end GlobalStructure

end Papers.arxiv_2208_10927
