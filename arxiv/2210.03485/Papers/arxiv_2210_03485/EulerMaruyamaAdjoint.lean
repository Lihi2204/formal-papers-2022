module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03485.ProblemFormulation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Euler–Maruyama Trapezoidal Adjoint and CVaR Sensitivity (`arXiv:2210.03485`)

Formalizes the discrete Lagrangian, forward tangent propagation, backward adjoint recursion, and
repaired parametric CVaR sensitivity for Euler–Maruyama discretizations of noisy first-order ODEs
from Appendix B (`sections/appendix.tex`,
`\label{sec:proof-oscillator}`, lines 105–168) of Sundar Ganesh and Fabio Nobile
(`arXiv:2210.03485`).

## Main declarations

* `eulerMaruyamaState`, `eulerMaruyamaTrapQoI`, `eulerMaruyamaLagrangian`,
  `eulerMaruyamaLagrangian_on_state_eq_cvarPhi`.
* `eulerMaruyamaStateFDeriv`, `hasFDerivAt_eulerMaruyamaState`, `eulerMaruyamaTrapQoIFDeriv`,
  `hasFDerivAt_eulerMaruyamaTrapQoI`, `eulerMaruyamaAdjoint`, `eulerMaruyamaTrapQoIGrad`,
  `eulerMaruyamaTrapQoIFDeriv_apply_eq_adjoint`, `hasGradientAt_eulerMaruyamaTrapQoI_adjoint`,
  `hasFDerivAt_eulerMaruyamaTrapQoI_adjoint`.
* `hasGradientAt_cvar_eulerMaruyamaTrapQoI`, `hasGradientAt_cvarPhi_eulerMaruyamaTrapQoI`,
  `appendixB_cvar_sensitivity_eq`, `gradient_cvarPhi_eulerMaruyamaTrapQoI_eq_ouuGradZ`.

## Source correspondence & formalization notes

* `sections/appendix.tex` (`\label{sec:proof-oscillator}`):
  Eq. `(129)` (`eulerMaruyamaState`, `eulerMaruyamaTrapQoI`); Eq. `(134)`
  (`eulerMaruyamaLagrangian`, `eulerMaruyamaLagrangian_on_state_eq_cvarPhi`); Eqs. `(140)`–`(157)`
  (`\label{eq:lambda_time}`, `eulerMaruyamaAdjoint`, `eulerMaruyamaTrapQoIGrad`,
  `hasGradientAt_eulerMaruyamaTrapQoI_adjoint`); Eqs. `(166)`–`(168)`
  (`hasGradientAt_cvar_eulerMaruyamaTrapQoI`, `appendixB_cvar_sensitivity_eq`).
* In `appendix.tex` Eq. `(162)`, the sample-dependent factor $\mathbf{1}_{Q_l \ge \theta} /
  ((1 - \tau) T)$ is written outside $\mathbb{E}[\cdots]$; repaired here by keeping
  $(1 - \tau)^{-1} \mathbf{1}_{\theta \le Q_h}$ inside the expectation (Eq. `(162)` is refuted in
  `FitzHughNagumo`). Noise amplitude and CVaR level (both $\tau$ in Appendix B) are `σ` and `τ`.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProduct InnerProductSpace

/-! ### 1. Forward Euler–Maruyama trajectory, trapezoidal QoI, and discrete Lagrangian -/

section DiscreteTrajectoryAndLagrangian

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

variable {Ω : Type*} [MeasurableSpace Ω] {N Nu d : ℕ}

/-- Forward Euler–Maruyama state trajectory `u^0 = u0`,
`u^{n+1} = u^n + dt • g (u^n) z + (σ * √dt) • ξ n`. -/
def eulerMaruyamaState (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ) (u0 : Euc(Nu))
    (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : Fin (N + 1) → Euc(Nu) :=
  Fin.induction u0 fun n u_n ↦ u_n + dt • g u_n z + (σ * Real.sqrt dt) • ξ n

lemma eulerMaruyamaState_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ) (u0 : Euc(Nu))
    (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : eulerMaruyamaState g σ dt u0 ξ z =
      Fin.induction u0 fun n u_n ↦ u_n + dt • g u_n z + (σ * Real.sqrt dt) • ξ n := by rfl

@[simp, grind =] lemma eulerMaruyamaState_zero (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ)
    (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) :
    eulerMaruyamaState g σ dt u0 ξ z 0 = u0 := by exact Fin.induction_zero _ _

@[simp, grind =] lemma eulerMaruyamaState_succ (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ)
    (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) (n : Fin N) :
    eulerMaruyamaState g σ dt u0 ξ z n.succ = eulerMaruyamaState g σ dt u0 ξ z n.castSucc +
      dt • g (eulerMaruyamaState g σ dt u0 ξ z n.castSucc) z + (σ * Real.sqrt dt) • ξ n := by
  exact Fin.induction_succ _ _ n

/-- Trapezoidal time-average QoI along an `N`-step Euler–Maruyama trajectory (`dt = T / N`). -/
def eulerMaruyamaTrapQoI (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : ℝ :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
  ∑ n : Fin N, ((f (u n.castSucc) + f (u n.succ)) / 2) * (dt / T)

lemma eulerMaruyamaTrapQoI_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) : eulerMaruyamaTrapQoI g f T N σ u0 ξ = fun z ↦
      let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
      ∑ n : Fin N, ((f (u n.castSucc) + f (u n.succ)) / 2) * (dt / T) := by rfl

@[simp, grind =] lemma eulerMaruyamaTrapQoI_apply (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) :
    eulerMaruyamaTrapQoI g f T N σ u0 ξ z =
      ∑ n : Fin N, ((f (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc) +
        f (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.succ)) / 2) * ((T / (N : ℝ)) / T) := by
  rfl

/-- Discrete ODE-constrained CVaR Lagrangian pairing state candidate `u` and multiplier `lam`. -/
def eulerMaruyamaLagrangian (P : Measure Ω) (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ)
    (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Ω → Fin N → Euc(Nu)) (τ θ : ℝ) (z : Euc(d))
    (u lam : Ω → Fin (N + 1) → Euc(Nu)) : ℝ :=
  let dt := T / (N : ℝ)
  θ + (1 - τ)⁻¹ *
      (∫ ω, max ((∑ n : Fin N, ((f (u ω n.castSucc) + f (u ω n.succ)) / 2) * (dt / T)) - θ) 0 ∂P) +
    ∫ ω, ((∑ n : Fin N, ⟪lam ω n.succ,
        u ω n.castSucc + dt • g (u ω n.castSucc) z + (σ * Real.sqrt dt) • ξ ω n - u ω n.succ⟫_ℝ) -
      ⟪lam ω 0, u ω 0 - u0⟫_ℝ) ∂P

lemma eulerMaruyamaLagrangian_def (P : Measure Ω) (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Ω → Fin N → Euc(Nu))
    (τ θ : ℝ) (z : Euc(d)) : eulerMaruyamaLagrangian P g f T N σ u0 ξ τ θ z = fun u lam ↦
      let dt := T / (N : ℝ)
      θ + (1 - τ)⁻¹ * (∫ ω, max
          ((∑ n : Fin N, ((f (u ω n.castSucc) + f (u ω n.succ)) / 2) * (dt / T)) - θ) 0 ∂P) +
        ∫ ω, ((∑ n : Fin N, ⟪lam ω n.succ, u ω n.castSucc + dt • g (u ω n.castSucc) z +
            (σ * Real.sqrt dt) • ξ ω n - u ω n.succ⟫_ℝ) - ⟪lam ω 0, u ω 0 - u0⟫_ℝ) ∂P := by rfl

@[simp, grind =] lemma eulerMaruyamaLagrangian_apply (P : Measure Ω)
    (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu))
    (ξ : Ω → Fin N → Euc(Nu)) (τ θ : ℝ) (z : Euc(d)) (u lam : Ω → Fin (N + 1) → Euc(Nu)) :
    eulerMaruyamaLagrangian P g f T N σ u0 ξ τ θ z u lam =
      θ + (1 - τ)⁻¹ * (∫ ω, max ((∑ n : Fin N,
          ((f (u ω n.castSucc) + f (u ω n.succ)) / 2) * ((T / (N : ℝ)) / T)) - θ) 0 ∂P) +
        ∫ ω, ((∑ n : Fin N, ⟪lam ω n.succ, u ω n.castSucc + (T / (N : ℝ)) • g (u ω n.castSucc) z +
            (σ * Real.sqrt (T / (N : ℝ))) • ξ ω n - u ω n.succ⟫_ℝ) -
          ⟪lam ω 0, u ω 0 - u0⟫_ℝ) ∂P := by rfl

/-- Along any trajectory `u` satisfying the forward Euler–Maruyama recursion at `z`, all step and
initial-condition residuals vanish so `eulerMaruyamaLagrangian` reduces to `cvarPhi`. -/
theorem eulerMaruyamaLagrangian_on_state_eq_cvarPhi (P : Measure Ω)
    (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu))
    (ξ : Ω → Fin N → Euc(Nu)) (τ θ : ℝ) (z : Euc(d)) (u lam : Ω → Fin (N + 1) → Euc(Nu))
    (hu : ∀ ω, u ω = eulerMaruyamaState g σ (T / (N : ℝ)) u0 (ξ ω) z) :
    eulerMaruyamaLagrangian P g f T N σ u0 ξ τ θ z u lam =
      cvarPhi P τ (fun z' ω ↦ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z') θ z := by
  rw [eulerMaruyamaLagrangian_apply, cvarPhi_apply]
  have hres : ∀ ω, (∑ n : Fin N, ⟪lam ω n.succ,
        u ω n.castSucc + (T / (N : ℝ)) • g (u ω n.castSucc) z +
          (σ * Real.sqrt (T / (N : ℝ))) • ξ ω n - u ω n.succ⟫_ℝ) -
      ⟪lam ω 0, u ω 0 - u0⟫_ℝ = 0 := fun ω ↦ by
    rw [hu ω, eulerMaruyamaState_zero, sub_self, inner_zero_right, sub_zero]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [eulerMaruyamaState_succ, sub_self, inner_zero_right]
  have hqoi : ∀ ω, (∑ n : Fin N,
      ((f (u ω n.castSucc) + f (u ω n.succ)) / 2) * ((T / (N : ℝ)) / T)) =
      eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z := fun ω ↦ by rw [hu ω, eulerMaruyamaTrapQoI_apply]
  simp only [hres, hqoi, integral_zero, add_zero]

end DiscreteTrajectoryAndLagrangian

/-! ### 2. Forward tangent propagation and backward adjoint recursion -/

section EulerMaruyamaAdjoint

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

variable {N Nu d : ℕ}

/-- Forward tangent operator `z ↦ D_z u^n(z)` propagated along the Euler–Maruyama trajectory. -/
def eulerMaruyamaStateFDeriv (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ) (u0 : Euc(Nu))
    (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : Fin (N + 1) → Euc(d) →L[ℝ] Euc(Nu) :=
  Fin.induction 0 fun n du_n ↦ let u_n := eulerMaruyamaState g σ dt u0 ξ z n.castSucc
    du_n + dt • ((fderiv ℝ (fun u' ↦ g u' z) u_n).comp du_n + fderiv ℝ (fun z' ↦ g u_n z') z)

lemma eulerMaruyamaStateFDeriv_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ) (u0 : Euc(Nu))
    (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : eulerMaruyamaStateFDeriv g σ dt u0 ξ z =
      Fin.induction 0 fun n du_n ↦ let u_n := eulerMaruyamaState g σ dt u0 ξ z n.castSucc
        du_n + dt • ((fderiv ℝ (fun u' ↦ g u' z) u_n).comp du_n +
          fderiv ℝ (fun z' ↦ g u_n z') z) := by rfl

@[simp, grind =] lemma eulerMaruyamaStateFDeriv_zero (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ)
    (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) :
    eulerMaruyamaStateFDeriv g σ dt u0 ξ z 0 = 0 := by exact Fin.induction_zero _ _

@[simp, grind =] lemma eulerMaruyamaStateFDeriv_succ (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ)
    (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) (n : Fin N) :
    eulerMaruyamaStateFDeriv g σ dt u0 ξ z n.succ =
      eulerMaruyamaStateFDeriv g σ dt u0 ξ z n.castSucc +
        dt • ((fderiv ℝ (fun u' ↦ g u' z) (eulerMaruyamaState g σ dt u0 ξ z n.castSucc)).comp
            (eulerMaruyamaStateFDeriv g σ dt u0 ξ z n.castSucc) +
          fderiv ℝ (fun z' ↦ g (eulerMaruyamaState g σ dt u0 ξ z n.castSucc) z') z) := by
  exact Fin.induction_succ _ _ n

private lemma hasFDerivAt_comp_pair
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → E → G} {u : E → F} {u' : E →L[ℝ] F} {z : E}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (u z, z)) (hu : HasFDerivAt u u' z) :
    HasFDerivAt (fun z' ↦ g (u z') z')
      ((fderiv ℝ (fun y ↦ g y z) (u z)).comp u' + fderiv ℝ (fun z' ↦ g (u z) z') z) z := by
  have hcomp := HasFDerivAt.comp (f := fun z' ↦ (u z', z')) z hg.hasFDerivAt
    (hu.prodMk (hasFDerivAt_id z))
  have h1 := (HasFDerivAt.comp (f := fun y ↦ (y, z)) (u z) hg.hasFDerivAt
    ((hasFDerivAt_id (u z)).prodMk (hasFDerivAt_const z (u z)))).fderiv
  have h2 := (HasFDerivAt.comp (f := fun z' ↦ (u z, z')) z hg.hasFDerivAt
    ((hasFDerivAt_const (u z) z).prodMk (hasFDerivAt_id z))).fderiv
  have hlin : (fderiv ℝ (Function.uncurry g) (u z, z)).comp
      (u'.prod (ContinuousLinearMap.id ℝ E)) =
      (fderiv ℝ (fun y ↦ g y z) (u z)).comp u' + fderiv ℝ (fun z' ↦ g (u z) z') z := by
    change fderiv ℝ (fun y ↦ g y z) (u z) = _ at h1
    change fderiv ℝ (fun z' ↦ g (u z) z') z = _ at h2
    rw [h1, h2]; ext δz; simp [← map_add]
  change HasFDerivAt (fun z' ↦ g (u z') z') _ z at hcomp; rwa [hlin] at hcomp

/-- Exact tangent propagation along the forward Euler–Maruyama trajectory. -/
theorem hasFDerivAt_eulerMaruyamaState (g : Euc(Nu) → Euc(d) → Euc(Nu)) (σ dt : ℝ) (u0 : Euc(Nu))
    (ξ : Fin N → Euc(Nu)) (z : Euc(d))
    (hg : ∀ n : Fin N, DifferentiableAt ℝ (Function.uncurry g)
      (eulerMaruyamaState g σ dt u0 ξ z n.castSucc, z)) (n : Fin (N + 1)) :
    HasFDerivAt (fun z' ↦ eulerMaruyamaState g σ dt u0 ξ z' n)
      (eulerMaruyamaStateFDeriv g σ dt u0 ξ z n) z := by
  induction n using Fin.induction with
  | zero =>
    simpa [eulerMaruyamaState_zero, eulerMaruyamaStateFDeriv_zero] using hasFDerivAt_const u0 z
  | succ k ih =>
    rw [show (fun z' ↦ eulerMaruyamaState g σ dt u0 ξ z' k.succ) = fun z' ↦
        eulerMaruyamaState g σ dt u0 ξ z' k.castSucc +
          dt • g (eulerMaruyamaState g σ dt u0 ξ z' k.castSucc) z' + (σ * Real.sqrt dt) • ξ k
        from funext fun z' ↦ eulerMaruyamaState_succ g σ dt u0 ξ z' k,
      eulerMaruyamaStateFDeriv_succ]
    exact (ih.add ((hasFDerivAt_comp_pair (hg k) ih).const_smul dt)).add_const _

/-- Forward tangent linear functional `z ↦ D_z Q_h(z)` of the trapezoidal quantity of interest. -/
def eulerMaruyamaTrapQoIFDeriv (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : Euc(d) →L[ℝ] ℝ :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
  let du := eulerMaruyamaStateFDeriv g σ dt u0 ξ z
  ∑ n : Fin N, (dt / (2 * T)) •
    ((fderiv ℝ f (u n.castSucc)).comp (du n.castSucc) + (fderiv ℝ f (u n.succ)).comp (du n.succ))

lemma eulerMaruyamaTrapQoIFDeriv_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ)
    (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) :
    eulerMaruyamaTrapQoIFDeriv g f T N σ u0 ξ = fun z ↦
      let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
      let du := eulerMaruyamaStateFDeriv g σ dt u0 ξ z
      ∑ n : Fin N, (dt / (2 * T)) • ((fderiv ℝ f (u n.castSucc)).comp (du n.castSucc) +
        (fderiv ℝ f (u n.succ)).comp (du n.succ)) := by rfl

@[simp, grind =] lemma eulerMaruyamaTrapQoIFDeriv_apply (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu))
    (z δz : Euc(d)) : eulerMaruyamaTrapQoIFDeriv g f T N σ u0 ξ z δz =
      ∑ n : Fin N, ((T / (N : ℝ)) / (2 * T)) *
        (fderiv ℝ f (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc)
            (eulerMaruyamaStateFDeriv g σ (T / (N : ℝ)) u0 ξ z n.castSucc δz) +
          fderiv ℝ f (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.succ)
            (eulerMaruyamaStateFDeriv g σ (T / (N : ℝ)) u0 ξ z n.succ δz)) := by
  simp only [eulerMaruyamaTrapQoIFDeriv, FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul]

/-- Forward Fréchet differentiability of the Euler–Maruyama trapezoidal QoI `z ↦ Q_h(z)`. -/
theorem hasFDerivAt_eulerMaruyamaTrapQoI (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ)
    (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d))
    (hg : ∀ n : Fin N, DifferentiableAt ℝ (Function.uncurry g)
      (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc, z))
    (hf : ∀ n : Fin (N + 1), DifferentiableAt ℝ f
      (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n)) :
    HasFDerivAt (fun z' ↦ eulerMaruyamaTrapQoI g f T N σ u0 ξ z')
      (eulerMaruyamaTrapQoIFDeriv g f T N σ u0 ξ z) z := by
  set dt := T / (N : ℝ)
  have hterm : ∀ n : Fin N, HasFDerivAt
      (fun z' ↦ ((f (eulerMaruyamaState g σ dt u0 ξ z' n.castSucc) +
        f (eulerMaruyamaState g σ dt u0 ξ z' n.succ)) / 2) * (dt / T))
      ((dt / (2 * T)) • ((fderiv ℝ f (eulerMaruyamaState g σ dt u0 ξ z n.castSucc)).comp
          (eulerMaruyamaStateFDeriv g σ dt u0 ξ z n.castSucc) +
        (fderiv ℝ f (eulerMaruyamaState g σ dt u0 ξ z n.succ)).comp
          (eulerMaruyamaStateFDeriv g σ dt u0 ξ z n.succ))) z := fun n ↦ by
    have h1 := (hf n.castSucc).hasFDerivAt.comp z
      (hasFDerivAt_eulerMaruyamaState g σ dt u0 ξ z hg n.castSucc)
    have h2 := (hf n.succ).hasFDerivAt.comp z
      (hasFDerivAt_eulerMaruyamaState g σ dt u0 ξ z hg n.succ)
    rw [show (fun z' ↦ ((f (eulerMaruyamaState g σ dt u0 ξ z' n.castSucc) +
        f (eulerMaruyamaState g σ dt u0 ξ z' n.succ)) / 2) * (dt / T)) = fun z' ↦
          (dt / (2 * T)) • (f (eulerMaruyamaState g σ dt u0 ξ z' n.castSucc) +
            f (eulerMaruyamaState g σ dt u0 ξ z' n.succ)) from
      funext fun z' ↦ by rw [smul_eq_mul]; ring]
    exact (h1.add h2).const_smul (dt / (2 * T))
  simpa only [eulerMaruyamaTrapQoI, eulerMaruyamaTrapQoIFDeriv] using
    HasFDerivAt.fun_sum (u := Finset.univ) (fun n _ ↦ hterm n)

private lemma fin_sum_sub_telescope {M : Type*} [AddCommGroup M] {N : ℕ} (a : Fin (N + 1) → M) :
    ∑ n : Fin N, (a n.succ - a n.castSucc) = a (Fin.last N) - a 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; have hprev := ih (fun i ↦ a i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hprev ⊢; rw [hprev, Fin.succ_last]; abel

private lemma trap_sum_split {N : ℕ} (dt T : ℝ) (s : Fin (N + 1) → ℝ) (hs0 : s 0 = 0) :
    ∑ n : Fin N, (dt / (2 * T)) * (s n.castSucc + s n.succ) = (dt / (2 * T)) * s (Fin.last N) +
      ∑ n : Fin N, (if n.1 = 0 then 0 else (dt / T) * s n.castSucc) := by
  have hmul : ∑ n : Fin N, (dt / (2 * T)) * (s n.castSucc + s n.succ) =
      ∑ n : Fin N, (dt / (2 * T)) * s n.castSucc + ∑ n : Fin N, (dt / (2 * T)) * s n.succ := by
    simp [mul_add, Finset.sum_add_distrib]
  have hshift : ∑ n : Fin N, (dt / (2 * T)) * s n.succ = (dt / (2 * T)) * s (Fin.last N) +
      ∑ n : Fin N, (if n.1 = 0 then 0 else (dt / (2 * T)) * s n.castSucc) := by
    cases N with
    | zero => simp [hs0]
    | succ k =>
      have hs1 := Fin.sum_univ_succ fun i : Fin (k + 2) ↦ (dt / (2 * T)) * s i
      have hs2 := Fin.sum_univ_castSucc fun i : Fin (k + 2) ↦ (dt / (2 * T)) * s i
      have hs3 : ∑ n : Fin (k + 1), (dt / (2 * T)) * s n.castSucc = (dt / (2 * T)) * s 0 +
          ∑ n : Fin (k + 1), (if n.1 = 0 then 0 else (dt / (2 * T)) * s n.castSucc) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp [Fin.castSucc_zero, Fin.castSucc_succ, Fin.val_succ]
      linarith [hs1, hs2, hs3, hs0]
  have hhalf : ∑ n : Fin N, (dt / (2 * T)) * s n.castSucc =
      ∑ n : Fin N, (if n.1 = 0 then 0 else (dt / (2 * T)) * s n.castSucc) :=
    Finset.sum_congr rfl fun n _ ↦ by
      by_cases hn0 : n.1 = 0 <;> [simp [hn0, show n.castSucc = 0 from Fin.ext hn0, hs0]; simp [hn0]]
  have h2 : dt / (2 * T) + dt / (2 * T) = dt / T := by
    by_cases hT : T = 0 <;> [simp [hT]; (field_simp; ring)]
  have hcomb : (∑ n : Fin N, (if n.1 = 0 then 0 else (dt / (2 * T)) * s n.castSucc)) +
      (∑ n : Fin N, (if n.1 = 0 then 0 else (dt / (2 * T)) * s n.castSucc)) =
      ∑ n : Fin N, (if n.1 = 0 then 0 else (dt / T) * s n.castSucc) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn0 : n.1 = 0 <;> [simp [hn0]; (simp only [hn0, ↓reduceIte]; rw [← add_mul, h2])]
  rw [hmul, hshift, hhalf]; linarith [hcomb]

/-- Unscaled backward adjoint state `λ^n` along trajectory `u`:
`λ^N = (dt / (2 * T)) • ∇f(u^N)`, and for `n : Fin N`,
`λ^n = λ^{n+1} + dt • (D_u g(u^n, z))†(λ^{n+1}) + (if n = 0 then 0 else (dt / T) • ∇f(u^n))`. -/
def eulerMaruyamaAdjoint (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (u : Fin (N + 1) → Euc(Nu)) (z : Euc(d)) : Fin (N + 1) → Euc(Nu) :=
  let dt := T / (N : ℝ)
  Fin.reverseInduction ((dt / (2 * T)) • ∇ f (u (Fin.last N))) fun n lam_succ ↦
    lam_succ + dt • (((fderiv ℝ (fun u' ↦ g u' z) (u n.castSucc))†) lam_succ) +
      if n.1 = 0 then 0 else (dt / T) • ∇ f (u n.castSucc)

lemma eulerMaruyamaAdjoint_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (u : Fin (N + 1) → Euc(Nu)) (z : Euc(d)) : eulerMaruyamaAdjoint g f T N u z =
      let dt := T / (N : ℝ)
      Fin.reverseInduction ((dt / (2 * T)) • ∇ f (u (Fin.last N))) fun n lam_succ ↦
        lam_succ + dt • (((fderiv ℝ (fun u' ↦ g u' z) (u n.castSucc))†) lam_succ) +
          if n.1 = 0 then 0 else (dt / T) • ∇ f (u n.castSucc) := by rfl

@[simp, grind =] lemma eulerMaruyamaAdjoint_last (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ)
    (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(Nu)) (z : Euc(d)) :
    eulerMaruyamaAdjoint g f T N u z (Fin.last N) =
      ((T / (N : ℝ)) / (2 * T)) • ∇ f (u (Fin.last N)) := by
  exact Fin.reverseInduction_last (zero := _) (succ := _)

@[simp, grind =] lemma eulerMaruyamaAdjoint_castSucc (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(Nu)) (z : Euc(d)) (n : Fin N) :
    eulerMaruyamaAdjoint g f T N u z n.castSucc = eulerMaruyamaAdjoint g f T N u z n.succ +
      (T / (N : ℝ)) • (((fderiv ℝ (fun u' ↦ g u' z) (u n.castSucc))†)
        (eulerMaruyamaAdjoint g f T N u z n.succ)) +
      if n.1 = 0 then 0 else ((T / (N : ℝ)) / T) • ∇ f (u n.castSucc) := by
  exact Fin.reverseInduction_castSucc (zero := _) (succ := _) n

/-- Interior backward step of `eulerMaruyamaAdjoint` for `1 ≤ n ≤ N - 1`. -/
theorem eulerMaruyamaAdjoint_castSucc_of_ne_zero (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ)
    (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(Nu)) (z : Euc(d)) {n : Fin N} (hn : n.1 ≠ 0) :
    eulerMaruyamaAdjoint g f T N u z n.castSucc = eulerMaruyamaAdjoint g f T N u z n.succ +
      (T / (N : ℝ)) • (((fderiv ℝ (fun u' ↦ g u' z) (u n.castSucc))†)
        (eulerMaruyamaAdjoint g f T N u z n.succ)) +
      ((T / (N : ℝ)) / T) • ∇ f (u n.castSucc) := by
  simp [eulerMaruyamaAdjoint_castSucc, hn]

/-- Adjoint gradient vector `∑ n : Fin N, dt • (D_z g(u^n, z))†(λ^{n+1})` of `z ↦ Q_h(z)`. -/
def eulerMaruyamaTrapQoIGrad (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) : Euc(d) :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
  let lam := eulerMaruyamaAdjoint g f T N u z
  ∑ n : Fin N, dt • (((fderiv ℝ (fun z' ↦ g (u n.castSucc) z') z)†) (lam n.succ))

lemma eulerMaruyamaTrapQoIGrad_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ)
    (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) :
    eulerMaruyamaTrapQoIGrad g f T N σ u0 ξ = fun z ↦
      let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
      let lam := eulerMaruyamaAdjoint g f T N u z
      ∑ n : Fin N, dt • (((fderiv ℝ (fun z' ↦ g (u n.castSucc) z') z)†) (lam n.succ)) := by rfl

@[simp, grind =] lemma eulerMaruyamaTrapQoIGrad_apply (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d)) :
    eulerMaruyamaTrapQoIGrad g f T N σ u0 ξ z = ∑ n : Fin N, (T / (N : ℝ)) •
      (((fderiv ℝ (fun z' ↦ g (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc) z') z)†)
        (eulerMaruyamaAdjoint g f T N
          (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z) z n.succ)) := by rfl

/-- Discrete summation-by-parts identity equating the forward tangent derivative of `Q_h` to the
backward adjoint inner-product sum. -/
theorem eulerMaruyamaTrapQoIFDeriv_apply_eq_adjoint (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu))
    (z δz : Euc(d)) : eulerMaruyamaTrapQoIFDeriv g f T N σ u0 ξ z δz =
      ∑ n : Fin N, (T / (N : ℝ)) *
        ⟪eulerMaruyamaAdjoint g f T N (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z) z n.succ,
          fderiv ℝ (fun z' ↦
            g (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc) z') z δz⟫_ℝ := by
  set dt := T / (N : ℝ); set u := eulerMaruyamaState g σ dt u0 ξ z
  set du := eulerMaruyamaStateFDeriv g σ dt u0 ξ z; set lam := eulerMaruyamaAdjoint g f T N u z
  have htel : ∑ n : Fin N, (⟪lam n.succ, du n.succ δz⟫_ℝ - ⟪lam n.castSucc, du n.castSucc δz⟫_ℝ) =
      ⟪lam (Fin.last N), du (Fin.last N) δz⟫_ℝ := by
    rw [fin_sum_sub_telescope (fun i ↦ ⟪lam i, du i δz⟫_ℝ)]
    simp only [du, eulerMaruyamaStateFDeriv_zero, zero_apply, inner_zero_right, sub_zero]
  have hstep : ∀ n : Fin N, ⟪lam n.succ, du n.succ δz⟫_ℝ - ⟪lam n.castSucc, du n.castSucc δz⟫_ℝ =
      -(if n.1 = 0 then 0 else (dt / T) * fderiv ℝ f (u n.castSucc) (du n.castSucc δz)) +
        dt * ⟪lam n.succ, fderiv ℝ (fun z' ↦ g (u n.castSucc) z') z δz⟫_ℝ := fun n ↦ by
    have hdu : du n.succ δz = du n.castSucc δz +
        dt • (fderiv ℝ (fun u' ↦ g u' z) (u n.castSucc) (du n.castSucc δz) +
          fderiv ℝ (fun z' ↦ g (u n.castSucc) z') z δz) := by
      dsimp only [du, u]; rw [eulerMaruyamaStateFDeriv_succ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    dsimp only [lam]
    rw [hdu, eulerMaruyamaAdjoint_castSucc, inner_add_right, inner_smul_right, inner_add_right,
      inner_add_left, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    by_cases hn0 : n.1 = 0
    · simp only [hn0, ↓reduceIte, inner_zero_left, starRingEnd_apply, star_trivial]; ring
    · simp only [hn0, ↓reduceIte, inner_smul_left, inner_gradient_left, starRingEnd_apply,
        star_trivial]; ring
  have htel2 : ⟪lam (Fin.last N), du (Fin.last N) δz⟫_ℝ + ∑ n : Fin N,
      (if n.1 = 0 then 0 else (dt / T) * fderiv ℝ f (u n.castSucc) (du n.castSucc δz)) =
      ∑ n : Fin N, dt * ⟪lam n.succ, fderiv ℝ (fun z' ↦ g (u n.castSucc) z') z δz⟫_ℝ := by
    rw [← htel, Finset.sum_congr rfl fun n _ ↦ hstep n, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; abel
  have hlast : ⟪lam (Fin.last N), du (Fin.last N) δz⟫_ℝ =
      (dt / (2 * T)) * fderiv ℝ f (u (Fin.last N)) (du (Fin.last N) δz) := by
    simp only [lam, eulerMaruyamaAdjoint_last, inner_smul_left, inner_gradient_left]; rfl
  rw [eulerMaruyamaTrapQoIFDeriv_apply]
  change ∑ n : Fin N, (dt / (2 * T)) *
      (fderiv ℝ f (u n.castSucc) (du n.castSucc δz) + fderiv ℝ f (u n.succ) (du n.succ δz)) = _
  rw [trap_sum_split dt T (fun i ↦ fderiv ℝ f (u i) (du i δz))
    (by simp [du, eulerMaruyamaStateFDeriv_zero]), ← hlast, htel2]

/-- Exact adjoint gradient identity (`HasGradientAt` form): the gradient of `z ↦ Q_h(z)` equals
`eulerMaruyamaTrapQoIGrad`. -/
theorem hasGradientAt_eulerMaruyamaTrapQoI_adjoint (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d))
    (hg : ∀ n : Fin N, DifferentiableAt ℝ (Function.uncurry g)
      (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc, z))
    (hf : ∀ n : Fin (N + 1), DifferentiableAt ℝ f
      (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n)) :
    HasGradientAt (fun z' ↦ eulerMaruyamaTrapQoI g f T N σ u0 ξ z')
      (eulerMaruyamaTrapQoIGrad g f T N σ u0 ξ z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := hasFDerivAt_eulerMaruyamaTrapQoI g f T N σ u0 ξ z hg hf
  have heq : InnerProductSpace.toDual ℝ Euc(d) (eulerMaruyamaTrapQoIGrad g f T N σ u0 ξ z) =
      eulerMaruyamaTrapQoIFDeriv g f T N σ u0 ξ z := by
    ext δz; rw [InnerProductSpace.toDual_apply_apply, eulerMaruyamaTrapQoIFDeriv_apply_eq_adjoint,
      eulerMaruyamaTrapQoIGrad_apply, sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]; simp
  rwa [heq]

/-- Exact adjoint Fréchet derivative identity (`HasFDerivAt` form): the Fréchet derivative of
`z ↦ Q_h(z)` is the Riesz dual of `eulerMaruyamaTrapQoIGrad`. -/
theorem hasFDerivAt_eulerMaruyamaTrapQoI_adjoint (g : Euc(Nu) → Euc(d) → Euc(Nu))
    (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) (z : Euc(d))
    (hg : ∀ n : Fin N, DifferentiableAt ℝ (Function.uncurry g)
      (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n.castSucc, z))
    (hf : ∀ n : Fin (N + 1), DifferentiableAt ℝ f
      (eulerMaruyamaState g σ (T / (N : ℝ)) u0 ξ z n)) :
    HasFDerivAt (fun z' ↦ eulerMaruyamaTrapQoI g f T N σ u0 ξ z')
      (InnerProductSpace.toDual ℝ Euc(d) (eulerMaruyamaTrapQoIGrad g f T N σ u0 ξ z)) z := by
  exact (hasGradientAt_eulerMaruyamaTrapQoI_adjoint g f T N σ u0 ξ z hg hf).hasFDerivAt

end EulerMaruyamaAdjoint

/-! ### 3. Corrected CVaR sensitivity identities -/

section CVaRSensitivity

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

private lemma continuous_eulerMaruyamaState_noise {N Nu d : ℕ}
    (g : Euc(Nu) → Euc(d) → Euc(Nu)) (hg : Continuous (Function.uncurry g)) (σ dt : ℝ)
    (u0 : Euc(Nu)) (z : Euc(d)) (n : Fin (N + 1)) :
    Continuous (fun ξ : Fin N → Euc(Nu) ↦ eulerMaruyamaState g σ dt u0 ξ z n) := by
  induction n using Fin.induction with
  | zero => simpa [eulerMaruyamaState_zero] using continuous_const
  | succ k ih =>
    rw [show (fun ξ : Fin N → Euc(Nu) ↦ eulerMaruyamaState g σ dt u0 ξ z k.succ) = fun ξ ↦
        eulerMaruyamaState g σ dt u0 ξ z k.castSucc +
          dt • g (eulerMaruyamaState g σ dt u0 ξ z k.castSucc) z + (σ * Real.sqrt dt) • ξ k
        from funext fun ξ ↦ eulerMaruyamaState_succ g σ dt u0 ξ z k]
    exact (ih.add ((hg.comp (ih.prodMk continuous_const)).const_smul dt)).add
      ((continuous_apply k).const_smul (σ * Real.sqrt dt))

private lemma continuous_eulerMaruyamaTrapQoI_noise {Nu d : ℕ}
    (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (hg : Continuous (Function.uncurry g))
    (hf : Continuous f) (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(Nu)) (z : Euc(d)) :
    Continuous (fun ξ : Fin N → Euc(Nu) ↦ eulerMaruyamaTrapQoI g f T N σ u0 ξ z) := by
  simp only [eulerMaruyamaTrapQoI_def]; classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction with
  | empty => simpa using continuous_const
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact ((((hf.comp (continuous_eulerMaruyamaState_noise g hg σ (T / (N : ℝ)) u0 z
      n.castSucc)).add (hf.comp (continuous_eulerMaruyamaState_noise g hg σ (T / (N : ℝ)) u0 z
      n.succ))).div_const 2).mul continuous_const).add ih

private lemma line_deriv_of_hasGradientAt {d : ℕ} {f : Euc(d) → ℝ} {df z v : Euc(d)}
    (hf : HasGradientAt f df z) : HasDerivAt (fun t : ℝ ↦ f (z + t • v)) ⟪df, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasFDerivAt f (InnerProductSpace.toDual ℝ Euc(d) df) (z + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hcomp.comp_hasDerivAt (0 : ℝ) hline

private lemma integrable_grad_of_lipschitz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} (hd0 : d ≠ 0)
    {Y : Euc(d) → Ω → ℝ} {dY : Ω → Euc(d)} {z : Euc(d)} {r : ℝ} (hr_pos : 0 < r) {K : Ω → ℝ}
    (hGrad : ∀ ω, HasGradientAt (fun z' ↦ Y z' ω) (dY ω) z)
    (hY_meas : ∀ z', AEStronglyMeasurable (fun ω ↦ Y z' ω) P) (hK_int : Integrable K P)
    (hK_bound : ∀ᵐ ω ∂P, ∀ z' ∈ Metric.ball z r, |Y z' ω - Y z ω| ≤ K ω * ‖z' - z‖) :
    AEStronglyMeasurable dY P ∧ (∀ᵐ ω ∂P, 0 ≤ K ω) ∧ (∀ᵐ ω ∂P, ‖dY ω‖ ≤ K ω) ∧ Integrable dY P := by
  have hK_nonneg : ∀ᵐ ω ∂P, 0 ≤ K ω := by
    let e0 := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, Nat.pos_of_ne_zero hd0⟩
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
    have hpos_r2 : 0 < r / 2 := half_pos hr_pos
    filter_upwards [hK_bound] with ω hω
    have hb := hω (z + (r / 2) • e0) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he0, mul_one,
        Real.norm_of_nonneg hpos_r2.le]; exact half_lt_self hr_pos)
    rw [add_sub_cancel_left, norm_smul, he0, mul_one, Real.norm_of_nonneg hpos_r2.le] at hb
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) hpos_r2
  have hdY_dir_meas : ∀ v : Euc(d), AEStronglyMeasurable (fun ω ↦ ⟪dY ω, v⟫_ℝ) P := fun v ↦ by
    let F : ℕ → Ω → ℝ := fun k ω ↦ ((k : ℝ) + 1) * (Y (z + ((k : ℝ) + 1)⁻¹ • v) ω - Y z ω)
    refine aestronglyMeasurable_of_tendsto_ae (f := F) atTop
      (fun k ↦ ((hY_meas _).sub (hY_meas z)).const_mul ((k : ℝ) + 1)) (ae_of_all P fun ω ↦ ?_)
    have hk : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun k ↦ inv_pos.mpr (by positivity)⟩
    simpa [F, Function.comp_def, slope_def_field, zero_add, zero_smul] using
      (line_deriv_of_hasGradientAt (hGrad ω)).tendsto_slope_zero_right.comp hk
  have hdY_meas : AEStronglyMeasurable dY P := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    rw [show dY = fun ω ↦ ∑ i : Fin d, ⟪dY ω, b i⟫_ℝ • b i from
      funext fun ω ↦ by simpa [real_inner_comm] using (b.sum_repr' (dY ω)).symm]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hdY_dir_meas (b i)).smul_const (b i)
  have hdY_norm_le : ∀ᵐ ω ∂P, ‖dY ω‖ ≤ K ω := by
    filter_upwards [hK_bound, hK_nonneg] with ω hω hK0
    by_cases h0 : dY ω = 0
    · simpa [h0] using hK0
    · have hpos : 0 < ‖dY ω‖ := norm_pos_iff.mpr h0
      let v : Euc(d) := (‖dY ω‖)⁻¹ • dY ω
      have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
      have hlim_le : |⟪dY ω, v⟫_ℝ| ≤ K ω := by
        refine le_of_tendsto ((continuous_abs.tendsto _).comp
          (line_deriv_of_hasGradientAt (hGrad ω)).tendsto_slope_zero_right) ?_
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with s hs
        have hb := hω (z + s • v) (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
            Real.norm_of_nonneg hs.1.le]; exact hs.2)
        rw [add_sub_cancel_left, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg hs.1.le] at hb
        simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul,
          abs_inv, abs_of_pos hs.1]; rw [inv_mul_le_iff₀ hs.1]; linarith
      simpa [v, inner_smul_right, sq, inv_mul_cancel_left₀ hpos.ne', abs_of_pos hpos] using hlim_le
  exact ⟨hdY_meas, hK_nonneg, hdY_norm_le, hK_int.mono' hdY_meas hdY_norm_le⟩

private lemma hasGradientAt_cvar_of_lipschitz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Y : Euc(d) → Ω → ℝ} {dY : Ω → Euc(d)} {z : Euc(d)} {θ τ : ℝ}
    (hGrad : ∀ ω, HasGradientAt (fun z' ↦ Y z' ω) (dY ω) z) (hY_int : Integrable (fun ω ↦ Y z ω) P)
    (hY_meas : ∀ z', AEStronglyMeasurable (fun ω ↦ Y z' ω) P)
    (hY_atom : IsAtomFreeRV P (fun ω ↦ Y z ω))
    (h_lip : ∃ r > 0, ∃ K : Ω → ℝ, Integrable K P ∧
      ∀ᵐ ω ∂P, ∀ z' ∈ Metric.ball z r, |Y z' ω - Y z ω| ≤ K ω * ‖z' - z‖) :
    HasGradientAt (fun z' ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (Y z' ω - θ) 0 ∂P)
      (∫ ω, (if θ ≤ Y z ω then (1 - τ)⁻¹ else 0) • dY ω ∂P) z := by
  by_cases hd0 : d = 0
  · subst hd0
    have hint0 : (∫ ω, (if θ ≤ Y z ω then (1 - τ)⁻¹ else 0) • dY ω ∂P) = 0 := Subsingleton.elim _ 0
    rw [show (fun z' : Euc(0) ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (Y z' ω - θ) 0 ∂P) =
        fun _ ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (Y z ω - θ) 0 ∂P from
        funext fun z' ↦ by rw [Subsingleton.elim z' z], hint0, hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_const (θ + (1 - τ)⁻¹ * ∫ ω, max (Y z ω - θ) 0 ∂P) z; exact map_zero _
  obtain ⟨r, hr_pos, K, hK_int, hK_bound⟩ := h_lip
  obtain ⟨hdY_meas, hK_nonneg, hdY_norm_le, hdY_int⟩ :=
    integrable_grad_of_lipschitz hd0 hr_pos hGrad hY_meas hK_int hK_bound
  let A : Set Ω := {ω | θ ≤ Y z ω}
  have hA_meas : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const (hY_meas z).aemeasurable
  let G0 : Euc(d) := ∫ ω, A.indicator dY ω ∂P
  have hG0_int : Integrable (A.indicator dY) P := hdY_int.integrableOn.integrable_indicator₀ hA_meas
  have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    simpa [Real.dist_eq] using (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul a b
  have hY_ball_int : ∀ z' ∈ Metric.ball z r, Integrable (fun ω ↦ max (Y z' ω - θ) 0) P :=
    fun z' hz' ↦ (((hY_int.sub (integrable_const θ)).abs).add (hK_int.mul_const ‖z' - z‖)).mono'
      (((hY_meas z').sub aestronglyMeasurable_const).sup aestronglyMeasurable_const) (by
        filter_upwards [hK_bound] with ω hω
        have h1 := hmax_lip (Y z' ω - θ) 0; rw [max_self, sub_zero, sub_zero] at h1
        have h2 : |Y z' ω - θ| ≤ |Y z ω - θ| + |Y z' ω - Y z ω| := by
          rw [show Y z' ω - θ = (Y z ω - θ) + (Y z' ω - Y z ω) by ring]; exact abs_add_le _ _
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [Real.norm_eq_abs]; linarith [hω z' hz', h1, h2])
  have hGrad_excess : HasGradientAt (fun z' ↦ ∫ ω, max (Y z' ω - θ) 0 ∂P) G0 z := by
    let F : Euc(d) → Ω → ℝ := fun δz ω ↦ ‖δz‖⁻¹ *
      (max (Y (z + δz) ω - θ) 0 - max (Y z ω - θ) 0 - A.indicator (fun ω' ↦ ⟪dY ω', δz⟫_ℝ) ω)
    have hind_int : ∀ δz : Euc(d), Integrable (A.indicator (fun ω ↦ ⟪dY ω, δz⟫_ℝ)) P := fun δz ↦ by
      have heq : (fun ω ↦ ⟪dY ω, δz⟫_ℝ) = fun ω ↦ (innerSL ℝ δz) (dY ω) := by
        ext ω; simp [real_inner_comm]
      rw [heq]; exact ((innerSL ℝ δz).integrable_comp hdY_int).integrableOn.integrable_indicator₀
        hA_meas
    have hF_meas : ∀ᶠ δz in 𝓝[≠] (0 : Euc(d)), AEStronglyMeasurable (F δz) P :=
      Eventually.of_forall fun δz ↦
        (((((hY_meas (z + δz)).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const).sub
          (((hY_meas z).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)).sub
          (hind_int δz).aestronglyMeasurable).const_mul ‖δz‖⁻¹
    have hF_bound : ∀ᶠ δz in 𝓝[≠] (0 : Euc(d)), ∀ᵐ ω ∂P, ‖F δz ω‖ ≤ 2 * K ω := by
      have hnhds : {δz : Euc(d) | ‖δz‖ < r} ∈ 𝓝 (0 : Euc(d)) := by
        simpa [Metric.ball, dist_zero_right] using Metric.ball_mem_nhds (0 : Euc(d)) hr_pos
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with δz hδz_r hδz_ne
      have hpos : 0 < ‖δz‖ := norm_pos_iff.mpr hδz_ne
      filter_upwards [hK_bound, hK_nonneg, hdY_norm_le] with ω hω hK0 hdω
      have h1 : |max (Y (z + δz) ω - θ) 0 - max (Y z ω - θ) 0| ≤ K ω * ‖δz‖ :=
        (hmax_lip _ _).trans (by
          simpa [sub_sub_sub_cancel_right] using hω (z + δz) (by simpa [dist_eq_norm] using hδz_r))
      have h2 : |A.indicator (fun ω' ↦ ⟪dY ω', δz⟫_ℝ) ω| ≤ K ω * ‖δz‖ := by
        by_cases hωA : ω ∈ A
        · rw [Set.indicator_of_mem hωA]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdω hpos.le)
        · rw [Set.indicator_of_notMem hωA, abs_zero]; exact mul_nonneg hK0 hpos.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact ((mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2))
        (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp; ring))
    have h_ne_theta : ∀ᵐ ω ∂P, Y z ω ≠ θ := ae_iff.mpr (by
      simpa [ne_eq] using (isAtomFreeRV_iff_measure_eq_zero (hY_meas z).aemeasurable).mp hY_atom θ)
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun δz ↦ F δz ω) (𝓝[≠] 0) (𝓝 0) := by
      filter_upwards [h_ne_theta] with ω hω_ne
      have hcont : Tendsto (fun δz : Euc(d) ↦ Y (z + δz) ω - θ) (𝓝 0) (𝓝 (Y z ω - θ)) :=
        ((hGrad ω).hasFDerivAt.continuousAt.tendsto.comp
          ((continuous_const.add continuous_id).tendsto' 0 z (add_zero z))).sub tendsto_const_nhds
      rcases lt_or_gt_of_ne hω_ne with hlt | hgt
      · have hnotA : ω ∉ A := by simp [A, hlt]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds (sub_neg.mpr hlt)))]
          with δz hneg
        simp [F, max_eq_right hneg.le, max_eq_right (sub_neg.mpr hlt).le, hnotA]
      · have hA : ω ∈ A := by simp [A, hgt.le]
        have hev_pos : ∀ᶠ δz in 𝓝[≠] (0 : Euc(d)), 0 < Y (z + δz) ω - θ :=
          nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (sub_pos.mpr hgt)))
        have hiso := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hGrad ω).hasFDerivAt).bound
        rw [Metric.tendsto_nhds]; intro ε hε
        have hiso_ev : ∀ᶠ δz in 𝓝 (0 : Euc(d)),
            |Y (z + δz) ω - Y z ω - ⟪dY ω, δz⟫_ℝ| ≤ (ε / 2) * ‖δz‖ := by
          simpa [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hiso (half_pos hε)
        filter_upwards [hev_pos, nhdsWithin_le_nhds hiso_ev, self_mem_nhdsWithin]
          with δz hpos hlin hne
        have hnpos : 0 < ‖δz‖ := norm_pos_iff.mpr hne
        have hnum : max (Y (z + δz) ω - θ) 0 - max (Y z ω - θ) 0 -
            A.indicator (fun ω' ↦ ⟪dY ω', δz⟫_ℝ) ω = Y (z + δz) ω - Y z ω - ⟪dY ω, δz⟫_ℝ := by
          rw [max_eq_left hpos.le, max_eq_left (sub_nonneg.mpr hgt.le), Set.indicator_of_mem hA]
          ring
        rw [Real.dist_eq, sub_zero]
        simp only [F, hnum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
        calc ‖δz‖⁻¹ * |Y (z + δz) ω - Y z ω - ⟪dY ω, δz⟫_ℝ|
            ≤ ‖δz‖⁻¹ * ((ε / 2) * ‖δz‖) := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hnpos.le)
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
    have htend := (tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 2 * K ω) hF_meas
      hF_bound (hK_int.const_mul 2) hF_lim).norm
    rw [integral_zero, norm_zero] at htend
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    have hsub_ev : Tendsto (fun z' : Euc(d) ↦ z' - z) (𝓝[≠] z) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).tendsto' z 0
        (sub_self z)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z' hz' ↦ sub_ne_zero.mpr hz')⟩
    filter_upwards [Metric.ball_mem_nhds z hr_pos, eventually_nhdsWithin_iff.mp
      ((htend.comp hsub_ev).eventually (gt_mem_nhds hc))] with z' hz'_ball hz'_lim
    by_cases hxz : z' = z
    · subst hxz; simp
    · have hnpos : 0 < ‖z' - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
      have hinner : ⟪G0, z' - z⟫_ℝ = ∫ ω, A.indicator (fun ω' ↦ ⟪dY ω', z' - z⟫_ℝ) ω ∂P := by
        rw [real_inner_comm]; change (innerSL ℝ (z' - z)) (∫ ω, A.indicator dY ω ∂P) = _
        rw [← (innerSL ℝ (z' - z)).integral_comp_comm hG0_int]
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, innerSL_apply_apply, real_inner_comm]
        · simp [h]
      have h12 := integral_sub (hY_ball_int z' hz'_ball)
        (hY_ball_int z (Metric.mem_ball_self hr_pos))
      have h123 := integral_sub ((hY_ball_int z' hz'_ball).sub
        (hY_ball_int z (Metric.mem_ball_self hr_pos))) (hind_int (z' - z))
      dsimp only [Pi.sub_apply] at h12 h123
      have hint_F : ∫ ω, F (z' - z) ω ∂P = ‖z' - z‖⁻¹ *
          ((∫ ω, max (Y z' ω - θ) 0 ∂P) - (∫ ω, max (Y z ω - θ) 0 ∂P) - ⟪G0, z' - z⟫_ℝ) := by
        dsimp only [F]; rw [add_sub_cancel, integral_const_mul, h123, h12, hinner]
      have hlt : ‖∫ ω, F (z' - z) ω ∂P‖ < c := hz'_lim hxz
      rw [hint_F, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le)] at hlt
      have hmul := mul_le_mul_of_nonneg_left hlt.le hnpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul, mul_comm] at hmul
  have hfull := (hGrad_excess.hasFDerivAt.const_mul (1 - τ)⁻¹).const_add θ
  have hG_eq : (1 - τ)⁻¹ • G0 = ∫ ω, (if θ ≤ Y z ω then (1 - τ)⁻¹ else 0) • dY ω ∂P := by
    rw [← integral_smul]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only
    by_cases h : θ ≤ Y z ω
    · have hm : ω ∈ A := h; simp only [h, ↓reduceIte, Set.indicator_of_mem hm]
    · have hm : ω ∉ A := h
      simp only [h, ↓reduceIte, Set.indicator_of_notMem hm, smul_zero, zero_smul]
  rw [hasGradientAt_iff_hasFDerivAt]; convert hfull using 1
  rw [← hG_eq]; ext δz; simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]

section EulerMaruyamaCVaR

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N Nu d : ℕ}
  (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T σ : ℝ) (u0 : Euc(Nu))
  (ξ : Ω → Fin N → Euc(Nu)) (τ θ : ℝ) (z : Euc(d))
  (hg : Differentiable ℝ (Function.uncurry g)) (hf : Differentiable ℝ f) (hξ : AEMeasurable ξ P)
  (hQ_int : Integrable (fun ω ↦ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z) P)
  (hQ_atom : IsAtomFreeRV P (fun ω ↦ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z))
  (h_lip : ∃ r > 0, ∃ K : Ω → ℝ, Integrable K P ∧ ∀ᵐ ω ∂P, ∀ z' ∈ Metric.ball z r,
    |eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z' -
      eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z| ≤ K ω * ‖z' - z‖)

include hg hf hξ hQ_int hQ_atom h_lip in
/-- Repaired CVaR sensitivity (`HasGradientAt` form): the gradient of
`z' ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (Q_h(z', ω) - θ) 0 ∂P` at `z` equals the expectation of the product
of `(if θ ≤ Q_h(z, ω) then (1 - τ)⁻¹ else 0)` and `eulerMaruyamaTrapQoIGrad`. -/
theorem hasGradientAt_cvar_eulerMaruyamaTrapQoI :
    HasGradientAt
      (fun z' ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z' - θ) 0 ∂P)
      (∫ ω, (if θ ≤ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z then (1 - τ)⁻¹ else 0) •
        eulerMaruyamaTrapQoIGrad g f T N σ u0 (ξ ω) z ∂P) z :=
  hasGradientAt_cvar_of_lipschitz
    (fun ω ↦ hasGradientAt_eulerMaruyamaTrapQoI_adjoint g f T N σ u0 (ξ ω) z
      (fun _ ↦ hg _) (fun _ ↦ hf _)) hQ_int
    (fun z' ↦ ((continuous_eulerMaruyamaTrapQoI_noise g f hg.continuous hf.continuous T N σ u0
      z').measurable.comp_aemeasurable hξ).aestronglyMeasurable) hQ_atom h_lip

include hg hf hξ hQ_int hQ_atom h_lip in
/-- Direct `cvarPhi` form of `hasGradientAt_cvar_eulerMaruyamaTrapQoI`. -/
theorem hasGradientAt_cvarPhi_eulerMaruyamaTrapQoI :
    HasGradientAt
      (fun z' ↦ cvarPhi P τ (fun z'' ω ↦ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z'') θ z')
      (∫ ω, (if θ ≤ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z then (1 - τ)⁻¹ else 0) •
        eulerMaruyamaTrapQoIGrad g f T N σ u0 (ξ ω) z ∂P) z := by
  simpa only [cvarPhi_apply] using
    hasGradientAt_cvar_eulerMaruyamaTrapQoI g f T σ u0 ξ τ θ z hg hf hξ hQ_int hQ_atom h_lip

include hg hf hξ hQ_int hQ_atom h_lip in
/-- Repaired CVaR sensitivity equation placing `(if θ ≤ Q_h(z, ω) then (1 - τ)⁻¹ else 0)` inside
the expectation `∫ ω, ... ∂P`. -/
theorem appendixB_cvar_sensitivity_eq :
    gradient (fun z' ↦
        θ + (1 - τ)⁻¹ * ∫ ω, max (eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z' - θ) 0 ∂P) z =
      ∫ ω, (if θ ≤ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z then (1 - τ)⁻¹ else 0) •
        ∑ n : Fin N, (T / (N : ℝ)) • (((fderiv ℝ (fun z' ↦
            g (eulerMaruyamaState g σ (T / (N : ℝ)) u0 (ξ ω) z n.castSucc) z') z)†)
          (eulerMaruyamaAdjoint g f T N
            (eulerMaruyamaState g σ (T / (N : ℝ)) u0 (ξ ω) z) z n.succ)) ∂P := by
  simpa only [eulerMaruyamaTrapQoIGrad_apply] using
    (hasGradientAt_cvar_eulerMaruyamaTrapQoI g f T σ u0 ξ τ θ z hg hf hξ hQ_int hQ_atom
      h_lip).gradient

include hg hf hξ hQ_int hQ_atom h_lip in
/-- Agreement between the adjoint CVaR gradient of `cvarPhi` and `ouuGradZ P τ 0 0`. -/
theorem gradient_cvarPhi_eulerMaruyamaTrapQoI_eq_ouuGradZ :
    gradient
        (fun z' ↦ cvarPhi P τ (fun z'' ω ↦ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z'') θ z') z =
      ouuGradZ P τ 0 0 (fun z'' ω ↦ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z'')
        (fun z'' ω ↦ eulerMaruyamaTrapQoIGrad g f T N σ u0 (ξ ω) z'') θ z := by
  rw [(hasGradientAt_cvarPhi_eulerMaruyamaTrapQoI g f T σ u0 ξ τ θ z hg hf hξ hQ_int hQ_atom
    h_lip).gradient, ouuGradZ_apply, two_mul, zero_add, zero_smul, add_zero, ← integral_smul]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only
  by_cases h : θ ≤ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω) z
  · have hm : ω ∈ {ω' | θ ≤ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω') z} := h
    simp only [h, ↓reduceIte, Set.indicator_of_mem hm]
  · have hm : ω ∉ {ω' | θ ≤ eulerMaruyamaTrapQoI g f T N σ u0 (ξ ω') z} := h
    simp only [h, ↓reduceIte, Set.indicator_of_notMem hm, zero_smul, smul_zero]

end EulerMaruyamaCVaR

end CVaRSensitivity

end Papers.arxiv_2210_03485
