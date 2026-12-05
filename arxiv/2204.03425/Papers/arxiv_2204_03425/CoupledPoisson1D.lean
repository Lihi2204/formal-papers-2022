module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Jan ten Thije Boonkkamp,
   "Complete flux scheme for variable velocity fields: coupling between the advection-diffusion
   equation and the Poisson equation for the velocity field", arXiv:2204.03425,
   https://arxiv.org/abs/2204.03425. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03425.PiecewiseLinearFlux1D

/-!
# Coupling Between the 1D Advection-Diffusion and Poisson Equations

This module formalizes Section 3.4 of Cheng and ten Thije Boonkkamp (`arXiv:2204.03425`),
connecting the discrete fluxes of Sections 3.2 and 3.3 to the discrete potential $\varphi_j$ and
source term $s_{\mathrm{P}, j}$ of the 1D Poisson equation $-\varphi'' = s_{\mathrm{P}}$:
- Section 3.4.1 (`\label{sec:pwc_coupled}`): central-difference velocity reconstruction
  $V_{j+1/2} = -(\varphi_{j+1} - \varphi_j)/\Delta x$, the homogeneous Poisson BVP potential
  $\varphi_{\mathrm{h}}$, and equivalence of `\eqref{eq:flux_pwc}` with the piecewise-constant
  fluxes `\eqref{eq:HF_std}`–`\eqref{eq:IF_std}`.
- Section 3.4.2 (`\label{sec:pwl_coupled}`): finite-volume Poisson balance
  $V_{j+1/2} - V_{j-1/2} = s_{\mathrm{P}, j} \Delta x$, two-cell derivative reconstruction
  $(V_{j+3/2} - V_{j-1/2})/(2\Delta x) = s_{\mathrm{P}, j+1/2}$, particular and complete
  Poisson BVP potentials $\varphi_{\mathrm{p}}$ and $\varphi_{\mathrm{C}} = \varphi_{\mathrm{h}} +
  \varphi_{\mathrm{p}}$, and the coupled quadratic Péclet and correction formulas
  `\eqref{eq:flux_pwl}` and $Q_{j+1/2} = \frac{\mu}{D} s_{\mathrm{P}, j+1/2} \frac{\Delta x^2}{2}$.

## Main declarations
- `discreteVelHalf`, `poissonHomPotential`, `pecletCoupled`, `coupled_pwc_flux_eq_std`
- `fvPoissonBalance1D`, `interfaceSourcePoisson`, `discreteVelGrad_eq_interfaceSourcePoisson`
- `poissonPartPotential`, `poissonCompletePotential`, `neg_deriv_deriv_poissonCompletePotential`
- `neg_deriv_poissonCompletePotential_div_eq_velocityPwl`, `coupled_pwl_localPeclet_eq_pecletQuad`,
  `coupled_pwl_flux_eq_pecletQuad`

## Source correspondence
- `CF_vel_final.tex` Section 3.4.1 (`sec:pwc_coupled`): Eqs. `(25)`–`(28)`
- `CF_vel_final.tex` Section 3.4.2 (`sec:pwl_coupled`): Eqs. `(29)`–`(32)`
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open MeasureTheory intervalIntegral

/-! ### Piecewise-Constant Coupled Velocity from Homogeneous Poisson BVP -/

/-- Second-order central-difference velocity reconstruction at interface $x_{j+1/2}$
(`\eqref{eq:V_ctr}`): $V_{j+1/2} = -\frac{\varphi_{j+1} - \varphi_j}{\Delta x}$. -/
noncomputable def discreteVelHalf (φ_j φ_j1 Δx : ℝ) : ℝ :=
  -(φ_j1 - φ_j) / Δx

theorem discreteVelHalf_def (φ_j φ_j1 Δx : ℝ) :
    discreteVelHalf φ_j φ_j1 Δx = -(φ_j1 - φ_j) / Δx :=
  rfl

/-- Homogeneous Poisson BVP solution on scaled interval $[0, 1]$ (`\eqref{eq:sol_h}`):
$\varphi_{\mathrm{h}}(\eta) = (\varphi_{j+1} - \varphi_j)\eta + \varphi_j$. -/
noncomputable def poissonHomPotential (φ_j φ_j1 η : ℝ) : ℝ :=
  (φ_j1 - φ_j) * η + φ_j

theorem poissonHomPotential_def (φ_j φ_j1 η : ℝ) :
    poissonHomPotential φ_j φ_j1 η = (φ_j1 - φ_j) * η + φ_j :=
  rfl

@[simp]
theorem poissonHomPotential_zero (φ_j φ_j1 : ℝ) :
    poissonHomPotential φ_j φ_j1 0 = φ_j := by
  simp [poissonHomPotential_def]

@[simp]
theorem poissonHomPotential_one (φ_j φ_j1 : ℝ) :
    poissonHomPotential φ_j φ_j1 1 = φ_j1 := by
  simp [poissonHomPotential_def]

/-- First and second derivatives of $\varphi_{\mathrm{h}}$: $-\varphi_{\mathrm{h}}''(\eta) = 0$
and $-\varphi_{\mathrm{h}}'(\eta)/\Delta x = V_{j+1/2}$. -/
theorem deriv_poissonHomPotential (φ_j φ_j1 η : ℝ) :
    deriv (poissonHomPotential φ_j φ_j1) η = φ_j1 - φ_j := by
  have hd : HasDerivAt (poissonHomPotential φ_j φ_j1) (φ_j1 - φ_j) η := by
    have hid : HasDerivAt (fun t : ℝ ↦ (φ_j1 - φ_j) * t) (φ_j1 - φ_j) η := by
      simpa [id_def] using (hasDerivAt_id η).const_mul (φ_j1 - φ_j)
    exact hid.add_const φ_j
  exact hd.deriv

theorem neg_deriv_deriv_poissonHomPotential (φ_j φ_j1 η : ℝ) :
    -deriv (deriv (poissonHomPotential φ_j φ_j1)) η = 0 := by
  have hfn : deriv (poissonHomPotential φ_j φ_j1) = fun _ ↦ φ_j1 - φ_j :=
    funext (deriv_poissonHomPotential φ_j φ_j1)
  rw [hfn, deriv_const, neg_zero]

/-- Coupled interface Péclet number
$\mathrm{Pe}_{j+1/2} = -\frac{\mu}{D}(\varphi_{j+1} - \varphi_j)$ (`line 441`). -/
noncomputable def pecletCoupled (μ D φ_j φ_j1 : ℝ) : ℝ :=
  -(μ / D) * (φ_j1 - φ_j)

theorem pecletCoupled_def (μ D φ_j φ_j1 : ℝ) :
    pecletCoupled μ D φ_j φ_j1 = -(μ / D) * (φ_j1 - φ_j) :=
  rfl

theorem pecletStd_discreteVelHalf {μ D Δx φ_j φ_j1 : ℝ} (hΔx : Δx ≠ 0) :
    pecletStd μ D Δx (discreteVelHalf φ_j φ_j1 Δx) = pecletCoupled μ D φ_j φ_j1 := by
  rw [pecletStd_def, discreteVelHalf_def, pecletCoupled_def]
  field_simp

/-- Relation between the homogeneous Poisson potential $\varphi_{\mathrm{h}}$ and the local
Péclet function: $-\frac{\mu}{D}(\varphi_{\mathrm{h}}(\eta) - \varphi_{\mathrm{h}}(1/2)) =
\mathrm{Pe}_{j+1/2}(\eta - 1/2)$. -/
theorem neg_mu_div_D_poissonHomPotential_sub_half (μ D φ_j φ_j1 η : ℝ) :
    -(μ / D) * (poissonHomPotential φ_j φ_j1 η - poissonHomPotential φ_j φ_j1 (1 / 2)) =
      pecletCoupled μ D φ_j φ_j1 * (η - 1 / 2) := by
  rw [poissonHomPotential_def, poissonHomPotential_def, pecletCoupled_def]
  ring

/-- Coupled piecewise-constant flux theorem (`\eqref{eq:flux_pwc}`, lines 424–442):
evaluating `\eqref{eq:flux_exact}` with potential $\varphi_{\mathrm{h}}$ reproduces the
piecewise-constant homogeneous and inhomogeneous fluxes `\eqref{eq:HF_std}`–`\eqref{eq:IF_std}`
with $\mathrm{Pe}_{j+1/2} = -\frac{\mu}{D}(\varphi_{j+1} - \varphi_j)$. -/
theorem coupled_pwc_flux_eq_std (μ D Δx φ_j φ_j1 c_j c_j1 s_j s_j1 : ℝ) :
    exactCompleteFlux1D D Δx (fun η ↦ -(μ / D) * poissonHomPotential φ_j φ_j1 η)
        c_j c_j1 s_j s_j1 =
      completeFluxStd1D D Δx (pecletCoupled μ D φ_j φ_j1) c_j c_j1 s_j s_j1 := by
  have hΛ : (fun η ↦ -(μ / D) * poissonHomPotential φ_j φ_j1 η) =
      fun η ↦ pecletCoupled μ D φ_j φ_j1 * (η - 1 / 2) +
        (-(μ / D) * poissonHomPotential φ_j φ_j1 (1 / 2)) := by
    ext η
    have hsub := neg_mu_div_D_poissonHomPotential_sub_half μ D φ_j φ_j1 η
    linarith
  rw [hΛ, exactCompleteFlux1D_add_const]
  exact exactCompleteFlux1D_const_velocity D Δx (pecletCoupled μ D φ_j φ_j1) c_j c_j1 s_j s_j1

/-! ### Piecewise-Linear Coupled Velocity from Complete Poisson BVP -/

/-- Finite-volume Poisson balance on cell $K_j$ (`\eqref{eq:Poisson_FV}`):
$V_{j+1/2} - V_{j-1/2} = s_{\mathrm{P}, j} \Delta x$. -/
def fvPoissonBalance1D (V_left V_right sP_j Δx : ℝ) : Prop :=
  V_right - V_left = sP_j * Δx

/-- Interface Poisson source average $s_{\mathrm{P}, j+1/2} = \frac{1}{2}(s_{\mathrm{P}, j} +
s_{\mathrm{P}, j+1})$ (`\eqref{eq:V'_j.5}`). -/
noncomputable def interfaceSourcePoisson (sP_j sP_j1 : ℝ) : ℝ :=
  (1 / 2) * (sP_j + sP_j1)

theorem interfaceSourcePoisson_def (sP_j sP_j1 : ℝ) :
    interfaceSourcePoisson sP_j sP_j1 = (1 / 2) * (sP_j + sP_j1) :=
  rfl

/-- Two-cell central difference for $V_{x, j+1/2}$ (`\eqref{eq:V'_j.5}`):
summing the finite-volume Poisson balances on $K_j$ and $K_{j+1}$ yields
$\frac{V_{j+3/2} - V_{j-1/2}}{2\Delta x} = s_{\mathrm{P}, j+1/2}$. -/
theorem discreteVelGrad_eq_interfaceSourcePoisson
    {V_prev V_half V_next sP_j sP_j1 Δx : ℝ} (hΔx : Δx ≠ 0)
    (h1 : fvPoissonBalance1D V_prev V_half sP_j Δx)
    (h2 : fvPoissonBalance1D V_half V_next sP_j1 Δx) :
    (V_next - V_prev) / (2 * Δx) = interfaceSourcePoisson sP_j sP_j1 := by
  rw [fvPoissonBalance1D] at h1 h2
  rw [interfaceSourcePoisson_def]
  have hsum : V_next - V_prev = (sP_j + sP_j1) * Δx := by linarith
  rw [hsum]
  field_simp

/-- Particular solution to the scaled Poisson BVP $-\varphi'' = s_{\mathrm{P}, j+1/2} \Delta x^2$
with homogeneous Dirichlet conditions $\varphi_{\mathrm{p}}(0) = \varphi_{\mathrm{p}}(1) = 0$
(`line 474`): $\varphi_{\mathrm{p}}(\eta) = s_{\mathrm{P}, j+1/2} \frac{\Delta x^2}{2}
(\eta - \eta^2)$. -/
noncomputable def poissonPartPotential (sP_half Δx η : ℝ) : ℝ :=
  sP_half * (Δx ^ 2 / 2) * (η - η ^ 2)

theorem poissonPartPotential_def (sP_half Δx η : ℝ) :
    poissonPartPotential sP_half Δx η = sP_half * (Δx ^ 2 / 2) * (η - η ^ 2) :=
  rfl

@[simp]
theorem poissonPartPotential_zero (sP_half Δx : ℝ) :
    poissonPartPotential sP_half Δx 0 = 0 := by
  simp [poissonPartPotential_def]

@[simp]
theorem poissonPartPotential_one (sP_half Δx : ℝ) :
    poissonPartPotential sP_half Δx 1 = 0 := by
  simp [poissonPartPotential_def]

/-- Complete solution $\varphi_{\mathrm{C}} = \varphi_{\mathrm{h}} + \varphi_{\mathrm{p}}$ to the
scaled Poisson boundary-value problem `\eqref{eq:BVPpoiss}` (`line 472`). -/
noncomputable def poissonCompletePotential (φ_j φ_j1 sP_half Δx η : ℝ) : ℝ :=
  poissonHomPotential φ_j φ_j1 η + poissonPartPotential sP_half Δx η

theorem poissonCompletePotential_def (φ_j φ_j1 sP_half Δx η : ℝ) :
    poissonCompletePotential φ_j φ_j1 sP_half Δx η =
      poissonHomPotential φ_j φ_j1 η + poissonPartPotential sP_half Δx η :=
  rfl

@[simp]
theorem poissonCompletePotential_zero (φ_j φ_j1 sP_half Δx : ℝ) :
    poissonCompletePotential φ_j φ_j1 sP_half Δx 0 = φ_j := by
  simp [poissonCompletePotential_def]

@[simp]
theorem poissonCompletePotential_one (φ_j φ_j1 sP_half Δx : ℝ) :
    poissonCompletePotential φ_j φ_j1 sP_half Δx 1 = φ_j1 := by
  simp [poissonCompletePotential_def]

theorem deriv_poissonCompletePotential (φ_j φ_j1 sP_half Δx η : ℝ) :
    deriv (poissonCompletePotential φ_j φ_j1 sP_half Δx) η =
      (φ_j1 - φ_j) + sP_half * (Δx ^ 2 / 2) * (1 - 2 * η) := by
  have hd : HasDerivAt (poissonCompletePotential φ_j φ_j1 sP_half Δx)
      ((φ_j1 - φ_j) + sP_half * (Δx ^ 2 / 2) * (1 - 2 * η)) η := by
    have hhom : HasDerivAt (poissonHomPotential φ_j φ_j1) (φ_j1 - φ_j) η := by
      have hid : HasDerivAt (fun t : ℝ ↦ (φ_j1 - φ_j) * t) (φ_j1 - φ_j) η := by
        simpa [id_def] using (hasDerivAt_id η).const_mul (φ_j1 - φ_j)
      exact hid.add_const φ_j
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (2 * η) η := by
      refine ((hasDerivAt_id η).mul (hasDerivAt_id η)).congr_deriv ?_
      simp
      ring
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t * t) (1 - 2 * η) η := by
      have hfn : (fun t : ℝ ↦ t - t * t) = fun t ↦ t + -(t * t) :=
        funext fun t ↦ sub_eq_add_neg _ _
      rw [hfn]
      exact (hasDerivAt_id η).add hsq.neg
    have hpart : HasDerivAt (poissonPartPotential sP_half Δx)
        (sP_half * (Δx ^ 2 / 2) * (1 - 2 * η)) η := by
      convert hsub.const_mul (sP_half * (Δx ^ 2 / 2)) using 1
      ext t
      rw [poissonPartPotential_def]
      ring
    exact hhom.add hpart
  exact hd.deriv

/-- Verification that $\varphi_{\mathrm{C}}$ solves the Poisson BVP
$-\varphi_{\mathrm{C}}''(\eta) = s_{\mathrm{P}, j+1/2} \Delta x^2$ (`\eqref{eq:BVPpoiss}`). -/
theorem neg_deriv_deriv_poissonCompletePotential (φ_j φ_j1 sP_half Δx η : ℝ) :
    -deriv (deriv (poissonCompletePotential φ_j φ_j1 sP_half Δx)) η = sP_half * Δx ^ 2 := by
  have hfn : deriv (poissonCompletePotential φ_j φ_j1 sP_half Δx) =
      fun t ↦ (φ_j1 - φ_j) + sP_half * (Δx ^ 2 / 2) * (1 - 2 * t) :=
    funext (deriv_poissonCompletePotential φ_j φ_j1 sP_half Δx)
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ (φ_j1 - φ_j) + sP_half * (Δx ^ 2 / 2) * (1 - 2 * t))
      (-(sP_half * Δx ^ 2)) η := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) η := by
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 η := by
        simpa [id_def] using (hasDerivAt_id η).const_mul (2 : ℝ)
      simpa using h2.const_sub (1 : ℝ)
    refine ((hlin.const_mul (sP_half * (Δx ^ 2 / 2))).const_add (φ_j1 - φ_j)).congr_deriv ?_
    ring
  rw [hd.deriv, neg_neg]

/-- Reconstructed velocity from $\varphi_{\mathrm{C}}$:
$-\varphi_{\mathrm{C}}'(\eta)/\Delta x =
V_{j+1/2} + s_{\mathrm{P}, j+1/2} \Delta x (\eta - 1/2)$,
matching `\eqref{eq:V_pcwise_lin}` with $\alpha_j = 1$ and
$V_{x, j+1/2} = s_{\mathrm{P}, j+1/2}$. -/
theorem neg_deriv_poissonCompletePotential_div_eq_velocityPwl
    {φ_j φ_j1 sP_half Δx : ℝ} (hΔx : Δx ≠ 0) (η : ℝ) :
    -deriv (poissonCompletePotential φ_j φ_j1 sP_half Δx) η / Δx =
      velocityPwl (discreteVelHalf φ_j φ_j1 Δx) sP_half Δx 1 η := by
  rw [deriv_poissonCompletePotential, velocityPwl_def, discreteVelHalf_def]
  field_simp
  ring

/-- Coupled quadratic Péclet identity (`\eqref{eq:flux_pwl}`, line 477):
$-\frac{\mu}{D}(\varphi_{\mathrm{C}}(\eta) - \varphi_{\mathrm{C}}(1/2)) =
\mathrm{Pe}_{j+1/2}(\eta - 1/2) + Q_{j+1/2}(\eta - 1/2)^2$ where
$Q_{j+1/2} = \frac{\mu}{D} s_{\mathrm{P}, j+1/2} \frac{\Delta x^2}{2}$. -/
theorem coupled_pwl_localPeclet_eq_pecletQuad (μ D Δx φ_j φ_j1 sP_half η : ℝ) :
    -(μ / D) * (poissonCompletePotential φ_j φ_j1 sP_half Δx η -
        poissonCompletePotential φ_j φ_j1 sP_half Δx (1 / 2)) =
      pecletQuad (pecletCoupled μ D φ_j φ_j1) (velGradParam μ D Δx sP_half) 1 η := by
  rw [poissonCompletePotential_def, poissonCompletePotential_def,
    poissonHomPotential_def, poissonHomPotential_def,
    poissonPartPotential_def, poissonPartPotential_def,
    pecletQuad_def, pecletCoupled_def, velGradParam_def]
  ring

/-- Coupled piecewise-linear complete flux identity (`\eqref{eq:flux_pwl}`, lines 466–477):
evaluating `\eqref{eq:flux_exact}` with potential $\varphi_{\mathrm{C}}$ equals evaluating it
with the quadratic local Péclet polynomial `\eqref{eq:Peclet_quad}` at $\alpha_j = 1$,
$\mathrm{Pe}_{j+1/2} = -\frac{\mu}{D}(\varphi_{j+1} - \varphi_j)$, and
$Q_{j+1/2} = \frac{\mu}{D} s_{\mathrm{P}, j+1/2} \frac{\Delta x^2}{2}$. -/
theorem coupled_pwl_flux_eq_pecletQuad
    (μ D Δx φ_j φ_j1 sP_half c_j c_j1 s_j s_j1 : ℝ) :
    exactCompleteFlux1D D Δx
        (fun η ↦ -(μ / D) * poissonCompletePotential φ_j φ_j1 sP_half Δx η)
        c_j c_j1 s_j s_j1 =
      exactCompleteFlux1D D Δx
        (pecletQuad (pecletCoupled μ D φ_j φ_j1) (velGradParam μ D Δx sP_half) 1)
        c_j c_j1 s_j s_j1 := by
  have hΛ : (fun η ↦ -(μ / D) * poissonCompletePotential φ_j φ_j1 sP_half Δx η) =
      fun η ↦ pecletQuad (pecletCoupled μ D φ_j φ_j1) (velGradParam μ D Δx sP_half) 1 η +
        (-(μ / D) * poissonCompletePotential φ_j φ_j1 sP_half Δx (1 / 2)) := by
    ext η
    have hsub := coupled_pwl_localPeclet_eq_pecletQuad μ D Δx φ_j φ_j1 sP_half η
    linarith
  rw [hΛ, exactCompleteFlux1D_add_const]

end Papers.arxiv_2204_03425
