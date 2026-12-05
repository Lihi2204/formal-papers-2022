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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Advection-Diffusion-Poisson Model and Integral Flux Representation

This module formalizes Sections 2 and 3.1 of Cheng and ten Thije Boonkkamp (`arXiv:2204.03425`),
establishing the stationary 1D advection-diffusion equation coupled to the Poisson equation,
the finite-volume conservation law, the local Péclet function, the integrating-factor identity,
and the exact integral representation of the homogeneous and inhomogeneous complete fluxes.

## Main declarations
- `advDiffFlux1D`, `advDiffOp1D`, `poissonOp1D`, `velocityFromPotential1D`
- `gridNode`, `cellInterface`, `fv_balance_of_flux_deriv`, `fv_balance_of_flux_deriv_nonvacuous`
- `scaledCoord`, `unscaledCoord`, `scaledFlux`, `localPeclet`
- `hasDerivAt_localPeclet`, `scaledFlux_eq_integratingFactor`
- `piecewiseSource1D`, `hatSource1D`, `integral_piecewiseSource1D_eq_hatSource1D`
- `exactHomFlux1D`, `exactInhomFlux1D`, `exactCompleteFlux1D`
- `complete_flux_exact_representation`, `complete_flux_exact_representation_nonvacuous`

## Source correspondence
- `CF_vel_final.tex` Section 2 (`sec:Model`): Eqs. `(1a)`–`(1b)`
- `CF_vel_final.tex` Section 3.1 (`sec:CF_integral_rep`): Eqs. `(2a)`–`(7c)`
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open MeasureTheory intervalIntegral

/-! ### Continuous 1D Coupled Model -/

/-- Continuous 1D advection-diffusion flux $f(x) = \mu c(x) V(x) - D c'(x)$. -/
noncomputable def advDiffFlux1D (μ D : ℝ) (V c : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ * c x * V x - D * deriv c x

theorem advDiffFlux1D_def (μ D : ℝ) (V c : ℝ → ℝ) (x : ℝ) :
    advDiffFlux1D μ D V c x = μ * c x * V x - D * deriv c x :=
  rfl

/-- Stationary 1D advection-diffusion differential operator
$\frac{\mathrm{d}}{\mathrm{d}x}(\mu c V - D \frac{\mathrm{d}c}{\mathrm{d}x})$. -/
noncomputable def advDiffOp1D (μ D : ℝ) (V c : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (advDiffFlux1D μ D V c) x

theorem advDiffOp1D_def (μ D : ℝ) (V c : ℝ → ℝ) (x : ℝ) :
    advDiffOp1D μ D V c x = deriv (advDiffFlux1D μ D V c) x :=
  rfl

/-- One-dimensional Poisson differential operator $-\frac{\mathrm{d}^2 \varphi}{\mathrm{d}x^2}$. -/
noncomputable def poissonOp1D (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv φ) x

theorem poissonOp1D_def (φ : ℝ → ℝ) (x : ℝ) :
    poissonOp1D φ x = -deriv (deriv φ) x :=
  rfl

/-- Velocity field $V(x) = -\frac{\mathrm{d}\varphi}{\mathrm{d}x}$ induced by $\varphi$. -/
noncomputable def velocityFromPotential1D (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv φ x

theorem velocityFromPotential1D_def (φ : ℝ → ℝ) (x : ℝ) :
    velocityFromPotential1D φ x = -deriv φ x :=
  rfl

/-- Compatibility between the 1D Poisson equation $-\varphi'' = s_{\mathrm{P}}$ and
$V' = s_{\mathrm{P}}$ under $V = -\varphi'$. -/
theorem deriv_velocityFromPotential1D_eq_poissonOp1D (φ : ℝ → ℝ) (x : ℝ) :
    deriv (velocityFromPotential1D φ) x = poissonOp1D φ x := by
  have hfun : velocityFromPotential1D φ = fun t ↦ -deriv φ t := rfl
  rw [hfun, poissonOp1D_def]
  by_cases hd : DifferentiableAt ℝ (deriv φ) x
  · exact hd.hasDerivAt.neg.deriv
  · have hnd : ¬DifferentiableAt ℝ (fun t ↦ -deriv φ t) x := by
      intro hneg
      have := hneg.neg
      have hnn : (fun t ↦ -(-deriv φ t)) = deriv φ := funext fun t ↦ neg_neg _
      exact hd (hnn ▸ this)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, neg_zero]

/-! ### Uniform Mesh and Finite Volume Balance -/

/-- Uniform mesh node $x_j = x_0 + j \Delta x$. -/
noncomputable def gridNode (x₀ Δx : ℝ) (j : ℤ) : ℝ :=
  x₀ + (j : ℝ) * Δx

theorem gridNode_def (x₀ Δx : ℝ) (j : ℤ) :
    gridNode x₀ Δx j = x₀ + (j : ℝ) * Δx :=
  rfl

/-- Cell interface midpoint $x_{j+1/2} = x_j + \Delta x / 2$. -/
noncomputable def cellInterface (x₀ Δx : ℝ) (j : ℤ) : ℝ :=
  gridNode x₀ Δx j + Δx / 2

theorem cellInterface_def (x₀ Δx : ℝ) (j : ℤ) :
    cellInterface x₀ Δx j = gridNode x₀ Δx j + Δx / 2 :=
  rfl

/-- The control volume length between $x_{j-1/2}$ and $x_{j+1/2}$ equals $\Delta x$. -/
@[simp]
theorem cellInterface_sub_prev (x₀ Δx : ℝ) (j : ℤ) :
    cellInterface x₀ Δx j - cellInterface x₀ Δx (j - 1) = Δx := by
  simp only [cellInterface_def, gridNode_def, Int.cast_sub, Int.cast_one]
  ring

/-- Finite-volume conservation balance over a control volume $K_j = (x_{j-1/2}, x_{j+1/2})$:
if $f'(x) = s(x)$ on $[x_{j-1/2}, x_{j+1/2}]$, then
$f(x_{j+1/2}) - f(x_{j-1/2}) = \int_{x_{j-1/2}}^{x_{j+1/2}} s(x)\,\mathrm{d}x$. -/
theorem fv_balance_of_flux_deriv {f s : ℝ → ℝ} {x₀ Δx : ℝ} {j : ℤ}
    (hΔx : 0 ≤ Δx)
    (hf : ∀ x ∈ Set.Icc (cellInterface x₀ Δx (j - 1)) (cellInterface x₀ Δx j),
      HasDerivAt f (s x) x)
    (hs : IntervalIntegrable s volume (cellInterface x₀ Δx (j - 1)) (cellInterface x₀ Δx j)) :
    f (cellInterface x₀ Δx j) - f (cellInterface x₀ Δx (j - 1)) =
      ∫ x in cellInterface x₀ Δx (j - 1)..cellInterface x₀ Δx j, s x := by
  have hle : cellInterface x₀ Δx (j - 1) ≤ cellInterface x₀ Δx j := by
    have hsub := cellInterface_sub_prev x₀ Δx j
    linarith
  have hf' : ∀ x ∈ Set.uIcc (cellInterface x₀ Δx (j - 1)) (cellInterface x₀ Δx j),
      HasDerivAt f (s x) x := by
    rwa [Set.uIcc_of_le hle]
  exact (integral_eq_sub_of_hasDerivAt hf' hs).symm

/-! ### Scaled Local Coordinates, Local Péclet Function and Integrating Factor -/

/-- Scaled local coordinate $\eta = (x - x_j) / \Delta x$ on $(x_j, x_{j+1})$. -/
noncomputable def scaledCoord (x_j Δx x : ℝ) : ℝ :=
  (x - x_j) / Δx

theorem scaledCoord_def (x_j Δx x : ℝ) :
    scaledCoord x_j Δx x = (x - x_j) / Δx :=
  rfl

/-- Inverse affine map $x(\eta) = x_j + \eta \Delta x$ from $[0, 1]$ to $[x_j, x_{j+1}]$. -/
noncomputable def unscaledCoord (x_j Δx η : ℝ) : ℝ :=
  x_j + η * Δx

theorem unscaledCoord_def (x_j Δx η : ℝ) :
    unscaledCoord x_j Δx η = x_j + η * Δx :=
  rfl

@[simp]
theorem scaledCoord_unscaledCoord (x_j Δx η : ℝ) (hΔx : Δx ≠ 0) :
    scaledCoord x_j Δx (unscaledCoord x_j Δx η) = η := by
  simp only [scaledCoord_def, unscaledCoord_def]
  field_simp
  ring

@[simp]
theorem unscaledCoord_scaledCoord (x_j Δx x : ℝ) (hΔx : Δx ≠ 0) :
    unscaledCoord x_j Δx (scaledCoord x_j Δx x) = x := by
  simp only [scaledCoord_def, unscaledCoord_def]
  field_simp
  ring

/-- Scaled advection-diffusion flux
$f(\eta) = \mu c(\eta) V(\eta) - \frac{D}{\Delta x} c'(\eta)$. -/
noncomputable def scaledFlux (μ D Δx : ℝ) (V c : ℝ → ℝ) (η : ℝ) : ℝ :=
  μ * c η * V η - (D / Δx) * deriv c η

theorem scaledFlux_def (μ D Δx : ℝ) (V c : ℝ → ℝ) (η : ℝ) :
    scaledFlux μ D Δx V c η = μ * c η * V η - (D / Δx) * deriv c η :=
  rfl

/-- Local Péclet function
$\Lambda(\eta) = \Delta x \int_{1/2}^{\eta} \frac{\mu}{D} V(\zeta)\,\mathrm{d}\zeta$. -/
noncomputable def localPeclet (μ D Δx : ℝ) (V : ℝ → ℝ) (η : ℝ) : ℝ :=
  Δx * ∫ ζ in (1 / 2 : ℝ)..η, (μ / D) * V ζ

theorem localPeclet_def (μ D Δx : ℝ) (V : ℝ → ℝ) (η : ℝ) :
    localPeclet μ D Δx V η = Δx * ∫ ζ in (1 / 2 : ℝ)..η, (μ / D) * V ζ :=
  rfl

@[simp]
theorem localPeclet_half (μ D Δx : ℝ) (V : ℝ → ℝ) :
    localPeclet μ D Δx V 2⁻¹ = 0 := by
  simp [localPeclet_def]

/-- Derivative of the local Péclet function: $\Lambda'(\eta) = \Delta x \frac{\mu}{D} V(\eta)$. -/
theorem hasDerivAt_localPeclet {μ D Δx : ℝ} {V : ℝ → ℝ} (hV : Continuous V) (η : ℝ) :
    HasDerivAt (localPeclet μ D Δx V) (Δx * ((μ / D) * V η)) η := by
  have hcont : Continuous (fun ζ ↦ (μ / D) * V ζ) := continuous_const.mul hV
  have hint := integral_hasDerivAt_right (hcont.intervalIntegrable (1 / 2) η)
    (hcont.stronglyMeasurableAtFilter volume (nhds η)) hcont.continuousAt
  exact hint.const_mul Δx

/-- Integrating-factor derivative identity:
$\frac{\mathrm{d}}{\mathrm{d}\eta}\big(c(\eta) e^{-\Lambda(\eta)}\big)
= -\frac{\Delta x}{D} e^{-\Lambda(\eta)} f(\eta)$. -/
theorem hasDerivAt_mul_exp_neg_localPeclet {μ D Δx : ℝ} {V c : ℝ → ℝ} {c' η : ℝ}
    (hD : D ≠ 0) (hΔx : Δx ≠ 0) (hV : Continuous V) (hc : HasDerivAt c c' η) :
    HasDerivAt (fun t ↦ c t * Real.exp (-localPeclet μ D Δx V t))
      (-(Δx / D) * Real.exp (-localPeclet μ D Δx V η) * (μ * c η * V η - (D / Δx) * c')) η := by
  have hΛ : HasDerivAt (fun t ↦ -localPeclet μ D Δx V t) (-(Δx * ((μ / D) * V η))) η :=
    (hasDerivAt_localPeclet hV η).neg
  have hexp : HasDerivAt (fun t ↦ Real.exp (-localPeclet μ D Δx V t))
      (Real.exp (-localPeclet μ D Δx V η) * -(Δx * ((μ / D) * V η))) η :=
    (Real.hasDerivAt_exp _).comp η hΛ
  have hprod := hc.mul hexp
  convert hprod using 1
  field_simp
  ring

/-- Scaled flux in integrating-factor form:
$f(\eta) = -\frac{D}{\Delta x}\big(c(\eta) e^{-\Lambda(\eta)}\big)' e^{\Lambda(\eta)}$. -/
theorem scaledFlux_eq_integratingFactor {μ D Δx : ℝ} {V c : ℝ → ℝ} {η : ℝ}
    (hD : D ≠ 0) (hΔx : Δx ≠ 0) (hV : Continuous V) (hc : DifferentiableAt ℝ c η) :
    scaledFlux μ D Δx V c η =
      -(D / Δx) * deriv (fun t ↦ c t * Real.exp (-localPeclet μ D Δx V t)) η *
        Real.exp (localPeclet μ D Δx V η) := by
  have hd := hasDerivAt_mul_exp_neg_localPeclet (μ := μ) hD hΔx hV hc.hasDerivAt
  rw [hd.deriv, scaledFlux_def]
  have hexp : Real.exp (-localPeclet μ D Δx V η) * Real.exp (localPeclet μ D Δx V η) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    μ * c η * V η - D / Δx * deriv c η =
        (-(D / Δx) * (-(Δx / D) * (μ * c η * V η - D / Δx * deriv c η))) * 1 := by
      field_simp
    _ = -(D / Δx) * (-(Δx / D) * Real.exp (-localPeclet μ D Δx V η) *
          (μ * c η * V η - D / Δx * deriv c η)) * Real.exp (localPeclet μ D Δx V η) := by
      rw [← hexp]
      ring

/-! ### Piecewise-Constant Source and Exact Complete Flux Representation -/

/-- Piecewise-constant source term $s(\eta) = s_j$ on $(0, 1/2)$ and $s_{j+1}$ on $(1/2, 1)$. -/
noncomputable def piecewiseSource1D (s_j s_j1 η : ℝ) : ℝ :=
  if η ≤ 1 / 2 then s_j else s_j1

/-- Integrated source $\hat{s}(\eta) = \Delta x \int_{1/2}^{\eta} s(\zeta)\,\mathrm{d}\zeta$
for the piecewise-constant source profile. -/
noncomputable def hatSource1D (s_j s_j1 Δx η : ℝ) : ℝ :=
  if η ≤ 1 / 2 then s_j * Δx * (η - 1 / 2) else s_j1 * Δx * (η - 1 / 2)

theorem hatSource1D_def (s_j s_j1 Δx η : ℝ) :
    hatSource1D s_j s_j1 Δx η =
      if η ≤ 1 / 2 then s_j * Δx * (η - 1 / 2) else s_j1 * Δx * (η - 1 / 2) :=
  rfl

theorem hatSource1D_of_le_half {s_j s_j1 Δx η : ℝ} (hη : η ≤ 1 / 2) :
    hatSource1D s_j s_j1 Δx η = s_j * Δx * (η - 1 / 2) := by
  rw [hatSource1D_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hη h

theorem hatSource1D_of_half_lt {s_j s_j1 Δx η : ℝ} (hη : 1 / 2 < η) :
    hatSource1D s_j s_j1 Δx η = s_j1 * Δx * (η - 1 / 2) := by
  rw [hatSource1D_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hη)

/-- Exact homogeneous component of the interface flux (`\eqref{eq:HF_exact}`):
$f_{j+1/2}^{\mathrm{h}} = -\frac{D}{\Delta x}\frac{c_{j+1} e^{-\Lambda(1)} - c_j e^{-\Lambda(0)}}
{\int_0^1 e^{-\Lambda(\eta)}\,\mathrm{d}\eta}$. -/
noncomputable def exactHomFlux1D (D Δx : ℝ) (Λ : ℝ → ℝ) (c_j c_j1 : ℝ) : ℝ :=
  -(D / Δx) * ((c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) /
    ∫ η in (0 : ℝ)..1, Real.exp (-Λ η))

theorem exactHomFlux1D_def (D Δx : ℝ) (Λ : ℝ → ℝ) (c_j c_j1 : ℝ) :
    exactHomFlux1D D Δx Λ c_j c_j1 =
      -(D / Δx) * ((c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) /
        ∫ η in (0 : ℝ)..1, Real.exp (-Λ η)) :=
  rfl

/-- Exact inhomogeneous component of the interface flux (`\eqref{eq:IF_exact}`):
$f_{j+1/2}^{\mathrm{i}} = -\Delta x
\frac{s_j \int_0^{1/2}(\eta - 1/2)e^{-\Lambda(\eta)}\,\mathrm{d}\eta
+ s_{j+1}\int_{1/2}^1 (\eta - 1/2)e^{-\Lambda(\eta)}\,\mathrm{d}\eta}
{\int_0^1 e^{-\Lambda(\eta)}\,\mathrm{d}\eta}$. -/
noncomputable def exactInhomFlux1D (Δx : ℝ) (Λ : ℝ → ℝ) (s_j s_j1 : ℝ) : ℝ :=
  -Δx * ((s_j * (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)) +
    s_j1 * (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η))) /
    ∫ η in (0 : ℝ)..1, Real.exp (-Λ η))

theorem exactInhomFlux1D_def (Δx : ℝ) (Λ : ℝ → ℝ) (s_j s_j1 : ℝ) :
    exactInhomFlux1D Δx Λ s_j s_j1 =
      -Δx * ((s_j * (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)) +
        s_j1 * (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η))) /
        ∫ η in (0 : ℝ)..1, Real.exp (-Λ η)) :=
  rfl

/-- Total exact interface flux $f_{j+1/2} = f_{j+1/2}^{\mathrm{h}} + f_{j+1/2}^{\mathrm{i}}$
(`\eqref{eq:flux_exact}`). -/
noncomputable def exactCompleteFlux1D (D Δx : ℝ) (Λ : ℝ → ℝ) (c_j c_j1 s_j s_j1 : ℝ) : ℝ :=
  exactHomFlux1D D Δx Λ c_j c_j1 + exactInhomFlux1D Δx Λ s_j s_j1

theorem exactCompleteFlux1D_def (D Δx : ℝ) (Λ : ℝ → ℝ) (c_j c_j1 s_j s_j1 : ℝ) :
    exactCompleteFlux1D D Δx Λ c_j c_j1 s_j s_j1 =
      exactHomFlux1D D Δx Λ c_j c_j1 + exactInhomFlux1D Δx Λ s_j s_j1 :=
  rfl

/-- Shifting the local Péclet function $\Lambda$ by an additive constant $C$ leaves the exact
homogeneous flux `\eqref{eq:HF_exact}` unchanged. -/
theorem exactHomFlux1D_add_const (D Δx : ℝ) (Λ : ℝ → ℝ) (C c_j c_j1 : ℝ) :
    exactHomFlux1D D Δx (fun η ↦ Λ η + C) c_j c_j1 = exactHomFlux1D D Δx Λ c_j c_j1 := by
  rw [exactHomFlux1D_def, exactHomFlux1D_def]
  congr 1
  have hexp1 : Real.exp (-(Λ 1 + C)) = Real.exp (-C) * Real.exp (-Λ 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp0 : Real.exp (-(Λ 0 + C)) = Real.exp (-C) * Real.exp (-Λ 0) := by
    rw [← Real.exp_add]; congr 1; ring
  have hint : (∫ η in (0 : ℝ)..1, Real.exp (-(Λ η + C))) =
      Real.exp (-C) * ∫ η in (0 : ℝ)..1, Real.exp (-Λ η) := by
    have hfn : (fun η ↦ Real.exp (-(Λ η + C))) = fun η ↦ Real.exp (-C) * Real.exp (-Λ η) := by
      ext η; rw [← Real.exp_add]; congr 1; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [hexp1, hexp0, hint]
  have hnum : c_j1 * (Real.exp (-C) * Real.exp (-Λ 1)) - c_j * (Real.exp (-C) * Real.exp (-Λ 0)) =
      Real.exp (-C) * (c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) := by ring
  rw [hnum, mul_div_mul_left _ _ (Real.exp_ne_zero (-C))]

/-- Shifting the local Péclet function $\Lambda$ by an additive constant $C$ leaves the exact
inhomogeneous flux `\eqref{eq:IF_exact}` unchanged. -/
theorem exactInhomFlux1D_add_const (Δx : ℝ) (Λ : ℝ → ℝ) (C s_j s_j1 : ℝ) :
    exactInhomFlux1D Δx (fun η ↦ Λ η + C) s_j s_j1 = exactInhomFlux1D Δx Λ s_j s_j1 := by
  rw [exactInhomFlux1D_def, exactInhomFlux1D_def]
  congr 1
  have hintL : (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-(Λ η + C))) =
      Real.exp (-C) * ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η) := by
    have hfn : (fun η ↦ (η - 1 / 2) * Real.exp (-(Λ η + C))) =
        fun η ↦ Real.exp (-C) * ((η - 1 / 2) * Real.exp (-Λ η)) := by
      ext η
      have he : Real.exp (-(Λ η + C)) = Real.exp (-C) * Real.exp (-Λ η) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  have hintR : (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-(Λ η + C))) =
      Real.exp (-C) * ∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η) := by
    have hfn : (fun η ↦ (η - 1 / 2) * Real.exp (-(Λ η + C))) =
        fun η ↦ Real.exp (-C) * ((η - 1 / 2) * Real.exp (-Λ η)) := by
      ext η
      have he : Real.exp (-(Λ η + C)) = Real.exp (-C) * Real.exp (-Λ η) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  have hint : (∫ η in (0 : ℝ)..1, Real.exp (-(Λ η + C))) =
      Real.exp (-C) * ∫ η in (0 : ℝ)..1, Real.exp (-Λ η) := by
    have hfn : (fun η ↦ Real.exp (-(Λ η + C))) = fun η ↦ Real.exp (-C) * Real.exp (-Λ η) := by
      ext η; rw [← Real.exp_add]; congr 1; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [hintL, hintR, hint]
  have hnum : s_j * (Real.exp (-C) * ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)) +
      s_j1 * (Real.exp (-C) * ∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η)) =
      Real.exp (-C) * (s_j * (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)) +
        s_j1 * (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η))) := by ring
  rw [hnum, mul_div_mul_left _ _ (Real.exp_ne_zero (-C))]

/-- Shifting the local Péclet function $\Lambda$ by an additive constant $C$ leaves the exact
complete flux `\eqref{eq:flux_exact}` unchanged. -/
theorem exactCompleteFlux1D_add_const (D Δx : ℝ) (Λ : ℝ → ℝ) (C c_j c_j1 s_j s_j1 : ℝ) :
    exactCompleteFlux1D D Δx (fun η ↦ Λ η + C) c_j c_j1 s_j s_j1 =
      exactCompleteFlux1D D Δx Λ c_j c_j1 s_j s_j1 := by
  rw [exactCompleteFlux1D_def, exactCompleteFlux1D_def,
    exactHomFlux1D_add_const, exactInhomFlux1D_add_const]

private lemma integral_exp_neg_localPeclet_pos {μ D Δx : ℝ} {V : ℝ → ℝ} (hV : Continuous V) :
    0 < ∫ η in (0 : ℝ)..1, Real.exp (-localPeclet μ D Δx V η) := by
  have hΛcont : Continuous (localPeclet μ D Δx V) := by
    rw [continuous_iff_continuousAt]
    intro η
    exact (hasDerivAt_localPeclet hV η).continuousAt
  have hcont : Continuous (fun η ↦ Real.exp (-localPeclet μ D Δx V η)) :=
    Real.continuous_exp.comp hΛcont.neg
  exact integral_pos (by norm_num) hcont.continuousOn
    (fun η _ ↦ (Real.exp_pos _).le) ⟨0, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩

private lemma integral_hatSource_mul_exp {s_j s_j1 Δx : ℝ} {Λ : ℝ → ℝ} (hΛ : Continuous Λ) :
    (∫ η in (0 : ℝ)..1, Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η) =
      Δx * (s_j * (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)) +
        s_j1 * (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η))) := by
  have hexp : Continuous (fun η ↦ Real.exp (-Λ η)) := Real.continuous_exp.comp hΛ.neg
  have hcontL : Continuous (fun η ↦ Real.exp (-Λ η) * (s_j * Δx * (η - 1 / 2))) :=
    hexp.mul (continuous_const.mul (continuous_id.sub continuous_const))
  have hcontR : Continuous (fun η ↦ Real.exp (-Λ η) * (s_j1 * Δx * (η - 1 / 2))) :=
    hexp.mul (continuous_const.mul (continuous_id.sub continuous_const))
  have hint1 : IntervalIntegrable (fun η ↦ Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η)
      volume 0 (1 / 2) := by
    refine (hcontL.intervalIntegrable 0 (1 / 2)).congr ?_
    intro η hη
    rw [Set.uIoc_of_le (by norm_num)] at hη
    simp [hatSource1D_of_le_half hη.2]
  have hint2 : IntervalIntegrable (fun η ↦ Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η)
      volume (1 / 2) 1 := by
    refine (hcontR.intervalIntegrable (1 / 2) 1).congr ?_
    intro η hη
    rw [Set.uIoc_of_le (by norm_num)] at hη
    simp [hatSource1D_of_half_lt hη.1]
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hleft : (∫ η in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η) =
      Δx * (s_j * ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)) := by
    have hcongr : (∫ η in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η) =
        ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (Δx * s_j) * ((η - 1 / 2) * Real.exp (-Λ η)) := by
      refine integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hη
      rw [hatSource1D_of_le_half hη.2]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  have hright : (∫ η in (1 / 2 : ℝ)..1, Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η) =
      Δx * (s_j1 * ∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η)) := by
    have hcongr : (∫ η in (1 / 2 : ℝ)..1, Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η) =
        ∫ η in (1 / 2 : ℝ)..1, (Δx * s_j1) * ((η - 1 / 2) * Real.exp (-Λ η)) := by
      refine integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hη
      rcases eq_or_lt_of_le hη.1 with rfl | hlt
      · simp [hatSource1D_def]
      · rw [hatSource1D_of_half_lt hlt]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  rw [hleft, hright]
  ring

/-- Exact integral representation theorem (`\eqref{eq:flux_exact}`–`\eqref{eq:IF_exact}`):
if $c \in C^1([0, 1])$ solves the local BVP
$(\mu c V - \frac{D}{\Delta x} c')' = s(\eta)\Delta x$ with $c(0) = c_j$, $c(1) = c_{j+1}$,
and $f(\eta) - f(1/2) = \hat{s}(\eta)$, then
$f(1/2) = f_{j+1/2}^{\mathrm{h}} + f_{j+1/2}^{\mathrm{i}}$. -/
theorem complete_flux_exact_representation {μ D Δx c_j c_j1 s_j s_j1 : ℝ}
    {V c c' : ℝ → ℝ}
    (hD : D ≠ 0) (hΔx : Δx ≠ 0) (hV : Continuous V)
    (hc : ∀ η ∈ Set.Icc (0 : ℝ) 1, HasDerivAt c (c' η) η)
    (hbc0 : c 0 = c_j) (hbc1 : c 1 = c_j1)
    (hflux : ∀ η ∈ Set.Icc (0 : ℝ) 1,
      μ * c η * V η - (D / Δx) * c' η =
        scaledFlux μ D Δx V c (1 / 2) + hatSource1D s_j s_j1 Δx η) :
    scaledFlux μ D Δx V c (1 / 2) =
      exactCompleteFlux1D D Δx (localPeclet μ D Δx V) c_j c_j1 s_j s_j1 := by
  set Λ := localPeclet μ D Δx V
  set f_half := scaledFlux μ D Δx V c (1 / 2)
  have hΛcont : Continuous Λ := by
    rw [continuous_iff_continuousAt]
    intro η
    exact (hasDerivAt_localPeclet hV η).continuousAt
  have hexpΛ : Continuous (fun η ↦ Real.exp (-Λ η)) := Real.continuous_exp.comp hΛcont.neg
  have hint_rhs : IntervalIntegrable
      (fun η ↦ -(Δx / D) * Real.exp (-Λ η) * (f_half + hatSource1D s_j s_j1 Δx η)) volume 0 1 := by
    have hcontL : Continuous (fun η ↦
        -(Δx / D) * Real.exp (-Λ η) * (f_half + s_j * Δx * (η - 1 / 2))) :=
      (continuous_const.mul hexpΛ).mul
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have hcontR : Continuous (fun η ↦
        -(Δx / D) * Real.exp (-Λ η) * (f_half + s_j1 * Δx * (η - 1 / 2))) :=
      (continuous_const.mul hexpΛ).mul
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have hL : IntervalIntegrable
        (fun η ↦ -(Δx / D) * Real.exp (-Λ η) * (f_half + hatSource1D s_j s_j1 Δx η))
        volume 0 (1 / 2) := by
      refine (hcontL.intervalIntegrable 0 (1 / 2)).congr ?_
      intro η hη
      rw [Set.uIoc_of_le (by norm_num)] at hη
      simp [hatSource1D_of_le_half hη.2]
    have hR : IntervalIntegrable
        (fun η ↦ -(Δx / D) * Real.exp (-Λ η) * (f_half + hatSource1D s_j s_j1 Δx η))
        volume (1 / 2) 1 := by
      refine (hcontR.intervalIntegrable (1 / 2) 1).congr ?_
      intro η hη
      rw [Set.uIoc_of_le (by norm_num)] at hη
      simp [hatSource1D_of_half_lt hη.1]
    exact hL.trans hR
  have hderiv_eq : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ c t * Real.exp (-Λ t))
        (-(Δx / D) * Real.exp (-Λ η) * (f_half + hatSource1D s_j s_j1 Δx η)) η := by
    intro η hη
    rw [Set.uIcc_of_le (by norm_num)] at hη
    have hd := hasDerivAt_mul_exp_neg_localPeclet (μ := μ) hD hΔx hV (hc η hη)
    rwa [hflux η hη] at hd
  have hftc := integral_eq_sub_of_hasDerivAt hderiv_eq hint_rhs
  rw [hbc1, hbc0] at hftc
  have hsplit : (∫ η in (0 : ℝ)..1,
      -(Δx / D) * Real.exp (-Λ η) * (f_half + hatSource1D s_j s_j1 Δx η)) =
      -(Δx / D) * (f_half * ∫ η in (0 : ℝ)..1, Real.exp (-Λ η)) +
        -(Δx / D) * (∫ η in (0 : ℝ)..1, Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η) := by
    have h1 : IntervalIntegrable (fun η ↦ -(Δx / D) * (Real.exp (-Λ η) * f_half)) volume 0 1 :=
      (continuous_const.mul (hexpΛ.mul continuous_const)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable
        (fun η ↦ -(Δx / D) * (Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η)) volume 0 1 := by
      refine (hint_rhs.sub h1).congr fun η _ ↦ ?_
      ring
    have hfun : (fun η ↦ -(Δx / D) * Real.exp (-Λ η) * (f_half + hatSource1D s_j s_j1 Δx η)) =
        fun η ↦ (-(Δx / D) * (Real.exp (-Λ η) * f_half)) +
          (-(Δx / D) * (Real.exp (-Λ η) * hatSource1D s_j s_j1 Δx η)) := by
      ext η
      ring
    rw [hfun, integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, mul_comm _ f_half]
  rw [hsplit, integral_hatSource_mul_exp hΛcont] at hftc
  have hden_ne : (∫ η in (0 : ℝ)..1, Real.exp (-Λ η)) ≠ 0 :=
    (integral_exp_neg_localPeclet_pos hV).ne'
  rw [exactCompleteFlux1D_def, exactHomFlux1D_def, exactInhomFlux1D_def]
  set I₀ : ℝ := ∫ η in (0 : ℝ)..1, Real.exp (-Λ η)
  set I₁ : ℝ := ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-Λ η)
  set I₂ : ℝ := ∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-Λ η)
  have hsolve : -(Δx / D) * (f_half * I₀) =
      (c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) +
        (Δx / D) * (Δx * (s_j * I₁ + s_j1 * I₂)) := by
    linarith
  have hmul := congrArg (fun t ↦ -(D / Δx) * t) hsolve
  have hlhs : -(D / Δx) * (-(Δx / D) * (f_half * I₀)) = f_half * I₀ := by
    field_simp
  have hrhs : -(D / Δx) * ((c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) +
      (Δx / D) * (Δx * (s_j * I₁ + s_j1 * I₂))) =
      -(D / Δx) * (c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) -
        Δx * (s_j * I₁ + s_j1 * I₂) := by
    field_simp
    ring
  have hgoal : f_half * I₀ =
      -(D / Δx) * (c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) -
        Δx * (s_j * I₁ + s_j1 * I₂) := by
    linarith
  calc
    f_half = (f_half * I₀) / I₀ := (mul_div_cancel_right₀ f_half hden_ne).symm
    _ = (-(D / Δx) * (c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) -
          Δx * (s_j * I₁ + s_j1 * I₂)) / I₀ := by
      rw [hgoal]
    _ = -(D / Δx) * ((c_j1 * Real.exp (-Λ 1) - c_j * Real.exp (-Λ 0)) / I₀) +
        -Δx * ((s_j * I₁ + s_j1 * I₂) / I₀) := by
      ring

/-- Equivalence between the integral of the piecewise-constant source and the closed-form
integrated source $\hat{s}(\eta) = \Delta x \int_{1/2}^{\eta} s(\zeta)\,\mathrm{d}\zeta$. -/
theorem integral_piecewiseSource1D_eq_hatSource1D (s_j s_j1 Δx η : ℝ) :
    Δx * ∫ ζ in (1 / 2 : ℝ)..η, piecewiseSource1D s_j s_j1 ζ = hatSource1D s_j s_j1 Δx η := by
  rcases le_or_gt η (1 / 2 : ℝ) with hη | hη
  · rw [hatSource1D_of_le_half hη]
    have hcongr : (∫ ζ in (1 / 2 : ℝ)..η, piecewiseSource1D s_j s_j1 ζ) =
        ∫ _ in (1 / 2 : ℝ)..η, s_j := by
      refine integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_ge hη] at hζ
      exact ite_eq_left_iff.mpr fun h ↦ absurd hζ.2 h
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [hatSource1D_of_half_lt hη]
    have hcongr : (∫ ζ in (1 / 2 : ℝ)..η, piecewiseSource1D s_j s_j1 ζ) =
        ∫ _ in (1 / 2 : ℝ)..η, s_j1 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ hζ ↦ ?_)
      rw [Set.uIoc_of_le hη.le] at hζ
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hζ.1)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Unconditional non-degenerate witness that all hypotheses of `fv_balance_of_flux_deriv`
are simultaneously satisfied and yield the conservation balance identity. -/
theorem fv_balance_of_flux_deriv_nonvacuous :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let s : ℝ → ℝ := fun x ↦ 2 * x
    let x₀ : ℝ := 0
    let Δx : ℝ := 1
    let j : ℤ := 1
    0 ≤ Δx ∧
      (∀ x ∈ Set.Icc (cellInterface x₀ Δx (j - 1)) (cellInterface x₀ Δx j),
        HasDerivAt f (s x) x) ∧
      IntervalIntegrable s volume (cellInterface x₀ Δx (j - 1)) (cellInterface x₀ Δx j) ∧
      f (cellInterface x₀ Δx j) - f (cellInterface x₀ Δx (j - 1)) =
        ∫ x in cellInterface x₀ Δx (j - 1)..cellInterface x₀ Δx j, s x := by
  dsimp only
  have hΔx : (0 : ℝ) ≤ 1 := by norm_num
  have hf : ∀ x ∈ Set.Icc (cellInterface 0 1 ((1 : ℤ) - 1)) (cellInterface 0 1 (1 : ℤ)),
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    intro x _
    have hsq : (fun t : ℝ ↦ t ^ 2) = (fun t : ℝ ↦ t * t) := funext sq
    rw [hsq]
    refine ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hs : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume
      (cellInterface 0 1 ((1 : ℤ) - 1)) (cellInterface 0 1 (1 : ℤ)) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  exact ⟨hΔx, hf, hs, fv_balance_of_flux_deriv hΔx hf hs⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`complete_flux_exact_representation` on a linear concentration profile with unit velocity,
diffusivity, mesh spacing, and constant unit source. -/
theorem complete_flux_exact_representation_nonvacuous :
    let μ : ℝ := 1
    let D : ℝ := 1
    let Δx : ℝ := 1
    let V : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun η ↦ η
    let c' : ℝ → ℝ := fun _ ↦ 1
    let c_j : ℝ := 0
    let c_j1 : ℝ := 1
    let s_j : ℝ := 1
    let s_j1 : ℝ := 1
    D ≠ 0 ∧ Δx ≠ 0 ∧ Continuous V ∧
      (∀ η ∈ Set.Icc (0 : ℝ) 1, HasDerivAt c (c' η) η) ∧
      c 0 = c_j ∧ c 1 = c_j1 ∧
      (∀ η ∈ Set.Icc (0 : ℝ) 1,
        μ * c η * V η - (D / Δx) * c' η =
          scaledFlux μ D Δx V c (1 / 2) + hatSource1D s_j s_j1 Δx η) ∧
      scaledFlux μ D Δx V c (1 / 2) =
        exactCompleteFlux1D D Δx (localPeclet μ D Δx V) c_j c_j1 s_j s_j1 := by
  dsimp only
  have hD : (1 : ℝ) ≠ 0 := one_ne_zero
  have hΔx : (1 : ℝ) ≠ 0 := one_ne_zero
  have hV : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
  have hc : ∀ η ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t) 1 η := fun η _ ↦ hasDerivAt_id η
  have hbc0 : (0 : ℝ) = 0 := rfl
  have hbc1 : (1 : ℝ) = 1 := rfl
  have hflux : ∀ η ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) * η * 1 - (1 / 1) * 1 =
        scaledFlux 1 1 1 (fun _ ↦ 1) (fun t ↦ t) (1 / 2) + hatSource1D 1 1 1 η := by
    intro η _
    rw [scaledFlux_def, hatSource1D_def, (hc (1 / 2) (by norm_num)).deriv]
    split_ifs <;> ring
  exact ⟨hD, hΔx, hV, hc, hbc0, hbc1, hflux,
    complete_flux_exact_representation hD hΔx hV hc hbc0 hbc1 hflux⟩

end Papers.arxiv_2204_03425
