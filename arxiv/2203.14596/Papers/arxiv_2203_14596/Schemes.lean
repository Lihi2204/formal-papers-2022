module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.EOS
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OSLP and FSLP Finite-Volume Schemes and Convex Flux Splitting

Formalization of the 1D numerical scheme constructions and structural equivalence theorems of
Bourgeois–Tremblin–Kokh–Padioleau, *Recasting an operator splitting solver into a standard finite
volume flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics*
(`arXiv:2203.14596`), covering Sections 2, 3, 4, 5.1, and 5.2. Second-order MUSCL reconstruction
and 2D directional FSLP extensions (Sections 6.2–6.3) live in
`Papers.«arxiv-2203.14596».SchemesExtensions`.

## Main declarations

* State component helpers: `Papers.«arxiv-2203.14596».velocity`,
  `Papers.«arxiv-2203.14596».specificTotalEnergy`,
  `Papers.«arxiv-2203.14596».specificInternalEnergy`, `Papers.«arxiv-2203.14596».stateEntropy`,
  `Papers.«arxiv-2203.14596».statePressure`, `Papers.«arxiv-2203.14596».stateSoundSpeed`.
* Upwind selectors, interface quantities, and discrete hydrostatic equilibrium:
  `Papers.«arxiv-2203.14596».upwindSelect`, `Papers.«arxiv-2203.14596».upwindFluxSelect`,
  `Papers.«arxiv-2203.14596».smul_upwindSelect_eq_upwindFluxSelect`,
  `Papers.«arxiv-2203.14596».interfaceAcousticImpedance`,
  `Papers.«arxiv-2203.14596».interfaceVel`, `Papers.«arxiv-2203.14596».interfacePress`,
  `Papers.«arxiv-2203.14596».interfaceGravityFlux`, `Papers.«arxiv-2203.14596».cellGravitySource`,
  `Papers.«arxiv-2203.14596».IsDiscreteHydrostaticEquilibrium`,
  `Papers.«arxiv-2203.14596».interfaceVel_eq_zero_of_hydrostatic`,
  `Papers.«arxiv-2203.14596».interfacePress_eq_avg_of_hydrostatic`,
  `Papers.«arxiv-2203.14596».cellGravitySource_eq_pressureDiff_of_hydrostatic`.
* OSLP scheme: `Papers.«arxiv-2203.14596».oslpLengthFactor`,
  `Papers.«arxiv-2203.14596».oslpAcousticStep`, `Papers.«arxiv-2203.14596».oslpTransportStep`,
  `Papers.«arxiv-2203.14596».oslpStep`,
  `Papers.«arxiv-2203.14596».oslpAcoustic_then_transport_eq_oslpStep`,
  `Papers.«arxiv-2203.14596».oslpStep_hydrostatic_invariant`.
* General $N$-part convex flux splitting: `Papers.«arxiv-2203.14596».convexSplitUpdate`,
  `Papers.«arxiv-2203.14596».convexSplitUpdate_consistent`,
  `Papers.«arxiv-2203.14596».optimalSplitWeights`,
  `Papers.«arxiv-2203.14596».optimal_convex_split_cfl`.
* FSLP scheme and pressure/advection convex splitting:
  `Papers.«arxiv-2203.14596».oslpModifiedTransportStep`,
  `Papers.«arxiv-2203.14596».fslpFlux`, `Papers.«arxiv-2203.14596».fslpStep`,
  `Papers.«arxiv-2203.14596».oslpAcoustic_then_modifiedTransport_eq_fslpStep`,
  `Papers.«arxiv-2203.14596».fslpStep_eq_conservativeUpdate`,
  `Papers.«arxiv-2203.14596».fslpStep_mass_conservation`,
  `Papers.«arxiv-2203.14596».fslpStep_hydrostatic_invariant`,
  `Papers.«arxiv-2203.14596».pressureStepState`, `Papers.«arxiv-2203.14596».pressureStepRhoTau`,
  `Papers.«arxiv-2203.14596».pressureStepRhoPi`, `Papers.«arxiv-2203.14596».advectionStepState`,
  `Papers.«arxiv-2203.14596».advectionStepRhoTau`,
  `Papers.«arxiv-2203.14596».advectionStepRhoPi`,
  `Papers.«arxiv-2203.14596».convex_comb_pressure_advection_eq_fslp`,
  `Papers.«arxiv-2203.14596».convex_comb_pressure_advection_rhoPi`.

## Source correspondence

Corresponds to `main.tex`:
* Section 2 ("Flow model", `\label{eq: flux-splitting discretization}`): state component helpers.
* Section 3 ("The original Operator Splitting Lagrange-Projection (OSLP) strategy",
  `\label{acoustic step}`, `\label{transport step split}`, `\label{u*p*}`, `\label{def a}`,
  `\label{eq profile 1st order}`, `\label{split method}`): `upwindSelect`, `interfaceVel`,
  `interfacePress`, `interfaceAcousticImpedance`, `interfaceGravityFlux`, `cellGravitySource`,
  `IsDiscreteHydrostaticEquilibrium`, `oslpLengthFactor`, `oslpAcousticStep`, `oslpTransportStep`,
  `oslpStep`, `oslpAcoustic_then_transport_eq_oslpStep`, `oslpStep_hydrostatic_invariant`.
* Section 4 ("Recasting the OSLP method into a flux-splitting Lagrange-Projection (FSLP) method",
  `\label{sub updates}`–`\label{CFL general flux}`, `\label{transport step unsplit}`,
  `\label{unsplit method}`, `\label{upwind}`, `\label{RS}`, `\label{upwind flux}`):
  `convexSplitUpdate`, `convexSplitUpdate_consistent`, `optimalSplitWeights`,
  `optimal_convex_split_cfl`, `oslpModifiedTransportStep`, `upwindFluxSelect`,
  `smul_upwindSelect_eq_upwindFluxSelect`, `fslpFlux`, `fslpStep`,
  `oslpAcoustic_then_modifiedTransport_eq_fslpStep`, `fslpStep_eq_conservativeUpdate`,
  `fslpStep_mass_conservation`, `fslpStep_hydrostatic_invariant`.
* Sections 5.1–5.2 ("Relaxation and flux-splitting", "The convex combination",
  `\label{pressure step}`, `\label{advection step}`, `\label{average}`): `pressureStepState`,
  `pressureStepRhoTau`, `pressureStepRhoPi`, `advectionStepState`, `advectionStepRhoTau`,
  `advectionStepRhoPi`, `convex_comb_pressure_advection_eq_fslp`,
  `convex_comb_pressure_advection_rhoPi`.

## Formalization notes

* In Section 4 (`\label{sub updates}`), the sub-update equation writes
  $-(\alpha_j^p)^{-1}[\partial_x F_p(\mathbf{U})]_j$ on the left-hand side of
  `\label{sub updates}` whereas `\label{eqexemple}` writes $+\partial_x \mathbf{F}(\mathbf{U})$
  and Sections 5.1–5.2 write $-(\alpha)^{-1}(\Delta t/\Delta x)(\dots)$ on the right-hand side;
  in `convexSplitUpdate` the sub-update takes the consistent positive-flux sign
  $-\frac{\Delta t}{\alpha_p} D_p + \frac{\Delta t}{\alpha_p} S_p$. Also `\label{defupdate}`
  indexes the sum from $p = 0$ instead of $p = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2203_14596

/-! ### 1. State component helpers (Section 2) -/

/-- Fluid velocity $u = (\rho u) / \rho$ from conservative state $(\rho, \rho u, \rho E)$. -/
noncomputable def velocity (U : ℝ × ℝ × ℝ) : ℝ :=
  U.2.1 / U.1

/-- Definitional unfolding of `velocity`. -/
theorem velocity_def (U : ℝ × ℝ × ℝ) : velocity U = U.2.1 / U.1 := rfl

@[simp, grind =] theorem velocity_mk (ρ m E : ℝ) : velocity (ρ, m, E) = m / ρ := rfl

/-- Specific total energy $E = (\rho E) / \rho$ from conservative state $(\rho, \rho u, \rho E)$.
-/
noncomputable def specificTotalEnergy (U : ℝ × ℝ × ℝ) : ℝ :=
  U.2.2 / U.1

/-- Definitional unfolding of `specificTotalEnergy`. -/
theorem specificTotalEnergy_def (U : ℝ × ℝ × ℝ) :
    specificTotalEnergy U = U.2.2 / U.1 := rfl

@[simp, grind =] theorem specificTotalEnergy_mk (ρ m E : ℝ) :
    specificTotalEnergy (ρ, m, E) = E / ρ := rfl

/-- Specific internal energy $e = \Lambda(\mathbf{U}) / \rho$ from conservative state
$(\rho, \rho u, \rho E)$. -/
noncomputable def specificInternalEnergy (U : ℝ × ℝ × ℝ) : ℝ :=
  internalEnergyDensity U / U.1

/-- Definitional unfolding of `specificInternalEnergy`. -/
theorem specificInternalEnergy_def (U : ℝ × ℝ × ℝ) :
    specificInternalEnergy U = internalEnergyDensity U / U.1 := rfl

/-- Thermodynamic identity $e = E - u^2 / 2$ for nonzero density $\rho \neq 0$. -/
theorem specificInternalEnergy_eq {U : ℝ × ℝ × ℝ} (hρ : U.1 ≠ 0) :
    specificInternalEnergy U = specificTotalEnergy U - velocity U ^ 2 / 2 := by
  rw [specificInternalEnergy_def, internalEnergyDensity_def, specificTotalEnergy_def,
    velocity_def]
  field_simp [hρ]

/-- Positivity of specific internal energy for every admissible state $\mathbf{U} \in \Omega$. -/
theorem specificInternalEnergy_pos {U : ℝ × ℝ × ℝ} (hU : U ∈ admissibleSet) :
    0 < specificInternalEnergy U :=
  div_pos hU.2 hU.1

/-- Specific entropy $s(\mathbf{U}) = s^{\mathrm{EOS}}(1/\rho, e)$ evaluated on conservative
state $\mathbf{U} = (\rho, \rho u, \rho E)$. -/
noncomputable def stateEntropy (eos : WeylEOS) (U : ℝ × ℝ × ℝ) : ℝ :=
  eos.sEOS (1 / U.1) (specificInternalEnergy U)

/-- Definitional unfolding of `stateEntropy`. -/
theorem stateEntropy_def (eos : WeylEOS) (U : ℝ × ℝ × ℝ) :
    stateEntropy eos U = eos.sEOS (1 / U.1) (specificInternalEnergy U) := rfl

/-- Thermodynamic pressure $p(\mathbf{U}) = p^{\mathrm{EOS}}(1/\rho, s(\mathbf{U}))$ evaluated on
conservative state $\mathbf{U} = (\rho, \rho u, \rho E)$. -/
noncomputable def statePressure (eos : WeylEOS) (U : ℝ × ℝ × ℝ) : ℝ :=
  eos.pEOS (1 / U.1) (stateEntropy eos U)

/-- Definitional unfolding of `statePressure`. -/
theorem statePressure_def (eos : WeylEOS) (U : ℝ × ℝ × ℝ) :
    statePressure eos U = eos.pEOS (1 / U.1) (stateEntropy eos U) := rfl

/-- Positivity of thermodynamic pressure for every admissible state $\mathbf{U} \in \Omega$. -/
theorem statePressure_pos (eos : WeylEOS) {U : ℝ × ℝ × ℝ} (hU : U ∈ admissibleSet) :
    0 < statePressure eos U :=
  eos.pEOS_pos (1 / U.1) (stateEntropy eos U) (one_div_pos.mpr hU.1)

/-- Acoustic sound speed $c(\mathbf{U}) = c(1/\rho, s(\mathbf{U}))$ evaluated on conservative
state $\mathbf{U} = (\rho, \rho u, \rho E)$. -/
noncomputable def stateSoundSpeed (eos : WeylEOS) (U : ℝ × ℝ × ℝ) : ℝ :=
  eos.soundSpeed (1 / U.1) (stateEntropy eos U)

/-- Definitional unfolding of `stateSoundSpeed`. -/
theorem stateSoundSpeed_def (eos : WeylEOS) (U : ℝ × ℝ × ℝ) :
    stateSoundSpeed eos U = eos.soundSpeed (1 / U.1) (stateEntropy eos U) := rfl

/-- Positivity of acoustic sound speed for every admissible state $\mathbf{U} \in \Omega$. -/
theorem stateSoundSpeed_pos (eos : WeylEOS) {U : ℝ × ℝ × ℝ} (hU : U ∈ admissibleSet) :
    0 < stateSoundSpeed eos U :=
  eos.soundSpeed_pos (stateEntropy eos U) (one_div_pos.mpr hU.1)

/-! ### 2. Upwind selectors, interface quantities, and hydrostatic equilibrium (Section 3) -/

/-- Upwind state selector choosing `xL` when `0 ≤ uStar` and `xR` when `uStar < 0`. -/
noncomputable def upwindSelect {α : Type*} (uStar : ℝ) (xL xR : α) : α :=
  if 0 ≤ uStar then xL else xR

/-- Definitional unfolding of `upwindSelect`. -/
theorem upwindSelect_def {α : Type*} (uStar : ℝ) (xL xR : α) :
    upwindSelect uStar xL xR = if 0 ≤ uStar then xL else xR := rfl

/-- Strict-sign upwind flux selector choosing `xL` when `0 < uStar` and `xR` when `uStar ≤ 0`. -/
noncomputable def upwindFluxSelect {α : Type*} (uStar : ℝ) (xL xR : α) : α :=
  if 0 < uStar then xL else xR

/-- Definitional unfolding of `upwindFluxSelect`. -/
theorem upwindFluxSelect_def {α : Type*} (uStar : ℝ) (xL xR : α) :
    upwindFluxSelect uStar xL xR = if 0 < uStar then xL else xR := rfl

/-- Compatibility of the non-strict (`0 ≤ uStar`) and strict (`0 < uStar`) upwind selectors under
scalar multiplication by `uStar` in any real module: at `uStar = 0`, both sides vanish. -/
theorem smul_upwindSelect_eq_upwindFluxSelect {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uStar : ℝ) (xL xR : E) :
    uStar • upwindSelect uStar xL xR = uStar • upwindFluxSelect uStar xL xR := by
  rw [upwindSelect_def, upwindFluxSelect_def]
  rcases lt_trichotomy uStar 0 with hneg | rfl | hpos
  · simp [not_le.mpr hneg, not_lt.mpr hneg.le]
  · simp
  · simp [hpos.le, hpos]

/-- Scalar multiplication form of `smul_upwindSelect_eq_upwindFluxSelect` on `ℝ`. -/
theorem mul_upwindSelect_eq_upwindFluxSelect (uStar xL xR : ℝ) :
    uStar * upwindSelect uStar xL xR = uStar * upwindFluxSelect uStar xL xR := by
  simpa [smul_eq_mul] using smul_upwindSelect_eq_upwindFluxSelect uStar xL xR

/-- Approximate interface acoustic impedance $a_{j+1/2} = K \max(\rho_L c_L, \rho_R c_R)$. -/
def interfaceAcousticImpedance (K cL cR ρL ρR : ℝ) : ℝ :=
  K * max (ρL * cL) (ρR * cR)

/-- Definitional unfolding of `interfaceAcousticImpedance`. -/
theorem interfaceAcousticImpedance_def (K cL cR ρL ρR : ℝ) :
    interfaceAcousticImpedance K cL cR ρL ρR = K * max (ρL * cL) (ρR * cR) := rfl

/-- Positivity of `interfaceAcousticImpedance` when $K > 0$ and one of $\rho_L c_L, \rho_R c_R$
is positive. -/
theorem interfaceAcousticImpedance_pos {K cL cR ρL ρR : ℝ} (hK : 0 < K)
    (hL : 0 < ρL * cL) : 0 < interfaceAcousticImpedance K cL cR ρL ρR :=
  mul_pos hK (lt_of_lt_of_le hL (le_max_left _ _))

/-- Approximate Riemann interface velocity
$u^*_{j+1/2} = \frac{u_R + u_L}{2} - \frac{1}{2a}\bigl(p_R - p_L +
\frac{\rho_R + \rho_L}{2}(\phi_R - \phi_L)\bigr)$. -/
noncomputable def interfaceVel (uL uR pL pR ρL ρR φL φR a : ℝ) : ℝ :=
  (uR + uL) / 2 - (pR - pL + ((ρR + ρL) / 2) * (φR - φL)) / (2 * a)

/-- Definitional unfolding of `interfaceVel`. -/
theorem interfaceVel_def (uL uR pL pR ρL ρR φL φR a : ℝ) :
    interfaceVel uL uR pL pR ρL ρR φL φR a =
      (uR + uL) / 2 - (pR - pL + ((ρR + ρL) / 2) * (φR - φL)) / (2 * a) := rfl

/-- Approximate Riemann interface pressure with low-Mach correction parameter $\theta$:
$\Pi^{*,\theta}_{j+1/2} = \frac{p_R + p_L}{2} - \theta \frac{a}{2}(u_R - u_L)$. -/
noncomputable def interfacePress (uL uR pL pR a θ : ℝ) : ℝ :=
  (pR + pL) / 2 - θ * (a / 2) * (uR - uL)

/-- Definitional unfolding of `interfacePress`. -/
theorem interfacePress_def (uL uR pL pR a θ : ℝ) :
    interfacePress uL uR pL pR a θ = (pR + pL) / 2 - θ * (a / 2) * (uR - uL) := rfl

/-- Interface gravity gradient approximation
$\{\rho \partial_x \phi\}_{j+1/2} = \frac{\rho_R + \rho_L}{2}\frac{\phi_R - \phi_L}{\Delta x}$.
-/
noncomputable def interfaceGravityFlux (dx ρL ρR φL φR : ℝ) : ℝ :=
  ((ρR + ρL) / 2) * ((φR - φL) / dx)

/-- Definitional unfolding of `interfaceGravityFlux`. -/
theorem interfaceGravityFlux_def (dx ρL ρR φL φR : ℝ) :
    interfaceGravityFlux dx ρL ρR φL φR = ((ρR + ρL) / 2) * ((φR - φL) / dx) := rfl

/-- Cell-centered discrete gravity source vector $\mathbf{S}_j = (0, -\{\rho\partial_x\phi\}_j,
-\{\rho u \partial_x \phi\}_j)$ matching the sign convention of conservative updates. -/
noncomputable def cellGravitySource (dx ρLm ρ0 ρRp φLm φ0 φRp uStarL uStarR : ℝ) :
    ℝ × ℝ × ℝ :=
  (0, -(interfaceGravityFlux dx ρ0 ρRp φ0 φRp + interfaceGravityFlux dx ρLm ρ0 φLm φ0) / 2,
    -(uStarR * interfaceGravityFlux dx ρ0 ρRp φ0 φRp +
      uStarL * interfaceGravityFlux dx ρLm ρ0 φLm φ0) / 2)

/-- Definitional unfolding of `cellGravitySource`. -/
theorem cellGravitySource_def (dx ρLm ρ0 ρRp φLm φ0 φRp uStarL uStarR : ℝ) :
    cellGravitySource dx ρLm ρ0 ρRp φLm φ0 φRp uStarL uStarR =
      (0, -(interfaceGravityFlux dx ρ0 ρRp φ0 φRp + interfaceGravityFlux dx ρLm ρ0 φLm φ0) / 2,
        -(uStarR * interfaceGravityFlux dx ρ0 ρRp φ0 φRp +
          uStarL * interfaceGravityFlux dx ρLm ρ0 φLm φ0) / 2) := rfl

/-- Discrete first-order hydrostatic equilibrium: vanishing momentum $(\rho u)_j = 0$ and
centered pressure–gravity balance $p_{j+1} - p_j = -\frac{\rho_{j+1} + \rho_j}{2}(\phi_{j+1}
- \phi_j)$ for every cell $j \in \mathbb{Z}$. -/
def IsDiscreteHydrostaticEquilibrium (U : ℤ → ℝ × ℝ × ℝ) (p φ : ℤ → ℝ) : Prop :=
  ∀ j, p (j + 1) - p j = -((U (j + 1)).1 + (U j).1) / 2 * (φ (j + 1) - φ j) ∧
    (U j).2.1 = 0

/-- Characterization of `IsDiscreteHydrostaticEquilibrium`. -/
@[simp, grind =] theorem isDiscreteHydrostaticEquilibrium_iff
    (U : ℤ → ℝ × ℝ × ℝ) (p φ : ℤ → ℝ) :
    IsDiscreteHydrostaticEquilibrium U p φ ↔
      ∀ j, p (j + 1) - p j = -((U (j + 1)).1 + (U j).1) / 2 * (φ (j + 1) - φ j) ∧
        (U j).2.1 = 0 := Iff.rfl

/-- Under discrete hydrostatic equilibrium, every interface velocity $u^*_{j+1/2}$ vanishes. -/
theorem interfaceVel_eq_zero_of_hydrostatic {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) (a : ℝ) (j : ℤ) :
    interfaceVel (velocity (U j)) (velocity (U (j + 1))) (p j) (p (j + 1))
      (U j).1 (U (j + 1)).1 (φ j) (φ (j + 1)) a = 0 := by
  have hj := h j
  have hj1 := h (j + 1)
  have huL : velocity (U j) = 0 := by simp [velocity_def, hj.2]
  have huR : velocity (U (j + 1)) = 0 := by simp [velocity_def, hj1.2]
  rw [interfaceVel_def, huL, huR, hj.1]
  have hzero : -((U (j + 1)).1 + (U j).1) / 2 * (φ (j + 1) - φ j) +
      ((U (j + 1)).1 + (U j).1) / 2 * (φ (j + 1) - φ j) = 0 := by ring
  rw [hzero]
  simp

/-- Under discrete hydrostatic equilibrium, every interface pressure reduces to the arithmetic
average $(p_{j+1} + p_j) / 2$. -/
theorem interfacePress_eq_avg_of_hydrostatic {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) (a θ : ℝ) (j : ℤ) :
    interfacePress (velocity (U j)) (velocity (U (j + 1))) (p j) (p (j + 1)) a θ =
      (p (j + 1) + p j) / 2 := by
  have huL : velocity (U j) = 0 := by simp [velocity_def, (h j).2]
  have huR : velocity (U (j + 1)) = 0 := by simp [velocity_def, (h (j + 1)).2]
  rw [interfacePress_def, huL, huR]
  ring

/-- Under discrete hydrostatic equilibrium with $\Delta x \neq 0$ and vanishing interface
velocities, `cellGravitySource` equals the centered discrete pressure difference
$(0, (p_{j+1} - p_{j-1}) / (2\Delta x), 0)$. -/
theorem cellGravitySource_eq_pressureDiff_of_hydrostatic {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) :
    cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
        (φ (j - 1)) (φ j) (φ (j + 1)) 0 0 =
      (0, (p (j + 1) - p (j - 1)) / (2 * dx), 0) := by
  have hjp := (h j).1
  have hjm := (h (j - 1)).1
  rw [sub_add_cancel] at hjm
  have gR : interfaceGravityFlux dx (U j).1 (U (j + 1)).1 (φ j) (φ (j + 1)) =
      -(p (j + 1) - p j) / dx := by
    rw [interfaceGravityFlux_def, hjp]
    field_simp [hdx]
  have gL : interfaceGravityFlux dx (U (j - 1)).1 (U j).1 (φ (j - 1)) (φ j) =
      -(p j - p (j - 1)) / dx := by
    rw [interfaceGravityFlux_def, hjm]
    field_simp [hdx]
  rw [cellGravitySource_def, gR, gL]
  ext <;> simp; field_simp [hdx]; ring

/-! ### 3. The original OSLP method (Section 3) -/

/-- Acoustic expansion length factor $L_j = 1 + \frac{\Delta t}{\Delta x}(u^*_{j+1/2} -
u^*_{j-1/2})$ in the OSLP acoustic step. -/
noncomputable def oslpLengthFactor (dt dx uStarL uStarR : ℝ) : ℝ :=
  1 + (dt / dx) * (uStarR - uStarL)

/-- Definitional unfolding of `oslpLengthFactor`. -/
theorem oslpLengthFactor_def (dt dx uStarL uStarR : ℝ) :
    oslpLengthFactor dt dx uStarL uStarR = 1 + (dt / dx) * (uStarR - uStarL) := rfl

/-- Interface velocity $u^*_{k+1/2}$ between cells $k$ and $k + 1$. -/
noncomputable def interfaceVelAt (U : ℤ → ℝ × ℝ × ℝ) (p φ a : ℤ → ℝ) (k : ℤ) : ℝ :=
  interfaceVel (velocity (U k)) (velocity (U (k + 1))) (p k) (p (k + 1))
    (U k).1 (U (k + 1)).1 (φ k) (φ (k + 1)) (a k)

/-- Definitional unfolding of `interfaceVelAt`. -/
theorem interfaceVelAt_def (U : ℤ → ℝ × ℝ × ℝ) (p φ a : ℤ → ℝ) (k : ℤ) :
    interfaceVelAt U p φ a k =
      interfaceVel (velocity (U k)) (velocity (U (k + 1))) (p k) (p (k + 1))
        (U k).1 (U (k + 1)).1 (φ k) (φ (k + 1)) (a k) := rfl

/-- Interface pressure $\Pi^{*,\theta}_{k+1/2}$ between cells $k$ and $k + 1$. -/
noncomputable def interfacePressAt (U : ℤ → ℝ × ℝ × ℝ) (p a θ : ℤ → ℝ) (k : ℤ) : ℝ :=
  interfacePress (velocity (U k)) (velocity (U (k + 1))) (p k) (p (k + 1)) (a k) (θ k)

/-- Definitional unfolding of `interfacePressAt`. -/
theorem interfacePressAt_def (U : ℤ → ℝ × ℝ × ℝ) (p a θ : ℤ → ℝ) (k : ℤ) :
    interfacePressAt U p a θ k =
      interfacePress (velocity (U k)) (velocity (U (k + 1))) (p k) (p (k + 1)) (a k) (θ k) :=
  rfl

/-- Acoustic-only numerical flux $(0, \Pi^{*,\theta}_{k+1/2}, \Pi^{*,\theta}_{k+1/2}
u^*_{k+1/2})$ at interface $k + 1/2$. -/
noncomputable def acousticInterfaceFlux (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (k : ℤ) :
    ℝ × ℝ × ℝ :=
  (0, interfacePressAt U p a θ k, interfacePressAt U p a θ k * interfaceVelAt U p φ a k)

/-- Definitional unfolding of `acousticInterfaceFlux`. -/
theorem acousticInterfaceFlux_def (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (k : ℤ) :
    acousticInterfaceFlux U p φ a θ k =
      (0, interfacePressAt U p a θ k, interfacePressAt U p a θ k * interfaceVelAt U p φ a k) :=
  rfl

/-- First step of OSLP (acoustic / pressure substep) producing the intermediate state
$\mathbf{U}_j^{n+1-}$ by dividing the updated conservative vector by $L_j$. -/
noncomputable def oslpAcousticStep (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  let uL := interfaceVelAt U p φ a (j - 1)
  let uR := interfaceVelAt U p φ a j
  let L := oslpLengthFactor dt dx uL uR
  let S := cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
    (φ (j - 1)) (φ j) (φ (j + 1)) uL uR
  L⁻¹ • (NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
    (acousticInterfaceFlux U p φ a θ) j + dt • S)

/-- Definitional unfolding of `oslpAcousticStep`. -/
theorem oslpAcousticStep_def (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (j : ℤ) :
    oslpAcousticStep dt dx U p φ a θ j =
      (oslpLengthFactor dt dx (interfaceVelAt U p φ a (j - 1))
          (interfaceVelAt U p φ a j))⁻¹ •
        (NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
            (acousticInterfaceFlux U p φ a θ) j +
          dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
            (φ (j - 1)) (φ j) (φ (j + 1))
            (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j)) :=
  rfl

/-- Second step of OSLP (transport substep) computing
$\varphi_j^{n+1} = L_j \varphi_j^{n+1-} - \frac{\Delta t}{\Delta x}(u^*_{j+1/2}
\varphi_{j+1/2}^{n+1-} - u^*_{j-1/2} \varphi_{j-1/2}^{n+1-})$. -/
noncomputable def oslpTransportStep (dt dx : ℝ) (UAcoust : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  oslpLengthFactor dt dx (uStar (j - 1)) (uStar j) • UAcoust j -
    (dt / dx) •
      (uStar j • upwindSelect (uStar j) (UAcoust j) (UAcoust (j + 1)) -
        uStar (j - 1) • upwindSelect (uStar (j - 1)) (UAcoust (j - 1)) (UAcoust j))

/-- Definitional unfolding of `oslpTransportStep`. -/
theorem oslpTransportStep_def (dt dx : ℝ) (UAcoust : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ)
    (j : ℤ) :
    oslpTransportStep dt dx UAcoust uStar j =
      oslpLengthFactor dt dx (uStar (j - 1)) (uStar j) • UAcoust j -
        (dt / dx) •
          (uStar j • upwindSelect (uStar j) (UAcoust j) (UAcoust (j + 1)) -
            uStar (j - 1) • upwindSelect (uStar (j - 1)) (UAcoust (j - 1)) (UAcoust j)) :=
  rfl

/-- Combined conservative form of the two-step OSLP scheme using intermediate acoustic states
$\mathbf{U}^{n+1-}$ inside the advective upwind flux and time-$n$ acoustic pressure/source
terms. -/
noncomputable def oslpStep (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  let uL := interfaceVelAt U p φ a (j - 1)
  let uR := interfaceVelAt U p φ a j
  let UAcoust := oslpAcousticStep dt dx U p φ a θ
  let F : ℤ → ℝ × ℝ × ℝ := fun k ↦
    interfaceVelAt U p φ a k •
        upwindSelect (interfaceVelAt U p φ a k) (UAcoust k) (UAcoust (k + 1)) +
      acousticInterfaceFlux U p φ a θ k
  let S := cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
    (φ (j - 1)) (φ j) (φ (j + 1)) uL uR
  NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U F j + dt • S

/-- Definitional unfolding of `oslpStep`. -/
theorem oslpStep_def (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (j : ℤ) :
    oslpStep dt dx U p φ a θ j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
          (fun k ↦ interfaceVelAt U p φ a k •
              upwindSelect (interfaceVelAt U p φ a k)
                (oslpAcousticStep dt dx U p φ a θ k)
                (oslpAcousticStep dt dx U p φ a θ (k + 1)) +
            acousticInterfaceFlux U p φ a θ k) j +
        dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
          (φ (j - 1)) (φ j) (φ (j + 1))
          (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) :=
  rfl

/-- Algebraic equivalence between the sequential two-step OSLP formulation
(`oslpAcousticStep` followed by `oslpTransportStep`) and the combined conservative update
`oslpStep`, whenever the cell acoustic length factor $L_j$ is nonzero (guaranteed across the
three-cell stencil $j - 1, j, j + 1$ by the acoustic CFL condition). -/
theorem oslpAcoustic_then_transport_eq_oslpStep (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ)
    (p φ a θ : ℤ → ℝ) (j : ℤ)
    (hL0 : oslpLengthFactor dt dx (interfaceVelAt U p φ a (j - 1))
      (interfaceVelAt U p φ a j) ≠ 0) :
    oslpTransportStep dt dx (oslpAcousticStep dt dx U p φ a θ)
        (interfaceVelAt U p φ a) j =
      oslpStep dt dx U p φ a θ j := by
  rw [oslpTransportStep_def, oslpStep_def]
  have hscale :
      oslpLengthFactor dt dx (interfaceVelAt U p φ a (j - 1))
          (interfaceVelAt U p φ a j) •
          oslpAcousticStep dt dx U p φ a θ j =
        NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
            (acousticInterfaceFlux U p φ a θ) j +
          dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
            (φ (j - 1)) (φ j) (φ (j + 1))
            (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) := by
    rw [oslpAcousticStep_def, smul_smul, mul_inv_cancel₀ hL0, one_smul]
  rw [hscale]
  simp only [NumericalAnalysis.FiniteVolume.conservativeUpdate_def]
  ext <;> simp <;> ring

private lemma conservativeUpdate_acoustic_hydrostatic {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) (dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (a θ : ℤ → ℝ) (j : ℤ) :
    NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
          (acousticInterfaceFlux U p φ a θ) j +
        dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
          (φ (j - 1)) (φ j) (φ (j + 1)) 0 0 =
      U j := by
  have huL : interfaceVelAt U p φ a (j - 1) = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  have huR : interfaceVelAt U p φ a j = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  have hpL : interfacePressAt U p a θ (j - 1) = (p j + p (j - 1)) / 2 := by
    simpa [interfacePressAt_def, sub_add_cancel] using
      interfacePress_eq_avg_of_hydrostatic h (a (j - 1)) (θ (j - 1)) (j - 1)
  have hpR : interfacePressAt U p a θ j = (p (j + 1) + p j) / 2 :=
    interfacePress_eq_avg_of_hydrostatic h _ _ _
  rw [NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    cellGravitySource_eq_pressureDiff_of_hydrostatic h hdx j]
  have hfluxR : acousticInterfaceFlux U p φ a θ j = (0, (p (j + 1) + p j) / 2, 0) := by
    simp [acousticInterfaceFlux_def, hpR, huR]
  have hfluxL : acousticInterfaceFlux U p φ a θ (j - 1) = (0, (p j + p (j - 1)) / 2, 0) := by
    simp [acousticInterfaceFlux_def, hpL, huL]
  rw [hfluxR, hfluxL]
  ext <;> simp; field_simp [hdx]; ring

/-- Well-balanced invariance of the OSLP acoustic substep on discrete hydrostatic equilibria
for $\Delta x \neq 0$. -/
theorem oslpAcousticStep_hydrostatic_invariant {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) (dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (a θ : ℤ → ℝ) (j : ℤ) :
    oslpAcousticStep dt dx U p φ a θ j = U j := by
  have huL : interfaceVelAt U p φ a (j - 1) = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  have huR : interfaceVelAt U p φ a j = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  rw [oslpAcousticStep_def, huL, huR]
  have hL : oslpLengthFactor dt dx 0 0 = 1 := by simp [oslpLengthFactor_def]
  rw [hL, inv_one, one_smul]
  exact conservativeUpdate_acoustic_hydrostatic h dt hdx a θ j

/-- Well-balanced invariance of the OSLP scheme on discrete hydrostatic equilibria for
$\Delta x \neq 0$. -/
theorem oslpStep_hydrostatic_invariant {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) (dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (a θ : ℤ → ℝ) (j : ℤ) :
    oslpStep dt dx U p φ a θ j = U j := by
  have huL : interfaceVelAt U p φ a (j - 1) = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  have huR : interfaceVelAt U p φ a j = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  rw [oslpStep_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def, huL, huR]
  simp only [zero_smul, zero_add]
  simpa [NumericalAnalysis.FiniteVolume.conservativeUpdate_def] using
    conservativeUpdate_acoustic_hydrostatic h dt hdx a θ j

/-! ### 4. General N-part convex splitting and optimal CFL weights (Section 4) -/

/-- General $N$-part convex-split update $\sum_{p=0}^{N-1} \alpha_p \bigl(\mathbf{U} -
\frac{\Delta t}{\alpha_p} D_p + \frac{\Delta t}{\alpha_p} S_p\bigr)$ over any real module. -/
noncomputable def convexSplitUpdate {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (dt : ℝ) (u : E) (α : Fin N → ℝ) (fluxDiv src : Fin N → E) : E :=
  ∑ p : Fin N, α p • (u - (dt / α p) • fluxDiv p + (dt / α p) • src p)

/-- Definitional unfolding of `convexSplitUpdate`. -/
theorem convexSplitUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (dt : ℝ) (u : E) (α : Fin N → ℝ) (fluxDiv src : Fin N → E) :
    convexSplitUpdate dt u α fluxDiv src =
      ∑ p : Fin N, α p • (u - (dt / α p) • fluxDiv p + (dt / α p) • src p) := rfl

/-- Consistency of the $N$-part convex splitting: for any nonzero weights $\alpha_p \neq 0$
summing to $1$, `convexSplitUpdate` equals the unsplit update independently of $\alpha$. -/
theorem convexSplitUpdate_consistent {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (dt : ℝ) (u : E) {α : Fin N → ℝ} (hα_ne : ∀ p, α p ≠ 0) (hα_sum : ∑ p, α p = 1)
    (fluxDiv src : Fin N → E) :
    convexSplitUpdate dt u α fluxDiv src =
      u - dt • (∑ p : Fin N, fluxDiv p) + dt • (∑ p : Fin N, src p) := by
  rw [convexSplitUpdate_def]
  have hterm : ∀ p : Fin N,
      α p • (u - (dt / α p) • fluxDiv p + (dt / α p) • src p) =
        α p • u - dt • fluxDiv p + dt • src p := by
    intro p
    rw [smul_add, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ (hα_ne p)]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum, one_smul,
    ← Finset.smul_sum]

/-- Optimal CFL splitting weights $\alpha_p = v_p / \sum_{q=0}^{N-1} v_q$ equalizing the
substep CFL limits across all $N$ flux parts. -/
noncomputable def optimalSplitWeights {N : ℕ} (v : Fin N → ℝ) (p : Fin N) : ℝ :=
  v p / ∑ q : Fin N, v q

/-- Definitional unfolding of `optimalSplitWeights`. -/
theorem optimalSplitWeights_def {N : ℕ} (v : Fin N → ℝ) (p : Fin N) :
    optimalSplitWeights v p = v p / ∑ q : Fin N, v q := rfl

/-- Positivity of `optimalSplitWeights` when all characteristic speeds $v_p > 0$. -/
theorem optimalSplitWeights_pos {N : ℕ} {v : Fin N → ℝ} (hv : ∀ p, 0 < v p) (p : Fin N) :
    0 < optimalSplitWeights v p := by
  have hsum : 0 < ∑ q : Fin N, v q :=
    Finset.sum_pos (fun q _ ↦ hv q) ⟨p, Finset.mem_univ p⟩
  exact div_pos (hv p) hsum

/-- Strict upper bound `optimalSplitWeights v p < 1` when $N \ge 2$ and all $v_q > 0$. -/
theorem optimalSplitWeights_lt_one {N : ℕ} (hN : 2 ≤ N) {v : Fin N → ℝ} (hv : ∀ q, 0 < v q)
    (p : Fin N) : optimalSplitWeights v p < 1 := by
  have hsum : 0 < ∑ q : Fin N, v q :=
    Finset.sum_pos (fun q _ ↦ hv q) ⟨p, Finset.mem_univ p⟩
  rw [optimalSplitWeights_def, div_lt_one hsum]
  have hother : ∃ q : Fin N, q ≠ p := by
    by_cases hp : p.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv0 := congrArg Fin.val h
      simp [hp] at hv0
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have hv0 := congrArg Fin.val h
      simp at hv0
      exact hp hv0.symm
  obtain ⟨q, hqp⟩ := hother
  have hsplit : v p + v q ≤ ∑ r : Fin N, v r := by
    have hsub : ({p, q} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ ↦ (hv r).le)
    rwa [Finset.sum_pair hqp.symm] at hle
  linarith [hv q]

/-- Partition-of-unity identity $\sum_p \alpha_p = 1$ for `optimalSplitWeights` when
$\sum_q v_q \neq 0$. -/
theorem sum_optimalSplitWeights {N : ℕ} {v : Fin N → ℝ} (hsum : ∑ q : Fin N, v q ≠ 0) :
    ∑ p : Fin N, optimalSplitWeights v p = 1 := by
  simp only [optimalSplitWeights_def, ← Finset.sum_div, div_self hsum]

/-- Optimal convex-splitting CFL theorem: under `optimalSplitWeights`, the individual substep
CFL conditions $\Delta t < \alpha_p \Delta x / v_p$ hold simultaneously for all $p$ if and only
if the summed CFL condition $\Delta t < \Delta x / \sum_q v_q$ holds, and no convex weighting
permits a larger bound. -/
theorem optimal_convex_split_cfl {N : ℕ} [NeZero N] {v : Fin N → ℝ} (hv : ∀ p, 0 < v p)
    {dt dx : ℝ} :
    (dt < dx / ∑ q : Fin N, v q ↔
        ∀ p : Fin N, dt < optimalSplitWeights v p * (dx / v p)) ∧
      (∀ α : Fin N → ℝ, (∀ p, 0 ≤ α p) → ∑ p, α p = 1 →
        (∀ p, dt * v p ≤ α p * dx) → dt * ∑ p, v p ≤ dx) := by
  have hsum_pos : 0 < ∑ q : Fin N, v q :=
    Finset.sum_pos (fun q _ ↦ hv q) Finset.univ_nonempty
  constructor
  · have hEq : ∀ p : Fin N, optimalSplitWeights v p * (dx / v p) = dx / ∑ q : Fin N, v q := by
      intro p
      rw [optimalSplitWeights_def]
      field_simp [(hv p).ne', hsum_pos.ne']
    constructor
    · intro hdt p
      rwa [hEq p]
    · intro hfor
      have h0 := hfor 0
      rwa [hEq 0] at h0
  · intro α _ hα_sum hsub
    have hle : ∑ p : Fin N, dt * v p ≤ ∑ p : Fin N, α p * dx :=
      Finset.sum_le_sum fun p _ ↦ hsub p
    rwa [← Finset.mul_sum, ← Finset.sum_mul, hα_sum, one_mul] at hle

/-! ### 5. The Flux-Splitting Lagrange-Projection (FSLP) scheme (Section 4) -/

/-- Numerical flux $\mathbf{F}^{\mathrm{FSLP}}(\mathbf{U}_L, \mathbf{U}_R) =
u^* \mathbf{U}_{LR} + (0, \Pi^{*,\theta}, \Pi^{*,\theta} u^*)$ of the FSLP scheme, using
strict-sign upwind selection `upwindFluxSelect`. -/
noncomputable def fslpFlux (uL uR : ℝ × ℝ × ℝ) (pL pR φL φR a θ : ℝ) : ℝ × ℝ × ℝ :=
  let uStar := interfaceVel (velocity uL) (velocity uR) pL pR uL.1 uR.1 φL φR a
  let piStar := interfacePress (velocity uL) (velocity uR) pL pR a θ
  uStar • upwindFluxSelect uStar uL uR + (0, piStar, piStar * uStar)

/-- Definitional unfolding of `fslpFlux`. -/
theorem fslpFlux_def (uL uR : ℝ × ℝ × ℝ) (pL pR φL φR a θ : ℝ) :
    fslpFlux uL uR pL pR φL φR a θ =
      interfaceVel (velocity uL) (velocity uR) pL pR uL.1 uR.1 φL φR a •
          upwindFluxSelect
            (interfaceVel (velocity uL) (velocity uR) pL pR uL.1 uR.1 φL φR a) uL uR +
        (0, interfacePress (velocity uL) (velocity uR) pL pR a θ,
          interfacePress (velocity uL) (velocity uR) pL pR a θ *
            interfaceVel (velocity uL) (velocity uR) pL pR uL.1 uR.1 φL φR a) :=
  rfl

/-- Consistency of `fslpFlux` on identical equilibrium states $\mathbf{U}$ with equal
potential $\phi_L = \phi_R = \phi$ and nonzero density $\rho \neq 0$: recovers the physical
Euler flux $(\rho u, u \rho u + p, u \rho E + p u)$. -/
theorem fslpFlux_self {U : ℝ × ℝ × ℝ} (hρ : U.1 ≠ 0) (p φ a θ : ℝ) :
    fslpFlux U U p p φ φ a θ =
      (U.2.1, velocity U * U.2.1 + p, velocity U * U.2.2 + p * velocity U) := by
  have hu : interfaceVel (velocity U) (velocity U) p p U.1 U.1 φ φ a = velocity U := by
    rw [interfaceVel_def]
    simp
  have hp : interfacePress (velocity U) (velocity U) p p a θ = p := by
    rw [interfacePress_def]
    simp
  rw [fslpFlux_def, hu, hp]
  have hup : upwindFluxSelect (velocity U) U U = U := by
    rw [upwindFluxSelect_def]
    split_ifs <;> rfl
  rw [hup]
  ext <;> simp [velocity_def]; field_simp [hρ]

/-- Modified transport substep replacing the intermediate acoustic states $\mathbf{U}^{n+1-}$
inside the advective upwind flux of `oslpTransportStep` with the time-$n$ states $\mathbf{U}^n$:
$\mathbf{U}_j^{n+1} = L_j \mathbf{U}_j^{n+1-} - \frac{\Delta t}{\Delta x}(u_{j+1/2}^*
\mathbf{U}_{j+1/2}^n - u_{j-1/2}^* \mathbf{U}_{j-1/2}^n)$. -/
noncomputable def oslpModifiedTransportStep (dt dx : ℝ)
    (UAcoust U : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ) (j : ℤ) : ℝ × ℝ × ℝ :=
  oslpLengthFactor dt dx (uStar (j - 1)) (uStar j) • UAcoust j -
    (dt / dx) •
      (uStar j • upwindSelect (uStar j) (U j) (U (j + 1)) -
        uStar (j - 1) • upwindSelect (uStar (j - 1)) (U (j - 1)) (U j))

/-- Definitional unfolding of `oslpModifiedTransportStep`. -/
theorem oslpModifiedTransportStep_def (dt dx : ℝ)
    (UAcoust U : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ) (j : ℤ) :
    oslpModifiedTransportStep dt dx UAcoust U uStar j =
      oslpLengthFactor dt dx (uStar (j - 1)) (uStar j) • UAcoust j -
        (dt / dx) •
          (uStar j • upwindSelect (uStar j) (U j) (U (j + 1)) -
            uStar (j - 1) • upwindSelect (uStar (j - 1)) (U (j - 1)) (U j)) :=
  rfl

/-- Single-step conservative FSLP update using the time-$n$ upwind selection `upwindSelect`
and cell-centered gravity source discretization. -/
noncomputable def fslpStep (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  let uL := interfaceVelAt U p φ a (j - 1)
  let uR := interfaceVelAt U p φ a j
  let F : ℤ → ℝ × ℝ × ℝ := fun k ↦
    interfaceVelAt U p φ a k • upwindSelect (interfaceVelAt U p φ a k) (U k) (U (k + 1)) +
      acousticInterfaceFlux U p φ a θ k
  let S := cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
    (φ (j - 1)) (φ j) (φ (j + 1)) uL uR
  NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U F j + dt • S

/-- Definitional unfolding of `fslpStep`. -/
theorem fslpStep_def (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (j : ℤ) :
    fslpStep dt dx U p φ a θ j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
          (fun k ↦ interfaceVelAt U p φ a k •
              upwindSelect (interfaceVelAt U p φ a k) (U k) (U (k + 1)) +
            acousticInterfaceFlux U p φ a θ k) j +
        dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
          (φ (j - 1)) (φ j) (φ (j + 1))
          (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) :=
  rfl

/-- Algebraic recasting identity: composing `oslpAcousticStep` with the modified time-$n$
transport substep `oslpModifiedTransportStep` yields the single-step conservative update
`fslpStep` whenever the cell acoustic length factor $L_j$ is nonzero. -/
theorem oslpAcoustic_then_modifiedTransport_eq_fslpStep (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ)
    (p φ a θ : ℤ → ℝ) (j : ℤ)
    (hL0 : oslpLengthFactor dt dx (interfaceVelAt U p φ a (j - 1))
      (interfaceVelAt U p φ a j) ≠ 0) :
    oslpModifiedTransportStep dt dx (oslpAcousticStep dt dx U p φ a θ) U
        (interfaceVelAt U p φ a) j =
      fslpStep dt dx U p φ a θ j := by
  rw [oslpModifiedTransportStep_def, fslpStep_def]
  have hscale :
      oslpLengthFactor dt dx (interfaceVelAt U p φ a (j - 1))
          (interfaceVelAt U p φ a j) •
          oslpAcousticStep dt dx U p φ a θ j =
        NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
            (acousticInterfaceFlux U p φ a θ) j +
          dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
            (φ (j - 1)) (φ j) (φ (j + 1))
            (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) := by
    rw [oslpAcousticStep_def, smul_smul, mul_inv_cancel₀ hL0, one_smul]
  rw [hscale]
  simp only [NumericalAnalysis.FiniteVolume.conservativeUpdate_def]
  ext <;> simp <;> ring

/-- Reformulation of `fslpStep` as a standard conservative finite-volume update
`NumericalAnalysis.FiniteVolume.conservativeUpdate` with flux `fslpFlux` plus the discrete
gravitational source term, reconciling `upwindSelect` and `upwindFluxSelect` via
`smul_upwindSelect_eq_upwindFluxSelect`. -/
theorem fslpStep_eq_conservativeUpdate (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ)
    (p φ a θ : ℤ → ℝ) (j : ℤ) :
    fslpStep dt dx U p φ a θ j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
          (fun k ↦ fslpFlux (U k) (U (k + 1)) (p k) (p (k + 1)) (φ k) (φ (k + 1))
            (a k) (θ k)) j +
        dt • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
          (φ (j - 1)) (φ j) (φ (j + 1))
          (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) := by
  have hflux : ∀ k : ℤ,
      interfaceVelAt U p φ a k • upwindSelect (interfaceVelAt U p φ a k) (U k) (U (k + 1)) +
          acousticInterfaceFlux U p φ a θ k =
        fslpFlux (U k) (U (k + 1)) (p k) (p (k + 1)) (φ k) (φ (k + 1)) (a k) (θ k) := by
    intro k
    rw [fslpFlux_def, ← interfaceVelAt_def, ← interfacePressAt_def, acousticInterfaceFlux_def,
      smul_upwindSelect_eq_upwindFluxSelect]
  rw [fslpStep_def]
  simp_rw [hflux]

/-- Exact discrete mass conservation of the FSLP update over any cell interval $[j_-, j_+]$,
via `NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate`. -/
theorem fslpStep_mass_conservation (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, (fslpStep dt dx U p φ a θ j).1 =
      (∑ j ∈ Finset.Icc jMin jMax, (U j).1) -
        (dt / dx) *
          ((fslpFlux (U jMax) (U (jMax + 1)) (p jMax) (p (jMax + 1))
              (φ jMax) (φ (jMax + 1)) (a jMax) (θ jMax)).1 -
            (fslpFlux (U (jMin - 1)) (U jMin) (p (jMin - 1)) (p jMin)
              (φ (jMin - 1)) (φ jMin) (a (jMin - 1)) (θ (jMin - 1))).1) := by
  have h1 : ∀ j : ℤ, (fslpStep dt dx U p φ a θ j).1 =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx (fun k ↦ (U k).1)
        (fun k ↦ (fslpFlux (U k) (U (k + 1)) (p k) (p (k + 1))
          (φ k) (φ (k + 1)) (a k) (θ k)).1) j := by
    intro j
    rw [fslpStep_eq_conservativeUpdate]
    simp [NumericalAnalysis.FiniteVolume.conservativeUpdate_def, cellGravitySource_def]
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j,
    NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate _ _ _ _ h]
  simp only [smul_eq_mul, sub_add_cancel]

/-- Well-balanced invariance of the FSLP scheme on discrete hydrostatic equilibria for
$\Delta x \neq 0$. -/
theorem fslpStep_hydrostatic_invariant {U : ℤ → ℝ × ℝ × ℝ} {p φ : ℤ → ℝ}
    (h : IsDiscreteHydrostaticEquilibrium U p φ) (dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (a θ : ℤ → ℝ) (j : ℤ) :
    fslpStep dt dx U p φ a θ j = U j := by
  have huL : interfaceVelAt U p φ a (j - 1) = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  have huR : interfaceVelAt U p φ a j = 0 :=
    interfaceVel_eq_zero_of_hydrostatic h _ _
  rw [fslpStep_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def, huL, huR]
  simp only [zero_smul, zero_add]
  simpa [NumericalAnalysis.FiniteVolume.conservativeUpdate_def] using
    conservativeUpdate_acoustic_hydrostatic h dt hdx a θ j

/-! ### 6. Pressure and advection substeps and convex combination equivalence (Sections 5.1–5.2)
-/

/-- Pressure-subsystem conservative state update $\mathbf{U}_j^P$ weighted by $1/\alpha$. -/
noncomputable def pressureStepState (α dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  let uL := interfaceVelAt U p φ a (j - 1)
  let uR := interfaceVelAt U p φ a j
  let S := cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
    (φ (j - 1)) (φ j) (φ (j + 1)) uL uR
  U j - (α⁻¹ * (dt / dx)) •
      (acousticInterfaceFlux U p φ a θ j - acousticInterfaceFlux U p φ a θ (j - 1)) +
    (α⁻¹ * dt) • S

/-- Definitional unfolding of `pressureStepState`. -/
theorem pressureStepState_def (α dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ)
    (j : ℤ) :
    pressureStepState α dt dx U p φ a θ j =
      U j - (α⁻¹ * (dt / dx)) •
          (acousticInterfaceFlux U p φ a θ j - acousticInterfaceFlux U p φ a θ (j - 1)) +
        (α⁻¹ * dt) • cellGravitySource dx (U (j - 1)).1 (U j).1 (U (j + 1)).1
          (φ (j - 1)) (φ j) (φ (j + 1))
          (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) :=
  rfl

/-- Density invariance in the pressure substep: $\rho_j^P = \rho_j^n$. -/
@[simp] theorem pressureStepState_fst (α dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ)
    (p φ a θ : ℤ → ℝ) (j : ℤ) :
    (pressureStepState α dt dx U p φ a θ j).1 = (U j).1 := by
  simp [pressureStepState_def, acousticInterfaceFlux_def, cellGravitySource_def]

/-- Pressure-subsystem surrogate specific-volume update
$(\rho \mathcal{T})_j^P = 1 + \frac{1}{\alpha}\frac{\Delta t}{\Delta x}(u^*_{j+1/2} -
u^*_{j-1/2})$. -/
noncomputable def pressureStepRhoTau (α dt dx uStarL uStarR : ℝ) : ℝ :=
  1 + α⁻¹ * (dt / dx) * (uStarR - uStarL)

/-- Definitional unfolding of `pressureStepRhoTau`. -/
theorem pressureStepRhoTau_def (α dt dx uStarL uStarR : ℝ) :
    pressureStepRhoTau α dt dx uStarL uStarR = 1 + α⁻¹ * (dt / dx) * (uStarR - uStarL) := rfl

/-- Pressure-subsystem surrogate-pressure update
$(\rho \Pi)_j^P = (\rho \Pi)_j^n - \frac{1}{\alpha}\frac{\Delta t}{\Delta x}
(a_{j+1/2}^2 u^*_{j+1/2} - a_{j-1/2}^2 u^*_{j-1/2})$. -/
noncomputable def pressureStepRhoPi (α dt dx rhoPi aL aR uStarL uStarR : ℝ) : ℝ :=
  rhoPi - α⁻¹ * (dt / dx) * (aR ^ 2 * uStarR - aL ^ 2 * uStarL)

/-- Definitional unfolding of `pressureStepRhoPi`. -/
theorem pressureStepRhoPi_def (α dt dx rhoPi aL aR uStarL uStarR : ℝ) :
    pressureStepRhoPi α dt dx rhoPi aL aR uStarL uStarR =
      rhoPi - α⁻¹ * (dt / dx) * (aR ^ 2 * uStarR - aL ^ 2 * uStarL) := rfl

/-- Advection-subsystem conservative state update $\mathbf{U}_j^A$ weighted by
$1 / (1 - \alpha)$. -/
noncomputable def advectionStepState (α dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ)
    (j : ℤ) : ℝ × ℝ × ℝ :=
  U j - ((1 - α)⁻¹ * (dt / dx)) •
    (uStar j • upwindSelect (uStar j) (U j) (U (j + 1)) -
      uStar (j - 1) • upwindSelect (uStar (j - 1)) (U (j - 1)) (U j))

/-- Definitional unfolding of `advectionStepState`. -/
theorem advectionStepState_def (α dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (uStar : ℤ → ℝ)
    (j : ℤ) :
    advectionStepState α dt dx U uStar j =
      U j - ((1 - α)⁻¹ * (dt / dx)) •
        (uStar j • upwindSelect (uStar j) (U j) (U (j + 1)) -
          uStar (j - 1) • upwindSelect (uStar (j - 1)) (U (j - 1)) (U j)) :=
  rfl

/-- Advection-subsystem surrogate specific-volume update
$(\rho \mathcal{T})_j^A = 1 - \frac{1}{1 - \alpha}\frac{\Delta t}{\Delta x}
(u^*_{j+1/2} - u^*_{j-1/2})$. -/
noncomputable def advectionStepRhoTau (α dt dx uStarL uStarR : ℝ) : ℝ :=
  1 - (1 - α)⁻¹ * (dt / dx) * (uStarR - uStarL)

/-- Definitional unfolding of `advectionStepRhoTau`. -/
theorem advectionStepRhoTau_def (α dt dx uStarL uStarR : ℝ) :
    advectionStepRhoTau α dt dx uStarL uStarR =
      1 - (1 - α)⁻¹ * (dt / dx) * (uStarR - uStarL) := rfl

/-- Advection-subsystem surrogate-pressure update $(\rho \Pi)_j^A$ weighted by
$1 / (1 - \alpha)$. -/
noncomputable def advectionStepRhoPi (α dt dx : ℝ) (rhoPi uStar : ℤ → ℝ) (j : ℤ) : ℝ :=
  rhoPi j - (1 - α)⁻¹ * (dt / dx) *
    (uStar j * upwindSelect (uStar j) (rhoPi j) (rhoPi (j + 1)) -
      uStar (j - 1) * upwindSelect (uStar (j - 1)) (rhoPi (j - 1)) (rhoPi j))

/-- Definitional unfolding of `advectionStepRhoPi`. -/
theorem advectionStepRhoPi_def (α dt dx : ℝ) (rhoPi uStar : ℤ → ℝ) (j : ℤ) :
    advectionStepRhoPi α dt dx rhoPi uStar j =
      rhoPi j - (1 - α)⁻¹ * (dt / dx) *
        (uStar j * upwindSelect (uStar j) (rhoPi j) (rhoPi (j + 1)) -
          uStar (j - 1) * upwindSelect (uStar (j - 1)) (rhoPi (j - 1)) (rhoPi j)) :=
  rfl

/-- Exact algebraic equivalence between the $\alpha$-convex combination of the pressure and
advection substeps and the FSLP update, together with preservation of $(\rho \mathcal{T}) = 1$,
holding for any $\alpha$ with $\alpha \neq 0$ and $1 - \alpha \neq 0$. -/
theorem convex_comb_pressure_advection_eq_fslp {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : 1 - α ≠ 0)
    (dt dx : ℝ) (U : ℤ → ℝ × ℝ × ℝ) (p φ a θ : ℤ → ℝ) (j : ℤ) :
    (α • pressureStepState α dt dx U p φ a θ j +
        (1 - α) • advectionStepState α dt dx U (interfaceVelAt U p φ a) j =
      fslpStep dt dx U p φ a θ j) ∧
      (α * pressureStepRhoTau α dt dx
          (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) +
        (1 - α) * advectionStepRhoTau α dt dx
          (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) = 1) := by
  constructor
  · rw [pressureStepState_def, advectionStepState_def, fslpStep_def,
      NumericalAnalysis.FiniteVolume.conservativeUpdate_def]
    ext <;> simp <;> field_simp [hα₀, hα₁] <;> ring
  · rw [pressureStepRhoTau_def, advectionStepRhoTau_def]
    field_simp [hα₀, hα₁]
    ring

/-- Convex combination identity for the surrogate pressure density $\rho \Pi$: combining the
pressure and advection updates recovers the unsplit flux update independently of $\alpha$. -/
theorem convex_comb_pressure_advection_rhoPi {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : 1 - α ≠ 0)
    (dt dx : ℝ) (rhoPi a uStar : ℤ → ℝ) (j : ℤ) :
    α * pressureStepRhoPi α dt dx (rhoPi j) (a (j - 1)) (a j) (uStar (j - 1)) (uStar j) +
        (1 - α) * advectionStepRhoPi α dt dx rhoPi uStar j =
      rhoPi j - (dt / dx) *
        (uStar j * upwindSelect (uStar j) (rhoPi j) (rhoPi (j + 1)) + a j ^ 2 * uStar j -
          (uStar (j - 1) * upwindSelect (uStar (j - 1)) (rhoPi (j - 1)) (rhoPi j) +
            a (j - 1) ^ 2 * uStar (j - 1))) := by
  rw [pressureStepRhoPi_def, advectionStepRhoPi_def]
  field_simp [hα₀, hα₁]
  ring

end Papers.arxiv_2203_14596
