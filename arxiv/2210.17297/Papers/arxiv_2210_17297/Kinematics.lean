module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "Dynamic modeling of the motions of variable-shape wave energy converters", arXiv:2210.17297,
   https://arxiv.org/abs/2210.17297, DOI: https://doi.org/10.1016/j.rser.2022.113070. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.ODE.Inhomogeneous

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Kinematics, Legendre Rayleigh–Ritz Modes, and Radiation State-Space Realization

Formalizes the 1-DoF Cummins equation and Yu's radiation state-space realization (Section 1),
the inertial, body-fixed, and surface reference frames and rotation matrices (Section 2), the
axisymmetric Rayleigh–Ritz discretization, polar Legendre trial functions, Soedel spherical-shell
frequency parameters, and Section 8.4 vibration modes (Sections 2.1 and 8.4), and the
free-vibration surface kinematics (Section 2.2) of Mohamed A. Shabara and Ossama Abdelkhalik,
*Dynamic modeling of the motions of variable-shape wave energy converters*, `arXiv:2210.17297v1`.

## Main declarations

* `scalarExcitationConv`, `scalarRadiationConv`, `SatisfiesScalarCummins`: 1-DoF heave Cummins
  equation and equivalence of the causal convolution on `[0, t]` with the half-line integral on
  `(-∞, t]` (`scalarRadiationConv_eq_setIntegral_Iic`).
* `SatisfiesRadiationStateSpace`, `existsUnique_radiationState`, `stateSpaceKernel`,
  `radiationStateSpace_output_eq_conv`: global well-posedness and Duhamel convolution
  representation of Yu's finite-dimensional radiation state-space realization.
* `inertialVertical`, `rotX`, `rotY`, `rotZ`, `frameTransformES`, `frameTransformSE`,
  `eulerTransformSA`: reference-frame direction cosine matrices, `SO(3)` membership, spherical
  position vector identity, and azimuth-independence of the third row of `frameTransformSE`.
* `ModalBasis`, `meridionalDisp`, `radialDisp`, `modalShapeMatrix`, `shellDeformationVec`,
  `verticalModalRow`: axisymmetric Rayleigh–Ritz modal kinematic operators and azimuth-independent
  vertical projection row.
* `legendrePolar`, `legendrePolarDeriv`: polar Legendre mode functions $P_n(\cos\phi)$ and
  $\frac{d}{d\phi}P_n(\cos\phi)$, associated Legendre links, and Dirichlet pole boundary conditions
  at $\phi = 0$ and $\phi = \pi$.
* `shellModeParamM`, `shellParamAbar`, `shellParamBbar`, `shellParamBbarPrinted`,
  `shellDiscriminant_pos`, `shellOmegaSqUpper`, `shellOmegaSqLower`, `shellNatFreqSq`,
  `shellNatFreqSqPrinted`, `radialModeRatio`, `radialModeRatioPrinted`: spherical-shell frequency
  parameters, mode amplitude ratios, statement discrepancy witnesses, and repaired Soedel
  identities.
* `sphericalFourModeBasis`, `sphericalDeformationBasis`: the concrete 4-mode and 3-mode elastic
  Rayleigh–Ritz bases of Section 8.4.
* `deformedPosInertial`, `hasDerivAt_deformedPosInertial_zero_angles`: inertial deformed surface
  position and constrained-rotation kinematic velocity formula.

## Source correspondence

* `Main_File.tex` (`arXiv:2210.17297v1`):
  - `\label{eq:Cummins}` (Section 1, lines 224–226): `scalarExcitationConv`, `scalarRadiationConv`,
    `scalarRadiationConv_eq_setIntegral_Iic`, `SatisfiesScalarCummins`.
  - `\label{eqXr}` (Section 1, lines 229–231): `SatisfiesRadiationStateSpace`,
    `existsUnique_radiationState`, `stateSpaceKernel`, `radiationStateSpace_output_eq_conv`,
    `satisfiesScalarCummins_iff_of_radiationStateSpace`.
  - Section 2 frames and direction cosine matrices (lines 271–300): `inertialVertical`, `rotX`,
    `rotY`, `rotZ`, `frameTransformES`, `frameTransformSE`, `eulerTransformSA`,
    `frameTransformSE_mulVec_radial`, `frameTransformSE_two_apply`.
  - `\label{eq:1}`, `\label{eq:5}` (Section 2.1,
    lines 301–330): `ModalBasis`, `meridionalDisp`, `radialDisp`, `modalShapeMatrix`,
    `shellDeformationVec`, `shellDeformationVec_eq_mulVec`, `verticalModalRow`,
    `frameTransformSE_mul_modalShapeMatrix_two`.
  - `\label{eq:6}`,
    `\label{eq:11}` (Section 2.1, lines 331–348) and `\label{fig:modes}` (Section 8.4,
    lines 1169–1186): `legendrePolar`, `legendrePolarDeriv`, `shellModeParamM`, `shellParamAbar`,
    `shellParamBbar`, `shellParamBbarPrinted`, `shellOmegaSqUpper`, `shellOmegaSqLower`,
    `shellNatFreqSq`, `shellNatFreqSqPrinted`, `radialModeRatio`, `radialModeRatioPrinted`,
    `sphericalFourModeBasis`, `sphericalDeformationBasis`.
  - `\label{eq:24}`, `\label{eq:31_3}` (Section 2.2, lines 350–368): `deformedPosInertial`,
    `deformedPosInertial_zero_angles`, `hasDerivAt_deformedPosInertial_zero_angles`.

## Formalization Notes

Three typographical discrepancies appear in the printed spherical-shell frequency and mode-ratio
formulas of Section 2.1 (`arXiv:2210.17297v1`, lines 333–347) relative to Soedel's spherical-shell
theory cited there (`soedel2005vibrations`) and the physical mode descriptions in Section 8.4:

1. **Radial mode-shape amplitude ratio (`\label{eq:6}`, line 334 vs Section 8.4, line 1171)**:
   the printed numerator $((1 + (1 + \nu))\Omega_n^2)$ misplaces a parenthesis relative to Soedel's
   $(1 + (1 + \nu)\Omega_n^2)$. On the $n = 1$ lower branch $\Omega_1^2 = 0$, the printed ratio
   evaluates to $0$ (`printedMode_inertialDisp_ne_rigid`), which vanishes at the poles instead of
   producing the uniform rigid translation described in Section 8.4, whereas the repaired ratio
   `radialModeRatio` evaluates to $1$ and yields exact rigid vertical translation $[0, 0, A]^T$
   across the entire shell (`rigidMode_inertialDisp_eq`).
2. **Bending-stiffness parameter $\bar{B}$ (`\label{eq:9}`, line 341)**:
   the printed expression $1 + \nu^2 + \frac{1}{12}[(m + 1)^2 - \nu^2]$ has $+ \nu^2$ in place of
   $- \nu^2$ and omits the thickness-to-radius factor $(h/r)^2$ on the bending term. At physical
   buoy parameters $n = 3$, $\nu = 3/10$, $h = 1/10$, $r = 2$, the printed discriminant
   $\bar{A}^2 - 4m\bar{B}$ is strictly negative (`shellDiscriminantPrinted_neg_at_buoy_params`),
   whereas with Soedel's $\bar{B} = 1 - \nu^2 + \frac{1}{12}(h/r)^2[(m + 1)^2 - \nu^2]$ the
   discriminant is strictly positive for all $n \in \mathbb{N}$, $\nu \in (-1, 1)$, $h \ge 0$, and
   $r > 0$ (`shellDiscriminant_pos`).
3. **Dimensional natural frequency (`\label{eq:11}`, line 346)**:
   the printed formula $\omega_n^2 = E / (r^2 \rho \Omega_n^2)$ places the dimensionless squared
   frequency $\Omega_n^2$ in the denominator rather than the numerator
   $\omega_n^2 = E \Omega_n^2 / (r^2 \rho)$, disagreeing whenever $\Omega_n^2 \neq 1$
   (`shellNatFreqSqPrinted_ne_shellNatFreqSq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory NormedSpace
open scoped Real Topology InnerProductSpace Matrix

namespace Papers.arxiv_2210_17297

/-! ### Section 1: 1-DoF Cummins Equation and Yu's Radiation State-Space Realization -/

/-- Wave excitation convolution integral
$\int_{-\infty}^{\infty} h_f(\tau)\,\eta(t - \tau, z(t))\,d\tau$ for a 1-DoF heaving buoy. -/
def scalarExcitationConv (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ : ℝ, h_f τ * η_wave (t - τ) (z t)

lemma scalarExcitationConv_def (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    scalarExcitationConv h_f η_wave z t = ∫ τ : ℝ, h_f τ * η_wave (t - τ) (z t) := rfl

@[simp, grind =]
theorem scalarExcitationConv_zero_left (η_wave : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    scalarExcitationConv 0 η_wave z t = 0 := by simp [scalarExcitationConv_def]

@[simp, grind =]
theorem scalarExcitationConv_zero_wave (h_f : ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    scalarExcitationConv h_f 0 z t = 0 := by simp [scalarExcitationConv_def]

/-- Causal radiation memory convolution $\int_0^t h_r(t - \tau)\,\dot{z}(\tau)\,d\tau$ for a
1-DoF heaving buoy. -/
def scalarRadiationConv (h_r dz : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, h_r (t - τ) * dz τ

lemma scalarRadiationConv_def (h_r dz : ℝ → ℝ) (t : ℝ) :
    scalarRadiationConv h_r dz t = ∫ τ in (0 : ℝ)..t, h_r (t - τ) * dz τ := rfl

@[simp, grind =]
theorem scalarRadiationConv_at_zero (h_r dz : ℝ → ℝ) : scalarRadiationConv h_r dz 0 = 0 := by
  simp [scalarRadiationConv_def]

@[simp, grind =]
theorem scalarRadiationConv_zero_left (dz : ℝ → ℝ) (t : ℝ) : scalarRadiationConv 0 dz t = 0 := by
  simp [scalarRadiationConv_def]

@[simp, grind =]
theorem scalarRadiationConv_zero_right (h_r : ℝ → ℝ) (t : ℝ) : scalarRadiationConv h_r 0 t = 0 := by
  simp [scalarRadiationConv_def]

/-- Change of variables $\tau \mapsto t - \tau$ in `scalarRadiationConv`. -/
theorem scalarRadiationConv_symm (h_r dz : ℝ → ℝ) (t : ℝ) :
    scalarRadiationConv h_r dz t = ∫ τ in (0 : ℝ)..t, h_r τ * dz (t - τ) := by
  rw [scalarRadiationConv_def]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u ↦ h_r u * dz (t - u)) t
  simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub

/-- For a causal radiation impulse response (`∀ τ < 0, h_r τ = 0`) and `0 ≤ t`, the finite-horizon
convolution `scalarRadiationConv h_r dz t` coincides with the half-line integral
`∫ τ in Set.Iic t, h_r τ * dz (t - τ)` whenever the integrand is integrable on `[0, t]`. -/
theorem scalarRadiationConv_eq_setIntegral_Iic {h_r dz : ℝ → ℝ}
    (hcausal : ∀ τ < 0, h_r τ = 0) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (fun τ ↦ h_r τ * dz (t - τ)) (Set.Icc 0 t)) :
    scalarRadiationConv h_r dz t = ∫ τ in Set.Iic t, h_r τ * dz (t - τ) := by
  let g : ℝ → ℝ := fun τ ↦ h_r τ * dz (t - τ)
  have hzero_Iio : ∀ τ ∈ Set.Iio (0 : ℝ), g τ = 0 := fun τ hτ ↦ by simp [g, hcausal τ hτ]
  have h0_int : IntegrableOn g (Set.Iic 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact integrableOn_zero.congr_fun (fun τ hτ ↦ (hzero_Iio τ hτ).symm) measurableSet_Iio
  have h0_val : ∫ τ in Set.Iic 0, g τ = 0 := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero_Iio
  have ht_int : IntegrableOn g (Set.Iic t) := by
    rw [← Set.Iic_union_Ioc_eq_Iic ht]
    exact h0_int.union (hint.mono_set Set.Ioc_subset_Icc_self)
  have hdiff := intervalIntegral.integral_Iic_sub_Iic h0_int ht_int
  rw [h0_val, sub_zero] at hdiff
  rw [scalarRadiationConv_symm]
  exact hdiff.symm

/-- Continuous-on-`[0, t]` specialization of `scalarRadiationConv_eq_setIntegral_Iic`, allowing a
jump discontinuity of the causal impulse response `h_r` at `0`. -/
theorem scalarRadiationConv_eq_setIntegral_Iic_of_continuousOn {h_r dz : ℝ → ℝ}
    (hcausal : ∀ τ < 0, h_r τ = 0) {t : ℝ} (ht : 0 ≤ t)
    (hh : ContinuousOn h_r (Set.Icc 0 t)) (hdz : ContinuousOn dz (Set.Icc 0 t)) :
    scalarRadiationConv h_r dz t = ∫ τ in Set.Iic t, h_r τ * dz (t - τ) := by
  refine scalarRadiationConv_eq_setIntegral_Iic hcausal ht ?_
  have hcomp : ContinuousOn (fun τ ↦ dz (t - τ)) (Set.Icc 0 t) :=
    hdz.comp (continuous_const.sub continuous_id).continuousOn
      (fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_self t hτ.1⟩)
  exact (hh.mul hcomp).integrableOn_Icc

/-- Globally continuous specialization of `scalarRadiationConv_eq_setIntegral_Iic`. -/
theorem scalarRadiationConv_eq_setIntegral_Iic_of_continuous {h_r dz : ℝ → ℝ}
    (hcausal : ∀ τ < 0, h_r τ = 0) (hh : Continuous h_r) (hdz : Continuous dz)
    {t : ℝ} (ht : 0 ≤ t) :
    scalarRadiationConv h_r dz t = ∫ τ in Set.Iic t, h_r τ * dz (t - τ) :=
  scalarRadiationConv_eq_setIntegral_Iic_of_continuousOn hcausal ht hh.continuousOn hdz.continuousOn

/-- Predicate stating that `(z, dz, ddz)` satisfies the 1-DoF heave Cummins equation with mass `m`,
infinite-frequency added mass `μ`, excitation kernel `h_f`, wave elevation `η_wave`, hydrostatic
force `f_s`, radiation kernel `h_r`, and control force `u_ctrl`. -/
def SatisfiesScalarCummins (m μ : ℝ) (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ)
    (f_s : ℝ → ℝ) (h_r : ℝ → ℝ) (u_ctrl z dz ddz : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt z (dz t) t) ∧
    (∀ t, HasDerivAt dz (ddz t) t) ∧
    ∀ t, m * ddz t = scalarExcitationConv h_f η_wave z t + f_s t -
      μ * ddz t - scalarRadiationConv h_r dz t - u_ctrl t

lemma satisfiesScalarCummins_def (m μ : ℝ) (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ)
    (f_s : ℝ → ℝ) (h_r : ℝ → ℝ) (u_ctrl z dz ddz : ℝ → ℝ) :
    SatisfiesScalarCummins m μ h_f η_wave f_s h_r u_ctrl z dz ddz =
      ((∀ t, HasDerivAt z (dz t) t) ∧ (∀ t, HasDerivAt dz (ddz t) t) ∧
        ∀ t, m * ddz t = scalarExcitationConv h_f η_wave z t + f_s t -
          μ * ddz t - scalarRadiationConv h_r dz t - u_ctrl t) := rfl

@[simp, grind =]
theorem satisfiesScalarCummins_iff (m μ : ℝ) (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ)
    (f_s : ℝ → ℝ) (h_r : ℝ → ℝ) (u_ctrl z dz ddz : ℝ → ℝ) :
    SatisfiesScalarCummins m μ h_f η_wave f_s h_r u_ctrl z dz ddz ↔
      (∀ t, HasDerivAt z (dz t) t) ∧ (∀ t, HasDerivAt dz (ddz t) t) ∧
        ∀ t, m * ddz t = scalarExcitationConv h_f η_wave z t + f_s t -
          μ * ddz t - scalarRadiationConv h_r dz t - u_ctrl t := Iff.rfl

/-- Yu's finite-dimensional linear time-invariant state-space realization of the radiation
memory force on `EuclideanSpace ℝ (Fin n_r)`: $\dot{x}_r = A_r x_r + \dot{z} B_r$ and
$f_r = \langle C_r, x_r \rangle$. -/
def SatisfiesRadiationStateSpace {n_r : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r C_r : EuclideanSpace ℝ (Fin n_r))
    (dz : ℝ → ℝ) (x_r : ℝ → EuclideanSpace ℝ (Fin n_r)) (f_r : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x_r (Matrix.toEuclideanCLM (𝕜 := ℝ) A_r (x_r t) + dz t • B_r) t) ∧
    ∀ t, f_r t = inner ℝ C_r (x_r t)

lemma satisfiesRadiationStateSpace_def {n_r : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r C_r : EuclideanSpace ℝ (Fin n_r))
    (dz : ℝ → ℝ) (x_r : ℝ → EuclideanSpace ℝ (Fin n_r)) (f_r : ℝ → ℝ) :
    SatisfiesRadiationStateSpace A_r B_r C_r dz x_r f_r =
      ((∀ t, HasDerivAt x_r (Matrix.toEuclideanCLM (𝕜 := ℝ) A_r (x_r t) + dz t • B_r) t) ∧
        ∀ t, f_r t = inner ℝ C_r (x_r t)) := rfl

@[simp, grind =]
theorem satisfiesRadiationStateSpace_iff {n_r : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r C_r : EuclideanSpace ℝ (Fin n_r))
    (dz : ℝ → ℝ) (x_r : ℝ → EuclideanSpace ℝ (Fin n_r)) (f_r : ℝ → ℝ) :
    SatisfiesRadiationStateSpace A_r B_r C_r dz x_r f_r ↔
      (∀ t, HasDerivAt x_r (Matrix.toEuclideanCLM (𝕜 := ℝ) A_r (x_r t) + dz t • B_r) t) ∧
        ∀ t, f_r t = inner ℝ C_r (x_r t) := Iff.rfl

/-- For any matrix `A_r`, input vector `B_r`, continuous heave velocity `dz`, initial state `x₀`,
and initial time `t₀`, there exists a unique global radiation state trajectory `x_r` satisfying
`x_r t₀ = x₀` and $\dot{x}_r(t) = A_r x_r(t) + \dot{z}(t) B_r$ for all $t \in \mathbb{R}$. -/
theorem existsUnique_radiationState {n_r : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r : EuclideanSpace ℝ (Fin n_r))
    {dz : ℝ → ℝ} (hdz : Continuous dz) (x₀ : EuclideanSpace ℝ (Fin n_r)) (t₀ : ℝ) :
    ∃! x_r : ℝ → EuclideanSpace ℝ (Fin n_r),
      x_r t₀ = x₀ ∧
        ∀ t, HasDerivAt x_r (Matrix.toEuclideanCLM (𝕜 := ℝ) A_r (x_r t) + dz t • B_r) t :=
  ContinuousLinearMap.existsUnique_hasDerivAt_add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A_r) (hdz.smul continuous_const) x₀ t₀

/-- Impulse response kernel $k_r(\tau) = \langle C_r, \exp(\tau A_r) B_r \rangle$ of the radiation
state-space realization `(A_r, B_r, C_r)`. -/
def stateSpaceKernel {n_r : ℕ} (A_r : Matrix (Fin n_r) (Fin n_r) ℝ)
    (B_r C_r : EuclideanSpace ℝ (Fin n_r)) (τ : ℝ) : ℝ :=
  inner ℝ C_r (NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A_r) B_r)

lemma stateSpaceKernel_def {n_r : ℕ} (A_r : Matrix (Fin n_r) (Fin n_r) ℝ)
    (B_r C_r : EuclideanSpace ℝ (Fin n_r)) (τ : ℝ) :
    stateSpaceKernel A_r B_r C_r τ =
      inner ℝ C_r (NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A_r) B_r) := rfl

@[simp, grind =]
theorem stateSpaceKernel_zero {n_r : ℕ} (A_r : Matrix (Fin n_r) (Fin n_r) ℝ)
    (B_r C_r : EuclideanSpace ℝ (Fin n_r)) :
    stateSpaceKernel A_r B_r C_r 0 = inner ℝ C_r B_r := by simp [stateSpaceKernel_def]

/-- The state-space impulse response kernel `stateSpaceKernel A_r B_r C_r` is continuous on `ℝ`. -/
theorem continuous_stateSpaceKernel {n_r : ℕ} (A_r : Matrix (Fin n_r) (Fin n_r) ℝ)
    (B_r C_r : EuclideanSpace ℝ (Fin n_r)) :
    Continuous (stateSpaceKernel A_r B_r C_r) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A_r
  exact continuous_const.inner
    ((differentiable_exp_smul_const ℝ L).continuous.clm_apply continuous_const)

/-- Duhamel convolution representation of Yu's radiation state-space model: for continuous `dz` and
zero initial state `x_r 0 = 0`, any solution `(x_r, f_r)` of `SatisfiesRadiationStateSpace`
produces the exact convolution output `scalarRadiationConv (stateSpaceKernel A_r B_r C_r) dz`. -/
theorem radiationStateSpace_output_eq_conv {n_r : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r C_r : EuclideanSpace ℝ (Fin n_r))
    {dz : ℝ → ℝ} (hdz : Continuous dz)
    {x_r : ℝ → EuclideanSpace ℝ (Fin n_r)} {f_r : ℝ → ℝ}
    (hsys : SatisfiesRadiationStateSpace A_r B_r C_r dz x_r f_r)
    (hx0 : x_r 0 = 0) (t : ℝ) :
    f_r t = scalarRadiationConv (stateSpaceKernel A_r B_r C_r) dz t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A_r
  let g : ℝ → EuclideanSpace ℝ (Fin n_r) :=
    fun τ ↦ NormedSpace.exp ((-τ) • L) (dz τ • B_r)
  have hg : Continuous g :=
    ((differentiable_exp_smul_const ℝ L).continuous.comp continuous_neg).clm_apply
      (hdz.smul continuous_const)
  let u : ℝ → EuclideanSpace ℝ (Fin n_r) :=
    fun s ↦ NormedSpace.exp (s • L) (∫ τ in (0 : ℝ)..s, g τ)
  have hinv (s : ℝ) (v : EuclideanSpace ℝ (Fin n_r)) :
      NormedSpace.exp (s • L) (NormedSpace.exp ((-s) • L) v) = v := by
    rw [← ContinuousLinearMap.exp_add_smul_apply]; simp
  have hu_deriv (s : ℝ) : HasDerivAt u (L (u s) + dz s • B_r) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have h := (hasDerivAt_exp_smul_const' L s).clm_apply hi
    exact h.congr_deriv (by simp only [u, g, mul_apply_eq_comp, hinv])
  have hu0 : u 0 = 0 := by simp [u]
  have hxr_eq : x_r = u :=
    (existsUnique_radiationState A_r B_r hdz 0 0).unique ⟨hx0, hsys.1⟩ ⟨hu0, hu_deriv⟩
  have hut : u t = ∫ τ in (0 : ℝ)..t, dz τ • NormedSpace.exp ((t - τ) • L) B_r := by
    dsimp only [u]
    rw [← (NormedSpace.exp (t • L)).intervalIntegral_comp_comm (hg.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [g, ← ContinuousLinearMap.exp_add_smul_apply,
      ← sub_eq_add_neg, ContinuousLinearMap.map_smul]
  have hint2 : IntervalIntegrable
      (fun τ ↦ dz τ • NormedSpace.exp ((t - τ) • L) B_r) volume 0 t := by
    have hc : Continuous fun τ ↦ dz τ • NormedSpace.exp ((t - τ) • L) B_r :=
      hdz.smul (((differentiable_exp_smul_const ℝ L).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const)
    exact hc.intervalIntegrable 0 t
  rw [hsys.2 t, hxr_eq, hut]
  change innerSL ℝ C_r (∫ τ in (0 : ℝ)..t, dz τ • NormedSpace.exp ((t - τ) • L) B_r) = _
  rw [← (innerSL ℝ C_r).intervalIntegral_comp_comm hint2, scalarRadiationConv_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [ContinuousLinearMap.map_smul, innerSL_apply_apply,
    smul_eq_mul, stateSpaceKernel_def, L, mul_comm]

/-- For $t \ge 0$, continuous `dz`, and zero initial state `x_r 0 = 0`, the radiation state-space
output `f_r t` equals the printed half-line Cummins integral against the causally truncated
state-space kernel `fun τ ↦ if τ < 0 then 0 else stateSpaceKernel A_r B_r C_r τ`. -/
theorem radiationStateSpace_output_eq_setIntegral_Iic {n_r : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r C_r : EuclideanSpace ℝ (Fin n_r))
    {dz : ℝ → ℝ} (hdz : Continuous dz)
    {x_r : ℝ → EuclideanSpace ℝ (Fin n_r)} {f_r : ℝ → ℝ}
    (hsys : SatisfiesRadiationStateSpace A_r B_r C_r dz x_r f_r)
    (hx0 : x_r 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    f_r t = ∫ τ in Set.Iic t,
      (if τ < 0 then 0 else stateSpaceKernel A_r B_r C_r τ) * dz (t - τ) := by
  let h_r : ℝ → ℝ := fun τ ↦ if τ < 0 then 0 else stateSpaceKernel A_r B_r C_r τ
  have hconv_eq : scalarRadiationConv (stateSpaceKernel A_r B_r C_r) dz t =
      scalarRadiationConv h_r dz t := by
    rw [scalarRadiationConv_symm, scalarRadiationConv_symm]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    simp [h_r, not_lt.mpr hτ.1]
  have hcont_on : ContinuousOn h_r (Set.Icc 0 t) :=
    (continuous_stateSpaceKernel A_r B_r C_r).continuousOn.congr fun τ hτ ↦ by
      simp [h_r, not_lt.mpr hτ.1]
  rw [radiationStateSpace_output_eq_conv A_r B_r C_r hdz hsys hx0 t, hconv_eq]
  exact scalarRadiationConv_eq_setIntegral_Iic_of_continuousOn
    (fun τ hτ ↦ by simp [h_r, hτ]) ht hcont_on hdz.continuousOn

/-- Equivalence between `SatisfiesScalarCummins` with kernel `stateSpaceKernel A_r B_r C_r` and the
coupled ODE balance when `(x_r, f_r)` realizes the radiation force from `x_r 0 = 0`. -/
theorem satisfiesScalarCummins_iff_of_radiationStateSpace {n_r : ℕ}
    (m μ : ℝ) (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ) (f_s u_ctrl z dz ddz : ℝ → ℝ)
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (B_r C_r : EuclideanSpace ℝ (Fin n_r))
    {x_r : ℝ → EuclideanSpace ℝ (Fin n_r)} {f_r : ℝ → ℝ}
    (hsys : SatisfiesRadiationStateSpace A_r B_r C_r dz x_r f_r) (hx0 : x_r 0 = 0) :
    SatisfiesScalarCummins m μ h_f η_wave f_s (stateSpaceKernel A_r B_r C_r) u_ctrl z dz ddz ↔
      (∀ t, HasDerivAt z (dz t) t) ∧
        (∀ t, HasDerivAt dz (ddz t) t) ∧
        ∀ t, (m + μ) * ddz t =
          scalarExcitationConv h_f η_wave z t + f_s t - f_r t - u_ctrl t := by
  rw [satisfiesScalarCummins_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hddz ↦ forall_congr' fun t ↦ ?_
  have hdz_cont : Continuous dz := Differentiable.continuous fun s ↦ (hddz s).differentiableAt
  rw [← radiationStateSpace_output_eq_conv A_r B_r C_r hdz_cont hsys hx0 t]
  constructor <;> intro h <;> linarith

/-! ### Section 2: Reference Frames and Direction Cosine Matrices -/

/-- Upward inertial vertical unit vector $\hat{\boldsymbol{a}}_3 = [0, 0, 1]^T$. -/
def inertialVertical : Fin 3 → ℝ := ![0, 0, 1]

lemma inertialVertical_def : inertialVertical = ![0, 0, 1] := rfl

@[simp, grind =] theorem inertialVertical_zero : inertialVertical 0 = 0 := rfl
@[simp, grind =] theorem inertialVertical_one : inertialVertical 1 = 0 := rfl
@[simp, grind =] theorem inertialVertical_two : inertialVertical 2 = 1 := rfl

/-- Passive fundamental direction cosine matrix $C_1(\alpha)$ for a single rotation of angle
$\alpha$ about the first coordinate axis. -/
def rotX (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos α, Real.sin α], ![0, -Real.sin α, Real.cos α]]

lemma rotX_def (α : ℝ) :
    rotX α = Matrix.of ![![1, 0, 0], ![0, Real.cos α, Real.sin α], ![0, -Real.sin α, Real.cos α]] :=
  rfl

/-- Passive fundamental direction cosine matrix $C_2(\phi)$ for a single rotation of angle $\phi$
about the second coordinate axis. -/
def rotY (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos φ, 0, -Real.sin φ], ![0, 1, 0], ![Real.sin φ, 0, Real.cos φ]]

lemma rotY_def (φ : ℝ) :
    rotY φ = Matrix.of ![![Real.cos φ, 0, -Real.sin φ], ![0, 1, 0], ![Real.sin φ, 0, Real.cos φ]] :=
  rfl

/-- Passive fundamental direction cosine matrix $C_3(\theta)$ for a single rotation of angle
$\theta$ about the third coordinate axis. -/
def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]

lemma rotZ_def (θ : ℝ) :
    rotZ θ = Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] :=
  rfl

/-- Direction cosine matrix $C_{es}(\phi, \theta) = C_2(\phi) C_3(\theta)$ from the body-fixed
$\hat{\boldsymbol{s}}$ frame to the undeformed-surface $\hat{\boldsymbol{e}}$ frame. -/
def frameTransformES (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotY φ * rotZ θ

lemma frameTransformES_def (φ θ : ℝ) : frameTransformES φ θ = rotY φ * rotZ θ := rfl

/-- Direction cosine matrix $C_{se}(\phi, \theta) = C_{es}(\phi, \theta)^T$ from the
undeformed-surface $\hat{\boldsymbol{e}}$ frame to the body-fixed $\hat{\boldsymbol{s}}$ frame. -/
def frameTransformSE (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (frameTransformES φ θ)ᵀ

lemma frameTransformSE_def (φ θ : ℝ) : frameTransformSE φ θ = (frameTransformES φ θ)ᵀ := rfl

/-- Direction cosine matrix $C_{sa}(\alpha, \beta, \gamma) = C_1(\alpha) C_2(\beta) C_3(\gamma)$
from the inertial $\hat{\boldsymbol{a}}$ frame to the body-fixed $\hat{\boldsymbol{s}}$ frame. -/
def eulerTransformSA (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotX α * rotY β * rotZ γ

lemma eulerTransformSA_def (α β γ : ℝ) : eulerTransformSA α β γ = rotX α * rotY β * rotZ γ := rfl

private lemma matrix_fin3_eq_one_of_entries {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h02 : M 0 2 = 0)
    (h10 : M 1 0 = 0) (h11 : M 1 1 = 1) (h12 : M 1 2 = 0)
    (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) (h22 : M 2 2 = 1) : M = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [*]

@[simp, grind =] theorem rotX_zero : rotX 0 = 1 :=
  matrix_fin3_eq_one_of_entries
    (by simp [rotX_def]) (by simp [rotX_def]) (by simp [rotX_def])
    (by simp [rotX_def]) (by simp [rotX_def]) (by simp [rotX_def])
    (by simp [rotX_def]) (by simp [rotX_def]) (by simp [rotX_def])

@[simp, grind =] theorem rotY_zero : rotY 0 = 1 :=
  matrix_fin3_eq_one_of_entries
    (by simp [rotY_def]) (by simp [rotY_def]) (by simp [rotY_def])
    (by simp [rotY_def]) (by simp [rotY_def]) (by simp [rotY_def])
    (by simp [rotY_def]) (by simp [rotY_def]) (by simp [rotY_def])

@[simp, grind =] theorem rotZ_zero : rotZ 0 = 1 :=
  matrix_fin3_eq_one_of_entries
    (by simp [rotZ_def]) (by simp [rotZ_def]) (by simp [rotZ_def])
    (by simp [rotZ_def]) (by simp [rotZ_def]) (by simp [rotZ_def])
    (by simp [rotZ_def]) (by simp [rotZ_def]) (by simp [rotZ_def])

@[simp, grind =] theorem frameTransformES_zero_zero : frameTransformES 0 0 = 1 := by
  simp [frameTransformES_def]

@[simp, grind =] theorem frameTransformSE_zero_zero : frameTransformSE 0 0 = 1 := by
  simp [frameTransformSE_def]

@[simp, grind =] theorem eulerTransformSA_zero : eulerTransformSA 0 0 0 = 1 := by
  simp [eulerTransformSA_def]

private lemma mem_so3_of_mul_transpose_and_det {R : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : R * Rᵀ = 1) (hdet : R.det = 1) :
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr horth, hdet⟩

private lemma mul_transpose_and_transpose_mul_and_det_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Rᵀ * R = 1 ∧ R * Rᵀ = 1) ∧ R.det = 1 := by
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hR with ⟨horth, hdet⟩
  exact ⟨⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp horth,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp horth⟩, hdet⟩

/-- `rotX α` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotX_mem_specialOrthogonalGroup (α : ℝ) :
    rotX α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_so3_of_mul_transpose_and_det ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX_def, Matrix.mul_apply, Fin.sum_univ_three, ← sq,
        Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_comm]
  · simp [rotX_def, Matrix.det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq α

/-- `rotY φ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotY_mem_specialOrthogonalGroup (φ : ℝ) :
    rotY φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_so3_of_mul_transpose_and_det ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY_def, Matrix.mul_apply, Fin.sum_univ_three, ← sq,
        Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_comm]
  · simp [rotY_def, Matrix.det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq φ

/-- `rotZ θ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_so3_of_mul_transpose_and_det ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ_def, Matrix.mul_apply, Fin.sum_univ_three, ← sq,
        Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_comm]
  · simp [rotZ_def, Matrix.det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq θ

/-- `frameTransformES φ θ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem frameTransformES_mem_specialOrthogonalGroup (φ θ : ℝ) :
    frameTransformES φ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotY_mem_specialOrthogonalGroup φ) (rotZ_mem_specialOrthogonalGroup θ)

/-- `frameTransformSE φ θ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem frameTransformSE_mem_specialOrthogonalGroup (φ θ : ℝ) :
    frameTransformSE φ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases mul_transpose_and_transpose_mul_and_det_of_mem_so3
      (frameTransformES_mem_specialOrthogonalGroup φ θ) with ⟨⟨ht, _⟩, hdet⟩
  rw [frameTransformSE_def]
  exact mem_so3_of_mul_transpose_and_det (by simpa using ht) (by simpa using hdet)

/-- `eulerTransformSA α β γ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem eulerTransformSA_mem_specialOrthogonalGroup (α β γ : ℝ) :
    eulerTransformSA α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotX_mem_specialOrthogonalGroup α) (rotY_mem_specialOrthogonalGroup β))
    (rotZ_mem_specialOrthogonalGroup γ)

@[simp] theorem rotX_transpose_mul_self (α : ℝ) : (rotX α)ᵀ * rotX α = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotX_mem_specialOrthogonalGroup α)).1.1

@[simp] theorem rotX_mul_transpose_self (α : ℝ) : rotX α * (rotX α)ᵀ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotX_mem_specialOrthogonalGroup α)).1.2

@[simp] theorem det_rotX (α : ℝ) : (rotX α).det = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotX_mem_specialOrthogonalGroup α)).2

@[simp] theorem rotY_transpose_mul_self (φ : ℝ) : (rotY φ)ᵀ * rotY φ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotY_mem_specialOrthogonalGroup φ)).1.1

@[simp] theorem rotY_mul_transpose_self (φ : ℝ) : rotY φ * (rotY φ)ᵀ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotY_mem_specialOrthogonalGroup φ)).1.2

@[simp] theorem det_rotY (φ : ℝ) : (rotY φ).det = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotY_mem_specialOrthogonalGroup φ)).2

@[simp] theorem rotZ_transpose_mul_self (θ : ℝ) : (rotZ θ)ᵀ * rotZ θ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotZ_mem_specialOrthogonalGroup θ)).1.1

@[simp] theorem rotZ_mul_transpose_self (θ : ℝ) : rotZ θ * (rotZ θ)ᵀ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotZ_mem_specialOrthogonalGroup θ)).1.2

@[simp] theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3 (rotZ_mem_specialOrthogonalGroup θ)).2

@[simp] theorem frameTransformES_transpose_mul_self (φ θ : ℝ) :
    (frameTransformES φ θ)ᵀ * frameTransformES φ θ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (frameTransformES_mem_specialOrthogonalGroup φ θ)).1.1

@[simp] theorem frameTransformES_mul_transpose_self (φ θ : ℝ) :
    frameTransformES φ θ * (frameTransformES φ θ)ᵀ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (frameTransformES_mem_specialOrthogonalGroup φ θ)).1.2

@[simp] theorem det_frameTransformES (φ θ : ℝ) : (frameTransformES φ θ).det = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (frameTransformES_mem_specialOrthogonalGroup φ θ)).2

@[simp] theorem frameTransformSE_transpose (φ θ : ℝ) :
    (frameTransformSE φ θ)ᵀ = frameTransformES φ θ := by simp [frameTransformSE_def]

/-- Left orthogonality `(frameTransformSE φ θ)ᵀ * frameTransformSE φ θ = 1`. -/
theorem frameTransformSE_transpose_mul_self (φ θ : ℝ) :
    (frameTransformSE φ θ)ᵀ * frameTransformSE φ θ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (frameTransformSE_mem_specialOrthogonalGroup φ θ)).1.1

/-- Right orthogonality `frameTransformSE φ θ * (frameTransformSE φ θ)ᵀ = 1`. -/
theorem frameTransformSE_mul_transpose_self (φ θ : ℝ) :
    frameTransformSE φ θ * (frameTransformSE φ θ)ᵀ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (frameTransformSE_mem_specialOrthogonalGroup φ θ)).1.2

@[simp] theorem frameTransformES_mul_frameTransformSE (φ θ : ℝ) :
    frameTransformES φ θ * frameTransformSE φ θ = 1 := by
  simpa using frameTransformSE_transpose_mul_self φ θ

@[simp] theorem frameTransformSE_mul_frameTransformES (φ θ : ℝ) :
    frameTransformSE φ θ * frameTransformES φ θ = 1 := by
  simpa using frameTransformSE_mul_transpose_self φ θ

@[simp] theorem det_frameTransformSE (φ θ : ℝ) : (frameTransformSE φ θ).det = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (frameTransformSE_mem_specialOrthogonalGroup φ θ)).2

@[simp] theorem eulerTransformSA_transpose_mul_self (α β γ : ℝ) :
    (eulerTransformSA α β γ)ᵀ * eulerTransformSA α β γ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (eulerTransformSA_mem_specialOrthogonalGroup α β γ)).1.1

@[simp] theorem eulerTransformSA_mul_transpose_self (α β γ : ℝ) :
    eulerTransformSA α β γ * (eulerTransformSA α β γ)ᵀ = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (eulerTransformSA_mem_specialOrthogonalGroup α β γ)).1.2

@[simp] theorem det_eulerTransformSA (α β γ : ℝ) : (eulerTransformSA α β γ).det = 1 :=
  (mul_transpose_and_transpose_mul_and_det_of_mem_so3
    (eulerTransformSA_mem_specialOrthogonalGroup α β γ)).2

/-- Mapping the radial vector `[0, 0, r]^T` from the surface $\hat{\boldsymbol{e}}$ frame to the
body-fixed $\hat{\boldsymbol{s}}$ frame produces spherical Cartesian coordinates
`[r sin φ cos θ, r sin φ sin θ, r cos φ]^T`. -/
theorem frameTransformSE_mulVec_radial (φ θ r : ℝ) :
    frameTransformSE φ θ *ᵥ ![0, 0, r] =
      ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ] := by
  ext i
  fin_cases i <;>
    simp [frameTransformSE_def, frameTransformES_def, rotY_def, rotZ_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring1

/-- The third row of `frameTransformSE φ θ` is `[-sin φ, 0, cos φ]`, independent of the azimuth
angle `θ`. -/
@[simp, grind =]
theorem frameTransformSE_two_apply (φ θ : ℝ) (j : Fin 3) :
    frameTransformSE φ θ 2 j = ![-Real.sin φ, 0, Real.cos φ] j := by
  fin_cases j <;> simp [frameTransformSE_def, frameTransformES_def, rotY_def, rotZ_def]

/-- Row-vector form of `frameTransformSE_two_apply`: the third row of `frameTransformSE φ θ`
equals `![-Real.sin φ, 0, Real.cos φ]`. -/
theorem frameTransformSE_two (φ θ : ℝ) :
    frameTransformSE φ θ 2 = ![-Real.sin φ, 0, Real.cos φ] := by
  ext j; exact frameTransformSE_two_apply φ θ j

/-! ### Section 2.1 & 8.4: Rayleigh–Ritz Modes, Legendre Functions, and Shell Frequencies -/

/-- Axisymmetric Rayleigh–Ritz modal trial basis of `N` shell vibration modes, specifying the
meridional ($\hat{\boldsymbol{e}}_1$) shape functions `psiPhi` and radial ($\hat{\boldsymbol{e}}_3$)
shape functions `psiR` as functions of the polar angle $\phi$. -/
@[ext]
structure ModalBasis (N : ℕ) where
  /-- Meridional ($\hat{\boldsymbol{e}}_1$) trial shape functions $\Psi_k^\phi(\phi)$. -/
  psiPhi : Fin N → ℝ → ℝ
  /-- Radial ($\hat{\boldsymbol{e}}_3$) trial shape functions $\Psi_k^r(\phi)$. -/
  psiR : Fin N → ℝ → ℝ

/-- Meridional shell displacement $u(\phi) = \sum_{k=1}^N \Psi_k^\phi(\phi)\,\eta_k$. -/
def meridionalDisp {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) : ℝ :=
  ∑ k, B.psiPhi k φ * η k

lemma meridionalDisp_def {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    meridionalDisp B η φ = ∑ k, B.psiPhi k φ * η k := rfl

@[simp, grind =]
theorem meridionalDisp_zero_eta {N : ℕ} (B : ModalBasis N) (φ : ℝ) :
    meridionalDisp B 0 φ = 0 := by simp [meridionalDisp_def]

/-- Additivity of `meridionalDisp` in the modal amplitude vector `η`. -/
theorem meridionalDisp_add_eta {N : ℕ} (B : ModalBasis N) (η₁ η₂ : Fin N → ℝ) (φ : ℝ) :
    meridionalDisp B (η₁ + η₂) φ = meridionalDisp B η₁ φ + meridionalDisp B η₂ φ := by
  simp only [meridionalDisp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `meridionalDisp` in the modal amplitude vector `η`. -/
theorem meridionalDisp_smul_eta {N : ℕ} (B : ModalBasis N) (c : ℝ) (η : Fin N → ℝ) (φ : ℝ) :
    meridionalDisp B (c • η) φ = c * meridionalDisp B η φ := by
  simp only [meridionalDisp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Radial shell displacement $v(\phi) = \sum_{k=1}^N \Psi_k^r(\phi)\,\eta_k$. -/
def radialDisp {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) : ℝ :=
  ∑ k, B.psiR k φ * η k

lemma radialDisp_def {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    radialDisp B η φ = ∑ k, B.psiR k φ * η k := rfl

@[simp, grind =]
theorem radialDisp_zero_eta {N : ℕ} (B : ModalBasis N) (φ : ℝ) :
    radialDisp B 0 φ = 0 := by simp [radialDisp_def]

/-- Additivity of `radialDisp` in the modal amplitude vector `η`. -/
theorem radialDisp_add_eta {N : ℕ} (B : ModalBasis N) (η₁ η₂ : Fin N → ℝ) (φ : ℝ) :
    radialDisp B (η₁ + η₂) φ = radialDisp B η₁ φ + radialDisp B η₂ φ := by
  simp only [radialDisp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `radialDisp` in the modal amplitude vector `η`. -/
theorem radialDisp_smul_eta {N : ℕ} (B : ModalBasis N) (c : ℝ) (η : Fin N → ℝ) (φ : ℝ) :
    radialDisp B (c • η) φ = c * radialDisp B η φ := by
  simp only [radialDisp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Modal shape matrix $\boldsymbol{\Phi}_e(\phi) \in \mathbb{R}^{3 \times N}$ mapping modal
coordinates $\boldsymbol{\eta}$ to the $\hat{\boldsymbol{e}}$-frame displacement vector. -/
def modalShapeMatrix {N : ℕ} (B : ModalBasis N) (φ : ℝ) : Matrix (Fin 3) (Fin N) ℝ :=
  Matrix.of ![fun k ↦ B.psiPhi k φ, fun _ ↦ 0, fun k ↦ B.psiR k φ]

lemma modalShapeMatrix_def {N : ℕ} (B : ModalBasis N) (φ : ℝ) :
    modalShapeMatrix B φ = Matrix.of ![fun k ↦ B.psiPhi k φ, fun _ ↦ 0, fun k ↦ B.psiR k φ] := rfl

@[simp, grind =] theorem modalShapeMatrix_zero_row {N : ℕ} (B : ModalBasis N) (φ : ℝ) (k : Fin N) :
    modalShapeMatrix B φ 0 k = B.psiPhi k φ := rfl

@[simp, grind =] theorem modalShapeMatrix_one_row {N : ℕ} (B : ModalBasis N) (φ : ℝ) (k : Fin N) :
    modalShapeMatrix B φ 1 k = 0 := rfl

@[simp, grind =] theorem modalShapeMatrix_two_row {N : ℕ} (B : ModalBasis N) (φ : ℝ) (k : Fin N) :
    modalShapeMatrix B φ 2 k = B.psiR k φ := rfl

/-- Axisymmetric shell deformation vector
$\vec{\boldsymbol{r}}_{dmc}(\phi) = [u(\phi), 0, v(\phi)]^T$ in the $\hat{\boldsymbol{e}}$ frame. -/
def shellDeformationVec {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) : Fin 3 → ℝ :=
  ![meridionalDisp B η φ, 0, radialDisp B η φ]

lemma shellDeformationVec_def {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    shellDeformationVec B η φ = ![meridionalDisp B η φ, 0, radialDisp B η φ] := rfl

@[simp, grind =]
theorem shellDeformationVec_zero {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    shellDeformationVec B η φ 0 = meridionalDisp B η φ := rfl

@[simp, grind =]
theorem shellDeformationVec_one {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    shellDeformationVec B η φ 1 = 0 := rfl

@[simp, grind =]
theorem shellDeformationVec_two {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    shellDeformationVec B η φ 2 = radialDisp B η φ := rfl

/-- Matrix-vector factorization
$\vec{\boldsymbol{r}}_{dmc}(\phi) = \boldsymbol{\Phi}_e(\phi)\boldsymbol{\eta}$. -/
theorem shellDeformationVec_eq_mulVec {N : ℕ} (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    shellDeformationVec B η φ = modalShapeMatrix B φ *ᵥ η := by
  ext i
  fin_cases i <;> simp [meridionalDisp_def, radialDisp_def, Matrix.mulVec, dotProduct]

/-- Vertical ($\hat{\boldsymbol{s}}_3$) modal projection row vector
$k \mapsto -\sin\phi\,\Psi_k^\phi(\phi) + \cos\phi\,\Psi_k^r(\phi)$. -/
def verticalModalRow {N : ℕ} (B : ModalBasis N) (φ : ℝ) : Fin N → ℝ :=
  fun k ↦ -Real.sin φ * B.psiPhi k φ + Real.cos φ * B.psiR k φ

lemma verticalModalRow_def {N : ℕ} (B : ModalBasis N) (φ : ℝ) :
    verticalModalRow B φ = fun k ↦ -Real.sin φ * B.psiPhi k φ + Real.cos φ * B.psiR k φ := rfl

@[simp, grind =]
theorem verticalModalRow_apply {N : ℕ} (B : ModalBasis N) (φ : ℝ) (k : Fin N) :
    verticalModalRow B φ k = -Real.sin φ * B.psiPhi k φ + Real.cos φ * B.psiR k φ := rfl

/-- The third row of $C_{se}(\phi, \theta)\,\boldsymbol{\Phi}_e(\phi)$ equals `verticalModalRow B φ`
for every azimuth angle $\theta$. -/
@[simp]
theorem frameTransformSE_mul_modalShapeMatrix_two {N : ℕ} (B : ModalBasis N) (φ θ : ℝ) :
    (frameTransformSE φ θ * modalShapeMatrix B φ) 2 = verticalModalRow B φ := by
  ext k; simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The vertical ($\hat{\boldsymbol{s}}_3$) component of
$C_{se}(\phi, \theta)\vec{\boldsymbol{r}}_{dmc}$ equals `verticalModalRow B φ ⬝ᵥ η`. -/
theorem frameTransformSE_mulVec_shellDeformationVec_two {N : ℕ}
    (B : ModalBasis N) (η : Fin N → ℝ) (φ θ : ℝ) :
    (frameTransformSE φ θ *ᵥ shellDeformationVec B η φ) 2 = verticalModalRow B φ ⬝ᵥ η := by
  rw [shellDeformationVec_eq_mulVec, Matrix.mulVec_mulVec]
  change ((frameTransformSE φ θ * modalShapeMatrix B φ) 2) ⬝ᵥ η = _
  rw [frameTransformSE_mul_modalShapeMatrix_two]

/-- Polar Legendre function $P_n(\cos\phi)$ of degree `n : ℕ`. -/
def legendrePolar (n : ℕ) (φ : ℝ) : ℝ := (Polynomial.legendre n).eval (Real.cos φ)

lemma legendrePolar_def (n : ℕ) (φ : ℝ) :
    legendrePolar n φ = (Polynomial.legendre n).eval (Real.cos φ) := rfl

/-- Polar derivative $\frac{d}{d\phi} P_n(\cos\phi)$ of `legendrePolar n`. -/
def legendrePolarDeriv (n : ℕ) (φ : ℝ) : ℝ := deriv (legendrePolar n) φ

lemma legendrePolarDeriv_def (n : ℕ) (φ : ℝ) :
    legendrePolarDeriv n φ = deriv (legendrePolar n) φ := rfl

/-- Chain-rule derivative of `legendrePolar n`:
$\frac{d}{d\phi} P_n(\cos\phi) = -\sin\phi\,P_n'(\cos\phi)$. -/
theorem hasDerivAt_legendrePolar (n : ℕ) (φ : ℝ) :
    HasDerivAt (legendrePolar n)
      (-Real.sin φ * (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos φ)) φ := by
  have hp := ((Polynomial.legendre n).hasDerivAt (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
  refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
  exact (legendrePolar_def n x).symm

/-- Closed chain-rule expression for `legendrePolarDeriv n φ`. -/
theorem legendrePolarDeriv_eq (n : ℕ) (φ : ℝ) :
    legendrePolarDeriv n φ =
      -Real.sin φ * (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos φ) := by
  rw [legendrePolarDeriv_def, (hasDerivAt_legendrePolar n φ).deriv]

/-- `legendrePolar n φ` coincides with the order-$0$ associated Legendre function
$P_n^0(\cos\phi)$. -/
theorem legendrePolar_eq_assocLegendre (n : ℕ) (φ : ℝ) :
    legendrePolar n φ = Real.assocLegendre n 0 (Real.cos φ) := by
  rw [legendrePolar_def, Real.assocLegendre_zero_right]

/-- On $\phi \in [0, \pi]$, `legendrePolarDeriv n φ` coincides with the Condon–Shortley order-$1$
associated Legendre function $P_n^1(\cos\phi)$. -/
theorem legendrePolarDeriv_eq_assocLegendre_of_mem_Icc (n : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    legendrePolarDeriv n φ = Real.assocLegendre n 1 (Real.cos φ) := by
  rw [legendrePolarDeriv_eq, Real.assocLegendre_cos n 1 hφ]; simp

@[simp, grind =] theorem legendrePolar_apply_zero (n : ℕ) : legendrePolar n 0 = 1 := by
  rw [legendrePolar_def, Real.cos_zero, Polynomial.legendre_eval_one]

@[simp, grind =] theorem legendrePolar_apply_pi (n : ℕ) : legendrePolar n π = (-1 : ℝ) ^ n := by
  rw [legendrePolar_def, Real.cos_pi, Polynomial.legendre_eval_neg_one]

/-- North-pole Dirichlet condition $\left.\frac{d}{d\phi} P_n(\cos\phi)\right|_{\phi=0} = 0$. -/
@[simp, grind =] theorem legendrePolarDeriv_apply_zero (n : ℕ) : legendrePolarDeriv n 0 = 0 := by
  simp [legendrePolarDeriv_eq]

/-- South-pole Dirichlet condition $\left.\frac{d}{d\phi} P_n(\cos\phi)\right|_{\phi=\pi} = 0$. -/
@[simp, grind =] theorem legendrePolarDeriv_apply_pi (n : ℕ) : legendrePolarDeriv n π = 0 := by
  simp [legendrePolarDeriv_eq]

@[simp, grind =] theorem legendrePolar_zero (φ : ℝ) : legendrePolar 0 φ = 1 := by
  simp [legendrePolar_def]

@[simp, grind =] theorem legendrePolar_one (φ : ℝ) : legendrePolar 1 φ = Real.cos φ := by
  simp [legendrePolar_def]

/-- Degree-$2$ polar Legendre closed form $P_2(\cos\phi) = \frac{1}{2}(3\cos^2\phi - 1)$. -/
theorem legendrePolar_two (φ : ℝ) : legendrePolar 2 φ = (3 * Real.cos φ ^ 2 - 1) / 2 := by
  rw [legendrePolar_def, Polynomial.legendre_two]; simp; ring

@[simp, grind =] theorem legendrePolarDeriv_zero (φ : ℝ) : legendrePolarDeriv 0 φ = 0 := by
  simp [legendrePolarDeriv_eq]

@[simp, grind =]
theorem legendrePolarDeriv_one (φ : ℝ) : legendrePolarDeriv 1 φ = -Real.sin φ := by
  simp [legendrePolarDeriv_eq]

/-- Degree-$2$ polar Legendre derivative closed form
$\frac{d}{d\phi}P_2(\cos\phi) = -3\sin\phi\cos\phi$. -/
theorem legendrePolarDeriv_two (φ : ℝ) :
    legendrePolarDeriv 2 φ = -3 * Real.sin φ * Real.cos φ := by
  rw [legendrePolarDeriv_eq, Polynomial.legendre_two]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_sq,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Spherical-shell modal index parameter $m = n(n + 1) - 2$. -/
def shellModeParamM (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + 1) - 2

lemma shellModeParamM_def (n : ℕ) : shellModeParamM n = (n : ℝ) * ((n : ℝ) + 1) - 2 := rfl

@[simp, grind =] theorem shellModeParamM_zero : shellModeParamM 0 = -2 := by
  norm_num [shellModeParamM_def]

@[simp, grind =] theorem shellModeParamM_one : shellModeParamM 1 = 0 := by
  norm_num [shellModeParamM_def]

@[simp, grind =] theorem shellModeParamM_two : shellModeParamM 2 = 4 := by
  norm_num [shellModeParamM_def]

@[simp, grind =] theorem shellModeParamM_three : shellModeParamM 3 = 10 := by
  norm_num [shellModeParamM_def]

/-- Spherical-shell frequency trace coefficient
$\bar{A} = 3(1 + \nu) + m + \frac{1}{2}(h/r)^2(m + 3)(m + 1 + \nu)$. -/
def shellParamAbar (n : ℕ) (ν h r : ℝ) : ℝ :=
  3 * (1 + ν) + shellModeParamM n +
    (1 / 2) * (h / r) ^ 2 * (shellModeParamM n + 3) * (shellModeParamM n + 1 + ν)

lemma shellParamAbar_def (n : ℕ) (ν h r : ℝ) :
    shellParamAbar n ν h r =
      3 * (1 + ν) + shellModeParamM n +
        (1 / 2) * (h / r) ^ 2 * (shellModeParamM n + 3) * (shellModeParamM n + 1 + ν) := rfl

@[simp] theorem shellParamAbar_zero_thickness (n : ℕ) (ν r : ℝ) :
    shellParamAbar n ν 0 r = 3 * (1 + ν) + shellModeParamM n := by simp [shellParamAbar_def]

/-- Printed spherical-shell coefficient
$\bar{B}_{\mathrm{printed}} = 1 + \nu^2 + \frac{1}{12}[(m + 1)^2 - \nu^2]$, which has $+\nu^2$ in
place of $-\nu^2$ and omits the bending thickness ratio $(h/r)^2$. -/
def shellParamBbarPrinted (n : ℕ) (ν : ℝ) : ℝ :=
  1 + ν ^ 2 + (1 / 12) * ((shellModeParamM n + 1) ^ 2 - ν ^ 2)

lemma shellParamBbarPrinted_def (n : ℕ) (ν : ℝ) :
    shellParamBbarPrinted n ν = 1 + ν ^ 2 + (1 / 12) * ((shellModeParamM n + 1) ^ 2 - ν ^ 2) := rfl

@[simp] theorem shellParamBbarPrinted_one_zero : shellParamBbarPrinted 1 0 = 13 / 12 := by
  norm_num [shellParamBbarPrinted_def]

/-- Soedel spherical-shell bending-membrane determinant coefficient
$\bar{B} = 1 - \nu^2 + \frac{1}{12}(h/r)^2[(m + 1)^2 - \nu^2]$. -/
def shellParamBbar (n : ℕ) (ν h r : ℝ) : ℝ :=
  1 - ν ^ 2 + (1 / 12) * (h / r) ^ 2 * ((shellModeParamM n + 1) ^ 2 - ν ^ 2)

lemma shellParamBbar_def (n : ℕ) (ν h r : ℝ) :
    shellParamBbar n ν h r =
      1 - ν ^ 2 + (1 / 12) * (h / r) ^ 2 * ((shellModeParamM n + 1) ^ 2 - ν ^ 2) := rfl

@[simp] theorem shellParamBbar_zero_thickness (n : ℕ) (ν r : ℝ) :
    shellParamBbar n ν 0 r = 1 - ν ^ 2 := by simp [shellParamBbar_def]

/-- Counterexample for the printed $\bar{B}$ coefficient: at physical spherical-buoy parameters
$n = 3$, $\nu = 3/10$, $h = 1/10$, and $r = 2$, the discriminant
$\bar{A}^2 - 4 m \bar{B}_{\mathrm{printed}}$ is strictly negative. -/
theorem shellDiscriminantPrinted_neg_at_buoy_params :
    shellParamAbar 3 (3 / 10) (1 / 10) 2 ^ 2 -
      4 * shellModeParamM 3 * shellParamBbarPrinted 3 (3 / 10) < 0 := by
  norm_num [shellParamAbar_def, shellParamBbarPrinted_def, shellModeParamM_def]

/-- Universal positivity of the Soedel spherical-shell frequency discriminant: for all
$n \in \mathbb{N}$, $-1 < \nu < 1$, $0 \le h$, and $0 < r$, one has
$\bar{A}^2 - 4 m \bar{B} > 0$. -/
theorem shellDiscriminant_pos (n : ℕ) {ν h r : ℝ}
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (hh : 0 ≤ h) (hr : 0 < r) :
    0 < shellParamAbar n ν h r ^ 2 - 4 * shellModeParamM n * shellParamBbar n ν h r := by
  have hε : 0 ≤ (h / r) ^ 2 := pow_nonneg (div_nonneg hh hr.le) 2
  rcases n with _ | k
  · rw [shellParamAbar_def, shellParamBbar_def, shellModeParamM_zero]
    have h1 : 0 < 1 - ν ^ 2 := by nlinarith
    nlinarith [sq_nonneg (3 * (1 + ν) + -2 + 1 / 2 * (h / r) ^ 2 * (-2 + 3) * (-2 + 1 + ν))]
  · set m := shellModeParamM (k + 1)
    have hm : 0 ≤ m := by
      simp only [m, shellModeParamM_def, Nat.cast_add, Nat.cast_one]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    set ε := (h / r) ^ 2
    have hid : shellParamAbar (k + 1) ν h r ^ 2 -
          4 * m * shellParamBbar (k + 1) ν h r =
        (m + (1 + ν) * (1 + 2 * ν)) ^ 2 +
          4 * (1 + ν) ^ 2 * (1 - ν) * (2 + ν) +
          (1 / 3) * (m + 1 + ν) * (2 * m ^ 2 + (17 + 10 * ν) * m + 27 * (1 + ν)) * ε +
          ((1 / 2) * (m + 3) * (m + 1 + ν) * ε) ^ 2 := by
      rw [shellParamAbar_def, shellParamBbar_def]; ring
    rw [hid]
    have h1p : 0 < 1 + ν := by linarith
    have h1m : 0 < 1 - ν := by linarith
    have h2p : 0 < 2 + ν := by linarith
    have hcore : 0 < 4 * (1 + ν) ^ 2 * (1 - ν) * (2 + ν) := by positivity
    have hlin : 0 ≤ (1 / 3) * (m + 1 + ν) *
        (2 * m ^ 2 + (17 + 10 * ν) * m + 27 * (1 + ν)) * ε := by
      have h17 : 0 ≤ (17 + 10 * ν) * m := mul_nonneg (by linarith) hm
      have hfac1 : 0 ≤ m + 1 + ν := by linarith
      have hfac2 : 0 ≤ 2 * m ^ 2 + (17 + 10 * ν) * m + 27 * (1 + ν) := by nlinarith [sq_nonneg m]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hfac1) hfac2) hε
    nlinarith [sq_nonneg (m + (1 + ν) * (1 + 2 * ν)),
      sq_nonneg ((1 / 2) * (m + 3) * (m + 1 + ν) * ε)]

/-- Upper (`+`, membrane-dominated) dimensionless squared frequency root
$\Omega_{n,+}^2 = \frac{\bar{A} + \sqrt{\bar{A}^2 - 4m\bar{B}}}{2(1 - \nu^2)}$. -/
def shellOmegaSqUpper (n : ℕ) (ν h r : ℝ) : ℝ :=
  (shellParamAbar n ν h r +
    Real.sqrt (shellParamAbar n ν h r ^ 2 - 4 * shellModeParamM n * shellParamBbar n ν h r)) /
    (2 * (1 - ν ^ 2))

lemma shellOmegaSqUpper_def (n : ℕ) (ν h r : ℝ) :
    shellOmegaSqUpper n ν h r =
      (shellParamAbar n ν h r +
        Real.sqrt (shellParamAbar n ν h r ^ 2 - 4 * shellModeParamM n * shellParamBbar n ν h r)) /
        (2 * (1 - ν ^ 2)) := rfl

/-- Lower (`-`, bending/rigid-body) dimensionless squared frequency root
$\Omega_{n,-}^2 = \frac{\bar{A} - \sqrt{\bar{A}^2 - 4m\bar{B}}}{2(1 - \nu^2)}$. -/
def shellOmegaSqLower (n : ℕ) (ν h r : ℝ) : ℝ :=
  (shellParamAbar n ν h r -
    Real.sqrt (shellParamAbar n ν h r ^ 2 - 4 * shellModeParamM n * shellParamBbar n ν h r)) /
    (2 * (1 - ν ^ 2))

lemma shellOmegaSqLower_def (n : ℕ) (ν h r : ℝ) :
    shellOmegaSqLower n ν h r =
      (shellParamAbar n ν h r -
        Real.sqrt (shellParamAbar n ν h r ^ 2 - 4 * shellModeParamM n * shellParamBbar n ν h r)) /
        (2 * (1 - ν ^ 2)) := rfl

/-- On the $n = 1$ lower (`-`) branch, $m = 0$ and $\bar{A} \ge 0$ (for $-1 \le \nu$), so the
dimensionless squared frequency vanishes identically: $\Omega_{1,-}^2 = 0$. -/
@[simp]
theorem shellOmegaSqLower_one {ν : ℝ} (hν : -1 ≤ ν) (h r : ℝ) :
    shellOmegaSqLower 1 ν h r = 0 := by
  have hA : 0 ≤ shellParamAbar 1 ν h r := by
    rw [shellParamAbar_def, shellModeParamM_one]
    have h1 : 0 ≤ 1 + ν := by linarith
    have h2 : 0 ≤ (h / r) ^ 2 := sq_nonneg (h / r)
    nlinarith
  rw [shellOmegaSqLower_def, shellModeParamM_one, mul_zero, zero_mul, sub_zero,
    Real.sqrt_sq hA, sub_self, zero_div]

/-- Pure-membrane ($h = 0$) $n = 0$ breathing-mode squared frequency
$\Omega_{0,+}^2 = \frac{2}{1 - \nu}$ for $-1 < \nu < 1$. -/
theorem shellOmegaSqUpper_zero_zero_thickness {ν : ℝ} (hν_gt : -1 < ν) (hν_lt : ν < 1) (r : ℝ) :
    shellOmegaSqUpper 0 ν 0 r = 2 / (1 - ν) := by
  rw [shellOmegaSqUpper_def, shellParamAbar_zero_thickness, shellParamBbar_zero_thickness,
    shellModeParamM_zero]
  have hdisc : (3 * (1 + ν) + -2) ^ 2 - 4 * (-2) * (1 - ν ^ 2) = (ν + 3) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq (by linarith)]
  have h1 : 1 - ν ≠ 0 := by linarith
  have h2 : 1 + ν ≠ 0 := by linarith
  rw [show 2 * (1 - ν ^ 2) = 2 * (1 + ν) * (1 - ν) by ring]
  field_simp [h1, h2]
  ring

/-- Exact closed form of the $n = 1$ upper (`+`) frequency root for $-1 < \nu < 1$:
$\Omega_{1,+}^2 = \frac{3(1 + \frac{1}{2}(h/r)^2)}{1 - \nu}$. -/
theorem shellOmegaSqUpper_one {ν : ℝ} (hν_gt : -1 < ν) (hν_lt : ν < 1) (h r : ℝ) :
    shellOmegaSqUpper 1 ν h r = 3 * (1 + (1 / 2) * (h / r) ^ 2) / (1 - ν) := by
  have hA : 0 ≤ shellParamAbar 1 ν h r := by
    rw [shellParamAbar_def, shellModeParamM_one]
    have h1 : 0 ≤ 1 + ν := by linarith
    have h2 : 0 ≤ (h / r) ^ 2 := sq_nonneg (h / r)
    nlinarith
  rw [shellOmegaSqUpper_def, shellModeParamM_one, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hA,
    shellParamAbar_def, shellModeParamM_one]
  have h1 : 1 - ν ≠ 0 := by linarith
  have h2 : 1 + ν ≠ 0 := by linarith
  rw [show 2 * (1 - ν ^ 2) = 2 * (1 + ν) * (1 - ν) by ring]
  field_simp [h1, h2]
  ring

/-- Pure-membrane ($h = 0$) $n = 1$ upper-branch squared frequency
$\Omega_{1,+}^2 = \frac{3}{1 - \nu}$ for $-1 < \nu < 1$. -/
theorem shellOmegaSqUpper_one_zero_thickness {ν : ℝ} (hν_gt : -1 < ν) (hν_lt : ν < 1) (r : ℝ) :
    shellOmegaSqUpper 1 ν 0 r = 3 / (1 - ν) := by
  rw [shellOmegaSqUpper_one hν_gt hν_lt]; simp

/-- Positivity of `shellOmegaSqUpper n ν h r` for all $n \in \mathbb{N}$, $-1 < \nu < 1$,
$0 \le h$, and $0 < r$. -/
theorem shellOmegaSqUpper_pos (n : ℕ) {ν h r : ℝ}
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (hh : 0 ≤ h) (hr : 0 < r) :
    0 < shellOmegaSqUpper n ν h r := by
  have hden : 0 < 2 * (1 - ν ^ 2) := by nlinarith
  have hε : 0 ≤ (h / r) ^ 2 := pow_nonneg (div_nonneg hh hr.le) 2
  rw [shellOmegaSqUpper_def]
  refine div_pos ?_ hden
  rcases n with _ | k
  · have hB : 0 < shellParamBbar 0 ν h r := by
      rw [shellParamBbar_def, shellModeParamM_zero]
      have h1 : 0 < 1 - ν ^ 2 := by nlinarith
      nlinarith
    have hlt : (-shellParamAbar 0 ν h r) ^ 2 <
        shellParamAbar 0 ν h r ^ 2 - 4 * shellModeParamM 0 * shellParamBbar 0 ν h r := by
      rw [shellModeParamM_zero]; linarith
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rw [Real.sqrt_sq_eq_abs] at hsq
    linarith [le_abs_self (-shellParamAbar 0 ν h r)]
  · have hm : 0 ≤ shellModeParamM (k + 1) := by
      simp only [shellModeParamM_def, Nat.cast_add, Nat.cast_one]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hA : 0 < shellParamAbar (k + 1) ν h r := by
      rw [shellParamAbar_def]
      have h1 : 0 < 1 + ν := by linarith
      have hm3 : 0 ≤ shellModeParamM (k + 1) + 3 := by linarith
      have hm1 : 0 ≤ shellModeParamM (k + 1) + 1 + ν := by linarith
      have h3 : 0 ≤ (1 / 2) * (h / r) ^ 2 * (shellModeParamM (k + 1) + 3) *
          (shellModeParamM (k + 1) + 1 + ν) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε) hm3) hm1
      linarith
    have hsqrt : 0 < Real.sqrt (shellParamAbar (k + 1) ν h r ^ 2 -
        4 * shellModeParamM (k + 1) * shellParamBbar (k + 1) ν h r) :=
      Real.sqrt_pos.mpr (shellDiscriminant_pos (k + 1) hν_gt hν_lt hh hr)
    linarith

/-- Printed dimensional natural frequency formula $\omega_n^2 = E / (r^2 \rho \Omega_n^2)$ placing
$\Omega_n^2$ in the denominator. -/
def shellNatFreqSqPrinted (E r ρ ΩSq : ℝ) : ℝ := E / (r ^ 2 * ρ * ΩSq)

lemma shellNatFreqSqPrinted_def (E r ρ ΩSq : ℝ) :
    shellNatFreqSqPrinted E r ρ ΩSq = E / (r ^ 2 * ρ * ΩSq) := rfl

/-- Dimensional natural frequency formula $\omega_n^2 = E \Omega_n^2 / (r^2 \rho)$ for a spherical
shell of Young's modulus `E`, radius `r`, and material density `ρ`. -/
def shellNatFreqSq (E r ρ ΩSq : ℝ) : ℝ := E * ΩSq / (r ^ 2 * ρ)

lemma shellNatFreqSq_def (E r ρ ΩSq : ℝ) : shellNatFreqSq E r ρ ΩSq = E * ΩSq / (r ^ 2 * ρ) := rfl

@[simp] theorem shellNatFreqSq_zero (E r ρ : ℝ) : shellNatFreqSq E r ρ 0 = 0 := by
  simp [shellNatFreqSq_def]

/-- For $E > 0$, $r > 0$, $\rho > 0$, and any positive dimensionless root $\Omega^2 \neq 1$, the
printed frequency formula `shellNatFreqSqPrinted` disagrees with `shellNatFreqSq`. -/
theorem shellNatFreqSqPrinted_ne_shellNatFreqSq {E r ρ ΩSq : ℝ}
    (hE : 0 < E) (hr : 0 < r) (hρ : 0 < ρ) (hΩ : 0 < ΩSq) (hΩ_ne : ΩSq ≠ 1) :
    shellNatFreqSqPrinted E r ρ ΩSq ≠ shellNatFreqSq E r ρ ΩSq := by
  rw [shellNatFreqSqPrinted_def, shellNatFreqSq_def]
  intro heq
  have hr2 : r ^ 2 * ρ ≠ 0 := by positivity
  rw [div_eq_div_iff (mul_ne_zero hr2 hΩ.ne') hr2] at heq
  have hsq : ΩSq ^ 2 = 1 := by
    have hmul : E * (r ^ 2 * ρ) * (ΩSq ^ 2 - 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hmul with hEr | hsub
    · exfalso; exact (mul_pos hE (by positivity)).ne' hEr
    · linarith
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact hΩ_ne h1
  · linarith

/-- Concrete breathing-mode ($n = 0, \nu = 0, h = 0$, where $\Omega_0^2 = 2$) witness that
`shellNatFreqSqPrinted` disagrees with `shellNatFreqSq` for all $E, r, \rho > 0$. -/
theorem shellNatFreqSqPrinted_ne_shellNatFreqSq_breathing {E r ρ : ℝ}
    (hE : 0 < E) (hr : 0 < r) (hρ : 0 < ρ) :
    shellNatFreqSqPrinted E r ρ (shellOmegaSqUpper 0 0 0 r) ≠
      shellNatFreqSq E r ρ (shellOmegaSqUpper 0 0 0 r) := by
  have hΩ : shellOmegaSqUpper 0 0 0 r = 2 := by
    simpa using shellOmegaSqUpper_zero_zero_thickness (ν := 0) (by norm_num) (by norm_num) r
  rw [hΩ]
  exact shellNatFreqSqPrinted_ne_shellNatFreqSq hE hr hρ (by norm_num) (by norm_num)

/-- Printed radial-to-meridional mode amplitude ratio
$\frac{(1 + (1 + \nu))\Omega^2}{1 - \Omega^2}$ with misplaced parenthesis in the numerator. -/
def radialModeRatioPrinted (ν ΩSq : ℝ) : ℝ := ((1 + (1 + ν)) * ΩSq) / (1 - ΩSq)

lemma radialModeRatioPrinted_def (ν ΩSq : ℝ) :
    radialModeRatioPrinted ν ΩSq = ((1 + (1 + ν)) * ΩSq) / (1 - ΩSq) := rfl

@[simp, grind =] theorem radialModeRatioPrinted_zero_right (ν : ℝ) :
    radialModeRatioPrinted ν 0 = 0 := by simp [radialModeRatioPrinted_def]

/-- Soedel radial-to-meridional mode amplitude ratio
$\frac{1 + (1 + \nu)\Omega^2}{1 - \Omega^2}$. -/
def radialModeRatio (ν ΩSq : ℝ) : ℝ := (1 + (1 + ν) * ΩSq) / (1 - ΩSq)

lemma radialModeRatio_def (ν ΩSq : ℝ) :
    radialModeRatio ν ΩSq = (1 + (1 + ν) * ΩSq) / (1 - ΩSq) := rfl

@[simp, grind =] theorem radialModeRatio_zero_right (ν : ℝ) : radialModeRatio ν 0 = 1 := by
  simp [radialModeRatio_def]

/-- On the $n = 1$ pure-membrane (`+`) branch $\Omega_{1,+}^2 = \frac{3}{1 - \nu}$ ($-1 < \nu < 1$),
the Soedel radial-to-meridional mode amplitude ratio equals $-2$. -/
theorem radialModeRatio_membrane_one {ν : ℝ} (hν_gt : -1 < ν) (hν_lt : ν < 1) :
    radialModeRatio ν (3 / (1 - ν)) = -2 := by
  rw [radialModeRatio_def]
  have h1 : 1 - ν ≠ 0 := by linarith
  have h2 : 2 + ν ≠ 0 := by linarith
  have hnum : 1 + (1 + ν) * (3 / (1 - ν)) = 2 * (2 + ν) / (1 - ν) := by field_simp [h1]; ring
  have hden : 1 - 3 / (1 - ν) = -(2 + ν) / (1 - ν) := by field_simp [h1]; ring
  rw [hnum, hden]
  field_simp [h1, h2]

/-- On the $n = 1$ lower (`-`) branch $\Omega_{1,-}^2 = 0$, the repaired mode ratio
`radialModeRatio ν 0 = 1` maps the $\hat{\boldsymbol{e}}$-frame displacement
`[A P_1'(cos φ) (-sin φ), 0, A P_1(cos φ)]^T` to the spatially uniform rigid translation
`[0, 0, A]^T` in the $\hat{\boldsymbol{s}}$ frame for all $(\phi, \theta)$. -/
theorem rigidMode_inertialDisp_eq (ν A φ θ : ℝ) :
    frameTransformSE φ θ *ᵥ
        ![A * legendrePolarDeriv 1 φ, 0, A * radialModeRatio ν 0 * legendrePolar 1 φ] =
      ![0, 0, A] := by
  ext i
  fin_cases i <;>
    simp [frameTransformSE_def, frameTransformES_def, rotY_def, rotZ_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring1
  · ring1
  · linear_combination A * Real.sin_sq_add_cos_sq φ

/-- At the north pole $\phi = 0$, the printed mode ratio `radialModeRatioPrinted ν 0 = 0` yields
zero displacement vector `[0, 0, 0]^T`. -/
theorem printedMode_inertialDisp_at_zero (ν A θ : ℝ) :
    frameTransformSE 0 θ *ᵥ
        ![A * legendrePolarDeriv 1 0, 0, A * radialModeRatioPrinted ν 0 * legendrePolar 1 0] =
      ![0, 0, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Witness for the mode-ratio discrepancy on the $n = 1$ rigid-body branch ($\Omega_{1,-}^2 = 0$):
for any nonzero amplitude $A \neq 0$, the printed mode ratio fails to produce the rigid translation
`[0, 0, A]^T` at $\phi = 0$. -/
theorem printedMode_inertialDisp_ne_rigid (ν : ℝ) {A : ℝ} (hA : A ≠ 0) (θ : ℝ) :
    frameTransformSE 0 θ *ᵥ
        ![A * legendrePolarDeriv 1 0, 0, A * radialModeRatioPrinted ν 0 * legendrePolar 1 0] ≠
      ![0, 0, A] := by
  rw [printedMode_inertialDisp_at_zero]
  intro h
  exact hA (congrFun h 2).symm

/-- Non-uniformity of the printed $n = 1$, $\Omega^2 = 0$ mode shape across the shell: for
$A \neq 0$, its $\hat{\boldsymbol{s}}$-frame displacement at the north pole $\phi = 0$ differs from
its value at the equator $\phi = \pi / 2$. -/
theorem printedMode_inertialDisp_not_uniform (ν : ℝ) {A : ℝ} (hA : A ≠ 0) (θ : ℝ) :
    frameTransformSE 0 θ *ᵥ
        ![A * legendrePolarDeriv 1 0, 0, A * radialModeRatioPrinted ν 0 * legendrePolar 1 0] ≠
      frameTransformSE (π / 2) θ *ᵥ
        ![A * legendrePolarDeriv 1 (π / 2), 0,
          A * radialModeRatioPrinted ν 0 * legendrePolar 1 (π / 2)] := by
  rw [printedMode_inertialDisp_at_zero]
  intro h
  have h2 := congrFun h 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
  exact hA h2.symm

/-- Concrete 4-mode axisymmetric Rayleigh–Ritz basis for a spherical shell:
* mode `0` ($\eta_1$): $n = 0$ pure radial breathing mode $(0, 1)$,
* mode `1` ($\eta_2$): $n = 1$ (`-` branch) rigid-body translation mode,
* mode `2` ($\eta_3$): $n = 1$ (`+` branch) prolate/oblate spheroidal membrane mode,
* mode `3` ($\eta_4$): $n = 2$ (`+` branch) membrane mode. -/
def sphericalFourModeBasis (ν h r : ℝ) : ModalBasis 4 where
  psiPhi := ![fun _ ↦ 0, legendrePolarDeriv 1, legendrePolarDeriv 1, legendrePolarDeriv 2]
  psiR := ![fun _ ↦ 1, legendrePolar 1,
    fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 1 ν h r) * legendrePolar 1 φ,
    fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 2 ν h r) * legendrePolar 2 φ]

lemma sphericalFourModeBasis_def (ν h r : ℝ) :
    sphericalFourModeBasis ν h r =
      { psiPhi := ![fun _ ↦ 0, legendrePolarDeriv 1, legendrePolarDeriv 1, legendrePolarDeriv 2]
        psiR := ![fun _ ↦ 1, legendrePolar 1,
          fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 1 ν h r) * legendrePolar 1 φ,
          fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 2 ν h r) * legendrePolar 2 φ] } := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiPhi_zero (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiPhi 0 φ = 0 := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiPhi_one (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiPhi 1 φ = legendrePolarDeriv 1 φ := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiPhi_two (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiPhi 2 φ = legendrePolarDeriv 1 φ := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiPhi_three (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiPhi 3 φ = legendrePolarDeriv 2 φ := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiR_zero (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiR 0 φ = 1 := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiR_one (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiR 1 φ = legendrePolar 1 φ := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiR_two (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiR 2 φ =
      radialModeRatio ν (shellOmegaSqUpper 1 ν h r) * legendrePolar 1 φ := rfl

@[simp, grind =] theorem sphericalFourModeBasis_psiR_three (ν h r φ : ℝ) :
    (sphericalFourModeBasis ν h r).psiR 3 φ =
      radialModeRatio ν (shellOmegaSqUpper 2 ν h r) * legendrePolar 2 φ := rfl

/-- Activating only the second mode ($\eta_2$, index `1`) of `sphericalFourModeBasis` produces
spatially uniform rigid vertical translation `[0, 0, A]^T` in the $\hat{\boldsymbol{s}}$ frame. -/
theorem sphericalFourModeBasis_rigid_mode_inertialDisp (ν h r A φ θ : ℝ) :
    frameTransformSE φ θ *ᵥ
      shellDeformationVec (sphericalFourModeBasis ν h r) ![0, A, 0, 0] φ = ![0, 0, A] := by
  have hvec : shellDeformationVec (sphericalFourModeBasis ν h r) ![0, A, 0, 0] φ =
      ![A * legendrePolarDeriv 1 φ, 0, A * radialModeRatio ν 0 * legendrePolar 1 φ] := by
    ext i; fin_cases i <;> simp [meridionalDisp_def, radialDisp_def, Fin.sum_univ_four, mul_comm]
  rw [hvec]
  exact rigidMode_inertialDisp_eq ν A φ θ

/-- Every meridional mode of `sphericalFourModeBasis` satisfies the north-pole Dirichlet condition
$\Psi_k^\phi(0) = 0$. -/
@[simp] theorem sphericalFourModeBasis_psiPhi_apply_zero (ν h r : ℝ) (k : Fin 4) :
    (sphericalFourModeBasis ν h r).psiPhi k 0 = 0 := by
  fin_cases k <;> simp [sphericalFourModeBasis_def]

/-- Every meridional mode of `sphericalFourModeBasis` satisfies the south-pole Dirichlet condition
$\Psi_k^\phi(\pi) = 0$. -/
@[simp] theorem sphericalFourModeBasis_psiPhi_apply_pi (ν h r : ℝ) (k : Fin 4) :
    (sphericalFourModeBasis ν h r).psiPhi k π = 0 := by
  fin_cases k <;> simp [sphericalFourModeBasis_def]

/-- Concrete 3-mode zero-momentum elastic Rayleigh–Ritz basis omitting the rigid-body translation
mode $\eta_2$ and retaining the breathing mode ($\eta_1$), $n = 1$ membrane mode ($\eta_3$), and
$n = 2$ membrane mode ($\eta_4$). -/
def sphericalDeformationBasis (ν h r : ℝ) : ModalBasis 3 where
  psiPhi := ![fun _ ↦ 0, legendrePolarDeriv 1, legendrePolarDeriv 2]
  psiR := ![fun _ ↦ 1,
    fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 1 ν h r) * legendrePolar 1 φ,
    fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 2 ν h r) * legendrePolar 2 φ]

lemma sphericalDeformationBasis_def (ν h r : ℝ) :
    sphericalDeformationBasis ν h r =
      { psiPhi := ![fun _ ↦ 0, legendrePolarDeriv 1, legendrePolarDeriv 2]
        psiR := ![fun _ ↦ 1,
          fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 1 ν h r) * legendrePolar 1 φ,
          fun φ ↦ radialModeRatio ν (shellOmegaSqUpper 2 ν h r) * legendrePolar 2 φ] } := rfl

@[simp, grind =] theorem sphericalDeformationBasis_psiPhi_zero (ν h r φ : ℝ) :
    (sphericalDeformationBasis ν h r).psiPhi 0 φ = 0 := rfl

@[simp, grind =] theorem sphericalDeformationBasis_psiPhi_one (ν h r φ : ℝ) :
    (sphericalDeformationBasis ν h r).psiPhi 1 φ = legendrePolarDeriv 1 φ := rfl

@[simp, grind =] theorem sphericalDeformationBasis_psiPhi_two (ν h r φ : ℝ) :
    (sphericalDeformationBasis ν h r).psiPhi 2 φ = legendrePolarDeriv 2 φ := rfl

@[simp, grind =] theorem sphericalDeformationBasis_psiR_zero (ν h r φ : ℝ) :
    (sphericalDeformationBasis ν h r).psiR 0 φ = 1 := rfl

@[simp, grind =] theorem sphericalDeformationBasis_psiR_one (ν h r φ : ℝ) :
    (sphericalDeformationBasis ν h r).psiR 1 φ =
      radialModeRatio ν (shellOmegaSqUpper 1 ν h r) * legendrePolar 1 φ := rfl

@[simp, grind =] theorem sphericalDeformationBasis_psiR_two (ν h r φ : ℝ) :
    (sphericalDeformationBasis ν h r).psiR 2 φ =
      radialModeRatio ν (shellOmegaSqUpper 2 ν h r) * legendrePolar 2 φ := rfl

/-- Every meridional mode of `sphericalDeformationBasis` satisfies the north-pole Dirichlet
condition $\Psi_k^\phi(0) = 0$. -/
@[simp] theorem sphericalDeformationBasis_psiPhi_apply_zero (ν h r : ℝ) (k : Fin 3) :
    (sphericalDeformationBasis ν h r).psiPhi k 0 = 0 := by
  fin_cases k <;> simp [sphericalDeformationBasis_def]

/-- Every meridional mode of `sphericalDeformationBasis` satisfies the south-pole Dirichlet
condition $\Psi_k^\phi(\pi) = 0$. -/
@[simp] theorem sphericalDeformationBasis_psiPhi_apply_pi (ν h r : ℝ) (k : Fin 3) :
    (sphericalDeformationBasis ν h r).psiPhi k π = 0 := by
  fin_cases k <;> simp [sphericalDeformationBasis_def]

/-! ### Section 2.2: Free-Vibration Surface Kinematics -/

/-- Inertial-frame position vector $\vec{\boldsymbol{r}}_{dma}$ of a material point at spherical
coordinates $(\phi, \theta)$ on the deformed shell of undeformed radius `r`, with center-of-mass
position `r_sa`, 3-2-1 Euler angles `(α, β, γ)`, and $\hat{\boldsymbol{e}}$-frame shell
deformation `r_dmc`. -/
def deformedPosInertial (r_sa : Fin 3 → ℝ) (α β γ r φ θ : ℝ) (r_dmc : Fin 3 → ℝ) : Fin 3 → ℝ :=
  r_sa + (eulerTransformSA α β γ)ᵀ *ᵥ (frameTransformSE φ θ *ᵥ (![0, 0, r] + r_dmc))

lemma deformedPosInertial_def (r_sa : Fin 3 → ℝ) (α β γ r φ θ : ℝ) (r_dmc : Fin 3 → ℝ) :
    deformedPosInertial r_sa α β γ r φ θ r_dmc =
      r_sa + (eulerTransformSA α β γ)ᵀ *ᵥ (frameTransformSE φ θ *ᵥ (![0, 0, r] + r_dmc)) := rfl

/-- Under constrained body rotation ($\alpha = \beta = \gamma = 0$), `deformedPosInertial` reduces
to `r_sa + frameTransformSE φ θ *ᵥ (![0, 0, r] + r_dmc)`. -/
@[simp, grind =]
theorem deformedPosInertial_zero_angles (r_sa : Fin 3 → ℝ) (r φ θ : ℝ) (r_dmc : Fin 3 → ℝ) :
    deformedPosInertial r_sa 0 0 0 r φ θ r_dmc =
      r_sa + frameTransformSE φ θ *ᵥ (![0, 0, r] + r_dmc) := by
  simp [deformedPosInertial_def]

/-- Undeformed (`r_dmc = 0`), rotation-constrained (`α = β = γ = 0`) surface position in the
inertial frame. -/
theorem deformedPosInertial_zero_angles_undeformed (r_sa : Fin 3 → ℝ) (r φ θ : ℝ) :
    deformedPosInertial r_sa 0 0 0 r φ θ 0 =
      r_sa + ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ] := by
  rw [deformedPosInertial_zero_angles, add_zero, frameTransformSE_mulVec_radial]

/-- Vertical ($\hat{\boldsymbol{a}}_3$) component of `deformedPosInertial` under constrained
rotation for a modal deformation `shellDeformationVec B η φ`, independent of $\theta$. -/
theorem deformedPosInertial_zero_angles_modal_two {N : ℕ}
    (r_sa : Fin 3 → ℝ) (r φ θ : ℝ) (B : ModalBasis N) (η : Fin N → ℝ) :
    deformedPosInertial r_sa 0 0 0 r φ θ (shellDeformationVec B η φ) 2 =
      r_sa 2 + r * Real.cos φ + verticalModalRow B φ ⬝ᵥ η := by
  rw [deformedPosInertial_zero_angles, Pi.add_apply, Matrix.mulVec_add, Pi.add_apply,
    frameTransformSE_mulVec_radial, frameTransformSE_mulVec_shellDeformationVec_two]
  simp [add_assoc]

/-- Constrained-rotation kinematic velocity formula: when body rotations are constrained to zero
($\alpha = \beta = \gamma = 0$) and the undeformed spherical coordinates $(r, \phi, \theta)$ of a
material element are fixed, differentiating `deformedPosInertial` yields
$C_{sa}(0, 0, 0)\dot{\vec{\boldsymbol{r}}}_{sa}(t) +
C_{se}(\phi, \theta)\dot{\vec{\boldsymbol{r}}}_{dmc}(t)$. -/
theorem hasDerivAt_deformedPosInertial_zero_angles
    {r_sa dr_sa r_dmc dr_dmc : ℝ → Fin 3 → ℝ} {t : ℝ} (r φ θ : ℝ)
    (h_sa : ∀ i, HasDerivAt (fun s ↦ r_sa s i) (dr_sa t i) t)
    (h_dmc : ∀ i, HasDerivAt (fun s ↦ r_dmc s i) (dr_dmc t i) t) (i : Fin 3) :
    HasDerivAt (fun s ↦ deformedPosInertial (r_sa s) 0 0 0 r φ θ (r_dmc s) i)
      ((eulerTransformSA 0 0 0 *ᵥ dr_sa t + frameTransformSE φ θ *ᵥ dr_dmc t) i) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ j : Fin 3, frameTransformSE φ θ i j * ((![0, 0, r] : Fin 3 → ℝ) j + r_dmc s j))
      (∑ j : Fin 3, frameTransformSE φ θ i j * dr_dmc t j) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hadd := (hasDerivAt_const t ((![0, 0, r] : Fin 3 → ℝ) j)).fun_add (h_dmc j)
    simpa only [zero_add] using hadd.const_mul (frameTransformSE φ θ i j)
  have hcomb := (h_sa i).fun_add hsum
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [deformedPosInertial_zero_angles, Pi.add_apply, Matrix.mulVec, dotProduct]
  · simp only [eulerTransformSA_zero, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]

/-- Rayleigh–Ritz modal specialization of `hasDerivAt_deformedPosInertial_zero_angles` when
$\vec{\boldsymbol{r}}_{dmc}(s) = \boldsymbol{\Phi}_e(\phi)\boldsymbol{\eta}(s)$. -/
theorem hasDerivAt_deformedPosInertial_zero_angles_modal {N : ℕ}
    {r_sa dr_sa : ℝ → Fin 3 → ℝ} {η dη : ℝ → Fin N → ℝ} {t : ℝ}
    (B : ModalBasis N) (r φ θ : ℝ)
    (h_sa : ∀ i, HasDerivAt (fun s ↦ r_sa s i) (dr_sa t i) t)
    (h_η : ∀ k, HasDerivAt (fun s ↦ η s k) (dη t k) t) (i : Fin 3) :
    HasDerivAt
      (fun s ↦ deformedPosInertial (r_sa s) 0 0 0 r φ θ (shellDeformationVec B (η s) φ) i)
      ((eulerTransformSA 0 0 0 *ᵥ dr_sa t +
        frameTransformSE φ θ *ᵥ shellDeformationVec B (dη t) φ) i) t := by
  refine hasDerivAt_deformedPosInertial_zero_angles
    (r_dmc := fun s ↦ shellDeformationVec B (η s) φ)
    (dr_dmc := fun s ↦ shellDeformationVec B (dη s) φ) r φ θ h_sa (fun j ↦ ?_) i
  simp only [shellDeformationVec_eq_mulVec, Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun k _ ↦ (h_η k).const_mul (modalShapeMatrix B φ j k)

end Papers.arxiv_2210_17297
