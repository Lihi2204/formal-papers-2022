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

public import Papers.arxiv_2210_17297.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Generalized PTO Forces, Panel Hydrodynamics, and Bretschneider Irregular-Wave Spectra

Formalizes the heave-constrained forced equations of motion (Section 4) and passive PTO power
and phase relations (Section 8.1) of Mohamed A. Shabara and Ossama Abdelkhalik, *Dynamic
modeling of the motions of variable-shape wave energy converters*, `arXiv:2210.17297v1`:

* Section 4.1 & 8.1: virtual-work generalized force transformation, passive linear PTO damping
  force $\vec{\boldsymbol{f}}^{pto} = -c \dot{z}\,\hat{\boldsymbol{a}}_3$, generalized PTO
  force $\boldsymbol{Q}^{pto}$, instantaneous harvested power, harvested energy nonnegativity,
  and exact $180^\circ$ phase opposition between heave velocity and PTO force.
* Section 4.2.1: panel discretization (`SurfacePanel`), panel projection vector `panelProjVec`,
  vertical kinematic row `panelKinematicRow`, deep-water Froude–Krylov pressure, regular-wave
  excitation force $\boldsymbol{Q}^{ext}$ and complex coefficient $\boldsymbol{Ex}(\omega, t)$.
* Section 4.2.2: hydrostatic pressure and restoring force, generalized hydrostatic stiffness
  matrix $\boldsymbol{K}_h$, vertical-coordinate discrepancy witness and displacement-perturbation
  identity, lower-hemisphere restoring positivity, and concrete non-symmetry witness.
* Sections 4.2.3 & 4.2.4: regular-wave radiation damping pressure $p_{rdc,i} = \Re(p_{rd,i})$
  and matrix $\boldsymbol{D}_r$, added-mass pressure $p_{amc,i} = \Im(p_{rd,i})/\omega$ and
  matrix $\boldsymbol{M}_\infty$, virtual-work derivations, and concrete non-symmetry witnesses.
* Section 4.3: Bretschneider wave energy spectrum $S(f)$ (positivity, unique global peak at
  $f = f_p$, and exact zeroth spectral moment $\int_0^\infty S(f)\,df = \frac{1}{16} H_s^2$),
  equidistant frequency grid and irregular wave amplitude, irregular-wave excitation sign
  discrepancy witness and repaired coefficient, and panel-level cosine-transform retardation kernel
  $\boldsymbol{K}_i(t)$ and convolution radiation force $\boldsymbol{Q}^{rad}$.

## Main declarations

* `generalizedForce`, `heaveModalVec`, `ptoForce3D`, `ptoGeneralizedForce`, `ptoPower`,
  `ptoHarvestedEnergy`, `ptoForce3D_cos_phase_shift`.
* `SurfacePanel`, `sphericalPanel`, `SurfacePanel.cosPsi`, `panelProjVec`, `panelKinematicRow`,
  `generalizedForce_panel_normal`.
* `deepWaterWaveNumber`, `froudeKrylovPressure`, `excitationPressureCoeff`,
  `timeExcitationPressure`, `regularExcitationForce`, `regularExcitationCoeff`,
  `regularExcitationForce_eq_re`.
* `printedVerticalPosLinear`, `hydrostaticStiffnessMatrix`,
  `printedVerticalPosLinear_ne_deformedPosInertial_zero`, `hydrostaticForce_eq_neg_mulVec`,
  `hydrostaticStiffnessMatrix_zero_zero_pos`, `hydrostaticStiffnessMatrix_not_isSymm`.
* `radiationDampingPressure`, `addedMassPressure`, `radiationDampingMatrix`, `addedMassMatrix`,
  `radiationDampingMatrix_not_isSymm`, `addedMassMatrix_not_isSymm`.
* `bretschneiderSpectrum`, `bretschneiderSpectrum_le_peak`, `bretschneiderSpectrum_lt_peak_of_ne`,
  `integral_bretschneiderSpectrum`, `irregularFreqGrid`, `irregularWaveAmp`,
  `irregularExcitationCoeffPrinted`, `irregularExcitationCoeff`, `irregularExcitationForce`,
  `irregularExcitationCoeffPrinted_ne_regular`, `panelRadiationDamping`, `panelRetardationKernel`,
  `panelRetardationKernelDiscrete`, `irregularRadiationForce`, `irregularRadiationForceDiscrete`,
  `irregularRadiationForce_eq_discreteKernel_conv`.

## Source correspondence

* `Main_File.tex` (`arXiv:2210.17297v1`):
  - `\label{eq:60_1g}`, `\label{eq:60_1}` (Section 4.1, lines 493–521) and
    Section 8.1 (line 1026): `generalizedForce`, `ptoForce3D`, `ptoGeneralizedForce`, `ptoPower`,
    `ptoHarvestedEnergy`, `ptoForce3D_cos_phase_shift`.
  - `\label{eq:27_4}`,
    `\label{eq:53_3}` (Section 4.2.1, lines 530–582): `SurfacePanel`, `panelProjVec`,
    `deepWaterWaveNumber`, `froudeKrylovPressure`, `timeExcitationPressure`,
    `regularExcitationForce`, `regularExcitationCoeff`, `regularExcitationForce_eq_re`.
  - `\label{eq:65_3}`, `\label{eq:48}` (Section 4.2.2, lines 586–640):
    `printedVerticalPosLinear`, `panelKinematicRow`, `hydrostaticStiffnessMatrix`,
    `hydrostaticForce_eq_neg_mulVec`, `hydrostaticStiffnessMatrix_zero_zero_pos`,
    `hydrostaticStiffnessMatrix_not_isSymm`.
  - `\label{eq:31}`, `\label{eq:45}`
    (Sections 4.2.3–4.2.4, lines 643–748): `radiationDampingPressure`, `addedMassPressure`,
    `radiationDampingMatrix`, `addedMassMatrix`, `radiationForce_eq_neg_mulVec`,
    `addedInertiaForce_eq_neg_mulVec`.
  - `\label{eq:65}`, `\label{eq:100_3}`
    (Section 4.3, lines 761–869): `bretschneiderSpectrum`, `irregularFreqGrid`, `irregularWaveAmp`,
    `irregularTimeExcitationPressure`, `irregularExcitationCoeff`,
    `irregularExcitationCoeffPrinted`, `generalizedForce_irregularExcitation`,
    `panelRadiationDamping`, `panelRetardationKernel`, `irregularRadiationForce`,
    `irregularRadiationForceDiscrete`.

## Formalization Notes

Two statement discrepancies appear in Section 4 (`arXiv:2210.17297v1`, lines 590–605 and 786–791):

1. **Vertical panel coordinate vs. perturbation (`\label{eq:65_3}`, line 590 vs. line 604)**:
   Eq. `\eqref{eq:65_3}` prints the absolute deformed vertical position `r_{dma,3,i}` as the
   purely linear product `[C_{sa}(3,3), [C_{se} \Phi_e(\phi_i)](3,:)] x`, omitting the undeformed
   equilibrium offset `r \cos\phi_i`. At equilibrium `x = 0` on any positive-radius sphere,
   `printedVerticalPosLinear` vanishes whereas the true vertical position `deformedPosInertial`
   equals `r \cos\phi_i` (`printedVerticalPosLinear_ne_deformedPosInertial_zero`); the linear form
   instead represents the exact displacement perturbation `r_{dma,3}(x) - r_{dma,3}(0)` used in
   `\eqref{eq:41_1}`–`\eqref{eq:78_3}` (`deformedPosInertial_vertical_perturbation`).
2. **Sign omission in irregular-wave excitation coefficient (`\label{eq:89_3}`, line 787)**:
   Eq. `\eqref{eq:89_3}` prints `\boldsymbol{Ex}(\omega_j, t)` without the leading minus sign
   present in `\eqref{eq:27_4}`, `\eqref{eq:81}`, and `\eqref{eq:53_3}`. Projecting the
   multi-frequency panel pressures `irregularTimeExcitationPressure` (`\eqref{eq:54}`) via virtual
   work requires the leading minus sign (`generalizedForce_irregularExcitation`,
   `regularExcitationForce_irregularTimeExcitationPressure`), whereas the unsigned coefficient
   `irregularExcitationCoeffPrinted` negates the generalized excitation force for any frequency
   count `N_w` and phase vector `φ_hat` (`irregularExcitationCoeffPrinted_eq_neg_generalizedForce`,
   `irregularExcitationCoeffPrinted_ne_generalizedForce`,
   `irregularExcitationCoeffPrinted_ne_regular`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Real Topology Matrix

namespace Papers.arxiv_2210_17297

/-! ### Coordinate Helpers, Virtual Work, and Passive PTO Force (Sections 4.1 & 8.1) -/

/-- Joins heave displacement `z` (index `0`) and modal coordinate vector `η : Fin N → ℝ`
(indices `Fin.succ k`) into the heave-only generalized coordinate vector in `Fin (N + 1) → ℝ`. -/
def heaveModalVec {N : ℕ} (z : ℝ) (η : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.cons z η

lemma heaveModalVec_def {N : ℕ} (z : ℝ) (η : Fin N → ℝ) :
    heaveModalVec z η = Fin.cons z η := rfl

@[simp, grind =]
theorem heaveModalVec_zero {N : ℕ} (z : ℝ) (η : Fin N → ℝ) : heaveModalVec z η 0 = z := rfl

@[simp, grind =]
theorem heaveModalVec_succ {N : ℕ} (z : ℝ) (η : Fin N → ℝ) (k : Fin N) :
    heaveModalVec z η k.succ = η k := rfl

@[simp, grind =]
theorem heaveModalVec_add {N : ℕ} (z₁ z₂ : ℝ) (η₁ η₂ : Fin N → ℝ) :
    heaveModalVec (z₁ + z₂) (η₁ + η₂) = heaveModalVec z₁ η₁ + heaveModalVec z₂ η₂ := by
  ext j
  refine Fin.cases rfl (fun k ↦ rfl) j

@[simp, grind =]
theorem heaveModalVec_smul {N : ℕ} (c z : ℝ) (η : Fin N → ℝ) :
    heaveModalVec (c * z) (c • η) = c • heaveModalVec z η := by
  ext j
  refine Fin.cases rfl (fun k ↦ rfl) j

/-- Virtual-work generalized force transformation
$Q_j = \sum_i \vec{f}_i \cdot \frac{\partial \vec{r}_i}{\partial q_j}$. -/
def generalizedForce {m_pts d : ℕ} (f : Fin m_pts → Fin 3 → ℝ)
    (dr_dq : Fin m_pts → Fin d → Fin 3 → ℝ) : Fin d → ℝ :=
  fun j ↦ ∑ i, f i ⬝ᵥ dr_dq i j

lemma generalizedForce_def {m_pts d : ℕ} (f : Fin m_pts → Fin 3 → ℝ)
    (dr_dq : Fin m_pts → Fin d → Fin 3 → ℝ) :
    generalizedForce f dr_dq = fun j ↦ ∑ i, f i ⬝ᵥ dr_dq i j := rfl

@[simp, grind =]
theorem generalizedForce_apply {m_pts d : ℕ} (f : Fin m_pts → Fin 3 → ℝ)
    (dr_dq : Fin m_pts → Fin d → Fin 3 → ℝ) (j : Fin d) :
    generalizedForce f dr_dq j = ∑ i, f i ⬝ᵥ dr_dq i j := rfl

/-- Passive linear damping PTO force vector
$\vec{\boldsymbol{f}}^{pto} = -c\,\dot{z}\,\hat{\boldsymbol{a}}_3$ in the inertial frame. -/
def ptoForce3D (c dz : ℝ) : Fin 3 → ℝ := (-c * dz) • inertialVertical

lemma ptoForce3D_def (c dz : ℝ) : ptoForce3D c dz = (-c * dz) • inertialVertical := rfl

@[simp, grind =] theorem ptoForce3D_zero (c dz : ℝ) : ptoForce3D c dz 0 = 0 := by
  simp [ptoForce3D_def]

@[simp, grind =] theorem ptoForce3D_one (c dz : ℝ) : ptoForce3D c dz 1 = 0 := by
  simp [ptoForce3D_def]

@[simp, grind =] theorem ptoForce3D_two (c dz : ℝ) : ptoForce3D c dz 2 = -c * dz := by
  simp [ptoForce3D_def]

/-- Generalized passive PTO damping force $\boldsymbol{Q}^{pto} = -[c\dot{z}, \mathbf{0}]^T$ in
heave-only generalized coordinates. -/
def ptoGeneralizedForce (N : ℕ) (c dz : ℝ) : Fin (N + 1) → ℝ := Fin.cons (-c * dz) 0

lemma ptoGeneralizedForce_def (N : ℕ) (c dz : ℝ) :
    ptoGeneralizedForce N c dz = Fin.cons (-c * dz) 0 := rfl

@[simp, grind =] theorem ptoGeneralizedForce_zero (N : ℕ) (c dz : ℝ) :
    ptoGeneralizedForce N c dz 0 = -c * dz := rfl

@[simp, grind =] theorem ptoGeneralizedForce_succ (N : ℕ) (c dz : ℝ) (k : Fin N) :
    ptoGeneralizedForce N c dz k.succ = 0 := rfl

/-- Virtual-work derivation of `ptoGeneralizedForce`: projecting `ptoForce3D c dz` onto the
center-of-mass position partials (`0 ↦ inertialVertical`, `succ k ↦ 0`) equals
`ptoGeneralizedForce N c dz`. -/
theorem generalizedForce_pto (N : ℕ) (c dz : ℝ) :
    generalizedForce (fun _ : Fin 1 ↦ ptoForce3D c dz)
      (fun _ ↦ Fin.cons inertialVertical (fun _ ↦ 0)) = ptoGeneralizedForce N c dz := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [ptoForce3D_def, dotProduct, Fin.sum_univ_three]
  · simp [dotProduct]

/-- Instantaneous mechanical power harvested by the passive linear PTO damper `c` at heave velocity
`dz`, defined as `-ptoForce3D c dz 2 * dz`. -/
def ptoPower (c dz : ℝ) : ℝ := -(ptoForce3D c dz 2) * dz

lemma ptoPower_def (c dz : ℝ) : ptoPower c dz = -(ptoForce3D c dz 2) * dz := rfl

@[simp, grind =]
theorem ptoPower_eq_mul_sq (c dz : ℝ) : ptoPower c dz = c * dz ^ 2 := by
  simp only [ptoPower_def, ptoForce3D_two]
  ring

/-- Nonnegativity of instantaneous passive PTO harvested power for `0 ≤ c`. -/
theorem ptoPower_nonneg {c : ℝ} (hc : 0 ≤ c) (dz : ℝ) : 0 ≤ ptoPower c dz := by
  rw [ptoPower_eq_mul_sq]
  exact mul_nonneg hc (sq_nonneg dz)

/-- Total mechanical energy harvested by the passive PTO over `[0, T]`. -/
def ptoHarvestedEnergy (c : ℝ) (dz : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ptoPower c (dz t)

lemma ptoHarvestedEnergy_def (c : ℝ) (dz : ℝ → ℝ) (T : ℝ) :
    ptoHarvestedEnergy c dz T = ∫ t in (0 : ℝ)..T, ptoPower c (dz t) := rfl

/-- Nonnegativity of harvested PTO energy over `[0, T]` for `0 ≤ c` and `0 ≤ T`. -/
theorem ptoHarvestedEnergy_nonneg {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (dz : ℝ → ℝ) :
    0 ≤ ptoHarvestedEnergy c dz T := by
  rw [ptoHarvestedEnergy_def]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ ptoPower_nonneg hc (dz t)

/-- Exact $180^\circ$ ($\pi$-radian) phase opposition between harmonic heave velocity
$A \cos(\omega t)$ and vertical PTO damping force `ptoForce3D c (A * cos (ω * t)) 2`. -/
theorem ptoForce3D_cos_phase_shift (c A ω t : ℝ) :
    ptoForce3D c (A * Real.cos (ω * t)) 2 = c * A * Real.cos (ω * t + π) := by
  rw [ptoForce3D_two, Real.cos_add_pi]
  ring

/-! ### Surface Panel Discretization and Virtual-Work Projection (Section 4.2) -/

/-- Boundary-element surface panel on the buoy mesh, recording panel area $A_i$, undeformed
spherical polar/azimuth angles $(\phi_i, \theta_i)$, and outward unit normal in the local
$\hat{\boldsymbol{e}}$ surface frame. -/
@[ext]
structure SurfacePanel where
  /-- Panel surface area $A_i$. -/
  area : ℝ
  /-- Undeformed polar angle $\phi_i$. -/
  polarAngle : ℝ
  /-- Undeformed azimuth angle $\theta_i$. -/
  azimuthAngle : ℝ
  /-- Outward panel unit normal expressed in the local $\hat{\boldsymbol{e}}$ frame. -/
  normalE : Fin 3 → ℝ

/-- Undeformed spherical surface panel of area `area` at spherical coordinates `(φ, θ)`, whose
outward normal coincides with $\hat{\boldsymbol{e}}_3 = [0, 0, 1]^T$. -/
def sphericalPanel (area φ θ : ℝ) : SurfacePanel where
  area := area
  polarAngle := φ
  azimuthAngle := θ
  normalE := ![0, 0, 1]

lemma sphericalPanel_def (area φ θ : ℝ) :
    sphericalPanel area φ θ =
      { area := area, polarAngle := φ, azimuthAngle := θ, normalE := ![0, 0, 1] } := rfl

@[simp, grind =] theorem sphericalPanel_area (area φ θ : ℝ) :
    (sphericalPanel area φ θ).area = area := rfl

@[simp, grind =] theorem sphericalPanel_polarAngle (area φ θ : ℝ) :
    (sphericalPanel area φ θ).polarAngle = φ := rfl

@[simp, grind =] theorem sphericalPanel_azimuthAngle (area φ θ : ℝ) :
    (sphericalPanel area φ θ).azimuthAngle = θ := rfl

@[simp, grind =] theorem sphericalPanel_normalE (area φ θ : ℝ) :
    (sphericalPanel area φ θ).normalE = ![0, 0, 1] := rfl

/-- Vertical direction cosine $\cos\psi_i = \hat{\boldsymbol{a}}_3 \cdot \hat{\boldsymbol{c}}_{3,i}$
of a surface panel, computed from the $\hat{\boldsymbol{e}}$-frame normal via `frameTransformSE`. -/
def SurfacePanel.cosPsi (p : SurfacePanel) : ℝ :=
  (frameTransformSE p.polarAngle p.azimuthAngle *ᵥ p.normalE) 2

lemma SurfacePanel.cosPsi_def (p : SurfacePanel) :
    p.cosPsi = (frameTransformSE p.polarAngle p.azimuthAngle *ᵥ p.normalE) 2 := rfl

/-- On an undeformed spherical panel at `(φ, θ)`, `cosPsi` equals `Real.cos φ`. -/
@[simp, grind =]
theorem sphericalPanel_cosPsi (area φ θ : ℝ) :
    (sphericalPanel area φ θ).cosPsi = Real.cos φ := by
  rw [SurfacePanel.cosPsi_def, sphericalPanel_polarAngle, sphericalPanel_azimuthAngle,
    sphericalPanel_normalE]
  simpa using congrFun (frameTransformSE_mulVec_radial φ θ 1) 2

/-- Modal projection column vector
$[\cos\psi_i,\; \hat{\boldsymbol{c}}_{3,i}\cdot\boldsymbol{\Phi}_{e,i}(:,1), \dots,
\hat{\boldsymbol{c}}_{3,i}\cdot\boldsymbol{\Phi}_{e,i}(:,N)]^T$ for panel `p`. -/
def panelProjVec {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) : Fin (N + 1) → ℝ :=
  Fin.cons p.cosPsi (fun k ↦ p.normalE ⬝ᵥ (fun r ↦ modalShapeMatrix B p.polarAngle r k))

lemma panelProjVec_def {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) :
    panelProjVec B p =
      Fin.cons p.cosPsi (fun k ↦ p.normalE ⬝ᵥ (fun r ↦ modalShapeMatrix B p.polarAngle r k)) := rfl

@[simp, grind =]
theorem panelProjVec_zero {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) :
    panelProjVec B p 0 = p.cosPsi := rfl

@[simp, grind =]
theorem panelProjVec_succ {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) (k : Fin N) :
    panelProjVec B p k.succ = p.normalE ⬝ᵥ (fun r ↦ modalShapeMatrix B p.polarAngle r k) := rfl

/-- On an undeformed spherical panel, the `k.succ` component of `panelProjVec` reduces to the
radial shape function `B.psiR k φ`. -/
@[grind =]
theorem panelProjVec_sphericalPanel_succ {N : ℕ} (B : ModalBasis N) (area φ θ : ℝ) (k : Fin N) :
    panelProjVec B (sphericalPanel area φ θ) k.succ = B.psiR k φ := by
  simp [panelProjVec_succ, dotProduct, Fin.sum_univ_three]

/-- Vertical kinematic row vector $[1,\; [C_{se}\boldsymbol{\Phi}_e(\phi_i)](3,:)]$ associated with
panel `p` under constrained rotations. -/
def panelKinematicRow {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) : Fin (N + 1) → ℝ :=
  Fin.cons 1 (verticalModalRow B p.polarAngle)

lemma panelKinematicRow_def {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) :
    panelKinematicRow B p = Fin.cons 1 (verticalModalRow B p.polarAngle) := rfl

@[simp, grind =]
theorem panelKinematicRow_zero {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) :
    panelKinematicRow B p 0 = 1 := rfl

@[simp, grind =]
theorem panelKinematicRow_succ {N : ℕ} (B : ModalBasis N) (p : SurfacePanel) (k : Fin N) :
    panelKinematicRow B p k.succ = verticalModalRow B p.polarAngle k := rfl

/-- Dot product of `panelKinematicRow B p` with `heaveModalVec z η` equals
`z + verticalModalRow B p.polarAngle ⬝ᵥ η`. -/
theorem panelKinematicRow_dotProduct_heaveModalVec {N : ℕ} (B : ModalBasis N) (p : SurfacePanel)
    (z : ℝ) (η : Fin N → ℝ) :
    panelKinematicRow B p ⬝ᵥ heaveModalVec z η =
      z + verticalModalRow B p.polarAngle ⬝ᵥ η := by
  simp [dotProduct, Fin.sum_univ_succ, panelKinematicRow_def, heaveModalVec_def]

private lemma panel_normal_dot_modal_col {N : ℕ} (B : ModalBasis N) (p : SurfacePanel)
    (k : Fin N) :
    (frameTransformSE p.polarAngle p.azimuthAngle *ᵥ p.normalE) ⬝ᵥ
        (frameTransformSE p.polarAngle p.azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B p.polarAngle r k)) =
      p.normalE ⬝ᵥ (fun r ↦ modalShapeMatrix B p.polarAngle r k) := by
  let R := frameTransformSE p.polarAngle p.azimuthAngle
  let col : Fin 3 → ℝ := fun r ↦ modalShapeMatrix B p.polarAngle r k
  calc
    (R *ᵥ p.normalE) ⬝ᵥ (R *ᵥ col)
        = (R *ᵥ p.normalE) ᵥ* R ⬝ᵥ col := by rw [Matrix.dotProduct_mulVec]
    _ = (p.normalE ᵥ* Rᵀ) ᵥ* R ⬝ᵥ col := by rw [Matrix.vecMul_transpose]
    _ = (p.normalE ᵥ* (Rᵀ * R)) ⬝ᵥ col := by rw [Matrix.vecMul_vecMul]
    _ = p.normalE ⬝ᵥ col := by rw [frameTransformSE_transpose_mul_self, Matrix.vecMul_one]

/-- Unified virtual-work projection lemma: projecting panel normal forces
`-F i • (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE)`
onto the inertial position partials
`0 ↦ inertialVertical`, `succ k ↦ frameTransformSE φ_i θ_i *ᵥ Φ_e(φ_i)(:, k)`
yields `-∑ i, F i • panelProjVec B (panels i)`. -/
theorem generalizedForce_panel_normal {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (F : Fin m_p → ℝ) :
    generalizedForce
      (fun i ↦ -F i •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      -∑ i, F i • panelProjVec B (panels i) := by
  ext j
  simp only [generalizedForce_apply, Finset.sum_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  congr 1
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Fin.cons_zero, SurfacePanel.cosPsi_def, panelProjVec_zero]
    rw [dotProduct_comm, inertialVertical_def]
    simp [dotProduct, Fin.sum_univ_three]
  · simp only [Fin.cons_succ, panelProjVec_succ]
    rw [panel_normal_dot_modal_col B (panels i) k]

private lemma mulVec_vecMulVec_eq_dotProduct_smul {d : ℕ} (u v x : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext j
  simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma sum_smul_vecMulVec_mulVec {m_p d : ℕ} (a : Fin m_p → ℝ)
    (u v : Fin m_p → Fin d → ℝ) (x : Fin d → ℝ) :
    (∑ i, a i • Matrix.vecMulVec (u i) (v i)) *ᵥ x =
      ∑ i, (a i * (v i ⬝ᵥ x)) • u i := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, mulVec_vecMulVec_eq_dotProduct_smul, smul_smul]

/-! ### Section 4.2.1: Regular-Wave Excitation Force and Froude–Krylov Pressure -/

/-- Deep-water linear wave number $k = \omega^2 / g$. -/
def deepWaterWaveNumber (ω g : ℝ) : ℝ := ω ^ 2 / g

lemma deepWaterWaveNumber_def (ω g : ℝ) : deepWaterWaveNumber ω g = ω ^ 2 / g := rfl

@[simp, grind =] theorem deepWaterWaveNumber_zero (g : ℝ) : deepWaterWaveNumber 0 g = 0 := by
  simp [deepWaterWaveNumber_def]

/-- Deep-water Froude–Krylov complex pressure coefficient
$p_{\mathrm{kf}, i} = \rho_w g \exp(k[(r_{dms3,\mathrm{free}} - r_{dms3,i}) + i r_{dms1,i}])$. -/
def froudeKrylovPressure (ρ_w g ω r_dms3_free r_dms3_i r_dms1_i : ℝ) : ℂ :=
  (ρ_w * g : ℂ) *
    Complex.exp
      ((deepWaterWaveNumber ω g : ℂ) *
        (((r_dms3_free - r_dms3_i : ℝ) : ℂ) + Complex.I * (r_dms1_i : ℂ)))

lemma froudeKrylovPressure_def (ρ_w g ω r_dms3_free r_dms3_i r_dms1_i : ℝ) :
    froudeKrylovPressure ρ_w g ω r_dms3_free r_dms3_i r_dms1_i =
      (ρ_w * g : ℂ) *
        Complex.exp
          ((deepWaterWaveNumber ω g : ℂ) *
            (((r_dms3_free - r_dms3_i : ℝ) : ℂ) + Complex.I * (r_dms1_i : ℂ))) := rfl

/-- Total frequency-domain excitation pressure coefficient
$p_{ex,i} = p_{\mathrm{kf},i} + p_{\mathrm{df},i}$. -/
def excitationPressureCoeff (p_kf p_df : ℂ) : ℂ := p_kf + p_df

lemma excitationPressureCoeff_def (p_kf p_df : ℂ) :
    excitationPressureCoeff p_kf p_df = p_kf + p_df := rfl

/-- Time-domain excitation pressure $p_{ext,i} = \Re(p_{ex,i}\,\eta\,e^{i\omega t})$ on a panel. -/
def timeExcitationPressure (p_ex : ℂ) (η_amp ω t : ℝ) : ℝ :=
  (p_ex * (η_amp : ℂ) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re

lemma timeExcitationPressure_def (p_ex : ℂ) (η_amp ω t : ℝ) :
    timeExcitationPressure p_ex η_amp ω t =
      (p_ex * (η_amp : ℂ) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re := rfl

/-- Generalized time-domain excitation force $\boldsymbol{Q}^{ext}$ for regular waves. -/
def regularExcitationForce {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ext : Fin m_p → ℝ) : Fin (N + 1) → ℝ :=
  -∑ i, (p_ext i * (panels i).area) • panelProjVec B (panels i)

lemma regularExcitationForce_def {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ext : Fin m_p → ℝ) :
    regularExcitationForce B panels p_ext =
      -∑ i, (p_ext i * (panels i).area) • panelProjVec B (panels i) := rfl

/-- Virtual-work derivation of `regularExcitationForce` from panel normal forces
`- (p_ext i * A_i) • n_i`. -/
theorem generalizedForce_excitation {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ext : Fin m_p → ℝ) :
    generalizedForce
      (fun i ↦ -(p_ext i * (panels i).area) •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      regularExcitationForce B panels p_ext :=
  generalizedForce_panel_normal B panels (fun i ↦ p_ext i * (panels i).area)

/-- Complex generalized excitation force coefficient
$\boldsymbol{Ex}(\omega, t) = -\sum_i p_{ex,i} A_i \boldsymbol{v}_i$ for regular waves. -/
def regularExcitationCoeff {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) : Fin (N + 1) → ℂ :=
  -∑ i, fun j ↦ p_ex i * ((panels i).area : ℂ) * (panelProjVec B (panels i) j : ℂ)

lemma regularExcitationCoeff_def {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) :
    regularExcitationCoeff B panels p_ex =
      -∑ i, fun j ↦ p_ex i * ((panels i).area : ℂ) * (panelProjVec B (panels i) j : ℂ) := rfl

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  simp

/-- Exact equivalence between the time-domain generalized excitation force `regularExcitationForce`
and the real part of the complex coefficient product `regularExcitationCoeff * η * e^{i ω t}`. -/
theorem regularExcitationForce_eq_re {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) (η_amp ω t : ℝ) (j : Fin (N + 1)) :
    regularExcitationForce B panels (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) j =
      (regularExcitationCoeff B panels p_ex j * (η_amp : ℂ) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re := by
  let e : ℂ := (η_amp : ℂ) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))
  have hL : regularExcitationForce B panels
      (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) j =
      -∑ i, (p_ex i * e).re * (panels i).area * panelProjVec B (panels i) j := by
    simp [regularExcitationForce_def, timeExcitationPressure_def, e, mul_assoc]
  have hR : (regularExcitationCoeff B panels p_ex j * (η_amp : ℂ) *
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re =
      -∑ i, (p_ex i * e * (((panels i).area * panelProjVec B (panels i) j : ℝ) : ℂ)).re := by
    simp only [regularExcitationCoeff_def, Pi.neg_apply, Finset.sum_apply, neg_mul,
      Complex.neg_re, Finset.sum_mul, complex_re_sum, e]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : (p_ex i * e * (((panels i).area * panelProjVec B (panels i) j : ℝ) : ℂ)).re =
      (p_ex i * e).re * ((panels i).area * panelProjVec B (panels i) j) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre, mul_assoc]

/-! ### Section 4.2.2: Hydrostatic Force and Stiffness Matrix -/

/-- Linear vertical displacement form `[1, [C_{se}\Phi_e(\phi_i)](3,:)] \cdot \mathbf{x}`
associated with panel `p`. -/
def printedVerticalPosLinear {N : ℕ} (B : ModalBasis N) (p : SurfacePanel)
    (x : Fin (N + 1) → ℝ) : ℝ :=
  panelKinematicRow B p ⬝ᵥ x

lemma printedVerticalPosLinear_def {N : ℕ} (B : ModalBasis N) (p : SurfacePanel)
    (x : Fin (N + 1) → ℝ) :
    printedVerticalPosLinear B p x = panelKinematicRow B p ⬝ᵥ x := rfl

/-- Exact vertical coordinate `deformedPosInertial` equals the undeformed equilibrium offset
`r * cos φ` plus `printedVerticalPosLinear B p (heaveModalVec z η)`. -/
theorem deformedPosInertial_two_eq_offset_add_linear {N : ℕ} (B : ModalBasis N)
    (p : SurfacePanel) (r_sa1 r_sa2 z r : ℝ) (η : Fin N → ℝ) :
    deformedPosInertial ![r_sa1, r_sa2, z] 0 0 0 r p.polarAngle p.azimuthAngle
        (shellDeformationVec B η p.polarAngle) 2 =
      r * Real.cos p.polarAngle + printedVerticalPosLinear B p (heaveModalVec z η) := by
  rw [deformedPosInertial_zero_angles_modal_two, printedVerticalPosLinear_def,
    panelKinematicRow_dotProduct_heaveModalVec]
  have h2 : (![r_sa1, r_sa2, z] : Fin 3 → ℝ) 2 = z := rfl
  rw [h2]
  ring

/-- At undeformed equilibrium `x = 0` on any sphere of radius `0 < r` at the south pole `φ = π`,
`printedVerticalPosLinear` evaluates to `0` whereas the true vertical coordinate
`deformedPosInertial` equals `-r`. -/
theorem printedVerticalPosLinear_ne_deformedPosInertial_zero {N : ℕ} (B : ModalBasis N)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    printedVerticalPosLinear B (sphericalPanel 1 π θ) 0 ≠
      deformedPosInertial 0 0 0 0 r π θ (shellDeformationVec B 0 π) 2 := by
  have h1 : printedVerticalPosLinear B (sphericalPanel 1 π θ) 0 = 0 := by
    simp [printedVerticalPosLinear_def]
  have h2 : deformedPosInertial 0 0 0 0 r π θ (shellDeformationVec B 0 π) 2 = -r := by
    rw [deformedPosInertial_zero_angles_modal_two]
    simp
  rw [h1, h2]
  linarith

/-- Exact physical interpretation of `printedVerticalPosLinear`: it equals the vertical
displacement perturbation `r_{dma,3}(x) - r_{dma,3}(0)` from undeformed equilibrium. -/
theorem deformedPosInertial_vertical_perturbation {N : ℕ} (B : ModalBasis N)
    (p : SurfacePanel) (r_sa1 r_sa2 z r : ℝ) (η : Fin N → ℝ) :
    deformedPosInertial ![r_sa1, r_sa2, z] 0 0 0 r p.polarAngle p.azimuthAngle
        (shellDeformationVec B η p.polarAngle) 2 -
      deformedPosInertial 0 0 0 0 r p.polarAngle p.azimuthAngle
        (shellDeformationVec B 0 p.polarAngle) 2 =
      printedVerticalPosLinear B p (heaveModalVec z η) := by
  rw [deformedPosInertial_two_eq_offset_add_linear]
  have h0 : deformedPosInertial 0 0 0 0 r p.polarAngle p.azimuthAngle
      (shellDeformationVec B 0 p.polarAngle) 2 = r * Real.cos p.polarAngle := by
    rw [deformedPosInertial_zero_angles_modal_two]
    simp
  rw [h0]
  ring

/-- Generalized hydrostatic stiffness matrix
$\boldsymbol{K}_h = -\sum_i \rho_w g A_i \boldsymbol{v}_i \boldsymbol{w}_i^T$. -/
def hydrostaticStiffnessMatrix {m_p N : ℕ} (ρ_w g : ℝ) (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  -∑ i, (ρ_w * g * (panels i).area) •
    Matrix.vecMulVec (panelProjVec B (panels i)) (panelKinematicRow B (panels i))

lemma hydrostaticStiffnessMatrix_def {m_p N : ℕ} (ρ_w g : ℝ) (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) :
    hydrostaticStiffnessMatrix ρ_w g B panels =
      -∑ i, (ρ_w * g * (panels i).area) •
        Matrix.vecMulVec (panelProjVec B (panels i)) (panelKinematicRow B (panels i)) := rfl

/-- Virtual-work derivation of the hydrostatic generalized force: projecting panel restoring
forces $(\rho_w g A_i \Delta z_i) \hat{\boldsymbol{c}}_{3,i}$ equals
`-(hydrostaticStiffnessMatrix ρ_w g B panels *ᵥ x)`. -/
theorem hydrostaticForce_eq_neg_mulVec {m_p N : ℕ} (ρ_w g : ℝ) (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (x : Fin (N + 1) → ℝ) :
    generalizedForce
      (fun i ↦ (ρ_w * g * (panels i).area * (panelKinematicRow B (panels i) ⬝ᵥ x)) •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      -(hydrostaticStiffnessMatrix ρ_w g B panels *ᵥ x) := by
  have hproj := generalizedForce_panel_normal B panels
    (fun i ↦ -(ρ_w * g * (panels i).area * (panelKinematicRow B (panels i) ⬝ᵥ x)))
  have hL : generalizedForce
      (fun i ↦ (ρ_w * g * (panels i).area * (panelKinematicRow B (panels i) ⬝ᵥ x)) •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      ∑ i, (ρ_w * g * (panels i).area * (panelKinematicRow B (panels i) ⬝ᵥ x)) •
        panelProjVec B (panels i) := by
    convert hproj using 1 <;> simp [neg_smul]
  rw [hL, hydrostaticStiffnessMatrix_def, Matrix.neg_mulVec, neg_neg, sum_smul_vecMulVec_mulVec]

/-- Physical heave restoring positivity: for `0 < ρ_w`, `0 < g`, and a nonempty mesh of panels
with positive area and downward-pointing normal (`cosPsi < 0`), the `(0, 0)` heave stiffness entry
of `hydrostaticStiffnessMatrix` is strictly positive. -/
theorem hydrostaticStiffnessMatrix_zero_zero_pos {m_p N : ℕ} [Nonempty (Fin m_p)]
    {ρ_w g : ℝ} (hρ : 0 < ρ_w) (hg : 0 < g) (B : ModalBasis N)
    {panels : Fin m_p → SurfacePanel}
    (harea : ∀ i, 0 < (panels i).area) (hcos : ∀ i, (panels i).cosPsi < 0) :
    0 < hydrostaticStiffnessMatrix ρ_w g B panels 0 0 := by
  rw [hydrostaticStiffnessMatrix_def, Matrix.neg_apply, Matrix.sum_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, panelProjVec_zero,
    panelKinematicRow_zero, mul_one]
  have hpos : 0 < ρ_w * g * (panels i).area := mul_pos (mul_pos hρ hg) (harea i)
  nlinarith [hcos i]

/-- Specialization of `hydrostaticStiffnessMatrix_zero_zero_pos` to submerged spherical panels
whose polar angles satisfy $\phi_i \in (\pi/2, \pi]$. -/
theorem hydrostaticStiffnessMatrix_spherical_zero_zero_pos {m_p N : ℕ} [Nonempty (Fin m_p)]
    {ρ_w g : ℝ} (hρ : 0 < ρ_w) (hg : 0 < g) (B : ModalBasis N)
    (area φ θ : Fin m_p → ℝ) (harea : ∀ i, 0 < area i)
    (hφ : ∀ i, φ i ∈ Set.Ioc (π / 2) π) :
    0 < hydrostaticStiffnessMatrix ρ_w g B
      (fun i ↦ sphericalPanel (area i) (φ i) (θ i)) 0 0 := by
  refine hydrostaticStiffnessMatrix_zero_zero_pos hρ hg B harea (fun i ↦ ?_)
  rw [sphericalPanel_cosPsi]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (hφ i).1
    (lt_of_le_of_lt (hφ i).2 (by linarith [Real.pi_pos]))

/-- Concrete non-symmetry witness for `hydrostaticStiffnessMatrix`: on a single lower-hemisphere
submerged spherical panel at $\phi = 2\pi / 3$ with `sphericalDeformationBasis`, entry `(0, 1)`
differs from `(1, 0)` whenever `ρ_w ≠ 0`, `g ≠ 0`, and `A ≠ 0`. -/
theorem hydrostaticStiffnessMatrix_not_isSymm {ρ_w g A ν h r : ℝ}
    (hρ : ρ_w ≠ 0) (hg : g ≠ 0) (hA : A ≠ 0) (θ : ℝ) :
    ¬ (hydrostaticStiffnessMatrix ρ_w g (sphericalDeformationBasis ν h r)
      (fun _ : Fin 1 ↦ sphericalPanel A (2 * π / 3) θ)).IsSymm := by
  intro hsymm
  have h01 := congrFun (congrFun hsymm 1) 0
  have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hv1 : panelProjVec (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (1 : Fin 4) = 1 := by
    change panelProjVec (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (Fin.succ 0) = 1
    rw [panelProjVec_sphericalPanel_succ, sphericalDeformationBasis_psiR_zero]
  have hw1 : panelKinematicRow (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (1 : Fin 4) = -1 / 2 := by
    change panelKinematicRow (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (Fin.succ 0) = -1 / 2
    rw [panelKinematicRow_succ, verticalModalRow_apply, sphericalPanel_polarAngle,
      sphericalDeformationBasis_psiPhi_zero, sphericalDeformationBasis_psiR_zero, hcos]
    ring
  simp only [hydrostaticStiffnessMatrix_def, Matrix.transpose_apply, Matrix.neg_apply,
    Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    panelProjVec_zero, sphericalPanel_cosPsi, panelKinematicRow_zero, sphericalPanel_area,
    hv1, hw1, mul_one, hcos] at h01
  have hdiff : ρ_w * g * A * (3 / 4) = 0 := by linear_combination h01
  rcases mul_eq_zero.mp hdiff with hrg | h34
  · rcases mul_eq_zero.mp hrg with hr0 | hA0
    · rcases mul_eq_zero.mp hr0 with hρ0 | hg0
      · exact hρ hρ0
      · exact hg hg0
    · exact hA hA0
  · norm_num at h34

/-! ### Sections 4.2.3 & 4.2.4: Radiation Damping $\boldsymbol{D}_r$ and
Added Mass $\boldsymbol{M}_\infty$ -/

/-- Radiation damping pressure coefficient $p_{rdc,i} = \Re(p_{rd,i})$. -/
def radiationDampingPressure (p_rd : ℂ) : ℝ := p_rd.re

lemma radiationDampingPressure_def (p_rd : ℂ) : radiationDampingPressure p_rd = p_rd.re := rfl

/-- Added-mass pressure coefficient $p_{amc,i} = \Im(p_{rd,i}) / \omega$. -/
def addedMassPressure (p_rd : ℂ) (ω : ℝ) : ℝ := p_rd.im / ω

lemma addedMassPressure_def (p_rd : ℂ) (ω : ℝ) : addedMassPressure p_rd ω = p_rd.im / ω := rfl

/-- Generalized regular-wave radiation damping matrix
$\boldsymbol{D}_r = \sum_i p_{rdc,i} A_i \boldsymbol{v}_i \boldsymbol{w}_i^T$. -/
def radiationDampingMatrix {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_rdc : Fin m_p → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ i, (p_rdc i * (panels i).area) •
    Matrix.vecMulVec (panelProjVec B (panels i)) (panelKinematicRow B (panels i))

lemma radiationDampingMatrix_def {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_rdc : Fin m_p → ℝ) :
    radiationDampingMatrix B panels p_rdc =
      ∑ i, (p_rdc i * (panels i).area) •
        Matrix.vecMulVec (panelProjVec B (panels i)) (panelKinematicRow B (panels i)) := rfl

/-- Generalized infinite-frequency added mass matrix
$\boldsymbol{M}_\infty = \sum_i p_{amc,i} A_i \boldsymbol{v}_i \boldsymbol{w}_i^T$. -/
def addedMassMatrix {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_amc : Fin m_p → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ i, (p_amc i * (panels i).area) •
    Matrix.vecMulVec (panelProjVec B (panels i)) (panelKinematicRow B (panels i))

lemma addedMassMatrix_def {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_amc : Fin m_p → ℝ) :
    addedMassMatrix B panels p_amc =
      ∑ i, (p_amc i * (panels i).area) •
        Matrix.vecMulVec (panelProjVec B (panels i)) (panelKinematicRow B (panels i)) := rfl

/-- Virtual-work derivation of the regular-wave radiation damping generalized force
$\boldsymbol{Q}^{rad} = -\boldsymbol{D}_r \dot{\mathbf{x}}$. -/
theorem radiationForce_eq_neg_mulVec {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_rdc : Fin m_p → ℝ) (dx : Fin (N + 1) → ℝ) :
    generalizedForce
      (fun i ↦ -(p_rdc i * (panels i).area * (panelKinematicRow B (panels i) ⬝ᵥ dx)) •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      -(radiationDampingMatrix B panels p_rdc *ᵥ dx) := by
  rw [generalizedForce_panel_normal, radiationDampingMatrix_def, sum_smul_vecMulVec_mulVec]

/-- Virtual-work derivation of the regular-wave added-inertia generalized force
$\boldsymbol{Q}^{\infty} = -\boldsymbol{M}_{\infty} \ddot{\mathbf{x}}$. -/
theorem addedInertiaForce_eq_neg_mulVec {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_amc : Fin m_p → ℝ) (ddx : Fin (N + 1) → ℝ) :
    generalizedForce
      (fun i ↦ -(p_amc i * (panels i).area * (panelKinematicRow B (panels i) ⬝ᵥ ddx)) •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      -(addedMassMatrix B panels p_amc *ᵥ ddx) := by
  rw [generalizedForce_panel_normal, addedMassMatrix_def, sum_smul_vecMulVec_mulVec]

/-- Concrete non-symmetry witness for `radiationDampingMatrix` on a submerged spherical panel at
$\phi = 2\pi / 3$ with `sphericalDeformationBasis` whenever `p_rdc ≠ 0` and `A ≠ 0`. -/
theorem radiationDampingMatrix_not_isSymm {p_rdc A ν h r : ℝ}
    (hp : p_rdc ≠ 0) (hA : A ≠ 0) (θ : ℝ) :
    ¬ (radiationDampingMatrix (sphericalDeformationBasis ν h r)
      (fun _ : Fin 1 ↦ sphericalPanel A (2 * π / 3) θ) (fun _ ↦ p_rdc)).IsSymm := by
  intro hsymm
  have h01 := congrFun (congrFun hsymm 1) 0
  have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hv1 : panelProjVec (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (1 : Fin 4) = 1 := by
    change panelProjVec (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (Fin.succ 0) = 1
    rw [panelProjVec_sphericalPanel_succ, sphericalDeformationBasis_psiR_zero]
  have hw1 : panelKinematicRow (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (1 : Fin 4) = -1 / 2 := by
    change panelKinematicRow (sphericalDeformationBasis ν h r)
      (sphericalPanel A (2 * π / 3) θ) (Fin.succ 0) = -1 / 2
    rw [panelKinematicRow_succ, verticalModalRow_apply, sphericalPanel_polarAngle,
      sphericalDeformationBasis_psiPhi_zero, sphericalDeformationBasis_psiR_zero, hcos]
    ring
  simp only [radiationDampingMatrix_def, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, panelProjVec_zero,
    sphericalPanel_cosPsi, panelKinematicRow_zero, sphericalPanel_area,
    hv1, hw1, mul_one, hcos] at h01
  have hdiff : p_rdc * A * (3 / 4) = 0 := by linear_combination -h01
  rcases mul_eq_zero.mp hdiff with hpA | h34
  · rcases mul_eq_zero.mp hpA with hp0 | hA0
    · exact hp hp0
    · exact hA hA0
  · norm_num at h34

/-- Concrete non-symmetry witness for `addedMassMatrix` on a submerged spherical panel at
$\phi = 2\pi / 3$ with `sphericalDeformationBasis` whenever `p_amc ≠ 0` and `A ≠ 0`. -/
theorem addedMassMatrix_not_isSymm {p_amc A ν h r : ℝ}
    (hp : p_amc ≠ 0) (hA : A ≠ 0) (θ : ℝ) :
    ¬ (addedMassMatrix (sphericalDeformationBasis ν h r)
      (fun _ : Fin 1 ↦ sphericalPanel A (2 * π / 3) θ) (fun _ ↦ p_amc)).IsSymm :=
  radiationDampingMatrix_not_isSymm hp hA θ

/-! ### Section 4.3: Bretschneider Spectrum, Irregular Excitation, and Retardation Convolution -/

/-- Bretschneider wave energy density spectrum
$S(f) = \frac{5}{16}\frac{f_p^4}{f^5} H_s^2 \exp\!\left(-\frac{5}{4}\frac{f_p^4}{f^4}\right)$
for `0 < f` (and `0` otherwise). -/
def bretschneiderSpectrum (H_s f_p f : ℝ) : ℝ :=
  if 0 < f then (5 / 16) * (f_p ^ 4 / f ^ 5) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / f ^ 4))
  else 0

lemma bretschneiderSpectrum_def (H_s f_p f : ℝ) :
    bretschneiderSpectrum H_s f_p f =
      if 0 < f then (5 / 16) * (f_p ^ 4 / f ^ 5) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / f ^ 4))
      else 0 := rfl

/-- Nonnegativity of the Bretschneider spectrum for all parameters `H_s`, `f_p`, and `f`. -/
theorem bretschneiderSpectrum_nonneg (H_s f_p f : ℝ) :
    0 ≤ bretschneiderSpectrum H_s f_p f := by
  rw [bretschneiderSpectrum_def]
  split_ifs with hf
  · positivity
  · exact le_rfl

/-- Strict positivity of the Bretschneider spectrum for `H_s ≠ 0`, `f_p ≠ 0`, and `0 < f`. -/
theorem bretschneiderSpectrum_pos {H_s f_p f : ℝ} (hH : H_s ≠ 0) (hfp : f_p ≠ 0) (hf : 0 < f) :
    0 < bretschneiderSpectrum H_s f_p f := by
  rw [bretschneiderSpectrum_def]
  simp only [hf, ↓reduceIte]
  positivity

/-- Value of the Bretschneider spectrum at the peak frequency $f = f_p$ ($0 < f_p$):
$S(f_p) = \frac{5}{16} \frac{H_s^2}{f_p} e^{-5/4}$. -/
theorem bretschneiderSpectrum_at_peak (H_s : ℝ) {f_p : ℝ} (hfp : 0 < f_p) :
    bretschneiderSpectrum H_s f_p f_p = (5 / 16) * (H_s ^ 2 / f_p) * Real.exp (-(5 / 4)) := by
  rw [bretschneiderSpectrum_def]
  simp only [hfp, ↓reduceIte]
  have hne : f_p ≠ 0 := hfp.ne'
  field_simp [hne]

private lemma bretschneider_core_le {u : ℝ} (hu : 0 < u) :
    u ^ (5 : ℕ) * Real.exp (-(5 / 4 : ℝ) * u ^ 4) ≤ Real.exp (-(5 / 4 : ℝ)) := by
  have hu4 : 0 < u ^ 4 := pow_pos hu 4
  have hlog : Real.log (u ^ 4) ≤ u ^ 4 - 1 := Real.log_le_sub_one_of_pos hu4
  have hlog_eq : Real.log (u ^ 4) = 4 * Real.log u := by rw [Real.log_pow]; ring
  have hlog_u : Real.log u ≤ (1 / 4 : ℝ) * (u ^ 4 - 1) := by linarith
  have hexp_arg : 5 * Real.log u + -(5 / 4 : ℝ) * u ^ 4 ≤ -(5 / 4 : ℝ) := by linarith
  have hpow : u ^ (5 : ℕ) = Real.exp (5 * Real.log u) := by
    have hl : Real.log (u ^ (5 : ℕ)) = (5 : ℝ) * Real.log u := by
      rw [Real.log_pow]; norm_num
    rw [← hl, Real.exp_log (pow_pos hu 5)]
  rw [hpow, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp_arg

private lemma bretschneider_core_lt {u : ℝ} (hu : 0 < u) (hu1 : u ≠ 1) :
    u ^ (5 : ℕ) * Real.exp (-(5 / 4 : ℝ) * u ^ 4) < Real.exp (-(5 / 4 : ℝ)) := by
  have hu4 : 0 < u ^ 4 := pow_pos hu 4
  have hu4_ne : u ^ 4 ≠ 1 := by
    intro h
    have hpow : u ^ 4 = 1 ^ 4 := by simpa using h
    have heq := (pow_left_inj₀ hu.le zero_le_one (by norm_num : 4 ≠ 0)).mp hpow
    exact hu1 heq
  have hlog : Real.log (u ^ 4) < u ^ 4 - 1 := Real.log_lt_sub_one_of_pos hu4 hu4_ne
  have hlog_eq : Real.log (u ^ 4) = 4 * Real.log u := by rw [Real.log_pow]; ring
  have hlog_u : Real.log u < (1 / 4 : ℝ) * (u ^ 4 - 1) := by linarith
  have hexp_arg : 5 * Real.log u + -(5 / 4 : ℝ) * u ^ 4 < -(5 / 4 : ℝ) := by linarith
  have hpow : u ^ (5 : ℕ) = Real.exp (5 * Real.log u) := by
    have hl : Real.log (u ^ (5 : ℕ)) = (5 : ℝ) * Real.log u := by
      rw [Real.log_pow]; norm_num
    rw [← hl, Real.exp_log (pow_pos hu 5)]
  rw [hpow, ← Real.exp_add]
  exact Real.exp_lt_exp.mpr hexp_arg

/-- Global maximality of the Bretschneider peak frequency $f_p$: for `0 < f_p`, every `f : ℝ`
satisfies `bretschneiderSpectrum H_s f_p f ≤ bretschneiderSpectrum H_s f_p f_p`. -/
theorem bretschneiderSpectrum_le_peak (H_s : ℝ) {f_p : ℝ} (hfp : 0 < f_p) (f : ℝ) :
    bretschneiderSpectrum H_s f_p f ≤ bretschneiderSpectrum H_s f_p f_p := by
  by_cases hf : 0 < f
  · rw [bretschneiderSpectrum_def, bretschneiderSpectrum_at_peak H_s hfp]
    simp only [hf, ↓reduceIte]
    let u := f_p / f
    have hu : 0 < u := div_pos hfp hf
    have hrew : (5 / 16 : ℝ) * (f_p ^ 4 / f ^ 5) * H_s ^ 2 *
        Real.exp (-(5 / 4) * (f_p ^ 4 / f ^ 4)) =
        (5 / 16) * (H_s ^ 2 / f_p) * (u ^ 5 * Real.exp (-(5 / 4) * u ^ 4)) := by
      simp only [u, div_pow]
      have hfp0 : f_p ≠ 0 := hfp.ne'
      have hf0 : f ≠ 0 := hf.ne'
      field_simp [hfp0, hf0]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (bretschneider_core_le hu) (by positivity)
  · rw [bretschneiderSpectrum_def]
    simp only [hf, ↓reduceIte]
    exact bretschneiderSpectrum_nonneg H_s f_p f_p

/-- Strict global unimodality of the Bretschneider spectrum at $f = f_p$: for `H_s ≠ 0`, `0 < f_p`,
and `f ≠ f_p`, `bretschneiderSpectrum H_s f_p f < bretschneiderSpectrum H_s f_p f_p`. -/
theorem bretschneiderSpectrum_lt_peak_of_ne {H_s f_p : ℝ} (hH : H_s ≠ 0) (hfp : 0 < f_p)
    {f : ℝ} (hne : f ≠ f_p) :
    bretschneiderSpectrum H_s f_p f < bretschneiderSpectrum H_s f_p f_p := by
  by_cases hf : 0 < f
  · rw [bretschneiderSpectrum_def, bretschneiderSpectrum_at_peak H_s hfp]
    simp only [hf, ↓reduceIte]
    let u := f_p / f
    have hu : 0 < u := div_pos hfp hf
    have hu1 : u ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq hf.ne').mp h).symm
    have hrew : (5 / 16 : ℝ) * (f_p ^ 4 / f ^ 5) * H_s ^ 2 *
        Real.exp (-(5 / 4) * (f_p ^ 4 / f ^ 4)) =
        (5 / 16) * (H_s ^ 2 / f_p) * (u ^ 5 * Real.exp (-(5 / 4) * u ^ 4)) := by
      simp only [u, div_pow]
      have hfp0 : f_p ≠ 0 := hfp.ne'
      have hf0 : f ≠ 0 := hf.ne'
      field_simp [hfp0, hf0]
    rw [hrew]
    exact mul_lt_mul_of_pos_left (bretschneider_core_lt hu hu1) (by positivity)
  · rw [bretschneiderSpectrum_def]
    simp only [hf, ↓reduceIte]
    exact bretschneiderSpectrum_pos hH hfp.ne' hfp

private lemma hasDerivAt_bretschneider_antideriv (H_s f_p : ℝ) {f : ℝ} (hf : 0 < f) :
    HasDerivAt
      (fun x ↦ if 0 < x then (1 / 16 : ℝ) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / x ^ 4))
        else 0)
      (bretschneiderSpectrum H_s f_p f) f := by
  let F : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / x ^ 4))
  have hf4 : f ^ 4 ≠ 0 := pow_ne_zero 4 hf.ne'
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * f ^ 3) f := by
    simpa using (hasDerivAt_pow 4 f)
  have hdiv : HasDerivAt (fun x : ℝ ↦ f_p ^ 4 / x ^ 4)
      ((0 * f ^ 4 - f_p ^ 4 * (4 * f ^ 3)) / (f ^ 4) ^ 2) f :=
    (hasDerivAt_const f (f_p ^ 4)).div hpow hf4
  have harg : HasDerivAt (fun x : ℝ ↦ -(5 / 4 : ℝ) * (f_p ^ 4 / x ^ 4))
      (-(5 / 4 : ℝ) * ((0 * f ^ 4 - f_p ^ 4 * (4 * f ^ 3)) / (f ^ 4) ^ 2)) f :=
    hdiv.const_mul (-(5 / 4 : ℝ))
  have hexp := harg.exp
  have hF : HasDerivAt F
      ((1 / 16 : ℝ) * H_s ^ 2 *
        (Real.exp (-(5 / 4 : ℝ) * (f_p ^ 4 / f ^ 4)) *
          (-(5 / 4 : ℝ) * ((0 * f ^ 4 - f_p ^ 4 * (4 * f ^ 3)) / (f ^ 4) ^ 2)))) f :=
    hexp.const_mul ((1 / 16 : ℝ) * H_s ^ 2)
  have hF_ev : (fun x ↦ if 0 < x then
      (1 / 16 : ℝ) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / x ^ 4)) else 0) =ᶠ[𝓝 f] F := by
    filter_upwards [Ioi_mem_nhds hf] with x (hx : 0 < x)
    simp only [F, hx, ↓reduceIte]
  have hval : (1 / 16 : ℝ) * H_s ^ 2 *
      (Real.exp (-(5 / 4 : ℝ) * (f_p ^ 4 / f ^ 4)) *
        (-(5 / 4 : ℝ) * ((0 * f ^ 4 - f_p ^ 4 * (4 * f ^ 3)) / (f ^ 4) ^ 2))) =
      bretschneiderSpectrum H_s f_p f := by
    rw [bretschneiderSpectrum_def]
    simp only [hf, ↓reduceIte]
    have hf0 : f ≠ 0 := hf.ne'
    field_simp [hf0]
    ring
  exact (hF.congr_of_eventuallyEq hF_ev).congr_deriv hval

private lemma tendsto_bretschneider_antideriv_zero (H_s : ℝ) {f_p : ℝ} (hfp : 0 < f_p) :
    Tendsto
      (fun x ↦ if 0 < x then (1 / 16 : ℝ) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / x ^ 4))
        else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have hx4 : Tendsto (fun x : ℝ ↦ x ^ 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun x : ℝ ↦ x ^ 4) 0 := (continuous_pow 4).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact pow_pos hx 4
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ 4)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hx4
  have hratio : Tendsto (fun x : ℝ ↦ (5 / 4 : ℝ) * f_p ^ 4 * (x ^ 4)⁻¹) (𝓝[>] 0) atTop :=
    hinv.const_mul_atTop (by positivity)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-((5 / 4 : ℝ) * f_p ^ 4 * (x ^ 4)⁻¹)))
      (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hratio)
  have hmul := hexp.const_mul ((1 / 16 : ℝ) * H_s ^ 2)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [hx, ↓reduceIte]
  have heq : -((5 / 4 : ℝ) * f_p ^ 4 * (x ^ 4)⁻¹) = -(5 / 4 : ℝ) * (f_p ^ 4 / x ^ 4) := by ring
  rw [heq]

private lemma tendsto_bretschneider_antideriv_atTop (H_s f_p : ℝ) :
    Tendsto
      (fun x ↦ if 0 < x then (1 / 16 : ℝ) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / x ^ 4))
        else 0)
      atTop (𝓝 ((1 / 16 : ℝ) * H_s ^ 2)) := by
  have hx4 : Tendsto (fun x : ℝ ↦ x ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hdiv : Tendsto (fun x : ℝ ↦ -(5 / 4 : ℝ) * (f_p ^ 4 / x ^ 4)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := f_p ^ 4)).div_atTop hx4
    simpa using h0.const_mul (-(5 / 4 : ℝ))
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(5 / 4 : ℝ) * (f_p ^ 4 / x ^ 4))) atTop (𝓝 1) := by
    have hcomp := (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
    rw [Real.exp_zero] at hcomp
    exact hcomp
  have hmul := hexp.const_mul ((1 / 16 : ℝ) * H_s ^ 2)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
  simp only [hx, ↓reduceIte]

/-- Exact zeroth spectral moment of the Bretschneider spectrum: for any `0 < f_p`,
$\int_0^\infty S(f)\,df = \frac{1}{16} H_s^2$. -/
theorem integral_bretschneiderSpectrum (H_s : ℝ) {f_p : ℝ} (hfp : 0 < f_p) :
    ∫ f in Set.Ioi (0 : ℝ), bretschneiderSpectrum H_s f_p f = (1 / 16 : ℝ) * H_s ^ 2 := by
  let F : ℝ → ℝ := fun x ↦
    if 0 < x then (1 / 16 : ℝ) * H_s ^ 2 * Real.exp (-(5 / 4) * (f_p ^ 4 / x ^ 4)) else 0
  have hcont_Ioi : ContinuousWithinAt F (Set.Ioi 0) 0 := by
    have h0 : F 0 = 0 := by simp [F]
    rw [ContinuousWithinAt, h0]
    exact tendsto_bretschneider_antideriv_zero H_s hfp
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp hcont_Ioi
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun x hx ↦ hasDerivAt_bretschneider_antideriv H_s f_p hx)
    (fun x _ ↦ bretschneiderSpectrum_nonneg H_s f_p x)
    (tendsto_bretschneider_antideriv_atTop H_s f_p)
  simpa [F] using hint

/-- Equidistant discrete frequency grid $f_i = f_1 + i\,\Delta f$ (0-indexed `i : ℕ`). -/
def irregularFreqGrid (f₁ Δf : ℝ) (i : ℕ) : ℝ := f₁ + (i : ℝ) * Δf

lemma irregularFreqGrid_def (f₁ Δf : ℝ) (i : ℕ) :
    irregularFreqGrid f₁ Δf i = f₁ + (i : ℝ) * Δf := rfl

@[simp, grind =] theorem irregularFreqGrid_zero (f₁ Δf : ℝ) :
    irregularFreqGrid f₁ Δf 0 = f₁ := by simp [irregularFreqGrid_def]

/-- Wave component amplitude $\eta_j = \sqrt{2 S(f_j)\,\Delta f}$ from spectral density `S_f` and
frequency spacing `Δf`. -/
def irregularWaveAmp (S_f Δf : ℝ) : ℝ := Real.sqrt (2 * S_f * Δf)

lemma irregularWaveAmp_def (S_f Δf : ℝ) :
    irregularWaveAmp S_f Δf = Real.sqrt (2 * S_f * Δf) := rfl

/-- Multi-frequency irregular-wave time-domain excitation pressure
$p_{ext,i}(t) = \sum_{j=0}^{N_w - 1}
\Re(p_{ex,i}(\omega_j)\,\eta_j\,e^{i(\omega_j t + \hat{\phi}_j)})$ on a surface panel. -/
def irregularTimeExcitationPressure {N_w : ℕ} (p_ex : Fin N_w → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) : ℝ :=
  ∑ j, (p_ex j * (η_amp j : ℂ) *
    Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re

lemma irregularTimeExcitationPressure_def {N_w : ℕ} (p_ex : Fin N_w → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    irregularTimeExcitationPressure p_ex η_amp ω φ_hat t =
      ∑ j, (p_ex j * (η_amp j : ℂ) *
        Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re := rfl

/-- Unsigned irregular-wave generalized excitation coefficient
$\sum_i p_{ex,i}(\omega_j) A_i \boldsymbol{v}_i$ omitting the inward-normal minus sign. -/
def irregularExcitationCoeffPrinted {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) : Fin (N + 1) → ℂ :=
  ∑ i, fun j ↦ p_ex i * ((panels i).area : ℂ) * (panelProjVec B (panels i) j : ℂ)

lemma irregularExcitationCoeffPrinted_def {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) :
    irregularExcitationCoeffPrinted B panels p_ex =
      ∑ i, fun j ↦ p_ex i * ((panels i).area : ℂ) * (panelProjVec B (panels i) j : ℂ) := rfl

/-- Irregular-wave generalized excitation coefficient
$-\sum_i p_{ex,i}(\omega_j) A_i \boldsymbol{v}_i$ retaining the inward-normal minus sign of
`regularExcitationCoeff`. -/
def irregularExcitationCoeff {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) : Fin (N + 1) → ℂ :=
  regularExcitationCoeff B panels p_ex

lemma irregularExcitationCoeff_def {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) :
    irregularExcitationCoeff B panels p_ex = regularExcitationCoeff B panels p_ex := rfl

/-- Irregular-wave generalized excitation force
$\boldsymbol{Q}^{ext}(t) =
\sum_{j=0}^{N_w - 1} \Re(\boldsymbol{Ex}_j \eta_j e^{i(\omega_j t + \hat{\phi}_j)})$. -/
def irregularExcitationForce {N_w N : ℕ} (Ex : Fin N_w → Fin (N + 1) → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) : Fin (N + 1) → ℝ :=
  fun k ↦ ∑ j, (Ex j k * (η_amp j : ℂ) *
    Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re

lemma irregularExcitationForce_def {N_w N : ℕ} (Ex : Fin N_w → Fin (N + 1) → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    irregularExcitationForce Ex η_amp ω φ_hat t =
      fun k ↦ ∑ j, (Ex j k * (η_amp j : ℂ) *
        Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re := rfl

/-- Summing inward-normal panel excitation loads from `irregularTimeExcitationPressure` across all
`m_p` panels equals `irregularExcitationForce` with `irregularExcitationCoeff` for arbitrary
frequency count `N_w` and phase vector `φ_hat`. -/
theorem regularExcitationForce_irregularTimeExcitationPressure {m_p N_w N : ℕ}
    (B : ModalBasis N) (panels : Fin m_p → SurfacePanel)
    (p_ex : Fin N_w → Fin m_p → ℂ) (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    regularExcitationForce B panels
        (fun i ↦ irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t) =
      irregularExcitationForce (fun j ↦ irregularExcitationCoeff B panels (p_ex j))
        η_amp ω φ_hat t := by
  ext k
  let e : Fin N_w → ℂ := fun j ↦
    (η_amp j : ℂ) * Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))
  have hL : regularExcitationForce B panels
      (fun i ↦ irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t) k =
      ∑ j, -∑ i, (p_ex j i * e j).re * ((panels i).area * panelProjVec B (panels i) k) := by
    simp only [regularExcitationForce_def, irregularTimeExcitationPressure_def, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.sum_mul, e]
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_comm
  have hR : irregularExcitationForce (fun j ↦ irregularExcitationCoeff B panels (p_ex j))
      η_amp ω φ_hat t k =
      ∑ j, -∑ i, (p_ex j i * e j *
        (((panels i).area * panelProjVec B (panels i) k : ℝ) : ℂ)).re := by
    rw [irregularExcitationForce_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [irregularExcitationCoeff_def, regularExcitationCoeff_def, Pi.neg_apply,
      Finset.sum_apply, neg_mul, Complex.neg_re, Finset.sum_mul, complex_re_sum, e]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Virtual-work derivation of `irregularExcitationForce`: projecting the inward-normal panel
excitation forces driven by `irregularTimeExcitationPressure` across all `m_p` panels yields
`irregularExcitationForce` with `irregularExcitationCoeff` for arbitrary `N_w` and `φ_hat`. -/
theorem generalizedForce_irregularExcitation {m_p N_w N : ℕ}
    (B : ModalBasis N) (panels : Fin m_p → SurfacePanel)
    (p_ex : Fin N_w → Fin m_p → ℂ) (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    generalizedForce
        (fun i ↦ -(irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t *
            (panels i).area) •
          (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
        (fun i ↦ Fin.cons inertialVertical fun k ↦
          frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
            (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      irregularExcitationForce (fun j ↦ irregularExcitationCoeff B panels (p_ex j))
        η_amp ω φ_hat t := by
  rw [generalizedForce_excitation]
  exact regularExcitationForce_irregularTimeExcitationPressure B panels p_ex η_amp ω φ_hat t

/-- Using `irregularExcitationCoeffPrinted` (without the leading minus sign) negates the panel
virtual-work excitation force for arbitrary frequency count `N_w` and phase vector `φ_hat`. -/
theorem irregularExcitationCoeffPrinted_eq_neg_generalizedForce {m_p N_w N : ℕ}
    (B : ModalBasis N) (panels : Fin m_p → SurfacePanel)
    (p_ex : Fin N_w → Fin m_p → ℂ) (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    irregularExcitationForce (fun j ↦ irregularExcitationCoeffPrinted B panels (p_ex j))
        η_amp ω φ_hat t =
      -regularExcitationForce B panels
        (fun i ↦ irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t) := by
  rw [regularExcitationForce_irregularTimeExcitationPressure]
  ext k
  simp only [irregularExcitationForce_def, irregularExcitationCoeffPrinted_def,
    irregularExcitationCoeff_def, regularExcitationCoeff_def, Pi.neg_apply, Finset.sum_apply,
    neg_mul, Complex.neg_re, Finset.sum_neg_distrib, neg_neg]

/-- For any multi-frequency wave (`N_w : ℕ`) and phase vector `φ_hat` with nonzero panel excitation
force, `irregularExcitationCoeffPrinted` disagrees with the virtual-work generalized excitation
force. -/
theorem irregularExcitationCoeffPrinted_ne_generalizedForce {m_p N_w N : ℕ}
    (B : ModalBasis N) (panels : Fin m_p → SurfacePanel)
    (p_ex : Fin N_w → Fin m_p → ℂ) (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ)
    (hne : regularExcitationForce B panels
      (fun i ↦ irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t) ≠ 0) :
    irregularExcitationForce (fun j ↦ irregularExcitationCoeffPrinted B panels (p_ex j))
        η_amp ω φ_hat t ≠
      regularExcitationForce B panels
        (fun i ↦ irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t) := by
  rw [irregularExcitationCoeffPrinted_eq_neg_generalizedForce]
  intro heq
  apply hne
  ext k
  have hk := congrFun heq k
  simp only [Pi.neg_apply] at hk
  have hzero : regularExcitationForce B panels
      (fun i ↦ irregularTimeExcitationPressure (fun j ↦ p_ex j i) η_amp ω φ_hat t) k = 0 := by
    linarith
  exact hzero

/-- With `irregularExcitationCoeff`, the single-component (`N_w = 1`), zero-phase-shift irregular
excitation force reproduces `regularExcitationForce` identically. -/
theorem irregularExcitationForce_single_eq_regular {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) (η_amp ω t : ℝ) :
    irregularExcitationForce (fun _ : Fin 1 ↦ irregularExcitationCoeff B panels p_ex)
        (fun _ ↦ η_amp) (fun _ ↦ ω) 0 t =
      regularExcitationForce B panels (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) := by
  ext k
  rw [irregularExcitationForce_def, irregularExcitationCoeff_def, regularExcitationForce_eq_re]
  simp

/-- Using `irregularExcitationCoeffPrinted` (without the leading minus sign) on a single-component
wave (`N_w = 1`, `φ_hat = 0`) yields the negation of `regularExcitationForce`, disagreeing whenever
the regular excitation force is nonzero. -/
theorem irregularExcitationCoeffPrinted_ne_regular {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_ex : Fin m_p → ℂ) (η_amp ω t : ℝ)
    (hne : regularExcitationForce B panels
      (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) ≠ 0) :
    irregularExcitationForce (fun _ : Fin 1 ↦ irregularExcitationCoeffPrinted B panels p_ex)
        (fun _ ↦ η_amp) (fun _ ↦ ω) 0 t ≠
      regularExcitationForce B panels (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) := by
  have hneg : irregularExcitationForce
      (fun _ : Fin 1 ↦ irregularExcitationCoeffPrinted B panels p_ex)
      (fun _ ↦ η_amp) (fun _ ↦ ω) 0 t =
      -regularExcitationForce B panels (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) := by
    ext k
    have hcoeff : irregularExcitationCoeffPrinted B panels p_ex k =
        -regularExcitationCoeff B panels p_ex k := by
      simp [irregularExcitationCoeffPrinted_def, regularExcitationCoeff_def]
    rw [irregularExcitationForce_def]
    dsimp only
    rw [Fin.sum_univ_one]
    simp only [Pi.zero_apply, add_zero, hcoeff, neg_mul, Complex.neg_re, Pi.neg_apply]
    rw [regularExcitationForce_eq_re]
  rw [hneg]
  intro heq
  apply hne
  ext k
  have hk := congrFun heq k
  simp only [Pi.neg_apply] at hk
  have hzero : regularExcitationForce B panels
      (fun i ↦ timeExcitationPressure (p_ex i) η_amp ω t) k = 0 := by
    linarith
  exact hzero

/-- Panel-level frequency-dependent generalized radiation damping matrix
$\boldsymbol{D}_i(\omega) = p_{rdc,i}(\omega) A_i \boldsymbol{v}_i \boldsymbol{w}_i^T$. -/
def panelRadiationDamping {N : ℕ} (B : ModalBasis N) (p : SurfacePanel)
    (p_rdc : ℝ → ℝ) (ω : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (p_rdc ω * p.area) • Matrix.vecMulVec (panelProjVec B p) (panelKinematicRow B p)

lemma panelRadiationDamping_def {N : ℕ} (B : ModalBasis N) (p : SurfacePanel)
    (p_rdc : ℝ → ℝ) (ω : ℝ) :
    panelRadiationDamping B p p_rdc ω =
      (p_rdc ω * p.area) • Matrix.vecMulVec (panelProjVec B p) (panelKinematicRow B p) := rfl

/-- Summing `panelRadiationDamping` over all mesh panels recovers `radiationDampingMatrix`. -/
theorem sum_panelRadiationDamping {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_rdc : Fin m_p → ℝ → ℝ) (ω : ℝ) :
    ∑ i, panelRadiationDamping B (panels i) (p_rdc i) ω =
      radiationDampingMatrix B panels (fun i ↦ p_rdc i ω) := rfl

/-- Continuous-frequency cosine-transform panel retardation kernel
$\boldsymbol{K}_i(t) =
\frac{2}{\pi} \int_0^\infty \boldsymbol{D}_i(\omega)\cos(\omega t)\,d\omega$. -/
def panelRetardationKernel {d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ (2 / π) * ∫ ω in Set.Ioi (0 : ℝ), D_i ω j k * Real.cos (ω * t)

lemma panelRetardationKernel_def {d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    panelRetardationKernel D_i t =
      Matrix.of fun j k ↦ (2 / π) * ∫ ω in Set.Ioi (0 : ℝ), D_i ω j k * Real.cos (ω * t) := rfl

@[simp, grind =]
theorem panelRetardationKernel_apply {d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (j k : Fin d) :
    panelRetardationKernel D_i t j k =
      (2 / π) * ∫ ω in Set.Ioi (0 : ℝ), D_i ω j k * Real.cos (ω * t) := rfl

/-- Evenness of the continuous cosine-transform retardation kernel: `K_i (-t) = K_i t`. -/
theorem panelRetardationKernel_neg {d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    panelRetardationKernel D_i (-t) = panelRetardationKernel D_i t := by
  ext j k
  simp [panelRetardationKernel_apply, mul_neg, Real.cos_neg]

/-- Discrete-frequency Riemann-sum approximation to the panel retardation kernel:
$\boldsymbol{K}_i^{\mathrm{disc}}(t) =
\frac{2}{\pi} \sum_{q=0}^{N_\omega - 1} \boldsymbol{D}_i(\omega_q)\cos(\omega_q t)\Delta\omega$. -/
def panelRetardationKernelDiscrete {N_w d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin N_w → ℝ) (Δω t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 / π) • ∑ q, (Real.cos (ω q * t) * Δω) • D_i (ω q)

lemma panelRetardationKernelDiscrete_def {N_w d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin N_w → ℝ) (Δω t : ℝ) :
    panelRetardationKernelDiscrete D_i ω Δω t =
      (2 / π) • ∑ q, (Real.cos (ω q * t) * Δω) • D_i (ω q) := rfl

/-- Evenness of the discrete panel retardation kernel: `K_i^disc (-t) = K_i^disc t`. -/
theorem panelRetardationKernelDiscrete_neg {N_w d : ℕ} (D_i : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin N_w → ℝ) (Δω t : ℝ) :
    panelRetardationKernelDiscrete D_i ω Δω (-t) = panelRetardationKernelDiscrete D_i ω Δω t := by
  ext j k
  simp [panelRetardationKernelDiscrete_def, mul_neg, Real.cos_neg]

/-- Continuous-time panel convolution generalized radiation force
$\boldsymbol{Q}^{rad}(t) =
-\sum_{i=1}^m \int_0^t \boldsymbol{K}_i(t - \tau)\,\dot{\mathbf{x}}(\tau)\,d\tau$. -/
def irregularRadiationForce {m_p d : ℕ} (K : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  -∑ i, fun j ↦ ∫ τ in (0 : ℝ)..t, (K i (t - τ) *ᵥ dx τ) j

lemma irregularRadiationForce_def {m_p d : ℕ} (K : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (t : ℝ) :
    irregularRadiationForce K dx t =
      -∑ i, fun j ↦ ∫ τ in (0 : ℝ)..t, (K i (t - τ) *ᵥ dx τ) j := rfl

/-- Discrete time-step Riemann-sum approximation to the generalized radiation force
$-\sum_{i=1}^m \sum_{l=0}^{n_t - 1}
(\boldsymbol{K}_i(t - \tau_l)\,\dot{\mathbf{x}}(\tau_l))\,\Delta\tau$. -/
def irregularRadiationForceDiscrete {m_p n_t d : ℕ}
    (K : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (τ : Fin n_t → ℝ) (Δτ t : ℝ) : Fin d → ℝ :=
  -∑ i, ∑ l, Δτ • (K i (t - τ l) *ᵥ dx (τ l))

lemma irregularRadiationForceDiscrete_def {m_p n_t d : ℕ}
    (K : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (τ : Fin n_t → ℝ) (Δτ t : ℝ) :
    irregularRadiationForceDiscrete K dx τ Δτ t =
      -∑ i, ∑ l, Δτ • (K i (t - τ l) *ᵥ dx (τ l)) := rfl

/-- Virtual-work projection of the frequency-summed continuous-time panel radiation pressure equals
`irregularRadiationForce` evaluated on `panelRetardationKernelDiscrete` (for time-independent
panel damping `p_rdc i (ω q)`). -/
theorem irregularRadiationForce_eq_discreteKernel_conv {m_p N_w N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (p_rdc : Fin m_p → ℝ → ℝ)
    (ω : Fin N_w → ℝ) (Δω : ℝ) (dx : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    let p_rdt : Fin m_p → ℝ := fun i ↦
      (2 / π) * ∫ τ in (0 : ℝ)..t,
        ∑ q, p_rdc i (ω q) * Real.cos (ω q * (t - τ)) * Δω *
          (panelKinematicRow B (panels i) ⬝ᵥ dx τ)
    generalizedForce
      (fun i ↦ -(p_rdt i * (panels i).area) •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦
        frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ
          (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) =
      irregularRadiationForce
        (fun i s ↦ panelRetardationKernelDiscrete
          (panelRadiationDamping B (panels i) (p_rdc i)) ω Δω s)
        dx t := by
  intro p_rdt
  rw [generalizedForce_panel_normal]
  ext j
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    irregularRadiationForce_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let v := panelProjVec B (panels i)
  let w := panelKinematicRow B (panels i)
  let c : Fin N_w → ℝ → ℝ := fun q τ ↦
    (2 / π) * (Real.cos (ω q * (t - τ)) * Δω) * (p_rdc i (ω q) * (panels i).area)
  have hkernel_mulVec (τ : ℝ) :
      (panelRetardationKernelDiscrete
        (panelRadiationDamping B (panels i) (p_rdc i)) ω Δω (t - τ) *ᵥ dx τ) j =
        (∑ q, c q τ * (w ⬝ᵥ dx τ)) * v j := by
    rw [panelRetardationKernelDiscrete_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [panelRadiationDamping_def, Matrix.smul_mulVec,
      mulVec_vecMulVec_eq_dotProduct_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Finset.mul_sum, Finset.sum_mul, v, w, c]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  calc
    p_rdt i * (panels i).area * v j
        = (∫ τ in (0 : ℝ)..t,
            ∑ q, (2 / π) * (p_rdc i (ω q) * Real.cos (ω q * (t - τ)) * Δω *
              (w ⬝ᵥ dx τ)) * (panels i).area * v j) := by
          simp only [p_rdt]
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
            ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ = ∫ τ in (0 : ℝ)..t,
          (panelRetardationKernelDiscrete
            (panelRadiationDamping B (panels i) (p_rdc i)) ω Δω (t - τ) *ᵥ dx τ) j := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [hkernel_mulVec τ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [c]
          ring

end Papers.arxiv_2210_17297
