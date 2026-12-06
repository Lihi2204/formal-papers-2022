module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Pijnenburg, Giulia Cusin, Cyril
   Pitrou, Jean-Philippe Uzan, "Rutherford scattering of quantum and classical fields",
   arXiv:2211.14113 (v1), https://arxiv.org/abs/2211.14113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Core Definitions for Quantum and Classical Rutherford Scattering

Core mathematical objects, parameters, wavefunctions, currents, multipole coefficients,
summation methods, and Schwarzschild scattering potentials used throughout the formalization
of Pijnenburg, Cusin, Pitrou, and Uzan, *Rutherford scattering of quantum and classical
fields* (`arXiv:2211.14113v1`).

## Main declarations
- `Vec3`, `unitZ`, `cylindricalRadius`, `radialUnit`, `polarUnit`
- `coulombPotential`, `yukawaPotential`, `sommerfeldParam`, `angularVar`
- `parabolicXi`, `parabolicZeta`, `exactWavefunction`, `exactWavefunctionSpherical`,
  `generalSeparatedWavefunction`
- `incidentPlaneWave3D`, `sphericalScatteredWave3D`, `distortedPlaneWave`, `distortedPlaneWave3D`,
  `distortedPlaneWaveBackreaction`, `distortedPlaneWaveBackreaction3D`, `distortedScatteredWave3D`
- `rutherfordAmplitude`, `rutherfordAmplitudePhased`, `bornAmplitude`, `rutherfordCrossSection`,
  `approxWavefunction`
- `probCurrent`, `interferenceCurrent`, `exactOutgoingCurrent`,
  `exactOutgoingCurrentBackreaction`
- `coulombPhaseFactor`, `regularCoulombRadial`, `coulombNormConst`, `coulombPartialWave`,
  `coulombRadialCoord`, `rutherfordMultipoleTerm`, `resummedMultipoleTerm`
- `SummationMethod`, `cesaroPartialSum`
- `schwarzschildLapse`, `tortoiseCoord`, `reggeWheelerVeff`, `schwarzschildCoulombCoord`

## Source correspondence
- `DraftRutherford.tex` (`arXiv:2211.14113v1`):
  Sections `s.ReviewRutherford`, `SectionExactToRutherford`, `Sect:Inter`, `s.ellspace`,
  `class`, and Appendices `ExactSolDerivation`, `Cyril`, `Cesaro`.

## Formalization Notes
None in the core definitions; see `README.md#formalization-notes` for the convergence
domain notes on Appendices B and C.
-/

public section

namespace Papers.arxiv_2211_14113

open Complex Filter Real
open scoped Real Topology

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ used as the spatial carrier. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Unit vector $\mathbf{e}_z = (0, 0, 1)$ along the incoming beam axis. -/
noncomputable def unitZ : Vec3 := EuclideanSpace.single 2 1

lemma unitZ_def : unitZ = EuclideanSpace.single 2 1 := by rfl

@[simp] lemma unitZ_apply (i : Fin 3) :
    unitZ i = if i = 2 then 1 else 0 := by
  simp [unitZ_def]

/-- Norm of the unit vector $\mathbf{e}_z$ equals $1$. -/
@[simp] theorem norm_unitZ : ‖unitZ‖ = 1 := by
  simp [unitZ_def]

/-- Inner product $\langle \mathbf{e}_z, x \rangle = x_3$ in $\mathbb{R}^3$. -/
@[simp] theorem inner_unitZ_left (x : Vec3) : inner ℝ unitZ x = x 2 := by
  simp [unitZ_def, EuclideanSpace.inner_single_left]

/-- Inner product $\langle x, \mathbf{e}_z \rangle = x_3$ in $\mathbb{R}^3$. -/
@[simp] theorem inner_unitZ_right (x : Vec3) : inner ℝ x unitZ = x 2 := by
  simp [unitZ_def, EuclideanSpace.inner_single_right]

/-- Transverse cylindrical radius $\rho_\perp(x) = \sqrt{x_1^2 + x_2^2}$. -/
noncomputable def cylindricalRadius (x : Vec3) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

lemma cylindricalRadius_def (x : Vec3) :
    cylindricalRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- Nonnegativity of $\rho_\perp(x)$. -/
theorem cylindricalRadius_nonneg (x : Vec3) : 0 ≤ cylindricalRadius x :=
  Real.sqrt_nonneg _

/-- Square of the cylindrical radius: $\rho_\perp(x)^2 = x_1^2 + x_2^2$. -/
@[simp] theorem sq_cylindricalRadius (x : Vec3) :
    cylindricalRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Decomposition $\|x\|^2 = \rho_\perp(x)^2 + x_3^2$. -/
theorem norm_sq_eq_cylindricalRadius_sq_add (x : Vec3) :
    ‖x‖ ^ 2 = cylindricalRadius x ^ 2 + x 2 ^ 2 := by
  rw [sq_cylindricalRadius, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Outward radial unit vector $\mathbf{e}_r(x) = x / \|x\|$ in $\mathbb{R}^3$. -/
noncomputable def radialUnit (x : Vec3) : Vec3 := ‖x‖⁻¹ • x

lemma radialUnit_def (x : Vec3) : radialUnit x = ‖x‖⁻¹ • x := by rfl

@[simp] lemma radialUnit_apply (x : Vec3) (i : Fin 3) :
    radialUnit x i = ‖x‖⁻¹ * x i := by rfl

/-- For $x \neq 0$, $\|\mathbf{e}_r(x)\| = 1$. -/
theorem norm_radialUnit {x : Vec3} (hx : x ≠ 0) : ‖radialUnit x‖ = 1 := by
  rw [radialUnit_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Polar spherical unit vector $\mathbf{e}_\theta(x) =
(\cos\theta\,\mathbf{e}_r(x) - \mathbf{e}_z) / \sin\theta$ off the $z$-axis. -/
noncomputable def polarUnit (x : Vec3) : Vec3 :=
  (cylindricalRadius x)⁻¹ • (((x 2 / ‖x‖) • x) - ‖x‖ • unitZ)

lemma polarUnit_def (x : Vec3) :
    polarUnit x = (cylindricalRadius x)⁻¹ • (((x 2 / ‖x‖) • x) - ‖x‖ • unitZ) := by rfl

/-- Decomposition $\mathbf{e}_z = \frac{x_3}{\|x\|}\mathbf{e}_r(x) -
\frac{\rho_\perp(x)}{\|x\|}\mathbf{e}_\theta(x)$ off the $z$-axis. -/
theorem unitZ_eq_radialUnit_sub_polarUnit {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    unitZ = (x 2 / ‖x‖) • radialUnit x - (cylindricalRadius x / ‖x‖) • polarUnit x := by
  have hx : ‖x‖ ≠ 0 := by
    intro h0
    have hsq := norm_sq_eq_cylindricalRadius_sq_add x
    rw [h0, zero_pow two_ne_zero] at hsq
    apply hρ
    have hρ0 : cylindricalRadius x ^ 2 = 0 := by
      nlinarith [sq_nonneg (cylindricalRadius x), sq_nonneg (x 2)]
    exact sq_eq_zero_iff.mp hρ0
  ext i
  simp only [radialUnit_def, polarUnit_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hρ, hx]
  ring

/-- Orthogonality $\langle \mathbf{e}_r(x), \mathbf{e}_\theta(x) \rangle = 0$. -/
theorem inner_radialUnit_polarUnit (x : Vec3) :
    inner ℝ (radialUnit x) (polarUnit x) = 0 := by
  by_cases hx : x = 0
  · simp [hx, radialUnit_def]
  · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [radialUnit_def, polarUnit_def, real_inner_smul_left, real_inner_smul_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_unitZ_right]
    field_simp [hxn]
    ring

/-- Unit norm $\|\mathbf{e}_\theta(x)\| = 1$ off the $z$-axis. -/
theorem norm_polarUnit {x : Vec3} (hρ : cylindricalRadius x ≠ 0) :
    ‖polarUnit x‖ = 1 := by
  have hρ_pos : 0 < cylindricalRadius x :=
    lt_of_le_of_ne (cylindricalRadius_nonneg x) hρ.symm
  have hx_pos : 0 < ‖x‖ := by
    have hsq := norm_sq_eq_cylindricalRadius_sq_add x
    have hpos : 0 < ‖x‖ ^ 2 := by nlinarith [sq_pos_of_pos hρ_pos, sq_nonneg (x 2)]
    nlinarith [norm_nonneg x]
  have hsq : ‖polarUnit x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [polarUnit_def, PiLp.smul_apply, PiLp.sub_apply, unitZ_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    norm_num
    have hnorm := norm_sq_eq_cylindricalRadius_sq_add x
    have hρ2 := sq_cylindricalRadius x
    field_simp [hρ, hx_pos.ne']
    nlinarith
  nlinarith [norm_nonneg (polarUnit x)]

/-- The spherically symmetric Coulomb potential $V(r) = A / r$. -/
noncomputable def coulombPotential (A r : ℝ) : ℝ := A / r

lemma coulombPotential_def (A r : ℝ) : coulombPotential A r = A / r := by rfl

/-- The exponentially screened Yukawa potential $V_\mu(r) = (A / r) e^{-\mu r}$. -/
noncomputable def yukawaPotential (A μ r : ℝ) : ℝ := (A / r) * Real.exp (-μ * r)

lemma yukawaPotential_def (A μ r : ℝ) :
    yukawaPotential A μ r = (A / r) * Real.exp (-μ * r) := by rfl

/-- The dimensionless Sommerfeld coupling parameter $\gamma = m A / (\hbar^2 k)$. -/
noncomputable def sommerfeldParam (m A hbar k : ℝ) : ℝ := m * A / (hbar ^ 2 * k)

lemma sommerfeldParam_def (m A hbar k : ℝ) :
    sommerfeldParam m A hbar k = m * A / (hbar ^ 2 * k) := by rfl

/-- The angular scattering variable $s(\theta) = 1 - \cos\theta = 2 \sin^2(\theta/2)$. -/
noncomputable def angularVar (θ : ℝ) : ℝ := 1 - Real.cos θ

lemma angularVar_def (θ : ℝ) : angularVar θ = 1 - Real.cos θ := by rfl

/-- Trigonometric identity $1 - \cos\theta = 2 \sin^2(\theta / 2)$. -/
theorem angularVar_eq_two_mul_sin_sq (θ : ℝ) :
    angularVar θ = 2 * Real.sin (θ / 2) ^ 2 := by
  rw [angularVar_def]
  have h := Real.cos_two_mul' (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rw [h2] at h
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- Nonnegativity of $s(\theta) = 1 - \cos\theta$. -/
theorem angularVar_nonneg (θ : ℝ) : 0 ≤ angularVar θ := by
  rw [angularVar_eq_two_mul_sin_sq]
  positivity

/-- Positivity of $s(\theta) = 1 - \cos\theta$ whenever $\cos\theta \neq 1$. -/
theorem angularVar_pos_of_cos_ne_one {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    0 < angularVar θ := by
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  rw [angularVar_def]
  linarith [lt_of_le_of_ne hle hθ]

/-- At $\theta = 0$, $s(0) = 0$. -/
@[simp] theorem angularVar_zero : angularVar 0 = 0 := by
  simp [angularVar_def]

/-- At $\theta = \pi$, $s(\pi) = 2$. -/
@[simp] theorem angularVar_pi : angularVar π = 2 := by
  simp [angularVar_def]
  norm_num

/-- First parabolic coordinate $\xi(x) = \|x\| + x_3$ along the $z$-axis. -/
noncomputable def parabolicXi (x : Vec3) : ℝ := ‖x‖ + x 2

lemma parabolicXi_def (x : Vec3) : parabolicXi x = ‖x‖ + x 2 := by rfl

/-- Second parabolic coordinate $\zeta(x) = \|x\| - x_3$ along the $z$-axis. -/
noncomputable def parabolicZeta (x : Vec3) : ℝ := ‖x‖ - x 2

lemma parabolicZeta_def (x : Vec3) : parabolicZeta x = ‖x‖ - x 2 := by rfl

/-- Sum of parabolic coordinates: $\xi(x) + \zeta(x) = 2\|x\|$. -/
theorem parabolicXi_add_parabolicZeta (x : Vec3) :
    parabolicXi x + parabolicZeta x = 2 * ‖x‖ := by
  rw [parabolicXi_def, parabolicZeta_def]
  ring

/-- Difference of parabolic coordinates: $\xi(x) - \zeta(x) = 2 x_3$. -/
theorem parabolicXi_sub_parabolicZeta (x : Vec3) :
    parabolicXi x - parabolicZeta x = 2 * x 2 := by
  rw [parabolicXi_def, parabolicZeta_def]
  ring

/-- Product of parabolic coordinates: $\xi(x)\zeta(x) = x_1^2 + x_2^2$. -/
theorem parabolicXi_mul_parabolicZeta (x : Vec3) :
    parabolicXi x * parabolicZeta x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [parabolicXi_def, parabolicZeta_def]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Nonnegativity of $\xi(x) = \|x\| + x_3$. -/
theorem parabolicXi_nonneg (x : Vec3) : 0 ≤ parabolicXi x := by
  rw [parabolicXi_def]
  have h : |x 2| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
  linarith [(abs_le.mp h).1]

/-- Nonnegativity of $\zeta(x) = \|x\| - x_3$. -/
theorem parabolicZeta_nonneg (x : Vec3) : 0 ≤ parabolicZeta x := by
  rw [parabolicZeta_def]
  have h : |x 2| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
  linarith [(abs_le.mp h).2]

/-- The general separated parabolic solution of the Coulomb Schrödinger equation for wavevector
$\mathbf{k}$, separation parameter $\beta \in \mathbb{C}$, coupling $\gamma \in \mathbb{R}$,
and overall constant $C \in \mathbb{C}$. -/
noncomputable def generalSeparatedWavefunction
    (C β : ℂ) (kVec : Vec3) (γ : ℝ) (x : Vec3) : ℂ :=
  C * Complex.exp (-Complex.I * ((‖kVec‖ * ‖x‖ : ℝ) : ℂ)) *
    Complex.kummerM β 1 (Complex.I * ((‖kVec‖ * ‖x‖ + inner ℝ kVec x : ℝ) : ℂ)) *
    Complex.kummerM (1 - β - Complex.I * (γ : ℂ)) 1
      (Complex.I * ((‖kVec‖ * ‖x‖ - inner ℝ kVec x : ℝ) : ℂ))

lemma generalSeparatedWavefunction_def (C β : ℂ) (kVec : Vec3) (γ : ℝ) (x : Vec3) :
    generalSeparatedWavefunction C β kVec γ x =
      C * Complex.exp (-Complex.I * ((‖kVec‖ * ‖x‖ : ℝ) : ℂ)) *
        Complex.kummerM β 1 (Complex.I * ((‖kVec‖ * ‖x‖ + inner ℝ kVec x : ℝ) : ℂ)) *
        Complex.kummerM (1 - β - Complex.I * (γ : ℂ)) 1
          (Complex.I * ((‖kVec‖ * ‖x‖ - inner ℝ kVec x : ℝ) : ℂ)) := by rfl

/-- Normalization constant $e^{-\pi\gamma/2}\Gamma(1 + i\gamma)$ of the exact Rutherford
scattering wavefunction. -/
noncomputable def exactNormConst (γ : ℝ) : ℂ :=
  Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.Gamma (1 + Complex.I * (γ : ℂ))

lemma exactNormConst_def (γ : ℝ) :
    exactNormConst γ =
      Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.Gamma (1 + Complex.I * (γ : ℂ)) := by rfl

/-- At $\gamma = 0$, the exact normalization constant equals $1$. -/
@[simp] theorem exactNormConst_zero : exactNormConst 0 = 1 := by
  simp [exactNormConst_def]

/-- Exact Rutherford scattering wavefunction in $\mathbb{R}^3$:
$\psi_{\mathbf{k}}(\mathbf{r}) = e^{i\mathbf{k}\cdot\mathbf{r}} e^{-\pi\gamma/2}
\Gamma(1 + i\gamma)\,{}_1F_1(-i\gamma, 1; i(kr - \mathbf{k}\cdot\mathbf{r}))$. -/
noncomputable def exactWavefunction (kVec : Vec3) (γ : ℝ) (x : Vec3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ kVec x : ℂ)) * exactNormConst γ *
    Complex.kummerM (-Complex.I * (γ : ℂ)) 1
      (Complex.I * ((‖kVec‖ * ‖x‖ - inner ℝ kVec x : ℝ) : ℂ))

lemma exactWavefunction_def (kVec : Vec3) (γ : ℝ) (x : Vec3) :
    exactWavefunction kVec γ x =
      Complex.exp (Complex.I * (inner ℝ kVec x : ℂ)) * exactNormConst γ *
        Complex.kummerM (-Complex.I * (γ : ℂ)) 1
          (Complex.I * ((‖kVec‖ * ‖x‖ - inner ℝ kVec x : ℝ) : ℂ)) := by rfl

/-- Exact Rutherford wavefunction in dimensionless spherical coordinates $(\rho, \theta)$
with $\rho = k r$ and $s = 1 - \cos\theta$. -/
noncomputable def exactWavefunctionSpherical (γ ρ θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ρ * (1 - angularVar θ) : ℝ) : ℂ)) * exactNormConst γ *
    Complex.kummerM (-Complex.I * (γ : ℂ)) 1 (Complex.I * ((ρ * angularVar θ : ℝ) : ℂ))

lemma exactWavefunctionSpherical_def (γ ρ θ : ℝ) :
    exactWavefunctionSpherical γ ρ θ =
      Complex.exp (Complex.I * ((ρ * (1 - angularVar θ) : ℝ) : ℂ)) * exactNormConst γ *
        Complex.kummerM (-Complex.I * (γ : ℂ)) 1
          (Complex.I * ((ρ * angularVar θ : ℝ) : ℂ)) := by rfl

/-- Coulomb phase factor $e^{2i\delta_\ell} = \Gamma(\ell + 1 + i\gamma) /
\Gamma(\ell + 1 - i\gamma)$. -/
noncomputable def coulombPhaseFactor (ℓ : ℕ) (γ : ℝ) : ℂ :=
  Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) /
    Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))

lemma coulombPhaseFactor_def (ℓ : ℕ) (γ : ℝ) :
    coulombPhaseFactor ℓ γ =
      Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) /
        Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) := by rfl

/-- The complex argument $\ell + 1 + i\gamma$ has positive real part, so $\Gamma(\ell+1+i\gamma)$
is nonzero for all $\ell \in \mathbb{N}$ and $\gamma \in \mathbb{R}$. -/
theorem Gamma_nat_add_one_add_I_mul_ne_zero (ℓ : ℕ) (γ : ℝ) :
    Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp [add_pos_of_nonneg_of_pos (Nat.cast_nonneg ℓ) zero_lt_one]

/-- $\Gamma(\ell + 1 - i\gamma)$ is nonzero for all $\ell \in \mathbb{N}$ and
$\gamma \in \mathbb{R}$. -/
theorem Gamma_nat_add_one_sub_I_mul_ne_zero (ℓ : ℕ) (γ : ℝ) :
    Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp [add_pos_of_nonneg_of_pos (Nat.cast_nonneg ℓ) zero_lt_one]

/-- The Coulomb phase factor has unit modulus: $\|e^{2i\delta_\ell}\| = 1$. -/
theorem norm_coulombPhaseFactor (ℓ : ℕ) (γ : ℝ) :
    ‖coulombPhaseFactor ℓ γ‖ = 1 := by
  rw [coulombPhaseFactor_def, norm_div]
  have hconj : starRingEnd ℂ ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) =
      (ℓ : ℂ) + 1 - Complex.I * (γ : ℂ) := by
    simp [sub_eq_add_neg]
  have hG : Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) =
      starRingEnd ℂ (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))) := by
    rw [← hconj, Complex.Gamma_conj]
  rw [hG, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr
    (Gamma_nat_add_one_add_I_mul_ne_zero ℓ γ))]

/-- In the absence of interaction ($\gamma = 0$), $e^{2i\delta_\ell} = 1$. -/
@[simp] theorem coulombPhaseFactor_zero_gamma (ℓ : ℕ) :
    coulombPhaseFactor ℓ 0 = 1 := by
  rw [coulombPhaseFactor_def]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
  exact div_self (by simpa using Gamma_nat_add_one_add_I_mul_ne_zero ℓ 0)

/-- Upward recurrence for the Coulomb phase factor:
$e^{2i\delta_{\ell+1}} = e^{2i\delta_\ell} \frac{\ell + 1 + i\gamma}{\ell + 1 - i\gamma}$. -/
theorem coulombPhaseFactor_succ (ℓ : ℕ) (γ : ℝ) :
    coulombPhaseFactor (ℓ + 1) γ =
      coulombPhaseFactor ℓ γ *
        (((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) / ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))) := by
  rw [coulombPhaseFactor_def, coulombPhaseFactor_def]
  have h1 : ((ℓ + 1 : ℕ) : ℂ) + 1 + Complex.I * (γ : ℂ) =
      ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) + 1 := by push_cast; ring
  have h2 : ((ℓ + 1 : ℕ) : ℂ) + 1 - Complex.I * (γ : ℂ) =
      ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) + 1 := by push_cast; ring
  have hne1 : (ℓ : ℂ) + 1 + Complex.I * (γ : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hne2 : (ℓ : ℂ) + 1 - Complex.I * (γ : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  rw [h1, h2, Complex.Gamma_add_one _ hne1, Complex.Gamma_add_one _ hne2]
  have hG := Gamma_nat_add_one_sub_I_mul_ne_zero ℓ γ
  field_simp [hne2, hG]

/-- Downward recurrence for the Coulomb phase factor when $\ell \ge 1$:
$e^{2i\delta_{\ell-1}} = e^{2i\delta_\ell} \frac{\ell - i\gamma}{\ell + i\gamma}$. -/
theorem coulombPhaseFactor_pred {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (γ : ℝ) :
    coulombPhaseFactor (ℓ - 1) γ =
      coulombPhaseFactor ℓ γ *
        (((ℓ : ℂ) - Complex.I * (γ : ℂ)) / ((ℓ : ℂ) + Complex.I * (γ : ℂ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hsucc := coulombPhaseFactor_succ m γ
  have hne1 : (m : ℂ) + 1 + Complex.I * (γ : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne2 : (m : ℂ) + 1 - Complex.I * (γ : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [hsucc]
  field_simp [hne1, hne2]

/-- Incident monochromatic plane wave $\psi_{\mathrm{in}}(x) = e^{i k x_3}$ propagating along
$\mathbf{e}_z$ in $\mathbb{R}^3$. -/
noncomputable def incidentPlaneWave3D (k : ℝ) (x : Vec3) : ℂ :=
  Complex.exp (Complex.I * ((k * x 2 : ℝ) : ℂ))

lemma incidentPlaneWave3D_def (k : ℝ) (x : Vec3) :
    incidentPlaneWave3D k x = Complex.exp (Complex.I * ((k * x 2 : ℝ) : ℂ)) := by rfl

/-- Outgoing spherical scattered wave $\psi_{\mathrm{scat}}(x) = f(x)\, e^{i k \|x\|} / \|x\|$ in
$\mathbb{R}^3$ for an angular amplitude profile $f : \mathbb{R}^3 \to \mathbb{C}$. -/
noncomputable def sphericalScatteredWave3D (k : ℝ) (f : Vec3 → ℂ) (x : Vec3) : ℂ :=
  f x * Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ)

lemma sphericalScatteredWave3D_def (k : ℝ) (f : Vec3 → ℂ) (x : Vec3) :
    sphericalScatteredWave3D k f x =
      f x * Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ) := by rfl

/-- The distorted incoming plane wave $\psi_{\mathrm{in}} = e^{i\rho\cos\theta +
i\gamma\ln(\rho s)}$. -/
noncomputable def distortedPlaneWave (γ ρ θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ρ * Real.cos θ + γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ))

lemma distortedPlaneWave_def (γ ρ θ : ℝ) :
    distortedPlaneWave γ ρ θ =
      Complex.exp (Complex.I *
        ((ρ * Real.cos θ + γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ)) := by rfl

/-- Distorted incoming plane wave in $\mathbb{R}^3$:
$\psi_{\mathrm{in}}(x) = e^{i k x_3 + i \gamma \ln(k(\|x\| - x_3))}$. -/
noncomputable def distortedPlaneWave3D (k γ : ℝ) (x : Vec3) : ℂ :=
  Complex.exp (Complex.I * ((k * x 2 + γ * Real.log (k * (‖x‖ - x 2)) : ℝ) : ℂ))

lemma distortedPlaneWave3D_def (k γ : ℝ) (x : Vec3) :
    distortedPlaneWave3D k γ x =
      Complex.exp (Complex.I * ((k * x 2 + γ * Real.log (k * (‖x‖ - x 2)) : ℝ) : ℂ)) := by rfl

/-- The distorted incoming plane wave including the $\gamma^2 / (\rho s)$ backreaction
correction: $\psi_{\mathrm{in},\gamma^2} = e^{i\rho\cos\theta + i\gamma\ln(\rho s)}
(1 - i\gamma^2 / (\rho s))$. -/
noncomputable def distortedPlaneWaveBackreaction (γ ρ θ : ℝ) : ℂ :=
  distortedPlaneWave γ ρ θ *
    (1 - Complex.I * ((γ ^ 2 / (ρ * angularVar θ) : ℝ) : ℂ))

lemma distortedPlaneWaveBackreaction_def (γ ρ θ : ℝ) :
    distortedPlaneWaveBackreaction γ ρ θ =
      distortedPlaneWave γ ρ θ *
        (1 - Complex.I * ((γ ^ 2 / (ρ * angularVar θ) : ℝ) : ℂ)) := by rfl

/-- Distorted incoming plane wave with $\gamma^2 / (\rho s)$ backreaction in $\mathbb{R}^3$:
$\psi_{\mathrm{in},\gamma^2}(x) = \psi_{\mathrm{in}}(x)(1 - i\gamma^2 / (k(\|x\| - x_3)))$. -/
noncomputable def distortedPlaneWaveBackreaction3D (k γ : ℝ) (x : Vec3) : ℂ :=
  distortedPlaneWave3D k γ x *
    (1 - Complex.I * ((γ ^ 2 / (k * (‖x‖ - x 2)) : ℝ) : ℂ))

lemma distortedPlaneWaveBackreaction3D_def (k γ : ℝ) (x : Vec3) :
    distortedPlaneWaveBackreaction3D k γ x =
      distortedPlaneWave3D k γ x *
        (1 - Complex.I * ((γ ^ 2 / (k * (‖x‖ - x 2)) : ℝ) : ℂ)) := by rfl

/-- Distorted outgoing spherical Coulomb scattered wave in $\mathbb{R}^3$:
$\tilde{\psi}_{\mathrm{scat}}(x) = -\frac{\gamma}{k(\|x\| - x_3)} e^{2i\delta_0}
e^{i(k\|x\| - \gamma\ln(k(\|x\| - x_3)))}$. -/
noncomputable def distortedScatteredWave3D (k γ : ℝ) (x : Vec3) : ℂ :=
  -(((γ / (k * (‖x‖ - x 2)) : ℝ) : ℂ)) * coulombPhaseFactor 0 γ *
    Complex.exp (Complex.I * ((k * ‖x‖ - γ * Real.log (k * (‖x‖ - x 2)) : ℝ) : ℂ))

lemma distortedScatteredWave3D_def (k γ : ℝ) (x : Vec3) :
    distortedScatteredWave3D k γ x =
      -(((γ / (k * (‖x‖ - x 2)) : ℝ) : ℂ)) * coulombPhaseFactor 0 γ *
        Complex.exp (Complex.I * ((k * ‖x‖ - γ * Real.log (k * (‖x‖ - x 2)) : ℝ) : ℂ)) := by rfl

/-- Real-space Rutherford scattering amplitude
$f_{\mathrm{R}}(\theta) = -\frac{\gamma}{2 k \sin^2(\theta/2)}
\frac{\Gamma(1 + i\gamma)}{\Gamma(1 - i\gamma)}$. -/
noncomputable def rutherfordAmplitude (k γ θ : ℝ) : ℂ :=
  -(((γ / (2 * k * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ)) * coulombPhaseFactor 0 γ

lemma rutherfordAmplitude_def (k γ θ : ℝ) :
    rutherfordAmplitude k γ θ =
      -(((γ / (2 * k * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ)) * coulombPhaseFactor 0 γ := by rfl

/-- Phase-separated Rutherford scattering amplitude
$f(\theta) = f_{\mathrm{R}}(\theta) e^{-i\gamma\ln(s/2)}$ matching the multipole expansion. -/
noncomputable def rutherfordAmplitudePhased (k γ θ : ℝ) : ℂ :=
  rutherfordAmplitude k γ θ *
    Complex.exp (-Complex.I * ((γ * Real.log (angularVar θ / 2) : ℝ) : ℂ))

lemma rutherfordAmplitudePhased_def (k γ θ : ℝ) :
    rutherfordAmplitudePhased k γ θ =
      rutherfordAmplitude k γ θ *
        Complex.exp (-Complex.I * ((γ * Real.log (angularVar θ / 2) : ℝ) : ℂ)) := by rfl

/-- First-order Born approximation scattering amplitude
$f_{\mathrm{Born}}(\theta) = -\gamma / (2 k \sin^2(\theta/2))$. -/
noncomputable def bornAmplitude (k γ θ : ℝ) : ℝ :=
  -(γ / (2 * k * Real.sin (θ / 2) ^ 2))

lemma bornAmplitude_def (k γ θ : ℝ) :
    bornAmplitude k γ θ = -(γ / (2 * k * Real.sin (θ / 2) ^ 2)) := by rfl

/-- Differential Rutherford scattering cross-section
$\frac{d\sigma}{d\Omega}(\theta) = \frac{\gamma^2}{4 k^2 \sin^4(\theta/2)}$. -/
noncomputable def rutherfordCrossSection (k γ θ : ℝ) : ℝ :=
  γ ^ 2 / (4 * k ^ 2 * Real.sin (θ / 2) ^ 4)

lemma rutherfordCrossSection_def (k γ θ : ℝ) :
    rutherfordCrossSection k γ θ = γ ^ 2 / (4 * k ^ 2 * Real.sin (θ / 2) ^ 4) := by rfl

/-- Leading large-$\rho s$ asymptotic approximation $\tilde{\psi}(\rho, \theta)$ to the exact
Rutherford wavefunction, combining the distorted incoming wave with backreaction and the
distorted outgoing spherical wave. -/
noncomputable def approxWavefunction (γ ρ θ : ℝ) : ℂ :=
  distortedPlaneWaveBackreaction γ ρ θ -
    ((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
      Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ))

lemma approxWavefunction_def (γ ρ θ : ℝ) :
    approxWavefunction γ ρ θ =
      distortedPlaneWaveBackreaction γ ρ θ -
        ((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
          Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ)) := by rfl

/-- Quantum probability current $\mathbf{J}[\psi](x) = \frac{\hbar}{m}
\mathrm{Im}[\psi(x)^* \nabla\psi(x)]$ in $\mathbb{R}^3$. -/
noncomputable def probCurrent (hbar m : ℝ) (ψ : Vec3 → ℂ) (x : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
    (hbar / m) * (star (ψ x) * fderiv ℝ ψ x (EuclideanSpace.single i 1)).im

lemma probCurrent_def (hbar m : ℝ) (ψ : Vec3 → ℂ) (x : Vec3) :
    probCurrent hbar m ψ x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
        (hbar / m) * (star (ψ x) * fderiv ℝ ψ x (EuclideanSpace.single i 1)).im := by rfl

@[simp] lemma probCurrent_apply (hbar m : ℝ) (ψ : Vec3 → ℂ) (x : Vec3) (i : Fin 3) :
    probCurrent hbar m ψ x i =
      (hbar / m) * (star (ψ x) * fderiv ℝ ψ x (EuclideanSpace.single i 1)).im := by rfl

/-- Bilinear interference current
$\mathbf{J}_\times[\psi_1, \psi_2](x) = \frac{\hbar}{m}
\mathrm{Im}[\psi_1(x)^* \nabla\psi_2(x) + \psi_2(x)^* \nabla\psi_1(x)]$. -/
noncomputable def interferenceCurrent (hbar m : ℝ) (ψ₁ ψ₂ : Vec3 → ℂ) (x : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
    (hbar / m) * (star (ψ₁ x) * fderiv ℝ ψ₂ x (EuclideanSpace.single i 1) +
      star (ψ₂ x) * fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)).im

lemma interferenceCurrent_def (hbar m : ℝ) (ψ₁ ψ₂ : Vec3 → ℂ) (x : Vec3) :
    interferenceCurrent hbar m ψ₁ ψ₂ x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
        (hbar / m) * (star (ψ₁ x) * fderiv ℝ ψ₂ x (EuclideanSpace.single i 1) +
          star (ψ₂ x) * fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)).im := by rfl

@[simp] lemma interferenceCurrent_apply
    (hbar m : ℝ) (ψ₁ ψ₂ : Vec3 → ℂ) (x : Vec3) (i : Fin 3) :
    interferenceCurrent hbar m ψ₁ ψ₂ x i =
      (hbar / m) * (star (ψ₁ x) * fderiv ℝ ψ₂ x (EuclideanSpace.single i 1) +
        star (ψ₂ x) * fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)).im := by rfl

/-- Outgoing subtracted current $\mathbf{J}_{\mathrm{out}}(x) =
\mathbf{J}[\psi - \psi_{\mathrm{in}}](x)$ formed from the exact wavefunction and the distorted
incoming plane wave without backreaction. -/
noncomputable def exactOutgoingCurrent (hbar m k γ : ℝ) (x : Vec3) : Vec3 :=
  probCurrent hbar m
    (fun y ↦ exactWavefunction (k • unitZ) γ y - distortedPlaneWave3D k γ y) x

lemma exactOutgoingCurrent_def (hbar m k γ : ℝ) (x : Vec3) :
    exactOutgoingCurrent hbar m k γ x =
      probCurrent hbar m
        (fun y ↦ exactWavefunction (k • unitZ) γ y - distortedPlaneWave3D k γ y) x := by rfl

/-- Outgoing subtracted current $\mathbf{J}_{\gamma^2\,\mathrm{out}}(x) =
\mathbf{J}[\psi - \psi_{\mathrm{in},\gamma^2}](x)$ formed from the exact wavefunction and the
distorted incoming plane wave including the $\gamma^2$ backreaction correction. -/
noncomputable def exactOutgoingCurrentBackreaction (hbar m k γ : ℝ) (x : Vec3) : Vec3 :=
  probCurrent hbar m
    (fun y ↦ exactWavefunction (k • unitZ) γ y - distortedPlaneWaveBackreaction3D k γ y) x

lemma exactOutgoingCurrentBackreaction_def (hbar m k γ : ℝ) (x : Vec3) :
    exactOutgoingCurrentBackreaction hbar m k γ x =
      probCurrent hbar m
        (fun y ↦ exactWavefunction (k • unitZ) γ y -
          distortedPlaneWaveBackreaction3D k γ y) x := by rfl

/-- Logarithmically shifted dimensionless Coulomb radial coordinate
$\rho_c(\gamma, \rho) = \rho - \gamma \ln(2\rho)$. -/
noncomputable def coulombRadialCoord (γ ρ : ℝ) : ℝ :=
  ρ - γ * Real.log (2 * ρ)

lemma coulombRadialCoord_def (γ ρ : ℝ) :
    coulombRadialCoord γ ρ = ρ - γ * Real.log (2 * ρ) := by rfl

/-- Regular radial Coulomb wave function
$\Psi_\ell(\rho) = C \rho^{\ell+1} e^{-i\rho} {}_1F_1(\ell+1-i\gamma, 2\ell+2; 2i\rho)$. -/
noncomputable def regularCoulombRadial (C : ℂ) (ℓ : ℕ) (γ ρ : ℝ) : ℂ :=
  C * (ρ : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) *
    Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)
      (2 * Complex.I * (ρ : ℂ))

lemma regularCoulombRadial_def (C : ℂ) (ℓ : ℕ) (γ ρ : ℝ) :
    regularCoulombRadial C ℓ γ ρ =
      C * (ρ : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) *
        Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)
          (2 * Complex.I * (ρ : ℂ)) := by rfl

/-- Asymptotically matched normalization constant
$C(\ell, \gamma) = (2\ell + 1)(2i)^\ell \frac{\Gamma(\ell + 1 + i\gamma)}{\Gamma(2\ell + 2)}
e^{-\pi\gamma/2}$ corresponding to $\tilde{C}(\ell, \gamma) = 2\ell + 1$. -/
noncomputable def coulombNormConst (ℓ : ℕ) (γ : ℝ) : ℂ :=
  (2 * (ℓ : ℂ) + 1) * (2 * Complex.I) ^ ℓ *
    (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) /
      Complex.Gamma (2 * (ℓ : ℂ) + 2)) *
    Complex.exp (-(π * (γ : ℂ) / 2))

lemma coulombNormConst_def (ℓ : ℕ) (γ : ℝ) :
    coulombNormConst ℓ γ =
      (2 * (ℓ : ℂ) + 1) * (2 * Complex.I) ^ ℓ *
        (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) /
          Complex.Gamma (2 * (ℓ : ℂ) + 2)) *
        Complex.exp (-(π * (γ : ℂ) / 2)) := by rfl

/-- Regular Coulomb partial wave $\psi_\ell(\rho) = \Psi_\ell(\rho) / \rho$ with asymptotic
normalization $\tilde{C}(\ell, \gamma) = 2\ell + 1$. -/
noncomputable def coulombPartialWave (ℓ : ℕ) (γ ρ : ℝ) : ℂ :=
  coulombNormConst ℓ γ * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
    Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)
      (2 * Complex.I * (ρ : ℂ))

lemma coulombPartialWave_def (ℓ : ℕ) (γ ρ : ℝ) :
    coulombPartialWave ℓ γ ρ =
      coulombNormConst ℓ γ * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
        Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)
          (2 * Complex.I * (ρ : ℂ)) := by rfl

/-- For $\rho \neq 0$, $\psi_\ell(\rho) = \Psi_\ell(\rho) / \rho$. -/
theorem coulombPartialWave_eq_div (ℓ : ℕ) (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    coulombPartialWave ℓ γ ρ =
      regularCoulombRadial (coulombNormConst ℓ γ) ℓ γ ρ / (ρ : ℂ) := by
  rw [coulombPartialWave_def, regularCoulombRadial_def, pow_succ]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  field_simp [hρC]

/-- The $\ell$-th term of the asymptotic partial-wave series for $f(\theta)$:
$a_\ell = \frac{2\ell+1}{2ik}(e^{2i\delta_\ell} - 1) P_\ell(\cos\theta)$. -/
noncomputable def rutherfordMultipoleTerm (k γ θ : ℝ) (ℓ : ℕ) : ℂ :=
  ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * (k : ℂ))) *
    (coulombPhaseFactor ℓ γ - 1) * (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ)

lemma rutherfordMultipoleTerm_def (k γ θ : ℝ) (ℓ : ℕ) :
    rutherfordMultipoleTerm k γ θ ℓ =
      ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * (k : ℂ))) *
        (coulombPhaseFactor ℓ γ - 1) *
        (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ) := by rfl

/-- The $\ell$-th term of the convergent resummed series for $(1 - \cos\theta) f(\theta)$:
$r_\ell = \frac{\gamma}{k} e^{2i\delta_\ell}
\left(\frac{\ell}{\ell + i\gamma} - \frac{\ell + 1}{\ell + 1 - i\gamma}\right)
P_\ell(\cos\theta)$. -/
noncomputable def resummedMultipoleTerm (k γ θ : ℝ) (ℓ : ℕ) : ℂ :=
  ((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor ℓ γ *
    (((ℓ : ℂ) / ((ℓ : ℂ) + Complex.I * (γ : ℂ))) -
      (((ℓ : ℂ) + 1) / ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)))) *
    (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ)

lemma resummedMultipoleTerm_def (k γ θ : ℝ) (ℓ : ℕ) :
    resummedMultipoleTerm k γ θ ℓ =
      ((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor ℓ γ *
        (((ℓ : ℂ) / ((ℓ : ℂ) + Complex.I * (γ : ℂ))) -
          (((ℓ : ℂ) + 1) / ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)))) *
        (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ) := by rfl

/-- A regular, linear, and stable generalized summation method for complex series
$\widetilde{\sum}_{\ell=0}^\infty a_\ell$. -/
structure SummationMethod where
  /-- Domain of series summable under this method. -/
  summable : (ℕ → ℂ) → Prop
  /-- Generalized sum functional. -/
  sum : (ℕ → ℂ) → ℂ
  /-- Regularity: every ordinarily convergent series is summable with the same sum. -/
  regular : ∀ {a : ℕ → ℂ} {L : ℂ},
    Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, a ℓ) atTop (𝓝 L) →
    summable a ∧ sum a = L
  /-- Linearity of the domain and sum functional. -/
  linear : ∀ {a b : ℕ → ℂ} (lam : ℂ), summable a → summable b →
    summable (fun ℓ ↦ lam * a ℓ + b ℓ) ∧
    sum (fun ℓ ↦ lam * a ℓ + b ℓ) = lam * sum a + sum b
  /-- Stability under dropping the initial term $a_0$. -/
  stable : ∀ {a : ℕ → ℂ},
    (summable a ↔ summable (fun ℓ ↦ a (ℓ + 1))) ∧
    (summable a → sum a = a 0 + sum (fun ℓ ↦ a (ℓ + 1)))

/-- The $n$-th Cesàro partial sum
$\Sigma^{C_n} a_\ell = \frac{1}{n+1} \sum_{k=0}^n \sum_{\ell=0}^k a_\ell$. -/
noncomputable def cesaroPartialSum (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1), a ℓ

lemma cesaroPartialSum_def (a : ℕ → ℂ) (n : ℕ) :
    cesaroPartialSum a n =
      ((n : ℂ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1), a ℓ := by rfl

/-- The Schwarzschild metric lapse function $A(r) = 1 - r_s / r$. -/
noncomputable def schwarzschildLapse (rs r : ℝ) : ℝ := 1 - rs / r

lemma schwarzschildLapse_def (rs r : ℝ) : schwarzschildLapse rs r = 1 - rs / r := by rfl

/-- The Schwarzschild tortoise coordinate $r_*(r) = r + r_s \ln(r / r_s - 1)$ on $(r_s, \infty)$. -/
noncomputable def tortoiseCoord (rs r : ℝ) : ℝ := r + rs * Real.log (r / rs - 1)

lemma tortoiseCoord_def (rs r : ℝ) :
    tortoiseCoord rs r = r + rs * Real.log (r / rs - 1) := by rfl

/-- Effective Regge–Wheeler potential for a massless scalar field on Schwarzschild spacetime:
$V_{\mathrm{eff}}(r) = \frac{1}{r^2}\left(1 - \frac{r_s}{r}\right)
\left(\frac{r_s}{r} + \ell(\ell + 1)\right)$. -/
noncomputable def reggeWheelerVeff (rs : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  (1 / r ^ 2) * schwarzschildLapse rs r * (rs / r + (ℓ : ℝ) * ((ℓ : ℝ) + 1))

lemma reggeWheelerVeff_def (rs : ℝ) (ℓ : ℕ) (r : ℝ) :
    reggeWheelerVeff rs ℓ r =
      (1 / r ^ 2) * schwarzschildLapse rs r * (rs / r + (ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by rfl

/-- Logarithmically shifted Schwarzschild radial coordinate
$r_c(M, \omega, r) = r + 2 M \ln(2 \omega r) = (\rho - \gamma \ln(2\rho)) / \omega$ for
$\gamma = -2 M \omega$ and $\rho = \omega r$. -/
noncomputable def schwarzschildCoulombCoord (M ω r : ℝ) : ℝ :=
  r + 2 * M * Real.log (2 * ω * r)

lemma schwarzschildCoulombCoord_def (M ω r : ℝ) :
    schwarzschildCoulombCoord M ω r = r + 2 * M * Real.log (2 * ω * r) := by rfl

end Papers.arxiv_2211_14113
