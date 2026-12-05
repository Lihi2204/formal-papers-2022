module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niall Bootland, Sahar Borzooei, Victorita Dolean, and Pierre-Henri Tournier, "Numerical assessment
of PML transmission conditions in a domain decomposition method for the Helmholtz equation",
arXiv:2211.06859, https://arxiv.org/abs/2211.06859 (LNCSE Vol. 149, Springer, pp. 445-453, 2024;
DOI 10.1007/978-3-031-50769-4_53). Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Helmholtz Equation, Sommerfeld Radiation Condition, and Impedance Boundary Condition

Continuous mathematical model from Section 2 of Bootland, Borzooei, Dolean, and Tournier,
*Numerical assessment of PML transmission conditions in a domain decomposition method for the
Helmholtz equation* (`arXiv:2211.06859`, `Final_edited.tex`):

1. **Wave dispersion parameters**: wavelength $\lambda = c / f$, wavenumber
   $k = 2 \pi / \lambda$, and angular frequency $\omega = 2 \pi f$, with the exact dispersion
   relations $k = \omega / c$ and $k c = \omega$.
2. **Helmholtz PDE operator**: $L_k u(x) = -(\Delta u(x) + k(x)^2 u(x))$ on
   `EuclideanSpace ℝ (Fin d)` ($d = 2, 3$ and general $d$), together with the ambient-$C^2$ strong
   solution predicate `SolvesHelmholtzOn`, plane-wave exact solutions
   $e^{\pm i k \langle \theta, x \rangle}$, and 3D spherical waves $e^{\pm i k \|x\|} / \|x\|$.
3. **Far-field Sommerfeld radiation conditions**: outgoing ($e^{-i \omega t}$ convention,
   $\partial_r u - i k u = o(r^{-(d-1)/2})$) and companion ($e^{+i \omega t}$ convention,
   $\partial_r u + i k u = o(r^{-(d-1)/2})$), guarded by $1 \le d$ and eventual differentiability
   at infinity, with joint Helmholtz + Sommerfeld verification on 3D spherical waves.
4. **Impedance (Robin) boundary conditions**: printed $+\,i k$ impedance operator
   $\partial_{\mathbf{n}} u + i k u = 0$ and matched $-\,i k$ outgoing impedance operator
   $\partial_{\mathbf{n}} u - i k u = 0$, guarded by boundary differentiability, with explicit
   plane-wave and 3D spherical-wave witnesses for both the sign mismatch and its consistent repairs.
5. **Continuous $L^2$ relative error** functional on measurable domains $\Omega \subseteq
   \mathbb{R}^d$ (with guarded definiteness, recovery, scale invariance, and plane-wave positivity)
   and the 2D/3D Gaussian point-source excitations.

## Main declarations

- **Wave dispersion**: `HelmholtzPML.wavelength`, `HelmholtzPML.wavenumber`,
  `HelmholtzPML.angularFreq`, `HelmholtzPML.wavenumber_eq_angularFreq_div`,
  `HelmholtzPML.wavenumber_mul_waveSpeed_eq_angularFreq`, `HelmholtzPML.waveParameters_pos`,
  `HelmholtzPML.meshSize`.
- **Helmholtz operator & PDE**: `HelmholtzPML.helmholtzOp`, `HelmholtzPML.SolvesHelmholtzOn`,
  `HelmholtzPML.solvesHelmholtzOn_iff`, `HelmholtzPML.planeWave`,
  `HelmholtzPML.helmholtzOp_planeWave`, `HelmholtzPML.solvesHelmholtzOn_planeWave`,
  `HelmholtzPML.sphericalWave3D`, `HelmholtzPML.helmholtzOp_sphericalWave3D`,
  `HelmholtzPML.solvesHelmholtzOn_sphericalWave3D`.
- **Sommerfeld radiation conditions**: `HelmholtzPML.radialDeriv`,
  `HelmholtzPML.sommerfeldResidual`, `HelmholtzPML.SatisfiesSommerfeldCondition`,
  `HelmholtzPML.satisfiesSommerfeldCondition_iff`, `HelmholtzPML.sommerfeldPlusResidual`,
  `HelmholtzPML.SatisfiesSommerfeldPlusCondition`,
  `HelmholtzPML.satisfiesSommerfeldPlusCondition_iff`,
  `HelmholtzPML.satisfiesSommerfeldCondition_sphericalWave3D_outgoing`,
  `HelmholtzPML.sphericalWave3D_outgoing_solvesHelmholtzOn_and_sommerfeld`,
  `HelmholtzPML.not_satisfiesSommerfeldCondition_sphericalWave3D_incoming`,
  `HelmholtzPML.satisfiesSommerfeldPlusCondition_sphericalWave3D_incoming`.
- **Impedance (Robin) BCs & sign repairs**: `HelmholtzPML.directionalDeriv`,
  `HelmholtzPML.impedanceResidual`, `HelmholtzPML.SatisfiesImpedanceBC`,
  `HelmholtzPML.satisfiesImpedanceBC_iff`, `HelmholtzPML.outgoingImpedanceResidual`,
  `HelmholtzPML.SatisfiesOutgoingImpedanceBC`, `HelmholtzPML.satisfiesOutgoingImpedanceBC_iff`,
  `HelmholtzPML.impedanceResidual_planeWave`,
  `HelmholtzPML.satisfiesImpedanceBC_planeWave_inward`,
  `HelmholtzPML.impedanceResidual_planeWave_outward_ne_zero`,
  `HelmholtzPML.impedanceResidual_sphericalWave3D_outgoing_ne_zero`,
  `HelmholtzPML.satisfiesOutgoingImpedanceBC_planeWave_outward`,
  `HelmholtzPML.norm_outgoingImpedanceResidual_sphericalWave3D_outgoing`.
- **Continuous $L^2$ relative error & Gaussian point sources**: `HelmholtzPML.l2NormOn`,
  `HelmholtzPML.l2NormOn_eq_zero_iff_ae_eq_zero`, `HelmholtzPML.l2NormOn_planeWave_pos`,
  `HelmholtzPML.l2RelativeErrorOn`, `HelmholtzPML.l2RelativeErrorOn_nonneg`,
  `HelmholtzPML.l2RelativeErrorOn_self`, `HelmholtzPML.l2RelativeErrorOn_eq_zero_iff`,
  `HelmholtzPML.l2RelativeErrorOn_const_mul`,
  `HelmholtzPML.l2NormOn_sub_eq_l2RelativeErrorOn_mul`,
  `HelmholtzPML.gaussianSource2D`, `HelmholtzPML.gaussianSource2D_pos`,
  `HelmholtzPML.gaussianSource2D_center`, `HelmholtzPML.gaussianSource2D_le_one`,
  `HelmholtzPML.gaussianSource3D`, `HelmholtzPML.gaussianSource3D_pos`,
  `HelmholtzPML.gaussianSource3D_center`, `HelmholtzPML.gaussianSource3D_le_one`.

## Source correspondence

- `Final_edited.tex`:
  - Section 2 (lines 164–182):
    - Eq. `(1)`: `Papers.arxiv_2211_06859.HelmholtzPML.helmholtzOp`,
      `Papers.arxiv_2211_06859.HelmholtzPML.SolvesHelmholtzOn`,
      `Papers.arxiv_2211_06859.HelmholtzPML.wavelength`,
      `Papers.arxiv_2211_06859.HelmholtzPML.wavenumber`,
      `Papers.arxiv_2211_06859.HelmholtzPML.angularFreq`.
    - Eq. `(2)`: `Papers.arxiv_2211_06859.HelmholtzPML.radialDeriv`,
      `Papers.arxiv_2211_06859.HelmholtzPML.sommerfeldResidual`,
      `Papers.arxiv_2211_06859.HelmholtzPML.SatisfiesSommerfeldCondition`.
    - Eq. `(3)`: `Papers.arxiv_2211_06859.HelmholtzPML.directionalDeriv`,
      `Papers.arxiv_2211_06859.HelmholtzPML.impedanceResidual`,
      `Papers.arxiv_2211_06859.HelmholtzPML.SatisfiesImpedanceBC`.
  - Section 2.1.1 (lines 213–216): `Papers.arxiv_2211_06859.HelmholtzPML.l2NormOn`,
    `Papers.arxiv_2211_06859.HelmholtzPML.l2RelativeErrorOn`.
  - Sections 3.1–3.2 (lines 281, 296, 350): `Papers.arxiv_2211_06859.HelmholtzPML.gaussianSource2D`,
    `Papers.arxiv_2211_06859.HelmholtzPML.gaussianSource3D`,
    `Papers.arxiv_2211_06859.HelmholtzPML.meshSize`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06859.HelmholtzPML

open Complex Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Wave Dispersion Parameters and Mesh Size -/

section WaveParameters

/-- Wavelength $\lambda = c / f$ for wave speed $c$ and frequency $f$. -/
noncomputable def wavelength (c f : ℝ) : ℝ := c / f

/-- Definitional expansion of `HelmholtzPML.wavelength`. -/
theorem wavelength_def (c f : ℝ) : wavelength c f = c / f := rfl

/-- Wavenumber $k = 2 \pi / \lambda$ for wavelength $\lambda$. -/
noncomputable def wavenumber (lam : ℝ) : ℝ := 2 * Real.pi / lam

/-- Definitional expansion of `HelmholtzPML.wavenumber`. -/
theorem wavenumber_def (lam : ℝ) : wavenumber lam = 2 * Real.pi / lam := rfl

/-- Angular frequency $\omega = 2 \pi f$ for frequency $f$. -/
noncomputable def angularFreq (f : ℝ) : ℝ := 2 * Real.pi * f

/-- Definitional expansion of `HelmholtzPML.angularFreq`. -/
theorem angularFreq_def (f : ℝ) : angularFreq f = 2 * Real.pi * f := rfl

/-- Mesh size $h = \lambda / n_\lambda$ for wavelength $\lambda$ and points per wavelength
$n_\lambda$. -/
noncomputable def meshSize (lam nLam : ℝ) : ℝ := lam / nLam

/-- Definitional expansion of `HelmholtzPML.meshSize`. -/
theorem meshSize_def (lam nLam : ℝ) : meshSize lam nLam = lam / nLam := rfl

/-- Exact dispersion relation $k = \omega / c$ whenever $c \ne 0$ and $f \ne 0$. -/
theorem wavenumber_eq_angularFreq_div {c f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) :
    wavenumber (wavelength c f) = angularFreq f / c := by
  rw [wavenumber_def, wavelength_def, angularFreq_def]
  field_simp [hc, hf]

/-- Exact dispersion product $k c = \omega$ whenever $c \ne 0$ and $f \ne 0$. -/
theorem wavenumber_mul_waveSpeed_eq_angularFreq {c f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) :
    wavenumber (wavelength c f) * c = angularFreq f := by
  rw [wavenumber_eq_angularFreq_div hc hf, div_mul_cancel₀ _ hc]

/-- Positivity of `wavelength`, `wavenumber`, and `angularFreq` for positive `c` and `f`. -/
theorem waveParameters_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) :
    0 < wavelength c f ∧ 0 < wavenumber (wavelength c f) ∧ 0 < angularFreq f := by
  have hlam : 0 < wavelength c f := div_pos hc hf
  have homega : 0 < angularFreq f := by
    rw [angularFreq_def]; exact mul_pos (mul_pos two_pos Real.pi_pos) hf
  have hk : 0 < wavenumber (wavelength c f) := by
    rw [wavenumber_eq_angularFreq_div hc.ne' hf.ne']; exact div_pos homega hc
  exact ⟨hlam, hk, homega⟩

end WaveParameters

/-! ### 2. Helmholtz Operator, Plane Waves, and 3D Spherical Waves -/

section HelmholtzPDE

variable {d : ℕ}

/-- The time-harmonic **Helmholtz operator**
$L_k u(x) = -(\Delta u(x) + k(x)^2 u(x))$ for $u : \mathbb{R}^d \to \mathbb{C}$ and spatially
varying real wavenumber $k : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def helmholtzOp (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -(laplacian u x + ((k x : ℂ) ^ 2) * u x)

/-- Definitional expansion of `HelmholtzPML.helmholtzOp`. -/
theorem helmholtzOp_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp k u x = -(laplacian u x + ((k x : ℂ) ^ 2) * u x) := rfl

/-- Strong Helmholtz equation $-(\Delta + k(x)^2) u(x) = g(x)$ on $\Omega \subseteq \mathbb{R}^d$
for a complex scalar field $u$ that is ambiently $C^2$ at every point of $\Omega$. -/
def SolvesHelmholtzOn (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (g u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ ∀ x ∈ Ω, helmholtzOp k u x = g x

/-- Definitional expansion of `HelmholtzPML.SolvesHelmholtzOn`. -/
theorem solvesHelmholtzOn_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (g u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHelmholtzOn Ω k g u ↔
      (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ ∀ x ∈ Ω, helmholtzOp k u x = g x := Iff.rfl

/-- Characterization of `HelmholtzPML.SolvesHelmholtzOn`. -/
@[simp, grind =]
theorem solvesHelmholtzOn_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (g u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHelmholtzOn Ω k g u ↔
      (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ ∀ x ∈ Ω, helmholtzOp k u x = g x := Iff.rfl

/-- Complex plane wave $u(x) = \exp(i k \langle \theta, x \rangle)$ on $\mathbb{R}^d$ with
wavenumber $k \in \mathbb{R}$ and propagation vector $\theta \in \mathbb{R}^d$. -/
noncomputable def planeWave (k : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((⟪θ, x⟫_ℝ : ℝ) : ℂ))

/-- Definitional expansion of `HelmholtzPML.planeWave`. -/
theorem planeWave_def (k : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    planeWave k θ x = Complex.exp (Complex.I * (k : ℂ) * ((⟪θ, x⟫_ℝ : ℝ) : ℂ)) := rfl

/-- Unit modulus of a real-wavenumber plane wave: `‖planeWave k θ x‖ = 1`. -/
@[simp, grind =]
theorem norm_planeWave (k : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    ‖planeWave k θ x‖ = 1 := by
  rw [planeWave_def, show Complex.I * (k : ℂ) * ((⟪θ, x⟫_ℝ : ℝ) : ℂ) =
      (((k * ⟪θ, x⟫_ℝ : ℝ) : ℂ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (k * ⟪θ, x⟫_ℝ)

/-- Fréchet derivative of `planeWave k θ` at `x` along direction `v`:
`D(planeWave k θ)(x)(v) = i k ⟪θ, v⟫ planeWave k θ x`. -/
theorem hasFDerivAt_planeWave (k : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (planeWave k θ)
      ((Complex.I * (k : ℂ) * planeWave k θ x) •
        (Complex.ofRealCLM.comp (innerSL ℝ θ))) x := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.I * (k : ℂ) * ((⟪θ, y⟫_ℝ : ℝ) : ℂ))
      ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ))) x := by
    have h1 : HasFDerivAt (fun y ↦ ⟪θ, y⟫_ℝ) (innerSL ℝ θ) x := (innerSL ℝ θ).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ ((⟪θ, y⟫_ℝ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ θ)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    exact h2.const_mul (Complex.I * (k : ℂ))
  have hexp : HasFDerivAt (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * ((⟪θ, y⟫_ℝ : ℝ) : ℂ)))
      ((Complex.exp (Complex.I * (k : ℂ) * ((⟪θ, x⟫_ℝ : ℝ) : ℂ))) •
        ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ)))) x :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt x hlin
  convert hexp using 1
  · funext y; rfl
  · rw [smul_smul, planeWave_def, mul_comm]

/-- Smoothness (`C^∞`) of `planeWave k θ` on $\mathbb{R}^d$. -/
theorem contDiff_planeWave (k : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (planeWave k θ) := by
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, x⟫_ℝ) :=
    (innerSL ℝ θ).contDiff
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ((⟪θ, x⟫_ℝ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h1
  have h3 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.I * (k : ℂ) * ((⟪θ, x⟫_ℝ : ℝ) : ℂ)) :=
    contDiff_const.mul h2
  exact Complex.contDiff_exp.comp h3

/-- Laplacian of a plane wave: $\Delta (e^{i k \langle \theta, x \rangle}) =
- k^2 \|\theta\|^2 e^{i k \langle \theta, x \rangle}$. -/
theorem laplacian_planeWave (k : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    laplacian (planeWave k θ) x =
      -((k : ℂ) ^ 2) * ((‖θ‖ ^ 2 : ℝ) : ℂ) * planeWave k θ x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (planeWave k θ)) x :=
    ((contDiff_planeWave k θ).contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt
      (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf_diff]
  have hf1 : ∀ y, fderiv ℝ (planeWave k θ) y =
      (Complex.I * (k : ℂ) * planeWave k θ y) •
        (Complex.ofRealCLM.comp (innerSL ℝ θ)) := fun y ↦
    (hasFDerivAt_planeWave k θ y).fderiv
  have hf2 : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (planeWave k θ) y (b i)) x (b i) =
        -((k : ℂ) ^ 2) * ((θ i : ℝ) : ℂ) ^ 2 * planeWave k θ x := by
    intro i
    have hinner : ⟪θ, b i⟫_ℝ = θ i := by
      simp [b, PiLp.inner_apply, EuclideanSpace.basisFun_apply]
    have hfun : (fun y ↦ fderiv ℝ (planeWave k θ) y (b i)) =
        (fun y ↦ (Complex.I * (k : ℂ) * ((θ i : ℝ) : ℂ)) * planeWave k θ y) := by
      funext y
      rw [hf1 y]
      simp [hinner]
      ring
    rw [hfun]
    have hd : HasFDerivAt (fun y ↦ (Complex.I * (k : ℂ) * ((θ i : ℝ) : ℂ)) * planeWave k θ y)
        ((Complex.I * (k : ℂ) * ((θ i : ℝ) : ℂ)) •
          ((Complex.I * (k : ℂ) * planeWave k θ x) •
            (Complex.ofRealCLM.comp (innerSL ℝ θ)))) x :=
      (hasFDerivAt_planeWave k θ x).const_mul _
    rw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, hinner, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      Complex.I * (k : ℂ) * (θ i : ℂ) *
          (Complex.I * (k : ℂ) * planeWave k θ x * (θ i : ℂ))
          = (Complex.I * Complex.I) * ((k : ℂ) ^ 2) * ((θ i : ℂ) ^ 2) * planeWave k θ x := by
            ring
      _ = -((k : ℂ) ^ 2) * ((θ i : ℂ) ^ 2) * planeWave k θ x := by rw [hI2]; ring
  simp_rw [hf2]
  have hnorm_sq : ((‖θ‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin d, ((θ i : ℝ) : ℂ) ^ 2 := by
    have hreal : ‖θ‖ ^ 2 = ∑ i : Fin d, (θ i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    rw [hreal]
    push_cast
    rfl
  rw [hnorm_sq, Finset.mul_sum, Finset.sum_mul]

/-- Exact Helmholtz operator action on a plane wave:
$-(\Delta + k^2) e^{i k \langle \theta, x \rangle} = k^2 (\|\theta\|^2 - 1)
e^{i k \langle \theta, x \rangle}$. -/
theorem helmholtzOp_planeWave (k : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp (fun _ ↦ k) (planeWave k θ) x =
      ((k : ℂ) ^ 2) * (((‖θ‖ ^ 2 : ℝ) : ℂ) - 1) * planeWave k θ x := by
  rw [helmholtzOp_def, laplacian_planeWave]
  ring

/-- Any unit-direction plane wave ($\|\theta\| = 1$) solves the homogeneous Helmholtz equation
$-(\Delta + k^2) u = 0$ on every set $\Omega \subseteq \mathbb{R}^d$. -/
theorem solvesHelmholtzOn_planeWave (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℝ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) :
    SolvesHelmholtzOn Ω (fun _ ↦ k) 0 (planeWave k θ) := by
  refine ⟨fun x _ ↦ (contDiff_planeWave k θ).contDiffAt.of_le (by simp), fun x _ ↦ ?_⟩
  rw [helmholtzOp_planeWave, hθ]
  simp

/-- 3D spherical wave $u_{\sigma}(x) = e^{i \sigma k \|x\|} / \|x\|$ on $\mathbb{R}^3$,
parameterized by a sign $\sigma \in \mathbb{R}$ ($\sigma = 1$ outgoing, $\sigma = -1$ incoming).
-/
noncomputable def sphericalWave3D (σ k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((σ * k * ‖x‖ : ℝ) : ℂ)) / ((‖x‖ : ℝ) : ℂ)

/-- Definitional expansion of `HelmholtzPML.sphericalWave3D`. -/
theorem sphericalWave3D_def (σ k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalWave3D σ k x =
      Complex.exp (Complex.I * ((σ * k * ‖x‖ : ℝ) : ℂ)) / ((‖x‖ : ℝ) : ℂ) := rfl

private noncomputable def radialSphereProfile (σ k : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((σ * k * Real.sqrt s : ℝ) : ℂ)) / ((Real.sqrt s : ℝ) : ℂ)

private lemma sphericalWave3D_eq_radialSphereProfile (σ k : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalWave3D σ k x = radialSphereProfile σ k (‖x‖ ^ 2) := by
  rw [sphericalWave3D_def, radialSphereProfile, Real.sqrt_sq (norm_nonneg x)]

private lemma contDiffAt_radialSphereProfile (σ k : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (radialSphereProfile σ k) s := by
  have hsqrt_cd : ContDiffOn ℝ 2 Real.sqrt (Set.Ioi (0 : ℝ)) := fun t ht ↦
    (Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt
  have hsqrtC_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ ((Real.sqrt t : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsqrt_cd
  have harg_cd : ContDiffOn ℝ 2
      (fun t : ℝ ↦ Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
    have h := (contDiffOn_const (c := Complex.I * ((σ * k : ℝ) : ℂ))).mul hsqrtC_cd
    exact h.congr fun t _ ↦ by push_cast; ring
  have hexp_cd : ContDiffOn ℝ 2
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)))
      (Set.Ioi (0 : ℝ)) := harg_cd.cexp
  have hinv_real : ContDiffOn ℝ 2 (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Set.Ioi (0 : ℝ)) :=
    hsqrt_cd.inv fun t ht ↦ (Real.sqrt_pos.mpr ht).ne'
  have hinvC : ContDiffOn ℝ 2 (fun t : ℝ ↦ (((Real.sqrt t)⁻¹ : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hinv_real
  have hdiv_cd : ContDiffOn ℝ 2 (radialSphereProfile σ k) (Set.Ioi (0 : ℝ)) :=
    (hexp_cd.mul hinvC).congr fun t _ ↦ by simp [radialSphereProfile, div_eq_mul_inv]
  exact hdiv_cd.contDiffAt (isOpen_Ioi.mem_nhds hs)

/-- Ambient $C^2$ regularity of `sphericalWave3D σ k` at every nonzero point $x \in \mathbb{R}^3$.
-/
theorem contDiffAt_sphericalWave3D (σ k : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (sphericalWave3D σ k) x := by
  have hs_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hfun : sphericalWave3D σ k = fun y ↦ radialSphereProfile σ k (‖y‖ ^ 2) := by
    funext y; exact sphericalWave3D_eq_radialSphereProfile σ k y
  rw [hfun]
  exact (contDiffAt_radialSphereProfile σ k hs_pos).comp x (contDiff_norm_sq ℝ).contDiffAt

private lemma hasDerivAt_radialSphereProfile (σ k : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (radialSphereProfile σ k)
      ((Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) - 1) *
        Complex.exp (Complex.I * ((σ * k * Real.sqrt s : ℝ) : ℂ)) /
        (2 * (((Real.sqrt s : ℝ) : ℂ) ^ 3))) s := by
  set r : ℝ := Real.sqrt s
  set E : ℂ := Complex.exp (Complex.I * ((σ * k * r : ℝ) : ℂ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_cne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * r)) s := by
    simpa [r] using Real.hasDerivAt_sqrt hs.ne'
  have hsqrtC : HasDerivAt (fun t : ℝ ↦ ((Real.sqrt t : ℝ) : ℂ)) (((1 / (2 * r) : ℝ) : ℂ)) s :=
    hsqrt.ofReal_comp
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ))
      (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))) s := by
    have hmul : HasDerivAt (fun t : ℝ ↦ ((σ * k : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ))
        (((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))) s := hsqrtC.const_mul _
    convert hmul.const_mul Complex.I using 1
    · funext t; push_cast; ring
    · ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)))
      (E * (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ)))) s :=
    harg.cexp
  have hdiv : HasDerivAt (radialSphereProfile σ k)
      ((E * (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))) * (r : ℂ) -
        E * (((1 / (2 * r) : ℝ) : ℂ))) / ((r : ℂ) ^ 2)) s := by
    exact hexp.fun_div hsqrtC hr_cne
  convert hdiv using 1
  push_cast
  field_simp [hr_cne]

private lemma hasDerivAt_radialSphereProfile_deriv (σ k : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun t : ℝ ↦ (Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) - 1) *
        Complex.exp (Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)) /
        (2 * (((Real.sqrt t : ℝ) : ℂ) ^ 3)))
      ((-( ((σ * k : ℝ) : ℂ) ^ 2 * ((Real.sqrt s : ℝ) : ℂ) ^ 2) -
          3 * Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) + 3) *
        Complex.exp (Complex.I * ((σ * k * Real.sqrt s : ℝ) : ℂ)) /
        (4 * (((Real.sqrt s : ℝ) : ℂ) ^ 5))) s := by
  set r : ℝ := Real.sqrt s
  set E : ℂ := Complex.exp (Complex.I * ((σ * k * r : ℝ) : ℂ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_cne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * r)) s := by
    simpa [r] using Real.hasDerivAt_sqrt hs.ne'
  have hsqrtC : HasDerivAt (fun t : ℝ ↦ ((Real.sqrt t : ℝ) : ℂ)) (((1 / (2 * r) : ℝ) : ℂ)) s :=
    hsqrt.ofReal_comp
  have hfac1 : HasDerivAt
      (fun t : ℝ ↦ Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) - 1)
      (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))) s := by
    simpa using (hsqrtC.const_mul (Complex.I * ((σ * k : ℝ) : ℂ))).sub_const 1
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ))
      (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))) s := by
    have hmul : HasDerivAt (fun t : ℝ ↦ ((σ * k : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ))
        (((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))) s := hsqrtC.const_mul _
    convert hmul.const_mul Complex.I using 1
    · funext t; push_cast; ring
    · ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)))
      (E * (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ)))) s :=
    harg.cexp
  have hnum := hfac1.fun_mul hexp
  have hpow : HasDerivAt (fun t : ℝ ↦ (((Real.sqrt t : ℝ) : ℂ) ^ 3))
      (3 * ((r : ℂ) ^ 2) * (((1 / (2 * r) : ℝ) : ℂ))) s := by
    simpa [r] using hsqrtC.fun_pow 3
  have hden : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) * (((Real.sqrt t : ℝ) : ℂ) ^ 3))
      (2 * (3 * ((r : ℂ) ^ 2) * (((1 / (2 * r) : ℝ) : ℂ)))) s :=
    hpow.const_mul 2
  have hden_ne : (2 : ℂ) * ((r : ℂ) ^ 3) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 3 hr_cne)
  have hdiv := hnum.fun_div hden hden_ne
  convert hdiv using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  change (-( ((σ * k : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2) -
      3 * Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) + 3) * E / (4 * ((r : ℂ) ^ 5)) =
    ((Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ)) * E +
        (Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) - 1) *
          (E * (Complex.I * ((σ * k : ℝ) : ℂ) * (((1 / (2 * r) : ℝ) : ℂ))))) *
        (2 * (r : ℂ) ^ 3) -
      (Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) - 1) * E *
        (2 * (3 * (r : ℂ) ^ 2 * (((1 / (2 * r) : ℝ) : ℂ))))) /
      ((2 * (r : ℂ) ^ 3) ^ 2)
  push_cast
  field_simp [hr_cne]
  linear_combination -(4 * (r : ℂ) ^ 2 * (σ : ℂ) ^ 2 * (k : ℂ) ^ 2 * E) * hI2

private lemma hasFDerivAt_comp_real {g : ℝ → ℂ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g' : ℂ} {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : HasDerivAt g g' (f x)) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ g (f y)) (g' • (Complex.ofRealCLM.comp f')) x := by
  have hfg : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') (f x) :=
    hg.hasFDerivAt
  have hcomp := hfg.comp x hf
  have hlin : g' • (Complex.ofRealCLM.comp f') =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp f' := by
    ext v
    simp [Complex.real_smul, mul_comm]
  rw [hlin]
  exact hcomp

private lemma laplacian_radial_comp_norm_sq_complex {ρ : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2)) :
    laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖y‖ ^ 2)) x =
      ((4 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv (deriv ρ) (‖x‖ ^ 2) +
        (6 : ℂ) * deriv ρ (‖x‖ ^ 2) := by
  have hρ_nhd : ∀ᶠ s in 𝓝 (‖x‖ ^ 2), ContDiffAt ℝ 2 ρ s := hρ.eventually (by simp)
  have hnorm_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) :=
    continuous_norm.pow 2
  have hρ_pull : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ρ (‖y‖ ^ 2) :=
    hnorm_cont.continuousAt.tendsto.eventually hρ_nhd
  have hfst : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖y‖ ^ 2)) =ᶠ[𝓝 x]
      fun y ↦ deriv ρ (‖y‖ ^ 2) • (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ y)) := by
    filter_upwards [hρ_pull] with y hy
    have hd1 : HasDerivAt ρ (deriv ρ (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
      (hy.differentiableAt (by simp)).hasDerivAt
    have hns : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ y) y := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    exact (hasFDerivAt_comp_real hd1 hns).fderiv
  have hρ' : DifferentiableAt ℝ (deriv ρ) (‖x‖ ^ 2) := by
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ ρ) (‖x‖ ^ 2) := hρ.fderiv_right (m := 1) (by norm_num)
    have hderiv_eq : deriv ρ = fun s ↦ fderiv ℝ ρ s 1 := funext fun _ ↦ rfl
    rw [hderiv_eq]
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp _ hdf).differentiableAt
      (by simp)
  have hns_x : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hcd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ deriv ρ (‖y‖ ^ 2))
      (deriv (deriv ρ) (‖x‖ ^ 2) • (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ x))) x :=
    hasFDerivAt_comp_real hρ'.hasDerivAt hns_x
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ℂ Complex.ofRealCLM).comp
      ((2 : ℝ) • innerSL ℝ)
  have hL_apply : ∀ y v, L y v = (((2 * ⟪y, v⟫_ℝ : ℝ)) : ℂ) := fun y v ↦ by
    simp [L]
  have hfst_L : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖y‖ ^ 2)) =ᶠ[𝓝 x]
      fun y ↦ deriv ρ (‖y‖ ^ 2) • L y := by
    filter_upwards [hfst] with y hy
    rw [hy]
    ext v
    simp [L, Complex.real_smul, smul_eq_mul]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdf_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖y‖ ^ 2))) x := by
    have hsmul : DifferentiableAt ℝ (fun y ↦ deriv ρ (‖y‖ ^ 2) • L y) x :=
      hcd.differentiableAt.smul L.differentiableAt
    exact hsmul.congr_of_eventuallyEq hfst_L
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf_diff]
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ρ (‖z‖ ^ 2)) y (b i)) x (b i) =
        ((4 * (x i) ^ 2 : ℝ) : ℂ) * deriv (deriv ρ) (‖x‖ ^ 2) +
          (2 : ℂ) * deriv ρ (‖x‖ ^ 2) := by
    intro i
    have heval_eq : (fun y ↦ fderiv ℝ (fun z ↦ ρ (‖z‖ ^ 2)) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ deriv ρ (‖y‖ ^ 2) * L y (b i) := by
      filter_upwards [hfst_L] with y hy
      rw [hy]
      simp [smul_eq_mul]
    have hLi : HasFDerivAt (fun y ↦ L y (b i))
        ((ContinuousLinearMap.apply ℝ ℂ (b i)).comp L) x :=
      ((ContinuousLinearMap.apply ℝ ℂ (b i)).comp L).hasFDerivAt
    have hmul := hcd.fun_mul hLi
    rw [heval_eq.fderiv_eq, hmul.fderiv]
    have hinner_x : ⟪x, b i⟫_ℝ = x i := by
      simp [b, PiLp.inner_apply, EuclideanSpace.basisFun_apply]
    have hinner_b : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
      hL_apply, hinner_x, hinner_b, smul_eq_mul]
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_three]
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  rw [hnorm_sq]
  push_cast
  ring

/-- On $\mathbb{R}^3 \setminus \{0\}$, the spherical wave $e^{i \sigma k \|x\|} / \|x\|$ satisfies
the homogeneous Helmholtz equation $-(\Delta + k^2) u = 0$ whenever $\sigma^2 = 1$. -/
theorem helmholtzOp_sphericalWave3D {σ k : ℝ} (hσ : σ ^ 2 = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    helmholtzOp (fun _ ↦ k) (sphericalWave3D σ k) x = 0 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  set r : ℝ := ‖x‖
  set E : ℂ := Complex.exp (Complex.I * ((σ * k * r : ℝ) : ℂ))
  have hd1_nhd : ∀ᶠ t in 𝓝 (‖x‖ ^ 2),
      deriv (radialSphereProfile σ k) t =
        (Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) - 1) *
          Complex.exp (Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)) /
          (2 * (((Real.sqrt t : ℝ) : ℂ) ^ 3)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with t ht
    exact (hasDerivAt_radialSphereProfile σ k ht).deriv
  have hd1 : HasDerivAt (radialSphereProfile σ k)
      ((Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) - 1) * E / (2 * ((r : ℂ) ^ 3))) (‖x‖ ^ 2) := by
    simpa [r, E, Real.sqrt_sq (norm_nonneg x)] using hasDerivAt_radialSphereProfile σ k hs_pos
  have hd2 : HasDerivAt (deriv (radialSphereProfile σ k))
      ((-( ((σ * k : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2) -
          3 * Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) + 3) * E / (4 * ((r : ℂ) ^ 5)))
      (‖x‖ ^ 2) := by
    have h0 : HasDerivAt (fun t ↦ (Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) - 1) *
        Complex.exp (Complex.I * ((σ * k * Real.sqrt t : ℝ) : ℂ)) /
        (2 * (((Real.sqrt t : ℝ) : ℂ) ^ 3)))
        ((-( ((σ * k : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2) -
          3 * Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) + 3) * E / (4 * ((r : ℂ) ^ 5)))
        (‖x‖ ^ 2) := by
      simpa [r, E, Real.sqrt_sq (norm_nonneg x)] using
        hasDerivAt_radialSphereProfile_deriv σ k hs_pos
    exact h0.congr_of_eventuallyEq hd1_nhd
  have hcont2 : ContDiffAt ℝ 2 (radialSphereProfile σ k) (‖x‖ ^ 2) :=
    contDiffAt_radialSphereProfile σ k hs_pos
  have hlap : laplacian (sphericalWave3D σ k) x =
      ((4 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv (deriv (radialSphereProfile σ k)) (‖x‖ ^ 2) +
        (6 : ℂ) * deriv (radialSphereProfile σ k) (‖x‖ ^ 2) := by
    have hfun : sphericalWave3D σ k = fun y ↦ radialSphereProfile σ k (‖y‖ ^ 2) := by
      funext y; exact sphericalWave3D_eq_radialSphereProfile σ k y
    rw [hfun]
    exact laplacian_radial_comp_norm_sq_complex hcont2
  rw [helmholtzOp_def, hlap, hd1.deriv, hd2.deriv, sphericalWave3D_def]
  change -(((4 * r ^ 2 : ℝ) : ℂ) *
      ((-( ((σ * k : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2) -
          3 * Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) + 3) * E / (4 * ((r : ℂ) ^ 5))) +
      (6 : ℂ) * ((Complex.I * ((σ * k : ℝ) : ℂ) * (r : ℂ) - 1) * E / (2 * ((r : ℂ) ^ 3))) +
      ((k : ℂ) ^ 2) * (E / (r : ℂ))) = 0
  have hσC : ((σ : ℂ) ^ 2) = 1 := by exact_mod_cast hσ
  push_cast
  field_simp [hr_ne]
  linear_combination (2 * (r : ℂ) ^ 2 * (k : ℂ) ^ 2 * E) * hσC

/-- The 3D spherical wave $u_\sigma(x) = e^{i \sigma k \|x\|} / \|x\|$ solves the strong
homogeneous Helmholtz equation on $\mathbb{R}^3 \setminus \{0\}$ whenever $\sigma^2 = 1$. -/
theorem solvesHelmholtzOn_sphericalWave3D {σ k : ℝ} (hσ : σ ^ 2 = 1) :
    SolvesHelmholtzOn ({0}ᶜ) (fun _ ↦ k) 0 (sphericalWave3D σ k) :=
  ⟨fun _ hx ↦ contDiffAt_sphericalWave3D σ k hx,
   fun _ hx ↦ helmholtzOp_sphericalWave3D hσ hx⟩

end HelmholtzPDE

/-! ### 3. Far-Field Sommerfeld Radiation Conditions -/

section Sommerfeld

variable {d : ℕ}

/-- Radial derivative $\partial u / \partial \|x\| = D u(x)(x / \|x\|)$ along the outward unit
radial direction $x / \|x\|$. -/
noncomputable def radialDeriv (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x)

/-- Definitional expansion of `HelmholtzPML.radialDeriv`. -/
theorem radialDeriv_def (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    radialDeriv u x = fderiv ℝ u x ((‖x‖⁻¹ : ℝ) • x) := rfl

/-- Scaled outgoing Sommerfeld radiation residual
$\|x\|^{(d - 1) / 2} (\partial u / \partial \|x\| - i k u(x))$. -/
noncomputable def sommerfeldResidual (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((‖x‖ ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) * (radialDeriv u x - Complex.I * (k : ℂ) * u x)

/-- Definitional expansion of `HelmholtzPML.sommerfeldResidual`. -/
theorem sommerfeldResidual_def (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sommerfeldResidual k u x =
      ((‖x‖ ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (radialDeriv u x - Complex.I * (k : ℂ) * u x) := rfl

/-- The **far-field Sommerfeld radiation condition** ($e^{-i \omega t}$ convention):
$1 \le d$, $u$ is eventually differentiable as $\|x\| \to \infty$, and
$\lim_{\|x\| \to \infty} \|x\|^{(d - 1)/2} (\partial u / \partial \|x\| - i k u(x)) = 0$. -/
def SatisfiesSommerfeldCondition (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  1 ≤ d ∧
    (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
    Tendsto (sommerfeldResidual k u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)

/-- Definitional expansion of `HelmholtzPML.SatisfiesSommerfeldCondition`. -/
theorem satisfiesSommerfeldCondition_def (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeldCondition k u ↔
      1 ≤ d ∧
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
        Tendsto (sommerfeldResidual k u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := Iff.rfl

/-- Characterization of `HelmholtzPML.SatisfiesSommerfeldCondition`. -/
@[simp, grind =]
theorem satisfiesSommerfeldCondition_iff (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeldCondition k u ↔
      1 ≤ d ∧
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
        Tendsto (sommerfeldResidual k u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := Iff.rfl

/-- Companion Sommerfeld radiation residual ($e^{+i \omega t}$ convention):
$\|x\|^{(d - 1) / 2} (\partial u / \partial \|x\| + i k u(x))$. -/
noncomputable def sommerfeldPlusResidual (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((‖x‖ ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) * (radialDeriv u x + Complex.I * (k : ℂ) * u x)

/-- Definitional expansion of `HelmholtzPML.sommerfeldPlusResidual`. -/
theorem sommerfeldPlusResidual_def (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sommerfeldPlusResidual k u x =
      ((‖x‖ ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (radialDeriv u x + Complex.I * (k : ℂ) * u x) := rfl

/-- Companion **far-field Sommerfeld radiation condition** ($e^{+i \omega t}$ convention):
$1 \le d$, $u$ is eventually differentiable as $\|x\| \to \infty$, and
$\lim_{\|x\| \to \infty} \|x\|^{(d - 1)/2} (\partial u / \partial \|x\| + i k u(x)) = 0$. -/
def SatisfiesSommerfeldPlusCondition (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  1 ≤ d ∧
    (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
    Tendsto (sommerfeldPlusResidual k u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)

/-- Definitional expansion of `HelmholtzPML.SatisfiesSommerfeldPlusCondition`. -/
theorem satisfiesSommerfeldPlusCondition_def (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeldPlusCondition k u ↔
      1 ≤ d ∧
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
        Tendsto (sommerfeldPlusResidual k u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
  Iff.rfl

/-- Characterization of `HelmholtzPML.SatisfiesSommerfeldPlusCondition`. -/
@[simp, grind =]
theorem satisfiesSommerfeldPlusCondition_iff (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeldPlusCondition k u ↔
      1 ≤ d ∧
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
        Tendsto (sommerfeldPlusResidual k u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
  Iff.rfl

/-- Exact radial derivative of the 3D spherical wave $u_\sigma(x) = e^{i \sigma k \|x\|} / \|x\|$
for $x \ne 0$: $\partial_r u_\sigma = (i \sigma k - 1 / \|x\|) u_\sigma(x)$. -/
theorem radialDeriv_sphericalWave3D (σ k : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    radialDeriv (sphericalWave3D σ k) x =
      (Complex.I * ((σ * k : ℝ) : ℂ) - ((‖x‖ : ℂ))⁻¹) * sphericalWave3D σ k x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hd_norm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd_prof := hasDerivAt_radialSphereProfile σ k hs_pos
  have hcomp : HasFDerivAt (sphericalWave3D σ k)
      (((Complex.I * ((σ * k : ℝ) : ℂ) * ((Real.sqrt (‖x‖ ^ 2) : ℝ) : ℂ) - 1) *
          Complex.exp (Complex.I * ((σ * k * Real.sqrt (‖x‖ ^ 2) : ℝ) : ℂ)) /
          (2 * (((Real.sqrt (‖x‖ ^ 2) : ℝ) : ℂ) ^ 3))) •
        (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ x))) x := by
    have hfun : sphericalWave3D σ k = fun y ↦ radialSphereProfile σ k (‖y‖ ^ 2) := by
      funext y; exact sphericalWave3D_eq_radialSphereProfile σ k y
    rw [hfun]
    exact hasFDerivAt_comp_real hd_prof hd_norm_sq
  rw [radialDeriv_def, hcomp.fderiv, sphericalWave3D_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, map_smul, smul_eq_mul,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x), Complex.real_smul]
  push_cast
  field_simp [hr_ne]

/-- The **outgoing** 3D spherical wave $u(x) = e^{i k \|x\|} / \|x\|$ satisfies the
$-\,i k$ Sommerfeld radiation condition for every wavenumber $k \in \mathbb{R}$. -/
theorem satisfiesSommerfeldCondition_sphericalWave3D_outgoing (k : ℝ) :
    SatisfiesSommerfeldCondition k (sphericalWave3D 1 k) := by
  have hnorm_tendsto : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) atTop := tendsto_norm_cocompact_atTop
  have hdiff : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)),
      DifferentiableAt ℝ (sphericalWave3D 1 k) x := by
    filter_upwards [hnorm_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with x hxpos
    exact (contDiffAt_sphericalWave3D 1 k (norm_pos_iff.mp hxpos)).differentiableAt (by simp)
  refine ⟨by omega, hdiff, ?_⟩
  have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm_tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hnorm_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    hinv.eventually (Metric.ball_mem_nhds 0 hε)] with x hxpos hxball
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  rw [dist_zero_right, sommerfeldResidual_def, radialDeriv_sphericalWave3D 1 k hxne,
    sphericalWave3D_def]
  have hexp_pow : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp_pow, Real.rpow_one]
  have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hsimp :
      (‖x‖ : ℂ) *
        ((Complex.I * ((1 * k : ℝ) : ℂ) - ((‖x‖ : ℂ))⁻¹) *
            (Complex.exp (Complex.I * ((1 * k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ)) -
          Complex.I * (k : ℂ) *
            (Complex.exp (Complex.I * ((1 * k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ))) =
        -(Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ)) := by
    push_cast
    field_simp [hr_ne]
    ring
  rw [hsimp, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
    show Complex.I * ((k * ‖x‖ : ℝ) : ℂ) = (((k * ‖x‖ : ℝ) : ℂ)) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_div]
  simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)]
    using hxball

/-- **Joint exterior Helmholtz + Sommerfeld witness**: for every wavenumber $k \in \mathbb{R}$,
the 3D outgoing spherical wave $e^{i k \|x\|} / \|x\|$ simultaneously solves the strong
homogeneous Helmholtz equation on $\mathbb{R}^3 \setminus \{0\}$ and satisfies the far-field
Sommerfeld radiation condition. -/
theorem sphericalWave3D_outgoing_solvesHelmholtzOn_and_sommerfeld (k : ℝ) :
    SolvesHelmholtzOn ({0}ᶜ) (fun _ ↦ k) 0 (sphericalWave3D 1 k) ∧
      SatisfiesSommerfeldCondition k (sphericalWave3D 1 k) :=
  ⟨solvesHelmholtzOn_sphericalWave3D (by norm_num),
   satisfiesSommerfeldCondition_sphericalWave3D_outgoing k⟩

/-- The 3D spherical wave $u(x) = e^{-i k \|x\|} / \|x\|$ does **not** satisfy the $-\,i k$
Sommerfeld radiation condition whenever $k \ne 0$. -/
theorem not_satisfiesSommerfeldCondition_sphericalWave3D_incoming {k : ℝ} (hk : k ≠ 0) :
    ¬ SatisfiesSommerfeldCondition k (sphericalWave3D (-1) k) := by
  intro h
  have htend := h.2.2
  rw [Metric.tendsto_nhds] at htend
  have hnorm_tendsto : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) atTop := tendsto_norm_cocompact_atTop
  have hε : 0 < |k| := abs_pos.mpr hk
  have hev := (htend |k| hε).and (hnorm_tendsto.eventually (eventually_gt_atTop (|k|⁻¹)))
  rcases hev.exists with ⟨x, hxlt, hxbig⟩
  have hxpos : 0 < ‖x‖ := lt_trans (inv_pos.mpr hε) hxbig
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  rw [dist_zero_right, sommerfeldResidual_def, radialDeriv_sphericalWave3D (-1) k hxne,
    sphericalWave3D_def] at hxlt
  have hexp_pow : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp_pow, Real.rpow_one] at hxlt
  have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hsimp :
      (‖x‖ : ℂ) *
        ((Complex.I * ((-1 * k : ℝ) : ℂ) - ((‖x‖ : ℂ))⁻¹) *
            (Complex.exp (Complex.I * ((-1 * k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ)) -
          Complex.I * (k : ℂ) *
            (Complex.exp (Complex.I * ((-1 * k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ))) =
        (-2 * Complex.I * (k : ℂ) - ((‖x‖ : ℂ))⁻¹) *
          Complex.exp (Complex.I * ((-k * ‖x‖ : ℝ) : ℂ)) := by
    push_cast
    field_simp [hr_ne]
    ring
  rw [hsimp, norm_mul,
    show Complex.I * ((-k * ‖x‖ : ℝ) : ℂ) = (((-k * ‖x‖ : ℝ) : ℂ)) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hxlt
  have hge : 2 * |k| - ‖x‖⁻¹ ≤ ‖-2 * Complex.I * (k : ℂ) - ((‖x‖ : ℂ))⁻¹‖ := by
    have htri := norm_sub_norm_le (-2 * Complex.I * (k : ℂ)) (((‖x‖ : ℂ))⁻¹)
    have h1 : ‖-2 * Complex.I * (k : ℂ)‖ = 2 * |k| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖((‖x‖ : ℂ))⁻¹‖ = ‖x‖⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le]
    linarith
  have hinv_lt : ‖x‖⁻¹ < |k| := by
    rw [inv_lt_comm₀ hxpos hε]; exact hxbig
  linarith

/-- Under the $e^{+i \omega t}$ sign convention, the 3D wave $u(x) = e^{-i k \|x\|} / \|x\|$
satisfies both the homogeneous Helmholtz equation on $\mathbb{R}^3 \setminus \{0\}$ and the
companion $+\,i k$ Sommerfeld radiation condition. -/
theorem satisfiesSommerfeldPlusCondition_sphericalWave3D_incoming (k : ℝ) :
    SolvesHelmholtzOn ({0}ᶜ) (fun _ ↦ k) 0 (sphericalWave3D (-1) k) ∧
      SatisfiesSommerfeldPlusCondition k (sphericalWave3D (-1) k) := by
  refine ⟨solvesHelmholtzOn_sphericalWave3D (by norm_num), ?_⟩
  have hnorm_tendsto : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) atTop := tendsto_norm_cocompact_atTop
  have hdiff : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)),
      DifferentiableAt ℝ (sphericalWave3D (-1) k) x := by
    filter_upwards [hnorm_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with x hxpos
    exact (contDiffAt_sphericalWave3D (-1) k (norm_pos_iff.mp hxpos)).differentiableAt (by simp)
  refine ⟨by omega, hdiff, ?_⟩
  have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm_tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hnorm_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    hinv.eventually (Metric.ball_mem_nhds 0 hε)] with x hxpos hxball
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  rw [dist_zero_right, sommerfeldPlusResidual_def, radialDeriv_sphericalWave3D (-1) k hxne,
    sphericalWave3D_def]
  have hexp_pow : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp_pow, Real.rpow_one]
  have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hsimp :
      (‖x‖ : ℂ) *
        ((Complex.I * ((-1 * k : ℝ) : ℂ) - ((‖x‖ : ℂ))⁻¹) *
            (Complex.exp (Complex.I * ((-1 * k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ)) +
          Complex.I * (k : ℂ) *
            (Complex.exp (Complex.I * ((-1 * k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ))) =
        -(Complex.exp (Complex.I * ((-k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ)) := by
    push_cast
    field_simp [hr_ne]
    ring
  rw [hsimp, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
    show Complex.I * ((-k * ‖x‖ : ℝ) : ℂ) = (((-k * ‖x‖ : ℝ) : ℂ)) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_div]
  simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)]
    using hxball

end Sommerfeld

/-! ### 4. Impedance (Robin) Boundary Conditions and Sign-Convention Repairs -/

section ImpedanceBC

variable {d : ℕ}

/-- Directional derivative $\partial u / \partial \mathbf{n} = D u(x)(\mathbf{n})$ of
$u : \mathbb{R}^d \to \mathbb{C}$ in direction $\mathbf{n} \in \mathbb{R}^d$. -/
noncomputable def directionalDeriv (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (n x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fderiv ℝ u x n

/-- Definitional expansion of `HelmholtzPML.directionalDeriv`. -/
theorem directionalDeriv_def (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (n x : EuclideanSpace ℝ (Fin d)) :
    directionalDeriv u n x = fderiv ℝ u x n := rfl

/-- Impedance (Robin) boundary residual $\partial u / \partial \mathbf{n} + i k u$
($e^{+i \omega t}$ convention). -/
noncomputable def impedanceResidual (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (n x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  directionalDeriv u n x + Complex.I * (k : ℂ) * u x

/-- Definitional expansion of `HelmholtzPML.impedanceResidual`. -/
theorem impedanceResidual_def (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (n x : EuclideanSpace ℝ (Fin d)) :
    impedanceResidual k u n x = directionalDeriv u n x + Complex.I * (k : ℂ) * u x := rfl

/-- Differentiability-guarded impedance (Robin) boundary condition
$\partial u / \partial \mathbf{n} + i k u = 0$ on a boundary set $\Gamma \subseteq \mathbb{R}^d$
with outward normal field $\mathbf{n}$. -/
def SatisfiesImpedanceBC (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧ ∀ x ∈ Γ, impedanceResidual k u (n x) x = 0

/-- Definitional expansion of `HelmholtzPML.SatisfiesImpedanceBC`. -/
theorem satisfiesImpedanceBC_def (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesImpedanceBC Γ n k u ↔
      (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧ ∀ x ∈ Γ, impedanceResidual k u (n x) x = 0 := Iff.rfl

/-- Characterization of `HelmholtzPML.SatisfiesImpedanceBC`. -/
@[simp, grind =]
theorem satisfiesImpedanceBC_iff (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesImpedanceBC Γ n k u ↔
      (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧ ∀ x ∈ Γ, impedanceResidual k u (n x) x = 0 := Iff.rfl

/-- Matched outgoing impedance (Robin) boundary residual $\partial u / \partial \mathbf{n} - i k u$
($e^{-i \omega t}$ convention). -/
noncomputable def outgoingImpedanceResidual (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (n x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  directionalDeriv u n x - Complex.I * (k : ℂ) * u x

/-- Definitional expansion of `HelmholtzPML.outgoingImpedanceResidual`. -/
theorem outgoingImpedanceResidual_def (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (n x : EuclideanSpace ℝ (Fin d)) :
    outgoingImpedanceResidual k u n x = directionalDeriv u n x - Complex.I * (k : ℂ) * u x := rfl

/-- Differentiability-guarded matched outgoing impedance boundary condition
$\partial u / \partial \mathbf{n} - i k u = 0$ on $\Gamma \subseteq \mathbb{R}^d$. -/
def SatisfiesOutgoingImpedanceBC (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧ ∀ x ∈ Γ, outgoingImpedanceResidual k u (n x) x = 0

/-- Definitional expansion of `HelmholtzPML.SatisfiesOutgoingImpedanceBC`. -/
theorem satisfiesOutgoingImpedanceBC_def (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesOutgoingImpedanceBC Γ n k u ↔
      (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧ ∀ x ∈ Γ, outgoingImpedanceResidual k u (n x) x = 0 :=
  Iff.rfl

/-- Characterization of `HelmholtzPML.SatisfiesOutgoingImpedanceBC`. -/
@[simp, grind =]
theorem satisfiesOutgoingImpedanceBC_iff (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesOutgoingImpedanceBC Γ n k u ↔
      (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧ ∀ x ∈ Γ, outgoingImpedanceResidual k u (n x) x = 0 :=
  Iff.rfl

/-- Exact $+\,i k$ impedance residual of a plane wave $e^{i k \langle \theta, x \rangle}$:
$(\partial_{\mathbf{n}} + i k) e^{i k \langle \theta, x \rangle} =
i k (\langle \theta, \mathbf{n} \rangle + 1) e^{i k \langle \theta, x \rangle}$. -/
theorem impedanceResidual_planeWave (k : ℝ) (θ n x : EuclideanSpace ℝ (Fin d)) :
    impedanceResidual k (planeWave k θ) n x =
      Complex.I * (k : ℂ) * (((⟪θ, n⟫_ℝ : ℝ) : ℂ) + 1) * planeWave k θ x := by
  rw [impedanceResidual_def, directionalDeriv_def, (hasFDerivAt_planeWave k θ x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- A plane wave $e^{-i k \langle \mathbf{n}, x \rangle}$ with unit normal $\|\mathbf{n}\| = 1$
satisfies the $+\,i k$ impedance boundary condition $\partial_{\mathbf{n}} u + i k u = 0$ on
every set $\Gamma \subseteq \mathbb{R}^d$. -/
theorem satisfiesImpedanceBC_planeWave_inward (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℝ) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    SatisfiesImpedanceBC Γ (fun _ ↦ n) k (planeWave k (-n)) := by
  refine ⟨fun x _ ↦ (hasFDerivAt_planeWave k (-n) x).differentiableAt, fun x _ ↦ ?_⟩
  rw [impedanceResidual_planeWave, inner_neg_left, real_inner_self_eq_norm_sq, hn]
  simp

/-- An outward-propagating plane wave $e^{i k \langle \mathbf{n}, x \rangle}$ ($\|\mathbf{n}\| = 1$)
has $+\,i k$ impedance residual $2 i k e^{i k \langle \mathbf{n}, x \rangle}$, which is nonzero
whenever $k \ne 0$. -/
theorem impedanceResidual_planeWave_outward_ne_zero {k : ℝ} (hk : k ≠ 0)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    impedanceResidual k (planeWave k n) n x =
      2 * Complex.I * (k : ℂ) * planeWave k n x ∧
    impedanceResidual k (planeWave k n) n x ≠ 0 := by
  have hformula : impedanceResidual k (planeWave k n) n x =
      2 * Complex.I * (k : ℂ) * planeWave k n x := by
    rw [impedanceResidual_planeWave, real_inner_self_eq_norm_sq, hn]
    push_cast
    ring
  refine ⟨hformula, ?_⟩
  rw [hformula]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk)) (Complex.exp_ne_zero _)

/-- For the outgoing 3D spherical wave $u(x) = e^{i k \|x\|} / \|x\|$ at any $x \ne 0$, the
$+\,i k$ impedance residual along the outward unit normal $x / \|x\|$ equals
$(2 i k - 1 / \|x\|) u(x)$ and is nonzero. -/
theorem impedanceResidual_sphericalWave3D_outgoing_ne_zero (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    impedanceResidual k (sphericalWave3D 1 k) ((‖x‖⁻¹ : ℝ) • x) x =
      (2 * Complex.I * (k : ℂ) - ((‖x‖ : ℂ))⁻¹) * sphericalWave3D 1 k x ∧
    impedanceResidual k (sphericalWave3D 1 k) ((‖x‖⁻¹ : ℝ) • x) x ≠ 0 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hformula :
      impedanceResidual k (sphericalWave3D 1 k) ((‖x‖⁻¹ : ℝ) • x) x =
        (2 * Complex.I * (k : ℂ) - ((‖x‖ : ℂ))⁻¹) * sphericalWave3D 1 k x := by
    rw [impedanceResidual_def, directionalDeriv_def, ← radialDeriv_def,
      radialDeriv_sphericalWave3D 1 k hx]
    push_cast
    ring
  refine ⟨hformula, ?_⟩
  rw [hformula]
  refine mul_ne_zero ?_ ?_
  · intro hzero
    have hre := congr_arg Complex.re hzero
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re, mul_zero,
      Complex.im_ofNat, Complex.I_im, mul_one, sub_self, Complex.ofReal_re, zero_mul,
      Complex.ofReal_im, Complex.inv_re, Complex.normSq_ofReal, Complex.zero_re] at hre
    have hpos : 0 < ‖x‖ / (‖x‖ * ‖x‖) := div_pos hnorm_pos (mul_pos hnorm_pos hnorm_pos)
    linarith
  · rw [sphericalWave3D_def]
    exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')

/-- **Consistent $e^{-i \omega t}$ repair for outward plane waves**: an outward plane wave
$e^{i k \langle \mathbf{n}, x \rangle}$ with unit normal $\|\mathbf{n}\| = 1$ satisfies the
matched outgoing impedance boundary condition $\partial_{\mathbf{n}} u - i k u = 0$ on every set
$\Gamma \subseteq \mathbb{R}^d$. -/
theorem satisfiesOutgoingImpedanceBC_planeWave_outward (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℝ) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    SatisfiesOutgoingImpedanceBC Γ (fun _ ↦ n) k (planeWave k n) := by
  refine ⟨fun x _ ↦ (hasFDerivAt_planeWave k n x).differentiableAt, fun x _ ↦ ?_⟩
  rw [outgoingImpedanceResidual_def, directionalDeriv_def, (hasFDerivAt_planeWave k n x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, hn, smul_eq_mul]
  push_cast
  ring

/-- **Consistent $e^{-i \omega t}$ repair for 3D spherical waves**: for the outgoing 3D spherical
wave $u(x) = e^{i k \|x\|} / \|x\|$ at $x \ne 0$, the matched outgoing impedance residual
$\partial_r u - i k u$ has exact modulus $\|x\|^{-2}$ (first-order $O(R^{-2})$ approximation). -/
theorem norm_outgoingImpedanceResidual_sphericalWave3D_outgoing (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖outgoingImpedanceResidual k (sphericalWave3D 1 k) ((‖x‖⁻¹ : ℝ) • x) x‖ = ‖x‖⁻¹ ^ 2 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hformula :
      outgoingImpedanceResidual k (sphericalWave3D 1 k) ((‖x‖⁻¹ : ℝ) • x) x =
        -(((‖x‖ : ℂ))⁻¹ * (Complex.exp (Complex.I * ((k * ‖x‖ : ℝ) : ℂ)) / (‖x‖ : ℂ))) := by
    rw [outgoingImpedanceResidual_def, directionalDeriv_def, ← radialDeriv_def,
      radialDeriv_sphericalWave3D 1 k hx, sphericalWave3D_def]
    push_cast
    simp only [one_mul]
    ring
  rw [hformula, norm_neg, norm_mul, norm_inv, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hnorm_pos.le,
    show Complex.I * ((k * ‖x‖ : ℝ) : ℂ) = (((k * ‖x‖ : ℝ) : ℂ)) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_div, sq]

end ImpedanceBC

/-! ### 5. Continuous $L^2$ Relative Error and Gaussian Point-Source Excitations -/

section L2ErrorAndSources

variable {d : ℕ}

/-- Continuous $L^2(\Omega)$ norm $\|u\|_{L^2(\Omega)} = (\int_\Omega \|u(x)\|^2 \, d\mu)^{1/2}$
on a domain $\Omega \subseteq \mathbb{R}^d$ equipped with a measure $\mu$. -/
noncomputable def l2NormOn (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  Real.sqrt (∫ x in Ω, ‖u x‖ ^ 2 ∂μ)

/-- Definitional expansion of `HelmholtzPML.l2NormOn`. -/
theorem l2NormOn_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    l2NormOn μ Ω u = Real.sqrt (∫ x in Ω, ‖u x‖ ^ 2 ∂μ) := rfl

/-- Nonnegativity of `l2NormOn`. -/
theorem l2NormOn_nonneg (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) : 0 ≤ l2NormOn μ Ω u :=
  Real.sqrt_nonneg _

/-- Exact squared $L^2(\Omega)$ norm identity. -/
@[simp, grind =]
theorem l2NormOn_sq (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    l2NormOn μ Ω u ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Positive homogeneity of `l2NormOn` under constant complex scalar multiplication. -/
theorem l2NormOn_const_mul (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    l2NormOn μ Ω (fun x ↦ c * u x) = ‖c‖ * l2NormOn μ Ω u := by
  rw [l2NormOn_def, l2NormOn_def]
  have hfn : (fun x ↦ ‖c * u x‖ ^ 2) = (fun x ↦ ‖c‖ ^ 2 * ‖u x‖ ^ 2) := by
    funext x; rw [norm_mul, mul_pow]
  rw [hfn, MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg c)]

/-- **Guarded definiteness of `l2NormOn`**: when `fun x ↦ ‖u x‖ ^ 2` is integrable on `Ω`,
`l2NormOn μ Ω u = 0` if and only if `u =ᵐ[μ.restrict Ω] 0`. -/
theorem l2NormOn_eq_zero_iff_ae_eq_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω μ) :
    l2NormOn μ Ω u = 0 ↔ u =ᵐ[μ.restrict Ω] 0 := by
  rw [l2NormOn_def, Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _),
    MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · simpa using hx
  · simp [hx]

/-- **Concrete non-vacuity witness for `l2NormOn`**: any real-wavenumber plane wave has strictly
positive $L^2(\Omega)$ norm equal to $\sqrt{\mu(\Omega).\mathrm{toReal}}$ on any finite-measure
domain of positive measure. -/
theorem l2NormOn_planeWave_pos {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hpos : 0 < μ Ω) (hfin : μ Ω ≠ ⊤)
    (k : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    l2NormOn μ Ω (planeWave k θ) = Real.sqrt (μ Ω).toReal ∧
      0 < l2NormOn μ Ω (planeWave k θ) := by
  have heq : l2NormOn μ Ω (planeWave k θ) = Real.sqrt (μ Ω).toReal := by
    rw [l2NormOn_def]
    simp only [norm_planeWave, one_pow, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rfl
  exact ⟨heq, heq ▸ Real.sqrt_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin)⟩

/-- Continuous $L^2(\Omega)$ relative error
$\|u_{\mathrm{num}} - u_{\mathrm{ex}}\|_{L^2(\Omega)} / \|u_{\mathrm{ex}}\|_{L^2(\Omega)}$. -/
noncomputable def l2RelativeErrorOn (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uNum uExact : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  l2NormOn μ Ω (fun x ↦ uNum x - uExact x) / l2NormOn μ Ω uExact

/-- Definitional expansion of `HelmholtzPML.l2RelativeErrorOn`. -/
theorem l2RelativeErrorOn_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uNum uExact : EuclideanSpace ℝ (Fin d) → ℂ) :
    l2RelativeErrorOn μ Ω uNum uExact =
      l2NormOn μ Ω (fun x ↦ uNum x - uExact x) / l2NormOn μ Ω uExact := rfl

/-- Nonnegativity of `l2RelativeErrorOn`. -/
theorem l2RelativeErrorOn_nonneg (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uNum uExact : EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ l2RelativeErrorOn μ Ω uNum uExact :=
  div_nonneg (l2NormOn_nonneg μ Ω _) (l2NormOn_nonneg μ Ω _)

/-- Zero $L^2$ relative error when `uNum = uExact`. -/
@[simp, grind =]
theorem l2RelativeErrorOn_self (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    l2RelativeErrorOn μ Ω u u = 0 := by
  simp [l2RelativeErrorOn_def, l2NormOn_def]

/-- **Guarded definiteness of `l2RelativeErrorOn`**: when the squared error is integrable on `Ω`
and `0 < l2NormOn μ Ω uExact`, the relative error vanishes if and only if `uNum` equals `uExact`
almost everywhere on `Ω`. -/
theorem l2RelativeErrorOn_eq_zero_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {uNum uExact : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : IntegrableOn (fun x ↦ ‖uNum x - uExact x‖ ^ 2) Ω μ)
    (hpos : 0 < l2NormOn μ Ω uExact) :
    l2RelativeErrorOn μ Ω uNum uExact = 0 ↔ uNum =ᵐ[μ.restrict Ω] uExact := by
  rw [l2RelativeErrorOn_def, div_eq_zero_iff, or_iff_left hpos.ne',
    l2NormOn_eq_zero_iff_ae_eq_zero hint]
  refine ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp hx,
    fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mpr hx⟩

/-- **Scale invariance of `l2RelativeErrorOn`**: multiplying both fields by a nonzero complex
scalar `c ≠ 0` leaves the $L^2(\Omega)$ relative error unchanged. -/
theorem l2RelativeErrorOn_const_mul (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {c : ℂ} (hc : c ≠ 0)
    (uNum uExact : EuclideanSpace ℝ (Fin d) → ℂ) :
    l2RelativeErrorOn μ Ω (fun x ↦ c * uNum x) (fun x ↦ c * uExact x) =
      l2RelativeErrorOn μ Ω uNum uExact := by
  rw [l2RelativeErrorOn_def, l2RelativeErrorOn_def]
  have hsub : (fun x ↦ c * uNum x - c * uExact x) = (fun x ↦ c * (uNum x - uExact x)) := by
    funext x; ring
  rw [hsub, l2NormOn_const_mul, l2NormOn_const_mul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- **Exact absolute-error recovery** when `0 < l2NormOn μ Ω uExact`:
$\|u_{\mathrm{num}} - u_{\mathrm{ex}}\|_{L^2(\Omega)} =
E_{L^2}(u_{\mathrm{num}}, u_{\mathrm{ex}}) \cdot \|u_{\mathrm{ex}}\|_{L^2(\Omega)}$. -/
theorem l2NormOn_sub_eq_l2RelativeErrorOn_mul {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {uNum uExact : EuclideanSpace ℝ (Fin d) → ℂ}
    (hpos : 0 < l2NormOn μ Ω uExact) :
    l2NormOn μ Ω (fun x ↦ uNum x - uExact x) =
      l2RelativeErrorOn μ Ω uNum uExact * l2NormOn μ Ω uExact := by
  rw [l2RelativeErrorOn_def, div_mul_cancel₀ _ hpos.ne']

/-- 2D Gaussian point-source excitation $S(x, y) = \exp(-30 k ((x - 5)^2 + (y - 5)^2))$ on
$\mathbb{R}^2$. -/
noncomputable def gaussianSource2D (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-30 * k * ((p 0 - 5) ^ 2 + (p 1 - 5) ^ 2))

/-- Definitional expansion of `HelmholtzPML.gaussianSource2D`. -/
theorem gaussianSource2D_def (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianSource2D k p = Real.exp (-30 * k * ((p 0 - 5) ^ 2 + (p 1 - 5) ^ 2)) := rfl

/-- Strict positivity `0 < gaussianSource2D k p` everywhere on $\mathbb{R}^2$. -/
theorem gaussianSource2D_pos (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianSource2D k p :=
  Real.exp_pos _

/-- Peak value `1` at the center `(5, 5)` of `gaussianSource2D`. -/
theorem gaussianSource2D_center (k : ℝ) :
    gaussianSource2D k (WithLp.toLp 2 ![5, 5]) = 1 := by
  simp [gaussianSource2D_def]

/-- Upper bound `gaussianSource2D k p ≤ 1` for every `k ≥ 0` and `p ∈ ℝ²`. -/
theorem gaussianSource2D_le_one {k : ℝ} (hk : 0 ≤ k) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianSource2D k p ≤ 1 := by
  rw [gaussianSource2D_def, Real.exp_le_one_iff]
  have hsq : 0 ≤ (p 0 - 5) ^ 2 + (p 1 - 5) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith

/-- 3D Gaussian point-source excitation
$S(x, y, z) = \exp(-30 k ((x - 5)^2 + (y - 5)^2 + (z - 5)^2))$ on $\mathbb{R}^3$. -/
noncomputable def gaussianSource3D (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-30 * k * ((p 0 - 5) ^ 2 + (p 1 - 5) ^ 2 + (p 2 - 5) ^ 2))

/-- Definitional expansion of `HelmholtzPML.gaussianSource3D`. -/
theorem gaussianSource3D_def (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    gaussianSource3D k p =
      Real.exp (-30 * k * ((p 0 - 5) ^ 2 + (p 1 - 5) ^ 2 + (p 2 - 5) ^ 2)) := rfl

/-- Strict positivity `0 < gaussianSource3D k p` everywhere on $\mathbb{R}^3$. -/
theorem gaussianSource3D_pos (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < gaussianSource3D k p :=
  Real.exp_pos _

/-- Peak value `1` at the center `(5, 5, 5)` of `gaussianSource3D`. -/
theorem gaussianSource3D_center (k : ℝ) :
    gaussianSource3D k (WithLp.toLp 2 ![5, 5, 5]) = 1 := by
  simp [gaussianSource3D_def]

/-- Upper bound `gaussianSource3D k p ≤ 1` for every `k ≥ 0` and `p ∈ ℝ³`. -/
theorem gaussianSource3D_le_one {k : ℝ} (hk : 0 ≤ k) (p : EuclideanSpace ℝ (Fin 3)) :
    gaussianSource3D k p ≤ 1 := by
  rw [gaussianSource3D_def, Real.exp_le_one_iff]
  have hsq : 0 ≤ (p 0 - 5) ^ 2 + (p 1 - 5) ^ 2 + (p 2 - 5) ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  nlinarith

end L2ErrorAndSources

end Papers.arxiv_2211_06859.HelmholtzPML
