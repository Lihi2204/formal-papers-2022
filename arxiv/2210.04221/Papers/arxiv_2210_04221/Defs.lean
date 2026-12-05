module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher K I Williams, "The Elliptical
   Quartic Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy",
   arXiv:2210.04221 (v1), https://arxiv.org/abs/2210.04221. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Integral.Entropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Annular Quartic Exponential Distribution: Definitions, Unimodality, and Maximum Entropy

This module formalizes Section 1 of Christopher K I Williams, *The Elliptical Quartic Exponential
Distribution: An Annular Distribution Obtained via Maximum Entropy* (`arXiv:2210.04221v1`,
`ms.tex:52-101`):

* The radially symmetric quartic exponential density in $\mathbb{R}^D$ (Eq. (1), `ms.tex:67-70`):
  $$p(\mathbf{x}) = \frac{1}{Z_D(\lambda_1, \lambda_2)}
    \exp\left(\lambda_1 \mathbf{x}^\top \mathbf{x}
      - \lambda_2 (\mathbf{x}^\top \mathbf{x})^2\right),$$
  normalizability for $\lambda_2 > 0$, and non-normalizability when $\lambda_2 < 0$ or
  ($\lambda_2 = 0$ and $\lambda_1 \ge 0$).
* Radial differentiation, unimodality, and the annularity dichotomy (`ms.tex:63-89`): for
  $\lambda_2 > 0$, $\lambda_1 > 0$ yields an annular distribution with unique positive radial mode
  $R = \sqrt{\lambda_1 / (2\lambda_2)}$, while $\lambda_1 \le 0$ yields a density strictly
  decreasing from $r = 0$.
* The $(\alpha, R)$ reparameterization (Eq. (2), `ms.tex:83-90`) with
  $\lambda_1 = \alpha / R^2$, $\lambda_2 = \alpha / (2 R^4)$, and monotonic decrease of ring
  thickness as $\alpha$ increases.
* The maximum entropy optimality theorem (`ms.tex:54-70`): among all densities on $\mathbb{R}^D$
  matching $\mathbb{E}[\|\mathbf{x}\|^2]$ and $\mathbb{E}[\|\mathbf{x}\|^4]$, the quartic
  exponential density uniquely maximizes differential entropy.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2210_04221

/-! ### 1. Core definitions (Section 1, Eqs. (1)--(2)) -/

/-- Unnormalized radially symmetric quartic exponential kernel on $\mathbb{R}^D$:
$$\tilde{p}(\mathbf{x}) = \exp(\lambda_1 \|\mathbf{x}\|^2 - \lambda_2 \|\mathbf{x}\|^4).$$ -/
def unnormAnnular {D : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp (lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4)

/-- Unfolding lemma for `unnormAnnular`. -/
theorem unnormAnnular_def {D : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    unnormAnnular lam₁ lam₂ x = Real.exp (lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4) := by
  rfl

/-- Strict positivity of the unnormalized quartic exponential kernel. -/
theorem unnormAnnular_pos {D : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    0 < unnormAnnular lam₁ lam₂ x :=
  Real.exp_pos _

/-- The squared Euclidean norm on `EuclideanSpace ℝ (Fin D)` equals the dot product
$\mathbf{x}^\top \mathbf{x}$. -/
theorem norm_sq_eq_dotProduct {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [dotProduct, sq]

/-- Radial profile $r \mapsto \exp(\lambda_1 r^2 - \lambda_2 r^4)$ on $\mathbb{R}$. -/
def radialProfile (lam₁ lam₂ r : ℝ) : ℝ :=
  Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)

/-- Unfolding lemma for `radialProfile`. -/
theorem radialProfile_def (lam₁ lam₂ r : ℝ) :
    radialProfile lam₁ lam₂ r = Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
  rfl

/-- Strict positivity of `radialProfile`. -/
theorem radialProfile_pos (lam₁ lam₂ r : ℝ) : 0 < radialProfile lam₁ lam₂ r :=
  Real.exp_pos _

/-- Relation between `unnormAnnular` and `radialProfile`. -/
@[simp]
theorem unnormAnnular_eq_radialProfile {D : ℕ} (lam₁ lam₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    unnormAnnular lam₁ lam₂ x = radialProfile lam₁ lam₂ ‖x‖ := by
  rfl

/-- A radial density profile $f : \mathbb{R} \to \mathbb{R}$ is *annular* if it is unimodal on
$[0, \infty)$ with its mode at some strictly positive radius $R > 0$ (`ms.tex:63-64`). -/
def IsAnnularRadialProfile (f : ℝ → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ StrictMonoOn f (Icc 0 R) ∧ StrictAntiOn f (Ici R)

/-- Unfolding lemma for `IsAnnularRadialProfile`. -/
theorem isAnnularRadialProfile_iff (f : ℝ → ℝ) :
    IsAnnularRadialProfile f ↔
      ∃ R : ℝ, 0 < R ∧ StrictMonoOn f (Icc 0 R) ∧ StrictAntiOn f (Ici R) := by
  rfl

/-- Normalization constant $Z_D(\lambda_1, \lambda_2) = \int_{\mathbb{R}^D}
\exp(\lambda_1 \|\mathbf{x}\|^2 - \lambda_2 \|\mathbf{x}\|^4)\,d\mathbf{x}$ (`ms.tex:68-72`). -/
def normConst (D : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin D), unnormAnnular lam₁ lam₂ x

/-- Unfolding lemma for `normConst`. -/
theorem normConst_def (D : ℕ) (lam₁ lam₂ : ℝ) :
    normConst D lam₁ lam₂ = ∫ x : EuclideanSpace ℝ (Fin D), unnormAnnular lam₁ lam₂ x := by
  rfl

/-- Radially symmetric quartic exponential probability density in $\mathbb{R}^D$
(Eq. (1), `ms.tex:67-70`):
$$p(\mathbf{x}) = \frac{1}{Z_D(\lambda_1, \lambda_2)}
  \exp(\lambda_1 \mathbf{x}^\top \mathbf{x} - \lambda_2 (\mathbf{x}^\top \mathbf{x})^2).$$ -/
def annularDensity (D : ℕ) (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (normConst D lam₁ lam₂)⁻¹ * unnormAnnular lam₁ lam₂ x

/-- Unfolding lemma for `annularDensity`. -/
theorem annularDensity_def (D : ℕ) (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    annularDensity D lam₁ lam₂ x =
      (normConst D lam₁ lam₂)⁻¹ * unnormAnnular lam₁ lam₂ x := by
  rfl

/-- Reparameterized annular quartic exponential density in terms of concentration $\alpha > 0$
and mode radius $R > 0$ (Eq. (2), `ms.tex:83-89`), corresponding to
$\lambda_1 = \alpha / R^2$ and $\lambda_2 = \alpha / (2 R^4)$. -/
def annularDensityAlphaR (D : ℕ) (α R : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  annularDensity D (α / R ^ 2) (α / (2 * R ^ 4)) x

/-- Unfolding lemma for `annularDensityAlphaR`. -/
theorem annularDensityAlphaR_def (D : ℕ) (α R : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    annularDensityAlphaR D α R x = annularDensity D (α / R ^ 2) (α / (2 * R ^ 4)) x := by
  rfl

/-- Explicit exponential form of Eq. (2) (`ms.tex:85-89`):
$$p(\mathbf{x}) = \frac{1}{Z_D(\alpha / R^2, \alpha / (2 R^4))}
  \exp\left(\alpha (\|\mathbf{x}\|^2 / R^2 - \|\mathbf{x}\|^4 / (2 R^4))\right).$$ -/
theorem annularDensityAlphaR_eq_exp (D : ℕ) (α R : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    annularDensityAlphaR D α R x =
      (normConst D (α / R ^ 2) (α / (2 * R ^ 4)))⁻¹ *
        Real.exp (α * (‖x‖ ^ 2 / R ^ 2 - ‖x‖ ^ 4 / (2 * R ^ 4))) := by
  rw [annularDensityAlphaR_def, annularDensity_def, unnormAnnular_def]
  congr 2
  ring

/-- Differential entropy $H(p) = -\int_{\mathbb{R}^D} p(\mathbf{x}) \log p(\mathbf{x})\,d\mathbf{x}$
of a density $p$ on $\mathbb{R}^D$. -/
def differentialEntropy {D : ℕ} (p : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  -∫ x : EuclideanSpace ℝ (Fin D), p x * Real.log (p x)

/-- Unfolding lemma for `differentialEntropy`. -/
theorem differentialEntropy_def {D : ℕ} (p : EuclideanSpace ℝ (Fin D) → ℝ) :
    differentialEntropy p = -∫ x : EuclideanSpace ℝ (Fin D), p x * Real.log (p x) := by
  rfl

/-- For any normalized probability density $\int p = 1$, `differentialEntropy p` equals the
negation of the canonical `TauCeti` entropy functional `MeasureTheory.Measure.entropy volume p`. -/
theorem differentialEntropy_eq_neg_measureEntropy {D : ℕ}
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : ∫ x, p x = 1) :
    differentialEntropy p = -MeasureTheory.Measure.entropy volume p := by
  rw [differentialEntropy_def, MeasureTheory.Measure.entropy_def, hp, Real.log_one, mul_zero,
    sub_zero]

/-! ### 2. Spherical-shell radial integration bridge -/

/-- The prefactor `D * volume.real (ball 0 1)` from Mathlib's polar integration formula equals the
surface area $S_{D-1} = \mathrm{roundSphereVolume}(D - 1)$ of the unit $(D-1)$-sphere in
$\mathbb{R}^D$. -/
theorem dim_mul_volume_real_ball_eq_roundSphereVolume {D : ℕ} (hD : 1 ≤ D) :
    (D : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin D))).real (Metric.ball 0 1) =
      TauCeti.roundSphereVolume (D - 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D :=
    finrank_euclideanSpace_fin
  have hD' : D - 1 + 1 = D := Nat.sub_add_cancel hD
  have h1 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one
    (E := EuclideanSpace ℝ (Fin D))
  have h2 := TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin D)) (n := D - 1) (by omega)
  rw [hfin] at h1
  have heq : ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) =
      (D : ENNReal) * (volume : Measure (EuclideanSpace ℝ (Fin D))) (Metric.ball 0 1) := by
    rw [← h2, h1]
  have htoReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (D - 1)).le,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  simpa [Measure.real] using htoReal.symm

/-- Radial integration in $\mathbb{R}^D$ ($D \ge 1$) using the canonical unit-sphere area
$S_{D-1} = \mathrm{roundSphereVolume}(D - 1)$:
$$\int_{\mathbb{R}^D} f(\|\mathbf{x}\|)\,d\mathbf{x}
  = S_{D-1} \int_0^\infty r^{D-1} f(r)\,dr.$$ -/
theorem integral_radial_eq_roundSphereVolume_mul {D : ℕ} (hD : 1 ≤ D) (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin D), f ‖x‖) =
      TauCeti.roundSphereVolume (D - 1) * ∫ r in Ioi (0 : ℝ), r ^ (D - 1) * f r := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  have h := MeasureTheory.integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin D)))) f
  rw [finrank_euclideanSpace_fin] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  rw [h, ← mul_assoc, dim_mul_volume_real_ball_eq_roundSphereVolume hD]

/-- Radial integrability criterion in $\mathbb{R}^D$ ($D \ge 1$). -/
theorem integrable_radial_iff {D : ℕ} (hD : 1 ≤ D) (f : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ f ‖x‖) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (D - 1) * f r) (Ioi 0) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  have h := MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin D)))) (f := f)
  rw [finrank_euclideanSpace_fin] at h
  simpa [smul_eq_mul] using h

/-! ### 3. Normalizability and basic density properties -/

/-- Helper bound: for $\lambda_2 > 0$, $\lambda_1 r^2 - \lambda_2 r^4 \le
\frac{(\lambda_1 + 1)^2}{4\lambda_2} - r^2$ for all $r \in \mathbb{R}$. -/
private theorem quartic_exp_quad_bound {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (r : ℝ) :
    lam₁ * r ^ 2 - lam₂ * r ^ 4 ≤ (lam₁ + 1) ^ 2 / (4 * lam₂) - r ^ 2 := by
  have hsq : 0 ≤ (2 * lam₂ * r ^ 2 - (lam₁ + 1)) ^ 2 / (4 * lam₂) := by positivity
  have hid : (lam₁ + 1) ^ 2 / (4 * lam₂) - r ^ 2 - (lam₁ * r ^ 2 - lam₂ * r ^ 4) =
      (2 * lam₂ * r ^ 2 - (lam₁ + 1)) ^ 2 / (4 * lam₂) := by
    field_simp [hlam₂.ne']
    ring
  linarith

/-- For every $D \ge 1$, $k \in \mathbb{N}$, $\lambda_1 \in \mathbb{R}$, and $\lambda_2 > 0$,
the weighted radial integrand $r \mapsto r^{k + D - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_pow_mul_radialProfile {D : ℕ}
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (k + D - 1) * radialProfile lam₁ lam₂ r) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun r : ℝ ↦ Real.exp ((lam₁ + 1) ^ 2 / (4 * lam₂)) *
        (r ^ ((k + D - 1 : ℕ) : ℝ) * Real.exp (-(1 : ℝ) * r ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq one_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) (k + D - 1)])).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_id.pow_const 2)).sub
          (measurable_const.mul (measurable_id.pow_const 4))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hnn : 0 ≤ r ^ (k + D - 1) * radialProfile lam₁ lam₂ r :=
      mul_nonneg (pow_nonneg hr0.le _) (radialProfile_pos _ _ _).le
    rw [Real.norm_of_nonneg hnn, radialProfile_def, Real.rpow_natCast]
    have hbd := quartic_exp_quad_bound (lam₁ := lam₁) hlam₂ r
    calc
      r ^ (k + D - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)
        ≤ r ^ (k + D - 1) * Real.exp ((lam₁ + 1) ^ 2 / (4 * lam₂) + -(1 : ℝ) * r ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr0.le _)
          linarith
      _ = Real.exp ((lam₁ + 1) ^ 2 / (4 * lam₂)) *
            (r ^ (k + D - 1) * Real.exp (-(1 : ℝ) * r ^ 2)) := by
          rw [Real.exp_add]; ring

/-- For every $D \ge 1$, $k \in \mathbb{N}$, $\lambda_1 \in \mathbb{R}$, and $\lambda_2 > 0$,
$\mathbf{x} \mapsto \|\mathbf{x}\|^k \exp(\lambda_1 \|\mathbf{x}\|^2 - \lambda_2 \|\mathbf{x}\|^4)$
is integrable on $\mathbb{R}^D$. -/
theorem integrable_pow_norm_mul_unnormAnnular {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ k * unnormAnnular lam₁ lam₂ x) := by
  have h := (integrable_radial_iff hD (fun r ↦ r ^ k * radialProfile lam₁ lam₂ r)).mpr ?_
  · exact h
  · refine (integrableOn_pow_mul_radialProfile (D := D) hlam₂ lam₁ k).congr_fun ?_ measurableSet_Ioi
    intro r _
    have hexp : k + D - 1 = (D - 1) + k := by omega
    dsimp only
    rw [hexp, pow_add]
    ring

/-- The unnormalized quartic exponential kernel is integrable on $\mathbb{R}^D$ whenever
$D \ge 1$ and $\lambda_2 > 0$. -/
theorem integrable_unnormAnnular {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    Integrable (unnormAnnular (D := D) lam₁ lam₂) := by
  have h := integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ 0
  simpa only [pow_zero, one_mul] using h

/-- The normalization constant $Z_D(\lambda_1, \lambda_2)$ is strictly positive for $D \ge 1$ and
$\lambda_2 > 0$. -/
theorem normConst_pos {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    0 < normConst D lam₁ lam₂ := by
  rw [normConst_def]
  exact integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).sub
      (continuous_const.mul (continuous_norm.pow 4))))
    (integrable_unnormAnnular hD hlam₂ lam₁)
    (fun x ↦ (unnormAnnular_pos lam₁ lam₂ x).le)
    (unnormAnnular_pos lam₁ lam₂ 0).ne'

/-- The quartic exponential density is strictly positive everywhere on $\mathbb{R}^D$ for
$D \ge 1$ and $\lambda_2 > 0$. -/
theorem annularDensity_pos {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    0 < annularDensity D lam₁ lam₂ x :=
  mul_pos (inv_pos.mpr (normConst_pos hD hlam₂ lam₁)) (unnormAnnular_pos lam₁ lam₂ x)

/-- Integrability of `annularDensity`. -/
theorem integrable_annularDensity {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    Integrable (annularDensity D lam₁ lam₂) :=
  (integrable_unnormAnnular hD hlam₂ lam₁).const_mul _

/-- The quartic exponential density integrates to $1$ over $\mathbb{R}^D$. -/
theorem integral_annularDensity_eq_one {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (lam₁ : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin D), annularDensity D lam₁ lam₂ x) = 1 := by
  simp only [annularDensity_def, integral_const_mul]
  rw [← normConst_def]
  exact inv_mul_cancel₀ (normConst_pos hD hlam₂ lam₁).ne'

/-- Non-normalizability when $\lambda_2 < 0$: the kernel grows super-exponentially at infinity and
is not integrable on $\mathbb{R}^D$ ($D \ge 1$). -/
theorem not_integrable_unnormAnnular_of_neg {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : lam₂ < 0)
    (lam₁ : ℝ) :
    ¬Integrable (unnormAnnular (D := D) lam₁ lam₂) := by
  intro hint
  have hneg : 0 < -lam₂ := by linarith
  have hrad := (integrable_radial_iff hD (radialProfile lam₁ lam₂)).mp hint
  set R₀ : ℝ := max 1 (√(|lam₁| / (-lam₂)) + 1)
  have hR₀_ge : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge
  have hsub : Ioi R₀ ⊆ Ioi (0 : ℝ) := fun r hr ↦ hR₀_pos.trans hr
  have hge1 : ∀ r ∈ Ioi R₀, (1 : ℝ) ≤ r ^ (D - 1) * radialProfile lam₁ lam₂ r := by
    intro r hr
    have hr1 : 1 ≤ r := hR₀_ge.trans (le_of_lt hr)
    have hr_pow : (1 : ℝ) ≤ r ^ (D - 1) := one_le_pow₀ hr1
    have hr_sq : |lam₁| / (-lam₂) ≤ r ^ 2 := by
      have h1 : √(|lam₁| / (-lam₂)) < r :=
        lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_of_lt hr))
      have h2 : (√(|lam₁| / (-lam₂))) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hexp_nn : 0 ≤ lam₁ * r ^ 2 - lam₂ * r ^ 4 := by
      have hmul : |lam₁| ≤ r ^ 2 * (-lam₂) := (div_le_iff₀ hneg).mp hr_sq
      have hlam1 : -|lam₁| ≤ lam₁ := neg_abs_le lam₁
      nlinarith [sq_nonneg r]
    have hprof : (1 : ℝ) ≤ radialProfile lam₁ lam₂ r := by
      rw [radialProfile_def]
      exact Real.one_le_exp hexp_nn
    nlinarith
  have hIoi_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi R₀) := by
    refine (hrad.mono_set hsub).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa using hge1 r hr
  have hfin : volume (Ioi R₀) < ⊤ :=
    ((integrableOn_const_iff (C := (1 : ℝ))).mp hIoi_int).resolve_left (by simp)
  simp at hfin

/-- Non-normalizability when $\lambda_2 = 0$ and $\lambda_1 \ge 0$. -/
theorem not_integrable_unnormAnnular_zero_of_nonneg {D : ℕ} (hD : 1 ≤ D)
    {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) :
    ¬Integrable (unnormAnnular (D := D) lam₁ 0) := by
  intro hint
  have hrad := (integrable_radial_iff hD (radialProfile lam₁ 0)).mp hint
  have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun r hr ↦ zero_lt_one.trans hr
  have hIoi_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (1 : ℝ)) := by
    refine (hrad.mono_set hsub).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 ≤ r := le_of_lt hr
    have h1 : (1 : ℝ) ≤ r ^ (D - 1) * radialProfile lam₁ 0 r := by
      have hpow : (1 : ℝ) ≤ r ^ (D - 1) := one_le_pow₀ hr1
      have hexp : (1 : ℝ) ≤ radialProfile lam₁ 0 r := by
        rw [radialProfile_def]
        exact Real.one_le_exp (by nlinarith [sq_nonneg r])
      nlinarith
    simpa using h1
  have hfin : volume (Ioi (1 : ℝ)) < ⊤ :=
    ((integrableOn_const_iff (C := (1 : ℝ))).mp hIoi_int).resolve_left (by simp)
  simp at hfin

/-! ### 4. Radial differentiation, unimodality, mode $R$, and ring thickness (`ms.tex:73-90`) -/

/-- Derivative of the radial profile $f(r) = \exp(\lambda_1 r^2 - \lambda_2 r^4)$:
$$f'(r) = (2\lambda_1 r - 4\lambda_2 r^3) f(r).$$ -/
theorem hasDerivAt_radialProfile (lam₁ lam₂ r : ℝ) :
    HasDerivAt (radialProfile lam₁ lam₂)
      ((2 * lam₁ * r - 4 * lam₂ * r ^ 3) * radialProfile lam₁ lam₂ r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ lam₁ * t ^ 2 - lam₂ * t ^ 4)
      (2 * lam₁ * r - 4 * lam₂ * r ^ 3) r := by
    have ha : HasDerivAt (fun t : ℝ ↦ lam₁ * t ^ 2) (lam₁ * (2 * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_mul lam₁
    have hb : HasDerivAt (fun t : ℝ ↦ lam₂ * t ^ 4) (lam₂ * (4 * r ^ (4 - 1))) r :=
      (hasDerivAt_pow 4 r).const_mul lam₂
    convert ha.sub hb using 1
    ring
  change HasDerivAt (fun t : ℝ ↦ Real.exp (lam₁ * t ^ 2 - lam₂ * t ^ 4)) _ r
  exact h1.exp.congr_deriv (by rw [radialProfile_def]; ring)

/-- For $\lambda_1 > 0$ and $\lambda_2 > 0$, the unique positive critical point of the radial
profile is $R = \sqrt{\lambda_1 / (2\lambda_2)}$, equivalently $\lambda_2 = \lambda_1 / (2 R^2)$
(`ms.tex:80-83`). -/
theorem radialProfile_crit_iff {lam₁ lam₂ r : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hr : 0 < r) :
    2 * lam₁ * r - 4 * lam₂ * r ^ 3 = 0 ↔ r = √(lam₁ / (2 * lam₂)) := by
  have hfac : 2 * lam₁ * r - 4 * lam₂ * r ^ 3 = 2 * r * (lam₁ - 2 * lam₂ * r ^ 2) := by ring
  rw [hfac, mul_eq_zero]
  have h2r : 2 * r ≠ 0 := by positivity
  simp only [h2r, false_or]
  constructor
  · intro h
    have hsq : r ^ 2 = lam₁ / (2 * lam₂) := by
      have : 2 * lam₂ * r ^ 2 = lam₁ := by linarith
      field_simp [hlam₂.ne']
      linarith
    rw [← Real.sqrt_sq hr.le, hsq]
  · intro h
    rw [h, Real.sq_sqrt (by positivity)]
    field_simp [hlam₂.ne']
    ring

/-- For $\lambda_1 > 0$ and $\lambda_2 > 0$, the radial profile is strictly increasing on
$[0, R]$ where $R = \sqrt{\lambda_1 / (2\lambda_2)}$. -/
theorem strictMonoOn_radialProfile_Icc {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    StrictMonoOn (radialProfile lam₁ lam₂) (Icc 0 (√(lam₁ / (2 * lam₂)))) := by
  set R : ℝ := √(lam₁ / (2 * lam₂))
  have hR2 : R ^ 2 = lam₁ / (2 * lam₂) := Real.sq_sqrt (by positivity)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) ?_ ?_
  · exact (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul (continuous_id.pow 4)))).continuousOn
  · intro r hr
    rw [interior_Icc] at hr
    rw [(hasDerivAt_radialProfile lam₁ lam₂ r).deriv]
    have hr_sq : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hr.2 hr.1.le (by norm_num)
    rw [hR2] at hr_sq
    have hpos_factor : 0 < 2 * lam₁ * r - 4 * lam₂ * r ^ 3 := by
      have h1 : r ^ 2 * (2 * lam₂) < lam₁ :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * lam₂)).mp hr_sq
      have hfac : 2 * lam₁ * r - 4 * lam₂ * r ^ 3 = 2 * r * (lam₁ - 2 * lam₂ * r ^ 2) := by ring
      rw [hfac]
      exact mul_pos (by linarith [hr.1]) (by linarith)
    exact mul_pos hpos_factor (radialProfile_pos lam₁ lam₂ r)

/-- For $\lambda_1 > 0$ and $\lambda_2 > 0$, the radial profile is strictly decreasing on
$[R, \infty)$ where $R = \sqrt{\lambda_1 / (2\lambda_2)}$. -/
theorem strictAntiOn_radialProfile_Ici {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    StrictAntiOn (radialProfile lam₁ lam₂) (Ici (√(lam₁ / (2 * lam₂)))) := by
  set R : ℝ := √(lam₁ / (2 * lam₂))
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = lam₁ / (2 * lam₂) := Real.sq_sqrt (by positivity)
  refine strictAntiOn_of_deriv_neg (convex_Ici R) ?_ ?_
  · exact (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul (continuous_id.pow 4)))).continuousOn
  · intro r hr
    rw [interior_Ici] at hr
    rw [(hasDerivAt_radialProfile lam₁ lam₂ r).deriv]
    have hr0 : 0 < r := hRpos.trans hr
    have hr_sq : R ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr hRpos.le (by norm_num)
    rw [hR2] at hr_sq
    have hneg_factor : 2 * lam₁ * r - 4 * lam₂ * r ^ 3 < 0 := by
      have h1 : lam₁ < r ^ 2 * (2 * lam₂) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * lam₂)).mp hr_sq
      have hfac : 2 * lam₁ * r - 4 * lam₂ * r ^ 3 = 2 * r * (lam₁ - 2 * lam₂ * r ^ 2) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact mul_neg_of_neg_of_pos hneg_factor (radialProfile_pos lam₁ lam₂ r)

/-- **Annularity for $\lambda_1 > 0$** (`ms.tex:73-74`): whenever $\lambda_1 > 0$ and
$\lambda_2 > 0$, the radial profile is annular with mode $R = \sqrt{\lambda_1 / (2\lambda_2)}$. -/
theorem isAnnularRadialProfile_radialProfile {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) :
    IsAnnularRadialProfile (radialProfile lam₁ lam₂) :=
  ⟨√(lam₁ / (2 * lam₂)), Real.sqrt_pos.mpr (by positivity),
    strictMonoOn_radialProfile_Icc hlam₁ hlam₂, strictAntiOn_radialProfile_Ici hlam₁ hlam₂⟩

/-- Global radial maximum at $R = \sqrt{\lambda_1 / (2\lambda_2)}$ for
$\lambda_1, \lambda_2 > 0$. -/
theorem radialProfile_le_mode {lam₁ lam₂ r : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hr : 0 ≤ r) :
    radialProfile lam₁ lam₂ r ≤ radialProfile lam₁ lam₂ (√(lam₁ / (2 * lam₂))) := by
  set R : ℝ := √(lam₁ / (2 * lam₂))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  rcases le_total r R with h | h
  · exact (strictMonoOn_radialProfile_Icc hlam₁ hlam₂).monotoneOn ⟨hr, h⟩ ⟨hR, le_rfl⟩ h
  · exact (strictAntiOn_radialProfile_Ici hlam₁ hlam₂).antitoneOn le_rfl h h

/-- **Monotonic decay for $\lambda_1 \le 0$** (`ms.tex:74-75`): when $\lambda_1 \le 0$ and
$\lambda_2 > 0$, the radial density decays strictly monotonically from $r = 0$. -/
theorem strictAntiOn_radialProfile_of_nonpos {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≤ 0)
    (hlam₂ : 0 < lam₂) :
    StrictAntiOn (radialProfile lam₁ lam₂) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul (continuous_id.pow 4)))).continuousOn
  · intro r hr
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    rw [(hasDerivAt_radialProfile lam₁ lam₂ r).deriv]
    have hneg : 2 * lam₁ * r - 4 * lam₂ * r ^ 3 < 0 := by
      have h1 : 2 * lam₁ * r ≤ 0 := by nlinarith
      have h2 : 0 < 4 * lam₂ * r ^ 3 := by positivity
      linarith
    exact mul_neg_of_neg_of_pos hneg (radialProfile_pos lam₁ lam₂ r)

/-- Relative density ratio in the $(\alpha, R)$ parameterization (Eq. (2), `ms.tex:85-90`):
for any $\mathbf{x}_R$ on the mode sphere $\|\mathbf{x}_R\| = R$,
$$\frac{p_{\alpha, R}(\mathbf{x})}{p_{\alpha, R}(\mathbf{x}_R)}
  = \exp\left(-\frac{\alpha}{2 R^4}(\|\mathbf{x}\|^2 - R^2)^2\right).$$ -/
theorem annularDensityAlphaR_div_mode {D : ℕ} (hD : 1 ≤ D) {α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (x xR : EuclideanSpace ℝ (Fin D)) (hxR : ‖xR‖ = R) :
    annularDensityAlphaR D α R x / annularDensityAlphaR D α R xR =
      Real.exp (-(α / (2 * R ^ 4)) * (‖x‖ ^ 2 - R ^ 2) ^ 2) := by
  have hlam₂ : 0 < α / (2 * R ^ 4) := by positivity
  have hZ : (normConst D (α / R ^ 2) (α / (2 * R ^ 4)))⁻¹ ≠ 0 :=
    inv_ne_zero (normConst_pos hD hlam₂ _).ne'
  rw [annularDensityAlphaR_eq_exp, annularDensityAlphaR_eq_exp,
    mul_div_mul_left _ _ hZ, ← Real.exp_sub, hxR]
  congr 1
  field_simp [hR.ne']
  ring

/-- Ring-thickness monotonicity (`ms.tex:90`): as $\alpha$ increases, the relative density away
from the mode sphere $\|\mathbf{x}\| = R$ strictly decreases, sharpening the ring. -/
theorem annularDensityAlphaR_ratio_strictAnti_alpha {D : ℕ} (hD : 1 ≤ D) {R α₁ α₂ : ℝ}
    (hR : 0 < R) (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    {x xR : EuclideanSpace ℝ (Fin D)} (hxR : ‖xR‖ = R) (hne : ‖x‖ ≠ R) :
    annularDensityAlphaR D α₂ R x / annularDensityAlphaR D α₂ R xR <
      annularDensityAlphaR D α₁ R x / annularDensityAlphaR D α₁ R xR := by
  rw [annularDensityAlphaR_div_mode hD (hα₁.trans hα) hR x xR hxR,
    annularDensityAlphaR_div_mode hD hα₁ hR x xR hxR, Real.exp_lt_exp]
  have hsq_ne : ‖x‖ ^ 2 - R ^ 2 ≠ 0 := by
    intro h
    have heq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp h
    have hnorm : ‖x‖ = R := by nlinarith [norm_nonneg x]
    exact hne hnorm
  have hpos : 0 < (‖x‖ ^ 2 - R ^ 2) ^ 2 := sq_pos_of_ne_zero hsq_ne
  have hdiv : α₁ / (2 * R ^ 4) < α₂ / (2 * R ^ 4) := div_lt_div_of_pos_right hα (by positivity)
  nlinarith

/-! ### 5. Maximum entropy optimality (`ms.tex:54-70`) -/

/-- Pointwise Gibbs inequality: for $q \ge 0$ and $p > 0$,
$q \log p - q \log q \le p - q$, with equality if and only if $q = p$. -/
private theorem gibbs_pointwise_le {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    q * Real.log p - q * Real.log q ≤ p - q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [hp.le]
  · have hlog : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq_pos)
    rw [Real.log_div hp.ne' hq_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
    have hcancel : q * (p / q - 1) = p - q := by field_simp [hq_pos.ne']
    linarith

/-- Strict pointwise Gibbs inequality when $q \ge 0$, $p > 0$, and $q \ne p$. -/
private theorem gibbs_pointwise_lt {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hne : q ≠ p) :
    q * Real.log p - q * Real.log q < p - q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simpa using hp
  · have hdiv_ne : p / q ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq hq_pos.ne').mp h).symm
    have hlog : Real.log (p / q) < p / q - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp hq_pos) hdiv_ne
    rw [Real.log_div hp.ne' hq_pos.ne'] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hq_pos
    have hcancel : q * (p / q - 1) = p - q := by field_simp [hq_pos.ne']
    linarith

/-- **Maximum Entropy Optimality of the Quartic Exponential Distribution** (`ms.tex:54-70`):
among all probability densities $q$ on $\mathbb{R}^D$ ($D \ge 1$) satisfying the second- and
fourth-moment constraints $\mathbb{E}_q[\|\mathbf{x}\|^2] = \mathbb{E}_p[\|\mathbf{x}\|^2]$ and
$\mathbb{E}_q[\|\mathbf{x}\|^4] = \mathbb{E}_p[\|\mathbf{x}\|^4]$ with finite entropy, the
quartic exponential density $p = \mathrm{annularDensity}\ D\ \lambda_1\ \lambda_2$ maximizes
differential entropy: $H(q) \le H(p)$. -/
theorem differentialEntropy_le_annularDensity {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ)
    {q : EuclideanSpace ℝ (Fin D) → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_int : Integrable q)
    (hq_one : ∫ x, q x = 1)
    (hq_m2 : Integrable (fun x ↦ ‖x‖ ^ 2 * q x))
    (hq_m4 : Integrable (fun x ↦ ‖x‖ ^ 4 * q x))
    (hq_ent : Integrable (fun x ↦ q x * Real.log (q x)))
    (hm2 : ∫ x, ‖x‖ ^ 2 * q x = ∫ x, ‖x‖ ^ 2 * annularDensity D lam₁ lam₂ x)
    (hm4 : ∫ x, ‖x‖ ^ 4 * q x = ∫ x, ‖x‖ ^ 4 * annularDensity D lam₁ lam₂ x) :
    differentialEntropy q ≤ differentialEntropy (annularDensity D lam₁ lam₂) := by
  set p := annularDensity D lam₁ lam₂
  have hZ : 0 < normConst D lam₁ lam₂ := normConst_pos hD hlam₂ lam₁
  have hp_pos : ∀ x, 0 < p x := annularDensity_pos hD hlam₂ lam₁
  have hlogp : ∀ x, Real.log (p x) =
      lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4 - Real.log (normConst D lam₁ lam₂) := by
    intro x
    simp only [p, annularDensity_def, unnormAnnular_def]
    rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  have hq_logp_eq : ∀ x, q x * Real.log (p x) =
      lam₁ * (‖x‖ ^ 2 * q x) - lam₂ * (‖x‖ ^ 4 * q x) -
        Real.log (normConst D lam₁ lam₂) * q x := by
    intro x; rw [hlogp x]; ring
  have hp_logp_eq : ∀ x, p x * Real.log (p x) =
      lam₁ * (‖x‖ ^ 2 * p x) - lam₂ * (‖x‖ ^ 4 * p x) -
        Real.log (normConst D lam₁ lam₂) * p x := by
    intro x; rw [hlogp x]; ring
  have hp_int : Integrable p := integrable_annularDensity hD hlam₂ lam₁
  have hp_m2 : Integrable (fun x ↦ ‖x‖ ^ 2 * p x) := by
    have h := (integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ 2).const_mul
      (normConst D lam₁ lam₂)⁻¹
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [p, annularDensity_def]; ring
  have hp_m4 : Integrable (fun x ↦ ‖x‖ ^ 4 * p x) := by
    have h := (integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ 4).const_mul
      (normConst D lam₁ lam₂)⁻¹
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [p, annularDensity_def]; ring
  have hq_sub1 : Integrable (fun x ↦ lam₁ * (‖x‖ ^ 2 * q x) - lam₂ * (‖x‖ ^ 4 * q x)) :=
    (hq_m2.const_mul lam₁).sub (hq_m4.const_mul lam₂)
  have hp_sub1 : Integrable (fun x ↦ lam₁ * (‖x‖ ^ 2 * p x) - lam₂ * (‖x‖ ^ 4 * p x)) :=
    (hp_m2.const_mul lam₁).sub (hp_m4.const_mul lam₂)
  have hq_logp_int : Integrable (fun x ↦ q x * Real.log (p x)) :=
    (hq_sub1.sub (hq_int.const_mul (Real.log (normConst D lam₁ lam₂)))).congr
      (Filter.Eventually.of_forall fun x ↦ (hq_logp_eq x).symm)
  have hp_logp_int : Integrable (fun x ↦ p x * Real.log (p x)) :=
    (hp_sub1.sub (hp_int.const_mul (Real.log (normConst D lam₁ lam₂)))).congr
      (Filter.Eventually.of_forall fun x ↦ (hp_logp_eq x).symm)
  have hcross : (∫ x, q x * Real.log (p x)) = ∫ x, p x * Real.log (p x) := by
    calc
      ∫ x, q x * Real.log (p x)
        = ∫ x, (lam₁ * (‖x‖ ^ 2 * q x) - lam₂ * (‖x‖ ^ 4 * q x) -
            Real.log (normConst D lam₁ lam₂) * q x) :=
          integral_congr_ae (Filter.Eventually.of_forall hq_logp_eq)
      _ = lam₁ * (∫ x, ‖x‖ ^ 2 * q x) - lam₂ * (∫ x, ‖x‖ ^ 4 * q x) -
            Real.log (normConst D lam₁ lam₂) * (∫ x, q x) := by
          rw [integral_sub hq_sub1 (hq_int.const_mul _),
              integral_sub (hq_m2.const_mul lam₁) (hq_m4.const_mul lam₂),
              integral_const_mul, integral_const_mul, integral_const_mul]
      _ = lam₁ * (∫ x, ‖x‖ ^ 2 * p x) - lam₂ * (∫ x, ‖x‖ ^ 4 * p x) -
            Real.log (normConst D lam₁ lam₂) * (∫ x, p x) := by
          rw [hm2, hm4, hq_one, integral_annularDensity_eq_one hD hlam₂ lam₁]
      _ = ∫ x, (lam₁ * (‖x‖ ^ 2 * p x) - lam₂ * (‖x‖ ^ 4 * p x) -
            Real.log (normConst D lam₁ lam₂) * p x) := by
          rw [integral_sub hp_sub1 (hp_int.const_mul _),
              integral_sub (hp_m2.const_mul lam₁) (hp_m4.const_mul lam₂),
              integral_const_mul, integral_const_mul, integral_const_mul]
      _ = ∫ x, p x * Real.log (p x) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hp_logp_eq x).symm)
  have hmono : (∫ x, (q x * Real.log (p x) - q x * Real.log (q x))) ≤ ∫ x, (p x - q x) :=
    integral_mono (hq_logp_int.sub hq_ent) (hp_int.sub hq_int)
      (fun x ↦ gibbs_pointwise_le (hq_nonneg x) (hp_pos x))
  rw [integral_sub hq_logp_int hq_ent, integral_sub hp_int hq_int,
    integral_annularDensity_eq_one hD hlam₂ lam₁, hq_one, sub_self, hcross] at hmono
  rw [differentialEntropy_def, differentialEntropy_def]
  linarith

/-- Uniqueness of the maximum-entropy maximizer: under the moment constraints of
`differentialEntropy_le_annularDensity`, equality $H(q) = H(p)$ holds if and only if
$q = p$ almost everywhere. -/
theorem differentialEntropy_eq_annularDensity_iff {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ)
    {q : EuclideanSpace ℝ (Fin D) → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_int : Integrable q)
    (hq_one : ∫ x, q x = 1)
    (hq_m2 : Integrable (fun x ↦ ‖x‖ ^ 2 * q x))
    (hq_m4 : Integrable (fun x ↦ ‖x‖ ^ 4 * q x))
    (hq_ent : Integrable (fun x ↦ q x * Real.log (q x)))
    (hm2 : ∫ x, ‖x‖ ^ 2 * q x = ∫ x, ‖x‖ ^ 2 * annularDensity D lam₁ lam₂ x)
    (hm4 : ∫ x, ‖x‖ ^ 4 * q x = ∫ x, ‖x‖ ^ 4 * annularDensity D lam₁ lam₂ x) :
    differentialEntropy q = differentialEntropy (annularDensity D lam₁ lam₂) ↔
      q =ᵐ[volume] annularDensity D lam₁ lam₂ := by
  set p := annularDensity D lam₁ lam₂
  constructor
  · intro heq
    have hZ : 0 < normConst D lam₁ lam₂ := normConst_pos hD hlam₂ lam₁
    have hp_pos : ∀ x, 0 < p x := annularDensity_pos hD hlam₂ lam₁
    have hlogp : ∀ x, Real.log (p x) =
        lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4 - Real.log (normConst D lam₁ lam₂) := by
      intro x
      simp only [p, annularDensity_def, unnormAnnular_def]
      rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
    have hq_logp_eq : ∀ x, q x * Real.log (p x) =
        lam₁ * (‖x‖ ^ 2 * q x) - lam₂ * (‖x‖ ^ 4 * q x) -
          Real.log (normConst D lam₁ lam₂) * q x := by
      intro x; rw [hlogp x]; ring
    have hp_logp_eq : ∀ x, p x * Real.log (p x) =
        lam₁ * (‖x‖ ^ 2 * p x) - lam₂ * (‖x‖ ^ 4 * p x) -
          Real.log (normConst D lam₁ lam₂) * p x := by
      intro x; rw [hlogp x]; ring
    have hp_int : Integrable p := integrable_annularDensity hD hlam₂ lam₁
    have hp_m2 : Integrable (fun x ↦ ‖x‖ ^ 2 * p x) := by
      have h := (integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ 2).const_mul
        (normConst D lam₁ lam₂)⁻¹
      exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp only [p, annularDensity_def]; ring)
    have hp_m4 : Integrable (fun x ↦ ‖x‖ ^ 4 * p x) := by
      have h := (integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ 4).const_mul
        (normConst D lam₁ lam₂)⁻¹
      exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp only [p, annularDensity_def]; ring)
    have hq_sub1 : Integrable (fun x ↦ lam₁ * (‖x‖ ^ 2 * q x) - lam₂ * (‖x‖ ^ 4 * q x)) :=
      (hq_m2.const_mul lam₁).sub (hq_m4.const_mul lam₂)
    have hp_sub1 : Integrable (fun x ↦ lam₁ * (‖x‖ ^ 2 * p x) - lam₂ * (‖x‖ ^ 4 * p x)) :=
      (hp_m2.const_mul lam₁).sub (hp_m4.const_mul lam₂)
    have hq_logp_int : Integrable (fun x ↦ q x * Real.log (p x)) :=
      (hq_sub1.sub (hq_int.const_mul (Real.log (normConst D lam₁ lam₂)))).congr
        (Filter.Eventually.of_forall fun x ↦ (hq_logp_eq x).symm)
    have hcross : (∫ x, q x * Real.log (p x)) = ∫ x, p x * Real.log (p x) := by
      calc
        ∫ x, q x * Real.log (p x)
          = lam₁ * (∫ x, ‖x‖ ^ 2 * q x) - lam₂ * (∫ x, ‖x‖ ^ 4 * q x) -
              Real.log (normConst D lam₁ lam₂) * (∫ x, q x) := by
            rw [integral_congr_ae (Filter.Eventually.of_forall hq_logp_eq),
              integral_sub hq_sub1 (hq_int.const_mul _),
              integral_sub (hq_m2.const_mul lam₁) (hq_m4.const_mul lam₂),
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ = lam₁ * (∫ x, ‖x‖ ^ 2 * p x) - lam₂ * (∫ x, ‖x‖ ^ 4 * p x) -
              Real.log (normConst D lam₁ lam₂) * (∫ x, p x) := by
            rw [hm2, hm4, hq_one, integral_annularDensity_eq_one hD hlam₂ lam₁]
        _ = ∫ x, p x * Real.log (p x) := by
            rw [integral_congr_ae (Filter.Eventually.of_forall hp_logp_eq),
              integral_sub hp_sub1 (hp_int.const_mul _),
              integral_sub (hp_m2.const_mul lam₁) (hp_m4.const_mul lam₂),
              integral_const_mul, integral_const_mul, integral_const_mul]
    set g : EuclideanSpace ℝ (Fin D) → ℝ :=
      fun x ↦ (p x - q x) - (q x * Real.log (p x) - q x * Real.log (q x))
    have hg_nonneg : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun x ↦
      sub_nonneg.mpr (gibbs_pointwise_le (hq_nonneg x) (hp_pos x))
    have hpq_int : Integrable (fun x ↦ p x - q x) := hp_int.sub hq_int
    have hkl_int : Integrable (fun x ↦ q x * Real.log (p x) - q x * Real.log (q x)) :=
      hq_logp_int.sub hq_ent
    have hg_int : Integrable g := hpq_int.sub hkl_int
    have hg_zero : ∫ x, g x = 0 := by
      simp only [g]
      rw [integral_sub hpq_int hkl_int,
        integral_sub hp_int hq_int, integral_sub hq_logp_int hq_ent,
        integral_annularDensity_eq_one hD hlam₂ lam₁, hq_one, sub_self, hcross]
      rw [differentialEntropy_def, differentialEntropy_def] at heq
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
    filter_upwards [hae] with x hx
    by_contra hne
    have hlt := gibbs_pointwise_lt (hq_nonneg x) (hp_pos x) hne
    have hgx : g x = 0 := hx
    simp only [g] at hgx
    linarith
  · intro hae
    rw [differentialEntropy_def, differentialEntropy_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

end Papers.arxiv_2210_04221
