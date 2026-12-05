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

public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder
public import Papers.arxiv_2210_04221.ConditionalMarginal
public import Papers.arxiv_2210_04221.Defs
public import Papers.arxiv_2210_04221.Normalization
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Differential Entropy, Radial Moments, and Closed-Form Marginal

This module formalizes Section 1.3 of Christopher K I Williams, *The Elliptical Quartic Exponential
Distribution: An Annular Distribution Obtained via Maximum Entropy* (`arXiv:2210.04221v1`,
`ms.tex:229-245`), together with the closed-form 1D marginal combining Sections 1.2 and 1.5
(`ms.tex:292-298`):

* **Negative log-density and differential entropy (Eq. (10), `ms.tex:231-236`)**:
  `neg_log_annularDensity` and `differentialEntropy_annularDensity_eq`, proving
  $$H(p) = \lambda_2 \mathbb{E}_p[r^4] - \lambda_1 \mathbb{E}_p[r^2]
    + \log Z_D(\lambda_1, \lambda_2).$$
* **Case 1 erratum disproof and sharp repair for radial moments (Eq. (11), `ms.tex:238-241`)**:
  the compiled Eq. (11) omits the normalizing factor $1 / Z_D(\lambda_1, \lambda_2)$. We disprove
  the literal identity (`erratum_eq11_radialMoment_ne`, `erratum_eq11_radialMoment_false`) at
  $(D, \lambda_1, \lambda_2) = (2, 0, 1)$ where $Z_2(0, 1) = \pi^{3/2} / 2 > 1$, and prove the
  sharp repaired spherical-shell formula (`radialMoment_eq_spherical_integral`).
* **Evaluation via $y = r^2$ and Gradshteyn--Ryzhik 3.462.1 (`ms.tex:242-244`)**:
  `radialMoment_eq_half_y`, `radialMoment_eq_parabolicCylinder`,
  `radialMoment_eq_ratio_parabolicCylinder`, explicit $k = 2$ and $k = 4$ moments
  (`radialMoment_two_eq_parabolicCylinder`, `radialMoment_four_eq_parabolicCylinder`), and the
  resulting closed-form entropy (`differentialEntropy_annularDensity_eq_parabolicCylinder`).
* **Closed-form 1D marginal (`ms.tex:292-298`)**:
  `marginal2D_eq_parabolicCylinder`, combining `marginal2D_eq_normConst_one` with the $D = 1$
  parabolic cylinder formula `normConst_one_eq_parabolicCylinder`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2210_04221

/-! ### 1. Negative log-density, radial moments, and entropy (Eq. (10)) -/

/-- Negative log-density identity (`ms.tex:231-232`): for $D \ge 1$ and $\lambda_2 > 0$,
$$-\log p(\mathbf{x}) = \lambda_2 (\mathbf{x}^\top \mathbf{x})^2 - \lambda_1 (\mathbf{x}^\top
  \mathbf{x}) + \log Z_D(\lambda_1, \lambda_2).$$ -/
theorem neg_log_annularDensity {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    -Real.log (annularDensity D lam₁ lam₂ x) =
      lam₂ * (‖x‖ ^ 2) ^ 2 - lam₁ * ‖x‖ ^ 2 + Real.log (normConst D lam₁ lam₂) := by
  have hZ : 0 < normConst D lam₁ lam₂ := normConst_pos hD hlam₂ lam₁
  rw [annularDensity_def, unnormAnnular_def,
    Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- The $k$-th radial moment $\mathbb{E}_p[r^k] = \int_{\mathbb{R}^D} \|\mathbf{x}\|^k
p(\mathbf{x})\,d\mathbf{x}$ of the quartic exponential distribution (`ms.tex:235-241`). -/
def radialMoment (D k : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ k * annularDensity D lam₁ lam₂ x

/-- Unfolding lemma for `radialMoment`. -/
theorem radialMoment_def (D k : ℕ) (lam₁ lam₂ : ℝ) :
    radialMoment D k lam₁ lam₂ =
      ∫ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ k * annularDensity D lam₁ lam₂ x := by
  rfl

/-- Integrability of $\mathbf{x} \mapsto \|\mathbf{x}\|^k p(\mathbf{x})$ for $D \ge 1$ and
$\lambda_2 > 0$. -/
theorem integrable_pow_norm_mul_annularDensity {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ k * annularDensity D lam₁ lam₂ x) := by
  have h := (integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ k).const_mul
    (normConst D lam₁ lam₂)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [annularDensity_def]
  ring

/-- Strict positivity of every radial moment $\mathbb{E}_p[r^k] > 0$ for $D \ge 1$ and
$\lambda_2 > 0$. -/
theorem radialMoment_pos {D : ℕ} (hD : 1 ≤ D) (k : ℕ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    0 < radialMoment D k lam₁ lam₂ := by
  rw [radialMoment_def]
  set e₀ : EuclideanSpace ℝ (Fin D) :=
    WithLp.toLp 2 (fun i : Fin D ↦ if i.val = 0 then (1 : ℝ) else 0)
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin D, ‖e₀ i‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hD⟩]
      · simp [e₀]
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [e₀, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦
      ‖x‖ ^ k * annularDensity D lam₁ lam₂ x) := by
    have hfun : annularDensity D lam₁ lam₂ = fun x ↦
        (normConst D lam₁ lam₂)⁻¹ * Real.exp (lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4) :=
      funext fun x ↦ by rw [annularDensity_def, unnormAnnular_def]
    have hdens : Continuous (annularDensity D lam₁ lam₂) := by
      rw [hfun]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_norm.pow 2)).sub
          (continuous_const.mul (continuous_norm.pow 4))))
    exact (continuous_norm.pow k).mul hdens
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (integrable_pow_norm_mul_annularDensity hD hlam₂ lam₁ k)
    (fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg x) k) (annularDensity_pos hD hlam₂ lam₁ x).le)
    (by
      have hpos : 0 < ‖e₀‖ ^ k * annularDensity D lam₁ lam₂ e₀ := by
        rw [he₀, one_pow, one_mul]
        exact annularDensity_pos hD hlam₂ lam₁ e₀
      exact hpos.ne')

/-- **Differential Entropy Formula (Eq. (10), `ms.tex:234-236`)**: for $D \ge 1$ and
$\lambda_2 > 0$,
$$H(p) = \lambda_2 \mathbb{E}_p[r^4] - \lambda_1 \mathbb{E}_p[r^2]
  + \log Z_D(\lambda_1, \lambda_2).$$ -/
theorem differentialEntropy_annularDensity_eq {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    differentialEntropy (annularDensity D lam₁ lam₂) =
      lam₂ * radialMoment D 4 lam₁ lam₂ - lam₁ * radialMoment D 2 lam₁ lam₂ +
        Real.log (normConst D lam₁ lam₂) := by
  set p := annularDensity D lam₁ lam₂
  have hneg : ∀ x : EuclideanSpace ℝ (Fin D),
      -(p x * Real.log (p x)) =
        lam₂ * (‖x‖ ^ 4 * p x) - lam₁ * (‖x‖ ^ 2 * p x) +
          Real.log (normConst D lam₁ lam₂) * p x := by
    intro x
    have hlog := neg_log_annularDensity hD hlam₂ lam₁ x
    calc
      -(p x * Real.log (p x)) = p x * (-Real.log (p x)) := by ring
      _ = p x * (lam₂ * (‖x‖ ^ 2) ^ 2 - lam₁ * ‖x‖ ^ 2 + Real.log (normConst D lam₁ lam₂)) := by
          rw [hlog]
      _ = lam₂ * (‖x‖ ^ 4 * p x) - lam₁ * (‖x‖ ^ 2 * p x) +
            Real.log (normConst D lam₁ lam₂) * p x := by ring
  have hm4 : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 4 * p x) :=
    integrable_pow_norm_mul_annularDensity hD hlam₂ lam₁ 4
  have hm2 : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2 * p x) :=
    integrable_pow_norm_mul_annularDensity hD hlam₂ lam₁ 2
  have hp : Integrable p := integrable_annularDensity hD hlam₂ lam₁
  have hsub : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      lam₂ * (‖x‖ ^ 4 * p x) - lam₁ * (‖x‖ ^ 2 * p x)) :=
    (hm4.const_mul lam₂).sub (hm2.const_mul lam₁)
  rw [differentialEntropy_def, ← integral_neg]
  calc
    (∫ x : EuclideanSpace ℝ (Fin D), -(p x * Real.log (p x)))
      = ∫ x : EuclideanSpace ℝ (Fin D),
          (lam₂ * (‖x‖ ^ 4 * p x) - lam₁ * (‖x‖ ^ 2 * p x) +
            Real.log (normConst D lam₁ lam₂) * p x) :=
        integral_congr_ae (Filter.Eventually.of_forall hneg)
    _ = (∫ x : EuclideanSpace ℝ (Fin D),
            (lam₂ * (‖x‖ ^ 4 * p x) - lam₁ * (‖x‖ ^ 2 * p x))) +
          ∫ x : EuclideanSpace ℝ (Fin D), Real.log (normConst D lam₁ lam₂) * p x :=
        integral_add hsub (hp.const_mul _)
    _ = (lam₂ * (∫ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ 4 * p x) -
            lam₁ * (∫ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ 2 * p x)) +
          Real.log (normConst D lam₁ lam₂) * (∫ x : EuclideanSpace ℝ (Fin D), p x) := by
        rw [integral_sub (hm4.const_mul lam₂) (hm2.const_mul lam₁),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ = lam₂ * radialMoment D 4 lam₁ lam₂ - lam₁ * radialMoment D 2 lam₁ lam₂ +
          Real.log (normConst D lam₁ lam₂) := by
        rw [integral_annularDensity_eq_one hD hlam₂ lam₁, mul_one,
          ← radialMoment_def, ← radialMoment_def]

/-! ### 2. Case 1 erratum disproof and sharp repair for Eq. (11) (`ms.tex:238-241`) -/

/-- **Sharp repair of Eq. (11) (`ms.tex:238-241`)**: the $k$-th radial moment requires dividing
by the normalization constant $Z_D(\lambda_1, \lambda_2)$:
$$\mathbb{E}_p[r^k] = \frac{S_{D-1}}{Z_D(\lambda_1, \lambda_2)}
  \int_0^\infty r^{k + D - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr.$$ -/
theorem radialMoment_eq_spherical_integral {D : ℕ} (hD : 1 ≤ D) (k : ℕ) (lam₁ lam₂ : ℝ) :
    radialMoment D k lam₁ lam₂ =
      (normConst D lam₁ lam₂)⁻¹ * TauCeti.roundSphereVolume (D - 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (k + D - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
  rw [radialMoment_def]
  have hfactor :
      (∫ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ k * annularDensity D lam₁ lam₂ x) =
        (normConst D lam₁ lam₂)⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ k * radialProfile lam₁ lam₂ ‖x‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [annularDensity_def, unnormAnnular_eq_radialProfile]
    ring
  rw [hfactor, integral_radial_eq_roundSphereVolume_mul hD
    (fun r ↦ r ^ k * radialProfile lam₁ lam₂ r)]
  have hexp : k + D - 1 = (D - 1) + k := by omega
  have hcongr :
      (∫ r in Ioi (0 : ℝ), r ^ (D - 1) * (r ^ k * radialProfile lam₁ lam₂ r)) =
        ∫ r in Ioi (0 : ℝ), r ^ (k + D - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [hexp, pow_add, radialProfile_def]
    ring
  rw [hcongr, mul_assoc]

/-- **Case 1 Erratum Disproof (Eq. (11), `ms.tex:238-241`)**: the literal compiled Eq. (11)
omits the factor $1 / Z_D(\lambda_1, \lambda_2)$ and therefore fails for every $k \in \mathbb{N}$
at the genuine parameter point $(D, \lambda_1, \lambda_2) = (2, 0, 1)$, where
$Z_2(0, 1) = \pi^{3 / 2} / 2 > 1$. -/
theorem erratum_eq11_radialMoment_ne (k : ℕ) :
    radialMoment 2 k 0 1 ≠
      TauCeti.roundSphereVolume (2 - 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (k + 2 - 1) * Real.exp (0 * r ^ 2 - 1 * r ^ 4) := by
  intro heq
  have hrep := radialMoment_eq_spherical_integral (D := 2) (by decide) k 0 1
  have hZ_gt : 1 < normConst 2 0 1 := normConst_two_zero_one_gt_one
  have hZ_pos : 0 < normConst 2 0 1 := zero_lt_one.trans hZ_gt
  have hmom_pos : 0 < radialMoment 2 k 0 1 := radialMoment_pos (by decide) k one_pos 0
  have hmul : normConst 2 0 1 * radialMoment 2 k 0 1 =
      TauCeti.roundSphereVolume (2 - 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (k + 2 - 1) * Real.exp (0 * r ^ 2 - 1 * r ^ 4) := by
    rw [hrep]
    field_simp [hZ_pos.ne']
  have hEq : normConst 2 0 1 * radialMoment 2 k 0 1 = radialMoment 2 k 0 1 := by
    rw [hmul, ← heq]
  nlinarith

/-- Universal negation of literal Eq. (11) (`ms.tex:238-241`) for any fixed moment order
$k \in \mathbb{N}$ (in particular $k = 2$ and $k = 4$). -/
theorem erratum_eq11_radialMoment_false (k : ℕ) :
    ¬ ∀ (D : ℕ), 1 ≤ D → ∀ (lam₁ lam₂ : ℝ), 0 < lam₂ →
      radialMoment D k lam₁ lam₂ =
        TauCeti.roundSphereVolume (D - 1) *
          ∫ r in Ioi (0 : ℝ), r ^ (k + D - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
  intro h
  exact erratum_eq11_radialMoment_ne k (h 2 (by decide) 0 1 one_pos)

/-! ### 3. Evaluation of radial moments and entropy via Eq. (7) (`ms.tex:242-244`) -/

/-- Substitution $y = r^2$ for the $k$-th radial moment (`ms.tex:242-244`):
$$\mathbb{E}_p[r^k] = \frac{S_{D-1}}{2 Z_D(\lambda_1, \lambda_2)}
  \int_0^\infty y^{(k + D) / 2 - 1} e^{\lambda_1 y - \lambda_2 y^2}\,dy.$$ -/
theorem radialMoment_eq_half_y {D : ℕ} (hD : 1 ≤ D) (k : ℕ) (lam₁ lam₂ : ℝ) :
    radialMoment D k lam₁ lam₂ =
      (TauCeti.roundSphereVolume (D - 1) / (2 * normConst D lam₁ lam₂)) *
        ∫ y in Ioi (0 : ℝ),
          y ^ (((k + D : ℕ) : ℝ) / 2 - 1) * Real.exp (lam₁ * y - lam₂ * y ^ 2) := by
  rw [radialMoment_eq_spherical_integral hD k lam₁ lam₂,
    integral_pow_mul_radialProfile_eq_half_y (m := k + D) (by omega) lam₁ lam₂]
  ring

/-- Evaluation of the $k$-th radial moment via Gradshteyn and Ryzhik 3.462.1 (`ms.tex:242-244`):
$$\mathbb{E}_p[r^k] = \frac{S_{D-1}}{2 Z_D(\lambda_1, \lambda_2)}
  (2 \lambda_2)^{-(k + D) / 4} \Gamma\left(\frac{k + D}{2}\right)
  \exp\left(\frac{\lambda_1^2}{8 \lambda_2}\right)
  D_{-(k + D) / 2}\left(\frac{-\lambda_1}{\sqrt{2 \lambda_2}}\right).$$ -/
theorem radialMoment_eq_parabolicCylinder {D : ℕ} (hD : 1 ≤ D) (k : ℕ)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    radialMoment D k lam₁ lam₂ =
      (TauCeti.roundSphereVolume (D - 1) / (2 * normConst D lam₁ lam₂)) *
        (2 * lam₂) ^ (-((k + D : ℕ) : ℝ) / 4) * Real.Gamma (((k + D : ℕ) : ℝ) / 2) *
        Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
        Real.parabolicCylinderDNeg (((k + D : ℕ) : ℝ) / 2) (-lam₁ / √(2 * lam₂)) := by
  rw [radialMoment_eq_spherical_integral hD k lam₁ lam₂,
    integral_pow_mul_radialProfile_eq_parabolicCylinder (m := k + D) (by omega) hlam₂ lam₁]
  ring

/-- Simplified parabolic-cylinder ratio for the $k$-th radial moment after substituting Eq. (8)
for $Z_D(\lambda_1, \lambda_2)$:
$$\mathbb{E}_p[r^k] = (2 \lambda_2)^{-k / 4}
  \frac{\Gamma((k + D) / 2)}{\Gamma(D / 2)}
  \frac{D_{-(k + D) / 2}(-\lambda_1 / \sqrt{2 \lambda_2})}
       {D_{-D / 2}(-\lambda_1 / \sqrt{2 \lambda_2})}.$$ -/
theorem radialMoment_eq_ratio_parabolicCylinder {D : ℕ} (hD : 1 ≤ D) (k : ℕ)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    radialMoment D k lam₁ lam₂ =
      (2 * lam₂) ^ (-(k : ℝ) / 4) *
        (Real.Gamma (((k + D : ℕ) : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2)) *
        (Real.parabolicCylinderDNeg (((k + D : ℕ) : ℝ) / 2) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
  rw [radialMoment_eq_parabolicCylinder hD k hlam₂ lam₁,
    normConst_eq_parabolicCylinder hD hlam₂ lam₁]
  have h2lam₂ : 0 < 2 * lam₂ := by positivity
  have hS : TauCeti.roundSphereVolume (D - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos (D - 1)).ne'
  have hDpos : (0 : ℝ) < (D : ℝ) / 2 := by positivity
  have hGD : Real.Gamma ((D : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hDpos).ne'
  have hExp : Real.exp (lam₁ ^ 2 / (8 * lam₂)) ≠ 0 := (Real.exp_pos _).ne'
  have hCyl : Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)) ≠ 0 :=
    (Real.parabolicCylinderDNeg_pos hDpos _).ne'
  have hpow : (2 * lam₂) ^ (-((k + D : ℕ) : ℝ) / 4) =
      (2 * lam₂) ^ (-(k : ℝ) / 4) * (2 * lam₂) ^ (-(D : ℝ) / 4) := by
    rw [← Real.rpow_add h2lam₂]
    congr 1
    push_cast
    ring
  have hpowD : (2 * lam₂) ^ (-(D : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos h2lam₂ _).ne'
  rw [hpow]
  field_simp

/-- Closed-form second radial moment $\mathbb{E}_p[r^2]$ (`ms.tex:243`):
$$\mathbb{E}_p[r^2] = \frac{D}{2 \sqrt{2 \lambda_2}}
  \frac{D_{-(D / 2 + 1)}(-\lambda_1 / \sqrt{2 \lambda_2})}
       {D_{-D / 2}(-\lambda_1 / \sqrt{2 \lambda_2})}.$$ -/
theorem radialMoment_two_eq_parabolicCylinder {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    radialMoment D 2 lam₁ lam₂ =
      ((D : ℝ) / (2 * √(2 * lam₂))) *
        (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 1) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
  rw [radialMoment_eq_ratio_parabolicCylinder hD 2 hlam₂ lam₁]
  have h2lam₂ : 0 < 2 * lam₂ := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) / 2 := by positivity
  have hGD : Real.Gamma ((D : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hDpos).ne'
  have harg : (((2 + D : ℕ) : ℝ) / 2) = (D : ℝ) / 2 + 1 := by
    push_cast
    ring
  have hGamma : Real.Gamma ((D : ℝ) / 2 + 1) = ((D : ℝ) / 2) * Real.Gamma ((D : ℝ) / 2) :=
    Real.Gamma_add_one hDpos.ne'
  have hpow : (2 * lam₂) ^ (-((2 : ℕ) : ℝ) / 4) = (√(2 * lam₂))⁻¹ := by
    have hexp : -((2 : ℕ) : ℝ) / 4 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg h2lam₂.le, ← Real.sqrt_eq_rpow]
  rw [harg, hGamma, hpow]
  field_simp

/-- Closed-form fourth radial moment $\mathbb{E}_p[r^4]$ (`ms.tex:243`):
$$\mathbb{E}_p[r^4] = \frac{D (D + 2)}{8 \lambda_2}
  \frac{D_{-(D / 2 + 2)}(-\lambda_1 / \sqrt{2 \lambda_2})}
       {D_{-D / 2}(-\lambda_1 / \sqrt{2 \lambda_2})}.$$ -/
theorem radialMoment_four_eq_parabolicCylinder {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    radialMoment D 4 lam₁ lam₂ =
      ((D : ℝ) * ((D : ℝ) + 2) / (8 * lam₂)) *
        (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 2) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
  rw [radialMoment_eq_ratio_parabolicCylinder hD 4 hlam₂ lam₁]
  have h2lam₂ : 0 < 2 * lam₂ := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) / 2 := by positivity
  have hD1pos : (0 : ℝ) < (D : ℝ) / 2 + 1 := by linarith
  have hGD : Real.Gamma ((D : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hDpos).ne'
  have harg : (((4 + D : ℕ) : ℝ) / 2) = (D : ℝ) / 2 + 2 := by
    push_cast
    ring
  have hGamma : Real.Gamma ((D : ℝ) / 2 + 2) =
      ((D : ℝ) / 2 + 1) * ((D : ℝ) / 2) * Real.Gamma ((D : ℝ) / 2) := by
    have hsplit : (D : ℝ) / 2 + 2 = ((D : ℝ) / 2 + 1) + 1 := by ring
    rw [hsplit, Real.Gamma_add_one hD1pos.ne', Real.Gamma_add_one hDpos.ne', mul_assoc]
  have hpow : (2 * lam₂) ^ (-((4 : ℕ) : ℝ) / 4) = (2 * lam₂)⁻¹ := by
    have hexp : -((4 : ℕ) : ℝ) / 4 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [harg, hGamma, hpow]
  field_simp
  ring

/-- **Closed-Form Differential Entropy via Parabolic Cylinder Functions (`ms.tex:234-244`)**:
substituting `radialMoment_two_eq_parabolicCylinder`, `radialMoment_four_eq_parabolicCylinder`,
and Eq. (8) (`normConst_eq_pi_pow_parabolicCylinder`) into Eq. (10). -/
theorem differentialEntropy_annularDensity_eq_parabolicCylinder {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    differentialEntropy (annularDensity D lam₁ lam₂) =
      ((D : ℝ) * ((D : ℝ) + 2) / 8) *
          (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 2) (-lam₁ / √(2 * lam₂)) /
            Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) -
        (lam₁ * (D : ℝ) / (2 * √(2 * lam₂))) *
          (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 1) (-lam₁ / √(2 * lam₂)) /
            Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) +
        Real.log (Real.pi ^ ((D : ℝ) / 2) * (2 * lam₂) ^ (-(D : ℝ) / 4) *
          Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
  rw [differentialEntropy_annularDensity_eq hD hlam₂ lam₁,
    radialMoment_four_eq_parabolicCylinder hD hlam₂ lam₁,
    radialMoment_two_eq_parabolicCylinder hD hlam₂ lam₁,
    normConst_eq_pi_pow_parabolicCylinder hD hlam₂ lam₁]
  have hlam₂_ne : lam₂ ≠ 0 := hlam₂.ne'
  have hterm4 :
      lam₂ * ((D : ℝ) * ((D : ℝ) + 2) / (8 * lam₂) *
        (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 2) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)))) =
      (D : ℝ) * ((D : ℝ) + 2) / 8 *
        (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 2) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
    field_simp
  have hterm2 :
      lam₁ * ((D : ℝ) / (2 * √(2 * lam₂)) *
        (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 1) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)))) =
      lam₁ * (D : ℝ) / (2 * √(2 * lam₂)) *
        (Real.parabolicCylinderDNeg ((D : ℝ) / 2 + 1) (-lam₁ / √(2 * lam₂)) /
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
    ring
  rw [hterm4, hterm2]

/-! ### 4. Closed-form 1D marginal via Parabolic Cylinder Function (`ms.tex:292-298`) -/

/-- Closed-form expression for the 1D marginal $p(x_1)$ of the 2D annular distribution
(`ms.tex:292-298`), substituting the $D = 1$ parabolic cylinder representation of
$Z_1(\tilde{\lambda}_1, \lambda_2)$ with $\tilde{\lambda}_1 = \lambda_1 - 2\lambda_2 x_1^2$
into Eq. (15). -/
theorem marginal2D_eq_parabolicCylinder {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ x₁ : ℝ) :
    marginal2D lam₁ lam₂ x₁ =
      (normConst 2 lam₁ lam₂)⁻¹ *
        Real.exp (lam₁ * x₁ ^ 2 - lam₂ * x₁ ^ 4) *
        (√Real.pi * (2 * lam₂) ^ (-(1 / 4 : ℝ)) *
          Real.exp ((lam₁ - 2 * lam₂ * x₁ ^ 2) ^ 2 / (8 * lam₂)) *
          Real.parabolicCylinderDNeg (1 / 2)
            (-(lam₁ - 2 * lam₂ * x₁ ^ 2) / √(2 * lam₂))) := by
  rw [marginal2D_eq_normConst_one lam₁ lam₂ x₁,
    normConst_one_eq_parabolicCylinder hlam₂ (lam₁ - 2 * lam₂ * x₁ ^ 2)]

end Papers.arxiv_2210_04221
