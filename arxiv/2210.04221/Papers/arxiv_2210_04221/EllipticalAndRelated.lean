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

public import Papers.arxiv_2210_04221.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Elliptical Quartic Exponential Distribution and Section 1.1 Related Work

This module formalizes the elliptical extension in Section 1 (`ms.tex:102-107`) and Section 1.1
(Related Work, `ms.tex:115-169`) of Christopher K I Williams, *The Elliptical Quartic Exponential
Distribution: An Annular Distribution Obtained via Maximum Entropy* (`arXiv:2210.04221v1`), using
only standard Lean axioms:

* **Elliptical Quartic Exponential distribution** (`ms.tex:102-107`): squared Mahalanobis form
  $(\mathbf{x} - \boldsymbol{\mu})^\top S^{-1} (\mathbf{x} - \boldsymbol{\mu})$, linear
  change-of-variables integration for SPD $S$, elliptical contours, positivity, normalization to
  $1$, and mean $\mathbb{E}[\mathbf{x}] = \boldsymbol{\mu}$.
* **Polynomial exponential families** (`ms.tex:115-145`): univariate polynomial exponential density
  and Matz's symmetric quartic specialization, Urzúa's multivariate homogeneous decomposition
  (Eq. (3)), exact parameter count $(D + k)! / (D! k!) - 1$, and realization of `unnormAnnular` as
  $\exp(-Q(\mathbf{x}))$.
* **Elliptical Gamma distribution** (`ms.tex:152-169`): definition (Eq. (4)), nonnegativity,
  integrability, normalization to $1$, radial derivative, unique mode at $r^2 = b(a - D/2)$ for
  $a > D/2$, and annularity of its radial profile.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2210_04221

/-! ### 1. Elliptical Quartic Exponential distribution (`ms.tex:102-107`) -/

/-- Squared Mahalanobis distance
$(\mathbf{x} - \boldsymbol{\mu})^\top S^{-1} (\mathbf{x} - \boldsymbol{\mu})$ in $\mathbb{R}^D$. -/
def mahalanobisSq {D : ℕ} (S : Matrix (Fin D) (Fin D) ℝ)
    (μ x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (x - μ).ofLp ⬝ᵥ (S⁻¹ *ᵥ (x - μ).ofLp)

/-- Unfolding lemma for `mahalanobisSq`. -/
theorem mahalanobisSq_def {D : ℕ} (S : Matrix (Fin D) (Fin D) ℝ)
    (μ x : EuclideanSpace ℝ (Fin D)) :
    mahalanobisSq S μ x = (x - μ).ofLp ⬝ᵥ (S⁻¹ *ᵥ (x - μ).ofLp) := by rfl

/-- For symmetric positive definite $S$, the squared Mahalanobis distance is nonnegative. -/
theorem mahalanobisSq_nonneg {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef)
    (μ x : EuclideanSpace ℝ (Fin D)) : 0 ≤ mahalanobisSq S μ x := by
  rw [mahalanobisSq_def]
  simpa [star_trivial] using
    (Matrix.posDef_inv_iff.mpr hS).posSemidef.dotProduct_mulVec_nonneg (x - μ).ofLp

/-- At $\boldsymbol{\mu} = \mathbf{0}$ and $S = I$, `mahalanobisSq` reduces to
$\|\mathbf{x}\|^2$. -/
theorem mahalanobisSq_std {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    mahalanobisSq (1 : Matrix (Fin D) (Fin D) ℝ) 0 x = ‖x‖ ^ 2 := by
  have h1inv : (1 : Matrix (Fin D) (Fin D) ℝ)⁻¹ = 1 := by simp
  rw [mahalanobisSq_def, sub_zero, h1inv, Matrix.one_mulVec, norm_sq_eq_dotProduct]

private theorem exists_linearEquiv_mahalanobisSq {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin D)) :
    ∃ e : EuclideanSpace ℝ (Fin D) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D),
      |LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))| =
          √(S.det) ∧
        ∀ y, mahalanobisSq S μ (μ + e y) = ‖y‖ ^ 2 := by
  obtain ⟨C, hC⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hS
  set A : Matrix (Fin D) (Fin D) ℝ := (C : Matrix (Fin D) (Fin D) ℝ)
  set Ainv : Matrix (Fin D) (Fin D) ℝ :=
    ((C⁻¹ : Matrix.GeneralLinearGroup (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ)
  have hA_mul : A * Ainv = 1 := by
    change ((C * C⁻¹ : Matrix.GeneralLinearGroup (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ) = 1; simp
  have hAinv_mul : Ainv * A = 1 := by
    change ((C⁻¹ * C : Matrix.GeneralLinearGroup (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ) = 1; simp
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hAt_inv_A : Aᵀ * S⁻¹ * A = 1 := by
    have h1 : A * (Aᵀ * S⁻¹ * A) = A := by
      calc A * (Aᵀ * S⁻¹ * A) = (A * Aᵀ) * S⁻¹ * A := by simp only [Matrix.mul_assoc]
        _ = S * S⁻¹ * A := by rw [hC]
        _ = A := by rw [hS_inv, Matrix.one_mul]
    calc Aᵀ * S⁻¹ * A = Ainv * (A * (Aᵀ * S⁻¹ * A)) := by
          simp only [← Matrix.mul_assoc, hAinv_mul, Matrix.one_mul]
      _ = 1 := by rw [h1, hAinv_mul]
  let eFun : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) :=
    { toLinearMap := Matrix.toLin' A
      invFun := Matrix.toLin' Ainv
      left_inv := fun v ↦ by
        change Ainv *ᵥ (A *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hAinv_mul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change A *ᵥ (Ainv *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec] }
  let eqE : EuclideanSpace ℝ (Fin D) ≃ₗ[ℝ] (Fin D → ℝ) :=
    (EuclideanSpace.equiv (Fin D) ℝ).toLinearEquiv
  let e := (eqE.trans eFun).trans eqE.symm
  refine ⟨e, ?_, ?_⟩
  · have hconj : (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) =
        (eqE.symm : (Fin D → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) ∘ₗ Matrix.toLin' A ∘ₗ
          (eqE.symm.symm : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] (Fin D → ℝ)) := by ext v i; rfl
    have hdet_sq : S.det = A.det ^ 2 := by rw [← hC, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hconj, LinearMap.det_conj (Matrix.toLin' A) eqE.symm, LinearMap.det_toLin', hdet_sq,
      Real.sqrt_sq_eq_abs]
  · intro y
    have hey : (μ + e y - μ).ofLp = A *ᵥ y.ofLp := by rw [add_sub_cancel_left]; rfl
    rw [mahalanobisSq_def, hey]
    calc (A *ᵥ y.ofLp) ⬝ᵥ (S⁻¹ *ᵥ (A *ᵥ y.ofLp))
        = (y.ofLp ᵥ* Aᵀ) ⬝ᵥ (S⁻¹ *ᵥ (A *ᵥ y.ofLp)) := by rw [Matrix.vecMul_transpose]
      _ = y.ofLp ⬝ᵥ (Aᵀ *ᵥ (S⁻¹ *ᵥ (A *ᵥ y.ofLp))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = y.ofLp ⬝ᵥ ((Aᵀ * S⁻¹ * A) *ᵥ y.ofLp) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y.ofLp ⬝ᵥ y.ofLp := by rw [hAt_inv_A, Matrix.one_mulVec]
      _ = ‖y‖ ^ 2 := (norm_sq_eq_dotProduct y).symm

private theorem integrable_comp_add_linearEquiv_iff {D : ℕ} {F : Type*}
    [NormedAddCommGroup F]
    (e : EuclideanSpace ℝ (Fin D) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) ≠ 0)
    (μ : EuclideanSpace ℝ (Fin D)) (g : EuclideanSpace ℝ (Fin D) → F) :
    Integrable g ↔ Integrable (fun y ↦ g (μ + e y)) := by
  let em := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map em (volume : Measure (EuclideanSpace ℝ (Fin D))) =
      ENNReal.ofReal |(LinearMap.det
        (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)))⁻¹| •
        (volume : Measure (EuclideanSpace ℝ (Fin D))) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc_ne0 : ENNReal.ofReal |(LinearMap.det
      (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)))⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))).ne'
  have hshift : Integrable g ↔ Integrable (fun z ↦ g (μ + z)) :=
    ⟨fun h ↦ h.comp_add_left μ, fun h ↦ by simpa [add_neg_cancel_left] using h.comp_add_left (-μ)⟩
  rw [hshift]
  have hsmul : Integrable (fun z ↦ g (μ + z)) (volume : Measure (EuclideanSpace ℝ (Fin D))) ↔
      Integrable (fun z ↦ g (μ + z))
        (Measure.map em (volume : Measure (EuclideanSpace ℝ (Fin D)))) := by
    rw [hmap, integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top]
  rw [hsmul, integrable_map_equiv]; rfl

private theorem integral_comp_add_linearEquiv {D : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : EuclideanSpace ℝ (Fin D) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) ≠ 0)
    (μ : EuclideanSpace ℝ (Fin D)) (g : EuclideanSpace ℝ (Fin D) → F) :
    (∫ x, g x) =
      |LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))| •
        ∫ y, g (μ + e y) := by
  let em := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map em (volume : Measure (EuclideanSpace ℝ (Fin D))) =
      ENNReal.ofReal |(LinearMap.det
        (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)))⁻¹| •
        (volume : Measure (EuclideanSpace ℝ (Fin D))) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have h1 : (∫ y, g (μ + e y)) =
      |(LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)))⁻¹| •
        ∫ z, g (μ + z) := by
    have heq := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin D))))
      em (fun z ↦ g (μ + z))
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at heq
    exact heq.symm
  rw [h1, integral_add_left_eq_self g μ, smul_smul, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hdet), one_smul]

/-- Integrability of a function of the squared Mahalanobis distance reduces to the standard
radially symmetric case (`ms.tex:102-107`). -/
theorem integrable_comp_mahalanobisSq_iff {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin D)) (f : ℝ → ℝ) :
    Integrable (fun x ↦ f (mahalanobisSq S μ x)) ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦ f (‖y‖ ^ 2)) := by
  obtain ⟨e, hdet, he⟩ := exists_linearEquiv_mahalanobisSq hS μ
  have hdet_ne : LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) ≠ 0 :=
    abs_ne_zero.mp (hdet.trans_ne (Real.sqrt_pos.mpr hS.det_pos).ne')
  rw [integrable_comp_add_linearEquiv_iff e hdet_ne μ]
  simp only [he]

/-- Linear change-of-variables formula for integrating a function of the squared Mahalanobis
distance over $\mathbb{R}^D$ (`ms.tex:102-107`):
$$\int_{\mathbb{R}^D} f\big((\mathbf{x} - \boldsymbol{\mu})^\top S^{-1}
  (\mathbf{x} - \boldsymbol{\mu})\big)\,d\mathbf{x}
  = |S|^{1/2} \int_{\mathbb{R}^D} f(\|\mathbf{y}\|^2)\,d\mathbf{y}.$$ -/
theorem integral_comp_mahalanobisSq {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin D)) (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin D), f (mahalanobisSq S μ x)) =
      √(S.det) * ∫ y : EuclideanSpace ℝ (Fin D), f (‖y‖ ^ 2) := by
  obtain ⟨e, hdet, he⟩ := exists_linearEquiv_mahalanobisSq hS μ
  have hdet_ne : LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) ≠ 0 :=
    abs_ne_zero.mp (hdet.trans_ne (Real.sqrt_pos.mpr hS.det_pos).ne')
  rw [integral_comp_add_linearEquiv e hdet_ne μ, hdet, smul_eq_mul]
  simp only [he]

/-- Elliptical Quartic Exponential probability density on $\mathbb{R}^D$ (`ms.tex:102-107`). -/
def ellipticalQuarticDensity (D : ℕ) (lam₁ lam₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin D)) (S : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (√(S.det) * normConst D lam₁ lam₂)⁻¹ *
    Real.exp (lam₁ * mahalanobisSq S μ x - lam₂ * (mahalanobisSq S μ x) ^ 2)

/-- Unfolding lemma for `ellipticalQuarticDensity`. -/
theorem ellipticalQuarticDensity_def (D : ℕ) (lam₁ lam₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin D)) (S : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ellipticalQuarticDensity D lam₁ lam₂ μ S x =
      (√(S.det) * normConst D lam₁ lam₂)⁻¹ *
        Real.exp (lam₁ * mahalanobisSq S μ x - lam₂ * (mahalanobisSq S μ x) ^ 2) := by rfl

/-- At $\boldsymbol{\mu} = \mathbf{0}$ and $S = I$, `ellipticalQuarticDensity` reduces to
`annularDensity`. -/
theorem ellipticalQuarticDensity_std (D : ℕ) (lam₁ lam₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ellipticalQuarticDensity D lam₁ lam₂ 0 1 x = annularDensity D lam₁ lam₂ x := by
  rw [ellipticalQuarticDensity_def, annularDensity_def, unnormAnnular_def, mahalanobisSq_std,
    Matrix.det_one, Real.sqrt_one, one_mul]
  congr 2; ring

/-- Elliptical contour property (`ms.tex:106-107`): points on the same Mahalanobis ellipsoid have
equal density. -/
theorem ellipticalQuarticDensity_contour {D : ℕ} (lam₁ lam₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin D)) (S : Matrix (Fin D) (Fin D) ℝ)
    {x y : EuclideanSpace ℝ (Fin D)} (h : mahalanobisSq S μ x = mahalanobisSq S μ y) :
    ellipticalQuarticDensity D lam₁ lam₂ μ S x = ellipticalQuarticDensity D lam₁ lam₂ μ S y := by
  rw [ellipticalQuarticDensity_def, ellipticalQuarticDensity_def, h]

/-- Strict positivity of the Elliptical Quartic Exponential density. -/
theorem ellipticalQuarticDensity_pos {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (lam₁ : ℝ) (μ : EuclideanSpace ℝ (Fin D)) {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin D)) : 0 < ellipticalQuarticDensity D lam₁ lam₂ μ S x := by
  rw [ellipticalQuarticDensity_def]
  exact mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hS.det_pos)
    (normConst_pos hD hlam₂ lam₁))) (Real.exp_pos _)

/-- Integrability of the Elliptical Quartic Exponential density. -/
theorem integrable_ellipticalQuarticDensity {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (lam₁ : ℝ) (μ : EuclideanSpace ℝ (Fin D)) {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) :
    Integrable (ellipticalQuarticDensity D lam₁ lam₂ μ S) := by
  have heq : ellipticalQuarticDensity D lam₁ lam₂ μ S =
      fun x ↦ (√(S.det) * normConst D lam₁ lam₂)⁻¹ *
        Real.exp (lam₁ * mahalanobisSq S μ x - lam₂ * (mahalanobisSq S μ x) ^ 2) :=
    funext fun x ↦ ellipticalQuarticDensity_def D lam₁ lam₂ μ S x
  rw [heq]
  refine Integrable.const_mul ?_ _
  rw [integrable_comp_mahalanobisSq_iff hS μ (fun t ↦ Real.exp (lam₁ * t - lam₂ * t ^ 2))]
  have hfun : (fun y : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (lam₁ * ‖y‖ ^ 2 - lam₂ * (‖y‖ ^ 2) ^ 2)) = unnormAnnular lam₁ lam₂ :=
    funext fun y ↦ by rw [unnormAnnular_def]; congr 1; ring
  rw [hfun]; exact integrable_unnormAnnular hD hlam₂ lam₁

/-- Normalization of the Elliptical Quartic Exponential density (`ms.tex:102-107`):
$\int_{\mathbb{R}^D} p(\mathbf{x})\,d\mathbf{x} = 1$. -/
theorem integral_ellipticalQuarticDensity_eq_one {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ}
    (hlam₂ : 0 < lam₂) (lam₁ : ℝ) (μ : EuclideanSpace ℝ (Fin D))
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) :
    (∫ x : EuclideanSpace ℝ (Fin D), ellipticalQuarticDensity D lam₁ lam₂ μ S x) = 1 := by
  have hsqrt : √(S.det) ≠ 0 := (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hZ : normConst D lam₁ lam₂ ≠ 0 := (normConst_pos hD hlam₂ lam₁).ne'
  simp only [ellipticalQuarticDensity_def, integral_const_mul]
  rw [integral_comp_mahalanobisSq hS μ (fun t ↦ Real.exp (lam₁ * t - lam₂ * t ^ 2))]
  have hfun : (fun y : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (lam₁ * ‖y‖ ^ 2 - lam₂ * (‖y‖ ^ 2) ^ 2)) = unnormAnnular lam₁ lam₂ :=
    funext fun y ↦ by rw [unnormAnnular_def]; congr 1; ring
  rw [hfun, ← normConst_def]
  field_simp [hsqrt, hZ]

/-- Mean of the Elliptical Quartic Exponential distribution (`ms.tex:102-104`):
$\mathbb{E}[\mathbf{x}] = \int_{\mathbb{R}^D} p(\mathbf{x})\,\mathbf{x}\,d\mathbf{x}
= \boldsymbol{\mu}$. -/
theorem integral_ellipticalQuarticDensity_mean {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ}
    (hlam₂ : 0 < lam₂) (lam₁ : ℝ) (μ : EuclideanSpace ℝ (Fin D))
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) :
    (∫ x : EuclideanSpace ℝ (Fin D), ellipticalQuarticDensity D lam₁ lam₂ μ S x • x) = μ := by
  obtain ⟨e, hdet, he⟩ := exists_linearEquiv_mahalanobisSq hS μ
  have hsqrt_pos : 0 < √(S.det) := Real.sqrt_pos.mpr hS.det_pos
  have hdet_ne : LinearMap.det (e : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) ≠ 0 :=
    abs_ne_zero.mp (hdet.trans_ne hsqrt_pos.ne')
  rw [integral_comp_add_linearEquiv e hdet_ne μ, hdet]
  have hrew : (fun y : EuclideanSpace ℝ (Fin D) ↦
      ellipticalQuarticDensity D lam₁ lam₂ μ S (μ + e y) • (μ + e y)) =
      fun y ↦ (√(S.det))⁻¹ • (annularDensity D lam₁ lam₂ y • μ +
        annularDensity D lam₁ lam₂ y • e y) := funext fun y ↦ by
    have hpull : ellipticalQuarticDensity D lam₁ lam₂ μ S (μ + e y) =
        (√(S.det))⁻¹ * annularDensity D lam₁ lam₂ y := by
      rw [ellipticalQuarticDensity_def, he y, annularDensity_def, unnormAnnular_def, mul_inv,
        show (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ 4 by ring, mul_assoc]
    rw [hpull, mul_smul, smul_add]
  rw [hrew, integral_smul, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦ annularDensity D lam₁ lam₂ y • μ) :=
    (integrable_annularDensity hD hlam₂ lam₁).smul_const μ
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦
      annularDensity D lam₁ lam₂ y • e y) := by
    let eCLM := e.toContinuousLinearEquiv.toContinuousLinearMap
    refine ((integrable_pow_norm_mul_unnormAnnular hD hlam₂ lam₁ 1).const_mul
      (‖eCLM‖ * (normConst D lam₁ lam₂)⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · have hcont_p : Continuous (annularDensity D lam₁ lam₂) := by
        rw [show annularDensity D lam₁ lam₂ = fun y ↦ (normConst D lam₁ lam₂)⁻¹ *
            Real.exp (lam₁ * ‖y‖ ^ 2 - lam₂ * ‖y‖ ^ 4) from
          funext fun y ↦ by rw [annularDensity_def, unnormAnnular_def]]
        exact continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_norm.pow 2)).sub
            (continuous_const.mul (continuous_norm.pow 4))))
      exact (hcont_p.smul eCLM.continuous).aestronglyMeasurable
    · have hp_pos : 0 ≤ annularDensity D lam₁ lam₂ y := (annularDensity_pos hD hlam₂ lam₁ y).le
      rw [norm_smul, Real.norm_of_nonneg hp_pos]
      calc annularDensity D lam₁ lam₂ y * ‖e y‖
          ≤ annularDensity D lam₁ lam₂ y * (‖eCLM‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (eCLM.le_opNorm y) hp_pos
        _ = (‖eCLM‖ * (normConst D lam₁ lam₂)⁻¹) * (‖y‖ ^ 1 * unnormAnnular lam₁ lam₂ y) := by
            rw [annularDensity_def, pow_one]; ring
  rw [integral_add hint1 hint2, integral_smul_const,
    integral_annularDensity_eq_one hD hlam₂ lam₁, one_smul]
  have hodd : (∫ y : EuclideanSpace ℝ (Fin D), annularDensity D lam₁ lam₂ y • e y) = 0 := by
    have hneg := integral_neg_eq_self (fun y ↦ annularDensity D lam₁ lam₂ y • e y) volume
    have heq_neg : (fun y : EuclideanSpace ℝ (Fin D) ↦ annularDensity D lam₁ lam₂ (-y) • e (-y)) =
        fun y ↦ -(annularDensity D lam₁ lam₂ y • e y) := funext fun y ↦ by
      rw [show annularDensity D lam₁ lam₂ (-y) = annularDensity D lam₁ lam₂ y by
        simp only [annularDensity_def, unnormAnnular_def, norm_neg], map_neg, smul_neg]
    rw [heq_neg, integral_neg] at hneg
    set I := ∫ y : EuclideanSpace ℝ (Fin D), annularDensity D lam₁ lam₂ y • e y
    exact (smul_eq_zero.mp (show (2 : ℝ) • I = 0 by
      rw [two_smul]; calc I + I = -I + I := by rw [hneg]
        _ = 0 := neg_add_cancel I)).resolve_left two_ne_zero
  rw [hodd, add_zero]

/-! ### 2. Section 1.1: Polynomial exponential families and Eq. (3) (`ms.tex:115-145`) -/

/-- Univariate polynomial exponential unnormalized density $x \mapsto \exp(-Q_k(x))$ where
$Q_k(x) = \sum_{q=1}^k \alpha_q x^q$ (`ms.tex:117-120`). -/
def univariatePolyExp (α : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-∑ q ∈ Finset.Icc 1 k, α q * x ^ q)

/-- Unfolding lemma for `univariatePolyExp`. -/
theorem univariatePolyExp_def (α : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    univariatePolyExp α k x = Real.exp (-∑ q ∈ Finset.Icc 1 k, α q * x ^ q) := by rfl

/-- Matz's symmetric quartic exponential distribution $\exp(-\beta x^2 - \gamma x^4)$
(`ms.tex:120-123`) is the 1D specialization of `unnormAnnular` with $\lambda_1 = -\beta$ and
$\lambda_2 = \gamma$. -/
theorem univariateSymmetricQuartic_eq_unnormAnnular {α : ℕ → ℝ} {β γ : ℝ}
    (h1 : α 1 = 0) (h2 : α 2 = β) (h3 : α 3 = 0) (h4 : α 4 = γ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    univariatePolyExp α 4 (x 0) = unnormAnnular (D := 1) (-β) γ x := by
  rw [univariatePolyExp_def, unnormAnnular_def]
  have hnorm2 : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [norm_sq_eq_dotProduct, dotProduct]; simp [sq]
  have hnorm4 : ‖x‖ ^ 4 = (x 0) ^ 4 := by
    calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
      _ = (x 0) ^ 4 := by rw [hnorm2]; ring
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, hnorm2, hnorm4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, h1, h2, h3, h4]
  congr 1; ring

/-- Homogeneous decomposition of a multivariate polynomial $Q \in \mathbb{R}[x_1, \dots, x_D]$ with
zero constant term and $\deg(Q) \le k$ (`ms.tex:128-132`): $Q = \sum_{q=1}^k Q^{(q)}$ where each
summand $Q^{(q)}$ is homogeneous of degree $q$. -/
theorem mvPolynomial_eq_sum_homogeneousComponent {D k : ℕ} {Q : MvPolynomial (Fin D) ℝ}
    (h0 : Q.coeff 0 = 0) (hdeg : Q.totalDegree ≤ k) :
    Q = ∑ q ∈ Finset.Icc 1 k, MvPolynomial.homogeneousComponent q Q ∧
      ∀ q ∈ Finset.Icc 1 k, (MvPolynomial.homogeneousComponent q Q).IsHomogeneous q := by
  refine ⟨?_, fun q _ ↦ MvPolynomial.homogeneousComponent_isHomogeneous q Q⟩
  have hsum : ∑ q ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent q Q = Q := by
    calc ∑ q ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent q Q
        = ∑ q ∈ Finset.range (Q.totalDegree + 1), MvPolynomial.homogeneousComponent q Q := by
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun q _ hnot ↦ ?_
          exact MvPolynomial.homogeneousComponent_eq_zero q Q
            (by simp only [Finset.mem_range] at hnot; omega)
      _ = Q := MvPolynomial.sum_homogeneousComponent Q
  have hsplit : Finset.range (k + 1) = insert (0 : ℕ) (Finset.Icc 1 k) := by
    ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), MvPolynomial.homogeneousComponent_zero, h0, map_zero,
    zero_add] at hsum
  exact hsum.symm

/-- Explicit monomial evaluation of the degree-$q$ homogeneous component (Eq. (3),
`ms.tex:133-138`). -/
theorem eval_homogeneousComponent_eq_sum {D : ℕ} (q : ℕ) (Q : MvPolynomial (Fin D) ℝ)
    (x : Fin D → ℝ) :
    MvPolynomial.eval x (MvPolynomial.homogeneousComponent q Q) =
      ∑ j ∈ Q.support.filter (fun j ↦ j.degree = q),
        Q.coeff j * ∏ i : Fin D, x i ^ j i := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype j (fun i n ↦ x i ^ n) (fun _ ↦ pow_zero _)

/-- Finite set of multi-indices $(j_1, \dots, j_D) \in \mathbb{N}^D$ of total degree $q$. -/
def multiIndicesDeg (D q : ℕ) : Finset (Fin D →₀ ℕ) :=
  Finset.univ.map
    ⟨fun s : Sym (Fin D) q ↦ (Sym.equivNatSum (Fin D) q s : Fin D →₀ ℕ),
      Subtype.val_injective.comp (Sym.equivNatSum (Fin D) q).injective⟩

/-- Unfolding lemma for `multiIndicesDeg`. -/
theorem multiIndicesDeg_def (D q : ℕ) :
    multiIndicesDeg D q = Finset.univ.map
      ⟨fun s : Sym (Fin D) q ↦ (Sym.equivNatSum (Fin D) q s : Fin D →₀ ℕ),
        Subtype.val_injective.comp (Sym.equivNatSum (Fin D) q).injective⟩ := by rfl

/-- Membership characterization for `multiIndicesDeg`. -/
@[simp]
theorem mem_multiIndicesDeg {D q : ℕ} {j : Fin D →₀ ℕ} :
    j ∈ multiIndicesDeg D q ↔ j.degree = q := by
  rw [multiIndicesDeg_def, Finset.mem_map]
  constructor
  · rintro ⟨s, _, rfl⟩
    simpa [Finsupp.degree_apply, Finsupp.sum] using (Sym.equivNatSum (Fin D) q s).2
  · intro hj
    have hj' : j.sum (fun _ ↦ id) = q := by simpa [Finsupp.degree_apply, Finsupp.sum] using hj
    exact ⟨(Sym.equivNatSum (Fin D) q).symm ⟨j, hj'⟩, Finset.mem_univ _, by simp⟩

/-- Finite set of non-constant multi-indices $(j_1, \dots, j_D)$ with $1 \le \sum_i j_i \le k$. -/
def nonconstMultiIndices (D k : ℕ) : Finset (Fin D →₀ ℕ) :=
  (Finset.Icc 1 k).biUnion (multiIndicesDeg D)

/-- Unfolding lemma for `nonconstMultiIndices`. -/
theorem nonconstMultiIndices_def (D k : ℕ) :
    nonconstMultiIndices D k = (Finset.Icc 1 k).biUnion (multiIndicesDeg D) := by rfl

/-- Membership characterization for `nonconstMultiIndices`. -/
@[simp]
theorem mem_nonconstMultiIndices {D k : ℕ} {j : Fin D →₀ ℕ} :
    j ∈ nonconstMultiIndices D k ↔ 1 ≤ j.degree ∧ j.degree ≤ k := by
  rw [nonconstMultiIndices_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hj⟩
    rw [mem_multiIndicesDeg] at hj; rw [Finset.mem_Icc] at hq; omega
  · intro ⟨h1, hk⟩
    exact ⟨j.degree, Finset.mem_Icc.mpr ⟨h1, hk⟩, mem_multiIndicesDeg.mpr rfl⟩

/-- Number of degree-$q$ monomials in $D \ge 1$ variables: $\binom{D - 1 + q}{q}$. -/
theorem card_multiIndices_degree_eq {D : ℕ} (hD : 1 ≤ D) (q : ℕ) :
    (multiIndicesDeg D q).card = (D - 1 + q).choose q := by
  rw [multiIndicesDeg_def, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin, show D + q - 1 = D - 1 + q by omega]

/-- Exact parameter count for the degree-$k$ multivariate polynomial exponential family
(`ms.tex:140-141`): $\binom{D + k}{k} - 1$. -/
theorem card_nonconstMultiIndices (D k : ℕ) :
    (nonconstMultiIndices D k).card = (D + k).choose k - 1 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hempty : nonconstMultiIndices 0 k = ∅ := by
      ext j; simp only [mem_nonconstMultiIndices, Finset.notMem_empty, iff_false]
      have hj : j = 0 := by ext i; exact Fin.elim0 i
      subst hj; simp
    simp [hempty]
  · have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) (multiIndicesDeg D) := by
      intro q₁ _ q₂ _ hne
      change Disjoint (multiIndicesDeg D q₁) (multiIndicesDeg D q₂)
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rw [mem_multiIndicesDeg] at hj₁ hj₂; exact hne (hj₁.symm.trans hj₂)
    rw [nonconstMultiIndices_def, Finset.card_biUnion hdisj]
    have hsum_card : ∑ q ∈ Finset.Icc 1 k, (multiIndicesDeg D q).card =
        ∑ q ∈ Finset.Icc 1 k, (q + (D - 1)).choose (D - 1) :=
      Finset.sum_congr rfl fun q _ ↦ by
        rw [card_multiIndices_degree_eq hD q, add_comm (D - 1) q, Nat.choose_symm_add]
    rw [hsum_card]
    have hhockey : 1 + ∑ q ∈ Finset.Icc 1 k, (q + (D - 1)).choose (D - 1) = (D + k).choose k := by
      have hsplit : Finset.range (k + 1) = insert (0 : ℕ) (Finset.Icc 1 k) := by
        ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h := Nat.sum_range_add_choose k (D - 1)
      rw [hsplit, Finset.sum_insert (by simp), zero_add, Nat.choose_self,
        show k + (D - 1) + 1 = D + k by omega, show D - 1 + 1 = D by omega] at h
      rw [h, Nat.choose_symm_add]
    omega

/-- Factorial form of the exact parameter count (`ms.tex:141`): $(D + k)! / (D!\, k!) - 1$. -/
theorem card_nonconstMultiIndices_eq_factorial (D k : ℕ) :
    (nonconstMultiIndices D k).card =
      (D + k).factorial / (D.factorial * k.factorial) - 1 := by
  rw [card_nonconstMultiIndices, Nat.choose_eq_factorial_div_factorial (Nat.le_add_left k D),
    Nat.add_sub_cancel, mul_comm k.factorial D.factorial]

/-- Explicit quartic multivariate polynomial
$Q(\mathbf{x}) = -\lambda_1 \sum_{i=1}^D x_i^2 + \lambda_2 \left(\sum_{i=1}^D x_i^2\right)^2$
realizing the annular quartic exponential distribution as $\exp(-Q(\mathbf{x}))$. -/
def annularMvPoly (D : ℕ) (lam₁ lam₂ : ℝ) : MvPolynomial (Fin D) ℝ :=
  MvPolynomial.C (-lam₁) * (∑ i : Fin D, MvPolynomial.X i ^ 2) +
    MvPolynomial.C lam₂ * (∑ i : Fin D, MvPolynomial.X i ^ 2) ^ 2

/-- Unfolding lemma for `annularMvPoly`. -/
theorem annularMvPoly_def (D : ℕ) (lam₁ lam₂ : ℝ) :
    annularMvPoly D lam₁ lam₂ =
      MvPolynomial.C (-lam₁) * (∑ i : Fin D, MvPolynomial.X i ^ 2) +
        MvPolynomial.C lam₂ * (∑ i : Fin D, MvPolynomial.X i ^ 2) ^ 2 := by rfl

private theorem isHomogeneous_sum_X_sq (D : ℕ) :
    (∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
    have hX := MvPolynomial.isHomogeneous_X ℝ i
    simpa [sq] using hX.mul hX

private theorem isHomogeneous_annularMvPoly_parts (D : ℕ) (lam₁ lam₂ : ℝ) :
    (MvPolynomial.C (-lam₁) *
        (∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2)).IsHomogeneous 2 ∧
      (MvPolynomial.C lam₂ *
        (∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2) ^ 2).IsHomogeneous 4 := by
  constructor
  · simpa using (MvPolynomial.isHomogeneous_C (Fin D) (-lam₁)).mul (isHomogeneous_sum_X_sq D)
  · simpa [sq] using (MvPolynomial.isHomogeneous_C (Fin D) lam₂).mul
      ((isHomogeneous_sum_X_sq D).mul (isHomogeneous_sum_X_sq D))

/-- The polynomial `annularMvPoly D lam₁ lam₂` has total degree at most $4$. -/
theorem totalDegree_annularMvPoly_le (D : ℕ) (lam₁ lam₂ : ℝ) :
    (annularMvPoly D lam₁ lam₂).totalDegree ≤ 4 := by
  obtain ⟨h2, h4⟩ := isHomogeneous_annularMvPoly_parts D lam₁ lam₂
  rw [annularMvPoly_def]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (h2.totalDegree_le.trans (by omega)) h4.totalDegree_le)

/-- Homogeneous components of `annularMvPoly` vanish in degrees $0, 1, 3$ (and every
$q \notin \{2, 4\}$). -/
theorem homogeneousComponent_annularMvPoly_eq_zero (D : ℕ) (lam₁ lam₂ : ℝ)
    {q : ℕ} (hq2 : q ≠ 2) (hq4 : q ≠ 4) :
    MvPolynomial.homogeneousComponent q (annularMvPoly D lam₁ lam₂) = 0 := by
  obtain ⟨h2, h4⟩ := isHomogeneous_annularMvPoly_parts D lam₁ lam₂
  rw [annularMvPoly_def, map_add,
    MvPolynomial.homogeneousComponent_of_mem h2, MvPolynomial.homogeneousComponent_of_mem h4,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hq2), ite_eq_right_iff.mpr (fun h ↦ absurd h hq4),
    add_zero]

/-- Constant coefficient of `annularMvPoly` is $0$. -/
theorem coeff_zero_annularMvPoly (D : ℕ) (lam₁ lam₂ : ℝ) :
    (annularMvPoly D lam₁ lam₂).coeff 0 = 0 := by
  have h0 := homogeneousComponent_annularMvPoly_eq_zero D lam₁ lam₂ (q := 0) (by decide) (by decide)
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  exact MvPolynomial.C_eq_zero.mp h0

/-- Realization of the radially symmetric quartic exponential kernel in Urzúa's multivariate
polynomial exponential family (`ms.tex:128-145`):
$\exp(\lambda_1 \|\mathbf{x}\|^2 - \lambda_2 \|\mathbf{x}\|^4) = \exp(-Q(\mathbf{x}))$. -/
theorem unnormAnnular_eq_mvPolynomial_exp {D : ℕ} (lam₁ lam₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    unnormAnnular lam₁ lam₂ x =
      Real.exp (-MvPolynomial.eval x.ofLp (annularMvPoly D lam₁ lam₂)) := by
  rw [unnormAnnular_def, annularMvPoly_def]
  have heval_sum : MvPolynomial.eval x.ofLp
      (∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2) = ‖x‖ ^ 2 := by
    rw [map_sum, norm_sq_eq_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, heval_sum]
  congr 1; ring

/-! ### 3. Section 1.1: Elliptical Gamma distribution Eq. (4) (`ms.tex:152-169`) -/

/-- Radial profile $\phi(t) = t^{a - D/2} e^{-t/b}$ of the Elliptical Gamma distribution
(`ms.tex:163`). -/
def ellipticalGammaProfile (D : ℕ) (a b t : ℝ) : ℝ :=
  t ^ (a - (D : ℝ) / 2) * Real.exp (-t / b)

/-- Unfolding lemma for `ellipticalGammaProfile`. -/
theorem ellipticalGammaProfile_def (D : ℕ) (a b t : ℝ) :
    ellipticalGammaProfile D a b t = t ^ (a - (D : ℝ) / 2) * Real.exp (-t / b) := by rfl

/-- Elliptical Gamma probability density (Eq. (4), `ms.tex:159-164`). -/
def ellipticalGammaDensity (D : ℕ) (S : Matrix (Fin D) (Fin D) ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.Gamma ((D : ℝ) / 2) /
      (Real.pi ^ ((D : ℝ) / 2) * Real.Gamma a * b ^ a * √(S.det)) *
    ellipticalGammaProfile D a b (mahalanobisSq S 0 x)

/-- Unfolding lemma for `ellipticalGammaDensity`. -/
theorem ellipticalGammaDensity_def (D : ℕ) (S : Matrix (Fin D) (Fin D) ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ellipticalGammaDensity D S a b x =
      Real.Gamma ((D : ℝ) / 2) /
          (Real.pi ^ ((D : ℝ) / 2) * Real.Gamma a * b ^ a * √(S.det)) *
        ellipticalGammaProfile D a b (mahalanobisSq S 0 x) := by rfl

/-- Nonnegativity of the Elliptical Gamma density for $D \ge 1$, $a > 0$, $b > 0$, and SPD $S$. -/
theorem ellipticalGammaDensity_nonneg {D : ℕ} (hD : 1 ≤ D)
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin D)) : 0 ≤ ellipticalGammaDensity D S a b x := by
  rw [ellipticalGammaDensity_def, ellipticalGammaProfile_def]
  have hG1 : 0 < Real.Gamma ((D : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hpi : 0 < Real.pi ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hba : 0 < b ^ a := Real.rpow_pos_of_pos hb _
  have hdet : 0 < √(S.det) := Real.sqrt_pos.mpr hS.det_pos
  exact mul_nonneg (div_nonneg hG1.le (by positivity))
    (mul_nonneg (Real.rpow_nonneg (mahalanobisSq_nonneg hS 0 x) _) (Real.exp_pos _).le)

private theorem radial_ellipticalGammaProfile_eq {D : ℕ} (hD : 1 ≤ D) (a b : ℝ)
    {r : ℝ} (hr : 0 < r) :
    r ^ (D - 1) * ellipticalGammaProfile D a b (r ^ 2) =
      r ^ (2 * a - 1) * Real.exp (-b⁻¹ * r ^ 2) := by
  rw [ellipticalGammaProfile_def]
  have hpow : r ^ (D - 1) * (r ^ 2) ^ (a - (D : ℝ) / 2) = r ^ (2 * a - 1) := by
    rw [← Real.rpow_natCast r (D - 1), Nat.cast_sub hD, Nat.cast_one, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  rw [← mul_assoc, hpow, show -r ^ 2 / b = -b⁻¹ * r ^ 2 by ring]

/-- Integrability of the Elliptical Gamma density on $\mathbb{R}^D$ for $D \ge 1$, $a > 0$,
$b > 0$, and SPD $S$. -/
theorem integrable_ellipticalGammaDensity {D : ℕ} (hD : 1 ≤ D)
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (ellipticalGammaDensity D S a b) := by
  rw [show ellipticalGammaDensity D S a b =
      fun x ↦ Real.Gamma ((D : ℝ) / 2) /
          (Real.pi ^ ((D : ℝ) / 2) * Real.Gamma a * b ^ a * √(S.det)) *
        ellipticalGammaProfile D a b (mahalanobisSq S 0 x) from
    funext fun x ↦ ellipticalGammaDensity_def D S a b x]
  refine Integrable.const_mul ?_ _
  rw [integrable_comp_mahalanobisSq_iff hS 0 (ellipticalGammaProfile D a b),
    integrable_radial_iff hD (fun r ↦ ellipticalGammaProfile D a b (r ^ 2))]
  exact (integrableOn_rpow_mul_exp_neg_mul_sq (b := b⁻¹) (s := 2 * a - 1) (inv_pos.mpr hb)
    (by linarith)).congr_fun (fun r hr ↦ (radial_ellipticalGammaProfile_eq hD a b hr).symm)
    measurableSet_Ioi

/-- Normalization of the Elliptical Gamma density (Eq. (4), `ms.tex:159-164`):
$\int_{\mathbb{R}^D} p_{\mathrm{EG}}(\mathbf{x}; S, a, b)\,d\mathbf{x} = 1$. -/
theorem integral_ellipticalGammaDensity_eq_one {D : ℕ} (hD : 1 ≤ D)
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : EuclideanSpace ℝ (Fin D), ellipticalGammaDensity D S a b x) = 1 := by
  simp only [ellipticalGammaDensity_def, integral_const_mul]
  rw [integral_comp_mahalanobisSq hS 0 (ellipticalGammaProfile D a b),
    integral_radial_eq_roundSphereVolume_mul hD (fun r ↦ ellipticalGammaProfile D a b (r ^ 2))]
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ (D - 1) * ellipticalGammaProfile D a b (r ^ 2)) =
      b ^ a * (1 / 2) * Real.Gamma a := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [radial_ellipticalGammaProfile_eq hD a b hr, ← Real.rpow_two],
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
        (by linarith : (-1 : ℝ) < 2 * a - 1) (inv_pos.mpr hb),
      show -((2 * a - 1) + 1) / 2 = -a by ring, show ((2 * a - 1) + 1) / 2 = a by ring,
      Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv]
  have hsphere : TauCeti.roundSphereVolume (D - 1) =
      2 * Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2) := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (D - 1),
      show ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) by rw [Nat.cast_sub hD, Nat.cast_one]; ring]
  rw [hrad, hsphere]
  have hG1 : Real.Gamma ((D : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hpi : Real.pi ^ ((D : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hba : b ^ a ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hdet : √(S.det) ≠ 0 := (Real.sqrt_pos.mpr hS.det_pos).ne'
  field_simp [hG1, hGa, hpi, hba, hdet]

/-- Derivative of the Elliptical Gamma profile $\phi(t) = t^{a - D/2} e^{-t/b}$ for $t > 0$
(`ms.tex:165-167`). -/
theorem hasDerivAt_ellipticalGammaProfile (D : ℕ) {a b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (ellipticalGammaProfile D a b)
      (((a - (D : ℝ) / 2) - t / b) * t ^ (a - (D : ℝ) / 2 - 1) * Real.exp (-t / b)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (a - (D : ℝ) / 2))
      ((a - (D : ℝ) / 2) * t ^ (a - (D : ℝ) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / b)) ((-1 / b) * Real.exp (-t / b)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / b) (-1 / b) t := by
      simpa using ((hasDerivAt_id t).neg).div_const b
    exact hlin.exp.congr_deriv (by ring)
  change HasDerivAt (fun s : ℝ ↦ s ^ (a - (D : ℝ) / 2) * Real.exp (-s / b)) _ t
  refine (hpow.mul hexp).congr_deriv ?_
  have hrpow : t ^ (a - (D : ℝ) / 2) = t ^ (a - (D : ℝ) / 2 - 1) * t := by
    rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
  rw [hrpow]; field_simp [hb.ne']; ring

private theorem continuous_ellipticalGammaProfile {D : ℕ} {a b : ℝ} (ha : (D : ℝ) / 2 < a) :
    Continuous (ellipticalGammaProfile D a b) := by
  change Continuous (fun t : ℝ ↦ t ^ (a - (D : ℝ) / 2) * Real.exp (-t / b))
  exact (continuous_id.rpow_const (fun _ ↦ Or.inr (sub_pos.mpr ha).le)).mul
    (Real.continuous_exp.comp (continuous_neg.div_const b))

/-- For $a > D/2$ and $b > 0$, `ellipticalGammaProfile D a b` is strictly increasing on
$[0, b(a - D/2)]$ (`ms.tex:165-168`). -/
theorem ellipticalGammaProfile_strictMonoOn_Icc {D : ℕ} {a b : ℝ}
    (ha : (D : ℝ) / 2 < a) (hb : 0 < b) :
    StrictMonoOn (ellipticalGammaProfile D a b) (Icc 0 (b * (a - (D : ℝ) / 2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (b * (a - (D : ℝ) / 2)))
    (continuous_ellipticalGammaProfile ha).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_ellipticalGammaProfile D hb ht.1).deriv]
  have hfac : 0 < (a - (D : ℝ) / 2) - t / b := by
    have : t / b < a - (D : ℝ) / 2 := (div_lt_iff₀ hb).mpr (by rw [mul_comm]; exact ht.2)
    linarith
  exact mul_pos (mul_pos hfac (Real.rpow_pos_of_pos ht.1 _)) (Real.exp_pos _)

/-- For $a > D/2$ and $b > 0$, `ellipticalGammaProfile D a b` is strictly increasing on
$(0, b(a - D/2)]$ (`ms.tex:165-168`). -/
theorem ellipticalGammaProfile_strictMonoOn_Ioc {D : ℕ} {a b : ℝ}
    (ha : (D : ℝ) / 2 < a) (hb : 0 < b) :
    StrictMonoOn (ellipticalGammaProfile D a b) (Ioc 0 (b * (a - (D : ℝ) / 2))) :=
  (ellipticalGammaProfile_strictMonoOn_Icc ha hb).mono Ioc_subset_Icc_self

/-- For $a > D/2$ and $b > 0$, `ellipticalGammaProfile D a b` is strictly decreasing on
$[b(a - D/2), \infty)$ (`ms.tex:165-168`). -/
theorem ellipticalGammaProfile_strictAntiOn_Ici {D : ℕ} {a b : ℝ}
    (ha : (D : ℝ) / 2 < a) (hb : 0 < b) :
    StrictAntiOn (ellipticalGammaProfile D a b) (Ici (b * (a - (D : ℝ) / 2))) := by
  have hm_pos : 0 < b * (a - (D : ℝ) / 2) := mul_pos hb (sub_pos.mpr ha)
  refine strictAntiOn_of_deriv_neg (convex_Ici (b * (a - (D : ℝ) / 2)))
    (continuous_ellipticalGammaProfile ha).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht0 : 0 < t := hm_pos.trans ht
  rw [(hasDerivAt_ellipticalGammaProfile D hb ht0).deriv]
  have hfac : (a - (D : ℝ) / 2) - t / b < 0 := by
    have : a - (D : ℝ) / 2 < t / b := (lt_div_iff₀ hb).mpr (by rw [mul_comm]; exact ht)
    linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac (Real.rpow_pos_of_pos ht0 _))
    (Real.exp_pos _)

/-- Global maximum of `ellipticalGammaProfile D a b` on $[0, \infty)$ is attained at
$t = b(a - D/2)$ when $a > D/2$ and $b > 0$ (`ms.tex:165-168`). -/
theorem ellipticalGammaProfile_le_mode {D : ℕ} {a b t : ℝ}
    (ha : (D : ℝ) / 2 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    ellipticalGammaProfile D a b t ≤ ellipticalGammaProfile D a b (b * (a - (D : ℝ) / 2)) := by
  set m : ℝ := b * (a - (D : ℝ) / 2)
  have hm : 0 ≤ m := mul_nonneg hb.le (sub_nonneg.mpr ha.le)
  rcases le_total t m with h | h
  · exact (ellipticalGammaProfile_strictMonoOn_Icc ha hb).monotoneOn ⟨ht, h⟩ ⟨hm, le_rfl⟩ h
  · exact (ellipticalGammaProfile_strictAntiOn_Ici ha hb).antitoneOn le_rfl h h

/-- **Annularity of the Elliptical Gamma distribution** (`ms.tex:165-168`): for $a > D/2$ and
$b > 0$, the radial profile $r \mapsto \phi(r^2)$ is annular with unique positive mode
$R = \sqrt{b(a - D/2)}$. -/
theorem isAnnularRadialProfile_ellipticalGamma {D : ℕ} {a b : ℝ}
    (ha : (D : ℝ) / 2 < a) (hb : 0 < b) :
    IsAnnularRadialProfile (fun r : ℝ ↦ ellipticalGammaProfile D a b (r ^ 2)) := by
  rw [isAnnularRadialProfile_iff]
  set m : ℝ := b * (a - (D : ℝ) / 2)
  have hm_pos : 0 < m := mul_pos hb (sub_pos.mpr ha)
  have hR_pos : 0 < √m := Real.sqrt_pos.mpr hm_pos
  have hR_sq : (√m) ^ 2 = m := Real.sq_sqrt hm_pos.le
  refine ⟨√m, hR_pos, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_⟩
  · have h2 : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hlt hr₁.1 (by norm_num)
    have h3 : r₂ ^ 2 ≤ m := by rw [← hR_sq]; exact pow_le_pow_left₀ hr₂.1 hr₂.2 2
    exact ellipticalGammaProfile_strictMonoOn_Icc ha hb
      ⟨sq_nonneg r₁, h2.le.trans h3⟩ ⟨(sq_nonneg r₁).trans h2.le, h3⟩ h2
  · have h1 : m ≤ r₁ ^ 2 := by rw [← hR_sq]; exact pow_le_pow_left₀ hR_pos.le hr₁ 2
    have h2 : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hlt (hR_pos.le.trans hr₁) (by norm_num)
    exact ellipticalGammaProfile_strictAntiOn_Ici ha hb h1 (h1.trans h2.le) h2

end Papers.arxiv_2210_04221
