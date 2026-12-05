/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.AdjointSensitivity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularized CSEM Inversion Objective, L-BFGS / Steepest-Descent Updates, and Log-Resistivity

This module formalizes Subsection 3.5 ("The final algorithm", lines 374–398 of
`CSEM_inversion.tex`) of Pengliang Yang's *3D fictitious wave domain
CSEM inversion by adjoint source estimation* (`arXiv:2211.16665`), connecting the regularized model
objective, discrete anisotropic gradient, L-BFGS / steepest-descent line-search updates, logarithmic
resistivity re-parameterization, and bound constraints directly to `MaxwellFictitiousWave` and
`AdjointSensitivity`.

## Main declarations

* Anisotropic spatial gradient and Tikhonov model smoothness (lines 380–381):
  `anisotropicGrad3D`, `modelSmoothnessContinuous`, `modelSmoothnessContinuous_box_affine`,
  `gridFiniteDiff3D`, `discreteAnisotropicGradCLM`, `discreteAnisotropicGradCLM_adjoint_apply`,
  `modelSmoothnessDiscrete`, `modelSmoothnessGrad`, `hasFDerivAt_modelSmoothnessDiscrete`.
* Total regularized objective and gradient (lines 377–382):
  `totalObjective`, `hasFDerivAt_totalObjective`, `hasFDerivAt_totalObjective_adjointState`,
  `erratum_total_gradient_missing_beta`.
* Line-search update, L-BFGS inverse-Hessian recursion, and steepest-descent restart (lines
  383–390): `lineSearchUpdate`, `steepestDescent_inner_nonpos`,
  `steepestDescent_inner_neg_of_ne_zero`, `eventually_lineSearchUpdate_armijo_of_inner_neg`,
  `bfgsInverseStep`, `lbfgsOp`, `lbfgsDir`, `lbfgsDir_inner_neg_of_ne_zero`,
  `restartLineSearchDir`, `restartLineSearchDir_inner_neg_of_ne_zero`.
* Logarithmic resistivity re-parameterization and chain rule (lines 391–396):
  `resistivityOfLogParam`, `logParamOfResistivity`, `conductivityOfResistivity`,
  `conductivityOfLogParam`, `logParamOfResistivity_resistivityOfLogParam`,
  `resistivityOfLogParam_logParamOfResistivity`, `hasDerivAt_resistivityOfLogParam`,
  `hasDerivAt_conductivityOfResistivity`, `hasDerivAt_comp_conductivityOfLogParam`,
  `hasDerivAt_dataMisfit_isotropic_logResistivity`.
* Box bound constraints and 3D grid non-vacuity witness (lines 397–398):
  `boxClamp`, `boxClamp_mem_Icc`, `boxClamp_eq_self_of_mem_Icc`, `abs_boxClamp_sub_boxClamp_le`,
  `abs_sub_boxClamp_le_of_mem_Icc`, `boxClampEuclidean`,
  `exists_nontrivial_regularizedInversion_witness`.

## Source correspondence

Corresponds to `CSEM_inversion.tex`:
* Total regularized objective $\phi(m) = \phi_d(m) + \beta \phi_m(m)$ and gradient (lines
  377–382): `totalObjective`, `hasFDerivAt_totalObjective`,
  `hasFDerivAt_totalObjective_adjointState`, `erratum_total_gradient_missing_beta`.
* Anisotropic gradient $\nabla^\alpha = (\alpha_x \partial_x, \alpha_y \partial_y,
  \alpha_z \partial_z)^{\mathrm{T}}$ and Tikhonov smoothness $\phi_m(m) =
  \frac{1}{2}\|\nabla^\alpha(m - m_{\mathrm{ref}})\|^2$ (lines 380–381): `anisotropicGrad3D`,
  `modelSmoothnessContinuous`, `gridFiniteDiff3D`, `discreteAnisotropicGradCLM`,
  `modelSmoothnessDiscrete`, `hasFDerivAt_modelSmoothnessDiscrete`.
* Iterative model update $m^{k+1} = m^k + \alpha \delta m^k$, L-BFGS direction, and
  steepest-descent restart (lines 383–390): `lineSearchUpdate`, `steepestDescent_inner_nonpos`,
  `steepestDescent_inner_neg_of_ne_zero`, `eventually_lineSearchUpdate_armijo_of_inner_neg`,
  `lbfgsOp`, `lbfgsDir`, `restartLineSearchDir`.
* Logarithmic resistivity parameterization $m = \ln \rho$, $\rho = e^m$, $\sigma = \rho^{-1}$ and
  chain rule $\partial \phi / \partial m = -(1 / \rho) (\partial \phi / \partial \sigma)$ (lines
  391–396): `resistivityOfLogParam`, `logParamOfResistivity`, `conductivityOfResistivity`,
  `conductivityOfLogParam`, `hasDerivAt_resistivityOfLogParam`,
  `hasDerivAt_conductivityOfResistivity`, `hasDerivAt_comp_conductivityOfLogParam`,
  `hasDerivAt_dataMisfit_isotropic_logResistivity`.
* Lower and upper bound stabilization $[m_{\min}, m_{\max}]$ (lines 397–398): `boxClamp`,
  `boxClamp_mem_Icc`, `boxClamp_eq_self_of_mem_Icc`, `boxClampEuclidean`.

## Formalization notes

* Line 382 writes $\frac{\partial \phi}{\partial m} = \frac{\partial \phi_d}{\partial m} +
  \frac{\partial \phi_m}{\partial m}$ for $\phi(m) = \phi_d(m) + \beta \phi_m(m)$ (line 378),
  omitting the regularization factor $\beta$ when $\beta \ne 1$ and $\nabla \phi_m(m) \ne 0$
  (`erratum_total_gradient_missing_beta`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology ContinuousLinearMap
open scoped Matrix ComplexConjugate InnerProductSpace

/-! ### Anisotropic Spatial Gradient and Tikhonov Smoothness Regularization -/

section AnisotropicSmoothness

/-- Continuous 3D anisotropic spatial gradient
$\nabla^\alpha f(x) = (\alpha_0 \partial_0 f(x), \alpha_1 \partial_1 f(x),
\alpha_2 \partial_2 f(x))$ (line 381). -/
noncomputable def anisotropicGrad3D (α : Vec3R) (f : Vec3R → ℝ) (x : Vec3R) : Vec3R :=
  fun i ↦ α i * partialDerivC i f x

theorem anisotropicGrad3D_def (α : Vec3R) (f : Vec3R → ℝ) (x : Vec3R) :
    anisotropicGrad3D α f x = fun i ↦ α i * partialDerivC i f x := rfl

@[simp, grind =]
theorem anisotropicGrad3D_apply (α : Vec3R) (f : Vec3R → ℝ) (x : Vec3R) (i : Fin 3) :
    anisotropicGrad3D α f x i = α i * partialDerivC i f x := rfl

/-- Explicit three-component vector representation of `anisotropicGrad3D`. -/
theorem anisotropicGrad3D_eq_vec3 (α : Vec3R) (f : Vec3R → ℝ) (x : Vec3R) :
    anisotropicGrad3D α f x =
      ![α 0 * partialDerivC 0 f x, α 1 * partialDerivC 1 f x, α 2 * partialDerivC 2 f x] := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem anisotropicGrad3D_zero_right (α : Vec3R) (x : Vec3R) :
    anisotropicGrad3D α 0 x = 0 := by
  ext i; simp

@[simp]
theorem anisotropicGrad3D_const (α : Vec3R) (c : ℝ) (x : Vec3R) :
    anisotropicGrad3D α (fun _ ↦ c) x = 0 := by
  ext i; simp

/-- Linearity of `anisotropicGrad3D` under subtraction of differentiable scalar fields. -/
theorem anisotropicGrad3D_sub {f g : Vec3R → ℝ} {x : Vec3R} (α : Vec3R)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    anisotropicGrad3D α (fun y ↦ f y - g y) x =
      anisotropicGrad3D α f x - anisotropicGrad3D α g x := by
  ext i
  simp [partialDerivC_sub hf hg, mul_sub]

/-- Continuous Tikhonov model smoothness functional
$\phi_m(m) = \frac{1}{2} \int_X \|\nabla^\alpha (m - m_{\mathrm{ref}})(x)\|^2 \, \mathrm{d}x$
(line 380). -/
noncomputable def modelSmoothnessContinuous (X : Set Vec3R) (α : Vec3R)
    (m_ref m : Vec3R → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in X, normSqR (anisotropicGrad3D α (fun y ↦ m y - m_ref y) x)

theorem modelSmoothnessContinuous_def (X : Set Vec3R) (α : Vec3R) (m_ref m : Vec3R → ℝ) :
    modelSmoothnessContinuous X α m_ref m =
      (1 / 2 : ℝ) * ∫ x in X, normSqR (anisotropicGrad3D α (fun y ↦ m y - m_ref y) x) := rfl

@[simp]
theorem modelSmoothnessContinuous_self (X : Set Vec3R) (α : Vec3R) (m_ref : Vec3R → ℝ) :
    modelSmoothnessContinuous X α m_ref m_ref = 0 := by
  simp [modelSmoothnessContinuous_def]

/-- Nonnegativity of `modelSmoothnessContinuous`. -/
theorem modelSmoothnessContinuous_nonneg (X : Set Vec3R) (α : Vec3R) (m_ref m : Vec3R → ℝ) :
    0 ≤ modelSmoothnessContinuous X α m_ref m :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ normSqR_nonneg _)

/-- Adding a constant offset to `m_ref` gives zero smoothness penalty. -/
theorem modelSmoothnessContinuous_add_const (X : Set Vec3R) (α : Vec3R)
    (m_ref : Vec3R → ℝ) (c : ℝ) :
    modelSmoothnessContinuous X α m_ref (fun x ↦ m_ref x + c) = 0 := by
  simp [modelSmoothnessContinuous_def]

private lemma partialDerivC_dotProduct_const (g x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ g ⬝ᵥ y) x = g i := by
  let L : Vec3R →L[ℝ] ℝ :=
    ∑ j : Fin 3, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hL : (fun y : Vec3R ↦ g ⬝ᵥ y) = L := by
    ext y
    simp [L, dotProduct]
  rw [hL, partialDerivC_def, L.fderiv]
  simp [L, stdBasisR_apply]

/-- Closed-form evaluation of `modelSmoothnessContinuous` for an affine perturbation
$m(x) = m_{\mathrm{ref}}(x) + g \cdot x$ on a 3D box $[a, b]$ with $a \le b$. -/
theorem modelSmoothnessContinuous_box_affine {a b : Vec3R} (hab : a ≤ b)
    (α g : Vec3R) (m_ref : Vec3R → ℝ) :
    modelSmoothnessContinuous (Set.Icc a b) α m_ref (fun x ↦ m_ref x + g ⬝ᵥ x) =
      (1 / 2 : ℝ) * (∏ i : Fin 3, (b i - a i)) * ∑ i : Fin 3, (α i * g i) ^ 2 := by
  have hgrad : ∀ x : Vec3R,
      normSqR (anisotropicGrad3D α (fun y ↦ (m_ref y + g ⬝ᵥ y) - m_ref y) x) =
        ∑ i : Fin 3, (α i * g i) ^ 2 := by
    intro x
    simp only [add_sub_cancel_left, normSqR_eq_sum_sq, Fin.sum_univ_three,
      anisotropicGrad3D_apply, partialDerivC_dotProduct_const]
  have hvol : volume.real (Set.Icc a b) = ∏ i : Fin 3, (b i - a i) := by
    rw [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))
  simp_rw [modelSmoothnessContinuous_def, hgrad, setIntegral_const, hvol, smul_eq_mul, mul_assoc]

/-- First-order forward finite-difference matrices along the three coordinate axes on a regular 3D
Cartesian grid `Fin nx × Fin ny × Fin nz` with grid spacings `Δ : Vec3R` and homogeneous Neumann
boundary conditions. -/
noncomputable def gridFiniteDiff3D (nx ny nz : ℕ) (Δ : Vec3R) :
    Fin 3 → Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ
  | 0 => Matrix.of fun p q ↦
      if h : p.1.1 + 1 < nx then
        if q = (⟨p.1.1 + 1, h⟩, p.2) then (Δ 0)⁻¹
        else if q = p then -(Δ 0)⁻¹ else 0
      else 0
  | 1 => Matrix.of fun p q ↦
      if h : p.2.1.1 + 1 < ny then
        if q = (p.1, ⟨p.2.1.1 + 1, h⟩, p.2.2) then (Δ 1)⁻¹
        else if q = p then -(Δ 1)⁻¹ else 0
      else 0
  | 2 => Matrix.of fun p q ↦
      if h : p.2.2.1 + 1 < nz then
        if q = (p.1, p.2.1, ⟨p.2.2.1 + 1, h⟩) then (Δ 2)⁻¹
        else if q = p then -(Δ 2)⁻¹ else 0
      else 0

/-- Discrete anisotropic first-order spatial gradient continuous linear map
$\nabla^\alpha : \mathbb{R}^{\mathrm{Cell}} \to \mathbb{R}^{\mathrm{Cell} \times 3}$ mapping a
cellwise model vector $m$ to $(c, i) \mapsto \alpha_i (D_i m)_c$ (line 381). -/
noncomputable def discreteAnisotropicGradCLM {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ) :
    EuclideanSpace ℝ Cell →L[ℝ] EuclideanSpace ℝ (Cell × Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun m := WithLp.toLp 2 fun p : Cell × Fin 3 ↦ α p.2 * (D p.2 *ᵥ m.ofLp) p.1
      map_add' m₁ m₂ := by
        ext ⟨c, i⟩
        simp [Matrix.mulVec_add, mul_add]
      map_smul' r m := by
        ext ⟨c, i⟩
        simp [Matrix.mulVec_smul]
        ring }

@[simp, grind =]
theorem discreteAnisotropicGradCLM_apply {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m : EuclideanSpace ℝ Cell) (p : Cell × Fin 3) :
    discreteAnisotropicGradCLM α D m p = α p.2 * (D p.2 *ᵥ m.ofLp) p.1 := by
  simp [discreteAnisotropicGradCLM]

/-- Explicit cellwise formula for the Hilbert-space adjoint $(\nabla^\alpha)^*$:
$((\nabla^\alpha)^* w)_c = \sum_{i=0}^2 \alpha_i (D_i^{\mathrm{T}} w_{\cdot, i})_c$. -/
theorem discreteAnisotropicGradCLM_adjoint_apply {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (w : EuclideanSpace ℝ (Cell × Fin 3)) (c : Cell) :
    (discreteAnisotropicGradCLM α D).adjoint w c =
      ∑ i : Fin 3, α i * ((D i)ᵀ *ᵥ fun c' ↦ w (c', i)) c := by
  let rhs : EuclideanSpace ℝ Cell :=
    WithLp.toLp 2 fun c₀ ↦ ∑ i : Fin 3, α i * ((D i)ᵀ *ᵥ fun c' ↦ w (c', i)) c₀
  suffices h : (discreteAnisotropicGradCLM α D).adjoint w = rhs by
    exact congrArg (fun z : EuclideanSpace ℝ Cell ↦ z c) h
  refine ext_inner_right ℝ fun m ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    discreteAnisotropicGradCLM_apply, rhs, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ x : Cell, ∑ i : Fin 3, α i * (∑ y : Cell, D i x y * m.ofLp y) * w.ofLp (x, i)
      = ∑ i : Fin 3, ∑ x : Cell, ∑ y : Cell, m.ofLp y * (α i * (D i x y * w.ofLp (x, i))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : Cell, m.ofLp y * ∑ i : Fin 3, α i * ∑ x : Cell, D i x y * w.ofLp (x, i) := by
          trans ∑ y : Cell, ∑ i : Fin 3, ∑ x : Cell,
              m.ofLp y * (α i * (D i x y * w.ofLp (x, i)))
          · trans ∑ i : Fin 3, ∑ y : Cell, ∑ x : Cell,
                m.ofLp y * (α i * (D i x y * w.ofLp (x, i)))
            · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Finset.mul_sum]

/-- Discrete Tikhonov model smoothness functional
$\phi_m(m) = \frac{1}{2} \|\nabla^\alpha (m - m_{\mathrm{ref}})\|_2^2$ on Euclidean model space
`EuclideanSpace ℝ Cell` (line 380). -/
noncomputable def modelSmoothnessDiscrete {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m_ref m : EuclideanSpace ℝ Cell) : ℝ :=
  (1 / 2 : ℝ) * ‖discreteAnisotropicGradCLM α D (m - m_ref)‖ ^ 2

theorem modelSmoothnessDiscrete_def {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m_ref m : EuclideanSpace ℝ Cell) :
    modelSmoothnessDiscrete α D m_ref m =
      (1 / 2 : ℝ) * ‖discreteAnisotropicGradCLM α D (m - m_ref)‖ ^ 2 := rfl

@[simp]
theorem modelSmoothnessDiscrete_self {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ) (m_ref : EuclideanSpace ℝ Cell) :
    modelSmoothnessDiscrete α D m_ref m_ref = 0 := by
  simp [modelSmoothnessDiscrete_def]

/-- Nonnegativity of `modelSmoothnessDiscrete`. -/
theorem modelSmoothnessDiscrete_nonneg {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m_ref m : EuclideanSpace ℝ Cell) :
    0 ≤ modelSmoothnessDiscrete α D m_ref m := by
  rw [modelSmoothnessDiscrete_def]; positivity

/-- Riesz gradient vector $(\nabla^\alpha)^* \nabla^\alpha (m - m_{\mathrm{ref}})$ of
`modelSmoothnessDiscrete` in `EuclideanSpace ℝ Cell`. -/
noncomputable def modelSmoothnessGrad {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m_ref m : EuclideanSpace ℝ Cell) : EuclideanSpace ℝ Cell :=
  (discreteAnisotropicGradCLM α D).adjoint (discreteAnisotropicGradCLM α D (m - m_ref))

theorem modelSmoothnessGrad_def {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m_ref m : EuclideanSpace ℝ Cell) :
    modelSmoothnessGrad α D m_ref m =
      (discreteAnisotropicGradCLM α D).adjoint
        (discreteAnisotropicGradCLM α D (m - m_ref)) := rfl

/-- Exact Fréchet derivative of `modelSmoothnessDiscrete`:
$D\phi_m(m)[\delta m] = \langle (\nabla^\alpha)^* \nabla^\alpha (m - m_{\mathrm{ref}}),
\delta m \rangle_{\mathbb{R}}$. -/
theorem hasFDerivAt_modelSmoothnessDiscrete {Cell : Type*} [Fintype Cell]
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ)
    (m_ref m : EuclideanSpace ℝ Cell) :
    HasFDerivAt (modelSmoothnessDiscrete α D m_ref)
      (innerSL ℝ (modelSmoothnessGrad α D m_ref m)) m := by
  let L := discreteAnisotropicGradCLM α D
  have hsub : HasFDerivAt (fun m' : EuclideanSpace ℝ Cell ↦ L (m' - m_ref)) L m := by
    have h1 : HasFDerivAt (fun m' : EuclideanSpace ℝ Cell ↦ m' - m_ref)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Cell)) m :=
      ((hasFDerivAt_id m).fun_sub (hasFDerivAt_const m_ref m)).congr_fderiv (by ext dm; simp)
    exact (L.hasFDerivAt.comp m h1).congr_fderiv (by ext dm; simp)
  have hin := (hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)
  have heq : modelSmoothnessDiscrete α D m_ref =
      fun m' ↦ (1 / 2 : ℝ) * ⟪L (m' - m_ref), L (m' - m_ref)⟫_ℝ := by
    ext m'
    rw [modelSmoothnessDiscrete_def, real_inner_self_eq_norm_sq]
  rw [heq]
  refine hin.congr_fderiv ?_
  ext dm
  simp only [smul_apply, fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, modelSmoothnessGrad_def,
    ContinuousLinearMap.adjoint_inner_left, smul_eq_mul, L]
  rw [real_inner_comm (discreteAnisotropicGradCLM α D dm)]
  ring

end AnisotropicSmoothness

/-! ### Total Regularized Objective and Missing-`\beta` Gradient Discrepancy -/

section TotalObjective

/-- Total CSEM inversion objective functional $\phi(m) = \phi_d(m) + \beta \phi_m(m)$ combining
data misfit $\phi_d$ and smoothness regularization $\phi_m$ weighted by $\beta$ (line 378). -/
def totalObjective {M : Type*} (φ_d φ_m : M → ℝ) (β : ℝ) (m : M) : ℝ :=
  φ_d m + β * φ_m m

theorem totalObjective_def {M : Type*} (φ_d φ_m : M → ℝ) (β : ℝ) (m : M) :
    totalObjective φ_d φ_m β m = φ_d m + β * φ_m m := rfl

@[simp, grind =]
theorem totalObjective_apply {M : Type*} (φ_d φ_m : M → ℝ) (β : ℝ) (m : M) :
    totalObjective φ_d φ_m β m = φ_d m + β * φ_m m := rfl

/-- Exact Fréchet derivative of `totalObjective`:
$\frac{\partial \phi}{\partial m} = \frac{\partial \phi_d}{\partial m} +
\beta \frac{\partial \phi_m}{\partial m}$, repairing the omitted factor $\beta$ in line 382. -/
theorem hasFDerivAt_totalObjective {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {φ_d φ_m : M → ℝ} {g_d g_m : M →L[ℝ] ℝ} {m : M} (β : ℝ)
    (hd : HasFDerivAt φ_d g_d m) (hm : HasFDerivAt φ_m g_m m) :
    HasFDerivAt (totalObjective φ_d φ_m β) (g_d + β • g_m) m :=
  hd.add (hm.const_mul β)

/-- Combined multi-source / multi-frequency adjoint-state + discrete Tikhonov gradient theorem:
couples `hasFDerivAt_totalDataMisfit_adjointState` with `hasFDerivAt_modelSmoothnessDiscrete` on
`EuclideanSpace ℝ Cell`. -/
theorem hasFDerivAt_totalObjective_adjointState {ι Cell U F D_obs : Type*}
    (S : Finset ι) [Fintype Cell]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup D_obs] [InnerProductSpace ℂ D_obs] [CompleteSpace D_obs]
    (A : ι → EuclideanSpace ℝ Cell → U →L[ℂ] F)
    (A' : ι → EuclideanSpace ℝ Cell →L[ℝ] (U →L[ℂ] F))
    (u : ι → EuclideanSpace ℝ Cell → U) (f : ι → F)
    (W : ι → D_obs →L[ℂ] D_obs) (R : ι → U →L[ℂ] D_obs) (d : ι → D_obs)
    (α : Vec3R) (D : Fin 3 → Matrix Cell Cell ℝ) (m_ref : EuclideanSpace ℝ Cell)
    (β : ℝ) {m : EuclideanSpace ℝ Cell}
    (hA : ∀ p ∈ S, HasFDerivAt (A p) (A' p) m)
    (hA_inv : ∀ p ∈ S, (A p m).IsInvertible)
    (hsol : ∀ p ∈ S, ∀ᶠ m' in 𝓝 m, A p m' (u p m') = f p) :
    let v : ι → F := fun p ↦
      (A p m).adjoint.inverse ((R p).adjoint ((W p).adjoint (W p (d p - R p (u p m)))))
    HasFDerivAt
      (totalObjective (fun m' ↦ ∑ p ∈ S, dataMisfit (W p) (R p) (d p) (u p m'))
        (modelSmoothnessDiscrete α D m_ref) β)
      ((∑ p ∈ S, adjointSensitivityCLM (A' p) (u p m) (v p)) +
        β • innerSL ℝ (modelSmoothnessGrad α D m_ref m)) m := by
  intro v
  exact hasFDerivAt_totalObjective β
    (hasFDerivAt_totalDataMisfit_adjointState S A A' u f W R d hA hA_inv hsol)
    (hasFDerivAt_modelSmoothnessDiscrete α D m_ref m)

/-- Source erratum witness for line 382: whenever $\beta \ne 1$ and the smoothness gradient
$\nabla \phi_m(m) \ne 0$, the true Fréchet derivative $g_d + \beta g_m$ of
$\phi(m) = \phi_d(m) + \beta \phi_m(m)$ strictly differs from the unweighted sum $g_d + g_m$
printed on line 382, so $g_d + g_m$ is not a Fréchet derivative of $\phi$ at $m$. -/
theorem erratum_total_gradient_missing_beta {Cell : Type*} [Fintype Cell]
    {φ_d : EuclideanSpace ℝ Cell → ℝ} {g_d : EuclideanSpace ℝ Cell →L[ℝ] ℝ}
    {α : Vec3R} {D : Fin 3 → Matrix Cell Cell ℝ} {m_ref m : EuclideanSpace ℝ Cell} {β : ℝ}
    (hd : HasFDerivAt φ_d g_d m) (hβ : β ≠ 1)
    (hgrad : modelSmoothnessGrad α D m_ref m ≠ 0) :
    let g_m := innerSL ℝ (modelSmoothnessGrad α D m_ref m)
    g_d + β • g_m ≠ g_d + g_m ∧
      ¬ HasFDerivAt (totalObjective φ_d (modelSmoothnessDiscrete α D m_ref) β) (g_d + g_m) m := by
  intro g_m
  have hne : g_d + β • g_m ≠ g_d + g_m := by
    intro heq
    have hsub : (β - 1) • g_m = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact add_left_cancel heq
    have hgm_zero : g_m = 0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hβ)
    have happ := congrArg (fun L : EuclideanSpace ℝ Cell →L[ℝ] ℝ ↦
      L (modelSmoothnessGrad α D m_ref m)) hgm_zero
    simp only [g_m, innerSL_apply_apply, zero_apply, inner_self_eq_zero] at happ
    exact hgrad happ
  refine ⟨hne, fun hwrong ↦ hne ?_⟩
  exact (hasFDerivAt_totalObjective β hd (hasFDerivAt_modelSmoothnessDiscrete α D m_ref m)).unique
    hwrong

end TotalObjective

/-! ### Iterative Line-Search Update, L-BFGS Recursion, and Steepest-Descent Restart -/

section IterativeDescent

/-- Model parameter line-search update $m^{k+1} = m^k + \alpha \delta m^k$ (line 385). -/
def lineSearchUpdate {M : Type*} [AddCommGroup M] [Module ℝ M] (m δm : M) (α : ℝ) : M :=
  m + α • δm

theorem lineSearchUpdate_def {M : Type*} [AddCommGroup M] [Module ℝ M] (m δm : M) (α : ℝ) :
    lineSearchUpdate m δm α = m + α • δm := rfl

@[simp, grind =]
theorem lineSearchUpdate_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (m δm : M) (α : ℝ) :
    lineSearchUpdate m δm α = m + α • δm := rfl

private lemma steepestDescent_inner_eq {M : Type*} [SeminormedAddCommGroup M]
    [InnerProductSpace ℝ M] (g : M) : ⟪g, -g⟫_ℝ = -‖g‖ ^ 2 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq]

/-- Nonpositivity of the directional derivative $\langle g, -g \rangle_{\mathbb{R}} \le 0$ along
the steepest-descent direction $-g$. -/
theorem steepestDescent_inner_nonpos {M : Type*} [SeminormedAddCommGroup M]
    [InnerProductSpace ℝ M] (g : M) : ⟪g, -g⟫_ℝ ≤ 0 := by
  rw [steepestDescent_inner_eq]
  linarith [sq_nonneg ‖g‖]

/-- Strict descent property $\langle g, -g \rangle_{\mathbb{R}} < 0$ of the steepest-descent
direction $-g$ whenever $g \ne 0$ (lines 389–390). -/
theorem steepestDescent_inner_neg_of_ne_zero {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] {g : M} (hg : g ≠ 0) : ⟪g, -g⟫_ℝ < 0 := by
  rw [steepestDescent_inner_eq]
  exact neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hg) 2)

/-- Sufficient-decrease (Armijo) guarantee along `lineSearchUpdate`: for any direction $\delta m$
with $\langle g, \delta m \rangle_{\mathbb{R}} < 0$ and any $c_1 < 1$, small positive step lengths
$\alpha > 0$ satisfy $\phi(m + \alpha \delta m) < \phi(m) + c_1 \alpha \langle g, \delta m
\rangle_{\mathbb{R}}$. -/
theorem eventually_lineSearchUpdate_armijo_of_inner_neg {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] {φ : M → ℝ} {g m δm : M} {c₁ : ℝ}
    (hφ : HasFDerivAt φ (innerSL ℝ g) m) (hdesc : ⟪g, δm⟫_ℝ < 0) (hc₁ : c₁ < 1) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      φ (lineSearchUpdate m δm α) < φ m + c₁ * α * ⟪g, δm⟫_ℝ := by
  let ψ : ℝ → ℝ := fun α ↦ φ (lineSearchUpdate m δm α) - (φ m + c₁ * α * ⟪g, δm⟫_ℝ)
  have hray : HasDerivAt (fun α : ℝ ↦ lineSearchUpdate m δm α) δm 0 := by
    have hsmul : HasDerivAt (fun α : ℝ ↦ α • δm) ((1 : ℝ) • δm) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const δm
    exact (hsmul.const_add m).congr_deriv (one_smul ℝ δm)
  have hφ' : HasFDerivAt φ (innerSL ℝ g) (lineSearchUpdate m δm 0) := by simpa using hφ
  have hcomp : HasDerivAt (fun α : ℝ ↦ φ (lineSearchUpdate m δm α)) ⟪g, δm⟫_ℝ 0 :=
    (hφ'.comp_hasDerivAt 0 hray).congr_deriv (by simp)
  have hlin : HasDerivAt (fun α : ℝ ↦ φ m + c₁ * α * ⟪g, δm⟫_ℝ) (c₁ * ⟪g, δm⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ c₁ * α * ⟪g, δm⟫_ℝ) (c₁ * 1 * ⟪g, δm⟫_ℝ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul c₁).mul_const ⟪g, δm⟫_ℝ
    exact (h1.const_add (φ m)).congr_deriv (by ring)
  have hψ : HasDerivAt ψ ((1 - c₁) * ⟪g, δm⟫_ℝ) 0 :=
    (hcomp.fun_sub hlin).congr_deriv (by ring)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hneg : (1 - c₁) * ⟪g, δm⟫_ℝ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hc₁) hdesc
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hψ).mono_left
    (nhdsWithin_mono 0 (fun α (hα : α ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr hα.ne'))
  filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with α hα_slope hα_pos
  have hdiv : ψ α / α < 0 := by
    simpa [slope_def_field, hψ0] using hα_slope
  have hψ_neg : ψ α < 0 := by
    have := mul_neg_of_neg_of_pos hdiv hα_pos
    rwa [div_mul_cancel₀ _ hα_pos.ne'] at this
  exact sub_neg.mp hψ_neg

/-- Rank-2 BFGS inverse-Hessian operator update $(I - \rho s y^{\mathrm{T}}) H (I - \rho y
s^{\mathrm{T}}) + \rho s s^{\mathrm{T}}$ with $\rho = \langle y, s \rangle^{-1}$ (Nocedal & Wright
2006, Chapter 7, cited on line 387). -/
noncomputable def bfgsInverseStep {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (H : M → M) (s y g : M) : M :=
  let ρ := (⟪y, s⟫_ℝ)⁻¹
  let v := g - (ρ * ⟪s, g⟫_ℝ) • y
  let w := H v
  (w - (ρ * ⟪y, w⟫_ℝ) • s) + (ρ * ⟪s, g⟫_ℝ) • s

/-- Multi-step L-BFGS inverse-Hessian operator obtained by folding `bfgsInverseStep` over stored
secant pairs `(s, y)` starting from `γ • id` (line 387). -/
noncomputable def lbfgsOp {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (γ : ℝ) (history : List (M × M)) (g : M) : M :=
  (history.foldl (fun H p ↦ bfgsInverseStep H p.1 p.2) (fun x ↦ γ • x)) g

/-- L-BFGS quasi-Newton search direction $\delta m = -H_k g$ (line 387). -/
noncomputable def lbfgsDir {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (γ : ℝ) (history : List (M × M)) (g : M) : M :=
  -lbfgsOp γ history g

@[simp]
theorem lbfgsDir_nil {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (γ : ℝ) (g : M) : lbfgsDir γ [] g = -(γ • g) := rfl

private lemma bfgsInverseStep_pos {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {H : M → M} (hH0 : H 0 = 0) (hHpos : ∀ x : M, x ≠ 0 → 0 < ⟪x, H x⟫_ℝ)
    {s y : M} (hcurv : 0 < ⟪y, s⟫_ℝ) :
    bfgsInverseStep H s y 0 = 0 ∧
      ∀ g : M, g ≠ 0 → 0 < ⟪g, bfgsInverseStep H s y g⟫_ℝ := by
  refine ⟨by simp [bfgsInverseStep, hH0], fun g hg ↦ ?_⟩
  let ρ := (⟪y, s⟫_ℝ)⁻¹
  let v := g - (ρ * ⟪s, g⟫_ℝ) • y
  have hquad : ⟪g, bfgsInverseStep H s y g⟫_ℝ = ⟪v, H v⟫_ℝ + ρ * ⟪s, g⟫_ℝ ^ 2 := by
    dsimp [bfgsInverseStep, ρ, v]
    rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm g s]
    ring
  rw [hquad]
  have hρ : 0 < ρ := inv_pos.mpr hcurv
  by_cases hv : v = 0
  · have hsg : ⟪s, g⟫_ℝ ≠ 0 := by
      intro h0
      apply hg
      have : v = g := by simp [v, h0]
      exact this.symm.trans hv
    rw [hv, hH0, inner_zero_right, zero_add]
    exact mul_pos hρ (sq_pos_of_ne_zero hsg)
  · exact add_pos_of_pos_of_nonneg (hHpos v hv) (mul_nonneg hρ.le (sq_nonneg _))

/-- Under positive initial scaling $\gamma > 0$ and the secant curvature condition
$\langle y, s \rangle_{\mathbb{R}} > 0$ on stored pairs, `lbfgsDir γ history g` is a strict descent
direction whenever $g \ne 0$. -/
theorem lbfgsDir_inner_neg_of_ne_zero {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {γ : ℝ} (hγ : 0 < γ) {history : List (M × M)}
    (hcurv : ∀ p ∈ history, 0 < ⟪p.2, p.1⟫_ℝ) {g : M} (hg : g ≠ 0) :
    ⟪g, lbfgsDir γ history g⟫_ℝ < 0 := by
  suffices h : ∀ (L : List (M × M)) (H : M → M),
      H 0 = 0 → (∀ x : M, x ≠ 0 → 0 < ⟪x, H x⟫_ℝ) →
      (∀ p ∈ L, 0 < ⟪p.2, p.1⟫_ℝ) →
      (L.foldl (fun H' p ↦ bfgsInverseStep H' p.1 p.2) H) 0 = 0 ∧
        ∀ x : M, x ≠ 0 → 0 < ⟪x, (L.foldl (fun H' p ↦ bfgsInverseStep H' p.1 p.2) H) x⟫_ℝ by
    have hpos := (h history (fun x ↦ γ • x) (smul_zero γ)
      (fun x hx ↦ by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_pos hγ (pow_pos (norm_pos_iff.mpr hx) 2))
      hcurv).2 g hg
    rw [lbfgsDir, inner_neg_right]
    exact neg_lt_zero.mpr hpos
  intro L
  induction L with
  | nil =>
      intro H hH0 hHpos _
      exact ⟨hH0, hHpos⟩
  | cons p tl ih =>
      intro H hH0 hHpos hL
      have hstep := bfgsInverseStep_pos hH0 hHpos (hL p List.mem_cons_self)
      exact ih (bfgsInverseStep H p.1 p.2) hstep.1 hstep.2
        (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))

/-- L-BFGS direction with steepest-descent restart upon line-search failure (lines 389–390): uses
`lbfgsDir γ history g` while line search succeeds, and restarts with `-g` (`lbfgsDir 1 [] g`)
after failure. -/
noncomputable def restartLineSearchDir {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (lineSearchSucceeded : Bool) (γ : ℝ) (history : List (M × M)) (g : M) : M :=
  if lineSearchSucceeded then lbfgsDir γ history g else -g

@[simp]
theorem restartLineSearchDir_false {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (γ : ℝ) (history : List (M × M)) (g : M) :
    restartLineSearchDir false γ history g = -g := rfl

/-- Both branches of `restartLineSearchDir` yield a strict descent direction whenever $g \ne 0$
(with $\gamma > 0$ and valid curvature pairs when `lineSearchSucceeded = true`, and unconditionally
upon steepest-descent restart `lineSearchSucceeded = false`). -/
theorem restartLineSearchDir_inner_neg_of_ne_zero {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] (lineSearchSucceeded : Bool) {γ : ℝ} {history : List (M × M)}
    (hvalid : lineSearchSucceeded = true → 0 < γ ∧ ∀ p ∈ history, 0 < ⟪p.2, p.1⟫_ℝ)
    {g : M} (hg : g ≠ 0) :
    ⟪g, restartLineSearchDir lineSearchSucceeded γ history g⟫_ℝ < 0 := by
  cases lineSearchSucceeded with
  | false => exact steepestDescent_inner_neg_of_ne_zero hg
  | true =>
      obtain ⟨hγ, hcurv⟩ := hvalid rfl
      exact lbfgsDir_inner_neg_of_ne_zero hγ hcurv hg

end IterativeDescent

/-! ### Logarithmic Resistivity Re-parameterization and Chain Rule -/

section LogResistivity

/-- Physical resistivity $\rho(m) = e^m > 0$ associated with dimensionless log-resistivity
parameter $m = \ln \rho$ (lines 391–393). -/
noncomputable def resistivityOfLogParam (m : ℝ) : ℝ := Real.exp m

theorem resistivityOfLogParam_def (m : ℝ) : resistivityOfLogParam m = Real.exp m := rfl

/-- Strict positivity $\rho(m) = e^m > 0$ of `resistivityOfLogParam`. -/
theorem resistivityOfLogParam_pos (m : ℝ) : 0 < resistivityOfLogParam m :=
  Real.exp_pos m

/-- Nonvanishing $\rho(m) \ne 0$ of `resistivityOfLogParam`. -/
theorem resistivityOfLogParam_ne_zero (m : ℝ) : resistivityOfLogParam m ≠ 0 :=
  (resistivityOfLogParam_pos m).ne'

/-- Logarithmic transformation $m(\rho) = \ln \rho$ mapping positive resistivity $\rho > 0$ to
log-resistivity $m \in \mathbb{R}$ (line 391). -/
noncomputable def logParamOfResistivity (ρ : ℝ) : ℝ := Real.log ρ

theorem logParamOfResistivity_def (ρ : ℝ) : logParamOfResistivity ρ = Real.log ρ := rfl

/-- Scalar reciprocal map $\sigma(\rho) = \rho^{-1}$ relating scalar conductivity to scalar
resistivity. -/
noncomputable def conductivityOfResistivity (ρ : ℝ) : ℝ := ρ⁻¹

theorem conductivityOfResistivity_def (ρ : ℝ) : conductivityOfResistivity ρ = ρ⁻¹ := rfl

/-- Electrical conductivity $\sigma(m) = \rho(m)^{-1} = e^{-m}$ under logarithmic resistivity
re-parameterization (lines 391–395). -/
noncomputable def conductivityOfLogParam (m : ℝ) : ℝ := (resistivityOfLogParam m)⁻¹

theorem conductivityOfLogParam_def (m : ℝ) :
    conductivityOfLogParam m = (resistivityOfLogParam m)⁻¹ := rfl

/-- Exponential identity $\sigma(m) = e^{-m}$ for `conductivityOfLogParam`. -/
theorem conductivityOfLogParam_eq_exp_neg (m : ℝ) :
    conductivityOfLogParam m = Real.exp (-m) := by
  rw [conductivityOfLogParam_def, resistivityOfLogParam_def, Real.exp_neg]

/-- Strict positivity $\sigma(m) > 0$ of `conductivityOfLogParam`. -/
theorem conductivityOfLogParam_pos (m : ℝ) : 0 < conductivityOfLogParam m :=
  inv_pos.mpr (resistivityOfLogParam_pos m)

/-- Left inverse $\ln(e^m) = m$ of logarithmic resistivity parameterization. -/
@[simp]
theorem logParamOfResistivity_resistivityOfLogParam (m : ℝ) :
    logParamOfResistivity (resistivityOfLogParam m) = m :=
  Real.log_exp m

/-- Right inverse $e^{\ln \rho} = \rho$ for strictly positive resistivity $\rho > 0$. -/
theorem resistivityOfLogParam_logParamOfResistivity {ρ : ℝ} (hρ : 0 < ρ) :
    resistivityOfLogParam (logParamOfResistivity ρ) = ρ :=
  Real.exp_log hρ

/-- Isotropic $3 \times 3$ conductivity tensor $\sigma(m) I_3$ inverts via `resistivityTensor` to
$\rho(m) I_3$. -/
theorem isotropic_resistivityTensor_of_logParam (m : ℝ) :
    resistivityTensor (conductivityOfLogParam m • (1 : Mat3R)) =
      resistivityOfLogParam m • (1 : Mat3R) := by
  rw [isotropic_resistivityTensor (conductivityOfLogParam_pos m).ne', conductivityOfLogParam_def,
    inv_inv]

/-- Derivative $\frac{\partial \rho}{\partial m} = e^m = \rho(m)$ of `resistivityOfLogParam`
(line 395). -/
theorem hasDerivAt_resistivityOfLogParam (m : ℝ) :
    HasDerivAt resistivityOfLogParam (resistivityOfLogParam m) m :=
  Real.hasDerivAt_exp m

/-- Derivative $\frac{\partial \sigma}{\partial \rho} = -\rho^{-2}$ of `conductivityOfResistivity`
for $\rho \ne 0$ (line 395). -/
theorem hasDerivAt_conductivityOfResistivity {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt conductivityOfResistivity (-(ρ ^ 2)⁻¹) ρ :=
  hasDerivAt_inv hρ

/-- Derivative $\frac{\partial \sigma}{\partial m} = -\frac{1}{\rho(m)} = -e^{-m}$ obtained by
composing $\rho(m) = e^m$ and $\sigma(\rho) = \rho^{-1}$. -/
theorem hasDerivAt_conductivityOfLogParam (m : ℝ) :
    HasDerivAt conductivityOfLogParam (-(1 / resistivityOfLogParam m)) m := by
  have hcomp := (hasDerivAt_conductivityOfResistivity (resistivityOfLogParam_ne_zero m)).comp m
    (hasDerivAt_resistivityOfLogParam m)
  refine hcomp.congr_deriv ?_
  have hne := resistivityOfLogParam_ne_zero m
  field_simp [hne]

/-- Chain rule for re-parameterized CSEM misfit sensitivity (line 395):
$\frac{\partial \phi}{\partial m} = \frac{\partial \rho}{\partial m} \cdot
\frac{\partial \sigma}{\partial \rho} \cdot \frac{\partial \phi}{\partial \sigma} =
-\frac{1}{\rho(m)} \frac{\partial \phi}{\partial \sigma} =
-e^{-m} \frac{\partial \phi}{\partial \sigma}$. -/
theorem hasDerivAt_comp_conductivityOfLogParam {φ : ℝ → ℝ} {g_σ : ℝ} (m : ℝ)
    (hφ : HasDerivAt φ g_σ (conductivityOfLogParam m)) :
    HasDerivAt (fun m' ↦ φ (conductivityOfLogParam m'))
      (-(1 / resistivityOfLogParam m) * g_σ) m ∧
    resistivityOfLogParam m * (-(resistivityOfLogParam m ^ 2)⁻¹) * g_σ =
      (-(1 / resistivityOfLogParam m) * g_σ) ∧
    (-(1 / resistivityOfLogParam m) * g_σ) = -Real.exp (-m) * g_σ := by
  have hne := resistivityOfLogParam_ne_zero m
  refine ⟨?_, by field_simp [hne], ?_⟩
  · exact (hφ.comp m (hasDerivAt_conductivityOfLogParam m)).congr_deriv (by ring)
  · rw [one_div, ← conductivityOfLogParam_def, conductivityOfLogParam_eq_exp_neg]

/-- Isotropic CSEM Maxwell cell sensitivity with respect to log-resistivity $m_{c_0} = \ln \rho$:
composing `hasDerivAt_dataMisfit_isotropic` with `conductivityOfLogParam` yields
$\frac{\partial \phi_d}{\partial m_{c_0}} = \frac{1}{\rho(m_0)} \Re(\underline{\bar{E}}_x E_x +
\underline{\bar{E}}_y E_y + \underline{\bar{E}}_z E_z)$. -/
theorem hasDerivAt_dataMisfit_isotropic_logResistivity {Cell U_d : Type*}
    [Fintype Cell] [DecidableEq Cell]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ₀ : Cell → Mat3R) (c₀ : Cell)
    (W : U_d →L[ℂ] U_d)
    (R : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ] U_d) (d : U_d)
    {u : ℝ → EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))}
    {f : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))} (m₀ : ℝ)
    (hA_inv : (maxwellCellForwardOp C M_μ ω σ₀).IsInvertible)
    (hsol : ∀ᶠ s in 𝓝 (conductivityOfLogParam m₀),
      maxwellCellForwardOp C M_μ ω
        (fun c ↦ σ₀ c + (s - conductivityOfLogParam m₀) • (if c = c₀ then (1 : Mat3R) else 0))
        (u s) = f) :
    let A₀ := maxwellCellForwardOp C M_μ ω σ₀
    let v := A₀.adjoint.inverse
      (R.adjoint (W.adjoint (W (d - R (u (conductivityOfLogParam m₀))))))
    HasDerivAt (fun m ↦ dataMisfit W R d (u (conductivityOfLogParam m)))
      ((1 / resistivityOfLogParam m₀) *
        Complex.re
          (star (v (Sum.inl (c₀, 0))) * (u (conductivityOfLogParam m₀)) (Sum.inl (c₀, 0)) +
            star (v (Sum.inl (c₀, 1))) * (u (conductivityOfLogParam m₀)) (Sum.inl (c₀, 1)) +
            star (v (Sum.inl (c₀, 2))) * (u (conductivityOfLogParam m₀)) (Sum.inl (c₀, 2))))
      m₀ := by
  intro A₀ v
  have hσ := hasDerivAt_dataMisfit_isotropic C M_μ ω σ₀ c₀ W R d hA_inv hsol
  have hchain := (hasDerivAt_comp_conductivityOfLogParam m₀ hσ).1
  refine hchain.congr_deriv ?_
  ring

end LogResistivity

/-! ### Box Bound Constraints and Intended-Domain 3D Grid Non-Vacuity Witness -/

section BoxBoundsAndWitness

/-- Scalar box-constraint clamping operator $\min(\max(m, m_{\min}), m_{\max})$ projecting model
parameters into $[m_{\min}, m_{\max}]$ (lines 397–398). -/
def boxClamp (m_min m_max m : ℝ) : ℝ := min (max m m_min) m_max

theorem boxClamp_def (m_min m_max m : ℝ) :
    boxClamp m_min m_max m = min (max m m_min) m_max := rfl

/-- When $m_{\min} \le m_{\max}$, `boxClamp m_min m_max m` lies in $[m_{\min}, m_{\max}]$. -/
theorem boxClamp_mem_Icc {m_min m_max : ℝ} (h : m_min ≤ m_max) (m : ℝ) :
    boxClamp m_min m_max m ∈ Set.Icc m_min m_max :=
  ⟨le_min (le_max_right m m_min) h, min_le_right _ _⟩

/-- Points already in $[m_{\min}, m_{\max}]$ are fixed by `boxClamp`. -/
theorem boxClamp_eq_self_of_mem_Icc {m_min m_max m : ℝ} (hm : m ∈ Set.Icc m_min m_max) :
    boxClamp m_min m_max m = m := by
  rw [boxClamp_def, max_eq_left hm.1, min_eq_left hm.2]

@[simp]
theorem boxClamp_idem {m_min m_max : ℝ} (h : m_min ≤ m_max) (m : ℝ) :
    boxClamp m_min m_max (boxClamp m_min m_max m) = boxClamp m_min m_max m :=
  boxClamp_eq_self_of_mem_Icc (boxClamp_mem_Icc h m)

/-- Non-expansiveness (1-Lipschitz property) of `boxClamp`. -/
theorem abs_boxClamp_sub_boxClamp_le (m_min m_max m₁ m₂ : ℝ) :
    |boxClamp m_min m_max m₁ - boxClamp m_min m_max m₂| ≤ |m₁ - m₂| := by
  rw [boxClamp_def, boxClamp_def]
  rcases le_total m₁ m_min with h1 | h1 <;>
    rcases le_total m₂ m_min with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    rcases le_total m_min m_max with hb | hb <;>
    rcases le_total m₁ m_max with u1 | u1 <;>
    rcases le_total m₂ m_max with u2 | u2 <;>
    simp only [min_eq_left hb, min_eq_right hb, min_eq_left u1, min_eq_right u1,
      min_eq_left u2, min_eq_right u2, sub_self, abs_zero] <;>
    first
    | exact abs_nonneg _
    | (rw [abs_le]; constructor <;> cases abs_cases (m₁ - m₂) <;> linarith)

/-- Metric-projection optimality of `boxClamp`: for $m_{\min} \le m_{\max}$ and any feasible
$y \in [m_{\min}, m_{\max}]$, $|m - \mathrm{boxClamp}(m)| \le |m - y|$. -/
theorem abs_sub_boxClamp_le_of_mem_Icc {m_min m_max : ℝ} (h : m_min ≤ m_max) (m : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc m_min m_max) :
    |m - boxClamp m_min m_max m| ≤ |m - y| := by
  rw [boxClamp_def]
  rcases le_total m m_min with hl | hl
  · rw [max_eq_right hl, min_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr (hl.trans hy.1))]
    linarith [hy.1]
  · rw [max_eq_left hl]
    rcases le_total m m_max with hu | hu
    · simp [min_eq_left hu]
    · rw [min_eq_right hu]
      rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hu))]
      linarith [hy.2]

/-- Cellwise box-constraint projection on Euclidean model space `EuclideanSpace ℝ Cell`. -/
noncomputable def boxClampEuclidean {Cell : Type*} (m_min m_max m : EuclideanSpace ℝ Cell) :
    EuclideanSpace ℝ Cell :=
  WithLp.toLp 2 fun c ↦ boxClamp (m_min c) (m_max c) (m c)

@[simp, grind =]
theorem boxClampEuclidean_apply {Cell : Type*} (m_min m_max m : EuclideanSpace ℝ Cell)
    (c : Cell) :
    boxClampEuclidean m_min m_max m c = boxClamp (m_min c) (m_max c) (m c) := rfl

/-- Cellwise feasibility of `boxClampEuclidean` and resulting physical resistivity bounds
$\rho_c \in [e^{m_{\min,c}}, e^{m_{\max,c}}]$. -/
theorem boxClampEuclidean_mem_Icc_and_resistivity {Cell : Type*}
    {m_min m_max : EuclideanSpace ℝ Cell} (h : ∀ c, m_min c ≤ m_max c)
    (m : EuclideanSpace ℝ Cell) (c : Cell) :
    boxClampEuclidean m_min m_max m c ∈ Set.Icc (m_min c) (m_max c) ∧
      resistivityOfLogParam (boxClampEuclidean m_min m_max m c) ∈
        Set.Icc (resistivityOfLogParam (m_min c)) (resistivityOfLogParam (m_max c)) := by
  have hm := boxClamp_mem_Icc (h c) (m c)
  exact ⟨hm, ⟨Real.exp_le_exp.mpr hm.1, Real.exp_le_exp.mpr hm.2⟩⟩

/-- Intended-domain non-vacuity witness on an 8-cell 3D grid `Fin 2 × Fin 2 × Fin 2` using the
paper's physical parameters ($\beta = 0.01 \ne 1$, $\alpha = (1, 1, 0.1)$, grid spacings
$\Delta = (60, 60, 25)$, seawater/background/hydrocarbon resistivities $0.3, 5, 100\ \Omega\cdot
\mathrm{m}$ from lines 391, 401, and 406): verifies positive continuous and discrete smoothness
penalties, nonzero smoothness gradient, missing-$\beta$ gradient discrepancy, strict steepest
descent, valid box clamping, and nonzero log-resistivity chain-rule factor. -/
theorem exists_nontrivial_regularizedInversion_witness :
    let α : Vec3R := ![1, 1, (1 / 10 : ℝ)]
    let Δ : Vec3R := ![60, 60, 25]
    let β : ℝ := 1 / 100
    let D := gridFiniteDiff3D 2 2 2 Δ
    let m_ref : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun _ ↦ Real.log 5
    let m : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun c ↦ if c = (0, 0, 0) then Real.log 1 else Real.log 5
    let m_min : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun _ ↦ Real.log (3 / 10)
    let m_max : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun _ ↦ Real.log 100
    let g_m := modelSmoothnessGrad α D m_ref m
    0 < modelSmoothnessContinuous (Set.Icc ![-2000, -2000, 0] ![2000, 2000, 1500]) α 0
        (fun x ↦ ![1, 0, 0] ⬝ᵥ x) ∧
      0 < modelSmoothnessDiscrete α D m_ref m ∧
      g_m ≠ 0 ∧
      ¬ HasFDerivAt (totalObjective (fun _ ↦ (0 : ℝ)) (modelSmoothnessDiscrete α D m_ref) β)
          (0 + innerSL ℝ g_m) m ∧
      ⟪g_m, -g_m⟫_ℝ < 0 ∧
      (∀ c, boxClampEuclidean m_min m_max (lineSearchUpdate m (-g_m) 1) c ∈
        Set.Icc (m_min c) (m_max c)) ∧
      -(1 / resistivityOfLogParam (m (0, 0, 0))) = -1 := by
  intro α Δ β D m_ref m m_min m_max g_m
  have hhab : (![-2000, -2000, (0 : ℝ)] : Vec3R) ≤ ![2000, 2000, 1500] := by
    intro i; fin_cases i <;> norm_num
  have hcont : 0 < modelSmoothnessContinuous (Set.Icc ![-2000, -2000, 0] ![2000, 2000, 1500]) α 0
      (fun x ↦ ![1, 0, 0] ⬝ᵥ x) := by
    have heq := modelSmoothnessContinuous_box_affine hhab α ![1, 0, 0] 0
    simp only [Pi.zero_apply, zero_add, Fin.prod_univ_three, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, α] at heq
    rw [heq]; norm_num
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hgrad_val : discreteAnisotropicGradCLM α D (m - m_ref) ((0, 0, 0), 0) =
      Real.log 5 / 60 := by
    simp only [discreteAnisotropicGradCLM_apply, α, D, gridFiniteDiff3D, Δ, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, m, m_ref, Real.log_one]
    norm_num
    ring
  have hdisc_ne : discreteAnisotropicGradCLM α D (m - m_ref) ≠ 0 := by
    intro h0
    have hval := congrArg (fun w : EuclideanSpace ℝ ((Fin 2 × Fin 2 × Fin 2) × Fin 3) ↦
      w ((0, 0, 0), 0)) h0
    rw [hgrad_val] at hval
    simp only [PiLp.zero_apply] at hval
    linarith
  have hdisc_pos : 0 < modelSmoothnessDiscrete α D m_ref m := by
    rw [modelSmoothnessDiscrete_def]
    exact mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hdisc_ne) 2)
  have hgm_ne : g_m ≠ 0 := by
    intro h0
    have hin : ⟪g_m, m - m_ref⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    dsimp only [g_m] at hin
    rw [modelSmoothnessGrad_def, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hin
    exact hdisc_ne hin
  have herr := (erratum_total_gradient_missing_beta (φ_d := fun _ ↦ (0 : ℝ)) (g_d := 0)
    (β := β) (hasFDerivAt_const (0 : ℝ) m) (by norm_num [β]) hgm_ne).2
  have hbounds : ∀ c, m_min c ≤ m_max c := fun _ ↦
    Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨hcont, hdisc_pos, hgm_ne, herr, steepestDescent_inner_neg_of_ne_zero hgm_ne,
    fun c ↦ (boxClampEuclidean_mem_Icc_and_resistivity hbounds _ c).1, ?_⟩
  simp [m, resistivityOfLogParam_def]

end BoxBoundsAndWitness

end Papers.arxiv_2211_16665
