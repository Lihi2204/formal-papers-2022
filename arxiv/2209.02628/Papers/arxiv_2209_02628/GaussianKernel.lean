module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
import PaperLib.Probability.Diffusion.FokkerPlanckPotential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Multivariate Gaussian Test Kernels and Analytical Derivatives

Formalization of the multivariate Gaussian test kernel properties, Schwartz membership, unit
$L^1$ norm, analytical first and second partial derivatives (`eq.gauss`, `eq.gauss1`, `eq.gauss2`),
counterexample and sharp repair for the diagonal second-derivative identity (`main.tex:1280`), and
generator action from Lu, Zeng, Jiang, Zhu, and Hu (`arXiv:2209.02628`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.gaussianKernel_pos`,
  `Papers.arxiv_2209_02628.gaussianKernel_eq_prod_gaussianPDFReal`,
  `Papers.arxiv_2209_02628.integral_gaussianKernel_eq_one`, and
  `Papers.arxiv_2209_02628.integral_abs_gaussianKernel_eq_one`: positivity and unit $L^1$ norm.
- `Papers.arxiv_2209_02628.gaussianSchwartz`,
  `Papers.arxiv_2209_02628.contDiff_gaussianKernel`: Schwartz membership and smoothness.
- `Papers.arxiv_2209_02628.coordPartial_gaussianKernel`,
  `Papers.arxiv_2209_02628.coordPartial_coordPartial_gaussianKernel_ne`,
  `Papers.arxiv_2209_02628.coordPartial_coordPartial_gaussianKernel_eq`,
  `Papers.arxiv_2209_02628.eq_gauss2_diag_repair`,
  `Papers.arxiv_2209_02628.eq_gauss2_diag_counterexample`, and
  `Papers.arxiv_2209_02628.generatorAction_gaussianKernel`: analytical derivatives,
  counterexample to the printed diagonal expression in `eq.gauss2`, and generator evaluation.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal Matrix SchwartzMap Topology

/-- The multivariate Gaussian test kernel is strictly positive whenever all bandwidths
$\gamma_i > 0$. -/
theorem gaussianKernel_pos {d : ℕ} (ρ γ x : Fin d → ℝ) (hγ : ∀ i : Fin d, 0 < γ i) :
    0 < gaussianKernel ρ γ x := by
  rw [gaussianKernel_apply]
  refine Finset.prod_pos fun i _ ↦ mul_pos ?_ (Real.exp_pos _)
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact one_div_pos.mpr (mul_pos (hγ i) hsqrt)

/-- Factorized identification of `gaussianKernel` with the product of one-dimensional Mathlib
Gaussian probability densities `ProbabilityTheory.gaussianPDFReal`. -/
lemma gaussianKernel_eq_prod_gaussianPDFReal {d : ℕ} (ρ γ x : Fin d → ℝ)
    (hγ : ∀ i : Fin d, 0 < γ i) :
    gaussianKernel ρ γ x =
      ∏ i : Fin d, gaussianPDFReal (ρ i) (⟨(γ i) ^ 2, sq_nonneg (γ i)⟩ : ℝ≥0) (x i) := by
  rw [gaussianKernel_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let v : ℝ≥0 := ⟨(γ i) ^ 2, sq_nonneg (γ i)⟩
  change (1 / (γ i * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(1 / 2 : ℝ) * ((x i - ρ i) / γ i) ^ 2) = gaussianPDFReal (ρ i) v (x i)
  rw [gaussianPDFReal_def]
  have hγi : 0 < γ i := hγ i
  have hv : (v : ℝ) = (γ i) ^ 2 := rfl
  have hsq : Real.sqrt (2 * Real.pi * (v : ℝ)) = γ i * Real.sqrt (2 * Real.pi) := by
    rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_sq hγi.le, mul_comm]
  have hexp : -(1 / 2 : ℝ) * ((x i - ρ i) / γ i) ^ 2 = -(x i - ρ i) ^ 2 / (2 * (v : ℝ)) := by
    rw [hv]
    field_simp [hγi.ne']
  rw [hsq, hexp, one_div]

/-- The multivariate Gaussian test kernel integrates to $1$ over $\mathbb{R}^d$. -/
theorem integral_gaussianKernel_eq_one {d : ℕ} (ρ γ : Fin d → ℝ) (hγ : ∀ i : Fin d, 0 < γ i) :
    ∫ x : Fin d → ℝ, gaussianKernel ρ γ x = 1 := by
  let v : Fin d → ℝ≥0 := fun i ↦ ⟨(γ i) ^ 2, sq_nonneg (γ i)⟩
  have hEq : (fun x : Fin d → ℝ ↦ gaussianKernel ρ γ x) =
      fun x ↦ ∏ i : Fin d, gaussianPDFReal (ρ i) (v i) (x i) :=
    funext fun x ↦ gaussianKernel_eq_prod_gaussianPDFReal ρ γ x hγ
  rw [hEq, MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i u ↦ gaussianPDFReal (ρ i) (v i) u)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hv : v i ≠ 0 := by
    intro h
    have hval : (γ i) ^ 2 = 0 := congrArg NNReal.toReal h
    exact (hγ i).ne' (sq_eq_zero_iff.mp hval)
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (ρ i) hv

/-- The $L^1$ norm of the multivariate Gaussian test kernel is $1$ (verifying the unit test-kernel
bound in Assumption 1(3)). -/
theorem integral_abs_gaussianKernel_eq_one {d : ℕ} (ρ γ : Fin d → ℝ)
    (hγ : ∀ i : Fin d, 0 < γ i) :
    ∫ x : Fin d → ℝ, |gaussianKernel ρ γ x| = 1 := by
  have hEq : (fun x : Fin d → ℝ ↦ |gaussianKernel ρ γ x|) = fun x ↦ gaussianKernel ρ γ x :=
    funext fun x ↦ abs_of_pos (gaussianKernel_pos ρ γ x hγ)
  rw [hEq]
  exact integral_gaussianKernel_eq_one ρ γ hγ

private noncomputable def gaussianScaleCLE {d : ℕ} (γ : Fin d → ℝ) (hγ : ∀ i : Fin d, 0 < γ i) :
    (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i / γ i)
      invFun := fun y i ↦ γ i * y i
      map_add' := fun x y ↦ by ext i; simp [add_div]
      map_smul' := fun c x ↦ by ext i; simp [mul_div_assoc]
      left_inv := fun x ↦ by ext i; exact mul_div_cancel₀ _ (hγ i).ne'
      right_inv := fun y ↦ by ext i; exact mul_div_cancel_left₀ _ (hγ i).ne' }

/-- The multivariate Gaussian test kernel as an element of the Schwartz space
$\mathcal{S}(\mathbb{R}^d, \mathbb{R})$. -/
noncomputable def gaussianSchwartz {d : ℕ} (ρ γ : Fin d → ℝ) (hγ : ∀ i : Fin d, 0 < γ i) :
    𝓢(Fin d → ℝ, ℝ) :=
  (∏ i : Fin d, (1 / (γ i * Real.sqrt (2 * Real.pi)))) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (gaussianScaleCLE γ hγ)
      ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d))
        (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM)).compSubConstCLM ℝ ρ)

@[simp]
lemma gaussianSchwartz_apply {d : ℕ} (ρ γ : Fin d → ℝ) (hγ : ∀ i : Fin d, 0 < γ i)
    (x : Fin d → ℝ) :
    gaussianSchwartz ρ γ hγ x = gaussianKernel ρ γ x := by
  simp only [gaussianSchwartz, smul_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.reCLM_apply, smul_eq_mul]
  have hre : (Complex.exp (-(1 / 2 : ℂ) * (‖gaussianScaleCLE γ hγ (x - ρ)‖ : ℂ) ^ 2)).re =
      Real.exp (-(1 / 2 : ℝ) * ‖gaussianScaleCLE γ hγ (x - ρ)‖ ^ 2) := by
    have hcast : -(1 / 2 : ℂ) * (‖gaussianScaleCLE γ hγ (x - ρ)‖ : ℂ) ^ 2 =
        ((-(1 / 2 : ℝ) * ‖gaussianScaleCLE γ hγ (x - ρ)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.exp_ofReal_re]
  have hnorm : ‖gaussianScaleCLE γ hγ (x - ρ)‖ ^ 2 =
      ∑ i : Fin d, ((x i - ρ i) / γ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(x i - ρ i) / γ i‖ ^ 2 = ((x i - ρ i) / γ i) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  rw [hre, hnorm, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, gaussianKernel_apply]

/-- Smoothness of `gaussianKernel` on $\mathbb{R}^d$. -/
theorem contDiff_gaussianKernel {d : ℕ} (ρ γ : Fin d → ℝ) (hγ : ∀ i : Fin d, 0 < γ i) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianKernel ρ γ) := by
  have hEq : gaussianKernel ρ γ = fun x ↦ gaussianSchwartz ρ γ hγ x :=
    funext fun x ↦ (gaussianSchwartz_apply ρ γ hγ x).symm
  rw [hEq]
  exact (gaussianSchwartz ρ γ hγ).smooth'

/-- First coordinate partial derivative of the multivariate Gaussian kernel:
$\partial_{x_i} \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma}) =
-\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma}) \frac{x_i - \rho_i}{\gamma_i^2}$. -/
theorem coordPartial_gaussianKernel {d : ℕ} (ρ γ : Fin d → ℝ)
    (hγ : ∀ k : Fin d, 0 < γ k) (i : Fin d) (x : Fin d → ℝ) :
    coordPartial i (gaussianKernel ρ γ) x =
      -gaussianKernel ρ γ x * ((x i - ρ i) / (γ i) ^ 2) := by
  rw [coordPartial_eq_deriv_update]
  let f : Fin d → ℝ → ℝ := fun k t ↦
    (1 / (γ k * Real.sqrt (2 * Real.pi))) * Real.exp (-(1 / 2 : ℝ) * ((t - ρ k) / γ k) ^ 2)
  have hupd : (fun t : ℝ ↦ gaussianKernel ρ γ (Function.update x i t)) =
      fun t : ℝ ↦ (∏ k ∈ Finset.univ.erase i, f k (x k)) * f i t := by
    funext t
    rw [gaussianKernel_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [f, Function.update_of_ne hki]
    · simp [f]
  have hsub : HasDerivAt (fun t : ℝ ↦ (t - ρ i) / γ i) (1 / γ i) (x i) := by
    simpa using ((hasDerivAt_id (x i)).sub_const (ρ i)).div_const (γ i)
  have hsq : HasDerivAt (fun t : ℝ ↦ ((t - ρ i) / γ i) ^ 2)
      (2 * ((x i - ρ i) / γ i) ^ (2 - 1) * (1 / γ i)) (x i) :=
    hsub.pow 2
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * ((t - ρ i) / γ i) ^ 2)
      (-((x i - ρ i) / (γ i) ^ 2)) (x i) := by
    have h := hsq.const_mul (-(1 / 2 : ℝ))
    convert h using 1
    have hγi : γ i ≠ 0 := (hγ i).ne'
    simp only [Nat.reduceSub, pow_one]
    field_simp [hγi]
  have hfi : HasDerivAt (f i) (f i (x i) * (-((x i - ρ i) / (γ i) ^ 2))) (x i) := by
    have h := (hexp_arg.exp).const_mul (1 / (γ i * Real.sqrt (2 * Real.pi)))
    convert h using 1
    dsimp only [f]
    ring
  have hprod_deriv : HasDerivAt
      (fun t : ℝ ↦ (∏ k ∈ Finset.univ.erase i, f k (x k)) * f i t)
      ((∏ k ∈ Finset.univ.erase i, f k (x k)) *
        (f i (x i) * (-((x i - ρ i) / (γ i) ^ 2)))) (x i) :=
    hfi.const_mul (∏ k ∈ Finset.univ.erase i, f k (x k))
  rw [hupd, hprod_deriv.deriv]
  have hkern : (∏ k ∈ Finset.univ.erase i, f k (x k)) * f i (x i) = gaussianKernel ρ γ x := by
    rw [gaussianKernel_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  calc
    (∏ k ∈ Finset.univ.erase i, f k (x k)) * (f i (x i) * -((x i - ρ i) / (γ i) ^ 2))
      = ((∏ k ∈ Finset.univ.erase i, f k (x k)) * f i (x i)) * -((x i - ρ i) / (γ i) ^ 2) := by
        ring
    _ = -gaussianKernel ρ γ x * ((x i - ρ i) / (γ i) ^ 2) := by
        rw [hkern]
        ring

private lemma differentiableAt_update_of_differentiable {d : ℕ} (i : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : Differentiable ℝ F) (y : Fin d → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ ↦ F (Function.update y i u)) t := by
  have hupd : Differentiable ℝ (Function.update y i) :=
    differentiable_pi.mpr fun j ↦ by by_cases hj : j = i <;> simp [hj]
  exact (hF _).comp t (hupd t)

private lemma coordPartial_gaussian_linear {d : ℕ} (ρ γ : Fin d → ℝ)
    (i j : Fin d) (x : Fin d → ℝ) :
    coordPartial i (fun y ↦ (y j - ρ j) / (γ j) ^ 2) x =
      if j = i then 1 / (γ j) ^ 2 else 0 := by
  rw [coordPartial_eq_deriv_update]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, Function.update_self]
    have h : HasDerivAt (fun t : ℝ ↦ (t - ρ j) / (γ j) ^ 2) (1 / (γ j) ^ 2) (x j) := by
      simpa using ((hasDerivAt_id (x j)).sub_const (ρ j)).div_const ((γ j) ^ 2)
    exact h.deriv
  · simp only [hji, ↓reduceIte, Function.update_of_ne hji, deriv_const']

private lemma differentiableAt_gaussian_linear {d : ℕ} (ρ γ : Fin d → ℝ)
    (j : Fin d) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ (y j - ρ j) / (γ j) ^ 2) x := by
  have h1 : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ y j - ρ j) x :=
    (differentiable_apply j x).sub (differentiableAt_const (ρ j))
  have h2 : (fun y : Fin d → ℝ ↦ (y j - ρ j) / (γ j) ^ 2) =
      fun y ↦ ((γ j) ^ 2)⁻¹ * (y j - ρ j) := funext fun y ↦ div_eq_inv_mul _ _
  rw [h2]
  exact h1.const_mul (((γ j) ^ 2)⁻¹)

private lemma coordPartial_neg {d : ℕ} (i : Fin d) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordPartial i (fun y ↦ -F y) x = -coordPartial i F x := by
  have hEq : (fun y ↦ -F y) = fun y ↦ (-1 : ℝ) * F y := funext fun y ↦ by ring
  rw [hEq, coordPartial_const_mul_at]
  ring

/-- Mixed second coordinate partial derivative of the multivariate Gaussian kernel for $i \neq j$:
$\partial_{x_i} \partial_{x_j} \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma}) =
\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
\frac{x_i - \rho_i}{\gamma_i^2} \frac{x_j - \rho_j}{\gamma_j^2}$. -/
theorem coordPartial_coordPartial_gaussianKernel_ne {d : ℕ} (ρ γ : Fin d → ℝ)
    (hγ : ∀ k : Fin d, 0 < γ k) {i j : Fin d} (hij : i ≠ j) (x : Fin d → ℝ) :
    coordPartial i (coordPartial j (gaussianKernel ρ γ)) x =
      gaussianKernel ρ γ x * ((x i - ρ i) / (γ i) ^ 2) * ((x j - ρ j) / (γ j) ^ 2) := by
  have h1 : coordPartial j (gaussianKernel ρ γ) =
      fun y ↦ (-gaussianKernel ρ γ y) * ((y j - ρ j) / (γ j) ^ 2) :=
    funext fun y ↦ coordPartial_gaussianKernel ρ γ hγ j y
  have hdiff_k : DifferentiableAt ℝ (fun t : ℝ ↦ -gaussianKernel ρ γ (Function.update x i t))
      (x i) :=
    (differentiableAt_update_of_differentiable i
      ((contDiff_gaussianKernel ρ γ hγ).differentiable (by simp)) x (x i)).neg
  have hdiff_l : DifferentiableAt ℝ
      (fun t : ℝ ↦ (Function.update x i t j - ρ j) / (γ j) ^ 2) (x i) :=
    (differentiableAt_gaussian_linear ρ γ j _).comp _
      ((differentiable_update_coord x i).differentiableAt)
  rw [h1, coordPartial_mul_at i hdiff_k hdiff_l,
    coordPartial_gaussian_linear, coordPartial_neg, coordPartial_gaussianKernel ρ γ hγ i x]
  have hji : j ≠ i := hij.symm
  simp only [hji, ↓reduceIte, mul_zero, add_zero]
  ring

/-- Repaired diagonal second coordinate partial derivative of the multivariate Gaussian kernel:
$\partial_{x_i}^2 \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma}) =
\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
\left(\left(\frac{x_i - \rho_i}{\gamma_i^2}\right)^2 - \frac{1}{\gamma_i^2}\right)$. -/
theorem coordPartial_coordPartial_gaussianKernel_eq {d : ℕ} (ρ γ : Fin d → ℝ)
    (hγ : ∀ k : Fin d, 0 < γ k) (i : Fin d) (x : Fin d → ℝ) :
    coordPartial i (coordPartial i (gaussianKernel ρ γ)) x =
      gaussianKernel ρ γ x * (((x i - ρ i) / (γ i) ^ 2) ^ 2 - 1 / (γ i) ^ 2) := by
  have h1 : coordPartial i (gaussianKernel ρ γ) =
      fun y ↦ (-gaussianKernel ρ γ y) * ((y i - ρ i) / (γ i) ^ 2) :=
    funext fun y ↦ coordPartial_gaussianKernel ρ γ hγ i y
  have hdiff_k : DifferentiableAt ℝ (fun t : ℝ ↦ -gaussianKernel ρ γ (Function.update x i t))
      (x i) :=
    (differentiableAt_update_of_differentiable i
      ((contDiff_gaussianKernel ρ γ hγ).differentiable (by simp)) x (x i)).neg
  have hdiff_l : DifferentiableAt ℝ
      (fun t : ℝ ↦ (Function.update x i t i - ρ i) / (γ i) ^ 2) (x i) :=
    (differentiableAt_gaussian_linear ρ γ i _).comp _
      ((differentiable_update_coord x i).differentiableAt)
  rw [h1, coordPartial_mul_at i hdiff_k hdiff_l,
    coordPartial_gaussian_linear, coordPartial_neg, coordPartial_gaussianKernel ρ γ hγ i x]
  simp only [↓reduceIte]
  ring

/-- Sharp repair of the second-derivative identity (`eq.gauss2`) for the multivariate Gaussian
kernel across both diagonal ($i = j$) and off-diagonal ($i \neq j$) coordinates. -/
theorem eq_gauss2_diag_repair {d : ℕ} (ρ γ : Fin d → ℝ)
    (hγ : ∀ k : Fin d, 0 < γ k) (i j : Fin d) (x : Fin d → ℝ) :
    coordPartial i (coordPartial j (gaussianKernel ρ γ)) x =
      if i = j then
        gaussianKernel ρ γ x * (((x i - ρ i) / (γ i) ^ 2) ^ 2 - 1 / (γ i) ^ 2)
      else
        gaussianKernel ρ γ x * ((x i - ρ i) / (γ i) ^ 2) * ((x j - ρ j) / (γ j) ^ 2) := by
  by_cases hij : i = j
  · subst hij
    simpa only [↓reduceIte] using coordPartial_coordPartial_gaussianKernel_eq ρ γ hγ i x
  · simpa only [hij, ↓reduceIte] using
      coordPartial_coordPartial_gaussianKernel_ne ρ γ hγ hij x

/-- Counterexample showing that the literal printed diagonal second-derivative formula
$\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
\left(\left(\frac{x_i - \rho_i}{\gamma_i}\right)^2 - \frac{1}{\gamma_i^2}\right)$
is false in general (tested at $d = 1$, $\rho = 0$, $\gamma = 2$, $x = 1$). -/
theorem eq_gauss2_diag_counterexample :
    coordPartial (0 : Fin 1)
      (coordPartial (0 : Fin 1) (gaussianKernel (fun _ : Fin 1 ↦ 0) (fun _ ↦ 2)))
      (fun _ ↦ 1) ≠
    gaussianKernel (fun _ : Fin 1 ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1) *
      (((1 - 0) / 2) ^ 2 - 1 / 2 ^ 2) := by
  have hγ : ∀ k : Fin 1, (0 : ℝ) < (fun _ : Fin 1 ↦ (2 : ℝ)) k := fun _ ↦ by norm_num
  rw [coordPartial_coordPartial_gaussianKernel_eq _ _ hγ]
  have hpos : 0 < gaussianKernel (fun _ : Fin 1 ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1) :=
    gaussianKernel_pos _ _ _ hγ
  intro heq
  have hzero : gaussianKernel (fun _ : Fin 1 ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1) *
      (-(3 / 16 : ℝ)) = 0 := by
    linarith [heq]
  nlinarith

/-- Explicit closed-form evaluation of `generatorAction μ D` on the multivariate Gaussian test
kernel `gaussianKernel ρ γ`. -/
theorem generatorAction_gaussianKernel {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ γ : Fin d → ℝ) (hγ : ∀ k : Fin d, 0 < γ k) (x : Fin d → ℝ) (t : ℝ) :
    generatorAction μ D (gaussianKernel ρ γ) x t =
      gaussianKernel ρ γ x *
        (-(∑ r : Fin d, μ x t r * ((x r - ρ r) / (γ r) ^ 2)) +
          ∑ r : Fin d, ∑ s : Fin d, D x t s r *
            (if r = s then ((x r - ρ r) / (γ r) ^ 2) ^ 2 - 1 / (γ r) ^ 2
            else ((x r - ρ r) / (γ r) ^ 2) * ((x s - ρ s) / (γ s) ^ 2))) := by
  rw [generatorAction_apply]
  simp_rw [coordPartial_gaussianKernel ρ γ hγ, eq_gauss2_diag_repair ρ γ hγ]
  have h1 : (∑ r : Fin d, μ x t r * (-gaussianKernel ρ γ x * ((x r - ρ r) / (γ r) ^ 2))) =
      gaussianKernel ρ γ x * -(∑ r : Fin d, μ x t r * ((x r - ρ r) / (γ r) ^ 2)) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ r : Fin d, ∑ s : Fin d, D x t s r *
      (if r = s then gaussianKernel ρ γ x * (((x r - ρ r) / (γ r) ^ 2) ^ 2 - 1 / (γ r) ^ 2)
      else gaussianKernel ρ γ x * ((x r - ρ r) / (γ r) ^ 2) * ((x s - ρ s) / (γ s) ^ 2))) =
      gaussianKernel ρ γ x * ∑ r : Fin d, ∑ s : Fin d, D x t s r *
        (if r = s then ((x r - ρ r) / (γ r) ^ 2) ^ 2 - 1 / (γ r) ^ 2
        else ((x r - ρ r) / (γ r) ^ 2) * ((x s - ρ s) / (γ s) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2, mul_add]

end Papers.arxiv_2209_02628
