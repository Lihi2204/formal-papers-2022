module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_11223.PreliminariesFeynmanKac
public import TauCeti.Probability.Finance.BlackScholes.Extension

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Random Strain Flow, Black–Scholes Duality, and Line-Source Propagators

This module formalizes the deterministic moment PDE and pathwise advection-diffusion kernels of
Section 6.2 (`MomentClosure.tex` lines 599–646) of Jared C. Bronski, Lingyun Ding, and Richard M.
McLaughlin, *"Correlation function of a random scalar field evolving with a rapidly fluctuating
Gaussian process"* (`arXiv:2202.11223v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_11223.strainAdvectionOp`,
  `Papers.arxiv_2202_11223.whiteNoiseMomentOp_strainFlow2D`,
  `Papers.arxiv_2202_11223.whiteNoiseMomentOp_strainFlow2D_expand`,
  `Papers.arxiv_2202_11223.strainMomentOp1D`,
  `Papers.arxiv_2202_11223.whiteNoiseMomentOp_strainFlow2D_fst`: 2D hyperbolic strain advection
  $(x \partial_x - y \partial_y)$, moment-closure PDE operator $\kappa \Delta + \frac{g^2}{2}
  (x \partial_x - y \partial_y)^2$, and exact 1D reduction $\kappa \partial_x^2 + \frac{g^2}{2}
  (x \partial_x)^2$ on $y$-independent line-source profiles.
- `Papers.arxiv_2202_11223.blackScholesPDEOp`,
  `Papers.arxiv_2202_11223.blackScholesPDEOp_exp_strain_iff`,
  `Papers.arxiv_2202_11223.blackScholes_callValue_strain_witness`: zero-diffusivity ($\kappa = 0$)
  equivalence with the Black–Scholes PDE at $\sigma = g$ and $r = g^2 / 2$ via $f(x, t) =
  e^{g^2 t / 2} \Psi_1(x, -t)$, instantiated on `TauCeti.BlackScholes.callValue`.
- `Papers.arxiv_2202_11223.strainArsinhCoord`,
  `Papers.arxiv_2202_11223.strainArsinhCoord_eq_integral`,
  `Papers.arxiv_2202_11223.hasDerivAt_strainArsinhCoord`,
  `Papers.arxiv_2202_11223.strainMomentOp1D_comp_strainArsinhCoord`,
  `Papers.arxiv_2202_11223.strainMeanLineSol`,
  `Papers.arxiv_2202_11223.deriv_strainMeanLineSol_eq_strainMomentOp1D`,
  `Papers.arxiv_2202_11223.tendsto_integral_strainMeanLineSol_mul`: `arsinh` spatial change of
  variable intertwining `strainMomentOp1D` with $\partial_z^2$, closed-form mean line-source
  solution, classical PDE verification, and distributional $\delta_0$ initial-value convergence as
  $t \to 0^+$.
- `Papers.arxiv_2202_11223.strainPathClock`, `Papers.arxiv_2202_11223.strainPathwiseSol`,
  `Papers.arxiv_2202_11223.strainPathwiseSol_pde`,
  `Papers.arxiv_2202_11223.strainPathwiseSol_solves_advectionDiffusion2D`,
  `Papers.arxiv_2202_11223.tendsto_integral_strainPathwiseSol_mul`,
  `Papers.arxiv_2202_11223.strainPathwiseSol_origin`: pathwise random-strain line-source Green's
  function, classical advection-diffusion PDE verification, $\delta_{x_0}$ initial-value
  convergence as $t \to 0^+$, and specialization at $x = x_0 = 0$.

## Source correspondence

- Section 6.2, Equations (49) and (50)
  (`MomentClosure.tex` lines 600–614): `strainAdvectionOp`, `whiteNoiseMomentOp_strainFlow2D`,
  `strainMomentOp1D`, `whiteNoiseMomentOp_strainFlow2D_fst`.
- Section 6.2, Black–Scholes reduction (`MomentClosure.tex` lines 615–621):
  `blackScholesPDEOp`, `blackScholesPDEOp_exp_strain_iff`, `blackScholes_callValue_strain_witness`.
- Section 6.2, `arsinh` transformation (Equation (52)) and Equation (53)
  (`MomentClosure.tex` lines 623–634): `strainArsinhCoord`, `strainArsinhCoord_eq_integral`,
  `strainMomentOp1D_comp_strainArsinhCoord`, `strainMeanLineSol`,
  `deriv_strainMeanLineSol_eq_strainMomentOp1D`, `tendsto_integral_strainMeanLineSol_mul`.
- Section 6.2, pathwise line-source kernel (`MomentClosure.tex` lines 636–646):
  `strainPathClock`, `strainPathwiseSol`, `strainPathwiseSol_pde`,
  `tendsto_integral_strainPathwiseSol_mul`, `strainPathwiseSol_origin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Filter Laplacian MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff Topology

/-! ### 1. 2D Strain Moment PDE and 1D Line-Source Reduction -/

/-- Directional derivative $(x \partial_x - y \partial_y) \Psi$ along the 2D hyperbolic strain flow
$\mathbf{v}(x, y) = (x, -y)$. -/
def strainAdvectionOp (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z 0 * partialDeriv 0 Ψ z - z 1 * partialDeriv 1 Ψ z

theorem strainAdvectionOp_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    strainAdvectionOp Ψ = fun z ↦ z 0 * partialDeriv 0 Ψ z - z 1 * partialDeriv 1 Ψ z := by rfl

@[simp, grind =]
theorem strainAdvectionOp_apply (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    strainAdvectionOp Ψ z = z 0 * partialDeriv 0 Ψ z - z 1 * partialDeriv 1 Ψ z := by rfl

/-- `advectionOp strainFlow2D` equals `strainAdvectionOp`. -/
theorem advectionOp_strainFlow2D_eq (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    advectionOp strainFlow2D Ψ = strainAdvectionOp Ψ := by
  ext z
  rw [advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two, strainAdvectionOp_apply]
  simp [sub_eq_add_neg]

/-- **2D Strain Moment Operator Identity**: on `strainFlow2D`, `whiteNoiseMomentOp` equals
$\kappa \Delta \Psi + \frac{g^2}{2} (x \partial_x - y \partial_y)^2 \Psi$. -/
theorem whiteNoiseMomentOp_strainFlow2D (κ g : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    whiteNoiseMomentOp κ g strainFlow2D Ψ z =
      κ * (Δ Ψ) z + (g ^ 2 / 2) * strainAdvectionOp (strainAdvectionOp Ψ) z := by
  rw [whiteNoiseMomentOp_apply, advectionOp_strainFlow2D_eq, advectionOp_strainFlow2D_eq]

/-- Coordinate partial-derivative expansion of $(x \partial_x - y \partial_y)^2 \Psi$ and
`whiteNoiseMomentOp κ g strainFlow2D Ψ` on $C^2$ profiles. -/
theorem whiteNoiseMomentOp_strainFlow2D_expand (κ g : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hΨ : ContDiffAt ℝ 2 Ψ z) :
    whiteNoiseMomentOp κ g strainFlow2D Ψ z =
      κ * (Δ Ψ) z +
        (g ^ 2 / 2) *
          ((z 0) ^ 2 * partialDeriv 0 (partialDeriv 0 Ψ) z -
            partialDeriv 0 (partialDeriv 1 Ψ) z * (z 0 * z 1) -
            partialDeriv 1 (partialDeriv 0 Ψ) z * (z 0 * z 1) +
            (z 1) ^ 2 * partialDeriv 1 (partialDeriv 1 Ψ) z +
            z 0 * partialDeriv 0 Ψ z + z 1 * partialDeriv 1 Ψ z) := by
  have hv : DifferentiableAt ℝ strainFlow2D z :=
    (contDiff_strainFlow2D (n := ∞)).differentiable (by simp) z
  have hfv : fderiv ℝ strainFlow2D z (strainFlow2D z) = vec2 (z 0) (z 1) := by
    ext i
    rw [fderiv_self_apply_coord hv i, Fin.sum_univ_two]
    fin_cases i
    · have hp0 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) z = 1 := by
        simpa using partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 z
      have hp1 : partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) z = 0 := by
        simpa [PiLp.single_apply] using
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 1 z
      change strainFlow2D z 0 *
            partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D w 0) z +
          strainFlow2D z 1 *
            partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D w 0) z =
        vec2 (z 0) (z 1) 0
      have h0 : (fun w : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D w 0) = fun w ↦ w 0 := by
        ext w; simp
      rw [h0, hp0, hp1]; simp
    · have hp0 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1) z = 0 := by
        have hneg : (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1) =
            fun w ↦ (-1 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w) := by ext w; simp
        rw [hneg, partialDeriv_const_smul 0 (-1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 z]
        simp
      have hp1 : partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1) z = -1 := by
        have hneg : (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w 1) =
            fun w ↦ (-1 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w) := by ext w; simp
        rw [hneg, partialDeriv_const_smul 1 (-1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 1 z]
        simp
      change strainFlow2D z 0 *
            partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D w 1) z +
          strainFlow2D z 1 *
            partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D w 1) z =
        vec2 (z 0) (z 1) 1
      have h1 : (fun w : EuclideanSpace ℝ (Fin 2) ↦ strainFlow2D w 1) = fun w ↦ -w 1 := by
        ext w; simp
      rw [h1, hp0, hp1]; simp
  rw [whiteNoiseMomentOp_apply, advectionOp_self_comp hv hΨ, hfv,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, spatialGrad_apply, vec2_zero, vec2_one,
    strainFlow2D_zero, strainFlow2D_one]
  ring

/-- 1D reduced strain moment differential operator
$(L_{\kappa, g} u)(x) = \kappa u''(x) + \frac{g^2}{2} (x \partial_x)^2 u(x) =
\kappa u''(x) + \frac{g^2}{2} x \frac{\mathrm{d}}{\mathrm{d}x}(x u'(x))$. -/
def strainMomentOp1D (κ g : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  κ * deriv (deriv u) x + (g ^ 2 / 2) * (x * deriv (fun s ↦ s * deriv u s) x)

theorem strainMomentOp1D_def (κ g : ℝ) :
    strainMomentOp1D κ g =
      fun u x ↦ κ * deriv (deriv u) x + (g ^ 2 / 2) * (x * deriv (fun s ↦ s * deriv u s) x) :=
  by rfl

@[simp, grind =]
theorem strainMomentOp1D_apply (κ g : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    strainMomentOp1D κ g u x =
      κ * deriv (deriv u) x + (g ^ 2 / 2) * (x * deriv (fun s ↦ s * deriv u s) x) := by rfl

/-- Expanded second-order form $(L_{\kappa, g} u)(x) = (\kappa + \frac{g^2 x^2}{2}) u''(x) +
\frac{g^2}{2} x u'(x)$ when $u'$ is differentiable at $x$. -/
theorem strainMomentOp1D_eq_expand (κ g : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu' : DifferentiableAt ℝ (deriv u) x) :
    strainMomentOp1D κ g u x =
      (κ + g ^ 2 * x ^ 2 / 2) * deriv (deriv u) x + (g ^ 2 / 2) * x * deriv u x := by
  have hprod : HasDerivAt (fun s ↦ s * deriv u s) (1 * deriv u x + x * deriv (deriv u) x) x :=
    (hasDerivAt_id x).fun_mul hu'.hasDerivAt
  rw [strainMomentOp1D_apply, hprod.deriv]
  ring

private lemma partialDeriv_comp_fst_zero {u : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (z 0)) :
    partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0)) z = deriv u (z 0) := by
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0))
      ((fderiv ℝ u (z 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z :=
    hu.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (z 0) ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) = deriv u (z 0)
  simp

private lemma partialDeriv_comp_fst_one {u : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (z 0)) :
    partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0)) z = 0 := by
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0))
      ((fderiv ℝ u (z 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z :=
    hu.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (z 0) ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) = 0
  simp

/-- **1D Line-Source Reduction of the 2D Strain Moment Operator**: for any $y$-independent $C^2$
profile $\Psi(x, y) = u(x)$ on $\mathbb{R}^2$, `whiteNoiseMomentOp κ g strainFlow2D` reduces to
`strainMomentOp1D κ g u` evaluated at the first coordinate $x = z_0$. -/
theorem whiteNoiseMomentOp_strainFlow2D_fst (κ g : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (z : EuclideanSpace ℝ (Fin 2)) :
    whiteNoiseMomentOp κ g (fun w ↦ strainFlow2D w) (fun w ↦ u (w 0)) z =
      strainMomentOp1D κ g u (z 0) := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ u (w 0)
  have hu1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hu2 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hΨ_cd : ContDiff ℝ 2 Ψ :=
    hu.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hpd0 : partialDeriv 0 Ψ = fun w ↦ deriv u (w 0) := by
    ext w; exact partialDeriv_comp_fst_zero (hu1 (w 0))
  have hpd1 : partialDeriv 1 Ψ = 0 := by
    ext w; exact partialDeriv_comp_fst_one (hu1 (w 0))
  have hΔ : (Δ Ψ) z = deriv (deriv u) (z 0) := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hΨ_cd.contDiffAt, Fin.sum_univ_two,
      hpd0, hpd1, partialDeriv_zero, add_zero]
    exact partialDeriv_comp_fst_zero (hu2 (z 0))
  have hadv1 : strainAdvectionOp Ψ = fun w ↦ w 0 * deriv u (w 0) := by
    ext w; rw [strainAdvectionOp_apply, hpd0, hpd1]; simp
  have hadv2 : strainAdvectionOp (strainAdvectionOp Ψ) z =
      z 0 * deriv (fun s ↦ s * deriv u s) (z 0) := by
    have hmul_diff : DifferentiableAt ℝ (fun s ↦ s * deriv u s) (z 0) :=
      differentiableAt_id.mul (hu2 (z 0))
    rw [hadv1, strainAdvectionOp_apply]
    change z 0 * partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * deriv u (w 0)) z -
        z 1 * partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * deriv u (w 0)) z = _
    rw [partialDeriv_comp_fst_zero (u := fun s ↦ s * deriv u s) hmul_diff,
      partialDeriv_comp_fst_one (u := fun s ↦ s * deriv u s) hmul_diff, mul_zero, sub_zero]
  change whiteNoiseMomentOp κ g strainFlow2D Ψ z = strainMomentOp1D κ g u (z 0)
  rw [whiteNoiseMomentOp_strainFlow2D, hΔ, hadv2, strainMomentOp1D_apply]

/-! ### 2. Black–Scholes PDE Equivalence at Zero Molecular Diffusivity ($\kappa = 0$) -/

/-- Black–Scholes parabolic differential operator
$(\mathcal{L}^{\mathrm{BS}}_{\sigma, r} f)(x, t) = \partial_t f(x, t) + \frac{1}{2} \sigma^2 x^2
\partial_x^2 f(x, t) + r x \partial_x f(x, t) - r f(x, t)$. -/
def blackScholesPDEOp (σ r : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (f x) t + (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv (fun s ↦ f s t)) x +
    r * x * deriv (fun s ↦ f s t) x - r * f x t

theorem blackScholesPDEOp_def (σ r : ℝ) :
    blackScholesPDEOp σ r = fun f x t ↦
      deriv (f x) t + (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv (fun s ↦ f s t)) x +
        r * x * deriv (fun s ↦ f s t) x - r * f x t := by rfl

@[simp, grind =]
theorem blackScholesPDEOp_apply (σ r : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    blackScholesPDEOp σ r f x t =
      deriv (f x) t + (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv (fun s ↦ f s t)) x +
        r * x * deriv (fun s ↦ f s t) x - r * f x t := by rfl

/-- Pointwise algebraic identity relating `blackScholesPDEOp g (g^2 / 2)` on $f(x, t) =
e^{g^2 t / 2} \Psi_1(x, -t)$ to the zero-diffusivity strain moment equation at $\tau = -t$. -/
theorem blackScholesPDEOp_exp_strain_eq (g : ℝ) {Ψ₁ : ℝ → ℝ → ℝ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (Ψ₁ x) (-t))
    (hx1 : DifferentiableAt ℝ (fun s ↦ Ψ₁ s (-t)) x)
    (hx2 : DifferentiableAt ℝ (deriv (fun s ↦ Ψ₁ s (-t))) x) :
    blackScholesPDEOp g (g ^ 2 / 2) (fun y s ↦ Real.exp (g ^ 2 * s / 2) * Ψ₁ y (-s)) x t =
      Real.exp (g ^ 2 * t / 2) *
        (strainMomentOp1D 0 g (fun s ↦ Ψ₁ s (-t)) x - deriv (Ψ₁ x) (-t)) := by
  let E : ℝ := Real.exp (g ^ 2 * t / 2)
  have hexp : HasDerivAt (fun s ↦ Real.exp (g ^ 2 * s / 2)) ((g ^ 2 / 2) * E) t := by
    have hlin : HasDerivAt (fun s ↦ g ^ 2 * s / 2) (g ^ 2 / 2) t := by
      have hfn : (fun s : ℝ ↦ g ^ 2 * s / 2) = fun s ↦ (g ^ 2 / 2) * s := by ext s; ring
      rw [hfn]
      simpa using (hasDerivAt_id t).const_mul (g ^ 2 / 2)
    simpa [E, mul_comm] using hlin.exp
  have hneg : HasDerivAt (fun s ↦ Ψ₁ x (-s)) (-deriv (Ψ₁ x) (-t)) t := by
    have hc := ht.hasDerivAt.comp t (hasDerivAt_id t).fun_neg
    simpa [Function.comp_def] using hc
  have hdt : deriv (fun s ↦ Real.exp (g ^ 2 * s / 2) * Ψ₁ x (-s)) t =
      (g ^ 2 / 2) * E * Ψ₁ x (-t) - E * deriv (Ψ₁ x) (-t) := by
    rw [(hexp.fun_mul hneg).deriv]; ring
  have hdx1 : deriv (fun s ↦ E * Ψ₁ s (-t)) x = E * deriv (fun s ↦ Ψ₁ s (-t)) x :=
    deriv_const_mul E hx1
  have hdx2 : deriv (deriv (fun s ↦ E * Ψ₁ s (-t))) x =
      E * deriv (deriv (fun s ↦ Ψ₁ s (-t))) x := by
    have hfun : deriv (fun s ↦ E * Ψ₁ s (-t)) = fun s ↦ E * deriv (fun y ↦ Ψ₁ y (-t)) s := by
      ext s; exact deriv_const_mul_field E
    rw [hfun, deriv_const_mul E hx2]
  rw [blackScholesPDEOp_apply, hdt, hdx1, hdx2, strainMomentOp1D_eq_expand 0 g hx2]
  dsimp [E]
  ring

/-- **Black–Scholes Duality at $\kappa = 0$**: for spatially $C^2$, time-differentiable $\Psi_1$,
$f(x, t) = e^{g^2 t / 2} \Psi_1(x, -t)$ solves the Black–Scholes PDE with $\sigma = g$ and
$r = g^2 / 2$ for all $(x, t)$ if and only if $\Psi_1$ solves $\partial_\tau \Psi_1 =
\mathrm{strainMomentOp1D}\,0\,g\,\Psi_1$ for all $(x, \tau)$. -/
theorem blackScholesPDEOp_exp_strain_iff (g : ℝ) {Ψ₁ : ℝ → ℝ → ℝ}
    (ht : ∀ x τ, DifferentiableAt ℝ (Ψ₁ x) τ)
    (hx : ∀ x τ, ContDiffAt ℝ 2 (fun s ↦ Ψ₁ s τ) x) :
    (∀ x t,
      blackScholesPDEOp g (g ^ 2 / 2)
        (fun y s ↦ Real.exp (g ^ 2 * s / 2) * Ψ₁ y (-s)) x t = 0) ↔
    (∀ x τ, deriv (Ψ₁ x) τ = strainMomentOp1D 0 g (fun s ↦ Ψ₁ s τ) x) := by
  have hpt : ∀ x t,
      blackScholesPDEOp g (g ^ 2 / 2)
        (fun y s ↦ Real.exp (g ^ 2 * s / 2) * Ψ₁ y (-s)) x t = 0 ↔
      deriv (Ψ₁ x) (-t) = strainMomentOp1D 0 g (fun s ↦ Ψ₁ s (-t)) x := by
    intro x t
    have hx1 : DifferentiableAt ℝ (fun s ↦ Ψ₁ s (-t)) x :=
      (hx x (-t)).differentiableAt (by norm_num)
    have hx2 : DifferentiableAt ℝ (deriv (fun s ↦ Ψ₁ s (-t))) x :=
      ((hx x (-t)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [blackScholesPDEOp_exp_strain_eq g (ht x (-t)) hx1 hx2,
      mul_eq_zero, or_iff_right (Real.exp_ne_zero _), sub_eq_zero, eq_comm]
  constructor
  · intro h x τ
    simpa using (hpt x (-τ)).mp (h x (-τ))
  · intro h x t
    exact (hpt x t).mpr (h x (-t))

/-- **Black–Scholes Call-Option Witness**: for $x > 0$, $K > 0$, $g \neq 0$, and $\tau > 0$, the
Black–Scholes European call price $f(x, t) = \mathrm{callValue}(x, g^2 / 2, g, K, -t)$ solves
`blackScholesPDEOp g (g^2 / 2) f x (-τ) = 0`, and its undiscounted forward dual
$\Psi_1(x, \tau) = e^{g^2 \tau / 2} \mathrm{callValue}(x, g^2 / 2, g, K, \tau)$ is non-trivial
($\Psi_1(2 K, 0) = K > 0$) and solves the $\kappa = 0$ strain moment equation
`deriv (Ψ₁ x) τ = strainMomentOp1D 0 g (Ψ₁ · τ) x`. -/
theorem blackScholes_callValue_strain_witness {x K g τ : ℝ}
    (hx : 0 < x) (hK : 0 < K) (_hg : g ≠ 0) (hτ : 0 < τ) :
    let r : ℝ := g ^ 2 / 2
    let f : ℝ → ℝ → ℝ := fun y t ↦ TauCeti.BlackScholes.callValue y r g K (-t)
    let Ψ₁ : ℝ → ℝ → ℝ := fun y u ↦ Real.exp (g ^ 2 * u / 2) *
      TauCeti.BlackScholes.callValue y r g K u
    (∀ y t, f y t = Real.exp (g ^ 2 * t / 2) * Ψ₁ y (-t)) ∧
      Ψ₁ (2 * K) 0 = K ∧
      blackScholesPDEOp g r f x (-τ) = 0 ∧
      deriv (Ψ₁ x) τ = strainMomentOp1D 0 g (fun s ↦ Ψ₁ s τ) x := by
  intro r f Ψ₁
  have hrel : ∀ y t, f y t = Real.exp (g ^ 2 * t / 2) * Ψ₁ y (-t) := by
    intro y t
    dsimp [f, Ψ₁]
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : g ^ 2 * t / 2 + g ^ 2 * -t / 2 = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hmat : Ψ₁ (2 * K) 0 = K := by
    dsimp [Ψ₁]
    rw [mul_zero, zero_div, Real.exp_zero, one_mul, TauCeti.BlackScholes.callValue_maturity_zero,
      show 2 * K - K = K by ring, posPart_eq_self.mpr hK.le]
  have hbs : blackScholesPDEOp g r f x (-τ) = 0 := by
    have hpde := TauCeti.BlackScholes.callValue_pde (r := r) (σ := g) (K := K)
      hx hK (T := 0) (t := -τ) (neg_lt_zero.mpr hτ)
    simp only [zero_sub, neg_neg] at hpde
    rw [blackScholesPDEOp_apply]
    dsimp [f]
    simp only [neg_neg]
    linarith
  have htime_cd : ContDiffAt ℝ 2 (Ψ₁ x) τ := by
    have hev : Ψ₁ x =ᶠ[𝓝 τ]
        fun u ↦ Real.exp (g ^ 2 * u / 2) * TauCeti.BlackScholes.callPrice x r g K u := by
      filter_upwards [Ioi_mem_nhds hτ] with u hu
      dsimp [Ψ₁]
      rw [TauCeti.BlackScholes.callValue_of_pos hx hu]
    have hcp : ContDiffAt ℝ 2
        (fun u ↦ TauCeti.BlackScholes.callPrice x r g K u) τ :=
      ContDiffAt.callPrice contDiffAt_const contDiffAt_id hx.ne' hτ
    have hexp : ContDiffAt ℝ 2 (fun u ↦ Real.exp (g ^ 2 * u / 2)) τ := by fun_prop
    exact (hexp.mul hcp).congr_of_eventuallyEq hev
  have hspace_cd : ContDiffAt ℝ 2 (fun s ↦ Ψ₁ s τ) x := by
    have hev : (fun s ↦ Ψ₁ s τ) =ᶠ[𝓝 x]
        fun s ↦ Real.exp (g ^ 2 * τ / 2) * TauCeti.BlackScholes.callPrice s r g K τ := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      dsimp [Ψ₁]
      rw [TauCeti.BlackScholes.callValue_of_pos hs hτ]
    have hcp : ContDiffAt ℝ 2
        (fun s ↦ TauCeti.BlackScholes.callPrice s r g K τ) x :=
      ContDiffAt.callPrice contDiffAt_id contDiffAt_const hx.ne' hτ
    exact (contDiffAt_const.mul hcp).congr_of_eventuallyEq hev
  have ht_diff : DifferentiableAt ℝ (Ψ₁ x) (- -τ) := by
    rw [neg_neg]; exact htime_cd.differentiableAt (by norm_num)
  have hx1_diff : DifferentiableAt ℝ (fun s ↦ Ψ₁ s (- -τ)) x := by
    simp only [neg_neg]; exact hspace_cd.differentiableAt (by norm_num)
  have hx2_diff : DifferentiableAt ℝ (deriv (fun s ↦ Ψ₁ s (- -τ))) x := by
    simp only [neg_neg]
    exact (hspace_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq := blackScholesPDEOp_exp_strain_eq g (x := x) (t := -τ) ht_diff hx1_diff hx2_diff
  have hf_eq : (fun y s ↦ Real.exp (g ^ 2 * s / 2) * Ψ₁ y (-s)) = f := by
    ext y s; exact (hrel y s).symm
  rw [hf_eq, hbs] at heq
  simp only [neg_neg] at heq
  have hsub : strainMomentOp1D 0 g (fun s ↦ Ψ₁ s τ) x - deriv (Ψ₁ x) τ = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left (Real.exp_ne_zero _)
  exact ⟨hrel, hmat, hbs, by linarith⟩

/-! ### 3. `arsinh` Coordinate Change and Exact Line-Source Solution -/

/-- Spatial `arsinh` coordinate transformation
$z(x) = \frac{\sqrt{2}}{g} \mathrm{arsinh}\!\left(\frac{g x}{\sqrt{2 \kappa}}\right)$
reducing `strainMomentOp1D κ g` to $\partial_z^2$. -/
def strainArsinhCoord (κ g x : ℝ) : ℝ :=
  (Real.sqrt 2 / g) * Real.arsinh (g * x / Real.sqrt (2 * κ))

theorem strainArsinhCoord_def (κ g : ℝ) :
    strainArsinhCoord κ g =
      fun x ↦ (Real.sqrt 2 / g) * Real.arsinh (g * x / Real.sqrt (2 * κ)) := by rfl

@[simp, grind =]
theorem strainArsinhCoord_apply (κ g x : ℝ) :
    strainArsinhCoord κ g x =
      (Real.sqrt 2 / g) * Real.arsinh (g * x / Real.sqrt (2 * κ)) := by rfl

@[grind =]
theorem strainArsinhCoord_zero (κ g : ℝ) : strainArsinhCoord κ g 0 = 0 := by
  simp [strainArsinhCoord_apply]

/-- Derivative of `strainArsinhCoord κ g` for $\kappa > 0$ and $g \neq 0$:
$z'(x) = (g^2 x^2 / 2 + \kappa)^{-1/2}$. -/
theorem hasDerivAt_strainArsinhCoord {κ g : ℝ} (hκ : 0 < κ) (hg : g ≠ 0) (x : ℝ) :
    HasDerivAt (strainArsinhCoord κ g) (1 / Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ)) x := by
  have hlin : HasDerivAt (fun s ↦ g * s / Real.sqrt (2 * κ)) (g / Real.sqrt (2 * κ)) x := by
    have hfn : (fun s : ℝ ↦ g * s / Real.sqrt (2 * κ)) =
        fun s ↦ (g / Real.sqrt (2 * κ)) * s := by ext s; ring
    rw [hfn]
    simpa using (hasDerivAt_id x).const_mul (g / Real.sqrt (2 * κ))
  have hars := (hlin.arsinh).const_mul (Real.sqrt 2 / g)
  refine hars.congr_deriv ?_
  have hsq2κ : Real.sqrt (2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hrad : Real.sqrt κ * Real.sqrt (1 + (g * x / Real.sqrt (2 * κ)) ^ 2) =
      Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ) := by
    rw [← Real.sqrt_mul hκ.le]
    congr 1
    rw [div_pow, hsq2κ]
    field_simp [hκ.ne']
    ring
  have hs2 : Real.sqrt (2 * κ) = Real.sqrt 2 * Real.sqrt κ :=
    Real.sqrt_mul zero_le_two κ
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsκ_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  rw [smul_eq_mul, ← hrad]
  conv_lhs => rw [show Real.sqrt (2 * κ) = Real.sqrt 2 * Real.sqrt κ from hs2]
  conv_rhs => rw [hs2]
  have h1sq_ne' : Real.sqrt (1 + (g * x / (Real.sqrt 2 * Real.sqrt κ)) ^ 2) ≠ 0 := by
    rw [← hs2]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hg, hs2_ne, hsκ_ne, h1sq_ne']

/-- Integral representation $z(x) = \int_0^x \frac{\mathrm{d}s}{\sqrt{g^2 s^2 / 2 + \kappa}}$
(`MomentClosure.tex` line 623). -/
theorem strainArsinhCoord_eq_integral {κ g : ℝ} (hκ : 0 < κ) (hg : g ≠ 0) (x : ℝ) :
    strainArsinhCoord κ g x = ∫ s in (0 : ℝ)..x, 1 / Real.sqrt (g ^ 2 * s ^ 2 / 2 + κ) := by
  have hcont : Continuous (fun s : ℝ ↦ 1 / Real.sqrt (g ^ 2 * s ^ 2 / 2 + κ)) := by
    refine continuous_const.div (Real.continuous_sqrt.comp ?_) (fun s ↦ ?_)
    · fun_prop
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_strainArsinhCoord hκ hg s) (hcont.intervalIntegrable 0 x),
    strainArsinhCoord_zero, sub_zero]

/-- **Operator Intertwining (`strainMomentOp1D` $\to \partial_z^2$)**: for $\kappa > 0$, $g \neq 0$,
and any $C^2$ profile $H : \mathbb{R} \to \mathbb{R}$, composing $H$ with `strainArsinhCoord κ g`
transforms `strainMomentOp1D κ g` into the 1D Laplacian $H''(z(x))$. -/
theorem strainMomentOp1D_comp_strainArsinhCoord {κ g : ℝ} (hκ : 0 < κ) (hg : g ≠ 0)
    {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (x : ℝ) :
    strainMomentOp1D κ g (H ∘ strainArsinhCoord κ g) x =
      deriv (deriv H) (strainArsinhCoord κ g x) := by
  have hH1 : Differentiable ℝ H := hH.differentiable two_ne_zero
  have hH2 : Differentiable ℝ (deriv H) := hH.differentiable_deriv_two
  have hfirst_fn : deriv (H ∘ strainArsinhCoord κ g) =
      fun s ↦ deriv H (strainArsinhCoord κ g s) *
        (1 / Real.sqrt (g ^ 2 * s ^ 2 / 2 + κ)) := by
    ext s
    exact ((hH1 (strainArsinhCoord κ g s)).hasDerivAt.comp s
      (hasDerivAt_strainArsinhCoord hκ hg s)).deriv
  have hrad_pos : ∀ s : ℝ, 0 < g ^ 2 * s ^ 2 / 2 + κ := fun s ↦ by positivity
  have hsqrt_deriv : HasDerivAt (fun s ↦ 1 / Real.sqrt (g ^ 2 * s ^ 2 / 2 + κ))
      (-(g ^ 2 * x / 2) / (Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ)) ^ 3) x := by
    have hpoly : HasDerivAt (fun s ↦ g ^ 2 * s ^ 2 / 2 + κ) (g ^ 2 * x) x := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id x).fun_pow 2
      have hmul := (hsq.const_mul (g ^ 2 / 2)).add_const κ
      have hfn : (fun s : ℝ ↦ g ^ 2 / 2 * s ^ 2 + κ) = fun s ↦ g ^ 2 * s ^ 2 / 2 + κ := by
        ext s; ring
      rw [hfn] at hmul
      exact hmul.congr_deriv (by ring)
    have hsq_rt := hpoly.sqrt (hrad_pos x).ne'
    have hrt_ne : Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ) ≠ 0 :=
      (Real.sqrt_pos.mpr (hrad_pos x)).ne'
    have hdiv := (hasDerivAt_const x (1 : ℝ)).fun_div hsq_rt hrt_ne
    exact hdiv.congr_deriv (by
      generalize Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ) = R at hrt_ne ⊢
      field_simp [hrt_ne]
      ring)
  have hH'_comp : HasDerivAt (fun s ↦ deriv H (strainArsinhCoord κ g s))
      (deriv (deriv H) (strainArsinhCoord κ g x) *
        (1 / Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ))) x := by
    have hc := (hH2 (strainArsinhCoord κ g x)).hasDerivAt.comp x
      (hasDerivAt_strainArsinhCoord hκ hg x)
    simpa [Function.comp_def] using hc
  have hprod := hH'_comp.fun_mul hsqrt_deriv
  have hdiff_u' : DifferentiableAt ℝ (deriv (H ∘ strainArsinhCoord κ g)) x := by
    rw [hfirst_fn]; exact hprod.differentiableAt
  rw [strainMomentOp1D_eq_expand κ g hdiff_u', hfirst_fn, hprod.deriv]
  dsimp only
  have hrt_ne : Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ) ≠ 0 :=
    (Real.sqrt_pos.mpr (hrad_pos x)).ne'
  have hrt_sq : Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ) ^ 2 = g ^ 2 * x ^ 2 / 2 + κ :=
    Real.sq_sqrt (hrad_pos x).le
  generalize Real.sqrt (g ^ 2 * x ^ 2 / 2 + κ) = R at hrt_ne hrt_sq ⊢
  field_simp [hrt_ne]
  rw [show R ^ 3 = R ^ 2 * R by ring, hrt_sq]
  ring

/-- Exact mean line-source solution
$\Psi_1(x, t) = \frac{1}{2 \sqrt{\pi \kappa t}} \exp\!\left(-\frac{z(x)^2}{4 t}\right)$
(`MomentClosure.tex` line 632, Equation (53)). -/
def strainMeanLineSol (κ g x t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * κ * t))) * Real.exp (-(strainArsinhCoord κ g x) ^ 2 / (4 * t))

theorem strainMeanLineSol_def (κ g : ℝ) :
    strainMeanLineSol κ g = fun x t ↦
      (1 / (2 * Real.sqrt (Real.pi * κ * t))) *
        Real.exp (-(strainArsinhCoord κ g x) ^ 2 / (4 * t)) := by rfl

@[simp, grind =]
theorem strainMeanLineSol_apply (κ g x t : ℝ) :
    strainMeanLineSol κ g x t =
      (1 / (2 * Real.sqrt (Real.pi * κ * t))) *
        Real.exp (-(strainArsinhCoord κ g x) ^ 2 / (4 * t)) := by rfl

@[grind =]
theorem strainMeanLineSol_zero_left (κ g t : ℝ) :
    strainMeanLineSol κ g 0 t = 1 / (2 * Real.sqrt (Real.pi * κ * t)) := by
  simp [strainMeanLineSol_apply]

/-- Internal 1D Gaussian heat-kernel profile $G_c(z, \tau) = \frac{1}{2\sqrt{\pi c \tau}}
e^{-z^2 / (4\tau)}$ used for both `strainMeanLineSol` ($c = \kappa$) and `strainPathwiseSol`
($c = 1$). -/
private def gaussProfile1D (c z τ : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * c * τ))) * Real.exp (-z ^ 2 / (4 * τ))

private lemma hasDerivAt_gaussProfile1D_space (c z : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun y ↦ gaussProfile1D c y τ) ((-z / (2 * τ)) * gaussProfile1D c z τ) z := by
  have hsq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * τ)) (-z / (2 * τ)) z := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id z).fun_pow 2
    refine (hp.fun_neg.div_const (4 * τ)).congr_deriv ?_
    field_simp [hτ.ne']
    ring
  have hm := hsq.exp.const_mul (1 / (2 * Real.sqrt (Real.pi * c * τ)))
  refine hm.congr_deriv ?_
  dsimp [gaussProfile1D]
  ring

private lemma deriv2_gaussProfile1D_space (c z : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (deriv (fun y ↦ gaussProfile1D c y τ)) z =
      (-1 / (2 * τ) + z ^ 2 / (4 * τ ^ 2)) * gaussProfile1D c z τ := by
  have hd1 : deriv (fun y ↦ gaussProfile1D c y τ) =
      fun y ↦ (-y / (2 * τ)) * gaussProfile1D c y τ := by
    ext y; exact (hasDerivAt_gaussProfile1D_space c y hτ).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ -y / (2 * τ)) (-1 / (2 * τ)) z := by
    simpa [neg_div] using ((hasDerivAt_id z).fun_neg.div_const (2 * τ))
  have hd2 := hlin.fun_mul (hasDerivAt_gaussProfile1D_space c z hτ)
  rw [hd1, hd2.deriv]
  ring

private lemma hasDerivAt_gaussProfile1D_time {c : ℝ} (hc : 0 < c) (z : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ gaussProfile1D c z s)
      ((-1 / (2 * τ) + z ^ 2 / (4 * τ ^ 2)) * gaussProfile1D c z τ) τ := by
  have hpc_pos : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  have hpct_pos : 0 < Real.pi * c * τ := mul_pos hpc_pos hτ
  have hpref : HasDerivAt (fun s ↦ 1 / (2 * Real.sqrt (Real.pi * c * s)))
      ((-1 / (2 * τ)) * (1 / (2 * Real.sqrt (Real.pi * c * τ)))) τ := by
    have hmul : HasDerivAt (fun s ↦ Real.pi * c * s) (Real.pi * c) τ := by
      simpa using (hasDerivAt_id τ).const_mul (Real.pi * c)
    have hrt := (hmul.sqrt hpct_pos.ne').const_mul 2
    have hdiv := (hasDerivAt_const τ (1 : ℝ)).fun_div hrt
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpct_pos).ne')
    refine hdiv.congr_deriv ?_
    have hsq : Real.sqrt (Real.pi * c * τ) ^ 2 = Real.pi * c * τ := Real.sq_sqrt hpct_pos.le
    have hne : Real.sqrt (Real.pi * c * τ) ≠ 0 := (Real.sqrt_pos.mpr hpct_pos).ne'
    generalize Real.sqrt (Real.pi * c * τ) = R at hsq hne ⊢
    field_simp [hne, hτ.ne']
    rw [hsq]
    ring
  have hexp_arg : HasDerivAt (fun s ↦ -z ^ 2 / (4 * s)) (z ^ 2 / (4 * τ ^ 2)) τ := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv hτ.ne'
    have hm := hinv.const_mul (-z ^ 2 / 4)
    have hfn : (fun s : ℝ ↦ (-z ^ 2 / 4) * s⁻¹) = fun s ↦ -z ^ 2 / (4 * s) := by
      ext s; field_simp
    rw [hfn] at hm
    exact hm.congr_deriv (by field_simp [hτ.ne'])
  have hprod := hpref.fun_mul hexp_arg.exp
  exact hprod.congr_deriv (by dsimp [gaussProfile1D]; ring)

/-- **Classical PDE Verification for `strainMeanLineSol`**: for $\kappa > 0$, $g \neq 0$, $x \in
\mathbb{R}$, and $t > 0$, `strainMeanLineSol κ g` solves
$\partial_t \Psi_1(x, t) = \mathrm{strainMomentOp1D}\,\kappa\,g\,(\Psi_1(\cdot, t))(x)$. -/
theorem deriv_strainMeanLineSol_eq_strainMomentOp1D {κ g : ℝ} (hκ : 0 < κ) (hg : g ≠ 0)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (strainMeanLineSol κ g x) t =
      strainMomentOp1D κ g (fun s ↦ strainMeanLineSol κ g s t) x := by
  have hH_cd : ContDiff ℝ 2 (fun z ↦ gaussProfile1D κ z t) := by
    dsimp [gaussProfile1D]
    fun_prop
  have hcomp : (fun s ↦ strainMeanLineSol κ g s t) =
      (fun z ↦ gaussProfile1D κ z t) ∘ strainArsinhCoord κ g := rfl
  have htime : strainMeanLineSol κ g x = fun s ↦ gaussProfile1D κ (strainArsinhCoord κ g x) s :=
    rfl
  rw [htime, (hasDerivAt_gaussProfile1D_time hκ (strainArsinhCoord κ g x) ht).deriv,
    hcomp, strainMomentOp1D_comp_strainArsinhCoord hκ hg hH_cd x,
    deriv2_gaussProfile1D_space κ (strainArsinhCoord κ g x) ht]

/-- **Distributional $\delta_0$ Initial Condition for `strainMeanLineSol`**: for $\kappa > 0$,
$g \neq 0$, and every bounded continuous test function $\varphi : \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} \Psi_1(x, t) \varphi(x)\,\mathrm{d}x \to \varphi(0)$ as $t \to 0^+$. -/
theorem tendsto_integral_strainMeanLineSol_mul {κ g : ℝ} (hκ : 0 < κ) (hg : g ≠ 0)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, strainMeanLineSol κ g x t * φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨M, hM⟩ := hφ_bdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0)
  let xMap : ℝ → ℝ → ℝ := fun t u ↦
    (Real.sqrt (2 * κ) / g) * Real.sinh (g * (2 * Real.sqrt t * u) / Real.sqrt 2)
  have hsub_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ x : ℝ, strainMeanLineSol κ g x t * φ x) =
        ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
          Real.cosh (g * (2 * Real.sqrt t * u) / Real.sqrt 2) * φ (xMap t u) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hs2κ : Real.sqrt (2 * κ) = Real.sqrt 2 * Real.sqrt κ := Real.sqrt_mul zero_le_two κ
    let f' : ℝ → ℝ := fun u ↦
      2 * Real.sqrt (κ * t) * Real.cosh (g * (2 * Real.sqrt t * u) / Real.sqrt 2)
    have hf_deriv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (xMap t) (f' u) univ u := by
      intro u _
      have hlin : HasDerivAt (fun v : ℝ ↦ g * (2 * Real.sqrt t * v) / Real.sqrt 2)
          (g * (2 * Real.sqrt t) / Real.sqrt 2) u := by
        have h1 : (fun v : ℝ ↦ g * (2 * Real.sqrt t * v) / Real.sqrt 2) =
            fun v ↦ (g * (2 * Real.sqrt t) / Real.sqrt 2) * v := by ext v; ring
        rw [h1]
        simpa using (hasDerivAt_id u).const_mul (g * (2 * Real.sqrt t) / Real.sqrt 2)
      have hd := (hlin.sinh).const_mul (Real.sqrt (2 * κ) / g)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp [f']
      rw [hs2κ, Real.sqrt_mul hκ.le t]
      field_simp [hg, hs2_ne]
    let invMap : ℝ → ℝ := fun x ↦ strainArsinhCoord κ g x / (2 * Real.sqrt t)
    have hleft : Function.LeftInverse invMap (xMap t) := by
      intro u
      dsimp [invMap, xMap, strainArsinhCoord]
      have harg : g * ((Real.sqrt (2 * κ) / g) *
            Real.sinh (g * (2 * Real.sqrt t * u) / Real.sqrt 2)) / Real.sqrt (2 * κ) =
          Real.sinh (g * (2 * Real.sqrt t * u) / Real.sqrt 2) := by
        field_simp [hg, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * κ)).ne']
      rw [harg, Real.arsinh_sinh]
      field_simp [hg, hs2_ne, hst_ne]
    have hright : Function.RightInverse invMap (xMap t) := by
      intro x
      dsimp [invMap, xMap, strainArsinhCoord]
      have harg : g * (2 * Real.sqrt t *
            ((Real.sqrt 2 / g) * Real.arsinh (g * x / Real.sqrt (2 * κ)) / (2 * Real.sqrt t))) /
            Real.sqrt 2 =
          Real.arsinh (g * x / Real.sqrt (2 * κ)) := by
        field_simp [hg, hs2_ne, hst_ne]
      rw [harg, Real.sinh_arsinh]
      field_simp [hg, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * κ)).ne']
    have himg : xMap t '' univ = univ := by
      rw [image_univ]; exact hright.surjective.range_eq
    have hinj : InjOn (xMap t) univ := hleft.injective.injOn
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      hf_deriv hinj (fun x ↦ strainMeanLineSol κ g x t * φ x)
    rw [himg, setIntegral_univ, setIntegral_univ] at hjac
    rw [hjac]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hf'_pos : 0 < f' u := by
      dsimp [f']
      exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hκ ht0))) (Real.cosh_pos _)
    have hcoord : strainArsinhCoord κ g (xMap t u) = 2 * Real.sqrt t * u := by
      have h := hleft u
      dsimp [invMap] at h
      calc strainArsinhCoord κ g (xMap t u)
          = (strainArsinhCoord κ g (xMap t u) / (2 * Real.sqrt t)) * (2 * Real.sqrt t) := by
              field_simp [hst_ne]
        _ = 2 * Real.sqrt t * u := by rw [h]; ring
    have hexp_u : -((2 * Real.sqrt t * u) ^ 2) / (4 * t) = -u ^ 2 := by
      have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      calc -((2 * Real.sqrt t * u) ^ 2) / (4 * t)
          = -(4 * Real.sqrt t ^ 2 * u ^ 2) / (4 * t) := by ring
        _ = -(4 * t * u ^ 2) / (4 * t) := by rw [htsq]
        _ = -u ^ 2 := by field_simp [ht0.ne']
    have hroot : Real.sqrt (Real.pi * κ * t) = Real.sqrt Real.pi * Real.sqrt (κ * t) := by
      rw [mul_assoc, Real.sqrt_mul Real.pi_pos.le (κ * t)]
    rw [smul_eq_mul, abs_of_pos hf'_pos, strainMeanLineSol_apply, hcoord, hexp_u, hroot]
    dsimp [f']
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hskt_ne : Real.sqrt (κ * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hκ ht0)).ne'
    field_simp [hspi_ne, hskt_ne]
  let bound : ℝ → ℝ := fun u ↦
    (M / Real.sqrt Real.pi) *
      (Real.exp (-(u - |g|) ^ 2 + g ^ 2) + Real.exp (-(u + |g|) ^ 2 + g ^ 2))
  have hbound_int : Integrable bound := by
    have hg1 : Integrable (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) :=
      integrable_exp_neg_mul_sq zero_lt_one
    have hs1 : Integrable (fun u : ℝ ↦ Real.exp (-(u - |g|) ^ 2 + g ^ 2)) := by
      have htr := hg1.comp_sub_right |g|
      have heq : (fun u : ℝ ↦ Real.exp (-(u - |g|) ^ 2 + g ^ 2)) =
          fun u ↦ Real.exp (g ^ 2) * Real.exp (-1 * (u - |g|) ^ 2) := by
        ext u; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact htr.const_mul _
    have hs2 : Integrable (fun u : ℝ ↦ Real.exp (-(u + |g|) ^ 2 + g ^ 2)) := by
      have htr := hg1.comp_add_right |g|
      have heq : (fun u : ℝ ↦ Real.exp (-(u + |g|) ^ 2 + g ^ 2)) =
          fun u ↦ Real.exp (g ^ 2) * Real.exp (-1 * (u + |g|) ^ 2) := by
        ext u; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact htr.const_mul _
    exact (hs1.add hs2).const_mul (M / Real.sqrt Real.pi)
  have hlim_int : (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * φ 0) = φ 0 := by
    have heq : (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * φ 0) =
        fun u ↦ ((φ 0 / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)) := by
      ext u; rw [neg_one_mul]; ring
    rw [heq, integral_const_mul, integral_gaussian 1, div_one]
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hspi_ne]
  rw [← hlim_int]
  have hdom : Tendsto (fun t : ℝ ↦
      ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        Real.cosh (g * (2 * Real.sqrt t * u) / Real.sqrt 2) * φ (xMap t u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t _
      refine Continuous.aestronglyMeasurable ?_
      have hx_cont : Continuous (xMap t) := by dsimp [xMap]; fun_prop
      fun_prop
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
      let y : ℝ := g * (2 * Real.sqrt t * u) / Real.sqrt 2
      have hy_le : |y| ≤ 2 * |g| * |u| := by
        have hy_eq : |y| = |g| * (2 * Real.sqrt t * |u|) / Real.sqrt 2 := by
          dsimp [y]
          rw [abs_div, abs_mul g, abs_mul (2 * Real.sqrt t), abs_mul 2,
            abs_of_pos (a := 2) two_pos, abs_of_pos (a := Real.sqrt t) (Real.sqrt_pos.mpr ht0),
            abs_of_pos (a := Real.sqrt 2) (Real.sqrt_pos.mpr two_pos)]
        rw [hy_eq]
        have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
        calc |g| * (2 * Real.sqrt t * |u|) / Real.sqrt 2
            ≤ |g| * (2 * 1 * |u|) / 1 := by gcongr
          _ = 2 * |g| * |u| := by ring
      have hcosh_exp : Real.cosh y ≤ Real.exp (2 * |g| * u) + Real.exp (-2 * |g| * u) := by
        have hc1 : Real.cosh y ≤ Real.exp (2 * |g| * |u|) := by
          rw [Real.cosh_eq]
          have he1 : Real.exp y ≤ Real.exp (2 * |g| * |u|) :=
            Real.exp_le_exp.mpr ((le_abs_self y).trans hy_le)
          have he2 : Real.exp (-y) ≤ Real.exp (2 * |g| * |u|) :=
            Real.exp_le_exp.mpr ((neg_le_abs y).trans hy_le)
          linarith
        rcases abs_choice u with hu | hu
        · rw [hu] at hc1
          linarith [Real.exp_pos (-2 * |g| * u)]
        · rw [hu, show 2 * |g| * -u = -2 * |g| * u by ring] at hc1
          linarith [Real.exp_pos (2 * |g| * u)]
      have hexp_prod : Real.exp (-u ^ 2) * Real.cosh y ≤
          Real.exp (-(u - |g|) ^ 2 + g ^ 2) + Real.exp (-(u + |g|) ^ 2 + g ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hcosh_exp (Real.exp_pos (-u ^ 2)).le
        have hsq_abs : |g| ^ 2 = g ^ 2 := sq_abs g
        have hp1 : Real.exp (-u ^ 2) * Real.exp (2 * |g| * u) =
            Real.exp (-(u - |g|) ^ 2 + g ^ 2) := by
          rw [← Real.exp_add]; congr 1; linear_combination hsq_abs
        have hp2 : Real.exp (-u ^ 2) * Real.exp (-2 * |g| * u) =
            Real.exp (-(u + |g|) ^ 2 + g ^ 2) := by
          rw [← Real.exp_add]; congr 1; linear_combination hsq_abs
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.cosh_pos _)]
      have hφ_le : |φ (xMap t u)| ≤ M := hM _
      dsimp [bound]
      have hspi_pos : 0 < 1 / Real.sqrt Real.pi :=
        one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
      calc 1 / Real.sqrt Real.pi * Real.exp (-u ^ 2) * Real.cosh y * |φ (xMap t u)|
          ≤ 1 / Real.sqrt Real.pi * (Real.exp (-u ^ 2) * Real.cosh y) * M := by
            rw [mul_assoc (1 / Real.sqrt Real.pi)]
            exact mul_le_mul_of_nonneg_left hφ_le (by positivity)
        _ ≤ 1 / Real.sqrt Real.pi *
              (Real.exp (-(u - |g|) ^ 2 + g ^ 2) + Real.exp (-(u + |g|) ^ 2 + g ^ 2)) * M := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_prod hspi_pos.le) hM0
        _ = M / Real.sqrt Real.pi *
              (Real.exp (-(u - |g|) ^ 2 + g ^ 2) + Real.exp (-(u + |g|) ^ 2 + g ^ 2)) := by
            ring
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hrt0 : Tendsto (fun t : ℝ ↦ Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      have harg0 : Tendsto (fun t : ℝ ↦ g * (2 * Real.sqrt t * u) / Real.sqrt 2)
          (𝓝[>] 0) (𝓝 0) := by
        have h := ((hrt0.const_mul 2).mul_const u).const_mul g |>.div_const (Real.sqrt 2)
        simpa using h
      have hcosh1 : Tendsto
          (fun t : ℝ ↦ Real.cosh (g * (2 * Real.sqrt t * u) / Real.sqrt 2))
          (𝓝[>] 0) (𝓝 1) := by
        have hc := (Real.continuous_cosh.tendsto 0).comp harg0
        simpa [Function.comp_def] using hc
      have hx0 : Tendsto (fun t : ℝ ↦ xMap t u) (𝓝[>] 0) (𝓝 0) := by
        dsimp [xMap]
        have hs := ((Real.continuous_sinh.tendsto 0).comp harg0).const_mul
          (Real.sqrt (2 * κ) / g)
        simpa [Function.comp_def] using hs
      have hφ0 : Tendsto (fun t : ℝ ↦ φ (xMap t u)) (𝓝[>] 0) (𝓝 (φ 0)) := by
        have hc := (hφ_cont.tendsto 0).comp hx0
        simpa [Function.comp_def] using hc
      have hprod :=
        (hcosh1.const_mul ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))).mul hφ0
      simpa using hprod
  refine hdom.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  exact (hsub_eq t ht).symm

/-! ### 4. Pathwise Random Strain Line-Source Solution -/

/-- Pathwise strain time-clock $\tau_\beta(t) = \int_0^t e^{-2 g \beta(s)}\,\mathrm{d}s$. -/
def strainPathClock (g : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-2 * g * β s)

theorem strainPathClock_def (g : ℝ) (β : ℝ → ℝ) :
    strainPathClock g β = fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-2 * g * β s) := by rfl

@[simp, grind =]
theorem strainPathClock_apply (g : ℝ) (β : ℝ → ℝ) (t : ℝ) :
    strainPathClock g β t = ∫ s in (0 : ℝ)..t, Real.exp (-2 * g * β s) := by rfl

@[grind =]
theorem strainPathClock_zero (g : ℝ) (β : ℝ → ℝ) : strainPathClock g β 0 = 0 := by
  simp [strainPathClock_apply]

theorem strainPathClock_pos {g : ℝ} {β : ℝ → ℝ} (hβ : Continuous β) {t : ℝ} (ht : 0 < t) :
    0 < strainPathClock g β t := by
  rw [strainPathClock_apply]
  exact intervalIntegral.integral_pos ht (by fun_prop)
    (fun s _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.mpr ht.le, Real.exp_pos _⟩

theorem hasDerivAt_strainPathClock (g : ℝ) {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) :
    HasDerivAt (strainPathClock g β) (Real.exp (-2 * g * β t)) t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-2 * g * β s)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Pathwise random-strain line-source Green's function (`MomentClosure.tex` lines 639–642)
$$T(x, t) = \frac{1}{\sqrt{4 \kappa \pi \int_0^t e^{-2 g \beta(s)}\,\mathrm{d}s}}
\exp\!\left(-\frac{e^{-2 g \beta(t)} (x - x_0 e^{g \beta(t)})^2}{4 \kappa \int_0^t e^{-2 g
\beta(s)}\,\mathrm{d}s}\right).$$ -/
def strainPathwiseSol (κ g x₀ : ℝ) (β : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * κ * Real.pi * strainPathClock g β t)) *
    Real.exp (-(Real.exp (-2 * g * β t) * (x - x₀ * Real.exp (g * β t)) ^ 2) /
      (4 * κ * strainPathClock g β t))

theorem strainPathwiseSol_def (κ g x₀ : ℝ) (β : ℝ → ℝ) :
    strainPathwiseSol κ g x₀ β = fun x t ↦
      (1 / Real.sqrt (4 * κ * Real.pi * strainPathClock g β t)) *
        Real.exp (-(Real.exp (-2 * g * β t) * (x - x₀ * Real.exp (g * β t)) ^ 2) /
          (4 * κ * strainPathClock g β t)) := by rfl

@[simp, grind =]
theorem strainPathwiseSol_apply (κ g x₀ : ℝ) (β : ℝ → ℝ) (x t : ℝ) :
    strainPathwiseSol κ g x₀ β x t =
      (1 / Real.sqrt (4 * κ * Real.pi * strainPathClock g β t)) *
        Real.exp (-(Real.exp (-2 * g * β t) * (x - x₀ * Real.exp (g * β t)) ^ 2) /
          (4 * κ * strainPathClock g β t)) := by rfl

/-- Origin specialization $T(0, t) = (4 \kappa \pi \int_0^t e^{-2 g \beta(s)}\,\mathrm{d}s)^{-1/2}$
for $x = x_0 = 0$ (`MomentClosure.tex` line 645). -/
@[grind =]
theorem strainPathwiseSol_origin (κ g : ℝ) (β : ℝ → ℝ) (t : ℝ) :
    strainPathwiseSol κ g 0 β 0 t =
      1 / Real.sqrt (4 * κ * Real.pi * strainPathClock g β t) := by
  simp [strainPathwiseSol_apply]

private lemma strainPathwiseSol_eq_gaussProfile1D {κ : ℝ} (_hκ : 0 < κ) (g x₀ : ℝ)
    {β : ℝ → ℝ} (_hβ : Continuous β) (x : ℝ) {t : ℝ} (_ht : 0 < t) :
    strainPathwiseSol κ g x₀ β x t =
      gaussProfile1D 1 (x * Real.exp (-g * β t) - x₀) (κ * strainPathClock g β t) := by
  rw [strainPathwiseSol_apply]
  dsimp [gaussProfile1D]
  have hrt : Real.sqrt (4 * κ * Real.pi * strainPathClock g β t) =
      2 * Real.sqrt (Real.pi * 1 * (κ * strainPathClock g β t)) := by
    have h4 : 4 * κ * Real.pi * strainPathClock g β t =
        (2 : ℝ) ^ 2 * (Real.pi * 1 * (κ * strainPathClock g β t)) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hsq : Real.exp (-2 * g * β t) * (x - x₀ * Real.exp (g * β t)) ^ 2 =
      (x * Real.exp (-g * β t) - x₀) ^ 2 := by
    have he2 : Real.exp (-2 * g * β t) = Real.exp (-g * β t) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he0 : Real.exp (g * β t) * Real.exp (-g * β t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-2 * g * β t) * (x - x₀ * Real.exp (g * β t)) ^ 2
        = (Real.exp (-g * β t) * (x - x₀ * Real.exp (g * β t))) ^ 2 := by rw [he2]; ring
      _ = (x * Real.exp (-g * β t) - x₀ * (Real.exp (g * β t) * Real.exp (-g * β t))) ^ 2 := by
          ring
      _ = (x * Real.exp (-g * β t) - x₀) ^ 2 := by rw [he0, mul_one]
  rw [hrt, hsq]
  congr 2
  ring

/-- **Classical Pathwise Strain Advection-Diffusion PDE**: for $\kappa > 0$, $x_0 \in \mathbb{R}$,
and any $C^1$ path $\beta : \mathbb{R} \to \mathbb{R}$, at every $x \in \mathbb{R}$ and $t > 0$,
`strainPathwiseSol κ g x₀ β` satisfies
$\partial_t T(x, t) + (g \beta'(t)) x \partial_x T(x, t) = \kappa \partial_x^2 T(x, t)$. -/
theorem strainPathwiseSol_pde {κ : ℝ} (hκ : 0 < κ) (g x₀ : ℝ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (strainPathwiseSol κ g x₀ β x) t +
        (g * deriv β t) * x * deriv (fun y ↦ strainPathwiseSol κ g x₀ β y t) x =
      κ * deriv (deriv (fun y ↦ strainPathwiseSol κ g x₀ β y t)) x := by
  have hβ_cont : Continuous β := hβ.continuous
  have hβ_diff : DifferentiableAt ℝ β t := hβ.differentiable one_ne_zero t
  let τ : ℝ → ℝ := fun s ↦ κ * strainPathClock g β s
  let ξ : ℝ → ℝ → ℝ := fun y s ↦ y * Real.exp (-g * β s) - x₀
  have hτ_pos : 0 < τ t := mul_pos hκ (strainPathClock_pos hβ_cont ht)
  have hspace_eq : (fun y ↦ strainPathwiseSol κ g x₀ β y t) =
      fun y ↦ gaussProfile1D 1 (ξ y t) (τ t) := by
    ext y; exact strainPathwiseSol_eq_gaussProfile1D hκ g x₀ hβ_cont y ht
  have hdx1_fn : ∀ y : ℝ, HasDerivAt (fun w ↦ gaussProfile1D 1 (ξ w t) (τ t))
      ((-(ξ y t) / (2 * τ t)) * gaussProfile1D 1 (ξ y t) (τ t) * Real.exp (-g * β t)) y := by
    intro y
    have hξy : HasDerivAt (fun w ↦ ξ w t) (Real.exp (-g * β t)) y := by
      dsimp [ξ]; simpa using ((hasDerivAt_id y).mul_const (Real.exp (-g * β t))).sub_const x₀
    have hc := (hasDerivAt_gaussProfile1D_space 1 (ξ y t) hτ_pos).comp y hξy
    simpa [Function.comp_def] using hc
  have hdx1 : deriv (fun y ↦ strainPathwiseSol κ g x₀ β y t) x =
      ((-(ξ x t) / (2 * τ t)) * gaussProfile1D 1 (ξ x t) (τ t) * Real.exp (-g * β t)) := by
    rw [hspace_eq]; exact (hdx1_fn x).deriv
  have hdx2 : deriv (deriv (fun y ↦ strainPathwiseSol κ g x₀ β y t)) x =
      (-1 / (2 * τ t) + (ξ x t) ^ 2 / (4 * (τ t) ^ 2)) * gaussProfile1D 1 (ξ x t) (τ t) *
        Real.exp (-2 * g * β t) := by
    rw [hspace_eq]
    have hfn : deriv (fun w ↦ gaussProfile1D 1 (ξ w t) (τ t)) =
        fun y ↦ Real.exp (-g * β t) * deriv (fun z ↦ gaussProfile1D 1 z (τ t)) (ξ y t) := by
      ext y
      rw [(hdx1_fn y).deriv, (hasDerivAt_gaussProfile1D_space 1 (ξ y t) hτ_pos).deriv]
      ring
    have hξx : HasDerivAt (fun w ↦ ξ w t) (Real.exp (-g * β t)) x := by
      dsimp [ξ]; simpa using ((hasDerivAt_id x).mul_const (Real.exp (-g * β t))).sub_const x₀
    have hG_diff2 : Differentiable ℝ (deriv (fun z ↦ gaussProfile1D 1 z (τ t))) := by
      have hG_cd : ContDiff ℝ 2 (fun z ↦ gaussProfile1D 1 z (τ t)) := by
        dsimp [gaussProfile1D]; fun_prop
      exact hG_cd.differentiable_deriv_two
    have hc : HasDerivAt (fun y ↦ deriv (fun z ↦ gaussProfile1D 1 z (τ t)) (ξ y t))
        (deriv (deriv (fun z ↦ gaussProfile1D 1 z (τ t))) (ξ x t) * Real.exp (-g * β t)) x := by
      simpa [Function.comp_def] using (hG_diff2 (ξ x t)).hasDerivAt.comp x hξx
    have hcomp := hc.const_mul (Real.exp (-g * β t))
    rw [hfn, hcomp.deriv, deriv2_gaussProfile1D_space 1 (ξ x t) hτ_pos]
    have he2 : Real.exp (-g * β t) * Real.exp (-g * β t) = Real.exp (-2 * g * β t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (-1 / (2 * τ t) + ξ x t ^ 2 / (4 * τ t ^ 2)) *
      gaussProfile1D 1 (ξ x t) (τ t) * he2
  have htime_ev : strainPathwiseSol κ g x₀ β x =ᶠ[𝓝 t]
      fun s ↦ gaussProfile1D 1 (ξ x s) (τ s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact strainPathwiseSol_eq_gaussProfile1D hκ g x₀ hβ_cont x hs
  have hτ_deriv : HasDerivAt τ (κ * Real.exp (-2 * g * β t)) t :=
    (hasDerivAt_strainPathClock g hβ_cont t).const_mul κ
  have hξ_deriv : HasDerivAt (ξ x) (-x * g * deriv β t * Real.exp (-g * β t)) t := by
    dsimp [ξ]
    have hexp_b : HasDerivAt (fun s ↦ Real.exp (-g * β s))
        (Real.exp (-g * β t) * (-g * deriv β t)) t :=
      (hβ_diff.hasDerivAt.const_mul (-g)).exp
    exact ((hexp_b.const_mul x).sub_const x₀).congr_deriv (by ring)
  have hdt : HasDerivAt (fun s ↦ gaussProfile1D 1 (ξ x s) (τ s))
      ((-(ξ x t) / (2 * τ t)) * gaussProfile1D 1 (ξ x t) (τ t) *
          (-x * g * deriv β t * Real.exp (-g * β t)) +
        (-1 / (2 * τ t) + (ξ x t) ^ 2 / (4 * (τ t) ^ 2)) * gaussProfile1D 1 (ξ x t) (τ t) *
          (κ * Real.exp (-2 * g * β t))) t := by
    have hpref : HasDerivAt (fun s ↦ 1 / (2 * Real.sqrt (Real.pi * 1 * τ s)))
        ((-1 / (2 * τ t)) * (1 / (2 * Real.sqrt (Real.pi * 1 * τ t))) *
          (κ * Real.exp (-2 * g * β t))) t := by
      have hg0 := hasDerivAt_gaussProfile1D_time zero_lt_one 0 hτ_pos
      have hg0_eq : (fun u ↦ gaussProfile1D 1 0 u) =
          fun u ↦ 1 / (2 * Real.sqrt (Real.pi * 1 * u)) := by
        ext u; simp [gaussProfile1D]
      have hg0' : HasDerivAt (fun u ↦ 1 / (2 * Real.sqrt (Real.pi * 1 * u)))
          ((-1 / (2 * τ t)) * (1 / (2 * Real.sqrt (Real.pi * 1 * τ t)))) (τ t) := by
        rw [← hg0_eq]
        exact hg0.congr_deriv (by simp [gaussProfile1D])
      simpa [Function.comp_def] using hg0'.comp t hτ_deriv
    have hnum : HasDerivAt (fun s ↦ -(ξ x s) ^ 2)
        (-2 * ξ x t * (-x * g * deriv β t * Real.exp (-g * β t))) t := by
      refine (hξ_deriv.fun_pow 2).fun_neg.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun s ↦ 4 * τ s) (4 * (κ * Real.exp (-2 * g * β t))) t :=
      hτ_deriv.const_mul 4
    have hquot := (hnum.div hden (by positivity)).exp
    have hprod := hpref.fun_mul hquot
    exact hprod.congr_deriv (by
      dsimp [gaussProfile1D]
      have hne : τ t ≠ 0 := hτ_pos.ne'
      field_simp [hne]
      ring)
  rw [htime_ev.deriv_eq, hdt.deriv, hdx1, hdx2]
  ring

/-- 2D lift of `strainPathwiseSol`: for $z = (x, y) \in \mathbb{R}^2$, the $y$-independent scalar
field $T(z, t) = \mathrm{strainPathwiseSol}\,\kappa\,g\,x_0\,\beta\,z_0\,t$ solves Equation (3)
(`advectionDiffusionOp κ (g * deriv β t) strainFlow2D`) at every $t > 0$. -/
theorem strainPathwiseSol_solves_advectionDiffusion2D {κ : ℝ} (hκ : 0 < κ) (g x₀ : ℝ)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (z : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ strainPathwiseSol κ g x₀ β (z 0) s) t =
      advectionDiffusionOp κ (g * deriv β t) strainFlow2D
        (fun w ↦ strainPathwiseSol κ g x₀ β (w 0) t) z := by
  let u : ℝ → ℝ := fun y ↦ strainPathwiseSol κ g x₀ β y t
  have hu_cd : ContDiff ℝ 2 u := by
    dsimp [u, strainPathwiseSol]
    fun_prop
  have hu1 : Differentiable ℝ u := hu_cd.differentiable two_ne_zero
  have hu2 : Differentiable ℝ (deriv u) := hu_cd.differentiable_deriv_two
  have hΨ_cd : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0)) :=
    hu_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hpd0 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0)) =
      fun w ↦ deriv u (w 0) := by
    ext w; exact partialDeriv_comp_fst_zero (hu1 (w 0))
  have hpd1 : partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0)) = 0 := by
    ext w; exact partialDeriv_comp_fst_one (hu1 (w 0))
  have hΔ : (Δ (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0))) z = deriv (deriv u) (z 0) := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hΨ_cd.contDiffAt, Fin.sum_univ_two,
      hpd0, hpd1, partialDeriv_zero, add_zero]
    exact partialDeriv_comp_fst_zero (hu2 (z 0))
  have hadv : advectionOp strainFlow2D (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (w 0)) z =
      z 0 * deriv u (z 0) := by
    rw [advectionOp_strainFlow2D_eq, strainAdvectionOp_apply, hpd0, hpd1]
    simp
  rw [advectionDiffusionOp_apply, hΔ, hadv]
  have hpde := strainPathwiseSol_pde hκ g x₀ hβ (z 0) ht
  dsimp [u]
  linarith

/-- **Distributional $\delta_{x_0}$ Initial Condition for `strainPathwiseSol`**: for $\kappa > 0$,
any continuous path $\beta : \mathbb{R} \to \mathbb{R}$ with $\beta(0) = 0$, and any bounded
continuous test function $\varphi : \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} T(x, t) \varphi(x)\,\mathrm{d}x \to \varphi(x_0)$ as $t \to 0^+$. -/
theorem tendsto_integral_strainPathwiseSol_mul {κ : ℝ} (hκ : 0 < κ) (g x₀ : ℝ)
    {β : ℝ → ℝ} (hβ : Continuous β) (hβ0 : β 0 = 0)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, strainPathwiseSol κ g x₀ β x t * φ x)
      (𝓝[>] 0) (𝓝 (φ x₀)) := by
  obtain ⟨M, hM⟩ := hφ_bdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0)
  let σ : ℝ → ℝ := fun t ↦ Real.exp (g * β t) * Real.sqrt (4 * κ * strainPathClock g β t)
  let μ : ℝ → ℝ := fun t ↦ x₀ * Real.exp (g * β t)
  have hsub_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ x : ℝ, strainPathwiseSol κ g x₀ β x t * φ x) =
        ∫ u : ℝ, (Real.exp (g * β t) / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
          φ (μ t + σ t * u) := by
    intro t ht
    have hclk : 0 < strainPathClock g β t := strainPathClock_pos hβ ht.1
    have hσ_pos : 0 < σ t :=
      mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
    have hf_deriv : ∀ u ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun v ↦ μ t + σ t * v) (σ t) univ u := by
      intro u _
      have hd : HasDerivAt (fun v ↦ μ t + σ t * v) (0 + σ t * 1) u :=
        (hasDerivAt_const u (μ t)).add ((hasDerivAt_id u).const_mul (σ t))
      rw [zero_add, mul_one] at hd
      exact hd.hasDerivWithinAt
    have himg : (fun v ↦ μ t + σ t * v) '' univ = univ := by
      ext y; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨(y - μ t) / σ t, by field_simp [hσ_pos.ne']; ring⟩
    have hinj : InjOn (fun v ↦ μ t + σ t * v) univ := by
      intro u₁ _ u₂ _ h; dsimp at h
      exact mul_left_cancel₀ hσ_pos.ne' (by linarith)
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      hf_deriv hinj (fun x ↦ strainPathwiseSol κ g x₀ β x t * φ x)
    rw [himg, setIntegral_univ, setIntegral_univ] at hjac
    rw [hjac]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, abs_of_pos hσ_pos, strainPathwiseSol_apply]
    dsimp [μ, σ]
    have hrt : Real.sqrt (4 * κ * Real.pi * strainPathClock g β t) =
        Real.sqrt Real.pi * Real.sqrt (4 * κ * strainPathClock g β t) := by
      rw [show 4 * κ * Real.pi * strainPathClock g β t =
          Real.pi * (4 * κ * strainPathClock g β t) by ring,
        Real.sqrt_mul Real.pi_pos.le]
    have hexp_arg : -(Real.exp (-2 * g * β t) *
          (x₀ * Real.exp (g * β t) +
              Real.exp (g * β t) * Real.sqrt (4 * κ * strainPathClock g β t) * u -
            x₀ * Real.exp (g * β t)) ^ 2) /
          (4 * κ * strainPathClock g β t) = -u ^ 2 := by
      have h1 : x₀ * Real.exp (g * β t) +
            Real.exp (g * β t) * Real.sqrt (4 * κ * strainPathClock g β t) * u -
            x₀ * Real.exp (g * β t) =
          Real.exp (g * β t) * Real.sqrt (4 * κ * strainPathClock g β t) * u := by ring
      have he : Real.exp (-2 * g * β t) * Real.exp (g * β t) ^ 2 = 1 := by
        rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        have h0 : -2 * g * β t + g * β t + g * β t = 0 := by ring
        rw [h0, Real.exp_zero]
      have hsq : Real.sqrt (4 * κ * strainPathClock g β t) ^ 2 =
          4 * κ * strainPathClock g β t := Real.sq_sqrt (by positivity)
      rw [h1]
      calc -(Real.exp (-2 * g * β t) *
              (Real.exp (g * β t) * Real.sqrt (4 * κ * strainPathClock g β t) * u) ^ 2) /
              (4 * κ * strainPathClock g β t)
          = -((Real.exp (-2 * g * β t) * Real.exp (g * β t) ^ 2) *
              Real.sqrt (4 * κ * strainPathClock g β t) ^ 2 * u ^ 2) /
              (4 * κ * strainPathClock g β t) := by ring
        _ = -(1 * (4 * κ * strainPathClock g β t) * u ^ 2) /
              (4 * κ * strainPathClock g β t) := by rw [he, hsq]
        _ = -u ^ 2 := by field_simp [hκ.ne', hclk.ne']
    rw [hrt, hexp_arg]
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hskc_ne : Real.sqrt (4 * κ * strainPathClock g β t) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hspi_ne, hskc_ne]
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (g * β t) ≤ Cβ :=
    isCompact_Icc.bddAbove_image (by fun_prop : Continuous fun t ↦ Real.exp (g * β t)).continuousOn
      |>.imp fun C hC t ht ↦ hC (mem_image_of_mem _ ht)
  have hCβ_pos : 0 < Cβ :=
    (Real.exp_pos (g * β 0)).trans_le (hCβ 0 (left_mem_Icc.mpr zero_le_one))
  let bound : ℝ → ℝ := fun u ↦ (Cβ * M / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)
  have hbound_int : Integrable bound :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Cβ * M / Real.sqrt Real.pi)
  have hlim_int : (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * φ x₀) = φ x₀ := by
    have heq : (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * φ x₀) =
        fun u ↦ ((φ x₀ / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2)) := by
      ext u; rw [neg_one_mul]; ring
    rw [heq, integral_const_mul, integral_gaussian 1, div_one]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [← hlim_int]
  have hdom : Tendsto (fun t : ℝ ↦
      ∫ u : ℝ, (Real.exp (g * β t) / Real.sqrt Real.pi) * Real.exp (-u ^ 2) *
        φ (μ t + σ t * u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * φ x₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t _
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)),
        abs_of_pos (Real.exp_pos _)]
      have he_le : Real.exp (g * β t) ≤ Cβ := hCβ t (Ioc_subset_Icc_self ht)
      have hφ_le : |φ (μ t + σ t * u)| ≤ M := hM _
      dsimp [bound]
      have h1 : Real.exp (g * β t) / Real.sqrt Real.pi * Real.exp (-u ^ 2) *
            |φ (μ t + σ t * u)| ≤
          (Cβ / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * M := by
        gcongr
      have h2 : (Cβ / Real.sqrt Real.pi) * Real.exp (-u ^ 2) * M =
          (Cβ * M / Real.sqrt Real.pi) * Real.exp (-1 * u ^ 2) := by rw [neg_one_mul]; ring
      linarith
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hβ_lim : Tendsto β (𝓝[>] 0) (𝓝 0) := by
        have hc := (hβ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [hβ0] at hc
      have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (g * β t)) (𝓝[>] 0) (𝓝 1) := by
        have hgβ : Tendsto (fun t : ℝ ↦ g * β t) (𝓝[>] 0) (𝓝 0) := by
          simpa using hβ_lim.const_mul g
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hgβ
      have hclk_lim : Tendsto (strainPathClock g β) (𝓝[>] 0) (𝓝 0) := by
        have hc := (hasDerivAt_strainPathClock g hβ 0).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [strainPathClock_zero] at hc
      have hσ_lim : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
        dsimp [σ]
        have h4k : Tendsto (fun t : ℝ ↦ 4 * κ * strainPathClock g β t) (𝓝[>] 0) (𝓝 0) := by
          simpa using hclk_lim.const_mul (4 * κ)
        have hrt0 : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * κ * strainPathClock g β t))
            (𝓝[>] 0) (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h4k
        simpa using hexp_lim.mul hrt0
      have hμ_lim : Tendsto μ (𝓝[>] 0) (𝓝 x₀) := by
        dsimp [μ]; simpa using hexp_lim.const_mul x₀
      have harg_lim : Tendsto (fun t : ℝ ↦ μ t + σ t * u) (𝓝[>] 0) (𝓝 x₀) := by
        simpa using hμ_lim.add (hσ_lim.mul_const u)
      have hφ_lim : Tendsto (fun t : ℝ ↦ φ (μ t + σ t * u)) (𝓝[>] 0) (𝓝 (φ x₀)) := by
        simpa [Function.comp_def] using (hφ_cont.tendsto x₀).comp harg_lim
      have hpref_lim : Tendsto
          (fun t : ℝ ↦ (Real.exp (g * β t) / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
          (𝓝[>] 0) (𝓝 ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))) :=
        (hexp_lim.div_const (Real.sqrt Real.pi)).mul_const (Real.exp (-u ^ 2))
      exact hpref_lim.mul hφ_lim
  refine hdom.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  exact (hsub_eq t ht).symm

end Papers.arxiv_2202_11223
