module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v2),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 3D Helmholtz Boundary Integral Equations and Far-Field Pattern

This module formalizes the mathematical results of Section 2 of `arXiv:2204.03940v2` under
standard Lean axioms:

1. **Time-harmonic wave-to-Helmholtz reduction**: equivalence between the 3D acoustic wave
   equation $c_f^{-2} \partial_t^2 p = \Delta p$ for time-harmonic fields
   $p(\mathbf{x}, t) = u(\mathbf{x}) e^{\pm i\nu t}$ and the Helmholtz equation
   $\Delta u + \kappa^2 u = 0$ with $\kappa = \nu / c_f$.
2. **Fundamental solution and normal-derivative kernel calculus**: zero-wavenumber bridge
   $\mathcal{G}_0(\mathbf{x}, \mathbf{y}) = \Gamma_3(\mathbf{x} - \mathbf{y})$ to
   `TauCeti.newtonianKernel 3`, Euler real/imaginary decompositions of $\mathcal{G}_\kappa$ and
   $\partial_{\mathbf{n}_{\mathbf{y}}} \mathcal{G}_\kappa$, diagonal blowup of
   $\mathrm{Re}\,\mathcal{G}_\kappa$ and smooth diagonal limit
   $\lim_{\mathbf{y} \to \mathbf{x}} \mathrm{Im}\,\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) =
   \kappa / (4\pi)$, Fréchet derivative of $\|\mathbf{x} - \mathbf{y}\|_2$ and directional
   derivatives of $\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y})$ in both variables, pointwise 3D
   Helmholtz PDE satisfaction on $\mathbb{R}^3 \setminus \{\mathbf{y}\}$, and outgoing Sommerfeld
   radiation condition along `Filter.cocompact ℝ³`.
3. **Conventional boundary integral equations and far-field asymptotics**: operator reformulations
   of the Dirichlet and Neumann CBIEs and operator linearity (`singleLayerOp_zero`,
   `singleLayerOp_eq_zero_of_eqOn_zero`, `singleLayerOp_add`, `doubleLayerOp_zero`,
   `doubleLayerOp_add`), pointwise $r \to \infty$ asymptotics of $\mathcal{G}_\kappa(r\mathbf{w},
   \mathbf{y})$ and $\partial_{\mathbf{n}_{\mathbf{y}}}\mathcal{G}_\kappa(r\mathbf{w}, \mathbf{y})$,
   and dominated-convergence derivation of `farFieldPattern` for `repPotential 1` and general
   `repPotential sign`.

## Main declarations

* `Papers.arxiv_2204_03940.timeHarmonic_wave_iff_helmholtz_pos`,
  `Papers.arxiv_2204_03940.timeHarmonic_wave_iff_helmholtz_neg`
* `Papers.arxiv_2204_03940.helmholtzGreen_zero`,
  `Papers.arxiv_2204_03940.helmholtzGreen_eq_euler`,
  `Papers.arxiv_2204_03940.tendsto_helmholtzGreen_im_nhdsNE`,
  `Papers.arxiv_2204_03940.fderiv_helmholtzGreen_right_apply`,
  `Papers.arxiv_2204_03940.fderiv_helmholtzGreen_left_apply`,
  `Papers.arxiv_2204_03940.helmholtzNormalGreen_eq_euler`
* `Papers.arxiv_2204_03940.isHelmholtzSolution_helmholtzGreen`,
  `Papers.arxiv_2204_03940.satisfiesSommerfeld_helmholtzGreen`
* `Papers.arxiv_2204_03940.dirichletCBIE_iff_singleLayerOp`,
  `Papers.arxiv_2204_03940.neumannCBIE_iff_doubleLayerOp`,
  `Papers.arxiv_2204_03940.directCBIE_iff_repPotential`,
  `Papers.arxiv_2204_03940.singleLayerOp_add`,
  `Papers.arxiv_2204_03940.doubleLayerOp_add`,
  `Papers.arxiv_2204_03940.tendsto_farField_helmholtzGreen`,
  `Papers.arxiv_2204_03940.tendsto_farField_helmholtzNormalGreen`,
  `Papers.arxiv_2204_03940.tendsto_farField_repPotential`,
  `Papers.arxiv_2204_03940.tendsto_farField_repPotential_sign`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v2`):
* Section 2 (, lines 197–283): , , ,
  , , , ,
  , , , , and the unnumbered
  far-field formulas on lines 278–283.

## Formalization notes

None in this module (see `Papers/arxiv_2204_03940/README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Time-Harmonic Reduction from the Wave Equation to the Helmholtz Equation -/

private lemma hasDerivAt_const_mul_exp_ofReal (a c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Complex.exp (c * (s : ℂ)))
      ((a * c) * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
      (Complex.exp (c * (t : ℂ)) * c) t := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
  convert h2.const_mul a using 1; ring

private lemma deriv_deriv_const_mul_exp_ofReal (a c : ℂ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ a * Complex.exp (c * (s : ℂ)))) t =
      (a * c ^ 2) * Complex.exp (c * (t : ℂ)) := by
  have hd : deriv (fun s : ℝ ↦ a * Complex.exp (c * (s : ℂ))) =
      fun s : ℝ ↦ (a * c) * Complex.exp (c * (s : ℂ)) :=
    funext fun s ↦ (hasDerivAt_const_mul_exp_ofReal a c s).deriv
  rw [hd, (hasDerivAt_const_mul_exp_ofReal (a * c) c t).deriv]; ring

private lemma laplacian_mul_const (u : ℝ³ → ℂ) (w : ℂ) (x : ℝ³) :
    Δ (fun y : ℝ³ ↦ u y * w) x = Δ u x * w := by
  by_cases hw : w = 0
  · subst hw; simp [InnerProductSpace.laplacian_const]
  · let eLin : ℂ ≃ₗ[ℝ] ℂ :=
      { toFun := fun z ↦ z * w
        invFun := fun z ↦ z * w⁻¹
        map_add' := fun z₁ z₂ ↦ add_mul z₁ z₂ w
        map_smul' := fun r z ↦ by simp [Algebra.smul_def, mul_assoc]
        left_inv := fun z ↦ mul_inv_cancel_right₀ hw z
        right_inv := fun z ↦ inv_mul_cancel_right₀ hw z }
    exact congr_fun
      (InnerProductSpace.laplacian_CLE_comp_left (l := eLin.toContinuousLinearEquiv) (f := u)) x

/-- A positive-frequency time-harmonic pressure field $p(\mathbf{x}, t) = u(\mathbf{x}) e^{i\nu t}$
satisfies the 3D wave equation $c_f^{-2} \partial_t^2 p = \Delta p$ at $(\mathbf{x}, t)$ if and
only if $u$ satisfies the homogeneous Helmholtz equation $\Delta u + (\nu / c_f)^2 u = 0$ at
$\mathbf{x}$. -/
theorem timeHarmonic_wave_iff_helmholtz_pos (u : ℝ³ → ℂ) {cf : ℝ} (hcf : cf ≠ 0) (ν : ℝ)
    (x : ℝ³) (t : ℝ) :
    (cf : ℂ)⁻¹ ^ 2 *
        deriv (deriv (fun s : ℝ ↦ u x * Complex.exp (Complex.I * (ν : ℂ) * (s : ℂ)))) t =
      Δ (fun y : ℝ³ ↦ u y * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) x ↔
      Δ u x + ((ν / cf : ℝ) : ℂ) ^ 2 * u x = 0 := by
  rw [deriv_deriv_const_mul_exp_ofReal (u x) (Complex.I * (ν : ℂ)) t,
    laplacian_mul_const u (Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) x]
  have hexp : Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hcfC : (cf : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcf
  have hI : (Complex.I * (ν : ℂ)) ^ 2 = -((ν : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI, Complex.ofReal_div]
  constructor
  · intro h
    have h1 : (cf : ℂ)⁻¹ ^ 2 * (u x * -((ν : ℂ) ^ 2)) = Δ u x :=
      mul_right_cancel₀ hexp (by linear_combination h)
    rw [← h1]; field_simp [hcfC]; ring
  · intro h
    have hdu : Δ u x = -(((ν : ℂ) / (cf : ℂ)) ^ 2 * u x) := eq_neg_of_add_eq_zero_left h
    rw [hdu]; field_simp [hcfC]

/-- Negative-frequency time-harmonic reduction: $p(\mathbf{x}, t) = u(\mathbf{x}) e^{-i\nu t}$
satisfies $c_f^{-2} \partial_t^2 p = \Delta p$ at $(\mathbf{x}, t)$ if and only if
$\Delta u(\mathbf{x}) + (\nu / c_f)^2 u(\mathbf{x}) = 0$. -/
theorem timeHarmonic_wave_iff_helmholtz_neg (u : ℝ³ → ℂ) {cf : ℝ} (hcf : cf ≠ 0) (ν : ℝ)
    (x : ℝ³) (t : ℝ) :
    (cf : ℂ)⁻¹ ^ 2 *
        deriv (deriv (fun s : ℝ ↦ u x * Complex.exp (-Complex.I * (ν : ℂ) * (s : ℂ)))) t =
      Δ (fun y : ℝ³ ↦ u y * Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))) x ↔
      Δ u x + ((ν / cf : ℝ) : ℂ) ^ 2 * u x = 0 := by
  have hconv : ∀ s : ℝ, -Complex.I * (ν : ℂ) * (s : ℂ) = Complex.I * ((-ν : ℝ) : ℂ) * (s : ℂ) :=
    fun s ↦ by push_cast; ring
  simp_rw [hconv]
  rw [timeHarmonic_wave_iff_helmholtz_pos u hcf (-ν) x t]
  have hsq : ((-ν / cf : ℝ) : ℂ) ^ 2 = ((ν / cf : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [hsq]

/-! ### 2. Fundamental Solution Calculus and Euler Real/Imaginary Decompositions -/

private lemma norm_sub_ne_zero_of_ne {x y : ℝ³} (hxy : x ≠ y) : ‖x - y‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)

private lemma ofReal_mul_ofReal_add_I_re (c a b : ℝ) :
    ((c : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))).re = c * a := by simp [Complex.mul_re]

private lemma ofReal_mul_ofReal_add_I_im (c a b : ℝ) :
    ((c : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))).im = c * b := by simp [Complex.mul_im]

/-- At wavenumber $\kappa = 0$, the 3D Helmholtz fundamental solution reduces everywhere to the
classical 3D Newtonian potential kernel `TauCeti.newtonianKernel 3 (x - y)`. -/
theorem helmholtzGreen_zero (x y : ℝ³) :
    helmholtzGreen 0 x y = (TauCeti.newtonianKernel 3 (x - y) : ℂ) := by
  rw [helmholtzGreen_def, TauCeti.newtonianKernel_three]; simp [div_eq_inv_mul, mul_comm]

/-- Euler real-and-imaginary decomposition of the 3D Helmholtz fundamental solution
$\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) = \frac{1}{4\pi} (\cos(\kappa r)/r +
i \sin(\kappa r)/r)$ with $r = \|\mathbf{x} - \mathbf{y}\|_2$. -/
theorem helmholtzGreen_eq_euler (κ : ℝ) (x y : ℝ³) :
    helmholtzGreen κ x y =
      (4 * (Real.pi : ℂ))⁻¹ *
        (((Real.cos (κ * ‖x - y‖) / ‖x - y‖ : ℝ) : ℂ) +
          Complex.I * ((Real.sin (κ * ‖x - y‖) / ‖x - y‖ : ℝ) : ℂ)) := by
  rw [helmholtzGreen_def]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hr : ‖x - y‖ ≠ 0 := norm_sub_ne_zero_of_ne hxy
    have hrC : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : Complex.exp (Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) =
        (Real.cos (κ * ‖x - y‖) : ℂ) + Complex.I * (Real.sin (κ * ‖x - y‖) : ℂ) := by
      have harg : Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ) = ((κ * ‖x - y‖ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
    rw [hexp]; push_cast; field_simp [hrC, hpiC]

/-- Real part of the 3D Helmholtz fundamental solution:
$\mathrm{Re}\,\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) =
\cos(\kappa \|\mathbf{x} - \mathbf{y}\|_2) / (4\pi \|\mathbf{x} - \mathbf{y}\|_2)$. -/
theorem helmholtzGreen_re (κ : ℝ) (x y : ℝ³) :
    (helmholtzGreen κ x y).re = (4 * Real.pi)⁻¹ * (Real.cos (κ * ‖x - y‖) / ‖x - y‖) := by
  rw [helmholtzGreen_eq_euler]
  have h4pi : (4 * (Real.pi : ℂ))⁻¹ = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4pi]; exact ofReal_mul_ofReal_add_I_re _ _ _

/-- Imaginary part of the 3D Helmholtz fundamental solution:
$\mathrm{Im}\,\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) =
\sin(\kappa \|\mathbf{x} - \mathbf{y}\|_2) / (4\pi \|\mathbf{x} - \mathbf{y}\|_2)$. -/
theorem helmholtzGreen_im (κ : ℝ) (x y : ℝ³) :
    (helmholtzGreen κ x y).im = (4 * Real.pi)⁻¹ * (Real.sin (κ * ‖x - y‖) / ‖x - y‖) := by
  rw [helmholtzGreen_eq_euler]
  have h4pi : (4 * (Real.pi : ℂ))⁻¹ = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4pi]; exact ofReal_mul_ofReal_add_I_im _ _ _

/-- Smooth diagonal limit of the imaginary part of $\mathcal{G}_\kappa$: as $\mathbf{y} \to
\mathbf{x}$ with $\mathbf{y} \ne \mathbf{x}$, $\mathrm{Im}\,\mathcal{G}_\kappa(\mathbf{x},
\mathbf{y}) \to \kappa / (4\pi)$. -/
theorem tendsto_helmholtzGreen_im_nhdsNE (κ : ℝ) (x : ℝ³) :
    Tendsto (fun y : ℝ³ ↦ (helmholtzGreen κ x y).im) (𝓝[≠] x) (𝓝 (κ / (4 * Real.pi))) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (κ * t)) κ 0 := by
    have h := (Real.hasDerivAt_sin (κ * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul κ)
    simpa [Function.comp_def] using h
  have hsin : Tendsto (fun t : ℝ ↦ Real.sin (κ * t) / t) (𝓝[≠] 0) (𝓝 κ) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hnorm : Tendsto (fun y : ℝ³ ↦ ‖x - y‖) (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun y : ℝ³ ↦ ‖x - y‖) :=
        continuous_norm.comp (continuous_const.sub continuous_id)
      simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact norm_sub_ne_zero_of_ne (Ne.symm hy)
  have hcomp := (tendsto_const_nhds (x := (4 * Real.pi)⁻¹)).mul (hsin.comp hnorm)
  convert hcomp using 1
  · ext y; exact helmholtzGreen_im κ x y
  · congr 1; ring

/-- Singular $1/r$ blowup of the real part of $\mathcal{G}_\kappa$ on the diagonal:
$\mathrm{Re}\,\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) \to +\infty$ as
$\mathbf{y} \to \mathbf{x}$ with $\mathbf{y} \ne \mathbf{x}$. -/
theorem tendsto_helmholtzGreen_re_atTop_nhdsNE (κ : ℝ) (x : ℝ³) :
    Tendsto (fun y : ℝ³ ↦ (helmholtzGreen κ x y).re) (𝓝[≠] x) atTop := by
  have hcos : Tendsto (fun y : ℝ³ ↦ (4 * Real.pi)⁻¹ * Real.cos (κ * ‖x - y‖))
      (𝓝[≠] x) (𝓝 ((4 * Real.pi)⁻¹)) := by
    have hc : Continuous (fun y : ℝ³ ↦ (4 * Real.pi)⁻¹ * Real.cos (κ * ‖x - y‖)) :=
      continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_norm.comp (continuous_const.sub continuous_id))))
    simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
  have hnorm : Tendsto (fun y : ℝ³ ↦ ‖x - y‖) (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun y : ℝ³ ↦ ‖x - y‖) :=
        continuous_norm.comp (continuous_const.sub continuous_id)
      simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact norm_sub_pos_iff.mpr (Ne.symm hy)
  have hinv : Tendsto (fun y : ℝ³ ↦ ‖x - y‖⁻¹) (𝓝[≠] x) atTop := tendsto_inv_nhdsGT_zero.comp hnorm
  have hpos : 0 < (4 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  refine (Tendsto.pos_mul_atTop hpos hcos hinv).congr fun y ↦ ?_
  rw [helmholtzGreen_re]; ring

/-- Fréchet derivative of the chord distance $\mathbf{z} \mapsto \|\mathbf{x} - \mathbf{z}\|_2$ at
$\mathbf{y} \ne \mathbf{x}$. -/
theorem hasFDerivAt_norm_sub_right {x y : ℝ³} (hxy : x ≠ y) :
    HasFDerivAt (fun z : ℝ³ ↦ ‖x - z‖) (-(‖x - y‖⁻¹ • innerSL ℝ (x - y))) y := by
  have hsub : HasFDerivAt (fun z : ℝ³ ↦ x - z) (-ContinuousLinearMap.id ℝ ℝ³) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have hn := ((TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hxy)).comp y hsub)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hn.congr_fderiv ?_
  ext v; simp

/-- Directional derivative of $r(\mathbf{y}) = \|\mathbf{x} - \mathbf{y}\|_2$ along
$\mathbf{n}_{\mathbf{y}}$ at $\mathbf{y} \ne \mathbf{x}$:
$\partial r / \partial \mathbf{n}_{\mathbf{y}} =
-((\mathbf{x} - \mathbf{y}) \cdot \mathbf{n}_{\mathbf{y}}) / \|\mathbf{x} - \mathbf{y}\|_2$. -/
theorem fderiv_norm_sub_right_apply {x y : ℝ³} (hxy : x ≠ y) (ny : ℝ³) :
    fderiv ℝ (fun z : ℝ³ ↦ ‖x - z‖) y ny = -inner ℝ (x - y) ny / ‖x - y‖ := by
  rw [(hasFDerivAt_norm_sub_right hxy).fderiv]
  simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]; ring

private lemma hasDerivAt_helmholtzProfile (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ)) / (4 * (Real.pi : ℂ) * (s : ℂ)))
      ((Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))) *
        (-(r : ℂ)⁻¹ + Complex.I * (κ : ℂ))) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ)))
      (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ))) r := by
    simpa [mul_comm] using hasDerivAt_const_mul_exp_ofReal 1 (Complex.I * (κ : ℂ)) r
  have hinv : HasDerivAt (fun s : ℝ ↦ ((s : ℂ))⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasDerivAt (x := r⁻¹)).scomp r (hasDerivAt_inv hr)
  have hprod : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ)) / (4 * (Real.pi : ℂ) * (s : ℂ)))
      ((4 * (Real.pi : ℂ))⁻¹ *
        ((Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ))) * (r : ℂ)⁻¹ +
          Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ)) * -((r : ℂ) ^ 2)⁻¹)) r :=
    ((hexp.mul hinv).const_mul ((4 * (Real.pi : ℂ))⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Pi.mul_apply]; field_simp [hpiC])
  refine hprod.congr_deriv ?_
  field_simp [hrC, hpiC]; ring

/-- Fréchet derivative of $\mathbf{z} \mapsto \mathcal{G}_\kappa(\mathbf{x}, \mathbf{z})$ at
$\mathbf{y} \ne \mathbf{x}$. -/
theorem hasFDerivAt_helmholtzGreen_right (κ : ℝ) {x y : ℝ³} (hxy : x ≠ y) :
    HasFDerivAt (fun z : ℝ³ ↦ helmholtzGreen κ x z)
      ((-(‖x - y‖⁻¹ • innerSL ℝ (x - y))).smulRight
        (helmholtzGreen κ x y * (-(‖x - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)))) y := by
  have hr : ‖x - y‖ ≠ 0 := norm_sub_ne_zero_of_ne hxy
  have hg := hasDerivAt_helmholtzProfile κ hr
  rw [← helmholtzGreen_def κ x y] at hg
  have hcomp := (hg.hasFDerivAt.comp y (hasFDerivAt_norm_sub_right hxy)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ helmholtzGreen_def κ x z)
  refine hcomp.congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring

/-- Directional derivative of $\mathbf{z} \mapsto \mathcal{G}_\kappa(\mathbf{x}, \mathbf{z})$ at
$\mathbf{y} \ne \mathbf{x}$ along $\mathbf{n}_{\mathbf{y}}$ equals
`helmholtzNormalGreen κ x y ny`. -/
theorem fderiv_helmholtzGreen_right_apply (κ : ℝ) {x y : ℝ³} (hxy : x ≠ y) (ny : ℝ³) :
    fderiv ℝ (fun z : ℝ³ ↦ helmholtzGreen κ x z) y ny = helmholtzNormalGreen κ x y ny := by
  rw [(hasFDerivAt_helmholtzGreen_right κ hxy).fderiv, helmholtzNormalGreen_def]
  simp only [ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, Complex.real_smul, div_eq_mul_inv]
  push_cast; ring

/-- Directional derivative of $\mathbf{z} \mapsto \mathcal{G}_\kappa(\mathbf{z}, \mathbf{y})$ at
$\mathbf{x} \ne \mathbf{y}$ along $\mathbf{v} \in \mathbb{R}^3$. -/
theorem fderiv_helmholtzGreen_left_apply (κ : ℝ) {x y : ℝ³} (hxy : x ≠ y) (v : ℝ³) :
    fderiv ℝ (fun z : ℝ³ ↦ helmholtzGreen κ z y) x v =
      helmholtzGreen κ x y * (-(‖x - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)) *
        ((inner ℝ (x - y) v : ℂ) / (‖x - y‖ : ℂ)) := by
  have hr : ‖x - y‖ ≠ 0 := norm_sub_ne_zero_of_ne hxy
  have hsub : HasFDerivAt (fun z : ℝ³ ↦ z - y) (ContinuousLinearMap.id ℝ ℝ³) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have hnorm : HasFDerivAt (fun z : ℝ³ ↦ ‖z - y‖) (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x :=
    (((TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hxy)).comp x hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by ext w; simp)
  have hg := hasDerivAt_helmholtzProfile κ hr; rw [← helmholtzGreen_def κ x y] at hg
  have hcomp := (hg.hasFDerivAt.comp x hnorm).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ helmholtzGreen_def κ z y)
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, Complex.real_smul, div_eq_mul_inv]
  push_cast; ring

/-- Euler real-and-imaginary decomposition of the normal-derivative kernel
$\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}}(\mathbf{x}, \mathbf{y})$. -/
theorem helmholtzNormalGreen_eq_euler (κ : ℝ) (x y ny : ℝ³) :
    helmholtzNormalGreen κ x y ny =
      (4 * (Real.pi : ℂ))⁻¹ *
        (((inner ℝ (x - y) ny / ‖x - y‖ ^ 3 *
            (Real.cos (κ * ‖x - y‖) + κ * ‖x - y‖ * Real.sin (κ * ‖x - y‖)) : ℝ) : ℂ) +
          Complex.I *
            ((inner ℝ (x - y) ny / ‖x - y‖ ^ 2 *
              (Real.sin (κ * ‖x - y‖) / ‖x - y‖ - κ * Real.cos (κ * ‖x - y‖)) : ℝ) : ℂ)) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hr : ‖x - y‖ ≠ 0 := norm_sub_ne_zero_of_ne hxy
    have hrC : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [helmholtzNormalGreen_def, helmholtzGreen_eq_euler]
    set c := Real.cos (κ * ‖x - y‖); set s := Real.sin (κ * ‖x - y‖)
    push_cast; field_simp [hrC, hpiC]; ring_nf; rw [Complex.I_sq]; ring

/-- Real part of the normal-derivative kernel `helmholtzNormalGreen`. -/
theorem helmholtzNormalGreen_re (κ : ℝ) (x y ny : ℝ³) :
    (helmholtzNormalGreen κ x y ny).re =
      (4 * Real.pi)⁻¹ *
        (inner ℝ (x - y) ny / ‖x - y‖ ^ 3 *
          (Real.cos (κ * ‖x - y‖) + κ * ‖x - y‖ * Real.sin (κ * ‖x - y‖))) := by
  rw [helmholtzNormalGreen_eq_euler]
  have h4pi : (4 * (Real.pi : ℂ))⁻¹ = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4pi]; exact ofReal_mul_ofReal_add_I_re _ _ _

/-- Imaginary part of the normal-derivative kernel `helmholtzNormalGreen`. -/
theorem helmholtzNormalGreen_im (κ : ℝ) (x y ny : ℝ³) :
    (helmholtzNormalGreen κ x y ny).im =
      (4 * Real.pi)⁻¹ *
        (inner ℝ (x - y) ny / ‖x - y‖ ^ 2 *
          (Real.sin (κ * ‖x - y‖) / ‖x - y‖ - κ * Real.cos (κ * ‖x - y‖))) := by
  rw [helmholtzNormalGreen_eq_euler]
  have h4pi : (4 * Real.pi : ℂ)⁻¹ = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4pi]; exact ofReal_mul_ofReal_add_I_im _ _ _

/-! ### 3. 3D Helmholtz PDE and Outgoing Sommerfeld Radiation for the Fundamental Solution -/

private lemma laplacian_div_norm_three {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {z : ℝ³} (hz : z ≠ 0) :
    Δ (fun w : ℝ³ ↦ φ ‖w‖ / ‖w‖) z = deriv (deriv φ) ‖z‖ / ‖z‖ := by
  set r := ‖z‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hz
  have ⟨hφ_diff, hdφ⟩ := contDiff_infty_iff_deriv.mp hφ
  have hcont : ContDiffAt ℝ 2 (fun t : ℝ ↦ φ t / t) r :=
    ((hφ.contDiffAt (x := r)).of_le (m := 2) (by simp)).div contDiffAt_id hr
  have hlap := ContDiffAt.laplacian_comp_norm (E := ℝ³) hcont hz
  have hd1_at : ∀ {t : ℝ}, t ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ φ s / s) (deriv φ t * t⁻¹ - φ t * (t ^ 2)⁻¹) t := by
    intro t ht
    have h1 := (hφ_diff.differentiableAt.hasDerivAt).mul (hasDerivAt_inv ht)
    convert h1 using 1
    · ext s; exact div_eq_mul_inv (φ s) s
    · ring
  have hd1 : deriv (fun s : ℝ ↦ φ s / s) r = deriv φ r * r⁻¹ - φ r * (r ^ 2)⁻¹ := (hd1_at hr).deriv
  have heq : deriv (fun s : ℝ ↦ φ s / s) =ᶠ[𝓝 r]
      fun t : ℝ ↦ deriv φ t * t⁻¹ - φ t * (t ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht; exact (hd1_at ht).deriv
  have hd2_has : HasDerivAt (fun t : ℝ ↦ deriv φ t * t⁻¹ - φ t * (t ^ 2)⁻¹)
      ((deriv (deriv φ) r * r⁻¹ + deriv φ r * -(r ^ 2)⁻¹) -
        (deriv φ r * (r ^ 2)⁻¹ + φ r * (-(2 * r) / (r ^ 2) ^ 2))) r := by
    have ha := ((hdφ.differentiable (by simp)).differentiableAt.hasDerivAt).mul (hasDerivAt_inv hr)
    have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) r :=
      (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
    have hb := (hφ_diff.differentiableAt.hasDerivAt).mul (by simpa using hpow)
    exact ha.sub hb
  have hd2 : deriv (deriv (fun s : ℝ ↦ φ s / s)) r =
      (deriv (deriv φ) r * r⁻¹ + deriv φ r * -(r ^ 2)⁻¹) -
        (deriv φ r * (r ^ 2)⁻¹ + φ r * (-(2 * r) / (r ^ 2) ^ 2)) := by
    rw [heq.deriv_eq, hd2_has.deriv]
  rw [hlap, hd1, hd2, finrank_euclideanSpace_fin]; push_cast; field_simp [hr]; ring

private lemma deriv_deriv_cos_mul (κ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.cos (κ * t))) = fun t : ℝ ↦ -(κ ^ 2 * Real.cos (κ * t)) := by
  have hd1 : deriv (fun t : ℝ ↦ Real.cos (κ * t)) = fun t : ℝ ↦ -(κ * Real.sin (κ * t)) := by
    ext t
    have h : HasDerivAt (fun s : ℝ ↦ Real.cos (κ * s)) (-Real.sin (κ * t) * (κ * 1)) t :=
      ((Real.hasDerivAt_cos (κ * t)).comp t
        ((hasDerivAt_id t).const_mul κ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [h.deriv]; ring
  rw [hd1]; ext t
  have h : HasDerivAt (fun s : ℝ ↦ -(κ * Real.sin (κ * s)))
      (-κ * (Real.cos (κ * t) * (κ * 1))) t :=
    (((Real.hasDerivAt_sin (κ * t)).comp t
      ((hasDerivAt_id t).const_mul κ)).const_mul (-κ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [h.deriv]; ring

private lemma deriv_deriv_sin_mul (κ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.sin (κ * t))) = fun t : ℝ ↦ -(κ ^ 2 * Real.sin (κ * t)) := by
  have hd1 : deriv (fun t : ℝ ↦ Real.sin (κ * t)) = fun t : ℝ ↦ κ * Real.cos (κ * t) := by
    ext t
    have h : HasDerivAt (fun s : ℝ ↦ Real.sin (κ * s)) (Real.cos (κ * t) * (κ * 1)) t :=
      ((Real.hasDerivAt_sin (κ * t)).comp t
        ((hasDerivAt_id t).const_mul κ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [h.deriv]; ring
  rw [hd1]; ext t
  have h : HasDerivAt (fun s : ℝ ↦ κ * Real.cos (κ * s))
      (κ * (-Real.sin (κ * t) * (κ * 1))) t :=
    (((Real.hasDerivAt_cos (κ * t)).comp t
      ((hasDerivAt_id t).const_mul κ)).const_mul κ).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  rw [h.deriv]; ring

/-- The 3D Helmholtz fundamental solution $\mathbf{x} \mapsto \mathcal{G}_\kappa(\mathbf{x},
\mathbf{y})$ satisfies $\Delta u + \kappa^2 u = 0$ at every $\mathbf{x} \in \mathbb{R}^3 \setminus
\{\mathbf{y}\}$. -/
theorem isHelmholtzSolution_helmholtzGreen (κ : ℝ) (y : ℝ³) :
    IsHelmholtzSolution κ {y}ᶜ (fun x : ℝ³ ↦ helmholtzGreen κ x y) := by
  rw [isHelmholtzSolution_iff]
  intro x hx
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx)
  let gRe : ℝ³ → ℝ := fun z ↦ Real.cos (κ * ‖z‖) / ‖z‖
  let gIm : ℝ³ → ℝ := fun z ↦ Real.sin (κ * ‖z‖) / ‖z‖
  have hnorm_cd : ContDiffAt ℝ 2 (fun w : ℝ³ ↦ ‖w - y‖) x := by
    have hp := ((Real.contDiffAt_rpow_const_of_ne (n := 2) (x := ‖x - y‖ ^ 2) (p := (2 : ℝ)⁻¹)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hxy))).comp (x - y)
      ((contDiff_norm_sq (n := 2) ℝ).contDiffAt)).comp x (contDiffAt_id.sub contDiffAt_const)
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp; rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul (norm_nonneg (z - y))]; norm_num
  have hRe_cd : ContDiffAt ℝ 2 (fun w : ℝ³ ↦ gRe (w - y)) x := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.cos (κ * t) / t) ‖x - y‖ :=
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt).div
        contDiffAt_id (norm_ne_zero_iff.mpr hxy)
    exact h1.comp x hnorm_cd
  have hIm_cd : ContDiffAt ℝ 2 (fun w : ℝ³ ↦ gIm (w - y)) x := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.sin (κ * t) / t) ‖x - y‖ :=
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt).div
        contDiffAt_id (norm_ne_zero_iff.mpr hxy)
    exact h1.comp x hnorm_cd
  have hlapRe : Δ (fun w : ℝ³ ↦ gRe (w - y)) x = -(κ ^ 2 * gRe (x - y)) := by
    have htr := congr_fun (TauCeti.laplacian_comp_add_right gRe (-y)) x
    simp only [sub_eq_add_neg] at htr ⊢
    rw [htr]; dsimp only [gRe]
    rw [laplacian_div_norm_three (φ := fun t : ℝ ↦ Real.cos (κ * t))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      (by simpa [sub_eq_add_neg] using hxy), deriv_deriv_cos_mul]
    ring
  have hlapIm : Δ (fun w : ℝ³ ↦ gIm (w - y)) x = -(κ ^ 2 * gIm (x - y)) := by
    have htr := congr_fun (TauCeti.laplacian_comp_add_right gIm (-y)) x
    simp only [sub_eq_add_neg] at htr ⊢
    rw [htr]; dsimp only [gIm]
    rw [laplacian_div_norm_three (φ := fun t : ℝ ↦ Real.sin (κ * t))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      (by simpa [sub_eq_add_neg] using hxy), deriv_deriv_sin_mul]
    ring
  have hfun : (fun w : ℝ³ ↦ helmholtzGreen κ w y) =
      (4 * (Real.pi : ℂ))⁻¹ •
        ((Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gRe (w - y)) +
          Complex.I • (Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gIm (w - y))) := by
    ext w; rw [helmholtzGreen_eq_euler]; simp [gRe, gIm, smul_eq_mul]
  have hcRe : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gRe (w - y)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hRe_cd
  have hcIm : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gIm (w - y)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hIm_cd
  have hcImI : ContDiffAt ℝ 2 (Complex.I • (Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gIm (w - y))) x :=
    hcIm.const_smul Complex.I
  have hcSum : ContDiffAt ℝ 2
      ((Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gRe (w - y)) +
        Complex.I • (Complex.ofRealCLM ∘ fun w : ℝ³ ↦ gIm (w - y))) x :=
    hcRe.add hcImI
  rw [hfun, InnerProductSpace.laplacian_smul _ hcSum,
    ContDiffAt.laplacian_add hcRe hcImI,
    InnerProductSpace.laplacian_smul _ hcIm,
    ContDiffAt.laplacian_CLM_comp_left hRe_cd,
    ContDiffAt.laplacian_CLM_comp_left hIm_cd]
  dsimp [Function.comp, Pi.add_apply, Pi.smul_apply]
  rw [hlapRe, hlapIm, helmholtzGreen_eq_euler]
  dsimp only [gRe, gIm, smul_eq_mul]; push_cast; ring

/-- The 3D Helmholtz fundamental solution $\mathbf{x} \mapsto \mathcal{G}_\kappa(\mathbf{x},
\mathbf{y})$ satisfies the outgoing Sommerfeld radiation condition along `Filter.cocompact ℝ³` for
every wavenumber $\kappa \in \mathbb{R}$ and source point $\mathbf{y} \in \mathbb{R}^3$. -/
theorem satisfiesSommerfeld_helmholtzGreen (κ : ℝ) (y : ℝ³) :
    SatisfiesSommerfeld κ (fun x : ℝ³ ↦ helmholtzGreen κ x y) := by
  rw [satisfiesSommerfeld_iff]
  let u : ℝ³ → ℂ := fun x ↦ helmholtzGreen κ x y
  have hnorm_top : Tendsto (fun x : ℝ³ ↦ ‖x‖) (cocompact ℝ³) atTop :=
    tendsto_norm_cocompact_atTop
  have hev : ∀ᶠ x : ℝ³ in cocompact ℝ³, 2 * ‖y‖ + 1 ≤ ‖x‖ :=
    hnorm_top.eventually_ge_atTop (2 * ‖y‖ + 1)
  have hbound : ∀ᶠ x : ℝ³ in cocompact ℝ³,
      ‖x‖ * ‖radialDeriv u x - Complex.I * (κ : ℂ) * u x‖ ≤
        ((1 + 2 * |κ| * ‖y‖) / Real.pi) * ‖x‖⁻¹ := by
    filter_upwards [hev] with x hx
    have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg y]
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    have hr_half : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      linarith
    have hr_pos : 0 < ‖x - y‖ := by linarith
    have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp hr_pos.ne')
    rw [radialDeriv_apply, fderiv_helmholtzGreen_left_apply κ hxy]
    set r := ‖x - y‖
    set e := ‖x‖⁻¹ • x
    set α := inner ℝ (x - y) e
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
    have hα_abs : |α| ≤ r := by
      calc |inner ℝ (x - y) e| ≤ ‖x - y‖ * ‖e‖ := abs_real_inner_le_norm (x - y) e
        _ = r := by rw [he_norm, mul_one]
    have hα_sub : |α - r| ≤ 2 * ‖y‖ := by
      have hxe : inner ℝ x e = ‖x‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hx_pos.ne']
      have hα_eq : α - r = (‖x‖ - ‖x - y‖) - inner ℝ y e := by
        simp only [α, inner_sub_left, hxe, r]; ring
      rw [hα_eq]
      calc |(‖x‖ - ‖x - y‖) - inner ℝ y e|
          ≤ |‖x‖ - ‖x - y‖| + |inner ℝ y e| := abs_sub _ _
        _ ≤ ‖x - (x - y)‖ + ‖y‖ * ‖e‖ :=
            add_le_add (abs_norm_sub_norm_le x (x - y)) (abs_real_inner_le_norm y e)
        _ = 2 * ‖y‖ := by rw [sub_sub_cancel, he_norm, mul_one, two_mul]
    have hdiff : u x * (-(r : ℂ)⁻¹ + Complex.I * (κ : ℂ)) * ((α : ℂ) / (r : ℂ)) -
        Complex.I * (κ : ℂ) * u x =
        u x * (-((α / r ^ 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (((α - r) / r : ℝ) : ℂ)) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hrC]; ring
    rw [hdiff, norm_mul]
    have hu_norm : ‖u x‖ = (4 * Real.pi * r)⁻¹ := by
      rw [show u x = helmholtzGreen κ x y from rfl, helmholtzGreen_def, norm_div]
      have hexp1 : ‖Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ))‖ = 1 := by
        have harg : Complex.I * (κ : ℂ) * (r : ℂ) = Complex.I * ((κ * r : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg]; exact Complex.norm_exp_I_mul_ofReal (κ * r)
      have hden : ‖(4 * (Real.pi : ℂ) * (r : ℂ))‖ = 4 * Real.pi * r := by
        rw [show (4 * (Real.pi : ℂ) * (r : ℂ)) = ((4 * Real.pi * r : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hexp1, hden, one_div]
    have hinner_norm :
        ‖-((α / r ^ 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (((α - r) / r : ℝ) : ℂ)‖ ≤
          (1 + 2 * |κ| * ‖y‖) / r := by
      calc ‖-((α / r ^ 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (((α - r) / r : ℝ) : ℂ)‖
          ≤ ‖-((α / r ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * (κ : ℂ) * (((α - r) / r : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ = |α| / r ^ 2 + |κ| * (|α - r| / r) := by
            simp only [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
              one_mul]
            rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg r), abs_of_pos hr_pos]
        _ ≤ r / r ^ 2 + |κ| * (2 * ‖y‖ / r) := by gcongr
        _ = (1 + 2 * |κ| * ‖y‖) / r := by field_simp [hr_pos.ne']
    rw [hu_norm]
    have hxr : ‖x‖ * (4 * Real.pi * r)⁻¹ ≤ (2 * Real.pi)⁻¹ := by
      rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity), inv_div]
      calc 2 * Real.pi = 4 * Real.pi * (‖x‖ / 2) / ‖x‖ := by field_simp [hx_pos.ne']; ring
        _ ≤ 4 * Real.pi * r / ‖x‖ := by gcongr
    have hrinv : r⁻¹ ≤ 2 * ‖x‖⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hr_pos]
      calc (1 : ℝ) = 2 * ‖x‖⁻¹ * (‖x‖ / 2) := by field_simp [hx_pos.ne']
        _ ≤ 2 * ‖x‖⁻¹ * r := by gcongr
    calc ‖x‖ * ((4 * Real.pi * r)⁻¹ *
          ‖-((α / r ^ 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (((α - r) / r : ℝ) : ℂ)‖)
        = (‖x‖ * (4 * Real.pi * r)⁻¹) *
            ‖-((α / r ^ 2 : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (((α - r) / r : ℝ) : ℂ)‖ := by ring
      _ ≤ (2 * Real.pi)⁻¹ * ((1 + 2 * |κ| * ‖y‖) / r) := by gcongr
      _ = ((1 + 2 * |κ| * ‖y‖) / (2 * Real.pi)) * r⁻¹ := by ring
      _ ≤ ((1 + 2 * |κ| * ‖y‖) / (2 * Real.pi)) * (2 * ‖x‖⁻¹) := by gcongr
      _ = ((1 + 2 * |κ| * ‖y‖) / Real.pi) * ‖x‖⁻¹ := by field_simp [Real.pi_ne_zero]
  have hlim0 : Tendsto (fun x : ℝ³ ↦ ((1 + 2 * |κ| * ‖y‖) / Real.pi) * ‖x‖⁻¹)
      (cocompact ℝ³) (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := (1 + 2 * |κ| * ‖y‖) / Real.pi)).mul
      (tendsto_inv_atTop_zero.comp hnorm_top)
    rw [mul_zero] at hm
    exact hm.congr fun _ ↦ rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ ↦ by positivity) hbound

/-! ### 4. Conventional Boundary Integral Equations and Far-Field Pattern -/

/-- Operator reformulation of the direct Dirichlet CBIE: the boundary integral equation for the
unknown normal flux $\phi$ given Dirichlet datum $u_{\mathrm{D}}$ is equivalent to
$V_\kappa \phi(\mathbf{x}) = c(\mathbf{x}) u_{\mathrm{D}}(\mathbf{x}) +
K_\kappa u_{\mathrm{D}}(\mathbf{x})$. -/
theorem dirichletCBIE_iff_singleLayerOp (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (uD φ : ℝ³ → ℂ)
    (x : ℝ³) :
    (∫ y in Γ, helmholtzGreen κ x y * φ y ∂μHE[2]) =
        geomCoeff Γ n x * uD x +
          ∫ y in Γ, helmholtzNormalGreen κ x y (n y) * uD y ∂μHE[2] ↔
      singleLayerOp κ Γ φ x = geomCoeff Γ n x * uD x + doubleLayerOp κ Γ n uD x := by
  simp [singleLayerOp_apply, doubleLayerOp_apply]

/-- Operator reformulation of the direct Neumann CBIE: the boundary integral equation for the
unknown boundary potential $\phi$ given Neumann datum $u_{\mathrm{N}}$ is equivalent to
$(c(\mathbf{x}) I + K_\kappa) \phi(\mathbf{x}) = V_\kappa u_{\mathrm{N}}(\mathbf{x})$. -/
theorem neumannCBIE_iff_doubleLayerOp (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (uN φ : ℝ³ → ℂ)
    (x : ℝ³) :
    (∫ y in Γ, helmholtzNormalGreen κ x y (n y) * φ y ∂μHE[2]) + geomCoeff Γ n x * φ x =
        ∫ y in Γ, helmholtzGreen κ x y * uN y ∂μHE[2] ↔
      geomCoeff Γ n x * φ x + doubleLayerOp κ Γ n φ x = singleLayerOp κ Γ uN x := by
  rw [singleLayerOp_apply, doubleLayerOp_apply, add_comm]

/-- Equivalence between the direct CBIE $V_\kappa (\partial_{\mathbf{n}} u)(\mathbf{x}) =
c(\mathbf{x}) u(\mathbf{x}) + K_\kappa u(\mathbf{x})$ and the interior Green representation
identity `repPotential 1 κ Γ n u dudn x = geomCoeff Γ n x * u x`. -/
theorem directCBIE_iff_repPotential (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (u dudn : ℝ³ → ℂ)
    (x : ℝ³) :
    singleLayerOp κ Γ dudn x = geomCoeff Γ n x * u x + doubleLayerOp κ Γ n u x ↔
      repPotential 1 κ Γ n u dudn x = geomCoeff Γ n x * u x := by
  rw [repPotential_def]; simp [sub_eq_iff_eq_add]

/-- The single-layer operator maps the identically zero density to zero. -/
theorem singleLayerOp_zero (κ : ℝ) (Γ : Set ℝ³) (x : ℝ³) :
    singleLayerOp κ Γ 0 x = 0 := by simp [singleLayerOp_apply]

/-- If a boundary density vanishes everywhere on $\Gamma$, its single-layer potential vanishes. -/
theorem singleLayerOp_eq_zero_of_eqOn_zero (κ : ℝ) {Γ : Set ℝ³} {φ : ℝ³ → ℂ}
    (hφ : EqOn φ 0 Γ) (x : ℝ³) :
    singleLayerOp κ Γ φ x = 0 := by
  rw [singleLayerOp_apply]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hφ hy]

/-- Additivity of the single-layer operator for densities whose kernel products are integrable on
$\Gamma$ with respect to `μHE[2]`. -/
theorem singleLayerOp_add (κ : ℝ) {Γ : Set ℝ³} {φ ψ : ℝ³ → ℂ} {x : ℝ³}
    (hφ : IntegrableOn (fun y : ℝ³ ↦ helmholtzGreen κ x y * φ y) Γ μHE[2])
    (hψ : IntegrableOn (fun y : ℝ³ ↦ helmholtzGreen κ x y * ψ y) Γ μHE[2]) :
    singleLayerOp κ Γ (φ + ψ) x = singleLayerOp κ Γ φ x + singleLayerOp κ Γ ψ x := by
  simp only [singleLayerOp_apply, Pi.add_apply, mul_add]; exact integral_add hφ hψ

/-- The double-layer operator maps the identically zero density to zero. -/
theorem doubleLayerOp_zero (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (x : ℝ³) :
    doubleLayerOp κ Γ n 0 x = 0 := by simp [doubleLayerOp_apply]

/-- Additivity of the double-layer operator for densities whose normal-kernel products are
integrable on $\Gamma$ with respect to `μHE[2]`. -/
theorem doubleLayerOp_add (κ : ℝ) {Γ : Set ℝ³} {n : ℝ³ → ℝ³} {φ ψ : ℝ³ → ℂ} {x : ℝ³}
    (hφ : IntegrableOn (fun y : ℝ³ ↦ helmholtzNormalGreen κ x y (n y) * φ y) Γ μHE[2])
    (hψ : IntegrableOn (fun y : ℝ³ ↦ helmholtzNormalGreen κ x y (n y) * ψ y) Γ μHE[2]) :
    doubleLayerOp κ Γ n (φ + ψ) x = doubleLayerOp κ Γ n φ x + doubleLayerOp κ Γ n ψ x := by
  simp only [doubleLayerOp_apply, Pi.add_apply, mul_add]; exact integral_add hφ hψ

private lemma tendsto_norm_smul_sub_div_self {w : ℝ³} (hw : ‖w‖ = 1) (y : ℝ³) :
    Tendsto (fun r : ℝ ↦ ‖r • w - y‖ / r) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ ‖w - r⁻¹ • y‖) atTop (𝓝 1) := by
    have hsmul := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y; rw [zero_smul] at hsmul
    have hsub := (tendsto_const_nhds (x := w)).sub hsmul; rw [sub_zero] at hsub
    have hn := (continuous_norm.tendsto w).comp hsub; rw [hw] at hn
    exact hn.congr fun _ ↦ rfl
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hsub : r • w - y = r • (w - r⁻¹ • y) := by rw [smul_sub, smul_inv_smul₀ hr.ne' y]
  rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ hr.ne']

private lemma tendsto_norm_smul_sub_sub_self {w : ℝ³} (hw : ‖w‖ = 1) (y : ℝ³) :
    Tendsto (fun r : ℝ ↦ ‖r • w - y‖ - r) atTop (𝓝 (-inner ℝ w y)) := by
  have hnum : Tendsto (fun r : ℝ ↦ -2 * inner ℝ w y + ‖y‖ ^ 2 * r⁻¹) atTop
      (𝓝 (-2 * inner ℝ w y)) := by
    have hmul := (tendsto_const_nhds (x := ‖y‖ ^ 2)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at hmul
    have hadd := (tendsto_const_nhds (x := -2 * inner ℝ w y)).add hmul
    rw [add_zero] at hadd; exact hadd
  have hden : Tendsto (fun r : ℝ ↦ ‖r • w - y‖ / r + 1) atTop (𝓝 2) := by
    convert (tendsto_norm_smul_sub_div_self hw y).add (tendsto_const_nhds (x := (1 : ℝ))) using 2
    norm_num
  have hquot : Tendsto (fun r : ℝ ↦ (-2 * inner ℝ w y + ‖y‖ ^ 2 * r⁻¹) /
      (‖r • w - y‖ / r + 1)) atTop (𝓝 (-inner ℝ w y)) := by
    convert hnum.div hden two_ne_zero using 2; ring
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hsq : ‖r • w - y‖ ^ 2 - r ^ 2 = -2 * r * inner ℝ w y + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hw, mul_one, Real.norm_of_nonneg hr.le, real_inner_smul_left]
    ring
  have hdiff : (‖r • w - y‖ - r) * (‖r • w - y‖ + r) = ‖r • w - y‖ ^ 2 - r ^ 2 := by ring
  have hden_pos : 0 < ‖r • w - y‖ / r + 1 := by positivity
  rw [div_eq_iff hden_pos.ne']
  have hmul : (‖r • w - y‖ - r) * (‖r • w - y‖ / r + 1) =
      ((‖r • w - y‖ - r) * (‖r • w - y‖ + r)) * r⁻¹ := by field_simp [hr.ne']
  rw [hmul, hdiff, hsq]; field_simp [hr.ne']

/-- Pointwise far-field asymptotic of the 3D Helmholtz fundamental solution along a unit
direction $\mathbf{w} \in S^2$: as $r \to \infty$,
$r e^{-i\kappa r} \mathcal{G}_\kappa(r\mathbf{w}, \mathbf{y}) \to
(4\pi)^{-1} e^{-i\kappa (\mathbf{w} \cdot \mathbf{y})}$. -/
theorem tendsto_farField_helmholtzGreen (κ : ℝ) {w : ℝ³} (hw : ‖w‖ = 1) (y : ℝ³) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
        helmholtzGreen κ (r • w) y) atTop
      (𝓝 ((4 * (Real.pi : ℂ))⁻¹ * Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)))) := by
  have hquot : Tendsto (fun r : ℝ ↦ ((r / ‖r • w - y‖ : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 := (tendsto_inv₀ (one_ne_zero (α := ℝ))).comp (tendsto_norm_smul_sub_div_self hw y)
    rw [inv_one] at h1
    have h2 : Tendsto (fun r : ℝ ↦ r / ‖r • w - y‖) atTop (𝓝 1) :=
      h1.congr fun r ↦ inv_div ‖r • w - y‖ r
    have h3 := (Complex.continuous_ofReal.tendsto 1).comp h2
    rw [Complex.ofReal_one] at h3; exact h3.congr fun _ ↦ rfl
  have hphase : Tendsto
      (fun r : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * ((‖r • w - y‖ - r : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)))) := by
    have hc : Continuous (fun s : ℝ ↦ Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have h1 := (hc.tendsto (-inner ℝ w y)).comp (tendsto_norm_smul_sub_sub_self hw y)
    have hlim : Complex.exp (Complex.I * (κ : ℂ) * ((-inner ℝ w y : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)) := by congr 1; push_cast; ring
    rw [hlim] at h1; exact h1.congr fun _ ↦ rfl
  have hprod := ((tendsto_const_nhds (x := (4 * (Real.pi : ℂ))⁻¹)).mul hquot).mul hphase
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 ‖y‖)] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 ‖y‖) hr
  have hry : ‖y‖ < r := lt_of_le_of_lt (le_max_right 0 ‖y‖) hr
  have hd_pos : 0 < ‖r • w - y‖ := by
    have htri : ‖r • w‖ - ‖y‖ ≤ ‖r • w - y‖ := norm_sub_norm_le (r • w) y
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr0.le] at htri; linarith
  have hdC : (‖r • w - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [helmholtzGreen_def]
  have hexp : Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
      Complex.exp (Complex.I * (κ : ℂ) * (‖r • w - y‖ : ℂ)) =
      Complex.exp (Complex.I * (κ : ℂ) * ((‖r • w - y‖ : ℂ) - (r : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  push_cast
  calc (4 * (Real.pi : ℂ))⁻¹ * ((r : ℂ) / (‖r • w - y‖ : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * ((‖r • w - y‖ : ℂ) - (r : ℂ)))
      = (4 * (Real.pi : ℂ))⁻¹ * ((r : ℂ) / (‖r • w - y‖ : ℂ)) *
          (Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
            Complex.exp (Complex.I * (κ : ℂ) * (‖r • w - y‖ : ℂ))) := by rw [← hexp]
    _ = (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
          (Complex.exp (Complex.I * (κ : ℂ) * (‖r • w - y‖ : ℂ)) /
            (4 * (Real.pi : ℂ) * (‖r • w - y‖ : ℂ))) := by field_simp [hdC, hpiC]

/-- Pointwise far-field asymptotic of the normal-derivative kernel along a unit direction
$\mathbf{w} \in S^2$: as $r \to \infty$,
$r e^{-i\kappa r} (\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}})(r\mathbf{w},
\mathbf{y}) \to -(4\pi)^{-1} i\kappa (\mathbf{w} \cdot \mathbf{n}_{\mathbf{y}})
e^{-i\kappa (\mathbf{w} \cdot \mathbf{y})}$. -/
theorem tendsto_farField_helmholtzNormalGreen (κ : ℝ) {w : ℝ³} (hw : ‖w‖ = 1) (y ny : ℝ³) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
        helmholtzNormalGreen κ (r • w) y ny) atTop
      (𝓝 (-(4 * (Real.pi : ℂ))⁻¹ * Complex.I * (κ : ℂ) * (inner ℝ w ny : ℂ) *
        Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)))) := by
  have h1 := tendsto_farField_helmholtzGreen κ hw y
  have hnorm_top : Tendsto (fun r : ℝ ↦ ‖r • w - y‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-‖y‖) tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have htri : ‖r • w‖ - ‖y‖ ≤ ‖r • w - y‖ := norm_sub_norm_le (r • w) y
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr] at htri; dsimp only [id]; linarith
  have h2 : Tendsto (fun r : ℝ ↦ -(‖r • w - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)) atTop
      (𝓝 (Complex.I * (κ : ℂ))) := by
    have hinvR := tendsto_inv_atTop_zero.comp hnorm_top
    have hinvC := (Complex.continuous_ofReal.tendsto 0).comp hinvR
    rw [Complex.ofReal_zero] at hinvC
    have hinv : Tendsto (fun r : ℝ ↦ (‖r • w - y‖ : ℂ)⁻¹) atTop (𝓝 0) :=
      hinvC.congr fun r ↦ Complex.ofReal_inv ‖r • w - y‖
    have hadd := hinv.neg.add (tendsto_const_nhds (x := Complex.I * (κ : ℂ)))
    rw [neg_zero, zero_add] at hadd; exact hadd
  have h3_real : Tendsto (fun r : ℝ ↦ -inner ℝ (r • w - y) ny / ‖r • w - y‖) atTop
      (𝓝 (-inner ℝ w ny)) := by
    have hnum : Tendsto (fun r : ℝ ↦ -inner ℝ (w - r⁻¹ • y) ny) atTop (𝓝 (-inner ℝ w ny)) := by
      have hsmul := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y
      rw [zero_smul] at hsmul
      have hsub := (tendsto_const_nhds (x := w)).sub hsmul
      rw [sub_zero] at hsub
      have hc : Continuous (fun z : ℝ³ ↦ -inner ℝ z ny) :=
        (continuous_id.inner continuous_const).neg
      exact ((hc.tendsto w).comp hsub).congr fun _ ↦ rfl
    have hquot := hnum.div (tendsto_norm_smul_sub_div_self hw y) one_ne_zero
    rw [div_one] at hquot; refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [Pi.div_apply]
    have hsub : r • w - y = r • (w - r⁻¹ • y) := by rw [smul_sub, smul_inv_smul₀ hr.ne' y]
    rw [hsub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le]; field_simp [hr.ne']
  have h3 : Tendsto (fun r : ℝ ↦ -(inner ℝ (r • w - y) ny : ℂ) / (‖r • w - y‖ : ℂ)) atTop
      (𝓝 (-(inner ℝ w ny : ℂ))) := by
    have hc := (Complex.continuous_ofReal.tendsto (-inner ℝ w ny)).comp h3_real
    rw [Complex.ofReal_neg] at hc; refine hc.congr fun r ↦ ?_
    dsimp only [Function.comp_apply]; push_cast; ring
  have hprod := (h1.mul h2).mul h3
  have hprod' : Tendsto
      (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
        helmholtzNormalGreen κ (r • w) y ny) atTop
      (𝓝 (((4 * (Real.pi : ℂ))⁻¹ * Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ))) *
        (Complex.I * (κ : ℂ)) * (-(inner ℝ w ny : ℂ)))) :=
    hprod.congr fun r ↦ by rw [helmholtzNormalGreen_def]; ring
  convert hprod' using 2; ring

/-- Surface-integral far-field theorem: on any measurable bounded surface $\Gamma \subset
\mathbb{R}^3$ with measurable bounded normal field $\mathbf{n}$ and `μHE[2]`-integrable Cauchy
data $u, \partial_{\mathbf{n}} u$, the exterior asymptotic limit of `repPotential 1` along any
unit direction $\mathbf{w} \in S^2$ equals `farFieldPattern κ Γ n u dudn w`. -/
theorem tendsto_farField_repPotential (κ : ℝ) {Γ : Set ℝ³} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : Bornology.IsBounded Γ) {n : ℝ³ → ℝ³}
    (hn_meas : AEStronglyMeasurable n (μHE[2].restrict Γ))
    (hn_bdd : Bornology.IsBounded (n '' Γ)) {u dudn : ℝ³ → ℂ}
    (hu : IntegrableOn u Γ μHE[2]) (hdudn : IntegrableOn dudn Γ μHE[2]) {w : ℝ³}
    (hw : ‖w‖ = 1) :
    Tendsto
      (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
        repPotential 1 κ Γ n u dudn (r • w))
      atTop
      (𝓝 (farFieldPattern κ Γ n u dudn w)) := by
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ³)).mp hΓ_bdd
  let R₀ : ℝ := max R₁ 1
  have hR₀ : ∀ y ∈ Γ, ‖y‖ ≤ R₀ := fun y hy ↦ by
    have hy1 : ‖y‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hy
    exact le_trans hy1 (le_max_left R₁ 1)
  obtain ⟨M₁, hM₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ³)).mp hn_bdd
  let M : ℝ := max M₁ 1
  have hM : ∀ z ∈ n '' Γ, ‖z‖ ≤ M := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ M₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hM₁ hz
    exact le_trans hz1 (le_max_left M₁ 1)
  let μ := μHE[2].restrict Γ
  let F₁ : ℝ → ℝ³ → ℂ := fun r y ↦
    ((r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
      helmholtzGreen κ (r • w) y) * dudn y
  let f₁ : ℝ³ → ℂ := fun y ↦
    (4 * (Real.pi : ℂ))⁻¹ * Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)) * dudn y
  let F₂ : ℝ → ℝ³ → ℂ := fun r y ↦
    ((r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
      helmholtzNormalGreen κ (r • w) y (n y)) * u y
  let f₂ : ℝ³ → ℂ := fun y ↦
    (-(4 * (Real.pi : ℂ))⁻¹ * Complex.I * (κ : ℂ) * (inner ℝ w (n y) : ℂ) *
      Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ))) * u y
  have hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun y : ℝ³ ↦ helmholtzGreen κ (r • w) y) μ := by
    intro r
    have hm : Measurable (fun y : ℝ³ ↦ helmholtzGreen κ (r • w) y) := by
      simp only [helmholtzGreen_def]; fun_prop
    exact hm.aestronglyMeasurable
  have hk_meas : ∀ r : ℝ,
      AEStronglyMeasurable (fun y : ℝ³ ↦ helmholtzNormalGreen κ (r • w) y (n y)) μ := by
    intro r
    have hnorm_m : AEStronglyMeasurable (fun y : ℝ³ ↦ (‖r • w - y‖ : ℂ)) μ :=
      (Complex.continuous_ofReal.comp
        (continuous_norm.comp (continuous_const.sub continuous_id))).measurable.aestronglyMeasurable
    have hinner_m : AEStronglyMeasurable (fun y : ℝ³ ↦ (inner ℝ (r • w - y) (n y) : ℂ)) μ := by
      have hsub_m : AEStronglyMeasurable (fun y : ℝ³ ↦ r • w - y) μ :=
        (continuous_const.sub continuous_id).measurable.aestronglyMeasurable
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hsub_m.inner hn_meas)
    have hfac1 : AEStronglyMeasurable
        (fun y : ℝ³ ↦ -(‖r • w - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)) μ :=
      hnorm_m.inv₀.neg.add aestronglyMeasurable_const
    have hfac2 : AEStronglyMeasurable
        (fun y : ℝ³ ↦ -(inner ℝ (r • w - y) (n y) : ℂ) / (‖r • w - y‖ : ℂ)) μ :=
      (hinner_m.neg.mul hnorm_m.inv₀).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    exact (((hg_meas r).mul hfac1).mul hfac2).congr
      (Eventually.of_forall fun y ↦ (helmholtzNormalGreen_def κ (r • w) y (n y)).symm)
  have hker1_le : ∀ {r : ℝ} {y : ℝ³}, max (2 * R₀) 2 ≤ r → y ∈ Γ →
      ‖(r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
        helmholtzGreen κ (r • w) y‖ ≤ (2 * Real.pi)⁻¹ := by
    intro r y hr hy
    have hr2R : 2 * R₀ ≤ r := le_trans (le_max_left _ _) hr
    have hr_pos : 0 < r := lt_of_lt_of_le two_pos (le_trans (le_max_right _ _) hr)
    have hyR : ‖y‖ ≤ R₀ := hR₀ y hy
    have hd_half : r / 2 ≤ ‖r • w - y‖ := by
      have htri : ‖r • w‖ - ‖y‖ ≤ ‖r • w - y‖ := norm_sub_norm_le (r • w) y
      rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr_pos.le] at htri
      linarith
    have hd_pos : 0 < ‖r • w - y‖ := by linarith
    have hexp_n : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 :=
      Complex.norm_exp_I_mul_ofReal
    rw [helmholtzGreen_def, norm_mul, norm_mul, norm_div]
    have hn1 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hn2 : ‖Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ))‖ = 1 := by
      rw [show -Complex.I * (κ : ℂ) * (r : ℂ) = Complex.I * ((-κ * r : ℝ) : ℂ) by push_cast; ring]
      exact hexp_n _
    have hn3 : ‖Complex.exp (Complex.I * (κ : ℂ) * (‖r • w - y‖ : ℂ))‖ = 1 := by
      rw [show Complex.I * (κ : ℂ) * (‖r • w - y‖ : ℂ) =
        Complex.I * ((κ * ‖r • w - y‖ : ℝ) : ℂ) by push_cast; ring]
      exact hexp_n _
    have hn4 : ‖(4 * (Real.pi : ℂ) * (‖r • w - y‖ : ℂ))‖ = 4 * Real.pi * ‖r • w - y‖ := by
      rw [show (4 * (Real.pi : ℂ) * (‖r • w - y‖ : ℂ)) =
        ((4 * Real.pi * ‖r • w - y‖ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn1, hn2, hn3, hn4, mul_one, one_div]
    rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity), inv_div]
    calc 2 * Real.pi = 4 * Real.pi * (r / 2) / r := by field_simp [hr_pos.ne']; ring
      _ ≤ 4 * Real.pi * ‖r • w - y‖ / r := by gcongr
  have hlim1 : Tendsto (fun r : ℝ ↦ ∫ y, F₁ r y ∂μ) atTop (𝓝 (∫ y, f₁ y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (2 * Real.pi)⁻¹ * ‖dudn y‖) ?_ ?_ (hdudn.norm.const_mul _) ?_
    · exact Eventually.of_forall fun r ↦
        ((aestronglyMeasurable_const.mul (hg_meas r)).mul hdudn.aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (max (2 * R₀) 2)] with r hr
      refine ae_restrict_of_forall_mem hΓ_meas fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hker1_le hr hy) (norm_nonneg _)
    · exact ae_restrict_of_forall_mem hΓ_meas fun y _ ↦
        (tendsto_farField_helmholtzGreen κ hw y).mul_const (dudn y)
  have hlim2 : Tendsto (fun r : ℝ ↦ ∫ y, F₂ r y ∂μ) atTop (𝓝 (∫ y, f₂ y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ((2 * Real.pi)⁻¹ * (1 + |κ|) * M) * ‖u y‖) ?_ ?_ (hu.norm.const_mul _) ?_
    · exact Eventually.of_forall fun r ↦
        ((aestronglyMeasurable_const.mul (hk_meas r)).mul hu.aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (max (2 * R₀) 2)] with r hr
      refine ae_restrict_of_forall_mem hΓ_meas fun y hy ↦ ?_
      have hr2 : 2 ≤ r := le_trans (le_max_right _ _) hr
      have hr2R : 2 * R₀ ≤ r := le_trans (le_max_left _ _) hr
      have hyR : ‖y‖ ≤ R₀ := hR₀ y hy
      have hd_one : 1 ≤ ‖r • w - y‖ := by
        have htri : ‖r • w‖ - ‖y‖ ≤ ‖r • w - y‖ := norm_sub_norm_le (r • w) y
        rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)] at htri
        linarith
      have hd_pos : 0 < ‖r • w - y‖ := by linarith
      have hnM : ‖n y‖ ≤ M := hM (n y) ⟨y, hy, rfl⟩
      have hf2 : ‖-(‖r • w - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)‖ ≤ 1 + |κ| := by
        calc ‖-(‖r • w - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)‖
            ≤ ‖-(‖r • w - y‖ : ℂ)⁻¹‖ + ‖Complex.I * (κ : ℂ)‖ := norm_add_le _ _
          _ = ‖r • w - y‖⁻¹ + |κ| := by simp
          _ ≤ 1 + |κ| := add_le_add_left (inv_le_one_of_one_le₀ hd_one) |κ|
      have hf3 : ‖-(inner ℝ (r • w - y) (n y) : ℂ) / (‖r • w - y‖ : ℂ)‖ ≤ M := by
        rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg hd_pos.le, div_le_iff₀ hd_pos]
        calc |inner ℝ (r • w - y) (n y)| ≤ ‖r • w - y‖ * ‖n y‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖r • w - y‖ * M := by gcongr
          _ = M * ‖r • w - y‖ := mul_comm _ _
      have hprod_eq : F₂ r y =
          (((r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
              helmholtzGreen κ (r • w) y) *
            (-(‖r • w - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)) *
            (-(inner ℝ (r • w - y) (n y) : ℂ) / (‖r • w - y‖ : ℂ))) * u y := by
        simp only [F₂, helmholtzNormalGreen_def]; ring
      rw [hprod_eq, norm_mul, norm_mul, norm_mul]
      have h123 : ‖(r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
            helmholtzGreen κ (r • w) y‖ *
          ‖-(‖r • w - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)‖ *
          ‖-(inner ℝ (r • w - y) (n y) : ℂ) / (‖r • w - y‖ : ℂ)‖ ≤
          (2 * Real.pi)⁻¹ * (1 + |κ|) * M := by
        gcongr; exact hker1_le hr hy
      exact mul_le_mul_of_nonneg_right h123 (norm_nonneg _)
    · exact ae_restrict_of_forall_mem hΓ_meas fun y _ ↦
        (tendsto_farField_helmholtzNormalGreen κ hw y (n y)).mul_const (u y)
  have hexp_wy : ∀ y : ℝ³, ‖Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ))‖ = 1 := by
    intro y
    rw [show -Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ) =
      Complex.I * ((-κ * inner ℝ w y : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hc4 : ‖(4 * (Real.pi : ℂ))⁻¹‖ = (4 * Real.pi)⁻¹ := by
    rw [norm_inv, show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp_m : AEStronglyMeasurable
      (fun y : ℝ³ ↦ Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ))) μ :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).measurable.aestronglyMeasurable
  have hf1_int : Integrable f₁ μ := by
    refine (hdudn.norm.const_mul (4 * Real.pi)⁻¹).mono'
      ((aestronglyMeasurable_const.mul hexp_m).mul hdudn.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y ↦ ?_
    simp only [f₁, norm_mul, hc4, hexp_wy y, mul_one]; rfl
  have hf2_int : Integrable f₂ μ := by
    have hin_m : AEStronglyMeasurable (fun y : ℝ³ ↦ (inner ℝ w (n y) : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const (b := w)).inner hn_meas)
    refine (hu.norm.const_mul ((4 * Real.pi)⁻¹ * |κ| * M)).mono'
      (((aestronglyMeasurable_const.mul hin_m).mul hexp_m).mul hu.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem hΓ_meas fun y hy ↦ ?_
    simp only [f₂, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      hc4, hexp_wy y, mul_one]
    have hin_le : |inner ℝ w (n y)| ≤ M := by
      calc |inner ℝ w (n y)| ≤ ‖w‖ * ‖n y‖ := abs_real_inner_le_norm _ _
        _ = ‖n y‖ := by rw [hw, one_mul]
        _ ≤ M := hM (n y) ⟨y, hy, rfl⟩
    gcongr
  have h_eq_fn : (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
      repPotential 1 κ Γ n u dudn (r • w)) =
      fun r : ℝ ↦ (∫ y, F₁ r y ∂μ) - ∫ y, F₂ r y ∂μ := by
    ext r; rw [repPotential_def, Complex.ofReal_one, one_mul, mul_sub, singleLayerOp_apply,
      doubleLayerOp_apply, ← integral_const_mul, ← integral_const_mul]
    simp only [μ, F₁, F₂, mul_assoc]
  have h_eq_lim : (∫ y, f₁ y ∂μ) - (∫ y, f₂ y ∂μ) = farFieldPattern κ Γ n u dudn w := by
    rw [← integral_sub hf1_int hf2_int, farFieldPattern_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp [f₁, f₂]; ring
  rw [h_eq_fn, ← h_eq_lim]; exact hlim1.sub hlim2

/-- General-sign surface-integral far-field corollary: for either interior (`sign = 1`) or
exterior (`sign = -1`) representation sign, the asymptotic limit of `repPotential sign` along any
unit direction $\mathbf{w} \in S^2$ equals `(sign : ℂ) * farFieldPattern κ Γ n u dudn w`. -/
theorem tendsto_farField_repPotential_sign (sign : ℝ) (κ : ℝ) {Γ : Set ℝ³}
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : Bornology.IsBounded Γ) {n : ℝ³ → ℝ³}
    (hn_meas : AEStronglyMeasurable n (μHE[2].restrict Γ))
    (hn_bdd : Bornology.IsBounded (n '' Γ)) {u dudn : ℝ³ → ℂ}
    (hu : IntegrableOn u Γ μHE[2]) (hdudn : IntegrableOn dudn Γ μHE[2]) {w : ℝ³}
    (hw : ‖w‖ = 1) :
    Tendsto
      (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (r : ℂ)) *
        repPotential sign κ Γ n u dudn (r • w))
      atTop
      (𝓝 ((sign : ℂ) * farFieldPattern κ Γ n u dudn w)) := by
  have h1 := (tendsto_const_nhds (x := (sign : ℂ))).mul
    (tendsto_farField_repPotential κ hΓ_meas hΓ_bdd hn_meas hn_bdd hu hdudn hw)
  refine h1.congr fun r ↦ ?_
  rw [repPotential_def, repPotential_def, Complex.ofReal_one, one_mul]; ring

end

end Papers.arxiv_2204_03940
