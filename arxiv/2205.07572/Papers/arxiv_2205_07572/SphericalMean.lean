module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donna Calhoun, Erik Chudzik, Christiane
   Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement",
   arXiv:2205.07572, https://arxiv.org/abs/2205.07572, DOI:
   https://doi.org/10.1007/s10915-023-02106-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Partial Derivatives, Spherical Means, and the Darboux PDE

This module formalizes the 2D spatial and space-time differential operators, singular and angular
spherical means, differentiation under the double integral, and the 2D Darboux PDE used in
Section 2.3 (Acoustics) of Calhoun, Chudzik, and Helzel (arXiv:2205.07572v2).

## Main declarations

* `Papers.arxiv_2205_07572.dx2`, `Papers.arxiv_2205_07572.dy2`,
  `Papers.arxiv_2205_07572.laplacian2D`, `Papers.arxiv_2205_07572.div2D`,
  `Papers.arxiv_2205_07572.vorticity2D`
* `Papers.arxiv_2205_07572.dt'`, `Papers.arxiv_2205_07572.dx'`,
  `Papers.arxiv_2205_07572.dy'`, `Papers.arxiv_2205_07572.laplacian2D'`,
  `Papers.arxiv_2205_07572.div2D'`, `Papers.arxiv_2205_07572.vorticity2D'`
* `Papers.arxiv_2205_07572.sphericalMean2D`, `Papers.arxiv_2205_07572.sphericalMean2DAng`,
  `Papers.arxiv_2205_07572.sphericalMean2D_eq_sphericalMean2DAng`,
  `Papers.arxiv_2205_07572.sphericalMean2DAng_zero`,
  `Papers.arxiv_2205_07572.hasDerivAt_sphericalMean2DAng_R`,
  `Papers.arxiv_2205_07572.hasDerivAt_sphericalMean2DAng_R_sq`,
  `Papers.arxiv_2205_07572.darboux_sphericalMean2DAng`

## Source correspondence

* `af_amr.tex`: Section 2.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-! ### 1. Partial Derivatives, Vorticity, and the 2D Acoustic Wave System -/

section PartialDerivatives

/-- Partial derivative with respect to the first spatial coordinate `x` for `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dx2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s ↦ f s y) x

/-- Partial derivative with respect to the second spatial coordinate `y` for `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dy2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s ↦ f x s) y

/-- Two-dimensional Laplacian `Δ f = ∂_{xx} f + ∂_{yy} f` for `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def laplacian2D (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  dx2 (dx2 f) x y + dy2 (dy2 f) x y

/-- Two-dimensional divergence `∂_x u + ∂_y v` for spatial components `u, v : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def div2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := dx2 u x y + dy2 v x y

/-- Two-dimensional scalar vorticity `∂_x v - ∂_y u` for spatial components `u, v : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def vorticity2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := dx2 v x y - dy2 u x y

/-- Time partial derivative `∂_t f` for a space-time field `f : ℝ → ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dt' (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun s ↦ f x y s) t

/-- First spatial partial derivative `∂_x f` for a space-time field `f : ℝ → ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dx' (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun s ↦ f s y t) x

/-- Second spatial partial derivative `∂_y f` for a space-time field `f : ℝ → ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dy' (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun s ↦ f x s t) y

/-- Two-dimensional spatial Laplacian `∂_{xx} f + ∂_{yy} f` for a space-time field
`f : ℝ → ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def laplacian2D' (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  dx' (dx' f) x y t + dy' (dy' f) x y t

/-- Two-dimensional spatial divergence `∂_x u + ∂_y v` for space-time velocity components
`u, v : ℝ → ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def div2D' (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  dx' u x y t + dy' v x y t

/-- Two-dimensional scalar vorticity `∂_x v - ∂_y u` for space-time velocity components
`u, v : ℝ → ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def vorticity2D' (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  dx' v x y t - dy' u x y t

theorem dx2_def (f : ℝ → ℝ → ℝ) (x y : ℝ) : dx2 f x y = deriv (fun s ↦ f s y) x := by rfl

theorem dy2_def (f : ℝ → ℝ → ℝ) (x y : ℝ) : dy2 f x y = deriv (fun s ↦ f x s) y := by rfl

theorem laplacian2D_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    laplacian2D f x y = deriv (fun s ↦ dx2 f s y) x + deriv (fun s ↦ dy2 f x s) y := by rfl

theorem div2D_def (u v : ℝ → ℝ → ℝ) (x y : ℝ) : div2D u v x y = dx2 u x y + dy2 v x y := by rfl

theorem vorticity2D_def (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    vorticity2D u v x y = dx2 v x y - dy2 u x y := by rfl

theorem dt'_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : dt' f x y t = deriv (fun s ↦ f x y s) t := by rfl

theorem dx'_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : dx' f x y t = deriv (fun s ↦ f s y t) x := by rfl

theorem dy'_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : dy' f x y t = deriv (fun s ↦ f x s t) y := by rfl

theorem laplacian2D'_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplacian2D' f x y t = dx' (dx' f) x y t + dy' (dy' f) x y t := by rfl

theorem div2D'_def (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    div2D' u v x y t = dx' u x y t + dy' v x y t := by rfl

theorem vorticity2D'_def (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    vorticity2D' u v x y t = dx' v x y t - dy' u x y t := by rfl

/-! #### Fréchet-derivative representations, regularity, and Schwarz symmetry -/

private lemma hasDerivAt_fst_slice {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasDerivAt (fun s ↦ f s y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x h1

private lemma hasDerivAt_snd_slice {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasDerivAt (fun s ↦ f x s) (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt y h1

theorem dx2_eq_fderiv {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    dx2 f x y = fderiv ℝ (Function.uncurry f) (x, y) (1, 0) :=
  (hasDerivAt_fst_slice hf).deriv

theorem dy2_eq_fderiv {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    dy2 f x y = fderiv ℝ (Function.uncurry f) (x, y) (0, 1) :=
  (hasDerivAt_snd_slice hf).deriv

theorem hasDerivAt_dx2 {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasDerivAt (fun s ↦ f s y) (dx2 f x y) x := by
  rw [dx2_eq_fderiv hf]
  exact hasDerivAt_fst_slice hf

theorem hasDerivAt_dy2 {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasDerivAt (fun s ↦ f x s) (dy2 f x y) y := by
  rw [dy2_eq_fderiv hf]
  exact hasDerivAt_snd_slice hf

theorem contDiff_dx2 {n : ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (dx2 f)) := by
  have hfun : Function.uncurry (dx2 f) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0) := by
    ext q
    exact dx2_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

theorem contDiff_dy2 {n : ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (dy2 f)) := by
  have hfun : Function.uncurry (dy2 f) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1) := by
    ext q
    exact dy2_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

theorem contDiff_div2D {n : ℕ∞} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry u))
    (hv : ContDiff ℝ (n + 1 : ℕ∞) (Function.uncurry v)) :
    ContDiff ℝ n (Function.uncurry (div2D u v)) := by
  have hfun : Function.uncurry (div2D u v) =
      Function.uncurry (dx2 u) + Function.uncurry (dy2 v) := by rfl
  rw [hfun]
  exact (contDiff_dx2 hu).add (contDiff_dy2 hv)

theorem contDiff_laplacian2D {n : ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ∞) + 1 : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (laplacian2D f)) := by
  have hfun : Function.uncurry (laplacian2D f) =
      Function.uncurry (dx2 (dx2 f)) + Function.uncurry (dy2 (dy2 f)) := by rfl
  rw [hfun]
  exact (contDiff_dx2 (contDiff_dx2 hf)).add (contDiff_dy2 (contDiff_dy2 hf))

/-- Schwarz symmetry of mixed spatial partial derivatives for $C^2$ functions on $\mathbb{R}^2$. -/
theorem dx2_dy2_eq_dy2_dx2 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    dx2 (dy2 f) x y = dy2 (dx2 f) x y := by
  have h1 : ContDiff ℝ (1 + 1 : ℕ∞) (Function.uncurry f) := hf
  have hDx : ContDiff ℝ 1 (Function.uncurry (dx2 f)) := contDiff_dx2 h1
  have hDy : ContDiff ℝ 1 (Function.uncurry (dy2 f)) := contDiff_dy2 h1
  have hF : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)).flip (0, 1)) (x, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y)
      (((hf.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hG : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)).flip (1, 0)) (x, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, y)
      (((hf.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hdy_eq : Function.uncurry (dy2 f) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1) := by
    ext q; exact dy2_eq_fderiv ((hf.differentiable (by simp)) q)
  have hdx_eq : Function.uncurry (dx2 f) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0) := by
    ext q; exact dx2_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [dx2_eq_fderiv ((hDy.differentiable one_ne_zero) (x, y)),
    dy2_eq_fderiv ((hDx.differentiable one_ne_zero) (x, y)), hdy_eq, hdx_eq, hF.fderiv, hG.fderiv]
  exact ((hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1))

theorem dx2_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s y) x)
    (hg : DifferentiableAt ℝ (fun s ↦ g s y) x) :
    dx2 (fun a b ↦ f a b + g a b) x y = dx2 f x y + dx2 g x y :=
  deriv_fun_add hf hg

theorem dx2_sub {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s y) x)
    (hg : DifferentiableAt ℝ (fun s ↦ g s y) x) :
    dx2 (fun a b ↦ f a b - g a b) x y = dx2 f x y - dx2 g x y :=
  deriv_fun_sub hf hg

theorem dx2_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    dx2 (fun a b ↦ c * f a b) x y = c * dx2 f x y :=
  deriv_const_mul_field c

theorem dy2_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) y)
    (hg : DifferentiableAt ℝ (fun s ↦ g x s) y) :
    dy2 (fun a b ↦ f a b + g a b) x y = dy2 f x y + dy2 g x y :=
  deriv_fun_add hf hg

theorem dy2_sub {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) y)
    (hg : DifferentiableAt ℝ (fun s ↦ g x s) y) :
    dy2 (fun a b ↦ f a b - g a b) x y = dy2 f x y - dy2 g x y :=
  deriv_fun_sub hf hg

theorem dy2_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    dy2 (fun a b ↦ c * f a b) x y = c * dy2 f x y :=
  deriv_const_mul_field c

private lemma hasDerivAt_spaceTime_x {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    HasDerivAt (fun s ↦ f s y t)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) (1, 0, 0)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, y, t)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x t))
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x h1

private lemma hasDerivAt_spaceTime_y {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    HasDerivAt (fun s ↦ f x s t)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) (0, 1, 0)) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x, s, t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt y h1

private lemma hasDerivAt_spaceTime_t {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    HasDerivAt (fun s ↦ f x y s)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) (0, 0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x, y, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt t h1

theorem dx'_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    dx' f x y t = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) (1, 0, 0) :=
  (hasDerivAt_spaceTime_x hf).deriv

theorem dy'_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    dy' f x y t = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) (0, 1, 0) :=
  (hasDerivAt_spaceTime_y hf).deriv

theorem dt'_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    dt' f x y t = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) (0, 0, 1) :=
  (hasDerivAt_spaceTime_t hf).deriv

theorem contDiff_dx' {n : ℕ∞} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ dx' f q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ dx' f q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (1, 0, 0) := by
    ext q
    exact dx'_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

theorem contDiff_dy' {n : ℕ∞} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ dy' f q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ dy' f q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 1, 0) := by
    ext q
    exact dy'_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

theorem contDiff_dt' {n : ℕ∞} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ dt' f q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ dt' f q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 0, 1) := by
    ext q
    exact dt'_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma spaceTime_comm {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (v w : ℝ × ℝ × ℝ) (x y t : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q v) (x, y, t) w =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q w) (x, y, t) v := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (x, y, t) :=
    (hf.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q v)
      ((fderiv ℝ (fderiv ℝ F) (x, y, t)).flip v) (x, y, t) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x, y, t) hDF.hasFDerivAt
  have hw : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q w)
      ((fderiv ℝ (fderiv ℝ F) (x, y, t)).flip w) (x, y, t) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x, y, t) hDF.hasFDerivAt
  rw [hv.fderiv, hw.fderiv]
  exact ((hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v)

theorem dt'_dx'_eq_dx'_dt' {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (x y t : ℝ) :
    dt' (dx' f) x y t = dx' (dt' f) x y t := by
  have h1 : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) := hf
  have hdx := contDiff_dx' h1
  have hdt := contDiff_dt' h1
  rw [dt'_eq_fderiv ((hdx.differentiable one_ne_zero) (x, y, t)),
    dx'_eq_fderiv ((hdt.differentiable one_ne_zero) (x, y, t))]
  have hdx_eq : (fun q : ℝ × ℝ × ℝ ↦ dx' f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (1, 0, 0) :=
    funext fun q ↦ dx'_eq_fderiv ((hf.differentiable (by simp)) q)
  have hdt_eq : (fun q : ℝ × ℝ × ℝ ↦ dt' f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 0, 1) :=
    funext fun q ↦ dt'_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hdx_eq, hdt_eq]
  exact spaceTime_comm hf (1, 0, 0) (0, 0, 1) x y t

theorem dt'_dy'_eq_dy'_dt' {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (x y t : ℝ) :
    dt' (dy' f) x y t = dy' (dt' f) x y t := by
  have h1 : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) := hf
  have hdy := contDiff_dy' h1
  have hdt := contDiff_dt' h1
  rw [dt'_eq_fderiv ((hdy.differentiable one_ne_zero) (x, y, t)),
    dy'_eq_fderiv ((hdt.differentiable one_ne_zero) (x, y, t))]
  have hdy_eq : (fun q : ℝ × ℝ × ℝ ↦ dy' f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 1, 0) :=
    funext fun q ↦ dy'_eq_fderiv ((hf.differentiable (by simp)) q)
  have hdt_eq : (fun q : ℝ × ℝ × ℝ ↦ dt' f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 0, 1) :=
    funext fun q ↦ dt'_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hdy_eq, hdt_eq]
  exact spaceTime_comm hf (0, 1, 0) (0, 0, 1) x y t

theorem dx'_dy'_eq_dy'_dx' {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (x y t : ℝ) :
    dx' (dy' f) x y t = dy' (dx' f) x y t := by
  have h1 : ContDiff ℝ (1 + 1 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) := hf
  have hdy := contDiff_dy' h1
  have hdx := contDiff_dx' h1
  rw [dx'_eq_fderiv ((hdy.differentiable one_ne_zero) (x, y, t)),
    dy'_eq_fderiv ((hdx.differentiable one_ne_zero) (x, y, t))]
  have hdy_eq : (fun q : ℝ × ℝ × ℝ ↦ dy' f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (0, 1, 0) :=
    funext fun q ↦ dy'_eq_fderiv ((hf.differentiable (by simp)) q)
  have hdx_eq : (fun q : ℝ × ℝ × ℝ ↦ dx' f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) q (1, 0, 0) :=
    funext fun q ↦ dx'_eq_fderiv ((hf.differentiable (by simp)) q)
  rw [hdy_eq, hdx_eq]
  exact spaceTime_comm hf (0, 1, 0) (1, 0, 0) x y t

theorem differentiableAt_t_slice {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (x y t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f x y s) t :=
  (hasDerivAt_spaceTime_t ((hf.differentiable one_ne_zero) (x, y, t))).differentiableAt

theorem differentiableAt_x_slice {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (x y t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f s y t) x :=
  (hasDerivAt_spaceTime_x ((hf.differentiable one_ne_zero) (x, y, t))).differentiableAt

theorem differentiableAt_y_slice {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) (x y t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f x s t) y :=
  (hasDerivAt_spaceTime_y ((hf.differentiable one_ne_zero) (x, y, t))).differentiableAt

end PartialDerivatives

/-! ### 2. 2D Spherical Mean, Darboux PDE, and Eymann–Roe Evolution Formula -/

section SphericalMean

/-- Two-dimensional spherical mean over a disc of radius `R` centered at `(x, y)` (from the
method of descent from 3D):
`M_R{f}(x, y) := (2πR)⁻¹ ∫_0^{2π} ∫_0^R f(x + s cos φ, y + s sin φ) (s / √(R² - s²)) ds dφ`. -/
noncomputable def sphericalMean2D (f : ℝ → ℝ → ℝ) (R x y : ℝ) : ℝ :=
  (2 * Real.pi * R)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ s in (0 : ℝ)..R,
        f (x + s * Real.cos φ) (y + s * Real.sin φ) *
          (s / Real.sqrt (R ^ 2 - s ^ 2))

/-- Desingularized angular representation of the two-dimensional spherical mean via the substitution
`s = R sin θ`:
`M_R{f}(x, y) = (2π)⁻¹ ∫_0^{2π} ∫_0^{π/2} f(x + R sin θ cos φ, y + R sin θ sin φ) sin θ dθ dφ`. -/
@[expose] noncomputable def sphericalMean2DAng (f : ℝ → ℝ → ℝ) (R x y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ

theorem sphericalMean2D_def (f : ℝ → ℝ → ℝ) (R x y : ℝ) :
    sphericalMean2D f R x y =
      (2 * Real.pi * R)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..R,
            f (x + s * Real.cos φ) (y + s * Real.sin φ) *
              (s / Real.sqrt (R ^ 2 - s ^ 2)) := by rfl

theorem sphericalMean2DAng_def (f : ℝ → ℝ → ℝ) (R x y : ℝ) :
    sphericalMean2DAng f R x y =
      (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) *
              Real.sin θ := by rfl

private lemma radialKernel_hasDerivAt {R s : ℝ} (hs : s ∈ Ico 0 R) :
    HasDerivAt (fun t ↦ -Real.sqrt (R ^ 2 - t ^ 2)) (s / Real.sqrt (R ^ 2 - s ^ 2)) s := by
  have hpos : 0 < R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : HasDerivAt (fun t : ℝ ↦ R ^ 2 - t ^ 2) (-2 * s) s := by
    have hsub := (hasDerivAt_const s (R ^ 2)).fun_sub (hasDerivAt_pow 2 s)
    simpa [two_mul, pow_one] using hsub
  have h2 := ((Real.hasDerivAt_sqrt hpos.ne').comp s h1).neg
  refine h2.congr_deriv ?_
  have hsqrt_ne : Real.sqrt (R ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsqrt_ne]

private lemma radialIntegrand_integrableOn_Icc {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {R : ℝ} (hR : 0 < R) (x y φ : ℝ) :
    IntegrableOn
      (fun s ↦ f (x + s * Real.cos φ) (y + s * Real.sin φ) *
        (s / Real.sqrt (R ^ 2 - s ^ 2))) (Icc 0 R) := by
  let g : ℝ → ℝ := fun s ↦
    f (x + s * Real.cos φ) (y + s * Real.sin φ) * (s / Real.sqrt (R ^ 2 - s ^ 2))
  have hg_cont_on : ContinuousOn (fun s ↦ f (x + s * Real.cos φ) (y + s * Real.sin φ))
      (Icc 0 R) :=
    (hf.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont_on
  let b : ℕ → ℝ := fun n ↦ R * (1 - 1 / ((n : ℝ) + 2))
  have hb_mem : ∀ n : ℕ, 0 < b n ∧ b n < R := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn]; linarith
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨mul_pos hR (sub_pos.mpr hn1), by nlinarith⟩
  have hb_tend : Tendsto b atTop (𝓝 R) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa [b] using (tendsto_const_nhds (x := R)).mul h1
  have hfi : ∀ n : ℕ, IntegrableOn g (Ioc 0 (b n)) := by
    intro n
    have hbn := (hb_mem n).2
    have hcont_bn : ContinuousOn g (Icc 0 (b n)) := by
      refine (hg_cont_on.mono (Icc_subset_Icc_right hbn.le)).mul ?_
      refine continuousOn_id.div ?_ fun s hs ↦ ?_
      · exact (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn
      · have hpos : 0 < R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2, hbn]
        exact (Real.sqrt_pos.mpr hpos).ne'
    exact (hcont_bn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ᶠ n : ℕ in atTop, ∫ s in Ioc 0 (b n), ‖g s‖ ≤ C * R := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hbn0 := (hb_mem n).1
    have hbnR := (hb_mem n).2
    have hk_cont : ContinuousOn (fun s ↦ C * (s / Real.sqrt (R ^ 2 - s ^ 2))) (Icc 0 (b n)) := by
      refine continuousOn_const.mul (continuousOn_id.div
        (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn fun s hs ↦ ?_)
      have hpos : 0 < R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2, hbnR]
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hle : ∫ s in Ioc 0 (b n), ‖g s‖ ≤
        ∫ s in Ioc 0 (b n), C * (s / Real.sqrt (R ^ 2 - s ^ 2)) := by
      refine setIntegral_mono_on ((hfi n).norm)
        ((hk_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
        fun s hs ↦ ?_
      have hker0 : 0 ≤ s / Real.sqrt (R ^ 2 - s ^ 2) :=
        div_nonneg hs.1.le (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker0]
      exact mul_le_mul_of_nonneg_right (hC s ⟨hs.1.le, hs.2.trans hbnR.le⟩) hker0
    have hint_k : ∫ s in Ioc 0 (b n), C * (s / Real.sqrt (R ^ 2 - s ^ 2)) =
        C * (R - Real.sqrt (R ^ 2 - b n ^ 2)) := by
      rw [← intervalIntegral.integral_of_le hbn0.le, intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ -Real.sqrt (R ^ 2 - s ^ 2))
        (f' := fun s ↦ s / Real.sqrt (R ^ 2 - s ^ 2))
        (fun s hs ↦ radialKernel_hasDerivAt ⟨(Set.uIcc_of_le hbn0.le ▸ hs).1,
          (Set.uIcc_of_le hbn0.le ▸ hs).2.trans_lt hbnR⟩)
        (by
          have hsub_cont : ContinuousOn (fun s ↦ s / Real.sqrt (R ^ 2 - s ^ 2))
              (uIcc 0 (b n)) := by
            rw [Set.uIcc_of_le hbn0.le]
            exact continuousOn_id.div
              (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn fun s hs ↦ by
                have hpos : 0 < R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2, hbnR]
                exact (Real.sqrt_pos.mpr hpos).ne'
          exact hsub_cont.intervalIntegrable)
      rw [hftc]
      have h0sqrt : Real.sqrt (R ^ 2 - 0 ^ 2) = R := by
        simpa using Real.sqrt_sq hR.le
      rw [h0sqrt]
      ring
    refine hle.trans (hint_k.le.trans ?_)
    have hnn : 0 ≤ Real.sqrt (R ^ 2 - b n ^ 2) := Real.sqrt_nonneg _
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hR.le⟩)
    nlinarith
  have hioc : IntegrableOn g (Ioc 0 R) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hfi hb_tend hbound
  exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hioc

/-- Equivalence of the singular disc formula `sphericalMean2D` and the desingularized angular
representation `sphericalMean2DAng` for `R > 0` and continuous data `f`. -/
theorem sphericalMean2D_eq_sphericalMean2DAng {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    sphericalMean2D f R x y = sphericalMean2DAng f R x y := by
  rw [sphericalMean2D_def, sphericalMean2DAng_def]
  have hinner : ∀ φ : ℝ,
      (∫ s in (0 : ℝ)..R,
        f (x + s * Real.cos φ) (y + s * Real.sin φ) * (s / Real.sqrt (R ^ 2 - s ^ 2))) =
      R * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ := by
    intro φ
    let g : ℝ → ℝ := fun s ↦
      f (x + s * Real.cos φ) (y + s * Real.sin φ) * (s / Real.sqrt (R ^ 2 - s ^ 2))
    let u : ℝ → ℝ := fun θ ↦ R * Real.sin θ
    let u' : ℝ → ℝ := fun θ ↦ R * Real.cos θ
    have hu_cont : ContinuousOn u [[0, Real.pi / 2]] :=
      (continuous_const.mul Real.continuous_sin).continuousOn
    have hu_deriv : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
        HasDerivWithinAt u (u' θ) (Ioi θ) θ := fun θ _ ↦
      ((Real.hasDerivAt_sin θ).const_mul R).hasDerivWithinAt
    have himg_Ioo : u '' Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)) ⊆ Ioo 0 R := by
      rintro s ⟨θ, hθ, rfl⟩
      rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at hθ
      have hθ_lt : θ < Real.pi / 2 := hθ.2
      have hθ_pos : 0 < θ := hθ.1
      have hs0 : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      have hs1 : Real.sin θ < 1 := by
        have hlt : Real.sin θ < Real.sin (Real.pi / 2) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hθ_lt
        simpa using hlt
      exact ⟨mul_pos hR hs0, by nlinarith⟩
    have hg_cont : ContinuousOn g (u '' Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2))) := by
      refine ContinuousOn.mono ?_ himg_Ioo
      have hf_cont : Continuous fun s ↦ f (x + s * Real.cos φ) (y + s * Real.sin φ) :=
        hf.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
      refine hf_cont.continuousOn.mul (continuousOn_id.div
        (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn fun s hs ↦ ?_)
      have hpos : 0 < R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
      exact (Real.sqrt_pos.mpr hpos).ne'
    have himg_Icc : u '' [[0, Real.pi / 2]] ⊆ Icc 0 R := by
      rintro s ⟨θ, hθ, rfl⟩
      rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hθ
      have hθ0 : 0 ≤ θ := hθ.1
      have hθ1 : θ ≤ Real.pi / 2 := hθ.2
      have hs0 : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
      have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
      exact ⟨mul_nonneg hR.le hs0, by nlinarith⟩
    have hg1 : IntegrableOn g (u '' [[0, Real.pi / 2]]) :=
      (radialIntegrand_integrableOn_Icc hf hR x y φ).mono_set himg_Icc
    let hcont : ℝ → ℝ := fun θ ↦
      R * (f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ)
    have hcont_c : Continuous hcont :=
      continuous_const.mul
        ((hf.comp ((continuous_const.add ((continuous_const.mul Real.continuous_sin).mul
          continuous_const)).prodMk (continuous_const.add ((continuous_const.mul
          Real.continuous_sin).mul continuous_const)))).mul Real.continuous_sin)
    have hae : EqOn (fun θ ↦ (g ∘ u) θ * u' θ) hcont (Ico 0 (Real.pi / 2)) := by
      intro θ hθ
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hsqrt : Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2) = R * Real.cos θ := by
        rw [hsq, Real.sqrt_sq (mul_nonneg hR.le hcos_pos.le)]
      have hrcos_ne : R * Real.cos θ ≠ 0 := (mul_pos hR hcos_pos).ne'
      simp only [Function.comp_apply, g, u, u', hcont, hsqrt]
      field_simp [hrcos_ne]
    have hae_ae : (fun θ ↦ (g ∘ u) θ * u' θ) =ᵐ[volume.restrict [[0, Real.pi / 2]]] hcont := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIcc]
      have hnot : ({Real.pi / 2} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl, measure_singleton]
      filter_upwards [hnot] with θ hθ_ne hθ_mem
      rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hθ_mem
      exact hae ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
    have hg2 : IntegrableOn (fun θ ↦ (g ∘ u) θ * u' θ) [[0, Real.pi / 2]] := by
      have hi : IntegrableOn hcont [[0, Real.pi / 2]] := by
        rw [Set.uIcc_of_le Real.pi_div_two_pos.le]
        exact hcont_c.integrableOn_Icc
      exact hi.congr_fun_ae hae_ae.symm
    have hsub := intervalIntegral.integral_comp_mul_deriv''' hu_cont hu_deriv hg_cont hg1 hg2
    have hu0 : u 0 = 0 := by simp [u]
    have hu1 : u (Real.pi / 2) = R := by simp [u]
    rw [hu0, hu1] at hsub
    rw [← hsub]
    have hint_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), (g ∘ u) θ * u' θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), hcont θ := by
      apply intervalIntegral.integral_congr_ae
      have hnot : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 := by
        rw [ae_iff]; simp
      filter_upwards [hnot] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at hθ_mem
      exact hae ⟨hθ_mem.1.le, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
    rw [hint_eq]
    simp [hcont, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_rev]
  have hRne : R ≠ 0 := hR.ne'
  field_simp [hRne]

@[simp]
theorem sphericalMean2DAng_zero (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    sphericalMean2DAng f 0 x y = f x y := by
  rw [sphericalMean2DAng_def]
  have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by simp
  simp only [zero_mul, add_zero, intervalIntegral.integral_const_mul, hsin, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

theorem sphericalMean2DAng_const (c R x y : ℝ) :
    sphericalMean2DAng (fun _ _ ↦ c) R x y = c := by
  rw [sphericalMean2DAng_def]
  have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by simp
  simp only [intervalIntegral.integral_const_mul, hsin, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

theorem sphericalMean2DAng_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (R x y : ℝ) :
    sphericalMean2DAng (fun a b ↦ f a b + g a b) R x y =
      sphericalMean2DAng f R x y + sphericalMean2DAng g R x y := by
  have hint_inner : ∀ {h : ℝ → ℝ → ℝ}, Continuous (Function.uncurry h) → ∀ φ : ℝ,
      IntervalIntegrable
        (fun θ ↦ h (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) *
          Real.sin θ) volume 0 (Real.pi / 2) := by
    intro h hh φ
    refine Continuous.intervalIntegrable ?_ _ _
    exact (hh.comp ((continuous_const.add ((continuous_const.mul Real.continuous_sin).mul
      continuous_const)).prodMk (continuous_const.add ((continuous_const.mul
      Real.continuous_sin).mul continuous_const)))).mul Real.continuous_sin
  have hint_outer : ∀ {h : ℝ → ℝ → ℝ}, Continuous (Function.uncurry h) →
      IntervalIntegrable
        (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
          h (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) *
            Real.sin θ) volume 0 (2 * Real.pi) := by
    intro h hh
    refine Continuous.intervalIntegrable ?_ _ _
    let F : ℝ × ℝ → ℝ := fun q ↦
      h (x + R * Real.sin q.2 * Real.cos q.1) (y + R * Real.sin q.2 * Real.sin q.1) *
        Real.sin q.2
    have hFc : Continuous F :=
      (hh.comp ((continuous_const.add ((continuous_const.mul (Real.continuous_sin.comp
        continuous_snd)).mul (Real.continuous_cos.comp continuous_fst))).prodMk
        (continuous_const.add ((continuous_const.mul (Real.continuous_sin.comp
        continuous_snd)).mul (Real.continuous_sin.comp continuous_fst))))).mul
        (Real.continuous_sin.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  rw [sphericalMean2DAng_def, sphericalMean2DAng_def, sphericalMean2DAng_def]
  have h1 : ∀ φ,
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) +
          g (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ)) *
          Real.sin θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ) +
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        g (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ) := by
    intro φ
    simp_rw [add_mul]
    exact intervalIntegral.integral_add (hint_inner hf φ) (hint_inner hg φ)
  simp_rw [h1]
  rw [intervalIntegral.integral_add (hint_outer hf) (hint_outer hg), mul_add]

theorem sphericalMean2DAng_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (R x y : ℝ) :
    sphericalMean2DAng (fun a b ↦ f a b - g a b) R x y =
      sphericalMean2DAng f R x y - sphericalMean2DAng g R x y := by
  have hg' : Continuous (Function.uncurry (fun a b ↦ -g a b)) := hg.neg
  have hneg : sphericalMean2DAng (fun a b ↦ -g a b) R x y = -sphericalMean2DAng g R x y := by
    simp only [sphericalMean2DAng_def, neg_mul, intervalIntegral.integral_neg, mul_neg]
  simpa [sub_eq_add_neg, hneg] using sphericalMean2DAng_add hf hg' R x y

theorem sphericalMean2DAng_smul (c : ℝ) (f : ℝ → ℝ → ℝ) (R x y : ℝ) :
    sphericalMean2DAng (fun a b ↦ c * f a b) R x y = c * sphericalMean2DAng f R x y := by
  simp only [sphericalMean2DAng_def, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Joint `C^n` regularity of `(R, x, y) ↦ sphericalMean2DAng f R x y` when `f` is `C^n`. -/
theorem contDiff_sphericalMean2DAng {n : ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ sphericalMean2DAng f q.1 q.2.1 q.2.2) := by
  let F : ((ℝ × ℝ × ℝ) × ℝ) × ℝ → ℝ := fun z ↦
    f (z.1.1.2.1 + z.1.1.1 * Real.sin z.2 * Real.cos z.1.2)
      (z.1.1.2.2 + z.1.1.1 * Real.sin z.2 * Real.sin z.1.2) * Real.sin z.2
  have hF : ContDiff ℝ n F := by
    have hcoord1 : ContDiff ℝ n (fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ ↦
        z.1.1.2.1 + z.1.1.1 * Real.sin z.2 * Real.cos z.1.2) :=
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).add
        (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).mul
          (Real.contDiff_sin.comp contDiff_snd)).mul
          (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_fst)))
    have hcoord2 : ContDiff ℝ n (fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ ↦
        z.1.1.2.2 + z.1.1.1 * Real.sin z.2 * Real.sin z.1.2) :=
      (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).add
        (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).mul
          (Real.contDiff_sin.comp contDiff_snd)).mul
          (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_fst)))
    exact (hf.comp (hcoord1.prodMk hcoord2)).mul (Real.contDiff_sin.comp contDiff_snd)
  have hinner : ContDiff ℝ n (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      ∫ θ in (0 : ℝ)..(Real.pi / 2), F (p, θ)) :=
    hF.parametric_intervalIntegral
  have houter : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), F ((q, φ), θ)) :=
    hinner.parametric_intervalIntegral
  simpa [sphericalMean2DAng_def, F] using contDiff_const.mul houter

/-! #### Differentiation under the double integral and the 2D Darboux PDE -/

/-- General lemma for differentiating a parameter-dependent continuous double interval integral
using `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
private lemma hasDerivAt_double_intervalIntegral (a b c d : ℝ) {F F' : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
    (hF' : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2))
    (hdiff : ∀ r φ θ, HasDerivAt (fun s ↦ F s φ θ) (F' r φ θ) r) (r₀ : ℝ) :
    HasDerivAt (fun r ↦ ∫ φ in a..b, ∫ θ in c..d, F r φ θ)
      (∫ φ in a..b, ∫ θ in c..d, F' r₀ φ θ) r₀ := by
  let G : ℝ → ℝ → ℝ := fun r φ ↦ ∫ θ in c..d, F r φ θ
  let G' : ℝ → ℝ → ℝ := fun r φ ↦ ∫ θ in c..d, F' r φ θ
  have hF_slice : ∀ r φ, Continuous fun θ ↦ F r φ θ := fun r φ ↦
    hF.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hF'_slice : ∀ r φ, Continuous fun θ ↦ F' r φ θ := fun r φ ↦
    hF'.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hG_cont : ∀ r, Continuous (G r) := fun r ↦ by
    have hFc : Continuous (fun q : ℝ × ℝ ↦ F r q.1 q.2) :=
      hF.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  have hG'_cont : Continuous (G' r₀) := by
    have hF'c : Continuous (fun q : ℝ × ℝ ↦ F' r₀ q.1 q.2) :=
      hF'.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF'c _ _
  have hG_deriv : ∀ φ r, HasDerivAt (fun s ↦ G s φ) (G' r φ) r := by
    intro φ r
    obtain ⟨Mr, hMr⟩ :=
      ((isCompact_closedBall r 1).prod isCompact_uIcc).exists_bound_of_continuousOn
        (hF'.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.closedBall r 1) (bound := fun _ ↦ Mr)
      (Metric.closedBall_mem_nhds r zero_lt_one)
      (Filter.Eventually.of_forall fun s ↦ (hF_slice s φ).aestronglyMeasurable)
      ((hF_slice r φ).intervalIntegrable _ _)
      (hF'_slice r φ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ hθ s hs ↦
        hMr (s, θ) ⟨hs, Set.uIoc_subset_uIcc hθ⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s _ ↦ hdiff s φ θ)).2
  let K : Set (ℝ × ℝ × ℝ) := Metric.closedBall r₀ 1 ×ˢ ([[a, b]] ×ˢ [[c, d]])
  have hK : IsCompact K :=
    (isCompact_closedBall r₀ 1).prod (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall r₀ 1) (bound := fun _ ↦ M * |d - c|)
    (Metric.closedBall_mem_nhds r₀ zero_lt_one)
    (Filter.Eventually.of_forall fun s ↦ (hG_cont s).aestronglyMeasurable)
    ((hG_cont r₀).intervalIntegrable _ _)
    (hG'_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ hφ r hr ↦ by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
      exact hM (r, φ, θ) ⟨hr, Set.uIoc_subset_uIcc hφ, Set.uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun φ _ r _ ↦ hG_deriv φ r)).2

/-- Explicit integral formula for the first radial derivative
`∂_R sphericalMean2DAng f R x y`. -/
noncomputable def sphericalMean2DRadialDeriv (f : ℝ → ℝ → ℝ) (R x y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (dx2 f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) *
            Real.cos φ +
          dy2 f (x + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) *
            Real.sin φ) * Real.sin θ ^ 2

/-- Explicit integral formula for the second radial derivative
`∂_{RR} sphericalMean2DAng f R x y`. -/
noncomputable def sphericalMean2DRadialDeriv2 (f : ℝ → ℝ → ℝ) (R x y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (dx2 (dx2 f) (x + R * Real.sin θ * Real.cos φ)
              (y + R * Real.sin θ * Real.sin φ) * Real.cos φ ^ 2 +
            (dy2 (dx2 f) (x + R * Real.sin θ * Real.cos φ)
                (y + R * Real.sin θ * Real.sin φ) +
              dx2 (dy2 f) (x + R * Real.sin θ * Real.cos φ)
                (y + R * Real.sin θ * Real.sin φ)) * Real.cos φ * Real.sin φ +
            dy2 (dy2 f) (x + R * Real.sin θ * Real.cos φ)
              (y + R * Real.sin θ * Real.sin φ) * Real.sin φ ^ 2) *
          Real.sin θ ^ 3

theorem sphericalMean2DRadialDeriv_zero (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    sphericalMean2DRadialDeriv f 0 x y = 0 := by
  rw [sphericalMean2DRadialDeriv]
  have h1 : ∀ φ,
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (dx2 f (x + 0 * Real.sin θ * Real.cos φ) (y + 0 * Real.sin θ * Real.sin φ) *
            Real.cos φ +
          dy2 f (x + 0 * Real.sin θ * Real.cos φ) (y + 0 * Real.sin θ * Real.sin φ) *
            Real.sin φ) * Real.sin θ ^ 2) =
      (dx2 f x y * Real.cos φ + dy2 f x y * Real.sin φ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 := by
    intro φ
    simp only [zero_mul, add_zero]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [h1, intervalIntegral.integral_mul_const]
  have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by simp
  have hsin : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by simp
  have hint_c : IntervalIntegrable (fun φ ↦ dx2 f x y * Real.cos φ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hint_s : IntervalIntegrable (fun φ ↦ dy2 f x y * Real.sin φ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_c hint_s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcos, hsin]
  simp

private lemma hasDerivAt_comp_2d {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {px py : ℝ → ℝ} {px' py' r : ℝ}
    (hpx : HasDerivAt px px' r) (hpy : HasDerivAt py py' r) :
    HasDerivAt (fun s ↦ f (px s) (py s))
      (dx2 f (px r) (py r) * px' + dy2 f (px r) (py r) * py') r := by
  have hfd : HasFDerivAt (Function.uncurry f)
      (fderiv ℝ (Function.uncurry f) (px r, py r)) (px r, py r) :=
    ((hf.differentiable one_ne_zero) (px r, py r)).hasFDerivAt
  have hpair : HasDerivAt (fun s ↦ (px s, py s)) (px', py') r := hpx.prodMk hpy
  have hcomp := hfd.comp_hasDerivAt r hpair
  refine hcomp.congr_deriv ?_
  have hsplit : (px', py') = px' • ((1 : ℝ), (0 : ℝ)) + py' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← dx2_eq_fderiv ((hf.differentiable one_ne_zero) (px r, py r)),
    ← dy2_eq_fderiv ((hf.differentiable one_ne_zero) (px r, py r))]
  simp [mul_comm]

theorem hasDerivAt_sphericalMean2DAng_R {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun r ↦ sphericalMean2DAng f r x y)
      (sphericalMean2DRadialDeriv f R x y) R := by
  have h1 : ContDiff ℝ (0 + 1 : ℕ∞) (Function.uncurry f) := hf
  have hdx_c : Continuous (Function.uncurry (dx2 f)) := (contDiff_dx2 h1).continuous
  have hdy_c : Continuous (Function.uncurry (dy2 f)) := (contDiff_dy2 h1).continuous
  let F : ℝ → ℝ → ℝ → ℝ := fun r φ θ ↦
    f (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.sin θ
  let F' : ℝ → ℝ → ℝ → ℝ := fun r φ θ ↦
    (dx2 f (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.cos φ +
      dy2 f (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.sin φ) *
        Real.sin θ ^ 2
  have hpx_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ x + q.1 * Real.sin q.2.2 * Real.cos q.2.1) :=
    continuous_const.add ((continuous_fst.mul (Real.continuous_sin.comp (continuous_snd.comp
      continuous_snd))).mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)))
  have hpy_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ y + q.1 * Real.sin q.2.2 * Real.sin q.2.1) :=
    continuous_const.add ((continuous_fst.mul (Real.continuous_sin.comp (continuous_snd.comp
      continuous_snd))).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)))
  have hF_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) :=
    (hf.continuous.comp (hpx_c.prodMk hpy_c)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))
  have hF'_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) := by
    have t1 := (hdx_c.comp (hpx_c.prodMk hpy_c)).mul
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
    have t2 := (hdy_c.comp (hpx_c.prodMk hpy_c)).mul
      (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
    exact (t1.add t2).mul ((Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).pow 2)
  have hdiff : ∀ r φ θ, HasDerivAt (fun s ↦ F s φ θ) (F' r φ θ) r := by
    intro r φ θ
    have hx_d : HasDerivAt (fun s ↦ x + s * Real.sin θ * Real.cos φ)
        (Real.sin θ * Real.cos φ) r := by
      simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.cos φ) |>.const_add x
    have hy_d : HasDerivAt (fun s ↦ y + s * Real.sin θ * Real.sin φ)
        (Real.sin θ * Real.sin φ) r := by
      simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.sin φ) |>.const_add y
    have hcomp := (hasDerivAt_comp_2d hf hx_d hy_d).mul_const (Real.sin θ)
    refine hcomp.congr_deriv ?_
    simp only [F']
    ring
  have hd := hasDerivAt_double_intervalIntegral 0 (2 * Real.pi) 0 (Real.pi / 2)
    hF_c hF'_c hdiff R
  simpa [sphericalMean2DAng_def, sphericalMean2DRadialDeriv, F, F'] using
    hd.const_mul (2 * Real.pi)⁻¹

theorem deriv_sphericalMean2DAng_R {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (R x y : ℝ) :
    deriv (fun r ↦ sphericalMean2DAng f r x y) R = sphericalMean2DRadialDeriv f R x y :=
  (hasDerivAt_sphericalMean2DAng_R hf R x y).deriv

private lemma contDiff_dx1 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (dx2 f)) :=
  contDiff_dx2 (n := 1) hf

private lemma contDiff_dy1 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (dy2 f)) :=
  contDiff_dy2 (n := 1) hf

private lemma continuous_dxx {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (dx2 (dx2 f))) :=
  (contDiff_dx2 (n := 0) (contDiff_dx1 hf)).continuous

private lemma continuous_dyx {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (dy2 (dx2 f))) :=
  (contDiff_dy2 (n := 0) (contDiff_dx1 hf)).continuous

private lemma continuous_dxy {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (dx2 (dy2 f))) :=
  (contDiff_dx2 (n := 0) (contDiff_dy1 hf)).continuous

private lemma continuous_dyy {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (dy2 (dy2 f))) :=
  (contDiff_dy2 (n := 0) (contDiff_dy1 hf)).continuous

private lemma continuous_cos_phi :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ Real.cos q.2.1) := by fun_prop

private lemma continuous_sin_phi :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.1) := by fun_prop

private lemma continuous_sin_theta_pow (k : ℕ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.2 ^ k) := by fun_prop

private lemma continuous_sin_theta :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.2) := by fun_prop

private lemma continuous_radial_pair_R (x y : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦
      (x + q.1 * Real.sin q.2.2 * Real.cos q.2.1,
       y + q.1 * Real.sin q.2.2 * Real.sin q.2.1)) := by fun_prop

private lemma continuous_radial_pair_x (R y : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦
      (q.1 + R * Real.sin q.2.2 * Real.cos q.2.1,
       y + R * Real.sin q.2.2 * Real.sin q.2.1)) := by fun_prop

private lemma continuous_radial_pair_y (R x : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦
      (x + R * Real.sin q.2.2 * Real.cos q.2.1,
       q.1 + R * Real.sin q.2.2 * Real.sin q.2.1)) := by fun_prop

private lemma continuous_radial_comb {a b : ℝ → ℝ → ℝ}
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b))
    {p : ℝ × ℝ × ℝ → ℝ × ℝ} (hp : Continuous p) (k : ℕ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦
      (a (p q).1 (p q).2 * Real.cos q.2.1 + b (p q).1 (p q).2 * Real.sin q.2.1) *
        Real.sin q.2.2 ^ k) :=
  (((ha.comp hp).mul continuous_cos_phi).add
    ((hb.comp hp).mul continuous_sin_phi)).mul (continuous_sin_theta_pow k)

theorem hasDerivAt_sphericalMean2DAng_R_sq {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ sphericalMean2DAng f s x y) r)
      (sphericalMean2DRadialDeriv2 f R x y) R := by
  have hdx1 := contDiff_dx1 hf
  have hdy1 := contDiff_dy1 hf
  let F : ℝ → ℝ → ℝ → ℝ := fun r φ θ ↦
    (dx2 f (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.cos φ +
      dy2 f (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) * Real.sin φ) *
        Real.sin θ ^ 2
  let F' : ℝ → ℝ → ℝ → ℝ := fun r φ θ ↦
    (dx2 (dx2 f) (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) *
          Real.cos φ ^ 2 +
        (dy2 (dx2 f) (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) +
          dx2 (dy2 f) (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ)) *
          Real.cos φ * Real.sin φ +
        dy2 (dy2 f) (x + r * Real.sin θ * Real.cos φ) (y + r * Real.sin θ * Real.sin φ) *
          Real.sin φ ^ 2) * Real.sin θ ^ 3
  have hF_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) :=
    continuous_radial_comb hdx1.continuous hdy1.continuous (continuous_radial_pair_R x y) 2
  have hF'_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) := by
    have hp := continuous_radial_pair_R x y
    have t1 := ((continuous_dxx hf).comp hp).mul (continuous_cos_phi.pow 2)
    have t2 := ((((continuous_dyx hf).comp hp).add ((continuous_dxy hf).comp hp)).mul
      continuous_cos_phi).mul continuous_sin_phi
    have t3 := ((continuous_dyy hf).comp hp).mul (continuous_sin_phi.pow 2)
    exact ((t1.add t2).add t3).mul (continuous_sin_theta_pow 3)
  have hdiff : ∀ r φ θ, HasDerivAt (fun s ↦ F s φ θ) (F' r φ θ) r := by
    intro r φ θ
    have hx_d : HasDerivAt (fun s ↦ x + s * Real.sin θ * Real.cos φ)
        (Real.sin θ * Real.cos φ) r := by
      simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.cos φ) |>.const_add x
    have hy_d : HasDerivAt (fun s ↦ y + s * Real.sin θ * Real.sin φ)
        (Real.sin θ * Real.sin φ) r := by
      simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.sin φ) |>.const_add y
    have hc1 := (hasDerivAt_comp_2d hdx1 hx_d hy_d).mul_const (Real.cos φ)
    have hc2 := (hasDerivAt_comp_2d hdy1 hx_d hy_d).mul_const (Real.sin φ)
    have hcomp := (hc1.add hc2).mul_const (Real.sin θ ^ 2)
    refine hcomp.congr_deriv ?_
    simp only [F']
    ring
  have hd := hasDerivAt_double_intervalIntegral 0 (2 * Real.pi) 0 (Real.pi / 2)
    hF_c hF'_c hdiff R
  have heq : (fun r ↦ deriv (fun s ↦ sphericalMean2DAng f s x y) r) =
      fun r ↦ sphericalMean2DRadialDeriv f r x y :=
    funext fun r ↦ deriv_sphericalMean2DAng_R (hf.of_le one_le_two) r x y
  rw [heq]
  simpa [sphericalMean2DRadialDeriv, sphericalMean2DRadialDeriv2, F, F'] using
    hd.const_mul (2 * Real.pi)⁻¹

theorem hasDerivAt_sphericalMean2DAng_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun s ↦ sphericalMean2DAng f R s y) (sphericalMean2DAng (dx2 f) R x y) x := by
  have h1 : ContDiff ℝ (0 + 1 : ℕ∞) (Function.uncurry f) := hf
  have hdx_c : Continuous (Function.uncurry (dx2 f)) := (contDiff_dx2 h1).continuous
  let F : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    f (s + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ
  let F' : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    dx2 f (s + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin θ
  have hF_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) :=
    (hf.continuous.comp (continuous_radial_pair_x R y)).mul continuous_sin_theta
  have hF'_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) :=
    (hdx_c.comp (continuous_radial_pair_x R y)).mul continuous_sin_theta
  have hdiff : ∀ s φ θ, HasDerivAt (fun u ↦ F u φ θ) (F' s φ θ) s := by
    intro s φ θ
    have hx_d : HasDerivAt (fun u ↦ u + R * Real.sin θ * Real.cos φ) 1 s :=
      (hasDerivAt_id s).add_const _
    have hy_d : HasDerivAt (fun _ : ℝ ↦ y + R * Real.sin θ * Real.sin φ) 0 s :=
      hasDerivAt_const _ _
    have hcomp := (hasDerivAt_comp_2d hf hx_d hy_d).mul_const (Real.sin θ)
    simpa [F'] using hcomp
  simpa [sphericalMean2DAng_def, F, F'] using
    (hasDerivAt_double_intervalIntegral 0 (2 * Real.pi) 0 (Real.pi / 2)
      hF_c hF'_c hdiff x).const_mul (2 * Real.pi)⁻¹

theorem hasDerivAt_sphericalMean2DAng_y {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun s ↦ sphericalMean2DAng f R x s) (sphericalMean2DAng (dy2 f) R x y) y := by
  have h1 : ContDiff ℝ (0 + 1 : ℕ∞) (Function.uncurry f) := hf
  have hdy_c : Continuous (Function.uncurry (dy2 f)) := (contDiff_dy2 h1).continuous
  let F : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    f (x + R * Real.sin θ * Real.cos φ) (s + R * Real.sin θ * Real.sin φ) * Real.sin θ
  let F' : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    dy2 f (x + R * Real.sin θ * Real.cos φ) (s + R * Real.sin θ * Real.sin φ) * Real.sin θ
  have hF_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) :=
    (hf.continuous.comp (continuous_radial_pair_y R x)).mul continuous_sin_theta
  have hF'_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) :=
    (hdy_c.comp (continuous_radial_pair_y R x)).mul continuous_sin_theta
  have hdiff : ∀ s φ θ, HasDerivAt (fun u ↦ F u φ θ) (F' s φ θ) s := by
    intro s φ θ
    have hx_d : HasDerivAt (fun _ : ℝ ↦ x + R * Real.sin θ * Real.cos φ) 0 s :=
      hasDerivAt_const _ _
    have hy_d : HasDerivAt (fun u ↦ u + R * Real.sin θ * Real.sin φ) 1 s :=
      (hasDerivAt_id s).add_const _
    have hcomp := (hasDerivAt_comp_2d hf hx_d hy_d).mul_const (Real.sin θ)
    simpa [F'] using hcomp
  simpa [sphericalMean2DAng_def, F, F'] using
    (hasDerivAt_double_intervalIntegral 0 (2 * Real.pi) 0 (Real.pi / 2)
      hF_c hF'_c hdiff y).const_mul (2 * Real.pi)⁻¹

theorem dx2_sphericalMean2DAng {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (R x y : ℝ) :
    dx2 (fun a b ↦ sphericalMean2DAng f R a b) x y = sphericalMean2DAng (dx2 f) R x y :=
  (hasDerivAt_sphericalMean2DAng_x hf R x y).deriv

theorem dy2_sphericalMean2DAng {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (R x y : ℝ) :
    dy2 (fun a b ↦ sphericalMean2DAng f R a b) x y = sphericalMean2DAng (dy2 f) R x y :=
  (hasDerivAt_sphericalMean2DAng_y hf R x y).deriv

theorem laplacian2D_sphericalMean2DAng {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    laplacian2D (fun a b ↦ sphericalMean2DAng f R a b) x y =
      sphericalMean2DAng (laplacian2D f) R x y := by
  have hdx1 := contDiff_dx1 hf
  have hdy1 := contDiff_dy1 hf
  have hdx_eq : dx2 (fun a b ↦ sphericalMean2DAng f R a b) =
      fun a b ↦ sphericalMean2DAng (dx2 f) R a b := by
    ext a b; exact dx2_sphericalMean2DAng (hf.of_le one_le_two) R a b
  have hdy_eq : dy2 (fun a b ↦ sphericalMean2DAng f R a b) =
      fun a b ↦ sphericalMean2DAng (dy2 f) R a b := by
    ext a b; exact dy2_sphericalMean2DAng (hf.of_le one_le_two) R a b
  rw [laplacian2D, hdx_eq, hdy_eq, dx2_sphericalMean2DAng hdx1, dy2_sphericalMean2DAng hdy1,
    ← sphericalMean2DAng_add (contDiff_dx2 (n := 0) hdx1).continuous
      (contDiff_dy2 (n := 0) hdy1).continuous]
  rfl

theorem hasDerivAt_sphericalMean2DRadialDeriv_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun s ↦ sphericalMean2DRadialDeriv f R s y)
      (sphericalMean2DRadialDeriv (dx2 f) R x y) x := by
  have hdx1 := contDiff_dx1 hf
  have hdy1 := contDiff_dy1 hf
  let F : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    (dx2 f (s + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.cos φ +
      dy2 f (s + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.sin φ) *
        Real.sin θ ^ 2
  let F' : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    (dx2 (dx2 f) (s + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) * Real.cos φ +
      dx2 (dy2 f) (s + R * Real.sin θ * Real.cos φ) (y + R * Real.sin θ * Real.sin φ) *
        Real.sin φ) * Real.sin θ ^ 2
  have hF_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) :=
    continuous_radial_comb hdx1.continuous hdy1.continuous (continuous_radial_pair_x R y) 2
  have hF'_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) :=
    continuous_radial_comb (continuous_dxx hf) (continuous_dxy hf) (continuous_radial_pair_x R y) 2
  have hdiff : ∀ s φ θ, HasDerivAt (fun u ↦ F u φ θ) (F' s φ θ) s := by
    intro s φ θ
    have hx_d : HasDerivAt (fun u ↦ u + R * Real.sin θ * Real.cos φ) 1 s :=
      (hasDerivAt_id s).add_const _
    have hy_d : HasDerivAt (fun _ : ℝ ↦ y + R * Real.sin θ * Real.sin φ) 0 s :=
      hasDerivAt_const _ _
    have hc1 := (hasDerivAt_comp_2d hdx1 hx_d hy_d).mul_const (Real.cos φ)
    have hc2 := (hasDerivAt_comp_2d hdy1 hx_d hy_d).mul_const (Real.sin φ)
    have hcomp := (hc1.add hc2).mul_const (Real.sin θ ^ 2)
    simpa [F'] using hcomp
  have hd := (hasDerivAt_double_intervalIntegral 0 (2 * Real.pi) 0 (Real.pi / 2)
    hF_c hF'_c hdiff x).const_mul (2 * Real.pi)⁻¹
  refine hd.congr_deriv ?_
  simp only [sphericalMean2DRadialDeriv, F']
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun φ _ ↦
    intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [dx2_dy2_eq_dy2_dx2 hf]

theorem hasDerivAt_sphericalMean2DRadialDeriv_y {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun s ↦ sphericalMean2DRadialDeriv f R x s)
      (sphericalMean2DRadialDeriv (dy2 f) R x y) y := by
  have hdx1 := contDiff_dx1 hf
  have hdy1 := contDiff_dy1 hf
  let F : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    (dx2 f (x + R * Real.sin θ * Real.cos φ) (s + R * Real.sin θ * Real.sin φ) * Real.cos φ +
      dy2 f (x + R * Real.sin θ * Real.cos φ) (s + R * Real.sin θ * Real.sin φ) * Real.sin φ) *
        Real.sin θ ^ 2
  let F' : ℝ → ℝ → ℝ → ℝ := fun s φ θ ↦
    (dy2 (dx2 f) (x + R * Real.sin θ * Real.cos φ) (s + R * Real.sin θ * Real.sin φ) * Real.cos φ +
      dy2 (dy2 f) (x + R * Real.sin θ * Real.cos φ) (s + R * Real.sin θ * Real.sin φ) *
        Real.sin φ) * Real.sin θ ^ 2
  have hF_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) :=
    continuous_radial_comb hdx1.continuous hdy1.continuous (continuous_radial_pair_y R x) 2
  have hF'_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) :=
    continuous_radial_comb (continuous_dyx hf) (continuous_dyy hf) (continuous_radial_pair_y R x) 2
  have hdiff : ∀ s φ θ, HasDerivAt (fun u ↦ F u φ θ) (F' s φ θ) s := by
    intro s φ θ
    have hx_d : HasDerivAt (fun _ : ℝ ↦ x + R * Real.sin θ * Real.cos φ) 0 s :=
      hasDerivAt_const _ _
    have hy_d : HasDerivAt (fun u ↦ u + R * Real.sin θ * Real.sin φ) 1 s :=
      (hasDerivAt_id s).add_const _
    have hc1 := (hasDerivAt_comp_2d hdx1 hx_d hy_d).mul_const (Real.cos φ)
    have hc2 := (hasDerivAt_comp_2d hdy1 hx_d hy_d).mul_const (Real.sin φ)
    have hcomp := (hc1.add hc2).mul_const (Real.sin θ ^ 2)
    simpa [F'] using hcomp
  have hd := (hasDerivAt_double_intervalIntegral 0 (2 * Real.pi) 0 (Real.pi / 2)
    hF_c hF'_c hdiff y).const_mul (2 * Real.pi)⁻¹
  refine hd.congr_deriv ?_
  simp only [sphericalMean2DRadialDeriv, F']
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun φ _ ↦
    intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [← dx2_dy2_eq_dy2_dx2 hf]

private lemma radialDeriv_darboux_identity {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    2 * sphericalMean2DRadialDeriv f R x y + R * sphericalMean2DRadialDeriv2 f R x y =
      R * sphericalMean2DAng (laplacian2D f) R x y := by
  by_cases hR0 : R = 0
  · subst hR0
    rw [sphericalMean2DRadialDeriv_zero]
    ring
  have hdx1 := contDiff_dx1 hf
  have hdy1 := contDiff_dy1 hf
  have hdxx_c := continuous_dxx hf
  have hdyx_c := continuous_dyx hf
  have hdxy_c := continuous_dxy hf
  have hdyy_c := continuous_dyy hf
  have hdx_c : Continuous (Function.uncurry (dx2 f)) := hdx1.continuous
  have hdy_c : Continuous (Function.uncurry (dy2 f)) := hdy1.continuous
  have hlap_c : Continuous (Function.uncurry (laplacian2D f)) :=
    (contDiff_laplacian2D (n := 0) hf).continuous
  let px : ℝ → ℝ → ℝ := fun θ φ ↦ x + R * Real.sin θ * Real.cos φ
  let py : ℝ → ℝ → ℝ := fun θ φ ↦ y + R * Real.sin θ * Real.sin φ
  let A : ℝ → ℝ → ℝ := fun θ φ ↦
    R * Real.sin θ * Real.cos θ *
      (dx2 f (px θ φ) (py θ φ) * Real.cos φ + dy2 f (px θ φ) (py θ φ) * Real.sin φ)
  let B : ℝ → ℝ → ℝ := fun θ φ ↦
    R * (-dx2 f (px θ φ) (py θ φ) * Real.sin φ + dy2 f (px θ φ) (py θ φ) * Real.cos φ)
  let dA : ℝ → ℝ → ℝ := fun θ φ ↦
    R * (Real.cos θ ^ 2 - Real.sin θ ^ 2) *
        (dx2 f (px θ φ) (py θ φ) * Real.cos φ + dy2 f (px θ φ) (py θ φ) * Real.sin φ) +
      R ^ 2 * Real.sin θ * Real.cos θ ^ 2 *
        (dx2 (dx2 f) (px θ φ) (py θ φ) * Real.cos φ ^ 2 +
          (dy2 (dx2 f) (px θ φ) (py θ φ) + dx2 (dy2 f) (px θ φ) (py θ φ)) *
            Real.cos φ * Real.sin φ +
          dy2 (dy2 f) (px θ φ) (py θ φ) * Real.sin φ ^ 2)
  let dB : ℝ → ℝ → ℝ := fun θ φ ↦
    -R * (dx2 f (px θ φ) (py θ φ) * Real.cos φ + dy2 f (px θ φ) (py θ φ) * Real.sin φ) +
      R ^ 2 * Real.sin θ *
        (dx2 (dx2 f) (px θ φ) (py θ φ) * Real.sin φ ^ 2 -
          (dy2 (dx2 f) (px θ φ) (py θ φ) + dx2 (dy2 f) (px θ φ) (py θ φ)) *
            Real.cos φ * Real.sin φ +
          dy2 (dy2 f) (px θ φ) (py θ φ) * Real.cos φ ^ 2)
  have hdA_deriv : ∀ θ φ, HasDerivAt (fun ϑ ↦ A ϑ φ) (dA θ φ) θ := by
    intro θ φ
    have hpx_d : HasDerivAt (fun ϑ ↦ px ϑ φ) (R * Real.cos θ * Real.cos φ) θ := by
      simpa [px] using (((Real.hasDerivAt_sin θ).const_mul R).mul_const (Real.cos φ)).const_add x
    have hpy_d : HasDerivAt (fun ϑ ↦ py ϑ φ) (R * Real.cos θ * Real.sin φ) θ := by
      simpa [py] using (((Real.hasDerivAt_sin θ).const_mul R).mul_const (Real.sin φ)).const_add y
    have hsc_d : HasDerivAt (fun ϑ ↦ R * Real.sin ϑ * Real.cos ϑ)
        (R * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
      have hd := ((Real.hasDerivAt_sin θ).const_mul R).fun_mul (Real.hasDerivAt_cos θ)
      refine hd.congr_deriv ?_
      ring
    have hg_d := ((hasDerivAt_comp_2d hdx1 hpx_d hpy_d).mul_const (Real.cos φ)).fun_add
      ((hasDerivAt_comp_2d hdy1 hpx_d hpy_d).mul_const (Real.sin φ))
    have hprod := hsc_d.fun_mul hg_d
    refine hprod.congr_deriv ?_
    simp only [dA]
    ring
  have hdB_deriv : ∀ θ φ, HasDerivAt (fun ψ ↦ B θ ψ) (dB θ φ) φ := by
    intro θ φ
    have hpx_d : HasDerivAt (fun ψ ↦ px θ ψ) (-(R * Real.sin θ * Real.sin φ)) φ := by
      simpa [px] using ((Real.hasDerivAt_cos φ).const_mul (R * Real.sin θ)).const_add x
    have hpy_d : HasDerivAt (fun ψ ↦ py θ ψ) (R * Real.sin θ * Real.cos φ) φ := by
      simpa [py] using ((Real.hasDerivAt_sin φ).const_mul (R * Real.sin θ)).const_add y
    have h1 := ((hasDerivAt_comp_2d hdx1 hpx_d hpy_d).fun_neg).fun_mul (Real.hasDerivAt_sin φ)
    have h2 := (hasDerivAt_comp_2d hdy1 hpx_d hpy_d).fun_mul (Real.hasDerivAt_cos φ)
    have hsum := (h1.fun_add h2).const_mul R
    refine hsum.congr_deriv ?_
    simp only [dB]
    ring
  have hdA_c : Continuous (Function.uncurry dA) := by unfold Function.uncurry; fun_prop
  have hdB_c : Continuous (Function.uncurry dB) := by unfold Function.uncurry; fun_prop
  have hdA_sw : Continuous (Function.uncurry fun φ θ ↦ dA θ φ) := by
    unfold Function.uncurry; fun_prop
  have hdB_sw : Continuous (Function.uncurry fun φ θ ↦ dB θ φ) := by
    unfold Function.uncurry; fun_prop
  have hIA : ∀ φ, ∫ θ in (0 : ℝ)..(Real.pi / 2), dA θ φ = 0 := fun φ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hdA_deriv θ φ)
      ((hdA_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simp [A]
  have hIB : ∀ θ, ∫ φ in (0 : ℝ)..(2 * Real.pi), dB θ φ = 0 := fun θ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hdB_deriv θ φ)
      ((hdB_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simp [B, px, py]
  have hI_dA : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), dA θ φ = 0 := by
    simp [hIA]
  have hI_dB : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), dB θ φ = 0 := by
    have hswap : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), dB θ φ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi), dB θ φ := by
      refine intervalIntegral_intervalIntegral_swap ?_
      exact (hdB_sw.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [hswap]
    simp [hIB]
  let T1 : ℝ → ℝ → ℝ := fun φ θ ↦ R * laplacian2D f (px θ φ) (py θ φ) * Real.sin θ
  let T2a : ℝ → ℝ → ℝ := fun φ θ ↦
    2 * (dx2 f (px θ φ) (py θ φ) * Real.cos φ + dy2 f (px θ φ) (py θ φ) * Real.sin φ) *
      Real.sin θ ^ 2
  let T2b : ℝ → ℝ → ℝ := fun φ θ ↦
    R * (dx2 (dx2 f) (px θ φ) (py θ φ) * Real.cos φ ^ 2 +
      (dy2 (dx2 f) (px θ φ) (py θ φ) + dx2 (dy2 f) (px θ φ) (py θ φ)) *
        Real.cos φ * Real.sin φ +
      dy2 (dy2 f) (px θ φ) (py θ φ) * Real.sin φ ^ 2) * Real.sin θ ^ 3
  have hid : ∀ θ φ, dA θ φ + dB θ φ = R * (T1 φ θ - (T2a φ θ + T2b φ θ)) := by
    intro θ φ
    have hcs1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    have hcs2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    simp only [dA, dB, T1, T2a, T2b, laplacian2D]
    rw [hcs1]
    set cxx := dx2 (dx2 f) (px θ φ) (py θ φ)
    set cyy := dy2 (dy2 f) (px θ φ) (py θ φ)
    linear_combination (R ^ 2 * Real.sin θ * (cxx + cyy)) * hcs2
  have hsum_zero :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), (dA θ φ + dB θ φ)) = 0 := by
    have hadd_in : ∀ φ, (∫ θ in (0 : ℝ)..(Real.pi / 2), (dA θ φ + dB θ φ)) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), dA θ φ) +
          (∫ θ in (0 : ℝ)..(Real.pi / 2), dB θ φ) := fun φ ↦
      intervalIntegral.integral_add
        ((hdA_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        ((hdB_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    have hA_out : IntervalIntegrable
        (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), dA θ φ) volume 0 (2 * Real.pi) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hdA_sw _ _).intervalIntegrable _ _
    have hB_out : IntervalIntegrable
        (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), dB θ φ) volume 0 (2 * Real.pi) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hdB_sw _ _).intervalIntegrable _ _
    simp_rw [hadd_in]
    rw [intervalIntegral.integral_add hA_out hB_out, hI_dA, hI_dB, add_zero]
  simp_rw [hid] at hsum_zero
  have hT1_c : Continuous (Function.uncurry T1) := by unfold Function.uncurry T1; fun_prop
  have hT2a_c : Continuous (Function.uncurry T2a) := by unfold Function.uncurry T2a; fun_prop
  have hT2b_c : Continuous (Function.uncurry T2b) := by unfold Function.uncurry T2b; fun_prop
  have hsplit_in : ∀ φ,
      (∫ θ in (0 : ℝ)..(Real.pi / 2), R * (T1 φ θ - (T2a φ θ + T2b φ θ))) =
      R * ((∫ θ in (0 : ℝ)..(Real.pi / 2), T1 φ θ) -
        ((∫ θ in (0 : ℝ)..(Real.pi / 2), T2a φ θ) +
          (∫ θ in (0 : ℝ)..(Real.pi / 2), T2b φ θ))) := by
    intro φ
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h2ab : IntervalIntegrable (fun θ ↦ T2a φ θ + T2b φ θ) volume 0 (Real.pi / 2) :=
      ((hT2a_c.comp (continuous_const.prodMk continuous_id)).fun_add
        (hT2b_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (f := fun θ ↦ T1 φ θ) (g := fun θ ↦ T2a φ θ + T2b φ θ)
      ((hT1_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) h2ab]
    congr 1
    exact intervalIntegral.integral_add
      ((hT2a_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hT2b_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hsplit_in, intervalIntegral.integral_const_mul] at hsum_zero
  have h1_out : IntervalIntegrable (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), T1 φ θ)
      volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hT1_c _ _).intervalIntegrable _ _
  have h2a_out : IntervalIntegrable (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), T2a φ θ)
      volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hT2a_c _ _).intervalIntegrable _ _
  have h2b_out : IntervalIntegrable (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), T2b φ θ)
      volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hT2b_c _ _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1_out (h2a_out.add h2b_out),
    intervalIntegral.integral_add h2a_out h2b_out] at hsum_zero
  have hcancel := (mul_eq_zero.mp hsum_zero).resolve_left hR0
  have h1s : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), T1 φ θ) =
      R * (2 * Real.pi * sphericalMean2DAng (laplacian2D f) R x y) := by
    have hpt : ∀ φ θ, T1 φ θ = R * (laplacian2D f (px θ φ) (py θ φ) * Real.sin θ) := by
      intro φ θ; simp only [T1]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, sphericalMean2DAng_def, px, py]
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have h2as : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), T2a φ θ) =
      2 * (2 * Real.pi * sphericalMean2DRadialDeriv f R x y) := by
    have hpt : ∀ φ θ, T2a φ θ =
        2 * ((dx2 f (px θ φ) (py θ φ) * Real.cos φ + dy2 f (px θ φ) (py θ φ) * Real.sin φ) *
          Real.sin θ ^ 2) := by
      intro φ θ; simp only [T2a]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, sphericalMean2DRadialDeriv, px, py]
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have h2bs : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), T2b φ θ) =
      R * (2 * Real.pi * sphericalMean2DRadialDeriv2 f R x y) := by
    have hpt : ∀ φ θ, T2b φ θ =
        R * ((dx2 (dx2 f) (px θ φ) (py θ φ) * Real.cos φ ^ 2 +
            (dy2 (dx2 f) (px θ φ) (py θ φ) + dx2 (dy2 f) (px θ φ) (py θ φ)) *
              Real.cos φ * Real.sin φ +
            dy2 (dy2 f) (px θ φ) (py θ φ) * Real.sin φ ^ 2) * Real.sin θ ^ 3) := by
      intro φ θ; simp only [T2b]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, sphericalMean2DRadialDeriv2, px, py]
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rw [h1s, h2as, h2bs] at hcancel
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  nlinarith

theorem hasDerivAt_deriv_mul_sphericalMean2DAng {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ s * sphericalMean2DAng f s x y) r)
      (R * sphericalMean2DAng (laplacian2D f) R x y) R := by
  have h1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le one_le_two
  have hfirst : (fun r ↦ deriv (fun s ↦ s * sphericalMean2DAng f s x y) r) =
      fun r ↦ sphericalMean2DAng f r x y + r * sphericalMean2DRadialDeriv f r x y := by
    ext r
    have hd := (hasDerivAt_id r).fun_mul (hasDerivAt_sphericalMean2DAng_R h1 r x y)
    simpa using hd.deriv
  rw [hfirst]
  have hd_sum := (hasDerivAt_sphericalMean2DAng_R h1 R x y).fun_add
    ((hasDerivAt_id R).fun_mul (by
      have hsq := hasDerivAt_sphericalMean2DAng_R_sq hf R x y
      have heq : (fun r ↦ deriv (fun s ↦ sphericalMean2DAng f s x y) r) =
          fun r ↦ sphericalMean2DRadialDeriv f r x y :=
        funext fun r ↦ deriv_sphericalMean2DAng_R h1 r x y
      rwa [heq] at hsq))
  refine hd_sum.congr_deriv ?_
  have hdarb := radialDeriv_darboux_identity hf R x y
  change sphericalMean2DRadialDeriv f R x y +
      (1 * sphericalMean2DRadialDeriv f R x y + R * sphericalMean2DRadialDeriv2 f R x y) =
    R * sphericalMean2DAng (laplacian2D f) R x y
  linarith

/-- **Two-dimensional Darboux / Euler–Poisson–Darboux PDE**: for $f \in C^2(\mathbb{R}^2)$,
$\partial_{RR} \bigl(R M_R\{f\}(x, y)\bigr) = R \Delta_{(x, y)} M_R\{f\}(x, y)$ globally for all
$R \in \mathbb{R}$. -/
theorem darboux_sphericalMean2DAng {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (R x y : ℝ) :
    deriv (deriv (fun r ↦ r * sphericalMean2DAng f r x y)) R =
      R * laplacian2D (fun a b ↦ sphericalMean2DAng f R a b) x y := by
  rw [(hasDerivAt_deriv_mul_sphericalMean2DAng hf R x y).deriv,
    laplacian2D_sphericalMean2DAng hf R x y]

end SphericalMean

end Papers.arxiv_2205_07572
