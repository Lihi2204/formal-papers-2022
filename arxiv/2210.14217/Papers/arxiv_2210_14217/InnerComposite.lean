module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inner Similarity Heat Layer and Matched Composite Solutions

This module formalizes Sections 2.2.2 (Inner solution) and 2.2.3 (Composite solution) of
Ayensa-Jiménez, Doweidar, Doblaré, and Gaffney (`arXiv:2210.14217`).

## Main declarations

* `Papers.arxiv_2210_14217.innerCoordTransform` and
  `Papers.arxiv_2210_14217.outerFromInner`: moving-frame inner rescaling
  `u(t, x) = U(t / δ, (x - x*(t)) / δ)` and its inverse `U(τ, X) = u(δ τ, x*(δ τ) + δ X)`.
* `Papers.arxiv_2210_14217.innerCoordTransform_pde_residual`: exact moving-frame chain rule
  transforming the advection-diffusion-growth operator `u_t + (α u)_x - D u_{xx} - β u(1 - u)`
  into inner coordinates.
* `Papers.arxiv_2210_14217.movingFrame_heat_error_le_of_contDiff`,
  `Papers.arxiv_2210_14217.isBigO_movingFrame_heat_error`, and
  `Papers.arxiv_2210_14217.outerFromInner_heat_error_le_of_pde`: uniform `O(D)` error bounds
  on bounded `(τ, X)` sets as `D → 0⁺` when `x*'(t) = α(t, x*(t))` and `δ = D`.
* `Papers.arxiv_2210_14217.innerHeatSol`, `Papers.arxiv_2210_14217.innerHeatSol_heat_pde`, and
  `Papers.arxiv_2210_14217.tendsto_innerHeatSol_nhdsGT_zero`: the similarity heat solution
  `U(X, τ) = (1 + erf(X / (2 √τ))) / 2`, bounds in `(0, 1)`, monotonicity, the 1D heat PDE
  `U_τ = U_{XX}` on `τ > 0`, and convergence to the Heaviside step initial condition as `τ → 0⁺`.
* `Papers.arxiv_2210_14217.compositeSol`,
  `Papers.arxiv_2210_14217.tendsto_compositeSol_nhdsGT_zero_of_lt`,
  `Papers.arxiv_2210_14217.tendsto_compositeSol_nhdsGT_zero_of_gt`, and
  `Papers.arxiv_2210_14217.continuousAt_compositeSol_front`: matched composite approximation,
  its relation to `innerHeatSol`, asymptotic matching limits as `D → 0⁺`, and continuity across
  the wavefront `x = x*(t)`.
* `Papers.arxiv_2210_14217.specialCompositeSol` and
  `Papers.arxiv_2210_14217.sourceSpecialCompositeSol`: the special separable small-`u₀`
  composite approximation with the repaired front factor `f(x*(t))` versus the source-printed
  `f(x)` expression, including front-value discrepancy and continuity at `x = x*(t)`.

## Source correspondence

* Moving-frame inner transformation and `O(D)` heat reduction: Section 2.2.2, lines 295–306.
  (Line 298 omits the factor `U` on `-α_x(...)` and writes `u_{XX}` for `U_{XX}`; the exact
  chain rule proved here includes `α_x(...) U`.)
* Similarity heat solution `U(X, τ)`: Section 2.2.2, lines 307–308.
* Matched composite formula: Section 2.2.3, Eqs. (320)–(321) (with `t / τ` corrected to `t / D`)
  and Eqs. (329)–(331).
* Special separable small-`u₀` composite formula: Section 2.2.3, line 334 and Eqs. (339)–(340).
  (Line 334 writes `u_an(x*(t), t) = u₀(0) e^t f(0) / f(x)` rather than `f(0) / f(x*(t))`.)
-/

@[expose] public section

noncomputable section

open Filter Set Real
open scoped Topology Asymptotics

namespace Papers.arxiv_2210_14217

/-! ### Moving-frame inner coordinate rescaling -/

/-- Moving-frame inner coordinate rescaling sending an inner profile `U (τ, X)` to an outer
profile `u (t, x) = U (t / δ, (x - x*(t)) / δ)` centered at the transition front `x*(t)`. -/
def innerCoordTransform (xStar : ℝ → ℝ) (δ : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  U (t / δ) ((x - xStar t) / δ)

/-- Inverse moving-frame rescaling sending an outer profile `u (t, x)` to the inner profile
`U (τ, X) = u (δ τ, x*(δ τ) + δ X)`. -/
def outerFromInner (xStar : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ :=
  u (δ * τ) (xStar (δ * τ) + δ * X)

/-- Defining equation for `innerCoordTransform`. -/
theorem innerCoordTransform_def (xStar : ℝ → ℝ) (δ : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    innerCoordTransform xStar δ U t x = U (t / δ) ((x - xStar t) / δ) := rfl

/-- Evaluation lemma for `innerCoordTransform`. -/
@[simp, grind =]
theorem innerCoordTransform_apply (xStar : ℝ → ℝ) (δ : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    innerCoordTransform xStar δ U t x = U (t / δ) ((x - xStar t) / δ) := rfl

/-- Defining equation for `outerFromInner`. -/
theorem outerFromInner_def (xStar : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ → ℝ) (τ X : ℝ) :
    outerFromInner xStar δ u τ X = u (δ * τ) (xStar (δ * τ) + δ * X) := rfl

/-- Evaluation lemma for `outerFromInner`. -/
@[simp, grind =]
theorem outerFromInner_apply (xStar : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ → ℝ) (τ X : ℝ) :
    outerFromInner xStar δ u τ X = u (δ * τ) (xStar (δ * τ) + δ * X) := rfl

/-- `outerFromInner` is a left inverse to `innerCoordTransform` whenever `δ ≠ 0`. -/
theorem outerFromInner_innerCoordTransform {xStar : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (U : ℝ → ℝ → ℝ) (τ X : ℝ) :
    outerFromInner xStar δ (innerCoordTransform xStar δ U) τ X = U τ X := by
  simp [mul_div_cancel_left₀ _ hδ]

/-- `innerCoordTransform` is a left inverse to `outerFromInner` whenever `δ ≠ 0`. -/
theorem innerCoordTransform_outerFromInner {xStar : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    innerCoordTransform xStar δ (outerFromInner xStar δ u) t x = u t x := by
  simp [mul_div_cancel₀ _ hδ]

/-- PDE residual `u_t + (α u)_x - D u_{xx} - β u (1 - u)` for the advection-diffusion-growth
model with chemotactic drift `α`, diffusivity `D`, and proliferation rate `β`. -/
def chemotaxisGrowthResidual (α : ℝ → ℝ → ℝ) (D : ℝ) (β u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u s x) t + deriv (fun y => α t y * u t y) x -
    D * deriv (fun y => deriv (fun z => u t z) y) x - β t x * u t x * (1 - u t x)

/-- Defining equation for `chemotaxisGrowthResidual`. -/
theorem chemotaxisGrowthResidual_def (α : ℝ → ℝ → ℝ) (D : ℝ) (β u : ℝ → ℝ → ℝ) (t x : ℝ) :
    chemotaxisGrowthResidual α D β u t x =
      deriv (fun s => u s x) t + deriv (fun y => α t y * u t y) x -
        D * deriv (fun y => deriv (fun z => u t z) y) x - β t x * u t x * (1 - u t x) := rfl

/-- Evaluation lemma for `chemotaxisGrowthResidual`. -/
@[simp, grind =]
theorem chemotaxisGrowthResidual_apply (α : ℝ → ℝ → ℝ) (D : ℝ) (β u : ℝ → ℝ → ℝ) (t x : ℝ) :
    chemotaxisGrowthResidual α D β u t x =
      deriv (fun s => u s x) t + deriv (fun y => α t y * u t y) x -
        D * deriv (fun y => deriv (fun z => u t z) y) x - β t x * u t x * (1 - u t x) := rfl

private theorem hasDerivAt_uncurry_fst {U : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {τ X : ℝ}
    (hU : HasFDerivAt (Function.uncurry U) L (τ, X)) :
    HasDerivAt (fun τ' => U τ' X) (L (1, 0)) τ := by
  have h1 : HasDerivAt (fun τ' : ℝ => (τ', X)) (1, 0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ X)
  convert hU.comp_hasDerivAt τ h1
  rfl

private theorem hasDerivAt_uncurry_snd {U : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {τ X : ℝ}
    (hU : HasFDerivAt (Function.uncurry U) L (τ, X)) :
    HasDerivAt (fun Y => U τ Y) (L (0, 1)) X := by
  have h2 : HasDerivAt (fun Y : ℝ => (τ, Y)) (0, 1) X :=
    (hasDerivAt_const X τ).prodMk (hasDerivAt_id X)
  convert hU.comp_hasDerivAt X h2
  rfl

private theorem hasDerivAt_uncurry_snd_of_differentiable {g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    HasDerivAt (g t) (fderiv ℝ (Function.uncurry g) (t, x) (0, 1)) x := by
  have hline : HasDerivAt (fun z : ℝ => (t, z)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  convert hg.hasFDerivAt.comp_hasDerivAt x hline
  rfl

/-- Time derivative of `innerCoordTransform xStar δ U` via the multivariable chain rule. -/
theorem hasDerivAt_innerCoordTransform_time {xStar : ℝ → ℝ} {δ : ℝ} {U : ℝ → ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {t x xStar' : ℝ}
    (hU : HasFDerivAt (Function.uncurry U) L (t / δ, (x - xStar t) / δ))
    (hxStar : HasDerivAt xStar xStar' t) :
    HasDerivAt (fun s => innerCoordTransform xStar δ U s x)
      ((deriv (fun τ' => U τ' ((x - xStar t) / δ)) (t / δ) -
        xStar' * deriv (fun Y => U (t / δ) Y) ((x - xStar t) / δ)) / δ) t := by
  have hfst := hasDerivAt_uncurry_fst hU
  have hsnd := hasDerivAt_uncurry_snd hU
  rw [hfst.deriv, hsnd.deriv]
  have ha : HasDerivAt (fun s => s / δ) (1 / δ) t := (hasDerivAt_id t).div_const δ
  have hb : HasDerivAt (fun s => (x - xStar s) / δ) ((-xStar') / δ) t :=
    (hxStar.const_sub x).div_const δ
  have hpair : HasDerivAt (fun s => (s / δ, (x - xStar s) / δ)) (1 / δ, (-xStar') / δ) t :=
    ha.prodMk hb
  have hcomp := hU.comp_hasDerivAt t hpair
  have hL : L (1 / δ, (-xStar') / δ) = (L (1, 0) - xStar' * L (0, 1)) / δ := by
    have hsplit : (1 / δ, (-xStar') / δ) = (1 / δ) • (1, (0 : ℝ)) + ((-xStar') / δ) • (0, 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hL] at hcomp
  convert hcomp
  rfl

/-- Spatial first derivative of `innerCoordTransform xStar δ U`. -/
theorem hasDerivAt_innerCoordTransform_space {xStar : ℝ → ℝ} {δ : ℝ} {U : ℝ → ℝ → ℝ}
    {t x UX : ℝ} (hUX : HasDerivAt (fun Y => U (t / δ) Y) UX ((x - xStar t) / δ)) :
    HasDerivAt (fun y => innerCoordTransform xStar δ U t y) (UX / δ) x := by
  have hlin : HasDerivAt (fun y => (y - xStar t) / δ) (1 / δ) x := by
    simpa using ((hasDerivAt_id x).sub_const (xStar t)).div_const δ
  have hcomp := hUX.comp x hlin
  convert hcomp using 1
  · funext y; simp [innerCoordTransform_apply]
  · ring

/-- Spatial second derivative of `innerCoordTransform xStar δ U`. -/
theorem hasDerivAt_innerCoordTransform_space_second {xStar : ℝ → ℝ} {δ : ℝ} {U : ℝ → ℝ → ℝ}
    {t x : ℝ}
    (hUX : ∀ᶠ Y in 𝓝 ((x - xStar t) / δ), DifferentiableAt ℝ (fun Z => U (t / δ) Z) Y)
    (hUXX : DifferentiableAt ℝ (fun Y => deriv (fun Z => U (t / δ) Z) Y) ((x - xStar t) / δ))
    (hδ : δ ≠ 0) :
    HasDerivAt (fun y => deriv (fun z => innerCoordTransform xStar δ U t z) y)
      (deriv (fun Y => deriv (fun Z => U (t / δ) Z) Y) ((x - xStar t) / δ) / δ ^ 2) x := by
  have hcont : ContinuousAt (fun y : ℝ => (y - xStar t) / δ) x := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x,
      deriv (fun z => innerCoordTransform xStar δ U t z) y =
        deriv (fun Z => U (t / δ) Z) ((y - xStar t) / δ) / δ := by
    filter_upwards [hcont.eventually hUX] with y hy
    exact (hasDerivAt_innerCoordTransform_space hy.hasDerivAt).deriv
  have hlin : HasDerivAt (fun y => (y - xStar t) / δ) (1 / δ) x := by
    simpa using ((hasDerivAt_id x).sub_const (xStar t)).div_const δ
  have houter := (hUXX.hasDerivAt.comp x hlin).div_const δ
  have hval :
      (deriv (fun Y => deriv (fun Z => U (t / δ) Z) Y) ((x - xStar t) / δ) * (1 / δ)) / δ =
        deriv (fun Y => deriv (fun Z => U (t / δ) Z) Y) ((x - xStar t) / δ) / δ ^ 2 := by
    field_simp [hδ]
  rw [hval] at houter
  exact houter.congr_of_eventuallyEq hev

/-- Exact moving-frame chain rule identity transforming `chemotaxisGrowthResidual` into the
rescaled coordinates `(τ, X)` via `u(t, x) = U(t / δ, (x - x*(t)) / δ)`. -/
theorem innerCoordTransform_pde_residual {α : ℝ → ℝ → ℝ} {D : ℝ} {β : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {δ : ℝ} {U : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {τ X : ℝ}
    (hU : HasFDerivAt (Function.uncurry U) L (τ, X))
    (hUX : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => U τ Z) Y)
    (hUXX : DifferentiableAt ℝ (fun Y => deriv (fun Z => U τ Z) Y) X)
    (hxStar : DifferentiableAt ℝ xStar (δ * τ))
    (hα : DifferentiableAt ℝ (α (δ * τ)) (xStar (δ * τ) + δ * X))
    (hδ : δ ≠ 0) :
    chemotaxisGrowthResidual α D β (innerCoordTransform xStar δ U) (δ * τ)
        (xStar (δ * τ) + δ * X) =
      (1 / δ) * deriv (fun τ' => U τ' X) τ -
        (1 / δ) * (deriv xStar (δ * τ) - α (δ * τ) (xStar (δ * τ) + δ * X)) *
          deriv (fun Y => U τ Y) X -
        (D / δ ^ 2) * deriv (fun Y => deriv (fun Z => U τ Z) Y) X +
        deriv (fun y => α (δ * τ) y) (xStar (δ * τ) + δ * X) * U τ X -
        β (δ * τ) (xStar (δ * τ) + δ * X) * U τ X * (1 - U τ X) := by
  set t := δ * τ
  set x := xStar t + δ * X
  have ht : t / δ = τ := mul_div_cancel_left₀ τ hδ
  have hx : (x - xStar t) / δ = X := by
    simp [x, mul_div_cancel_left₀ _ hδ]
  have hU' : HasFDerivAt (Function.uncurry U) L (t / δ, (x - xStar t) / δ) := by
    simpa [ht, hx] using hU
  have htderiv := hasDerivAt_innerCoordTransform_time hU' hxStar.hasDerivAt
  have hUXpt : HasDerivAt (fun Y => U (t / δ) Y)
      (deriv (fun Y => U τ Y) X) ((x - xStar t) / δ) := by
    rw [ht, hx]
    exact (hasDerivAt_uncurry_snd hU).differentiableAt.hasDerivAt
  have hxderiv := hasDerivAt_innerCoordTransform_space (t := t) (x := x) hUXpt
  have hprod : HasDerivAt (fun y => α t y * innerCoordTransform xStar δ U t y)
      (deriv (α t) x * innerCoordTransform xStar δ U t x +
        α t x * (deriv (fun Y => U τ Y) X / δ)) x :=
    hα.hasDerivAt.mul hxderiv
  have hUX' : ∀ᶠ Y in 𝓝 ((x - xStar t) / δ), DifferentiableAt ℝ (fun Z => U (t / δ) Z) Y := by
    simpa [ht, hx] using hUX
  have hUXX' : DifferentiableAt ℝ (fun Y => deriv (fun Z => U (t / δ) Z) Y)
      ((x - xStar t) / δ) := by
    simpa [ht, hx] using hUXX
  have hxxderiv := hasDerivAt_innerCoordTransform_space_second hUX' hUXX' hδ
  have huval : innerCoordTransform xStar δ U t x = U τ X := by
    simp [innerCoordTransform_apply, ht, hx]
  rw [chemotaxisGrowthResidual_apply, htderiv.deriv, hprod.deriv, hxxderiv.deriv, huval]
  simp only [ht, hx]
  ring

private theorem contDiffAt_uncurry_props {U : ℝ → ℝ → ℝ} {τ X : ℝ}
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (τ, X)) :
    HasFDerivAt (Function.uncurry U) (fderiv ℝ (Function.uncurry U) (τ, X)) (τ, X) ∧
      (∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => U τ Z) Y) ∧
      DifferentiableAt ℝ (fun Y => deriv (fun Z => U τ Z) Y) X := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry U) (τ, X) :=
    hU.differentiableAt (by norm_num)
  have hev : ∀ᶠ p in 𝓝 (τ, X), DifferentiableAt ℝ (Function.uncurry U) p := by
    filter_upwards [hU.eventually (by norm_num)] with p hp
    exact hp.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fun Y : ℝ => (τ, Y)) X := continuousAt_const.prodMk continuousAt_id
  have hevY : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => U τ Z) Y := by
    filter_upwards [hcont.eventually hev] with Y hY
    exact (hasDerivAt_uncurry_snd_of_differentiable hY).differentiableAt
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry U)) (τ, X) :=
    (hU.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
  have hderiv_eq : ∀ᶠ Y in 𝓝 X,
      deriv (fun Z => U τ Z) Y = fderiv ℝ (Function.uncurry U) (τ, Y) (0, 1) := by
    filter_upwards [hcont.eventually hev] with Y hY
    exact (hasDerivAt_uncurry_snd_of_differentiable hY).deriv
  have hfun : DifferentiableAt ℝ (fun Y => fderiv ℝ (Function.uncurry U) (τ, Y) (0, 1)) X := by
    have h1 : DifferentiableAt ℝ (fun Y => fderiv ℝ (Function.uncurry U) (τ, Y)) X :=
      hfderiv.comp X (differentiableAt_const τ |>.prodMk differentiableAt_id)
    exact h1.clm_apply (differentiableAt_const (0, 1))
  exact ⟨hdiff.hasFDerivAt, hevY, hfun.congr_of_eventuallyEq hderiv_eq⟩

/-- Version of `innerCoordTransform_pde_residual` assuming `ContDiffAt ℝ 2` regularity of `U`. -/
theorem innerCoordTransform_pde_residual_of_contDiffAt {α : ℝ → ℝ → ℝ} {D : ℝ} {β : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {δ : ℝ} {U : ℝ → ℝ → ℝ} {τ X : ℝ}
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (τ, X))
    (hxStar : DifferentiableAt ℝ xStar (δ * τ))
    (hα : DifferentiableAt ℝ (α (δ * τ)) (xStar (δ * τ) + δ * X))
    (hδ : 0 < δ) :
    chemotaxisGrowthResidual α D β (innerCoordTransform xStar δ U) (δ * τ)
        (xStar (δ * τ) + δ * X) =
      (1 / δ) * deriv (fun τ' => U τ' X) τ -
        (1 / δ) * (deriv xStar (δ * τ) - α (δ * τ) (xStar (δ * τ) + δ * X)) *
          deriv (fun Y => U τ Y) X -
        (D / δ ^ 2) * deriv (fun Y => deriv (fun Z => U τ Z) Y) X +
        deriv (fun y => α (δ * τ) y) (xStar (δ * τ) + δ * X) * U τ X -
        β (δ * τ) (xStar (δ * τ) + δ * X) * U τ X * (1 - U τ X) := by
  obtain ⟨hUf, hUX, hUXX⟩ := contDiffAt_uncurry_props hU
  exact innerCoordTransform_pde_residual hUf hUX hUXX hxStar hα hδ.ne'

/-- Leading-order moving-frame remainder appearing in `D * R - (U_τ - U_{XX})` when `δ = D` and
`x*'(t) = α(t, x*(t))`. -/
def movingFrameRemainder (α β : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D : ℝ) (U : ℝ → ℝ → ℝ)
    (τ X : ℝ) : ℝ :=
  -(α (D * τ) (xStar (D * τ)) - α (D * τ) (xStar (D * τ) + D * X)) *
      deriv (fun Y => U τ Y) X +
    D * (deriv (fun y => α (D * τ) y) (xStar (D * τ) + D * X) * U τ X -
      β (D * τ) (xStar (D * τ) + D * X) * U τ X * (1 - U τ X))

/-- Defining equation for `movingFrameRemainder`. -/
theorem movingFrameRemainder_def (α β : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D : ℝ) (U : ℝ → ℝ → ℝ)
    (τ X : ℝ) :
    movingFrameRemainder α β xStar D U τ X =
      -(α (D * τ) (xStar (D * τ)) - α (D * τ) (xStar (D * τ) + D * X)) *
          deriv (fun Y => U τ Y) X +
        D * (deriv (fun y => α (D * τ) y) (xStar (D * τ) + D * X) * U τ X -
          β (D * τ) (xStar (D * τ) + D * X) * U τ X * (1 - U τ X)) := rfl

/-- Evaluation lemma for `movingFrameRemainder`. -/
@[simp, grind =]
theorem movingFrameRemainder_apply (α β : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D : ℝ) (U : ℝ → ℝ → ℝ)
    (τ X : ℝ) :
    movingFrameRemainder α β xStar D U τ X =
      -(α (D * τ) (xStar (D * τ)) - α (D * τ) (xStar (D * τ) + D * X)) *
          deriv (fun Y => U τ Y) X +
        D * (deriv (fun y => α (D * τ) y) (xStar (D * τ) + D * X) * U τ X -
          β (D * τ) (xStar (D * τ) + D * X) * U τ X * (1 - U τ X)) := rfl

/-- Exact specialization to `δ = D` and `x*'(t) = α(t, x*(t))`: the `D`-scaled PDE residual
differs from the heat operator `U_τ - U_{XX}` by `movingFrameRemainder`. -/
theorem innerCoordTransform_pde_residual_special {α : ℝ → ℝ → ℝ} {D : ℝ} (β : ℝ → ℝ → ℝ)
    {xStar : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {τ X : ℝ}
    (hU : HasFDerivAt (Function.uncurry U) L (τ, X))
    (hUX : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => U τ Z) Y)
    (hUXX : DifferentiableAt ℝ (fun Y => deriv (fun Z => U τ Z) Y) X)
    (hxStar : HasDerivAt xStar (α (D * τ) (xStar (D * τ))) (D * τ))
    (hα : DifferentiableAt ℝ (α (D * τ)) (xStar (D * τ) + D * X))
    (hD : D ≠ 0) :
    D * chemotaxisGrowthResidual α D β (innerCoordTransform xStar D U) (D * τ)
        (xStar (D * τ) + D * X) -
      (deriv (fun τ' => U τ' X) τ - deriv (fun Y => deriv (fun Z => U τ Z) Y) X) =
        movingFrameRemainder α β xStar D U τ X := by
  rw [innerCoordTransform_pde_residual hU hUX hUXX hxStar.differentiableAt hα hD, hxStar.deriv,
    movingFrameRemainder_apply]
  field_simp [hD]
  ring

/-- When an outer profile `u` solves `chemotaxisGrowthResidual α D β u = 0` along the moving
front with `x*'(t) = α(t, x*(t))`, its inner profile `U = outerFromInner xStar D u` satisfies
`U_τ - U_{XX} = -movingFrameRemainder`. -/
theorem outerFromInner_heat_residual_of_pde {α : ℝ → ℝ → ℝ} {D : ℝ} {β : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {τ X : ℝ}
    (hU : HasFDerivAt (Function.uncurry (outerFromInner xStar D u)) L (τ, X))
    (hUX : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => outerFromInner xStar D u τ Z) Y)
    (hUXX : DifferentiableAt ℝ (fun Y => deriv (fun Z => outerFromInner xStar D u τ Z) Y) X)
    (hxStar : HasDerivAt xStar (α (D * τ) (xStar (D * τ))) (D * τ))
    (hα : DifferentiableAt ℝ (α (D * τ)) (xStar (D * τ) + D * X))
    (hpde : chemotaxisGrowthResidual α D β u (D * τ) (xStar (D * τ) + D * X) = 0)
    (hD : D ≠ 0) :
    deriv (fun τ' => outerFromInner xStar D u τ' X) τ -
        deriv (fun Y => deriv (fun Z => outerFromInner xStar D u τ Z) Y) X =
      -movingFrameRemainder α β xStar D (outerFromInner xStar D u) τ X := by
  have hres := innerCoordTransform_pde_residual_special β hU hUX hUXX hxStar hα hD
  rw [show innerCoordTransform xStar D (outerFromInner xStar D u) = u by
    funext t x
    exact innerCoordTransform_outerFromInner hD u t x] at hres
  rw [hpde, mul_zero, zero_sub] at hres
  linarith

/-- Explicit uniform `O(D)` bound on `movingFrameRemainder` over a bounded `(τ, X)` set `S`
given local Lipschitz control on `α` in `x` and uniform bounds on `α_x`, `β`, `U`, and `U_X`. -/
theorem abs_movingFrameRemainder_le_of_bounds {α β : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {D Mα Mx Mβ MU MUX R : ℝ}
    (hD : 0 < D)
    (hR : ∀ p ∈ S, |p.2| ≤ R)
    (hLip : ∀ p ∈ S, |α (D * p.1) (xStar (D * p.1) + D * p.2) - α (D * p.1) (xStar (D * p.1))| ≤
      Mα * D * |p.2|)
    (hαx : ∀ p ∈ S, |deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2)| ≤ Mx)
    (hβ : ∀ p ∈ S, |β (D * p.1) (xStar (D * p.1) + D * p.2)| ≤ Mβ)
    (hU : ∀ p ∈ S, |U p.1 p.2| ≤ MU)
    (hUX : ∀ p ∈ S, |deriv (fun Y => U p.1 Y) p.2| ≤ MUX)
    (hMα : 0 ≤ Mα) (hMx : 0 ≤ Mx) (hMβ : 0 ≤ Mβ) (hMU : 0 ≤ MU) (hR0 : 0 ≤ R)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    |movingFrameRemainder α β xStar D U p.1 p.2| ≤
      (Mα * R * MUX + Mx * MU + Mβ * MU * (1 + MU)) * D := by
  rw [movingFrameRemainder_apply]
  have h1 : |-(α (D * p.1) (xStar (D * p.1)) - α (D * p.1) (xStar (D * p.1) + D * p.2)) *
      deriv (fun Y => U p.1 Y) p.2| ≤ Mα * R * MUX * D := by
    have hdiff : |-(α (D * p.1) (xStar (D * p.1)) - α (D * p.1) (xStar (D * p.1) + D * p.2))| ≤
        Mα * D * R := by
      rw [abs_neg, abs_sub_comm]
      exact (hLip p hp).trans (mul_le_mul_of_nonneg_left (hR p hp) (by positivity))
    calc
      |-(α (D * p.1) (xStar (D * p.1)) - α (D * p.1) (xStar (D * p.1) + D * p.2)) *
          deriv (fun Y => U p.1 Y) p.2|
          = |-(α (D * p.1) (xStar (D * p.1)) - α (D * p.1) (xStar (D * p.1) + D * p.2))| *
              |deriv (fun Y => U p.1 Y) p.2| := abs_mul _ _
      _ ≤ (Mα * D * R) * MUX := mul_le_mul hdiff (hUX p hp) (abs_nonneg _) (by positivity)
      _ = Mα * R * MUX * D := by ring
  have h2 : |D * (deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2) * U p.1 p.2 -
      β (D * p.1) (xStar (D * p.1) + D * p.2) * U p.1 p.2 * (1 - U p.1 p.2))| ≤
        (Mx * MU + Mβ * MU * (1 + MU)) * D := by
    have h1u : |1 - U p.1 p.2| ≤ 1 + MU := by
      calc
        |1 - U p.1 p.2| ≤ |1| + |U p.1 p.2| := abs_sub _ _
        _ = 1 + |U p.1 p.2| := by norm_num
        _ ≤ 1 + MU := by linarith [hU p hp]
    have hterm1 : |deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2) * U p.1 p.2| ≤
        Mx * MU := by
      rw [abs_mul]
      exact mul_le_mul (hαx p hp) (hU p hp) (abs_nonneg _) hMx
    have hterm2 : |β (D * p.1) (xStar (D * p.1) + D * p.2) * U p.1 p.2 * (1 - U p.1 p.2)| ≤
        Mβ * MU * (1 + MU) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hβ p hp) (hU p hp) (abs_nonneg _) hMβ) h1u
        (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_pos hD]
    have hsub : |deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2) * U p.1 p.2 -
        β (D * p.1) (xStar (D * p.1) + D * p.2) * U p.1 p.2 * (1 - U p.1 p.2)| ≤
          Mx * MU + Mβ * MU * (1 + MU) :=
      (abs_sub _ _).trans (add_le_add hterm1 hterm2)
    calc
      D * |deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2) * U p.1 p.2 -
          β (D * p.1) (xStar (D * p.1) + D * p.2) * U p.1 p.2 * (1 - U p.1 p.2)|
          ≤ D * (Mx * MU + Mβ * MU * (1 + MU)) := mul_le_mul_of_nonneg_left hsub hD.le
      _ = (Mx * MU + Mβ * MU * (1 + MU)) * D := by ring
  calc
    |-(α (D * p.1) (xStar (D * p.1)) - α (D * p.1) (xStar (D * p.1) + D * p.2)) *
        deriv (fun Y => U p.1 Y) p.2 +
      D * (deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2) * U p.1 p.2 -
        β (D * p.1) (xStar (D * p.1) + D * p.2) * U p.1 p.2 * (1 - U p.1 p.2))|
        ≤ |-(α (D * p.1) (xStar (D * p.1)) - α (D * p.1) (xStar (D * p.1) + D * p.2)) *
            deriv (fun Y => U p.1 Y) p.2| +
          |D * (deriv (fun y => α (D * p.1) y) (xStar (D * p.1) + D * p.2) * U p.1 p.2 -
            β (D * p.1) (xStar (D * p.1) + D * p.2) * U p.1 p.2 * (1 - U p.1 p.2))| :=
        abs_add_le _ _
    _ ≤ Mα * R * MUX * D + (Mx * MU + Mβ * MU * (1 + MU)) * D := add_le_add h1 h2
    _ = (Mα * R * MUX + Mx * MU + Mβ * MU * (1 + MU)) * D := by ring

private theorem exists_movingFrame_coeff_bounds {α β : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S)
    (hα : ContDiff ℝ 1 (Function.uncurry α)) (hβ : Continuous (Function.uncurry β))
    (hxStar : ∀ t, HasDerivAt xStar (α t (xStar t)) t) {D₀ : ℝ} (hD₀ : 0 < D₀) :
    ∃ R Mαx Mβ : ℝ, 0 ≤ R ∧ 0 ≤ Mαx ∧ 0 ≤ Mβ ∧
      (∀ p ∈ S, ‖p‖ ≤ R) ∧
      (∀ D ∈ Set.Ioc 0 D₀, ∀ q ∈ S,
        |α (D * q.1) (xStar (D * q.1) + D * q.2) - α (D * q.1) (xStar (D * q.1))| ≤
          Mαx * D * |q.2| ∧
        |deriv (fun y => α (D * q.1) y) (xStar (D * q.1) + D * q.2)| ≤ Mαx ∧
        |β (D * q.1) (xStar (D * q.1) + D * q.2)| ≤ Mβ) := by
  have hxStarCont : Continuous xStar := continuous_iff_continuousAt.2 fun t =>
    (hxStar t).continuousAt
  obtain ⟨R₀, hR₀⟩ := hS.exists_norm_le
  set R := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have hR : ∀ p ∈ S, ‖p‖ ≤ R := fun p hp => (hR₀ p hp).trans (le_max_left R₀ 0)
  set T₀ := D₀ * R
  have hT₀ : 0 ≤ T₀ := by positivity
  have hImg : IsCompact (xStar '' Set.Icc (-T₀) T₀) := isCompact_Icc.image hxStarCont
  obtain ⟨Rx, hRx⟩ := hImg.isBounded.exists_norm_le
  have hRx0 : 0 ≤ Rx := by
    obtain ⟨y, hy⟩ := (Set.nonempty_Icc.2 (by linarith : -T₀ ≤ T₀)).image xStar
    exact (norm_nonneg y).trans (hRx y hy)
  set X₀ := Rx + D₀ * R
  have hX₀ : 0 ≤ X₀ := by positivity
  set K : Set (ℝ × ℝ) := Set.Icc (-T₀) T₀ ×ˢ Set.Icc (-X₀) X₀
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let αx : ℝ × ℝ → ℝ := fun q => fderiv ℝ (Function.uncurry α) q (0, 1)
  have hαx_cont : Continuous αx := ((hα.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨Mαx, hMαx⟩ := hK.exists_bound_of_continuousOn hαx_cont.continuousOn
  obtain ⟨Mβ, hMβ⟩ := hK.exists_bound_of_continuousOn hβ.continuousOn
  have hMαx0 : 0 ≤ Mαx := by
    have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨by linarith, hT₀⟩, ⟨by linarith, hX₀⟩⟩
    exact (norm_nonneg _).trans (hMαx _ h0K)
  have hMβ0 : 0 ≤ Mβ := by
    have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨by linarith, hT₀⟩, ⟨by linarith, hX₀⟩⟩
    exact (norm_nonneg _).trans (hMβ _ h0K)
  refine ⟨R, Mαx, Mβ, hR0, hMαx0, hMβ0, hR, fun D hD q hq => ?_⟩
  have hDpos : 0 < D := hD.1
  have hDD₀ : D ≤ D₀ := hD.2
  have hq1 : |q.1| ≤ R := (Real.norm_eq_abs q.1 ▸ norm_fst_le q).trans (hR q hq)
  have hq2 : |q.2| ≤ R := (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (hR q hq)
  have hqt : D * q.1 ∈ Set.Icc (-T₀) T₀ := by
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hDpos]
    exact mul_le_mul hDD₀ hq1 (abs_nonneg _) hD₀.le
  have hqx : |xStar (D * q.1)| ≤ Rx := by
    simpa [Real.norm_eq_abs] using hRx (xStar (D * q.1)) ⟨D * q.1, hqt, rfl⟩
  have hqx_tot : |xStar (D * q.1) + D * q.2| ≤ X₀ := by
    calc |xStar (D * q.1) + D * q.2| ≤ |xStar (D * q.1)| + |D * q.2| := abs_add_le _ _
      _ = |xStar (D * q.1)| + D * |q.2| := by rw [abs_mul, abs_of_pos hDpos]
      _ ≤ Rx + D₀ * R := add_le_add hqx (mul_le_mul hDD₀ hq2 (abs_nonneg _) hD₀.le)
  have hqK : (D * q.1, xStar (D * q.1) + D * q.2) ∈ K :=
    ⟨hqt, Set.mem_Icc.2 (abs_le.1 hqx_tot)⟩
  have hdy : ∀ y, deriv (α (D * q.1)) y = αx (D * q.1, y) := fun y =>
    (hasDerivAt_uncurry_snd_of_differentiable (hα.differentiable one_ne_zero (D * q.1, y))).deriv
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := α (D * q.1))
    (fun y _ => (hasDerivAt_uncurry_snd_of_differentiable
      (hα.differentiable one_ne_zero (D * q.1, y))).differentiableAt)
    (fun y hy => by rw [hdy y]; exact hMαx (D * q.1, y) ⟨hqt, hy⟩)
    (convex_Icc (-X₀) X₀)
    (Set.mem_Icc.2 (abs_le.1 (by linarith [hD₀.le, hR0] : |xStar (D * q.1)| ≤ X₀)))
    (Set.mem_Icc.2 (abs_le.1 hqx_tot))
  have hdiff_eq : ‖(xStar (D * q.1) + D * q.2) - xStar (D * q.1)‖ = D * |q.2| := by
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_mul, abs_of_pos hDpos]
  rw [Real.norm_eq_abs, hdiff_eq] at hmvt
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hdy]
    simpa [Real.norm_eq_abs] using hMαx _ hqK
  · simpa [Real.norm_eq_abs] using hMβ _ hqK

/-- When `α` is `C¹`, `β` is continuous, `x*` satisfies `x*'(t) = α(t, x*(t))`, and `U` is `C²`,
the moving-frame heat discrepancy `D * R - (U_τ - U_{XX})` is `O(D)` uniformly over any bounded
set `S` of inner coordinates `(τ, X)` for `D ∈ (0, D₀]`. -/
theorem movingFrame_heat_error_le_of_contDiff {α β : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S)
    (hα : ContDiff ℝ 1 (Function.uncurry α)) (hβ : Continuous (Function.uncurry β))
    (hxStar : ∀ t, HasDerivAt xStar (α t (xStar t)) t)
    (hU : ContDiff ℝ 2 (Function.uncurry U))
    {D₀ : ℝ} (hD₀ : 0 < D₀) :
    ∃ C ≥ 0, ∀ D ∈ Set.Ioc 0 D₀, ∀ p ∈ S,
      |D * chemotaxisGrowthResidual α D β (innerCoordTransform xStar D U) (D * p.1)
          (xStar (D * p.1) + D * p.2) -
        (deriv (fun τ' => U τ' p.2) p.1 - deriv (fun Y => deriv (fun Z => U p.1 Z) Y) p.2)| ≤
          C * D := by
  obtain ⟨R, Mαx, Mβ, hR0, hMαx0, hMβ0, hR, hbd⟩ :=
    exists_movingFrame_coeff_bounds hS hα hβ hxStar hD₀
  set KS : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hKS : IsCompact KS := isCompact_Icc.prod isCompact_Icc
  obtain ⟨MU, hMU⟩ := hKS.exists_bound_of_continuousOn hU.continuous.continuousOn
  let UX : ℝ × ℝ → ℝ := fun q => fderiv ℝ (Function.uncurry U) q (0, 1)
  have hUX_cont : Continuous UX := ((hU.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  obtain ⟨MUX, hMUX⟩ := hKS.exists_bound_of_continuousOn hUX_cont.continuousOn
  have hMU0 : 0 ≤ MU := by
    have h0KS : ((0 : ℝ), (0 : ℝ)) ∈ KS := ⟨⟨by linarith, hR0⟩, ⟨by linarith, hR0⟩⟩
    exact (norm_nonneg _).trans (hMU _ h0KS)
  refine ⟨Mαx * R * MUX + Mαx * MU + Mβ * MU * (1 + MU), by
    have hMUX0 : 0 ≤ MUX := by
      have h0KS : ((0 : ℝ), (0 : ℝ)) ∈ KS := ⟨⟨by linarith, hR0⟩, ⟨by linarith, hR0⟩⟩
      exact (norm_nonneg _).trans (hMUX _ h0KS)
    positivity, fun D hD p hp => ?_⟩
  have hDpos : 0 < D := hD.1
  have hα_deriv : DifferentiableAt ℝ (α (D * p.1)) (xStar (D * p.1) + D * p.2) :=
    (hasDerivAt_uncurry_snd_of_differentiable
      (hα.differentiable one_ne_zero (D * p.1, xStar (D * p.1) + D * p.2))).differentiableAt
  obtain ⟨hUf, hUXp, hUXXp⟩ := contDiffAt_uncurry_props (hU.contDiffAt (x := p))
  have hres := innerCoordTransform_pde_residual_special β hUf hUXp hUXXp (hxStar (D * p.1))
    hα_deriv hDpos.ne'
  rw [hres]
  have hqKS : ∀ q ∈ S, q ∈ KS := fun q hq =>
    ⟨Set.mem_Icc.2 (abs_le.1 ((Real.norm_eq_abs q.1 ▸ norm_fst_le q).trans (hR q hq))),
     Set.mem_Icc.2 (abs_le.1 ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (hR q hq)))⟩
  refine abs_movingFrameRemainder_le_of_bounds hDpos
    (fun q hq => (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (hR q hq))
    (fun q hq => (hbd D hD q hq).1)
    (fun q hq => (hbd D hD q hq).2.1)
    (fun q hq => (hbd D hD q hq).2.2)
    (fun q hq => by simpa [Real.norm_eq_abs, Function.uncurry] using hMU q (hqKS q hq))
    (fun q hq => by
      have hdy : deriv (fun Y => U q.1 Y) q.2 = UX q :=
        (hasDerivAt_uncurry_snd_of_differentiable (hU.differentiable (by norm_num) q)).deriv
      rw [hdy]
      simpa [Real.norm_eq_abs] using hMUX q (hqKS q hq))
    hMαx0 hMαx0 hMβ0 hMU0 hR0 hp

/-- `Asymptotics.IsBigO` statement in `𝓝[>] 0`: at fixed inner coordinates `(τ, X)`, the
moving-frame heat discrepancy `D * R - (U_τ - U_{XX})` is `O(D)` as `D → 0⁺`. -/
theorem isBigO_movingFrame_heat_error {α β : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hα : ContDiff ℝ 1 (Function.uncurry α)) (hβ : Continuous (Function.uncurry β))
    (hxStar : ∀ t, HasDerivAt xStar (α t (xStar t)) t)
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (τ X : ℝ) :
    (fun D => D * chemotaxisGrowthResidual α D β (innerCoordTransform xStar D U) (D * τ)
        (xStar (D * τ) + D * X) -
      (deriv (fun τ' => U τ' X) τ - deriv (fun Y => deriv (fun Z => U τ Z) Y) X)) =O[𝓝[>] 0]
      id := by
  obtain ⟨C, _, hC⟩ := movingFrame_heat_error_le_of_contDiff
    (S := {(τ, X)}) Bornology.isBounded_singleton hα hβ hxStar hU (D₀ := 1) one_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with D hD
  simpa [Real.norm_eq_abs, abs_of_pos hD.1] using hC D hD (τ, X) rfl

/-- Uniform `O(D)` inner heat-equation residual on bounded `(τ, X)` sets for a family `u D` of
exact solutions to `chemotaxisGrowthResidual α D β (u D) = 0` whose inner profiles
`U_D = outerFromInner xStar D (u D)` are twice differentiable and uniformly `C¹`-bounded on `S`. -/
theorem outerFromInner_heat_error_le_of_pde {α β : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S)
    (hα : ContDiff ℝ 1 (Function.uncurry α)) (hβ : Continuous (Function.uncurry β))
    (hxStar : ∀ t, HasDerivAt xStar (α t (xStar t)) t)
    {D₀ MU MUX : ℝ} (hD₀ : 0 < D₀) (hMU : 0 ≤ MU)
    (hreg : ∀ D ∈ Set.Ioc 0 D₀, ∀ p ∈ S,
      DifferentiableAt ℝ (Function.uncurry (outerFromInner xStar D (u D))) p ∧
      (∀ᶠ Y in 𝓝 p.2, DifferentiableAt ℝ (fun Z => outerFromInner xStar D (u D) p.1 Z) Y) ∧
      DifferentiableAt ℝ (fun Y => deriv (fun Z => outerFromInner xStar D (u D) p.1 Z) Y) p.2)
    (hUbd : ∀ D ∈ Set.Ioc 0 D₀, ∀ p ∈ S, |outerFromInner xStar D (u D) p.1 p.2| ≤ MU)
    (hUXbd : ∀ D ∈ Set.Ioc 0 D₀, ∀ p ∈ S,
      |deriv (fun Y => outerFromInner xStar D (u D) p.1 Y) p.2| ≤ MUX)
    (hpde : ∀ D ∈ Set.Ioc 0 D₀, ∀ p ∈ S,
      chemotaxisGrowthResidual α D β (u D) (D * p.1) (xStar (D * p.1) + D * p.2) = 0) :
    ∃ C ≥ 0, ∀ D ∈ Set.Ioc 0 D₀, ∀ p ∈ S,
      |deriv (fun τ' => outerFromInner xStar D (u D) τ' p.2) p.1 -
        deriv (fun Y => deriv (fun Z => outerFromInner xStar D (u D) p.1 Z) Y) p.2| ≤ C * D := by
  obtain ⟨R, Mαx, Mβ, hR0, hMαx0, hMβ0, hR, hbd⟩ :=
    exists_movingFrame_coeff_bounds hS hα hβ hxStar hD₀
  set MUX' := max MUX 0
  refine ⟨Mαx * R * MUX' + Mαx * MU + Mβ * MU * (1 + MU), by
    have h0 : 0 ≤ MUX' := le_max_right MUX 0
    positivity, fun D hD p hp => ?_⟩
  have hDpos : 0 < D := hD.1
  have hpt_reg := hreg D hD p hp
  have hα_pt : DifferentiableAt ℝ (α (D * p.1)) (xStar (D * p.1) + D * p.2) :=
    (hasDerivAt_uncurry_snd_of_differentiable
      (hα.differentiable one_ne_zero (D * p.1, xStar (D * p.1) + D * p.2))).differentiableAt
  have heq := outerFromInner_heat_residual_of_pde hpt_reg.1.hasFDerivAt hpt_reg.2.1 hpt_reg.2.2
    (hxStar (D * p.1)) hα_pt (hpde D hD p hp) hDpos.ne'
  rw [heq, abs_neg]
  refine abs_movingFrameRemainder_le_of_bounds hDpos
    (fun q hq => (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (hR q hq))
    (fun q hq => (hbd D hD q hq).1)
    (fun q hq => (hbd D hD q hq).2.1)
    (fun q hq => (hbd D hD q hq).2.2)
    (fun q hq => hUbd D hD q hq)
    (fun q hq => (hUXbd D hD q hq).trans (le_max_left MUX 0)) hMαx0 hMαx0 hMβ0 hMU hR0 hp

/-- `Asymptotics.IsBigO` statement in `𝓝[>] 0` for exact PDE solutions `u D`:
`U_{D,τ}(τ, X) - U_{D,XX}(τ, X) = O(D)` as `D → 0⁺`. -/
theorem isBigO_outerFromInner_heat_error_of_pde {α β : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {τ X D₀ MU MUX : ℝ}
    (hα : ContDiff ℝ 1 (Function.uncurry α)) (hβ : Continuous (Function.uncurry β))
    (hxStar : ∀ t, HasDerivAt xStar (α t (xStar t)) t) (hD₀ : 0 < D₀) (hMU : 0 ≤ MU)
    (hreg : ∀ D ∈ Set.Ioc 0 D₀,
      DifferentiableAt ℝ (Function.uncurry (outerFromInner xStar D (u D))) (τ, X) ∧
      (∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => outerFromInner xStar D (u D) τ Z) Y) ∧
      DifferentiableAt ℝ (fun Y => deriv (fun Z => outerFromInner xStar D (u D) τ Z) Y) X)
    (hUbd : ∀ D ∈ Set.Ioc 0 D₀, |outerFromInner xStar D (u D) τ X| ≤ MU)
    (hUXbd : ∀ D ∈ Set.Ioc 0 D₀,
      |deriv (fun Y => outerFromInner xStar D (u D) τ Y) X| ≤ MUX)
    (hpde : ∀ D ∈ Set.Ioc 0 D₀,
      chemotaxisGrowthResidual α D β (u D) (D * τ) (xStar (D * τ) + D * X) = 0) :
    (fun D => deriv (fun τ' => outerFromInner xStar D (u D) τ' X) τ -
      deriv (fun Y => deriv (fun Z => outerFromInner xStar D (u D) τ Z) Y) X) =O[𝓝[>] 0] id := by
  obtain ⟨C, _, hC⟩ := outerFromInner_heat_error_le_of_pde (S := {(τ, X)})
    Bornology.isBounded_singleton hα hβ hxStar hD₀ hMU
    (fun D hD _ hp => by subst hp; exact hreg D hD)
    (fun D hD _ hp => by subst hp; exact hUbd D hD)
    (fun D hD _ hp => by subst hp; exact hUXbd D hD)
    (fun D hD _ hp => by subst hp; exact hpde D hD)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hD₀] with D hD
  simpa [Real.norm_eq_abs, abs_of_pos hD.1] using hC D hD (τ, X) rfl

/-! ### Inner similarity heat solution -/

/-- Leading-order inner similarity solution of the 1D heat equation:
`U(X, τ) = (1 + erf(X / (2 * √τ))) / 2`. -/
def innerHeatSol (X τ : ℝ) : ℝ :=
  (1 + TauCeti.Real.erf (X / (2 * Real.sqrt τ))) / 2

/-- Defining equation for `innerHeatSol`. -/
theorem innerHeatSol_def (X τ : ℝ) :
    innerHeatSol X τ = (1 + TauCeti.Real.erf (X / (2 * Real.sqrt τ))) / 2 := rfl

/-- Evaluation lemma for `innerHeatSol`. -/
@[simp, grind =]
theorem innerHeatSol_apply (X τ : ℝ) :
    innerHeatSol X τ = (1 + TauCeti.Real.erf (X / (2 * Real.sqrt τ))) / 2 := rfl

/-- At the moving front `X = 0`, `innerHeatSol` takes the midpoint value `1 / 2`. -/
theorem innerHeatSol_zero_space (τ : ℝ) : innerHeatSol 0 τ = 1 / 2 := by
  simp [innerHeatSol_apply]

/-- Reflection symmetry of `innerHeatSol` around `1 / 2`. -/
theorem innerHeatSol_neg_space (X τ : ℝ) : innerHeatSol (-X) τ = 1 - innerHeatSol X τ := by
  simp only [innerHeatSol_apply, neg_div, TauCeti.Real.erf_neg]
  ring

/-- `innerHeatSol` is strictly positive everywhere. -/
theorem innerHeatSol_pos (X τ : ℝ) : 0 < innerHeatSol X τ := by
  rw [innerHeatSol_apply]
  linarith [TauCeti.Real.neg_one_lt_erf (X / (2 * Real.sqrt τ))]

/-- `innerHeatSol` is strictly bounded above by `1` everywhere. -/
theorem innerHeatSol_lt_one (X τ : ℝ) : innerHeatSol X τ < 1 := by
  rw [innerHeatSol_apply]
  linarith [TauCeti.Real.erf_lt_one (X / (2 * Real.sqrt τ))]

/-- `innerHeatSol` maps into the open interval `(0, 1)`. -/
theorem innerHeatSol_mem_Ioo (X τ : ℝ) : innerHeatSol X τ ∈ Set.Ioo 0 1 :=
  ⟨innerHeatSol_pos X τ, innerHeatSol_lt_one X τ⟩

/-- For `τ > 0`, `X ↦ innerHeatSol X τ` is strictly increasing. -/
theorem strictMono_innerHeatSol_space {τ : ℝ} (hτ : 0 < τ) :
    StrictMono (fun X => innerHeatSol X τ) := fun X₁ X₂ hX => by
  have hden : 0 < 2 * Real.sqrt τ := by positivity
  have hdiv : X₁ / (2 * Real.sqrt τ) < X₂ / (2 * Real.sqrt τ) := div_lt_div_of_pos_right hX hden
  have herf := TauCeti.Real.strictMono_erf hdiv
  simp only [innerHeatSol_apply]
  linarith

/-- For every `τ : ℝ`, `X ↦ innerHeatSol X τ` is monotone nondecreasing. -/
theorem monotone_innerHeatSol_space (τ : ℝ) : Monotone (fun X => innerHeatSol X τ) := by
  by_cases hτ : 0 < τ
  · exact (strictMono_innerHeatSol_space hτ).monotone
  · have hsq : Real.sqrt τ = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 hτ)
    intro X₁ X₂ _
    simp [innerHeatSol_apply, hsq]

/-- For fixed `τ : ℝ`, `X ↦ innerHeatSol X τ` is continuous. -/
@[fun_prop]
theorem continuous_innerHeatSol_space (τ : ℝ) : Continuous (fun X => innerHeatSol X τ) := by
  unfold innerHeatSol
  fun_prop

/-- Joint continuity of `(X, τ) ↦ innerHeatSol X τ` on `ℝ × (0, ∞)`. -/
theorem continuousOn_innerHeatSol :
    ContinuousOn (Function.uncurry innerHeatSol) (Set.univ ×ˢ Set.Ioi 0) := by
  refine ContinuousOn.div_const ?_ 2
  refine continuousOn_const.add ?_
  refine TauCeti.Real.continuous_erf.comp_continuousOn ?_
  refine ContinuousOn.div continuousOn_fst (continuousOn_const.mul continuousOn_snd.sqrt) ?_
  intro p hp
  have hp2 : 0 < p.2 := hp.2
  exact ne_of_gt (by positivity : 0 < 2 * Real.sqrt p.2)

/-- Similarity-variable limit `(1 + erf z) / 2 → 1` as `z → +∞`. -/
theorem tendsto_one_add_erf_div_two_atTop :
    Tendsto (fun z : ℝ => (1 + TauCeti.Real.erf z) / 2) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add TauCeti.Real.tendsto_erf_atTop).div_const 2
  norm_num at h
  exact h

/-- Similarity-variable limit `(1 + erf z) / 2 → 0` as `z → -∞`. -/
theorem tendsto_one_add_erf_div_two_atBot :
    Tendsto (fun z : ℝ => (1 + TauCeti.Real.erf z) / 2) atBot (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add TauCeti.Real.tendsto_erf_atBot).div_const 2
  norm_num at h
  exact h

private theorem tendsto_inv_two_mul_sqrt_nhdsGT_zero :
    Tendsto (fun τ : ℝ => (2 * Real.sqrt τ)⁻¹) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq
        (by simp),
        eventually_nhdsWithin_of_forall fun _ hτ => Real.sqrt_pos.2 hτ⟩
  have h2sqrt : Tendsto (fun τ : ℝ => 2 * Real.sqrt τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hsqrt.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact mul_pos two_pos (Real.sqrt_pos.2 hτ)
  exact tendsto_inv_nhdsGT_zero.comp h2sqrt

/-- For fixed `X > 0`, `innerHeatSol X τ → 1` as `τ → 0⁺`. -/
theorem tendsto_innerHeatSol_nhdsGT_zero_of_pos {X : ℝ} (hX : 0 < X) :
    Tendsto (fun τ => innerHeatSol X τ) (𝓝[>] 0) (𝓝 1) := by
  have harg : Tendsto (fun τ => X / (2 * Real.sqrt τ)) (𝓝[>] 0) atTop := by
    have hmul := tendsto_inv_two_mul_sqrt_nhdsGT_zero.const_mul_atTop hX
    simpa [div_eq_mul_inv] using hmul
  exact tendsto_one_add_erf_div_two_atTop.comp harg

/-- For fixed `X < 0`, `innerHeatSol X τ → 0` as `τ → 0⁺`. -/
theorem tendsto_innerHeatSol_nhdsGT_zero_of_neg {X : ℝ} (hX : X < 0) :
    Tendsto (fun τ => innerHeatSol X τ) (𝓝[>] 0) (𝓝 0) := by
  have harg : Tendsto (fun τ => X / (2 * Real.sqrt τ)) (𝓝[>] 0) atBot := by
    have hmul := tendsto_inv_two_mul_sqrt_nhdsGT_zero.const_mul_atTop_of_neg hX
    simpa [div_eq_mul_inv] using hmul
  exact tendsto_one_add_erf_div_two_atBot.comp harg

/-- Symmetrized Heaviside step function (`1` for `X > 0`, `0` for `X < 0`, `1 / 2` at `X = 0`). -/
def heavisideStep (X : ℝ) : ℝ :=
  if 0 < X then 1 else if X < 0 then 0 else 1 / 2

/-- Defining equation for `heavisideStep`. -/
theorem heavisideStep_def (X : ℝ) :
    heavisideStep X = if 0 < X then 1 else if X < 0 then 0 else 1 / 2 := rfl

/-- Evaluation lemma for `heavisideStep`. -/
@[simp, grind =]
theorem heavisideStep_apply (X : ℝ) :
    heavisideStep X = if 0 < X then 1 else if X < 0 then 0 else 1 / 2 := rfl

/-- Off `X = 0`, `innerHeatSol X τ` recovers the Heaviside step initial condition `1` (`X > 0`)
or `0` (`X < 0`) as `τ → 0⁺`. -/
theorem tendsto_innerHeatSol_nhdsGT_zero_of_ne_zero {X : ℝ} (hX : X ≠ 0) :
    Tendsto (fun τ => innerHeatSol X τ) (𝓝[>] 0) (𝓝 (if 0 < X then (1 : ℝ) else 0)) := by
  rcases lt_or_gt_of_ne hX with hneg | hpos
  · rw [ite_eq_right (not_lt.2 hneg.le)]
    exact tendsto_innerHeatSol_nhdsGT_zero_of_neg hneg
  · rw [ite_eq_left hpos]
    exact tendsto_innerHeatSol_nhdsGT_zero_of_pos hpos

/-- For every `X : ℝ`, `innerHeatSol X τ → heavisideStep X` as `τ → 0⁺`. -/
theorem tendsto_innerHeatSol_nhdsGT_zero (X : ℝ) :
    Tendsto (fun τ => innerHeatSol X τ) (𝓝[>] 0) (𝓝 (heavisideStep X)) := by
  rcases lt_trichotomy X 0 with hneg | rfl | hpos
  · rw [heavisideStep_apply, ite_eq_right (not_lt.2 hneg.le), ite_eq_left hneg]
    exact tendsto_innerHeatSol_nhdsGT_zero_of_neg hneg
  · simp [heavisideStep_apply]
  · rw [heavisideStep_apply, ite_eq_left hpos]
    exact tendsto_innerHeatSol_nhdsGT_zero_of_pos hpos

/-- For fixed `τ > 0`, `innerHeatSol X τ → 1` as `X → +∞`. -/
theorem tendsto_innerHeatSol_atTop {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun X => innerHeatSol X τ) atTop (𝓝 1) := by
  have hden : 0 < 2 * Real.sqrt τ := by positivity
  have harg : Tendsto (fun X : ℝ => X / (2 * Real.sqrt τ)) atTop atTop :=
    tendsto_id.atTop_div_const hden
  exact tendsto_one_add_erf_div_two_atTop.comp harg

/-- For fixed `τ > 0`, `innerHeatSol X τ → 0` as `X → -∞`. -/
theorem tendsto_innerHeatSol_atBot {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun X => innerHeatSol X τ) atBot (𝓝 0) := by
  have hden : 0 < 2 * Real.sqrt τ := by positivity
  have harg : Tendsto (fun X : ℝ => X / (2 * Real.sqrt τ)) atBot atBot := by
    have hmul := tendsto_id.atBot_mul_const (inv_pos.2 hden)
    simpa [div_eq_mul_inv] using hmul
  exact tendsto_one_add_erf_div_two_atBot.comp harg

/-- Time derivative of `innerHeatSol` on `τ > 0`. -/
theorem hasDerivAt_innerHeatSol_time (X : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s => innerHeatSol X s)
      (-(X / (4 * √π * τ * Real.sqrt τ)) * Real.exp (-(X / (2 * Real.sqrt τ)) ^ 2)) τ := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ := Real.hasDerivAt_sqrt hτ.ne'
  have h2sqrt : HasDerivAt (fun s => 2 * Real.sqrt s) (1 / Real.sqrt τ) τ := by
    have h := hsqrt.const_mul 2
    convert h using 1
    ring
  have hden0 : 2 * Real.sqrt τ ≠ 0 := by positivity
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have harg : HasDerivAt (fun s => X / (2 * Real.sqrt s)) (-X / (4 * τ * Real.sqrt τ)) τ := by
    have h := (h2sqrt.inv hden0).const_mul X
    convert h using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp [hτ.ne', Real.sqrt_ne_zero'.2 hτ]
      rw [hsq]
      ring
  have herf : HasDerivAt (fun z : ℝ => (1 + TauCeti.Real.erf z) / 2)
      (1 / √π * Real.exp (-(X / (2 * Real.sqrt τ)) ^ 2)) (X / (2 * Real.sqrt τ)) := by
    have h := ((TauCeti.Real.hasDerivAt_erf (X / (2 * Real.sqrt τ))).const_add 1).div_const 2
    convert h using 1
    ring
  have hcomp := herf.comp τ harg
  convert hcomp using 1
  · funext s; simp [innerHeatSol_apply]
  · have hπ : √π ≠ 0 := by positivity
    field_simp [hπ, hτ.ne', Real.sqrt_ne_zero'.2 hτ]

/-- First spatial derivative of `innerHeatSol` on `τ > 0`. -/
theorem hasDerivAt_innerHeatSol_space (X : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun Y => innerHeatSol Y τ)
      (1 / (2 * √π * Real.sqrt τ) * Real.exp (-(X / (2 * Real.sqrt τ)) ^ 2)) X := by
  have harg : HasDerivAt (fun Y => Y / (2 * Real.sqrt τ)) (1 / (2 * Real.sqrt τ)) X := by
    simpa using (hasDerivAt_id X).div_const (2 * Real.sqrt τ)
  have herf : HasDerivAt (fun z : ℝ => (1 + TauCeti.Real.erf z) / 2)
      (1 / √π * Real.exp (-(X / (2 * Real.sqrt τ)) ^ 2)) (X / (2 * Real.sqrt τ)) := by
    have h := ((TauCeti.Real.hasDerivAt_erf (X / (2 * Real.sqrt τ))).const_add 1).div_const 2
    convert h using 1
    ring
  have hcomp := herf.comp X harg
  convert hcomp using 1
  · funext Y; simp [innerHeatSol_apply]
  · have hπ : √π ≠ 0 := by positivity
    field_simp [hπ, Real.sqrt_ne_zero'.2 hτ]

/-- Second spatial derivative of `innerHeatSol` on `τ > 0`. -/
theorem hasDerivAt_innerHeatSol_space_second (X : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun Y => deriv (fun Z => innerHeatSol Z τ) Y)
      (-(X / (4 * √π * τ * Real.sqrt τ)) * Real.exp (-(X / (2 * Real.sqrt τ)) ^ 2)) X := by
  have hderiv_eq : (fun Y => deriv (fun Z => innerHeatSol Z τ) Y) =
      fun Y => 1 / (2 * √π * Real.sqrt τ) * Real.exp (-(Y / (2 * Real.sqrt τ)) ^ 2) := by
    funext Y
    exact (hasDerivAt_innerHeatSol_space Y hτ).deriv
  rw [hderiv_eq]
  have harg : HasDerivAt (fun Y => Y / (2 * Real.sqrt τ)) (1 / (2 * Real.sqrt τ)) X := by
    simpa using (hasDerivAt_id X).div_const (2 * Real.sqrt τ)
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hsqd : HasDerivAt (fun Y => -(Y / (2 * Real.sqrt τ)) ^ 2) (-X / (2 * τ)) X := by
    have hpow := (harg.pow 2).neg
    convert hpow using 1
    norm_num
    field_simp [hτ.ne', Real.sqrt_ne_zero'.2 hτ]
    rw [hsq]
  have hexp := (hsqd.exp).const_mul (1 / (2 * √π * Real.sqrt τ))
  convert hexp using 1
  have hπ : √π ≠ 0 := by positivity
  field_simp [hπ, hτ.ne', Real.sqrt_ne_zero'.2 hτ]
  ring

/-- `innerHeatSol` satisfies the 1D heat equation `∂_τ U = ∂_{XX} U` for all `τ > 0` and
`X : ℝ`. -/
theorem innerHeatSol_heat_pde (X : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun s => innerHeatSol X s) τ =
      deriv (fun Y => deriv (fun Z => innerHeatSol Z τ) Y) X := by
  rw [(hasDerivAt_innerHeatSol_time X hτ).deriv,
    (hasDerivAt_innerHeatSol_space_second X hτ).deriv]

/-! ### Matched composite solution -/

/-- Matched composite approximation combining the outer characteristic solution `uAn` and the
inner error-function layer across the moving transition front `x*(t)`. -/
def compositeSol (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) : ℝ :=
  if x < xStar t then
    (1 / 2) * uAn (xStar t) t *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
  else
    (1 / 2) * uAn (xStar t) t *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) + uAn x t

/-- Defining equation for `compositeSol`. -/
theorem compositeSol_def (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) :
    compositeSol uAn xStar D t x =
      if x < xStar t then
        (1 / 2) * uAn (xStar t) t *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
      else
        (1 / 2) * uAn (xStar t) t *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) + uAn x t := rfl

/-- Evaluation lemma for `compositeSol`. -/
@[simp, grind =]
theorem compositeSol_apply (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) :
    compositeSol uAn xStar D t x =
      if x < xStar t then
        (1 / 2) * uAn (xStar t) t *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
      else
        (1 / 2) * uAn (xStar t) t *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) + uAn x t := rfl

/-- Left-of-front evaluation of `compositeSol`. -/
theorem compositeSol_of_lt {uAn : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {D t x : ℝ} (hx : x < xStar t) :
    compositeSol uAn xStar D t x =
      (1 / 2) * uAn (xStar t) t *
        (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1) :=
  ite_eq_left hx

/-- Right-of-front evaluation of `compositeSol`. -/
theorem compositeSol_of_le {uAn : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {D t x : ℝ} (hx : xStar t ≤ x) :
    compositeSol uAn xStar D t x =
      (1 / 2) * uAn (xStar t) t *
        (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) + uAn x t :=
  ite_eq_right (not_lt.2 hx)

/-- Value of `compositeSol` exactly on the transition front `x = x*(t)`. -/
theorem compositeSol_at_front (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t : ℝ) :
    compositeSol uAn xStar D t (xStar t) = uAn (xStar t) t / 2 := by
  rw [compositeSol_of_le le_rfl]
  simp [TauCeti.Real.erf_zero]
  ring

/-- Writing `innerHeatSol` in moving-frame coordinates `(X, τ) = ((x - x*(t)) / D, t / D)` gives
the `erf((x - x*(t)) / (2 * √(t D)))` factor of the composite formula (correcting `t / τ` to
`t / D`). -/
theorem innerHeatSol_moving_frame_eq (xStar : ℝ → ℝ) {t D : ℝ} (hD : 0 < D) (x : ℝ) :
    innerHeatSol ((x - xStar t) / D) (t / D) =
      (1 + TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D)))) / 2 := by
  have hsq : D * Real.sqrt (t / D) = Real.sqrt (t * D) := by
    calc
      D * Real.sqrt (t / D) = Real.sqrt (D ^ 2) * Real.sqrt (t / D) := by
        rw [Real.sqrt_sq hD.le]
      _ = Real.sqrt (D ^ 2 * (t / D)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (t * D) := by
        congr 1
        field_simp [hD.ne']
  rw [innerHeatSol_apply, div_div, ← mul_assoc D 2 (Real.sqrt (t / D)), mul_comm D 2,
    mul_assoc 2 D (Real.sqrt (t / D)), hsq]

/-- Matched-asymptotics decomposition of `compositeSol` in terms of `innerHeatSol` and the
outer solution `uAn`. -/
theorem compositeSol_eq_matched_innerHeatSol (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) {t D : ℝ}
    (hD : 0 < D) (x : ℝ) :
    compositeSol uAn xStar D t x =
      uAn (xStar t) t * innerHeatSol ((x - xStar t) / D) (t / D) +
        if x < xStar t then 0 else uAn x t - uAn (xStar t) t := by
  rw [innerHeatSol_moving_frame_eq xStar hD x]
  by_cases hx : x < xStar t
  · rw [compositeSol_of_lt hx, ite_eq_left hx]
    ring
  · rw [compositeSol_of_le (not_lt.1 hx), ite_eq_right hx]
    ring

private theorem tendsto_inv_two_mul_sqrt_mul_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun D : ℝ => (2 * Real.sqrt (t * D))⁻¹) (𝓝[>] 0) atTop := by
  have hmul : Tendsto (fun D : ℝ => t * D) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).mul
        ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with D hD
      exact mul_pos ht hD
  exact tendsto_inv_two_mul_sqrt_nhdsGT_zero.comp hmul

/-- Outer matching limit behind the front (`x < x*(t)`): `compositeSol → 0` as `D → 0⁺`. -/
theorem tendsto_compositeSol_nhdsGT_zero_of_lt (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ)
    {t x : ℝ} (ht : 0 < t) (hx : x < xStar t) :
    Tendsto (fun D => compositeSol uAn xStar D t x) (𝓝[>] 0) (𝓝 0) := by
  have harg : Tendsto (fun D => (x - xStar t) / (2 * Real.sqrt (t * D))) (𝓝[>] 0) atBot := by
    have hmul := (tendsto_inv_two_mul_sqrt_mul_nhdsGT_zero ht).const_mul_atTop_of_neg
      (sub_neg.2 hx)
    simpa [div_eq_mul_inv] using hmul
  have herf := TauCeti.Real.tendsto_erf_atBot.comp harg
  have hlim : Tendsto (fun D => (1 / 2) * uAn (xStar t) t *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1))
      (𝓝[>] 0) (𝓝 ((1 / 2) * uAn (xStar t) t * (-1 + 1))) :=
    tendsto_const_nhds.mul (herf.add tendsto_const_nhds)
  have hlim0 : (1 / 2) * uAn (xStar t) t * (-1 + 1) = 0 := by ring
  rw [hlim0] at hlim
  exact hlim.congr fun D => (compositeSol_of_lt hx).symm

/-- Outer matching limit ahead of the front (`x*(t) < x`): `compositeSol → uAn x t` as `D → 0⁺`. -/
theorem tendsto_compositeSol_nhdsGT_zero_of_gt (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ)
    {t x : ℝ} (ht : 0 < t) (hx : xStar t < x) :
    Tendsto (fun D => compositeSol uAn xStar D t x) (𝓝[>] 0) (𝓝 (uAn x t)) := by
  have harg : Tendsto (fun D => (x - xStar t) / (2 * Real.sqrt (t * D))) (𝓝[>] 0) atTop := by
    have hmul := (tendsto_inv_two_mul_sqrt_mul_nhdsGT_zero ht).const_mul_atTop (sub_pos.2 hx)
    simpa [div_eq_mul_inv] using hmul
  have herf := TauCeti.Real.tendsto_erf_atTop.comp harg
  have hlim : Tendsto (fun D => (1 / 2) * uAn (xStar t) t *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) + uAn x t)
      (𝓝[>] 0) (𝓝 ((1 / 2) * uAn (xStar t) t * (1 - 1) + uAn x t)) :=
    (tendsto_const_nhds.mul (herf.sub tendsto_const_nhds)).add tendsto_const_nhds
  have hlimu : (1 / 2) * uAn (xStar t) t * (1 - 1) + uAn x t = uAn x t := by ring
  rw [hlimu] at hlim
  exact hlim.congr fun D => (compositeSol_of_le hx.le).symm

/-- Matching limit right at the front `x = x*(t)`: `compositeSol → uAn (x*(t)) t / 2` as
`D → 0⁺`. -/
theorem tendsto_compositeSol_nhdsGT_zero_at_front (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun D => compositeSol uAn xStar D t (xStar t)) (𝓝[>] 0)
      (𝓝 (uAn (xStar t) t / 2)) := by
  simp only [compositeSol_at_front]
  exact tendsto_const_nhds

/-- Decomposition of `compositeSol` into a smooth-everywhere `erf` profile plus a jump term
vanishing on `x ≤ x*(t)`. -/
theorem compositeSol_eq_smooth_add_jump (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) :
    compositeSol uAn xStar D t x =
      (1 / 2) * uAn (xStar t) t *
        (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1) +
        if x < xStar t then 0 else uAn x t - uAn (xStar t) t := by
  by_cases hx : x < xStar t
  · rw [compositeSol_of_lt hx, ite_eq_left hx, add_zero]
  · rw [compositeSol_of_le (not_lt.1 hx), ite_eq_right hx]
    ring

/-- Left of the front (`x < x*(t)`), `y ↦ compositeSol uAn xStar D t y` is continuous at `x`
even without continuity assumptions on `uAn`. -/
theorem continuousAt_compositeSol_of_lt (uAn : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) {D t x : ℝ}
    (hx : x < xStar t) : ContinuousAt (fun y => compositeSol uAn xStar D t y) x := by
  have hcont : Continuous fun y => (1 / 2) * uAn (xStar t) t *
      (TauCeti.Real.erf ((y - xStar t) / (2 * Real.sqrt (t * D))) + 1) := by fun_prop
  refine hcont.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (compositeSol_of_lt hy).symm

/-- `y ↦ compositeSol uAn xStar D t y` is continuous across the transition front `x*(t)`
whenever `y ↦ uAn y t` is continuous at `x*(t)`. -/
theorem continuousAt_compositeSol_front {uAn : ℝ → ℝ → ℝ} (xStar : ℝ → ℝ) {D t : ℝ}
    (hu : ContinuousAt (fun y => uAn y t) (xStar t)) :
    ContinuousAt (fun y => compositeSol uAn xStar D t y) (xStar t) := by
  let g : ℝ → ℝ := fun y => (1 / 2) * uAn (xStar t) t *
    (TauCeti.Real.erf ((y - xStar t) / (2 * Real.sqrt (t * D))) + 1)
  have hg : Continuous g := by fun_prop
  have hleft : ContinuousWithinAt (fun y => compositeSol uAn xStar D t y) (Set.Iic (xStar t))
      (xStar t) := by
    refine hg.continuousAt.continuousWithinAt.congr ?_ ?_
    · intro y hy
      rw [compositeSol_eq_smooth_add_jump]
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp [g, hlt]
      · simp [g]
    · simp only [g, compositeSol_at_front, sub_self, zero_div, TauCeti.Real.erf_zero]
      ring
  have hright : ContinuousWithinAt (fun y => compositeSol uAn xStar D t y) (Set.Ici (xStar t))
      (xStar t) := by
    have hsum : ContinuousAt (fun y => g y + (uAn y t - uAn (xStar t) t)) (xStar t) :=
      hg.continuousAt.add (hu.sub continuousAt_const)
    refine hsum.continuousWithinAt.congr ?_ ?_
    · intro y hy
      rw [compositeSol_eq_smooth_add_jump, ite_eq_right (not_lt.2 hy)]
    · simp only [g, compositeSol_at_front, sub_self, zero_div, TauCeti.Real.erf_zero]
      ring
  have hunion := hleft.union hright
  rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  exact hunion

/-- Global spatial continuity of `x ↦ compositeSol uAn xStar D t x` whenever `x ↦ uAn x t` is
continuous on `ℝ`. -/
theorem continuous_compositeSol_space {uAn : ℝ → ℝ → ℝ} (xStar : ℝ → ℝ) {D t : ℝ}
    (hu : Continuous (fun y => uAn y t)) :
    Continuous (fun y => compositeSol uAn xStar D t y) := by
  let g : ℝ → ℝ := fun y => (1 / 2) * uAn (xStar t) t *
    (TauCeti.Real.erf ((y - xStar t) / (2 * Real.sqrt (t * D))) + 1)
  have hg : Continuous g := by fun_prop
  have hIic : ContinuousOn (fun y => compositeSol uAn xStar D t y) (Set.Iic (xStar t)) := by
    refine hg.continuousOn.congr fun y hy => ?_
    rw [compositeSol_eq_smooth_add_jump]
    rcases lt_or_eq_of_le hy with hlt | rfl
    · simp [g, hlt]
    · simp [g]
  have hIci : ContinuousOn (fun y => compositeSol uAn xStar D t y) (Set.Ici (xStar t)) := by
    have hsum : Continuous (fun y => g y + (uAn y t - uAn (xStar t) t)) :=
      hg.add (hu.sub continuous_const)
    refine hsum.continuousOn.congr fun y hy => ?_
    rw [compositeSol_eq_smooth_add_jump, ite_eq_right (not_lt.2 hy)]
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := xStar t)]
  exact hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici

/-! ### Special separable small-`u₀` composite solution -/

/-- Outer small-`u₀` separable approximation `u_an(x, t) = u₀(G(t, x)) e^t f(G(t, x)) / f(x)`. -/
def specialOuterApprox (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u₀ (G t x) * Real.exp t * (f (G t x) / f x)

/-- Defining equation for `specialOuterApprox`. -/
theorem specialOuterApprox_def (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (x t : ℝ) :
    specialOuterApprox u₀ f G x t = u₀ (G t x) * Real.exp t * (f (G t x) / f x) := rfl

/-- Evaluation lemma for `specialOuterApprox`. -/
@[simp, grind =]
theorem specialOuterApprox_apply (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (x t : ℝ) :
    specialOuterApprox u₀ f G x t = u₀ (G t x) * Real.exp t * (f (G t x) / f x) := rfl

/-- Evaluating `specialOuterApprox` at the transition front `x = x*(t)` under `G(t, x*(t)) = 0`
gives `u₀(0) e^t f(0) / f(x*(t))`. -/
theorem specialOuterApprox_at_front {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {t : ℝ}
    (hG : G t (xStar t) = 0) :
    specialOuterApprox u₀ f G (xStar t) t = u₀ 0 * Real.exp t * (f 0 / f (xStar t)) := by
  simp [specialOuterApprox_apply, hG]

/-- Discrepancy with the source expression `u₀(0) e^t f(0) / f(x)`: evaluating `specialOuterApprox`
at `x*(t)` gives `f(x*(t))` in the denominator rather than `f(x)`, so the two differ whenever
`f(x) ≠ f(x*(t))` under nondegeneracy. -/
theorem specialOuterApprox_front_ne_source_rhs {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ}
    {t x : ℝ} (hG : G t (xStar t) = 0) (hu₀ : u₀ 0 ≠ 0) (hf0 : f 0 ≠ 0)
    (hne : f x ≠ f (xStar t)) :
    specialOuterApprox u₀ f G (xStar t) t ≠ u₀ 0 * Real.exp t * (f 0 / f x) := by
  rw [specialOuterApprox_at_front hG]
  intro heq
  have h1 : u₀ 0 * Real.exp t ≠ 0 := mul_ne_zero hu₀ (Real.exp_ne_zero t)
  have h2 : f 0 / f (xStar t) = f 0 / f x := mul_left_cancel₀ h1 heq
  have h3 : (f (xStar t))⁻¹ = (f x)⁻¹ := mul_left_cancel₀ hf0 (by simpa [div_eq_mul_inv] using h2)
  exact hne (inv_injective h3).symm

/-- Repaired composite approximation for the special separable small-`u₀` regime (`α(t, x) = f(x)`,
`β ≡ 1`, `u₀ ≪ 1`), using the front value `u_an(x*(t), t) = u₀(0) e^t f(0) / f(x*(t))`. -/
def specialCompositeSol (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) : ℝ :=
  if x < xStar t then
    (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
  else
    (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) +
      u₀ (G t x) * Real.exp t * (f (G t x) / f x)

/-- Defining equation for `specialCompositeSol`. -/
theorem specialCompositeSol_def (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) :
    specialCompositeSol u₀ f G xStar D t x =
      if x < xStar t then
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
      else
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) +
          u₀ (G t x) * Real.exp t * (f (G t x) / f x) := rfl

/-- Evaluation lemma for `specialCompositeSol`. -/
@[simp, grind =]
theorem specialCompositeSol_apply (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) :
    specialCompositeSol u₀ f G xStar D t x =
      if x < xStar t then
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
      else
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) +
          u₀ (G t x) * Real.exp t * (f (G t x) / f x) := rfl

/-- `specialCompositeSol` agrees identically with `compositeSol (specialOuterApprox u₀ f G)`
whenever `G(t, x*(t)) = 0`. -/
theorem specialCompositeSol_eq_compositeSol {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ}
    {D t : ℝ} (hG : G t (xStar t) = 0) (x : ℝ) :
    specialCompositeSol u₀ f G xStar D t x =
      compositeSol (specialOuterApprox u₀ f G) xStar D t x := by
  simp only [specialCompositeSol_apply, compositeSol_apply, specialOuterApprox_apply, hG]

/-- Front value of `specialCompositeSol` under `G(t, x*(t)) = 0`. -/
theorem specialCompositeSol_at_front {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ} {D t : ℝ}
    (hG : G t (xStar t) = 0) :
    specialCompositeSol u₀ f G xStar D t (xStar t) =
      u₀ 0 * Real.exp t * (f 0 / f (xStar t)) / 2 := by
  rw [specialCompositeSol_eq_compositeSol hG, compositeSol_at_front, specialOuterApprox_at_front hG]

/-- Continuity of `specialCompositeSol` across the moving front `x = x*(t)`. -/
theorem continuousAt_specialCompositeSol_front {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {D t : ℝ} (hG : G t (xStar t) = 0)
    (hu₀ : ContinuousAt u₀ 0) (hf0 : ContinuousAt f 0) (hfx : ContinuousAt f (xStar t))
    (hfne : f (xStar t) ≠ 0) (hGc : ContinuousAt (G t) (xStar t)) :
    ContinuousAt (fun y => specialCompositeSol u₀ f G xStar D t y) (xStar t) := by
  have hu : ContinuousAt (fun y => specialOuterApprox u₀ f G y t) (xStar t) := by
    have h1 : ContinuousAt (fun y => u₀ (G t y)) (xStar t) := hu₀.comp_of_eq hGc hG
    have h2 : ContinuousAt (fun y => f (G t y)) (xStar t) := hf0.comp_of_eq hGc hG
    exact (h1.mul continuousAt_const).mul (h2.div hfx hfne)
  exact (continuousAt_compositeSol_front xStar hu).congr
    (Filter.Eventually.of_forall fun y => (specialCompositeSol_eq_compositeSol hG y).symm)

/-- Left outer matching limit for `specialCompositeSol` as `D → 0⁺`. -/
theorem tendsto_specialCompositeSol_nhdsGT_zero_of_lt {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {t x : ℝ} (hG : G t (xStar t) = 0) (ht : 0 < t) (hx : x < xStar t) :
    Tendsto (fun D => specialCompositeSol u₀ f G xStar D t x) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_compositeSol_nhdsGT_zero_of_lt (specialOuterApprox u₀ f G) xStar ht hx).congr
    fun _ => (specialCompositeSol_eq_compositeSol hG x).symm

/-- Right outer matching limit for `specialCompositeSol` as `D → 0⁺`. -/
theorem tendsto_specialCompositeSol_nhdsGT_zero_of_gt {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {t x : ℝ} (hG : G t (xStar t) = 0) (ht : 0 < t) (hx : xStar t < x) :
    Tendsto (fun D => specialCompositeSol u₀ f G xStar D t x) (𝓝[>] 0)
      (𝓝 (specialOuterApprox u₀ f G x t)) :=
  (tendsto_compositeSol_nhdsGT_zero_of_gt (specialOuterApprox u₀ f G) xStar ht hx).congr
    fun _ => (specialCompositeSol_eq_compositeSol hG x).symm

/-- Source-printed special separable composite expression, carrying `f(x)` in the prefactor
denominator instead of `f(x*(t))`. -/
def sourceSpecialCompositeSol (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (D t x : ℝ) : ℝ :=
  if x < xStar t then
    (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
  else
    (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) *
      (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) +
      u₀ (G t x) * Real.exp t * (f (G t x) / f x)

/-- Defining equation for `sourceSpecialCompositeSol`. -/
theorem sourceSpecialCompositeSol_def (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ)
    (D t x : ℝ) :
    sourceSpecialCompositeSol u₀ f G xStar D t x =
      if x < xStar t then
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
      else
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) +
          u₀ (G t x) * Real.exp t * (f (G t x) / f x) := rfl

/-- Evaluation lemma for `sourceSpecialCompositeSol`. -/
@[simp, grind =]
theorem sourceSpecialCompositeSol_apply (u₀ f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ)
    (D t x : ℝ) :
    sourceSpecialCompositeSol u₀ f G xStar D t x =
      if x < xStar t then
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) + 1)
      else
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) *
          (TauCeti.Real.erf ((x - xStar t) / (2 * Real.sqrt (t * D))) - 1) +
          u₀ (G t x) * Real.exp t * (f (G t x) / f x) := rfl

/-- At `x = x*(t)`, `sourceSpecialCompositeSol` agrees with `specialCompositeSol` whenever
`G(t, x*(t)) = 0`. -/
theorem sourceSpecialCompositeSol_at_front_eq {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {xStar : ℝ → ℝ}
    {D t : ℝ} (hG : G t (xStar t) = 0) :
    sourceSpecialCompositeSol u₀ f G xStar D t (xStar t) =
      specialCompositeSol u₀ f G xStar D t (xStar t) := by
  simp only [sourceSpecialCompositeSol_apply, specialCompositeSol_apply, lt_self_iff_false,
    ↓reduceIte, sub_self, zero_div, TauCeti.Real.erf_zero, hG]

/-- Even with `f(x)` in the prefactor denominator, `sourceSpecialCompositeSol` remains continuous
across `x = x*(t)` whenever `G(t, x*(t)) = 0` and `f(x*(t)) ≠ 0`. -/
theorem continuousAt_sourceSpecialCompositeSol_front {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {D t : ℝ} (hG : G t (xStar t) = 0)
    (hu₀ : ContinuousAt u₀ 0) (hf0 : ContinuousAt f 0) (hfx : ContinuousAt f (xStar t))
    (hfne : f (xStar t) ≠ 0) (hGc : ContinuousAt (G t) (xStar t)) :
    ContinuousAt (fun y => sourceSpecialCompositeSol u₀ f G xStar D t y) (xStar t) := by
  let g : ℝ → ℝ := fun y => (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f y)) *
    (TauCeti.Real.erf ((y - xStar t) / (2 * Real.sqrt (t * D))) + 1)
  have hg : ContinuousAt g (xStar t) := by
    have hfdiv : ContinuousAt (fun y => f 0 / f y) (xStar t) := continuousAt_const.div hfx hfne
    have hpre : ContinuousAt (fun y => (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f y))) (xStar t) :=
      continuousAt_const.mul (continuousAt_const.mul hfdiv)
    have herf : ContinuousAt
        (fun y => TauCeti.Real.erf ((y - xStar t) / (2 * Real.sqrt (t * D))) + 1) (xStar t) := by
      fun_prop
    exact hpre.mul herf
  have h1 : ContinuousAt (fun y => u₀ (G t y)) (xStar t) := hu₀.comp_of_eq hGc hG
  have h2 : ContinuousAt (fun y => f (G t y)) (xStar t) := hf0.comp_of_eq hGc hG
  have hout : ContinuousAt (fun y => specialOuterApprox u₀ f G y t) (xStar t) :=
    (h1.mul continuousAt_const).mul (h2.div hfx hfne)
  have hdiff_cont : ContinuousAt
      (fun y => specialOuterApprox u₀ f G y t - u₀ 0 * Real.exp t * (f 0 / f y)) (xStar t) :=
    hout.sub (continuousAt_const.mul (continuousAt_const.div hfx hfne))
  have hleft : ContinuousWithinAt (fun y => sourceSpecialCompositeSol u₀ f G xStar D t y)
      (Set.Iic (xStar t)) (xStar t) := by
    refine hg.continuousWithinAt.congr ?_ ?_
    · intro y hy
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp [g, sourceSpecialCompositeSol_apply, hlt]
      · simp [g, sourceSpecialCompositeSol_apply, hG]
        ring
    · simp [g, sourceSpecialCompositeSol_apply, hG]
      ring
  have hright : ContinuousWithinAt (fun y => sourceSpecialCompositeSol u₀ f G xStar D t y)
      (Set.Ici (xStar t)) (xStar t) := by
    have hsum : ContinuousAt
        (fun y => g y + (specialOuterApprox u₀ f G y t - u₀ 0 * Real.exp t * (f 0 / f y)))
        (xStar t) := hg.add hdiff_cont
    refine hsum.continuousWithinAt.congr ?_ ?_
    · intro y hy
      simp only [g, sourceSpecialCompositeSol_apply, specialOuterApprox_apply,
        ite_eq_right (not_lt.2 hy)]
      ring
    · simp [g, sourceSpecialCompositeSol_apply, specialOuterApprox_apply, hG]
      ring
  have hunion := hleft.union hright
  rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  exact hunion

/-- Away from the front (`x ≠ x*(t)`), `specialCompositeSol` and `sourceSpecialCompositeSol`
disagree whenever `u₀(0) ≠ 0`, `f(0) ≠ 0`, and `f(x) ≠ f(x*(t))`. -/
theorem specialCompositeSol_ne_sourceSpecialCompositeSol {u₀ f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {xStar : ℝ → ℝ} {D t x : ℝ} (hG : G t (xStar t) = 0) (hx : x ≠ xStar t)
    (hu₀ : u₀ 0 ≠ 0) (hf0 : f 0 ≠ 0) (hne : f x ≠ f (xStar t)) :
    specialCompositeSol u₀ f G xStar D t x ≠ sourceSpecialCompositeSol u₀ f G xStar D t x := by
  have hfront : specialOuterApprox u₀ f G (xStar t) t ≠ u₀ 0 * Real.exp t * (f 0 / f x) :=
    specialOuterApprox_front_ne_source_rhs hG hu₀ hf0 hne
  rw [specialOuterApprox_at_front hG] at hfront
  set z := (x - xStar t) / (2 * Real.sqrt (t * D))
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp only [specialCompositeSol_apply, sourceSpecialCompositeSol_apply, ite_eq_left hlt]
    intro heq
    have hz : TauCeti.Real.erf z + 1 ≠ 0 := by
      linarith [TauCeti.Real.neg_one_lt_erf z]
    have hmul := mul_right_cancel₀ hz heq
    have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    exact hfront (mul_left_cancel₀ h12 hmul)
  · simp only [specialCompositeSol_apply, sourceSpecialCompositeSol_apply, ite_eq_right hgt.not_gt]
    intro heq
    have hcancel : (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f (xStar t))) *
        (TauCeti.Real.erf z - 1) =
        (1 / 2) * (u₀ 0 * Real.exp t * (f 0 / f x)) * (TauCeti.Real.erf z - 1) := by
      linarith
    have hz : TauCeti.Real.erf z - 1 ≠ 0 := by
      linarith [TauCeti.Real.erf_lt_one z]
    have hmul := mul_right_cancel₀ hz hcancel
    have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    exact hfront (mul_left_cancel₀ h12 hmul)

end Papers.arxiv_2210_14217
