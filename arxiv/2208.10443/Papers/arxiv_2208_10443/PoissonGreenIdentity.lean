module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10443.PoissonGreenKernel

/-!
# Planar Green's Third Identity in the Poisson Convention

Formalization of Green's third identity (`arXiv:2208.10443v4`,
`test225.tex`, Section 2.1 `\label{sec:newton}`) in the positive-logarithm Poisson Green's function
convention $G(x, y) = \frac{1}{2\pi}\log\|x - y\|$, together with directional-derivative and
Euclidean bridges and concrete unit-circle Gauss-law witnesses. All declarations live in
`namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Poisson boundary Green flux**: `poissonGreenBoundaryFlux`,
  `neg_doubleLayerKernel_eq_fderiv_planarPoissonGreenC`,
  `poissonGreenBoundaryFlux_eq_fderiv_neg_I_mul`, `poissonGreenBoundaryFlux_toComplex_eq`.
* **Planar Green's third identity (Poisson convention)**: `green_third_identity_poisson`,
  `green_third_identity_poisson_pos`, `green_third_identity_poisson_of_laplacian_eq`.
* **Unit-circle witnesses**: `green_third_identity_poisson_unitCircle_zero`,
  `green_third_identity_poisson_unitCircle_two`,
  `integral_poissonGreenBoundaryFlux_const_one_unitCircle_zero`,
  `integral_poissonGreenBoundaryFlux_const_one_unitCircle_two`.

## Source correspondence

* `test225.tex` (`arXiv:2208.10443v4`):
  - Section 2.1 (`\label{sec:newton}`, Theorem 2.3,
    lines 398–413).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set

/-! ### Section 1: Planar Green's Third Identity (Poisson Convention) -/

section GreenThirdIdentity

/-- Boundary Green flux integrand in the positive-logarithm Poisson convention:
$(G(x, \gamma(t))\,\partial_{n_y}\varphi(\gamma(t)) -
  \partial_{n_y} G(x, \gamma(t))\,\varphi(\gamma(t)))\,\|\gamma'(t)\|$,
equal to `-greenBoundaryFlux φ γ x t`. -/
noncomputable def poissonGreenBoundaryFlux (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) : ℝ :=
  -greenBoundaryFlux φ γ x t

/-- Definitional expansion of `poissonGreenBoundaryFlux`. -/
theorem poissonGreenBoundaryFlux_def (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    poissonGreenBoundaryFlux φ γ x t = -greenBoundaryFlux φ γ x t := rfl

@[simp, grind =]
theorem poissonGreenBoundaryFlux_apply (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    poissonGreenBoundaryFlux φ γ x t = -greenBoundaryFlux φ γ x t := rfl

/-- Directional Fréchet-derivative identification of `-BoundaryElement.doubleLayerKernel x y νy`
with the outward normal derivative $\partial_{\nu_y} G(x, y)$ of `planarPoissonGreenC`. -/
theorem neg_doubleLayerKernel_eq_fderiv_planarPoissonGreenC (x y νy : EuclideanSpace ℝ (Fin 2)) :
    -BoundaryElement.doubleLayerKernel x y νy =
      fderiv ℝ (fun w ↦ planarPoissonGreenC (BoundaryElement.toComplex x) w)
        (BoundaryElement.toComplex y) (BoundaryElement.toComplex νy) := by
  have hfun : (fun w ↦ planarPoissonGreenC (BoundaryElement.toComplex x) w) =
      -(fun w ↦ TauCeti.planarNewtonianKernel (BoundaryElement.toComplex x - w)) :=
    funext fun w ↦ planarPoissonGreenC_eq_neg_planarNewtonianKernel _ w
  rw [hfun, fderiv_neg, neg_apply,
    ← BoundaryElement.doubleLayerKernel_eq_fderiv_planarNewtonianKernel]

/-- Explicit directional-derivative expansion of `poissonGreenBoundaryFlux` along
`-Complex.I * deriv γ t`. -/
theorem poissonGreenBoundaryFlux_eq_fderiv_neg_I_mul (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    poissonGreenBoundaryFlux φ γ x t =
      planarPoissonGreenC x (γ t) * fderiv ℝ φ (γ t) (-Complex.I * deriv γ t) -
        fderiv ℝ (fun w ↦ planarPoissonGreenC x w) (γ t) (-Complex.I * deriv γ t) * φ (γ t) := by
  have hfun : (fun w ↦ planarPoissonGreenC x w) =
      -(fun w ↦ TauCeti.planarNewtonianKernel (x - w)) :=
    funext fun w ↦ planarPoissonGreenC_eq_neg_planarNewtonianKernel x w
  rw [poissonGreenBoundaryFlux_def, greenBoundaryFlux_eq_fderiv_neg_I_mul,
    planarPoissonGreenC_eq_neg_planarNewtonianKernel, hfun, fderiv_neg, neg_apply]
  ring

/-- Euclidean bridge expressing `poissonGreenBoundaryFlux` under `BoundaryElement.toComplex` in
terms of `planarPoissonGreen`, `-BoundaryElement.doubleLayerKernel`, `outerUnitNormalParam`, and
`curveSpeed`. -/
theorem poissonGreenBoundaryFlux_toComplex_eq
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (γ_E : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
        (BoundaryElement.toComplex ∘ γ_E) (BoundaryElement.toComplex x) t =
      (planarPoissonGreen x (γ_E t) *
          fderiv ℝ φ (γ_E t) (BoundaryElement.outerUnitNormalParam (deriv γ_E) t) -
        (-BoundaryElement.doubleLayerKernel x (γ_E t)
          (BoundaryElement.outerUnitNormalParam (deriv γ_E) t)) * φ (γ_E t)) *
        BoundaryElement.curveSpeed (deriv γ_E) t := by
  rw [poissonGreenBoundaryFlux_def, greenBoundaryFlux_toComplex_eq,
    planarPoissonGreen_eq_neg_singleLayerKernel]; ring

private lemma integral_poissonGreenBoundaryFlux_eq_neg (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (a b : ℝ) :
    (∫ t in a..b, poissonGreenBoundaryFlux φ γ x t) =
      -(∫ t in a..b, greenBoundaryFlux φ γ x t) := by
  simp only [poissonGreenBoundaryFlux_def, intervalIntegral.integral_neg]

/-- **Planar Green's third identity** in the Poisson sign convention on the bounded Jordan interior
$D = \mathrm{filledHull}(\gamma([a, b])) \setminus \gamma([a, b])$ of a simple closed absolutely
continuous curve $\gamma : \mathbb{R} \to \mathbb{C}$ on $[a, b]$: for any $\varphi$ of class $C^2$
on an open neighborhood $U \supseteq \mathrm{filledHull}(\gamma([a, b]))$ and any
$x \notin \gamma([a, b])$,
$\mathcal{N}_D[\Delta \varphi](x) = \mathbf{1}_D(x)\,\varphi(x) +
  \mathrm{jordanSign}(\gamma, a, b)\int_a^b \mathrm{poissonGreenBoundaryFlux}(\varphi, \gamma, x,
  t)\,dt$. -/
theorem green_third_identity_poisson
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    planarNewtonianPotential (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))
        (Laplacian.laplacian φ) x =
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
        (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ t in a..b, poissonGreenBoundaryFlux φ γ x t := by
  rw [planarNewtonianPotential_eq_neg_integral,
    green_third_identity_jordan hab hγ hclosed hinj hU hregion hφ hx,
    integral_poissonGreenBoundaryFlux_eq_neg]
  ring

/-- Positively oriented (`TauCeti.Contour.jordanSign γ a b = 1`) specialization of Planar Green's
third identity in the Poisson convention. -/
theorem green_third_identity_poisson_pos
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hjordan : TauCeti.Contour.jordanSign γ a b = 1)
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    planarNewtonianPotential (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))
        (Laplacian.laplacian φ) x =
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
        ∫ t in a..b, poissonGreenBoundaryFlux φ γ x t := by
  rw [green_third_identity_poisson hab hγ hclosed hinj hU hregion hφ hx, hjordan, Int.cast_one,
    one_mul]

/-- Anti-Laplacian form of positively oriented Planar Green's third identity: if $\varphi$ satisfies
$\Delta \varphi = f$ on $D = \mathrm{filledHull}(\gamma([a, b])) \setminus \gamma([a, b])$, then
$\mathcal{N}_D[f](x) = \mathbf{1}_D(x)\,\varphi(x) +
  \int_a^b \mathrm{poissonGreenBoundaryFlux}(\varphi, \gamma, x, t)\,dt$. -/
theorem green_third_identity_poisson_of_laplacian_eq
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ f : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hjordan : TauCeti.Contour.jordanSign γ a b = 1)
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b)
    (hΔ : ∀ z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
      Laplacian.laplacian φ z = f z) :
    planarNewtonianPotential (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) f x =
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
        ∫ t in a..b, poissonGreenBoundaryFlux φ γ x t := by
  have hD_meas : MeasurableSet (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
      |>.measurableSet
  have hpot :
      planarNewtonianPotential (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) f x =
        planarNewtonianPotential (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))
          (Laplacian.laplacian φ) x :=
    setIntegral_congr_fun hD_meas fun z hz ↦ by rw [hΔ z hz]
  rw [hpot]
  exact green_third_identity_poisson_pos hab hγ hclosed hinj hjordan hU hregion hφ hx

/-- Non-vacuity interior witness ($x = 0$) for Planar Green's third identity on the unit disk
`Metric.ball (0 : ℂ) 1` in the Poisson sign convention. -/
theorem green_third_identity_poisson_unitCircle_zero {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    planarNewtonianPotential (Metric.ball (0 : ℂ) 1) (Laplacian.laplacian φ) 0 =
      φ 0 + ∫ t in (0 : ℝ)..1,
        poissonGreenBoundaryFlux φ (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve)
          0 t := by
  rw [planarNewtonianPotential_eq_neg_integral, integral_poissonGreenBoundaryFlux_eq_neg]
  have h := green_third_identity_unitCircle_zero hφ
  simp only [zero_sub] at *; linarith

/-- Non-vacuity exterior witness ($x = 2$) for Planar Green's third identity on the unit disk
`Metric.ball (0 : ℂ) 1` in the Poisson sign convention. -/
theorem green_third_identity_poisson_unitCircle_two {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    planarNewtonianPotential (Metric.ball (0 : ℂ) 1) (Laplacian.laplacian φ) 2 =
      ∫ t in (0 : ℝ)..1,
        poissonGreenBoundaryFlux φ (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve)
          2 t := by
  rw [planarNewtonianPotential_eq_neg_integral, integral_poissonGreenBoundaryFlux_eq_neg,
    green_third_identity_unitCircle_two hφ]

/-- Concrete interior Gauss-law evaluation on the unit circle for $\varphi \equiv 1$ at $x = 0$:
the Poisson boundary flux integral evaluates to `-1`. -/
theorem integral_poissonGreenBoundaryFlux_const_one_unitCircle_zero :
    ∫ t in (0 : ℝ)..1,
      poissonGreenBoundaryFlux (fun _ ↦ (1 : ℝ))
        (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve) 0 t = -1 := by
  rw [integral_poissonGreenBoundaryFlux_eq_neg,
    integral_greenBoundaryFlux_const_one_unitCircle_zero]

/-- Concrete exterior Gauss-law evaluation on the unit circle for $\varphi \equiv 1$ at $x = 2$:
the Poisson boundary flux integral evaluates to `0`. -/
theorem integral_poissonGreenBoundaryFlux_const_one_unitCircle_two :
    ∫ t in (0 : ℝ)..1,
      poissonGreenBoundaryFlux (fun _ ↦ (1 : ℝ))
        (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve) 2 t = 0 := by
  rw [integral_poissonGreenBoundaryFlux_eq_neg,
    integral_greenBoundaryFlux_const_one_unitCircle_two, neg_zero]

end GreenThirdIdentity

end Papers.arxiv_2208_10443
