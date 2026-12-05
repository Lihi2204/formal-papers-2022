module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María F. Natale,
José A. Semitiel, and Domingo A. Tarzia, "Explicit solution for non-classical one-phase Stefan
problem with variable thermal coefficients and two different heat source terms",
arXiv:2201.04436 (v1), https://arxiv.org/abs/2201.04436. Original paper copyright (c) 2022
Julieta Bollati, María F. Natale, José A. Semitiel, and Domingo A. Tarzia, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2201_04436.StefanProblem

/-!
# One-Phase Stefan Problem with a Fixed-Face Boundary-Flux Heat Source

Explicit similarity theory, characteristic-root existence and uniqueness, Kirchhoff integral
representation, boundary regularity analysis, and temperature bounds for the doubly nonlinear
one-phase Stefan problem driven by a non-classical heat source proportional to the spatial heat
flux at the fixed face $x = 0$, following Section 3 of Bollati, Natale, Semitiel, and Tarzia
(`arXiv:2201.04436v1`).

## Main declarations

- **Fixed-face boundary-flux heat source and PDE–ODE reduction**:
  - `PDE.boundaryFluxHeatSource`: non-classical spatially uniform source
    $H_2(x, t) = \frac{\lambda_0}{\sqrt{t}} \partial_x^+ \theta(0, t)$, together with the two-sided
    derivative specialization `PDE.boundaryFluxHeatSource_of_differentiableAt`.
  - `PDE.fluxSourceCoeff`, `PDE.boundaryFluxODERhs`: dimensionless source parameter
    $A = \frac{2 \lambda_0}{\rho c_0 a}$ and constant reduced ODE right-hand side
    $\eta \mapsto A y'(0)$.
  - `PDE.isOnePhaseStefanSol_boundaryFluxSource_iff`: bidirectional equivalence between classical
    similarity solutions of the one-phase Stefan PDE with source $H_2$ and solutions of the reduced
    nonlinear boundary-value ODE problem on $[0, \lambda]$.
- **Characteristic equation, Kirchhoff functional reduction, and explicit solution**:
  - `PDE.boundaryFluxCharFn`, `PDE.boundaryFluxPsi`: characteristic function $\varphi_2(x)$ and
    Kirchhoff right-hand side $\Psi_2(\eta)$.
  - `PDE.IsReducedStefanODESol.boundaryFlux_flux_eq`,
    `PDE.IsReducedStefanODESol.boundaryFlux_derivWithin_zero`,
    `PDE.isReducedStefanODESol_boundaryFlux_iff`: integrating-factor flux formula, initial-slope
    identity, and bidirectional equivalence between the reduced ODE problem and the coupled
    $(\varphi_2, \Psi_2)$ functional problem.
  - `PDE.strictMonoOn_boundaryFluxCharFn`, `PDE.tendsto_boundaryFluxCharFn_atTop`,
    `PDE.boundaryFluxLambda`, `PDE.existsUnique_boundaryFluxLambda`: strict monotonicity and
    coercivity of $\varphi_2$ on $[0, \infty)$, and existence/uniqueness of the root $\lambda > 0$.
  - `PDE.boundaryFluxProfile`, `PDE.exists_unique_boundaryFlux_functional_sol`,
    `PDE.contDiffOn_infty_boundaryFluxProfile_nat`,
    `PDE.not_contDiffOn_two_boundaryFluxProfile_of_lt_one`,
    `PDE.not_contDiffOn_two_boundaryFluxProfile_half`: explicit profile
    $y(\eta) = \Phi^{-1}(\Psi_2(\eta))$, unique solvability with
    $C^1[0, \lambda] \cap C^\infty[0, \lambda)$ regularity for all $p > 0$, $C^\infty[0, \lambda]$
    smoothness for positive integer exponents, and refutation of $C^2[0, \lambda]$ (hence of
    $C^\infty[0, \lambda]$) for $0 < p < 1$.
- **Main PDE existence, uniqueness, temperature bounds, and concrete witnesses**:
  - `PDE.exists_unique_boundaryFlux_stefan_sol`: unconditional existence and uniqueness of the
    classical similarity solution $(\theta, s)$ for all $p > 0$.
  - `PDE.boundaryFluxProfile_mem_Icc`, `PDE.boundaryFluxProfile_mem_Ioo`,
    `PDE.boundaryFlux_temp_bounds`: dimensionless profile bounds $0 \le y(\eta) \le 1$ and strict
    interior liquid-temperature bounds $\theta_f < \theta(x, t) < \theta_0$.
  - `PDE.exists_concrete_boundaryFlux_stefan_witness`,
    `PDE.exists_concrete_smooth_boundaryFlux_stefan_witness`: non-degenerate physical parameter
    instantiations at $p = 3 / 2$ and $p = 2$.

## Source correspondence

- Section 1 `(1.10)` and Section 3 `\label{T}`–`\label{eclambda}`: `PDE.boundaryFluxHeatSource`,
  `PDE.fluxSourceCoeff`, `PDE.boundaryFluxODERhs`, `PDE.isOnePhaseStefanSol_boundaryFluxSource_iff`.
- Section 3, first `\label{ProbAux}` (`lines 364–423`), `\label{7}`, `\label{8}`, `\label{v-eta}`,
  `\label{v-eta1}`, `\label{ec2-11}`, `\label{yprima0}`: `PDE.boundaryFluxCharFn`,
  `PDE.boundaryFluxPsi`, `PDE.IsReducedStefanODESol.boundaryFlux_flux_eq`,
  `PDE.IsReducedStefanODESol.boundaryFlux_derivWithin_zero`,
  `PDE.isReducedStefanODESol_boundaryFlux_iff`.
- Section 3, second `\label{ProbAux}` (`lines 426–450`): `PDE.strictMonoOn_boundaryFluxCharFn`,
  `PDE.tendsto_boundaryFluxCharFn_atTop`, `PDE.boundaryFluxLambda`,
  `PDE.existsUnique_boundaryFluxLambda`, `PDE.boundaryFluxProfile`,
  `PDE.exists_unique_boundaryFlux_functional_sol`, `PDE.contDiffOn_infty_boundaryFluxProfile_nat`,
  `PDE.not_contDiffOn_two_boundaryFluxProfile_half`.
- Section 3 `\label{ExistenciaDirichlet}` (`lines 454–456`):
  `PDE.isOnePhaseStefanSol_boundaryFluxProfile`, `PDE.exists_unique_boundaryFlux_stefan_sol`.
- Section 3 `\label{2.4}` (`lines 459–466`): `PDE.boundaryFluxProfile_mem_Icc`,
  `PDE.boundaryFluxProfile_mem_Ioo`, `PDE.boundaryFlux_temp_bounds`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace Papers.arxiv_2201_04436.PDE

/-! ### 1. Fixed-face boundary-flux heat source and bidirectional PDE–ODE reduction -/

/-- Non-classical spatially uniform heat source controlled by the right-hand spatial temperature
derivative at the fixed face $x = 0$:
$H_2(x, t) = \frac{\lambda_0}{\sqrt{t}} \partial_x^+ \theta(0, t)$. -/
def boundaryFluxHeatSource (lam₀ : ℝ) (θ : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun _ t ↦ (lam₀ / Real.sqrt t) * derivWithin (fun ξ ↦ θ ξ t) (Set.Ici 0) 0
theorem boundaryFluxHeatSource_def (lam₀ : ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    boundaryFluxHeatSource lam₀ θ x t =
      (lam₀ / Real.sqrt t) * derivWithin (fun ξ ↦ θ ξ t) (Set.Ici 0) 0 := rfl
@[simp, grind =]
theorem boundaryFluxHeatSource_apply (lam₀ : ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    boundaryFluxHeatSource lam₀ θ x t =
      (lam₀ / Real.sqrt t) * derivWithin (fun ξ ↦ θ ξ t) (Set.Ici 0) 0 := rfl

/-- When $\xi \mapsto \theta(\xi, t)$ is two-sided differentiable at $0$, `boundaryFluxHeatSource`
coincides with $\frac{\lambda_0}{\sqrt{t}} \partial_x \theta(0, t)$. -/
theorem boundaryFluxHeatSource_of_differentiableAt {lam₀ : ℝ} {θ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hd : DifferentiableAt ℝ (fun ξ ↦ θ ξ t) 0) :
    boundaryFluxHeatSource lam₀ θ x t = (lam₀ / Real.sqrt t) * partialX θ 0 t := by
  rw [boundaryFluxHeatSource_def, partialX_def,
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- Dimensionless boundary-flux heat-source coefficient $A = \frac{2 \lambda_0}{\rho c_0 a}$. -/
def fluxSourceCoeff (lam₀ ρ c₀ a : ℝ) : ℝ := 2 * lam₀ / (ρ * c₀ * a)
theorem fluxSourceCoeff_def (lam₀ ρ c₀ a : ℝ) :
    fluxSourceCoeff lam₀ ρ c₀ a = 2 * lam₀ / (ρ * c₀ * a) := rfl
@[simp, grind =]
theorem fluxSourceCoeff_apply (lam₀ ρ c₀ a : ℝ) :
    fluxSourceCoeff lam₀ ρ c₀ a = 2 * lam₀ / (ρ * c₀ * a) := rfl
/-- Positivity of `fluxSourceCoeff` for positive $\lambda_0$, $\rho$, $c_0$, and $a$. -/
theorem fluxSourceCoeff_pos {lam₀ ρ c₀ a : ℝ}
    (hlam₀ : 0 < lam₀) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (ha : 0 < a) :
    0 < fluxSourceCoeff lam₀ ρ c₀ a := by rw [fluxSourceCoeff_def]; positivity
/-- Nonnegativity of `fluxSourceCoeff` for nonnegative $\lambda_0$, $\rho$, $c_0$, and $a$. -/
theorem fluxSourceCoeff_nonneg {lam₀ ρ c₀ a : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hρ : 0 ≤ ρ) (hc₀ : 0 ≤ c₀) (ha : 0 ≤ a) :
    0 ≤ fluxSourceCoeff lam₀ ρ c₀ a := by rw [fluxSourceCoeff_def]; positivity

/-- Constant right-hand side $\eta \mapsto A y'(0)$ of the reduced nonlinear Stefan ODE associated
with the fixed-face boundary-flux heat source. -/
def boundaryFluxODERhs (A lam : ℝ) (y : ℝ → ℝ) : ℝ → ℝ :=
  fun _ ↦ A * derivWithin y (Set.Icc 0 lam) 0
theorem boundaryFluxODERhs_def (A lam : ℝ) (y : ℝ → ℝ) (η : ℝ) :
    boundaryFluxODERhs A lam y η = A * derivWithin y (Set.Icc 0 lam) 0 := rfl
@[simp, grind =]
theorem boundaryFluxODERhs_apply (A lam : ℝ) (y : ℝ → ℝ) (η : ℝ) :
    boundaryFluxODERhs A lam y η = A * derivWithin y (Set.Icc 0 lam) 0 := rfl

/-- Bidirectional similarity reduction for the fixed-face boundary-flux heat source: for
$\rho, l, k_0, c_0 > 0$, $\theta_f < \theta_0$, $\lambda > 0$, and $y \in C^1([0, \lambda])$, the
similarity pair $(\theta, s)$ solves `IsOnePhaseStefanSol` with source
`boundaryFluxHeatSource lam₀ θ` if and only if $y$ solves `IsReducedStefanODESol` with constant
right-hand side `boundaryFluxODERhs A lam y`, where $a = \sqrt{k_0 / (\rho c_0)}$ and
$A = \frac{2 \lambda_0}{\rho c_0 a}$. -/
theorem isOnePhaseStefanSol_boundaryFluxSource_iff
    {ρ l k₀ c₀ θf θ₀ δ p lam₀ lam : ℝ} {y : ℝ → ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hlam : 0 < lam) (hy : ContDiffOn ℝ 1 y (Set.Icc 0 lam)) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let A := fluxSourceCoeff lam₀ ρ c₀ a
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (boundaryFluxHeatSource lam₀ (similarityTemp θf θ₀ a y))
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) ↔
    IsReducedStefanODESol δ p Ste lam (boundaryFluxODERhs A lam y) y := by
  dsimp only
  have ha : 0 < thermalDiffusivity k₀ ρ c₀ := thermalDiffusivity_pos hk₀ hρ hc₀
  have hy0 : DifferentiableWithinAt ℝ y (Set.Icc 0 lam) 0 :=
    hy.differentiableOn one_ne_zero 0 (left_mem_Icc.mpr hlam.le)
  refine isOnePhaseStefanSol_similarity_iff hρ hl hk₀ hc₀ hθ hlam hy fun t ht x _ ↦ ?_
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [boundaryFluxHeatSource_def, derivWithin_similarityTemp_zero ha ht hlam hy0,
    boundaryFluxODERhs_def, fluxSourceCoeff_def]
  field_simp [hρ.ne', hc₀.ne', ha.ne', ht.ne', hsqrt_ne]
  rw [Real.sq_sqrt ht.le]; ring

/-! ### 2. Characteristic function $\varphi_2$, Kirchhoff $\Psi_2$, and ODE equivalence -/

/-- Characteristic function $\varphi_2(x)$ governing the dimensionless free-boundary parameter
$\lambda > 0$ for the fixed-face boundary-flux heat source, given by
$\frac{\sqrt{\pi} x e^{x^2}}{\mathrm{Ste} (A \int_0^x e^{z^2}\,dz + 1 + \delta)}$ times
$A \int_0^x e^{z^2} (\mathrm{erf}(x) - \mathrm{erf}(z))\,dz + (1 + \delta) \mathrm{erf}(x)$. -/
def boundaryFluxCharFn (Ste δ A x : ℝ) : ℝ :=
  ((Real.sqrt Real.pi * x * Real.exp (x ^ 2)) /
    (Ste * (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2)) + 1 + δ))) *
  (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2) * (TauCeti.Real.erf x - TauCeti.Real.erf z)) +
    (1 + δ) * TauCeti.Real.erf x)
theorem boundaryFluxCharFn_def (Ste δ A x : ℝ) :
    boundaryFluxCharFn Ste δ A x =
      ((Real.sqrt Real.pi * x * Real.exp (x ^ 2)) /
        (Ste * (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2)) + 1 + δ))) *
      (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2) * (TauCeti.Real.erf x - TauCeti.Real.erf z)) +
        (1 + δ) * TauCeti.Real.erf x) := rfl
@[simp, grind =]
theorem boundaryFluxCharFn_apply (Ste δ A x : ℝ) :
    boundaryFluxCharFn Ste δ A x =
      ((Real.sqrt Real.pi * x * Real.exp (x ^ 2)) /
        (Ste * (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2)) + 1 + δ))) *
      (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2) * (TauCeti.Real.erf x - TauCeti.Real.erf z)) +
        (1 + δ) * TauCeti.Real.erf x) := rfl

/-- At the origin $x = 0$, `boundaryFluxCharFn` vanishes. -/
theorem boundaryFluxCharFn_zero (Ste δ A : ℝ) : boundaryFluxCharFn Ste δ A 0 = 0 := by simp
/-- Right-hand side $\Psi_2(\eta)$ of the Kirchhoff functional equation
$\Phi(y(\eta)) = \Psi_2(\eta)$ for the fixed-face boundary-flux heat source. -/
def boundaryFluxPsi (δ p Ste A lam η : ℝ) : ℝ :=
  1 + δ / (p + 1) -
    ((Real.sqrt Real.pi * lam * Real.exp (lam ^ 2)) /
      (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
    (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2) * (TauCeti.Real.erf η - TauCeti.Real.erf z)) +
      (1 + δ) * TauCeti.Real.erf η)
theorem boundaryFluxPsi_def (δ p Ste A lam η : ℝ) :
    boundaryFluxPsi δ p Ste A lam η =
      1 + δ / (p + 1) -
        ((Real.sqrt Real.pi * lam * Real.exp (lam ^ 2)) /
          (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
        (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2) * (TauCeti.Real.erf η - TauCeti.Real.erf z)) +
          (1 + δ) * TauCeti.Real.erf η) := rfl
@[simp, grind =]
theorem boundaryFluxPsi_apply (δ p Ste A lam η : ℝ) :
    boundaryFluxPsi δ p Ste A lam η =
      1 + δ / (p + 1) -
        ((Real.sqrt Real.pi * lam * Real.exp (lam ^ 2)) /
          (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
        (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2) * (TauCeti.Real.erf η - TauCeti.Real.erf z)) +
          (1 + δ) * TauCeti.Real.erf η) := rfl
/-- At $\eta = 0$, `boundaryFluxPsi` evaluates to $1 + \frac{\delta}{p + 1}$. -/
theorem boundaryFluxPsi_zero (δ p Ste A lam : ℝ) :
    boundaryFluxPsi δ p Ste A lam 0 = 1 + δ / (p + 1) := by simp
/-- Evaluating `boundaryFluxPsi` at $\eta = \lambda$ yields
$1 + \frac{\delta}{p + 1} - \varphi_2(\lambda)$. -/
theorem boundaryFluxPsi_self (δ p Ste A lam : ℝ) :
    boundaryFluxPsi δ p Ste A lam lam = 1 + δ / (p + 1) - boundaryFluxCharFn Ste δ A lam := rfl

private def expSqPrim (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, Real.exp (z ^ 2)
private def fluxDenomFactor (δ A x : ℝ) : ℝ := A * expSqPrim x + 1 + δ
private lemma expSqPrim_zero : expSqPrim 0 = 0 := by simp [expSqPrim]
private lemma expSqPrim_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expSqPrim x :=
  intervalIntegral.integral_nonneg hx fun z _ ↦ (Real.exp_pos (z ^ 2)).le
private lemma hasStrictDerivAt_expSqPrim (x : ℝ) :
    HasStrictDerivAt expSqPrim (Real.exp (x ^ 2)) x :=
  (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).integral_hasStrictDerivAt 0 x
private lemma hasDerivAt_expSqPrim (x : ℝ) : HasDerivAt expSqPrim (Real.exp (x ^ 2)) x :=
  (hasStrictDerivAt_expSqPrim x).hasDerivAt
private lemma contDiff_expSqPrim : ContDiff ℝ ∞ expSqPrim := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_expSqPrim x).differentiableAt, ?_⟩
  rw [show deriv expSqPrim = fun x ↦ Real.exp (x ^ 2) from
    funext fun x ↦ (hasDerivAt_expSqPrim x).deriv]
  fun_prop
private lemma fluxDenomFactor_pos {δ A x : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    0 < fluxDenomFactor δ A x := by
  have h1 : 0 ≤ A * expSqPrim x := mul_nonneg hA (expSqPrim_nonneg hx)
  dsimp [fluxDenomFactor]; linarith
private lemma hasDerivAt_fluxDenomFactor (δ A x : ℝ) :
    HasDerivAt (fluxDenomFactor δ A) (A * Real.exp (x ^ 2)) x :=
  (((hasDerivAt_expSqPrim x).const_mul A).add_const (1 + δ)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by dsimp [fluxDenomFactor]; ring)

private lemma erf_conv_exp_sq_eq (u : ℝ) :
    (∫ z in (0 : ℝ)..u, Real.exp (z ^ 2) * (TauCeti.Real.erf u - TauCeti.Real.erf z)) =
      TauCeti.Real.erf u * expSqPrim u -
        ∫ z in (0 : ℝ)..u, Real.exp (z ^ 2) * TauCeti.Real.erf z := by
  have hint1 : IntervalIntegrable (fun z : ℝ ↦ Real.exp (z ^ 2)) MeasureTheory.volume 0 u :=
    (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).intervalIntegrable 0 u
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ Real.exp (z ^ 2) * TauCeti.Real.erf z)
      MeasureTheory.volume 0 u :=
    (by fun_prop : Continuous fun z : ℝ ↦
      Real.exp (z ^ 2) * TauCeti.Real.erf z).intervalIntegrable 0 u
  have heq : (fun z ↦ Real.exp (z ^ 2) * (TauCeti.Real.erf u - TauCeti.Real.erf z)) =
      fun z ↦ TauCeti.Real.erf u * Real.exp (z ^ 2) -
        Real.exp (z ^ 2) * TauCeti.Real.erf z := by ext z; ring
  rw [heq, intervalIntegral.integral_sub (hint1.const_mul _) hint2,
    intervalIntegral.integral_const_mul, expSqPrim]
private lemma hasStrictDerivAt_erf_conv_exp_sq (η : ℝ) :
    HasStrictDerivAt
      (fun u ↦ ∫ z in (0 : ℝ)..u, Real.exp (z ^ 2) * (TauCeti.Real.erf u - TauCeti.Real.erf z))
      ((2 / Real.sqrt Real.pi) * Real.exp (-η ^ 2) * expSqPrim η) η := by
  have h1 := (TauCeti.Real.hasStrictDerivAt_erf η).mul (hasStrictDerivAt_expSqPrim η)
  have h2 : HasStrictDerivAt (fun u ↦ ∫ z in (0 : ℝ)..u, Real.exp (z ^ 2) * TauCeti.Real.erf z)
      (Real.exp (η ^ 2) * TauCeti.Real.erf η) η :=
    (by fun_prop : Continuous fun z : ℝ ↦
      Real.exp (z ^ 2) * TauCeti.Real.erf z).integral_hasStrictDerivAt 0 η
  exact ((h1.sub h2).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (erf_conv_exp_sq_eq u).symm)).congr_deriv (by ring)

/-- Strict derivative of `boundaryFluxPsi` at every $\eta \in \mathbb{R}$, equal to
$-\frac{2 \lambda e^{\lambda^2}}{\mathrm{Ste} (A \int_0^\lambda e^{z^2}\,dz + 1 + \delta)}
e^{-\eta^2} \left(A \int_0^\eta e^{z^2}\,dz + 1 + \delta\right)$. -/
theorem hasStrictDerivAt_boundaryFluxPsi (δ p Ste A lam η : ℝ) :
    HasStrictDerivAt (boundaryFluxPsi δ p Ste A lam)
      (-((2 * lam * Real.exp (lam ^ 2)) /
          (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
        Real.exp (-η ^ 2) * (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2)) + 1 + δ)) η := by
  let K := (Real.sqrt Real.pi * lam * Real.exp (lam ^ 2)) /
    (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))
  have hconv := (hasStrictDerivAt_erf_conv_exp_sq η).const_mul A
  have herf := (TauCeti.Real.hasStrictDerivAt_erf η).const_mul (1 + δ)
  have hsum := ((hasStrictDerivAt_const η (1 + δ / (p + 1))).sub ((hconv.add herf).const_mul K))
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  dsimp [K, expSqPrim]; field_simp [hπ]; ring
/-- Two-sided derivative of `boundaryFluxPsi` at every $\eta \in \mathbb{R}$. -/
theorem hasDerivAt_boundaryFluxPsi (δ p Ste A lam η : ℝ) :
    HasDerivAt (boundaryFluxPsi δ p Ste A lam)
      (-((2 * lam * Real.exp (lam ^ 2)) /
          (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
        Real.exp (-η ^ 2) * (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2)) + 1 + δ)) η :=
  (hasStrictDerivAt_boundaryFluxPsi δ p Ste A lam η).hasDerivAt
/-- Global $C^\infty$ smoothness of `boundaryFluxPsi` on $\mathbb{R}$. -/
theorem contDiff_boundaryFluxPsi (δ p Ste A lam : ℝ) :
    ContDiff ℝ ∞ (boundaryFluxPsi δ p Ste A lam) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun η ↦ (hasDerivAt_boundaryFluxPsi δ p Ste A lam η).differentiableAt, ?_⟩
  have hder : deriv (boundaryFluxPsi δ p Ste A lam) =
      fun η ↦ -((2 * lam * Real.exp (lam ^ 2)) /
        (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
        Real.exp (-η ^ 2) * (A * expSqPrim η + 1 + δ) :=
    funext fun η ↦ (hasDerivAt_boundaryFluxPsi δ p Ste A lam η).deriv
  rw [hder]; have hprim := contDiff_expSqPrim; fun_prop

private lemma intervalIntegrable_boundaryFluxODERhs_mul_exp (A lam : ℝ) (y : ℝ → ℝ) :
    IntervalIntegrable
      (fun ξ ↦ boundaryFluxODERhs A lam y ξ * Real.exp (ξ ^ 2)) MeasureTheory.volume 0 lam := by
  simp_rw [boundaryFluxODERhs_def]
  exact (continuous_const.mul (by fun_prop)).intervalIntegrable 0 lam
private lemma integral_boundaryFluxODERhs_erf_conv (A lam η : ℝ) (y : ℝ → ℝ) :
    (∫ ξ in (0 : ℝ)..η, boundaryFluxODERhs A lam y ξ * Real.exp (ξ ^ 2) *
      (TauCeti.Real.erf η - TauCeti.Real.erf ξ)) =
      (A * derivWithin y (Set.Icc 0 lam) 0) *
        ∫ z in (0 : ℝ)..η, Real.exp (z ^ 2) * (TauCeti.Real.erf η - TauCeti.Real.erf z) := by
  simp_rw [boundaryFluxODERhs_def, mul_assoc (A * derivWithin y (Set.Icc 0 lam) 0)]
  rw [intervalIntegral.integral_const_mul]

namespace IsReducedStefanODESol
variable {δ p Ste A lam : ℝ} {y : ℝ → ℝ}

/-- First-integral flux identity on $[0, \lambda]$ for the fixed-face boundary-flux heat source:
$(1 + \delta y(\eta)^p) y'(\eta) =
e^{-\eta^2} y'(0) \left(A \int_0^\eta e^{z^2}\,dz + 1 + \delta\right)$. -/
theorem boundaryFlux_flux_eq
    (h : IsReducedStefanODESol δ p Ste lam (boundaryFluxODERhs A lam y) y)
    (hp : 0 < p) {η : ℝ} (hη : η ∈ Set.Icc 0 lam) :
    (1 + δ * y η ^ p) * derivWithin y (Set.Icc 0 lam) η =
      Real.exp (-η ^ 2) * derivWithin y (Set.Icc 0 lam) 0 *
        (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2)) + 1 + δ) := by
  have hflux := h.flux_eq_of_derivWithin_zero hp
    (intervalIntegrable_boundaryFluxODERhs_mul_exp A lam y) hη
  simp only [boundaryFluxODERhs_def, intervalIntegral.integral_const_mul] at hflux
  rw [hflux]; ring
/-- Initial-slope formula at $\eta = 0$ for the fixed-face boundary-flux reduced ODE problem:
$y'(0) = -\frac{2 \lambda e^{\lambda^2}}{\mathrm{Ste} (A \int_0^\lambda e^{z^2}\,dz + 1 + \delta)}$.
-/
theorem boundaryFlux_derivWithin_zero
    (h : IsReducedStefanODESol δ p Ste lam (boundaryFluxODERhs A lam y) y)
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    derivWithin y (Set.Icc 0 lam) 0 =
      -(2 * lam * Real.exp (lam ^ 2)) /
        (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ)) := by
  have h0 := h.one_add_mul_derivWithin_zero hp
    (intervalIntegrable_boundaryFluxODERhs_mul_exp A lam y)
  simp only [boundaryFluxODERhs_def, intervalIntegral.integral_const_mul] at h0
  have hW : 0 < A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ :=
    fluxDenomFactor_pos hδ hA h.lam_pos.le
  have hlin : (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ) *
      derivWithin y (Set.Icc 0 lam) 0 = -(2 * lam / Ste) * Real.exp (lam ^ 2) := by linarith
  rw [eq_div_iff (mul_pos hSte hW).ne']; field_simp [hSte.ne'] at hlin ⊢; linarith
end IsReducedStefanODESol

/-- Bidirectional equivalence between the reduced nonlinear boundary-value ODE problem with
right-hand side $A y'(0)$ and the coupled characteristic-root / Kirchhoff functional equations
$\varphi_2(\lambda) = 1 + \frac{\delta}{p + 1}$ and
$y(\eta) \left(1 + \frac{\delta}{p + 1} y(\eta)^p\right) = \Psi_2(\eta)$ on $[0, \lambda]$. -/
theorem isReducedStefanODESol_boundaryFlux_iff {δ p Ste A lam : ℝ} {y : ℝ → ℝ}
    (hp : 0 < p) (hδ : 0 ≤ δ) (hSte : 0 < Ste) (hA : 0 ≤ A) (hlam : 0 < lam)
    (hy_reg : ContDiffOn ℝ 1 y (Set.Icc 0 lam)) (hy_nonneg : ∀ η ∈ Set.Icc 0 lam, 0 ≤ y η) :
    IsReducedStefanODESol δ p Ste lam (boundaryFluxODERhs A lam y) y ↔
      boundaryFluxCharFn Ste δ A lam = 1 + δ / (p + 1) ∧ ∀ η ∈ Set.Icc 0 lam,
        y η * (1 + (δ / (p + 1)) * y η ^ p) = boundaryFluxPsi δ p Ste A lam η := by
  have hint := intervalIntegrable_boundaryFluxODERhs_mul_exp A lam y
  have hW_pos : 0 < A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ :=
    fluxDenomFactor_pos hδ hA hlam.le
  constructor
  · intro hsol
    have hy'0 := hsol.boundaryFlux_derivWithin_zero hδ hp hSte hA
    have hfunc : ∀ η ∈ Set.Icc 0 lam,
        y η * (1 + (δ / (p + 1)) * y η ^ p) = boundaryFluxPsi δ p Ste A lam η := fun η hη ↦ by
      have hphi := hsol.kirchhoffPhi_eq_of_derivWithin_zero hp hint hη
      rw [kirchhoffPhi_eq_mul hp (hy_nonneg η hη), integral_boundaryFluxODERhs_erf_conv,
        hy'0] at hphi
      rw [hphi, boundaryFluxPsi_def]; field_simp [(mul_pos hSte hW_pos).ne']; ring
    have hlam_eq := hfunc lam (right_mem_Icc.mpr hlam.le)
    rw [hsol.eval_lam, zero_mul, boundaryFluxPsi_self] at hlam_eq
    exact ⟨by linarith, hfunc⟩
  · rintro ⟨hchar, hfunc⟩
    have hphi_psi : ∀ η ∈ Set.Icc 0 lam,
        kirchhoffPhi δ p (y η) = boundaryFluxPsi δ p Ste A lam η := fun η hη ↦ by
      rw [kirchhoffPhi_eq_mul hp (hy_nonneg η hη), hfunc η hη]
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 lam := left_mem_Icc.mpr hlam.le
    have hy0 : y 0 = 1 := by
      have h0 := hphi_psi 0 h0_mem; rw [boundaryFluxPsi_zero, ← kirchhoffPhi_one δ p] at h0
      have hinv := congrArg (kirchhoffPhiInv δ p) h0
      rwa [kirchhoffPhiInv_kirchhoffPhi hδ hp (hy_nonneg 0 h0_mem),
        kirchhoffPhiInv_kirchhoffPhi hδ hp zero_le_one] at hinv
    have hy'0 : derivWithin y (Set.Icc 0 lam) 0 = -(2 * lam * Real.exp (lam ^ 2)) /
        (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ)) := by
      have hlhs := (hasDerivAt_kirchhoffPhi (δ := δ) hp).comp_hasDerivWithinAt 0
        (hy_reg.differentiableOn one_ne_zero 0 h0_mem).hasDerivWithinAt
      have hrhs := ((hasDerivAt_boundaryFluxPsi δ p Ste A lam 0).hasDerivWithinAt
        (s := Set.Icc 0 lam)).congr (fun η hη ↦ hphi_psi η hη) (hphi_psi 0 h0_mem)
      have heq := (uniqueDiffOn_Icc hlam 0 h0_mem).eq_deriv _ hlhs hrhs
      have h0_sq : -(0 : ℝ) ^ 2 = 0 := by norm_num
      rw [hy0, Real.one_rpow, mul_one, h0_sq, Real.exp_zero, mul_one,
        intervalIntegral.integral_same, mul_zero, zero_add, ← neg_div] at heq
      exact mul_right_cancel₀ (by linarith : 1 + δ ≠ 0) (by linarith)
    have hC_eq : (2 * lam / Ste) * Real.exp (lam ^ 2) +
        (∫ ξ in (0 : ℝ)..lam, boundaryFluxODERhs A lam y ξ * Real.exp (ξ ^ 2)) =
        ((2 * lam * Real.exp (lam ^ 2)) /
          (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) * (1 + δ) := by
      simp only [boundaryFluxODERhs_def, intervalIntegral.integral_const_mul, hy'0]
      field_simp [hSte.ne', hW_pos.ne']; ring
    have hphi_ode : ∀ η ∈ Set.Icc 0 lam, kirchhoffPhi δ p (y η) =
        1 + δ / (p + 1) - (Real.sqrt Real.pi * TauCeti.Real.erf η / 2) * ((2 * lam / Ste) *
          Real.exp (lam ^ 2) + ∫ ξ in (0 : ℝ)..lam, boundaryFluxODERhs A lam y ξ * Real.exp (ξ ^ 2))
          + (Real.sqrt Real.pi / 2) * ∫ ξ in (0 : ℝ)..η, boundaryFluxODERhs A lam y ξ *
            Real.exp (ξ ^ 2) * (TauCeti.Real.erf η - TauCeti.Real.erf ξ) := fun η hη ↦ by
      rw [hphi_psi η hη, boundaryFluxPsi_def, hC_eq, integral_boundaryFluxODERhs_erf_conv, hy'0]
      field_simp [(mul_pos hSte hW_pos).ne']; ring
    have hchar_ode : (Real.sqrt Real.pi / Ste) * lam * TauCeti.Real.erf lam * Real.exp (lam ^ 2) +
        (Real.sqrt Real.pi / 2) * (∫ ξ in (0 : ℝ)..lam,
          boundaryFluxODERhs A lam y ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
        1 + δ / (p + 1) := by
      have hconv_lam := erf_conv_exp_sq_eq lam; rw [expSqPrim] at hconv_lam
      have hc := hchar; rw [boundaryFluxCharFn_def, hconv_lam] at hc
      simp only [boundaryFluxODERhs_def]
      have hint_erf : (∫ ξ in (0 : ℝ)..lam,
          A * derivWithin y (Set.Icc 0 lam) 0 * Real.exp (ξ ^ 2) * TauCeti.Real.erf ξ) =
          (A * derivWithin y (Set.Icc 0 lam) 0) *
            ∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2) * TauCeti.Real.erf z := by
        simp_rw [mul_assoc (A * derivWithin y (Set.Icc 0 lam) 0)]
        rw [intervalIntegral.integral_const_mul]
      rw [hint_erf, hy'0]; field_simp [hSte.ne', hW_pos.ne'] at hc ⊢; linarith
    exact isReducedStefanODESol_of_kirchhoffPhi_eq hδ hp hlam hy_reg hy_nonneg hint
      continuousOn_const hchar_ode hphi_ode

/-! ### 3. Monotonicity and coercivity of $\varphi_2$ and unique root $\lambda$ -/

private def fluxNumerPrim (δ A x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, Real.exp (-ξ ^ 2) * fluxDenomFactor δ A ξ
private lemma fluxNumerPrim_nonneg {δ A x : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    0 ≤ fluxNumerPrim δ A x :=
  intervalIntegral.integral_nonneg hx fun ξ hξ ↦
    mul_nonneg (Real.exp_pos (-ξ ^ 2)).le (fluxDenomFactor_pos hδ hA hξ.1).le
private lemma hasDerivAt_fluxNumerPrim (δ A x : ℝ) :
    HasDerivAt (fluxNumerPrim δ A) (Real.exp (-x ^ 2) * fluxDenomFactor δ A x) x := by
  have hcont : Continuous fun ξ : ℝ ↦ Real.exp (-ξ ^ 2) * fluxDenomFactor δ A ξ := by
    have hprim := contDiff_expSqPrim.continuous; dsimp [fluxDenomFactor]; fun_prop
  exact (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
private lemma boundaryFluxCharFn_eq_aux {Ste δ A x : ℝ} (hx : 0 ≤ x) :
    boundaryFluxCharFn Ste δ A x =
      (2 / Ste) * ((x * Real.exp (x ^ 2) * fluxNumerPrim δ A x) / fluxDenomFactor δ A x) := by
  have hint_exp : IntervalIntegrable (fun z : ℝ ↦ Real.exp (z ^ 2)) MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).intervalIntegrable 0 x
  have hfub := erf_fubini_identity hx hint_exp
  have hsplit : fluxNumerPrim δ A x =
      A * (∫ ξ in (0 : ℝ)..x, Real.exp (-ξ ^ 2) * ∫ z in (0 : ℝ)..ξ, Real.exp (z ^ 2)) +
        (1 + δ) * (∫ ξ in (0 : ℝ)..x, Real.exp (-ξ ^ 2)) := by
    have hp := contDiff_expSqPrim.continuous
    have h1 : IntervalIntegrable (fun ξ : ℝ ↦ A * (Real.exp (-ξ ^ 2) * expSqPrim ξ))
        MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
    have h2 : IntervalIntegrable (fun ξ : ℝ ↦ (1 + δ) * Real.exp (-ξ ^ 2))
        MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
    have heq : (fun ξ ↦ Real.exp (-ξ ^ 2) * fluxDenomFactor δ A ξ) =
        fun ξ ↦ A * (Real.exp (-ξ ^ 2) * expSqPrim ξ) + (1 + δ) * Real.exp (-ξ ^ 2) := by
      ext ξ; dsimp [fluxDenomFactor]; ring
    rw [fluxNumerPrim, heq, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
  rw [← hfub, integral_exp_neg_sq] at hsplit
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [boundaryFluxCharFn_def]
  change ((Real.sqrt Real.pi * x * Real.exp (x ^ 2)) / (Ste * fluxDenomFactor δ A x)) *
      (A * (∫ z in (0 : ℝ)..x, Real.exp (z ^ 2) * (TauCeti.Real.erf x - TauCeti.Real.erf z)) +
        (1 + δ) * TauCeti.Real.erf x) =
    (2 / Ste) * ((x * Real.exp (x ^ 2) * fluxNumerPrim δ A x) / fluxDenomFactor δ A x)
  rw [hsplit]; field_simp [hπ]
private lemma mul_exp_sq_le_one_add_two_sq_mul_expSqPrim {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (x ^ 2) ≤ (1 + 2 * x ^ 2) * expSqPrim x := by
  let q : ℝ → ℝ := fun u ↦ (1 + 2 * u ^ 2) * expSqPrim u - u * Real.exp (u ^ 2)
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (4 * u * expSqPrim u) u := fun u ↦ by
    have hpoly : HasDerivAt (fun v : ℝ ↦ 1 + 2 * v ^ 2) (4 * u) u :=
      ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul 2)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (v ^ 2)) (Real.exp (u ^ 2) * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).exp
    exact ((hpoly.mul (hasDerivAt_expSqPrim u)).sub ((hasDerivAt_id u).mul hexp)).congr_deriv
      (by dsimp; ring)
  have hmono : MonotoneOn q (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hq_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hq_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hq_deriv u).deriv]
    exact mul_nonneg (by linarith) (expSqPrim_nonneg hu.le)
  have hq0 : q 0 ≤ q x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  have h0 : q 0 = 0 := by simp [q, expSqPrim_zero]
  rw [h0] at hq0; dsimp [q] at hq0; linarith
private lemma hasDerivAt_charCore {δ A x : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    ∃ d : ℝ, x ≤ d ∧
      HasDerivAt (fun u ↦ (u * Real.exp (u ^ 2) * fluxNumerPrim δ A u) / fluxDenomFactor δ A u)
        d x := by
  have hW_pos : 0 < fluxDenomFactor δ A x := fluxDenomFactor_pos hδ hA hx
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).exp
  have hxexp : HasDerivAt (fun u : ℝ ↦ u * Real.exp (u ^ 2))
      ((1 + 2 * x ^ 2) * Real.exp (x ^ 2)) x :=
    ((hasDerivAt_id x).mul hexp).congr_deriv (by dsimp; ring)
  have hnum : HasDerivAt (fun u ↦ u * Real.exp (u ^ 2) * fluxNumerPrim δ A u)
      ((1 + 2 * x ^ 2) * Real.exp (x ^ 2) * fluxNumerPrim δ A x + x * fluxDenomFactor δ A x) x := by
    refine (hxexp.mul (hasDerivAt_fluxNumerPrim δ A x)).congr_deriv ?_
    have hcancel : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (1 + 2 * x ^ 2) * Real.exp (x ^ 2) * fluxNumerPrim δ A x +
          x * Real.exp (x ^ 2) * (Real.exp (-x ^ 2) * fluxDenomFactor δ A x)
        = (1 + 2 * x ^ 2) * Real.exp (x ^ 2) * fluxNumerPrim δ A x +
            x * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) * fluxDenomFactor δ A x := by ring
      _ = (1 + 2 * x ^ 2) * Real.exp (x ^ 2) * fluxNumerPrim δ A x +
            x * fluxDenomFactor δ A x := by rw [hcancel, mul_one]
  refine ⟨_, ?_, hnum.div (hasDerivAt_fluxDenomFactor δ A x) hW_pos.ne'⟩
  have hkey : A * x * Real.exp (x ^ 2) ≤ (1 + 2 * x ^ 2) * fluxDenomFactor δ A x := by
    have haux := mul_le_mul_of_nonneg_left (mul_exp_sq_le_one_add_two_sq_mul_expSqPrim hx) hA
    have h1δ : 0 ≤ (1 + 2 * x ^ 2) * (1 + δ) := by positivity
    dsimp [fluxDenomFactor]; linarith
  have hprod_nonneg : 0 ≤ Real.exp (x ^ 2) * fluxNumerPrim δ A x *
      ((1 + 2 * x ^ 2) * fluxDenomFactor δ A x - A * x * Real.exp (x ^ 2)) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (fluxNumerPrim_nonneg hδ hA hx))
      (sub_nonneg.mpr hkey)
  have hident : (((1 + 2 * x ^ 2) * Real.exp (x ^ 2) * fluxNumerPrim δ A x +
        x * fluxDenomFactor δ A x) * fluxDenomFactor δ A x -
        x * Real.exp (x ^ 2) * fluxNumerPrim δ A x * (A * Real.exp (x ^ 2))) /
        fluxDenomFactor δ A x ^ 2 =
      x + (Real.exp (x ^ 2) * fluxNumerPrim δ A x *
        ((1 + 2 * x ^ 2) * fluxDenomFactor δ A x - A * x * Real.exp (x ^ 2))) /
        fluxDenomFactor δ A x ^ 2 := by field_simp [hW_pos.ne']; ring
  rw [hident]; linarith [div_nonneg hprod_nonneg (sq_nonneg (fluxDenomFactor δ A x))]

/-- Continuity of `boundaryFluxCharFn` on $[0, \infty)$ for $\delta \ge 0$ and $A \ge 0$. -/
theorem continuousOn_boundaryFluxCharFn {Ste δ A : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) :
    ContinuousOn (boundaryFluxCharFn Ste δ A) (Set.Ici 0) := by
  refine ContinuousOn.congr ?_ (fun x hx ↦ boundaryFluxCharFn_eq_aux hx)
  intro x hx; obtain ⟨_, _, hd⟩ := hasDerivAt_charCore hδ hA hx
  exact (hd.const_mul (2 / Ste)).continuousAt.continuousWithinAt
/-- Strict monotonicity of `boundaryFluxCharFn` on $[0, \infty)$ for $\mathrm{Ste} > 0$,
$\delta \ge 0$, and $A \ge 0$. -/
theorem strictMonoOn_boundaryFluxCharFn {Ste δ A : ℝ}
    (hSte : 0 < Ste) (hδ : 0 ≤ δ) (hA : 0 ≤ A) :
    StrictMonoOn (boundaryFluxCharFn Ste δ A) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun u ↦
    (2 / Ste) * ((u * Real.exp (u ^ 2) * fluxNumerPrim δ A u) / fluxDenomFactor δ A u)
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x hx; obtain ⟨_, _, hd⟩ := hasDerivAt_charCore hδ hA hx
      exact (hd.const_mul (2 / Ste)).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
      obtain ⟨d, hxd, hd⟩ := hasDerivAt_charCore hδ hA hx.le
      rw [(hd.const_mul (2 / Ste)).deriv]
      exact mul_pos (div_pos two_pos hSte) (hx.trans_le hxd)
  intro a ha b hb hab
  rw [boundaryFluxCharFn_eq_aux ha, boundaryFluxCharFn_eq_aux hb]; exact hg_mono ha hb hab
/-- Quadratic lower bound $\frac{x^2}{\mathrm{Ste}} \le \varphi_2(x)$ for all $x \ge 0$ when
$\mathrm{Ste} > 0$, $\delta \ge 0$, and $A \ge 0$. -/
theorem sq_div_le_boundaryFluxCharFn {Ste δ A x : ℝ}
    (hSte : 0 < Ste) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    x ^ 2 / Ste ≤ boundaryFluxCharFn Ste δ A x := by
  let r : ℝ → ℝ := fun u ↦
    (2 / Ste) * ((u * Real.exp (u ^ 2) * fluxNumerPrim δ A u) / fluxDenomFactor δ A u) -
      u ^ 2 / Ste
  have hr_deriv : ∀ u ≥ 0, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt r d u := fun u hu ↦ by
    obtain ⟨d, hud, hd⟩ := hasDerivAt_charCore hδ hA hu
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / Ste) ((2 / Ste) * u) u :=
      ((hasDerivAt_pow 2 u).div_const Ste).congr_deriv (by ring)
    exact ⟨(2 / Ste) * (d - u), mul_nonneg (div_nonneg zero_le_two hSte.le) (by linarith),
      ((hd.const_mul (2 / Ste)).sub hsq).congr_deriv (by ring)⟩
  have hmono : MonotoneOn r (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro u hu; obtain ⟨_, _, hd⟩ := hr_deriv u hu; exact hd.continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ici, Set.mem_Ioi] at hu
      obtain ⟨_, _, hd⟩ := hr_deriv u hu.le; exact hd.differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Ici, Set.mem_Ioi] at hu
      obtain ⟨d, hd0, hd⟩ := hr_deriv u hu.le; rwa [hd.deriv]
  have hr0 : r 0 ≤ r x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  have h0 : r 0 = 0 := by simp [r, fluxNumerPrim]
  rw [h0] at hr0; dsimp [r] at hr0; rw [boundaryFluxCharFn_eq_aux hx]; linarith
/-- Coercivity $\lim_{x \to +\infty} \varphi_2(x) = +\infty$ for $\mathrm{Ste} > 0$, $\delta \ge 0$,
and $A \ge 0$. -/
theorem tendsto_boundaryFluxCharFn_atTop {Ste δ A : ℝ}
    (hSte : 0 < Ste) (hδ : 0 ≤ δ) (hA : 0 ≤ A) :
    Tendsto (boundaryFluxCharFn Ste δ A) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hSte)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact sq_div_le_boundaryFluxCharFn hSte hδ hA hx
private lemma exists_boundaryFluxCharFn_eq {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    ∃ lam > 0, boundaryFluxCharFn Ste δ A lam = 1 + δ / (p + 1) := by
  let c := 1 + δ / (p + 1)
  have hc_pos : 0 < c := by
    have : 0 ≤ δ / (p + 1) := div_nonneg hδ (by positivity); dsimp [c]; linarith
  let M := Real.sqrt (Ste * c)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hSte hc_pos)
  have hM_ge : c ≤ boundaryFluxCharFn Ste δ A M := by
    have hlow := sq_div_le_boundaryFluxCharFn hSte hδ hA hM_pos.le
    have hsq : M ^ 2 / Ste = c := by
      dsimp [M]; rw [Real.sq_sqrt (mul_pos hSte hc_pos).le, mul_div_cancel_left₀ _ hSte.ne']
    linarith
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hM_pos.le
    ((continuousOn_boundaryFluxCharFn hδ hA).mono Set.Icc_subset_Ici_self)
    ⟨by rw [boundaryFluxCharFn_zero]; exact hc_pos.le, hM_ge⟩
  refine ⟨lam, ?_, hlam_eq⟩
  rcases eq_or_lt_of_le hlam_mem.1 with rfl | hpos
  · rw [boundaryFluxCharFn_zero] at hlam_eq; linarith
  · exact hpos

/-- Unique positive root $\lambda > 0$ of the characteristic equation
$\varphi_2(\lambda) = 1 + \frac{\delta}{p + 1}$, extended by $0$ outside the parameter domain
$\delta \ge 0$, $p > 0$, $\mathrm{Ste} > 0$, $A \ge 0$. -/
def boundaryFluxLambda (δ p Ste A : ℝ) : ℝ :=
  if 0 ≤ δ ∧ 0 < p ∧ 0 < Ste ∧ 0 ≤ A then
    sInf {x : ℝ | 0 ≤ x ∧ 1 + δ / (p + 1) ≤ boundaryFluxCharFn Ste δ A x}
  else 0
theorem boundaryFluxLambda_def (δ p Ste A : ℝ) :
    boundaryFluxLambda δ p Ste A =
      if 0 ≤ δ ∧ 0 < p ∧ 0 < Ste ∧ 0 ≤ A then
        sInf {x : ℝ | 0 ≤ x ∧ 1 + δ / (p + 1) ≤ boundaryFluxCharFn Ste δ A x}
      else 0 := rfl
private lemma boundaryFluxLambda_eq_of_root {δ p Ste A lam : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A)
    (hlam : 0 ≤ lam) (heq : boundaryFluxCharFn Ste δ A lam = 1 + δ / (p + 1)) :
    boundaryFluxLambda δ p Ste A = lam := by
  have hcond : 0 ≤ δ ∧ 0 < p ∧ 0 < Ste ∧ 0 ≤ A := ⟨hδ, hp, hSte, hA⟩
  rw [boundaryFluxLambda_def]; split_ifs; rw [← heq]
  have hmono := strictMonoOn_boundaryFluxCharFn hSte hδ hA
  have hset : {x : ℝ | 0 ≤ x ∧ boundaryFluxCharFn Ste δ A lam ≤ boundaryFluxCharFn Ste δ A x} =
      Set.Ici lam := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨hx, hle⟩ ↦ (hmono.le_iff_le hlam hx).mp hle,
      fun hxl ↦ ⟨hlam.trans hxl, hmono.monotoneOn hlam (hlam.trans hxl) hxl⟩⟩
  rw [hset, csInf_Ici]

/-- Positivity $\lambda > 0$ of `boundaryFluxLambda` when $\delta \ge 0$, $p > 0$,
$\mathrm{Ste} > 0$, and $A \ge 0$. -/
theorem boundaryFluxLambda_pos {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    0 < boundaryFluxLambda δ p Ste A := by
  obtain ⟨lam, hlam_pos, heq⟩ := exists_boundaryFluxCharFn_eq hδ hp hSte hA
  rwa [boundaryFluxLambda_eq_of_root hδ hp hSte hA hlam_pos.le heq]
/-- `boundaryFluxLambda` solves the characteristic equation
$\varphi_2(\lambda) = 1 + \frac{\delta}{p + 1}$ for $\delta \ge 0$, $p > 0$, $\mathrm{Ste} > 0$,
and $A \ge 0$. -/
theorem boundaryFluxCharFn_boundaryFluxLambda {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    boundaryFluxCharFn Ste δ A (boundaryFluxLambda δ p Ste A) = 1 + δ / (p + 1) := by
  obtain ⟨lam, hlam_pos, heq⟩ := exists_boundaryFluxCharFn_eq hδ hp hSte hA
  rwa [boundaryFluxLambda_eq_of_root hδ hp hSte hA hlam_pos.le heq]
/-- Characterization of the nonnegative root of $\varphi_2(x) = 1 + \frac{\delta}{p + 1}$. -/
theorem boundaryFluxCharFn_eq_iff {δ p Ste A x : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    boundaryFluxCharFn Ste δ A x = 1 + δ / (p + 1) ↔ x = boundaryFluxLambda δ p Ste A :=
  ⟨fun h ↦ (boundaryFluxLambda_eq_of_root hδ hp hSte hA hx h).symm,
    fun h ↦ h ▸ boundaryFluxCharFn_boundaryFluxLambda hδ hp hSte hA⟩
/-- Existence and uniqueness of a positive root $\lambda > 0$ of
$\varphi_2(\lambda) = 1 + \frac{\delta}{p + 1}$ when $\delta \ge 0$, $p > 0$, $\mathrm{Ste} > 0$,
and $A \ge 0$. -/
theorem existsUnique_boundaryFluxLambda {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    ∃! lam : ℝ, 0 < lam ∧ boundaryFluxCharFn Ste δ A lam = 1 + δ / (p + 1) :=
  ⟨boundaryFluxLambda δ p Ste A,
    ⟨boundaryFluxLambda_pos hδ hp hSte hA, boundaryFluxCharFn_boundaryFluxLambda hδ hp hSte hA⟩,
    fun _ ⟨hpos, heq⟩ ↦ (boundaryFluxCharFn_eq_iff hδ hp hSte hA hpos.le).mp heq⟩

/-! ### 4. Monotonicity of $\Psi_2$, explicit profile $y$, and regularity -/

/-- Strict antitonicity of `boundaryFluxPsi` on $[0, \infty)$ when $\delta \ge 0$,
$\mathrm{Ste} > 0$, $A \ge 0$, and $\lambda > 0$. -/
theorem strictAntiOn_boundaryFluxPsi {δ p Ste A lam : ℝ}
    (hδ : 0 ≤ δ) (hSte : 0 < Ste) (hA : 0 ≤ A) (hlam : 0 < lam) :
    StrictAntiOn (boundaryFluxPsi δ p Ste A lam) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (contDiff_boundaryFluxPsi δ p Ste A lam).continuous.continuousOn fun η hη ↦ ?_
  rw [interior_Ici] at hη; rw [(hasDerivAt_boundaryFluxPsi δ p Ste A lam η).deriv]
  have hW_lam : 0 < A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ :=
    fluxDenomFactor_pos hδ hA hlam.le
  have hW_η : 0 < A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2)) + 1 + δ :=
    fluxDenomFactor_pos hδ hA hη.le
  have hpos : 0 < ((2 * lam * Real.exp (lam ^ 2)) /
      (Ste * (A * (∫ z in (0 : ℝ)..lam, Real.exp (z ^ 2)) + 1 + δ))) *
      Real.exp (-η ^ 2) * (A * (∫ z in (0 : ℝ)..η, Real.exp (z ^ 2)) + 1 + δ) := by positivity
  linarith
/-- At $\eta = \mathrm{boundaryFluxLambda}(\delta, p, \mathrm{Ste}, A)$, `boundaryFluxPsi`
vanishes. -/
theorem boundaryFluxPsi_boundaryFluxLambda {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    let lam := boundaryFluxLambda δ p Ste A
    boundaryFluxPsi δ p Ste A lam lam = 0 := by
  dsimp only
  rw [boundaryFluxPsi_self, boundaryFluxCharFn_boundaryFluxLambda hδ hp hSte hA, sub_self]
/-- On $[0, \lambda]$ ($\lambda = \mathrm{boundaryFluxLambda}$), `boundaryFluxPsi` takes values in
$[0, 1 + \delta / (p + 1)]$. -/
theorem boundaryFluxPsi_mem_Icc {δ p Ste A η : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A)
    (hη : η ∈ Set.Icc 0 (boundaryFluxLambda δ p Ste A)) :
    let lam := boundaryFluxLambda δ p Ste A
    boundaryFluxPsi δ p Ste A lam η ∈ Set.Icc 0 (1 + δ / (p + 1)) := by
  dsimp only; set lam := boundaryFluxLambda δ p Ste A
  have hlam : 0 < lam := boundaryFluxLambda_pos hδ hp hSte hA
  have hanti := (strictAntiOn_boundaryFluxPsi (p := p) hδ hSte hA hlam).antitoneOn
  exact ⟨by rw [← boundaryFluxPsi_boundaryFluxLambda hδ hp hSte hA]; exact hanti hη.1 hlam.le hη.2,
    by rw [← boundaryFluxPsi_zero δ p Ste A lam]; exact hanti (le_rfl : (0 : ℝ) ≤ 0) hη.1 hη.1⟩
/-- Strict positivity of `boundaryFluxPsi` on $[0, \lambda)$
($\lambda = \mathrm{boundaryFluxLambda}$). -/
theorem boundaryFluxPsi_pos_of_mem_Ico {δ p Ste A η : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A)
    (hη : η ∈ Set.Ico 0 (boundaryFluxLambda δ p Ste A)) :
    let lam := boundaryFluxLambda δ p Ste A
    0 < boundaryFluxPsi δ p Ste A lam η := by
  dsimp only; have hlam : 0 < boundaryFluxLambda δ p Ste A := boundaryFluxLambda_pos hδ hp hSte hA
  rw [← boundaryFluxPsi_boundaryFluxLambda hδ hp hSte hA]
  exact strictAntiOn_boundaryFluxPsi hδ hSte hA hlam hη.1 hlam.le hη.2
/-- On $(0, \lambda)$ ($\lambda = \mathrm{boundaryFluxLambda}$), `boundaryFluxPsi` takes values
strictly inside $(0, 1 + \delta / (p + 1))$. -/
theorem boundaryFluxPsi_mem_Ioo {δ p Ste A η : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A)
    (hη : η ∈ Set.Ioo 0 (boundaryFluxLambda δ p Ste A)) :
    let lam := boundaryFluxLambda δ p Ste A
    boundaryFluxPsi δ p Ste A lam η ∈ Set.Ioo 0 (1 + δ / (p + 1)) := by
  dsimp only; set lam := boundaryFluxLambda δ p Ste A
  have hlam : 0 < lam := boundaryFluxLambda_pos hδ hp hSte hA
  refine ⟨boundaryFluxPsi_pos_of_mem_Ico hδ hp hSte hA ⟨hη.1.le, hη.2⟩, ?_⟩
  rw [← boundaryFluxPsi_zero δ p Ste A lam]
  exact strictAntiOn_boundaryFluxPsi (p := p) hδ hSte hA hlam (le_rfl : (0 : ℝ) ≤ 0) hη.1.le hη.1

/-- Dimensionless similarity temperature profile $y(\eta) = \Phi^{-1}(\Psi_2(\eta))$ for the
fixed-face boundary-flux heat source, where
$\lambda = \mathrm{boundaryFluxLambda}(\delta, p, \mathrm{Ste}, A)$. -/
def boundaryFluxProfile (δ p Ste A η : ℝ) : ℝ :=
  kirchhoffPhiInv δ p (boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A) η)
theorem boundaryFluxProfile_def (δ p Ste A η : ℝ) :
    boundaryFluxProfile δ p Ste A η =
      kirchhoffPhiInv δ p (boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A) η) := rfl
@[simp, grind =]
theorem boundaryFluxProfile_apply (δ p Ste A η : ℝ) :
    boundaryFluxProfile δ p Ste A η =
      kirchhoffPhiInv δ p (boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A) η) := rfl

/-- Nonnegativity of `boundaryFluxProfile` for all parameters and arguments. -/
theorem boundaryFluxProfile_nonneg (δ p Ste A η : ℝ) : 0 ≤ boundaryFluxProfile δ p Ste A η :=
  kirchhoffPhiInv_nonneg _ _ _
/-- At $\eta = 0$, `boundaryFluxProfile` equals $1$ when $\delta \ge 0$ and $p > 0$. -/
theorem boundaryFluxProfile_zero {δ p Ste A : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    boundaryFluxProfile δ p Ste A 0 = 1 := by
  rw [boundaryFluxProfile_def, boundaryFluxPsi_zero, kirchhoffPhiInv_one_add hδ hp]
/-- At $\eta = \mathrm{boundaryFluxLambda}$, `boundaryFluxProfile` vanishes. -/
theorem boundaryFluxProfile_boundaryFluxLambda {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    boundaryFluxProfile δ p Ste A (boundaryFluxLambda δ p Ste A) = 0 := by
  rw [boundaryFluxProfile_def, boundaryFluxPsi_boundaryFluxLambda hδ hp hSte hA,
    kirchhoffPhiInv_zero]
/-- Explicit closed-form quadratic formula for `boundaryFluxProfile` at $p = 1$ on $[0, \lambda]$
when $\delta > 0$, $\mathrm{Ste} > 0$, and $A \ge 0$. -/
theorem boundaryFluxProfile_one_eq_sqrt {δ Ste A η : ℝ} (hδ : 0 < δ) (hSte : 0 < Ste)
    (hA : 0 ≤ A) (hη : η ∈ Set.Icc 0 (boundaryFluxLambda δ 1 Ste A)) :
    boundaryFluxProfile δ 1 Ste A η =
      (Real.sqrt (1 + 2 * δ * boundaryFluxPsi δ 1 Ste A (boundaryFluxLambda δ 1 Ste A) η) - 1) /
        δ :=
  kirchhoffPhiInv_one_eq_sqrt hδ (boundaryFluxPsi_mem_Icc hδ.le zero_lt_one hSte hA hη).1
/-- On $[0, \lambda]$, `boundaryFluxProfile` satisfies $0 \le y(\eta) \le 1$. -/
theorem boundaryFluxProfile_mem_Icc {δ p Ste A η : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste)
    (hA : 0 ≤ A) (hη : η ∈ Set.Icc 0 (boundaryFluxLambda δ p Ste A)) :
    boundaryFluxProfile δ p Ste A η ∈ Set.Icc 0 1 := by
  refine ⟨boundaryFluxProfile_nonneg δ p Ste A η, ?_⟩
  rw [boundaryFluxProfile_def, kirchhoffPhiInv_le_one_iff hδ hp]
  exact (boundaryFluxPsi_mem_Icc hδ hp hSte hA hη).2
/-- On $(0, \lambda)$, `boundaryFluxProfile` satisfies strict bounds $0 < y(\eta) < 1$. -/
theorem boundaryFluxProfile_mem_Ioo {δ p Ste A η : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste)
    (hA : 0 ≤ A) (hη : η ∈ Set.Ioo 0 (boundaryFluxLambda δ p Ste A)) :
    boundaryFluxProfile δ p Ste A η ∈ Set.Ioo 0 1 := by
  have hpsi := boundaryFluxPsi_mem_Ioo hδ hp hSte hA hη
  rw [boundaryFluxProfile_def]
  exact ⟨(kirchhoffPhiInv_pos_iff hδ hp).mpr hpsi.1, (kirchhoffPhiInv_lt_one_iff hδ hp).mpr hpsi.2⟩
/-- Strict antitonicity of `boundaryFluxProfile` on $[0, \lambda]$. -/
theorem strictAntiOn_boundaryFluxProfile {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    StrictAntiOn (boundaryFluxProfile δ p Ste A) (Set.Icc 0 (boundaryFluxLambda δ p Ste A)) :=
  fun _ ha _ hb hab ↦ strictMonoOn_kirchhoffPhiInv hδ hp
    (boundaryFluxPsi_mem_Icc hδ hp hSte hA hb).1 (boundaryFluxPsi_mem_Icc hδ hp hSte hA ha).1
    (strictAntiOn_boundaryFluxPsi hδ hSte hA (boundaryFluxLambda_pos hδ hp hSte hA) ha.1 hb.1 hab)
/-- `boundaryFluxProfile` satisfies the Kirchhoff functional equation
$y(\eta) \left(1 + \frac{\delta}{p + 1} y(\eta)^p\right) = \Psi_2(\eta)$ on $[0, \lambda]$. -/
theorem boundaryFluxProfile_functional_eq {δ p Ste A η : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p)
    (hSte : 0 < Ste) (hA : 0 ≤ A) (hη : η ∈ Set.Icc 0 (boundaryFluxLambda δ p Ste A)) :
    boundaryFluxProfile δ p Ste A η *
        (1 + (δ / (p + 1)) * boundaryFluxProfile δ p Ste A η ^ p) =
      boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A) η := by
  rw [← kirchhoffPhi_eq_mul hp (boundaryFluxProfile_nonneg δ p Ste A η), boundaryFluxProfile_def]
  exact kirchhoffPhi_kirchhoffPhiInv hδ hp (boundaryFluxPsi_mem_Icc hδ hp hSte hA hη).1
/-- $C^1([0, \lambda])$ regularity of `boundaryFluxProfile` for $\delta, A \ge 0$ and
$p, \mathrm{Ste} > 0$. -/
theorem contDiffOn_one_boundaryFluxProfile {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    ContDiffOn ℝ 1 (boundaryFluxProfile δ p Ste A) (Set.Icc 0 (boundaryFluxLambda δ p Ste A)) :=
  (contDiffOn_one_kirchhoffPhiInv hδ hp).comp
    ((contDiff_boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A)).contDiffOn.of_le (by simp))
    fun _ hη ↦ (boundaryFluxPsi_mem_Icc hδ hp hSte hA hη).1
/-- $C^\infty([0, \lambda))$ smoothness of `boundaryFluxProfile` up to $\eta = 0$ and across
$(0, \lambda)$ for all $\delta, A \ge 0$ and $p, \mathrm{Ste} > 0$. -/
theorem contDiffOn_infty_boundaryFluxProfile_Ico {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    ContDiffOn ℝ ∞ (boundaryFluxProfile δ p Ste A) (Set.Ico 0 (boundaryFluxLambda δ p Ste A)) :=
  (contDiffOn_infty_kirchhoffPhiInv_Ioi hδ hp).comp
    (contDiff_boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A)).contDiffOn
    fun _ hη ↦ boundaryFluxPsi_pos_of_mem_Ico hδ hp hSte hA hη
/-- Global $C^\infty([0, \lambda])$ smoothness of `boundaryFluxProfile` when $p = m \in \mathbb{N}$
is positive and $\delta, A \ge 0$, $\mathrm{Ste} > 0$. -/
theorem contDiffOn_infty_boundaryFluxProfile_nat {δ Ste A : ℝ} {m : ℕ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    ContDiffOn ℝ ∞ (boundaryFluxProfile δ (m : ℝ) Ste A)
      (Set.Icc 0 (boundaryFluxLambda δ (m : ℝ) Ste A)) :=
  (contDiffOn_infty_kirchhoffPhiInv_nat hδ m hm).comp
    (contDiff_boundaryFluxPsi δ (m : ℝ) Ste A (boundaryFluxLambda δ (m : ℝ) Ste A)).contDiffOn
    fun _ hη ↦ (boundaryFluxPsi_mem_Icc hδ (Nat.cast_pos.mpr hm) hSte hA hη).1
/-- `boundaryFluxProfile` solves `IsReducedStefanODESol` on $[0, \lambda]$ for $\delta, A \ge 0$
and $p, \mathrm{Ste} > 0$. -/
theorem isReducedStefanODESol_boundaryFluxProfile {δ p Ste A : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 < p) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    let lam := boundaryFluxLambda δ p Ste A; let y := boundaryFluxProfile δ p Ste A
    IsReducedStefanODESol δ p Ste lam (boundaryFluxODERhs A lam y) y :=
  (isReducedStefanODESol_boundaryFlux_iff hp hδ hSte hA (boundaryFluxLambda_pos hδ hp hSte hA)
    (contDiffOn_one_boundaryFluxProfile hδ hp hSte hA)
    (fun η _ ↦ boundaryFluxProfile_nonneg δ p Ste A η)).mpr
    ⟨boundaryFluxCharFn_boundaryFluxLambda hδ hp hSte hA,
      fun _ hη ↦ boundaryFluxProfile_functional_eq hδ hp hSte hA hη⟩
/-- Existence, sharp regularity ($C^1[0, \lambda] \cap C^\infty[0, \lambda)$), and uniqueness for
the coupled $(\varphi_2, \Psi_2)$ functional problem when $p, \delta, \mathrm{Ste} > 0$ and
$A \ge 0$. -/
theorem exists_unique_boundaryFlux_functional_sol {δ p Ste A : ℝ}
    (hp : 0 < p) (hδ : 0 < δ) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    let lam := boundaryFluxLambda δ p Ste A; let y := boundaryFluxProfile δ p Ste A
    0 < lam ∧ ContDiffOn ℝ 1 y (Set.Icc 0 lam) ∧ ContDiffOn ℝ ∞ y (Set.Ico 0 lam) ∧
    (∀ η ∈ Set.Icc 0 lam, 0 ≤ y η) ∧ boundaryFluxCharFn Ste δ A lam = 1 + δ / (p + 1) ∧
    (∀ η ∈ Set.Icc 0 lam, y η * (1 + (δ / (p + 1)) * y η ^ p) = boundaryFluxPsi δ p Ste A lam η) ∧
    ∀ (lam' : ℝ) (y' : ℝ → ℝ), 0 < lam' → (∀ η ∈ Set.Icc 0 lam', 0 ≤ y' η) →
      boundaryFluxCharFn Ste δ A lam' = 1 + δ / (p + 1) →
      (∀ η ∈ Set.Icc 0 lam',
        y' η * (1 + (δ / (p + 1)) * y' η ^ p) = boundaryFluxPsi δ p Ste A lam' η) →
      lam' = lam ∧ Set.EqOn y' y (Set.Icc 0 lam) := by
  dsimp only; refine ⟨boundaryFluxLambda_pos hδ.le hp hSte hA,
    contDiffOn_one_boundaryFluxProfile hδ.le hp hSte hA,
    contDiffOn_infty_boundaryFluxProfile_Ico hδ.le hp hSte hA,
    fun η _ ↦ boundaryFluxProfile_nonneg δ p Ste A η,
    boundaryFluxCharFn_boundaryFluxLambda hδ.le hp hSte hA,
    fun _ hη ↦ boundaryFluxProfile_functional_eq hδ.le hp hSte hA hη,
    fun lam' y' hlam' hy'_nonneg hchar' hfunc' ↦ ?_⟩
  have hlam_eq := (boundaryFluxCharFn_eq_iff hδ.le hp hSte hA hlam'.le).mp hchar'
  subst hlam_eq; refine ⟨rfl, fun η hη ↦ ?_⟩
  have hphi' : kirchhoffPhi δ p (y' η) =
      boundaryFluxPsi δ p Ste A (boundaryFluxLambda δ p Ste A) η := by
    rw [kirchhoffPhi_eq_mul hp (hy'_nonneg η hη), hfunc' η hη]
  exact (kirchhoffPhi_eq_iff hδ.le hp (hy'_nonneg η hη)
    (boundaryFluxPsi_mem_Icc hδ.le hp hSte hA hη).1).mp hphi'

/-- Failure of $C^2([0, \lambda])$ regularity at the moving interface $\eta = \lambda$ for every
exponent $0 < p < 1$ when $\delta > 0$, $\mathrm{Ste} > 0$, and $A \ge 0$: because
$y(\lambda) = 0$ and $y'(\lambda) = -2\lambda / \mathrm{Ste} \ne 0$, the singular curvature term
$\delta p y(\eta)^{p - 1} y'(\eta)^2$ prevents $y$ from belonging to $C^2([0, \lambda])$. -/
theorem not_contDiffOn_two_boundaryFluxProfile_of_lt_one {δ p Ste A : ℝ}
    (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1) (hSte : 0 < Ste) (hA : 0 ≤ A) :
    ¬ ContDiffOn ℝ 2 (boundaryFluxProfile δ p Ste A)
      (Set.Icc 0 (boundaryFluxLambda δ p Ste A)) := by
  intro hy2
  set lam := boundaryFluxLambda δ p Ste A; set y := boundaryFluxProfile δ p Ste A
  set Ψ := boundaryFluxPsi δ p Ste A lam
  have hlam : 0 < lam := boundaryFluxLambda_pos hδ.le hp hSte hA
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 lam) := uniqueDiffOn_Icc hlam
  have hode := isReducedStefanODESol_boundaryFluxProfile hδ.le hp hSte hA
  have hy2_succ : ContDiffOn ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) y (Set.Icc 0 lam) := by
    convert hy2 using 2; norm_num
  obtain ⟨_, _, hy1⟩ := (contDiffOn_succ_iff_derivWithin huniq).mp hy2_succ
  obtain ⟨hy1_diff, hy2_cont⟩ := (contDiffOn_one_iff_derivWithin huniq).mp hy1
  set y₁ := derivWithin y (Set.Icc 0 lam); set y₂ := derivWithin y₁ (Set.Icc 0 lam)
  have hΨ_eq : ∀ z ∈ Set.Icc 0 lam, Ψ z = kirchhoffPhi δ p (y z) := fun z hz ↦ by
    rw [kirchhoffPhi_eq_mul hp (boundaryFluxProfile_nonneg δ p Ste A z)]
    exact (boundaryFluxProfile_functional_eq hδ.le hp hSte hA hz).symm
  have hy_hasDerivAt : ∀ z ∈ Set.Ioo 0 lam, HasDerivAt y (y₁ z) z := fun z hz ↦ by
    have hd := (hode.contDiffOn.differentiableOn one_ne_zero z
      (Set.Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)
    simpa [y₁, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] using hd.hasDerivAt
  have hy1_hasDerivAt : ∀ z ∈ Set.Ioo 0 lam, HasDerivAt y₁ (y₂ z) z := fun z hz ↦ by
    have hd := (hy1_diff z (Set.Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)
    simpa [y₂, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] using hd.hasDerivAt
  have hΨ_deriv1 : ∀ z ∈ Set.Ioo 0 lam, deriv Ψ z = (1 + δ * y z ^ p) * y₁ z := fun z hz ↦ by
    have hcomp := (hasDerivAt_kirchhoffPhi (δ := δ) hp).comp z (hy_hasDerivAt z hz)
    have hev : kirchhoffPhi δ p ∘ y =ᶠ[𝓝 z] Ψ :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hz.1 hz.2) fun u hu ↦ (hΨ_eq u hu).symm
    exact (hcomp.congr_of_eventuallyEq hev.symm).deriv
  have hrel : ∀ η ∈ Set.Ioo 0 lam, y η ^ (1 - p) * deriv (deriv Ψ) η =
      δ * p * y₁ η ^ 2 + y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η := fun η hη ↦ by
    have hy_pos : 0 < y η := (boundaryFluxProfile_mem_Ioo hδ.le hp hSte hA hη).1
    have hpow : HasDerivAt (fun z ↦ 1 + δ * y z ^ p) (δ * (p * y η ^ (p - 1) * y₁ η)) η :=
      ((hasDerivAt_const η (1 : ℝ)).add
        (((hy_hasDerivAt η hη).rpow_const (Or.inl hy_pos.ne')).const_mul δ)).congr_deriv (by ring)
    have hev : (fun z ↦ (1 + δ * y z ^ p) * y₁ z) =ᶠ[𝓝 η] deriv Ψ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hη.1 hη.2) fun z hz ↦ (hΨ_deriv1 z hz).symm
    have hΨ2 := ((hpow.mul (hy1_hasDerivAt η hη)).congr_of_eventuallyEq hev.symm).deriv
    have hrpow_cancel : y η ^ (1 - p) * y η ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hy_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    calc
      y η ^ (1 - p) * deriv (deriv Ψ) η
        = y η ^ (1 - p) * (δ * (p * y η ^ (p - 1) * y₁ η) * y₁ η +
            (1 + δ * y η ^ p) * y₂ η) := by rw [hΨ2]
      _ = δ * p * (y η ^ (1 - p) * y η ^ (p - 1)) * y₁ η ^ 2 +
            y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η := by ring
      _ = δ * p * y₁ η ^ 2 + y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η := by
            rw [hrpow_cancel, mul_one]
  have hneBot : (𝓝[Set.Ioo 0 lam] lam).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlam.ne]; exact right_mem_Icc.mpr hlam.le
  have hlam_mem : lam ∈ Set.Icc 0 lam := right_mem_Icc.mpr hlam.le
  have hy_lim : Tendsto y (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    have h := ((hy2.continuousOn lam hlam_mem).mono Set.Ioo_subset_Icc_self).tendsto
    rwa [show y lam = 0 from boundaryFluxProfile_boundaryFluxLambda hδ.le hp hSte hA] at h
  have hy_sub_lim : Tendsto (fun η ↦ y η ^ (1 - p)) (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hp1).ne'] using
      hy_lim.rpow_const (Or.inr (sub_pos.mpr hp1).le)
  have hy_p_lim : Tendsto (fun η ↦ y η ^ p) (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using hy_lim.rpow_const (Or.inr hp.le)
  have hΨ2_cont : Continuous (deriv (deriv Ψ)) :=
    ((contDiff_boundaryFluxPsi δ p Ste A lam).iterate_deriv 2).continuous
  have hlhs_lim : Tendsto (fun η ↦ y η ^ (1 - p) * deriv (deriv Ψ) η)
      (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
    simpa using hy_sub_lim.mul (hΨ2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hy1_lim : Tendsto y₁ (𝓝[Set.Ioo 0 lam] lam) (𝓝 (-(2 * lam / Ste))) := by
    have h := ((hy1.continuousOn lam hlam_mem).mono Set.Ioo_subset_Icc_self).tendsto
    rwa [show y₁ lam = -(2 * lam / Ste) from hode.derivWithin_lam] at h
  have hy2_lim : Tendsto y₂ (𝓝[Set.Ioo 0 lam] lam) (𝓝 (y₂ lam)) :=
    ((hy2_cont lam hlam_mem).mono Set.Ioo_subset_Icc_self).tendsto
  have hrhs_lim : Tendsto (fun η ↦ δ * p * y₁ η ^ 2 + y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η)
      (𝓝[Set.Ioo 0 lam] lam) (𝓝 (δ * p * (-(2 * lam / Ste)) ^ 2)) := by
    have ht1 : Tendsto (fun η ↦ δ * p * y₁ η ^ 2) (𝓝[Set.Ioo 0 lam] lam)
        (𝓝 (δ * p * (-(2 * lam / Ste)) ^ 2)) := tendsto_const_nhds.mul (hy1_lim.pow 2)
    have ht2 : Tendsto (fun η ↦ y η ^ (1 - p) * (1 + δ * y η ^ p) * y₂ η)
        (𝓝[Set.Ioo 0 lam] lam) (𝓝 0) := by
      simpa using (hy_sub_lim.mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hy_p_lim))).mul hy2_lim
    simpa using ht1.add ht2
  have heq_lim := tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr' (eventually_nhdsWithin_of_forall fun η hη ↦ (hrel η hη).symm))
  have hpos_rhs : 0 < δ * p * (-(2 * lam / Ste)) ^ 2 := by
    have hne : -(2 * lam / Ste) ≠ 0 := neg_ne_zero.mpr (by positivity); positivity
  linarith
/-- Concrete counterexample at $\delta = 1$, $p = 1 / 2$, $\mathrm{Ste} = 1$, $A = 1$: the unique
functional solution `boundaryFluxProfile 1 (1 / 2) 1 1` is not $C^2$ on $[0, \lambda]$. -/
theorem not_contDiffOn_two_boundaryFluxProfile_half :
    ¬ ContDiffOn ℝ 2 (boundaryFluxProfile 1 (1 / 2) 1 1)
      (Set.Icc 0 (boundaryFluxLambda 1 (1 / 2) 1 1)) :=
  not_contDiffOn_two_boundaryFluxProfile_of_lt_one zero_lt_one (by norm_num) (by norm_num)
    zero_lt_one zero_le_one
/-- Concrete counterexample at $\delta = 1$, $p = 1 / 2$, $\mathrm{Ste} = 1$, $A = 1$: the unique
functional solution `boundaryFluxProfile 1 (1 / 2) 1 1` is not $C^\infty$ on $[0, \lambda]$. -/
theorem not_contDiffOn_infty_boundaryFluxProfile_half :
    ¬ ContDiffOn ℝ ∞ (boundaryFluxProfile 1 (1 / 2) 1 1)
      (Set.Icc 0 (boundaryFluxLambda 1 (1 / 2) 1 1)) :=
  fun h ↦ not_contDiffOn_two_boundaryFluxProfile_half (h.of_le (by simp))

/-! ### 5. Main PDE existence, uniqueness, temperature bounds, and physical witnesses -/

private lemma physParams_pos {ρ l k₀ c₀ θf θ₀ lam₀ : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀) (hθ : θf < θ₀) (hlam₀ : 0 ≤ lam₀) :
    0 < thermalDiffusivity k₀ ρ c₀ ∧ 0 < stefanNumber c₀ l θf θ₀ ∧
      0 ≤ fluxSourceCoeff lam₀ ρ c₀ (thermalDiffusivity k₀ ρ c₀) := by
  have ha := thermalDiffusivity_pos hk₀ hρ hc₀
  exact ⟨ha, stefanNumber_pos hc₀ hl hθ, fluxSourceCoeff_nonneg hlam₀ hρ.le hc₀.le ha.le⟩
/-- Classical existence of the similarity solution to the one-phase Stefan PDE with fixed-face
boundary-flux heat source for all $\rho, l, k_0, c_0 > 0$, $\theta_f < \theta_0$, $\delta \ge 0$,
$p > 0$, and $\lambda_0 \ge 0$. -/
theorem isOnePhaseStefanSol_boundaryFluxProfile {ρ l k₀ c₀ θf θ₀ δ p lam₀ : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 ≤ δ) (hp : 0 < p) (hlam₀ : 0 ≤ lam₀) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let A := fluxSourceCoeff lam₀ ρ c₀ a; let lam := boundaryFluxLambda δ p Ste A
    let y := boundaryFluxProfile δ p Ste A
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (boundaryFluxHeatSource lam₀ (similarityTemp θf θ₀ a y))
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) := by
  dsimp only; obtain ⟨_, hSte, hA⟩ := physParams_pos hρ hl hk₀ hc₀ hθ hlam₀
  exact (isOnePhaseStefanSol_boundaryFluxSource_iff hρ hl hk₀ hc₀ hθ
    (boundaryFluxLambda_pos hδ hp hSte hA) (contDiffOn_one_boundaryFluxProfile hδ hp hSte hA)).mpr
    (isReducedStefanODESol_boundaryFluxProfile hδ hp hSte hA)
/-- Unconditional existence and uniqueness of the classical similarity solution to the nonlinear
one-phase Stefan problem with fixed-face boundary-flux heat source $H_2$ for all positive physical
parameters $\rho, l, k_0, c_0, \delta, p, \lambda_0 > 0$ and $\theta_f < \theta_0$. -/
theorem exists_unique_boundaryFlux_stefan_sol {ρ l k₀ c₀ θf θ₀ δ p lam₀ : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 < δ) (hp : 0 < p) (hlam₀ : 0 < lam₀) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let A := fluxSourceCoeff lam₀ ρ c₀ a; let lam := boundaryFluxLambda δ p Ste A
    let y := boundaryFluxProfile δ p Ste A
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
      (boundaryFluxHeatSource lam₀ (similarityTemp θf θ₀ a y))
      (similarityTemp θf θ₀ a y) (similarityFreeBoundary a lam) ∧
    ∀ (lam' : ℝ) (y' : ℝ → ℝ), 0 < lam' → ContDiffOn ℝ 1 y' (Set.Icc 0 lam') →
      IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p
        (boundaryFluxHeatSource lam₀ (similarityTemp θf θ₀ a y'))
        (similarityTemp θf θ₀ a y') (similarityFreeBoundary a lam') →
      lam' = lam ∧ Set.EqOn y' y (Set.Icc 0 lam) ∧
      (∀ t, similarityFreeBoundary a lam' t = similarityFreeBoundary a lam t) ∧
      (∀ t > 0, ∀ x ∈ Set.Icc 0 (similarityFreeBoundary a lam t),
        similarityTemp θf θ₀ a y' x t = similarityTemp θf θ₀ a y x t) := by
  dsimp only; obtain ⟨ha, hSte, hA⟩ := physParams_pos hρ hl hk₀ hc₀ hθ hlam₀.le
  refine ⟨isOnePhaseStefanSol_boundaryFluxProfile hρ hl hk₀ hc₀ hθ hδ.le hp hlam₀.le,
    fun lam' y' hlam' hy'_reg hsol' ↦ ?_⟩
  have hode' := (isOnePhaseStefanSol_boundaryFluxSource_iff hρ hl hk₀ hc₀ hθ hlam' hy'_reg).mp hsol'
  obtain ⟨hchar', hfunc'⟩ := (isReducedStefanODESol_boundaryFlux_iff hp hδ.le hSte hA hlam' hy'_reg
    (fun _ hη ↦ hode'.nonneg hη)).mp hode'
  obtain ⟨hlam_eq, hy_eq⟩ := (exists_unique_boundaryFlux_functional_sol hp hδ hSte hA).2.2.2.2.2.2
    lam' y' hlam' (fun _ hη ↦ hode'.nonneg hη) hchar' hfunc'
  subst hlam_eq; refine ⟨rfl, hy_eq, fun _ ↦ rfl, fun t ht x hx ↦ ?_⟩
  rw [similarityTemp_def, similarityTemp_def, hy_eq ((mem_Icc_similarityEta_iff ha ht).mpr hx)]
/-- Strict interior liquid-phase temperature bounds $\theta_f < \theta(x, t) < \theta_0$ for
$t > 0$ and $0 < x < s(t)$. -/
theorem boundaryFlux_temp_bounds {ρ l k₀ c₀ θf θ₀ δ p lam₀ : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hk₀ : 0 < k₀) (hc₀ : 0 < c₀)
    (hθ : θf < θ₀) (hδ : 0 ≤ δ) (hp : 0 < p) (hlam₀ : 0 ≤ lam₀) :
    let a := thermalDiffusivity k₀ ρ c₀; let Ste := stefanNumber c₀ l θf θ₀
    let A := fluxSourceCoeff lam₀ ρ c₀ a; let lam := boundaryFluxLambda δ p Ste A
    let y := boundaryFluxProfile δ p Ste A
    ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
      θf < similarityTemp θf θ₀ a y x t ∧ similarityTemp θf θ₀ a y x t < θ₀ := by
  dsimp only; obtain ⟨ha, hSte, hA⟩ := physParams_pos hρ hl hk₀ hc₀ hθ hlam₀
  have hθ_sub : 0 < θ₀ - θf := sub_pos.mpr hθ
  intro t ht x hx
  obtain ⟨hy_pos, hy_lt⟩ :=
    boundaryFluxProfile_mem_Ioo hδ hp hSte hA ((mem_Ioo_similarityEta_iff ha ht).mpr hx)
  rw [similarityTemp_def]; exact ⟨by nlinarith, by nlinarith⟩
private lemma concreteWitness_sol_bounds {p : ℝ} (hp : 0 < p) :
    let a := thermalDiffusivity 5 2 7; let Ste := stefanNumber 7 3 273 373
    let A := fluxSourceCoeff 4 2 7 a; let lam := boundaryFluxLambda 2 p Ste A
    let y := boundaryFluxProfile 2 p Ste A
    0 < a ∧ 0 < Ste ∧ 0 ≤ A ∧ 0 < lam ∧
      IsOnePhaseStefanSol 2 3 5 7 273 373 2 p
        (boundaryFluxHeatSource 4 (similarityTemp 273 373 a y))
        (similarityTemp 273 373 a y) (similarityFreeBoundary a lam) ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
        273 < similarityTemp 273 373 a y x t ∧ similarityTemp 273 373 a y x t < 373 := by
  dsimp only
  obtain ⟨ha, hSte, hA⟩ := physParams_pos (ρ := 2) (l := 3) (k₀ := 5) (c₀ := 7)
    (θf := 273) (θ₀ := 373) (lam₀ := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ha, hSte, hA, boundaryFluxLambda_pos (by norm_num) hp hSte hA,
    isOnePhaseStefanSol_boundaryFluxProfile (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hp (by norm_num),
    boundaryFlux_temp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hp (by norm_num)⟩
/-- Non-degenerate intended-domain witness with concrete non-unit physical parameters
($\rho = 2$, $l = 3$, $k_0 = 5$, $c_0 = 7$, $\theta_f = 273$, $\theta_0 = 373$, $\delta = 2$,
$p = 3 / 2$, $\lambda_0 = 4$), exhibiting a classical similarity solution $(\theta, s)$ with
$273 < \theta(x, t) < 373$ across the open liquid domain. -/
theorem exists_concrete_boundaryFlux_stefan_witness :
    ∃ (θ : ℝ → ℝ → ℝ) (s : ℝ → ℝ), (∀ t > 0, 0 < s t) ∧
      IsOnePhaseStefanSol 2 3 5 7 273 373 2 (3 / 2) (boundaryFluxHeatSource 4 θ) θ s ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), 273 < θ x t ∧ θ x t < 373 := by
  obtain ⟨ha, _, _, hlam, hsol, hbds⟩ := concreteWitness_sol_bounds (p := 3 / 2) (by norm_num)
  exact ⟨_, _, fun t ht ↦ similarityFreeBoundary_pos ha hlam ht, hsol, hbds⟩
/-- Smooth natural-exponent intended-domain witness at $p = 2$ ($\rho = 2$, $l = 3$, $k_0 = 5$,
$c_0 = 7$, $\theta_f = 273$, $\theta_0 = 373$, $\delta = 2$, $\lambda_0 = 4$), exhibiting a
$C^\infty([0, \lambda])$ similarity profile solving the one-phase Stefan PDE with strict
temperature bounds. -/
theorem exists_concrete_smooth_boundaryFlux_stefan_witness :
    let a := thermalDiffusivity 5 2 7
    ∃ (lam : ℝ) (y : ℝ → ℝ), 0 < lam ∧ ContDiffOn ℝ ∞ y (Set.Icc 0 lam) ∧
      IsOnePhaseStefanSol 2 3 5 7 273 373 2 2
        (boundaryFluxHeatSource 4 (similarityTemp 273 373 a y))
        (similarityTemp 273 373 a y) (similarityFreeBoundary a lam) ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (similarityFreeBoundary a lam t),
        273 < similarityTemp 273 373 a y x t ∧ similarityTemp 273 373 a y x t < 373 := by
  dsimp only
  obtain ⟨_, hSte, hA, hlam, hsol, hbds⟩ := concreteWitness_sol_bounds (p := 2) (by norm_num)
  have hsmooth := contDiffOn_infty_boundaryFluxProfile_nat (δ := 2) (m := 2)
    (by norm_num) (by norm_num) hSte hA
  push_cast at hsmooth; exact ⟨_, _, hlam, hsmooth, hsol, hbds⟩

end Papers.arxiv_2201_04436.PDE
