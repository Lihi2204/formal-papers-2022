module

/-
Source paper attribution (adapted work):
Authors: Ting Wang, Jaroslaw Knap
Title: Stochastic Deep-Ritz for Parametric Uncertainty Quantification
Source: arXiv:2206.00867 (v3), https://arxiv.org/abs/2206.00867
Copyright © 2022 Ting Wang, Jaroslaw Knap. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided "as-is" without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
Adaptation notice: These Lean 4 modules are an AI-generated mathematical formalization
  adapted and modified from the source preprint.
Non-endorsement: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensors.
-/

public import Papers.arxiv_2206_00867.VariationalModel
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Overdamped Langevin Benchmark and High-Dimensional Ball/Sphere Sampling

Formalization of Section 4.4 of `arXiv:2206.00867v3`: the
overdamped-Langevin-inspired elliptic Dirichlet benchmark on $B(0, 1) \subset \mathbb{R}^d$
(including $d = 4$ and $d = 10$), its Sobolev $W^{1,2}_0(B(0, 1))$ and smooth variational
minimization theory, and high-dimensional uniform ball/sphere Monte Carlo sampling via standard
Gaussian normalization and polar ball point picking.

## Main declarations

- `langevinPotentialScaled`, `langevinPotential`, `langevinHalfPotential`,
  `langevinDiffusivityScaled`, `langevinDiffusivity`, `langevinHalfDiffusivity`,
  `langevinSolScaled`, `langevinSol`, `langevinHalfSol`, `langevinPaperForcing`,
  `langevinScaledForcing`, `langevinLagrangian`: benchmark potentials, diffusivities, solutions,
  forcings, and quadratic elliptic Lagrangian on `Euc[d]`.
- `contDiff_langevinSolScaled`, `gradient_langevinSolScaled`, `langevin_flux_eq`,
  `langevin_strong_divergence_eq`, `langevinSolScaled_eq_on_frontier`: analyticity/smoothness,
  spatial gradient, exponential flux cancellation, strong divergence, and sphere boundary values.
- `langevin_boundary_discrepancy`, `langevin_variational_counterexample`,
  `langevin_stochastic_counterexample`, `langevin_stochastic_counterexample_dim_four`,
  `langevin_stochastic_counterexample_dim_ten`: witnesses for the Section 4.4 factor-of-2
  statement discrepancy in deterministic and stochastic Deep-Ritz formulations.
- `unitBallOpens`, `langevinSobolevEnergy`, `langevin_weak_form_w1p0`,
  `langevinSobolevEnergy_sub_zero_eq`, `langevinSobolevEnergy_unique_min_w1p0`,
  `langevinHalfSol_unique_min_smooth`, `langevinSol_unique_min_repaired_smooth`,
  `langevinHalfSol_stochastic_min_smooth`: $W^{1,2}_0(B(0, 1))$ weak form, quadratic energy-excess
  identity, and unique variational optimality under both factor-of-2 repairs.
- `uniformBallMeasure_eq_uniformDomainMeasure`,
  `map_subtype_uniformSphereMeasure_eq_uniformBoundaryMeasure`, `hasLaw_stdGaussian_of_iIndepFun`,
  `hasLaw_gaussianNormalizedSphere_uniformBoundaryMeasure`,
  `indepFun_sphereDirection_norm_of_iIndepFun`, `hasLaw_polarBallPointPicking`: high-dimensional
  Monte Carlo ball and sphere sampling theory on `Euc[d]`.

## Source correspondence

From `arXiv:2206.00867v3` (`stochastic_deep_Ritz_final.tex`):
- `\label{sec:overdamped}` (lines 984–994): overdamped Langevin potential, diffusivity, forcing,
  unit-ball Dirichlet boundary data, and exact exponential solution family.
- `\label{sec:overdamped}` (lines 1005–1019): uniform ball and sphere Monte Carlo sampling.
- `\label{fig:Langevin_4d}`, `\label{fig:Langevin_10d}` (lines 1023–1068): dimensions $d = 4, 10$.

## Source notes

In Section 4.4 (lines 987–993), for $V(x, Z) = Z(1 + \|x\|^2)$ with $\kappa = \mathrm{e}^{-V}$ and
$u = \mathrm{e}^V$ on $D = B(0, 1) \subset \mathbb{R}^d$, direct differentiation gives
$\kappa \nabla u = 2 Z x$, so $-\nabla \cdot (\kappa \nabla u) = -2 d Z$ (rather than $-d Z$) and
$u|_{\partial B(0, 1)} = \mathrm{e}^{2 Z}$ (rather than $\mathrm{e}^Z$) whenever $Z \neq 0$; hence
$\mathrm{e}^{V(\cdot, Z)}$ is not stationary for $-d Z$ even under smooth interior perturbations
(`langevin_boundary_discrepancy`, `langevin_variational_counterexample`,
`langevin_stochastic_counterexample`). Rescaling to $V_{1/2}(x, Z) = \frac{1}{2} Z(1 + \|x\|^2)$
(`langevinHalfPotential`) restores both $f = -d Z$ and $u|_{\partial B(0, 1)} = \mathrm{e}^Z$;
retaining $V$ corresponds to $f = -2 d Z$ and $u|_{\partial B(0, 1)} = \mathrm{e}^{2 Z}$. Both
consistent formulations are proved uniquely optimal below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Filter TopologicalSpace
open scoped Distributions ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2206_00867

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Overdamped Langevin Potential, Diffusivity, Flux, Divergence, and Boundary Values -/

section PotentialAndFlux

/-- Scaled overdamped Langevin potential $V_\alpha(x, z) = \alpha z (1 + \|x\|^2)$ on `Euc[d]`. -/
noncomputable def langevinPotentialScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) : ℝ :=
  α * z * (1 + ‖x‖ ^ 2)
lemma langevinPotentialScaled_def {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    langevinPotentialScaled α x z = α * z * (1 + ‖x‖ ^ 2) := rfl
@[simp, grind =] lemma langevinPotentialScaled_zero_left {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinPotentialScaled 0 x z = 0 := by simp [langevinPotentialScaled_def]
@[simp, grind =] lemma langevinPotentialScaled_zero_noise {d : ℕ} (α : ℝ) (x : Euc[d]) :
    langevinPotentialScaled α x 0 = 0 := by simp [langevinPotentialScaled_def]

/-- Printed Section 4.4 potential $V(x, z) = z (1 + \|x\|^2)$ (`α = 1`). -/
noncomputable def langevinPotential {d : ℕ} (x : Euc[d]) (z : ℝ) : ℝ := z * (1 + ‖x‖ ^ 2)
lemma langevinPotential_def {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinPotential x z = z * (1 + ‖x‖ ^ 2) := rfl
@[simp, grind =] lemma langevinPotentialScaled_one {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinPotentialScaled 1 x z = langevinPotential x z := by
  simp [langevinPotentialScaled_def, langevinPotential_def]

/-- Rescaled potential $V_{1/2}(x, z) = \frac{1}{2} z (1 + \|x\|^2)$ (`α = 1 / 2`). -/
noncomputable def langevinHalfPotential {d : ℕ} (x : Euc[d]) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * z * (1 + ‖x‖ ^ 2)
lemma langevinHalfPotential_def {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinHalfPotential x z = (1 / 2 : ℝ) * z * (1 + ‖x‖ ^ 2) := rfl
@[simp, grind =] lemma langevinPotentialScaled_half {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinPotentialScaled (1 / 2 : ℝ) x z = langevinHalfPotential x z := rfl

/-- Scaled diffusivity field $\kappa_\alpha(x, z) = \mathrm{e}^{-V_\alpha(x, z)}$. -/
noncomputable def langevinDiffusivityScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) : ℝ :=
  Real.exp (-langevinPotentialScaled α x z)
lemma langevinDiffusivityScaled_def {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    langevinDiffusivityScaled α x z = Real.exp (-langevinPotentialScaled α x z) := rfl

/-- Printed diffusivity $\kappa(x, z) = \mathrm{e}^{-V(x, z)}$ (`α = 1`). -/
noncomputable def langevinDiffusivity {d : ℕ} (x : Euc[d]) (z : ℝ) : ℝ :=
  Real.exp (-langevinPotential x z)
lemma langevinDiffusivity_def {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinDiffusivity x z = Real.exp (-langevinPotential x z) := rfl
@[simp, grind =] lemma langevinDiffusivityScaled_one {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinDiffusivityScaled 1 x z = langevinDiffusivity x z := by
  simp [langevinDiffusivityScaled_def, langevinDiffusivity_def]

/-- Rescaled diffusivity $\kappa_{1/2}(x, z) = \mathrm{e}^{-V_{1/2}(x, z)}$ (`α = 1 / 2`). -/
noncomputable def langevinHalfDiffusivity {d : ℕ} (x : Euc[d]) (z : ℝ) : ℝ :=
  Real.exp (-langevinHalfPotential x z)
lemma langevinHalfDiffusivity_def {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinHalfDiffusivity x z = Real.exp (-langevinHalfPotential x z) := rfl
@[simp, grind =] lemma langevinDiffusivityScaled_half {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinDiffusivityScaled (1 / 2 : ℝ) x z = langevinHalfDiffusivity x z := rfl

/-- Scaled exponential solution field $u_\alpha(x, z) = \mathrm{e}^{V_\alpha(x, z)}$. -/
noncomputable def langevinSolScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) : ℝ :=
  Real.exp (langevinPotentialScaled α x z)
lemma langevinSolScaled_def {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    langevinSolScaled α x z = Real.exp (langevinPotentialScaled α x z) := rfl

/-- Printed candidate solution $u(x, z) = \mathrm{e}^{V(x, z)}$ (`α = 1`). -/
noncomputable def langevinSol {d : ℕ} (x : Euc[d]) (z : ℝ) : ℝ := Real.exp (langevinPotential x z)
lemma langevinSol_def {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinSol x z = Real.exp (langevinPotential x z) := rfl
@[simp, grind =] lemma langevinSolScaled_one {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinSolScaled 1 x z = langevinSol x z := by simp [langevinSolScaled_def, langevinSol_def]

/-- Repaired exponential solution $u_{1/2}(x, z) = \mathrm{e}^{V_{1/2}(x, z)}$ (`α = 1 / 2`). -/
noncomputable def langevinHalfSol {d : ℕ} (x : Euc[d]) (z : ℝ) : ℝ :=
  Real.exp (langevinHalfPotential x z)
lemma langevinHalfSol_def {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinHalfSol x z = Real.exp (langevinHalfPotential x z) := rfl
@[simp, grind =] lemma langevinSolScaled_half {d : ℕ} (x : Euc[d]) (z : ℝ) :
    langevinSolScaled (1 / 2 : ℝ) x z = langevinHalfSol x z := rfl

/-- Printed Section 4.4 forcing $f(x, z) = -d z$. -/
noncomputable def langevinPaperForcing (d : ℕ) (z : ℝ) : ℝ := -(d : ℝ) * z
lemma langevinPaperForcing_def (d : ℕ) (z : ℝ) : langevinPaperForcing d z = -(d : ℝ) * z := rfl

/-- Scaled elliptic forcing $f_\alpha(z) = -2 \alpha d z$ corresponding to $u_\alpha$. -/
noncomputable def langevinScaledForcing (d : ℕ) (α z : ℝ) : ℝ := -2 * α * (d : ℝ) * z
lemma langevinScaledForcing_def (d : ℕ) (α z : ℝ) :
    langevinScaledForcing d α z = -2 * α * (d : ℝ) * z := rfl
@[simp, grind =] lemma langevinScaledForcing_half (d : ℕ) (z : ℝ) :
    langevinScaledForcing d 2⁻¹ z = langevinPaperForcing d z := by
  rw [langevinScaledForcing_def, langevinPaperForcing_def]; ring

/-- One-dimensional noise-vector (`Euc[1]`) lift of `langevinDiffusivityScaled`. -/
noncomputable def langevinDiffusivityVec {d : ℕ} (α : ℝ) (x : Euc[d]) (z : Euc[1]) : ℝ :=
  langevinDiffusivityScaled α x (z 0)
lemma langevinDiffusivityVec_def {d : ℕ} (α : ℝ) (x : Euc[d]) (z : Euc[1]) :
    langevinDiffusivityVec α x z = langevinDiffusivityScaled α x (z 0) := rfl
@[simp, grind =] lemma langevinDiffusivityVec_apply {d : ℕ} (α : ℝ) (x : Euc[d]) (z : Euc[1]) :
    langevinDiffusivityVec α x z = langevinDiffusivityScaled α x (z 0) := rfl

/-- One-dimensional noise-vector (`Euc[1]`) lift of `langevinSolScaled`. -/
noncomputable def langevinSolVec {d : ℕ} (α : ℝ) (x : Euc[d]) (z : Euc[1]) : ℝ :=
  langevinSolScaled α x (z 0)
lemma langevinSolVec_def {d : ℕ} (α : ℝ) (x : Euc[d]) (z : Euc[1]) :
    langevinSolVec α x z = langevinSolScaled α x (z 0) := rfl
@[simp, grind =] lemma langevinSolVec_apply {d : ℕ} (α : ℝ) (x : Euc[d]) (z : Euc[1]) :
    langevinSolVec α x z = langevinSolScaled α x (z 0) := rfl

/-- Quadratic elliptic Deep-Ritz Lagrangian $I(x, u, g, \kappa) = \frac{1}{2} \kappa \|g\|^2 - f u$
with spatial-constant forcing `f`. -/
noncomputable def langevinLagrangian {d : ℕ} (f : ℝ) (_x : Euc[d]) (u : ℝ) (g : Euc[d]) (κ : ℝ) :
    ℝ := (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 - f * u
lemma langevinLagrangian_def {d : ℕ} (f : ℝ) (x : Euc[d]) (u : ℝ) (g : Euc[d]) (κ : ℝ) :
    langevinLagrangian f x u g κ = (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 - f * u := rfl
@[simp, grind =] lemma langevinLagrangian_apply {d : ℕ} (f : ℝ) (x : Euc[d]) (u : ℝ) (g : Euc[d])
    (κ : ℝ) : langevinLagrangian f x u g κ = (1 / 2 : ℝ) * κ * ‖g‖ ^ 2 - f * u := rfl

/-- Positive diffusivity bound: $\kappa_\alpha(x, z) > 0$ everywhere. -/
theorem langevinDiffusivityScaled_pos {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    0 < langevinDiffusivityScaled α x z := Real.exp_pos _

/-- Exact pointwise product $\kappa_\alpha(x, z) u_\alpha(x, z) = 1$. -/
@[simp, grind =] theorem langevinDiffusivityScaled_mul_solScaled {d : ℕ} (α : ℝ) (x : Euc[d])
    (z : ℝ) : langevinDiffusivityScaled α x z * langevinSolScaled α x z = 1 := by
  rw [langevinDiffusivityScaled_def, langevinSolScaled_def, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]

/-- Smoothness (`ContDiff ℝ r` for every `r`, including `r = ⊤` and `r = ∞`) of
`x ↦ langevinPotentialScaled α x z`. -/
theorem contDiff_langevinPotentialScaled {d : ℕ} {r : WithTop ℕ∞} (α z : ℝ) :
    ContDiff ℝ r (fun x : Euc[d] ↦ langevinPotentialScaled α x z) :=
  contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ))

/-- Joint smoothness (`ContDiff ℝ r`) of `(x, z) ↦ langevinPotentialScaled α x z`. -/
theorem contDiff_uncurry_langevinPotentialScaled {d : ℕ} {r : WithTop ℕ∞} (α : ℝ) :
    ContDiff ℝ r (fun p : Euc[d] × ℝ ↦ langevinPotentialScaled α p.1 p.2) :=
  (contDiff_const.mul contDiff_snd).mul
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst))

/-- Smoothness (`ContDiff ℝ r`) of `x ↦ langevinDiffusivityScaled α x z` on `Euc[d]`. -/
theorem contDiff_langevinDiffusivityScaled {d : ℕ} {r : WithTop ℕ∞} (α z : ℝ) :
    ContDiff ℝ r (fun x : Euc[d] ↦ langevinDiffusivityScaled α x z) :=
  Real.contDiff_exp.comp (contDiff_langevinPotentialScaled α z).neg

/-- Smoothness (`ContDiff ℝ r`, in particular `ContDiff ℝ ⊤` and `ContDiff ℝ ∞`) of
`x ↦ langevinSolScaled α x z` on `Euc[d]`. -/
theorem contDiff_langevinSolScaled {d : ℕ} {r : WithTop ℕ∞} (α z : ℝ) :
    ContDiff ℝ r (fun x : Euc[d] ↦ langevinSolScaled α x z) :=
  Real.contDiff_exp.comp (contDiff_langevinPotentialScaled α z)

/-- Joint smoothness (`ContDiff ℝ r`) of `(x, z) ↦ langevinSolScaled α x z`. -/
theorem contDiff_uncurry_langevinSolScaled {d : ℕ} {r : WithTop ℕ∞} (α : ℝ) :
    ContDiff ℝ r (fun p : Euc[d] × ℝ ↦ langevinSolScaled α p.1 p.2) :=
  Real.contDiff_exp.comp (contDiff_uncurry_langevinPotentialScaled α)

/-- Exact spatial `HasGradientAt` of `langevinPotentialScaled`:
$\nabla_x V_\alpha(x, z) = (2\alpha z) x$. -/
theorem hasGradientAt_langevinPotentialScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    HasGradientAt (fun y : Euc[d] ↦ langevinPotentialScaled α y z) ((2 * α * z) • x) x := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc[d]) (2 * α * z) (α * z) x
  have hfun : (fun y : Euc[d] ↦ 2 * α * z / 2 * ‖y‖ ^ 2 + α * z) =
      fun y ↦ langevinPotentialScaled α y z := by ext y; rw [langevinPotentialScaled_def]; ring
  rwa [hfun] at h

/-- Spatial gradient formula $\nabla_x V_\alpha(x, z) = (2\alpha z) x$. -/
theorem gradient_langevinPotentialScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    gradient (fun y : Euc[d] ↦ langevinPotentialScaled α y z) x = (2 * α * z) • x :=
  (hasGradientAt_langevinPotentialScaled α x z).gradient

/-- Exact spatial `HasGradientAt` for `langevinSolScaled`:
$\nabla_x u_\alpha(x, z) = (2 \alpha z \mathrm{e}^{V_\alpha(x, z)}) x$. -/
theorem hasGradientAt_langevinSolScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    HasGradientAt (fun y : Euc[d] ↦ langevinSolScaled α y z)
      ((2 * α * z * Real.exp (langevinPotentialScaled α x z)) • x) x := by
  have h := HasDerivAt.comp_hasGradientAt (g := fun y : Euc[d] ↦ langevinPotentialScaled α y z)
    (Real.hasDerivAt_exp (langevinPotentialScaled α x z))
    (hasGradientAt_langevinPotentialScaled α x z)
  simpa only [Function.comp_def, ← langevinSolScaled_def, smul_smul, mul_comm] using h

/-- Exact spatial gradient of `langevinSolScaled`:
$\nabla_x u_\alpha(x, z) = (2 \alpha z \mathrm{e}^{V_\alpha(x, z)}) x$. -/
theorem gradient_langevinSolScaled {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    gradient (fun y : Euc[d] ↦ langevinSolScaled α y z) x =
      (2 * α * z * Real.exp (langevinPotentialScaled α x z)) • x :=
  (hasGradientAt_langevinSolScaled α x z).gradient

/-- Exact spatial gradient of `langevinSol` (`α = 1`). -/
theorem gradient_langevinSol {d : ℕ} (x : Euc[d]) (z : ℝ) :
    gradient (fun y : Euc[d] ↦ langevinSol y z) x =
      (2 * z * Real.exp (langevinPotential x z)) • x := by
  simpa [langevinSolScaled_one, langevinPotentialScaled_one] using gradient_langevinSolScaled 1 x z

/-- Exact spatial gradient of `langevinHalfSol` (`α = 1 / 2`). -/
theorem gradient_langevinHalfSol {d : ℕ} (x : Euc[d]) (z : ℝ) :
    gradient (fun y : Euc[d] ↦ langevinHalfSol y z) x =
      (z * Real.exp (langevinHalfPotential x z)) • x := by
  have h := gradient_langevinSolScaled (1 / 2 : ℝ) x z
  rw [show 2 * (1 / 2 : ℝ) * z = z by ring] at h
  simpa only [langevinSolScaled_half, langevinPotentialScaled_half] using h

/-- **Exact exponential cancellation in the elliptic flux**:
$\kappa_\alpha(x, z) \nabla_x u_\alpha(x, z) = (2 \alpha z) x$. -/
theorem langevin_flux_eq {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    langevinDiffusivityScaled α x z • gradient (fun y : Euc[d] ↦ langevinSolScaled α y z) x =
      (2 * α * z) • x := by
  rw [gradient_langevinSolScaled, smul_smul, langevinDiffusivityScaled_def]
  congr 1; rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Coordinatewise identity for the elliptic flux component at a coordinate-updated point. -/
theorem langevin_flux_coord_eq {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) (i : Fin d) (t : ℝ) :
    langevinDiffusivityScaled α (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
      gradient (fun y : Euc[d] ↦ langevinSolScaled α y z)
        (WithLp.toLp 2 (Function.update x.ofLp i t)) i = 2 * α * z * t := by
  have h := congrArg (fun v : Euc[d] ↦ v i)
    (langevin_flux_eq α (WithLp.toLp 2 (Function.update x.ofLp i t)) z)
  simpa [PiLp.smul_apply, smul_eq_mul] using h

/-- **Exact strong divergence** of the scaled overdamped Langevin elliptic operator on `Euc[d]`:
$-\sum_{i=1}^d \partial_{x_i} (\kappa_\alpha \partial_{x_i} u_\alpha)(x, z) = -2 \alpha d z$. -/
theorem langevin_strong_divergence_eq {d : ℕ} (α : ℝ) (x : Euc[d]) (z : ℝ) :
    -∑ i : Fin d, deriv (fun t : ℝ ↦
      langevinDiffusivityScaled α (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
        gradient (fun y : Euc[d] ↦ langevinSolScaled α y z)
          (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) = -2 * α * (d : ℝ) * z := by
  have hcoord : ∀ i : Fin d, (fun t : ℝ ↦
      langevinDiffusivityScaled α (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
        gradient (fun y : Euc[d] ↦ langevinSolScaled α y z)
          (WithLp.toLp 2 (Function.update x.ofLp i t)) i) = fun t ↦ (2 * α * z) * t :=
    fun i ↦ funext (langevin_flux_coord_eq α x z i)
  have hderiv : ∀ i : Fin d, deriv (fun t : ℝ ↦ (2 * α * z) * t) (x i) = 2 * α * z := fun i ↦ by
    have hd := (hasDerivAt_id (x i)).const_mul (2 * α * z); rw [mul_one] at hd; exact hd.deriv
  simp_rw [hcoord, hderiv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Unit-sphere evaluation: for $x \in \partial B(0, 1) \subset \mathbb{R}^d$,
$u_\alpha(x, z) = \mathrm{e}^{2 \alpha z}$. -/
theorem langevinSolScaled_eq_on_frontier {d : ℕ} (α : ℝ) {x : Euc[d]}
    (hx : x ∈ frontier (ball (0 : Euc[d]) 1)) (z : ℝ) :
    langevinSolScaled α x z = Real.exp (2 * α * z) := by
  have hxs : x ∈ sphere (0 : Euc[d]) 1 := by rwa [frontier_ball (0 : Euc[d]) one_ne_zero] at hx
  rw [langevinSolScaled_def, langevinPotentialScaled_def, mem_sphere_zero_iff_norm.mp hxs, one_pow]
  congr 1; ring

end PotentialAndFlux

/-! ### Factor-of-2 Statement Discrepancy Witnesses on `B(0, 1)` -/

section DiscrepancyWitnesses

/-- **Boundary value discrepancy (`α = 1`)**: at every point of $\partial B(0, 1)$ ($d \ge 1$) and
every $z \neq 0$, $\mathrm{e}^{V(x, z)} = \mathrm{e}^{2 z} \neq \mathrm{e}^z$. -/
theorem langevin_boundary_discrepancy {d : ℕ} {x : Euc[d]}
    (hx : x ∈ frontier (ball (0 : Euc[d]) 1)) {z : ℝ} (hz : z ≠ 0) :
    Real.exp (langevinPotential x z) = Real.exp (2 * z) ∧
      Real.exp (langevinPotential x z) ≠ Real.exp z := by
  have heq : Real.exp (langevinPotential x z) = Real.exp (2 * z) := by
    simpa [langevinSolScaled_one, langevinSol_def] using langevinSolScaled_eq_on_frontier 1 hx z
  exact ⟨heq, fun h ↦ hz (by have := Real.exp_injective (heq.symm.trans h); linarith)⟩

/-- Open unit ball $B(0, 1) \subset \mathbb{R}^d$ bundled as `Opens Euc[d]`. -/
noncomputable def unitBallOpens (d : ℕ) : Opens Euc[d] := ⟨ball (0 : Euc[d]) 1, isOpen_ball⟩
lemma coe_unitBallOpens (d : ℕ) : (unitBallOpens d : Set Euc[d]) = ball (0 : Euc[d]) 1 := rfl

/-- Integration by parts on `Euc[d]` for $x \mapsto x$ against smooth $\varphi$ compactly supported
in $B(0, 1)$:
$\int_{B(0, 1)} \langle x, \nabla \varphi(x) \rangle \, dx = -d \int_{B(0, 1)} \varphi(x) \, dx$. -/
theorem setIntegral_inner_self_gradient_eq {d : ℕ} {φ : Euc[d] → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ ball (0 : Euc[d]) 1) :
    (∫ x in ball (0 : Euc[d]) 1, ⟪x, gradient φ x⟫) =
      -(d : ℝ) * ∫ x in ball (0 : Euc[d]) 1, φ x := by
  let ψ : 𝓓(unitBallOpens d, ℝ) := ⟨φ, hφ, hφc, hφs⟩
  have hId : TauCeti.HasWeakFDerivOn (volume : Measure Euc[d]) (unitBallOpens d) (fun x ↦ x)
      (fun _ ↦ ContinuousLinearMap.id ℝ Euc[d]) := by
    have hf : fderiv ℝ (fun x : Euc[d] ↦ x) = fun _ ↦ ContinuousLinearMap.id ℝ Euc[d] :=
      funext fun _ ↦ fderiv_fun_id
    exact hf ▸ TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hf ▸ continuousOn_const.locallyIntegrableOn isOpen_ball.measurableSet)
      (fun _ _ ↦ differentiableAt_id)
  have hdiv := hId.integral_inner_gradient_eq_neg_integral_smul_trace ψ
  have htr : LinearMap.trace ℝ Euc[d] (ContinuousLinearMap.id ℝ Euc[d] : Euc[d] →ₗ[ℝ] Euc[d]) =
      (d : ℝ) := by simp
  have hleft : (∫ x in ball (0 : Euc[d]) 1, ⟪x, gradient φ x⟫) =
      ∫ x, ⟪gradient (ψ : Euc[d] → ℝ) x, x⟫ := by
    change (∫ x in ball (0 : Euc[d]) 1, ⟪x, gradient (ψ : Euc[d] → ℝ) x⟫) = _
    rw [ψ.setIntegral_inner_gradient_eq_integral_inner_gradient (fun x ↦ x) hφs]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hright : (∫ x, (ψ : Euc[d] → ℝ) x •
      LinearMap.trace ℝ Euc[d] (ContinuousLinearMap.id ℝ Euc[d] : Euc[d] →ₗ[ℝ] Euc[d])) =
      (d : ℝ) * ∫ x in ball (0 : Euc[d]) 1, φ x := by
    have hψ_eq : (ψ : Euc[d] → ℝ) = φ := rfl
    simp_rw [htr, hψ_eq, smul_eq_mul, mul_comm _ (d : ℝ)]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)]
  rw [hleft, hdiv, hright, neg_mul]

private lemma exists_smooth_bump_unitBall_integral_pos {d : ℕ} :
    ∃ φ : Euc[d] → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ ball (0 : Euc[d]) 1 ∧ 0 < ∫ x in ball (0 : Euc[d]) 1, φ x := by
  obtain ⟨φ, hφs, hφc, hφ, hφr, hφ0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (ball_mem_nhds (0 : Euc[d]) zero_lt_one)
  have hpos : 0 < ∫ x, φ x :=
    hφ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) hφc
      (fun x ↦ (hφr (mem_range_self x)).1) (by rw [hφ0]; exact one_ne_zero)
  have heq : (∫ x in ball (0 : Euc[d]) 1, φ x) = ∫ x, φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h)
  exact ⟨φ, hφ, hφc, hφs, heq.symm ▸ hpos⟩

private lemma integrableOn_unitBall_of_continuous {d : ℕ} {g : Euc[d] → ℝ} (hg : Continuous g) :
    IntegrableOn g (ball (0 : Euc[d]) 1) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma smooth_energy_perturbation_eq {d : ℕ} (α z f ε : ℝ) {φ : Euc[d] → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ ball (0 : Euc[d]) 1) :
    (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖gradient (fun y ↦ langevinSolScaled α y z + ε * φ y) x‖ ^ 2 -
          f * (langevinSolScaled α x z + ε * φ x))) -
      (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖gradient (fun y ↦ langevinSolScaled α y z) x‖ ^ 2 -
          f * langevinSolScaled α x z)) =
      ε * ((-2 * α * (d : ℝ) * z - f) * ∫ x in ball (0 : Euc[d]) 1, φ x) +
        ε ^ 2 * ∫ x in ball (0 : Euc[d]) 1,
          (1 / 2 : ℝ) * langevinDiffusivityScaled α x z * ‖gradient φ x‖ ^ 2 := by
  let u₀ : Euc[d] → ℝ := fun y ↦ langevinSolScaled α y z
  let κ₀ : Euc[d] → ℝ := fun y ↦ langevinDiffusivityScaled α y z
  have hu₀ : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_langevinSolScaled α z
  have hκ₀ : ContDiff ℝ (⊤ : ℕ∞) κ₀ := contDiff_langevinDiffusivityScaled α z
  have hinf : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hgrad_pert : ∀ x,
      gradient (fun y ↦ u₀ y + ε * φ y) x = gradient u₀ x + ε • gradient φ x := fun x ↦ by
    have hfun : (fun y ↦ u₀ y + ε * φ y) = u₀ + ε • φ := rfl
    rw [hfun, TauCeti.gradient_add (hu₀.differentiable hinf x)
      ((hφ.differentiable hinf x).const_smul ε), TauCeti.gradient_const_smul, RCLike.conj_to_real]
  have hcu₀ : Continuous (gradient u₀) := hu₀.continuous_gradient hinf
  have hcφ : Continuous (gradient φ) := hφ.continuous_gradient hinf
  have hI0 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f * u₀ x)
      (ball (0 : Euc[d]) 1) volume :=
    integrableOn_unitBall_of_continuous (((continuous_const.mul hκ₀.continuous).mul
      (hcu₀.norm.pow 2)).sub (continuous_const.mul hu₀.continuous))
  have hIlin : IntegrableOn (fun x ↦ κ₀ x * ⟪gradient u₀ x, gradient φ x⟫ - f * φ x)
      (ball (0 : Euc[d]) 1) volume :=
    integrableOn_unitBall_of_continuous
      ((hκ₀.continuous.mul (hcu₀.inner hcφ)).sub (continuous_const.mul hφ.continuous))
  have hIquad : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * κ₀ x * ‖gradient φ x‖ ^ 2)
      (ball (0 : Euc[d]) 1) volume :=
    integrableOn_unitBall_of_continuous
      ((continuous_const.mul hκ₀.continuous).mul (hcφ.norm.pow 2))
  have hpt : ∀ x,
      (1 / 2 : ℝ) * κ₀ x * ‖gradient (fun y ↦ u₀ y + ε * φ y) x‖ ^ 2 - f * (u₀ x + ε * φ x) =
      ((1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f * u₀ x) +
        (ε * (κ₀ x * ⟪gradient u₀ x, gradient φ x⟫ - f * φ x) +
          ε ^ 2 * ((1 / 2 : ℝ) * κ₀ x * ‖gradient φ x‖ ^ 2)) := fun x ↦ by
    rw [hgrad_pert x, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have hIpert : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * κ₀ x *
      ‖gradient (fun y ↦ u₀ y + ε * φ y) x‖ ^ 2 - f * (u₀ x + ε * φ x))
      (ball (0 : Euc[d]) 1) volume := by
    rw [funext hpt]; exact hI0.add ((hIlin.const_mul ε).add (hIquad.const_mul (ε ^ 2)))
  change (∫ x in ball (0 : Euc[d]) 1, ((1 / 2 : ℝ) * κ₀ x *
      ‖gradient (fun y ↦ u₀ y + ε * φ y) x‖ ^ 2 - f * (u₀ x + ε * φ x))) -
    (∫ x in ball (0 : Euc[d]) 1, ((1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f * u₀ x)) = _
  rw [← integral_sub hIpert hI0]
  have hsub_eq : (fun x ↦ ((1 / 2 : ℝ) * κ₀ x * ‖gradient (fun y ↦ u₀ y + ε * φ y) x‖ ^ 2 -
      f * (u₀ x + ε * φ x)) - ((1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f * u₀ x)) =
      fun x ↦ ε * (κ₀ x * ⟪gradient u₀ x, gradient φ x⟫ - f * φ x) +
        ε ^ 2 * ((1 / 2 : ℝ) * κ₀ x * ‖gradient φ x‖ ^ 2) := by ext x; rw [hpt x]; ring
  rw [hsub_eq, integral_add (hIlin.const_mul ε) (hIquad.const_mul (ε ^ 2)), integral_const_mul,
    integral_const_mul]
  congr 2
  have hflux : ∀ x, κ₀ x * ⟪gradient u₀ x, gradient φ x⟫ = (2 * α * z) * ⟪x, gradient φ x⟫ :=
    fun x ↦ by rw [← real_inner_smul_left, langevin_flux_eq α x z, real_inner_smul_left]
  simp_rw [hflux]
  have hIinner : IntegrableOn (fun x ↦ (2 * α * z) * ⟪x, gradient φ x⟫)
      (ball (0 : Euc[d]) 1) volume :=
    integrableOn_unitBall_of_continuous (continuous_const.mul (continuous_id.inner hcφ))
  have hIfφ : IntegrableOn (fun x ↦ f * φ x) (ball (0 : Euc[d]) 1) volume :=
    integrableOn_unitBall_of_continuous (continuous_const.mul hφ.continuous)
  rw [integral_sub hIinner hIfφ, integral_const_mul, integral_const_mul,
    setIntegral_inner_self_gradient_eq hφ hφc hφs]
  ring

/-- **Strong PDE and variational non-minimality witness (`langevin_variational_counterexample`)**:
for every $d \ge 1$ and $z \neq 0$, under the printed potential $V(x, z) = z(1 + \|x\|^2)$ and
forcing $f(x, z) = -d z$:
1. the strong divergence of $\mathrm{e}^V$ is $-2 d z \neq -d z$; and
2. there exists a smooth compactly supported perturbation $\varphi \in C_c^\infty(B(0, 1))$ and
   $\varepsilon \in \mathbb{R}$ agreeing with $\mathrm{e}^{V(\cdot, z)}$ outside $B(0, 1)$ (hence
   on $\partial B(0, 1)$) that achieves strictly smaller variational energy on $B(0, 1)$. -/
theorem langevin_variational_counterexample {d : ℕ} [NeZero d] {z : ℝ} (hz : z ≠ 0) :
    (∀ x : Euc[d],
      -∑ i : Fin d, deriv (fun t : ℝ ↦
        Real.exp (-langevinPotential (WithLp.toLp 2 (Function.update x.ofLp i t)) z) *
          gradient (fun y : Euc[d] ↦ Real.exp (langevinPotential y z))
            (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) = -2 * (d : ℝ) * z) ∧
    (-2 * (d : ℝ) * z ≠ -(d : ℝ) * z) ∧
    ∃ (φ : Euc[d] → ℝ) (ε : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball (0 : Euc[d]) 1 ∧
      (∀ x ∉ ball (0 : Euc[d]) 1,
        Real.exp (langevinPotential x z) + ε * φ x = Real.exp (langevinPotential x z)) ∧
      (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * Real.exp (-langevinPotential x z) *
            ‖gradient (fun y ↦ Real.exp (langevinPotential y z) + ε * φ y) x‖ ^ 2 -
            (-(d : ℝ) * z) * (Real.exp (langevinPotential x z) + ε * φ x))) <
        (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * Real.exp (-langevinPotential x z) *
            ‖gradient (fun y ↦ Real.exp (langevinPotential y z)) x‖ ^ 2 -
            (-(d : ℝ) * z) * Real.exp (langevinPotential x z))) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdiv : ∀ x : Euc[d],
      -∑ i : Fin d, deriv (fun t : ℝ ↦
        Real.exp (-langevinPotential (WithLp.toLp 2 (Function.update x.ofLp i t)) z) *
          gradient (fun y : Euc[d] ↦ Real.exp (langevinPotential y z))
            (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) = -2 * (d : ℝ) * z := fun x ↦ by
    simpa [langevinDiffusivityScaled_one, langevinSolScaled_one, langevinDiffusivity_def,
      langevinSol_def] using langevin_strong_divergence_eq 1 x z
  obtain ⟨φ, hφ, hφc, hφs, hφint⟩ := exists_smooth_bump_unitBall_integral_pos (d := d)
  set A : ℝ := (-(d : ℝ) * z) * ∫ x in ball (0 : Euc[d]) 1, φ x
  set B : ℝ := ∫ x in ball (0 : Euc[d]) 1,
    (1 / 2 : ℝ) * Real.exp (-langevinPotential x z) * ‖gradient φ x‖ ^ 2
  have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd_ne) hz) hφint.ne'
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ by
    have := (Real.exp_pos (-langevinPotential x z)).le; positivity
  let ε : ℝ := -A / (2 * (B + 1))
  have hquad_neg : ε * A + ε ^ 2 * B < 0 := by
    have hle : ε * A + ε ^ 2 * B ≤ ε * A + ε ^ 2 * (B + 1) := by gcongr; linarith
    have hexact : ε * A + ε ^ 2 * (B + 1) = -(A ^ 2) / (4 * (B + 1)) := by
      simp only [ε]; field_simp; ring
    linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hA_ne))
      (by linarith : (0 : ℝ) < 4 * (B + 1))]
  refine ⟨hdiv, fun h ↦ mul_ne_zero hd_ne hz (by linarith), φ, ε, hφ, hφc, hφs, fun x hx ↦ ?_, ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h), mul_zero, add_zero]
  · have hdiff := smooth_energy_perturbation_eq 1 z (-(d : ℝ) * z) ε hφ hφc hφs
    simp only [langevinDiffusivityScaled_one, langevinSolScaled_one, langevinDiffusivity_def,
      langevinSol_def] at hdiff
    have hcoef : (-2 * 1 * (d : ℝ) * z - -(d : ℝ) * z) * ∫ x in ball (0 : Euc[d]) 1, φ x = A := by
      simp only [A]; ring
    rw [hcoef] at hdiff; change _ - _ = ε * A + ε ^ 2 * B at hdiff; linarith

private lemma integrable_unitBall_prod_of_continuous {d : ℕ} {μZ : Measure Euc[1]}
    [IsFiniteMeasure μZ] {R : ℝ} (hsupp : ∀ᵐ z ∂μZ, z ∈ closedBall (0 : Euc[1]) R)
    {F : Euc[d] × Euc[1] → ℝ} (hF : Continuous F) :
    Integrable F ((volume.restrict (ball (0 : Euc[d]) 1)).prod μZ) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Euc[d]) 1).prod
    (isCompact_closedBall (0 : Euc[1]) R)).exists_bound_of_continuousOn hF.continuousOn
  have haeX : ∀ᵐ x ∂volume.restrict (ball (0 : Euc[d]) 1), x ∈ closedBall (0 : Euc[d]) 1 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with _ hx
      using ball_subset_closedBall hx
  have : IsFiniteMeasure ((volume : Measure Euc[d]).restrict (ball (0 : Euc[d]) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have haeProd : ∀ᵐ p ∂(volume.restrict (ball (0 : Euc[d]) 1)).prod μZ,
      p ∈ closedBall (0 : Euc[d]) 1 ×ˢ closedBall (0 : Euc[1]) R := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)]
    filter_upwards [haeX] with x hx; filter_upwards [hsupp] with z hz using ⟨hx, hz⟩
  exact Integrable.of_bound hF.aestronglyMeasurable C
    (by filter_upwards [haeProd] with p hp using hC p hp)

/-- The parameter set $\{z \in \mathbb{R}^1 \mid z_0 \in (0, 1)\}$ has Lebesgue measure `1`. -/
theorem volume_unitIntervalEucOne : volume {z : Euc[1] | z 0 ∈ Ioo (0 : ℝ) 1} = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 1)
  have hset : {z : Euc[1] | z 0 ∈ Ioo (0 : ℝ) 1} =
      WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) := by ext z; simp
  have hm : MeasurableSet (Set.pi univ fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hset, hmp.measure_preimage hm.nullMeasurableSet, Real.volume_pi_Ioo]; simp

/-- **Stochastic Deep-Ritz non-minimality witness (`langevin_stochastic_counterexample`)**: for
every $d \ge 1$ and $\mu_Z = \mathrm{Unif}(\{z \in \mathbb{R}^1 \mid z_0 \in (0, 1)\})$, there
exists a smooth perturbation $u_{\mathrm{pert}}(x, z) = \mathrm{e}^{V(x, z_0)} + \varepsilon
\varphi(x)$ matching $\mathrm{e}^{V(x, z_0)}$ outside $B(0, 1)$ (hence on $\partial B(0, 1)$) that
achieves strictly smaller `scalarParamStochasticFunctional` and `probabilisticRitzLoss` than the
printed candidate $\mathrm{e}^{V(x, z_0)}$ under the printed forcing $f(x, z) = -d z_0$. -/
theorem langevin_stochastic_counterexample (d : ℕ) [NeZero d] :
    let SZ : Set Euc[1] := {z : Euc[1] | z 0 ∈ Ioo (0 : ℝ) 1}
    let μZ : Measure Euc[1] := uniformDomainMeasure SZ
    let D : Set Euc[d] := ball (0 : Euc[d]) 1
    let uPaper : Euc[d] → Euc[1] → ℝ := fun x z ↦ Real.exp (langevinPotential x (z 0))
    let κPaper : Euc[d] → Euc[1] → ℝ := fun x z ↦ Real.exp (-langevinPotential x (z 0))
    ∃ (φ : Euc[d] → ℝ) (ε : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧
      (∀ x ∉ D, ∀ z : Euc[1], uPaper x z + ε * φ x = uPaper x z) ∧
      (∫ z, (∫ x in D, ((1 / 2 : ℝ) * κPaper x z *
            ‖gradient (fun y ↦ uPaper y z + ε * φ y) x‖ ^ 2 -
          langevinPaperForcing d (z 0) * (uPaper x z + ε * φ x))) ∂μZ) <
        (∫ z, (∫ x in D, ((1 / 2 : ℝ) * κPaper x z *
            ‖gradient (fun y ↦ uPaper y z) x‖ ^ 2 -
          langevinPaperForcing d (z 0) * uPaper x z)) ∂μZ) ∧
      (∫ p, ((1 / 2 : ℝ) * κPaper p.1 p.2 *
            ‖gradient (fun y ↦ uPaper y p.2 + ε * φ y) p.1‖ ^ 2 -
          langevinPaperForcing d (p.2 0) * (uPaper p.1 p.2 + ε * φ p.1))
          ∂((uniformDomainMeasure D).prod μZ)) <
        (∫ p, ((1 / 2 : ℝ) * κPaper p.1 p.2 *
            ‖gradient (fun y ↦ uPaper y p.2) p.1‖ ^ 2 -
          langevinPaperForcing d (p.2 0) * uPaper p.1 p.2)
          ∂((uniformDomainMeasure D).prod μZ)) := by
  intro SZ μZ D uPaper κPaper
  have hvolSZ : volume SZ = 1 := volume_unitIntervalEucOne
  have hprobZ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_uniformDomainMeasure (by simp [hvolSZ]) (by simp [hvolSZ])
  have hc0 : Continuous (fun z : Euc[1] ↦ z 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have haeSZ : ∀ᵐ z ∂μZ, z ∈ SZ := by
    rw [show μZ = (volume SZ)⁻¹ • volume.restrict SZ from rfl, hvolSZ, inv_one, one_smul]
    exact ae_restrict_mem (measurableSet_Ioo.preimage hc0.measurable)
  have hsuppZ : ∀ᵐ z ∂μZ, z ∈ closedBall (0 : Euc[1]) 1 := by
    filter_upwards [haeSZ] with z hz
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_of_nonneg hz.1.le, Real.sqrt_sq hz.1.le]; exact hz.2.le
  obtain ⟨φ, hφ, hφc, hφs, hφint⟩ := exists_smooth_bump_unitBall_integral_pos (d := d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hintZ : Integrable (fun z : Euc[1] ↦ z 0) μZ :=
    Integrable.of_bound hc0.aestronglyMeasurable 1 (by
      filter_upwards [haeSZ] with z hz; rw [Real.norm_of_nonneg hz.1.le]; exact hz.2.le)
  have hZpos : 0 < ∫ z, z 0 ∂μZ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [haeSZ] with z hz using hz.1.le) hintZ]
    have hSZ_one : μZ SZ = 1 := by
      rw [show μZ = (volume SZ)⁻¹ • volume.restrict SZ from rfl, hvolSZ, inv_one, one_smul,
        Measure.restrict_apply_self, hvolSZ]
    exact zero_lt_one.trans_le (hSZ_one.symm.trans_le (measure_mono fun z hz ↦ hz.1.ne'))
  set A : ℝ := -(d : ℝ) * (∫ z, z 0 ∂μZ) * (∫ x in D, φ x)
  have hA_neg : A < 0 := by
    have : 0 < (d : ℝ) * (∫ z, z 0 ∂μZ) * (∫ x in D, φ x) := by positivity
    simp only [A]; linarith
  have hinf : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hcφ : Continuous (gradient φ) := hφ.continuous_gradient hinf
  have hcV : Continuous (fun p : Euc[d] × Euc[1] ↦ langevinPotential p.1 (p.2 0)) :=
    (hc0.comp continuous_snd).mul (continuous_const.add ((continuous_norm.pow 2).comp
      continuous_fst))
  have hintQ_prod : Integrable (fun p : Euc[d] × Euc[1] ↦
      (1 / 2 : ℝ) * Real.exp (-langevinPotential p.1 (p.2 0)) * ‖gradient φ p.1‖ ^ 2)
      ((volume.restrict D).prod μZ) :=
    integrable_unitBall_prod_of_continuous hsuppZ
      (((continuous_const.mul (Real.continuous_exp.comp hcV.neg)).mul
        ((hcφ.comp continuous_fst).norm.pow 2)))
  set B : ℝ := ∫ z, (∫ x in D,
    (1 / 2 : ℝ) * Real.exp (-langevinPotential x (z 0)) * ‖gradient φ x‖ ^ 2) ∂μZ
  have hB_nn : 0 ≤ B := integral_nonneg fun z ↦ integral_nonneg fun x ↦ by
    have := (Real.exp_pos (-langevinPotential x (z 0))).le; positivity
  let ε : ℝ := -A / (2 * (B + 1))
  have hquad_neg : ε * A + ε ^ 2 * B < 0 := by
    have hle : ε * A + ε ^ 2 * B ≤ ε * A + ε ^ 2 * (B + 1) := by gcongr; linarith
    have hexact : ε * A + ε ^ 2 * (B + 1) = -(A ^ 2) / (4 * (B + 1)) := by
      simp only [ε]; field_simp; ring
    linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hA_neg.ne))
      (by linarith : (0 : ℝ) < 4 * (B + 1))]
  have hcSol : Continuous (fun p : Euc[d] × Euc[1] ↦ uPaper p.1 p.2) := Real.continuous_exp.comp hcV
  have hcGradPaper :
      Continuous (fun p : Euc[d] × Euc[1] ↦ gradient (fun y ↦ uPaper y p.2) p.1) := by
    have hform : (fun p : Euc[d] × Euc[1] ↦ gradient (fun y ↦ uPaper y p.2) p.1) =
        fun p ↦ (2 * (p.2 0) * uPaper p.1 p.2) • p.1 := by
      ext p i; simp [uPaper, ← langevinSol_def, gradient_langevinSol]
    rw [hform]
    exact ((continuous_const.mul (hc0.comp continuous_snd)).mul hcSol).smul continuous_fst
  have hcGradPert : Continuous (fun p : Euc[d] × Euc[1] ↦
      gradient (fun y ↦ uPaper y p.2 + ε * φ y) p.1) := by
    have hform : (fun p : Euc[d] × Euc[1] ↦ gradient (fun y ↦ uPaper y p.2 + ε * φ y) p.1) =
        fun p ↦ gradient (fun y ↦ uPaper y p.2) p.1 + ε • gradient φ p.1 := by
      ext p i
      have h1 : DifferentiableAt ℝ (fun y ↦ uPaper y p.2) p.1 := by
        simpa only [langevinSolScaled_one, langevinSol_def] using
          (contDiff_langevinSolScaled (d := d) (r := (⊤ : ℕ∞)) 1 (p.2 0)).differentiable hinf p.1
      have hfun : (fun y ↦ uPaper y p.2 + ε * φ y) = (fun y ↦ uPaper y p.2) + ε • φ := rfl
      rw [hfun, TauCeti.gradient_add h1 ((hφ.differentiable hinf p.1).const_smul ε),
        TauCeti.gradient_const_smul, RCLike.conj_to_real]
    rw [hform]; exact hcGradPaper.add ((hcφ.comp continuous_fst).const_smul ε)
  have hcκ : Continuous (fun p : Euc[d] × Euc[1] ↦ κPaper p.1 p.2) :=
    Real.continuous_exp.comp hcV.neg
  have hInt0 : Integrable (fun p : Euc[d] × Euc[1] ↦
      (1 / 2 : ℝ) * κPaper p.1 p.2 * ‖gradient (fun y ↦ uPaper y p.2) p.1‖ ^ 2 -
        langevinPaperForcing d (p.2 0) * uPaper p.1 p.2) ((volume.restrict D).prod μZ) :=
    integrable_unitBall_prod_of_continuous hsuppZ
      ((((continuous_const.mul hcκ).mul (hcGradPaper.norm.pow 2)).sub
        ((continuous_const.mul (hc0.comp continuous_snd)).mul hcSol)))
  have hIntPert : Integrable (fun p : Euc[d] × Euc[1] ↦
      (1 / 2 : ℝ) * κPaper p.1 p.2 * ‖gradient (fun y ↦ uPaper y p.2 + ε * φ y) p.1‖ ^ 2 -
        langevinPaperForcing d (p.2 0) * (uPaper p.1 p.2 + ε * φ p.1))
      ((volume.restrict D).prod μZ) :=
    integrable_unitBall_prod_of_continuous hsuppZ
      ((((continuous_const.mul hcκ).mul (hcGradPert.norm.pow 2)).sub
        ((continuous_const.mul (hc0.comp continuous_snd)).mul
          (hcSol.add (continuous_const.mul (hφ.continuous.comp continuous_fst))))))
  have hslice_diff : ∀ z : Euc[1],
      (∫ x in D, ((1 / 2 : ℝ) * κPaper x z * ‖gradient (fun y ↦ uPaper y z + ε * φ y) x‖ ^ 2 -
        langevinPaperForcing d (z 0) * (uPaper x z + ε * φ x))) -
      (∫ x in D, ((1 / 2 : ℝ) * κPaper x z * ‖gradient (fun y ↦ uPaper y z) x‖ ^ 2 -
        langevinPaperForcing d (z 0) * uPaper x z)) =
      (ε * -(d : ℝ) * ∫ x in D, φ x) * z 0 +
        ε ^ 2 * ∫ x in D, (1 / 2 : ℝ) * Real.exp (-langevinPotential x (z 0)) *
          ‖gradient φ x‖ ^ 2 := fun z ↦ by
    have h := smooth_energy_perturbation_eq 1 (z 0) (langevinPaperForcing d (z 0)) ε hφ hφc hφs
    simp only [langevinDiffusivityScaled_one, langevinSolScaled_one, langevinDiffusivity_def,
      langevinSol_def, langevinPaperForcing_def] at h ⊢
    linarith
  have hIntQuadZ : Integrable (fun z : Euc[1] ↦
      ε ^ 2 * ∫ x in D, (1 / 2 : ℝ) * Real.exp (-langevinPotential x (z 0)) *
        ‖gradient φ x‖ ^ 2) μZ := hintQ_prod.integral_prod_right.const_mul (ε ^ 2)
  have hStrictStoch :
      (∫ z, (∫ x in D, ((1 / 2 : ℝ) * κPaper x z *
            ‖gradient (fun y ↦ uPaper y z + ε * φ y) x‖ ^ 2 -
          langevinPaperForcing d (z 0) * (uPaper x z + ε * φ x))) ∂μZ) <
        (∫ z, (∫ x in D, ((1 / 2 : ℝ) * κPaper x z *
            ‖gradient (fun y ↦ uPaper y z) x‖ ^ 2 -
          langevinPaperForcing d (z 0) * uPaper x z)) ∂μZ) := by
    have hsub_eq :
        (∫ z, (∫ x in D, ((1 / 2 : ℝ) * κPaper x z *
              ‖gradient (fun y ↦ uPaper y z + ε * φ y) x‖ ^ 2 -
            langevinPaperForcing d (z 0) * (uPaper x z + ε * φ x))) ∂μZ) -
          (∫ z, (∫ x in D, ((1 / 2 : ℝ) * κPaper x z *
              ‖gradient (fun y ↦ uPaper y z) x‖ ^ 2 -
            langevinPaperForcing d (z 0) * uPaper x z)) ∂μZ) = ε * A + ε ^ 2 * B := by
      rw [← integral_sub hIntPert.integral_prod_right hInt0.integral_prod_right]
      simp_rw [hslice_diff]
      rw [integral_add (hintZ.const_mul _) hIntQuadZ, integral_const_mul, integral_const_mul]
      simp only [A, B]; ring
    linarith
  refine ⟨φ, ε, hφ, hφc, hφs, fun x hx _ ↦ ?_, hStrictStoch, ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h), mul_zero, add_zero]
  · have hvinv : 0 < (volume.real D)⁻¹ := inv_pos.mpr
      (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)
    have hScale : ∀ {F : Euc[d] × Euc[1] → ℝ}, Integrable F ((volume.restrict D).prod μZ) →
        ∫ p, F p ∂((uniformDomainMeasure D).prod μZ) =
          (volume.real D)⁻¹ * ∫ z, (∫ x in D, F (x, z)) ∂μZ := fun hIF ↦ by
      rw [uniformDomainMeasure_def, Measure.prod_smul_left, integral_smul_measure,
        ENNReal.toReal_inv, measureReal_def, smul_eq_mul, integral_prod_symm _ hIF]
    rw [hScale hIntPert, hScale hInt0]
    exact (mul_lt_mul_iff_right₀ hvinv).mpr hStrictStoch

/-- Dimension $d = 4$ specialization of
`langevin_stochastic_counterexample`. -/
theorem langevin_stochastic_counterexample_dim_four :
    let μZ := uniformDomainMeasure {z : Euc[1] | z 0 ∈ Ioo (0 : ℝ) 1}
    let D := ball (0 : Euc[4]) 1
    ∃ (φ : Euc[4] → ℝ) (ε : ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧
      (∫ p, ((1 / 2 : ℝ) * Real.exp (-langevinPotential p.1 (p.2 0)) *
            ‖gradient (fun y ↦ Real.exp (langevinPotential y (p.2 0)) + ε * φ y) p.1‖ ^ 2 -
          langevinPaperForcing 4 (p.2 0) *
            (Real.exp (langevinPotential p.1 (p.2 0)) + ε * φ p.1))
          ∂((uniformDomainMeasure D).prod μZ)) <
        (∫ p, ((1 / 2 : ℝ) * Real.exp (-langevinPotential p.1 (p.2 0)) *
            ‖gradient (fun y ↦ Real.exp (langevinPotential y (p.2 0))) p.1‖ ^ 2 -
          langevinPaperForcing 4 (p.2 0) * Real.exp (langevinPotential p.1 (p.2 0)))
          ∂((uniformDomainMeasure D).prod μZ)) := by
  obtain ⟨φ, ε, hφ, hφc, hφs, _, _, hlt⟩ := langevin_stochastic_counterexample 4
  exact ⟨φ, ε, hφ, hφc, hφs, hlt⟩

/-- Dimension $d = 10$ specialization of
`langevin_stochastic_counterexample`. -/
theorem langevin_stochastic_counterexample_dim_ten :
    let μZ := uniformDomainMeasure {z : Euc[1] | z 0 ∈ Ioo (0 : ℝ) 1}
    let D := ball (0 : Euc[10]) 1
    ∃ (φ : Euc[10] → ℝ) (ε : ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧
      (∫ p, ((1 / 2 : ℝ) * Real.exp (-langevinPotential p.1 (p.2 0)) *
            ‖gradient (fun y ↦ Real.exp (langevinPotential y (p.2 0)) + ε * φ y) p.1‖ ^ 2 -
          langevinPaperForcing 10 (p.2 0) *
            (Real.exp (langevinPotential p.1 (p.2 0)) + ε * φ p.1))
          ∂((uniformDomainMeasure D).prod μZ)) <
        (∫ p, ((1 / 2 : ℝ) * Real.exp (-langevinPotential p.1 (p.2 0)) *
            ‖gradient (fun y ↦ Real.exp (langevinPotential y (p.2 0))) p.1‖ ^ 2 -
          langevinPaperForcing 10 (p.2 0) * Real.exp (langevinPotential p.1 (p.2 0)))
          ∂((uniformDomainMeasure D).prod μZ)) := by
  obtain ⟨φ, ε, hφ, hφc, hφs, _, _, hlt⟩ := langevin_stochastic_counterexample 10
  exact ⟨φ, ε, hφ, hφc, hφs, hlt⟩

end DiscrepancyWitnesses

/-! ### Repaired Sobolev $W^{1,2}_0(B(0, 1))$ and Classical Minimization Theory -/

section RepairedMinimization

private lemma norm_sq_add_one_bounds_on_closedBall {d : ℕ} {x : Euc[d]}
    (hx : x ∈ closedBall (0 : Euc[d]) 1) : 0 ≤ 1 + ‖x‖ ^ 2 ∧ 1 + ‖x‖ ^ 2 ≤ 2 :=
  ⟨by positivity, by
    have h := mem_closedBall_zero_iff.mp hx
    have : ‖x‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x), abs_one])
    linarith⟩

private lemma langevinDiffusivityScaled_le_on_closedBall {d : ℕ} (α z : ℝ) {x : Euc[d]}
    (hx : x ∈ closedBall (0 : Euc[d]) 1) :
    langevinDiffusivityScaled α x z ≤ Real.exp (2 * |α * z|) := by
  rw [langevinDiffusivityScaled_def, Real.exp_le_exp, langevinPotentialScaled_def]
  have hsq := norm_sq_add_one_bounds_on_closedBall hx
  calc -(α * z * (1 + ‖x‖ ^ 2)) ≤ |-(α * z * (1 + ‖x‖ ^ 2))| := le_abs_self _
    _ = |α * z| * (1 + ‖x‖ ^ 2) := by rw [abs_neg, abs_mul, abs_of_nonneg hsq.1]
    _ ≤ |α * z| * 2 := by gcongr; exact hsq.2
    _ = 2 * |α * z| := by ring

/-- Uniform coercivity of $\kappa_\alpha(\cdot, z)$ on $\overline{B(0, 1)}$:
$\mathrm{e}^{-2 |\alpha z|} \le \kappa_\alpha(x, z)$. -/
theorem langevinDiffusivityScaled_ge_on_closedBall {d : ℕ} (α z : ℝ) {x : Euc[d]}
    (hx : x ∈ closedBall (0 : Euc[d]) 1) :
    Real.exp (-2 * |α * z|) ≤ langevinDiffusivityScaled α x z := by
  rw [langevinDiffusivityScaled_def, Real.exp_le_exp, langevinPotentialScaled_def]
  have hsq := norm_sq_add_one_bounds_on_closedBall hx
  have habs : α * z * (1 + ‖x‖ ^ 2) ≤ 2 * |α * z| := by
    calc α * z * (1 + ‖x‖ ^ 2) ≤ |α * z * (1 + ‖x‖ ^ 2)| := le_abs_self _
      _ = |α * z| * (1 + ‖x‖ ^ 2) := by rw [abs_mul, abs_of_nonneg hsq.1]
      _ ≤ |α * z| * 2 := by gcongr; exact hsq.2
      _ = 2 * |α * z| := by ring
  linarith

private lemma isFiniteMeasure_restrict_unitBall (d : ℕ) :
    IsFiniteMeasure ((volume : Measure Euc[d]).restrict (unitBallOpens d : Set Euc[d])) := by
  rw [coe_unitBallOpens]; exact isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

private lemma memLp_linear_flux_unitBall {d : ℕ} (α z : ℝ) :
    MemLp (fun x : Euc[d] ↦ (2 * α * z) • x) 2
      ((volume : Measure Euc[d]).restrict (unitBallOpens d : Set Euc[d])) := by
  have : IsFiniteMeasure ((volume : Measure Euc[d]).restrict (unitBallOpens d : Set Euc[d])) :=
    isFiniteMeasure_restrict_unitBall d
  refine MemLp.of_bound (((continuous_id : Continuous (fun x : Euc[d] ↦ x)).const_smul
    (2 * α * z)).aestronglyMeasurable) |2 * α * z| ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (abs_nonneg _)).trans_eq (mul_one _)

/-- **Master Sobolev $W^{1,2}_0(B(0, 1))$ Weak Form**: for every $d \in \mathbb{N}$,
$\alpha, z \in \mathbb{R}$, and $w \in W^{1,2}_0(B(0, 1))$,
$$\int_{B(0, 1)} \kappa_\alpha(x, z) \langle \nabla_x u_\alpha(x, z), \nabla w(x) \rangle \, dx
  = \int_{B(0, 1)} (-2 \alpha d z) w(x) \, dx.$$ -/
theorem langevin_weak_form_w1p0 {d : ℕ} (α z : ℝ)
    (w : TauCeti.W1p0 volume (unitBallOpens d) 2) :
    (∫ x in ball (0 : Euc[d]) 1,
        langevinDiffusivityScaled α x z *
          ⟪gradient (fun y ↦ langevinSolScaled α y z) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2) x⟫) =
      ∫ x in ball (0 : Euc[d]) 1,
        langevinScaledForcing d α z *
          TauCeti.W1p.value (w : TauCeti.W1p volume (unitBallOpens d) 2) x := by
  let μ := (volume : Measure Euc[d]).restrict (unitBallOpens d : Set Euc[d])
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_unitBall d
  have hVecMem : MemLp (fun x : Euc[d] ↦ (2 * α * z) • x) 2 μ := memLp_linear_flux_unitBall α z
  have hForcMem : MemLp (fun _ : Euc[d] ↦ langevinScaledForcing d α z) 2 μ :=
    memLp_const (langevinScaledForcing d α z)
  let Φ₁ : TauCeti.W1p volume (unitBallOpens d) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hVecMem.toLp _)).comp TauCeti.W1p.gradientL
  let Φ₂ : TauCeti.W1p volume (unitBallOpens d) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hForcMem.toLp _)).comp TauCeti.W1p.valueL
  have hΦ₁ : ∀ v : TauCeti.W1p volume (unitBallOpens d) 2,
      Φ₁ v = ∫ x in ball (0 : Euc[d]) 1,
        langevinDiffusivityScaled α x z *
          ⟪gradient (fun y ↦ langevinSolScaled α y z) x, TauCeti.W1p.gradient v x⟫ := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, innerSL_apply_apply,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hVecMem.coeFn_toLp] with x hx
    rw [hx, ← langevin_flux_eq α x z, real_inner_smul_left]
  have hΦ₂ : ∀ v : TauCeti.W1p volume (unitBallOpens d) 2,
      Φ₂ v = ∫ x in ball (0 : Euc[d]) 1,
        langevinScaledForcing d α z * TauCeti.W1p.value v x := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply, innerSL_apply_apply,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hForcMem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have htest : ∀ φ : 𝓓(unitBallOpens d, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ ∈
        {v : TauCeti.W1p volume (unitBallOpens d) 2 | Φ₁ v = Φ₂ v} := fun φ ↦ by
    change Φ₁ _ = Φ₂ _; rw [hΦ₁, hΦ₂]
    have hgrad_ae : (TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ) : Euc[d] → Euc[d])
        =ᵐ[volume.restrict (ball (0 : Euc[d]) 1)] gradient (φ : Euc[d] → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := unitBallOpens d) 2 φ
    have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae
      (mu := volume) (Omega := unitBallOpens d) (p := 2) φ
    have hlhs : (∫ x in ball (0 : Euc[d]) 1, langevinDiffusivityScaled α x z *
          ⟪gradient (fun y ↦ langevinSolScaled α y z) x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ) x⟫) =
        (2 * α * z) * ∫ x in ball (0 : Euc[d]) 1, ⟪x, gradient (φ : Euc[d] → ℝ) x⟫ := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx, ← real_inner_smul_left, langevin_flux_eq α x z, real_inner_smul_left]
    have hrhs : (∫ x in ball (0 : Euc[d]) 1, langevinScaledForcing d α z *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ) x) =
        langevinScaledForcing d α z * ∫ x in ball (0 : Euc[d]) 1, (φ : Euc[d] → ℝ) x := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hval_ae] with x hx using by rw [hx]
    rw [hlhs, hrhs, setIntegral_inner_self_gradient_eq φ.contDiff φ.hasCompactSupport
      φ.tsupport_subset, langevinScaledForcing_def]; ring
  have hw := TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq Φ₁.continuous Φ₂.continuous)
    htest w.2
  change Φ₁ w.1 = Φ₂ w.1 at hw; rwa [hΦ₁, hΦ₂] at hw

/-- Sobolev variational energy of the shifted candidate $u_\alpha(\cdot, z) + w$ on $B(0, 1)$ for
any $w \in W^{1,2}(B(0, 1))$. -/
noncomputable def langevinSobolevEnergy {d : ℕ} (α z : ℝ)
    (w : TauCeti.W1p volume (unitBallOpens d) 2) : ℝ :=
  ∫ x in ball (0 : Euc[d]) 1,
    ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
      ‖gradient (fun y ↦ langevinSolScaled α y z) x + TauCeti.W1p.gradient w x‖ ^ 2 -
      langevinScaledForcing d α z * (langevinSolScaled α x z + TauCeti.W1p.value w x))

lemma langevinSobolevEnergy_def {d : ℕ} (α z : ℝ) (w : TauCeti.W1p volume (unitBallOpens d) 2) :
    langevinSobolevEnergy α z w =
      ∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖gradient (fun y ↦ langevinSolScaled α y z) x + TauCeti.W1p.gradient w x‖ ^ 2 -
          langevinScaledForcing d α z * (langevinSolScaled α x z + TauCeti.W1p.value w x)) := rfl

private lemma integrable_diffusivity_mul_norm_gradient_sq {d : ℕ} (α z : ℝ)
    (w : TauCeti.W1p volume (unitBallOpens d) 2) :
    Integrable (fun x ↦ (1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
      ‖TauCeti.W1p.gradient w x‖ ^ 2) (volume.restrict (ball (0 : Euc[d]) 1)) := by
  have hsq : Integrable (fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2)
      (volume.restrict (ball (0 : Euc[d]) 1)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (TauCeti.W1p.gradient w))
  have hcκ : Continuous (fun x : Euc[d] ↦ (1 / 2 : ℝ) * langevinDiffusivityScaled α x z) :=
    continuous_const.mul (contDiff_langevinDiffusivityScaled (r := (⊤ : ℕ∞)) α z).continuous
  refine Integrable.mono' (hsq.const_mul ((1 / 2 : ℝ) * Real.exp (2 * |α * z|)))
    (hcκ.aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  have hκpos : 0 ≤ (1 / 2 : ℝ) * langevinDiffusivityScaled α x z := by
    have := (langevinDiffusivityScaled_pos α x z).le; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hκpos (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (langevinDiffusivityScaled_le_on_closedBall α z (ball_subset_closedBall hx))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg _)

/-- At $w = 0$, `langevinSobolevEnergy` equals the classical energy of `langevinSolScaled`. -/
@[simp, grind =] theorem langevinSobolevEnergy_zero {d : ℕ} (α z : ℝ) :
    langevinSobolevEnergy α z (0 : TauCeti.W1p volume (unitBallOpens d) 2) =
      ∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖gradient (fun y ↦ langevinSolScaled α y z) x‖ ^ 2 -
          langevinScaledForcing d α z * langevinSolScaled α x z) := by
  rw [langevinSobolevEnergy_def, TauCeti.W1p.value_zero, TauCeti.W1p.gradient_zero]
  have hv0 : ((0 : Lp ℝ 2 (volume.restrict (unitBallOpens d : Set Euc[d]))) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (ball (0 : Euc[d]) 1)] 0 := Lp.coeFn_zero ℝ 2 _
  have hg0 : ((0 : Lp Euc[d] 2 (volume.restrict (unitBallOpens d : Set Euc[d]))) : Euc[d] → Euc[d])
      =ᵐ[volume.restrict (ball (0 : Euc[d]) 1)] 0 := Lp.coeFn_zero Euc[d] 2 _
  refine integral_congr_ae ?_
  filter_upwards [hv0, hg0] with _ hv hg
  simp only [hv, hg, Pi.zero_apply, add_zero]

/-- **Quadratic Energy-Excess Identity** on $W^{1,2}_0(B(0, 1))$: for every $w \in
W^{1,2}_0(B(0, 1))$,
$$E_\alpha(u_\alpha + w) - E_\alpha(u_\alpha) = \int_{B(0, 1)} \frac{1}{2} \kappa_\alpha(x, z)
  \|\nabla w(x)\|^2 \, dx.$$ -/
theorem langevinSobolevEnergy_sub_zero_eq {d : ℕ} (α z : ℝ)
    (w : TauCeti.W1p0 volume (unitBallOpens d) 2) :
    langevinSobolevEnergy α z (w : TauCeti.W1p volume (unitBallOpens d) 2) -
        langevinSobolevEnergy α z (0 : TauCeti.W1p volume (unitBallOpens d) 2) =
      ∫ x in ball (0 : Euc[d]) 1,
        (1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2) x‖ ^ 2 := by
  let D : Set Euc[d] := unitBallOpens d
  have : IsFiniteMeasure ((volume : Measure Euc[d]).restrict D) :=
    isFiniteMeasure_restrict_unitBall d
  let u₀ : Euc[d] → ℝ := fun y ↦ langevinSolScaled α y z
  let κ₀ : Euc[d] → ℝ := fun y ↦ langevinDiffusivityScaled α y z
  let f₀ : ℝ := langevinScaledForcing d α z
  let gw : Euc[d] → Euc[d] := TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2)
  let vw : Euc[d] → ℝ := TauCeti.W1p.value (w : TauCeti.W1p volume (unitBallOpens d) 2)
  have hu₀ : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_langevinSolScaled α z
  have hκ₀ : ContDiff ℝ (⊤ : ℕ∞) κ₀ := contDiff_langevinDiffusivityScaled α z
  have hinf : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hI0 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f₀ * u₀ x) D volume :=
    integrableOn_unitBall_of_continuous (((continuous_const.mul hκ₀.continuous).mul
      ((hu₀.continuous_gradient hinf).norm.pow 2)).sub (continuous_const.mul hu₀.continuous))
  have hIquad : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * κ₀ x * ‖gw x‖ ^ 2) D volume :=
    integrable_diffusivity_mul_norm_gradient_sq α z w.1
  have hVecMem : MemLp (fun x : Euc[d] ↦ (2 * α * z) • x) 2 (volume.restrict D) :=
    memLp_linear_flux_unitBall α z
  have hIcross : IntegrableOn (fun x ↦ κ₀ x * ⟪gradient u₀ x, gw x⟫) D volume := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hVecMem.toLp _)
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2))).congr ?_
    filter_upwards [hVecMem.coeFn_toLp] with x hx
    exact (congrArg (fun u ↦ ⟪u, gw x⟫) hx).trans
      ((congrArg (fun u ↦ ⟪u, gw x⟫) (langevin_flux_eq α x z).symm).trans
        (real_inner_smul_left _ _ _))
  have hIfw : IntegrableOn (fun x ↦ f₀ * vw x) D volume :=
    ((Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume (unitBallOpens d) 2))).integrable
      one_le_two).const_mul f₀
  have hIlin : IntegrableOn (fun x ↦ κ₀ x * ⟪gradient u₀ x, gw x⟫ - f₀ * vw x) D volume :=
    hIcross.sub hIfw
  have hpt : ∀ x,
      (1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x + gw x‖ ^ 2 - f₀ * (u₀ x + vw x) =
      ((1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f₀ * u₀ x) +
        ((κ₀ x * ⟪gradient u₀ x, gw x⟫ - f₀ * vw x) + (1 / 2 : ℝ) * κ₀ x * ‖gw x‖ ^ 2) :=
    fun x ↦ by rw [norm_add_sq_real]; ring
  have hIw : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x + gw x‖ ^ 2 - f₀ * (u₀ x + vw x)) D volume :=
    (hI0.add (hIlin.add hIquad)).congr (Eventually.of_forall fun x ↦ (hpt x).symm)
  have hsub_pt : ∀ x,
      ((1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x + gw x‖ ^ 2 - f₀ * (u₀ x + vw x)) -
      ((1 / 2 : ℝ) * κ₀ x * ‖gradient u₀ x‖ ^ 2 - f₀ * u₀ x) =
      (κ₀ x * ⟪gradient u₀ x, gw x⟫ - f₀ * vw x) + (1 / 2 : ℝ) * κ₀ x * ‖gw x‖ ^ 2 :=
    fun x ↦ by rw [hpt x]; ring
  have hcalc := (integral_sub hIw hI0).symm.trans
    ((integral_congr_ae (Eventually.of_forall hsub_pt)).trans
      ((integral_add hIlin hIquad).trans
        (congrArg (· + ∫ x in D, (1 / 2 : ℝ) * κ₀ x * ‖gw x‖ ^ 2) (integral_sub hIcross hIfw))))
  rw [langevinSobolevEnergy_zero, langevinSobolevEnergy_def]
  exact hcalc.trans (by
    change ((∫ x in ball (0 : Euc[d]) 1, _) - ∫ x in ball (0 : Euc[d]) 1, _) + _ = _
    rw [langevin_weak_form_w1p0 α z w, sub_self, zero_add]; rfl)

/-- **Unique Sobolev Optimality in $W^{1,2}_0(B(0, 1))$**: for every $d \ge 1$, $\alpha, z \in
\mathbb{R}$, and $w \in W^{1,2}_0(B(0, 1))$, $E_\alpha(u_\alpha) \le E_\alpha(u_\alpha + w)$,
with equality if and only if $w = 0$. -/
theorem langevinSobolevEnergy_unique_min_w1p0 {d : ℕ} [NeZero d] (α z : ℝ)
    (w : TauCeti.W1p0 volume (unitBallOpens d) 2) :
    langevinSobolevEnergy α z (0 : TauCeti.W1p volume (unitBallOpens d) 2) ≤
        langevinSobolevEnergy α z (w : TauCeti.W1p volume (unitBallOpens d) 2) ∧
      (langevinSobolevEnergy α z (w : TauCeti.W1p volume (unitBallOpens d) 2) =
        langevinSobolevEnergy α z (0 : TauCeti.W1p volume (unitBallOpens d) 2) ↔ w = 0) := by
  have hexcess := langevinSobolevEnergy_sub_zero_eq α z w
  have hquad_nn : 0 ≤ ∫ x in ball (0 : Euc[d]) 1,
      (1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2) x‖ ^ 2 :=
    integral_nonneg fun x ↦ by have := (langevinDiffusivityScaled_pos α x z).le; positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hw0 ↦ by rw [hw0, Submodule.coe_zero]⟩⟩
  have hgrad_ae0 : ∀ᵐ x ∂volume.restrict (ball (0 : Euc[d]) 1),
      (1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2) x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ by
        have := (langevinDiffusivityScaled_pos α x z).le; positivity)
      (integrable_diffusivity_mul_norm_gradient_sq α z w.1)).mp (by linarith)
  have hgradLp0 : TauCeti.W1p.gradient (w : TauCeti.W1p volume (unitBallOpens d) 2) = 0 := by
    apply Lp.ext
    filter_upwards [hgrad_ae0, Lp.coeFn_zero Euc[d] 2
      (volume.restrict (unitBallOpens d : Set Euc[d]))] with x hx hz0
    have hκne : (1 / 2 : ℝ) * langevinDiffusivityScaled α x z ≠ 0 :=
      mul_ne_zero (by norm_num) (langevinDiffusivityScaled_pos α x z).ne'
    rw [hz0, Pi.zero_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hκne))
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (n := n) (Omega := unitBallOpens (n + 1)) (p := 2) (c := (0 : Euc[n + 1])) (R := 1) le_rfl w.2
  rw [hgradLp0, norm_zero, mul_zero] at hpoinc
  apply Subtype.ext
  rw [Submodule.coe_zero]
  apply TauCeti.W1p.ext_value
  rw [norm_le_zero_iff.mp hpoinc, ← TauCeti.W1p.valueL_apply, map_zero]

/-- Classical uniqueness on $\overline{B(0, 1)}$ for any $v \in C^1(\mathbb{R}^d)$ matching
$u_\alpha(\cdot, z)$ on $\partial B(0, 1)$. -/
theorem langevinSolScaled_unique_min_smooth {d : ℕ} [NeZero d] (α z : ℝ) {v : Euc[d] → ℝ}
    (hv : ContDiff ℝ 1 v)
    (hbdry : ∀ x ∈ frontier (ball (0 : Euc[d]) 1), v x = Real.exp (2 * α * z)) :
    (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖gradient (fun y ↦ langevinSolScaled α y z) x‖ ^ 2 -
          langevinScaledForcing d α z * langevinSolScaled α x z)) ≤
      (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z * ‖gradient v x‖ ^ 2 -
          langevinScaledForcing d α z * v x)) ∧
    ((∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z * ‖gradient v x‖ ^ 2 -
          langevinScaledForcing d α z * v x)) =
      (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z *
          ‖gradient (fun y ↦ langevinSolScaled α y z) x‖ ^ 2 -
          langevinScaledForcing d α z * langevinSolScaled α x z)) ↔
      ∀ x ∈ closedBall (0 : Euc[d]) 1, v x = langevinSolScaled α x z) := by
  let u₀ : Euc[d] → ℝ := fun y ↦ langevinSolScaled α y z
  have hu₀ : ContDiff ℝ 1 u₀ := contDiff_langevinSolScaled α z
  let g : Euc[d] → ℝ := v - u₀
  have hg : ContDiff ℝ 1 g := hv.sub hu₀
  obtain ⟨W, hWval, hWgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitBallOpens d) (p := 2) isOpen_univ hg.contDiffOn
      (isCompact_closedBall (0 : Euc[d]) 1) ball_subset_closedBall (subset_univ _)
  have hg0 : ∀ x ∈ frontier (unitBallOpens d : Set Euc[d]), g x = 0 := fun x hx ↦ by
    rw [coe_unitBallOpens] at hx; simp [g, u₀, hbdry x hx, langevinSolScaled_eq_on_frontier α hx z]
  let w0 : TauCeti.W1p0 volume (unitBallOpens d) 2 :=
    ⟨W, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) isBounded_ball
      hg.continuous.continuousOn hg0 hWval⟩
  have hgrad_v : ∀ x, gradient v x = gradient u₀ x + gradient g x := fun x ↦ by
    have hv_eq : v = u₀ + g := by ext y; simp [g]
    rw [hv_eq, TauCeti.gradient_add (hu₀.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x)]
  have hEv : (∫ x in ball (0 : Euc[d]) 1,
      ((1 / 2 : ℝ) * langevinDiffusivityScaled α x z * ‖gradient v x‖ ^ 2 -
        langevinScaledForcing d α z * v x)) = langevinSobolevEnergy α z W := by
    rw [langevinSobolevEnergy_def]; refine integral_congr_ae ?_
    filter_upwards [hWval, hWgrad] with x hxv hxg using by rw [hxv, hxg, hgrad_v x]; simp [g, u₀]
  obtain ⟨hle, huniq⟩ := langevinSobolevEnergy_unique_min_w1p0 α z w0
  rw [hEv, ← langevinSobolevEnergy_zero (d := d) α z]
  refine ⟨hle, ⟨fun heq ↦ ?_, fun heq_on ↦ ?_⟩⟩
  · have hW_zero : W = 0 := congrArg Subtype.val (huniq.mp heq)
    have hg_ae0 : g =ᵐ[volume.restrict (ball (0 : Euc[d]) 1)] 0 := by
      refine hWval.symm.trans ?_
      rw [hW_zero, ← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hcl : closure (ball (0 : Euc[d]) 1) = closedBall (0 : Euc[d]) 1 :=
      closure_ball 0 one_ne_zero
    intro x hx; apply sub_eq_zero.mp
    by_cases hxb : x ∈ ball (0 : Euc[d]) 1
    · exact Measure.eqOn_of_ae_eq hg_ae0 hg.continuous.continuousOn continuousOn_const
        (by rw [isOpen_ball.interior_eq]; exact subset_closure) hxb
    · have hxf : x ∈ frontier (unitBallOpens d : Set Euc[d]) := by
        rw [coe_unitBallOpens, frontier, hcl, isOpen_ball.interior_eq]; exact ⟨hx, hxb⟩
      exact hg0 x hxf
  · have hW_zero : W = 0 := by
      apply TauCeti.W1p.ext_value
      rw [← TauCeti.W1p.valueL_apply W, ← TauCeti.W1p.valueL_apply 0, map_zero,
        TauCeti.W1p.valueL_apply]
      apply Lp.ext
      filter_upwards [hWval, Lp.coeFn_zero ℝ 2 (volume.restrict (unitBallOpens d : Set Euc[d])),
        ae_restrict_mem isOpen_ball.measurableSet] with x hxv hz0 hxb
      rw [hxv, hz0, Pi.zero_apply]
      exact sub_eq_zero.mpr (heq_on x (ball_subset_closedBall hxb))
    rw [hW_zero]

/-- **Repair 2a (`α = 1 / 2`)**: with $V_{1/2}(x, z) = \frac{1}{2} z (1 + \|x\|^2)$, both the
paper's printed forcing $f(x, z) = -d z$ and printed boundary condition $u|_{\partial B(0, 1)} =
\mathrm{e}^z$ hold simultaneously, and $u_{1/2}(x, z) = \mathrm{e}^{V_{1/2}(x, z)}$ is the unique
$C^1(\mathbb{R}^d)$ minimizer on $\overline{B(0, 1)}$. -/
theorem langevinHalfSol_unique_min_smooth {d : ℕ} [NeZero d] (z : ℝ) :
    (∀ x ∈ frontier (ball (0 : Euc[d]) 1), langevinHalfSol x z = Real.exp z) ∧
    (∀ x : Euc[d],
      -∑ i : Fin d, deriv (fun t : ℝ ↦
        langevinHalfDiffusivity (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
          gradient (fun y : Euc[d] ↦ langevinHalfSol y z)
            (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) = langevinPaperForcing d z) ∧
    (∀ v : Euc[d] → ℝ, ContDiff ℝ 1 v →
      (∀ x ∈ frontier (ball (0 : Euc[d]) 1), v x = Real.exp z) →
      (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinHalfDiffusivity x z *
            ‖gradient (fun y ↦ langevinHalfSol y z) x‖ ^ 2 -
            langevinPaperForcing d z * langevinHalfSol x z)) ≤
        (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinHalfDiffusivity x z * ‖gradient v x‖ ^ 2 -
            langevinPaperForcing d z * v x)) ∧
      ((∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinHalfDiffusivity x z * ‖gradient v x‖ ^ 2 -
            langevinPaperForcing d z * v x)) =
        (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinHalfDiffusivity x z *
            ‖gradient (fun y ↦ langevinHalfSol y z) x‖ ^ 2 -
            langevinPaperForcing d z * langevinHalfSol x z)) ↔
        ∀ x ∈ closedBall (0 : Euc[d]) 1, v x = langevinHalfSol x z)) := by
  have h2half : 2 * (1 / 2 : ℝ) * z = z := by ring
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun v hv hbdry ↦ ?_⟩
  · have h := langevinSolScaled_eq_on_frontier (1 / 2 : ℝ) hx z
    rwa [langevinSolScaled_half, h2half] at h
  · have h := langevin_strong_divergence_eq (1 / 2 : ℝ) x z
    simp only [langevinDiffusivityScaled_half, langevinSolScaled_half] at h
    rw [h, langevinPaperForcing_def]; ring
  · have hbdry' : ∀ x ∈ frontier (ball (0 : Euc[d]) 1), v x = Real.exp (2 * (1 / 2 : ℝ) * z) := by
      simpa only [h2half] using hbdry
    have hfor : langevinScaledForcing d (1 / 2 : ℝ) z = langevinPaperForcing d z := by
      rw [one_div]; exact langevinScaledForcing_half d z
    simpa only [langevinDiffusivityScaled_half, langevinSolScaled_half, hfor]
      using langevinSolScaled_unique_min_smooth (1 / 2 : ℝ) z hv hbdry'

/-- **Repair 2b (`α = 1`)**: retaining the printed potential $V(x, z) = z(1 + \|x\|^2)$,
$u(x, z) = \mathrm{e}^{V(x, z)}$ satisfies $u|_{\partial B(0, 1)} = \mathrm{e}^{2 z}$ and is the
unique $C^1(\mathbb{R}^d)$ minimizer on $\overline{B(0, 1)}$ for the consistent forcing
$f(x, z) = -2 d z$. -/
theorem langevinSol_unique_min_repaired_smooth {d : ℕ} [NeZero d] (z : ℝ) :
    (∀ x ∈ frontier (ball (0 : Euc[d]) 1), langevinSol x z = Real.exp (2 * z)) ∧
    (∀ x : Euc[d],
      -∑ i : Fin d, deriv (fun t : ℝ ↦
        langevinDiffusivity (WithLp.toLp 2 (Function.update x.ofLp i t)) z *
          gradient (fun y : Euc[d] ↦ langevinSol y z)
            (WithLp.toLp 2 (Function.update x.ofLp i t)) i) (x i) = -2 * (d : ℝ) * z) ∧
    (∀ v : Euc[d] → ℝ, ContDiff ℝ 1 v →
      (∀ x ∈ frontier (ball (0 : Euc[d]) 1), v x = Real.exp (2 * z)) →
      (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinDiffusivity x z *
            ‖gradient (fun y ↦ langevinSol y z) x‖ ^ 2 -
            (-2 * (d : ℝ) * z) * langevinSol x z)) ≤
        (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinDiffusivity x z * ‖gradient v x‖ ^ 2 -
            (-2 * (d : ℝ) * z) * v x)) ∧
      ((∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinDiffusivity x z * ‖gradient v x‖ ^ 2 -
            (-2 * (d : ℝ) * z) * v x)) =
        (∫ x in ball (0 : Euc[d]) 1,
          ((1 / 2 : ℝ) * langevinDiffusivity x z *
            ‖gradient (fun y ↦ langevinSol y z) x‖ ^ 2 -
            (-2 * (d : ℝ) * z) * langevinSol x z)) ↔
        ∀ x ∈ closedBall (0 : Euc[d]) 1, v x = langevinSol x z)) := by
  have h2one : 2 * (1 : ℝ) * z = 2 * z := by ring
  have hf1 : langevinScaledForcing d 1 z = -2 * (d : ℝ) * z := by
    rw [langevinScaledForcing_def]; ring
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun v hv hbdry ↦ ?_⟩
  · have h := langevinSolScaled_eq_on_frontier 1 hx z
    rwa [langevinSolScaled_one, h2one] at h
  · have h := langevin_strong_divergence_eq 1 x z
    simp only [langevinDiffusivityScaled_one, langevinSolScaled_one] at h; rw [h]; ring
  · have hbdry' : ∀ x ∈ frontier (ball (0 : Euc[d]) 1), v x = Real.exp (2 * (1 : ℝ) * z) := by
      simpa only [h2one] using hbdry
    simpa only [langevinDiffusivityScaled_one, langevinSolScaled_one, hf1]
      using langevinSolScaled_unique_min_smooth 1 z hv hbdry'

/-- Dimension $d = 4$ specialization of Repair 2a (`langevinHalfSol_unique_min_smooth`). -/
theorem langevinHalfSol_unique_min_dim_four (z : ℝ) {v : Euc[4] → ℝ} (hv : ContDiff ℝ 1 v)
    (hbdry : ∀ x ∈ frontier (ball (0 : Euc[4]) 1), v x = Real.exp z) :
    (∫ x in ball (0 : Euc[4]) 1, ((1 / 2 : ℝ) * langevinHalfDiffusivity x z *
          ‖gradient (fun y ↦ langevinHalfSol y z) x‖ ^ 2 -
          langevinPaperForcing 4 z * langevinHalfSol x z)) ≤
      (∫ x in ball (0 : Euc[4]) 1, ((1 / 2 : ℝ) * langevinHalfDiffusivity x z *
          ‖gradient v x‖ ^ 2 - langevinPaperForcing 4 z * v x)) :=
  ((langevinHalfSol_unique_min_smooth (d := 4) z).2.2 v hv hbdry).1

/-- Dimension $d = 10$ specialization of Repair 2a (`langevinHalfSol_unique_min_smooth`). -/
theorem langevinHalfSol_unique_min_dim_ten (z : ℝ) {v : Euc[10] → ℝ} (hv : ContDiff ℝ 1 v)
    (hbdry : ∀ x ∈ frontier (ball (0 : Euc[10]) 1), v x = Real.exp z) :
    (∫ x in ball (0 : Euc[10]) 1, ((1 / 2 : ℝ) * langevinHalfDiffusivity x z *
          ‖gradient (fun y ↦ langevinHalfSol y z) x‖ ^ 2 -
          langevinPaperForcing 10 z * langevinHalfSol x z)) ≤
      (∫ x in ball (0 : Euc[10]) 1, ((1 / 2 : ℝ) * langevinHalfDiffusivity x z *
          ‖gradient v x‖ ^ 2 - langevinPaperForcing 10 z * v x)) :=
  ((langevinHalfSol_unique_min_smooth (d := 10) z).2.2 v hv hbdry).1

/-- **Stochastic Repaired Variational Optimality**: for any compactly supported finite noise law
$\mu_Z$ on $\mathbb{R}^1$, $(x, z) \mapsto u_{1/2}(x, z_0)$ minimizes the expected bulk Deep-Ritz
functional over all jointly $C^1$ fields matching $\mathrm{e}^{z_0}$ on $\partial B(0, 1)$. -/
theorem langevinHalfSol_stochastic_min_smooth {d : ℕ} [NeZero d]
    (μZ : Measure Euc[1]) [IsFiniteMeasure μZ] {R : ℝ}
    (hsupp : ∀ᵐ z ∂μZ, z ∈ closedBall (0 : Euc[1]) R)
    {v : Euc[d] → Euc[1] → ℝ} (hv : ContDiff ℝ 1 (fun p : Euc[d] × Euc[1] ↦ v p.1 p.2))
    (hbdry : ∀ᵐ z ∂μZ, ∀ x ∈ frontier (ball (0 : Euc[d]) 1), v x z = Real.exp (z 0)) :
    (∫ z, (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinHalfDiffusivity x (z 0) *
          ‖gradient (fun y ↦ langevinHalfSol y (z 0)) x‖ ^ 2 -
          langevinPaperForcing d (z 0) * langevinHalfSol x (z 0))) ∂μZ) ≤
      (∫ z, (∫ x in ball (0 : Euc[d]) 1,
        ((1 / 2 : ℝ) * langevinHalfDiffusivity x (z 0) *
          ‖gradient (fun y ↦ v y z) x‖ ^ 2 -
          langevinPaperForcing d (z 0) * v x z)) ∂μZ) := by
  have hc0 : Continuous (fun z : Euc[1] ↦ z 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hcHalfV : Continuous (fun p : Euc[d] × Euc[1] ↦ langevinHalfPotential p.1 (p.2 0)) :=
    (continuous_const.mul (hc0.comp continuous_snd)).mul
      (continuous_const.add ((continuous_norm.pow 2).comp continuous_fst))
  have hcHalfSol : Continuous (fun p : Euc[d] × Euc[1] ↦ langevinHalfSol p.1 (p.2 0)) :=
    Real.continuous_exp.comp hcHalfV
  have hcHalfκ : Continuous (fun p : Euc[d] × Euc[1] ↦ langevinHalfDiffusivity p.1 (p.2 0)) :=
    Real.continuous_exp.comp hcHalfV.neg
  have hcGrad0 : Continuous (fun p : Euc[d] × Euc[1] ↦
      gradient (fun y ↦ langevinHalfSol y (p.2 0)) p.1) := by
    have hform : (fun p : Euc[d] × Euc[1] ↦ gradient (fun y ↦ langevinHalfSol y (p.2 0)) p.1) =
        fun p ↦ ((p.2 0) * langevinHalfSol p.1 (p.2 0)) • p.1 := by
      ext p i; simp [gradient_langevinHalfSol, ← langevinHalfSol_def]
    rw [hform]; exact ((hc0.comp continuous_snd).mul hcHalfSol).smul continuous_fst
  have hcGradv : Continuous (fun p : Euc[d] × Euc[1] ↦ gradient (fun y ↦ v y p.2) p.1) := by
    have hpart : ∀ p : Euc[d] × Euc[1], gradient (fun y ↦ v y p.2) p.1 =
        (InnerProductSpace.toDual ℝ Euc[d]).symm
          ((fderiv ℝ (fun q : Euc[d] × Euc[1] ↦ v q.1 q.2) p).comp
            (ContinuousLinearMap.inl ℝ Euc[d] Euc[1])) := fun p ↦ by
      have hinl : HasFDerivAt (fun y : Euc[d] ↦ (y, p.2))
          (ContinuousLinearMap.inl ℝ Euc[d] Euc[1]) p.1 := hasFDerivAt_prodMk_left p.1 p.2
      have hdiff_p : HasFDerivAt (fun q : Euc[d] × Euc[1] ↦ v q.1 q.2)
          (fderiv ℝ (fun q : Euc[d] × Euc[1] ↦ v q.1 q.2) p) (p.1, p.2) :=
        (hv.differentiable one_ne_zero p).hasFDerivAt
      have hcomp := hdiff_p.comp p.1 hinl
      change HasFDerivAt (fun y : Euc[d] ↦ v y p.2) _ p.1 at hcomp
      rw [gradient, hcomp.fderiv]
    simp_rw [hpart]
    exact (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ Euc[d] (Euc[d] × Euc[1]) ℝ).flip
        (ContinuousLinearMap.inl ℝ Euc[d] Euc[1]) |>.continuous.comp
          (hv.continuous_fderiv one_ne_zero))
  have hInt0 := integrable_unitBall_prod_of_continuous hsupp (F := fun p : Euc[d] × Euc[1] ↦
      (1 / 2 : ℝ) * langevinHalfDiffusivity p.1 (p.2 0) *
        ‖gradient (fun y ↦ langevinHalfSol y (p.2 0)) p.1‖ ^ 2 -
        langevinPaperForcing d (p.2 0) * langevinHalfSol p.1 (p.2 0))
    (((continuous_const.mul hcHalfκ).mul (hcGrad0.norm.pow 2)).sub
      ((continuous_const.mul (hc0.comp continuous_snd)).mul hcHalfSol))
  have hIntv := integrable_unitBall_prod_of_continuous hsupp (F := fun p : Euc[d] × Euc[1] ↦
      (1 / 2 : ℝ) * langevinHalfDiffusivity p.1 (p.2 0) *
        ‖gradient (fun y ↦ v y p.2) p.1‖ ^ 2 - langevinPaperForcing d (p.2 0) * v p.1 p.2)
    (((continuous_const.mul hcHalfκ).mul (hcGradv.norm.pow 2)).sub
      ((continuous_const.mul (hc0.comp continuous_snd)).mul hv.continuous))
  refine integral_mono_ae hInt0.integral_prod_right hIntv.integral_prod_right ?_
  filter_upwards [hbdry] with z hz
  exact ((langevinHalfSol_unique_min_smooth (d := d) (z 0)).2.2 (fun y ↦ v y z)
    (hv.comp (contDiff_id.prodMk contDiff_const)) hz).1

end RepairedMinimization

/-! ### High-Dimensional Ball & Sphere Monte Carlo Sampling Theory -/

section HighDimensionalSampling

/-- **Uniform Ball Measure Equivalence**: `TauCeti.Probability.uniformBallMeasure (0 : Euc[d]) 1`
coincides with `uniformDomainMeasure (ball (0 : Euc[d]) 1)`. -/
theorem uniformBallMeasure_eq_uniformDomainMeasure {d : ℕ} :
    TauCeti.Probability.uniformBallMeasure (0 : Euc[d]) 1 =
      uniformDomainMeasure (ball (0 : Euc[d]) 1) := by
  rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
    uniformDomainMeasure_def]

/-- **Uniform Sphere Measure Equivalence**: the ambient pushforward of
`TauCeti.Probability.uniformSphereMeasure Euc[d]` equals
`uniformBoundaryMeasure (ball (0 : Euc[d]) 1)`. -/
theorem map_subtype_uniformSphereMeasure_eq_uniformBoundaryMeasure {d : ℕ} :
    (TauCeti.Probability.uniformSphereMeasure Euc[d]).map Subtype.val =
      uniformBoundaryMeasure (ball (0 : Euc[d]) 1) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, Measure.map_smul, uniformBoundaryMeasure_def,
    frontier_ball (0 : Euc[d]) one_ne_zero]
  swap; · exact measurable_subtype_coe.aemeasurable
  have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (sphere (0 : Euc[d]) 1) =
      (volume : Measure Euc[d]).toSphere.map Subtype.val := by
    simpa only [finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := Euc[d])
  have hmass : μHE[d - 1] (sphere (0 : Euc[d]) 1) = (volume : Measure Euc[d]).toSphere univ := by
    rw [← Measure.restrict_apply_univ, hrestr,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
  rw [hrestr, hmass]

/-- **Multivariate Standard Gaussian Law from i.i.d. Coordinates**: if $X : \Omega \to
\mathbb{R}^d$ has mutually independent standard normal coordinates $X_1, \dots, X_d \sim
\mathcal{N}(0, 1)$, then $X$ has law `ProbabilityTheory.stdGaussian Euc[d]`. -/
theorem hasLaw_stdGaussian_of_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Euc[d]}
    (hIndep : iIndepFun (fun i ω ↦ X ω i) P)
    (hCoord : ∀ i : Fin d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P) :
    HasLaw X (stdGaussian Euc[d]) P := by
  have hpi := hIndep.hasLaw_pi hCoord
  have htoLp : HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → Euc[d]) (stdGaussian Euc[d])
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable, map_pi_eq_stdGaussian⟩
  simpa only [Function.comp_def, WithLp.toLp_ofLp] using htoLp.comp hpi

private noncomputable def canonicalUnitSpherePoint (d : ℕ) [NeZero d] : sphere (0 : Euc[d]) 1 :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, by simp⟩

/-- **Almost-sure non-vanishing of a standard Gaussian vector** in positive dimension $d \ge 1$,
together with almost-sure positivity of $\sqrt{\sum_{i=1}^d X_i^2}$. -/
theorem ae_ne_zero_and_sqrt_sum_sq_pos_of_iIndepFun {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Euc[d]}
    (hIndep : iIndepFun (fun i ω ↦ X ω i) P)
    (hCoord : ∀ i : Fin d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P) :
    (∀ᵐ ω ∂P, X ω ≠ 0) ∧ ∀ᵐ ω ∂P, 0 < Real.sqrt (∑ i : Fin d, (X ω i) ^ 2) := by
  have hStd := hasLaw_stdGaussian_of_iIndepFun hIndep hCoord
  have : Nontrivial Euc[d] := Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  have hstd0 : (stdGaussian Euc[d]) {(0 : Euc[d])} = 0 := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr (measure_singleton (0 : Euc[d])), lintegral_zero_measure]
  have hP0 : P {ω | X ω = 0} = 0 := by
    simpa only [Set.ofPred_eq_eq_singleton] using
      (hStd.measure_eq (p := fun x : Euc[d] ↦ x = 0) (measurableSet_singleton 0)).trans hstd0
  have hae_ne : ∀ᵐ ω ∂P, X ω ≠ 0 :=
    ae_iff.mpr (measure_mono_null (fun _ hω ↦ Classical.not_not.mp hω) hP0)
  refine ⟨hae_ne, ?_⟩
  filter_upwards [hae_ne] with ω hω
  rw [← EuclideanSpace.real_norm_sq_eq (X ω), Real.sqrt_sq (norm_nonneg _)]
  exact norm_pos_iff.mpr hω

/-- **Gaussian Normalization Sphere Sampling (Section 4.4, lines 1014–1018)**: for $d \ge 1$ and
$X : \Omega \to \mathbb{R}^d$ with i.i.d. $\mathcal{N}(0, 1)$ coordinates, the normalized random
vector $S(\omega) = (\sqrt{\sum_{i=1}^d X_i(\omega)^2})^{-1} X(\omega)$ has law
`uniformBoundaryMeasure (ball (0 : Euc[d]) 1)`. -/
theorem hasLaw_gaussianNormalizedSphere_uniformBoundaryMeasure {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Euc[d]}
    (hIndep : iIndepFun (fun i ω ↦ X ω i) P)
    (hCoord : ∀ i : Fin d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (Real.sqrt (∑ i : Fin d, (X ω i) ^ 2))⁻¹ • X ω)
      (uniformBoundaryMeasure (ball (0 : Euc[d]) 1)) P := by
  let e := canonicalUnitSpherePoint d
  have hDir := (hasLaw_stdGaussian_of_iIndepFun hIndep hCoord).sphereDirection_stdGaussian e
  have hVal : HasLaw (fun ω ↦ (TauCeti.sphereDirection e (X ω) : Euc[d]))
      (uniformBoundaryMeasure (ball (0 : Euc[d]) 1)) P := by
    rw [← map_subtype_uniformSphereMeasure_eq_uniformBoundaryMeasure]
    exact (hasLaw_map measurable_subtype_coe.aemeasurable).fun_comp hDir
  refine hVal.congr ?_
  filter_upwards [(ae_ne_zero_and_sqrt_sum_sq_pos_of_iIndepFun hIndep hCoord).1] with ω hω
  rw [TauCeti.coe_sphereDirection_of_ne_zero e hω, NormedSpace.normalize,
    ← EuclideanSpace.real_norm_sq_eq (X ω), Real.sqrt_sq (norm_nonneg _)]

/-- **Direction–Radius Independence for i.i.d. Gaussian Coordinates**: the sphere direction
`TauCeti.sphereDirection e (X ω)` is independent of the Euclidean norm `‖X ω‖`. -/
theorem indepFun_sphereDirection_norm_of_iIndepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Euc[d]}
    (hIndep : iIndepFun (fun i ω ↦ X ω i) P)
    (hCoord : ∀ i : Fin d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P)
    (e : sphere (0 : Euc[d]) 1) :
    IndepFun (fun ω ↦ TauCeti.sphereDirection e (X ω)) (fun ω ↦ ‖X ω‖) P :=
  (hasLaw_stdGaussian_of_iIndepFun hIndep hCoord).indepFun_sphereDirection_norm_stdGaussian e

/-- **Polar Ball Point Picking (Section 4.4, lines 1009–1011)**: if $S : \Omega \to S^{d-1}$ is
uniform on the unit sphere (`uniformSphereMeasure Euc[d]`), $R : \Omega \to \mathbb{R}$ has law
$\mathrm{Beta}(d, 1)$, and $S$ and $R$ are independent, then $R \cdot S$ has law
`uniformDomainMeasure (ball (0 : Euc[d]) 1)`. -/
theorem hasLaw_polarBallPointPicking {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → sphere (0 : Euc[d]) 1} {R : Ω → ℝ}
    (hS : HasLaw S (TauCeti.Probability.uniformSphereMeasure Euc[d]) P)
    (hR : HasLaw R (betaMeasure d 1) P) (hIndep : IndepFun S R P) :
    HasLaw (fun ω ↦ R ω • (S ω : Euc[d])) (uniformDomainMeasure (ball (0 : Euc[d]) 1)) P := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have : Nontrivial Euc[d] := Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  have : IsProbabilityMeasure (betaMeasure (d : ℝ) 1) := isProbabilityMeasureBeta hd_pos one_pos
  have hPair := (indepFun_iff_hasLaw_prodMk_prod hS hR).mp hIndep
  let e := canonicalUnitSpherePoint d
  have hPolar := TauCeti.Probability.map_sphereDirection_prod_uniformBallMeasure
    e (0 : Euc[d]) zero_lt_one
  simp only [sub_zero, div_one, finrank_euclideanSpace_fin] at hPolar
  let ψ : sphere (0 : Euc[d]) 1 × ℝ → Euc[d] := fun p ↦ p.2 • (p.1 : Euc[d])
  have hψ : Measurable ψ := measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  have hReconstruct : ((TauCeti.Probability.uniformSphereMeasure Euc[d]).prod
      (betaMeasure d 1)).map ψ = TauCeti.Probability.uniformBallMeasure (0 : Euc[d]) 1 := by
    rw [← hPolar, Measure.map_map hψ
      ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm)]
    have hid : ψ ∘ (fun x : Euc[d] ↦ (TauCeti.sphereDirection e x, ‖x‖)) = id := by
      ext x i; simp [ψ, TauCeti.norm_smul_sphereDirection]
    rw [hid, Measure.map_id]
  rw [← uniformBallMeasure_eq_uniformDomainMeasure, ← hReconstruct]
  exact (hasLaw_map hψ.aemeasurable).fun_comp hPair

end HighDimensionalSampling

end Papers.arxiv_2206_00867
