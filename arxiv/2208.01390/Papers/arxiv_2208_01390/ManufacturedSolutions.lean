module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2208_01390.FiniteElement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Damped Newton Backtracking, Manufactured Benchmarks, and Concrete Simplex Meshes

This module formalizes the backtracking damped discrete Newton update, the analytical and
perturbed benchmark models (trigonometric smooth manufactured solution, piecewise-constant disk
total-variation solution, and mesh-perturbed $\ell_p$-ball data), and concrete conforming,
shape-regular, quasi-uniform simplex triangulations of $(0, 1)$ and $(0, 1)^2$ from Section 6 of
Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, and Weiying Zheng, *A Uniform
Preconditioner for a Newton Algorithm for Total-Variation Minimization and Minimum-surface
Problems* (`arXiv:2208.01390v1`).

## Main declarations

* `Papers.arxiv_2208_01390.dampedNewtonStepUpdate`,
  `Papers.arxiv_2208_01390.SatisfiesBacktrackingArmijo`, and
  `Papers.arxiv_2208_01390.SatisfiesBacktrackingArmijo.lt_of_pos`: damped Newton update and
  backtracking Armijo residual decrease.
* `Papers.arxiv_2208_01390.unitSquareOpens`, `Papers.arxiv_2208_01390.smoothExampleU`,
  `Papers.arxiv_2208_01390.smoothExampleP`, `Papers.arxiv_2208_01390.smoothExampleLam`,
  `Papers.arxiv_2208_01390.smoothExampleForcing`,
  `Papers.arxiv_2208_01390.gradClassical_smoothExampleU`,
  `Papers.arxiv_2208_01390.primalDualOp_smoothExample_eq_zero`,
  `Papers.arxiv_2208_01390.regEulerLagrangeResidual_smoothExample_eq_zero`, and
  `Papers.arxiv_2208_01390.satisfiesHomogNeumannBC_smoothExample`: smooth trigonometric
  manufactured primal-dual solution and homogeneous Neumann boundary verification on $(0, 1)^2$.
* `Papers.arxiv_2208_01390.unitSquareCenter`, `Papers.arxiv_2208_01390.openEuclideanBall`,
  `Papers.arxiv_2208_01390.diskExactROFSolution`,
  `Papers.arxiv_2208_01390.diskExactROFSolution_mass_conservation`,
  `Papers.arxiv_2208_01390.lpBallSet`, `Papers.arxiv_2208_01390.lpInfBallSet`, and
  `Papers.arxiv_2208_01390.perturbedBenchmarkData`: radial disk exact ROF piecewise solution and
  $\ell_p$-ball perturbed finite element data.
* `Papers.arxiv_2208_01390.unitIntervalOpens`, `Papers.arxiv_2208_01390.unitIntervalSimplex`,
  `Papers.arxiv_2208_01390.unitIntervalMesh`,
  `Papers.arxiv_2208_01390.isConformingSimplexMesh_unitIntervalMesh`,
  `Papers.arxiv_2208_01390.unitSquareLowerSimplex`,
  `Papers.arxiv_2208_01390.unitSquareUpperSimplex`, `Papers.arxiv_2208_01390.unitSquareMesh`,
  and `Papers.arxiv_2208_01390.isConformingSimplexMesh_unitSquareMesh`: concrete 1D and 2D
  conforming, shape-regular, quasi-uniform simplex meshes.

## Source correspondence

* Section 6 (`\label{sec:num}`, `ROF20211230.tex`, lines 771--1250):
  * `\eqref{eq:NewtonupdateDamped}` and backtracking line search (lines 771--785):
    `SatisfiesBacktrackingArmijo`, `SatisfiesBacktrackingArmijo.lt_of_pos`,
    `dampedNewtonStepUpdate`, `dampedNewtonStepUpdate_one`.
  * `\label{exa:smooth}` (lines 788--799): `unitSquareOpens`, `smoothExampleU`, `smoothExampleP`,
    `smoothExampleLam`, `smoothExampleForcing`, `gradClassical_smoothExampleU`,
    `primalDualOp_smoothExample_eq_zero`, `regEulerLagrangeResidual_smoothExample_eq_zero`,
    `satisfiesHomogNeumannBC_smoothExample`.
  * `\label{exa:nonsmooth}` (lines 1013--1032): `unitSquareCenter`, `openEuclideanBall`,
    `diskExactROFSolution`, `diskExactROFSolution_at_two_hundredths`,
    `diskExactROFSolution_at_one_hundredth`, `diskExactROFSolution_mass_conservation`.
  * `\label{exa:bench}` (lines 1229--1244): `lpBallSet`, `lpInfBallSet`,
    `lpBallSet_two_eq_openEuclideanBall`, `perturbedBenchmarkData`.
  * Concrete meshes: `unitIntervalOpens`, `unitIntervalSimplex`, `unitIntervalMesh`,
    `isConformingSimplexMesh_unitIntervalMesh`, `isShapeRegularSimplexMesh_unitIntervalMesh`,
    `isQuasiUniformSimplexMesh_unitIntervalMesh`, `unitSquareLowerSimplex`,
    `unitSquareUpperSimplex`, `unitSquareMesh`, `isConformingSimplexMesh_unitSquareMesh`,
    `isShapeRegularSimplexMesh_unitSquareMesh`, `isQuasiUniformSimplexMesh_unitSquareMesh`.

## Formalization Notes

In `ROF20211230.tex` (`arXiv:2208.01390v1`), lines 1025--1031, the
two-phase formula $1 - 2\alpha / r$ inside $B_r(x_\Omega)$ and $2\pi r \alpha / (1 - \pi r^2)$
outside $B_r(x_\Omega)$ is exact for `\eqref{eq:rof}`, whereas the displayed numerical values
$0.94$ and $\approx 0.03$ at $r = 1/3$ correspond to $\alpha = 0.01$ ($47/50$) rather than
$\alpha = 0.02$ ($22/25 = 0.88$). Both parameter values are established below.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section DampedNewton

/-- Damped discrete Newton iterate update adding a $\theta_n$-scaled step increment in
$\mathbf{V}_h \times U_h \times \mathbf{W}_h$. -/
noncomputable def dampedNewtonStepUpdate {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (x_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) (θ_n : ℝ)
    (dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh := x_n + θ_n • dx_n

/-- Evaluation formula for `dampedNewtonStepUpdate`. -/
@[simp] theorem dampedNewtonStepUpdate_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (x_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) (θ_n : ℝ)
    (dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    dampedNewtonStepUpdate Ω mesh x_n θ_n dx_n = x_n + θ_n • dx_n := by rfl

/-- At unit step length $\theta_n = 1$, `dampedNewtonStepUpdate` coincides with
`discreteNewtonStepUpdate`. -/
theorem dampedNewtonStepUpdate_one {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (x_n dx_n : piecewiseConstVecSubspace Ω mesh × lagrangeP1Subspace Ω mesh ×
      multiplierFESubspace Ω mesh) :
    dampedNewtonStepUpdate Ω mesh x_n 1 dx_n = discreteNewtonStepUpdate Ω mesh x_n dx_n := by simp

/-- Backtracking Armijo line-search sufficient-decrease criterion at halving level
$k \in \mathbb{N}$ with parameter $\sigma \in \mathbb{R}$ and step length $\theta_k = 1 / 2^k$. -/
def SatisfiesBacktrackingArmijo (σ : ℝ) (k : ℕ) (normNext normCurr : ℝ) : Prop :=
  normNext ≤ (1 - σ * (1 / 2 ^ k)) * normCurr

/-- Definitional characterization of `SatisfiesBacktrackingArmijo`. -/
@[simp] theorem satisfiesBacktrackingArmijo_iff (σ : ℝ) (k : ℕ) (normNext normCurr : ℝ) :
    SatisfiesBacktrackingArmijo σ k normNext normCurr ↔
      normNext ≤ (1 - σ * (1 / 2 ^ k)) * normCurr := by rfl

/-- Any step accepted by `SatisfiesBacktrackingArmijo` strictly decreases a positive residual norm
whenever $\sigma > 0$. -/
theorem SatisfiesBacktrackingArmijo.lt_of_pos {σ : ℝ} {k : ℕ} {normNext normCurr : ℝ}
    (h : SatisfiesBacktrackingArmijo σ k normNext normCurr) (hσ : 0 < σ) (hcurr : 0 < normCurr) :
    normNext < normCurr := by
  have hdec : 0 < σ * (1 / 2 ^ k) * normCurr := mul_pos (mul_pos hσ (by positivity)) hcurr
  rw [satisfiesBacktrackingArmijo_iff] at h; linarith only [h, hdec]

end DampedNewton

section SmoothManufacturedSolution

/-- The open unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  is_open' := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt continuous_const h0).inter <| (isOpen_lt h0 continuous_const).inter <|
      (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

/-- Underlying set of `unitSquareOpens`. -/
@[simp] theorem coe_unitSquareOpens : (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := by rfl

/-- Coordinate characterization of membership in `unitSquareOpens`. -/
@[simp] theorem mem_unitSquareOpens_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareOpens ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by rfl

/-- Exact primal scalar field $u(x, y) = \cos(\pi x) \cos(\pi y)$ on $\mathbb{R}^2$. -/
noncomputable def smoothExampleU (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)

/-- Evaluation formula for `smoothExampleU`. -/
@[simp] theorem smoothExampleU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    smoothExampleU x = Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl

/-- Exact gradient field
$\mathbf{p}(x, y) = (-\pi \sin(\pi x)\cos(\pi y), -\pi \cos(\pi x)\sin(\pi y))^\top$. -/
noncomputable def smoothExampleP (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then -Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)
    else -Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- First coordinate of `smoothExampleP`. -/
@[simp] theorem smoothExampleP_zero (x : EuclideanSpace ℝ (Fin 2)) :
    smoothExampleP x 0 = -Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl

/-- Second coordinate of `smoothExampleP`. -/
@[simp] theorem smoothExampleP_one (x : EuclideanSpace ℝ (Fin 2)) :
    smoothExampleP x 1 = -Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl

/-- Exact dual flux field $\boldsymbol{\lambda} = \alpha \mathbf{p} / |\mathbf{p}|_\beta$ for the
smooth trigonometric manufactured solution. -/
noncomputable def smoothExampleLam (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := regFlux α β (smoothExampleP x)

/-- Evaluation formula for `smoothExampleLam`. -/
@[simp] theorem smoothExampleLam_apply (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothExampleLam α β x = regFlux α β (smoothExampleP x) := by rfl

/-- Manufactured forcing term $f = u - \nabla \cdot \boldsymbol{\lambda}$ making
$(\mathbf{p}, u, \boldsymbol{\lambda})$ an exact classical solution. -/
noncomputable def smoothExampleForcing (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  smoothExampleU x - divClassical (smoothExampleLam α β) x

/-- Evaluation formula for `smoothExampleForcing`. -/
@[simp] theorem smoothExampleForcing_apply (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothExampleForcing α β x =
      smoothExampleU x - divClassical (smoothExampleLam α β) x := by rfl

private lemma hasFDerivAt_smoothExampleU (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt smoothExampleU
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (smoothExampleP x)) x := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t := fun t ↦
    (Real.hasDerivAt_cos (Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul Real.pi)
  have hprod := ((hc (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt).mul
    ((hc (L₁ x)).comp_hasFDerivAt x L₁.hasFDerivAt)
  have hD : ((fun t ↦ Real.cos (Real.pi * t)) ∘ ⇑L₀) x •
        ((-Real.sin (Real.pi * L₁ x) * Real.pi) • L₁) +
      ((fun t ↦ Real.cos (Real.pi * t)) ∘ ⇑L₁) x •
        ((-Real.sin (Real.pi * L₀ x) * Real.pi) • L₀) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (smoothExampleP x) := by
    ext v; change (Real.cos (Real.pi * x 0) * ((-Real.sin (Real.pi * x 1) * Real.pi) * v 1) +
        Real.cos (Real.pi * x 1) * ((-Real.sin (Real.pi * x 0) * Real.pi) * v 0)) =
      ⟪smoothExampleP x, v⟫_ℝ
    rw [PiLp.inner_apply, Fin.sum_univ_two, smoothExampleP_zero, smoothExampleP_one]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rwa [hD] at hprod

/-- The classical gradient of `smoothExampleU` equals `smoothExampleP` everywhere on
$\mathbb{R}^2$. -/
theorem gradClassical_smoothExampleU (x : EuclideanSpace ℝ (Fin 2)) :
    gradClassical smoothExampleU x = smoothExampleP x := by
  rw [gradClassical_def, (hasFDerivAt_smoothExampleU x).fderiv,
    LinearIsometryEquiv.symm_apply_apply]

/-- Global Fréchet differentiability of `smoothExampleLam α β` whenever $\beta > 0$. -/
theorem differentiable_smoothExampleLam (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Differentiable ℝ (smoothExampleLam α β) := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 := L₀.differentiable.const_mul Real.pi
  have h1 := L₁.differentiable.const_mul Real.pi
  have hp_eq : smoothExampleP = fun x ↦
      (-Real.pi * Real.sin (Real.pi * L₀ x) * Real.cos (Real.pi * L₁ x)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-Real.pi * Real.cos (Real.pi * L₀ x) * Real.sin (Real.pi * L₁ x)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext x i; fin_cases i <;> simp [L₀, L₁]
  have hp_diff : Differentiable ℝ smoothExampleP := hp_eq ▸
    ((((Real.differentiable_sin.comp h0).const_mul (-Real.pi)).mul
      (Real.differentiable_cos.comp h1)).smul_const _).add
    ((((Real.differentiable_cos.comp h0).const_mul (-Real.pi)).mul
      (Real.differentiable_sin.comp h1)).smul_const _)
  exact fun x ↦ (hasFDerivAt_regFlux α hβ (smoothExampleP x)).differentiableAt.comp x (hp_diff x)

/-- The manufactured triple `(smoothExampleP, smoothExampleU, smoothExampleLam α β)` annihilates
`primalDualOp α β (smoothExampleForcing α β)` pointwise on $\mathbb{R}^2$. -/
theorem primalDualOp_smoothExample_eq_zero (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    primalDualOp α β (smoothExampleForcing α β)
      (smoothExampleP, smoothExampleU, smoothExampleLam α β) x = 0 := by
  rw [primalDualOp_apply, gradClassical_smoothExampleU, smoothExampleLam_apply,
    smoothExampleForcing_apply]
  exact Prod.ext (sub_self _) (Prod.ext (show _ = (0 : ℝ) by ring) (neg_add_cancel _))

/-- `smoothExampleU` solves the classical $\beta$-regularized Euler--Lagrange equation with
right-hand side `smoothExampleForcing α β` at every point of $\mathbb{R}^2$. -/
theorem regEulerLagrangeResidual_smoothExample_eq_zero (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    regEulerLagrangeResidual α β (smoothExampleForcing α β) smoothExampleU x = 0 :=
  primalDualOp_eq_zero_imp_regEulerLagrangeResidual isOpen_univ
    (fun y _ ↦ primalDualOp_smoothExample_eq_zero α β y) (Set.mem_univ x)

/-- Vertical boundary lines $\{x \in \mathbb{R}^2 : x_0 = 0 \lor x_0 = 1\}$ of $(0, 1)^2$. -/
def unitSquareVertBdry : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∨ x 0 = 1}

/-- Outward unit normal field $(\pm 1, 0)$ on the vertical faces $x_0 \in \{0, 1\}$. -/
noncomputable def unitSquareVertNormal (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![if x 0 = 0 then -1 else 1, 0]

/-- Horizontal boundary lines $\{x \in \mathbb{R}^2 : x_1 = 0 \lor x_1 = 1\}$ of $(0, 1)^2$. -/
def unitSquareHorizBdry : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0 ∨ x 1 = 1}

/-- Outward unit normal field $(0, \pm 1)$ on the horizontal faces $x_1 \in \{0, 1\}$. -/
noncomputable def unitSquareHorizNormal (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, if x 1 = 0 then -1 else 1]

/-- Homogeneous Neumann boundary conditions $\boldsymbol{\lambda} \cdot \mathbf{n} =
\nabla u \cdot \mathbf{n} = 0$ hold for `smoothExampleU` and `smoothExampleLam α β` on both the
vertical and horizontal faces of $(0, 1)^2$. -/
theorem satisfiesHomogNeumannBC_smoothExample (α β : ℝ) :
    SatisfiesHomogNeumannBC unitSquareVertBdry unitSquareVertNormal
        smoothExampleU (smoothExampleLam α β) ∧
      SatisfiesHomogNeumannBC unitSquareHorizBdry unitSquareHorizNormal
        smoothExampleU (smoothExampleLam α β) := by
  rw [satisfiesHomogNeumannBC_iff, satisfiesHomogNeumannBC_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsin : Real.sin (Real.pi * x 0) = 0 := by rcases hx with h | h <;> simp [h]
    have hp0 : smoothExampleP x 0 = 0 := by simp [hsin]
    rw [gradClassical_smoothExampleU]
    simp [PiLp.inner_apply, Fin.sum_univ_two, unitSquareVertNormal, smoothExampleLam,
      regFlux_def, regUnitFlux_def, hp0]
  · have hsin : Real.sin (Real.pi * x 1) = 0 := by rcases hx with h | h <;> simp [h]
    have hp1 : smoothExampleP x 1 = 0 := by simp [hsin]
    rw [gradClassical_smoothExampleU]
    simp [PiLp.inner_apply, Fin.sum_univ_two, unitSquareHorizNormal, smoothExampleLam,
      regFlux_def, regUnitFlux_def, hp1]

end SmoothManufacturedSolution

section NonsmoothAndLpBenchmarks

/-- Center $x_\Omega = (1/2, 1/2)$ of the unit square $(0, 1)^2$. -/
noncomputable def unitSquareCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Open Euclidean ball $B_r(c) = \{x \in \mathbb{R}^d : \|x - c\| < r\}$. -/
def openEuclideanBall {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x - c‖ < r}

/-- Membership characterization for `openEuclideanBall`. -/
@[simp] theorem mem_openEuclideanBall_iff {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : x ∈ openEuclideanBall c r ↔ ‖x - c‖ < r := by rfl

/-- Two-phase piecewise-constant exact ROF solution on $(0, 1)^2$ for indicator data of
$B_r(x_\Omega)$. -/
noncomputable def diskExactROFSolution (α r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x - unitSquareCenter‖ < r then 1 - 2 * α / r
  else 2 * Real.pi * r * α / (1 - Real.pi * r ^ 2)

/-- Evaluation formula for `diskExactROFSolution`. -/
@[simp] theorem diskExactROFSolution_apply (α r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diskExactROFSolution α r x =
      if ‖x - unitSquareCenter‖ < r then 1 - 2 * α / r
      else 2 * Real.pi * r * α / (1 - Real.pi * r ^ 2) := by rfl

private lemma diskOutside_bounds {α : ℝ} (hα : 0 < α) (hub : α ≤ 1 / 50) :
    0 < 2 * Real.pi * (1 / 3) * α / (1 - Real.pi * (1 / 3) ^ 2) ∧
      2 * Real.pi * (1 / 3) * α / (1 - Real.pi * (1 / 3) ^ 2) < 1 - 2 * α / (1 / 3) := by
  have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_four
  have hden : 0 < 1 - Real.pi * (1 / 3 : ℝ) ^ 2 := by linarith only [hpi4]
  exact ⟨div_pos (by nlinarith only [hpi3, hα]) hden,
    (div_lt_iff₀ hden).mpr (by nlinarith only [hpi4, hα, hub])⟩

/-- At $\alpha = 1/50$ and $r = 1/3$, `diskExactROFSolution` equals $22/25$ inside
$B_{1/3}(x_\Omega)$ and lies strictly in $(0, 22/25)$ outside $B_{1/3}(x_\Omega)$. -/
theorem diskExactROFSolution_at_two_hundredths (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ openEuclideanBall unitSquareCenter (1 / 3) →
        diskExactROFSolution (1 / 50) (1 / 3) x = 22 / 25) ∧
      (x ∉ openEuclideanBall unitSquareCenter (1 / 3) →
        0 < diskExactROFSolution (1 / 50) (1 / 3) x ∧
          diskExactROFSolution (1 / 50) (1 / 3) x < 22 / 25) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> rw [mem_openEuclideanBall_iff] at hx <;>
    simp only [diskExactROFSolution_apply, hx, ↓reduceIte]
  · norm_num
  · simpa only [show (1 : ℝ) - 2 * (1 / 50) / (1 / 3) = 22 / 25 by norm_num] using
      diskOutside_bounds (by norm_num) le_rfl

/-- At $\alpha = 1/100$ and $r = 1/3$, `diskExactROFSolution` equals $47/50$ ($0.94$) inside
$B_{1/3}(x_\Omega)$ and lies strictly in $(0, 47/50)$ outside $B_{1/3}(x_\Omega)$. -/
theorem diskExactROFSolution_at_one_hundredth (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ openEuclideanBall unitSquareCenter (1 / 3) →
        diskExactROFSolution (1 / 100) (1 / 3) x = 47 / 50) ∧
      (x ∉ openEuclideanBall unitSquareCenter (1 / 3) →
        0 < diskExactROFSolution (1 / 100) (1 / 3) x ∧
          diskExactROFSolution (1 / 100) (1 / 3) x < 47 / 50) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> rw [mem_openEuclideanBall_iff] at hx <;>
    simp only [diskExactROFSolution_apply, hx, ↓reduceIte]
  · norm_num
  · simpa only [show (1 : ℝ) - 2 * (1 / 100) / (1 / 3) = 47 / 50 by norm_num] using
      diskOutside_bounds (α := 1 / 100) (by norm_num) (by norm_num)

/-- Exact total-mass conservation of the two-phase disk ROF values: the area-weighted average over
$|B_r| = \pi r^2$ and $|\Omega \setminus B_r| = 1 - \pi r^2$ equals $\pi r^2$. -/
theorem diskExactROFSolution_mass_conservation (α : ℝ) {r : ℝ} (hr : r ≠ 0)
    (harea : Real.pi * r ^ 2 ≠ 1) :
    (Real.pi * r ^ 2) * (1 - 2 * α / r) +
        (1 - Real.pi * r ^ 2) * (2 * Real.pi * r * α / (1 - Real.pi * r ^ 2)) =
      Real.pi * r ^ 2 := by
  have hsub : 1 - Real.pi * r ^ 2 ≠ 0 := sub_ne_zero.mpr harea.symm
  field_simp [hr, hsub]; ring

/-- Open $\ell_p$-ball $B_r^p(c) = \{x \in \mathbb{R}^d : (\sum_i |x_i - c_i|^p)^{1/p} < r\}$ for
finite exponent $p \ge 1$. -/
def lpBallSet {d : ℕ} (p : ℝ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | (∑ i : Fin d, |x i - c i| ^ p) ^ (1 / p) < r}

/-- Membership characterization for `lpBallSet`. -/
@[simp] theorem mem_lpBallSet_iff {d : ℕ} (p : ℝ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ lpBallSet p c r ↔ (∑ i : Fin d, |x i - c i| ^ p) ^ (1 / p) < r := by rfl

/-- Open $\ell_\infty$-ball
$B_r^\infty(c) = \{x \in \mathbb{R}^d : \forall i,\ |x_i - c_i| < r\}$. -/
def lpInfBallSet {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, |x i - c i| < r}

/-- Membership characterization for `lpInfBallSet`. -/
@[simp] theorem mem_lpInfBallSet_iff {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ lpInfBallSet c r ↔ ∀ i : Fin d, |x i - c i| < r := by rfl

/-- At $p = 2$, `lpBallSet 2 c r` coincides with `openEuclideanBall c r`. -/
theorem lpBallSet_two_eq_openEuclideanBall {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    lpBallSet 2 c r = openEuclideanBall c r := by
  ext x; simp only [mem_lpBallSet_iff, mem_openEuclideanBall_iff, PiLp.norm_eq_of_L2,
    ← Real.sqrt_eq_rpow]
  rw [show ∑ i : Fin d, |x i - c i| ^ (2 : ℝ) = ∑ i : Fin d, ‖(x - c) i‖ ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, PiLp.sub_apply, Real.norm_eq_abs]]

/-- Mesh-dependent perturbed $L^2(\Omega)$ data $f = f_0 + \delta \xi_h$ for $f_0 \in L^2(\Omega)$
and finite element perturbation $\xi_h \in U_h$. -/
noncomputable def perturbedBenchmarkData {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (f_0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (δ : ℝ) (ξ_h : lagrangeP1Subspace Ω mesh) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  f_0 + δ • TauCeti.W1p.value ξ_h.1

/-- Evaluation formula for `perturbedBenchmarkData`. -/
@[simp] theorem perturbedBenchmarkData_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (f_0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (δ : ℝ) (ξ_h : lagrangeP1Subspace Ω mesh) :
    perturbedBenchmarkData Ω mesh f_0 δ ξ_h = f_0 + δ • TauCeti.W1p.value ξ_h.1 := by rfl

end NonsmoothAndLpBenchmarks

section ConcreteSimplexMeshes

/-- The open unit interval $\Omega = (0, 1) \subset \mathbb{R}^1$. -/
def unitIntervalOpens : Opens (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x | 0 < x 0 ∧ x 0 < 1}
  is_open' := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    exact (isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)

/-- Underlying set of `unitIntervalOpens`. -/
@[simp] theorem coe_unitIntervalOpens :
    (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) = {x | 0 < x 0 ∧ x 0 < 1} := by rfl

/-- Coordinate characterization of membership in `unitIntervalOpens`. -/
@[simp] theorem mem_unitIntervalOpens_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalOpens ↔ 0 < x 0 ∧ x 0 < 1 := by rfl

/-- The nondegenerate $1$-simplex $[0, 1]$ in `EuclideanSpace ℝ (Fin 1)` with vertices $0$ and
$e_0$. -/
noncomputable def unitIntervalSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 where
  points := ![0, EuclideanSpace.single 0 1]
  independent := by
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 1]
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 2))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hj := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hg
    fin_cases j; simpa [v, finSuccAboveEquiv_apply] using hj

/-- Left endpoint of `unitIntervalSimplex`. -/
@[simp] theorem unitIntervalSimplex_points_zero : unitIntervalSimplex.points 0 = 0 := by rfl

/-- Right endpoint of `unitIntervalSimplex`. -/
@[simp] theorem unitIntervalSimplex_points_one :
    unitIntervalSimplex.points 1 = EuclideanSpace.single 0 1 := by rfl

/-- Single-element simplex mesh $\{[0, 1]\}$ of `unitIntervalOpens`. -/
noncomputable def unitIntervalMesh :
    Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1) := {unitIntervalSimplex}

/-- Membership characterization for `unitIntervalMesh`. -/
@[simp] theorem mem_unitIntervalMesh_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1} :
    T ∈ unitIntervalMesh ↔ T = unitIntervalSimplex := Finset.mem_singleton

private lemma affineCombination_unitIntervalSimplex (x : EuclideanSpace ℝ (Fin 1)) :
    Finset.univ.affineCombination ℝ unitIntervalSimplex.points ![1 - x 0, x 0] = x ∧
      ∑ i : Fin 2, (![1 - x 0, x 0] : Fin 2 → ℝ) i = 1 := by
  have hw : ∑ i : Fin 2, (![1 - x 0, x 0] : Fin 2 → ℝ) i = 1 := by rw [Fin.sum_univ_two]; simp
  refine ⟨?_, hw⟩
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw
    (0 : EuclideanSpace ℝ (Fin 1)), Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two]
  ext i; fin_cases i; simp [unitIntervalSimplex]

/-- Closed interior characterization $[0, 1]$ of `unitIntervalSimplex`. -/
theorem unitIntervalSimplex_closedInterior_eq :
    unitIntervalSimplex.closedInterior = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  ext x; obtain ⟨hx, hw⟩ := affineCombination_unitIntervalSimplex x
  nth_rw 1 [← hx]; rw [Affine.Simplex.affineCombination_mem_closedInterior_iff hw]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_Icc, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h2⟩ ↦ h2, fun ⟨h0, h1⟩ ↦ ⟨⟨by linarith, by linarith⟩, h0, h1⟩⟩

/-- Open interior characterization `unitIntervalSimplex.interior = (0, 1)`. -/
theorem unitIntervalSimplex_interior_eq :
    unitIntervalSimplex.interior = (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext x; obtain ⟨hx, hw⟩ := affineCombination_unitIntervalSimplex x
  nth_rw 1 [← hx]; rw [Affine.Simplex.affineCombination_mem_interior_iff hw]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_Ioo, coe_unitIntervalOpens, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h2⟩ ↦ h2, fun ⟨h0, h1⟩ ↦ ⟨⟨by linarith, by linarith⟩, h0, h1⟩⟩

/-- `unitIntervalMesh` is a conforming simplex mesh of `unitIntervalOpens`. -/
theorem isConformingSimplexMesh_unitIntervalMesh :
    IsConformingSimplexMesh unitIntervalOpens unitIntervalMesh := by
  rw [isConformingSimplexMesh_def]
  refine ⟨⟨unitIntervalSimplex, by simp⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [coe_unitIntervalOpens, Set.mem_ofPred_eq] at hx
    refine Set.mem_iUnion₂.mpr ⟨unitIntervalSimplex, by simp, ?_⟩
    rw [unitIntervalSimplex_closedInterior_eq, Set.mem_ofPred_eq]; exact ⟨hx.1.le, hx.2.le⟩
  · rcases Set.mem_iUnion₂.mp hx with ⟨T, hT, hxT⟩
    rw [mem_unitIntervalMesh_iff] at hT; subst hT; rwa [unitIntervalSimplex_interior_eq] at hxT
  · intro T₁ h₁ T₂ h₂ hne
    rw [mem_unitIntervalMesh_iff] at h₁ h₂; exact False.elim (hne (h₁.trans h₂.symm))
  · intro T₁ h₁ T₂ h₂; rw [mem_unitIntervalMesh_iff] at h₁ h₂; subst h₁; subst h₂
    simp [Affine.Simplex.convexHull_eq_closedInterior]

private lemma simplexDiam_unitIntervalSimplex_le_one : simplexDiam unitIntervalSimplex ≤ 1 := by
  rw [simplexDiam_def]; refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
  rw [unitIntervalSimplex_closedInterior_eq, Set.mem_ofPred_eq] at hx hy
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩

/-- Shape-regularity of `unitIntervalMesh` with chunkiness parameter $\rho = 1/2$. -/
theorem isShapeRegularSimplexMesh_unitIntervalMesh :
    IsShapeRegularSimplexMesh (1 / 2) unitIntervalMesh := by
  rw [isShapeRegularSimplexMesh_def]; refine ⟨by norm_num, fun T hT ↦ ?_⟩
  rw [mem_unitIntervalMesh_iff] at hT; subst hT
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  refine ⟨c, fun y hy ↦ ?_⟩; rw [Metric.mem_ball, dist_eq_norm] at hy
  have hny : ‖y - c‖ < 1 / 2 := hy.trans_le (by linarith [simplexDiam_unitIntervalSimplex_le_one])
  have hc0 : |y 0 - 1 / 2| < 1 / 2 := by
    simpa [c, Real.norm_eq_abs] using (PiLp.norm_apply_le (y - c) 0).trans_lt hny
  rw [abs_lt] at hc0; rw [unitIntervalSimplex_closedInterior_eq, Set.mem_ofPred_eq]
  exact ⟨by linarith, by linarith⟩

/-- Quasi-uniformity of `unitIntervalMesh` with parameter $\tau = 1$. -/
theorem isQuasiUniformSimplexMesh_unitIntervalMesh :
    IsQuasiUniformSimplexMesh 1 unitIntervalMesh := by
  rw [isQuasiUniformSimplexMesh_def]; refine ⟨zero_lt_one, fun T hT ↦ ?_⟩
  rw [mem_unitIntervalMesh_iff] at hT; subst hT; simp [meshSize_def, unitIntervalMesh]

/-- Exact Lebesgue measure $|(0, 1)| = 1$ of `unitIntervalOpens` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem volume_unitIntervalOpens :
    volume (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) = e ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [e]
  rw [hpre, he.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]; norm_num

/-- Finite-measure property of `volume.restrict unitIntervalOpens`. -/
theorem isFiniteMeasure_unitIntervalOpens :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitIntervalOpens]; exact ENNReal.one_lt_top⟩

/-- Typeclass registration of `isFiniteMeasure_unitIntervalOpens`. -/
instance instIsFiniteMeasureUnitIntervalOpens :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_unitIntervalOpens

private lemma affineIndependent_unitTriangle (i₀ : Fin 2) :
    AffineIndependent ℝ (![0, EuclideanSpace.single i₀ 1, WithLp.toLp 2 ![1, 1]] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, EuclideanSpace.single i₀ 1, WithLp.toLp 2 ![1, 1]]
  rw [show (![0, EuclideanSpace.single i₀ 1, WithLp.toLp 2 ![1, 1]] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) = v from rfl,
    affineIndependent_iff_linearIndependent_vsub ℝ v 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
  fin_cases i₀ <;> simp [v, Fin.sum_univ_two, finSuccAboveEquiv_apply] at h0 h1 <;>
    fin_cases j <;> dsimp <;> linarith only [h0, h1]

/-- Lower-right triangle of $(0, 1)^2$ with vertices $(0, 0), (1, 0), (1, 1)$. -/
noncomputable def unitSquareLowerSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![0, EuclideanSpace.single 0 1, WithLp.toLp 2 ![1, 1]], affineIndependent_unitTriangle 0⟩

/-- Upper-left triangle of $(0, 1)^2$ with vertices $(0, 0), (0, 1), (1, 1)$. -/
noncomputable def unitSquareUpperSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨![0, EuclideanSpace.single 1 1, WithLp.toLp 2 ![1, 1]], affineIndependent_unitTriangle 1⟩

private lemma unitSquareLowerSimplex_ne_upper :
    unitSquareLowerSimplex ≠ unitSquareUpperSimplex := fun h ↦ by
  have h1 := congrArg (fun S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 ↦ S.points 1 0) h
  simp [unitSquareLowerSimplex, unitSquareUpperSimplex] at h1

/-- Two-triangle Freudenthal--Kuhn simplex mesh of `unitSquareOpens`. -/
noncomputable def unitSquareMesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :=
  Finset.cons unitSquareLowerSimplex {unitSquareUpperSimplex}
    (Finset.notMem_singleton.mpr unitSquareLowerSimplex_ne_upper)

/-- Membership characterization for `unitSquareMesh`. -/
@[simp] theorem mem_unitSquareMesh_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2} :
    T ∈ unitSquareMesh ↔ T = unitSquareLowerSimplex ∨ T = unitSquareUpperSimplex := by
  simp [unitSquareMesh]

private lemma affineCombination_unitSquareLower (x : EuclideanSpace ℝ (Fin 2)) :
    Finset.univ.affineCombination ℝ unitSquareLowerSimplex.points ![1 - x 0, x 0 - x 1, x 1] = x ∧
      ∑ i : Fin 3, (![1 - x 0, x 0 - x 1, x 1] : Fin 3 → ℝ) i = 1 := by
  have hw : ∑ i : Fin 3, (![1 - x 0, x 0 - x 1, x 1] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]; dsimp; ring
  refine ⟨?_, hw⟩; rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw
    (0 : EuclideanSpace ℝ (Fin 2)), Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  ext i; fin_cases i <;> simp [unitSquareLowerSimplex]

private lemma affineCombination_unitSquareUpper (x : EuclideanSpace ℝ (Fin 2)) :
    Finset.univ.affineCombination ℝ unitSquareUpperSimplex.points ![1 - x 1, x 1 - x 0, x 0] = x ∧
      ∑ i : Fin 3, (![1 - x 1, x 1 - x 0, x 0] : Fin 3 → ℝ) i = 1 := by
  have hw : ∑ i : Fin 3, (![1 - x 1, x 1 - x 0, x 0] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]; dsimp; ring
  refine ⟨?_, hw⟩; rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw
    (0 : EuclideanSpace ℝ (Fin 2)), Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  ext i; fin_cases i <;> simp [unitSquareUpperSimplex]

private lemma triangle_barycentric_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hc : Finset.univ.affineCombination ℝ T.points ![1 - b, b - a, a] = x ∧
      ∑ i : Fin 3, (![1 - b, b - a, a] : Fin 3 → ℝ) i = 1) :
    (x ∈ T.interior ↔ 0 < a ∧ a < b ∧ b < 1) ∧
      (x ∈ T.closedInterior ↔ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1) := by
  obtain ⟨hx, hw⟩ := hc; nth_rw 1 [← hx]; nth_rw 1 [← hx]
  rw [Affine.Simplex.affineCombination_mem_interior_iff hw,
    Affine.Simplex.affineCombination_mem_closedInterior_iff hw]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_Ioo, Set.mem_Icc]
  exact ⟨⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h2.1, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, by linarith⟩⟩,
    ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h2.1, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, by linarith⟩⟩⟩

/-- Open interior characterization $\{x : 0 < x_1 < x_0 < 1\}$ of `unitSquareLowerSimplex`. -/
theorem unitSquareLowerSimplex_interior_eq : unitSquareLowerSimplex.interior =
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1} :=
  Set.ext fun x ↦ (triangle_barycentric_iff (affineCombination_unitSquareLower x)).1

/-- Closed interior characterization $\{x : 0 \le x_1 \le x_0 \le 1\}$ of
`unitSquareLowerSimplex`. -/
theorem unitSquareLowerSimplex_closedInterior_eq : unitSquareLowerSimplex.closedInterior =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} :=
  Set.ext fun x ↦ (triangle_barycentric_iff (affineCombination_unitSquareLower x)).2

/-- Open interior characterization $\{x : 0 < x_0 < x_1 < 1\}$ of `unitSquareUpperSimplex`. -/
theorem unitSquareUpperSimplex_interior_eq : unitSquareUpperSimplex.interior =
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1} :=
  Set.ext fun x ↦ (triangle_barycentric_iff (affineCombination_unitSquareUpper x)).1

/-- Closed interior characterization $\{x : 0 \le x_0 \le x_1 \le 1\}$ of
`unitSquareUpperSimplex`. -/
theorem unitSquareUpperSimplex_closedInterior_eq : unitSquareUpperSimplex.closedInterior =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1} :=
  Set.ext fun x ↦ (triangle_barycentric_iff (affineCombination_unitSquareUpper x)).2

/-- The diagonal interface $\{x \in (0, 1)^2 : x_0 = x_1\}$ has planar Lebesgue measure zero. -/
theorem volume_unitSquareDiagonal_eq_zero :
    volume {x ∈ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) | x 0 = x 1} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap -
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := by rw [htop]; trivial
    simp [S] at hmem
  exact measure_mono_null (fun x hx ↦ by simp [S, hx.2])
    (Measure.addHaar_submodule volume S hS_ne_top)

private lemma lower_inter_upper_closedInterior :
    unitSquareLowerSimplex.closedInterior ∩ unitSquareUpperSimplex.closedInterior =
      convexHull ℝ
        (Set.range unitSquareLowerSimplex.points ∩ Set.range unitSquareUpperSimplex.points) := by
  let p₁₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hverts : Set.range unitSquareLowerSimplex.points ∩
      Set.range unitSquareUpperSimplex.points = {(0 : EuclideanSpace ℝ (Fin 2)), p₁₁} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff,
      or_false, unitSquareLowerSimplex, unitSquareUpperSimplex, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxL, hxU⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hxL with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hxU with h | h | h <;>
          · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1)) h; simp at this
      · exact Or.inr rfl
    · rcases h with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
  rw [hverts, convexHull_pair]; ext x
  rw [Set.mem_inter_iff, unitSquareLowerSimplex_closedInterior_eq,
    unitSquareUpperSimplex_closedInterior_eq, segment_eq_image]
  simp only [smul_zero, zero_add, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨⟨h1, h2, h3⟩, ⟨_, h5, _⟩⟩ ↦ ?_, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
  · have heq : x 1 = x 0 := le_antisymm h2 h5
    exact ⟨x 0, ⟨by linarith, h3⟩, by ext i; fin_cases i <;> simp [p₁₁, heq]⟩
  · subst htx; simp [p₁₁, ht0, ht1]

/-- `unitSquareMesh` is a conforming simplex mesh of `unitSquareOpens`. -/
theorem isConformingSimplexMesh_unitSquareMesh :
    IsConformingSimplexMesh unitSquareOpens unitSquareMesh := by
  rw [isConformingSimplexMesh_def]
  refine ⟨⟨unitSquareLowerSimplex, by simp⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [coe_unitSquareOpens, Set.mem_ofPred_eq] at hx
    rcases le_total (x 1) (x 0) with hle | hge
    · refine Set.mem_iUnion₂.mpr ⟨unitSquareLowerSimplex, by simp, ?_⟩
      rw [unitSquareLowerSimplex_closedInterior_eq, Set.mem_ofPred_eq]
      exact ⟨hx.2.2.1.le, hle, hx.2.1.le⟩
    · refine Set.mem_iUnion₂.mpr ⟨unitSquareUpperSimplex, by simp, ?_⟩
      rw [unitSquareUpperSimplex_closedInterior_eq, Set.mem_ofPred_eq]
      exact ⟨hx.1.le, hge, hx.2.2.2.le⟩
  · rcases Set.mem_iUnion₂.mp hx with ⟨T, hT, hxT⟩
    rw [mem_unitSquareMesh_iff] at hT; rcases hT with rfl | rfl
    · rw [unitSquareLowerSimplex_interior_eq, Set.mem_ofPred_eq] at hxT
      exact ⟨by linarith [hxT.1, hxT.2.1], hxT.2.2, hxT.1, by linarith [hxT.2.1, hxT.2.2]⟩
    · rw [unitSquareUpperSimplex_interior_eq, Set.mem_ofPred_eq] at hxT
      exact ⟨hxT.1, by linarith [hxT.2.1, hxT.2.2], by linarith [hxT.1, hxT.2.1], hxT.2.2⟩
  · intro T₁ h₁ T₂ h₂ hne; rw [mem_unitSquareMesh_iff] at h₁ h₂
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact hne rfl
    · rw [unitSquareLowerSimplex_interior_eq, Set.mem_ofPred_eq] at hx₁
      rw [unitSquareUpperSimplex_interior_eq, Set.mem_ofPred_eq] at hx₂
      linarith [hx₁.2.1, hx₂.2.1]
    · rw [unitSquareUpperSimplex_interior_eq, Set.mem_ofPred_eq] at hx₁
      rw [unitSquareLowerSimplex_interior_eq, Set.mem_ofPred_eq] at hx₂
      linarith [hx₁.2.1, hx₂.2.1]
    · exact hne rfl
  · intro T₁ h₁ T₂ h₂; rw [mem_unitSquareMesh_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · simp [Affine.Simplex.convexHull_eq_closedInterior]
    · exact lower_inter_upper_closedInterior
    · rw [Set.inter_comm, Set.inter_comm (Set.range _), lower_inter_upper_closedInterior]
    · simp [Affine.Simplex.convexHull_eq_closedInterior]

private lemma dist_le_sqrt_two_of_unitCube {x y : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1) (hx1 : 0 ≤ x 1 ∧ x 1 ≤ 1)
    (hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1) (hy1 : 0 ≤ y 1 ∧ y 1 ≤ 1) : dist x y ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have h0 : |x 0 - y 0| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h1 : |x 1 - y 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)])

private lemma simplexDiam_unitSquare_eq {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
    (hT : T ∈ unitSquareMesh) : simplexDiam T = Real.sqrt 2 := by
  have hd02 : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 1]) = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp; norm_num
  have hlo : ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      S.points 0 = 0 → S.points 2 = WithLp.toLp 2 ![1, 1] →
      Real.sqrt 2 ≤ Metric.diam S.closedInterior := fun S h0 h2 ↦ by
    rw [← hd02, ← h0, ← h2]; exact Metric.dist_le_diam_of_mem S.isCompact_closedInterior.isBounded
      (S.point_mem_closedInterior 0) (S.point_mem_closedInterior 2)
  rw [mem_unitSquareMesh_iff] at hT; rw [simplexDiam_def]; rcases hT with rfl | rfl
  · refine le_antisymm (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_)
      (hlo _ rfl rfl)
    rw [unitSquareLowerSimplex_closedInterior_eq, Set.mem_ofPred_eq] at hx hy
    exact dist_le_sqrt_two_of_unitCube ⟨by linarith, hx.2.2⟩ ⟨hx.1, by linarith⟩
      ⟨by linarith, hy.2.2⟩ ⟨hy.1, by linarith⟩
  · refine le_antisymm (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_)
      (hlo _ rfl rfl)
    rw [unitSquareUpperSimplex_closedInterior_eq, Set.mem_ofPred_eq] at hx hy
    exact dist_le_sqrt_two_of_unitCube ⟨hx.1, by linarith⟩ ⟨by linarith, hx.2.2⟩
      ⟨hy.1, by linarith⟩ ⟨by linarith, hy.2.2⟩

private lemma coord_sub_lt_sixth {y c : EuclideanSpace ℝ (Fin 2)}
    (hy : dist y c < 1 / 12 * Real.sqrt 2) (i : Fin 2) : |y i - c i| < 1 / 6 := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
  rw [dist_eq_norm] at hy
  have hny : ‖y - c‖ < 1 / 6 := hy.trans_le (by linarith only [hsqrt2])
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - c) i).trans_lt hny

/-- Shape-regularity of `unitSquareMesh` with chunkiness parameter $\rho = 1/12$. -/
theorem isShapeRegularSimplexMesh_unitSquareMesh :
    IsShapeRegularSimplexMesh (1 / 12) unitSquareMesh := by
  rw [isShapeRegularSimplexMesh_def]; refine ⟨by norm_num, fun T hT ↦ ?_⟩
  have hd := simplexDiam_unitSquare_eq hT; rw [mem_unitSquareMesh_iff] at hT
  rcases hT with rfl | rfl
  · refine ⟨WithLp.toLp 2 ![2 / 3, 1 / 3], fun y hy ↦ ?_⟩; rw [Metric.mem_ball, hd] at hy
    have h0 := abs_lt.mp (coord_sub_lt_sixth hy 0); have h1 := abs_lt.mp (coord_sub_lt_sixth hy 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [unitSquareLowerSimplex_closedInterior_eq, Set.mem_ofPred_eq]
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨WithLp.toLp 2 ![1 / 3, 2 / 3], fun y hy ↦ ?_⟩; rw [Metric.mem_ball, hd] at hy
    have h0 := abs_lt.mp (coord_sub_lt_sixth hy 0); have h1 := abs_lt.mp (coord_sub_lt_sixth hy 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [unitSquareUpperSimplex_closedInterior_eq, Set.mem_ofPred_eq]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Quasi-uniformity of `unitSquareMesh` with parameter $\tau = 1$. -/
theorem isQuasiUniformSimplexMesh_unitSquareMesh :
    IsQuasiUniformSimplexMesh 1 unitSquareMesh := by
  rw [isQuasiUniformSimplexMesh_def]
  have hsz : meshSize unitSquareMesh ≤ Real.sqrt 2 :=
    (meshSize_le_iff ⟨unitSquareLowerSimplex, by simp⟩).mpr fun T hT ↦
      (simplexDiam_unitSquare_eq hT).le
  exact ⟨zero_lt_one, fun T hT ↦ by rw [one_mul, simplexDiam_unitSquare_eq hT]; exact hsz⟩

/-- Finite-measure property of `volume.restrict unitSquareOpens`. -/
theorem isFiniteMeasure_unitSquareOpens :
    IsFiniteMeasure (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by simpa [Measure.restrict_apply_univ] using
    isConformingSimplexMesh_unitSquareMesh.volume_pos_and_lt_top.2⟩

/-- Typeclass registration of `isFiniteMeasure_unitSquareOpens`. -/
instance instIsFiniteMeasureUnitSquareOpens :
    IsFiniteMeasure (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_unitSquareOpens

end ConcreteSimplexMeshes

end Papers.arxiv_2208_01390
