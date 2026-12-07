module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v3), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04587.PcaModels

import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Spatial and Temporal Data Applications for PCA-Based QoI Maps (`arXiv:2212.04587`)

Formalization of the analytical PDE, boundary-spline, and wind-drag models in Section 6 of
Michael Pilosov, Carlos
del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter Estimation with
Maximal Updated Densities* (`arXiv:2212.04587`, `main.tex`),
extending `Papers.arxiv_2212_04587.PcaModels`.

## Main declarations

- **Section 6.1 (`\label{sec:PCA_examples}`, 2D Poisson boundary-value problem)**:
  - `Papers.arxiv_2212_04587.poissonForcing`: Gaussian forcing `10 * exp(‖x - 0.5‖^2 / 0.02)`
    (`\label{eq:pde-equation}`, line 1265).
  - `Papers.arxiv_2212_04587.poissonDomain`, `Papers.arxiv_2212_04587.IsPoissonBVP`, and
    `Papers.arxiv_2212_04587.isPoissonBVP_sub_eq_laplace_zero`: domain `(0, 1)^2`, mixed
    Dirichlet–Neumann BVP, and difference linearity `-Δ(u₁ - u₂) = 0`
    with Neumann boundary jump `g₁ - g₂` on `Γ_L`.
  - `Papers.arxiv_2212_04587.poissonBoundarySpline`: piecewise-linear boundary spline on `[0, 1]`
    interpolating `(0, 0)`, `(1/3, λ₀)`, `(2/3, λ₁)`, `(1, 0)` (lines 1281–1284).
  - `Papers.arxiv_2212_04587.poissonSplineBasis`,
    `Papers.arxiv_2212_04587.poissonBoundarySpline_eq_sum_basis`: hat-spline basis on `[0, 1]`
    and linear combination expansion of `poissonBoundarySpline`.
  - `Papers.arxiv_2212_04587.poissonSplineGramMatrix`,
    `Papers.arxiv_2212_04587.posDef_poissonSplineGramMatrix`,
    `Papers.arxiv_2212_04587.integral_poissonSplineBasis_mul`,
    `Papers.arxiv_2212_04587.integral_sq_poissonBoundarySpline`,
    `Papers.arxiv_2212_04587.poissonSplineL2Err`,
    `Papers.arxiv_2212_04587.existsUnique_bestApprox_poissonBoundarySpline`,
    `Papers.arxiv_2212_04587.existsUnique_bestApprox_poissonTargetBoundary`: positive-definite
    `L^2([0, 1])` Gram matrix, exact `L^2([0, 1])` error functional, and existence/uniqueness of
    the `L^2([0, 1])` best-approximation spline `λ†` (lines 1287–1288).
  - `Papers.arxiv_2212_04587.poissonTargetBoundary`: reference boundary profile
    `(3 * 7^7 / (4 * 5^5)) * x₂^2 * (x₂ - 1)^5` with minimum `-3` at `x₂ = 2/7` (line 1276).
- **Section 6.2 (`\label{sec:adcirc}`, ADCIRC shallow-water and Garratt wind-drag model)**:
  - `Papers.arxiv_2212_04587.garrattWindDrag`: capped linear drag
    `min (1e-3 * (0.75 + lam₁ * u)) lam₂`.
  - `Papers.arxiv_2212_04587.surfaceWindStress`: surface wind stress
    `τ_s = ρ_s * C_d * ‖u‖ * u`, with low- and high-wind regimes.
  - `Papers.arxiv_2212_04587.adcircParamDomain`: parameter box
    `[0.0335, 0.1105] × [0.00125, 0.00375]`.
  - `Papers.arxiv_2212_04587.IsShallowWaterSolution`: depth-averaged Shallow Water Equations
    (SWE) predicate for `(ζ, U)`, with a geostrophic balance witness.
-/

public section

namespace Papers.arxiv_2212_04587

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped NNReal

/-! ### Section 6.1: Spatial Data Example — 2D Poisson Boundary Spline & Forcing -/

section PoissonExample

/-- Forcing function `f(x) = 10 * exp(‖x - 0.5‖^2 / 0.02)` for the 2D Poisson problem
(`\label{eq:pde-equation}`, line 1265). -/
noncomputable def poissonForcing (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * Real.exp (‖x - WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ))‖ ^ 2 / 0.02)

/-- Definitional expansion of `poissonForcing`. -/
theorem poissonForcing_def :
    poissonForcing =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        10 * Real.exp (‖x - WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ))‖ ^ 2 / 0.02) := by
  unfold poissonForcing
  rfl

@[simp, grind =]
theorem poissonForcing_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonForcing x = 10 * Real.exp (‖x - WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ))‖ ^ 2 / 0.02) := by
  unfold poissonForcing
  rfl

/-- Strict positivity of `poissonForcing` everywhere on `ℝ^2`. -/
theorem poissonForcing_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < poissonForcing x := by
  rw [poissonForcing_apply]
  positivity

/-- Lower bound `10 ≤ poissonForcing x` everywhere on `ℝ^2`. -/
theorem poissonForcing_ge_ten (x : EuclideanSpace ℝ (Fin 2)) : 10 ≤ poissonForcing x := by
  rw [poissonForcing_apply]
  have hexp : 1 ≤ Real.exp (‖x - WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ))‖ ^ 2 / 0.02) :=
    Real.one_le_exp (by positivity)
  linarith

/-- Center evaluation `poissonForcing (0.5, 0.5) = 10`. -/
theorem poissonForcing_at_center :
    poissonForcing (WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ))) = 10 := by
  simp

/-- Continuity of `poissonForcing` on `ℝ^2`. -/
@[fun_prop]
theorem continuous_poissonForcing : Continuous poissonForcing := by
  rw [poissonForcing_def]
  fun_prop

/-- Spatial domain `Ω = (0, 1)^2 ⊂ ℝ^2` for `\label{eq:pde-equation}` (line 1264). -/
def poissonDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional expansion of `poissonDomain`. -/
theorem poissonDomain_def :
    poissonDomain =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by
  unfold poissonDomain
  rfl

@[simp, grind =]
theorem mem_poissonDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ poissonDomain ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
  rw [poissonDomain_def, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioo, and_assoc]

/-- Classical PDE predicate for the 2D stationary Poisson BVP (`\label{eq:pde-equation}`,
lines 1255–1265): `u` is twice Fréchet differentiable on `ℝ^2`, `-Δ u = poissonForcing` on
`(0, 1)^2`, `u = 0` on `Γ_T ∪ Γ_B`, `-∂₁ u(0, x₂) = g(x₂)` on `Γ_L`, and
`∂₁ u(1, x₂) = 0` on `Γ_R`. -/
def IsPoissonBVP (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  Differentiable ℝ u ∧
  Differentiable ℝ (fderiv ℝ u) ∧
  (∀ x ∈ poissonDomain,
    -(∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      poissonForcing x) ∧
  (∀ x₁ ∈ Set.Ioo (0 : ℝ) 1,
    u (WithLp.toLp 2 ![x₁, 0]) = 0 ∧ u (WithLp.toLp 2 ![x₁, 1]) = 0) ∧
  (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
    -fderiv ℝ u (WithLp.toLp 2 ![0, x₂]) (EuclideanSpace.single 0 1) = g x₂) ∧
  (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
    fderiv ℝ u (WithLp.toLp 2 ![1, x₂]) (EuclideanSpace.single 0 1) = 0)

/-- Definitional characterization of `IsPoissonBVP`. -/
theorem isPoissonBVP_def (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPoissonBVP g u ↔
      Differentiable ℝ u ∧
      Differentiable ℝ (fderiv ℝ u) ∧
      (∀ x ∈ poissonDomain,
        -(∑ i : Fin 2,
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
          poissonForcing x) ∧
      (∀ x₁ ∈ Set.Ioo (0 : ℝ) 1,
        u (WithLp.toLp 2 ![x₁, 0]) = 0 ∧ u (WithLp.toLp 2 ![x₁, 1]) = 0) ∧
      (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
        -fderiv ℝ u (WithLp.toLp 2 ![0, x₂]) (EuclideanSpace.single 0 1) = g x₂) ∧
      (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
        fderiv ℝ u (WithLp.toLp 2 ![1, x₂]) (EuclideanSpace.single 0 1) = 0) := by
  unfold IsPoissonBVP
  rfl

/-- Difference linearity of the 2D Poisson BVP: if `u₁, u₂` solve `IsPoissonBVP g₁` and
`IsPoissonBVP g₂`, then `u₁ - u₂` solves `-Δ(u₁ - u₂) = 0` on `poissonDomain` with homogeneous
Dirichlet data on `Γ_T ∪ Γ_B`, zero Neumann data on `Γ_R`, and Neumann jump `g₁ - g₂` on
`Γ_L`. -/
theorem isPoissonBVP_sub_eq_laplace_zero {g₁ g₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsPoissonBVP g₁ u₁) (h₂ : IsPoissonBVP g₂ u₂) :
    (∀ x ∈ poissonDomain,
      -(∑ i : Fin 2, fderiv ℝ (fderiv ℝ (u₁ - u₂)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = 0) ∧
    (∀ x₁ ∈ Set.Ioo (0 : ℝ) 1,
      (u₁ - u₂) (WithLp.toLp 2 ![x₁, 0]) = 0 ∧
      (u₁ - u₂) (WithLp.toLp 2 ![x₁, 1]) = 0) ∧
    (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
      -fderiv ℝ (u₁ - u₂) (WithLp.toLp 2 ![0, x₂]) (EuclideanSpace.single 0 1) =
        g₁ x₂ - g₂ x₂) ∧
    (∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
      fderiv ℝ (u₁ - u₂) (WithLp.toLp 2 ![1, x₂]) (EuclideanSpace.single 0 1) = 0) := by
  rw [isPoissonBVP_def] at h₁ h₂
  rcases h₁ with ⟨hu₁, hdu₁, hpde₁, htb₁, hl₁, hr₁⟩
  rcases h₂ with ⟨hu₂, hdu₂, hpde₂, htb₂, hl₂, hr₂⟩
  have hfderiv_sub : ∀ y, fderiv ℝ (u₁ - u₂) y = fderiv ℝ u₁ y - fderiv ℝ u₂ y :=
    fun y ↦ fderiv_sub (hu₁ y) (hu₂ y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hsnd : fderiv ℝ (fderiv ℝ (u₁ - u₂)) x =
        fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x := by
      rw [funext hfderiv_sub]
      exact fderiv_sub (hdu₁ x) (hdu₂ x)
    simp only [hsnd, sub_apply, Finset.sum_sub_distrib, neg_sub]
    linarith [hpde₁ x hx, hpde₂ x hx]
  · intro x₁ hx₁
    obtain ⟨hb₁, ht₁⟩ := htb₁ x₁ hx₁
    obtain ⟨hb₂, ht₂⟩ := htb₂ x₁ hx₁
    simp [Pi.sub_apply, hb₁, hb₂, ht₁, ht₂]
  · intro x₂ hx₂
    rw [hfderiv_sub, sub_apply]
    linarith [hl₁ x₂ hx₂, hl₂ x₂ hx₂]
  · intro x₂ hx₂
    rw [hfderiv_sub, sub_apply, hr₁ x₂ hx₂, hr₂ x₂ hx₂, sub_zero]

/-- Continuous piecewise-linear boundary spline `ĝ(x₂, λ)` on `[0, 1]` passing through `(0, 0)`,
`(1/3, λ₀)`, `(2/3, λ₁)`, and `(1, 0)` (lines 1281–1284). -/
def poissonBoundarySpline (lam : Fin 2 → ℝ) (x₂ : ℝ) : ℝ :=
  lam 0 * max 0 (1 - |3 * x₂ - 1|) + lam 1 * max 0 (1 - |3 * x₂ - 2|)

/-- Definitional expansion of `poissonBoundarySpline`. -/
theorem poissonBoundarySpline_def (lam : Fin 2 → ℝ) :
    poissonBoundarySpline lam =
      fun x₂ : ℝ ↦ lam 0 * max 0 (1 - |3 * x₂ - 1|) + lam 1 * max 0 (1 - |3 * x₂ - 2|) := by
  unfold poissonBoundarySpline
  rfl

@[simp, grind =]
theorem poissonBoundarySpline_apply (lam : Fin 2 → ℝ) (x₂ : ℝ) :
    poissonBoundarySpline lam x₂ =
      lam 0 * max 0 (1 - |3 * x₂ - 1|) + lam 1 * max 0 (1 - |3 * x₂ - 2|) := by
  unfold poissonBoundarySpline
  rfl

/-- Continuity of `poissonBoundarySpline lam`. -/
@[fun_prop]
theorem continuous_poissonBoundarySpline (lam : Fin 2 → ℝ) :
    Continuous (poissonBoundarySpline lam) := by
  rw [poissonBoundarySpline_def]
  fun_prop

/-- Joint continuity of `poissonBoundarySpline` in `(lam, x₂)`. -/
@[fun_prop]
theorem continuous_poissonBoundarySpline_prod :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ poissonBoundarySpline p.1 p.2) := by
  simp only [poissonBoundarySpline_apply]
  fun_prop

/-- Knot values of `poissonBoundarySpline` at `0`, `1/3`, `2/3`, and `1` (lines 1282–1283). -/
theorem poissonBoundarySpline_knots (lam : Fin 2 → ℝ) :
    poissonBoundarySpline lam 0 = 0 ∧
      poissonBoundarySpline lam (1 / 3) = lam 0 ∧
      poissonBoundarySpline lam (2 / 3) = lam 1 ∧
      poissonBoundarySpline lam 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [poissonBoundarySpline_apply]

/-- Linear formula for `poissonBoundarySpline` on `[0, 1/3]`. -/
theorem poissonBoundarySpline_of_mem_Icc_zero_third (lam : Fin 2 → ℝ) {x₂ : ℝ}
    (hx : x₂ ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    poissonBoundarySpline lam x₂ = 3 * lam 0 * x₂ := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  have h1 : |3 * x₂ - 1| = 1 - 3 * x₂ := (abs_of_nonpos (by linarith)).trans (by ring)
  have h2 : |3 * x₂ - 2| = 2 - 3 * x₂ := (abs_of_nonpos (by linarith)).trans (by ring)
  rw [poissonBoundarySpline_apply, h1, h2]
  have hm1 : max (0 : ℝ) (1 - (1 - 3 * x₂)) = 3 * x₂ :=
    (max_eq_right (by linarith)).trans (by ring)
  have hm2 : max (0 : ℝ) (1 - (2 - 3 * x₂)) = 0 := max_eq_left (by linarith)
  rw [hm1, hm2]
  ring

/-- Linear formula for `poissonBoundarySpline` on `[1/3, 2/3]`. -/
theorem poissonBoundarySpline_of_mem_Icc_third_two_thirds (lam : Fin 2 → ℝ) {x₂ : ℝ}
    (hx : x₂ ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3)) :
    poissonBoundarySpline lam x₂ = (2 - 3 * x₂) * lam 0 + (3 * x₂ - 1) * lam 1 := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  have h1 : |3 * x₂ - 1| = 3 * x₂ - 1 := abs_of_nonneg (by linarith)
  have h2 : |3 * x₂ - 2| = 2 - 3 * x₂ := (abs_of_nonpos (by linarith)).trans (by ring)
  rw [poissonBoundarySpline_apply, h1, h2]
  have hm1 : max (0 : ℝ) (1 - (3 * x₂ - 1)) = 2 - 3 * x₂ :=
    (max_eq_right (by linarith)).trans (by ring)
  have hm2 : max (0 : ℝ) (1 - (2 - 3 * x₂)) = 3 * x₂ - 1 :=
    (max_eq_right (by linarith)).trans (by ring)
  rw [hm1, hm2]
  ring

/-- Linear formula for `poissonBoundarySpline` on `[2/3, 1]`. -/
theorem poissonBoundarySpline_of_mem_Icc_two_thirds_one (lam : Fin 2 → ℝ) {x₂ : ℝ}
    (hx : x₂ ∈ Set.Icc ((2 : ℝ) / 3) 1) :
    poissonBoundarySpline lam x₂ = 3 * lam 1 * (1 - x₂) := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  have h1 : |3 * x₂ - 1| = 3 * x₂ - 1 := abs_of_nonneg (by linarith)
  have h2 : |3 * x₂ - 2| = 3 * x₂ - 2 := abs_of_nonneg (by linarith)
  rw [poissonBoundarySpline_apply, h1, h2]
  have hm1 : max (0 : ℝ) (1 - (3 * x₂ - 1)) = 0 := max_eq_left (by linarith)
  have hm2 : max (0 : ℝ) (1 - (3 * x₂ - 2)) = 3 * (1 - x₂) :=
    (max_eq_right (by linarith)).trans (by ring)
  rw [hm1, hm2]
  ring

/-- Vanishing of `poissonBoundarySpline` for `x₂ ≤ 0`. -/
theorem poissonBoundarySpline_eq_zero_of_le_zero (lam : Fin 2 → ℝ) {x₂ : ℝ} (hx : x₂ ≤ 0) :
    poissonBoundarySpline lam x₂ = 0 := by
  have h1 : |3 * x₂ - 1| = 1 - 3 * x₂ := (abs_of_nonpos (by linarith)).trans (by ring)
  have h2 : |3 * x₂ - 2| = 2 - 3 * x₂ := (abs_of_nonpos (by linarith)).trans (by ring)
  rw [poissonBoundarySpline_apply, h1, h2, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Vanishing of `poissonBoundarySpline` for `1 ≤ x₂`. -/
theorem poissonBoundarySpline_eq_zero_of_one_le (lam : Fin 2 → ℝ) {x₂ : ℝ} (hx : 1 ≤ x₂) :
    poissonBoundarySpline lam x₂ = 0 := by
  have h1 : |3 * x₂ - 1| = 3 * x₂ - 1 := abs_of_nonneg (by linarith)
  have h2 : |3 * x₂ - 2| = 3 * x₂ - 2 := abs_of_nonneg (by linarith)
  rw [poissonBoundarySpline_apply, h1, h2, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Range bound `poissonBoundarySpline lam x₂ ∈ [-4, 0]` when `lam 0, lam 1 ∈ [-4, 0]`
and `x₂ ∈ [0, 1]` (lines 1282–1284). -/
theorem poissonBoundarySpline_mem_Icc {lam : Fin 2 → ℝ}
    (h0 : lam 0 ∈ Set.Icc (-4 : ℝ) 0) (h1 : lam 1 ∈ Set.Icc (-4 : ℝ) 0)
    {x₂ : ℝ} (hx : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    poissonBoundarySpline lam x₂ ∈ Set.Icc (-4 : ℝ) 0 := by
  rcases Set.mem_Icc.mp h0 with ⟨h0l, h0u⟩
  rcases Set.mem_Icc.mp h1 with ⟨h1l, h1u⟩
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  rw [Set.mem_Icc]
  rcases le_or_gt x₂ (1 / 3) with h13 | h13
  · rw [poissonBoundarySpline_of_mem_Icc_zero_third lam ⟨hx0, h13⟩]
    constructor <;> nlinarith
  · rcases le_or_gt x₂ (2 / 3) with h23 | h23
    · rw [poissonBoundarySpline_of_mem_Icc_third_two_thirds lam ⟨h13.le, h23⟩]
      constructor <;> nlinarith
    · rw [poissonBoundarySpline_of_mem_Icc_two_thirds_one lam ⟨h23.le, hx1⟩]
      constructor <;> nlinarith

/-- `L^2([0, 1])` Gram matrix `(1/9) * [[2, 1/2], [1/2, 2]]` of the two interior hat-spline basis
functions on `[0, 1]` (lines 1287–1288). -/
noncomputable def poissonSplineGramMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 9 : ℝ) • Matrix.of ![![2, 1 / 2], ![1 / 2, 2]]

/-- Definitional expansion of `poissonSplineGramMatrix`. -/
theorem poissonSplineGramMatrix_def :
    poissonSplineGramMatrix = (1 / 9 : ℝ) • Matrix.of ![![2, 1 / 2], ![1 / 2, 2]] := by
  unfold poissonSplineGramMatrix
  rfl

/-- Positive definiteness of `poissonSplineGramMatrix`, certifying uniqueness of the
`L^2([0, 1])` best-approximation spline `λ†` (lines 1287–1288). -/
theorem posDef_poissonSplineGramMatrix : poissonSplineGramMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [poissonSplineGramMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hquad : star x ⬝ᵥ (poissonSplineGramMatrix *ᵥ x) =
        (1 / 9 : ℝ) * ((x 0 + x 1 / 2) ^ 2 + (x 0) ^ 2 + (7 / 4 : ℝ) * (x 1) ^ 2) := by
      simp only [poissonSplineGramMatrix_def, dotProduct, mulVec, star_trivial,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have h0 : 0 ≤ (x 0 + x 1 / 2) ^ 2 := sq_nonneg _
    rcases eq_or_ne (x 0) 0 with hx0 | hx0
    · have hx1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i
        · exact hx0
        · exact h1
      have hx1_sq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith
    · have hx0_sq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      have hx1_sq : 0 ≤ (x 1) ^ 2 := sq_nonneg _
      nlinarith

/-- Interior hat-spline basis function `φ_i` on `[0, 1]` centered at `1/3` (`i = 0`) and `2/3`
(`i = 1`, lines 1281–1288). -/
def poissonSplineBasis (i : Fin 2) (x₂ : ℝ) : ℝ :=
  if i = 0 then max 0 (1 - |3 * x₂ - 1|) else max 0 (1 - |3 * x₂ - 2|)

/-- Definitional expansion of `poissonSplineBasis`. -/
theorem poissonSplineBasis_def (i : Fin 2) :
    poissonSplineBasis i =
      fun x₂ : ℝ ↦ if i = 0 then max 0 (1 - |3 * x₂ - 1|) else max 0 (1 - |3 * x₂ - 2|) := by
  unfold poissonSplineBasis
  rfl

@[simp, grind =]
theorem poissonSplineBasis_apply (i : Fin 2) (x₂ : ℝ) :
    poissonSplineBasis i x₂ =
      if i = 0 then max 0 (1 - |3 * x₂ - 1|) else max 0 (1 - |3 * x₂ - 2|) := by
  unfold poissonSplineBasis
  rfl

/-- Continuity of `poissonSplineBasis i`. -/
@[fun_prop]
theorem continuous_poissonSplineBasis (i : Fin 2) : Continuous (poissonSplineBasis i) := by
  rw [poissonSplineBasis_def]
  split_ifs <;> fun_prop

/-- Expansion of `poissonBoundarySpline lam` as a linear combination of `poissonSplineBasis`. -/
theorem poissonBoundarySpline_eq_sum_basis (lam : Fin 2 → ℝ) (x₂ : ℝ) :
    poissonBoundarySpline lam x₂ = ∑ i : Fin 2, lam i * poissonSplineBasis i x₂ := by
  simp [poissonBoundarySpline_apply, poissonSplineBasis_apply, Fin.sum_univ_two]

private lemma poissonSplineBasis_zero_eq_spline (x₂ : ℝ) :
    poissonSplineBasis 0 x₂ = poissonBoundarySpline ![1, 0] x₂ := by
  simp [poissonBoundarySpline_apply, poissonSplineBasis_apply]

private lemma poissonSplineBasis_one_eq_spline (x₂ : ℝ) :
    poissonSplineBasis 1 x₂ = poissonBoundarySpline ![0, 1] x₂ := by
  simp [poissonBoundarySpline_apply, poissonSplineBasis_apply]

private lemma intervalIntegral_zero_one_split {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in (0 : ℝ)..1, f x =
      (∫ x in (0 : ℝ)..(1 / 3), f x) +
        (∫ x in ((1 : ℝ) / 3)..(2 / 3), f x) +
        (∫ x in ((2 : ℝ) / 3)..1, f x) := by
  have h01 : ∫ x in (0 : ℝ)..(2 / 3), f x =
      (∫ x in (0 : ℝ)..(1 / 3), f x) + ∫ x in ((1 : ℝ) / 3)..(2 / 3), f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (1 / 3)) (hf.intervalIntegrable (1 / 3) (2 / 3))).symm
  have h02 : ∫ x in (0 : ℝ)..1, f x =
      (∫ x in (0 : ℝ)..(2 / 3), f x) + ∫ x in ((2 : ℝ) / 3)..1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (2 / 3)) (hf.intervalIntegrable (2 / 3) 1)).symm
  linarith

private lemma intervalIntegral_eq_of_eqOn_quad {f : ℝ → ℝ} {a b c₂ c₁ c₀ : ℝ} (hab : a ≤ b)
    (heq : ∀ x ∈ Set.Icc a b, f x = c₂ * x ^ 2 + c₁ * x + c₀) :
    ∫ x in a..b, f x =
      ((c₂ / 3) * b ^ 3 + (c₁ / 2) * b ^ 2 + c₀ * b) -
        ((c₂ / 3) * a ^ 3 + (c₁ / 2) * a ^ 2 + c₀ * a) := by
  have hcongr : ∫ x in a..b, f x = ∫ x in a..b, (fun x : ℝ ↦ c₂ * x ^ 2 + c₁ * x + c₀) x :=
    intervalIntegral.integral_congr fun x hx ↦ heq x (Set.uIcc_of_le hab ▸ hx)
  let P : ℝ → ℝ := fun x ↦ (c₂ / 3) * x ^ 3 + (c₁ / 2) * x ^ 2 + c₀ * x
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt P (c₂ * x ^ 2 + c₁ * x + c₀) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (c₂ / 3) * t ^ 3) ((c₂ / 3) * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul (c₂ / 3)
    have h2 : HasDerivAt (fun t : ℝ ↦ (c₁ / 2) * t ^ 2) ((c₁ / 2) * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (c₁ / 2)
    have h3 : HasDerivAt (fun t : ℝ ↦ c₀ * t) (c₀ * 1) x :=
      (hasDerivAt_id x).const_mul c₀
    convert (h1.add h2).add h3 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2 + c₁ * x + c₀) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Exact `L^2([0, 1])` inner products of the hat-spline basis functions equal the entries of
`poissonSplineGramMatrix` (lines 1287–1288). -/
theorem integral_poissonSplineBasis_mul (i j : Fin 2) :
    ∫ x₂ in (0 : ℝ)..1, poissonSplineBasis i x₂ * poissonSplineBasis j x₂ =
      poissonSplineGramMatrix i j := by
  have h0_1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), poissonSplineBasis 0 x = 3 * x := by
    intro x hx
    rw [poissonSplineBasis_zero_eq_spline, poissonBoundarySpline_of_mem_Icc_zero_third _ hx]
    simp
  have h0_2 : ∀ x ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3), poissonSplineBasis 0 x = 2 - 3 * x := by
    intro x hx
    rw [poissonSplineBasis_zero_eq_spline,
      poissonBoundarySpline_of_mem_Icc_third_two_thirds _ hx]
    simp
  have h0_3 : ∀ x ∈ Set.Icc ((2 : ℝ) / 3) 1, poissonSplineBasis 0 x = 0 := by
    intro x hx
    rw [poissonSplineBasis_zero_eq_spline, poissonBoundarySpline_of_mem_Icc_two_thirds_one _ hx]
    simp
  have h1_1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), poissonSplineBasis 1 x = 0 := by
    intro x hx
    rw [poissonSplineBasis_one_eq_spline, poissonBoundarySpline_of_mem_Icc_zero_third _ hx]
    simp
  have h1_2 : ∀ x ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3), poissonSplineBasis 1 x = 3 * x - 1 := by
    intro x hx
    rw [poissonSplineBasis_one_eq_spline,
      poissonBoundarySpline_of_mem_Icc_third_two_thirds _ hx]
    simp
  have h1_3 : ∀ x ∈ Set.Icc ((2 : ℝ) / 3) 1, poissonSplineBasis 1 x = 3 * (1 - x) := by
    intro x hx
    rw [poissonSplineBasis_one_eq_spline, poissonBoundarySpline_of_mem_Icc_two_thirds_one _ hx]
    simp
  have hint00 : ∫ x₂ in (0 : ℝ)..1, poissonSplineBasis 0 x₂ * poissonSplineBasis 0 x₂ = 2 / 9 := by
    rw [intervalIntegral_zero_one_split (by fun_prop)]
    have i1 : ∫ x in (0 : ℝ)..(1 / 3), poissonSplineBasis 0 x * poissonSplineBasis 0 x = 1 / 9 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 9) (c₁ := 0) (c₀ := 0) (by norm_num)
        fun x hx ↦ by rw [h0_1 x hx]; ring]
      norm_num
    have i2 : ∫ x in ((1 : ℝ) / 3)..(2 / 3),
        poissonSplineBasis 0 x * poissonSplineBasis 0 x = 1 / 9 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 9) (c₁ := -12) (c₀ := 4) (by norm_num)
        fun x hx ↦ by rw [h0_2 x hx]; ring]
      norm_num
    have i3 : ∫ x in ((2 : ℝ) / 3)..1, poissonSplineBasis 0 x * poissonSplineBasis 0 x = 0 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 0) (c₁ := 0) (c₀ := 0) (by norm_num)
        fun x hx ↦ by rw [h0_3 x hx]; ring]
      norm_num
    rw [i1, i2, i3]
    norm_num
  have hint01 : ∫ x₂ in (0 : ℝ)..1, poissonSplineBasis 0 x₂ * poissonSplineBasis 1 x₂ = 1 / 18 := by
    rw [intervalIntegral_zero_one_split (by fun_prop)]
    have i1 : ∫ x in (0 : ℝ)..(1 / 3), poissonSplineBasis 0 x * poissonSplineBasis 1 x = 0 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 0) (c₁ := 0) (c₀ := 0) (by norm_num)
        fun x hx ↦ by rw [h0_1 x hx, h1_1 x hx]; ring]
      norm_num
    have i2 : ∫ x in ((1 : ℝ) / 3)..(2 / 3),
        poissonSplineBasis 0 x * poissonSplineBasis 1 x = 1 / 18 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := -9) (c₁ := 9) (c₀ := -2) (by norm_num)
        fun x hx ↦ by rw [h0_2 x hx, h1_2 x hx]; ring]
      norm_num
    have i3 : ∫ x in ((2 : ℝ) / 3)..1, poissonSplineBasis 0 x * poissonSplineBasis 1 x = 0 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 0) (c₁ := 0) (c₀ := 0) (by norm_num)
        fun x hx ↦ by rw [h0_3 x hx, h1_3 x hx]; ring]
      norm_num
    rw [i1, i2, i3]
    norm_num
  have hint11 : ∫ x₂ in (0 : ℝ)..1, poissonSplineBasis 1 x₂ * poissonSplineBasis 1 x₂ = 2 / 9 := by
    rw [intervalIntegral_zero_one_split (by fun_prop)]
    have i1 : ∫ x in (0 : ℝ)..(1 / 3), poissonSplineBasis 1 x * poissonSplineBasis 1 x = 0 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 0) (c₁ := 0) (c₀ := 0) (by norm_num)
        fun x hx ↦ by rw [h1_1 x hx]; ring]
      norm_num
    have i2 : ∫ x in ((1 : ℝ) / 3)..(2 / 3),
        poissonSplineBasis 1 x * poissonSplineBasis 1 x = 1 / 9 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 9) (c₁ := -6) (c₀ := 1) (by norm_num)
        fun x hx ↦ by rw [h1_2 x hx]; ring]
      norm_num
    have i3 : ∫ x in ((2 : ℝ) / 3)..1,
        poissonSplineBasis 1 x * poissonSplineBasis 1 x = 1 / 9 := by
      rw [intervalIntegral_eq_of_eqOn_quad (c₂ := 9) (c₁ := -18) (c₀ := 9) (by norm_num)
        fun x hx ↦ by rw [h1_3 x hx]; ring]
      norm_num
    rw [i1, i2, i3]
    norm_num
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [hint00]
    simp [poissonSplineGramMatrix_def]
    norm_num
  · rw [hint01]
    simp [poissonSplineGramMatrix_def]
    norm_num
  · simp_rw [mul_comm (poissonSplineBasis 1 _) (poissonSplineBasis 0 _)]
    rw [hint01]
    simp [poissonSplineGramMatrix_def]
    norm_num
  · rw [hint11]
    simp [poissonSplineGramMatrix_def]
    norm_num

/-- Exact `L^2([0, 1])` squared norm of `poissonBoundarySpline lam` as the quadratic form
`lam ⬝ᵥ (poissonSplineGramMatrix *ᵥ lam)` (lines 1287–1288). -/
theorem integral_sq_poissonBoundarySpline (lam : Fin 2 → ℝ) :
    ∫ x₂ in (0 : ℝ)..1, poissonBoundarySpline lam x₂ ^ 2 =
      lam ⬝ᵥ (poissonSplineGramMatrix *ᵥ lam) := by
  have hsq : ∀ x₂ : ℝ, poissonBoundarySpline lam x₂ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, (lam i * lam j) *
        (poissonSplineBasis i x₂ * poissonSplineBasis j x₂) := by
    intro x₂
    rw [sq, poissonBoundarySpline_eq_sum_basis, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  have hinner : ∀ i : Fin 2,
      (∫ x₂ in (0 : ℝ)..1, ∑ j : Fin 2, (lam i * lam j) *
        (poissonSplineBasis i x₂ * poissonSplineBasis j x₂)) =
      ∑ j : Fin 2, (lam i * lam j) * poissonSplineGramMatrix i j := by
    intro i
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_poissonSplineBasis_mul]
  simp_rw [hinner]
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Squared `L^2([0, 1])` approximation error `∫ x₂ in (0)..1, (ĝ(x₂, λ) - g(x₂))^2` between
`poissonBoundarySpline lam` and a boundary profile `g` (lines 1287–1288). -/
noncomputable def poissonSplineL2Err (g : ℝ → ℝ) (lam : Fin 2 → ℝ) : ℝ :=
  ∫ x₂ in (0 : ℝ)..1, (poissonBoundarySpline lam x₂ - g x₂) ^ 2

/-- Definitional expansion of `poissonSplineL2Err`. -/
theorem poissonSplineL2Err_def (g : ℝ → ℝ) :
    poissonSplineL2Err g =
      fun lam : Fin 2 → ℝ ↦ ∫ x₂ in (0 : ℝ)..1, (poissonBoundarySpline lam x₂ - g x₂) ^ 2 := by
  unfold poissonSplineL2Err
  rfl

@[simp, grind =]
theorem poissonSplineL2Err_apply (g : ℝ → ℝ) (lam : Fin 2 → ℝ) :
    poissonSplineL2Err g lam =
      ∫ x₂ in (0 : ℝ)..1, (poissonBoundarySpline lam x₂ - g x₂) ^ 2 := by
  unfold poissonSplineL2Err
  rfl

private lemma poissonBoundarySpline_sub (lam μ : Fin 2 → ℝ) (x₂ : ℝ) :
    poissonBoundarySpline lam x₂ - poissonBoundarySpline μ x₂ =
      poissonBoundarySpline (lam - μ) x₂ := by
  simp only [poissonBoundarySpline_apply, Pi.sub_apply]
  ring

private lemma poissonSplineGramMatrix_mulVec_nonsing_inv (b : Fin 2 → ℝ) :
    poissonSplineGramMatrix *ᵥ (poissonSplineGramMatrix⁻¹ *ᵥ b) = b := by
  have hdet : IsUnit poissonSplineGramMatrix.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_poissonSplineGramMatrix.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma integral_poissonBoundarySpline_mul_sub {g : ℝ → ℝ} (hg : Continuous g)
    (μ lam_dag : Fin 2 → ℝ) :
    ∫ x₂ in (0 : ℝ)..1,
      poissonBoundarySpline μ x₂ * (poissonBoundarySpline lam_dag x₂ - g x₂) =
      μ ⬝ᵥ (poissonSplineGramMatrix *ᵥ lam_dag -
        fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂) := by
  have hsub : ∀ x₂ : ℝ,
      poissonBoundarySpline μ x₂ * (poissonBoundarySpline lam_dag x₂ - g x₂) =
        poissonBoundarySpline μ x₂ * poissonBoundarySpline lam_dag x₂ -
          poissonBoundarySpline μ x₂ * g x₂ := fun x₂ ↦ by ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hmul : ∀ x₂ : ℝ,
      poissonBoundarySpline μ x₂ * poissonBoundarySpline lam_dag x₂ =
        ∑ i : Fin 2, ∑ j : Fin 2, (μ i * lam_dag j) *
          (poissonSplineBasis i x₂ * poissonSplineBasis j x₂) := by
    intro x₂
    rw [poissonBoundarySpline_eq_sum_basis μ, poissonBoundarySpline_eq_sum_basis lam_dag,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 :
      (∫ x₂ in (0 : ℝ)..1, poissonBoundarySpline μ x₂ * poissonBoundarySpline lam_dag x₂) =
        μ ⬝ᵥ (poissonSplineGramMatrix *ᵥ lam_dag) := by
    simp_rw [hmul]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hinner : ∀ i : Fin 2,
        (∫ x₂ in (0 : ℝ)..1, ∑ j : Fin 2, (μ i * lam_dag j) *
          (poissonSplineBasis i x₂ * poissonSplineBasis j x₂)) =
        ∑ j : Fin 2, (μ i * lam_dag j) * poissonSplineGramMatrix i j := by
      intro i
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_poissonSplineBasis_mul]
    simp_rw [hinner]
    simp only [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hg_mul : ∀ x₂ : ℝ,
      poissonBoundarySpline μ x₂ * g x₂ =
        ∑ i : Fin 2, μ i * (g x₂ * poissonSplineBasis i x₂) := by
    intro x₂
    rw [poissonBoundarySpline_eq_sum_basis, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 :
      (∫ x₂ in (0 : ℝ)..1, poissonBoundarySpline μ x₂ * g x₂) =
        μ ⬝ᵥ (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂) := by
    simp_rw [hg_mul]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hterm : ∀ i : Fin 2,
        (∫ x₂ in (0 : ℝ)..1, μ i * (g x₂ * poissonSplineBasis i x₂)) =
          μ i * (∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂) :=
      fun i ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [hterm]
    rfl
  rw [h1, h2, dotProduct_sub]

/-- Pythagorean decomposition of `poissonSplineL2Err g lam` around the normal-equation solution
`lam_dag = G⁻¹ (∫ g φ_i)` for any continuous `g : ℝ → ℝ` (lines 1287–1288). -/
theorem poissonSplineL2Err_eq_bestApprox_add {g : ℝ → ℝ} (hg : Continuous g)
    (lam : Fin 2 → ℝ) :
    let lam_dag : Fin 2 → ℝ :=
      poissonSplineGramMatrix⁻¹ *ᵥ (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂)
    poissonSplineL2Err g lam =
      poissonSplineL2Err g lam_dag +
        (lam - lam_dag) ⬝ᵥ (poissonSplineGramMatrix *ᵥ (lam - lam_dag)) := by
  intro lam_dag
  have hexp : ∀ x₂ : ℝ,
      (poissonBoundarySpline lam x₂ - g x₂) ^ 2 =
        poissonBoundarySpline (lam - lam_dag) x₂ ^ 2 +
          2 * (poissonBoundarySpline (lam - lam_dag) x₂ *
            (poissonBoundarySpline lam_dag x₂ - g x₂)) +
          (poissonBoundarySpline lam_dag x₂ - g x₂) ^ 2 := by
    intro x₂
    rw [← poissonBoundarySpline_sub]
    ring
  rw [poissonSplineL2Err_apply]
  simp_rw [hexp]
  have hint1 : IntervalIntegrable
      (fun x₂ : ℝ ↦ poissonBoundarySpline (lam - lam_dag) x₂ ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable
      (fun x₂ : ℝ ↦ 2 * (poissonBoundarySpline (lam - lam_dag) x₂ *
        (poissonBoundarySpline lam_dag x₂ - g x₂))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint3 : IntervalIntegrable
      (fun x₂ : ℝ ↦ (poissonBoundarySpline lam_dag x₂ - g x₂) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul,
    integral_sq_poissonBoundarySpline (lam - lam_dag),
    integral_poissonBoundarySpline_mul_sub hg (lam - lam_dag) lam_dag,
    ← poissonSplineL2Err_apply g lam_dag]
  have hnormal :
      poissonSplineGramMatrix *ᵥ lam_dag -
        (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂) = 0 := by
    dsimp [lam_dag]
    rw [poissonSplineGramMatrix_mulVec_nonsing_inv, sub_self]
  rw [hnormal, dotProduct_zero, mul_zero, add_zero, add_comm]

/-- Optimality of the normal-equation spline parameter vector
`λ† = G⁻¹ (∫ g φ_i)` for `poissonSplineL2Err g` (lines 1287–1288). -/
theorem poissonSplineL2Err_bestApprox_le {g : ℝ → ℝ} (hg : Continuous g)
    (lam : Fin 2 → ℝ) :
    poissonSplineL2Err g
      (poissonSplineGramMatrix⁻¹ *ᵥ
        (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂)) ≤
      poissonSplineL2Err g lam := by
  set lam_dag : Fin 2 → ℝ :=
    poissonSplineGramMatrix⁻¹ *ᵥ (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂)
  have hquad : 0 ≤ (lam - lam_dag) ⬝ᵥ (poissonSplineGramMatrix *ᵥ (lam - lam_dag)) := by
    simpa only [star_trivial] using
      posDef_poissonSplineGramMatrix.posSemidef.dotProduct_mulVec_nonneg (lam - lam_dag)
  linarith [poissonSplineL2Err_eq_bestApprox_add hg lam]

/-- Uniqueness characterization of any `L^2([0, 1])` best-approximation spline parameter vector
`λ†` by the normal equations `λ† = G⁻¹ (∫ g φ_i)` (lines 1287–1288). -/
theorem eq_bestApprox_poissonBoundarySpline_of_isMin {g : ℝ → ℝ} (hg : Continuous g)
    {lam_dag : Fin 2 → ℝ}
    (hmin : ∀ lam : Fin 2 → ℝ, poissonSplineL2Err g lam_dag ≤ poissonSplineL2Err g lam) :
    lam_dag =
      poissonSplineGramMatrix⁻¹ *ᵥ
        (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂) := by
  set lam_star : Fin 2 → ℝ :=
    poissonSplineGramMatrix⁻¹ *ᵥ (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂)
  have hle : poissonSplineL2Err g lam_dag ≤ poissonSplineL2Err g lam_star := hmin lam_star
  have heq := poissonSplineL2Err_eq_bestApprox_add hg lam_dag
  have hnonpos :
      (lam_dag - lam_star) ⬝ᵥ (poissonSplineGramMatrix *ᵥ (lam_dag - lam_star)) ≤ 0 := by
    linarith
  by_contra hne
  have hpos :
      0 < (lam_dag - lam_star) ⬝ᵥ (poissonSplineGramMatrix *ᵥ (lam_dag - lam_star)) := by
    simpa only [star_trivial] using
      posDef_poissonSplineGramMatrix.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Existence and uniqueness of the `L^2([0, 1])` best-approximation spline `λ†` for any
continuous boundary profile `g : ℝ → ℝ`, given explicitly by
`poissonSplineGramMatrix⁻¹ *ᵥ (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂)`
(lines 1287–1288). -/
theorem existsUnique_bestApprox_poissonBoundarySpline {g : ℝ → ℝ} (hg : Continuous g) :
    ∃! lam_dag : Fin 2 → ℝ,
      ∀ lam : Fin 2 → ℝ, poissonSplineL2Err g lam_dag ≤ poissonSplineL2Err g lam :=
  ⟨poissonSplineGramMatrix⁻¹ *ᵥ (fun i ↦ ∫ x₂ in (0 : ℝ)..1, g x₂ * poissonSplineBasis i x₂),
    poissonSplineL2Err_bestApprox_le hg,
    fun _ hmin ↦ eq_bestApprox_poissonBoundarySpline_of_isMin hg hmin⟩

/-- Reference boundary profile `g(x₂) = (3 * 7^7 / (4 * 5^5)) * x₂^2 * (x₂ - 1)^5` (line 1276). -/
noncomputable def poissonTargetBoundary (x₂ : ℝ) : ℝ :=
  (3 * 7 ^ 7 / (4 * 5 ^ 5 : ℝ)) * x₂ ^ 2 * (x₂ - 1) ^ 5

/-- Definitional expansion of `poissonTargetBoundary`. -/
theorem poissonTargetBoundary_def :
    poissonTargetBoundary =
      fun x₂ : ℝ ↦ (3 * 7 ^ 7 / (4 * 5 ^ 5 : ℝ)) * x₂ ^ 2 * (x₂ - 1) ^ 5 := by
  unfold poissonTargetBoundary
  rfl

@[simp, grind =]
theorem poissonTargetBoundary_apply (x₂ : ℝ) :
    poissonTargetBoundary x₂ = (3 * 7 ^ 7 / (4 * 5 ^ 5 : ℝ)) * x₂ ^ 2 * (x₂ - 1) ^ 5 := by
  unfold poissonTargetBoundary
  rfl

/-- Continuity of `poissonTargetBoundary`. -/
@[fun_prop]
theorem continuous_poissonTargetBoundary : Continuous poissonTargetBoundary := by
  rw [poissonTargetBoundary_def]
  fun_prop

/-- Exact minimum value `poissonTargetBoundary (2 / 7) = -3` (line 1276). -/
theorem poissonTargetBoundary_at_two_sevenths : poissonTargetBoundary (2 / 7) = -3 := by
  rw [poissonTargetBoundary_apply]
  norm_num

/-- Nonpositivity of `poissonTargetBoundary` on `[0, 1]`. -/
theorem poissonTargetBoundary_nonpos_of_mem_Icc {x₂ : ℝ} (hx : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    poissonTargetBoundary x₂ ≤ 0 := by
  rw [Set.mem_Icc] at hx
  rw [poissonTargetBoundary_apply]
  have h1 : 0 ≤ (3 * 7 ^ 7 / (4 * 5 ^ 5 : ℝ)) * x₂ ^ 2 := by positivity
  have h2 : (x₂ - 1) ^ 5 ≤ 0 := Odd.pow_nonpos (by decide : Odd 5) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- Global lower bound `-3 ≤ poissonTargetBoundary x₂` on `[0, 1]` (line 1276). -/
theorem poissonTargetBoundary_ge_neg_three :
    ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, -3 ≤ poissonTargetBoundary x₂ := by
  let c : ℝ := 3 * 7 ^ 7 / (4 * 5 ^ 5 : ℝ)
  have hc : 0 ≤ c := by positivity
  have hderiv : ∀ x : ℝ,
      HasDerivAt poissonTargetBoundary (c * x * (x - 1) ^ 4 * (7 * x - 2)) x := by
    intro x
    have hf1 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul c
    have hf2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 5) (5 * (x - 1) ^ 4 * 1) x :=
      ((hasDerivAt_id x).sub_const 1).pow 5
    have hmul := hf1.mul hf2
    have hfun : ((fun t : ℝ ↦ c * t ^ 2) * (fun t : ℝ ↦ (t - 1) ^ 5)) =
        poissonTargetBoundary := by
      funext t
      rw [poissonTargetBoundary_apply]
      rfl
    rw [hfun] at hmul
    convert hmul using 1
    ring
  have hmin : IsMinOn poissonTargetBoundary (Set.Icc (0 : ℝ) 1) (2 / 7) := by
    refine isMinOn_Icc_of_deriv continuous_poissonTargetBoundary.continuousAt
      continuous_poissonTargetBoundary.continuousAt continuous_poissonTargetBoundary.continuousAt
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_ ?_
    · intro x hx
      rw [Set.mem_Ioo] at hx
      rw [(hderiv x).deriv]
      have hpow : 0 ≤ (x - 1) ^ 4 := by positivity
      have hcx : 0 ≤ c * x := mul_nonneg hc hx.1.le
      have hlin : 7 * x - 2 ≤ 0 := by linarith [hx.2]
      nlinarith [mul_nonneg hcx hpow]
    · intro x hx
      rw [Set.mem_Ioo] at hx
      rw [(hderiv x).deriv]
      have hpow : 0 ≤ (x - 1) ^ 4 := by positivity
      have hcx : 0 ≤ c * x := mul_nonneg hc (by linarith [hx.1])
      have hlin : 0 ≤ 7 * x - 2 := by linarith [hx.1]
      nlinarith [mul_nonneg hcx hpow]
  intro x₂ hx₂
  rw [← poissonTargetBoundary_at_two_sevenths]
  exact hmin hx₂

/-- Range containment `poissonTargetBoundary x₂ ∈ [-4, 0]` on `[0, 1]` (line 1282). -/
theorem poissonTargetBoundary_mem_Icc {x₂ : ℝ} (hx : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    poissonTargetBoundary x₂ ∈ Set.Icc (-4 : ℝ) 0 := by
  refine ⟨?_, poissonTargetBoundary_nonpos_of_mem_Icc hx⟩
  linarith [poissonTargetBoundary_ge_neg_three x₂ hx]

/-- Existence and uniqueness of the `L^2([0, 1])` best-approximation spline `λ†` for
`poissonTargetBoundary` (lines 1287–1288). -/
theorem existsUnique_bestApprox_poissonTargetBoundary :
    ∃! lam_dag : Fin 2 → ℝ,
      ∀ lam : Fin 2 → ℝ,
        poissonSplineL2Err poissonTargetBoundary lam_dag ≤
          poissonSplineL2Err poissonTargetBoundary lam :=
  existsUnique_bestApprox_poissonBoundarySpline continuous_poissonTargetBoundary

end PoissonExample

/-! ### Section 6.2: Temporal Data Example — ADCIRC Shallow Water & Garratt Wind Drag -/

section AdcircExample

/-- Generalized Garratt wind drag formula `C_d = min (1e-3 * (0.75 + lam₁ * u)) lam₂`. -/
def garrattWindDrag (lam₁ lam₂ u : ℝ) : ℝ :=
  min (1e-3 * (0.75 + lam₁ * u)) lam₂

/-- Definitional expansion of `garrattWindDrag`. -/
theorem garrattWindDrag_def (lam₁ lam₂ : ℝ) :
    garrattWindDrag lam₁ lam₂ = fun u : ℝ ↦ min (1e-3 * (0.75 + lam₁ * u)) lam₂ := by
  unfold garrattWindDrag
  rfl

@[simp, grind =]
theorem garrattWindDrag_apply (lam₁ lam₂ u : ℝ) :
    garrattWindDrag lam₁ lam₂ u = min (1e-3 * (0.75 + lam₁ * u)) lam₂ := by
  unfold garrattWindDrag
  rfl

/-- Continuity of `garrattWindDrag lam₁ lam₂` with respect to wind speed `u`. -/
@[fun_prop]
theorem continuous_garrattWindDrag (lam₁ lam₂ : ℝ) : Continuous (garrattWindDrag lam₁ lam₂) := by
  rw [garrattWindDrag_def]
  fun_prop

/-- Joint continuity of `garrattWindDrag` in `(lam₁, lam₂, u)`. -/
@[fun_prop]
theorem continuous_garrattWindDrag_prod :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ garrattWindDrag p.1 p.2.1 p.2.2) := by
  simp only [garrattWindDrag_apply]
  fun_prop

/-- Low-wind regime for `garrattWindDrag` (line 1419). -/
theorem garrattWindDrag_low_wind {lam₁ lam₂ u : ℝ} (hlam₁ : 0 < lam₁)
    (hu : u ≤ (1000 * lam₂ - 0.75) / lam₁) :
    garrattWindDrag lam₁ lam₂ u = 1e-3 * (0.75 + lam₁ * u) := by
  rw [garrattWindDrag_apply]
  refine min_eq_left ?_
  have hmul : lam₁ * u ≤ 1000 * lam₂ - 0.75 := (le_div_iff₀' hlam₁).mp hu
  linarith

/-- High-wind regime for `garrattWindDrag` (line 1422). -/
theorem garrattWindDrag_high_wind {lam₁ lam₂ u : ℝ} (hlam₁ : 0 < lam₁)
    (hu : (1000 * lam₂ - 0.75) / lam₁ ≤ u) :
    garrattWindDrag lam₁ lam₂ u = lam₂ := by
  rw [garrattWindDrag_apply]
  refine min_eq_right ?_
  have hmul : 1000 * lam₂ - 0.75 ≤ lam₁ * u := (div_le_iff₀' hlam₁).mp hu
  linarith

/-- Surface wind stress `τ_s = ρ_s * C_d(λ₁, λ₂, ‖u‖) * ‖u‖ * u`. -/
noncomputable def surfaceWindStress (ρ_s lam₁ lam₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (ρ_s * garrattWindDrag lam₁ lam₂ ‖u‖ * ‖u‖) • u

/-- Definitional expansion of `surfaceWindStress`. -/
theorem surfaceWindStress_def (ρ_s lam₁ lam₂ : ℝ) :
    surfaceWindStress ρ_s lam₁ lam₂ =
      fun u : EuclideanSpace ℝ (Fin 2) ↦ (ρ_s * garrattWindDrag lam₁ lam₂ ‖u‖ * ‖u‖) • u := by
  unfold surfaceWindStress
  rfl

@[simp, grind =]
theorem surfaceWindStress_apply (ρ_s lam₁ lam₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    surfaceWindStress ρ_s lam₁ lam₂ u =
      (ρ_s * garrattWindDrag lam₁ lam₂ ‖u‖ * ‖u‖) • u := by
  unfold surfaceWindStress
  rfl

/-- Continuity of `surfaceWindStress ρ_s lam₁ lam₂` with respect to wind velocity `u`. -/
@[fun_prop]
theorem continuous_surfaceWindStress (ρ_s lam₁ lam₂ : ℝ) :
    Continuous (surfaceWindStress ρ_s lam₁ lam₂) := by
  rw [surfaceWindStress_def]
  fun_prop

/-- Low-wind regime for `surfaceWindStress` (line 1419). -/
theorem surfaceWindStress_low_wind (ρ_s : ℝ) {lam₁ lam₂ : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hlam₁ : 0 < lam₁) (hu : ‖u‖ ≤ (1000 * lam₂ - 0.75) / lam₁) :
    surfaceWindStress ρ_s lam₁ lam₂ u =
      (ρ_s * (1e-3 * (0.75 + lam₁ * ‖u‖)) * ‖u‖) • u := by
  rw [surfaceWindStress_apply, garrattWindDrag_low_wind hlam₁ hu]

/-- High-wind regime for `surfaceWindStress` (line 1422). -/
theorem surfaceWindStress_high_wind (ρ_s : ℝ) {lam₁ lam₂ : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hlam₁ : 0 < lam₁) (hu : (1000 * lam₂ - 0.75) / lam₁ ≤ ‖u‖) :
    surfaceWindStress ρ_s lam₁ lam₂ u = (ρ_s * lam₂ * ‖u‖) • u := by
  rw [surfaceWindStress_apply, garrattWindDrag_high_wind hlam₁ hu]

/-- ADCIRC parameter domain `Λ = [0.0335, 0.1105] × [0.00125, 0.00375]`. -/
def adcircParamDomain : Set (ℝ × ℝ) :=
  Set.Icc 0.0335 0.1105 ×ˢ Set.Icc 0.00125 0.00375

/-- Definitional expansion of `adcircParamDomain`. -/
theorem adcircParamDomain_def :
    adcircParamDomain = Set.Icc (0.0335 : ℝ) 0.1105 ×ˢ Set.Icc 0.00125 0.00375 := by
  unfold adcircParamDomain
  rfl

@[simp, grind =]
theorem mem_adcircParamDomain_iff (p : ℝ × ℝ) :
    p ∈ adcircParamDomain ↔
      0.0335 ≤ p.1 ∧ p.1 ≤ 0.1105 ∧ 0.00125 ≤ p.2 ∧ p.2 ≤ 0.00375 := by
  rw [adcircParamDomain_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- Concrete membership of `(0.067, 0.0025)` in `adcircParamDomain` (line 1379). -/
theorem defaultWindDrag_mem_adcircParamDomain :
    ((0.067 : ℝ), (0.0025 : ℝ)) ∈ adcircParamDomain := by
  rw [mem_adcircParamDomain_iff]
  norm_num

/-- Positivity of coordinates on `adcircParamDomain`. -/
theorem adcircParamDomain_pos_of_mem {lam₁ lam₂ : ℝ} (h : (lam₁, lam₂) ∈ adcircParamDomain) :
    0 < lam₁ ∧ 0 < lam₂ := by
  rw [mem_adcircParamDomain_iff] at h
  constructor <;> linarith

/-- Classical PDE predicate for the depth-averaged Shallow Water Equations (SWE) system
`\label{eq:swe}` (lines 1329–1334) on spatial domain `Ω` and time set `T`:
`∂_t ζ + ∇ · (U H) = 0` and
`∂_t U + U · ∇ U + f k × U = -∇ (p_s / ρ₀ + g ζ) + (τ_s - τ_b) / (ρ₀ H)`. -/
def IsShallowWaterSolution (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : Set ℝ)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (f ρ₀ g : ℝ)
    (p_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (τ_s τ_b : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < ρ₀ ∧
  (∀ x ∈ Ω, ∀ t ∈ T, 0 < H x t) ∧
  (∀ x ∈ Ω, ∀ t ∈ T,
    deriv (fun s ↦ ζ x s) t +
      ∑ i : Fin 2, fderiv ℝ (fun y ↦ H y t • U y t) x (EuclideanSpace.single i 1) i = 0) ∧
  (∀ x ∈ Ω, ∀ t ∈ T,
    deriv (fun s ↦ U x s) t +
      fderiv ℝ (fun y ↦ U y t) x (U x t) +
      WithLp.toLp 2 ![-f * U x t 1, f * U x t 0] =
      -WithLp.toLp 2
        (fun i ↦ fderiv ℝ (fun y ↦ p_s y t / ρ₀ + g * ζ y t) x (EuclideanSpace.single i 1)) +
      (ρ₀ * H x t)⁻¹ • (τ_s x t - τ_b x t))

/-- Definitional characterization of `IsShallowWaterSolution`. -/
theorem isShallowWaterSolution_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : Set ℝ)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (f ρ₀ g : ℝ)
    (p_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (τ_s τ_b : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (U : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsShallowWaterSolution Ω T H f ρ₀ g p_s τ_s τ_b ζ U ↔
      0 < ρ₀ ∧
      (∀ x ∈ Ω, ∀ t ∈ T, 0 < H x t) ∧
      (∀ x ∈ Ω, ∀ t ∈ T,
        deriv (fun s ↦ ζ x s) t +
          ∑ i : Fin 2, fderiv ℝ (fun y ↦ H y t • U y t) x (EuclideanSpace.single i 1) i = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ T,
        deriv (fun s ↦ U x s) t +
          fderiv ℝ (fun y ↦ U y t) x (U x t) +
          WithLp.toLp 2 ![-f * U x t 1, f * U x t 0] =
          -WithLp.toLp 2
            (fun i ↦ fderiv ℝ (fun y ↦ p_s y t / ρ₀ + g * ζ y t) x (EuclideanSpace.single i 1)) +
          (ρ₀ * H x t)⁻¹ • (τ_s x t - τ_b x t)) := by
  unfold IsShallowWaterSolution
  rfl

/-- Steady geostrophic balance witness for `IsShallowWaterSolution` on `poissonDomain × (0, 1)`. -/
theorem isShallowWaterSolution_geostrophic (f : ℝ) :
    IsShallowWaterSolution poissonDomain (Set.Ioo (0 : ℝ) 1) (fun _ _ ↦ 1) f 1 1
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x _ ↦ -f * x 1)
      (fun _ _ ↦ WithLp.toLp 2 ![1, 0]) := by
  rw [isShallowWaterSolution_def]
  refine ⟨zero_lt_one, fun _ _ _ _ ↦ zero_lt_one, fun x _ t _ ↦ ?_, fun x _ t _ ↦ ?_⟩
  · simp
  · have hgrad :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f * y 1) x =
          f • (EuclideanSpace.proj (𝕜 := ℝ) 1).toContinuousLinearMap := by
      have hfn :
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ f * y 1) =
            ((f • (EuclideanSpace.proj (𝕜 := ℝ) 1).toContinuousLinearMap) :
              EuclideanSpace ℝ (Fin 2) → ℝ) := by
        ext y
        simp
      rw [hfn, ContinuousLinearMap.fderiv]
    ext i
    fin_cases i <;> simp [hgrad]

end AdcircExample

end Papers.arxiv_2212_04587
