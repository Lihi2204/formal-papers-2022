module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v1), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2212_07029.TwoCluster

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability Analysis of the Reduced Two-Cluster Lanchester–Kuramoto System

This module formalizes the fixed-point and local stability analysis in Section 3 of
arXiv:2212.07029v1 for the three-dimensional centroid-reduced two-population competition system
under standard Lean axioms.

## Main declarations

* **3D centroid-reduced vector field**:
  `simpleReducedVecField`, `simpleReducedVecField_zero`, `simpleReducedVecField_one`,
  `simpleReducedVecField_two`, `simpleReducedVecField_zero_eq_simplePop₁RHS`,
  `simpleReducedVecField_one_eq_simplePop₂RHS`.
* **Fixed points `FP₁–FP₄` and closed-form centroid equilibria**:
  `fp₁Vec`, `fp₂Vec`, `fp₃Vec`, `centroidCosCoeff_fp₁`, `centroidSinCoeff_fp₁`,
  `centroidDiscriminant_fp₁`, `centroidFixedPoint_fp₁`, `centroidCosCoeff_fp₂`,
  `centroidSinCoeff_fp₂`, `centroidDiscriminant_fp₂`, `centroidFixedPoint_fp₂`,
  `centroidCosCoeff_fp₃`, `centroidSinCoeff_fp₃`, `centroidDiscriminant_fp₃`,
  `centroidFixedPoint_fp₃`, `simpleReducedVecField_fp₁_eq_zero`,
  `simpleReducedVecField_fp₁_centroidFixedPoint_eq_zero`, `simpleReducedVecField_fp₂_eq_zero`,
  `simpleReducedVecField_fp₂_centroidFixedPoint_eq_zero`, `simpleReducedVecField_fp₃_eq_zero`,
  `simpleReducedVecField_fp₃_centroidFixedPoint_eq_zero`, `coexistenceDenom`, `coexistenceP₁`,
  `coexistenceP₂`, `fp₄Vec`, `simpleReducedVecField_zero_and_one_eq_zero_iff_coexistence`,
  `simpleReducedVecField_fp₄_eq_zero`, `simpleReducedVecField_fp₄_of_centroidFixedPoint`.
* **Exact `3 × 3` Jacobian, Fréchet derivative, and Erratum #1**:
  `simpleReducedJacobian`, `hasFDerivAt_simpleReducedVecField`,
  `printed_jacobian_entry00_discrepancy`.
* **Eigenvalues, Hurwitz criteria, nonlinear exponential stability, and Erratum #2**:
  `charpoly_simpleReducedJacobian_fp₁`, `charpoly_simpleReducedJacobian_fp₂`,
  `charpoly_simpleReducedJacobian_fp₃`, `aeval_r₁_charpoly_fp₃`, `aeval_r₂_charpoly_fp₃`,
  `not_isHurwitzStable_fp₃`, `cos_pos_iff_exists_int`, `isHurwitzStable_fp₁_iff`,
  `isHurwitzStable_fp₂_iff`, `isHurwitzStable_fp₁_iff_exists_int`,
  `isHurwitzStable_fp₂_iff_exists_int`, `isHurwitzStable_fp₁_at_centroidFixedPoint_iff`,
  `isHurwitzStable_fp₂_at_centroidFixedPoint_iff`, `exists_ball_localExpDecay_fp₁`,
  `exists_ball_localExpDecay_fp₂`, `printed_stability_period_pi_discrepancy`.
* **Section 3 benchmark non-vacuity witness**:
  `section3BenchmarkGraph`, `section3BenchmarkFreq`, `effCoupling₁_section3BenchmarkGraph`,
  `effCoupling₂_section3BenchmarkGraph`, `freqDiff_section3BenchmarkFreq`,
  `section3_benchmark_fp₁_exponentially_stable`.

## Source correspondence

* `main.tex` (arXiv:2212.07029v1), Section 3 (lines 140–224):
  * Fixed points `FP₁–FP₄` (`\eqref{eq:simpleE4}`, `\eqref{eq:fpsimpledelta}`,
    `\eqref{eq:system_simple}`): `fp₁Vec`, `fp₂Vec`, `fp₃Vec`, `centroidFixedPoint_fp₁`,
    `centroidFixedPoint_fp₂`, `centroidFixedPoint_fp₃`, `coexistenceDenom`, `coexistenceP₁`,
    `coexistenceP₂`, `fp₄Vec`, `simpleReducedVecField_zero_and_one_eq_zero_iff_coexistence`,
    `simpleReducedVecField_fp₄_eq_zero`, `simpleReducedVecField_fp₄_of_centroidFixedPoint`.
  * `3 × 3` Jacobian (lines 188–191): `simpleReducedJacobian`,
    `hasFDerivAt_simpleReducedVecField`.
  * Eigenvalues and stability conditions (lines 195–216, `\eqref{eq:betaCondition}`,
    `\eqref{eq:etaCondition}`): `charpoly_simpleReducedJacobian_fp₁`,
    `charpoly_simpleReducedJacobian_fp₂`, `charpoly_simpleReducedJacobian_fp₃`,
    `not_isHurwitzStable_fp₃`, `isHurwitzStable_fp₁_iff`, `isHurwitzStable_fp₂_iff`,
    `isHurwitzStable_fp₁_at_centroidFixedPoint_iff`,
    `isHurwitzStable_fp₂_at_centroidFixedPoint_iff`, `exists_ball_localExpDecay_fp₁`,
    `exists_ball_localExpDecay_fp₂`.
  * Section 3 case study (line 218, Figure 1(a)): `section3BenchmarkGraph`,
    `section3BenchmarkFreq`, `section3_benchmark_fp₁_exponentially_stable`.

## Formalization notes

* **Erratum #1** (`main.tex` line 188, arXiv:2212.07029v1): the `(1,1)` entry of the Jacobian is
  printed as $(2 P_1 - 1) r_1 + \frac{1}{2} \beta_2 P_2 (\sin \Delta - 2)$, whereas the partial
  derivative of $r_1 P_1 (1 - P_1)$ has sign $(1 - 2 P_1) r_1$ (consistent with the printed
  eigenvalues $\lambda_{11} = -r_1$ and $\lambda_{31} = r_1$ on lines 196 and 198). Disproved by
  `printed_jacobian_entry00_discrepancy` and repaired in `simpleReducedJacobian`.
* **Erratum #2** (`main.tex` lines 211–215, `\eqref{eq:betaCondition}`–`\eqref{eq:etaCondition}`,
  arXiv:2212.07029v1): the cosine positivity condition $\cos(\phi - \Delta^*) > 0$ (and
  $\cos(\psi + \Delta^*) > 0$) is printed with period $\pi k$ and closed endpoints `≤` instead of
  period $2\pi k$ and open endpoints `<`. Disproved by `printed_stability_period_pi_discrepancy`
  and repaired in `cos_pos_iff_exists_int`, `isHurwitzStable_fp₁_iff_exists_int`, and
  `isHurwitzStable_fp₂_iff_exists_int`.
-/

public section

open Matrix Polynomial Set

namespace Papers.arxiv_2212_07029

/-! ### 1. Three-Dimensional Centroid-Reduced Vector Field -/

/-- Three-dimensional centroid-reduced two-cluster vector field `(P₁, P₂, Δ) ↦ (P₁', P₂', Δ')`
combining `\eqref{eq:modelsimple1}`–`\eqref{eq:modelsimple2}` with
`\eqref{eq:simplecentroidODE}`. -/
noncomputable def simpleReducedVecField (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => simplePop₁RHS r₁ β₂ (x 0) (x 1) (x 2) 0
  | 1 => simplePop₂RHS r₂ β₁ (x 0) (x 1) (x 2) 0
  | 2 => centroidODE μ
      (centroidCosCoeff γ₁ γ₂ φ ψ (x 0) (x 1))
      (centroidSinCoeff γ₁ γ₂ φ ψ (x 0) (x 1)) (x 2)

/-- First component of `simpleReducedVecField`. -/
@[simp]
theorem simpleReducedVecField_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ) (x : Fin 3 → ℝ) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ x 0 =
      simplePop₁RHS r₁ β₂ (x 0) (x 1) (x 2) 0 := by rfl

/-- Second component of `simpleReducedVecField`. -/
@[simp]
theorem simpleReducedVecField_one (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ) (x : Fin 3 → ℝ) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ x 1 =
      simplePop₂RHS r₂ β₁ (x 0) (x 1) (x 2) 0 := by rfl

/-- Third component of `simpleReducedVecField`. -/
@[simp]
theorem simpleReducedVecField_two (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ) (x : Fin 3 → ℝ) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ x 2 =
      centroidODE μ
        (centroidCosCoeff γ₁ γ₂ φ ψ (x 0) (x 1))
        (centroidSinCoeff γ₁ γ₂ φ ψ (x 0) (x 1)) (x 2) := by rfl

/-- The first component of `simpleReducedVecField` coincides with `simplePop₁RHS` for any phase
centroids `θbar₁, θbar₂` satisfying `θbar₁ - θbar₂ = x 2`. -/
theorem simpleReducedVecField_zero_eq_simplePop₁RHS (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (x : Fin 3 → ℝ) {θbar₁ θbar₂ : ℝ} (hΔ : θbar₁ - θbar₂ = x 2) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ x 0 =
      simplePop₁RHS r₁ β₂ (x 0) (x 1) θbar₁ θbar₂ := by
  simp only [simpleReducedVecField_zero, simplePop₁RHS_def]
  have hsub : 0 - x 2 = θbar₂ - θbar₁ := by linarith
  rw [hsub]

/-- The second component of `simpleReducedVecField` coincides with `simplePop₂RHS` for any phase
centroids `θbar₁, θbar₂` satisfying `θbar₁ - θbar₂ = x 2`. -/
theorem simpleReducedVecField_one_eq_simplePop₂RHS (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (x : Fin 3 → ℝ) {θbar₁ θbar₂ : ℝ} (hΔ : θbar₁ - θbar₂ = x 2) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ x 1 =
      simplePop₂RHS r₂ β₁ (x 0) (x 1) θbar₁ θbar₂ := by
  simp only [simpleReducedVecField_one, simplePop₂RHS_def, sub_zero, hΔ]

private lemma simplePop₁RHS_zero_eq (r₁ β₂ P₁ P₂ Δ : ℝ) :
    simplePop₁RHS r₁ β₂ P₁ P₂ Δ 0 =
      r₁ * P₁ * (1 - P₁) + (1 / 2) * β₂ * P₁ * P₂ * (Real.sin Δ - 2) := by
  simp only [simplePop₁RHS_def, zero_sub, Real.sin_neg]
  ring

private lemma simplePop₂RHS_zero_eq (r₂ β₁ P₁ P₂ Δ : ℝ) :
    simplePop₂RHS r₂ β₁ P₁ P₂ Δ 0 =
      r₂ * P₂ * (1 - P₂) - (1 / 2) * β₁ * P₁ * P₂ * (Real.sin Δ + 2) := by
  simp only [simplePop₂RHS_def, sub_zero]
  ring

private lemma centroidODE_coeffs_eq (μ γ₁ γ₂ φ ψ P₁ P₂ Δ : ℝ) :
    centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ P₁ P₂)
        (centroidSinCoeff γ₁ γ₂ φ ψ P₁ P₂) Δ =
      μ + γ₁ * (1 - P₂) * Real.sin (φ - Δ) - γ₂ * (1 - P₁) * Real.sin (ψ + Δ) := by
  simp only [centroidODE_def, centroidCosCoeff_def, centroidSinCoeff_def, stress₁_apply,
    stress₂_apply, Real.sin_sub, Real.sin_add]
  ring

private lemma neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos (γ₁ γ₂ φ ψ P₁ P₂ Δ : ℝ) :
    -centroidSinCoeff γ₁ γ₂ φ ψ P₁ P₂ * Real.sin Δ -
        centroidCosCoeff γ₁ γ₂ φ ψ P₁ P₂ * Real.cos Δ =
      -γ₁ * (1 - P₂) * Real.cos (φ - Δ) - γ₂ * (1 - P₁) * Real.cos (ψ + Δ) := by
  simp only [centroidCosCoeff_def, centroidSinCoeff_def, stress₁_apply, stress₂_apply,
    Real.cos_sub, Real.cos_add]
  ring

/-! ### 2. Fixed Points `FP₁–FP₄` and Closed-Form Centroid Equilibria -/

/-- Population-1 dominance fixed-point vector `FP₁ = (1, 0, Δ)`. -/
def fp₁Vec (Δ : ℝ) : Fin 3 → ℝ := ![1, 0, Δ]

/-- Population-2 dominance fixed-point vector `FP₂ = (0, 1, Δ)`. -/
def fp₂Vec (Δ : ℝ) : Fin 3 → ℝ := ![0, 1, Δ]

/-- Mutual-extinction fixed-point vector `FP₃ = (0, 0, Δ)`. -/
def fp₃Vec (Δ : ℝ) : Fin 3 → ℝ := ![0, 0, Δ]

private lemma fp₁Vec_zero (Δ : ℝ) : fp₁Vec Δ 0 = 1 := by rfl
private lemma fp₁Vec_one (Δ : ℝ) : fp₁Vec Δ 1 = 0 := by rfl
private lemma fp₁Vec_two (Δ : ℝ) : fp₁Vec Δ 2 = Δ := by rfl

private lemma fp₂Vec_zero (Δ : ℝ) : fp₂Vec Δ 0 = 0 := by rfl
private lemma fp₂Vec_one (Δ : ℝ) : fp₂Vec Δ 1 = 1 := by rfl
private lemma fp₂Vec_two (Δ : ℝ) : fp₂Vec Δ 2 = Δ := by rfl

private lemma fp₃Vec_zero (Δ : ℝ) : fp₃Vec Δ 0 = 0 := by rfl
private lemma fp₃Vec_one (Δ : ℝ) : fp₃Vec Δ 1 = 0 := by rfl
private lemma fp₃Vec_two (Δ : ℝ) : fp₃Vec Δ 2 = Δ := by rfl

/-- Cosine coupling coefficient `C` evaluated at `FP₁` (`P₁ = 1, P₂ = 0`). -/
@[simp]
theorem centroidCosCoeff_fp₁ (γ₁ γ₂ φ ψ : ℝ) :
    centroidCosCoeff γ₁ γ₂ φ ψ 1 0 = γ₁ * Real.cos φ := by
  simp [centroidCosCoeff_def]

/-- Sine coupling coefficient `S` evaluated at `FP₁` (`P₁ = 1, P₂ = 0`). -/
@[simp]
theorem centroidSinCoeff_fp₁ (γ₁ γ₂ φ ψ : ℝ) :
    centroidSinCoeff γ₁ γ₂ φ ψ 1 0 = γ₁ * Real.sin φ := by
  simp [centroidSinCoeff_def]

/-- Centroid discriminant `K = C² + S² - μ²` evaluated at `FP₁`. -/
theorem centroidDiscriminant_fp₁ (μ γ₁ γ₂ φ ψ : ℝ) :
    centroidDiscriminant μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
        (centroidSinCoeff γ₁ γ₂ φ ψ 1 0) =
      γ₁ ^ 2 - μ ^ 2 := by
  rw [centroidDiscriminant_def, centroidCosCoeff_fp₁, centroidSinCoeff_fp₁]
  linear_combination γ₁ ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Closed-form centroid equilibrium `Δ*` at `FP₁` (`main.tex` line 172). -/
theorem centroidFixedPoint_fp₁ (μ γ₁ γ₂ φ ψ : ℝ) :
    centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
        (centroidSinCoeff γ₁ γ₂ φ ψ 1 0) =
      2 * Real.arctan
        ((γ₁ * Real.cos φ - Real.sqrt (γ₁ ^ 2 - μ ^ 2)) / (μ - γ₁ * Real.sin φ)) := by
  rw [centroidFixedPoint_def, centroidDiscriminant_fp₁, centroidCosCoeff_fp₁, centroidSinCoeff_fp₁]

/-- Cosine coupling coefficient `C` evaluated at `FP₂` (`P₁ = 0, P₂ = 1`). -/
@[simp]
theorem centroidCosCoeff_fp₂ (γ₁ γ₂ φ ψ : ℝ) :
    centroidCosCoeff γ₁ γ₂ φ ψ 0 1 = γ₂ * Real.cos ψ := by
  simp [centroidCosCoeff_def]

/-- Sine coupling coefficient `S` evaluated at `FP₂` (`P₁ = 0, P₂ = 1`). -/
@[simp]
theorem centroidSinCoeff_fp₂ (γ₁ γ₂ φ ψ : ℝ) :
    centroidSinCoeff γ₁ γ₂ φ ψ 0 1 = -(γ₂ * Real.sin ψ) := by
  simp [centroidSinCoeff_def]

/-- Centroid discriminant `K = C² + S² - μ²` evaluated at `FP₂`. -/
theorem centroidDiscriminant_fp₂ (μ γ₁ γ₂ φ ψ : ℝ) :
    centroidDiscriminant μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
        (centroidSinCoeff γ₁ γ₂ φ ψ 0 1) =
      γ₂ ^ 2 - μ ^ 2 := by
  rw [centroidDiscriminant_def, centroidCosCoeff_fp₂, centroidSinCoeff_fp₂]
  linear_combination γ₂ ^ 2 * Real.cos_sq_add_sin_sq ψ

/-- Closed-form centroid equilibrium `Δ*` at `FP₂` (`main.tex` line 173). -/
theorem centroidFixedPoint_fp₂ (μ γ₁ γ₂ φ ψ : ℝ) :
    centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
        (centroidSinCoeff γ₁ γ₂ φ ψ 0 1) =
      2 * Real.arctan
        ((γ₂ * Real.cos ψ - Real.sqrt (γ₂ ^ 2 - μ ^ 2)) / (μ + γ₂ * Real.sin ψ)) := by
  rw [centroidFixedPoint_def, centroidDiscriminant_fp₂, centroidCosCoeff_fp₂, centroidSinCoeff_fp₂,
    sub_neg_eq_add]

/-- Cosine coupling coefficient `C` evaluated at `FP₃` (`P₁ = 0, P₂ = 0`). -/
@[simp]
theorem centroidCosCoeff_fp₃ (γ₁ γ₂ φ ψ : ℝ) :
    centroidCosCoeff γ₁ γ₂ φ ψ 0 0 = γ₁ * Real.cos φ + γ₂ * Real.cos ψ := by
  simp [centroidCosCoeff_def]

/-- Sine coupling coefficient `S` evaluated at `FP₃` (`P₁ = 0, P₂ = 0`). -/
@[simp]
theorem centroidSinCoeff_fp₃ (γ₁ γ₂ φ ψ : ℝ) :
    centroidSinCoeff γ₁ γ₂ φ ψ 0 0 = γ₁ * Real.sin φ - γ₂ * Real.sin ψ := by
  simp [centroidSinCoeff_def]

/-- Centroid discriminant `K = C² + S² - μ²` evaluated at `FP₃`. -/
theorem centroidDiscriminant_fp₃ (μ γ₁ γ₂ φ ψ : ℝ) :
    centroidDiscriminant μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
        (centroidSinCoeff γ₁ γ₂ φ ψ 0 0) =
      γ₁ ^ 2 + γ₂ ^ 2 + 2 * γ₁ * γ₂ * Real.cos (φ + ψ) - μ ^ 2 := by
  rw [centroidDiscriminant_def, centroidCosCoeff_fp₃, centroidSinCoeff_fp₃, Real.cos_add]
  linear_combination γ₁ ^ 2 * Real.cos_sq_add_sin_sq φ + γ₂ ^ 2 * Real.cos_sq_add_sin_sq ψ

/-- Closed-form centroid equilibrium `Δ*` at `FP₃` (`main.tex` line 174). -/
theorem centroidFixedPoint_fp₃ (μ γ₁ γ₂ φ ψ : ℝ) :
    centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
        (centroidSinCoeff γ₁ γ₂ φ ψ 0 0) =
      2 * Real.arctan
        ((γ₁ * Real.cos φ + γ₂ * Real.cos ψ -
            Real.sqrt (γ₁ ^ 2 + γ₂ ^ 2 + 2 * γ₁ * γ₂ * Real.cos (φ + ψ) - μ ^ 2)) /
          (μ - γ₁ * Real.sin φ + γ₂ * Real.sin ψ)) := by
  rw [centroidFixedPoint_def, centroidDiscriminant_fp₃, centroidCosCoeff_fp₃, centroidSinCoeff_fp₃]
  congr 2
  ring

/-- `FP₁ = (1, 0, Δ)` is an equilibrium of `simpleReducedVecField` whenever `centroidODE`
vanishes at `(1, 0, Δ)`. -/
theorem simpleReducedVecField_fp₁_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
      (centroidSinCoeff γ₁ γ₂ φ ψ 1 0) Δ = 0) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₁Vec Δ) = 0 := by
  ext i
  match i with
  | 0 => simp [fp₁Vec_zero, fp₁Vec_one, simplePop₁RHS_def]
  | 1 => simp [fp₁Vec_zero, fp₁Vec_one, simplePop₂RHS_def]
  | 2 => simpa [fp₁Vec_zero, fp₁Vec_one, fp₁Vec_two] using hΔ

/-- `FP₁` with the closed-form centroid equilibrium `centroidFixedPoint` is an equilibrium of
`simpleReducedVecField` whenever `μ ≠ γ₁ * sin φ` and `0 ≤ γ₁ ^ 2 - μ ^ 2`. -/
theorem simpleReducedVecField_fp₁_centroidFixedPoint_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (hμ : μ ≠ γ₁ * Real.sin φ) (hK : 0 ≤ γ₁ ^ 2 - μ ^ 2) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ
        (fp₁Vec (centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
          (centroidSinCoeff γ₁ γ₂ φ ψ 1 0))) = 0 :=
  simpleReducedVecField_fp₁_eq_zero r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ _
    (centroidODE_centroidFixedPoint
      (by rwa [centroidSinCoeff_fp₁])
      (by rwa [centroidDiscriminant_fp₁]))

/-- `FP₂ = (0, 1, Δ)` is an equilibrium of `simpleReducedVecField` whenever `centroidODE`
vanishes at `(0, 1, Δ)`. -/
theorem simpleReducedVecField_fp₂_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 1) Δ = 0) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₂Vec Δ) = 0 := by
  ext i
  match i with
  | 0 => simp [fp₂Vec_zero, fp₂Vec_one, simplePop₁RHS_def]
  | 1 => simp [fp₂Vec_zero, fp₂Vec_one, simplePop₂RHS_def]
  | 2 => simpa [fp₂Vec_zero, fp₂Vec_one, fp₂Vec_two] using hΔ

/-- `FP₂` with the closed-form centroid equilibrium `centroidFixedPoint` is an equilibrium of
`simpleReducedVecField` whenever `μ + γ₂ * sin ψ ≠ 0` and `0 ≤ γ₂ ^ 2 - μ ^ 2`. -/
theorem simpleReducedVecField_fp₂_centroidFixedPoint_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (hμ : μ + γ₂ * Real.sin ψ ≠ 0) (hK : 0 ≤ γ₂ ^ 2 - μ ^ 2) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ
        (fp₂Vec (centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
          (centroidSinCoeff γ₁ γ₂ φ ψ 0 1))) = 0 :=
  simpleReducedVecField_fp₂_eq_zero r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ _
    (centroidODE_centroidFixedPoint
      (by rw [centroidSinCoeff_fp₂]; intro h; apply hμ; linarith)
      (by rwa [centroidDiscriminant_fp₂]))

/-- `FP₃ = (0, 0, Δ)` is an equilibrium of `simpleReducedVecField` whenever `centroidODE`
vanishes at `(0, 0, Δ)`. -/
theorem simpleReducedVecField_fp₃_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 0) Δ = 0) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₃Vec Δ) = 0 := by
  ext i
  match i with
  | 0 => simp [fp₃Vec_zero, fp₃Vec_one, simplePop₁RHS_def]
  | 1 => simp [fp₃Vec_zero, fp₃Vec_one, simplePop₂RHS_def]
  | 2 => simpa [fp₃Vec_zero, fp₃Vec_one, fp₃Vec_two] using hΔ

/-- `FP₃` with the closed-form centroid equilibrium `centroidFixedPoint` is an equilibrium of
`simpleReducedVecField` whenever `μ ≠ γ₁ * sin φ - γ₂ * sin ψ` and
`0 ≤ γ₁ ^ 2 + γ₂ ^ 2 + 2 * γ₁ * γ₂ * cos (φ + ψ) - μ ^ 2`. -/
theorem simpleReducedVecField_fp₃_centroidFixedPoint_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (hμ : μ ≠ γ₁ * Real.sin φ - γ₂ * Real.sin ψ)
    (hK : 0 ≤ γ₁ ^ 2 + γ₂ ^ 2 + 2 * γ₁ * γ₂ * Real.cos (φ + ψ) - μ ^ 2) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ
        (fp₃Vec (centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
          (centroidSinCoeff γ₁ γ₂ φ ψ 0 0))) = 0 :=
  simpleReducedVecField_fp₃_eq_zero r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ _
    (centroidODE_centroidFixedPoint
      (by rwa [centroidSinCoeff_fp₃])
      (by rwa [centroidDiscriminant_fp₃]))

/-- Common denominator `4 r₁ r₂ + β₁ β₂ (sin² Δ - 4)` of the interior coexistence equilibrium `FP₄`
in `\eqref{eq:simpleE4}`. -/
noncomputable def coexistenceDenom (r₁ r₂ β₁ β₂ Δ : ℝ) : ℝ :=
  4 * r₁ * r₂ + β₁ * β₂ * (Real.sin Δ ^ 2 - 4)

/-- Population-1 coordinate `P₁*` of the interior coexistence equilibrium `FP₄` in
`\eqref{eq:simpleE4}`. -/
noncomputable def coexistenceP₁ (r₁ r₂ β₁ β₂ Δ : ℝ) : ℝ :=
  2 * (r₂ * (2 * r₁ + β₂ * Real.sin Δ - 2 * β₂)) / coexistenceDenom r₁ r₂ β₁ β₂ Δ

/-- Population-2 coordinate `P₂*` of the interior coexistence equilibrium `FP₄` in
`\eqref{eq:simpleE4}`. -/
noncomputable def coexistenceP₂ (r₁ r₂ β₁ β₂ Δ : ℝ) : ℝ :=
  2 * (r₁ * (2 * r₂ - β₁ * Real.sin Δ - 2 * β₁)) / coexistenceDenom r₁ r₂ β₁ β₂ Δ

/-- Interior coexistence fixed-point vector `FP₄ = (P₁*, P₂*, Δ)` in `\eqref{eq:simpleE4}`. -/
noncomputable def fp₄Vec (r₁ r₂ β₁ β₂ Δ : ℝ) : Fin 3 → ℝ :=
  ![coexistenceP₁ r₁ r₂ β₁ β₂ Δ, coexistenceP₂ r₁ r₂ β₁ β₂ Δ, Δ]

private lemma fp₄Vec_zero (r₁ r₂ β₁ β₂ Δ : ℝ) :
    fp₄Vec r₁ r₂ β₁ β₂ Δ 0 = coexistenceP₁ r₁ r₂ β₁ β₂ Δ := by rfl

private lemma fp₄Vec_one (r₁ r₂ β₁ β₂ Δ : ℝ) :
    fp₄Vec r₁ r₂ β₁ β₂ Δ 1 = coexistenceP₂ r₁ r₂ β₁ β₂ Δ := by rfl

private lemma fp₄Vec_two (r₁ r₂ β₁ β₂ Δ : ℝ) :
    fp₄Vec r₁ r₂ β₁ β₂ Δ 2 = Δ := by rfl

private lemma simplePop₁RHS_coexistence_eq_zero (r₁ r₂ β₁ β₂ Δ : ℝ)
    (hD : coexistenceDenom r₁ r₂ β₁ β₂ Δ ≠ 0) :
    simplePop₁RHS r₁ β₂ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ) Δ 0 = 0 := by
  rw [simplePop₁RHS_zero_eq, coexistenceP₁, coexistenceP₂]
  set D := coexistenceDenom r₁ r₂ β₁ β₂ Δ
  have hD' : D ≠ 0 := hD
  field_simp [hD']
  dsimp [D, coexistenceDenom]
  ring

private lemma simplePop₂RHS_coexistence_eq_zero (r₁ r₂ β₁ β₂ Δ : ℝ)
    (hD : coexistenceDenom r₁ r₂ β₁ β₂ Δ ≠ 0) :
    simplePop₂RHS r₂ β₁ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ) Δ 0 = 0 := by
  rw [simplePop₂RHS_zero_eq, coexistenceP₁, coexistenceP₂]
  set D := coexistenceDenom r₁ r₂ β₁ β₂ Δ
  have hD' : D ≠ 0 := hD
  field_simp [hD']
  dsimp [D, coexistenceDenom]
  ring

/-- **Characterization of interior coexistence equilibria (`\eqref{eq:simpleE4}`)**: for nonzero
populations `P₁ ≠ 0`, `P₂ ≠ 0` and nonvanishing determinant `coexistenceDenom r₁ r₂ β₁ β₂ Δ ≠ 0`,
both resource equations vanish at `(P₁, P₂, Δ)` if and only if
`P₁ = coexistenceP₁ r₁ r₂ β₁ β₂ Δ` and `P₂ = coexistenceP₂ r₁ r₂ β₁ β₂ Δ`. -/
theorem simpleReducedVecField_zero_and_one_eq_zero_iff_coexistence
    (r₁ r₂ β₁ β₂ P₁ P₂ Δ : ℝ) (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hD : coexistenceDenom r₁ r₂ β₁ β₂ Δ ≠ 0) :
    (simplePop₁RHS r₁ β₂ P₁ P₂ Δ 0 = 0 ∧ simplePop₂RHS r₂ β₁ P₁ P₂ Δ 0 = 0) ↔
      (P₁ = coexistenceP₁ r₁ r₂ β₁ β₂ Δ ∧ P₂ = coexistenceP₂ r₁ r₂ β₁ β₂ Δ) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [simplePop₁RHS_zero_eq] at h1
    rw [simplePop₂RHS_zero_eq] at h2
    have hl1 : 2 * r₁ * (1 - P₁) + β₂ * P₂ * (Real.sin Δ - 2) = 0 := by
      have hfac : P₁ * (2 * r₁ * (1 - P₁) + β₂ * P₂ * (Real.sin Δ - 2)) = 0 := by
        linear_combination 2 * h1
      exact (mul_eq_zero.mp hfac).resolve_left hP₁
    have hl2 : 2 * r₂ * (1 - P₂) - β₁ * P₁ * (Real.sin Δ + 2) = 0 := by
      have hfac : P₂ * (2 * r₂ * (1 - P₂) - β₁ * P₁ * (Real.sin Δ + 2)) = 0 := by
        linear_combination 2 * h2
      exact (mul_eq_zero.mp hfac).resolve_left hP₂
    refine ⟨?_, ?_⟩
    · rw [coexistenceP₁, eq_div_iff hD, coexistenceDenom]
      linear_combination -2 * r₂ * hl1 - β₂ * (Real.sin Δ - 2) * hl2
    · rw [coexistenceP₂, eq_div_iff hD, coexistenceDenom]
      linear_combination β₁ * (Real.sin Δ + 2) * hl1 - 2 * r₁ * hl2
  · rintro ⟨rfl, rfl⟩
    exact ⟨simplePop₁RHS_coexistence_eq_zero r₁ r₂ β₁ β₂ Δ hD,
      simplePop₂RHS_coexistence_eq_zero r₁ r₂ β₁ β₂ Δ hD⟩

/-- `FP₄` is an equilibrium of `simpleReducedVecField` whenever `coexistenceDenom ≠ 0` and
`centroidODE` vanishes at `(coexistenceP₁, coexistenceP₂, Δ)`. -/
theorem simpleReducedVecField_fp₄_eq_zero (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hD : coexistenceDenom r₁ r₂ β₁ β₂ Δ ≠ 0)
    (hΔ : centroidODE μ
      (centroidCosCoeff γ₁ γ₂ φ ψ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ))
      (centroidSinCoeff γ₁ γ₂ φ ψ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ))
      Δ = 0) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₄Vec r₁ r₂ β₁ β₂ Δ) = 0 := by
  ext i
  match i with
  | 0 =>
    simpa only [simpleReducedVecField_zero, fp₄Vec_zero, fp₄Vec_one, fp₄Vec_two, Pi.zero_apply]
      using simplePop₁RHS_coexistence_eq_zero r₁ r₂ β₁ β₂ Δ hD
  | 1 =>
    simpa only [simpleReducedVecField_one, fp₄Vec_zero, fp₄Vec_one, fp₄Vec_two, Pi.zero_apply]
      using simplePop₂RHS_coexistence_eq_zero r₁ r₂ β₁ β₂ Δ hD
  | 2 =>
    simpa only [simpleReducedVecField_two, fp₄Vec_zero, fp₄Vec_one, fp₄Vec_two, Pi.zero_apply]
      using hΔ

/-- Fixed-point iteration characterization (`\eqref{eq:system_simple}`): if `Δ` satisfies the
self-consistent centroid fixed-point equation at `(coexistenceP₁, coexistenceP₂)` with
nonvanishing denominator and nonnegative discriminant, then `FP₄` is an equilibrium of
`simpleReducedVecField`. -/
theorem simpleReducedVecField_fp₄_of_centroidFixedPoint (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hD : coexistenceDenom r₁ r₂ β₁ β₂ Δ ≠ 0)
    (hμS : μ ≠ centroidSinCoeff γ₁ γ₂ φ ψ
      (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ))
    (hK : 0 ≤ centroidDiscriminant μ
      (centroidCosCoeff γ₁ γ₂ φ ψ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ))
      (centroidSinCoeff γ₁ γ₂ φ ψ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ)))
    (hΔ : Δ = centroidFixedPoint μ
      (centroidCosCoeff γ₁ γ₂ φ ψ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ))
      (centroidSinCoeff γ₁ γ₂ φ ψ (coexistenceP₁ r₁ r₂ β₁ β₂ Δ) (coexistenceP₂ r₁ r₂ β₁ β₂ Δ))) :
    simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₄Vec r₁ r₂ β₁ β₂ Δ) = 0 := by
  refine simpleReducedVecField_fp₄_eq_zero r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ hD ?_
  have h0 := centroidODE_centroidFixedPoint hμS hK
  rwa [← hΔ] at h0

/-! ### 3. Exact `3 × 3` Jacobian, Fréchet Derivative, and Erratum #1 -/

/-- Exact `3 × 3` Jacobian matrix of `simpleReducedVecField` at `x = (P₁, P₂, Δ)` (repairing the
sign in the `(0, 0)` entry relative to `main.tex` line 188). -/
noncomputable def simpleReducedJacobian (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ : ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 - 2 * x 0) * r₁ + (1 / 2) * β₂ * x 1 * (Real.sin (x 2) - 2)
    | 0, 1 => (1 / 2) * x 0 * β₂ * (Real.sin (x 2) - 2)
    | 0, 2 => (1 / 2) * β₂ * x 0 * x 1 * Real.cos (x 2)
    | 1, 0 => -(1 / 2) * β₁ * x 1 * (Real.sin (x 2) + 2)
    | 1, 1 => r₂ * (1 - 2 * x 1) - (1 / 2) * β₁ * x 0 * (Real.sin (x 2) + 2)
    | 1, 2 => -(1 / 2) * β₁ * x 0 * x 1 * Real.cos (x 2)
    | 2, 0 => γ₂ * Real.sin (x 2 + ψ)
    | 2, 1 => γ₁ * Real.sin (x 2 - φ)
    | 2, 2 =>
      -centroidSinCoeff γ₁ γ₂ φ ψ (x 0) (x 1) * Real.sin (x 2) -
        centroidCosCoeff γ₁ γ₂ φ ψ (x 0) (x 1) * Real.cos (x 2)

/-- Exact Fréchet derivative of `simpleReducedVecField` at every state `x : Fin 3 → ℝ`, equal to
the linear operator `simpleReducedJacobian ... x` acting via `mulVecLin`. -/
theorem hasFDerivAt_simpleReducedVecField (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ)
      (LinearMap.toContinuousLinearMap
        (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ x).mulVecLin) x := by
  let p : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun j ↦ ContinuousLinearMap.proj j
  let J := simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ x
  let rowL : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun i ↦
    J i 0 • p 0 + J i 1 • p 1 + J i 2 • p 2
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) (p 0) x := (p 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) (p 1) x := (p 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) (p 2) x := (p 2).hasFDerivAt
  have hsin2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 2))
      (Real.cos (x 2) • p 2) x := by
    refine ((Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x hp2).congr_fderiv ?_
    ext v
    simp [p, mul_comm]
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ y i)
        (rowL i) x := by
    intro i
    match i with
    | 0 =>
      have hfun : (fun y : Fin 3 → ℝ ↦ simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ y 0) =
          fun y ↦ r₁ * y 0 * (1 - y 0) + (1 / 2) * β₂ * y 0 * y 1 * (Real.sin (y 2) - 2) :=
        funext fun y ↦ by rw [simpleReducedVecField_zero, simplePop₁RHS_zero_eq]
      rw [hfun]
      have ha := (hp0.const_mul r₁).fun_mul ((hasFDerivAt_const (1 : ℝ) x).fun_sub hp0)
      have hb := (((hp0.const_mul ((1 / 2) * β₂)).fun_mul hp1).fun_mul (hsin2.sub_const 2))
      refine (ha.fun_add hb).congr_fderiv ?_
      ext v
      simp only [rowL, J, simpleReducedJacobian, Matrix.of_apply, add_apply, smul_apply,
        sub_apply, zero_apply, p, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    | 1 =>
      have hfun : (fun y : Fin 3 → ℝ ↦ simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ y 1) =
          fun y ↦ r₂ * y 1 * (1 - y 1) - (1 / 2) * β₁ * y 0 * y 1 * (Real.sin (y 2) + 2) :=
        funext fun y ↦ by rw [simpleReducedVecField_one, simplePop₂RHS_zero_eq]
      rw [hfun]
      have ha := (hp1.const_mul r₂).fun_mul ((hasFDerivAt_const (1 : ℝ) x).fun_sub hp1)
      have hb := (((hp0.const_mul ((1 / 2) * β₁)).fun_mul hp1).fun_mul (hsin2.add_const 2))
      refine (ha.fun_sub hb).congr_fderiv ?_
      ext v
      simp only [rowL, J, simpleReducedJacobian, Matrix.of_apply, add_apply, smul_apply,
        sub_apply, zero_apply, p, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    | 2 =>
      have hfun : (fun y : Fin 3 → ℝ ↦ simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ y 2) =
          fun y ↦ μ + γ₁ * (1 - y 1) * Real.sin (φ - y 2) -
            γ₂ * (1 - y 0) * Real.sin (ψ + y 2) :=
        funext fun y ↦ by rw [simpleReducedVecField_two, centroidODE_coeffs_eq]
      rw [hfun]
      have hsub : HasFDerivAt (fun y : Fin 3 → ℝ ↦ φ - y 2) (-p 2) x := by
        simpa using (hasFDerivAt_const φ x).fun_sub hp2
      have hadd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ψ + y 2) (p 2) x := by
        simpa using (hasFDerivAt_const ψ x).fun_add hp2
      have hsin_sub : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (φ - y 2))
          ((-Real.cos (φ - x 2)) • p 2) x := by
        refine ((Real.hasDerivAt_sin (φ - x 2)).hasFDerivAt.comp x hsub).congr_fderiv ?_
        ext v
        simp [p, mul_comm]
      have hsin_add : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (ψ + y 2))
          (Real.cos (ψ + x 2) • p 2) x := by
        refine ((Real.hasDerivAt_sin (ψ + x 2)).hasFDerivAt.comp x hadd).congr_fderiv ?_
        ext v
        simp [p, mul_comm]
      have ha := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hp1).const_mul γ₁).fun_mul hsin_sub
      have hb := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hp0).const_mul γ₂).fun_mul hsin_add
      refine (((hasFDerivAt_const μ x).fun_add ha).fun_sub hb).congr_fderiv ?_
      ext v
      have hJ22 : J 2 2 =
          -γ₁ * (1 - x 1) * Real.cos (φ - x 2) - γ₂ * (1 - x 0) * Real.cos (ψ + x 2) :=
        neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos γ₁ γ₂ φ ψ (x 0) (x 1) (x 2)
      have hsin_arg1 : Real.sin (φ - x 2) = -Real.sin (x 2 - φ) := by
        rw [show φ - x 2 = -(x 2 - φ) by ring, Real.sin_neg]
      have hsin_arg2 : Real.sin (ψ + x 2) = Real.sin (x 2 + ψ) := by
        rw [add_comm]
      dsimp only [rowL]
      rw [hJ22]
      simp only [J, simpleReducedJacobian, Matrix.of_apply, hsin_arg1, hsin_arg2,
        add_apply, smul_apply, sub_apply, zero_apply, p,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.pi_apply, rowL, p, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rfl

/-- **Erratum #1 counterexample (`main.tex` line 188, arXiv:2212.07029v1)**: at the Section 3
benchmark parameters (`r₁ = 3, r₂ = 5/2, β₁ = 2, β₂ = 2, μ = 1/5, γ₁ = 1, γ₂ = 1, φ = 1/5,
ψ = 0`), the true `(0, 0)` partial derivative of `simpleReducedVecField` is `-3` at `FP₁ = (1, 0,
0)` (matching `λ₁₁ = -r₁ = -3`) and `+3` at `FP₃ = (0, 0, 0)` (matching `λ₃₁ = r₁ = 3`), whereas
the printed formula `(2 P₁ - 1) r₁ + (1/2) β₂ P₂ (sin Δ - 2)` evaluates to `+3 ≠ -3` at `FP₁` and
`-3 ≠ +3` at `FP₃`. -/
theorem printed_jacobian_entry00_discrepancy :
    let r₁ : ℝ := 3
    let r₂ : ℝ := 5 / 2
    let β₁ : ℝ := 2
    let β₂ : ℝ := 2
    let μ : ℝ := 1 / 5
    let γ₁ : ℝ := 1
    let γ₂ : ℝ := 1
    let φ : ℝ := 1 / 5
    let ψ : ℝ := 0
    let printed00 (P₁ P₂ Δ : ℝ) : ℝ :=
      (2 * P₁ - 1) * r₁ + (1 / 2) * β₂ * P₂ * (Real.sin Δ - 2)
    HasDerivAt (fun p ↦ simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ ![p, 0, 0] 0) (-3) 1 ∧
      simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec 0) 0 0 = -3 ∧
      printed00 1 0 0 = 3 ∧ printed00 1 0 0 ≠ -3 ∧
      HasDerivAt (fun p ↦ simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ ![p, 0, 0] 0) 3 0 ∧
      simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec 0) 0 0 = 3 ∧
      printed00 0 0 0 = -3 ∧ printed00 0 0 0 ≠ 3 := by
  dsimp only
  have hfun : (fun p : ℝ ↦
      simpleReducedVecField 3 (5 / 2) 2 2 (1 / 5) 1 1 (1 / 5) 0 ![p, 0, 0] 0) =
      fun p : ℝ ↦ 3 * p * (1 - p) :=
    funext fun p ↦ by simp [simplePop₁RHS_def]
  have hderiv : ∀ p : ℝ, HasDerivAt (fun q : ℝ ↦ 3 * q * (1 - q)) (3 * (1 - 2 * p)) p := fun p ↦ by
    have hd := ((hasDerivAt_id' p).const_mul (3 : ℝ)).fun_mul
      ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p))
    exact hd.congr_deriv (by ring)
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · rw [hfun]
    exact (hderiv 1).congr_deriv (by norm_num)
  · simp [simpleReducedJacobian, fp₁Vec_zero, fp₁Vec_one]
    norm_num
  · rw [hfun]
    exact (hderiv 0).congr_deriv (by norm_num)
  · simp [simpleReducedJacobian, fp₃Vec_zero, fp₃Vec_one]

/-! ### 4. Eigenvalues, Hurwitz Criteria, Nonlinear Exponential Stability, and Erratum #2 -/

private lemma charpoly_of_entries_zero_fp₁ (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h02 : M 0 2 = 0) (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, h02, h10, h12]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, map_add, map_mul]
  ring

private lemma charpoly_of_lowerTriangular (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, h01, h02, h12]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, map_add, map_mul]
  ring

/-- Exact factored characteristic polynomial of the Jacobian at `FP₁ = (1, 0, Δ)` (`main.tex`
line 196). -/
theorem charpoly_simpleReducedJacobian_fp₁ (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ)).charpoly =
      (X - C (-r₁)) *
        (X - C ((1 / 2) * (-2 * β₁ - β₁ * Real.sin Δ + 2 * r₂))) *
        (X - C (-γ₁ * Real.cos (φ - Δ))) := by
  rw [charpoly_of_entries_zero_fp₁ _
    (by simp [simpleReducedJacobian, fp₁Vec_one])
    (by simp [simpleReducedJacobian, fp₁Vec_one])
    (by simp [simpleReducedJacobian, fp₁Vec_one])]
  have h00 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ) 0 0 = -r₁ := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₁Vec_zero, fp₁Vec_one]
    ring
  have h11 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ) 1 1 =
      (1 / 2) * (-2 * β₁ - β₁ * Real.sin Δ + 2 * r₂) := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₁Vec_zero, fp₁Vec_one, fp₁Vec_two]
    ring
  have h22 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ) 2 2 =
      -γ₁ * Real.cos (φ - Δ) := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₁Vec_zero, fp₁Vec_one, fp₁Vec_two]
    rw [neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos]
    ring
  rw [h00, h11, h22]

/-- Exact factored characteristic polynomial of the Jacobian at `FP₂ = (0, 1, Δ)` (`main.tex`
line 197). -/
theorem charpoly_simpleReducedJacobian_fp₂ (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ)).charpoly =
      (X - C ((1 / 2) * (-2 * β₂ + β₂ * Real.sin Δ + 2 * r₁))) *
        (X - C (-r₂)) *
        (X - C (-γ₂ * Real.cos (ψ + Δ))) := by
  rw [charpoly_of_lowerTriangular _
    (by simp [simpleReducedJacobian, fp₂Vec_zero])
    (by simp [simpleReducedJacobian, fp₂Vec_zero])
    (by simp [simpleReducedJacobian, fp₂Vec_zero])]
  have h00 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ) 0 0 =
      (1 / 2) * (-2 * β₂ + β₂ * Real.sin Δ + 2 * r₁) := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₂Vec_zero, fp₂Vec_one, fp₂Vec_two]
    ring
  have h11 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ) 1 1 = -r₂ := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₂Vec_zero, fp₂Vec_one]
    ring
  have h22 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ) 2 2 =
      -γ₂ * Real.cos (ψ + Δ) := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₂Vec_zero, fp₂Vec_one, fp₂Vec_two]
    rw [neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos]
    ring
  rw [h00, h11, h22]

/-- Exact factored characteristic polynomial of the Jacobian at `FP₃ = (0, 0, Δ)` (`main.tex`
line 198). -/
theorem charpoly_simpleReducedJacobian_fp₃ (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ)).charpoly =
      (X - C r₁) * (X - C r₂) *
        (X - C (-γ₁ * Real.cos (φ - Δ) - γ₂ * Real.cos (ψ + Δ))) := by
  rw [charpoly_of_lowerTriangular _
    (by simp [simpleReducedJacobian, fp₃Vec_zero])
    (by simp [simpleReducedJacobian, fp₃Vec_zero])
    (by simp [simpleReducedJacobian, fp₃Vec_zero])]
  have h00 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ) 0 0 = r₁ := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₃Vec_zero, fp₃Vec_one]
    ring
  have h11 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ) 1 1 = r₂ := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₃Vec_zero, fp₃Vec_one]
    ring
  have h22 : simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ) 2 2 =
      -γ₁ * Real.cos (φ - Δ) - γ₂ * Real.cos (ψ + Δ) := by
    simp only [simpleReducedJacobian, Matrix.of_apply, fp₃Vec_zero, fp₃Vec_one, fp₃Vec_two]
    rw [neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos]
    ring
  rw [h00, h11, h22]

private lemma isHurwitzStable_iff_of_charpoly_eq_mul_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    {l₁ l₂ l₃ : ℝ}
    (hchar : M.charpoly = (X - C l₁) * (X - C l₂) * (X - C l₃)) :
    M.IsHurwitzStable ↔ l₁ < 0 ∧ l₂ < 0 ∧ l₃ < 0 := by
  rw [Matrix.isHurwitzStable_iff, hchar]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Complex.ofReal_re] using hall (l₁ : ℂ) (by simp)
    · simpa only [Complex.ofReal_re] using hall (l₂ : ℂ) (by simp)
    · simpa only [Complex.ofReal_re] using hall (l₃ : ℂ) (by simp)
  · rintro ⟨h1, h2, h3⟩ z hz
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with (rfl | rfl) | rfl
    · simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using h1
    · simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using h2
    · simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using h3

/-- `r₁` is an eigenvalue of the Jacobian at `FP₃`. -/
theorem aeval_r₁_charpoly_fp₃ (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) :
    aeval (r₁ : ℂ) (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ)).charpoly = 0 := by
  rw [charpoly_simpleReducedJacobian_fp₃]
  simp

/-- `r₂` is an eigenvalue of the Jacobian at `FP₃`. -/
theorem aeval_r₂_charpoly_fp₃ (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) :
    aeval (r₂ : ℂ) (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ)).charpoly = 0 := by
  rw [charpoly_simpleReducedJacobian_fp₃]
  simp

/-- **Unconditional instability of `FP₃` (`main.tex` line 216)**: whenever `0 < r₁` or `0 < r₂`,
the mutual-extinction fixed point `FP₃ = (0, 0, Δ)` is never Hurwitz stable. -/
theorem not_isHurwitzStable_fp₃ (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) (hr : 0 < r₁ ∨ 0 < r₂) :
    ¬ (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₃Vec Δ)).IsHurwitzStable := by
  rw [isHurwitzStable_iff_of_charpoly_eq_mul_three (charpoly_simpleReducedJacobian_fp₃ ..)]
  rintro ⟨h1, h2, -⟩
  rcases hr with hr₁ | hr₂ <;> linarith

/-- Exact `2π`-periodic open-interval characterization of `0 < Real.cos θ` (repairing the period
`π k` and closed endpoints `≤` printed in `\eqref{eq:betaCondition}`–`\eqref{eq:etaCondition}`). -/
theorem cos_pos_iff_exists_int (θ : ℝ) :
    0 < Real.cos θ ↔
      ∃ k : ℤ, -Real.pi / 2 + 2 * Real.pi * k < θ ∧ θ < Real.pi / 2 + 2 * Real.pi * k := by
  constructor
  · intro hcos
    let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlow : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hhigh : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hu_low : -Real.pi ≤ θ - 2 * Real.pi * k := by
      have h1 : 2 * Real.pi * k ≤ θ + Real.pi := by
        have := (le_div_iff₀ h2pi).mp hlow
        linarith
      linarith
    have hu_high : θ - 2 * Real.pi * k < Real.pi := by
      have h1 : θ + Real.pi < 2 * Real.pi * ((k : ℝ) + 1) := by
        have := (div_lt_iff₀ h2pi).mp hhigh
        linarith
      linarith
    let u : ℝ := θ - 2 * Real.pi * k
    have hcos_u : 0 < Real.cos u := by
      have hθ : θ = u + (k : ℤ) * (2 * Real.pi) := by dsimp [u]; ring
      rwa [hθ, Real.cos_add_int_mul_two_pi] at hcos
    have hu1 : -Real.pi / 2 < u := by
      by_contra hle
      push Not at hle
      have hneg_cos : Real.cos (-u) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      rw [Real.cos_neg] at hneg_cos
      linarith
    have hu2 : u < Real.pi / 2 := by
      by_contra hle
      push Not at hle
      have hpos_cos : Real.cos u ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    exact ⟨k, by dsimp [u] at hu1; linarith, by dsimp [u] at hu2; linarith⟩
  · rintro ⟨k, hlow, hhigh⟩
    let u : ℝ := θ - 2 * Real.pi * k
    have hθ : θ = u + (k : ℤ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hθ, Real.cos_add_int_mul_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩

/-- **Exact Hurwitz stability criterion at `FP₁`**: for `0 < r₁` and `0 < γ₁`, the Jacobian at
`FP₁ = (1, 0, Δ)` is Hurwitz stable if and only if `r₂ / (1 + Real.sin Δ / 2) < β₁` and
`0 < Real.cos (φ - Δ)`. -/
theorem isHurwitzStable_fp₁_iff (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) (hr₁ : 0 < r₁) (hγ₁ : 0 < γ₁) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ)).IsHurwitzStable ↔
      r₂ / (1 + Real.sin Δ / 2) < β₁ ∧ 0 < Real.cos (φ - Δ) := by
  rw [isHurwitzStable_iff_of_charpoly_eq_mul_three (charpoly_simpleReducedJacobian_fp₁ ..)]
  have hden : 0 < 1 + Real.sin Δ / 2 := by linarith [Real.neg_one_le_sin Δ]
  have h1 : -r₁ < 0 := neg_lt_zero.mpr hr₁
  have h2 : (1 / 2) * (-2 * β₁ - β₁ * Real.sin Δ + 2 * r₂) < 0 ↔
      r₂ / (1 + Real.sin Δ / 2) < β₁ := by
    rw [div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  have h3 : -γ₁ * Real.cos (φ - Δ) < 0 ↔ 0 < Real.cos (φ - Δ) := by
    constructor <;> intro h <;> nlinarith
  simp only [h1, true_and, h2, h3]

/-- **Exact Hurwitz stability criterion at `FP₂`**: for `0 < r₂` and `0 < γ₂`, the Jacobian at
`FP₂ = (0, 1, Δ)` is Hurwitz stable if and only if `r₁ / (1 - Real.sin Δ / 2) < β₂` and
`0 < Real.cos (ψ + Δ)`. -/
theorem isHurwitzStable_fp₂_iff (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ) (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ)).IsHurwitzStable ↔
      r₁ / (1 - Real.sin Δ / 2) < β₂ ∧ 0 < Real.cos (ψ + Δ) := by
  rw [isHurwitzStable_iff_of_charpoly_eq_mul_three (charpoly_simpleReducedJacobian_fp₂ ..)]
  have hden : 0 < 1 - Real.sin Δ / 2 := by linarith [Real.sin_le_one Δ]
  have h2 : -r₂ < 0 := neg_lt_zero.mpr hr₂
  have h1 : (1 / 2) * (-2 * β₂ + β₂ * Real.sin Δ + 2 * r₁) < 0 ↔
      r₁ / (1 - Real.sin Δ / 2) < β₂ := by
    rw [div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  have h3 : -γ₂ * Real.cos (ψ + Δ) < 0 ↔ 0 < Real.cos (ψ + Δ) := by
    constructor <;> intro h <;> nlinarith
  simp only [h2, true_and, h1, h3]

/-- Repaired `2π`-periodic open-interval form of the `FP₁` Hurwitz stability criterion
(`\eqref{eq:betaCondition}`). -/
theorem isHurwitzStable_fp₁_iff_exists_int (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ)
    (hr₁ : 0 < r₁) (hγ₁ : 0 < γ₁) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ)).IsHurwitzStable ↔
      r₂ / (1 + Real.sin Δ / 2) < β₁ ∧
        ∃ k : ℤ, -Real.pi / 2 + 2 * Real.pi * k < φ - Δ ∧
          φ - Δ < Real.pi / 2 + 2 * Real.pi * k := by
  rw [isHurwitzStable_fp₁_iff r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ hr₁ hγ₁, cos_pos_iff_exists_int]

/-- Repaired `2π`-periodic open-interval form of the `FP₂` Hurwitz stability criterion
(`\eqref{eq:etaCondition}`). -/
theorem isHurwitzStable_fp₂_iff_exists_int (r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ : ℝ)
    (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂) :
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ)).IsHurwitzStable ↔
      r₁ / (1 - Real.sin Δ / 2) < β₂ ∧
        ∃ k : ℤ, -Real.pi / 2 + 2 * Real.pi * k < ψ + Δ ∧
          ψ + Δ < Real.pi / 2 + 2 * Real.pi * k := by
  rw [isHurwitzStable_fp₂_iff r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ hr₂ hγ₂, cos_pos_iff_exists_int]

/-- At the closed-form centroid fixed point `Δ₁* = centroidFixedPoint ...` of `FP₁`, whenever
`0 < γ₁ ^ 2 - μ ^ 2` and `μ ≠ γ₁ * sin φ`, the phase-stability inequality `0 < cos (φ - Δ₁*)`
holds automatically, reducing Hurwitz stability of `FP₁` solely to
`r₂ / (1 + Real.sin Δ₁* / 2) < β₁`. -/
theorem isHurwitzStable_fp₁_at_centroidFixedPoint_iff (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (hr₁ : 0 < r₁) (hγ₁ : 0 < γ₁) (hμ : μ ≠ γ₁ * Real.sin φ) (hK : 0 < γ₁ ^ 2 - μ ^ 2) :
    let Δ₁ := centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
      (centroidSinCoeff γ₁ γ₂ φ ψ 1 0)
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₁Vec Δ₁)).IsHurwitzStable ↔
      r₂ / (1 + Real.sin Δ₁ / 2) < β₁ := by
  dsimp only
  set Δ₁ := centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
    (centroidSinCoeff γ₁ γ₂ φ ψ 1 0)
  rw [isHurwitzStable_fp₁_iff r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ₁ hr₁ hγ₁]
  have hderiv := neg_sin_mul_sub_cos_mul_centroidFixedPoint
    (μ := μ) (C := centroidCosCoeff γ₁ γ₂ φ ψ 1 0) (S := centroidSinCoeff γ₁ γ₂ φ ψ 1 0)
    (by rwa [centroidSinCoeff_fp₁]) (by rw [centroidDiscriminant_fp₁]; exact hK.le)
  have htrig := neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos γ₁ γ₂ φ ψ 1 0 Δ₁
  have hcos_eq : γ₁ * Real.cos (φ - Δ₁) = Real.sqrt (γ₁ ^ 2 - μ ^ 2) := by
    rw [centroidDiscriminant_fp₁] at hderiv
    linarith
  have hcos_pos : 0 < Real.cos (φ - Δ₁) := by
    have hsqrt : 0 < Real.sqrt (γ₁ ^ 2 - μ ^ 2) := Real.sqrt_pos.mpr hK
    nlinarith
  simp [hcos_pos]

/-- At the closed-form centroid fixed point `Δ₂* = centroidFixedPoint ...` of `FP₂`, whenever
`0 < γ₂ ^ 2 - μ ^ 2` and `μ + γ₂ * sin ψ ≠ 0`, the phase-stability inequality `0 < cos (ψ + Δ₂*)`
holds automatically, reducing Hurwitz stability of `FP₂` solely to
`r₁ / (1 - Real.sin Δ₂* / 2) < β₂`. -/
theorem isHurwitzStable_fp₂_at_centroidFixedPoint_iff (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ : ℝ)
    (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂) (hμ : μ + γ₂ * Real.sin ψ ≠ 0) (hK : 0 < γ₂ ^ 2 - μ ^ 2) :
    let Δ₂ := centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 1)
    (simpleReducedJacobian r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ (fp₂Vec Δ₂)).IsHurwitzStable ↔
      r₁ / (1 - Real.sin Δ₂ / 2) < β₂ := by
  dsimp only
  set Δ₂ := centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
    (centroidSinCoeff γ₁ γ₂ φ ψ 0 1)
  rw [isHurwitzStable_fp₂_iff r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ₂ hr₂ hγ₂]
  have hμS : μ ≠ centroidSinCoeff γ₁ γ₂ φ ψ 0 1 := by
    rw [centroidSinCoeff_fp₂]
    intro h
    apply hμ
    linarith
  have hderiv := neg_sin_mul_sub_cos_mul_centroidFixedPoint
    (μ := μ) (C := centroidCosCoeff γ₁ γ₂ φ ψ 0 1) (S := centroidSinCoeff γ₁ γ₂ φ ψ 0 1)
    hμS (by rw [centroidDiscriminant_fp₂]; exact hK.le)
  have htrig := neg_sinCoeff_mul_sin_sub_cosCoeff_mul_cos γ₁ γ₂ φ ψ 0 1 Δ₂
  have hcos_eq : γ₂ * Real.cos (ψ + Δ₂) = Real.sqrt (γ₂ ^ 2 - μ ^ 2) := by
    rw [centroidDiscriminant_fp₂] at hderiv
    linarith
  have hcos_pos : 0 < Real.cos (ψ + Δ₂) := by
    have hsqrt : 0 < Real.sqrt (γ₂ ^ 2 - μ ^ 2) := Real.sqrt_pos.mpr hK
    nlinarith
  simp [hcos_pos]

/-- **Nonlinear local exponential stability of `FP₁`**: under the sharp Hurwitz conditions
`0 < r₁`, `0 < γ₁`, `r₂ / (1 + Real.sin Δ / 2) < β₁`, and `0 < Real.cos (φ - Δ)` at a centroid
equilibrium `Δ`, for every prescribed radius `r > 0`, trajectories of `simpleReducedVecField`
starting sufficiently close to `FP₁ = (1, 0, Δ)` stay in the `r`-ball and decay exponentially
to `FP₁`. -/
theorem exists_ball_localExpDecay_fp₁ (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ r : ℝ)
    (hr : 0 < r) (hr₁ : 0 < r₁) (hγ₁ : 0 < γ₁)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 1 0)
      (centroidSinCoeff γ₁ γ₂ φ ψ 1 0) Δ = 0)
    (hβ₁ : r₂ / (1 + Real.sin Δ / 2) < β₁) (hcos : 0 < Real.cos (φ - Δ)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (x t))
            (Set.Ici 0) t) →
        ‖x 0 - fp₁Vec Δ‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - fp₁Vec Δ‖ < r ∧
          ‖x t - fp₁Vec Δ‖ ≤ K * Real.exp (-α * t) * ‖x 0 - fp₁Vec Δ‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (simpleReducedVecField_fp₁_eq_zero r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ hΔ)
    (hasFDerivAt_simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₁Vec Δ))
    ((isHurwitzStable_fp₁_iff r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ hr₁ hγ₁).mpr ⟨hβ₁, hcos⟩)

/-- **Nonlinear local exponential stability of `FP₂`**: under the sharp Hurwitz conditions
`0 < r₂`, `0 < γ₂`, `r₁ / (1 - Real.sin Δ / 2) < β₂`, and `0 < Real.cos (ψ + Δ)` at a centroid
equilibrium `Δ`, for every prescribed radius `r > 0`, trajectories of `simpleReducedVecField`
starting sufficiently close to `FP₂ = (0, 1, Δ)` stay in the `r`-ball and decay exponentially
to `FP₂`. -/
theorem exists_ball_localExpDecay_fp₂ (r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ r : ℝ)
    (hr : 0 < r) (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 1) Δ = 0)
    (hβ₂ : r₁ / (1 - Real.sin Δ / 2) < β₂) (hcos : 0 < Real.cos (ψ + Δ)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (x t))
            (Set.Ici 0) t) →
        ‖x 0 - fp₂Vec Δ‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - fp₂Vec Δ‖ < r ∧
          ‖x t - fp₂Vec Δ‖ ≤ K * Real.exp (-α * t) * ‖x 0 - fp₂Vec Δ‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (simpleReducedVecField_fp₂_eq_zero r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ Δ hΔ)
    (hasFDerivAt_simpleReducedVecField r₁ r₂ β₁ β₂ μ γ₁ γ₂ φ ψ (fp₂Vec Δ))
    ((isHurwitzStable_fp₂_iff r₁ r₂ β₁ β₂ γ₁ γ₂ φ ψ Δ hr₂ hγ₂).mpr ⟨hβ₂, hcos⟩)

/-- **Erratum #2 counterexample (`main.tex` lines 211–215, arXiv:2212.07029v1)**: for genuine
equilibria `FP₁ = (1, 0, 0)` with positive Section 3 parameters (`r₁ = 3, r₂ = 5/2, β₁ = 3,
β₂ = 2, γ₁ = 1, γ₂ = 1, ψ = 0`):
1. At `k = 1` with `φ = π, μ = 0`, all printed inequalities in `\eqref{eq:betaCondition}` hold
   (`β₁ > r₂ / (1 + sin 0 / 2)` and `-π/2 + π * 1 ≤ φ - 0 ≤ π/2 + π * 1`), yet the third
   eigenvalue is `+1 > 0` and the Jacobian is not Hurwitz stable.
2. At the boundary `k = 0` with `φ = π / 2, μ = -1`, all printed inequalities hold
   (`-π/2 ≤ φ - 0 ≤ π/2`), yet `0` is an eigenvalue of the Jacobian and it is not Hurwitz
   stable. -/
theorem printed_stability_period_pi_discrepancy :
    let J_pi := simpleReducedJacobian 3 (5 / 2) 3 2 1 1 Real.pi 0 (fp₁Vec 0)
    let J_half := simpleReducedJacobian 3 (5 / 2) 3 2 1 1 (Real.pi / 2) 0 (fp₁Vec 0)
    (simpleReducedVecField 3 (5 / 2) 3 2 0 1 1 Real.pi 0 (fp₁Vec 0) = 0 ∧
      (5 / 2 : ℝ) / (1 + Real.sin 0 / 2) < 3 ∧
      -Real.pi / 2 + Real.pi * (1 : ℤ) ≤ Real.pi - 0 ∧
      Real.pi - 0 ≤ Real.pi / 2 + Real.pi * (1 : ℤ) ∧
      aeval (1 : ℂ) J_pi.charpoly = 0 ∧ ¬ J_pi.IsHurwitzStable) ∧
    (simpleReducedVecField 3 (5 / 2) 3 2 (-1) 1 1 (Real.pi / 2) 0 (fp₁Vec 0) = 0 ∧
      (5 / 2 : ℝ) / (1 + Real.sin 0 / 2) < 3 ∧
      -Real.pi / 2 + Real.pi * (0 : ℤ) ≤ Real.pi / 2 - 0 ∧
      Real.pi / 2 - 0 ≤ Real.pi / 2 + Real.pi * (0 : ℤ) ∧
      aeval (0 : ℂ) J_half.charpoly = 0 ∧ ¬ J_half.IsHurwitzStable) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine simpleReducedVecField_fp₁_eq_zero 3 (5 / 2) 3 2 0 1 1 Real.pi 0 0 ?_
    rw [centroidODE_coeffs_eq]
    simp
  · norm_num [Real.sin_zero]
  · push_cast; linarith
  · push_cast; linarith
  · rw [charpoly_simpleReducedJacobian_fp₁]
    simp
  · rw [isHurwitzStable_fp₁_iff 3 (5 / 2) 3 2 1 1 Real.pi 0 0 (by norm_num) (by norm_num)]
    simp
  · refine simpleReducedVecField_fp₁_eq_zero 3 (5 / 2) 3 2 (-1) 1 1 (Real.pi / 2) 0 0 ?_
    rw [centroidODE_coeffs_eq]
    simp
  · norm_num [Real.sin_zero]
  · push_cast; linarith
  · push_cast; linarith
  · rw [charpoly_simpleReducedJacobian_fp₁]
    simp
  · rw [isHurwitzStable_fp₁_iff 3 (5 / 2) 3 2 1 1 (Real.pi / 2) 0 0 (by norm_num) (by norm_num)]
    simp

/-! ### 5. Section 3 Benchmark Non-Vacuity Witness -/

/-- Concrete two-population benchmark network on `Fin 2 ⊕ Fin 2` with an intra-population edge in
each population and two inter-population cross-edges (`d_T^{(12)} = d_T^{(21)} = 2`). -/
def section3BenchmarkGraph : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [eq_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

private lemma section3BenchmarkGraph_adj_inl_inr (i j : Fin 2) :
    section3BenchmarkGraph.Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by rfl

/-- Concrete intrinsic frequency profile `ω : Fin 2 ⊕ Fin 2 → ℝ` taking values `7 / 10` on `V₁` and
`1 / 2` on `V₂` (both in `[0, 1]`), with mean-frequency difference `μ = 1 / 5 = 0.2`. -/
noncomputable def section3BenchmarkFreq : Fin 2 ⊕ Fin 2 → ℝ :=
  twoClusterPhase (7 / 10) (1 / 2)

private lemma freqDiff_twoClusterPhase {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G : SimpleGraph (V₁ ⊕ V₂)) (c₁ c₂ : ℝ) :
    freqDiff (twoClusterPhase (V₁ := V₁) (V₂ := V₂) c₁ c₂) = c₁ - c₂ := by
  have h := dotProduct_twoClusterProj_twoClusterOmega G
    (twoClusterPhase (V₁ := V₁) (V₂ := V₂) c₁ c₂) 0 0 0 0 1 1 0
  have homega : twoClusterOmega G (twoClusterPhase (V₁ := V₁) (V₂ := V₂) c₁ c₂) 0 0 0 0 1 1 0 =
      twoClusterPhase (V₁ := V₁) (V₂ := V₂) c₁ c₂ := by
    ext k
    cases k <;> simp
  rw [homega, dotProduct_twoClusterProj_eq_centroidDiff, centroidDiff_twoClusterPhase,
    centroidODE_def, centroidCosCoeff_def, centroidSinCoeff_def] at h
  simpa using h.symm

/-- Mean native frequency difference `μ = 1 / 5` for `section3BenchmarkFreq`. -/
theorem freqDiff_section3BenchmarkFreq :
    freqDiff section3BenchmarkFreq = 1 / 5 := by
  rw [section3BenchmarkFreq, freqDiff_twoClusterPhase section3BenchmarkGraph]
  norm_num

/-- Effective cross-population coupling `γ₁ = 1` on `section3BenchmarkGraph` with `ξ₁₂ = 1`. -/
theorem effCoupling₁_section3BenchmarkGraph :
    effCoupling₁ section3BenchmarkGraph 1 = 1 := by
  classical
  have hcross : ∀ i : Fin 2, crossDegree₁₂ section3BenchmarkGraph i = 1 := by
    intro i
    have h := simplePhaseRHS_twoClusterPhase_eq_twoClusterOmega section3BenchmarkGraph
      0 0 1 1 (Real.pi / 2) 0 0 1 0 0 0 (Sum.inl i)
    simp only [simplePhaseRHS_inl, twoClusterOmega_inl, Pi.zero_apply, zero_add, sub_zero,
      stress₁_apply, one_mul, Real.sin_pi_div_two, Fintype.sum_sum_type,
      twoPopWeightMatrix_def, twoPopFrustrationMatrix_def, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul,
      zero_mul, Finset.sum_const_zero, twoClusterPhase_inl, twoClusterPhase_inr,
      sub_self, mul_one, interAdj₁₂_apply, section3BenchmarkGraph_adj_inl_inr,
      Fin.sum_univ_two] at h
    fin_cases i <;> simpa using h.symm
  have homega : twoClusterOmega section3BenchmarkGraph 0 1 1 (Real.pi / 2) 0 1 0 0 =
      twoClusterPhase 1 0 := by
    ext k
    cases k with
    | inl i => simp [hcross i]
    | inr j => simp
  have hzero : freqDiff (0 : Fin 2 ⊕ Fin 2 → ℝ) = 0 := by
    have h0 : (0 : Fin 2 ⊕ Fin 2 → ℝ) = twoClusterPhase 0 0 := by
      ext k; cases k <;> simp
    rw [h0, freqDiff_twoClusterPhase section3BenchmarkGraph, sub_self]
  have hproj := dotProduct_twoClusterProj_twoClusterOmega section3BenchmarkGraph
    0 1 1 (Real.pi / 2) 0 1 0 0
  rw [homega, dotProduct_twoClusterProj_eq_centroidDiff, centroidDiff_twoClusterPhase,
    hzero, centroidODE_def, centroidCosCoeff_fp₁, centroidSinCoeff_fp₁] at hproj
  simpa using hproj.symm

/-- Effective cross-population coupling `γ₂ = 1` on `section3BenchmarkGraph` with `ξ₂₁ = 1`. -/
theorem effCoupling₂_section3BenchmarkGraph :
    effCoupling₂ section3BenchmarkGraph 1 = 1 := by
  rw [effCoupling₂_def, totalCrossDegree₂₁_eq_totalCrossDegree₁₂]
  simpa only [effCoupling₁_def, Fintype.card_fin] using effCoupling₁_section3BenchmarkGraph

/-- **Section 3 benchmark non-vacuity witness (`main.tex` line 218, Figure 1(a))**: on the concrete
two-population network `section3BenchmarkGraph` with `section3BenchmarkFreq` (`ω_k ∈ [0, 1]`,
`γ₁ = γ₂ = 1`, `μ = 1/5`, `φ = 1/5`, `ψ = 0`, `r₁ = 3`, `r₂ = 5/2`, `β₂ = 2`, `β₁ = 3`), the
closed-form equilibrium `FP₁ = (1, 0, Δ*)` is simultaneously a fixed point, Hurwitz stable, and
nonlinearly locally exponentially stable in every prescribed ball `r > 0`, whereas `FP₃` is
unstable. -/
theorem section3_benchmark_fp₁_exponentially_stable {r : ℝ} (hr : 0 < r) :
    let γ₁ := effCoupling₁ section3BenchmarkGraph 1
    let γ₂ := effCoupling₂ section3BenchmarkGraph 1
    let μ := freqDiff section3BenchmarkFreq
    let Δstar := centroidFixedPoint μ
      (centroidCosCoeff γ₁ γ₂ (1 / 5) 0 1 0) (centroidSinCoeff γ₁ γ₂ (1 / 5) 0 1 0)
    (∀ k, section3BenchmarkFreq k ∈ Set.Icc (0 : ℝ) 1) ∧
    γ₁ = 1 ∧ γ₂ = 1 ∧ μ = 1 / 5 ∧
    simpleReducedVecField 3 (5 / 2) 3 2 μ γ₁ γ₂ (1 / 5) 0 (fp₁Vec Δstar) = 0 ∧
    (simpleReducedJacobian 3 (5 / 2) 3 2 γ₁ γ₂ (1 / 5) 0 (fp₁Vec Δstar)).IsHurwitzStable ∧
    (∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (simpleReducedVecField 3 (5 / 2) 3 2 μ γ₁ γ₂ (1 / 5) 0 (x t)) (Set.Ici 0) t) →
        ‖x 0 - fp₁Vec Δstar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - fp₁Vec Δstar‖ < r ∧
          ‖x t - fp₁Vec Δstar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - fp₁Vec Δstar‖) ∧
    ¬ (simpleReducedJacobian 3 (5 / 2) 3 2 γ₁ γ₂ (1 / 5) 0 (fp₃Vec Δstar)).IsHurwitzStable := by
  dsimp only
  have hγ₁ : effCoupling₁ section3BenchmarkGraph 1 = 1 := effCoupling₁_section3BenchmarkGraph
  have hγ₂ : effCoupling₂ section3BenchmarkGraph 1 = 1 := effCoupling₂_section3BenchmarkGraph
  have hμ : freqDiff section3BenchmarkFreq = 1 / 5 := freqDiff_section3BenchmarkFreq
  have hω : ∀ k, section3BenchmarkFreq k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    cases k <;> simp only [section3BenchmarkFreq, twoClusterPhase_inl, twoClusterPhase_inr,
      Set.mem_Icc] <;> norm_num
  rw [hγ₁, hγ₂, hμ]
  set Δstar := centroidFixedPoint (1 / 5)
    (centroidCosCoeff 1 1 (1 / 5) 0 1 0) (centroidSinCoeff 1 1 (1 / 5) 0 1 0)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin_pos : 0 < Real.sin (1 / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hsin_lt : Real.sin (1 / 5) < 1 / 5 := Real.sin_lt (by norm_num)
  have hcos_pos : 0 < Real.cos (1 / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hμ_ne : (1 / 5 : ℝ) ≠ 1 * Real.sin (1 / 5) := by linarith
  have hK_pos : (0 : ℝ) < 1 ^ 2 - (1 / 5) ^ 2 := by norm_num
  have hsqrt_lt : Real.sqrt (1 ^ 2 - (1 / 5) ^ 2) < Real.cos (1 / 5) := by
    have hsq : Real.sqrt (1 ^ 2 - (1 / 5) ^ 2) ^ 2 < Real.cos (1 / 5) ^ 2 := by
      rw [Real.sq_sqrt hK_pos.le]
      have hsin_sq : Real.sin (1 / 5) ^ 2 < (1 / 5) ^ 2 := by nlinarith
      linarith [Real.sin_sq_add_cos_sq (1 / 5)]
    nlinarith [Real.sqrt_nonneg (1 ^ 2 - (1 / 5) ^ 2)]
  set η : ℝ := (1 * Real.cos (1 / 5) - Real.sqrt (1 ^ 2 - (1 / 5) ^ 2)) /
    (1 / 5 - 1 * Real.sin (1 / 5))
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  have hΔstar_eq : Δstar = 2 * Real.arctan η := centroidFixedPoint_fp₁ (1 / 5) 1 1 (1 / 5) 0
  have hsin_Δstar_pos : 0 < Real.sin Δstar := by
    rw [hΔstar_eq, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    positivity
  have hβ₁ : (5 / 2 : ℝ) / (1 + Real.sin Δstar / 2) < 3 := by
    have hdiv_pos : 0 < 1 + Real.sin Δstar / 2 := by linarith
    rw [div_lt_iff₀ hdiv_pos]
    linarith
  have hfp₁_zero :
      simpleReducedVecField 3 (5 / 2) 3 2 (1 / 5) 1 1 (1 / 5) 0 (fp₁Vec Δstar) = 0 :=
    simpleReducedVecField_fp₁_centroidFixedPoint_eq_zero
      3 (5 / 2) 3 2 (1 / 5) 1 1 (1 / 5) 0 hμ_ne hK_pos.le
  have hfp₁_hurwitz :
      (simpleReducedJacobian 3 (5 / 2) 3 2 1 1 (1 / 5) 0 (fp₁Vec Δstar)).IsHurwitzStable :=
    (isHurwitzStable_fp₁_at_centroidFixedPoint_iff
      3 (5 / 2) 3 2 (1 / 5) 1 1 (1 / 5) 0 (by norm_num) (by norm_num) hμ_ne hK_pos).mpr hβ₁
  have hfp₁_cos : 0 < Real.cos (1 / 5 - Δstar) :=
    ((isHurwitzStable_fp₁_iff
      3 (5 / 2) 3 2 1 1 (1 / 5) 0 Δstar (by norm_num) (by norm_num)).mp hfp₁_hurwitz).2
  have hfp₁_decay := exists_ball_localExpDecay_fp₁
    3 (5 / 2) 3 2 (1 / 5) 1 1 (1 / 5) 0 Δstar r hr (by norm_num) (by norm_num)
    (centroidODE_centroidFixedPoint
      (by rwa [centroidSinCoeff_fp₁]) (by rw [centroidDiscriminant_fp₁]; exact hK_pos.le))
    hβ₁ hfp₁_cos
  have hfp₃_unstab :
      ¬ (simpleReducedJacobian 3 (5 / 2) 3 2 1 1 (1 / 5) 0 (fp₃Vec Δstar)).IsHurwitzStable :=
    not_isHurwitzStable_fp₃ 3 (5 / 2) 3 2 1 1 (1 / 5) 0 Δstar (Or.inl (by norm_num))
  exact ⟨hω, rfl, rfl, rfl, hfp₁_zero, hfp₁_hurwitz, hfp₁_decay, hfp₃_unstab⟩

end Papers.arxiv_2212_07029
