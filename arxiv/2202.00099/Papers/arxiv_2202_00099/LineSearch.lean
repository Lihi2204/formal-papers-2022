module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v2), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Univariate Line Search, Quadratic Least-Squares Fit, and Maximum Step Rate

This module formalizes Section 4.1.3 ("Determining Step Lengths") of Andersen, Chiarandini, and
Debrabant (`arXiv:2202.00099v2`), covering:

1. The univariate line-search objective $y(\alpha) = F(x + \alpha d)$ and its quadratic surrogate
   $\hat{y}(\alpha) = \beta_0 + \beta_1 \alpha + \beta_2 \alpha^2$, together with exact global
   minimization for $\beta_2 > 0$ and unboundedness below for $\beta_2 < 0$.
2. The equally spaced sample grid $\alpha_k = k \cdot (\ell / n)$, unique $3$-point quadratic
   interpolation on $\{0, \ell / 2, \ell\}$, general discrete least-squares quadratic fitting on
   arbitrarily many points via the normal equations $(A^{\top} A)\beta = A^{\top} y$ (including
   positive definiteness and uniqueness whenever at least three sample points are distinct), and
   the paper's step-selection rule with sample-minimum fallback.
3. Box-clamped rays and Algorithm 1 (`DetermineMaxStepRate`), including a formal counterexample
   showing that the literal universal quantifier in the pseudocode misses single-origin generation
   constraint violations, finite-horizon attainment of all-bounds-binding under nonvanishing
   directions, and a repaired bisection loop with proved feasibility and tightness invariants.

## Main declarations

- `TrafficDODE.lineSearchFun`, `TrafficDODE.quadPoly`, `TrafficDODE.quadMinPoint`
- `TrafficDODE.quadPoly_eq_min_add_sq`, `TrafficDODE.isMin_quadPoly_of_pos`,
  `TrafficDODE.quadPoly_min_unique`, `TrafficDODE.not_exists_global_min_quadPoly_of_neg`
- `TrafficDODE.sampleGrid`, `TrafficDODE.threePointQuadCoeffs`,
  `TrafficDODE.threePointQuadCoeffs_unique`, `TrafficDODE.threePointQuadCoeffs_isLeastSquares`
- `TrafficDODE.quadLeastSquaresError`, `TrafficDODE.quadDesignMatrix`,
  `TrafficDODE.isMin_quadLeastSquaresError_iff_normalEq`,
  `TrafficDODE.posDef_normalMatrix_of_three_distinct`,
  `TrafficDODE.existsUnique_isMin_quadLeastSquaresError_of_three_distinct`
- `TrafficDODE.selectQuadStep`, `TrafficDODE.selectQuadStep_of_pos`,
  `TrafficDODE.exists_eq_selectQuadStep_min_of_nonpos`
- `TrafficDODE.clampBox`, `TrafficDODE.clampedRay`, `TrafficDODE.AllBoundsBinding`
- `TrafficDODE.Alg1ViolatesLiteral`, `TrafficDODE.Alg1ViolatesAny`,
  `TrafficDODE.exists_alg1_literal_misses_violation`,
  `TrafficDODE.exists_allBoundsBinding_clampedRay`
- `TrafficDODE.repairedMaxStepRate`, `TrafficDODE.repairedMaxStepRate_spec`,
  `TrafficDODE.repairedMaxStepRate_alg1_spec`

## Source correspondence

- Section 4.1.3, Eqs. (15)–(16): `lineSearchFun`, `quadPoly`, `quadMinPoint`.
- Section 4.1.3, Eq. (17) (sample grid & quadratic regression): `sampleGrid`,
  `threePointQuadCoeffs`,
  `quadLeastSquaresError`, `quadDesignMatrix`, `selectQuadStep`.
- Section 4.1.3, Algorithm 1 (`DetermineMaxStepRate`): `clampBox`, `clampedRay`, `AllBoundsBinding`,
  `Alg1ViolatesLiteral`, `Alg1ViolatesAny`, `repairedMaxStepRate`.

## Formalization notes

In `arXiv:2202.00099v2`, Section 4.1.3, Algorithm 1 (`DetermineMaxStepRate`) writes the generation
constraint violation test with a universal quantifier over all origins $i \in O$ instead of an
existential quantifier. Under the literal condition, backtracking is skipped when some origin
exceeds $o_i$ while another origin remains feasible, contrary to the generation constraints
(Eq. (7)) and the return comment. `exists_alg1_literal_misses_violation`
exhibits a two-origin counterexample, and `repairedMaxStepRate_spec` proves correctness of the
repaired existential test.
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

open scoped Matrix BigOperators

/-! ### Section 1: Univariate Line Search and Quadratic Estimator -/

/-- Univariate line-search objective $y(\alpha) = F(x + \alpha \cdot d)$ along direction $d$
from base point $x$. -/
def lineSearchFun {ι : Type*} (F : (ι → ℝ) → ℝ) (x d : ι → ℝ) (α : ℝ) : ℝ :=
  F (x + α • d)

lemma lineSearchFun_def {ι : Type*} (F : (ι → ℝ) → ℝ) (x d : ι → ℝ) (α : ℝ) :
    lineSearchFun F x d α = F (x + α • d) := rfl

@[simp, grind =]
lemma lineSearchFun_zero {ι : Type*} (F : (ι → ℝ) → ℝ) (x d : ι → ℝ) :
    lineSearchFun F x d 0 = F x := by
  simp [lineSearchFun]

/-- Quadratic polynomial estimator $\hat{y}(\alpha) = \beta_0 + \beta_1 \alpha + \beta_2 \alpha^2$.
-/
def quadPoly (β₀ β₁ β₂ α : ℝ) : ℝ :=
  β₀ + β₁ * α + β₂ * α ^ 2

lemma quadPoly_def (β₀ β₁ β₂ α : ℝ) :
    quadPoly β₀ β₁ β₂ α = β₀ + β₁ * α + β₂ * α ^ 2 := rfl

@[simp, grind =]
lemma quadPoly_zero (β₀ β₁ β₂ : ℝ) : quadPoly β₀ β₁ β₂ 0 = β₀ := by
  simp [quadPoly]

/-- Stationary point $-\beta_1 / (2 \beta_2)$ of the quadratic polynomial
$\beta_0 + \beta_1 \alpha + \beta_2 \alpha^2$. -/
noncomputable def quadMinPoint (β₁ β₂ : ℝ) : ℝ :=
  -β₁ / (2 * β₂)

lemma quadMinPoint_def (β₁ β₂ : ℝ) : quadMinPoint β₁ β₂ = -β₁ / (2 * β₂) := rfl

/-- Completing the square around `quadMinPoint β₁ β₂` when `β₂ ≠ 0`. -/
theorem quadPoly_eq_min_add_sq {β₀ β₁ β₂ : ℝ} (hβ₂ : β₂ ≠ 0) (α : ℝ) :
    quadPoly β₀ β₁ β₂ α =
      quadPoly β₀ β₁ β₂ (quadMinPoint β₁ β₂) + β₂ * (α - quadMinPoint β₁ β₂) ^ 2 := by
  unfold quadPoly quadMinPoint
  field_simp [hβ₂]
  ring

/-- For a strictly convex quadratic (`0 < β₂`), `quadMinPoint β₁ β₂` is a global minimizer. -/
theorem isMin_quadPoly_of_pos {β₀ β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) :
    quadPoly β₀ β₁ β₂ (quadMinPoint β₁ β₂) ≤ quadPoly β₀ β₁ β₂ α := by
  rw [quadPoly_eq_min_add_sq hβ₂.ne' α]
  have hsq : 0 ≤ β₂ * (α - quadMinPoint β₁ β₂) ^ 2 := by positivity
  linarith

/-- For a strictly convex quadratic (`0 < β₂`), `quadMinPoint β₁ β₂` is the unique global
minimizer. -/
theorem quadPoly_min_unique {β₀ β₁ β₂ α : ℝ} (hβ₂ : 0 < β₂)
    (hmin : ∀ t, quadPoly β₀ β₁ β₂ α ≤ quadPoly β₀ β₁ β₂ t) :
    α = quadMinPoint β₁ β₂ := by
  have hle : quadPoly β₀ β₁ β₂ α ≤ quadPoly β₀ β₁ β₂ (quadMinPoint β₁ β₂) :=
    hmin (quadMinPoint β₁ β₂)
  rw [quadPoly_eq_min_add_sq hβ₂.ne' α] at hle
  have hnonpos : β₂ * (α - quadMinPoint β₁ β₂) ^ 2 ≤ 0 := by linarith
  have hsq : (α - quadMinPoint β₁ β₂) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos hβ₂
  have hzero : α - quadMinPoint β₁ β₂ = 0 := by
    nlinarith [sq_nonneg (α - quadMinPoint β₁ β₂)]
  linarith

/-- When `β₂ < 0`, the quadratic polynomial is unbounded below and admits no global minimum,
justifying the fallback to the best evaluated sample point. -/
theorem not_exists_global_min_quadPoly_of_neg {β₀ β₁ β₂ : ℝ} (hβ₂ : β₂ < 0) :
    ¬ ∃ α₀ : ℝ, ∀ α : ℝ, quadPoly β₀ β₁ β₂ α₀ ≤ quadPoly β₀ β₁ β₂ α := by
  rintro ⟨α₀, hα₀⟩
  let m := quadMinPoint β₁ β₂
  let r := |α₀ - m| + 1
  have hr : |α₀ - m| < r := by dsimp [r]; linarith
  have hsq_lt : (α₀ - m) ^ 2 < r ^ 2 := by
    have h1 : (α₀ - m) ^ 2 = |α₀ - m| ^ 2 := (sq_abs (α₀ - m)).symm
    have h2 : 0 ≤ |α₀ - m| := abs_nonneg _
    nlinarith
  have hle := hα₀ (m + r)
  rw [quadPoly_eq_min_add_sq hβ₂.ne α₀, quadPoly_eq_min_add_sq hβ₂.ne (m + r)] at hle
  have hsimp : m + r - m = r := by ring
  rw [show m + r - quadMinPoint β₁ β₂ = r from hsimp] at hle
  have hdiff : β₂ * (α₀ - m) ^ 2 ≤ β₂ * r ^ 2 := by
    dsimp [m] at hle ⊢
    linarith
  have hgt : β₂ * r ^ 2 < β₂ * (α₀ - m) ^ 2 := mul_lt_mul_of_neg_left hsq_lt hβ₂
  linarith

/-! ### Section 2: Sample Grid, Three-Point Interpolation, and Least-Squares Fit -/

/-- Equally spaced sample grid $\alpha_k = k \cdot (\ell / n)$ for $k \in \{0, \dots, n\}$. -/
noncomputable def sampleGrid (ℓ : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (k : ℝ) * (ℓ / n)

lemma sampleGrid_def (ℓ : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    sampleGrid ℓ n k = (k : ℝ) * (ℓ / n) := rfl

@[simp, grind =]
lemma sampleGrid_zero (ℓ : ℝ) (n : ℕ) : sampleGrid ℓ n 0 = 0 := by
  simp [sampleGrid]

@[simp, grind =]
lemma sampleGrid_last (ℓ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    sampleGrid ℓ n (Fin.last n) = ℓ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold sampleGrid
  simpa using mul_div_cancel₀ ℓ hnR

/-- For `0 < ℓ` and `0 < n`, the sample grid `sampleGrid ℓ n` is strictly increasing. -/
theorem strictMono_sampleGrid {ℓ : ℝ} {n : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n) :
    StrictMono (sampleGrid ℓ n) := by
  intro i j hij
  have hstep : 0 < ℓ / n := div_pos hℓ (Nat.cast_pos.mpr hn)
  have hcast : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
  unfold sampleGrid
  exact mul_lt_mul_of_pos_right hcast hstep

/-- For `0 ≤ ℓ` and `0 < n`, every point of `sampleGrid ℓ n` lies in `[0, ℓ]`. -/
theorem sampleGrid_mem_Icc {ℓ : ℝ} {n : ℕ} (hℓ : 0 ≤ ℓ) (hn : 0 < n) (k : Fin (n + 1)) :
    sampleGrid ℓ n k ∈ Set.Icc 0 ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep : 0 ≤ ℓ / n := div_nonneg hℓ hn_pos.le
  have hk_le : ((k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  constructor
  · unfold sampleGrid
    exact mul_nonneg (Nat.cast_nonneg _) hstep
  · unfold sampleGrid
    calc
      ((k : ℕ) : ℝ) * (ℓ / n) ≤ (n : ℝ) * (ℓ / n) := mul_le_mul_of_nonneg_right hk_le hstep
      _ = ℓ := mul_div_cancel₀ ℓ hn_pos.ne'

/-- Explicit coefficients $(\beta_0, \beta_1, \beta_2)$ of the unique quadratic interpolating
$(0, y_0)$, $(\ell / 2, y_1)$, and $(\ell, y_2)$. -/
noncomputable def threePointQuadCoeffs (ℓ y₀ y₁ y₂ : ℝ) : ℝ × ℝ × ℝ :=
  (y₀, (-3 * y₀ + 4 * y₁ - y₂) / ℓ, (2 * y₀ - 4 * y₁ + 2 * y₂) / ℓ ^ 2)

lemma threePointQuadCoeffs_def (ℓ y₀ y₁ y₂ : ℝ) :
    threePointQuadCoeffs ℓ y₀ y₁ y₂ =
      (y₀, (-3 * y₀ + 4 * y₁ - y₂) / ℓ, (2 * y₀ - 4 * y₁ + 2 * y₂) / ℓ ^ 2) := rfl

@[simp, grind =]
lemma threePointQuadCoeffs_fst (ℓ y₀ y₁ y₂ : ℝ) :
    (threePointQuadCoeffs ℓ y₀ y₁ y₂).1 = y₀ := rfl

/-- The three-point quadratic interpolant evaluates to `y₀` at `0`. -/
@[grind =]
lemma threePointQuadCoeffs_interp_zero (ℓ y₀ y₁ y₂ : ℝ) :
    quadPoly (threePointQuadCoeffs ℓ y₀ y₁ y₂).1
      (threePointQuadCoeffs ℓ y₀ y₁ y₂).2.1
      (threePointQuadCoeffs ℓ y₀ y₁ y₂).2.2 0 = y₀ := by
  simp [threePointQuadCoeffs, quadPoly]

/-- The three-point quadratic interpolant evaluates to `y₁` at `ℓ / 2` for `ℓ ≠ 0`. -/
@[grind =]
lemma threePointQuadCoeffs_interp_half {ℓ : ℝ} (hℓ : ℓ ≠ 0) (y₀ y₁ y₂ : ℝ) :
    quadPoly (threePointQuadCoeffs ℓ y₀ y₁ y₂).1
      (threePointQuadCoeffs ℓ y₀ y₁ y₂).2.1
      (threePointQuadCoeffs ℓ y₀ y₁ y₂).2.2 (ℓ / 2) = y₁ := by
  dsimp [threePointQuadCoeffs, quadPoly]
  field_simp [hℓ]
  ring

/-- The three-point quadratic interpolant evaluates to `y₂` at `ℓ` for `ℓ ≠ 0`. -/
@[grind =]
lemma threePointQuadCoeffs_interp_full {ℓ : ℝ} (hℓ : ℓ ≠ 0) (y₀ y₁ y₂ : ℝ) :
    quadPoly (threePointQuadCoeffs ℓ y₀ y₁ y₂).1
      (threePointQuadCoeffs ℓ y₀ y₁ y₂).2.1
      (threePointQuadCoeffs ℓ y₀ y₁ y₂).2.2 ℓ = y₂ := by
  dsimp [threePointQuadCoeffs, quadPoly]
  field_simp [hℓ]
  ring

/-- Uniqueness of the three-point quadratic interpolant at `0`, `ℓ / 2`, and `ℓ` for `ℓ ≠ 0`. -/
theorem threePointQuadCoeffs_unique {ℓ y₀ y₁ y₂ β₀ β₁ β₂ : ℝ} (hℓ : ℓ ≠ 0)
    (h0 : quadPoly β₀ β₁ β₂ 0 = y₀)
    (h1 : quadPoly β₀ β₁ β₂ (ℓ / 2) = y₁)
    (h2 : quadPoly β₀ β₁ β₂ ℓ = y₂) :
    (β₀, β₁, β₂) = threePointQuadCoeffs ℓ y₀ y₁ y₂ := by
  simp only [quadPoly, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
  simp only [quadPoly] at h1 h2
  have hβ₀ : β₀ = y₀ := h0
  subst hβ₀
  have hβ₁ : β₁ = (-3 * β₀ + 4 * y₁ - y₂) / ℓ := by
    field_simp [hℓ]
    linarith [h1, h2]
  have hβ₂ : β₂ = (2 * β₀ - 4 * y₁ + 2 * y₂) / ℓ ^ 2 := by
    field_simp [hℓ]
    linarith [h1, h2]
  simp [threePointQuadCoeffs, hβ₁, hβ₂]

/-- Discrete least-squares residual sum of squares for fitting
$\hat{y}(\alpha) = \beta_0 + \beta_1 \alpha + \beta_2 \alpha^2$ to sample pairs
$(\alpha_k, y_k)$ for $k \in \mathrm{Fin}(n + 1)$. -/
def quadLeastSquaresError {n : ℕ} (α y : Fin (n + 1) → ℝ) (β : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (quadPoly (β 0) (β 1) (β 2) (α k) - y k) ^ 2

lemma quadLeastSquaresError_def {n : ℕ} (α y : Fin (n + 1) → ℝ) (β : Fin 3 → ℝ) :
    quadLeastSquaresError α y β =
      ∑ k : Fin (n + 1), (quadPoly (β 0) (β 1) (β 2) (α k) - y k) ^ 2 := rfl

/-- Nonnegativity of the discrete quadratic least-squares residual sum of squares. -/
lemma quadLeastSquaresError_nonneg {n : ℕ} (α y : Fin (n + 1) → ℝ) (β : Fin 3 → ℝ) :
    0 ≤ quadLeastSquaresError α y β := by
  unfold quadLeastSquaresError
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vandermonde design matrix $A_{kj} = \alpha_k^j$ for quadratic regression over `Fin (n + 1)`. -/
def quadDesignMatrix {n : ℕ} (α : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin 3) ℝ :=
  Matrix.of fun k (j : Fin 3) ↦ (α k) ^ (j : ℕ)

lemma quadDesignMatrix_def {n : ℕ} (α : Fin (n + 1) → ℝ) :
    quadDesignMatrix α = Matrix.of fun k (j : Fin 3) ↦ (α k) ^ (j : ℕ) := rfl

@[simp, grind =]
lemma quadDesignMatrix_apply {n : ℕ} (α : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (j : Fin 3) :
    quadDesignMatrix α k j = (α k) ^ (j : ℕ) := rfl

/-- Evaluation of `quadDesignMatrix α *ᵥ β` at sample index `k` equals `quadPoly` at `α k`. -/
@[simp, grind =]
lemma quadDesignMatrix_mulVec {n : ℕ} (α : Fin (n + 1) → ℝ) (β : Fin 3 → ℝ) (k : Fin (n + 1)) :
    (quadDesignMatrix α *ᵥ β) k = quadPoly (β 0) (β 1) (β 2) (α k) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quadDesignMatrix_apply, quadPoly,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  ring

/-- On the three-point sample grid `sampleGrid ℓ 2` (`0`, `ℓ / 2`, `ℓ`), `threePointQuadCoeffs`
achieves zero least-squares error and therefore minimizes `quadLeastSquaresError`. -/
theorem threePointQuadCoeffs_isLeastSquares {ℓ : ℝ} (hℓ : ℓ ≠ 0) (y : Fin 3 → ℝ) :
    let c := threePointQuadCoeffs ℓ (y 0) (y 1) (y 2)
    let β : Fin 3 → ℝ := ![c.1, c.2.1, c.2.2]
    quadLeastSquaresError (sampleGrid ℓ 2) y β = 0 ∧
      ∀ β' : Fin 3 → ℝ,
        quadLeastSquaresError (sampleGrid ℓ 2) y β ≤
          quadLeastSquaresError (sampleGrid ℓ 2) y β' := by
  dsimp only
  set c := threePointQuadCoeffs ℓ (y 0) (y 1) (y 2)
  set β : Fin 3 → ℝ := ![c.1, c.2.1, c.2.2]
  have hzero : quadLeastSquaresError (sampleGrid ℓ 2) y β = 0 := by
    have h0 : sampleGrid ℓ 2 0 = 0 := sampleGrid_zero ℓ 2
    have h1 : sampleGrid ℓ 2 1 = ℓ / 2 := by
      simp [sampleGrid]
    have h2 : sampleGrid ℓ 2 2 = ℓ := by
      have := sampleGrid_last ℓ (n := 2) (by decide)
      simpa using this
    unfold quadLeastSquaresError
    rw [Fin.sum_univ_three]
    rw [h0, h1, h2]
    have hp0 : quadPoly (β 0) (β 1) (β 2) 0 = y 0 := by
      simp [β, c]
    have hp1 : quadPoly (β 0) (β 1) (β 2) (ℓ / 2) = y 1 := by
      simpa [β, c] using threePointQuadCoeffs_interp_half hℓ (y 0) (y 1) (y 2)
    have hp2 : quadPoly (β 0) (β 1) (β 2) ℓ = y 2 := by
      simpa [β, c] using threePointQuadCoeffs_interp_full hℓ (y 0) (y 1) (y 2)
    rw [hp0, hp1, hp2]
    ring
  refine ⟨hzero, fun β' ↦ ?_⟩
  rw [hzero]
  exact quadLeastSquaresError_nonneg (sampleGrid ℓ 2) y β'

/-- Exact quadratic expansion of `quadLeastSquaresError` around any parameter vector `β`
along perturbation `δ`. -/
theorem quadLeastSquaresError_add {n : ℕ} (α y : Fin (n + 1) → ℝ) (β δ : Fin 3 → ℝ) :
    quadLeastSquaresError α y (β + δ) =
      quadLeastSquaresError α y β +
        2 * dotProduct δ ((quadDesignMatrix α)ᵀ *ᵥ (quadDesignMatrix α *ᵥ β - y)) +
        dotProduct (quadDesignMatrix α *ᵥ δ) (quadDesignMatrix α *ᵥ δ) := by
  have hquad_add : ∀ k : Fin (n + 1),
      quadPoly ((β + δ) 0) ((β + δ) 1) ((β + δ) 2) (α k) =
        quadPoly (β 0) (β 1) (β 2) (α k) + (quadDesignMatrix α *ᵥ δ) k := by
    intro k
    rw [quadDesignMatrix_mulVec]
    simp only [Pi.add_apply, quadPoly]
    ring
  have hcross :
      dotProduct δ ((quadDesignMatrix α)ᵀ *ᵥ (quadDesignMatrix α *ᵥ β - y)) =
        ∑ k : Fin (n + 1),
          (quadDesignMatrix α *ᵥ δ) k * (quadPoly (β 0) (β 1) (β 2) (α k) - y k) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Pi.sub_apply, quadDesignMatrix_mulVec]
  unfold quadLeastSquaresError
  rw [hcross]
  simp only [hquad_add, dotProduct]
  have hsum :
      ∑ k : Fin (n + 1),
        (quadPoly (β 0) (β 1) (β 2) (α k) + (quadDesignMatrix α *ᵥ δ) k - y k) ^ 2 =
      ∑ k : Fin (n + 1),
        ((quadPoly (β 0) (β 1) (β 2) (α k) - y k) ^ 2 +
          2 * ((quadDesignMatrix α *ᵥ δ) k * (quadPoly (β 0) (β 1) (β 2) (α k) - y k)) +
          (quadDesignMatrix α *ᵥ δ) k * (quadDesignMatrix α *ᵥ δ) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A coefficient vector `β` minimizes `quadLeastSquaresError α y` if and only if it satisfies
the normal equations $A^{\top} (A \beta - y) = 0$. -/
theorem isMin_quadLeastSquaresError_iff_normalEq {n : ℕ} (α y : Fin (n + 1) → ℝ)
    (β : Fin 3 → ℝ) :
    (∀ β' : Fin 3 → ℝ, quadLeastSquaresError α y β ≤ quadLeastSquaresError α y β') ↔
      (quadDesignMatrix α)ᵀ *ᵥ (quadDesignMatrix α *ᵥ β - y) = 0 := by
  constructor
  · intro hmin
    set g : Fin 3 → ℝ := (quadDesignMatrix α)ᵀ *ᵥ (quadDesignMatrix α *ᵥ β - y)
    have hdot_zero : ∀ δ : Fin 3 → ℝ, dotProduct δ g = 0 := by
      intro δ
      set q : ℝ := dotProduct (quadDesignMatrix α *ᵥ δ) (quadDesignMatrix α *ᵥ δ)
      have hineq : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct δ g + t ^ 2 * q := by
        intro t
        have ht := hmin (β + t • δ)
        rw [quadLeastSquaresError_add] at ht
        have h1 : dotProduct (t • δ) g = t * dotProduct δ g := by
          simp [dotProduct, Finset.mul_sum, mul_assoc]
        have h2 :
            dotProduct (quadDesignMatrix α *ᵥ (t • δ)) (quadDesignMatrix α *ᵥ (t • δ)) =
              t ^ 2 * q := by
          rw [Matrix.mulVec_smul]
          simp [q, dotProduct, Finset.mul_sum, sq, mul_assoc, mul_left_comm]
        rw [h1, h2] at ht
        linarith
      by_contra hne
      have hq_nonneg : 0 ≤ q :=
        Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
      let t0 : ℝ := -(dotProduct δ g) / (q + 1)
      have hpos : 0 < q + 1 := by linarith
      have hlt : 2 * t0 * dotProduct δ g + t0 ^ 2 * q < 0 := by
        have hval :
            2 * t0 * dotProduct δ g + t0 ^ 2 * q =
              -(dotProduct δ g) ^ 2 * (q + 2) / (q + 1) ^ 2 := by
          dsimp [t0]
          field_simp [hpos.ne']
          ring
        rw [hval]
        have hsq_pos : 0 < (dotProduct δ g) ^ 2 := sq_pos_of_ne_zero hne
        have hq2_pos : 0 < q + 2 := by linarith
        have hden_pos : 0 < (q + 1) ^ 2 := sq_pos_of_pos hpos
        have hnum_neg : -(dotProduct δ g) ^ 2 * (q + 2) < 0 := by nlinarith
        exact div_neg_of_neg_of_pos hnum_neg hden_pos
      linarith [hineq t0]
    ext j
    have hj := hdot_zero (Pi.single j 1)
    simpa [dotProduct, Pi.single_apply] using hj
  · intro hnorm β'
    have hadd := quadLeastSquaresError_add α y β (β' - β)
    have hsimp : β + (β' - β) = β' := add_sub_cancel β β'
    rw [hsimp, hnorm] at hadd
    have hdot0 : dotProduct (β' - β) 0 = 0 := by simp [dotProduct]
    have hsq : 0 ≤ dotProduct (quadDesignMatrix α *ᵥ (β' - β))
        (quadDesignMatrix α *ᵥ (β' - β)) :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    linarith

private lemma quadDesignMatrix_injective_of_three_distinct {n : ℕ} {α : Fin (n + 1) → ℝ}
    (h3 : ∃ i j k : Fin (n + 1), α i ≠ α j ∧ α i ≠ α k ∧ α j ≠ α k)
    {v : Fin 3 → ℝ} (hv : quadDesignMatrix α *ᵥ v = 0) : v = 0 := by
  rcases h3 with ⟨i, j, k, hij, hik, hjk⟩
  have hi : v 0 + v 1 * α i + v 2 * α i ^ 2 = 0 := by
    have := congr_fun hv i
    simpa [quadDesignMatrix_mulVec, quadPoly] using this
  have hj : v 0 + v 1 * α j + v 2 * α j ^ 2 = 0 := by
    have := congr_fun hv j
    simpa [quadDesignMatrix_mulVec, quadPoly] using this
  have hk : v 0 + v 1 * α k + v 2 * α k ^ 2 = 0 := by
    have := congr_fun hv k
    simpa [quadDesignMatrix_mulVec, quadPoly] using this
  have hij_eq : v 1 + v 2 * (α i + α j) = 0 := by
    have hsub : (α i - α j) * (v 1 + v 2 * (α i + α j)) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij)
  have hik_eq : v 1 + v 2 * (α i + α k) = 0 := by
    have hsub : (α i - α k) * (v 1 + v 2 * (α i + α k)) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hik)
  have hv2 : v 2 = 0 := by
    have hsub : (α j - α k) * v 2 = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hjk)
  have hv1 : v 1 = 0 := by
    rw [hv2] at hij_eq
    linarith
  have hv0 : v 0 = 0 := by
    rw [hv1, hv2] at hi
    linarith
  ext m
  fin_cases m <;> simp [hv0, hv1, hv2]

/-- Whenever at least three sample points are distinct, the normal matrix
$A^{\top} A$ of `quadDesignMatrix α` is positive definite. -/
theorem posDef_normalMatrix_of_three_distinct {n : ℕ} {α : Fin (n + 1) → ℝ}
    (h3 : ∃ i j k : Fin (n + 1), α i ≠ α j ∧ α i ≠ α k ∧ α j ≠ α k) :
    ((quadDesignMatrix α)ᵀ * quadDesignMatrix α).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext r c
    simp [Matrix.conjTranspose, Matrix.mul_apply]
  · intro x hx
    have hAv : quadDesignMatrix α *ᵥ x ≠ 0 := fun h0 ↦
      hx (quadDesignMatrix_injective_of_three_distinct h3 h0)
    have hident :
        star x ⬝ᵥ (((quadDesignMatrix α)ᵀ * quadDesignMatrix α) *ᵥ x) =
          ∑ k : Fin (n + 1), ((quadDesignMatrix α *ᵥ x) k) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
        Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hident]
    have hex : ∃ k : Fin (n + 1), (quadDesignMatrix α *ᵥ x) k ≠ 0 := by
      by_contra h
      push Not at h
      exact hAv (funext h)
    rcases hex with ⟨k₀, hk₀⟩
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩

/-- Whenever at least three sample points are distinct, the discrete quadratic least-squares
problem admits a unique global minimizer. -/
theorem existsUnique_isMin_quadLeastSquaresError_of_three_distinct {n : ℕ}
    {α : Fin (n + 1) → ℝ} (y : Fin (n + 1) → ℝ)
    (h3 : ∃ i j k : Fin (n + 1), α i ≠ α j ∧ α i ≠ α k ∧ α j ≠ α k) :
    ∃! β : Fin 3 → ℝ,
      ∀ β' : Fin 3 → ℝ,
        quadLeastSquaresError α y β ≤ quadLeastSquaresError α y β' := by
  set A := quadDesignMatrix α
  set G := Aᵀ * A
  have hpd : G.PosDef := posDef_normalMatrix_of_three_distinct h3
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  let βStar : Fin 3 → ℝ := G⁻¹ *ᵥ (Aᵀ *ᵥ y)
  have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  have hG_inv_left : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hunit
  refine ⟨βStar, ?_, ?_⟩
  · dsimp only
    rw [isMin_quadLeastSquaresError_iff_normalEq]
    have hsub : Aᵀ *ᵥ (A *ᵥ βStar - y) = G *ᵥ βStar - Aᵀ *ᵥ y := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hsub]
    dsimp [βStar]
    rw [Matrix.mulVec_mulVec, hG_inv, Matrix.one_mulVec, sub_self]
  · intro β hβ
    rw [isMin_quadLeastSquaresError_iff_normalEq] at hβ
    have heq : G *ᵥ β = Aᵀ *ᵥ y := by
      have hsub : G *ᵥ β - Aᵀ *ᵥ y = 0 := by
        simpa [G, Matrix.mulVec_sub, Matrix.mulVec_mulVec] using hβ
      exact sub_eq_zero.mp hsub
    calc
      β = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ β := (Matrix.one_mulVec β).symm
      _ = (G⁻¹ * G) *ᵥ β := by rw [hG_inv_left]
      _ = G⁻¹ *ᵥ (G *ᵥ β) := by rw [Matrix.mulVec_mulVec]
      _ = βStar := by rw [heq]

/-- Step-selection rule of Section 4.1.3: returns the quadratic minimizer
$-\beta_1 / (2 \beta_2)$ when $\beta_2 > 0$, and otherwise returns a sample step rate $\alpha_k$
achieving the smallest observed response $y_k$. -/
noncomputable def selectQuadStep {n : ℕ} (α y : Fin (n + 1) → ℝ) (β : Fin 3 → ℝ) : ℝ := by
  classical
  exact if 0 < β 2 then
    quadMinPoint (β 1) (β 2)
  else
    α ((Finset.univ.exists_min_image y Finset.univ_nonempty).choose)

lemma selectQuadStep_def {n : ℕ} (α y : Fin (n + 1) → ℝ) (β : Fin 3 → ℝ) :
    selectQuadStep α y β =
      if 0 < β 2 then quadMinPoint (β 1) (β 2)
      else α ((Finset.univ.exists_min_image y Finset.univ_nonempty).choose) := by
  classical
  rfl

/-- When the fitted curvature is positive (`0 < β 2`), `selectQuadStep` returns
`quadMinPoint (β 1) (β 2)`. -/
@[simp, grind =]
theorem selectQuadStep_of_pos {n : ℕ} (α y : Fin (n + 1) → ℝ) {β : Fin 3 → ℝ}
    (hβ₂ : 0 < β 2) :
    selectQuadStep α y β = quadMinPoint (β 1) (β 2) := by
  simp [selectQuadStep_def, hβ₂]

/-- When the fitted curvature is nonpositive (`β 2 ≤ 0`), `selectQuadStep` returns a sample
point `α k` minimizing the observed responses `y`. -/
theorem exists_eq_selectQuadStep_min_of_nonpos {n : ℕ} (α y : Fin (n + 1) → ℝ) {β : Fin 3 → ℝ}
    (hβ₂ : β 2 ≤ 0) :
    ∃ k : Fin (n + 1), selectQuadStep α y β = α k ∧ ∀ j : Fin (n + 1), y k ≤ y j := by
  have hnot : ¬ 0 < β 2 := not_lt.mpr hβ₂
  let hmin := Finset.univ.exists_min_image y Finset.univ_nonempty
  refine ⟨hmin.choose, ?_, ?_⟩
  · simp [selectQuadStep_def, hnot]
  · intro j
    exact hmin.choose_spec.2 j (Finset.mem_univ j)

/-! ### Section 3: Algorithm 1 (`DetermineMaxStepRate`), Box Clamping, and Repaired Bisection -/

/-- Coordinatewise clamping of a demand vector $x$ to the box $[x_L, x_U]$. -/
def clampBox {ι : Type*} (xL xU x : ι → ℝ) : ι → ℝ :=
  fun i ↦ min (xU i) (max (xL i) (x i))

lemma clampBox_def {ι : Type*} (xL xU x : ι → ℝ) :
    clampBox xL xU x = fun i ↦ min (xU i) (max (xL i) (x i)) := rfl

@[simp, grind =]
lemma clampBox_apply {ι : Type*} (xL xU x : ι → ℝ) (i : ι) :
    clampBox xL xU x i = min (xU i) (max (xL i) (x i)) := rfl

/-- Clamping maps every coordinate into `[xL i, xU i]` whenever `xL i ≤ xU i`. -/
theorem clampBox_mem_Icc {ι : Type*} {xL xU : ι → ℝ} (hLU : ∀ i, xL i ≤ xU i)
    (x : ι → ℝ) (i : ι) :
    clampBox xL xU x i ∈ Set.Icc (xL i) (xU i) := by
  constructor
  · exact le_min (hLU i) (le_max_left (xL i) (x i))
  · exact min_le_left (xU i) (max (xL i) (x i))

/-- A point already inside the box `[xL, xU]` is fixed by `clampBox`. -/
@[simp]
theorem clampBox_eq_self {ι : Type*} {xL xU x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (xL i) (xU i)) :
    clampBox xL xU x = x := by
  ext i
  rcases hx i with ⟨hL, hU⟩
  simp [clampBox, max_eq_right hL, min_eq_right hU]

/-- `clampBox` is coordinatewise monotone in the input vector. -/
theorem clampBox_mono {ι : Type*} (xL xU : ι → ℝ) {x y : ι → ℝ} (hxy : x ≤ y) :
    clampBox xL xU x ≤ clampBox xL xU y := by
  intro i
  exact min_le_min_left (xU i) (max_le_max_left (xL i) (hxy i))

/-- `clampBox` is idempotent whenever `xL ≤ xU`. -/
@[simp, grind =]
theorem clampBox_idempotent {ι : Type*} {xL xU : ι → ℝ} (hLU : ∀ i, xL i ≤ xU i)
    (x : ι → ℝ) :
    clampBox xL xU (clampBox xL xU x) = clampBox xL xU x :=
  clampBox_eq_self (clampBox_mem_Icc hLU x)

/-- Box-clamped ray $\breve{x}(\ell) = \min(x_U, \max(x_L, x + \ell \cdot d))$ used inside
Algorithm 1. -/
def clampedRay {ι : Type*} (xL xU x d : ι → ℝ) (ℓ : ℝ) : ι → ℝ :=
  clampBox xL xU (x + ℓ • d)

lemma clampedRay_def {ι : Type*} (xL xU x d : ι → ℝ) (ℓ : ℝ) :
    clampedRay xL xU x d ℓ = clampBox xL xU (x + ℓ • d) := rfl

@[simp, grind =]
lemma clampedRay_zero {ι : Type*} (xL xU x d : ι → ℝ) :
    clampedRay xL xU x d 0 = clampBox xL xU x := by
  simp [clampedRay]

/-- Predicate expressing that every coordinate of $x$ lies on either its lower or upper bound. -/
def AllBoundsBinding {ι : Type*} (xL xU x : ι → ℝ) : Prop :=
  ∀ i, x i = xL i ∨ x i = xU i

lemma allBoundsBinding_def {ι : Type*} (xL xU x : ι → ℝ) :
    AllBoundsBinding xL xU x ↔ ∀ i, x i = xL i ∨ x i = xU i := Iff.rfl

@[simp, grind =]
lemma allBoundsBinding_iff {ι : Type*} (xL xU x : ι → ℝ) :
    AllBoundsBinding xL xU x ↔ ∀ i, x i = xL i ∨ x i = xU i := Iff.rfl

/-- Literal generation-constraint violation condition printed in Algorithm 1 of
`arXiv:2202.00099v2`: requires **every** origin $i \in O$ to exceed its production bound $o_i$. -/
def Alg1ViolatesLiteral {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) : Prop :=
  ∀ i : O, (∑ w ∈ Finset.univ.filter fun w : W ↦ originOf w = i, ∑ s : S, x (w, s)) > o i

lemma alg1ViolatesLiteral_def {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) :
    Alg1ViolatesLiteral originOf o x ↔
      ∀ i : O,
        (∑ w ∈ Finset.univ.filter fun w : W ↦ originOf w = i, ∑ s : S, x (w, s)) > o i :=
  Iff.rfl

@[simp, grind =]
lemma alg1ViolatesLiteral_iff {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) :
    Alg1ViolatesLiteral originOf o x ↔
      ∀ i : O,
        (∑ w ∈ Finset.univ.filter fun w : W ↦ originOf w = i, ∑ s : S, x (w, s)) > o i :=
  Iff.rfl

/-- Repaired generation-constraint violation condition matching the generation constraints:
holds as soon as **some** origin $i \in O$ exceeds its production bound $o_i$. -/
def Alg1ViolatesAny {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) : Prop :=
  ∃ i : O, (∑ w ∈ Finset.univ.filter fun w : W ↦ originOf w = i, ∑ s : S, x (w, s)) > o i

lemma alg1ViolatesAny_def {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) :
    Alg1ViolatesAny originOf o x ↔
      ∃ i : O,
        (∑ w ∈ Finset.univ.filter fun w : W ↦ originOf w = i, ∑ s : S, x (w, s)) > o i :=
  Iff.rfl

@[simp, grind =]
lemma alg1ViolatesAny_iff {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) :
    Alg1ViolatesAny originOf o x ↔
      ∃ i : O,
        (∑ w ∈ Finset.univ.filter fun w : W ↦ originOf w = i, ∑ s : S, x (w, s)) > o i :=
  Iff.rfl

/-- Counterexample demonstrating that the literal universal quantifier in Algorithm 1 misses
single-origin generation constraint violations: there exists a 2-origin, 2-OD-pair, 1-interval
demand vector strictly inside `[xL, xU]` where origin `0` violates `o 0` and origin `1` satisfies
`o 1`, so `Alg1ViolatesAny` holds while both `Alg1ViolatesLiteral` and `AllBoundsBinding` fail. -/
theorem exists_alg1_literal_misses_violation :
    ∃ (originOf : Fin 2 → Fin 2) (o : Fin 2 → ℝ)
      (xL xU x : Fin 2 × Fin 1 → ℝ),
      (∀ p, x p ∈ Set.Icc (xL p) (xU p)) ∧
      Alg1ViolatesAny originOf o x ∧
      ¬ Alg1ViolatesLiteral originOf o x ∧
      ¬ AllBoundsBinding xL xU x := by
  let originOf : Fin 2 → Fin 2 := id
  let o : Fin 2 → ℝ := ![5, 5]
  let xL : Fin 2 × Fin 1 → ℝ := fun _ ↦ 0
  let xU : Fin 2 × Fin 1 → ℝ := fun _ ↦ 10
  let x : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 6 else 2
  refine ⟨originOf, o, xL, xU, x, ?_, ?_, ?_, ?_⟩
  · intro p
    rcases p with ⟨w, s⟩
    fin_cases w <;> simp [x, xL, xU] <;> norm_num
  · refine ⟨0, ?_⟩
    have hfilt : (Finset.univ.filter fun w : Fin 2 ↦ originOf w = 0) = {0} := by
      decide
    rw [hfilt]
    simp [x, o]
    norm_num
  · intro hall
    have h1 := hall 1
    have hfilt : (Finset.univ.filter fun w : Fin 2 ↦ originOf w = 1) = {1} := by
      decide
    rw [hfilt] at h1
    simp [x, o] at h1
    norm_num at h1
  · intro hbind
    have h0 := hbind (0, 0)
    simp [x, xL, xU] at h0

/-- On a finite coordinate set with `xL ≤ xU` and every direction component nonzero, every
sufficiently large step rate `ℓ ≥ L` clamps every coordinate to one of its bounds. -/
theorem exists_allBoundsBinding_clampedRay {ι : Type*} [Finite ι]
    {xL xU x d : ι → ℝ} (hLU : ∀ i, xL i ≤ xU i) (hd : ∀ i, d i ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ℓ : ℝ, L ≤ ℓ → AllBoundsBinding xL xU (clampedRay xL xU x d ℓ) := by
  have := Fintype.ofFinite ι
  let bound : ι → ℝ := fun i ↦ (|xU i - x i| + |x i - xL i|) / |d i|
  let L : ℝ := ∑ i : ι, bound i
  have hbound_nonneg : ∀ i, 0 ≤ bound i := fun i ↦ by
    dsimp [bound]
    positivity
  refine ⟨L, Finset.sum_nonneg fun i _ ↦ hbound_nonneg i, fun ℓ hℓ i ↦ ?_⟩
  have hbi : bound i ≤ ℓ :=
    le_trans (Finset.single_le_sum (fun j _ ↦ hbound_nonneg j) (Finset.mem_univ i)) hℓ
  have hdi_pos : 0 < |d i| := abs_pos.mpr (hd i)
  have hmul : |xU i - x i| + |x i - xL i| ≤ ℓ * |d i| := by
    have := (div_le_iff₀ hdi_pos).mp hbi
    linarith
  rcases lt_or_gt_of_ne (hd i) with hneg | hpos
  · left
    have habs : |d i| = -d i := abs_of_neg hneg
    have hle : x i + ℓ * d i ≤ xL i := by
      have h1 : x i - xL i ≤ |x i - xL i| := le_abs_self _
      have h2 : 0 ≤ |xU i - x i| := abs_nonneg _
      rw [habs] at hmul
      nlinarith
    simp [clampedRay, clampBox, max_eq_left hle, min_eq_right (hLU i)]
  · right
    have habs : |d i| = d i := abs_of_pos hpos
    have hge : xU i ≤ x i + ℓ * d i := by
      have h1 : xU i - x i ≤ |xU i - x i| := le_abs_self _
      have h2 : 0 ≤ |x i - xL i| := abs_nonneg _
      rw [habs] at hmul
      nlinarith
    have hgeL : xL i ≤ x i + ℓ * d i := le_trans (hLU i) hge
    simp [clampedRay, clampBox, max_eq_right hgeL, min_eq_left hge]

/-- Single forward-and-halving phase of the repaired bisection procedure for Algorithm 1:
given current feasible step rate `ℓ` and positive increment `δ`, advances `ℓ` by integer
multiples of `δ` until the next increment would violate `Violates`, then halves `δ`. -/
noncomputable def repairedBisectAdvance (Violates : ℝ → Prop) (ℓ δ : ℝ) : ℝ × ℝ := by
  classical
  exact
    if h : ∃ m : ℕ, Violates (ℓ + ((m + 1 : ℕ) : ℝ) * δ) then
      (ℓ + ((Nat.find h : ℕ) : ℝ) * δ, δ / 2)
    else
      (ℓ, δ / 2)

private lemma repairedBisectAdvance_spec {Violates : ℝ → Prop}
    (hLarge : ∃ L : ℝ, ∀ t : ℝ, L ≤ t → Violates t)
    {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 < δ) (hfeas : ¬ Violates ℓ) :
    let res := repairedBisectAdvance Violates ℓ δ
    0 ≤ res.1 ∧ res.2 = δ / 2 ∧ ¬ Violates res.1 ∧ Violates (res.1 + δ) := by
  classical
  rcases hLarge with ⟨L, hL⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((L - ℓ) / δ)
  have hex : ∃ m : ℕ, Violates (ℓ + ((m + 1 : ℕ) : ℝ) * δ) := by
    refine ⟨m₀, hL _ ?_⟩
    have h1 : L - ℓ < (m₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hm₀
    have h2 : (m₀ : ℝ) * δ < ((m₀ + 1 : ℕ) : ℝ) * δ := by
      push_cast
      nlinarith
    linarith
  have hres : repairedBisectAdvance Violates ℓ δ =
      (ℓ + ((Nat.find hex : ℕ) : ℝ) * δ, δ / 2) := by
    unfold repairedBisectAdvance
    split_ifs
    rfl
  rw [hres]
  dsimp only
  refine ⟨by positivity, rfl, ?_, ?_⟩
  · cases hk : Nat.find hex with
    | zero => simpa using hfeas
    | succ k' =>
      have hlt : k' < Nat.find hex := by rw [hk]; exact Nat.lt_succ_self k'
      have hnot := Nat.find_min hex hlt
      simpa [Nat.cast_add, Nat.cast_one] using hnot
  · have hspec := Nat.find_spec hex
    have hrew : ℓ + (Nat.find hex : ℝ) * δ + δ = ℓ + ((Nat.find hex + 1 : ℕ) : ℝ) * δ := by
      push_cast
      ring
    rw [hrew]
    exact hspec

/-- Iterated `N`-stage repaired bisection for Algorithm 1 starting from `(0, ℓΔ)`. -/
noncomputable def repairedMaxStepRateIter (Violates : ℝ → Prop) (ℓΔ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, ℓΔ)
  | N + 1 =>
    let prev := repairedMaxStepRateIter Violates ℓΔ N
    repairedBisectAdvance Violates prev.1 prev.2

private lemma repairedMaxStepRateIter_invariant {Violates : ℝ → Prop}
    (hZero : ¬ Violates 0)
    (hLarge : ∃ L : ℝ, ∀ t : ℝ, L ≤ t → Violates t)
    {ℓΔ : ℝ} (hΔ : 0 < ℓΔ) :
    ∀ N : ℕ,
      let st := repairedMaxStepRateIter Violates ℓΔ N
      0 ≤ st.1 ∧ st.2 = ℓΔ / (2 : ℝ) ^ N ∧ ¬ Violates st.1 ∧
        (N ≠ 0 → Violates (st.1 + 2 * st.2)) := by
  intro N
  induction N with
  | zero =>
    simp [repairedMaxStepRateIter, hZero]
  | succ n ih =>
    rcases ih with ⟨hℓ_nn, hδ_eq, hfeas, _⟩
    have hδ_pos : 0 < (repairedMaxStepRateIter Violates ℓΔ n).2 := by
      rw [hδ_eq]
      positivity
    have hstep := repairedBisectAdvance_spec hLarge hℓ_nn hδ_pos hfeas
    rcases hstep with ⟨h1, h2, h3, h4⟩
    change 0 ≤ (repairedBisectAdvance Violates _ _).1 ∧
      (repairedBisectAdvance Violates _ _).2 = ℓΔ / (2 : ℝ) ^ (n + 1) ∧
      ¬ Violates (repairedBisectAdvance Violates _ _).1 ∧
      (n + 1 ≠ 0 → Violates ((repairedBisectAdvance Violates _ _).1 +
        2 * (repairedBisectAdvance Violates _ _).2))
    refine ⟨h1, ?_, h3, ?_⟩
    · rw [h2, hδ_eq, pow_succ, div_div]
    · intro _
      rw [h2]
      have htwo : 2 * ((repairedMaxStepRateIter Violates ℓΔ n).2 / 2) =
          (repairedMaxStepRateIter Violates ℓΔ n).2 := by ring
      rw [htwo]
      exact h4

/-- Number of bisection halving stages needed so the increment `ℓΔ / 2^N` falls strictly below
`ε₁`. -/
noncomputable def repairedHalvingSteps (ℓΔ ε₁ : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, 0 < N ∧ ℓΔ / (2 : ℝ) ^ N < ε₁ then
    Nat.find h
  else
    0

private lemma exists_halving_steps_lt {ℓΔ ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ N : ℕ, 0 < N ∧ ℓΔ / (2 : ℝ) ^ N < ε₁ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (ℓΔ / ε₁)
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
    have hnat : m < 2 ^ (m + 1) :=
      lt_trans (Nat.lt_two_pow_self (n := m))
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [div_lt_iff₀ hpow_pos]
  have h1 : ℓΔ < (m : ℝ) * ε₁ := (div_lt_iff₀ hε).mp hm
  nlinarith

/-- Repaired Algorithm 1 (`DetermineMaxStepRate`) returning the final `(ℓ, δ)` pair where `ℓ` is
the largest feasible step rate found and `δ < ε₁` is the final bracket width at which `ℓ + δ`
violates the stopping predicate. -/
noncomputable def repairedMaxStepRate (Violates : ℝ → Prop) (ℓΔ ε₁ : ℝ) : ℝ × ℝ :=
  let N := repairedHalvingSteps ℓΔ (ε₁ / 2)
  let st := repairedMaxStepRateIter Violates ℓΔ N
  (st.1, 2 * st.2)

lemma repairedMaxStepRate_def (Violates : ℝ → Prop) (ℓΔ ε₁ : ℝ) :
    repairedMaxStepRate Violates ℓΔ ε₁ =
      let N := repairedHalvingSteps ℓΔ (ε₁ / 2)
      let st := repairedMaxStepRateIter Violates ℓΔ N
      (st.1, 2 * st.2) := rfl

/-- Specification of `repairedMaxStepRate`: if `Violates` fails at `0` and holds for all
sufficiently large step rates, then for any `ℓΔ > 0` and `ε₁ > 0` the returned pair `(ℓ, δ)`
satisfies `0 ≤ ℓ`, `¬ Violates ℓ`, `Violates (ℓ + δ)`, and `0 < δ < ε₁`. -/
theorem repairedMaxStepRate_spec {Violates : ℝ → Prop}
    (hZero : ¬ Violates 0)
    (hLarge : ∃ L : ℝ, ∀ t : ℝ, L ≤ t → Violates t)
    {ℓΔ ε₁ : ℝ} (hΔ : 0 < ℓΔ) (hε : 0 < ε₁) :
    let res := repairedMaxStepRate Violates ℓΔ ε₁
    0 ≤ res.1 ∧ ¬ Violates res.1 ∧ Violates (res.1 + res.2) ∧ 0 < res.2 ∧ res.2 < ε₁ := by
  classical
  have hε2 : 0 < ε₁ / 2 := half_pos hε
  have hex : ∃ N : ℕ, 0 < N ∧ ℓΔ / (2 : ℝ) ^ N < ε₁ / 2 := exists_halving_steps_lt hε2
  set N := repairedHalvingSteps ℓΔ (ε₁ / 2)
  have hN_spec : 0 < N ∧ ℓΔ / (2 : ℝ) ^ N < ε₁ / 2 := by
    have hN_eq : N = Nat.find hex := by
      simp [N, repairedHalvingSteps, hex]
    rw [hN_eq]
    exact Nat.find_spec hex
  have hinv := repairedMaxStepRateIter_invariant hZero hLarge hΔ N
  rcases hinv with ⟨hℓ_nn, hδ_eq, hfeas, hviol⟩
  have hN_ne : N ≠ 0 := hN_spec.1.ne'
  rw [repairedMaxStepRate_def]
  dsimp only
  refine ⟨hℓ_nn, hfeas, hviol hN_ne, ?_, ?_⟩
  · rw [hδ_eq]
    positivity
  · rw [hδ_eq]
    linarith [hN_spec.2]

/-- Concrete specialization of `repairedMaxStepRate_spec` to the repaired stopping predicate of
Algorithm 1 (`Alg1ViolatesAny` or `AllBoundsBinding` along `clampedRay`): when the current demand
`x` is strictly feasible at `ℓ = 0` and every direction component `d p` is nonzero, the repaired
bisection terminates with a nonnegative feasible step rate `ℓ` whose `δ`-increment (`0 < δ < ε₁`)
triggers either a generation-constraint violation or all-bounds-binding. -/
theorem repairedMaxStepRate_alg1_spec {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]
    (originOf : W → O) (o : O → ℝ) {xL xU x d : W × S → ℝ}
    (hBox : ∀ p, x p ∈ Set.Icc (xL p) (xU p))
    (hFeas : ¬ Alg1ViolatesAny originOf o x)
    (hNotBind : ¬ AllBoundsBinding xL xU x)
    (hd : ∀ p, d p ≠ 0)
    {ℓΔ ε₁ : ℝ} (hΔ : 0 < ℓΔ) (hε : 0 < ε₁) :
    let Violates : ℝ → Prop := fun ℓ ↦
      Alg1ViolatesAny originOf o (clampedRay xL xU x d ℓ) ∨
        AllBoundsBinding xL xU (clampedRay xL xU x d ℓ)
    let res := repairedMaxStepRate Violates ℓΔ ε₁
    0 ≤ res.1 ∧ ¬ Violates res.1 ∧ Violates (res.1 + res.2) ∧ 0 < res.2 ∧ res.2 < ε₁ := by
  have hLU : ∀ p, xL p ≤ xU p := fun p ↦ le_trans (hBox p).1 (hBox p).2
  have hZero :
      ¬ (Alg1ViolatesAny originOf o (clampedRay xL xU x d 0) ∨
          AllBoundsBinding xL xU (clampedRay xL xU x d 0)) := by
    rw [clampedRay_zero, clampBox_eq_self hBox]
    rintro (h1 | h2)
    · exact hFeas h1
    · exact hNotBind h2
  obtain ⟨L, _, hL⟩ := exists_allBoundsBinding_clampedRay hLU hd
  exact repairedMaxStepRate_spec hZero ⟨L, fun t ht ↦ Or.inr (hL t ht)⟩ hΔ hε

end Papers.arxiv_2202_00099.TrafficDODE

end
