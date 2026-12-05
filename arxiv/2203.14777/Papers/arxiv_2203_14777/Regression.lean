module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Amato, Giosue' Lo Bosco, Raffaele
   Giancarlo, "On the Suitability of Neural Networks as Building Blocks for The Design of
   Efficient Learned Indexes", arXiv:2203.14777, https://arxiv.org/abs/2203.14777. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Analytic Regression Models for Atomic Learned Indexes (Section 3.1)

This module formalizes the analytic linear and polynomial regression framework of
Section 3.1 (`ssec:SMR`, Equations `eq:MSE` and `eq:PLR`) and the concrete Figure 2 linear
regression example (`fig:CDF`) of Amato, Lo Bosco, and Giancarlo (`arXiv:2203.14777`),
proved unconditionally under standard Lean axioms.

## Main definitions

* `designMatrix`: augmented `n × (m + 1)` design matrix `Z` with `i`-th row `[xᵢ, 1]`.
* `augParam` and `linearModel`: linear regression model `G̃(x) = w ⬝ᵥ x + b`.
* `mse`: Mean Square Error objective (Equation 1, `eq:MSE`).
* `olsClosedForm`: closed-form normal-equation solution `y Z (Zᵀ Z)⁻¹` (Equation 2, `eq:PLR`).
* `polyFeatures` and `polyDesignMatrix`: degree-`g` polynomial regression reduction to multiple
  linear regression, with specializations `linearDesignMatrix` (**L**), `quadraticDesignMatrix`
  (**Q**), and `cubicDesignMatrix` (**C**).

## Main results

* `convexOn_mse` and `strictConvexOn_mse_of_injective`: convexity and strict convexity of MSE.
* `hasFDerivAt_mse` and `fderiv_mse_eq_zero_iff`: exact Fréchet derivative of MSE and equivalence
  of stationarity with the normal equations.
* `isMinOn_mse_iff_normalEq` and `olsClosedForm_unique_minimizer`: global optimality, closed-form
  equivalence with `TauCeti`'s `LinearMap.moorePenroseInverse`, and uniqueness of the Equation 2
  solution when `Zᵀ Z` is invertible (equivalently `Z.mulVec` is injective).
* `polyDesignMatrix_mulVec_injective_of_card_image` and `polyRegression_unique_minimizer`:
  full column rank and unique closed-form polynomial regression solution whenever the sample keys
  contain at least `g + 1` distinct values (in particular on duplicate-free datasets of size
  `n ≥ g + 1`).
* `fig2_olsClosedForm` and `fig2_max_floor_error_eq_three`: exact closed-form linear regression
  fit on the 10-element Figure 2 array, verifying maximum integer-truncated rank error `ε = 3`.
-/

public section

namespace Papers.arxiv_2203_14777

open Matrix
open scoped BigOperators RealInnerProductSpace

/-- Linear regression model `G̃(x) = w ⬝ᵥ x + b` (`main.tex:205`). -/
def linearModel {m : ℕ} (w : Fin m → ℝ) (b : ℝ) (x : Fin m → ℝ) : ℝ :=
  w ⬝ᵥ x + b

/-- Augmented parameter vector `[w, b] ∈ ℝ^{m + 1}` (`main.tex:209`). -/
def augParam {m : ℕ} (w : Fin m → ℝ) (b : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc w b

/-- Augmented `n × (m + 1)` design matrix `Z` whose `i`-th row is `[xᵢ, 1]` (`main.tex:205-206`). -/
def designMatrix {n m : ℕ} (X : Fin n → Fin m → ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (X i) 1

/-- Mean Square Error objective `MSE(θ) = (1 / n) ‖θ Zᵀ - y‖₂²` (Equation 1, `eq:MSE`,
`main.tex:209`). -/
noncomputable def mse {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ‖WithLp.toLp 2 (θ.ofLp ᵥ* Zᵀ - y)‖ ^ 2

/-- Closed-form OLS estimator `[ŵ, b̂] = y Z (Zᵀ Z)⁻¹` in row-vector form (Equation 2, `eq:PLR`,
`main.tex:217`). -/
noncomputable def olsClosedForm {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((y ᵥ* Z) ᵥ* (Zᵀ * Z)⁻¹)

/-- Polynomial feature map `z(x) = [x, x², ..., xᵍ] ∈ ℝᵍ` for degree-`g` polynomial regression
(`main.tex:225`). -/
def polyFeatures (g : ℕ) (x : ℝ) : Fin g → ℝ :=
  fun k ↦ x ^ (k.1 + 1)

/-- Design matrix for degree-`g` polynomial regression on keys `xs` (`main.tex:221-225`). -/
def polyDesignMatrix {n : ℕ} (g : ℕ) (xs : Fin n → ℝ) : Matrix (Fin n) (Fin (g + 1)) ℝ :=
  designMatrix fun i ↦ polyFeatures g (xs i)

/-- Linear (**L**, degree 1) regression design matrix (`main.tex:227`). -/
abbrev linearDesignMatrix {n : ℕ} (xs : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  polyDesignMatrix 1 xs

/-- Quadratic (**Q**, degree 2) regression design matrix (`main.tex:227`). -/
abbrev quadraticDesignMatrix {n : ℕ} (xs : Fin n → ℝ) : Matrix (Fin n) (Fin 3) ℝ :=
  polyDesignMatrix 2 xs

/-- Cubic (**C**, degree 3) regression design matrix (`main.tex:227`). -/
abbrev cubicDesignMatrix {n : ℕ} (xs : Fin n → ℝ) : Matrix (Fin n) (Fin 4) ℝ :=
  polyDesignMatrix 3 xs

/-- Multiplication of `designMatrix X` by `[w, b]` evaluates the linear model at every sample. -/
theorem designMatrix_mulVec_augParam {n m : ℕ} (X : Fin n → Fin m → ℝ) (w : Fin m → ℝ) (b : ℝ)
    (i : Fin n) : (designMatrix X *ᵥ augParam w b) i = linearModel w b (X i) := by
  simp only [designMatrix, augParam, linearModel, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (X i j) (w j)

/-- Row-vector residual `θ Zᵀ - y` agrees with the Euclidean linear map `Z.toEuclideanLin θ - y`. -/
theorem mse_eq_toEuclideanLin {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    mse Z y θ = (n : ℝ)⁻¹ * ‖Z.toEuclideanLin θ - WithLp.toLp 2 y‖ ^ 2 := by
  unfold mse
  have hvec : WithLp.toLp 2 (θ.ofLp ᵥ* Zᵀ - y) = Z.toEuclideanLin θ - WithLp.toLp 2 y := by
    ext i
    change (θ.ofLp ᵥ* Zᵀ - y) i = (Z *ᵥ θ.ofLp) i - y i
    simp [Matrix.vecMul_transpose]
  rw [hvec]

/-- Explicit sum-of-squares expansion of Equation 1 (`eq:MSE`). -/
theorem mse_eq_sum_sq {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    mse Z y θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ((Z *ᵥ θ.ofLp) i - y i) ^ 2 := by
  rw [mse_eq_toEuclideanLin, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖(Z *ᵥ θ.ofLp) i - y i‖ ^ 2 = ((Z *ᵥ θ.ofLp) i - y i) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- Mean Square Error evaluated on `(designMatrix X, [w, b])` is the average squared residual of
`linearModel w b`. -/
theorem mse_designMatrix_augParam {n m : ℕ} (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (w : Fin m → ℝ) (b : ℝ) :
    mse (designMatrix X) y (WithLp.toLp 2 (augParam w b)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (linearModel w b (X i) - y i) ^ 2 := by
  rw [mse_eq_sum_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [designMatrix_mulVec_augParam]

/-- Mean Square Error is nonnegative. -/
theorem mse_nonneg {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : 0 ≤ mse Z y θ := by
  unfold mse
  positivity

private theorem convex_combination_mse_identity {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) {a b : ℝ} (hab : a + b = 1) :
    a * mse Z y θ₁ + b * mse Z y θ₂ - mse Z y (a • θ₁ + b • θ₂) =
      (n : ℝ)⁻¹ * (a * b * ‖Z.toEuclideanLin (θ₁ - θ₂)‖ ^ 2) := by
  rw [mse_eq_sum_sq, mse_eq_sum_sq, mse_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin n,
      a * ((Z *ᵥ θ₁.ofLp) i - y i) ^ 2 + b * ((Z *ᵥ θ₂.ofLp) i - y i) ^ 2 -
        ((Z *ᵥ (a • θ₁ + b • θ₂).ofLp) i - y i) ^ 2 =
        a * b * ‖(Z.toEuclideanLin (θ₁ - θ₂)).ofLp i‖ ^ 2 := by
    intro i
    have hlin : (Z *ᵥ (a • θ₁ + b • θ₂).ofLp) i =
        a * (Z *ᵥ θ₁.ofLp) i + b * (Z *ᵥ θ₂.ofLp) i := by
      have h1 : (a • θ₁ + b • θ₂).ofLp = a • θ₁.ofLp + b • θ₂.ofLp := rfl
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rfl
    have hsub : ‖(Z.toEuclideanLin (θ₁ - θ₂)).ofLp i‖ ^ 2 =
        ((Z *ᵥ θ₁.ofLp) i - (Z *ᵥ θ₂.ofLp) i) ^ 2 := by
      have h1 : (Z.toEuclideanLin (θ₁ - θ₂)).ofLp i =
          (Z *ᵥ θ₁.ofLp) i - (Z *ᵥ θ₂.ofLp) i := by
        change (Z *ᵥ (θ₁.ofLp - θ₂.ofLp)) i = _
        rw [Matrix.mulVec_sub]
        rfl
      rw [h1, Real.norm_eq_abs, sq_abs]
    rw [hlin, hsub]
    have hb : b = 1 - a := by linarith
    rw [hb]
    ring
  calc
    a * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((Z *ᵥ θ₁.ofLp) i - y i) ^ 2) +
        b * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((Z *ᵥ θ₂.ofLp) i - y i) ^ 2) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((Z *ᵥ (a • θ₁ + b • θ₂).ofLp) i - y i) ^ 2
      = (n : ℝ)⁻¹ * ∑ i : Fin n,
          (a * ((Z *ᵥ θ₁.ofLp) i - y i) ^ 2 + b * ((Z *ᵥ θ₂.ofLp) i - y i) ^ 2 -
            ((Z *ᵥ (a • θ₁ + b • θ₂).ofLp) i - y i) ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, a * b * ‖(Z.toEuclideanLin (θ₁ - θ₂)).ofLp i‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = (n : ℝ)⁻¹ * (a * b * ∑ i : Fin n, ‖(Z.toEuclideanLin (θ₁ - θ₂)).ofLp i‖ ^ 2) := by
        rw [← Finset.mul_sum]

/-- Equation 1 (`eq:MSE`) is a convex function of the regression parameter vector
(`main.tex:213`). -/
theorem convexOn_mse {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (mse Z y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hid := convex_combination_mse_identity Z y θ₁ θ₂ hab
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * (a * b * ‖Z.toEuclideanLin (θ₁ - θ₂)‖ ^ 2) := by positivity
  simp only [smul_eq_mul]
  linarith

/-- When `n > 0` and `Z` has full column rank (`Z.mulVec` injective), `mse Z y` is strictly convex
on `ℝ^p` (`main.tex:213`). -/
theorem strictConvexOn_mse_of_injective {n p : ℕ} (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hZ : Function.Injective Z.mulVec) (y : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (mse Z y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hid := convex_combination_mse_identity Z y θ₁ θ₂ hab
  have hdiff_ne : θ₁.ofLp - θ₂.ofLp ≠ 0 := by
    intro h0
    apply hne
    ext i
    exact sub_eq_zero.mp (congrFun h0 i)
  have hZne : Z.toEuclideanLin (θ₁ - θ₂) ≠ 0 := by
    intro h0
    have hmul : Z *ᵥ (θ₁.ofLp - θ₂.ofLp) = Z *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      exact congrArg WithLp.ofLp h0
    exact hdiff_ne (hZ hmul)
  have hnorm_pos : 0 < ‖Z.toEuclideanLin (θ₁ - θ₂)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hZne)
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hpos : 0 < (n : ℝ)⁻¹ * (a * b * ‖Z.toEuclideanLin (θ₁ - θ₂)‖ ^ 2) := by positivity
  simp only [smul_eq_mul]
  linarith

private theorem dotProduct_mulVec_left {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (u : Fin p → ℝ) (w : Fin n → ℝ) : (Z *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Zᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact Fréchet derivative of `mse Z y` at `θ`: `h ↦ (2 / n) ⟪Zᵀ (Z θ - y), h⟫`
(`main.tex:213`). -/
theorem hasFDerivAt_mse {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (mse Z y)
      ((2 / (n : ℝ)) • innerSL ℝ (WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)))) θ := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Z.toEuclideanLin.toContinuousLinearMap
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v - WithLp.toLp 2 y‖ ^ 2)
      (2 • innerSL ℝ (L θ - WithLp.toLp 2 y)) (L θ) :=
    TauCeti.hasFDerivAt_norm_sq_sub (WithLp.toLp 2 y) (L θ)
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖L x - WithLp.toLp 2 y‖ ^ 2)
      ((2 • innerSL ℝ (L θ - WithLp.toLp 2 y)).comp L) θ :=
    hnorm.comp θ L.hasFDerivAt
  have hscaled := hcomp.const_mul (n : ℝ)⁻¹
  have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦ (n : ℝ)⁻¹ * ‖L x - WithLp.toLp 2 y‖ ^ 2) =
      mse Z y := by
    ext x
    exact (mse_eq_toEuclideanLin Z y x).symm
  rw [hfun] at hscaled
  convert hscaled using 1
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  have hadj : ⟪L θ - WithLp.toLp 2 y, L h⟫ =
      ⟪WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)), h⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (Z *ᵥ h.ofLp) ⬝ᵥ (Z *ᵥ θ.ofLp - y) = h.ofLp ⬝ᵥ (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y))
    exact dotProduct_mulVec_left Z h.ofLp (Z *ᵥ θ.ofLp - y)
  rw [hadj]
  ring

/-- For `n > 0`, the Fréchet derivative of `mse Z y` vanishes at `θ` if and only if `θ` satisfies
the normal equations `Zᵀ Z θ = Zᵀ y` (`main.tex:213`). -/
theorem fderiv_mse_eq_zero_iff {n p : ℕ} (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (mse Z y) θ = 0 ↔ (Zᵀ * Z) *ᵥ θ.ofLp = Zᵀ *ᵥ y := by
  rw [(hasFDerivAt_mse Z y θ).fderiv]
  have h2n : (2 / (n : ℝ)) ≠ 0 := by positivity
  constructor
  · intro h0
    have hinner : innerSL ℝ (WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y))) = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · exact absurd h h2n
      · exact h
    have hv : WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)) = 0 := by
      have hself := congrArg (fun f : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦
        f (WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)))) hinner
      change ⟪WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)),
        WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y))⟫ = 0 at hself
      exact inner_self_eq_zero.mp hself
    have hv' : Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y) = 0 := congrArg WithLp.ofLp hv
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hv'
    exact sub_eq_zero.mp hv'
  · intro hnorm
    have hv' : Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
    have hv : WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)) = 0 := by
      ext i
      exact congrFun hv' i
    rw [hv, map_zero, smul_zero]

/-- Row-vector normal equations `θ (Zᵀ Z) = y Z` are equivalent to column-vector normal equations
`(Zᵀ Z) θ = Zᵀ y` (`main.tex:217`). -/
theorem row_normalEq_iff_col_normalEq {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : Fin p → ℝ) : θ ᵥ* (Zᵀ * Z) = y ᵥ* Z ↔ (Zᵀ * Z) *ᵥ θ = Zᵀ *ᵥ y := by
  have hsymm : (Zᵀ * Z)ᵀ = Zᵀ * Z := by simp [Matrix.transpose_mul]
  have hL : θ ᵥ* (Zᵀ * Z) = (Zᵀ * Z) *ᵥ θ := by
    calc
      θ ᵥ* (Zᵀ * Z) = θ ᵥ* (Zᵀ * Z)ᵀ := by rw [hsymm]
      _ = (Zᵀ * Z) *ᵥ θ := Matrix.vecMul_transpose (Zᵀ * Z) θ
  have hR : y ᵥ* Z = Zᵀ *ᵥ y := by
    calc
      y ᵥ* Z = y ᵥ* Zᵀᵀ := by rw [Matrix.transpose_transpose]
      _ = Zᵀ *ᵥ y := Matrix.vecMul_transpose Zᵀ y
  rw [hL, hR]

/-- For `n > 0`, `θ` is a global minimizer of `mse Z y` if and only if `θ` satisfies the normal
equations `(Zᵀ Z) θ = Zᵀ y` (`main.tex:213`). -/
theorem isMinOn_mse_iff_normalEq {n p : ℕ} (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (mse Z y) Set.univ θ ↔ (Zᵀ * Z) *ᵥ θ.ofLp = Zᵀ *ᵥ y := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hexpand : ∀ h : EuclideanSpace ℝ (Fin p),
      ‖Z.toEuclideanLin (θ + h) - WithLp.toLp 2 y‖ ^ 2 =
        ‖Z.toEuclideanLin θ - WithLp.toLp 2 y‖ ^ 2 +
          2 * ⟪WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)), h⟫ +
          ‖Z.toEuclideanLin h‖ ^ 2 := by
    intro h
    have hsplit : Z.toEuclideanLin (θ + h) - WithLp.toLp 2 y =
        (Z.toEuclideanLin θ - WithLp.toLp 2 y) + Z.toEuclideanLin h := by
      rw [map_add]; abel
    rw [hsplit, norm_add_sq_real]
    have hadj : ⟪Z.toEuclideanLin θ - WithLp.toLp 2 y, Z.toEuclideanLin h⟫ =
        ⟪WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)), h⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (Z *ᵥ h.ofLp) ⬝ᵥ (Z *ᵥ θ.ofLp - y) = h.ofLp ⬝ᵥ (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y))
      exact dotProduct_mulVec_left Z h.ofLp (Z *ᵥ θ.ofLp - y)
    rw [hadj]
  constructor
  · intro hmin
    have hderiv : fderiv ℝ (mse Z y) θ = 0 :=
      (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    exact (fderiv_mse_eq_zero_iff hn Z y θ).mp hderiv
  · intro hnorm z _
    have hsub : Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
    have h0 : WithLp.toLp 2 (Zᵀ *ᵥ (Z *ᵥ θ.ofLp - y)) = 0 := by
      ext i
      exact congrFun hsub i
    have hz : z = θ + (z - θ) := by abel
    change mse Z y θ ≤ mse Z y z
    rw [mse_eq_toEuclideanLin, mse_eq_toEuclideanLin]
    nth_rw 1 [hz]
    rw [hexpand (z - θ), h0, inner_zero_left, mul_zero, add_zero]
    have hle : ‖Z.toEuclideanLin θ - WithLp.toLp 2 y‖ ^ 2 ≤
        ‖Z.toEuclideanLin θ - WithLp.toLp 2 y‖ ^ 2 + ‖Z.toEuclideanLin (z - θ)‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hle hn_pos.le

/-- The row-vector closed-form solution `y Z (Zᵀ Z)⁻¹` (Equation 2, `eq:PLR`) equals the
column-vector form `(Zᵀ Z)⁻¹ Zᵀ y`. -/
theorem olsClosedForm_ofLp_eq_colForm {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (olsClosedForm Z y).ofLp = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) := by
  change (y ᵥ* Z) ᵥ* (Zᵀ * Z)⁻¹ = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)
  have hsymm : (Zᵀ * Z)ᵀ = Zᵀ * Z := by simp [Matrix.transpose_mul]
  have hinv_symm : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm]
  have hyZ : y ᵥ* Z = Zᵀ *ᵥ y := by
    calc
      y ᵥ* Z = y ᵥ* Zᵀᵀ := by rw [Matrix.transpose_transpose]
      _ = Zᵀ *ᵥ y := Matrix.vecMul_transpose Zᵀ y
  calc
    (y ᵥ* Z) ᵥ* (Zᵀ * Z)⁻¹ = (Zᵀ *ᵥ y) ᵥ* ((Zᵀ * Z)⁻¹)ᵀ := by rw [hyZ, hinv_symm]
    _ = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) := Matrix.vecMul_transpose (Zᵀ * Z)⁻¹ (Zᵀ *ᵥ y)

/-- Equivalence between invertibility of the Gram matrix `Zᵀ Z` and full column rank of `Z`. -/
theorem isUnit_gram_det_iff_mulVec_injective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) :
    IsUnit (Zᵀ * Z).det ↔ Function.Injective Z.mulVec := by
  have hker : ∀ v : Fin p → ℝ, (Zᵀ * Z) *ᵥ v = 0 ↔ Z *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv
      have hdot : (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 0 := by
        calc
          (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = v ⬝ᵥ (Zᵀ *ᵥ (Z *ᵥ v)) := dotProduct_mulVec_left Z v (Z *ᵥ v)
          _ = v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv, dotProduct_zero]
      have hsum : ∑ i : Fin n, (Z *ᵥ v) i ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      ext i
      have hterm : (Z *ᵥ v) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hterm
    · intro hv
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hinj_gram : Function.Injective (Zᵀ * Z).mulVec ↔ Function.Injective Z.mulVec := by
    constructor
    · intro h v₁ v₂ hv
      apply h
      have hsub : Z *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
      have hgsub : (Zᵀ * Z) *ᵥ (v₁ - v₂) = 0 := (hker (v₁ - v₂)).mpr hsub
      rw [Matrix.mulVec_sub] at hgsub
      exact sub_eq_zero.mp hgsub
    · intro h v₁ v₂ hv
      apply h
      have hgsub : (Zᵀ * Z) *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
      have hsub : Z *ᵥ (v₁ - v₂) = 0 := (hker (v₁ - v₂)).mp hgsub
      rw [Matrix.mulVec_sub] at hsub
      exact sub_eq_zero.mp hsub
  rw [← hinj_gram, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]

/-- Full column rank of `Z` implies the Gram matrix `Zᵀ Z` is positive definite. -/
theorem gram_posDef_of_mulVec_injective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (hZ : Function.Injective Z.mulVec) : (Zᵀ * Z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose], fun v hv ↦ ?_⟩
  have hZv : Z *ᵥ v ≠ 0 := fun h0 ↦ hv (hZ (by rwa [Matrix.mulVec_zero]))
  have hdot : star v ⬝ᵥ (Zᵀ * Z) *ᵥ v = ∑ i : Fin n, (Z *ᵥ v) i ^ 2 := by
    simp only [star_trivial, ← Matrix.mulVec_mulVec]
    rw [← dotProduct_mulVec_left Z v (Z *ᵥ v)]
    simp [dotProduct, sq]
  rw [hdot]
  obtain ⟨i, hi⟩ : ∃ i, (Z *ᵥ v) i ≠ 0 := Function.ne_iff.mp hZv
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Under full column rank, `olsClosedForm Z y` agrees with the Moore–Penrose pseudoinverse
solution `Z.toEuclideanLin.moorePenroseInverse (WithLp.toLp 2 y)` from `TauCeti`. -/
theorem olsClosedForm_eq_moorePenroseInverse {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (hZ : Function.Injective Z.mulVec) (y : Fin n → ℝ) :
    olsClosedForm Z y = Z.toEuclideanLin.moorePenroseInverse (WithLp.toLp 2 y) := by
  have hdet : IsUnit (Zᵀ * Z).det := (isUnit_gram_det_iff_mulVec_injective Z).mpr hZ
  have hsymm : (Zᵀ * Z)ᵀ = Zᵀ * Z := by simp [Matrix.transpose_mul]
  have hinv_symm : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm]
  let D : Matrix (Fin p) (Fin n) ℝ := (Zᵀ * Z)⁻¹ * Zᵀ
  have hDZ : D * Z = 1 := by
    simp only [D, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ hdet
  have hpenrose : Z.toEuclideanLin.IsMoorePenroseInverse D.toEuclideanLin := by
    refine Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose ?_ ?_ ?_ ?_
    · rw [Matrix.mul_assoc, hDZ, Matrix.mul_one]
    · rw [hDZ, Matrix.one_mul]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm, Matrix.mul_assoc]
    · rw [hDZ]
      exact Matrix.isHermitian_one
  have hmp : D.toEuclideanLin = Z.toEuclideanLin.moorePenroseInverse :=
    (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse Z.toEuclideanLin).mp hpenrose
  rw [← hmp]
  ext i
  rw [olsClosedForm_ofLp_eq_colForm]
  change ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)) i = (((Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y) i
  rw [Matrix.mulVec_mulVec]

/-- Main optimality theorem for Equation 2 (`eq:PLR`, `main.tex:213-219`): when `n > 0` and `Zᵀ Z`
is invertible (equivalently `Z.mulVec` is injective), `olsClosedForm Z y = y Z (Zᵀ Z)⁻¹` is the
unique global minimizer of `mse Z y` and the unique stationary point of its gradient. -/
theorem olsClosedForm_unique_minimizer {n p : ℕ} (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hdet : IsUnit (Zᵀ * Z).det) (y : Fin n → ℝ) :
    IsMinOn (mse Z y) Set.univ (olsClosedForm Z y) ∧
      fderiv ℝ (mse Z y) (olsClosedForm Z y) = 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin p),
        IsMinOn (mse Z y) Set.univ θ → θ = olsClosedForm Z y := by
  have hnorm : (Zᵀ * Z) *ᵥ (olsClosedForm Z y).ofLp = Zᵀ *ᵥ y := by
    rw [olsClosedForm_ofLp_eq_colForm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  refine ⟨(isMinOn_mse_iff_normalEq hn Z y _).mpr hnorm,
    (fderiv_mse_eq_zero_iff hn Z y _).mpr hnorm, ?_⟩
  intro θ hθ
  have hθnorm := (isMinOn_mse_iff_normalEq hn Z y θ).mp hθ
  have hinj : Function.Injective (Zᵀ * Z).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have hofLp : θ.ofLp = (olsClosedForm Z y).ofLp := hinj (hθnorm.trans hnorm.symm)
  exact WithLp.ofLp_injective 2 hofLp

/-- Polynomial regression as a special case of multiple linear regression (`main.tex:221-225`):
evaluating `linearModel w b` on `polyFeatures g x = [x, ..., xᵍ]` equals polynomial evaluation
`b + ∑_{k=1}^g w_k x^k`. -/
theorem linearModel_polyFeatures_eq_eval (g : ℕ) (w : Fin g → ℝ) (b x : ℝ) :
    linearModel w b (polyFeatures g x) =
      (Polynomial.C b + ∑ k : Fin g, Polynomial.C (w k) * Polynomial.X ^ (k.1 + 1)).eval x := by
  simp only [linearModel, polyFeatures, dotProduct]
  rw [← Polynomial.coe_evalRingHom, map_add, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [add_comm]

/-- Degree-`g` polynomial design matrix has full column rank whenever the dataset contains at least
`g + 1` distinct keys (proved by polynomial root counting). -/
theorem polyDesignMatrix_mulVec_injective_of_card_image {n : ℕ} (g : ℕ) (xs : Fin n → ℝ)
    (hcard : g + 1 ≤ (Finset.univ.image xs).card) :
    Function.Injective (polyDesignMatrix g xs).mulVec := by
  change Function.Injective (polyDesignMatrix g xs).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro θ hθ
  let P : Polynomial ℝ :=
    Polynomial.C (θ (Fin.last g)) +
      ∑ k : Fin g, Polynomial.C (θ k.castSucc) * Polynomial.X ^ (k.1 + 1)
  have hdeg : P.natDegree ≤ g := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ ↦ ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      omega
  have hP_eval : ∀ i : Fin n, P.eval (xs i) = 0 := by
    intro i
    have hi : ((polyDesignMatrix g xs) *ᵥ θ) i = 0 := congrFun hθ i
    have hval : ((polyDesignMatrix g xs) *ᵥ θ) i = P.eval (xs i) := by
      simp only [P, polyDesignMatrix, designMatrix, polyFeatures, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      rw [← Polynomial.coe_evalRingHom, map_add, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    linarith
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : Finset.univ.image xs ⊆ P.roots.toFinset := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval i))
    have hle1 : (Finset.univ.image xs).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  ext j
  refine Fin.lastCases ?_ ?_ j
  · have h0 : P.coeff 0 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    rw [← Polynomial.lcoeff_apply] at h0
    change Polynomial.lcoeff ℝ 0
      (Polynomial.C (θ (Fin.last g)) +
        ∑ k : Fin g, Polynomial.C (θ k.castSucc) * Polynomial.X ^ (k.1 + 1)) = 0 at h0
    rw [map_add, map_sum] at h0
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at h0
    have hsum0 : ∑ k : Fin g, θ k.castSucc * (if 0 = k.1 + 1 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp
    simpa [hsum0] using h0
  · intro k
    have hk : P.coeff (k.1 + 1) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    rw [← Polynomial.lcoeff_apply] at hk
    change Polynomial.lcoeff ℝ (k.1 + 1)
      (Polynomial.C (θ (Fin.last g)) +
        ∑ i : Fin g, Polynomial.C (θ i.castSucc) * Polynomial.X ^ (i.1 + 1)) = 0 at hk
    rw [map_add, map_sum] at hk
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hk
    have hsumk : ∑ i : Fin g, θ i.castSucc * (if k.1 + 1 = i.1 + 1 then (1 : ℝ) else 0) =
        θ k.castSucc := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have hne : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h).symm
        simp [hne]
      · intro hk_mem
        exact absurd (Finset.mem_univ k) hk_mem
    rw [hsumk] at hk
    exact hk

/-- For any duplicate-free dataset (`Function.Injective xs`, matching Section 4.1 `main.tex:291`)
with `n ≥ g + 1`, the degree-`g` polynomial regression Gram matrix is invertible and Equation 2
gives the unique global MSE minimizer (covering **L** for `n ≥ 2`, **Q** for `n ≥ 3`, and **C**
for `n ≥ 4`). -/
theorem polyRegression_unique_minimizer {n : ℕ} (g : ℕ) (hng : g + 1 ≤ n)
    {xs : Fin n → ℝ} (hxs : Function.Injective xs) (y : Fin n → ℝ) :
    IsUnit ((polyDesignMatrix g xs)ᵀ * polyDesignMatrix g xs).det ∧
      IsMinOn (mse (polyDesignMatrix g xs) y) Set.univ
        (olsClosedForm (polyDesignMatrix g xs) y) ∧
      ∀ θ : EuclideanSpace ℝ (Fin (g + 1)),
        IsMinOn (mse (polyDesignMatrix g xs) y) Set.univ θ →
          θ = olsClosedForm (polyDesignMatrix g xs) y := by
  have hcard : g + 1 ≤ (Finset.univ.image xs).card := by
    rw [Finset.card_image_of_injective _ hxs, Finset.card_univ, Fintype.card_fin]
    exact hng
  have hinj := polyDesignMatrix_mulVec_injective_of_card_image g xs hcard
  have hdet := (isUnit_gram_det_iff_mulVec_injective (polyDesignMatrix g xs)).mpr hinj
  have hn : 0 < n := by omega
  obtain ⟨hmin, _, huniq⟩ := olsClosedForm_unique_minimizer hn (polyDesignMatrix g xs) hdet y
  exact ⟨hdet, hmin, huniq⟩

/-- Concrete 10-element sorted table from Figure 2 (`fig:CDF`, `main.tex:184`):
`A = [47, 105, 140, 289, 316, 358, 386, 398, 819, 939]`. -/
def fig2Keys : Fin 10 → ℝ :=
  ![47, 105, 140, 289, 316, 358, 386, 398, 819, 939]

/-- Zero-based ranks `0, 1, ..., 9` of the 10 elements in Figure 2 (`main.tex:184`). -/
def fig2Ranks : Fin 10 → ℝ :=
  fun i ↦ (i.1 : ℝ)

/-- Exact OLS slope `a = 24415 / 2541787` and intercept `b = 2167666 / 2541787` for the Figure 2
example (`fig:CDF`, `main.tex:184`). -/
noncomputable def fig2OlsParam : Fin 2 → ℝ :=
  ![24415 / 2541787, 2167666 / 2541787]

/-- Non-vacuity and exact Figure 2 OLS witness: `fig2Keys` is strictly increasing (hence duplicate-
free), and Equation 2 yields the unique exact linear regression parameters `fig2OlsParam`. -/
theorem fig2_olsClosedForm :
    StrictMono fig2Keys ∧
      (olsClosedForm (linearDesignMatrix fig2Keys) fig2Ranks).ofLp = fig2OlsParam := by
  have hstrict : StrictMono fig2Keys := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fig2Keys] <;> norm_num
  refine ⟨hstrict, ?_⟩
  obtain ⟨_, _, huniq⟩ := polyRegression_unique_minimizer 1 (by omega) hstrict.injective fig2Ranks
  have hnorm : ((linearDesignMatrix fig2Keys)ᵀ * linearDesignMatrix fig2Keys) *ᵥ fig2OlsParam =
      (linearDesignMatrix fig2Keys)ᵀ *ᵥ fig2Ranks := by
    ext k
    fin_cases k <;>
      simp [linearDesignMatrix, polyDesignMatrix, designMatrix, polyFeatures, fig2Keys, fig2Ranks,
        fig2OlsParam, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Function.swap, Fin.sum_univ_succ, Fin.snoc] <;>
      norm_num
  have hmin : IsMinOn (mse (linearDesignMatrix fig2Keys) fig2Ranks) Set.univ
      (WithLp.toLp 2 fig2OlsParam) :=
    (isMinOn_mse_iff_normalEq (by omega) (linearDesignMatrix fig2Keys) fig2Ranks _).mpr hnorm
  have heq := huniq (WithLp.toLp 2 fig2OlsParam) hmin
  exact (congrArg WithLp.ofLp heq).symm

private theorem fig2_floor_err_le (i : Fin 10) (k : ℤ)
    (hk1 : (k : ℝ) ≤ fig2OlsParam 0 * fig2Keys i + fig2OlsParam 1)
    (hk2 : fig2OlsParam 0 * fig2Keys i + fig2OlsParam 1 < (k + 1 : ℝ))
    (herr : Int.natAbs (k - (i.1 : ℤ)) ≤ 3) :
    Int.natAbs (⌊fig2OlsParam 0 * fig2Keys i + fig2OlsParam 1⌋ - (i.1 : ℤ)) ≤ 3 := by
  rw [Int.floor_eq_iff.mpr ⟨hk1, hk2⟩]
  exact herr

/-- For the exact OLS line `F(x) = (24415 / 2541787) x + 2167666 / 2541787` on Figure 2's table
(`main.tex:184`), the integer-truncated rank prediction `⌊F(A[i])⌋` has maximum error exactly
`ε = 3`, attained at index `7` (`A[7] = 398`). -/
theorem fig2_max_floor_error_eq_three :
    (∀ i : Fin 10,
      Int.natAbs (⌊fig2OlsParam 0 * fig2Keys i + fig2OlsParam 1⌋ - (i.1 : ℤ)) ≤ 3) ∧
      Int.natAbs (⌊fig2OlsParam 0 * fig2Keys 7 + fig2OlsParam 1⌋ - 7) = 3 := by
  have h7 : ⌊fig2OlsParam 0 * fig2Keys 7 + fig2OlsParam 1⌋ = 4 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> simp [fig2OlsParam, fig2Keys] <;> norm_num
  refine ⟨fun i ↦ ?_, by rw [h7]; decide⟩
  fin_cases i
  · exact fig2_floor_err_le 0 1 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 1 1 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 2 2 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 3 3 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 4 3 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 5 4 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 6 4 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 7 4 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 8 8 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)
  · exact fig2_floor_err_le 9 9 (by simp [fig2OlsParam, fig2Keys]; norm_num)
      (by simp [fig2OlsParam, fig2Keys]; norm_num) (by decide)

end Papers.arxiv_2203_14777
