module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.SemiDiscreteCarleman

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert-Space Strongly Convex Optimization, Affine Balls, and Carleman Agmon–Young Estimates

This module develops three foundational analytical pillars for the Carleman convexification
theorems and gradient-descent convergence analysis in `arXiv:2206.11675v1`:

1. **Strongly convex minimization and contraction gradient descent on complete real Hilbert
   spaces**: strong gradient monotonicity, coercivity and lower boundedness, existence and
   uniqueness of the constrained global minimizer with first-order variational inequality and
   quadratic growth, vanishing gradient at interior minimizers, and contractive fixed-step
   gradient iterations.
2. **Affine trace-ball reduction to `SemiDiscreteH10` and empty-ball counterexample**:
   zero-trace difference extraction `semiDiscreteDiffToH10`, anchor-shifted closed and open balls
   `shiftedClosedBall` and `shiftedOpenBall` in `SemiDiscreteH10`, ready-to-call affine strongly
   convex minimization and open-ball gradient-descent invariance wrappers on
   `semiDiscreteClosedBall` and `semiDiscreteBall`, and an explicit boundary-trace counterexample
   witnessing that `semiDiscreteClosedBall` can be empty without a feasible lift of norm at most
   `R`.
3. **One-dimensional Carleman-weighted Agmon–Young inequalities on `SemiDiscreteH10`**:
   pointwise zero-trace Agmon inequality on `W1p0`, Carleman-weighted pointwise supremum bounds on
   interior representatives, and `L² × H¹_0` Carleman-weighted cubic/quartic Young absorption bounds
   with leading coefficients independent of the Carleman parameter `λ`.

## Main declarations

* `tendsto_lineDeriv_of_hasFDerivAt`,
  `strong_monotone_of_stronglyConvexOn`,
  `bddBelow_image_of_stronglyConvexOn`,
  `existsUnique_minimizer_of_stronglyConvexOn`,
  `variational_ineq_of_isMinOn`,
  `quadratic_growth_of_minimizer`,
  `grad_eq_zero_of_isMinOn_of_ball_subset`,
  `gradStepContractionFactor`, `canonicalGradStepSize`,
  `norm_gradStep_sub_le`, `exists_contraction_of_mem_Ioo`,
  `exists_gradStep_contraction`:
  real-Hilbert-space strongly convex minimization and gradient-step contraction.
* `semiDiscreteDiffToH10`, `shiftedClosedBall`,
  `shiftedOpenBall`, `semiDiscreteGradIter`,
  `existsUnique_minimizer_semiDiscreteClosedBall`,
  `grad_eq_zero_of_minimizer_mem_semiDiscreteBall`,
  `semiDiscreteGradIter_mem_and_converges`,
  `exists_empty_semiDiscreteClosedBall`:
  affine trace-ball reduction, affine minimization and gradient-descent wrappers, and empty-ball
  counterexample.
* `sq_intervalRepresentativeL_le_two_mul_norm_of_mem_w1p0`,
  `exp_mul_sq_semiDiscreteRep_le`,
  `sum_integral_norm_mul_sq_rep_exp_le_linear`,
  `sum_integral_norm_mul_sq_value_exp_le_linear`,
  `sum_integral_norm_mul_sq_rep_exp_le`,
  `sum_integral_norm_mul_sq_value_exp_le`:
  one-dimensional Carleman-weighted Agmon–Young inequalities on `SemiDiscreteH10`.

## Source correspondence

* `arXiv:2206.11675v1`, Section 4, equations `(4.9)`–`(4.10)`, `(4.18)`–`(4.21)`, and Section 5.2,
  5.3, 5.4, equations `(5.16)`–`(5.21)`, `(5.26)`–`(5.30)`:
  `strong_monotone_of_stronglyConvexOn`, `existsUnique_minimizer_of_stronglyConvexOn`,
  `variational_ineq_of_isMinOn`, `quadratic_growth_of_minimizer`,
  `grad_eq_zero_of_isMinOn_of_ball_subset`, `norm_gradStep_sub_le`,
  `existsUnique_minimizer_semiDiscreteClosedBall`, `semiDiscreteGradIter_mem_and_converges`.
* `arXiv:2206.11675v1`, Section 5.2, equations `(5.10)`–`(5.15)`:
  `sq_intervalRepresentativeL_le_two_mul_norm_of_mem_w1p0`,
  `exp_mul_sq_semiDiscreteRep_le`,
  `sum_integral_norm_mul_sq_value_exp_le`,
  `sum_integral_norm_mul_sq_rep_exp_le`.

## Formalization notes

* Statement discrepancy in `arXiv:2206.11675v1`, Section 4, assertion 3 of the convexification
  theorem (`(4.10)`–`(4.11)`): existence of a minimizer on `\overline{B(R, P^h)}` requires
  `\overline{B(R, P^h)}` to be nonempty (as explicitly assumed later via `S^h` in `(4.14)` for the
  accuracy and convergence theorems). For any `R > 0`, `1 ≤ N`, `2 ≤ m`, and `a < b`, choosing
  constant bottom boundary data exceeding `R * sobolevIntervalConst (b - a)` makes
  `semiDiscreteClosedBall hm hab h R P = ∅` (`exists_empty_semiDiscreteClosedBall`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2206_11675

open TauCeti

/-! ### 1. Strongly Convex Minimization and Contraction Gradient Descent on Real Hilbert Spaces -/

section HilbertConvexOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `J` has Fréchet derivative `innerSL ℝ (g x)` at `x`, then its right-hand directional
difference quotient from `x` toward any `y` tends to `⟪g x, y - x⟫_ℝ`. -/
theorem tendsto_lineDeriv_of_hasFDerivAt {J : H → ℝ} {g : H → H} {x : H}
    (hd : HasFDerivAt J (innerSL ℝ (g x)) x) (y : H) :
    Tendsto (fun t : ℝ ↦ (J (x + t • (y - x)) - J x) / t) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫_ℝ) := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    simpa only [id_eq, one_smul] using h0
  have hd' : HasFDerivAt J (innerSL ℝ (g x)) (x + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using hd
  have hslope := (hd'.comp_hasDerivAt 0 hpath).tendsto_slope_zero_right
  exact hslope.congr fun t ↦ by
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]

/-- Adding the first-order strong convexity inequality `κ * ‖y - x‖ ^ 2 ≤ J y - J x - ⟪g x, y - x⟫`
in both directions yields `2 * κ`-strong monotonicity of `g` on `K`. -/
theorem strong_monotone_of_stronglyConvexOn {K : Set H} {J : H → ℝ} {g : H → H} {κ : ℝ}
    (hconv : ∀ x ∈ K, ∀ y ∈ K, κ * ‖y - x‖ ^ 2 ≤ J y - J x - ⟪g x, y - x⟫_ℝ)
    {x y : H} (hx : x ∈ K) (hy : y ∈ K) :
    2 * κ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  have hxy := hconv x hx y hy
  have hyx := hconv y hy x hx
  rw [norm_sub_rev y x] at hxy
  have hneg : ⟪g x, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hinner : ⟪g x - g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ := by
    rw [inner_sub_left, hneg]
  linarith

/-- A functional satisfying the first-order strong convexity lower bound with `0 < κ` on a nonempty
set `K` is bounded below on `K`. -/
theorem bddBelow_image_of_stronglyConvexOn {K : Set H} (hne : K.Nonempty) {J : H → ℝ}
    {g : H → H} {κ : ℝ} (hκ : 0 < κ)
    (hconv : ∀ x ∈ K, ∀ y ∈ K, κ * ‖y - x‖ ^ 2 ≤ J y - J x - ⟪g x, y - x⟫_ℝ) :
    BddBelow (J '' K) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨J x₀ - ‖g x₀‖ ^ 2 / (4 * κ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hsc := hconv x₀ hx₀ y hy
  have hcs : |⟪g x₀, y - x₀⟫_ℝ| ≤ ‖g x₀‖ * ‖y - x₀‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (g x₀) (y - x₀)
  have hcs_lo : -(‖g x₀‖ * ‖y - x₀‖) ≤ ⟪g x₀, y - x₀⟫_ℝ := (abs_le.mp hcs).1
  have hquad : -(‖g x₀‖ ^ 2 / (4 * κ)) ≤ κ * ‖y - x₀‖ ^ 2 - ‖g x₀‖ * ‖y - x₀‖ := by
    rw [← neg_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * κ * ‖y - x₀‖ - ‖g x₀‖)]
  linarith

/-- First-order variational inequality at a constrained minimizer `x_min ∈ K` of `J` on a convex
set `K`. -/
theorem variational_ineq_of_isMinOn {K : Set H} (hK_conv : Convex ℝ K) {J : H → ℝ} {g : H → H}
    {x_min : H} (hx_min : x_min ∈ K) (hmin : ∀ y ∈ K, J x_min ≤ J y)
    (hdir : ∀ x ∈ K, ∀ y ∈ K,
      Tendsto (fun t : ℝ ↦ (J (x + t • (y - x)) - J x) / t) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫_ℝ))
    {y : H} (hy : y ∈ K) :
    0 ≤ ⟪g x_min, y - x_min⟫_ℝ := by
  refine ge_of_tendsto (hdir x_min hx_min y hy) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : x_min + t • (y - x_min) ∈ K := by
    have heq : x_min + t • (y - x_min) = (1 - t) • x_min + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact hK_conv hx_min hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le

/-- Quadratic growth around a constrained minimizer `x_min ∈ K` of a strongly convex functional `J`
on a convex set `K`: `κ * ‖y - x_min‖ ^ 2 ≤ J y - J x_min` for all `y ∈ K`. -/
theorem quadratic_growth_of_minimizer {K : Set H} (hK_conv : Convex ℝ K) {J : H → ℝ} {g : H → H}
    {κ : ℝ} (hconv : ∀ x ∈ K, ∀ y ∈ K, κ * ‖y - x‖ ^ 2 ≤ J y - J x - ⟪g x, y - x⟫_ℝ)
    (hdir : ∀ x ∈ K, ∀ y ∈ K,
      Tendsto (fun t : ℝ ↦ (J (x + t • (y - x)) - J x) / t) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫_ℝ))
    {x_min : H} (hx_min : x_min ∈ K) (hmin : ∀ y ∈ K, J x_min ≤ J y)
    {y : H} (hy : y ∈ K) :
    κ * ‖y - x_min‖ ^ 2 ≤ J y - J x_min := by
  linarith [variational_ineq_of_isMinOn hK_conv hx_min hmin hdir hy, hconv x_min hx_min y hy]

/-- If a constrained minimizer `x_min ∈ K` admits an open metric ball `Metric.ball x_min r ⊆ K`
with `0 < r`, then its gradient `g x_min` vanishes. -/
theorem grad_eq_zero_of_isMinOn_of_ball_subset {K : Set H} (hK_conv : Convex ℝ K) {J : H → ℝ}
    {g : H → H} {x_min : H} (hmin : ∀ y ∈ K, J x_min ≤ J y)
    (hdir : ∀ x ∈ K, ∀ y ∈ K,
      Tendsto (fun t : ℝ ↦ (J (x + t • (y - x)) - J x) / t) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫_ℝ))
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball x_min r ⊆ K) :
    g x_min = 0 := by
  have hx_min : x_min ∈ K := hball (Metric.mem_ball_self hr)
  by_contra hne
  have hgnorm : 0 < ‖g x_min‖ := norm_pos_iff.mpr hne
  let δ : ℝ := r / (2 * ‖g x_min‖)
  have hδ : 0 < δ := by positivity
  let y : H := x_min - δ • g x_min
  have hsub : y - x_min = -(δ • g x_min) := by dsimp only [y]; abel
  have hy_ball : y ∈ Metric.ball x_min r := by
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]
    have heq : δ * ‖g x_min‖ = r / 2 := by dsimp only [δ]; field_simp [hgnorm.ne']
    linarith
  have hvi := variational_ineq_of_isMinOn hK_conv hx_min hmin hdir (hball hy_ball)
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at hvi
  nlinarith [mul_pos hδ (sq_pos_of_pos hgnorm)]

/-- Explicit gradient-step contraction factor `√(1 - 4 * κ * γ + γ ^ 2 * L ^ 2)`. -/
def gradStepContractionFactor (κ L γ : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * κ * γ + γ ^ 2 * L ^ 2)

/-- Unfolding identity for `gradStepContractionFactor`. -/
theorem gradStepContractionFactor_def (κ L γ : ℝ) :
    gradStepContractionFactor κ L γ = Real.sqrt (1 - 4 * κ * γ + γ ^ 2 * L ^ 2) := rfl

/-- Canonical positive gradient step size `2 * κ / (max L (2 * κ + 1)) ^ 2`. -/
def canonicalGradStepSize (κ L : ℝ) : ℝ :=
  2 * κ / (max L (2 * κ + 1)) ^ 2

/-- Unfolding identity for `canonicalGradStepSize`. -/
theorem canonicalGradStepSize_def (κ L : ℝ) :
    canonicalGradStepSize κ L = 2 * κ / (max L (2 * κ + 1)) ^ 2 := rfl

/-- For `0 < κ` and `0 < L`, `canonicalGradStepSize κ L` lies strictly in `(0, 4 * κ / L ^ 2)`. -/
theorem canonicalGradStepSize_mem_Ioo {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    canonicalGradStepSize κ L ∈ Ioo 0 (4 * κ / L ^ 2) := by
  refine ⟨by rw [canonicalGradStepSize_def]; positivity, ?_⟩
  rw [canonicalGradStepSize_def]
  have hle : L ^ 2 ≤ (max L (2 * κ + 1)) ^ 2 := pow_le_pow_left₀ hL.le (le_max_left _ _) 2
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hle).trans_lt
    (div_lt_div_of_pos_right (by linarith) (by positivity))

/-- When `0 < L` and `γ ∈ Ioo 0 (4 * κ / L ^ 2)`, the contraction factor
`gradStepContractionFactor κ L γ` is strictly less than `1`. -/
theorem gradStepContractionFactor_lt_one {κ L γ : ℝ} (hL : 0 < L)
    (hγ : γ ∈ Ioo 0 (4 * κ / L ^ 2)) :
    gradStepContractionFactor κ L γ < 1 := by
  rw [gradStepContractionFactor_def]
  refine (Real.sqrt_lt' zero_lt_one).mpr ?_
  have hlt : γ * L ^ 2 < 4 * κ := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hγ.2
  nlinarith [hγ.1, hlt]

/-- For a `2 * κ`-strongly monotone and `L`-Lipschitz operator `g` on `U : Set H` and any step size
`γ ≥ 0`, the forward step `x ↦ x - γ • g x` satisfies
`‖(x - γ • g x) - (y - γ • g y)‖ ≤ gradStepContractionFactor κ L γ * ‖x - y‖` on `U`. -/
theorem norm_gradStep_sub_le {U : Set H} {g : H → H} {κ L γ : ℝ} (hγ : 0 ≤ γ)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hmono : ∀ x ∈ U, ∀ y ∈ U, 2 * κ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ)
    {x y : H} (hx : x ∈ U) (hy : y ∈ U) :
    ‖(x - γ • g x) - (y - γ • g y)‖ ≤ gradStepContractionFactor κ L γ * ‖x - y‖ := by
  have hrew : (x - γ • g x) - (y - γ • g y) = (x - y) - γ • (g x - g y) := by rw [smul_sub]; abel
  rw [hrew]
  have hexp : ‖(x - y) - γ • (g x - g y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * γ * ⟪g x - g y, x - y⟫_ℝ + γ ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, mul_pow, inner_smul_right,
      real_inner_comm (x - y) (g x - g y)]
    ring
  have hm := hmono x hx y hy
  have hl := pow_le_pow_left₀ (norm_nonneg _) (hlip x hx y hy) 2
  rw [mul_pow] at hl
  have hsq_le : ‖(x - y) - γ • (g x - g y)‖ ^ 2 ≤
      (1 - 4 * κ * γ + γ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
    have h1 : 2 * γ * (2 * κ * ‖x - y‖ ^ 2) ≤ 2 * γ * ⟪g x - g y, x - y⟫_ℝ :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : γ ^ 2 * ‖g x - g y‖ ^ 2 ≤ γ ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    linarith [hexp, h1, h2]
  by_cases hxy : ‖x - y‖ = 0
  · have hgx : ‖g x - g y‖ = 0 :=
      le_antisymm ((hlip x hx y hy).trans_eq (by rw [hxy, mul_zero])) (norm_nonneg _)
    rw [norm_eq_zero.mp hxy, norm_eq_zero.mp hgx, smul_zero, sub_self, norm_zero, mul_zero]
  · have hrad_nn : 0 ≤ 1 - 4 * κ * γ + γ ^ 2 * L ^ 2 :=
      nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq_le) (sq_pos_of_ne_zero hxy)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rwa [mul_pow, gradStepContractionFactor_def, Real.sq_sqrt hrad_nn]

/-- For every step size `γ ∈ Ioo 0 (4 * κ / L ^ 2)` (`0 < L`), there exists
`θ ∈ Ioo (0 : ℝ) 1` such that `x ↦ x - γ • g x` is `θ`-contractive on `U`. -/
theorem exists_contraction_of_mem_Ioo {U : Set H} {g : H → H} {κ L γ : ℝ}
    (hL : 0 < L) (hγ : γ ∈ Ioo 0 (4 * κ / L ^ 2))
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hmono : ∀ x ∈ U, ∀ y ∈ U, 2 * κ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ x ∈ U, ∀ y ∈ U, ‖(x - γ • g x) - (y - γ • g y)‖ ≤ θ * ‖x - y‖ := by
  let θ₀ : ℝ := gradStepContractionFactor κ L γ
  refine ⟨max θ₀ (1 / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt (gradStepContractionFactor_lt_one hL hγ) (by norm_num)⟩, fun x hx y hy ↦ ?_⟩
  exact (norm_gradStep_sub_le hγ.1.le hlip hmono hx hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Existence of a canonical step size `γ > 0` and contraction factor `θ ∈ Ioo 0 1` for any
`2 * κ`-strongly monotone and `L`-Lipschitz gradient field `g` on `U : Set H`. -/
theorem exists_gradStep_contraction {U : Set H} {g : H → H} {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hmono : ∀ x ∈ U, ∀ y ∈ U, 2 * κ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ x ∈ U, ∀ y ∈ U, ‖(x - γ • g x) - (y - γ • g y)‖ ≤ θ * ‖x - y‖ := by
  have hγ := canonicalGradStepSize_mem_Ioo hκ hL
  obtain ⟨θ, hθ, hstep⟩ := exists_contraction_of_mem_Ioo hL hγ hlip hmono
  exact ⟨canonicalGradStepSize κ L, hγ.1, θ, hθ, hstep⟩

/-- **Existence and uniqueness of constrained global minimizer on a complete real Hilbert space**:
if `K ⊆ H` is nonempty, convex, and closed, and `J : H → ℝ` has directional derivative
`⟪g x, y - x⟫_ℝ` along `K` and satisfies the first-order strong convexity bound with `0 < κ`, then
`J` admits a unique global minimizer `x_min ∈ K`, which also satisfies the first-order variational
inequality and quadratic growth on `K`. -/
theorem existsUnique_minimizer_of_stronglyConvexOn [CompleteSpace H] {K : Set H}
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {J : H → ℝ} {g : H → H} {κ : ℝ} (hκ : 0 < κ)
    (hdir : ∀ x ∈ K, ∀ y ∈ K,
      Tendsto (fun t : ℝ ↦ (J (x + t • (y - x)) - J x) / t) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫_ℝ))
    (hconv : ∀ x ∈ K, ∀ y ∈ K, κ * ‖y - x‖ ^ 2 ≤ J y - J x - ⟪g x, y - x⟫_ℝ) :
    (∃! x_min : H, x_min ∈ K ∧ ∀ y ∈ K, J x_min ≤ J y) ∧
      ∀ x_min : H, x_min ∈ K → (∀ y ∈ K, J x_min ≤ J y) →
        (∀ y ∈ K, 0 ≤ ⟪g x_min, y - x_min⟫_ℝ) ∧
        (∀ y ∈ K, κ * ‖y - x_min‖ ^ 2 ≤ J y - J x_min) := by
  have hbdd : BddBelow (J '' K) := bddBelow_image_of_stronglyConvexOn hK_ne hκ hconv
  let infJ : ℝ := sInf (J '' K)
  have hinf_le : ∀ y ∈ K, infJ ≤ J y := fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
  have hex_seq : ∀ k : ℕ, ∃ u ∈ K, J u < infJ + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hlt : infJ < infJ + ((k : ℝ) + 1)⁻¹ := lt_add_of_pos_right infJ (by positivity)
    obtain ⟨_, ⟨u, hu, rfl⟩, hJu⟩ := (csInf_lt_iff hbdd (hK_ne.image J)).mp hlt
    exact ⟨u, hu, hJu⟩
  choose u huK huJ using hex_seq
  have hJu_tendsto : Tendsto (fun k ↦ J (u k)) atTop (𝓝 infJ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ hinf_le (u k) (huK k)) (fun k ↦ (huJ k).le)
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    simpa only [add_zero] using (tendsto_const_nhds (x := infJ)).add hinv
  have hmid_ineq : ∀ j k : ℕ,
      (κ / 2) * ‖u j - u k‖ ^ 2 ≤ (J (u j) - infJ) + (J (u k) - infJ) := fun j k ↦ by
    let m : H := (1 / 2 : ℝ) • u j + (1 / 2 : ℝ) • u k
    have hmK : m ∈ K := hK_conv (huK j) (huK k) (by norm_num) (by norm_num) (by norm_num)
    have h1 := hconv m hmK (u j) (huK j)
    have h2 := hconv m hmK (u k) (huK k)
    have hdiff1 : u j - m = (1 / 2 : ℝ) • (u j - u k) := by dsimp only [m]; rw [smul_sub]; module
    have hdiff2 : u k - m = -((1 / 2 : ℝ) • (u j - u k)) := by dsimp only [m]; rw [smul_sub]; module
    rw [hdiff1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    rw [hdiff2, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      inner_neg_right] at h2
    nlinarith [h1, h2, hinf_le m hmK]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun k ↦ J (u k) - infJ) atTop (𝓝 0) := by
      simpa only [sub_self] using hJu_tendsto.sub (tendsto_const_nhds (x := infJ))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity :
      0 < κ * ε ^ 2 / 4)))
    refine ⟨N₀, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsum : (κ / 2) * ‖u j - u k‖ ^ 2 < κ * ε ^ 2 / 2 :=
      (hmid_ineq j k).trans_lt (by linarith [hN₀ j hj, hN₀ k hk])
    have hsq_lt : ‖u j - u k‖ ^ 2 < ε ^ 2 := by
      have hmul : κ * ‖u j - u k‖ ^ 2 < κ * ε ^ 2 := by linarith [hsum]
      exact lt_of_mul_lt_mul_left hmul hκ.le
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  obtain ⟨x_min, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_min_K : x_min ∈ K := hK_closed.mem_of_tendsto hx_lim (Eventually.of_forall huK)
  have hJ_le_inf : J x_min ≤ infJ := by
    have hsub_zero : Tendsto (fun k ↦ u k - x_min) atTop (𝓝 0) := by
      simpa only [sub_self] using hx_lim.sub (tendsto_const_nhds (x := x_min))
    have hinner_zero : Tendsto (fun k ↦ ⟪g x_min, u k - x_min⟫_ℝ) atTop (𝓝 0) := by
      simpa only [inner_zero_right] using
        (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := g x_min)) hsub_zero)
    have hnorm_zero : Tendsto (fun k ↦ κ * ‖u k - x_min‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        using (tendsto_const_nhds (x := κ)).mul ((hsub_zero.norm).pow 2)
    have hlhs : Tendsto
        (fun k ↦ J x_min + ⟪g x_min, u k - x_min⟫_ℝ + κ * ‖u k - x_min‖ ^ 2)
        atTop (𝓝 (J x_min)) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds (x := J x_min)).add hinner_zero).add hnorm_zero
    exact le_of_tendsto_of_tendsto hlhs hJu_tendsto (Eventually.of_forall fun k ↦ by
      linarith [hconv x_min hx_min_K (u k) (huK k)])
  have hx_isMin : ∀ y ∈ K, J x_min ≤ J y := fun y hy ↦ hJ_le_inf.trans (hinf_le y hy)
  refine ⟨⟨x_min, ⟨hx_min_K, hx_isMin⟩, ?_⟩, fun z hzK hzMin ↦
    ⟨fun y hy ↦ variational_ineq_of_isMinOn hK_conv hzK hzMin hdir hy,
     fun y hy ↦ quadratic_growth_of_minimizer hK_conv hconv hdir hzK hzMin hy⟩⟩
  rintro z ⟨hzK, hzMin⟩
  have hqg := quadratic_growth_of_minimizer hK_conv hconv hdir hx_min_K hx_isMin hzK
  have hle0 : J z - J x_min ≤ 0 := sub_nonpos.mpr (hzMin x_min hx_min_K)
  have hsq0 : ‖z - x_min‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hqg.trans hle0) hκ
  have heq0 : ‖z - x_min‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp heq0)

end HilbertConvexOpt

/-! ### 2. Affine Constraint Balls, `SemiDiscreteH10` Reduction, and Empty-Ball Counterexample -/

section AffineBalls

/-- Extract the unique zero-boundary element `u : SemiDiscreteH10 N n m a b h` representing the
difference `W₂ - W₁` of two `SemiDiscreteH1` fields with matching boundary trace `P`. -/
def semiDiscreteDiffToH10 {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    SemiDiscreteH10 N n m a b h :=
  (SemiDiscreteH10.exists_unique_toH1_eq_of_trace_eq_zero hm hab h (W := W₂ - W₁)
    (by rw [map_sub, hP, sub_self])).choose

/-- Unfolding identity for `semiDiscreteDiffToH10`. -/
theorem semiDiscreteDiffToH10_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    semiDiscreteDiffToH10 hm hab h hP =
      (SemiDiscreteH10.exists_unique_toH1_eq_of_trace_eq_zero hm hab h (W := W₂ - W₁)
        (by rw [map_sub, hP, sub_self])).choose := rfl

@[simp, grind =]
theorem semiDiscreteDiffToH10_toH1 {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    (semiDiscreteDiffToH10 hm hab h hP).toH1 hm = W₂ - W₁ :=
  (SemiDiscreteH10.exists_unique_toH1_eq_of_trace_eq_zero hm hab h (W := W₂ - W₁)
    (by rw [map_sub, hP, sub_self])).choose_spec.1

@[simp, grind =]
theorem norm_semiDiscreteDiffToH10 {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    ‖semiDiscreteDiffToH10 hm hab h hP‖ = semiDiscreteH1Norm hm h (W₂ - W₁) := by
  rw [← SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm, semiDiscreteDiffToH10_toH1]

@[grind =]
theorem add_semiDiscreteDiffToH10_toH1 {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    W₁ + (semiDiscreteDiffToH10 hm hab h hP).toH1 hm = W₂ := by
  rw [semiDiscreteDiffToH10_toH1, add_sub_cancel]

@[simp, grind =]
theorem semiDiscreteDiffToH10_self {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    semiDiscreteDiffToH10 hm hab h (rfl : semiDiscreteTrace hm hab W = semiDiscreteTrace hm hab W) =
      0 := by
  apply SemiDiscreteH10.toH1_injective hm
  rw [semiDiscreteDiffToH10_toH1, sub_self, map_zero]

@[simp, grind =]
theorem semiDiscreteDiffToH10_add_toH1 {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    (S : SemiDiscreteH1 N n m a b) (u : SemiDiscreteH10 N n m a b h) :
    semiDiscreteDiffToH10 hm hab h
        (by rw [map_add, u.semiDiscreteTrace_toH1 hm hab, add_zero] :
          semiDiscreteTrace hm hab S = semiDiscreteTrace hm hab (S + u.toH1 hm)) = u := by
  apply SemiDiscreteH10.toH1_injective hm
  rw [semiDiscreteDiffToH10_toH1, add_sub_cancel_left]

/-- Swapping `W₁` and `W₂` negates `semiDiscreteDiffToH10`. -/
theorem semiDiscreteDiffToH10_symm {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    semiDiscreteDiffToH10 hm hab h hP.symm = -semiDiscreteDiffToH10 hm hab h hP := by
  apply SemiDiscreteH10.toH1_injective hm
  rw [semiDiscreteDiffToH10_toH1, map_neg, semiDiscreteDiffToH10_toH1, neg_sub]

/-- Cocycle additivity of `semiDiscreteDiffToH10` across three fields sharing a boundary trace. -/
theorem semiDiscreteDiffToH10_trans {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b) (h : ℝ)
    {W₁ W₂ W₃ : SemiDiscreteH1 N n m a b}
    (h₁₂ : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂)
    (h₂₃ : semiDiscreteTrace hm hab W₂ = semiDiscreteTrace hm hab W₃) :
    semiDiscreteDiffToH10 hm hab h (h₁₂.trans h₂₃) =
      semiDiscreteDiffToH10 hm hab h h₁₂ + semiDiscreteDiffToH10 hm hab h h₂₃ := by
  apply SemiDiscreteH10.toH1_injective hm
  rw [semiDiscreteDiffToH10_toH1, map_add, semiDiscreteDiffToH10_toH1, semiDiscreteDiffToH10_toH1]
  abel

/-- Anchor-shifted closed ball `{u ∈ SemiDiscreteH10 | ‖S + u‖_{H^{1,h}} ≤ R}` in the complete
real Hilbert space `SemiDiscreteH10 N n m a b h`. -/
def shiftedClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) : Set (SemiDiscreteH10 N n m a b h) :=
  {u | semiDiscreteH1Norm hm h (S + u.toH1 hm) ≤ R}

/-- Unfolding identity for `shiftedClosedBall`. -/
theorem shiftedClosedBall_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) :
    shiftedClosedBall hm h R S = {u | semiDiscreteH1Norm hm h (S + u.toH1 hm) ≤ R} := rfl

@[simp, grind =]
theorem mem_shiftedClosedBall {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    {S : SemiDiscreteH1 N n m a b} {u : SemiDiscreteH10 N n m a b h} :
    u ∈ shiftedClosedBall hm h R S ↔ semiDiscreteH1Norm hm h (S + u.toH1 hm) ≤ R := Iff.rfl

/-- Anchor-shifted open ball `{u ∈ SemiDiscreteH10 | ‖S + u‖_{H^{1,h}} < R}` in
`SemiDiscreteH10 N n m a b h`. -/
def shiftedOpenBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) : Set (SemiDiscreteH10 N n m a b h) :=
  {u | semiDiscreteH1Norm hm h (S + u.toH1 hm) < R}

/-- Unfolding identity for `shiftedOpenBall`. -/
theorem shiftedOpenBall_def {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) :
    shiftedOpenBall hm h R S = {u | semiDiscreteH1Norm hm h (S + u.toH1 hm) < R} := rfl

@[simp, grind =]
theorem mem_shiftedOpenBall {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    {S : SemiDiscreteH1 N n m a b} {u : SemiDiscreteH10 N n m a b h} :
    u ∈ shiftedOpenBall hm h R S ↔ semiDiscreteH1Norm hm h (S + u.toH1 hm) < R := Iff.rfl

/-- `shiftedOpenBall hm h R S` is contained in `shiftedClosedBall hm h R S`. -/
theorem shiftedOpenBall_subset_shiftedClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) :
    shiftedOpenBall hm h R S ⊆ shiftedClosedBall hm h R S :=
  fun _ hu ↦ (mem_shiftedClosedBall hm).mpr ((mem_shiftedOpenBall hm).mp hu).le

/-- For any anchor `S` with boundary trace `P`, `S + u.toH1 hm` belongs to
`semiDiscreteClosedBall hm hab h R P` if and only if `u ∈ shiftedClosedBall hm h R S`. -/
@[grind =]
theorem add_toH1_mem_semiDiscreteClosedBall_iff {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    (hab : a < b) {S : SemiDiscreteH1 N n m a b} {P : SemiDiscreteBoundaryTrace N n m a b}
    (hSP : semiDiscreteTrace hm hab S = P) {u : SemiDiscreteH10 N n m a b h} :
    S + u.toH1 hm ∈ semiDiscreteClosedBall hm hab h R P ↔ u ∈ shiftedClosedBall hm h R S := by
  rw [mem_semiDiscreteClosedBall, mem_shiftedClosedBall, map_add, u.semiDiscreteTrace_toH1 hm hab,
    add_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSP, h⟩⟩

/-- For any anchor `S` with boundary trace `P`, `S + u.toH1 hm` belongs to
`semiDiscreteBall hm hab h R P` if and only if `u ∈ shiftedOpenBall hm h R S`. -/
@[grind =]
theorem add_toH1_mem_semiDiscreteBall_iff {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    (hab : a < b) {S : SemiDiscreteH1 N n m a b} {P : SemiDiscreteBoundaryTrace N n m a b}
    (hSP : semiDiscreteTrace hm hab S = P) {u : SemiDiscreteH10 N n m a b h} :
    S + u.toH1 hm ∈ semiDiscreteBall hm hab h R P ↔ u ∈ shiftedOpenBall hm h R S := by
  rw [mem_semiDiscreteBall, mem_shiftedOpenBall, map_add, u.semiDiscreteTrace_toH1 hm hab,
    add_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSP, h⟩⟩

/-- Every `W ∈ semiDiscreteClosedBall hm hab h R P` translates by `-S` into
`shiftedClosedBall hm h R S`. -/
theorem semiDiscreteDiffToH10_mem_shiftedClosedBall {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    (hab : a < b) {S W : SemiDiscreteH1 N n m a b} {P : SemiDiscreteBoundaryTrace N n m a b}
    (hSP : semiDiscreteTrace hm hab S = P) (hW : W ∈ semiDiscreteClosedBall hm hab h R P) :
    semiDiscreteDiffToH10 hm hab h (hSP.trans hW.1.symm) ∈ shiftedClosedBall hm h R S := by
  rw [mem_shiftedClosedBall, add_semiDiscreteDiffToH10_toH1]
  exact hW.2

/-- Every `W ∈ semiDiscreteBall hm hab h R P` translates by `-S` into
`shiftedOpenBall hm h R S`. -/
theorem semiDiscreteDiffToH10_mem_shiftedOpenBall {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    (hab : a < b) {S W : SemiDiscreteH1 N n m a b} {P : SemiDiscreteBoundaryTrace N n m a b}
    (hSP : semiDiscreteTrace hm hab S = P) (hW : W ∈ semiDiscreteBall hm hab h R P) :
    semiDiscreteDiffToH10 hm hab h (hSP.trans hW.1.symm) ∈ shiftedOpenBall hm h R S := by
  rw [mem_shiftedOpenBall, add_semiDiscreteDiffToH10_toH1]
  exact hW.2

/-- Nonemptiness of `shiftedClosedBall hm h R S` is equivalent to nonemptiness of
`semiDiscreteClosedBall hm hab h R P` when `semiDiscreteTrace hm hab S = P`. -/
theorem nonempty_shiftedClosedBall_iff {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m) (hab : a < b)
    {S : SemiDiscreteH1 N n m a b} {P : SemiDiscreteBoundaryTrace N n m a b}
    (hSP : semiDiscreteTrace hm hab S = P) :
    (shiftedClosedBall hm h R S).Nonempty ↔
      (semiDiscreteClosedBall hm hab h R P).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨S + u.toH1 hm, (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu⟩
  · rintro ⟨W, hW⟩
    exact ⟨_, semiDiscreteDiffToH10_mem_shiftedClosedBall hm hab hSP hW⟩

/-- `shiftedClosedBall hm h R S` is convex in `SemiDiscreteH10 N n m a b h`. -/
theorem convex_shiftedClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) :
    Convex ℝ (shiftedClosedBall hm h R S) := by
  intro u hu v hv c₁ c₂ hc₁ hc₂ hsum
  rw [mem_shiftedClosedBall] at hu hv ⊢
  have heq : S + (c₁ • u + c₂ • v).toH1 hm = c₁ • (S + u.toH1 hm) + c₂ • (S + v.toH1 hm) := by
    have hS : S = c₁ • S + c₂ • S := by rw [← add_smul, hsum, one_smul]
    calc S + (c₁ • u + c₂ • v).toH1 hm
        = (c₁ • S + c₂ • S) + (c₁ • u.toH1 hm + c₂ • v.toH1 hm) := by
          rw [map_add, map_smul, map_smul, ← hS]
      _ = c₁ • (S + u.toH1 hm) + c₂ • (S + v.toH1 hm) := by rw [smul_add, smul_add]; abel
  rw [heq]
  calc semiDiscreteH1Norm hm h (c₁ • (S + u.toH1 hm) + c₂ • (S + v.toH1 hm))
      ≤ semiDiscreteH1Norm hm h (c₁ • (S + u.toH1 hm)) +
          semiDiscreteH1Norm hm h (c₂ • (S + v.toH1 hm)) :=
        semiDiscreteH1Norm_add_le hm h _ _
    _ = c₁ * semiDiscreteH1Norm hm h (S + u.toH1 hm) +
          c₂ * semiDiscreteH1Norm hm h (S + v.toH1 hm) := by
        rw [semiDiscreteH1Norm_smul, semiDiscreteH1Norm_smul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
    _ ≤ c₁ * R + c₂ * R :=
        add_le_add (mul_le_mul_of_nonneg_left hu hc₁) (mul_le_mul_of_nonneg_left hv hc₂)
    _ = R := by rw [← add_mul, hsum, one_mul]

/-- The map `u ↦ semiDiscreteH1Norm hm h (S + u.toH1 hm)` is `1`-Lipschitz (hence continuous) on
`SemiDiscreteH10 N n m a b h`. -/
theorem continuous_semiDiscreteH1Norm_add_toH1 {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (S : SemiDiscreteH1 N n m a b) :
    Continuous (fun u : SemiDiscreteH10 N n m a b h ↦ semiDiscreteH1Norm hm h (S + u.toH1 hm)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  constructor
  · have htri := semiDiscreteH1Norm_add_le hm h (S + u.toH1 hm) ((v - u).toH1 hm)
    have hadd : (S + u.toH1 hm) + (v - u).toH1 hm = S + v.toH1 hm := by rw [map_sub]; abel
    rw [hadd, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm, norm_sub_rev] at htri
    linarith
  · have htri := semiDiscreteH1Norm_add_le hm h (S + v.toH1 hm) ((u - v).toH1 hm)
    have hadd : (S + v.toH1 hm) + (u - v).toH1 hm = S + u.toH1 hm := by rw [map_sub]; abel
    rw [hadd, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm] at htri
    linarith

/-- `shiftedClosedBall hm h R S` is closed in `SemiDiscreteH10 N n m a b h`. -/
theorem isClosed_shiftedClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h R : ℝ)
    (S : SemiDiscreteH1 N n m a b) :
    IsClosed (shiftedClosedBall hm h R S) :=
  isClosed_Iic.preimage (continuous_semiDiscreteH1Norm_add_toH1 hm h S)

/-- Every `u : SemiDiscreteH10 N n m a b h` admits the metric ball inclusion
`Metric.ball u (R - semiDiscreteH1Norm hm h (S + u.toH1 hm)) ⊆ shiftedOpenBall hm h R S`
(which is non-vacuous whenever `u ∈ shiftedOpenBall hm h R S`). -/
theorem ball_subset_shiftedOpenBall {N n m : ℕ} {a b h R : ℝ} (hm : 2 ≤ m)
    (S : SemiDiscreteH1 N n m a b) (u : SemiDiscreteH10 N n m a b h) :
    Metric.ball u (R - semiDiscreteH1Norm hm h (S + u.toH1 hm)) ⊆ shiftedOpenBall hm h R S := by
  intro v hv
  rw [Metric.mem_ball, dist_eq_norm] at hv
  rw [mem_shiftedOpenBall]
  have hadd : S + v.toH1 hm = (S + u.toH1 hm) + (v - u).toH1 hm := by rw [map_sub]; abel
  rw [hadd]
  calc semiDiscreteH1Norm hm h ((S + u.toH1 hm) + (v - u).toH1 hm)
      ≤ semiDiscreteH1Norm hm h (S + u.toH1 hm) + semiDiscreteH1Norm hm h ((v - u).toH1 hm) :=
        semiDiscreteH1Norm_add_le hm h _ _
    _ = semiDiscreteH1Norm hm h (S + u.toH1 hm) + ‖v - u‖ := by
        rw [SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]
    _ < R := by linarith

/-- **Affine strongly convex minimization on `semiDiscreteClosedBall`**: if
`semiDiscreteClosedBall hm hab h R P` is nonempty and `J : SemiDiscreteH1 N n m a b → ℝ` with
Riesz gradient `gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h` satisfies
directional differentiability and `κ`-strong convexity along `semiDiscreteClosedBall hm hab h R P`,
then `J` has a unique global minimizer `W_min` on `semiDiscreteClosedBall hm hab h R P`, satisfying
the variational inequality and quadratic growth on `semiDiscreteClosedBall hm hab h R P`. -/
theorem existsUnique_minimizer_semiDiscreteClosedBall {N n m : ℕ} {a b h R κ : ℝ}
    (hm : 2 ≤ m) (hab : a < b) {P : SemiDiscreteBoundaryTrace N n m a b}
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty)
    {J : SemiDiscreteH1 N n m a b → ℝ}
    {gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h}
    (hκ : 0 < κ)
    (hdir : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, ∀ u : SemiDiscreteH10 N n m a b h,
      W + u.toH1 hm ∈ semiDiscreteClosedBall hm hab h R P →
      Tendsto (fun t : ℝ ↦ (J (W + t • u.toH1 hm) - J W) / t) (𝓝[>] 0) (𝓝 ⟪gradJ W, u⟫_ℝ))
    (hconv : ∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
        κ * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
          J W₂ - J W₁ - ⟪gradJ W₁, semiDiscreteDiffToH10 hm hab h hP⟫_ℝ) :
    (∃! W_min : SemiDiscreteH1 N n m a b,
      W_min ∈ semiDiscreteClosedBall hm hab h R P ∧
        ∀ W ∈ semiDiscreteClosedBall hm hab h R P, J W_min ≤ J W) ∧
    ∀ W_min : SemiDiscreteH1 N n m a b,
      W_min ∈ semiDiscreteClosedBall hm hab h R P →
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P, J W_min ≤ J W) →
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        ∀ hP : semiDiscreteTrace hm hab W_min = semiDiscreteTrace hm hab W,
          0 ≤ ⟪gradJ W_min, semiDiscreteDiffToH10 hm hab h hP⟫_ℝ) ∧
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        κ * semiDiscreteH1Norm hm h (W - W_min) ^ 2 ≤ J W - J W_min) := by
  let S : SemiDiscreteH1 N n m a b := semiDiscreteBoundaryLift hm a b P
  have hSP : semiDiscreteTrace hm hab S = P := semiDiscreteTrace_semiDiscreteBoundaryLift hm hab P
  let K : Set (SemiDiscreteH10 N n m a b h) := shiftedClosedBall hm h R S
  have hK_ne : K.Nonempty := (nonempty_shiftedClosedBall_iff hm hab hSP).mpr hne
  let I : SemiDiscreteH10 N n m a b h → ℝ := fun u ↦ J (S + u.toH1 hm)
  let gI : SemiDiscreteH10 N n m a b h → SemiDiscreteH10 N n m a b h :=
    fun u ↦ gradJ (S + u.toH1 hm)
  have hdirI : ∀ u ∈ K, ∀ v ∈ K,
      Tendsto (fun t : ℝ ↦ (I (u + t • (v - u)) - I u) / t) (𝓝[>] 0) (𝓝 ⟪gI u, v - u⟫_ℝ) := by
    intro u hu v hv
    have huW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu
    have hvW : (S + u.toH1 hm) + (v - u).toH1 hm ∈ semiDiscreteClosedBall hm hab h R P := by
      rw [show (S + u.toH1 hm) + (v - u).toH1 hm = S + v.toH1 hm from by rw [map_sub]; abel]
      exact (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hv
    refine (hdir (S + u.toH1 hm) huW (v - u) hvW).congr fun t ↦ ?_
    dsimp only [I]
    rw [map_add, map_smul, add_assoc]
  have hconvI : ∀ u ∈ K, ∀ v ∈ K, κ * ‖v - u‖ ^ 2 ≤ I v - I u - ⟪gI u, v - u⟫_ℝ := by
    intro u hu v hv
    have huW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu
    have hvW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hv
    have hPuv := huW.1.trans hvW.1.symm
    have hdiff_eq : semiDiscreteDiffToH10 hm hab h hPuv = v - u := by
      apply SemiDiscreteH10.toH1_injective hm
      rw [semiDiscreteDiffToH10_toH1, map_sub]; abel
    have hnorm_eq : semiDiscreteH1Norm hm h ((S + v.toH1 hm) - (S + u.toH1 hm)) = ‖v - u‖ := by
      rw [show (S + v.toH1 hm) - (S + u.toH1 hm) = (v - u).toH1 hm from by rw [map_sub]; abel,
        SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]
    have hsc := hconv (S + u.toH1 hm) huW (S + v.toH1 hm) hvW hPuv
    rwa [hdiff_eq, hnorm_eq] at hsc
  obtain ⟨⟨u_min, ⟨hu_min_K, hu_isMin⟩, hu_uniq⟩, hprop⟩ :=
    existsUnique_minimizer_of_stronglyConvexOn hK_ne (convex_shiftedClosedBall hm h R S)
      (isClosed_shiftedClosedBall hm h R S) hκ hdirI hconvI
  refine ⟨⟨S + u_min.toH1 hm, ⟨(add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu_min_K,
      fun W hW ↦ ?_⟩, ?_⟩, ?_⟩
  · have hle := hu_isMin _ (semiDiscreteDiffToH10_mem_shiftedClosedBall hm hab hSP hW)
    dsimp only [I] at hle
    rwa [add_semiDiscreteDiffToH10_toH1] at hle
  · rintro W ⟨hW_mem, hW_min⟩
    let v := semiDiscreteDiffToH10 hm hab h (hSP.trans hW_mem.1.symm)
    have hv_eq : S + v.toH1 hm = W := add_semiDiscreteDiffToH10_toH1 hm hab h _
    have hvu : v = u_min := hu_uniq v
      ⟨semiDiscreteDiffToH10_mem_shiftedClosedBall hm hab hSP hW_mem, fun w hw ↦ by
        dsimp only [I]
        rw [hv_eq]
        exact hW_min _ ((add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hw)⟩
    rw [← hv_eq, hvu]
  · intro W_min hW_min_mem hW_min_le
    let u₀ := semiDiscreteDiffToH10 hm hab h (hSP.trans hW_min_mem.1.symm)
    have hu₀_eq : S + u₀.toH1 hm = W_min := add_semiDiscreteDiffToH10_toH1 hm hab h _
    obtain ⟨hvi, hqg⟩ := hprop u₀
      (semiDiscreteDiffToH10_mem_shiftedClosedBall hm hab hSP hW_min_mem) fun w hw ↦ by
        dsimp only [I]
        rw [hu₀_eq]
        exact hW_min_le _ ((add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hw)
    constructor
    · intro W hW hP
      let v := semiDiscreteDiffToH10 hm hab h (hSP.trans hW.1.symm)
      have hv_eq : S + v.toH1 hm = W := add_semiDiscreteDiffToH10_toH1 hm hab h _
      have hdiff_eq : semiDiscreteDiffToH10 hm hab h hP = v - u₀ := by
        apply SemiDiscreteH10.toH1_injective hm
        rw [semiDiscreteDiffToH10_toH1, map_sub, ← hv_eq, ← hu₀_eq]; abel
      have hvi_v := hvi v (semiDiscreteDiffToH10_mem_shiftedClosedBall hm hab hSP hW)
      dsimp only [gI] at hvi_v
      rwa [hu₀_eq, ← hdiff_eq] at hvi_v
    · intro W hW
      let v := semiDiscreteDiffToH10 hm hab h (hSP.trans hW.1.symm)
      have hv_eq : S + v.toH1 hm = W := add_semiDiscreteDiffToH10_toH1 hm hab h _
      have hqg_v := hqg v (semiDiscreteDiffToH10_mem_shiftedClosedBall hm hab hSP hW)
      dsimp only [I] at hqg_v
      have hnorm_eq : ‖v - u₀‖ = semiDiscreteH1Norm hm h (W - W_min) := by
        rw [← SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm, map_sub, ← hv_eq, ← hu₀_eq]
        congr 1; abel
      rwa [hu₀_eq, hv_eq, hnorm_eq] at hqg_v

/-- If a minimizer `W_min` of `J` on `semiDiscreteClosedBall hm hab h R P` belongs to the open ball
`semiDiscreteBall hm hab h R P`, then its Riesz gradient `gradJ W_min` vanishes. -/
theorem grad_eq_zero_of_minimizer_mem_semiDiscreteBall {N n m : ℕ} {a b h R : ℝ}
    (hm : 2 ≤ m) (hab : a < b) {P : SemiDiscreteBoundaryTrace N n m a b}
    {J : SemiDiscreteH1 N n m a b → ℝ}
    {gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h}
    (hdir : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, ∀ u : SemiDiscreteH10 N n m a b h,
      W + u.toH1 hm ∈ semiDiscreteClosedBall hm hab h R P →
      Tendsto (fun t : ℝ ↦ (J (W + t • u.toH1 hm) - J W) / t) (𝓝[>] 0) (𝓝 ⟪gradJ W, u⟫_ℝ))
    {W_min : SemiDiscreteH1 N n m a b}
    (hW_open : W_min ∈ semiDiscreteBall hm hab h R P)
    (hmin : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, J W_min ≤ J W) :
    gradJ W_min = 0 := by
  let S : SemiDiscreteH1 N n m a b := semiDiscreteBoundaryLift hm a b P
  have hSP : semiDiscreteTrace hm hab S = P := semiDiscreteTrace_semiDiscreteBoundaryLift hm hab P
  let K : Set (SemiDiscreteH10 N n m a b h) := shiftedClosedBall hm h R S
  let u₀ := semiDiscreteDiffToH10 hm hab h (hSP.trans hW_open.1.symm)
  have hu₀_eq : S + u₀.toH1 hm = W_min := add_semiDiscreteDiffToH10_toH1 hm hab h _
  let r : ℝ := R - semiDiscreteH1Norm hm h (S + u₀.toH1 hm)
  have hr_pos : 0 < r := by dsimp only [r]; rw [hu₀_eq]; linarith [hW_open.2]
  have hball_sub : Metric.ball u₀ r ⊆ K :=
    (ball_subset_shiftedOpenBall hm S u₀).trans
      (shiftedOpenBall_subset_shiftedClosedBall hm h R S)
  let I : SemiDiscreteH10 N n m a b h → ℝ := fun u ↦ J (S + u.toH1 hm)
  let gI : SemiDiscreteH10 N n m a b h → SemiDiscreteH10 N n m a b h :=
    fun u ↦ gradJ (S + u.toH1 hm)
  have hdirI : ∀ u ∈ K, ∀ v ∈ K,
      Tendsto (fun t : ℝ ↦ (I (u + t • (v - u)) - I u) / t) (𝓝[>] 0) (𝓝 ⟪gI u, v - u⟫_ℝ) := by
    intro u hu v hv
    have huW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu
    have hvW : (S + u.toH1 hm) + (v - u).toH1 hm ∈ semiDiscreteClosedBall hm hab h R P := by
      rw [show (S + u.toH1 hm) + (v - u).toH1 hm = S + v.toH1 hm from by rw [map_sub]; abel]
      exact (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hv
    refine (hdir (S + u.toH1 hm) huW (v - u) hvW).congr fun t ↦ ?_
    dsimp only [I]
    rw [map_add, map_smul, add_assoc]
  have hminI : ∀ v ∈ K, I u₀ ≤ I v := fun v hv ↦ by
    dsimp only [I]
    rw [hu₀_eq]
    exact hmin _ ((add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hv)
  have hg0 := grad_eq_zero_of_isMinOn_of_ball_subset (convex_shiftedClosedBall hm h R S)
    hminI hdirI hr_pos hball_sub
  dsimp only [gI] at hg0
  rwa [hu₀_eq] at hg0

/-- Semi-discrete gradient descent sequence:
`W_0 = W₀` and `W_{k+1} = W_k - γ • (gradJ W_k).toH1 hm`. -/
def semiDiscreteGradIter {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h)
    (γ : ℝ) (W₀ : SemiDiscreteH1 N n m a b) (k : ℕ) : SemiDiscreteH1 N n m a b :=
  Nat.rec W₀ (fun _ Wk ↦ Wk - γ • (gradJ Wk).toH1 hm) k

/-- Unfolding identity for `semiDiscreteGradIter`. -/
theorem semiDiscreteGradIter_def {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h)
    (γ : ℝ) (W₀ : SemiDiscreteH1 N n m a b) (k : ℕ) :
    semiDiscreteGradIter hm gradJ γ W₀ k =
      Nat.rec W₀ (fun _ Wk ↦ Wk - γ • (gradJ Wk).toH1 hm) k := rfl

@[simp, grind =]
theorem semiDiscreteGradIter_zero {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h)
    (γ : ℝ) (W₀ : SemiDiscreteH1 N n m a b) :
    semiDiscreteGradIter hm gradJ γ W₀ 0 = W₀ := rfl

@[simp, grind =]
theorem semiDiscreteGradIter_succ {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h)
    (γ : ℝ) (W₀ : SemiDiscreteH1 N n m a b) (k : ℕ) :
    semiDiscreteGradIter hm gradJ γ W₀ (k + 1) =
      semiDiscreteGradIter hm gradJ γ W₀ k -
        γ • (gradJ (semiDiscreteGradIter hm gradJ γ W₀ k)).toH1 hm := rfl

/-- Every iterate of `semiDiscreteGradIter` preserves the boundary trace of `W₀`. -/
@[simp, grind =]
theorem semiDiscreteTrace_semiDiscreteGradIter {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h)
    (γ : ℝ) (W₀ : SemiDiscreteH1 N n m a b) (k : ℕ) :
    semiDiscreteTrace hm hab (semiDiscreteGradIter hm gradJ γ W₀ k) =
      semiDiscreteTrace hm hab W₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [semiDiscreteGradIter_succ, map_sub, map_smul, SemiDiscreteH10.semiDiscreteTrace_toH1,
        smul_zero, sub_zero, ih]

/-- **Affine open-ball invariance and geometric convergence of gradient descent**:
if `0 < R`, `W₀, W_min ∈ semiDiscreteBall hm hab h (R / 3) P`, `W_min` minimizes `J` on
`semiDiscreteClosedBall hm hab h R P`, and `gradJ` is `L`-Lipschitz (`0 < L`) with `κ`-strong
convexity (`0 < κ`) on `semiDiscreteClosedBall hm hab h R P`, then there exist `γ > 0` and
`θ ∈ Ioo (0 : ℝ) 1` such that every iterate `W_k = semiDiscreteGradIter hm gradJ γ W₀ k` stays in
`semiDiscreteBall hm hab h R P` and satisfies
`semiDiscreteH1Norm hm h (W_k - W_min) ≤ θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min)`. -/
theorem semiDiscreteGradIter_mem_and_converges {N n m : ℕ} {a b h R κ L : ℝ}
    (hm : 2 ≤ m) (hab : a < b) (hR : 0 < R) {P : SemiDiscreteBoundaryTrace N n m a b}
    {J : SemiDiscreteH1 N n m a b → ℝ}
    {gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h}
    (hκ : 0 < κ) (hL : 0 < L)
    (hdir : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, ∀ u : SemiDiscreteH10 N n m a b h,
      W + u.toH1 hm ∈ semiDiscreteClosedBall hm hab h R P →
      Tendsto (fun t : ℝ ↦ (J (W + t • u.toH1 hm) - J W) / t) (𝓝[>] 0) (𝓝 ⟪gradJ W, u⟫_ℝ))
    (hlip : ∀ W₁ ∈ semiDiscreteBall hm hab h R P, ∀ W₂ ∈ semiDiscreteBall hm hab h R P,
      ‖gradJ W₁ - gradJ W₂‖ ≤ L * semiDiscreteH1Norm hm h (W₁ - W₂))
    (hconv : ∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
        κ * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
          J W₂ - J W₁ - ⟪gradJ W₁, semiDiscreteDiffToH10 hm hab h hP⟫_ℝ)
    {W_min : SemiDiscreteH1 N n m a b}
    (hW_min_third : W_min ∈ semiDiscreteBall hm hab h (R / 3) P)
    (hW_min_isMin : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, J W_min ≤ J W) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ W₀ ∈ semiDiscreteBall hm hab h (R / 3) P, ∀ k : ℕ,
        semiDiscreteGradIter hm gradJ γ W₀ k ∈ semiDiscreteBall hm hab h R P ∧
        semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ k - W_min) ≤
          θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) := by
  let S : SemiDiscreteH1 N n m a b := semiDiscreteBoundaryLift hm a b P
  have hSP : semiDiscreteTrace hm hab S = P := semiDiscreteTrace_semiDiscreteBoundaryLift hm hab P
  let U : Set (SemiDiscreteH10 N n m a b h) := shiftedOpenBall hm h R S
  let gU : SemiDiscreteH10 N n m a b h → SemiDiscreteH10 N n m a b h :=
    fun u ↦ gradJ (S + u.toH1 hm)
  have hlipU : ∀ u ∈ U, ∀ v ∈ U, ‖gU u - gU v‖ ≤ L * ‖u - v‖ := by
    intro u hu v hv
    have huB := (add_toH1_mem_semiDiscreteBall_iff hm hab hSP).mpr hu
    have hvB := (add_toH1_mem_semiDiscreteBall_iff hm hab hSP).mpr hv
    have hsub : (S + u.toH1 hm) - (S + v.toH1 hm) = (u - v).toH1 hm := by rw [map_sub]; abel
    simpa only [gU, hsub, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm] using
      hlip (S + u.toH1 hm) huB (S + v.toH1 hm) hvB
  have hmonoU : ∀ u ∈ U, ∀ v ∈ U, 2 * κ * ‖u - v‖ ^ 2 ≤ ⟪gU u - gU v, u - v⟫_ℝ := by
    let K := shiftedClosedBall hm h R S
    let I : SemiDiscreteH10 N n m a b h → ℝ := fun u ↦ J (S + u.toH1 hm)
    have hconvK : ∀ u ∈ K, ∀ v ∈ K, κ * ‖v - u‖ ^ 2 ≤ I v - I u - ⟪gU u, v - u⟫_ℝ := by
      intro u hu v hv
      have huW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu
      have hvW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hv
      have hPuv := huW.1.trans hvW.1.symm
      have hdiff_eq : semiDiscreteDiffToH10 hm hab h hPuv = v - u := by
        apply SemiDiscreteH10.toH1_injective hm
        rw [semiDiscreteDiffToH10_toH1, map_sub]; abel
      have hnorm_eq : semiDiscreteH1Norm hm h ((S + v.toH1 hm) - (S + u.toH1 hm)) = ‖v - u‖ := by
        rw [show (S + v.toH1 hm) - (S + u.toH1 hm) = (v - u).toH1 hm from by rw [map_sub]; abel,
          SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]
      have hsc := hconv (S + u.toH1 hm) huW (S + v.toH1 hm) hvW hPuv
      rwa [hdiff_eq, hnorm_eq] at hsc
    intro u hu v hv
    exact strong_monotone_of_stronglyConvexOn hconvK
      (shiftedOpenBall_subset_shiftedClosedBall hm h R S hu)
      (shiftedOpenBall_subset_shiftedClosedBall hm h R S hv)
  obtain ⟨γ, hγ_pos, θ, hθ_mem, hcontr⟩ := exists_gradStep_contraction hκ hL hlipU hmonoU
  have hW_min_R : W_min ∈ semiDiscreteBall hm hab h R P :=
    ⟨hW_min_third.1, hW_min_third.2.trans (by linarith)⟩
  have hgrad_min : gradJ W_min = 0 :=
    grad_eq_zero_of_minimizer_mem_semiDiscreteBall hm hab hdir hW_min_R hW_min_isMin
  let u_min := semiDiscreteDiffToH10 hm hab h (hSP.trans hW_min_R.1.symm)
  have hu_min_U : u_min ∈ U := semiDiscreteDiffToH10_mem_shiftedOpenBall hm hab hSP hW_min_R
  have hu_min_eq : S + u_min.toH1 hm = W_min := add_semiDiscreteDiffToH10_toH1 hm hab h _
  have hgU_min : gU u_min = 0 := by dsimp only [gU]; rw [hu_min_eq, hgrad_min]
  refine ⟨γ, hγ_pos, θ, hθ_mem, fun W₀ hW₀ k ↦ ?_⟩
  have hinit_dist : semiDiscreteH1Norm hm h (W₀ - W_min) < 2 * R / 3 := by
    rw [sub_eq_add_neg]
    calc semiDiscreteH1Norm hm h (W₀ + (-W_min))
        ≤ semiDiscreteH1Norm hm h W₀ + semiDiscreteH1Norm hm h (-W_min) :=
          semiDiscreteH1Norm_add_le hm h _ _
      _ = semiDiscreteH1Norm hm h W₀ + semiDiscreteH1Norm hm h W_min := by
          rw [semiDiscreteH1Norm_neg]
      _ < R / 3 + R / 3 := add_lt_add hW₀.2 hW_min_third.2
      _ = 2 * R / 3 := by ring
  induction k with
  | zero => exact ⟨⟨hW₀.1, hW₀.2.trans (by linarith)⟩, by simp⟩
  | succ k ih =>
      obtain ⟨hk_ball, hk_err⟩ := ih
      let uk := semiDiscreteDiffToH10 hm hab h (hSP.trans hk_ball.1.symm)
      have huk_U : uk ∈ U := semiDiscreteDiffToH10_mem_shiftedOpenBall hm hab hSP hk_ball
      have huk_eq : S + uk.toH1 hm = semiDiscreteGradIter hm gradJ γ W₀ k :=
        add_semiDiscreteDiffToH10_toH1 hm hab h _
      have hstep_sub : semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min =
          ((uk - γ • gU uk) - (u_min - γ • gU u_min)).toH1 hm := by
        rw [semiDiscreteGradIter_succ, hgU_min, smul_zero, sub_zero, map_sub, map_sub, map_smul]
        dsimp only [gU]
        rw [huk_eq, ← huk_eq, ← hu_min_eq]
        abel
      have hstep_norm :
          semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) ≤
            θ ^ (k + 1) * semiDiscreteH1Norm hm h (W₀ - W_min) := by
        rw [hstep_sub, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]
        have hc := hcontr uk huk_U u_min hu_min_U
        have hnorm_uk : ‖uk - u_min‖ =
            semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ k - W_min) := by
          rw [← SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm, map_sub, ← huk_eq, ← hu_min_eq]
          congr 1; abel
        rw [hnorm_uk] at hc
        calc ‖(uk - γ • gU uk) - (u_min - γ • gU u_min)‖
            ≤ θ * semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ k - W_min) := hc
          _ ≤ θ * (θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min)) :=
              mul_le_mul_of_nonneg_left hk_err hθ_mem.1.le
          _ = θ ^ (k + 1) * semiDiscreteH1Norm hm h (W₀ - W_min) := by rw [pow_succ']; ring
      refine ⟨⟨by rw [semiDiscreteTrace_semiDiscreteGradIter hm hab, hW₀.1], ?_⟩, hstep_norm⟩
      have herr_lt :
          semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) <
            2 * R / 3 := by
        calc semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min)
            ≤ θ ^ (k + 1) * semiDiscreteH1Norm hm h (W₀ - W_min) := hstep_norm
          _ ≤ 1 * semiDiscreteH1Norm hm h (W₀ - W_min) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hθ_mem.1.le hθ_mem.2.le)
                (semiDiscreteH1Norm_nonneg hm h _)
          _ < 2 * R / 3 := by rw [one_mul]; exact hinit_dist
      calc semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1))
          = semiDiscreteH1Norm hm h
              ((semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) + W_min) := by
            rw [sub_add_cancel]
        _ ≤ semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) +
              semiDiscreteH1Norm hm h W_min :=
            semiDiscreteH1Norm_add_le hm h _ _
        _ < 2 * R / 3 + R / 3 := add_lt_add herr_lt hW_min_third.2
        _ = R := by ring

/-- **Empty-ball counterexample for `semiDiscreteClosedBall`**: for any `2 ≤ m`, `a < b`, `h : ℝ`,
`1 ≤ N`, and `0 < R`, there exists boundary data `P : SemiDiscreteBoundaryTrace N n m a b` such
that `semiDiscreteClosedBall hm hab h R P = ∅`. -/
theorem exists_empty_semiDiscreteClosedBall {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (h : ℝ) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∃ P : SemiDiscreteBoundaryTrace N n m a b, semiDiscreteClosedBall hm hab h R P = ∅ := by
  let C : ℝ := TauCeti.sobolevIntervalConst (b - a) * R + 1
  let P : SemiDiscreteBoundaryTrace N n m a b := { bottom := fun _ _ ↦ C, top := 0, lateral := 0 }
  refine ⟨P, Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦ ?_⟩
  let j₀ : InteriorGridIndex n m := fun _ ↦ ⟨0, by omega⟩
  let s₀ : Fin N := ⟨0, by omega⟩
  have habs := abs_semiDiscreteRep_interior_le hm hab h W j₀ s₀ ⟨a, left_mem_Icc.mpr hab.le⟩
  rw [semiDiscreteRep_bottom_interior, hW.1] at habs
  have hbot : P.bottom j₀ s₀ = C := rfl
  have hC_pos : 0 < C := by
    dsimp only [C]; have := TauCeti.sobolevIntervalConst_nonneg (b - a); positivity
  rw [hbot, abs_of_pos hC_pos] at habs
  have hle := mul_le_mul_of_nonneg_left hW.2 (TauCeti.sobolevIntervalConst_nonneg (b - a))
  dsimp only [C] at habs
  linarith

end AffineBalls

/-! ### 3. One-Dimensional Carleman-Weighted Agmon–Young Inequalities on `SemiDiscreteH10` -/

section CarlemanAgmonYoung

local instance instIsFiniteMeasureRteIntervalAgmon (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((rteIntervalOpen a b : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- **Scalar 1D Agmon inequality on `W_0^{1,2}(a, b)`**: for any zero-trace Sobolev function
`w : W1p0 volume (rteIntervalOpen a b) 2` on `a < b` and any `t ∈ Icc a b`,
`(intervalRepresentativeL hab w t) ^ 2 ≤ 2 * ‖value w‖ * ‖gradient w‖`. -/
theorem sq_intervalRepresentativeL_le_two_mul_norm_of_mem_w1p0 {a b : ℝ} (hab : a < b)
    (w : W1p0 volume (rteIntervalOpen a b) 2) (t : Icc a b) :
    (W1p.intervalRepresentativeL hab (w : W1p volume (rteIntervalOpen a b) 2) t) ^ 2 ≤
      2 * ‖W1p.value (w : W1p volume (rteIntervalOpen a b) 2)‖ *
        ‖W1p.gradient (w : W1p volume (rteIntervalOpen a b) 2)‖ := by
  let u : W1p volume (rteIntervalOpen a b) 2 := (w : W1p volume (rteIntervalOpen a b) 2)
  let f : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hf_ac := W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hf_der := W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  have hsub_uIcc : uIcc a t.val ⊆ uIcc a b := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl t.property.2
  have hsub_uIoc : uIoc a t.val ⊆ uIoc a b := by
    rw [uIoc_of_le t.property.1, uIoc_of_le hab.le]; exact Ioc_subset_Ioc le_rfl t.property.2
  have hf_der_at : ∀ᵐ τ, τ ∈ uIoc a t.val → HasDerivAt f (W1p.gradient u τ) τ :=
    hf_der.mono fun τ hτ hmem ↦ hτ (hsub_uIoc hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hf_ac.mono hsub_uIcc) (hf_ac.mono hsub_uIcc) hf_der_at hf_der_at
  rw [intervalIntegral.integral_congr (fun τ _ ↦ mul_comm (W1p.gradient u τ) (f τ))] at hibp
  change ∫ τ in a..t.val, f τ * W1p.gradient u τ =
      f t.val * f t.val - f a * f a - ∫ τ in a..t.val, f τ * W1p.gradient u τ at hibp
  have hfa : f a = 0 := by
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab w.2
    rw [W1p.intervalTraceL_apply] at htr
    have ha : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 :=
      congrArg Prod.fst htr
    simpa only [f, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using ha
  have hft : f t.val = W1p.intervalRepresentativeL hab u t := by
    simp only [f, projIcc_of_mem hab.le t.property]
  have hsq_eq : (W1p.intervalRepresentativeL hab u t) ^ 2 =
      2 * ∫ τ in a..t.val, f τ * W1p.gradient u τ := by
    rw [hfa, mul_zero, sub_zero, hft, ← sq] at hibp
    linarith [hibp]
  have hprod_ae : (fun τ ↦ |f τ * W1p.gradient u τ|) =ᵐ[volume.restrict (Ioo a b)]
      (fun τ ↦ |(W1p.value u) τ * (W1p.gradient u) τ|) := by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with τ hτ
    rw [hτ]
  have hint_prod : Integrable (fun τ ↦ |(W1p.value u) τ * (W1p.gradient u) τ|)
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.gradient u))).abs
  have hint_f : IntegrableOn (fun τ ↦ |f τ * W1p.gradient u τ|) (Ioc a b) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hint_prod.congr hprod_ae.symm
  have hbound_int : ∫ τ in a..t.val, f τ * W1p.gradient u τ ≤
      ∫ τ in Ioo a b, |(W1p.value u) τ * (W1p.gradient u) τ| := by
    calc ∫ τ in a..t.val, f τ * W1p.gradient u τ
        ≤ |∫ τ in a..t.val, f τ * W1p.gradient u τ| := le_abs_self _
      _ = ‖∫ τ in a..t.val, f τ * W1p.gradient u τ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in uIoc a t.val, ‖f τ * W1p.gradient u τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ = ∫ τ in Ioc a t.val, |f τ * W1p.gradient u τ| := by
          rw [uIoc_of_le t.property.1]; simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ τ in Ioc a b, |f τ * W1p.gradient u τ| :=
          setIntegral_mono_set hint_f (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Ioc_subset_Ioc le_rfl t.property.2).eventuallySubset
      _ = ∫ τ in Ioo a b, |f τ * W1p.gradient u τ| := integral_Ioc_eq_integral_Ioo
      _ = ∫ τ in Ioo a b, |(W1p.value u) τ * (W1p.gradient u) τ| := integral_congr_ae hprod_ae
  have hcs : ∫ τ in Ioo a b, |(W1p.value u) τ * (W1p.gradient u) τ| ≤
      ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
    have hv_mem := (Lp.memLp (W1p.value u)).norm
    have hg_mem := (Lp.memLp (W1p.gradient u)).norm
    let vAbs := hv_mem.toLp (fun τ ↦ ‖W1p.value u τ‖)
    let gAbs := hg_mem.toLp (fun τ ↦ ‖W1p.gradient u τ‖)
    have hv_norm : ‖vAbs‖ = ‖W1p.value u‖ := by
      have hsq : ‖vAbs‖ ^ 2 = ‖W1p.value u‖ ^ 2 := by
        rw [MemLp.norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (Eventually.of_forall fun τ ↦ by dsimp only; rw [norm_norm])
      nlinarith [norm_nonneg vAbs, norm_nonneg (W1p.value u), hsq]
    have hg_norm : ‖gAbs‖ = ‖W1p.gradient u‖ := by
      have hsq : ‖gAbs‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
        rw [MemLp.norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (Eventually.of_forall fun τ ↦ by dsimp only; rw [norm_norm])
      nlinarith [norm_nonneg gAbs, norm_nonneg (W1p.gradient u), hsq]
    have hinner_eq : ⟪vAbs, gAbs⟫_ℝ =
        ∫ τ in Ioo a b, |(W1p.value u) τ * (W1p.gradient u) τ| := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp, hg_mem.coeFn_toLp] with τ h1 h2
      have h1' : vAbs τ = |W1p.value u τ| := h1.trans (Real.norm_eq_abs _)
      have h2' : gAbs τ = |W1p.gradient u τ| := h2.trans (Real.norm_eq_abs _)
      rw [RCLike.inner_apply, conj_trivial, h1', h2', mul_comm, abs_mul]
    calc ∫ τ in Ioo a b, |(W1p.value u) τ * (W1p.gradient u) τ|
        = ⟪vAbs, gAbs⟫_ℝ := hinner_eq.symm
      _ ≤ |⟪vAbs, gAbs⟫_ℝ| := le_abs_self _
      _ = ‖⟪vAbs, gAbs⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖vAbs‖ * ‖gAbs‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
      _ = ‖W1p.value u‖ * ‖W1p.gradient u‖ := by rw [hv_norm, hg_norm]
  linarith [hsq_eq, hbound_int, hcs]

/-- **Pointwise Carleman-weighted Agmon bound on `SemiDiscreteH10`**: for every `2 ≤ m`, `a < b`,
`lam : ℝ`, `u : SemiDiscreteH10 N n m a b h`, interior index `j`, mode `s`, and `t ∈ Icc a b`,
`exp (2 * lam * t) * (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s t) ^ 2` is at
most `2 * ‖carlemanWeightL2 a b lam u.value j s‖ *`
`(‖carlemanWeightL2 a b lam u.derivY j s‖ + |lam| * ‖carlemanWeightL2 a b lam u.value j s‖)`. -/
theorem exp_mul_sq_semiDiscreteRep_le {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (lam : ℝ) (u : SemiDiscreteH10 N n m a b h) (j : InteriorGridIndex n m) (s : Fin N)
    (t : Icc a b) :
    Real.exp (2 * lam * t.1) *
        (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s t) ^ 2 ≤
      2 * ‖carlemanWeightL2 a b lam u.value j s‖ *
        (‖carlemanWeightL2 a b lam u.derivY j s‖ +
          |lam| * ‖carlemanWeightL2 a b lam u.value j s‖) := by
  let ψ : ℝ → ℝ := fun y ↦ Real.exp (lam * y)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (((contDiff_const (c := lam)).mul contDiff_id).exp).of_le (by exact_mod_cast le_top)
  let M₀ : ℝ := max (Real.exp (lam * a)) (Real.exp (lam * b))
  let M : ℝ := M₀ + |lam| * M₀
  have hM_nn : 0 ≤ M := by positivity
  have hψ_le_M₀ : ∀ y ∈ (rteIntervalOpen a b : Opens ℝ), ψ y ≤ M₀ := fun y hy ↦ by
    rcases le_or_gt 0 lam with hlam | hlam
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le hlam))
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1.le hlam.le))
  have hψ_grad : ∀ y : ℝ, ∇ ψ y = lam * ψ y := fun y ↦ by
    have hder : HasDerivAt ψ (lam * ψ y) y := by
      simpa only [ψ, id_eq, mul_one, mul_comm (Real.exp (lam * y)) lam] using
        ((hasDerivAt_id y).const_mul lam).exp
    rw [gradient_eq_deriv', hder.deriv]
  have hψ_bd : ∀ y ∈ (rteIntervalOpen a b : Opens ℝ), |ψ y| ≤ M := fun y hy ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [hψ_le_M₀ y hy, mul_nonneg (abs_nonneg lam) (by positivity : 0 ≤ M₀)]
  have hgrad_bd : ∀ y ∈ (rteIntervalOpen a b : Opens ℝ), ‖∇ ψ y‖ ≤ M := fun y hy ↦ by
    rw [hψ_grad y, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left (hψ_le_M₀ y hy) (abs_nonneg lam),
      (by positivity : 0 ≤ M₀)]
  let q : W1p volume (rteIntervalOpen a b) 2 := u.toInterior j s
  let v : W1p volume (rteIntervalOpen a b) 2 := W1p.contDiffSMul ψ hψ_cd hM_nn hψ_bd hgrad_bd q
  have hv_val : W1p.value v =ᵐ[volume.restrict (Ioo a b)] fun y ↦ ψ y * W1p.value q y := by
    filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hM_nn hψ_bd hgrad_bd q] with y hy
    simpa only [smul_eq_mul] using hy
  have hv_grad : W1p.gradient v =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ ψ y * W1p.gradient q y + lam * (ψ y * W1p.value q y) := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ_cd hM_nn hψ_bd hgrad_bd q] with y hy
    rw [hy, hψ_grad y, smul_eq_mul, smul_eq_mul]; ring
  have hv_rep : W1p.intervalRepresentativeL hab v =
      ⟨fun τ : Icc a b ↦ ψ τ.1 * W1p.intervalRepresentativeL hab q τ,
        (hψ_cd.continuous.comp continuous_subtype_val).mul
          (W1p.intervalRepresentativeL hab q).continuous⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hab v _).2
    filter_upwards [hv_val, W1p.value_ae_eq_intervalRepresentativeL hab q,
      ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hyI
    rw [hy1, hy2, projIcc_of_mem hab.le (Ioo_subset_Icc_self hyI)]; rfl
  have hv_mem : v ∈ w1p0Submodule volume (rteIntervalOpen a b) 2 := by
    refine (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab v).2 ?_
    have hq_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (u.toInterior j s).2
    rw [W1p.intervalTraceL_apply] at hq_tr ⊢
    rw [hv_rep]
    have ha : W1p.intervalRepresentativeL hab q ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 :=
      congrArg Prod.fst hq_tr
    have hb : W1p.intervalRepresentativeL hab q ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 :=
      congrArg Prod.snd hq_tr
    dsimp only [ContinuousMap.coe_mk]
    rw [ha, hb, mul_zero, mul_zero]; rfl
  have hagmon := sq_intervalRepresentativeL_le_two_mul_norm_of_mem_w1p0 hab ⟨v, hv_mem⟩ t
  have hlhs : (W1p.intervalRepresentativeL hab v t) ^ 2 =
      Real.exp (2 * lam * t.1) *
        (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s t) ^ 2 := by
    rw [hv_rep, semiDiscreteRep_def, u.toH1_interior]
    dsimp only [ContinuousMap.coe_mk, ψ, q]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1; push_cast; ring_nf
  have hv_val_eq : W1p.value v = carlemanWeightL2 a b lam u.value j s := by
    apply Lp.ext
    filter_upwards [hv_val, carlemanWeightL2_apply_ae a b lam u.value j s] with y hy1 hy2
    rw [hy1, hy2]; rfl
  have hv_grad_eq : W1p.gradient v =
      carlemanWeightL2 a b lam u.derivY j s + lam • carlemanWeightL2 a b lam u.value j s := by
    apply Lp.ext
    filter_upwards [hv_grad,
      Lp.coeFn_add (carlemanWeightL2 a b lam u.derivY j s)
        (lam • carlemanWeightL2 a b lam u.value j s),
      carlemanWeightL2_apply_ae a b lam u.derivY j s,
      Lp.coeFn_smul lam (carlemanWeightL2 a b lam u.value j s),
      carlemanWeightL2_apply_ae a b lam u.value j s] with y hyg hadd hyd hsm hyv
    rw [hyg, hadd, Pi.add_apply, hyd, hsm, Pi.smul_apply, hyv, smul_eq_mul]; rfl
  have hgrad_norm : ‖W1p.gradient v‖ ≤
      ‖carlemanWeightL2 a b lam u.derivY j s‖ +
        |lam| * ‖carlemanWeightL2 a b lam u.value j s‖ := by
    rw [hv_grad_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  rw [hlhs, hv_val_eq] at hagmon
  exact hagmon.trans (mul_le_mul_of_nonneg_left hgrad_norm (by positivity))

private lemma memLp_two_sqrt_sum_sq {N n m : ℕ} {a b : ℝ}
    (Q : SemiDiscreteL2 N n m a b) (j : InteriorGridIndex n m) :
    MemLp (fun y ↦ Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2)) 2 (volume.restrict (Ioo a b)) := by
  have hmeas_sum : AEStronglyMeasurable (fun y ↦ ∑ s : Fin N, (Q j s y) ^ 2)
      (volume.restrict (Ioo a b)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun s _ ↦ (Lp.aestronglyMeasurable (Q j s)).pow 2
  have hmeas_sqrt := Real.continuous_sqrt.comp_aestronglyMeasurable hmeas_sum
  rw [memLp_two_iff_integrable_sq hmeas_sqrt]
  have heq : (fun y ↦ Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) ^ 2) =
      fun y ↦ ∑ s : Fin N, (Q j s y) ^ 2 := by
    funext y; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun s _ ↦ (Lp.memLp (Q j s)).integrable_sq

private lemma integral_sqrt_sum_sq_le {N n m : ℕ} {a b : ℝ} (hab : a < b)
    (Q : SemiDiscreteL2 N n m a b) (j : InteriorGridIndex n m) :
    ∫ y in Ioo a b, Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) ≤
      Real.sqrt (b - a) * ‖Q j‖ := by
  have hmem := memLp_two_sqrt_sum_sq Q j
  let fLp : Lp ℝ 2 (volume.restrict (Ioo a b)) := hmem.toLp _
  have hf_norm_sq : ‖fLp‖ ^ 2 = ‖Q j‖ ^ 2 := by
    rw [MemLp.norm_toLp_sq, PiLp.norm_sq_eq_of_L2]
    have heq : (fun y ↦ ‖Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2)‖ ^ 2) =
        fun y ↦ ∑ s : Fin N, (Q j s y) ^ 2 := by
      funext y
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [heq, integral_finsetSum (f := fun s y ↦ (Q j s y) ^ 2) Finset.univ
      (fun s _ ↦ (Lp.memLp (Q j s)).integrable_sq)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hf_norm : ‖fLp‖ = ‖Q j‖ := by
    nlinarith [norm_nonneg fLp, norm_nonneg (Q j), hf_norm_sq]
  have hL1 := Lp.integral_norm_le_mul_norm fLp
  have hvol : ((volume.restrict (Ioo a b)) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), ← Real.sqrt_eq_rpow]
  have hint_eq : ∫ y in Ioo a b, Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) =
      ∫ y in Ioo a b, ‖fLp y‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hint_eq]
  exact hL1.trans_eq (by rw [hvol, hf_norm])

/-- **Carleman-weighted Agmon–Young inequality on `SemiDiscreteH10` (linear-`|λ|` representative
form)**: for every `2 ≤ m`, `a < b`, `lam : ℝ`, `Q : SemiDiscreteL2 N n m a b`,
`u : SemiDiscreteH10 N n m a b h`, and `ε > 0`, the weighted cubic/quartic integral with
`semiDiscreteRep` is bounded by `ε * ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +`
`(2 * √(N * (b - a)) * ‖Q‖ * |lam| + N * (b - a) * ‖Q‖ ^ 2 / ε) *`
`‖carlemanWeightL2 a b lam u.value‖ ^ 2`. -/
theorem sum_integral_norm_mul_sq_rep_exp_le_linear {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (Q : SemiDiscreteL2 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) {ε : ℝ} (hε : 0 < ε) :
    (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
      Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N,
          (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2) *
        Real.exp (2 * lam * y)) ≤
      ε * ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
        (2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| +
          ((N : ℝ) * (b - a) * ‖Q‖ ^ 2) / ε) *
          ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  let V := carlemanWeightL2 a b lam u.value
  let D := carlemanWeightL2 a b lam u.derivY
  let B : InteriorGridIndex n m → ℝ := fun j ↦
    ∑ s : Fin N, 2 * ‖V j s‖ * (‖D j s‖ + |lam| * ‖V j s‖)
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ Finset.sum_nonneg fun s _ ↦ by positivity
  have hpt : ∀ j : InteriorGridIndex n m,
      ∫ y in Ioo a b, Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N,
          (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2) *
        Real.exp (2 * lam * y) ≤
      Real.sqrt (b - a) * ‖Q j‖ * B j := fun j ↦ by
    have hdom_int : Integrable (fun y ↦ Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) * B j)
        (volume.restrict (Ioo a b)) :=
      ((memLp_two_sqrt_sum_sq Q j).integrable (by norm_num)).mul_const (B j)
    have hmono : ∫ y in Ioo a b, Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
          (∑ s : Fin N,
            (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
              (projIcc a b hab.le y)) ^ 2) *
          Real.exp (2 * lam * y) ≤
        ∫ y in Ioo a b, Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) * B j := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ ?_) hdom_int ?_
      · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_pos _).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyI
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hyI), mul_comm _ (Real.exp _)]
        exact exp_mul_sq_semiDiscreteRep_le hm hab lam u j s ⟨y, Ioo_subset_Icc_self hyI⟩
    exact hmono.trans ((integral_mul_const _ _).trans_le
      ((mul_le_mul_of_nonneg_right (integral_sqrt_sum_sq_le hab Q j) (hB_nn j)).trans_eq (by ring)))
  have hQj_le : ∀ j : InteriorGridIndex n m, ‖Q j‖ ≤ ‖Q‖ := fun j ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg Q)
    have hQ_sq : ‖Q‖ ^ 2 = ∑ j' : InteriorGridIndex n m, ‖Q j'‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ Q
    rw [hQ_sq]
    exact Finset.single_le_sum (f := fun j' ↦ ‖Q j'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  have hj_bound : ∀ j : InteriorGridIndex n m,
      Real.sqrt (b - a) * ‖Q j‖ * B j ≤
        ε * ‖D j‖ ^ 2 +
          (2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| +
            ((N : ℝ) * (b - a) * ‖Q‖ ^ 2) / ε) * ‖V j‖ ^ 2 := fun j ↦ by
    have hexpB : Real.sqrt (b - a) * ‖Q j‖ * B j =
        (∑ s : Fin N, 2 * (Real.sqrt (b - a) * ‖Q j‖ * ‖V j s‖) * ‖D j s‖) +
          2 * Real.sqrt (b - a) * ‖Q j‖ * |lam| * ∑ s : Fin N, ‖V j s‖ ^ 2 := by
      dsimp only [B]
      rw [Finset.mul_sum]
      have hsplit : ∀ s : Fin N,
          Real.sqrt (b - a) * ‖Q j‖ * (2 * ‖V j s‖ * (‖D j s‖ + |lam| * ‖V j s‖)) =
            2 * (Real.sqrt (b - a) * ‖Q j‖ * ‖V j s‖) * ‖D j s‖ +
              2 * Real.sqrt (b - a) * ‖Q j‖ * |lam| * ‖V j s‖ ^ 2 := fun _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hyoung_s : ∀ s : Fin N,
        2 * (Real.sqrt (b - a) * ‖Q j‖ * ‖V j s‖) * ‖D j s‖ ≤
          ε * ‖D j s‖ ^ 2 + ((b - a) * ‖Q j‖ ^ 2 / ε) * ‖V j s‖ ^ 2 := fun s ↦ by
      let X := Real.sqrt (b - a) * ‖Q j‖ * ‖V j s‖
      have h1 : 2 * X * ‖D j s‖ ≤ ε * ‖D j s‖ ^ 2 + X ^ 2 / ε := by
        refine le_of_mul_le_mul_left ?_ hε
        have hid : ε * (ε * ‖D j s‖ ^ 2 + X ^ 2 / ε) =
            (ε * ‖D j s‖ - X) ^ 2 + ε * (2 * X * ‖D j s‖) := by
          field_simp [hε.ne']; ring
        nlinarith [sq_nonneg (ε * ‖D j s‖ - X), hid]
      have hX2 : X ^ 2 / ε = ((b - a) * ‖Q j‖ ^ 2 / ε) * ‖V j s‖ ^ 2 := by
        dsimp only [X]
        rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le)]; ring
      rwa [hX2] at h1
    have hD_sq : ∑ s : Fin N, ‖D j s‖ ^ 2 = ‖D j‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    have hV_sq : ∑ s : Fin N, ‖V j s‖ ^ 2 = ‖V j‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    have hsum1 : ∑ s : Fin N, 2 * (Real.sqrt (b - a) * ‖Q j‖ * ‖V j s‖) * ‖D j s‖ ≤
        ε * ‖D j‖ ^ 2 + ((N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε) * ‖V j‖ ^ 2 := by
      calc ∑ s : Fin N, 2 * (Real.sqrt (b - a) * ‖Q j‖ * ‖V j s‖) * ‖D j s‖
          ≤ ∑ s : Fin N, (ε * ‖D j s‖ ^ 2 + ((b - a) * ‖Q j‖ ^ 2 / ε) * ‖V j s‖ ^ 2) :=
            Finset.sum_le_sum fun s _ ↦ hyoung_s s
        _ = ε * ‖D j‖ ^ 2 + ((b - a) * ‖Q j‖ ^ 2 / ε) * ‖V j‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD_sq, hV_sq]
        _ ≤ ε * ‖D j‖ ^ 2 + ((N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε) * ‖V j‖ ^ 2 := by
            rcases eq_or_ne N 0 with rfl | hN0
            · rw [← hV_sq]; simp
            · have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
              have hQsq : ‖Q j‖ ^ 2 ≤ ‖Q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hQj_le j) 2
              have hcoeff : (b - a) * ‖Q j‖ ^ 2 / ε ≤ (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε := by
                refine div_le_div_of_nonneg_right ?_ hε.le
                calc (b - a) * ‖Q j‖ ^ 2
                    ≤ (b - a) * ‖Q‖ ^ 2 := mul_le_mul_of_nonneg_left hQsq (sub_nonneg.mpr hab.le)
                  _ = 1 * ((b - a) * ‖Q‖ ^ 2) := (one_mul _).symm
                  _ ≤ (N : ℝ) * ((b - a) * ‖Q‖ ^ 2) :=
                      mul_le_mul_of_nonneg_right hN1 (by positivity)
                  _ = (N : ℝ) * (b - a) * ‖Q‖ ^ 2 := (mul_assoc _ _ _).symm
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
    have hsum2 : 2 * Real.sqrt (b - a) * ‖Q j‖ * |lam| * ∑ s : Fin N, ‖V j s‖ ^ 2 ≤
        2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| * ‖V j‖ ^ 2 := by
      rw [hV_sq]
      rcases eq_or_ne N 0 with rfl | hN0
      · rw [← hV_sq]; simp
      · have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
        have hsqrt_le : Real.sqrt (b - a) ≤ Real.sqrt ((N : ℝ) * (b - a)) :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_left (sub_nonneg.mpr hab.le) hN1)
        have hc : 2 * Real.sqrt (b - a) * ‖Q j‖ * |lam| ≤
            2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| := by
          gcongr; exact hQj_le j
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    rw [hexpB]
    linarith [hsum1, hsum2]
  have hD_tot : ∑ j : InteriorGridIndex n m, ‖D j‖ ^ 2 = ‖D‖ ^ 2 :=
    (PiLp.norm_sq_eq_of_L2 _ _).symm
  have hV_tot : ∑ j : InteriorGridIndex n m, ‖V j‖ ^ 2 = ‖V‖ ^ 2 :=
    (PiLp.norm_sq_eq_of_L2 _ _).symm
  calc (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
          Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
            (∑ s : Fin N,
              (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
                (projIcc a b hab.le y)) ^ 2) *
            Real.exp (2 * lam * y))
      ≤ ∑ j : InteriorGridIndex n m, Real.sqrt (b - a) * ‖Q j‖ * B j :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ ≤ ∑ j : InteriorGridIndex n m,
          (ε * ‖D j‖ ^ 2 +
            (2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| +
              ((N : ℝ) * (b - a) * ‖Q‖ ^ 2) / ε) * ‖V j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hj_bound j
    _ = ε * ‖D‖ ^ 2 +
          (2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| +
            ((N : ℝ) * (b - a) * ‖Q‖ ^ 2) / ε) * ‖V‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD_tot, hV_tot]

private lemma sum_integral_norm_mul_sq_value_eq_rep {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (Q : SemiDiscreteL2 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) :
    (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
      Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N, (u.value j s y) ^ 2) * Real.exp (2 * lam * y)) =
      ∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
      Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N,
          (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2) *
        Real.exp (2 * lam * y) := by
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  have hall : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ s : Fin N,
      u.value j s y = semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
        (projIcc a b hab.le y) := by
    rw [eventually_all]
    intro s
    have h1 := value_ae_eq_semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
    rwa [u.toH1_interior] at h1
  filter_upwards [hall] with y hy
  congr 2
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hy s]

/-- **Carleman-weighted Agmon–Young inequality on `SemiDiscreteH10` (linear-`|λ|` `u.value`
form)**: almost-everywhere `u.value` counterpart of
`sum_integral_norm_mul_sq_rep_exp_le_linear`. -/
theorem sum_integral_norm_mul_sq_value_exp_le_linear {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (Q : SemiDiscreteL2 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) {ε : ℝ} (hε : 0 < ε) :
    (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
      Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N, (u.value j s y) ^ 2) * Real.exp (2 * lam * y)) ≤
      ε * ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
        (2 * Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖ * |lam| +
          ((N : ℝ) * (b - a) * ‖Q‖ ^ 2) / ε) *
          ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  rw [sum_integral_norm_mul_sq_value_eq_rep hm hab lam Q u]
  exact sum_integral_norm_mul_sq_rep_exp_le_linear hm hab lam Q u hε

/-- **Carleman-weighted Agmon–Young inequality on `SemiDiscreteH10` (`λ`-independent absorption
form, `semiDiscreteRep` version)**: for every `2 ≤ m`, `a < b`, `lam : ℝ`,
`Q : SemiDiscreteL2 N n m a b`, `u : SemiDiscreteH10 N n m a b h`, and `ε > 0`,
```
∑_j ∫ |Q_j| |u_j|² e^{2 λ y} ≤
  ε (‖e^{λ y} ∂_y u‖² + λ² ‖e^{λ y} u‖²) + (2 N (b - a) ‖Q‖² / ε) ‖e^{λ y} u‖².
```
-/
theorem sum_integral_norm_mul_sq_rep_exp_le {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (Q : SemiDiscreteL2 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) {ε : ℝ} (hε : 0 < ε) :
    (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
      Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N,
          (semiDiscreteRep hab (u.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2) *
        Real.exp (2 * lam * y)) ≤
      ε * (‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
            lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2) +
        (2 * (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε) *
          ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  have hlin := sum_integral_norm_mul_sq_rep_exp_le_linear hm hab lam Q u hε
  let A : ℝ := Real.sqrt ((N : ℝ) * (b - a)) * ‖Q‖
  have hA_sq : A ^ 2 = (N : ℝ) * (b - a) * ‖Q‖ ^ 2 := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hab.le))]
  have hyoung : 2 * A * |lam| ≤ ε * lam ^ 2 + A ^ 2 / ε := by
    refine le_of_mul_le_mul_left ?_ hε
    have hid : ε * (ε * lam ^ 2 + A ^ 2 / ε) =
        (ε * |lam| - A) ^ 2 + ε * (2 * A * |lam|) := by
      rw [← sq_abs lam]
      field_simp [hε.ne']; ring
    linarith [sq_nonneg (ε * |lam| - A), hid]
  rw [hA_sq] at hyoung
  have hmul : (2 * A * |lam| + ((N : ℝ) * (b - a) * ‖Q‖ ^ 2) / ε) *
        ‖carlemanWeightL2 a b lam u.value‖ ^ 2 ≤
      (ε * lam ^ 2 + 2 * (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε) *
        ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have htwo : (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε + (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε =
        2 * (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε := by ring
    linarith [hyoung, htwo]
  dsimp only [A] at hmul
  linarith [hlin, hmul]

/-- **Carleman-weighted Agmon–Young inequality on `SemiDiscreteH10` (`λ`-independent absorption
form, `u.value` version)**: almost-everywhere `u.value` counterpart of
`sum_integral_norm_mul_sq_rep_exp_le`. -/
theorem sum_integral_norm_mul_sq_value_exp_le {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (Q : SemiDiscreteL2 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) {ε : ℝ} (hε : 0 < ε) :
    (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
      Real.sqrt (∑ s : Fin N, (Q j s y) ^ 2) *
        (∑ s : Fin N, (u.value j s y) ^ 2) * Real.exp (2 * lam * y)) ≤
      ε * (‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
            lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2) +
        (2 * (N : ℝ) * (b - a) * ‖Q‖ ^ 2 / ε) *
          ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  rw [sum_integral_norm_mul_sq_value_eq_rep hm hab lam Q u]
  exact sum_integral_norm_mul_sq_rep_exp_le hm hab lam Q u hε

end CarlemanAgmonYoung

end Papers.arxiv_2206_11675
