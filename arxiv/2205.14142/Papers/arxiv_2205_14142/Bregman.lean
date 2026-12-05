module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Bregman Divergences and Classical Admissibility Lemmas (D.1, D.3, D.4)

This module formalizes Lemma D.1 (`lem:Breg_props`) together with its compiling
counterexamples and sharp repairs, Lemma D.3 (`lem:same_inadmiss`), and Lemma D.4
(`lem:const_admissible`) of *Only Classical Parameterised States have Optimal Measurements under
Least Squares Loss* (`arXiv:2205.14142`).

## Main results

* `bregmanDiv_strictConvexOn_left`: strict convexity of `B_g(·, y)` in its first argument.
* `not_posteriorMean_isBayes_bregmanDiv` & `not_bregmanDiv_rev_convexOn_left`: counterexamples
  for the argument-order discrepancy in Lemma D.1 (`lem:Breg_props`).
* `posteriorMean_unique_bayes_bregmanDiv_rev` & `dualMean_unique_bayes_bregmanDiv`: sharp repairs
  of Lemma D.1(ii) in both argument orders.
* `inadmissible_of_same_risk_not_ae_eq` (Lemma D.3 / `lem:same_inadmiss`).
* `isAdmissible_iff_const_ae_of_indep` (Lemma D.4 / `lem:const_admissible`).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Lemma D.1 (`lem:Breg_props`): Strict convexity, positivity, counterexamples, and repairs -/

/-- **Lemma D.1(i) (`lem:Breg_props`)**: for any Bregman generator `g` on `Θ`, the Bregman
divergence `x ↦ B_g(x, y)` is strictly convex in its first argument on `Θ`. -/
theorem bregmanDiv_strictConvexOn_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (y : E) :
    StrictConvexOn ℝ Θ (fun x => bregmanDiv g gradg x y) := by
  refine ⟨hg.convex, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab => ?_⟩
  have hsc := hg.strictConvexOn.2 hx₁ hx₂ hne ha hb hab
  simp only [bregmanDiv, smul_eq_mul] at hsc ⊢
  have hlin : ⟪gradg y, (a • x₁ + b • x₂) - y⟫ =
      a * ⟪gradg y, x₁ - y⟫ + b * ⟪gradg y, x₂ - y⟫ := by
    have hsub : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
      calc (a • x₁ + b • x₂) - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
        _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hlin]
  have hgy : (a + b) * g y = g y := by rw [hab, one_mul]
  nlinarith

/-- Strict positivity of Bregman divergence: for `x, y ∈ Θ` with `x ≠ y`, `0 < B_g(x, y)`. -/
theorem bregmanDiv_pos_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hne : x ≠ y) :
    0 < bregmanDiv g gradg x y := by
  let φ : ℝ → ℝ := fun t => g (y + t • (x - y))
  have hline : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - y) |>.const_add y
  have hφ_deriv : HasDerivAt φ ⟪gradg y, x - y⟫ 0 := by
    have hgrad : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradg y))
        (y + (0 : ℝ) • (x - y)) := by
      simpa using (hg.hasGradientAt y hy).hasFDerivAt
    have hcomp := hgrad.comp_hasDerivAt 0 hline
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hmid_lt : φ (1 / 2) < (g y + g x) / 2 := by
    have hsc := hg.strictConvexOn.2 hy hx hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x = y + (1 / 2 : ℝ) • (x - y) := by
      rw [smul_sub]; module
    rw [hpt] at hsc
    simp only [smul_eq_mul] at hsc
    dsimp only [φ]
    linarith
  have hmid_mem : y + (1 / 2 : ℝ) • (x - y) ∈ Θ := by
    have hpt : y + (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x := by
      rw [smul_sub]; module
    rw [hpt]
    exact hg.convex hy hx (by norm_num) (by norm_num) (by norm_num)
  have hslope_le : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (φ s - φ 0) / s ≤ 2 * (φ (1 / 2) - φ 0) := by
    intro s hs
    have hpt : y + s • (x - y) = (1 - 2 * s) • y + (2 * s) • (y + (1 / 2 : ℝ) • (x - y)) := by
      rw [smul_add, smul_smul, sub_smul, one_smul]; ring_nf; module
    have hconv := hg.strictConvexOn.convexOn.2 hy hmid_mem
      (by linarith [hs.2] : (0 : ℝ) ≤ 1 - 2 * s) (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) (by ring)
    rw [← hpt] at hconv
    have hφ0 : φ 0 = g y := by simp [φ]
    simp only [smul_eq_mul] at hconv
    rw [← hφ0] at hconv
    change φ s ≤ (1 - 2 * s) * φ 0 + 2 * s * φ (1 / 2) at hconv
    rw [div_le_iff₀ hs.1]
    linarith
  have hderiv_le : ⟪gradg y, x - y⟫ ≤ 2 * (φ (1 / 2) - φ 0) := by
    have htend : Tendsto (fun s : ℝ => (φ s - φ 0) / s) (𝓝[>] 0) (𝓝 ⟪gradg y, x - y⟫) := by
      have h := hφ_deriv.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (φ s - φ 0) / s ≤ 2 * (φ (1 / 2) - φ 0) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact hslope_le s hs
    exact le_of_tendsto htend hev
  have hφ0 : φ 0 = g y := by simp [φ]
  rw [bregmanDiv]
  linarith

theorem bregmanDiv_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) :
    0 ≤ bregmanDiv g gradg x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (bregmanDiv_pos_of_ne hg hx hy hxy).le

theorem bregmanDiv_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) :
    bregmanDiv g gradg x y = 0 ↔ x = y := by
  constructor
  · intro h0
    by_contra hne
    exact (bregmanDiv_pos_of_ne hg hx hy hne).ne' h0
  · intro hxy; subst hxy; simp

/-- The gradient of a strictly convex Bregman generator is strictly monotone, hence injective on
`Θ`. -/
theorem bregmanGenerator_grad_strictMono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hne : x ≠ y) :
    0 < ⟪gradg x - gradg y, x - y⟫ := by
  have h1 := bregmanDiv_pos_of_ne hg hx hy hne
  have h2 := bregmanDiv_pos_of_ne hg hy hx hne.symm
  have hsum : bregmanDiv g gradg x y + bregmanDiv g gradg y x = ⟪gradg x - gradg y, x - y⟫ := by
    simp only [bregmanDiv]
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

theorem bregmanGenerator_grad_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hne : x ≠ y) :
    gradg x ≠ gradg y := by
  intro heq
  have hpos := bregmanGenerator_grad_strictMono hg hx hy hne
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Least-squares loss `‖x - y‖²` is the Bregman divergence of `g(x) = ‖x‖²` with gradient
`∇g(x) = 2 x`. -/
theorem bregmanDiv_sq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    bregmanDiv (fun z : E => ‖z‖ ^ 2) (fun z : E => (2 : ℝ) • z) x y = leastSquaresLoss x y := by
  simp only [bregmanDiv, leastSquaresLoss_eq_norm_sq, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]
  rw [real_inner_comm y x]
  ring

theorem isBregmanGenerator_leastSquares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} (hΘ : Convex ℝ Θ) :
    IsBregmanGenerator Θ (fun z : E => ‖z‖ ^ 2) (fun z : E => (2 : ℝ) • z) where
  convex := hΘ
  strictConvexOn := by
    refine ⟨hΘ, fun x _ y _ hne a b ha hb hab => ?_⟩
    have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hid : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have ha2 : a ^ 2 + a * b = a := by nlinarith
      have hb2 : b ^ 2 + a * b = b := by nlinarith
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      nlinarith
    simp only [smul_eq_mul]
    nlinarith [mul_pos ha hb]
  hasGradientAt := fun x _ => by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x
  continuousOn_grad := (continuous_const.smul continuous_id).continuousOn

/-! #### Source discrepancy witnesses for Lemma D.1 (`lem:Breg_props`) -/

/-- Smooth strictly convex 1D generator `g(x) = x⁴ + x²` used to witness the argument-order
discrepancy in Lemma D.1 (`lem:Breg_props`). -/
@[expose] def quarticGen (x : ℝ) : ℝ := x ^ 4 + x ^ 2

/-- Derivative `g'(x) = 4 x³ + 2 x` of `quarticGen`. -/
@[expose] def quarticGrad (x : ℝ) : ℝ := 4 * x ^ 3 + 2 * x

/-- `quarticGen` is a valid continuously differentiable strictly convex Bregman generator on `ℝ`. -/
theorem isBregmanGenerator_quartic : IsBregmanGenerator Set.univ quarticGen quarticGrad := by
  have hderiv : ∀ x : ℝ, HasDerivAt quarticGen (quarticGrad x) x := fun x => by
    unfold quarticGen quarticGrad
    have h1 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact h1.add h2
  refine ⟨convex_univ, ?_, fun x _ => (hderiv x).hasGradientAt', ?_⟩
  · refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
      (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn ?_
    intro x _ y _ hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    unfold quarticGrad
    have hqpos : 0 < y ^ 2 + y * x + x ^ 2 := by
      nlinarith [sq_nonneg (y + x), sq_pos_of_pos (sub_pos.mpr hxy)]
    have hcube : x ^ 3 < y ^ 3 := by
      have hfac : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
      nlinarith [sub_pos.mpr hxy, hqpos]
    linarith
  · unfold quarticGrad
    fun_prop

/-- **Counterexample to literal Lemma D.1(ii) under Eq. (19) + Eq. (1)**: for `g(x) = x⁴ + x²` on
`Θ = ℝ`, the trivial 1-outcome distribution `p _ () = 1`, and the uniform 2-point prior
`μ = ½ δ₀ + ½ δ₂`, the posterior mean is `1`, yet the estimator `3/2` achieves strictly smaller
Bayes risk (`101/16 < 10`). Hence the posterior mean is NOT a Bayes estimator under
`L(θ₁, θ₂) = B_g(θ₁, θ₂)`. -/
theorem not_posteriorMean_isBayes_bregmanDiv :
    let p : ℝ → Unit → ℝ := fun _ _ => 1
    let μ : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 2) • Measure.dirac 2
    let L := bregmanDiv quarticGen quarticGrad
    let estMean : Unit → ℝ := fun _ => 1
    let estBetter : Unit → ℝ := fun _ => 3 / 2
    classicalBayesRisk p L μ estBetter < classicalBayesRisk p L μ estMean ∧
      ¬ IsBayesEstimator p Set.univ L μ estMean := by
  intro p μ L estMean estBetter
  have hint_eval : ∀ f : ℝ → ℝ, ∫ θ, f θ ∂μ = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 2 := fun f => by
    have hi1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [μ, integral_add_measure hi1 hi2, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  have hmean : classicalBayesRisk p L μ estMean = 10 := by
    simp only [classicalBayesRisk_eq_integral, hint_eval, classicalRisk_eq_sum,
      Fintype.sum_unique, p, one_mul,
      L, bregmanDiv, quarticGen, quarticGrad, estMean, RCLike.inner_apply, conj_trivial]
    norm_num
  have hbetter : classicalBayesRisk p L μ estBetter = 101 / 16 := by
    simp only [classicalBayesRisk_eq_integral, hint_eval, classicalRisk_eq_sum,
      Fintype.sum_unique, p, one_mul,
      L, bregmanDiv, quarticGen, quarticGrad, estBetter, RCLike.inner_apply, conj_trivial]
    norm_num
  have hlt : classicalBayesRisk p L μ estBetter < classicalBayesRisk p L μ estMean := by
    rw [hmean, hbetter]; norm_num
  exact ⟨hlt, fun hB => (hB.2 estBetter fun _ => Set.mem_univ _).not_gt hlt⟩

/-- **Counterexample to literal Lemma D.1(i) under reversed arguments
`L_rev(θ₁, θ₂) = B_g(θ₂, θ₁)`**: for `g(x) = x⁴ + x²`, `x ↦ B_g(10, x)` is not convex
(`B_g(10, 1) = 10044 > 9946 = (B_g(10, 0) + B_g(10, 2)) / 2`). Thus no argument order satisfies
both parts of Lemma D.1 simultaneously for general Bregman divergences. -/
theorem not_bregmanDiv_rev_convexOn_left :
    ¬ ConvexOn ℝ Set.univ (fun x => bregmanDiv quarticGen quarticGrad 10 x) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [bregmanDiv, quarticGen, quarticGrad, smul_eq_mul, RCLike.inner_apply,
    conj_trivial] at h
  norm_num at h

/-! #### Sharp repairs of Lemma D.1(ii) -/

/-- **Sharp repair A of Lemma D.1(ii) (Banerjee–Guo–Wang 2005, reversed argument order)**: under
`L_rev(θ₁, θ₂) = B_g(θ₂, θ₁)`, for any finite posterior weight distribution `q` on `Θ`, the
posterior mean `μ = ∑ θ ∈ s, q(θ) • θ` is the unique minimizer of
`x ↦ ∑ θ ∈ s, q(θ) * B_g(θ, x)` on `Θ`. -/
theorem posteriorMean_unique_bayes_bregmanDiv_rev {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    (s : Finset E) (hs : ∀ θ ∈ s, θ ∈ Θ) (q : E → ℝ)
    (hq_nn : ∀ θ ∈ s, 0 ≤ q θ) (hq_sum : ∑ θ ∈ s, q θ = 1) :
    let mean : E := ∑ θ ∈ s, q θ • θ
    mean ∈ Θ ∧
    ∀ x ∈ Θ, ∑ θ ∈ s, q θ * bregmanDiv g gradg θ mean ≤ ∑ θ ∈ s, q θ * bregmanDiv g gradg θ x ∧
      (∑ θ ∈ s, q θ * bregmanDiv g gradg θ x ≤ ∑ θ ∈ s, q θ * bregmanDiv g gradg θ mean →
        x = mean) := by
  intro mean
  have hmean_mem : mean ∈ Θ := hg.convex.sum_mem hq_nn hq_sum hs
  have hid : ∀ x : E, ∑ θ ∈ s, q θ * bregmanDiv g gradg θ x =
      (∑ θ ∈ s, q θ * bregmanDiv g gradg θ mean) + bregmanDiv g gradg mean x := by
    intro x
    have hdiff : ∑ θ ∈ s, q θ * bregmanDiv g gradg θ x -
        ∑ θ ∈ s, q θ * bregmanDiv g gradg θ mean = bregmanDiv g gradg mean x := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ θ ∈ s, q θ * bregmanDiv g gradg θ x - q θ * bregmanDiv g gradg θ mean =
          q θ * (g mean - g x - ⟪gradg x, θ - x⟫ + ⟪gradg mean, θ - mean⟫) := fun θ _ => by
        simp only [bregmanDiv]; ring
      rw [Finset.sum_congr rfl hterm]
      have hlin1 : ∑ θ ∈ s, q θ * ⟪gradg x, θ - x⟫ = ⟪gradg x, mean - x⟫ := by
        have : ∑ θ ∈ s, q θ * ⟪gradg x, θ - x⟫ = ⟪gradg x, ∑ θ ∈ s, q θ • (θ - x)⟫ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun θ _ => (real_inner_smul_right _ _ _).symm
        rw [this]
        congr 1
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq_sum, one_smul, mean]
      have hlin2 : ∑ θ ∈ s, q θ * ⟪gradg mean, θ - mean⟫ = 0 := by
        have : ∑ θ ∈ s, q θ * ⟪gradg mean, θ - mean⟫ =
            ⟪gradg mean, ∑ θ ∈ s, q θ • (θ - mean)⟫ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun θ _ => (real_inner_smul_right _ _ _).symm
        rw [this]
        have h0 : ∑ θ ∈ s, q θ • (θ - mean) = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq_sum, one_smul, mean,
            sub_self]
        rw [h0, inner_zero_right]
      have hsplit : ∑ θ ∈ s, q θ * (g mean - g x - ⟪gradg x, θ - x⟫ + ⟪gradg mean, θ - mean⟫) =
          (∑ θ ∈ s, q θ) * (g mean - g x) - ∑ θ ∈ s, q θ * ⟪gradg x, θ - x⟫ +
            ∑ θ ∈ s, q θ * ⟪gradg mean, θ - mean⟫ := by
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θ _ => by ring
      rw [hsplit, hq_sum, one_mul, hlin1, hlin2, add_zero, bregmanDiv]
    linarith
  refine ⟨hmean_mem, fun x hx => ?_⟩
  rw [hid x]
  have hnn := bregmanDiv_nonneg hg hmean_mem hx
  refine ⟨by linarith, fun hle => ?_⟩
  have h0 : bregmanDiv g gradg mean x = 0 := by linarith
  exact ((bregmanDiv_eq_zero_iff hg hmean_mem hx).mp h0).symm

/-- **Sharp repair B of Lemma D.1(ii) (paper's Eq. (19) order `B_g(θ̂, θ)`)**: for any finite
posterior distribution `q` on `Θ`, any minimizer `x* ∈ Θ` of `x ↦ ∑ θ ∈ s, q(θ) * B_g(x, θ)` is
unique, and whenever `x* ∈ interior Θ` it is uniquely characterized by the dual-mean equation
`∇g(x*) = ∑ θ ∈ s, q(θ) • ∇g(θ)`. -/
theorem dualMean_unique_bayes_bregmanDiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    (s : Finset E) (q : E → ℝ)
    (hq_nn : ∀ θ ∈ s, 0 ≤ q θ) (hq_sum : ∑ θ ∈ s, q θ = 1) :
    (∀ x₁ ∈ Θ, ∀ x₂ ∈ Θ,
      (∀ y ∈ Θ, ∑ θ ∈ s, q θ * bregmanDiv g gradg x₁ θ ≤ ∑ θ ∈ s, q θ * bregmanDiv g gradg y θ) →
      (∀ y ∈ Θ, ∑ θ ∈ s, q θ * bregmanDiv g gradg x₂ θ ≤ ∑ θ ∈ s, q θ * bregmanDiv g gradg y θ) →
      x₁ = x₂) ∧
    (∀ x ∈ interior Θ,
      (∀ y ∈ Θ, ∑ θ ∈ s, q θ * bregmanDiv g gradg x θ ≤ ∑ θ ∈ s, q θ * bregmanDiv g gradg y θ) ↔
        gradg x = ∑ θ ∈ s, q θ • gradg θ) := by
  let f : E → ℝ := fun x => ∑ θ ∈ s, q θ * bregmanDiv g gradg x θ
  have hf_sc : StrictConvexOn ℝ Θ f := by
    refine ⟨hg.convex, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab => ?_⟩
    have hex : ∃ θ₀ ∈ s, 0 < q θ₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ θ ∈ s, q θ = 0 :=
        Finset.sum_eq_zero fun θ hθ => le_antisymm (hall θ hθ) (hq_nn θ hθ)
      linarith
    obtain ⟨θ₀, hθ₀_s, hq₀_pos⟩ := hex
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun θ hθ => ?_) ⟨θ₀, hθ₀_s, ?_⟩
    · have hc := (bregmanDiv_strictConvexOn_left hg θ).convexOn.2 hx₁ hx₂ ha.le hb.le hab
      simp only [smul_eq_mul] at hc
      have := mul_le_mul_of_nonneg_left hc (hq_nn θ hθ)
      linarith
    · have hsc := (bregmanDiv_strictConvexOn_left hg θ₀).2 hx₁ hx₂ hne ha hb hab
      simp only [smul_eq_mul] at hsc
      have := mul_lt_mul_of_pos_left hsc hq₀_pos
      linarith
  have hf_grad : ∀ x ∈ Θ, HasGradientAt f (gradg x - ∑ θ ∈ s, q θ • gradg θ) x := by
    intro x hx
    have hdecomp : f = fun z => g z - ⟪∑ θ ∈ s, q θ • gradg θ, z⟫ +
        ∑ θ ∈ s, q θ * (-g θ + ⟪gradg θ, θ⟫) := by
      ext z
      simp only [f, bregmanDiv, inner_sub_right, sum_inner, real_inner_smul_left]
      have h1 : ∑ θ ∈ s, q θ * (g z - g θ - (⟪gradg θ, z⟫ - ⟪gradg θ, θ⟫)) =
          (∑ θ ∈ s, q θ) * g z - ∑ θ ∈ s, q θ * ⟪gradg θ, z⟫ +
            ∑ θ ∈ s, q θ * (-g θ + ⟪gradg θ, θ⟫) := by
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θ _ => by ring
      rw [h1, hq_sum, one_mul]
    rw [hdecomp]
    have hg_at := hg.hasGradientAt x hx
    have hlin : HasGradientAt (fun z => ⟪∑ θ ∈ s, q θ • gradg θ, z⟫)
        (∑ θ ∈ s, q θ • gradg θ) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ E (∑ θ ∈ s, q θ • gradg θ)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hg_at.hasFDerivAt.sub hlin.hasFDerivAt).add_const
      (∑ θ ∈ s, q θ * (-g θ + ⟪gradg θ, θ⟫))
  constructor
  · intro x₁ hx₁ x₂ hx₂ hm₁ hm₂
    by_contra hne
    let xm := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
    have hxm : xm ∈ Θ := hg.convex hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
    have hlt := hf_sc.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have h1 := hm₁ xm hxm
    have h2 := hm₂ xm hxm
    linarith
  · intro x hx_int
    have hxΘ : x ∈ Θ := interior_subset hx_int
    constructor
    · intro hmin
      have hloc : IsLocalMin f x := by
        refine Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hx_int) fun y hy => hmin y hy
      have hfderiv0 : fderiv ℝ f x = 0 := hloc.fderiv_eq_zero
      have hgf := (hf_grad x hxΘ).hasFDerivAt
      rw [hgf.fderiv] at hfderiv0
      have hzero : gradg x - ∑ θ ∈ s, q θ • gradg θ = 0 := by
        have h := congrArg (fun L : E →L[ℝ] ℝ => L (gradg x - ∑ θ ∈ s, q θ • gradg θ)) hfderiv0
        simp only [InnerProductSpace.toDual_apply_apply, zero_apply, inner_self_eq_zero] at h
        exact h
      exact sub_eq_zero.mp hzero
    · intro hgrad_eq y hy
      have hdiff : f y - f x = bregmanDiv g gradg y x := by
        simp only [f, bregmanDiv, inner_sub_right]
        have h1 : ∑ θ ∈ s, q θ * (g y - g θ - (⟪gradg θ, y⟫ - ⟪gradg θ, θ⟫)) -
            ∑ θ ∈ s, q θ * (g x - g θ - (⟪gradg θ, x⟫ - ⟪gradg θ, θ⟫)) =
            (∑ θ ∈ s, q θ) * (g y - g x) - ⟪∑ θ ∈ s, q θ • gradg θ, y - x⟫ := by
          rw [← Finset.sum_sub_distrib, sum_inner]
          simp only [real_inner_smul_left, inner_sub_right, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun θ _ => by ring
        rw [h1, hq_sum, one_mul, ← hgrad_eq, inner_sub_right]
      have hnn := bregmanDiv_nonneg hg hy hxΘ
      linarith

/-! ### Lemma D.3 (`lem:same_inadmiss`) and Lemma D.4 (`lem:const_admissible`) -/

/-- **Lemma D.3 (`lem:same_inadmiss`)**: under any Bregman divergence loss, if two `Θ`-valued
estimators have identical risk functions on `Θ` yet differ on some outcome with strictly positive
probability at some `θ₀ ∈ Θ`, then both estimators are inadmissible (dominated by their
midpoint). -/
theorem inadmissible_of_same_risk_not_ae_eq {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    {p : E → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {est₁ est₂ : A → E} (h1 : ∀ a, est₁ a ∈ Θ) (h2 : ∀ a, est₂ a ∈ Θ)
    (hsame : ∀ θ ∈ Θ, classicalRisk p (bregmanDiv g gradg) est₁ θ =
      classicalRisk p (bregmanDiv g gradg) est₂ θ)
    (hne : ∃ θ₀ ∈ Θ, ∃ a₀ : A, 0 < p θ₀ a₀ ∧ est₁ a₀ ≠ est₂ a₀) :
    ¬ IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est₁ ∧
      ¬ IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est₂ := by
  let mid : A → E := fun a => (1 / 2 : ℝ) • est₁ a + (1 / 2 : ℝ) • est₂ a
  have hmid_mem : ∀ a, mid a ∈ Θ := fun a =>
    hg.convex (h1 a) (h2 a) (by norm_num) (by norm_num) (by norm_num)
  have hle : ∀ θ ∈ Θ, classicalRisk p (bregmanDiv g gradg) mid θ ≤
      classicalRisk p (bregmanDiv g gradg) est₁ θ := by
    intro θ hθ
    have hsc := bregmanDiv_strictConvexOn_left hg θ
    have hsum : classicalRisk p (bregmanDiv g gradg) mid θ ≤
        (1 / 2 : ℝ) * classicalRisk p (bregmanDiv g gradg) est₁ θ +
          (1 / 2 : ℝ) * classicalRisk p (bregmanDiv g gradg) est₂ θ := by
      simp only [classicalRisk_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hc := hsc.convexOn.2 (h1 a) (h2 a) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc
      have hm := mul_le_mul_of_nonneg_left hc (hp_nn θ hθ a)
      linarith
    rw [hsame θ hθ] at hsum
    linarith [hsame θ hθ]
  obtain ⟨θ₀, hθ₀, a₀, hp₀, ha₀⟩ := hne
  have hlt : classicalRisk p (bregmanDiv g gradg) mid θ₀ <
      classicalRisk p (bregmanDiv g gradg) est₁ θ₀ := by
    have hsc := bregmanDiv_strictConvexOn_left hg θ₀
    have hsum : classicalRisk p (bregmanDiv g gradg) mid θ₀ <
        (1 / 2 : ℝ) * classicalRisk p (bregmanDiv g gradg) est₁ θ₀ +
          (1 / 2 : ℝ) * classicalRisk p (bregmanDiv g gradg) est₂ θ₀ := by
      simp only [classicalRisk_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
      · have hc := hsc.convexOn.2 (h1 a) (h2 a) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hc
        have hm := mul_le_mul_of_nonneg_left hc (hp_nn θ₀ hθ₀ a)
        linarith
      · have hs := hsc.2 (h1 a₀) (h2 a₀) ha₀ (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hs
        have hm := mul_lt_mul_of_pos_left hs hp₀
        linarith
    rw [hsame θ₀ hθ₀] at hsum
    linarith [hsame θ₀ hθ₀]
  refine ⟨fun hadm => hadm.2 mid hmid_mem ⟨hle, θ₀, hθ₀, hlt⟩,
    fun hadm => hadm.2 mid hmid_mem ⟨fun θ hθ => (hle θ hθ).trans_eq (hsame θ hθ),
      θ₀, hθ₀, hlt.trans_eq (hsame θ₀ hθ₀)⟩⟩

/-- **Lemma D.4 (`lem:const_admissible`)**: for a `θ`-independent probability distribution `{q_i}`
and a Bregman divergence loss on a nonempty convex `Θ`, a `Θ`-valued estimator `est` is admissible
if and only if it is constant with probability 1 (on all outcomes with `q_i > 0`). -/
theorem isAdmissible_iff_const_ae_of_indep {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    (hΘ_ne : Θ.Nonempty)
    {q : A → ℝ} (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1)
    {est : A → E} (hest : ∀ a, est a ∈ Θ) :
    IsAdmissibleEstimator (fun _ => q) Θ (bregmanDiv g gradg) est ↔
      ∃ θ₀ ∈ Θ, ∀ a, 0 < q a → est a = θ₀ := by
  constructor
  · intro hadm
    let θ₀ : E := ∑ a, q a • est a
    have hθ₀_mem : θ₀ ∈ Θ := hg.convex.sum_mem (fun a _ => hq_nn a) hq_sum (fun a _ => hest a)
    let est₀ : A → E := fun _ => θ₀
    have hle : ∀ θ ∈ Θ, classicalRisk (fun _ => q) (bregmanDiv g gradg) est₀ θ ≤
        classicalRisk (fun _ => q) (bregmanDiv g gradg) est θ := by
      intro θ hθ
      have hsc := bregmanDiv_strictConvexOn_left hg θ
      have hj := hsc.convexOn.map_sum_le (fun a _ => hq_nn a) hq_sum (fun a _ => hest a)
      simp only [classicalRisk_eq_sum, est₀, ← Finset.sum_mul, hq_sum, one_mul]
      simpa [θ₀] using hj
    have hsame : ∀ θ ∈ Θ, classicalRisk (fun _ => q) (bregmanDiv g gradg) est₀ θ =
        classicalRisk (fun _ => q) (bregmanDiv g gradg) est θ := by
      intro θ hθ
      refine le_antisymm (hle θ hθ) ?_
      by_contra hlt
      push Not at hlt
      exact hadm.2 est₀ (fun _ => hθ₀_mem) ⟨hle, θ, hθ, hlt⟩
    refine ⟨θ₀, hθ₀_mem, fun a hqa => ?_⟩
    by_contra hne
    obtain ⟨θ₁, hθ₁⟩ := hΘ_ne
    have hinad := (inadmissible_of_same_risk_not_ae_eq hg (fun _ _ b => hq_nn b)
      (fun _ => hθ₀_mem) hest hsame ⟨θ₁, hθ₁, a, hqa, Ne.symm hne⟩).2
    exact hinad hadm
  · rintro ⟨θ₀, hθ₀, hconst⟩
    refine ⟨hest, fun est' hest' hdom => ?_⟩
    have hrisk0 : classicalRisk (fun _ => q) (bregmanDiv g gradg) est θ₀ = 0 := by
      simp only [classicalRisk_eq_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hqa : q a = 0
      · simp [hqa]
      · have hpos : 0 < q a := lt_of_le_of_ne (hq_nn a) (Ne.symm hqa)
        rw [hconst a hpos, bregmanDiv_self, mul_zero]
    have hrisk'_0 : classicalRisk (fun _ => q) (bregmanDiv g gradg) est' θ₀ = 0 :=
      le_antisymm ((hdom.1 θ₀ hθ₀).trans_eq hrisk0)
        (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hq_nn a) (bregmanDiv_nonneg hg (hest' a) hθ₀))
    have hconst' : ∀ a, 0 < q a → est' a = θ₀ := fun a hqa => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (hq_nn b) (bregmanDiv_nonneg hg (hest' b) hθ₀)).mp hrisk'_0 a (Finset.mem_univ a)
      have hB0 : bregmanDiv g gradg (est' a) θ₀ = 0 := (mul_eq_zero.mp hterm).resolve_left hqa.ne'
      exact (bregmanDiv_eq_zero_iff hg (hest' a) hθ₀).mp hB0
    obtain ⟨θ₁, hθ₁, hlt⟩ := hdom.2
    have heq : classicalRisk (fun _ => q) (bregmanDiv g gradg) est' θ₁ =
        classicalRisk (fun _ => q) (bregmanDiv g gradg) est θ₁ := by
      simp only [classicalRisk_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hqa : q a = 0
      · simp [hqa]
      · have hpos : 0 < q a := lt_of_le_of_ne (hq_nn a) (Ne.symm hqa)
        rw [hconst' a hpos, hconst a hpos]
    linarith


end Papers.arxiv_2205_14142
