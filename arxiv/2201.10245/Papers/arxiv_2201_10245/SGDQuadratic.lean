/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10245.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Uniform Boundedness of SGD under Quadratic Dissipativity and Appendix E

Formalization of Section 3.2 (`thm:sgd:general`, Remark 5), Appendix A (`lem:sgd:iter`), and
Appendix E (`R = 0`, `thm:sgd:1` and constant/time-dependent step-size corollaries) of
Xiaoyu Wang and Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum
Variants* (`arXiv:2201.10245v1`).

## Indexing convention

One-based paper iteration $k \in \{1, 2, \dots\}$ corresponds to zero-based `n : ℕ` via $k = n + 1$.
Thus `x₀` is the initial iterate $x_1$, and `sgdIterate x₀ g η n` is $x_{n+1}$.

## Formalization Notes addressed

1. **Multiplicative noise factor and localized `R`-dissipativity in `thm:sgd:general`
   (`main_extension.tex:441, 711, 716`)**: In the proof step at `main_extension.tex:711`, the
   multiplicative variance factor `(1 + ρ)` on `L ^ 2 * r ^ 2` is omitted, and at
   `main_extension.tex:716`, `𝔼[‖x_n - x*‖^2] > R^2` does not imply `‖x_n - x*‖ ≥ R` almost surely.
   Combining `R`-dissipativity with `L`-smoothness yields global dissipativity with effective offset
   `θ₂ + (θ₁ + L) * R ^ 2`; `thm_sgd_general` proves the repaired bound,
   `thm_sgd_general_zero_rho` recovers the literal formula when `R = 0` and `ρ = 0`, and
   `erratum_thm_sgd_general_counterexample` refutes the literal `main_extension.tex:441` bound when
   `R > 0`.
2. **Missing factor of `2` on `θ₂` in Appendix E (`main_extension.tex:1887, 1905`)**: Expanding
   `-2 * η_k * ⟨∇f(x_k), x_k - x*⟩` yields `+ 2 * θ₂ * η_k` rather than `+ θ₂ * η_k`;
   `thm_sgd_1` and its corollaries (including `thm_sgd_1_exp_bandwidth`) use `2 * θ₂`, and
   `erratum_thm_sgd_1_factor_two_counterexample` refutes the literal `θ₂` formula.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

section IterRecursion

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sgdIterate_sub_memLp {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hg_L2 : ∀ k, MemLp (g k) 2 μ) (xStar : E) (n : ℕ) :
    MemLp (fun ω ↦ sgdIterate x₀ g η n ω - xStar) 2 μ :=
  (ProbabilityTheory.sgdIter_memLp hx₀_L2 hg_L2 n).sub (memLp_const xStar)

private lemma sgdIterate_sub_stronglyMeasurable {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (xStar : E) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ sgdIterate x₀ g η n ω - xStar) :=
  (ProbabilityTheory.sgdIter_stronglyAdapted hx₀_meas hg_meas n).sub stronglyMeasurable_const

private lemma sgdIterate_sub_sq_eq (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (xStar : E) (n : ℕ) :
    (fun ω ↦ ‖sgdIterate x₀ g η (n + 1) ω - xStar‖ ^ 2) =
      ((fun ω ↦ ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2) -
        fun ω ↦ 2 * η n * ⟪sgdIterate x₀ g η n ω - xStar, g n ω⟫_ℝ) +
        fun ω ↦ η n ^ 2 * ‖g n ω‖ ^ 2 := by
  ext ω
  have hstep : sgdIterate x₀ g η (n + 1) ω - xStar =
      (sgdIterate x₀ g η n ω - xStar) - η n • g n ω := by
    rw [sgdIterate_succ]; abel
  rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  simp only [Pi.add_apply, Pi.sub_apply]; ring

private lemma integrable_inner_of_memLp {u v : Ω → E} {μ : Measure Ω}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ (E := E)).memLp_of_bilin 1 hu hv)

private lemma integral_inner_ge_of_global_diss {gradf : E → E} {u : Ω → E} {xStar : E}
    {θ₁ θ₂Eff : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hu_L2 : MemLp u 2 μ) (hv_L2 : MemLp (fun ω ↦ gradf (u ω)) 2 μ)
    (hdiss_pt : ∀ x : E, θ₁ * ‖x - xStar‖ ^ 2 - θ₂Eff ≤ ⟪gradf x, x - xStar⟫_ℝ) :
    θ₁ * (∫ ω, ‖u ω - xStar‖ ^ 2 ∂μ) - θ₂Eff ≤
      ∫ ω, ⟪gradf (u ω), u ω - xStar⟫_ℝ ∂μ := by
  have hu_sub_L2 : MemLp (fun ω ↦ u ω - xStar) 2 μ := hu_L2.sub (memLp_const xStar)
  have hu_sq : Integrable (fun ω ↦ ‖u ω - xStar‖ ^ 2) μ :=
    hu_sub_L2.integrable_norm_pow (by norm_num)
  have hm := integral_mono ((hu_sq.const_mul θ₁).sub (integrable_const θ₂Eff))
    (integrable_inner_of_memLp hv_L2 hu_sub_L2) fun ω ↦ hdiss_pt (u ω)
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hu_sq.const_mul θ₁) (integrable_const θ₂Eff), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hm
  exact hm

/-- One-step conditional second-moment inequality for SGD (`lem:sgd:iter`,
`main_extension.tex:683`). -/
theorem lem_sgd_iter [CompleteSpace E] {gradf : E → E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ σ : ℝ}
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (xStar : E) (n : ℕ) :
    μ[fun ω ↦ ‖sgdIterate x₀ g η (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 -
        2 * η n * ⟪gradf (sgdIterate x₀ g η n ω), sgdIterate x₀ g η n ω - xStar⟫_ℝ +
        η n ^ 2 * ((1 + ρ) * ‖gradf (sgdIterate x₀ g η n ω)‖ ^ 2 + σ ^ 2) := by
  let u : Ω → E := fun ω ↦ sgdIterate x₀ g η n ω - xStar
  have hu_meas : StronglyMeasurable[ℱ n] u :=
    sgdIterate_sub_stronglyMeasurable hx₀_meas horacle.stronglyMeasurable_g xStar n
  have hu_L2 : MemLp u 2 μ := sgdIterate_sub_memLp hx₀_L2 horacle.memLp_g xStar n
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_L2.integrable_norm_pow (by norm_num)
  have hg_sq : Integrable (fun ω ↦ ‖g n ω‖ ^ 2) μ :=
    (horacle.memLp_g n).integrable_norm_pow (by norm_num)
  have hcross_int : Integrable (fun ω ↦ 2 * η n * ⟪u ω, g n ω⟫_ℝ) μ :=
    (integrable_inner_of_memLp hu_L2 (horacle.memLp_g n)).const_mul (2 * η n)
  have hce_lin := (condExp_add (hu_sq.sub hcross_int) (hg_sq.const_mul (η n ^ 2)) (ℱ n)).trans
    ((condExp_sub hu_sq hcross_int (ℱ n)).add EventuallyEq.rfl)
  have hce_u : μ[fun ω ↦ ‖u ω‖ ^ 2 | ℱ n] = fun ω ↦ ‖u ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hu_meas.norm.pow 2) hu_sq
  have hce_cross : μ[fun ω ↦ 2 * η n * ⟪u ω, g n ω⟫_ℝ | ℱ n] =ᵐ[μ]
      fun ω ↦ 2 * η n * ⟪gradf (sgdIterate x₀ g η n ω), u ω⟫_ℝ := by
    rw [show (fun ω ↦ 2 * η n * ⟪u ω, g n ω⟫_ℝ) = (2 * η n) • fun ω ↦ ⟪u ω, g n ω⟫_ℝ by
      ext ω; simp [smul_eq_mul]]
    filter_upwards [condExp_smul (2 * η n) (fun ω ↦ ⟪u ω, g n ω⟫_ℝ) (ℱ n),
      horacle.condExp_inner_left_ae_eq hu_meas hu_L2] with ω h1 h2
    simp only [Pi.smul_apply] at h1; rw [h1, h2, smul_eq_mul, real_inner_comm]
  have hce_noise : μ[fun ω ↦ η n ^ 2 * ‖g n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ η n ^ 2 * ((1 + ρ) * ‖gradf (sgdIterate x₀ g η n ω)‖ ^ 2 + σ ^ 2) := by
    rw [show (fun ω ↦ η n ^ 2 * ‖g n ω‖ ^ 2) = (η n ^ 2) • fun ω ↦ ‖g n ω‖ ^ 2 by
      ext ω; simp [smul_eq_mul]]
    filter_upwards [condExp_smul (η n ^ 2) (fun ω ↦ ‖g n ω‖ ^ 2) (ℱ n),
      horacle.condExp_norm_sq_ae_le n] with ω h1 h2
    simp only [Pi.smul_apply] at h1
    rw [h1, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rw [sgdIterate_sub_sq_eq x₀ g η xStar n]
  filter_upwards [hce_lin, hce_cross, hce_noise] with ω h1 h3 h4
  rw [hce_u] at h1; simp only [Pi.add_apply, Pi.sub_apply] at h1; rw [h1, h3]; linarith

/-- Unconditional one-step second-moment inequality for SGD (`lem:sgd:iter`,
`main_extension.tex:683`). -/
theorem lem_sgd_iter_integral [CompleteSpace E] {gradf : E → E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ σ : ℝ}
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (xStar : E) (n : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g η (n + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (∫ ω, ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 ∂μ) -
        2 * η n * (∫ ω, ⟪gradf (sgdIterate x₀ g η n ω), sgdIterate x₀ g η n ω - xStar⟫_ℝ ∂μ) +
        η n ^ 2 * ((1 + ρ) * (∫ ω, ‖gradf (sgdIterate x₀ g η n ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
  let u : Ω → E := fun ω ↦ sgdIterate x₀ g η n ω - xStar
  have hu_meas : StronglyMeasurable[ℱ n] u :=
    sgdIterate_sub_stronglyMeasurable hx₀_meas horacle.stronglyMeasurable_g xStar n
  have hu_L2 : MemLp u 2 μ := sgdIterate_sub_memLp hx₀_L2 horacle.memLp_g xStar n
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_L2.integrable_norm_pow (by norm_num)
  have hg_sq : Integrable (fun ω ↦ ‖g n ω‖ ^ 2) μ :=
    (horacle.memLp_g n).integrable_norm_pow (by norm_num)
  have hinner_int := integrable_inner_of_memLp hu_L2 (horacle.memLp_g n)
  have hsub_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2 - 2 * η n * ⟪u ω, g n ω⟫_ℝ) μ :=
    hu_sq.sub (hinner_int.const_mul (2 * η n))
  rw [sgdIterate_sub_sq_eq x₀ g η xStar n]
  change ∫ ω, ((‖u ω‖ ^ 2 - 2 * η n * ⟪u ω, g n ω⟫_ℝ) + η n ^ 2 * ‖g n ω‖ ^ 2) ∂μ ≤ _
  rw [integral_add hsub_int (hg_sq.const_mul (η n ^ 2)),
    integral_sub hu_sq (hinner_int.const_mul (2 * η n)),
    integral_const_mul, integral_const_mul, horacle.integral_inner_left_eq hu_meas hu_L2,
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)]
  linarith [mul_le_mul_of_nonneg_left (horacle.integral_norm_sq_le n) (sq_nonneg (η n))]

private lemma sgdIterate_two_sq_integral [CompleteSpace E] {gradf : E → E} {x₀ : Ω → E}
    {g : ℕ → Ω → E} {η : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ σ : ℝ} (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_L2 : MemLp x₀ 2 μ) (xStar : E) (n : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g η (n + 1) ω - xStar‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 ∂μ) +
        2 * η n ^ 2 * ((1 + ρ) * (∫ ω, ‖gradf (sgdIterate x₀ g η n ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
  let u : Ω → E := fun ω ↦ sgdIterate x₀ g η n ω - xStar
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
    (sgdIterate_sub_memLp hx₀_L2 horacle.memLp_g xStar n).integrable_norm_pow (by norm_num)
  have hg_sq : Integrable (fun ω ↦ ‖g n ω‖ ^ 2) μ :=
    (horacle.memLp_g n).integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖sgdIterate x₀ g η (n + 1) ω - xStar‖ ^ 2 ≤
      2 * ‖u ω‖ ^ 2 + 2 * η n ^ 2 * ‖g n ω‖ ^ 2 := fun ω ↦ by
    have hstep : sgdIterate x₀ g η (n + 1) ω - xStar = u ω - η n • g n ω := by
      rw [sgdIterate_succ]; simp only [u]; abel
    rw [hstep]
    have hsq1 : ‖u ω - η n • g n ω‖ ^ 2 ≤ (‖u ω‖ + ‖η n • g n ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    rw [norm_smul, Real.norm_eq_abs] at hsq1
    nlinarith [sq_nonneg (‖u ω‖ - |η n| * ‖g n ω‖), sq_abs (η n)]
  have hle : ∫ ω, ‖sgdIterate x₀ g η (n + 1) ω - xStar‖ ^ 2 ∂μ ≤
      ∫ ω, (2 * ‖u ω‖ ^ 2 + 2 * η n ^ 2 * ‖g n ω‖ ^ 2) ∂μ :=
    integral_mono
      ((sgdIterate_sub_memLp hx₀_L2 horacle.memLp_g xStar (n +
        1)).integrable_norm_pow (by norm_num))
      ((hu_sq.const_mul 2).add (hg_sq.const_mul (2 * η n ^ 2))) hpt
  rw [integral_add (hu_sq.const_mul 2) (hg_sq.const_mul (2 * η n ^ 2)),
    integral_const_mul, integral_const_mul] at hle
  linarith [mul_le_mul_of_nonneg_left (horacle.integral_norm_sq_le n)
    (by positivity : 0 ≤ 2 * η n ^ 2)]

private lemma sgd_quad_two_regime_bound [CompleteSpace E] {gradf : E → E} {x₀ : Ω → E}
    {g : ℕ → Ω → E} {η : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ σ θ₁ θ₂Eff cGrad σEffSq ηMax R : ℝ}
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ) (xStar : E)
    (hθ₁ : 0 < θ₁) (hcGrad : 0 < cGrad) (hσEff : 0 ≤ σEffSq)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ ηMax) (hηMax : ηMax ≤ θ₁ / cGrad)
    (hdiss_pt : ∀ x : E, θ₁ * ‖x - xStar‖ ^ 2 - θ₂Eff ≤ ⟪gradf x, x - xStar⟫_ℝ)
    (hnoise_int : ∀ k,
      (1 + ρ) * (∫ ω, ‖gradf (sgdIterate x₀ g η k ω)‖ ^ 2 ∂μ) + σ ^ 2 ≤
        cGrad * (∫ ω, ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2 ∂μ) + σEffSq) (n : ℕ) :
    let rSq := max (R ^ 2) (2 * θ₂Eff / θ₁ + σEffSq / cGrad)
    ∫ ω, ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 ∂μ ≤
      max (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) (2 * ηMax ^ 2 * (σEffSq + cGrad * rSq) + 2 * rSq) := by
  intro rSq
  have hrSq : 0 ≤ rSq := le_trans (sq_nonneg R) (le_max_left _ _)
  have hηMax0 : 0 ≤ ηMax := (hη_nonneg 0).trans (hη_le 0)
  let B := 2 * ηMax ^ 2 * (σEffSq + cGrad * rSq) + 2 * rSq
  let a : ℕ → ℝ := fun k ↦ ∫ ω, ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2 ∂μ
  have ha : ∀ k, 0 ≤ a k := fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _
  suffices h : a n ≤ max (a 0) B by simpa only [a, B, sgdIterate_zero] using h
  induction n with
  | zero => exact le_max_left _ _
  | succ k ih =>
    by_cases hk : a k ≤ rSq
    · refine le_trans ?_ (le_max_right _ _)
      have hstep := sgdIterate_two_sq_integral horacle hx₀_L2 xStar k
      have hmul_nk := mul_le_mul_of_nonneg_left (hnoise_int k) (by positivity : 0 ≤ 2 * η k ^ 2)
      have hηsq : η k ^ 2 ≤ ηMax ^ 2 := pow_le_pow_left₀ (hη_nonneg k) (hη_le k) 2
      have h1 : 2 * η k ^ 2 * (cGrad * a k + σEffSq) ≤ 2 * ηMax ^ 2 * (σEffSq + cGrad * rSq) :=
        mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      dsimp only [B]; linarith
    · refine le_trans ?_ ih
      have hgt : rSq < a k := lt_of_not_ge hk
      have hstep := lem_sgd_iter_integral horacle hx₀_meas hx₀_L2 xStar k
      have hdiss_int := integral_inner_ge_of_global_diss
        (ProbabilityTheory.sgdIter_memLp hx₀_L2 horacle.memLp_g k) (horacle.memLp_grad k) hdiss_pt
      have hquad : cGrad * η k ≤ θ₁ := by
        rw [mul_comm]; exact (le_div_iff₀ hcGrad).mp ((hη_le k).trans hηMax)
      have hrb : 2 * θ₂Eff / θ₁ + σEffSq / cGrad ≤ a k := (le_max_right _ _).trans hgt.le
      have hrmul : 2 * θ₂Eff + θ₁ * (σEffSq / cGrad) ≤ θ₁ * a k := by
        have h1 := mul_le_mul_of_nonneg_left hrb hθ₁.le
        rw [mul_add, mul_div_cancel₀ _ hθ₁.ne'] at h1; linarith
      have hnoise_t : η k * σEffSq ≤ θ₁ * (σEffSq / cGrad) := by
        have := mul_le_mul_of_nonneg_right ((hη_le k).trans hηMax) hσEff; linarith [show
          (θ₁ / cGrad) * σEffSq = θ₁ * (σEffSq / cGrad) by ring]
      have hmul_nk := mul_le_mul_of_nonneg_left (hnoise_int k) (sq_nonneg (η k))
      have hbr : -2 * η k * (θ₁ * a k - θ₂Eff) + η k ^ 2 * (cGrad * a k + σEffSq) ≤ 0 := by
        rw [show -2 * η k * (θ₁ * a k - θ₂Eff) + η k ^ 2 * (cGrad * a k + σEffSq) =
          η k * ((cGrad * η k - 2 * θ₁) * a k + (2 * θ₂Eff + η k * σEffSq)) by ring]
        refine mul_nonpos_of_nonneg_of_nonpos (hη_nonneg k) ?_
        linarith [mul_le_mul_of_nonneg_right (show cGrad * η k - 2 * θ₁ ≤ -θ₁ by linarith) (ha k)]
      nlinarith [hη_nonneg k]

end IterRecursion

section QuadDissipative

/-- Effective global dissipativity offset `θ₂ + (θ₁ + L) * R ^ 2`. -/
@[expose] def sgdQuadEffTheta₂ (θ₁ θ₂ R L : ℝ) : ℝ := θ₂ + (θ₁ + L) * R ^ 2

@[simp, grind =]
theorem sgdQuadEffTheta₂_apply (θ₁ θ₂ R L : ℝ) :
    sgdQuadEffTheta₂ θ₁ θ₂ R L = θ₂ + (θ₁ + L) * R ^ 2 := rfl

/-- Repaired quadratic threshold `r ^ 2` for `thm:sgd:general` (`main_extension.tex:443`). -/
@[expose] def sgdQuadRadiusSq (θ₁ θ₂ R L ρ σ : ℝ) : ℝ :=
  max (R ^ 2) (2 * sgdQuadEffTheta₂ θ₁ θ₂ R L / θ₁ + σ ^ 2 / ((1 + ρ) * L ^ 2))

theorem sgdQuadRadiusSq_def (θ₁ θ₂ R L ρ σ : ℝ) :
    sgdQuadRadiusSq θ₁ θ₂ R L ρ σ =
      max (R ^ 2) (2 * sgdQuadEffTheta₂ θ₁ θ₂ R L / θ₁ + σ ^ 2 / ((1 + ρ) * L ^ 2)) := rfl

@[simp, grind =]
theorem sgdQuadRadiusSq_apply (θ₁ θ₂ R L ρ σ : ℝ) :
    sgdQuadRadiusSq θ₁ θ₂ R L ρ σ =
      max (R ^ 2) (2 * sgdQuadEffTheta₂ θ₁ θ₂ R L / θ₁ + σ ^ 2 / ((1 + ρ) * L ^ 2)) := rfl

/-- Literal threshold `r ^ 2` written in `main_extension.tex:443`. -/
@[expose] def sgdQuadLiteralRadiusSq (θ₁ θ₂ R L ρ σ : ℝ) : ℝ :=
  max (R ^ 2) (2 * θ₂ / θ₁ + σ ^ 2 / ((1 + ρ) * L ^ 2))

theorem sgdQuadLiteralRadiusSq_def (θ₁ θ₂ R L ρ σ : ℝ) :
    sgdQuadLiteralRadiusSq θ₁ θ₂ R L ρ σ =
      max (R ^ 2) (2 * θ₂ / θ₁ + σ ^ 2 / ((1 + ρ) * L ^ 2)) := rfl

@[simp, grind =]
theorem sgdQuadLiteralRadiusSq_apply (θ₁ θ₂ R L ρ σ : ℝ) :
    sgdQuadLiteralRadiusSq θ₁ θ₂ R L ρ σ =
      max (R ^ 2) (2 * θ₂ / θ₁ + σ ^ 2 / ((1 + ρ) * L ^ 2)) := rfl

theorem sgdQuadRadiusSq_zero_radius (θ₁ θ₂ L ρ σ : ℝ) :
    sgdQuadRadiusSq θ₁ θ₂ 0 L ρ σ = sgdQuadLiteralRadiusSq θ₁ θ₂ 0 L ρ σ := by
  simp

private lemma global_dissipative_of_rDissipative_lSmooth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁ θ₂ R : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R) (x : E) :
    θ₁ * ‖x - xStar‖ ^ 2 - sgdQuadEffTheta₂ θ₁ θ₂ R L ≤ ⟪gradf x, x - xStar⟫_ℝ := by
  have hθ₁ := hdiss.pos_θ₁
  have hθ₂ := hdiss.nonneg_θ₂
  have hL := hsmooth.nonneg
  by_cases hx : R ≤ ‖x - xStar‖
  · have h1 := hdiss.inner_ge hx; rw [real_inner_comm] at h1
    have hR2 : 0 ≤ (θ₁ + L) * R ^ 2 := by positivity
    simp only [sgdQuadEffTheta₂_apply]; linarith
  · push Not at hx
    have hx2 : ‖x - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    have hgrad : ‖gradf x‖ ≤ L * ‖x - xStar‖ := by
      simpa [hstat] using hsmooth.lipschitz x xStar
    have hcs : -⟪gradf x, x - xStar⟫_ℝ ≤ ‖gradf x‖ * ‖x - xStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hinner : -(L * ‖x - xStar‖ ^ 2) ≤ ⟪gradf x, x - xStar⟫_ℝ := by
      nlinarith [norm_nonneg (x - xStar)]
    have hpos : 0 ≤ θ₁ + L := by linarith
    simp only [sgdQuadEffTheta₂_apply]
    nlinarith

private lemma integral_grad_norm_sq_le_lSmooth
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → E}
    (hu_L2 : MemLp u 2 μ) (hg_L2 : MemLp (fun ω ↦ gradf (u ω)) 2 μ) :
    ∫ ω, ‖gradf (u ω)‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ ω, ‖u ω - xStar‖ ^ 2 ∂μ := by
  have hpt : ∀ ω, ‖gradf (u ω)‖ ^ 2 ≤ L ^ 2 * ‖u ω - xStar‖ ^ 2 := by
    intro ω
    have h1 : ‖gradf (u ω)‖ ≤ L * ‖u ω - xStar‖ := by
      simpa [hstat] using hsmooth.lipschitz (u ω) xStar
    have h2 : ‖gradf (u ω)‖ ^ 2 ≤ (L * ‖u ω - xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (L * ‖u ω - xStar‖) ^ 2 = L ^ 2 * ‖u ω - xStar‖ ^ 2 by ring]
  exact (integral_mono (hg_L2.integrable_norm_pow (by norm_num))
    (((hu_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)).const_mul (L ^ 2))
    hpt).trans_eq (integral_const_mul _ _)

/-- Uniform $L^2$ boundedness of SGD under $L$-smoothness and $R$-dissipativity
(`thm:sgd:general`, `main_extension.tex:438`). -/
theorem thm_sgd_general {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁ θ₂ R ρ σ : ℝ}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ θ₁ / ((ρ + 1) * L ^ 2)) (n : ℕ) :
    let rSq := sgdQuadRadiusSq θ₁ θ₂ R L ρ σ
    ∫ ω, ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 ∂μ ≤
      max (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)
        (2 * (σ ^ 2 + (1 + ρ) * L ^ 2 * rSq) * θ₁ ^ 2 / ((1 + ρ) ^ 2 * L ^ 4) + 2 * rSq) := by
  intro rSq
  have hθ₁ := hdiss.pos_θ₁
  have hρ := horacle.nonneg_ρ
  have h1ρ : 0 < 1 + ρ := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hbase := sgd_quad_two_regime_bound (R := R) horacle hx₀_meas hx₀_L2 xStar hθ₁
    (mul_pos h1ρ hL2) (sq_nonneg σ) hη_nonneg (fun k ↦ by simpa [add_comm] using hη_le k) le_rfl
    (global_dissipative_of_rDissipative_lSmooth hsmooth hstat hdiss)
    (fun k ↦ by
      have hg := integral_grad_norm_sq_le_lSmooth hsmooth hstat
        (ProbabilityTheory.sgdIter_memLp hx₀_L2 horacle.memLp_g k) (horacle.memLp_grad k)
      nlinarith) n
  dsimp only [rSq, sgdQuadRadiusSq] at hbase ⊢
  convert hbase using 2
  field_simp

/-- Specialization of `thm_sgd_general` when `R = 0` and `ρ = 0`, matching the literal formula
of `main_extension.tex:441` with `rSq = sgdQuadLiteralRadiusSq θ₁ θ₂ 0 L 0 σ`. -/
theorem thm_sgd_general_zero_rho {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁ θ₂ σ : ℝ}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ θ₁ / ((0 + 1) * L ^ 2)) (n : ℕ) :
    let rSq := sgdQuadLiteralRadiusSq θ₁ θ₂ 0 L 0 σ
    ∫ ω, ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 ∂μ ≤
      max (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)
        (2 * (σ ^ 2 + L ^ 2 * rSq) * θ₁ ^ 2 / ((1 + 0) ^ 2 * L ^ 4) + 2 * rSq) := by
  have h := thm_sgd_general hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2 hη_nonneg hη_le n
  simpa [sgdQuadRadiusSq_zero_radius] using h

/-- Erratum counterexample refuting the literal `thm:sgd:general` bound (`main_extension.tex:441`)
when `R > 0`: for `f x = x ^ 2 / 10000 + x ^ 2 / (1 + 100000 * x ^ 4)` (which has strict global
minimizer `xStar = 0` with `f 0 = 0 ≤ f x` and `gradf 0 = 0`), `L = 9`, `θ₁ = 1 / 10000`,
`θ₂ = 0`, `R = 1`, `ρ = 0`, `σ = 0`, `η = 1 / 1000000`, and uniform `x₀ : Bool → ℝ` taking values
`1 / 10` and `2`, every standing and local hypothesis holds while
`∫ ω, ‖sgdIterate x₀ g η 1 ω - 0‖ ^ 2 ∂μ` strictly exceeds the literal bound of
`main_extension.tex:441`. -/
theorem erratum_thm_sgd_general_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 10000 + x ^ 2 / (1 + 100000 * x ^ 4)
    let gradf : ℝ → ℝ := fun x ↦ x / 5000 + 2 * x * (1 - 100000 * x ^ 4) / (1 + 100000 * x ^ 4) ^ 2
    let x₀ : Bool → ℝ := fun b ↦ cond b (1 / 10) 2
    let η : ℕ → ℝ := fun _ ↦ 1 / 1000000
    let xSeq : ℕ → Bool → ℝ := Nat.rec x₀ (fun _ prev b ↦ prev b - (1 / 1000000) * gradf (prev b))
    let g : ℕ → Bool → ℝ := fun n b ↦ gradf (xSeq n b)
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⊤
    let rSq : ℝ := sgdQuadLiteralRadiusSq (1 / 10000) 0 1 9 0 0
    IsLSmooth 9 f gradf ∧
      gradf 0 = 0 ∧
      (∀ x : ℝ, f 0 ≤ f x) ∧
      IsRDissipative gradf 0 (1 / 10000) 0 1 ∧
      IsProbabilityMeasure μ ∧
      IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 0 ∧
      StronglyMeasurable[ℱ 0] x₀ ∧
      MemLp x₀ 2 μ ∧
      (∀ k, 0 ≤ η k ∧ η k ≤ (1 / 10000) / ((0 + 1) * (9 : ℝ) ^ 2)) ∧
      max (∫ ω, ‖x₀ ω - 0‖ ^ 2 ∂μ)
        (2 * ((0 : ℝ) ^ 2 + (9 : ℝ) ^ 2 * rSq) * (1 / 10000) ^ 2 / ((1 + 0) ^ 2 * (9 : ℝ) ^ 4) +
          2 * rSq) <
        ∫ ω, ‖sgdIterate x₀ g η 1 ω - 0‖ ^ 2 ∂μ := by
  intro f gradf x₀ η xSeq g μ ℱ rSq
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ENNReal.add_halves]⟩
  have hmeas_top : ∀ (n : ℕ) (h : Bool → ℝ), StronglyMeasurable[ℱ n] h := fun _ h ↦
    (show Measurable[⊤] h from fun _ _ ↦ trivial).stronglyMeasurable
  have hmemLp_μ : ∀ h : Bool → ℝ, MemLp h 2 μ := fun h ↦
    MemLp.of_bound ((show Measurable h from fun _ _ ↦ trivial).aestronglyMeasurable)
      (max ‖h true‖ ‖h false‖) (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)
  have hint_μ : ∀ h : Bool → ℝ, ∫ ω, h ω ∂μ = (1 / 2 : ℝ) * h true + (1 / 2 : ℝ) * h false := by
    intro h
    have hfin : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦ ⟨by simp⟩
    have hi_t : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have hi_f : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false from
      rfl, integral_add_measure hi_t hi_f, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp
  have hiter_eq : ∀ n b, sgdIterate x₀ g η n b = xSeq n b := by
    intro n b; induction n with
    | zero => rfl
    | succ k ih => simp only [sgdIterate_succ, ih, g, η, xSeq, smul_eq_mul]
  have hgrad_deriv : ∀ t : ℝ,
      HasDerivAt gradf (1 / 5000 +
        2 * (1 - 12 * (100000 * t ^ 4) + 3 * (100000 * t ^ 4) ^ 2) /
          (1 + 100000 * t ^ 4) ^ 3) t := by
    intro t
    have h1 := (hasDerivAt_id t).div_const (5000 : ℝ)
    have hnum := ((hasDerivAt_id t).const_mul 2).mul
      (((hasDerivAt_pow 4 t).const_mul 100000).const_sub 1)
    have hden := (((hasDerivAt_pow 4 t).const_mul 100000).const_add 1).pow 2
    have h2 := hnum.div hden (by simp only [Pi.pow_apply]; positivity)
    refine (h1.add h2).congr_deriv ?_
    have hpos : (1 + 100000 * t ^ 4 : ℝ) ≠ 0 := by positivity
    simp only [id_eq, Pi.pow_apply, Pi.mul_apply]; field_simp; ring
  have hsmooth : IsLSmooth 9 f gradf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := (hasDerivAt_pow 2 x).div_const (10000 : ℝ)
      have hden := ((hasDerivAt_pow 4 x).const_mul 100000).const_add 1
      have hf' : HasDerivAt f (gradf x) x := by
        refine (h1.add ((hasDerivAt_pow 2 x).div hden (by positivity))).congr_deriv ?_
        have hpos : (1 + 100000 * x ^ 4 : ℝ) ≠ 0 := by positivity
        simp only [gradf]; field_simp; ring
      have heq : innerSL ℝ (gradf x) = ContinuousLinearMap.toSpanSingleton ℝ (gradf x) := by
        ext; simp [smul_eq_mul]
      rw [heq]; exact hf'.hasFDerivAt
    · have hlip_lt : ∀ a b : ℝ, a < b → |gradf b - gradf a| ≤ 9 * (b - a) := by
        intro a b hab
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gradf _ hab
          (fun t _ ↦ (hgrad_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hgrad_deriv t)
        have hdiff := ((eq_div_iff (sub_pos.mpr hab).ne').mp hslope).symm
        let v : ℝ := 100000 * c ^ 4
        have hv : 0 ≤ v := by positivity
        have hcube : (1 + v) ^ 3 = 1 + 3 * v + 3 * v ^ 2 + v ^ 3 := by ring
        have hbd : |2 * (1 - 12 * v + 3 * v ^ 2) / (1 + v) ^ 3| ≤ 8 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + v) ^ 3),
            div_le_iff₀ (by positivity), abs_le, hcube]
          constructor <;> nlinarith [sq_nonneg v, pow_nonneg hv 3]
        have hbd2 : |1 / 5000 + 2 * (1 - 12 * v + 3 * v ^ 2) / (1 + v) ^ 3| ≤ 9 := by
          have := abs_add_le (1 / 5000 : ℝ) (2 * (1 - 12 * v + 3 * v ^ 2) / (1 + v) ^ 3)
          norm_num at this; linarith
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right hbd2 (sub_pos.mpr hab).le
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (gradf x), abs_sub_comm x,
          abs_of_pos (sub_pos.mpr hxy)]; exact hlip_lt x y hxy
      · simp
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hyx)]; exact hlip_lt y x hyx
  have hmin : ∀ x : ℝ, f 0 ≤ f x := fun x ↦ by
    simp only [f]; norm_num; positivity
  have hdiss : IsRDissipative gradf 0 (1 / 10000) 0 1 := by
    refine ⟨by norm_num, le_rfl, by norm_num, fun x hx ↦ ?_⟩
    simp only [gradf, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hx ⊢
    let v : ℝ := 100000 * x ^ 4
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith [sq_abs x]
    have hv : (100000 : ℝ) ≤ v := by dsimp only [v]; nlinarith [sq_nonneg x]
    have hinv : 2 * (v - 1) / (1 + v) ^ 2 ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hrew : (x / 5000 + 2 * x * (1 - v) / (1 + v) ^ 2) * x =
        x ^ 2 * (1 / 5000 - 2 * (v - 1) / (1 + v) ^ 2) := by ring
    change (1 / 10000) * x ^ 2 ≤ (x / 5000 + 2 * x * (1 - v) / (1 + v) ^ 2) * x
    rw [hrew]; nlinarith [sq_nonneg x]
  have horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 0 := by
    refine ⟨le_rfl, le_rfl, fun n ↦ hmeas_top (n + 1) (g n), fun n ↦ hmemLp_μ (g n),
      fun n ↦ hmeas_top n _, fun n ↦ hmemLp_μ _, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [condExp_of_stronglyMeasurable (ℱ.le n) (hmeas_top n (g n))
        ((hmemLp_μ (g n)).integrable one_le_two)]
      exact Filter.Eventually.of_forall fun b ↦ by simp [g, hiter_eq]
    · have hzero : (fun ω : Bool ↦ ‖g n ω - gradf (sgdIterate x₀ g η n ω)‖ ^ 2) = fun _ ↦ 0 := by
        ext b; simp [g, hiter_eq]
      rw [hzero, condExp_const (ℱ.le n)]
      exact Filter.Eventually.of_forall fun b ↦ by norm_num
  refine ⟨hsmooth, by simp [gradf], hmin, hdiss, hμ_prob, horacle, hmeas_top 0 x₀, hmemLp_μ x₀,
    fun _ ↦ by norm_num [η], ?_⟩
  rw [hint_μ, hint_μ]
  simp only [sgdIterate_succ, hiter_eq, g, xSeq, x₀, η, gradf, rSq, sgdQuadLiteralRadiusSq_apply,
    Bool.cond_true, Bool.cond_false, sub_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num

end QuadDissipative

section LinearGrowthGrad

/-- Uniform $L^2$ boundedness of SGD when $L$-smoothness is relaxed to linear gradient growth
`∀ x, ‖gradf x‖ ≤ L * (1 + ‖x‖)` (`Remark 5`, `main_extension.tex:468`). -/
theorem thm_sgd_linear_growth_grad {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {gradf : E → E} {xStar : E} {L θ₁ θ₂ R ρ σ : ℝ}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : 0 < L) (hgrowth : ∀ x : E, ‖gradf x‖ ≤ L * (1 + ‖x‖))
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ θ₁ / (4 * (1 + ρ) * L ^ 2)) (n : ℕ) :
    let θ₂Lin := θ₂ + θ₁ * R ^ 2 + L * (1 + ‖xStar‖ + R) * R
    let σEffSq := 2 * (1 + ρ) * L ^ 2 * (1 + ‖xStar‖) ^ 2 + σ ^ 2
    let rLinSq := max (R ^ 2) (2 * θ₂Lin / θ₁ + σEffSq / (2 * (1 + ρ) * L ^ 2))
    ∫ ω, ‖sgdIterate x₀ g η n ω - xStar‖ ^ 2 ∂μ ≤
      max (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)
        (2 * (σEffSq + 2 * (1 + ρ) * L ^ 2 * rLinSq) * θ₁ ^ 2 / (16 * (1 + ρ) ^ 2 * L ^ 4) +
          2 * rLinSq) := by
  intro θ₂Lin σEffSq rLinSq
  have hθ₁ := hdiss.pos_θ₁; have hθ₂ := hdiss.nonneg_θ₂; have hR := hdiss.nonneg_R
  have hρ := horacle.nonneg_ρ; have h1ρ : 0 < 1 + ρ := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hdiss_pt : ∀ x : E, θ₁ * ‖x - xStar‖ ^ 2 - θ₂Lin ≤ ⟪gradf x, x - xStar⟫_ℝ := fun x ↦ by
    by_cases hx : R ≤ ‖x - xStar‖
    · have h1 := hdiss.inner_ge hx; rw [real_inner_comm] at h1
      have : 0 ≤ θ₁ * R ^ 2 + L * (1 + ‖xStar‖ + R) * R := by positivity
      simp only [θ₂Lin]; linarith
    · push Not at hx
      have hx_tri : ‖x‖ ≤ R + ‖xStar‖ := by
        have := norm_add_le (x - xStar) xStar; rw [sub_add_cancel] at this; linarith
      have hgx : ‖gradf x‖ ≤ L * (1 + ‖xStar‖ + R) :=
        (hgrowth x).trans (mul_le_mul_of_nonneg_left (by linarith) hL.le)
      have hcs : -⟪gradf x, x - xStar⟫_ℝ ≤ ‖gradf x‖ * ‖x - xStar‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hprod := mul_le_mul hgx hx.le (norm_nonneg _) (by positivity)
      have hx2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx.le 2) hθ₁.le
      simp only [θ₂Lin]; linarith
  have hnoise_int : ∀ k, (1 + ρ) * (∫ ω, ‖gradf (sgdIterate x₀ g η k ω)‖ ^ 2 ∂μ) + σ ^ 2 ≤
      2 * (1 + ρ) * L ^ 2 * (∫ ω, ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2 ∂μ) + σEffSq := fun k ↦ by
    let c₀ : ℝ := 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2
    have hu_sq : Integrable (fun ω ↦ ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2) μ :=
      (sgdIterate_sub_memLp hx₀_L2 horacle.memLp_g xStar k).integrable_norm_pow (by norm_num)
    have hm := integral_mono ((horacle.memLp_grad k).integrable_norm_pow (by norm_num))
      ((hu_sq.const_mul (2 * L ^ 2)).add (integrable_const c₀)) fun ω ↦ by
        simp only [Pi.add_apply]
        have hx_tri : ‖sgdIterate x₀ g η k ω‖ ≤ ‖sgdIterate x₀ g η k ω - xStar‖ + ‖xStar‖ := by
          simpa [sub_add_cancel] using norm_add_le (sgdIterate x₀ g η k ω - xStar) xStar
        have h1 : ‖gradf (sgdIterate x₀ g η k ω)‖ ≤
            L * ((1 + ‖xStar‖) + ‖sgdIterate x₀ g η k ω - xStar‖) :=
          (hgrowth _).trans (mul_le_mul_of_nonneg_left (by linarith) hL.le)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        dsimp only [c₀]; nlinarith [sq_nonneg ((1 + ‖xStar‖) - ‖sgdIterate x₀ g η k ω - xStar‖)]
    simp only [Pi.add_apply] at hm
    rw [integral_add (hu_sq.const_mul (2 * L ^ 2)) (integrable_const c₀),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    have hlin : (1 + ρ) * (2 * L ^ 2 * (∫ ω, ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2 ∂μ) + c₀) +
        σ ^ 2 = 2 * (1 + ρ) * L ^ 2 * (∫ ω, ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2 ∂μ) + σEffSq := by
      simp only [c₀, σEffSq]; ring
    nlinarith
  have hηMax_le : θ₁ / (4 * (1 + ρ) * L ^ 2) ≤ θ₁ / (2 * (1 + ρ) * L ^ 2) :=
    div_le_div_of_nonneg_left hθ₁.le (by positivity) (by linarith [mul_pos h1ρ hL2])
  have hbase := sgd_quad_two_regime_bound (R := R) horacle hx₀_meas hx₀_L2 xStar hθ₁
    (by positivity) (by dsimp only [σEffSq]; positivity)
    hη_nonneg hη_le hηMax_le hdiss_pt hnoise_int n
  dsimp only [rLinSq] at hbase ⊢; convert hbase using 2; field_simp; ring

end LinearGrowthGrad

section AppendixE

private lemma thm_sgd_1_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁ θ₂ ρ σ : ℝ}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (k : ℕ) (hηk_nonneg : 0 ≤ η k) (hηk_le : η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) :
    ∫ ω, ‖sgdIterate x₀ g η (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - η k * θ₁) * (∫ ω, ‖sgdIterate x₀ g η k ω - xStar‖ ^ 2 ∂μ) +
        (2 * θ₂ + η k * σ ^ 2) * η k := by
  have hθ₁ := hdiss.pos_θ₁
  have hρ := horacle.nonneg_ρ
  have h1ρ : 0 < 1 + ρ := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  let a : ℕ → ℝ := fun j ↦ ∫ ω, ‖sgdIterate x₀ g η j ω - xStar‖ ^ 2 ∂μ
  have ha_nonneg : 0 ≤ a k := integral_nonneg fun ω ↦ sq_nonneg _
  have hstep := lem_sgd_iter_integral horacle hx₀_meas hx₀_L2 xStar k
  have hdiss_int := integral_inner_ge_of_global_diss
    (ProbabilityTheory.sgdIter_memLp hx₀_L2 horacle.memLp_g k) (horacle.memLp_grad k)
    fun x ↦ by have h1 := hdiss.inner_ge (norm_nonneg (x - xStar)); rwa [real_inner_comm] at h1
  have hgrad_int : ∫ ω, ‖gradf (sgdIterate x₀ g η k ω)‖ ^ 2 ∂μ ≤ L ^ 2 * a k :=
    integral_grad_norm_sq_le_lSmooth hsmooth hstat
      (ProbabilityTheory.sgdIter_memLp hx₀_L2 horacle.memLp_g k) (horacle.memLp_grad k)
  have hquad : (1 + ρ) * L ^ 2 * η k ≤ θ₁ := by
    rw [mul_comm]; exact (le_div_iff₀ (mul_pos h1ρ hL2)).mp hηk_le
  have hηk0 := hηk_nonneg
  have hmul_g :
      η k ^ 2 * ((1 + ρ) * (∫ ω, ‖gradf (sgdIterate x₀ g η k ω)‖ ^ 2 ∂μ) + σ ^ 2) ≤
        η k ^ 2 * ((1 + ρ) * (L ^ 2 * a k) + σ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg (η k))
  have hmul_c : (1 - 2 * η k * θ₁ + η k ^ 2 * (1 + ρ) * L ^ 2) * a k ≤ (1 - η k * θ₁) * a k :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha_nonneg
  have hdecomp : a k - 2 * η k * (θ₁ * a k - θ₂) + η k ^ 2 * ((1 + ρ) * (L ^ 2 * a k) + σ ^ 2) =
      (1 - 2 * η k * θ₁ + η k ^ 2 * (1 + ρ) * L ^ 2) * a k + (2 * θ₂ + η k * σ ^ 2) * η k := by
    ring
  have hstep' : a (k + 1) ≤ a k - 2 * η k * (θ₁ * a k - θ₂) +
      η k ^ 2 * ((1 + ρ) * (∫ ω, ‖gradf (sgdIterate x₀ g η k ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
    nlinarith
  linarith

private lemma one_sub_step_theta_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁ θ₂ ρ ηk : ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (hρ : 0 ≤ ρ) (hη : ηk ≤ θ₁ / ((1 + ρ) * L ^ 2)) :
    0 ≤ 1 - ηk * θ₁ := by
  have hθ₁ := hdiss.pos_θ₁
  have hθ₁_le_L : θ₁ ≤ L := hdiss.le_lipschitz_const (exists_ne (0 : E)) hsmooth
  have h1ρ : 1 ≤ 1 + ρ := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hle1 : θ₁ ^ 2 / ((1 + ρ) * L ^ 2) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) hL2)]; nlinarith
  have hmul : ηk * θ₁ ≤ θ₁ ^ 2 / ((1 + ρ) * L ^ 2) := by
    calc ηk * θ₁ ≤ (θ₁ / ((1 + ρ) * L ^ 2)) * θ₁ := mul_le_mul_of_nonneg_right hη hθ₁.le
      _ = θ₁ ^ 2 / ((1 + ρ) * L ^ 2) := by ring
  linarith

private lemma sum_prod_Ico_const (q : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, ∏ _s ∈ Finset.Ico (k + 1) T, q = ∑ j ∈ Finset.range T, q ^ j := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.Ico_self, Finset.prod_empty, pow_zero]
    have hsplit : ∑ k ∈ Finset.range m, ∏ _s ∈ Finset.Ico (k + 1) (m + 1), q =
        q * ∑ k ∈ Finset.range m, ∏ _s ∈ Finset.Ico (k + 1) m, q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]; ring
    rw [hsplit, ih, Finset.mul_sum]
    simp only [pow_succ']

section AppendixEMain

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
  {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁ θ₂ ρ σ : ℝ}
  {x₀ : Ω → E} {g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma thm_sgd_1_lt {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ) {T : ℕ}
    (hη_nonneg : ∀ k < T, 0 ≤ η k) (hη_le : ∀ k < T, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) :
    ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ ≤
      (∏ k ∈ Finset.range T, (1 - η k * θ₁)) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        ∑ k ∈ Finset.range T,
          (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) := by
  induction T with
  | zero => simp
  | succ m ih =>
    have hm_nn : 0 ≤ η m := hη_nonneg m (Nat.lt_succ_self m)
    have hm_le : η m ≤ θ₁ / ((1 + ρ) * L ^ 2) := hη_le m (Nat.lt_succ_self m)
    have ih' := ih (fun k hk ↦ hη_nonneg k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hη_le k (Nat.lt_succ_of_lt hk))
    have hnonneg : 0 ≤ 1 - η m * θ₁ :=
      one_sub_step_theta_nonneg hL hsmooth hdiss horacle.nonneg_ρ hm_le
    have hstep := thm_sgd_1_step hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2 m hm_nn hm_le
    have hmul := mul_le_mul_of_nonneg_left ih' hnonneg
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hsum_split :
        ∑ k ∈ Finset.range m,
          (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) (m + 1), (1 - η s * θ₁) =
        (1 - η m * θ₁) *
          ∑ k ∈ Finset.range m,
            (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) m, (1 - η s * θ₁) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]; ring
    rw [hsum_split]
    linarith [show (1 - η m * θ₁) *
      ((∏ k ∈ Finset.range m, (1 - η k * θ₁)) * ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) =
      (∏ k ∈ Finset.range m, (1 - η k * θ₁)) * (1 - η m * θ₁) *
        ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ by ring]

/-- Finite-horizon bound for SGD on globally dissipative functions (`R = 0`, `thm:sgd:1`,
`main_extension.tex:1884`) with the repaired factor `2 * θ₂`. -/
theorem thm_sgd_1 {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) (T : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ ≤
      (∏ k ∈ Finset.range T, (1 - η k * θ₁)) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        ∑ k ∈ Finset.range T,
          (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) :=
  thm_sgd_1_lt hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2
    (fun k _ ↦ hη_nonneg k) (fun k _ ↦ hη_le k)

/-- Constant step-size specialization of `thm_sgd_1` (`main_extension.tex:1916`) with `2 * θ₂`. -/
theorem thm_sgd_1_const {η₀ : ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g (fun _ ↦ η₀)) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hη_pos : 0 < η₀) (hη_le : η₀ ≤ θ₁ / ((1 + ρ) * L ^ 2)) (T : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g (fun _ ↦ η₀) T ω - xStar‖ ^ 2 ∂μ ≤
      (1 - η₀ * θ₁) ^ T * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) + (2 * θ₂ + η₀ * σ ^ 2) / θ₁ := by
  have hθ₁ := hdiss.pos_θ₁
  have hθ₂ := hdiss.nonneg_θ₂
  have hnonneg : 0 ≤ 1 - η₀ * θ₁ :=
    one_sub_step_theta_nonneg hL hsmooth hdiss horacle.nonneg_ρ hη_le
  have hbase := thm_sgd_1 hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2
    (fun _ ↦ hη_pos.le) (fun _ ↦ hη_le) T
  rw [Finset.prod_const, Finset.card_range] at hbase
  have hgs := geom_sum_eq (ne_of_lt (by linarith [mul_pos hη_pos hθ₁] : 1 - η₀ * θ₁ < 1)) T
  have hgeom : ∑ j ∈ Finset.range T, (1 - η₀ * θ₁) ^ j ≤ 1 / (η₀ * θ₁) := by
    rw [hgs, show ((1 - η₀ * θ₁) ^ T - 1) / (1 - η₀ * θ₁ - 1) =
      (1 - (1 - η₀ * θ₁) ^ T) / (η₀ * θ₁) by
      have hne : η₀ * θ₁ ≠ 0 := (mul_pos hη_pos hθ₁).ne'
      field_simp; ring]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg hnonneg T)) (mul_pos hη_pos hθ₁).le
  have hsum_eq :
      ∑ k ∈ Finset.range T,
        (2 * θ₂ + η₀ * σ ^ 2) * η₀ * ∏ _s ∈ Finset.Ico (k + 1) T, (1 - η₀ * θ₁) =
      (2 * θ₂ + η₀ * σ ^ 2) * η₀ *
        ∑ k ∈ Finset.range T, ∏ _s ∈ Finset.Ico (k + 1) T, (1 - η₀ * θ₁) := by
    rw [Finset.mul_sum]
  have hsum_bound :
      (2 * θ₂ + η₀ * σ ^ 2) * η₀ *
        ∑ k ∈ Finset.range T, ∏ _s ∈ Finset.Ico (k + 1) T, (1 - η₀ * θ₁) ≤
      (2 * θ₂ + η₀ * σ ^ 2) / θ₁ := by
    calc (2 * θ₂ + η₀ * σ ^ 2) * η₀ *
          ∑ k ∈ Finset.range T, ∏ _s ∈ Finset.Ico (k + 1) T, (1 - η₀ * θ₁)
        ≤ (2 * θ₂ + η₀ * σ ^ 2) * η₀ * (1 / (η₀ * θ₁)) :=
          mul_le_mul_of_nonneg_left ((sum_prod_Ico_const _ T).symm ▸ hgeom) (by positivity)
      _ = (2 * θ₂ + η₀ * σ ^ 2) / θ₁ := by field_simp
  linarith

private lemma thm_sgd_1_exp_of_lt {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ) {T : ℕ}
    (hη_nonneg : ∀ k < T, 0 ≤ η k) (hη_le : ∀ k < T, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) :
    ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-θ₁ * ∑ k ∈ Finset.range T, η k) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        ∑ k ∈ Finset.range T,
          (2 * θ₂ + η k * σ ^ 2) * η k *
            Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s) := by
  have hθ₂ := hdiss.nonneg_θ₂
  have hprod_le : ∀ S : Finset ℕ, (∀ j ∈ S, j < T) →
      ∏ j ∈ S, (1 - η j * θ₁) ≤ Real.exp (-θ₁ * ∑ j ∈ S, η j) := by
    intro S hS
    calc ∏ j ∈ S, (1 - η j * θ₁) ≤ ∏ j ∈ S, Real.exp (-(η j * θ₁)) :=
          Finset.prod_le_prod₀
            (fun j hj ↦ one_sub_step_theta_nonneg hL hsmooth hdiss horacle.nonneg_ρ
              (hη_le j (hS j hj)))
            (fun j _ ↦ by linarith [Real.add_one_le_exp (-(η j * θ₁))])
      _ = Real.exp (∑ j ∈ S, -(η j * θ₁)) := (Real.exp_sum S _).symm
      _ = Real.exp (-θ₁ * ∑ j ∈ S, η j) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hbase := thm_sgd_1_lt hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2 hη_nonneg hη_le
  have hE₀ : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hfirst := mul_le_mul_of_nonneg_right
    (hprod_le (Finset.range T) (fun j hj ↦ Finset.mem_range.mp hj)) hE₀
  have hsecond :
      ∑ k ∈ Finset.range T,
        (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) ≤
      ∑ k ∈ Finset.range T,
        (2 * θ₂ + η k * σ ^ 2) * η k * Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s) :=
    Finset.sum_le_sum fun k hk ↦ by
      have := hη_nonneg k (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left
        (hprod_le _ (fun s hs ↦ (Finset.mem_Ico.mp hs).2)) (by positivity)
  linarith

/-- Exponential step-sum bound for time-dependent step-sizes (`main_extension.tex:1934`)
with repaired `2 * θ₂`. -/
theorem thm_sgd_1_exp {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_le : ∀ k, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) (T : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-θ₁ * ∑ k ∈ Finset.range T, η k) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        ∑ k ∈ Finset.range T,
          (2 * θ₂ + η k * σ ^ 2) * η k *
            Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s) :=
  thm_sgd_1_exp_of_lt hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2
    (fun k _ ↦ hη_nonneg k) (fun k _ ↦ hη_le k)

private lemma rpow_sub_rpow_le_of_mem_Ioo {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hab : a < b) : b ^ q - a ^ q ≤ q * a ^ (q - 1) * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
    (fun x ↦ q * x ^ (q - 1)) hab
    (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')).continuousAt
      |>.continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne'))
  have hpow_le := Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith : q - 1 ≤ 0)
  have hmul : q * c ^ (q - 1) * (b - a) = b ^ q - a ^ q :=
    (eq_div_iff (sub_pos.mpr hab).ne').mp hslope
  nlinarith [sub_pos.mpr hab, mul_le_mul_of_nonneg_left hpow_le hq0.le]

private lemma rpow_sub_rpow_ge_of_mem_Ioo {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hab : a < b) : q * b ^ (q - 1) * (b - a) ≤ b ^ q - a ^ q := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
    (fun x ↦ q * x ^ (q - 1)) hab
    (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')).continuousAt
      |>.continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne'))
  have hpow_ge := Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith : q - 1 ≤ 0)
  have hmul : q * c ^ (q - 1) * (b - a) = b ^ q - a ^ q :=
    (eq_div_iff (sub_pos.mpr hab).ne').mp hslope
  nlinarith [sub_pos.mpr hab, mul_le_mul_of_nonneg_left hpow_ge hq0.le]

private lemma sum_rpow_neg_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℕ) (hab : a ≤ b) :
    (((b : ℝ) + 1) ^ (1 - p) - ((a : ℝ) + 1) ^ (1 - p)) / (1 - p) ≤
      ∑ j ∈ Finset.Ico a b, ((j : ℝ) + 1) ^ (-p) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlt : (k : ℝ) + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hstep := rpow_sub_rpow_le_of_mem_Ioo (q := 1 - p) (by linarith) (by linarith) hk_pos hlt
    rw [show ((k + 1 : ℕ) : ℝ) + 1 - ((k : ℝ) + 1) = 1 by push_cast; ring,
      show (1 - p) - 1 = -p by ring, mul_one] at hstep
    have hdiv' : ((((k + 1 : ℕ) : ℝ) + 1) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p)) / (1 - p) ≤
        ((k : ℝ) + 1) ^ (-p) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith [show ((((k + 1 : ℕ) : ℝ) + 1) ^ (1 - p) - ((a : ℝ) + 1) ^ (1 - p)) / (1 - p) =
      (((k : ℝ) + 1) ^ (1 - p) - ((a : ℝ) + 1) ^ (1 - p)) / (1 - p) +
        ((((k + 1 : ℕ) : ℝ) + 1) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p)) / (1 - p) by ring]

private lemma sum_inv_ge_log (a b : ℕ) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) ≤ ∑ j ∈ Finset.Ico a b, (1 / ((j : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak]
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1))
    rw [show (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) by
      push_cast; field_simp; ring] at hlog
    have hlog_add : Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((a : ℝ) + 1)) =
        Real.log (((k : ℝ) + 1) / ((a : ℝ) + 1)) +
          Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    linarith

private lemma sum_mul_prod_one_sub (a : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, a k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - a s) =
      1 - ∏ s ∈ Finset.range T, (1 - a s) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsplit : ∑ k ∈ Finset.range n, a k * ∏ s ∈ Finset.Ico (k + 1) (n + 1), (1 - a s) =
        (1 - a n) * ∑ k ∈ Finset.range n, a k * ∏ s ∈ Finset.Ico (k + 1) n, (1 - a s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]; ring
    rw [hsplit, ih]; simp only [Finset.Ico_self, Finset.prod_empty, mul_one]; ring

/-- Polynomial bandwidth step-size bound (`main_extension.tex:1931, 1953`) for `p ∈ (0, 1)`
with repaired `2 * θ₂` and exact paper constant `(2 * θ₂ + M * σ ^ 2) * 2 ^ p * M / (m * θ₁)`. -/
theorem thm_sgd_1_time_dependent_lt_one {m M p : ℝ} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hm : 0 < m) (hmM : m ≤ M) (hp0 : 0 < p) (hp1 : p < 1)
    (hη_band : ∀ k : ℕ, m / ((k : ℝ) + 1) ^ p ≤ η k ∧ η k ≤ M / ((k : ℝ) + 1) ^ p)
    (hη_le : ∀ k : ℕ, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) (T : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-(θ₁ * m / (1 - p)) * (((T : ℝ) + 1) ^ (1 - p) - 1)) *
        (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
      (2 * θ₂ + M * σ ^ 2) * (2 : ℝ) ^ p * M / (m * θ₁) := by
  have hθ₁ := hdiss.pos_θ₁; have hθ₂ := hdiss.nonneg_θ₂
  have hM0 : 0 ≤ M := hm.le.trans hmM
  have hC0 : 0 ≤ 2 * θ₂ + M * σ ^ 2 := by positivity
  have hη_nonneg : ∀ k : ℕ, 0 ≤ η k := fun k ↦ le_trans (by positivity) (hη_band k).1
  have h1 := thm_sgd_1 hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2 hη_nonneg hη_le T
  have hE₀ : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  by_cases hsub : Subsingleton E
  · have hzero : ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ = 0 := by
      simp [Subsingleton.elim (sgdIterate x₀ g η T _) xStar]
    rw [hzero]; positivity
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hfac_nonneg : ∀ k : ℕ, 0 ≤ 1 - η k * θ₁ := by
    intro k
    have hθ₁L : θ₁ ≤ L := Optimization.IsRDissipative.le_lipschitz_const (exists_ne 0) hsmooth hdiss
    have hρ : 0 ≤ ρ := horacle.nonneg_ρ
    have hmul := mul_le_mul_of_nonneg_right (hη_le k) hθ₁.le
    have hle1 : θ₁ / ((1 + ρ) * L ^ 2) * θ₁ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      have hsq : θ₁ ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hθ₁L
      nlinarith [sq_nonneg L]
    linarith
  have hprod_le_exp : ∀ N : ℕ, ∏ k ∈ Finset.range N, (1 - η k * θ₁) ≤
      Real.exp (-θ₁ * ∑ k ∈ Finset.range N, η k) := fun N ↦ by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_add, Real.exp_add]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (-θ₁ * η n)])
        (hfac_nonneg n) (Real.exp_pos _).le
  have hfirst : (∏ k ∈ Finset.range T, (1 - η k * θ₁)) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) ≤
      Real.exp (-(θ₁ * m / (1 - p)) * (((T : ℝ) + 1) ^ (1 - p) - 1)) *
        (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) := by
    refine mul_le_mul_of_nonneg_right ((hprod_le_exp T).trans (Real.exp_le_exp.mpr ?_)) hE₀
    have hsum_full := sum_rpow_neg_ge hp0 hp1 0 T (Nat.zero_le T)
    rw [Finset.range_eq_Ico]; simp only [Nat.cast_zero, zero_add, Real.one_rpow] at hsum_full
    have hsum_ge : m * ∑ k ∈ Finset.Ico 0 T, ((k : ℝ) + 1) ^ (-p) ≤ ∑ k ∈ Finset.Ico 0 T, η k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hb := (hη_band k).1; rwa [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    have h2 := (mul_le_mul_of_nonneg_left hsum_full hm.le).trans hsum_ge
    nlinarith [show -(θ₁ * m / (1 - p)) * (((T : ℝ) + 1) ^ (1 - p) - 1) =
      -θ₁ * (m * ((((T : ℝ) + 1) ^ (1 - p) - 1) / (1 - p))) by ring]
  have hsecond : ∑ k ∈ Finset.range T,
      (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) ≤
      (2 * θ₂ + M * σ ^ 2) * (2 : ℝ) ^ p * M / (m * θ₁) := by
    have hterm : ∀ k ∈ Finset.range T,
        (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) ≤
          ((2 * θ₂ + M * σ ^ 2) / θ₁) *
            ((η k * θ₁) * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁)) := by
      intro k _
      have h1le : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hηk_le_M : η k ≤ M :=
        (hη_band k).2.trans (div_le_self hM0 (Real.one_le_rpow h1le hp0.le))
      have hprod_nn : 0 ≤ ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) :=
        Finset.prod_nonneg fun s _ ↦ hfac_nonneg s
      have hcoeff : (2 * θ₂ + η k * σ ^ 2) * η k ≤ ((2 * θ₂ + M * σ ^ 2) / θ₁) * (η k * θ₁) := by
        rw [show ((2 * θ₂ + M * σ ^ 2) / θ₁) * (η k * θ₁) = (2 * θ₂ + M * σ ^ 2) * η k by
          field_simp]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg σ]) (hη_nonneg k)
      calc (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁)
          ≤ (((2 * θ₂ + M * σ ^ 2) / θ₁) * (η k * θ₁)) *
              ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) :=
            mul_le_mul_of_nonneg_right hcoeff hprod_nn
        _ = ((2 * θ₂ + M * σ ^ 2) / θ₁) *
              ((η k * θ₁) * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁)) := by ring
    have htele := sum_mul_prod_one_sub (fun k ↦ η k * θ₁) T
    have hprod_all_nn : 0 ≤ ∏ s ∈ Finset.range T, (1 - η s * θ₁) :=
      Finset.prod_nonneg fun s _ ↦ hfac_nonneg s
    have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
    have hMm_ge : (1 : ℝ) ≤ (2 : ℝ) ^ p * M / m := by
      rw [one_le_div hm]; nlinarith
    calc ∑ k ∈ Finset.range T,
          (2 * θ₂ + η k * σ ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁)
        ≤ ∑ k ∈ Finset.range T, ((2 * θ₂ + M * σ ^ 2) / θ₁) *
            ((η k * θ₁) * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁)) :=
          Finset.sum_le_sum hterm
      _ = ((2 * θ₂ + M * σ ^ 2) / θ₁) *
            ∑ k ∈ Finset.range T, (η k * θ₁) * ∏ s ∈ Finset.Ico (k + 1) T, (1 - η s * θ₁) := by
          rw [← Finset.mul_sum]
      _ = ((2 * θ₂ + M * σ ^ 2) / θ₁) * (1 - ∏ s ∈ Finset.range T, (1 - η s * θ₁)) := by
          rw [htele]
      _ ≤ (2 * θ₂ + M * σ ^ 2) / θ₁ := by
          have : 1 - ∏ s ∈ Finset.range T, (1 - η s * θ₁) ≤ 1 := by linarith
          nlinarith [div_nonneg hC0 hθ₁.le]
      _ ≤ ((2 * θ₂ + M * σ ^ 2) / θ₁) * ((2 : ℝ) ^ p * M / m) := by
          exact le_mul_of_one_le_right (div_nonneg hC0 hθ₁.le) hMm_ge
      _ = (2 * θ₂ + M * σ ^ 2) * (2 : ℝ) ^ p * M / (m * θ₁) := by ring
  linarith

/-- Polynomial bandwidth step-size bound (`main_extension.tex:1931, 1961`) for `p = 1`
with repaired `2 * θ₂`. -/
theorem thm_sgd_1_time_dependent_eq_one {m M : ℝ} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hm : 0 < m) (hmM : m ≤ M)
    (hη_band : ∀ k : ℕ, m / ((k : ℝ) + 1) ≤ η k ∧ η k ≤ M / ((k : ℝ) + 1))
    (hη_le : ∀ k : ℕ, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) (T : ℕ) :
    ∫ ω, ‖sgdIterate x₀ g η T ω - xStar‖ ^ 2 ∂μ ≤
      ((T : ℝ) + 1) ^ (-θ₁ * m) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        2 * (2 * θ₂ + M * σ ^ 2) * M / (m * θ₁) := by
  have hθ₁ := hdiss.pos_θ₁; have hθ₂ := hdiss.nonneg_θ₂
  have hM0 : 0 ≤ M := hm.le.trans hmM
  have hC0 : 0 ≤ 2 * θ₂ + M * σ ^ 2 := by positivity
  have hη_nonneg : ∀ k : ℕ, 0 ≤ η k := fun k ↦ le_trans (by positivity) (hη_band k).1
  have hexp := thm_sgd_1_exp hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2 hη_nonneg hη_le T
  have hE₀ : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hfirst : Real.exp (-θ₁ * ∑ k ∈ Finset.range T, η k) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) ≤
      ((T : ℝ) + 1) ^ (-θ₁ * m) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) := by
    refine mul_le_mul_of_nonneg_right ?_ hE₀
    have hlog := sum_inv_ge_log 0 T (Nat.zero_le T)
    rw [Finset.range_eq_Ico]; simp only [Nat.cast_zero, zero_add, div_one] at hlog
    have h1 : m * ∑ k ∈ Finset.Ico 0 T, (1 / ((k : ℝ) + 1)) ≤ ∑ k ∈ Finset.Ico 0 T, η k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ by rw [mul_one_div]; exact (hη_band k).1
    have h2 := (mul_le_mul_of_nonneg_left hlog hm.le).trans h1
    calc Real.exp (-θ₁ * ∑ k ∈ Finset.Ico 0 T, η k)
        ≤ Real.exp (Real.log ((T : ℝ) + 1) * (-θ₁ * m)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = ((T : ℝ) + 1) ^ (-θ₁ * m) := (Real.rpow_def_of_pos hT_pos _).symm
  let α : ℝ := θ₁ * m
  have hα_pos : 0 < α := mul_pos hθ₁ hm
  have hα_le1 : α ≤ 1 := by
    have hθ₁_le_L : θ₁ ≤ L := hdiss.le_lipschitz_const (exists_ne (0 : E)) hsmooth
    have hm_le0 : m ≤ η 0 := by simpa using (hη_band 0).1
    have hm_le : m ≤ θ₁ / ((1 + ρ) * L ^ 2) := hm_le0.trans (hη_le 0)
    have h1ρ : 1 ≤ 1 + ρ := by linarith [horacle.nonneg_ρ]
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have h2 : θ₁ ^ 2 / ((1 + ρ) * L ^ 2) ≤ 1 := by
      rw [div_le_one (mul_pos (by linarith) hL2)]; nlinarith
    calc α = θ₁ * m := rfl
      _ ≤ θ₁ * (θ₁ / ((1 + ρ) * L ^ 2)) := mul_le_mul_of_nonneg_left hm_le hθ₁.le
      _ = θ₁ ^ 2 / ((1 + ρ) * L ^ 2) := by ring
      _ ≤ 1 := h2
  have hsum_α : ∑ k ∈ Finset.range T, ((k : ℝ) + 2) ^ (α - 1) ≤ ((T : ℝ) + 1) ^ α / α := by
    by_cases hα1 : α = 1
    · simp only [hα1, sub_self, Real.rpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Real.rpow_one, div_one]; exact le_add_of_nonneg_right zero_le_one
    · have hα_lt1 : α < 1 := lt_of_le_of_ne hα_le1 hα1
      calc ∑ k ∈ Finset.range T, ((k : ℝ) + 2) ^ (α - 1)
          ≤ ∑ k ∈ Finset.range T,
              ((((k + 1 : ℕ) : ℝ) + 1) ^ α / α - ((k : ℝ) + 1) ^ α / α) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hge := rpow_sub_rpow_ge_of_mem_Ioo hα_pos hα_lt1
                (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < (k : ℝ) + 1)
                (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
              rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, mul_one] at hge
              push_cast; rw [show (k : ℝ) + 1 + 1 =
                (k : ℝ) + 2 by ring, ← sub_div, le_div_iff₀ hα_pos]
              linarith
        _ = ((T : ℝ) + 1) ^ α / α - ((0 : ℕ) + 1 : ℝ) ^ α / α :=
            Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ α / α) T
        _ ≤ ((T : ℝ) + 1) ^ α / α := by
            linarith [show 0 ≤ ((0 : ℕ) + 1 : ℝ) ^ α / α by positivity]
  have hsecond : ∑ k ∈ Finset.range T,
      (2 * θ₂ + η k * σ ^ 2) * η k * Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s) ≤
      2 * (2 * θ₂ + M * σ ^ 2) * M / (m * θ₁) := by
    have hterm : ∀ k ∈ Finset.range T,
        (2 * θ₂ + η k * σ ^ 2) * η k * Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s) ≤
          2 * (2 * θ₂ + M * σ ^ 2) * M * ((T : ℝ) + 1) ^ (-α) * ((k : ℝ) + 2) ^ (α - 1) := by
      intro k hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      have hηk_le_M : η k ≤ M := (hη_band k).2.trans (div_le_self hM0
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      have hexp_tail : Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s) ≤
          ((T : ℝ) + 1) ^ (-α) * ((k : ℝ) + 2) ^ α := by
        have hlog := sum_inv_ge_log (k + 1) T (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
        push_cast at hlog; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hlog
        have h1 : m * ∑ s ∈ Finset.Ico (k + 1) T, (1 / ((s : ℝ) + 1)) ≤
            ∑ s ∈ Finset.Ico (k + 1) T, η s := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [mul_one_div]; exact (hη_band s).1
        have hsum_ge := (mul_le_mul_of_nonneg_left hlog hm.le).trans h1
        rw [Real.log_div hT_pos.ne' hk2_pos.ne'] at hsum_ge
        calc Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s)
            ≤ Real.exp (Real.log ((T : ℝ) + 1) * (-α) + Real.log ((k : ℝ) + 2) * α) :=
              Real.exp_le_exp.mpr (by simp only [α]; nlinarith)
          _ = ((T : ℝ) + 1) ^ (-α) * ((k : ℝ) + 2) ^ α := by
              rw [Real.exp_add, ← Real.rpow_def_of_pos hT_pos, ← Real.rpow_def_of_pos hk2_pos]
      have hratio : 1 / ((k : ℝ) + 1) ≤ 2 * (1 / ((k : ℝ) + 2)) := by
        rw [one_div, mul_one_div, le_div_iff₀ hk2_pos, inv_mul_le_iff₀ hk1_pos]; linarith
      calc (2 * θ₂ + η k * σ ^ 2) * η k * Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s)
          ≤ (2 * θ₂ + M * σ ^ 2) * (M / ((k : ℝ) + 1)) *
              (((T : ℝ) + 1) ^ (-α) * ((k : ℝ) + 2) ^ α) := by
            refine mul_le_mul ?_ hexp_tail (Real.exp_pos _).le (by positivity)
            exact mul_le_mul (by nlinarith [sq_nonneg σ]) (hη_band k).2 (hη_nonneg k) hC0
        _ = (2 * θ₂ + M * σ ^ 2) * M * ((T : ℝ) + 1) ^ (-α) *
              ((1 / ((k : ℝ) + 1)) * ((k : ℝ) + 2) ^ α) := by ring
        _ ≤ (2 * θ₂ + M * σ ^ 2) * M * ((T : ℝ) + 1) ^ (-α) *
              ((2 * (1 / ((k : ℝ) + 2))) * ((k : ℝ) + 2) ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hk2_pos.le _)) (by positivity)
        _ = 2 * (2 * θ₂ + M * σ ^ 2) * M * ((T : ℝ) + 1) ^ (-α) * ((k : ℝ) + 2) ^ (α - 1) := by
            rw [Real.rpow_sub hk2_pos, Real.rpow_one, one_div, div_eq_mul_inv]; ring
    calc ∑ k ∈ Finset.range T,
          (2 * θ₂ + η k * σ ^ 2) * η k * Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) T, η s)
        ≤ 2 * (2 * θ₂ + M * σ ^ 2) * M * ((T : ℝ) + 1) ^ (-α) *
            ∑ k ∈ Finset.range T, ((k : ℝ) + 2) ^ (α - 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 2 * (2 * θ₂ + M * σ ^ 2) * M * ((T : ℝ) + 1) ^ (-α) * (((T : ℝ) + 1) ^ α / α) :=
          mul_le_mul_of_nonneg_left hsum_α (by positivity)
      _ = 2 * (2 * θ₂ + M * σ ^ 2) * M / (m * θ₁) *
            (((T : ℝ) + 1) ^ (-α) * ((T : ℝ) + 1) ^ α) := by simp only [α]; field_simp
      _ = 2 * (2 * θ₂ + M * σ ^ 2) * M / (m * θ₁) := by
          rw [← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  linarith

/-- Polynomial step-size specialization (`η k = polyStep η₁ p k = η₁ / (k + 1) ^ p`,
`main_extension.tex:1937`) for both `p ∈ (0, 1)` and `p = 1` with repaired `2 * θ₂`. -/
theorem thm_sgd_1_time_dependent {η₁ : ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (hη₁ : 0 < η₁) (hη₁_le : η₁ ≤ θ₁ / ((1 + ρ) * L ^ 2)) :
    (∀ p : ℝ, 0 < p → p < 1 →
      IsStochasticOracle gradf (sgdIterate x₀ g (polyStep η₁ p)) g ℱ μ ρ σ →
      StronglyMeasurable[ℱ 0] x₀ → MemLp x₀ 2 μ →
      ∀ T : ℕ,
        ∫ ω, ‖sgdIterate x₀ g (polyStep η₁ p) T ω - xStar‖ ^ 2 ∂μ ≤
          Real.exp (-(θ₁ * η₁ / (1 - p)) * (((T : ℝ) + 1) ^ (1 - p) - 1)) *
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
          (2 * θ₂ + η₁ * σ ^ 2) * (2 : ℝ) ^ p / θ₁) ∧
    (IsStochasticOracle gradf (sgdIterate x₀ g (polyStep η₁ 1)) g ℱ μ ρ σ →
      StronglyMeasurable[ℱ 0] x₀ → MemLp x₀ 2 μ →
      ∀ T : ℕ,
        ∫ ω, ‖sgdIterate x₀ g (polyStep η₁ 1) T ω - xStar‖ ^ 2 ∂μ ≤
          ((T : ℝ) + 1) ^ (-θ₁ * η₁) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
            2 * (2 * θ₂ + η₁ * σ ^ 2) / θ₁) := by
  refine ⟨fun p hp0 hp1 horacle hx₀_meas hx₀_L2 T ↦ ?_, fun horacle hx₀_meas hx₀_L2 T ↦ ?_⟩
  · have hη_le : ∀ k : ℕ, polyStep η₁ p k ≤ θ₁ / ((1 + ρ) * L ^ 2) := fun k ↦ by
      simp only [polyStep_apply]
      exact (div_le_self hη₁.le (Real.one_le_rpow
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp0.le)).trans hη₁_le
    have h := thm_sgd_1_time_dependent_lt_one hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2
      hη₁ le_rfl hp0 hp1 (fun _ ↦ ⟨le_rfl, le_rfl⟩) hη_le T
    have hsimp : (2 * θ₂ + η₁ * σ ^ 2) * (2 : ℝ) ^ p * η₁ / (η₁ * θ₁) =
        (2 * θ₂ + η₁ * σ ^ 2) * (2 : ℝ) ^ p / θ₁ := by
      field_simp
    rwa [hsimp] at h
  · have hη_band : ∀ k : ℕ, η₁ / ((k : ℝ) + 1) ≤ polyStep η₁ 1 k ∧
        polyStep η₁ 1 k ≤ η₁ / ((k : ℝ) + 1) := fun k ↦ by
      rw [polyStep_apply, Real.rpow_one]; exact ⟨le_rfl, le_rfl⟩
    have hη_le : ∀ k : ℕ, polyStep η₁ 1 k ≤ θ₁ / ((1 + ρ) * L ^ 2) := fun k ↦ by
      rw [polyStep_apply, Real.rpow_one]
      exact (div_le_self hη₁.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hη₁_le
    have h := thm_sgd_1_time_dependent_eq_one hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2
      hη₁ le_rfl hη_band hη_le T
    have hsimp : 2 * (2 * θ₂ + η₁ * σ ^ 2) * η₁ / (η₁ * θ₁) = 2 * (2 * θ₂ + η₁ * σ ^ 2) / θ₁ := by
      field_simp
    rwa [hsimp] at h

private lemma sum_range_mul (f : ℕ → ℝ) (N S : ℕ) :
    ∑ j ∈ Finset.range (N * S), f j =
      ∑ t ∈ Finset.range N, ∑ i ∈ Finset.range S, f (t * S + i) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma div_one_sub_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / (1 - Real.exp (-a * x)) ≤ 1 / (1 - Real.exp (-a)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp
  let h : ℝ → ℝ := fun t ↦ t / (1 - Real.exp (-a * t))
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt h ((1 - (1 + a * t) * Real.exp (-a * t)) / (1 - Real.exp (-a * t)) ^ 2) t := by
    intro t ht
    have hden_pos : 0 < 1 - Real.exp (-a * t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-a * s)) (a * Real.exp (-a * t)) t :=
      ((((hasDerivAt_id t).const_mul (-a)).exp).const_sub 1).congr_deriv
        (by simp only [id_eq]; ring)
    exact ((hasDerivAt_id t).div h1 hden_pos.ne').congr_deriv (by simp only [id_eq]; ring)
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h _ hxlt
    (fun t ht ↦ (hderiv t (hx0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (hx0.trans ht.1))
  have hnum_nonneg : 0 ≤ 1 - (1 + a * c) * Real.exp (-a * c) := by
    have h1 := Real.add_one_le_exp (a * c)
    have h2 : (1 + a * c) * Real.exp (-a * c) ≤ Real.exp (a * c) * Real.exp (-a * c) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, show a * c + -a * c = 0 by ring, Real.exp_zero] at h2
    linarith
  have hslope_nonneg : 0 ≤ (h 1 - h x) / (1 - x) := by
    rw [← hslope]; exact div_nonneg hnum_nonneg (sq_nonneg _)
  have hsub : 0 ≤ h 1 - h x :=
    (div_nonneg_iff.mp hslope_nonneg).elim And.left fun h2 ↦ absurd h2.2 (by linarith)
  simpa [h] using sub_nonneg.mp hsub

private lemma geom_sum_exp_neg_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-(u * (k : ℝ))) ≤ 1 / (1 - Real.exp (-u)) := by
  have hlt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hsum : ∑ k ∈ Finset.range n, Real.exp (-(u * (k : ℝ))) =
      ∑ k ∈ Finset.range n, (Real.exp (-u)) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsum, geom_sum_eq (ne_of_lt hlt1), show ((Real.exp (-u)) ^ n - 1) / (Real.exp (-u) - 1) =
    (1 - (Real.exp (-u)) ^ n) / (1 - Real.exp (-u)) by
    have hne1 : 1 - Real.exp (-u) ≠ 0 := (sub_pos.mpr hlt1).ne'
    have hne2 : Real.exp (-u) - 1 ≠ 0 := sub_ne_zero.mpr hlt1.ne
    field_simp; ring]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (Real.exp_pos _).le n))
    (sub_pos.mpr hlt1).le

/-- Exponential stage-wise bandwidth step-size bound (`main_extension.tex:1966, 2010–2033`)
with repaired `2 * θ₂`. -/
theorem thm_sgd_1_exp_bandwidth {m M α : ℝ} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ 0)
    (horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    {S N : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N) (hα : 1 < α) (hm : 0 < m) (hmM : m ≤ M)
    (hη_band : ∀ t < N, ∀ i < S, m / α ^ t ≤ η (t * S + i) ∧ η (t * S + i) ≤ M / α ^ t)
    (hη_le : ∀ k : ℕ, η k ≤ θ₁ / ((1 + ρ) * L ^ 2)) :
    ∫ ω, ‖sgdIterate x₀ g η (N * S) ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-θ₁ * m * S) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        (2 * θ₂ + M * σ ^ 2) * M /
          ((1 - Real.exp (-m * θ₁)) *
            (1 - Real.exp (-m * θ₁ * S * α ^ (-(N : ℝ) + 1)))) := by
  have hθ₁ := hdiss.pos_θ₁; have hθ₂ := hdiss.nonneg_θ₂
  have hα0 : 0 < α := by linarith
  have hM0 : 0 ≤ M := hm.le.trans hmM
  have hC0 : 0 ≤ 2 * θ₂ + M * σ ^ 2 := by positivity
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hη_nn : ∀ k < N * S, 0 ≤ η k := fun k hk ↦ by
    have hbd := (hη_band (k / S) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (k % S)
      (Nat.mod_lt k hS)).1
    rw [Nat.div_add_mod' k S] at hbd; exact le_trans (by positivity) hbd
  have hexp := thm_sgd_1_exp_of_lt hL hsmooth hstat hdiss horacle hx₀_meas hx₀_L2 hη_nn
    (fun k _ ↦ hη_le k)
  have hE₀ : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hfirst : Real.exp (-θ₁ * ∑ k ∈ Finset.range (N * S), η k) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) ≤
      Real.exp (-θ₁ * m * S) * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hE₀
    have hfull : m * S ≤ ∑ k ∈ Finset.range (N * S), η k := by
      rw [sum_range_mul]
      have hge0 := Finset.single_le_sum (f := fun t ↦ ∑ i ∈ Finset.range S, η (t * S + i))
        (fun t ht ↦ Finset.sum_nonneg fun i hi ↦
          le_trans (by positivity)
            (hη_band t (Finset.mem_range.mp ht) i (Finset.mem_range.mp hi)).1)
        (Finset.mem_range.mpr hN)
      have hstage0 : m * S ≤ ∑ i ∈ Finset.range S, η (0 * S + i) :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] :
          m * S = ∑ _i ∈ Finset.range S, m).trans_le (Finset.sum_le_sum fun i hi ↦ by
            simpa using (hη_band 0 hN i (Finset.mem_range.mp hi)).1)
      exact hstage0.trans hge0
    nlinarith
  let u : ℝ := m * θ₁ * S / α ^ (N - 1)
  have hu_pos : 0 < u := by positivity
  have hu_eq : -m * θ₁ * S * α ^ (-(N : ℝ) + 1) = -u := by
    rw [show α ^ (-(N : ℝ) + 1) = (α ^ (N - 1))⁻¹ by
      rw [show -(N : ℝ) + 1 = -((N - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hN]; push_cast; ring,
        Real.rpow_neg hα0.le, Real.rpow_natCast]]
    simp only [u, div_eq_mul_inv]; ring
  have hden1 : 0 < 1 - Real.exp (-m * θ₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hden2 : 0 < 1 - Real.exp (-u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos))
  have hsecond : ∑ k ∈ Finset.range (N * S),
      (2 * θ₂ + η k * σ ^ 2) * η k * Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (k + 1) (N * S), η s) ≤
      (2 * θ₂ + M * σ ^ 2) * M / ((1 - Real.exp (-m * θ₁)) * (1 - Real.exp (-u))) := by
    rw [sum_range_mul]
    have hstage : ∀ t ∈ Finset.range N,
        ∑ i ∈ Finset.range S, (2 * θ₂ + η (t * S + i) * σ ^ 2) * η (t * S + i) *
          Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s) ≤
        (2 * θ₂ + M * σ ^ 2) * M / (1 - Real.exp (-m * θ₁)) *
          Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) := by
      intro t ht
      have htN : t < N := Finset.mem_range.mp ht
      have hαt1 : 1 ≤ α ^ t := one_le_pow₀ hα.le
      have hterm : ∀ i ∈ Finset.range S,
          (2 * θ₂ + η (t * S + i) * σ ^ 2) * η (t * S + i) *
            Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s) ≤
          (2 * θ₂ + M * σ ^ 2) * M * (1 / α ^ t) * Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
            Real.exp (-(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ))) := by
        intro i hi
        have hiS : i < S := Finset.mem_range.mp hi
        have hbd := hη_band t htN i hiS
        have hη_le_M : η (t * S + i) ≤ M := hbd.2.trans (div_le_self hM0 hαt1)
        have htail : ((S - 1 - i : ℕ) : ℝ) * (m / α ^ t) +
            ((N - 1 - t : ℕ) : ℝ) * (m * S / α ^ (N - 1)) ≤
            ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s := by
          rw [← Finset.sum_Ico_consecutive η (by rw [Nat.succ_mul]; omega)
            (Nat.mul_le_mul_right S htN)]
          refine add_le_add ?_ ?_
          · calc ((S - 1 - i : ℕ) : ℝ) * (m / α ^ t)
                = ∑ _s ∈ Finset.Ico (t * S + i + 1) ((t + 1) * S), (m / α ^ t) := by
                  rw [Finset.sum_const, Nat.card_Ico,
                    nsmul_eq_mul]; congr 2; rw [Nat.succ_mul]; omega
              _ ≤ ∑ s ∈ Finset.Ico (t * S + i + 1) ((t + 1) * S), η s :=
                  Finset.sum_le_sum fun s hs ↦ by
                    have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
                    have hr : s - t * S < S := by rw [Nat.succ_mul] at hs2; omega
                    simpa [show t * S + (s - t * S) = s by omega] using
                      (hη_band t htN (s - t * S) hr).1
          · calc ((N - 1 - t : ℕ) : ℝ) * (m * S / α ^ (N - 1))
                = ∑ _s ∈ Finset.Ico ((t + 1) * S) (N * S), (m / α ^ (N - 1)) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                    show N * S - (t + 1) * S = (N - 1 - t) * S by
                      rw [← Nat.sub_mul]; congr 1; omega, Nat.cast_mul]; ring
              _ ≤ ∑ s ∈ Finset.Ico ((t + 1) * S) (N * S), η s :=
                  Finset.sum_le_sum fun s hs ↦ by
                    have hs2 : s < N * S := (Finset.mem_Ico.mp hs).2
                    have hq : s / S < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                    have h1 := div_le_div_of_nonneg_left hm.le (by positivity : 0 < α ^ (s / S))
                      (pow_le_pow_right₀ hα.le (by omega : s / S ≤ N - 1))
                    have h2 := (hη_band (s / S) hq (s % S) (Nat.mod_lt s hS)).1
                    rw [Nat.div_add_mod' s S] at h2; exact h1.trans h2
        have hexp_tail : Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s) ≤
            Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
              Real.exp (-(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ))) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonpos_left htail (neg_nonpos.mpr hθ₁.le)
          linarith [show -θ₁ * (((S - 1 - i : ℕ) : ℝ) * (m / α ^ t) +
            ((N - 1 - t : ℕ) : ℝ) * (m * S / α ^ (N - 1))) =
            -(u * ((N - 1 - t : ℕ) : ℝ)) + -(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ)) by
            simp only [u]; ring]
        calc (2 * θ₂ + η (t * S + i) * σ ^ 2) * η (t * S + i) *
              Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s)
            ≤ (2 * θ₂ + M * σ ^ 2) * (M / α ^ t) *
                (Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
                  Real.exp (-(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ)))) := by
              refine mul_le_mul ?_ hexp_tail (Real.exp_pos _).le (by positivity)
              exact mul_le_mul (by nlinarith [sq_nonneg σ]) hbd.2
                (le_trans (by positivity) hbd.1) hC0
          _ = (2 * θ₂ + M * σ ^ 2) * M * (1 / α ^ t) * Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
                Real.exp (-(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ))) := by ring
      have hgeom_i : ∑ i ∈ Finset.range S, Real.exp (-(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ))) ≤
          1 / (1 - Real.exp (-(m * θ₁ / α ^ t))) := by
        rw [Finset.sum_range_reflect (fun j : ℕ ↦ Real.exp (-(m * θ₁ / α ^ t * (j : ℝ)))) S]
        exact geom_sum_exp_neg_le (by positivity) S
      have hmono := div_one_sub_exp_neg_le (mul_pos hm hθ₁) (by positivity : (0 : ℝ) < 1 / α ^ t)
        (div_le_one_of_le₀ hαt1 (by positivity))
      rw [show -(m * θ₁) * (1 / α ^ t) = -(m * θ₁ / α ^ t) by ring,
        show -(m * θ₁) = -m * θ₁ by ring] at hmono
      calc ∑ i ∈ Finset.range S, (2 * θ₂ + η (t * S + i) * σ ^ 2) * η (t * S + i) *
            Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s)
          ≤ (2 * θ₂ + M * σ ^ 2) * M * (1 / α ^ t) * Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
              ∑ i ∈ Finset.range S, Real.exp (-(m * θ₁ / α ^ t * ((S - 1 - i : ℕ) : ℝ))) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (2 * θ₂ + M * σ ^ 2) * M * (1 / α ^ t) * Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
              (1 / (1 - Real.exp (-(m * θ₁ / α ^ t)))) :=
            mul_le_mul_of_nonneg_left hgeom_i (by positivity)
        _ = (2 * θ₂ + M * σ ^ 2) * M * Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
              ((1 / α ^ t) / (1 - Real.exp (-(m * θ₁ / α ^ t)))) := by ring
        _ ≤ (2 * θ₂ + M * σ ^ 2) * M * Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) *
              (1 / (1 - Real.exp (-m * θ₁))) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (2 * θ₂ + M * σ ^ 2) * M / (1 - Real.exp (-m * θ₁)) *
              Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) := by ring
    have hgeom_t : ∑ t ∈ Finset.range N, Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) ≤
        1 / (1 - Real.exp (-u)) := by
      rw [Finset.sum_range_reflect (fun j : ℕ ↦ Real.exp (-(u * (j : ℝ)))) N]
      exact geom_sum_exp_neg_le hu_pos N
    calc ∑ t ∈ Finset.range N, ∑ i ∈ Finset.range S,
          (2 * θ₂ + η (t * S + i) * σ ^ 2) * η (t * S + i) *
            Real.exp (-θ₁ * ∑ s ∈ Finset.Ico (t * S + i + 1) (N * S), η s)
        ≤ (2 * θ₂ + M * σ ^ 2) * M / (1 - Real.exp (-m * θ₁)) *
            ∑ t ∈ Finset.range N, Real.exp (-(u * ((N - 1 - t : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstage
      _ ≤ (2 * θ₂ + M * σ ^ 2) * M / (1 - Real.exp (-m * θ₁)) * (1 / (1 - Real.exp (-u))) :=
          mul_le_mul_of_nonneg_left hgeom_t (by positivity)
      _ = (2 * θ₂ + M * σ ^ 2) * M / ((1 - Real.exp (-m * θ₁)) * (1 - Real.exp (-u))) := by
          rw [div_mul_div_comm, mul_one]
  rw [hu_eq]; linarith

end AppendixEMain

/-- Erratum counterexample refuting the literal `θ₂` formula in `thm:sgd:1`
(`main_extension.tex:1887`): for `f(x) = x ^ 2 / 20 + x ^ 2 / (1 + x ^ 4)` (which has strict global
minimizer `xStar = 0` with `f 0 = 0 ≤ f x` and `gradf 0 = 0`), `L = 9`, `θ₁ = 1 / 10`,
`θ₂ = 1 / 2`, `R = 0`, `ρ = 0`, `σ = 0`, `x₀ = 3 / 2`, `η = 1 / 1000`, and `T = 1`, every standing
and local hypothesis holds while `∫ ω, ‖sgdIterate x₀ g η 1 ω - 0‖ ^ 2 ∂(Measure.dirac ())`
strictly exceeds the literal `(1 - η * θ₁) * x₀ ^ 2 + θ₂ * η` bound. -/
theorem erratum_thm_sgd_1_factor_two_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 20 + x ^ 2 / (1 + x ^ 4)
    let gradf : ℝ → ℝ := fun x ↦ x / 10 + 2 * x * (1 - x ^ 4) / (1 + x ^ 4) ^ 2
    let xSeq : ℕ → ℝ := Nat.rec (3 / 2) (fun _ prev ↦ prev - (1 / 1000) * gradf prev)
    let x₀ : Unit → ℝ := fun _ ↦ 3 / 2
    let η : ℕ → ℝ := fun _ ↦ 1 / 1000
    let g : ℕ → Unit → ℝ := fun n _ ↦ gradf (xSeq n)
    let μ : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥
    IsLSmooth 9 f gradf ∧
      gradf 0 = 0 ∧
      (∀ x : ℝ, f 0 ≤ f x) ∧
      IsRDissipative gradf 0 (1 / 10) (1 / 2) 0 ∧
      IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 0 ∧
      StronglyMeasurable[ℱ 0] x₀ ∧
      MemLp x₀ 2 μ ∧
      (∀ k, 0 ≤ η k ∧ η k ≤ (1 / 10) / ((1 + 0) * (9 : ℝ) ^ 2)) ∧
      ((∏ k ∈ Finset.range 1, (1 - η k * (1 / 10))) * (∫ ω, ‖x₀ ω - 0‖ ^ 2 ∂μ) +
        ∑ k ∈ Finset.range 1,
          ((1 / 2 : ℝ) + η k * 0 ^ 2) * η k * ∏ s ∈ Finset.Ico (k + 1) 1, (1 - η s * (1 / 10))) <
        ∫ ω, ‖sgdIterate x₀ g η 1 ω - 0‖ ^ 2 ∂μ := by
  intro f gradf xSeq x₀ η g μ ℱ
  have hiter_eq : ∀ n u, sgdIterate x₀ g η n u = xSeq n := by
    intro n u; induction n with
    | zero => rfl
    | succ k ih => simp only [sgdIterate_succ, ih, g, η, xSeq, smul_eq_mul]
  have hgrad_deriv : ∀ t : ℝ,
      HasDerivAt gradf (1 / 10 + 2 * (1 - 12 * t ^ 4 + 3 * (t ^ 4) ^ 2) / (1 + t ^ 4) ^ 3) t := by
    intro t
    have h1 := (hasDerivAt_id t).div_const (10 : ℝ)
    have hnum := ((hasDerivAt_id t).const_mul 2).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 4 t))
    have hden := ((hasDerivAt_pow 4 t).const_add 1).pow 2
    have h2 := hnum.div hden (by simp only [Pi.pow_apply]; positivity)
    refine (h1.add h2).congr_deriv ?_
    have hpos : (1 + t ^ 4 : ℝ) ≠ 0 := by positivity
    simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]; field_simp; ring
  have hsmooth : IsLSmooth 9 f gradf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := (hasDerivAt_pow 2 x).div_const (20 : ℝ)
      have hden := (hasDerivAt_pow 4 x).const_add 1
      have hf' : HasDerivAt f (gradf x) x := by
        refine (h1.add ((hasDerivAt_pow 2 x).div hden (by positivity))).congr_deriv ?_
        have hpos : (1 + x ^ 4 : ℝ) ≠ 0 := by positivity
        simp only [gradf]; field_simp; ring
      have heq : innerSL ℝ (gradf x) = ContinuousLinearMap.toSpanSingleton ℝ (gradf x) := by
        ext; simp [smul_eq_mul]
      rw [heq]; exact hf'.hasFDerivAt
    · have hlip_lt : ∀ a b : ℝ, a < b → |gradf b - gradf a| ≤ 9 * (b - a) := by
        intro a b hab
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gradf _ hab
          (fun t _ ↦ (hgrad_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hgrad_deriv t)
        have hdiff := ((eq_div_iff (sub_pos.mpr hab).ne').mp hslope).symm
        let v : ℝ := c ^ 4
        have hv : 0 ≤ v := by positivity
        have hcube : (1 + v) ^ 3 = 1 + 3 * v + 3 * v ^ 2 + v ^ 3 := by ring
        have hbd : |2 * (1 - 12 * v + 3 * v ^ 2) / (1 + v) ^ 3| ≤ 8 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + v) ^ 3),
            div_le_iff₀ (by positivity), abs_le, hcube]
          constructor <;> nlinarith [sq_nonneg v, pow_nonneg hv 3]
        have hbd2 : |1 / 10 + 2 * (1 - 12 * v + 3 * v ^ 2) / (1 + v) ^ 3| ≤ 9 := by
          have := abs_add_le (1 / 10 : ℝ) (2 * (1 - 12 * v + 3 * v ^ 2) / (1 + v) ^ 3)
          norm_num at this; linarith
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right hbd2 (sub_pos.mpr hab).le
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (gradf x), abs_sub_comm x,
          abs_of_pos (sub_pos.mpr hxy)]; exact hlip_lt x y hxy
      · simp
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hyx)]; exact hlip_lt y x hyx
  have hmin : ∀ x : ℝ, f 0 ≤ f x := fun x ↦ by
    simp only [f]; norm_num; positivity
  have hdiss : IsRDissipative gradf 0 (1 / 10) (1 / 2) 0 := by
    refine ⟨by norm_num, by norm_num, le_rfl, fun x _ ↦ ?_⟩
    simp only [gradf, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hden : (0 : ℝ) < (1 + x ^ 4) ^ 2 := by positivity
    have hpoly : 4 * x ^ 2 * (x ^ 4 - 1) ≤ (1 + x ^ 4) ^ 2 := by
      nlinarith [sq_nonneg (x ^ 4 - 2 * x ^ 2 - 1)]
    have hdiv : 2 * x ^ 2 * (x ^ 4 - 1) / (1 + x ^ 4) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num)]; linarith
    have hrew : (x / 10 + 2 * x * (1 - x ^ 4) / (1 + x ^ 4) ^ 2) * x =
        1 / 10 * x ^ 2 - 2 * x ^ 2 * (x ^ 4 - 1) / (1 + x ^ 4) ^ 2 := by ring
    rw [hrew]; linarith
  have horacle : IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 0 := by
    refine ⟨le_rfl, le_rfl, fun n ↦ stronglyMeasurable_const, fun n ↦ memLp_const _,
      fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · convert stronglyMeasurable_const (b := gradf (xSeq n)) using 1; ext u; simp [hiter_eq]
    · convert memLp_const (gradf (xSeq n)) (p := 2) (μ := μ) using 1; ext u; simp [hiter_eq]
    · rw [condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_const (integrable_const _)]
      exact Filter.Eventually.of_forall fun u ↦ by simp [g, hiter_eq]
    · have hzero : (fun ω : Unit ↦ ‖g n ω - gradf (sgdIterate x₀ g η n ω)‖ ^ 2) = fun _ ↦ 0 := by
        ext u; simp [g, hiter_eq]
      rw [hzero, condExp_const (ℱ.le n)]
      exact Filter.Eventually.of_forall fun u ↦ by norm_num
  refine ⟨hsmooth, by simp [gradf], hmin, hdiss, horacle, stronglyMeasurable_const, memLp_const _,
    fun _ ↦ by norm_num [η], ?_⟩
  simp only [μ, integral_dirac, sgdIterate_succ, hiter_eq, g, xSeq, x₀, η, gradf, sub_zero,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Finset.prod_range_succ, Finset.prod_empty, Finset.Ico_self]
  norm_num

end AppendixE

end Papers.arxiv_2201_10245
