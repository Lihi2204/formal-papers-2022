module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Nonlocal
   Superposed Solutions II: Coupled Nonlinear Equations", arXiv:2209.06976 (v1),
   https://arxiv.org/abs/2209.06976. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06976.Defs
public import Papers.arxiv_2209_06976.HyperbolicCalculus

import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Superposed Hyperbolic Kink and Pulse Solutions (Section 2.1)

This module formalizes Section 2.1 ("Superposed Hyperbolic kink and Pulse Solutions",
Superposed Solutions I–VII, Eqs. `(1.4)`–`(1.26)`) of Khare–Saxena (`arXiv:2209.06976v1`)
under standard Lean axioms. For each of the seven families, we prove:

1. satisfaction of `IsCoupledNonlocalNLS` via `isCoupledNonlocalNLS_of_real_parity`,
2. exact re-expression as a superposition of two kinks, a kink and an antikink, or two pulses
   (`B = sinh Δ ^ 2`), and
3. explicit real parameter non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2209_06976.hyperbolicSolutionI_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionI_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionI_exists`: Eqs. `(1.4)`–`(1.6)`.
* `Papers.arxiv_2209_06976.hyperbolicSolutionII_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionII_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionII_exists`: Eqs. `(1.7)`–`(1.9)`.
* `Papers.arxiv_2209_06976.hyperbolicSolutionIII_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionIII_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionIII_exists`: Eqs. `(1.10)`–`(1.12)`.
* `Papers.arxiv_2209_06976.hyperbolicSolutionIV_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionIV_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionIV_exists`: Eqs. `(1.13)`–`(1.15)`.
* `Papers.arxiv_2209_06976.hyperbolicSolutionV_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionV_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionV_exists`: Eqs. `(1.16)`–`(1.18)`.
* `Papers.arxiv_2209_06976.hyperbolicSolutionVI_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionVI_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionVI_exists`: Eqs. `(1.19)`–`(1.21)`.
* `Papers.arxiv_2209_06976.hyperbolicSolutionVII_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionVII_superposition`,
  `Papers.arxiv_2209_06976.hyperbolicSolutionVII_exists`: Eqs. `(1.22)`–`(1.26)`.

## Source correspondence

* `main.tex` (v1), Section 2.1, Eqs. `(1.1)`–`(1.26)`.

## Formalization Notes

* Eq. `(1.5)` prints `g₁₁ A² = -2 B (2B + 1) β²`; exact PDE consistency and Eq. `(1.6)`
  require `g₁₁ A² = -2 B (B + 1) β²`.
* Eq. `(1.12)` prints `v`'s amplitude as `√3 tanh(Δ) β / √(2 |g₂₁|)`; exact is
  `√(3 (2B + 1)) β / √(2 g₁₂ (B + 1))`.
* Eq. `(1.15)` prints `u`'s amplitude as `β / √(2 |g₁₁|)`; exact is
  `√(1 + 4B) β / √(2 (1 + B) |g₁₁|)`.
* Eq. `(1.23)` prints `g₁₂ D² = -[√(8 + (2B + 1)²) - (2B + 1)] (3 A β² / 2)` with a minus
  sign; exact PDE consistency requires `+[√(8 + (2B + 1)²) - (2B + 1)] (3 A β² / 2) > 0`.
* Eq. `(1.24)` omits a factor of `2` in the denominator of `u`'s superposition prefactor
  (`K₁ β / (2 sinh(2Δ) √(2 |g₁₁|))`), and Eq. `(1.26)` misplaces `cosh(2Δ)` inside the
  square root (`√(8 + cosh(2Δ)²) - cosh(2Δ)`).
-/

public section

namespace Papers.arxiv_2209_06976

open Real

/-! ### Private ODE reduction and hyperbolic superposition helpers -/

private lemma hypInvProfile_ode {B : ℝ} (hB : 0 < B) (β ω : ℝ) (nl : ℝ → ℝ) (x : ℝ)
    (hnl : nl x * (B + cosh (β * x) ^ 2) ^ 2 =
      (ω - 4 * β ^ 2) * cosh (β * x) ^ 4 +
        (2 * β ^ 2 * (2 * B + 3) + 2 * B * ω) * cosh (β * x) ^ 2 +
        (B ^ 2 * ω - 2 * B * β ^ 2)) :
    deriv (deriv (hypInvProfile B β)) x =
      ω * hypInvProfile B β x - nl x * hypInvProfile B β x := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [deriv_deriv_hypInvProfile hB β x, hypInvProfile_apply]
  field_simp [hD]
  linear_combination hnl

private lemma hypSinhProfile_ode {B : ℝ} (hB : 0 < B) (β ω : ℝ) (nl : ℝ → ℝ) (x : ℝ)
    (hnl : nl x * (B + cosh (β * x) ^ 2) ^ 2 =
      (ω - β ^ 2) * cosh (β * x) ^ 4 +
        (2 * B * ω + 6 * (B + 1) * β ^ 2) * cosh (β * x) ^ 2 +
        (B ^ 2 * ω - B * (B + 2) * β ^ 2)) :
    deriv (deriv (hypSinhProfile B β)) x =
      ω * hypSinhProfile B β x - nl x * hypSinhProfile B β x := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [deriv_deriv_hypSinhProfile hB β x, hypSinhProfile_apply]
  field_simp [hD]
  linear_combination sinh (β * x) * hnl

private lemma hypCoshProfile_ode {B : ℝ} (hB : 0 < B) (β ω : ℝ) (nl : ℝ → ℝ) (x : ℝ)
    (hnl : nl x * (B + cosh (β * x) ^ 2) ^ 2 =
      (ω - β ^ 2) * cosh (β * x) ^ 4 +
        (2 * B * ω + 2 * (3 * B + 1) * β ^ 2) * cosh (β * x) ^ 2 +
        (B ^ 2 * ω - B * (B + 6) * β ^ 2)) :
    deriv (deriv (hypCoshProfile B β)) x =
      ω * hypCoshProfile B β x - nl x * hypCoshProfile B β x := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [deriv_deriv_hypCoshProfile hB β x, hypCoshProfile_apply]
  field_simp [hD]
  linear_combination hnl

private lemma hypCoshSinhProfile_ode {B : ℝ} (hB : 0 < B) (β ω : ℝ) (nl : ℝ → ℝ) (x : ℝ)
    (hnl : nl x * (B + cosh (β * x) ^ 2) ^ 2 =
      ω * cosh (β * x) ^ 4 +
        (2 * B * ω + 2 * (2 * B + 1) * β ^ 2) * cosh (β * x) ^ 2 +
        (B ^ 2 * ω - 2 * B * (2 * B + 3) * β ^ 2)) :
    deriv (deriv (hypCoshSinhProfile B β)) x =
      ω * hypCoshSinhProfile B β x - nl x * hypCoshSinhProfile B β x := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [deriv_deriv_hypCoshSinhProfile hB β x, hypCoshSinhProfile_apply]
  field_simp [hD]
  linear_combination sinh (β * x) * hnl

private lemma scaled_profile_isCoupledNonlocalNLS
    {ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (ε₁ ε₂ : ℝ) {P Q : ℝ → ℝ}
    (hP : Differentiable ℝ P) (hP1 : Differentiable ℝ (deriv P))
    (hQ : Differentiable ℝ Q) (hQ1 : Differentiable ℝ (deriv Q))
    (hP_par : ∀ x : ℝ, P (-x) = ε₁ * P x) (hQ_par : ∀ x : ℝ, Q (-x) = ε₂ * Q x)
    (hodeP : ∀ x : ℝ,
      deriv (deriv P) x =
        ω₁ * P x - (g₁₁ * ε₁ * (A * P x) ^ 2 + g₁₂ * ε₂ * (D * Q x) ^ 2) * P x)
    (hodeQ : ∀ x : ℝ,
      deriv (deriv Q) x =
        ω₂ * Q x - (g₂₁ * ε₁ * (A * P x) ^ 2 + g₂₂ * ε₂ * (D * Q x) ^ 2) * Q x) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * P x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * Q x : ℝ) : ℂ)) := by
  have hf : Differentiable ℝ (fun x ↦ A * P x) := (differentiable_const A).mul hP
  have hh : Differentiable ℝ (fun x ↦ D * Q x) := (differentiable_const D).mul hQ
  have hfd : deriv (fun x ↦ A * P x) = fun x ↦ A * deriv P x :=
    funext fun x ↦ deriv_const_mul A (hP x)
  have hhd : deriv (fun x ↦ D * Q x) = fun x ↦ D * deriv Q x :=
    funext fun x ↦ deriv_const_mul D (hQ x)
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := ε₁) (ε₂ := ε₂) hf ?_ hh ?_
    (fun x ↦ by rw [hP_par]; ring)
    (fun x ↦ by rw [hQ_par]; ring) ?_
  · rw [hfd]; exact (differentiable_const A).mul hP1
  · rw [hhd]; exact (differentiable_const D).mul hQ1
  · intro x
    rw [hfd, hhd, deriv_const_mul A (hP1 x), deriv_const_mul D (hQ1 x), hodeP x, hodeQ x]
    exact ⟨by ring, by ring⟩

private lemma sinh_sq_eq_cosh_sq_sub_one (y : ℝ) : sinh y ^ 2 = cosh y ^ 2 - 1 := by
  linarith [cosh_sq_sub_sinh_sq y]

private lemma cosh_two_mul_of_sinh_sq {B Δ : ℝ} (hB : B = sinh Δ ^ 2) :
    cosh (2 * Δ) = 2 * B + 1 := by
  rw [cosh_two_mul, hB, sinh_sq_eq_cosh_sq_sub_one]; ring

private lemma add_one_of_sinh_sq {B Δ : ℝ} (hB : B = sinh Δ ^ 2) :
    B + 1 = cosh Δ ^ 2 := by
  rw [hB, sinh_sq_eq_cosh_sq_sub_one]; ring

private lemma eq_of_sq_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

/-! ### Superposed Solution I (`(1.4)`–`(1.6)`) -/

/-- Superposed Solution I (Eqs. `(1.4)`–`(1.5)`):
`u(x,t) = exp(i ω₁ t) A / (B + cosh²(β x))`,
`v(x,t) = exp(i ω₂ t) D cosh(β x) sinh(β x) / (B + cosh²(β x))` solves `IsCoupledNonlocalNLS`. -/
theorem hyperbolicSolutionI_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B)
    (hω₁ : ω₁ = -2 * β ^ 2) (hg₁₁ : g₁₁ * A ^ 2 = -2 * B * (B + 1) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = 6 * β ^ 2) (hω₂ : ω₂ = -2 * β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = -6 * B * (B + 1) * β ^ 2) (hg₂₂ : g₂₂ * D ^ 2 = 2 * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypInvProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypCoshSinhProfile B β x : ℝ) : ℂ)) := by
  have hD : ∀ x, B + cosh (β * x) ^ 2 ≠ 0 := fun x ↦ add_cosh_sq_ne_zero hB (β * x)
  refine scaled_profile_isCoupledNonlocalNLS 1 (-1)
    (differentiable_hypInvProfile hB β) (differentiable_deriv_hypInvProfile hB β)
    (differentiable_hypCoshSinhProfile hB β) (differentiable_deriv_hypCoshSinhProfile hB β)
    (fun x ↦ by rw [hypInvProfile_neg]; ring) (fun x ↦ by rw [hypCoshSinhProfile_neg]; ring) ?_ ?_
  · intro x
    refine hypInvProfile_ode hB β ω₁
      (fun x ↦ g₁₁ * 1 * (A * hypInvProfile B β x) ^ 2 +
        g₁₂ * -1 * (D * hypCoshSinhProfile B β x) ^ 2) x ?_
    simp only [hypInvProfile_apply, hypCoshSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination hg₁₁ - (cosh (β * x) ^ 4 - cosh (β * x) ^ 2) * hg₁₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₁
  · intro x
    refine hypCoshSinhProfile_ode hB β ω₂
      (fun x ↦ g₂₁ * 1 * (A * hypInvProfile B β x) ^ 2 +
        g₂₂ * -1 * (D * hypCoshSinhProfile B β x) ^ 2) x ?_
    simp only [hypInvProfile_apply, hypCoshSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination hg₂₁ - (cosh (β * x) ^ 4 - cosh (β * x) ^ 2) * hg₂₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₂

/-- Superposition form (Eq. `(1.6)`) of Solution I with `B = sinh Δ ^ 2`. -/
theorem hyperbolicSolutionI_superposition
    {B β g₁₁ g₁₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hg₁₁_neg : g₁₁ < 0) (hg₁₂_pos : 0 < g₁₂)
    (hB : B = sinh Δ ^ 2) (hg₁₁ : g₁₁ * A ^ 2 = -2 * B * (B + 1) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = 6 * β ^ 2) :
    A * hypInvProfile B β x =
        (β / √(2 * |g₁₁|)) * (tanh (β * x + Δ) - tanh (β * x - Δ)) ∧
      D * hypCoshSinhProfile B β x =
        (√3 * β / √(2 * g₁₂)) * (tanh (β * x + Δ) + tanh (β * x - Δ)) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hch : 0 < cosh Δ := cosh_pos Δ
  have hsh2 : 0 < sinh (2 * Δ) := sinh_pos_iff.mpr (by linarith)
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have habs : |g₁₁| = -g₁₁ := abs_of_neg hg₁₁_neg
  have hsq1 : 0 < √(2 * |g₁₁|) := sqrt_pos.mpr (by linarith)
  have hsq2 : 0 < √(2 * g₁₂) := sqrt_pos.mpr (by linarith)
  have hA_eq : √(2 * |g₁₁|) * A = β * sinh (2 * Δ) := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq1 hA) (mul_pos hβ hsh2) ?_
    rw [mul_pow, sq_sqrt (by linarith), habs, sinh_two_mul]
    linear_combination -2 * hg₁₁ + 4 * (B + 1) * β ^ 2 * hB +
      4 * sinh Δ ^ 2 * β ^ 2 * hB1
  have hD_eq : √(2 * g₁₂) * D = 2 * √3 * β := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq2 hD) (by positivity) ?_
    rw [mul_pow, sq_sqrt (by linarith), mul_pow, mul_pow, sq_sqrt (by norm_num)]
    linear_combination 2 * hg₁₂
  refine ⟨?_, ?_⟩
  · rw [hypInvProfile_apply, tanh_add_sub_tanh_sub (β * x) Δ, ← hB]
    field_simp [hsq1.ne']
    linear_combination (B + cosh (β * x) ^ 2)⁻¹ * hA_eq
  · rw [hypCoshSinhProfile_apply, tanh_add_add_tanh_sub (β * x) Δ, ← hB]
    field_simp [hsq2.ne']
    linear_combination sinh (β * x) * (B + cosh (β * x) ^ 2)⁻¹ * hD_eq

/-- Parameter non-vacuity witness for Superposed Solution I at `B = 1`, `β = 1`,
`A = 1`, `D = 1`. -/
theorem hyperbolicSolutionI_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      ω₁ = -2 * β ^ 2 ∧ g₁₁ * A ^ 2 = -2 * B * (B + 1) * β ^ 2 ∧
      g₁₂ * D ^ 2 = 6 * β ^ 2 ∧ ω₂ = -2 * β ^ 2 ∧
      g₂₁ * A ^ 2 = -6 * B * (B + 1) * β ^ 2 ∧ g₂₂ * D ^ 2 = 2 * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * hypInvProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypCoshSinhProfile B β x : ℝ) : ℂ)) :=
  ⟨1, 1, -2, -2, -4, 6, -12, 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hyperbolicSolutionI_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Superposed Solution II (`(1.7)`–`(1.9)`) -/

/-- Superposed Solution II (Eqs. `(1.7)`–`(1.8)`):
`u(x,t) = exp(i ω₁ t) A / (B + cosh²(β x))`, `v(x,t) = exp(i ω₂ t) D sinh(β x) / (B + cosh²(β x))`
solves `IsCoupledNonlocalNLS` under Eq. `(1.8)`. -/
theorem hyperbolicSolutionII_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B)
    (hω₁ : ω₁ = 4 * β ^ 2) (hg₁₁ : g₁₁ * A ^ 2 = 2 * (B + 1) * (2 * B + 3) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = -6 * (2 * B + 1) * β ^ 2) (hω₂ : ω₂ = β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = 6 * (B + 1) * β ^ 2) (hg₂₂ : g₂₂ * D ^ 2 = -2 * (3 + 4 * B) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypInvProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypSinhProfile B β x : ℝ) : ℂ)) := by
  have hD : ∀ x, B + cosh (β * x) ^ 2 ≠ 0 := fun x ↦ add_cosh_sq_ne_zero hB (β * x)
  refine scaled_profile_isCoupledNonlocalNLS 1 (-1)
    (differentiable_hypInvProfile hB β) (differentiable_deriv_hypInvProfile hB β)
    (differentiable_hypSinhProfile hB β) (differentiable_deriv_hypSinhProfile hB β)
    (fun x ↦ by rw [hypInvProfile_neg]; ring) (fun x ↦ by rw [hypSinhProfile_neg]; ring) ?_ ?_
  · intro x
    refine hypInvProfile_ode hB β ω₁
      (fun x ↦ g₁₁ * 1 * (A * hypInvProfile B β x) ^ 2 +
        g₁₂ * -1 * (D * hypSinhProfile B β x) ^ 2) x ?_
    simp only [hypInvProfile_apply, hypSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination hg₁₁ - (cosh (β * x) ^ 2 - 1) * hg₁₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₁
  · intro x
    refine hypSinhProfile_ode hB β ω₂
      (fun x ↦ g₂₁ * 1 * (A * hypInvProfile B β x) ^ 2 +
        g₂₂ * -1 * (D * hypSinhProfile B β x) ^ 2) x ?_
    simp only [hypInvProfile_apply, hypSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination hg₂₁ - (cosh (β * x) ^ 2 - 1) * hg₂₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₂

/-- Superposition form (Eq. `(1.9)`) of Solution II with `B = sinh Δ ^ 2`. -/
theorem hyperbolicSolutionII_superposition
    {B β g₂₁ g₁₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hg₂₁_pos : 0 < g₂₁) (hg₁₂_neg : g₁₂ < 0)
    (hB : B = sinh Δ ^ 2) (hg₂₁ : g₂₁ * A ^ 2 = 6 * (B + 1) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = -6 * (2 * B + 1) * β ^ 2) :
    A * hypInvProfile B β x =
        (√3 * β / (√(2 * g₂₁) * sinh Δ)) * (tanh (β * x + Δ) - tanh (β * x - Δ)) ∧
      D * hypSinhProfile B β x =
        (√(3 * cosh (2 * Δ)) * β / (√(2 * |g₁₂|) * sinh Δ)) *
          ((cosh (β * x - Δ))⁻¹ - (cosh (β * x + Δ))⁻¹) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hch : 0 < cosh Δ := cosh_pos Δ
  have hch2 : 0 < cosh (2 * Δ) := cosh_pos (2 * Δ)
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have h2B1 : cosh (2 * Δ) = 2 * B + 1 := cosh_two_mul_of_sinh_sq hB
  have habs : |g₁₂| = -g₁₂ := abs_of_neg hg₁₂_neg
  have hsq1 : 0 < √(2 * g₂₁) := sqrt_pos.mpr (by linarith)
  have hsq2 : 0 < √(2 * |g₁₂|) := sqrt_pos.mpr (by linarith)
  have hA_eq : √(2 * g₂₁) * A = 2 * √3 * β * cosh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq1 hA) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by linarith), sq_sqrt (by norm_num)]
    linear_combination 2 * hg₂₁ + 12 * β ^ 2 * hB1
  have hD_eq : √(2 * |g₁₂|) * D = 2 * √(3 * cosh (2 * Δ)) * β := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq2 hD) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by linarith), habs, sq_sqrt (by positivity)]
    linear_combination -2 * hg₁₂ - 12 * β ^ 2 * h2B1
  refine ⟨?_, ?_⟩
  · rw [hypInvProfile_apply, tanh_add_sub_tanh_sub (β * x) Δ, ← hB, sinh_two_mul]
    field_simp [hsq1.ne', hsh.ne']
    linear_combination (B + cosh (β * x) ^ 2)⁻¹ * hA_eq
  · rw [hypSinhProfile_apply, inv_cosh_sub_sub_inv_cosh_add (β * x) Δ, ← hB]
    field_simp [hsq2.ne', hsh.ne']
    linear_combination sinh (β * x) * (B + cosh (β * x) ^ 2)⁻¹ * hD_eq

/-- Parameter non-vacuity witness for Superposed Solution II at `B = 1`, `β = 1`,
`A = 1`, `D = 1`. -/
theorem hyperbolicSolutionII_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      ω₁ = 4 * β ^ 2 ∧ g₁₁ * A ^ 2 = 2 * (B + 1) * (2 * B + 3) * β ^ 2 ∧
      g₁₂ * D ^ 2 = -6 * (2 * B + 1) * β ^ 2 ∧ ω₂ = β ^ 2 ∧
      g₂₁ * A ^ 2 = 6 * (B + 1) * β ^ 2 ∧ g₂₂ * D ^ 2 = -2 * (3 + 4 * B) * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * hypInvProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypSinhProfile B β x : ℝ) : ℂ)) :=
  ⟨1, 1, 4, 1, 20, -18, 12, -14, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hyperbolicSolutionII_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Superposed Solution III (`(1.10)`–`(1.12)`) -/

/-- Superposed Solution III (Eqs. `(1.10)`–`(1.11)`):
`u(x,t) = exp(i ω₁ t) A / (B + cosh²(β x))`, `v(x,t) = exp(i ω₂ t) D cosh(β x) / (B + cosh²(β x))`
solves `IsCoupledNonlocalNLS` under Eq. `(1.11)`. -/
theorem hyperbolicSolutionIII_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B)
    (hω₁ : ω₁ = 4 * β ^ 2) (hg₁₂ : g₁₂ * D ^ 2 = 6 * (1 + 2 * B) * β ^ 2)
    (hg₁₁ : g₁₁ * A ^ 2 = 2 * B * (2 * B - 1) * β ^ 2) (hω₂ : ω₂ = β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = -6 * B * β ^ 2) (hg₂₂ : g₂₂ * D ^ 2 = 2 * (1 + 4 * B) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypInvProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypCoshProfile B β x : ℝ) : ℂ)) := by
  have hD : ∀ x, B + cosh (β * x) ^ 2 ≠ 0 := fun x ↦ add_cosh_sq_ne_zero hB (β * x)
  refine scaled_profile_isCoupledNonlocalNLS 1 1
    (differentiable_hypInvProfile hB β) (differentiable_deriv_hypInvProfile hB β)
    (differentiable_hypCoshProfile hB β) (differentiable_deriv_hypCoshProfile hB β)
    (fun x ↦ by rw [hypInvProfile_neg]; ring) (fun x ↦ by rw [hypCoshProfile_neg]; ring) ?_ ?_
  · intro x
    refine hypInvProfile_ode hB β ω₁
      (fun x ↦ g₁₁ * 1 * (A * hypInvProfile B β x) ^ 2 +
        g₁₂ * 1 * (D * hypCoshProfile B β x) ^ 2) x ?_
    simp only [hypInvProfile_apply, hypCoshProfile_apply]
    field_simp [hD x]
    linear_combination hg₁₁ + cosh (β * x) ^ 2 * hg₁₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₁
  · intro x
    refine hypCoshProfile_ode hB β ω₂
      (fun x ↦ g₂₁ * 1 * (A * hypInvProfile B β x) ^ 2 +
        g₂₂ * 1 * (D * hypCoshProfile B β x) ^ 2) x ?_
    simp only [hypInvProfile_apply, hypCoshProfile_apply]
    field_simp [hD x]
    linear_combination hg₂₁ + cosh (β * x) ^ 2 * hg₂₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₂

/-- Superposition form (Eq. `(1.12)`) of Solution III with `B = sinh Δ ^ 2`. -/
theorem hyperbolicSolutionIII_superposition
    {B β g₂₁ g₁₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hg₂₁_neg : g₂₁ < 0) (hg₁₂_pos : 0 < g₁₂)
    (hB : B = sinh Δ ^ 2) (hg₂₁ : g₂₁ * A ^ 2 = -6 * B * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = 6 * (1 + 2 * B) * β ^ 2) :
    A * hypInvProfile B β x =
        (√3 * β / (√(2 * |g₂₁|) * cosh Δ)) * (tanh (β * x + Δ) - tanh (β * x - Δ)) ∧
      D * hypCoshProfile B β x =
        (√(3 * (2 * B + 1)) * β / √(2 * g₁₂ * (B + 1))) *
          ((cosh (β * x + Δ))⁻¹ + (cosh (β * x - Δ))⁻¹) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hch : 0 < cosh Δ := cosh_pos Δ
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have habs : |g₂₁| = -g₂₁ := abs_of_neg hg₂₁_neg
  have hsq1 : 0 < √(2 * |g₂₁|) := sqrt_pos.mpr (by linarith)
  have hsq2 : 0 < √(2 * g₁₂ * (B + 1)) := sqrt_pos.mpr (by positivity)
  have hA_eq : √(2 * |g₂₁|) * A = 2 * √3 * β * sinh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq1 hA) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by linarith), habs, sq_sqrt (by norm_num)]
    linear_combination -2 * hg₂₁ + 12 * β ^ 2 * hB
  have hD_eq : √(2 * g₁₂ * (B + 1)) * D = 2 * √(3 * (2 * B + 1)) * β * cosh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq2 hD) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    linear_combination 2 * (B + 1) * hg₁₂ + 12 * (2 * B + 1) * β ^ 2 * hB1
  refine ⟨?_, ?_⟩
  · rw [hypInvProfile_apply, tanh_add_sub_tanh_sub (β * x) Δ, ← hB, sinh_two_mul]
    field_simp [hsq1.ne', hch.ne']; linear_combination hA_eq
  · rw [hypCoshProfile_apply, inv_cosh_add_add_inv_cosh_sub (β * x) Δ, ← hB]
    field_simp [hsq2.ne']
    rw [show B * 2 + 1 = 2 * B + 1 by ring]
    linear_combination hD_eq

/-- Parameter non-vacuity witness for Superposed Solution III at `B = 1`, `β = 1`,
`A = 1`, `D = 1`. -/
theorem hyperbolicSolutionIII_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      ω₁ = 4 * β ^ 2 ∧ g₁₂ * D ^ 2 = 6 * (1 + 2 * B) * β ^ 2 ∧
      g₁₁ * A ^ 2 = 2 * B * (2 * B - 1) * β ^ 2 ∧ ω₂ = β ^ 2 ∧
      g₂₁ * A ^ 2 = -6 * B * β ^ 2 ∧ g₂₂ * D ^ 2 = 2 * (1 + 4 * B) * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * hypInvProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypCoshProfile B β x : ℝ) : ℂ)) :=
  ⟨1, 1, 4, 1, 2, 18, -6, 10, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hyperbolicSolutionIII_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Superposed Solution IV (`(1.13)`–`(1.15)`) -/

/-- Superposed Solution IV (Eqs. `(1.13)`–`(1.14)`):
`u(x,t) = exp(i ω₁ t) A sinh(β x) / (B + cosh²(β x))`,
`v(x,t) = exp(i ω₂ t) D sinh(β x) cosh(β x) / (B + cosh²(β x))`
solves `IsCoupledNonlocalNLS` under Eq. `(1.14)`. -/
theorem hyperbolicSolutionIV_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B)
    (hω₁ : (B + 1) * ω₁ = -(5 - B) * β ^ 2)
    (hg₁₁ : (1 + B) * g₁₁ * A ^ 2 = -2 * B * (1 + 4 * B) * β ^ 2)
    (hg₁₂ : (1 + B) * g₁₂ * D ^ 2 = 6 * β ^ 2)
    (hω₂ : (1 + B) * ω₂ = 2 * (2 * B - 1) * β ^ 2)
    (hg₂₁ : (B + 1) * g₂₁ * A ^ 2 = -6 * B * (2 * B + 1) * β ^ 2)
    (hg₂₂ : (B + 1) * g₂₂ * D ^ 2 = -2 * (2 * B - 1) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypSinhProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypCoshSinhProfile B β x : ℝ) : ℂ)) := by
  have hD : ∀ x, B + cosh (β * x) ^ 2 ≠ 0 := fun x ↦ add_cosh_sq_ne_zero hB (β * x)
  have hB1 : B + 1 ≠ 0 := by linarith
  refine scaled_profile_isCoupledNonlocalNLS (-1) (-1)
    (differentiable_hypSinhProfile hB β) (differentiable_deriv_hypSinhProfile hB β)
    (differentiable_hypCoshSinhProfile hB β) (differentiable_deriv_hypCoshSinhProfile hB β)
    (fun x ↦ by rw [hypSinhProfile_neg]; ring)
    (fun x ↦ by rw [hypCoshSinhProfile_neg]; ring) ?_ ?_
  · intro x
    refine hypSinhProfile_ode hB β ω₁
      (fun x ↦ g₁₁ * -1 * (A * hypSinhProfile B β x) ^ 2 +
        g₁₂ * -1 * (D * hypCoshSinhProfile B β x) ^ 2) x ?_
    simp only [hypSinhProfile_apply, hypCoshSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    apply mul_left_cancel₀ hB1
    linear_combination -(cosh (β * x) ^ 2 - 1) * hg₁₁ -
      (cosh (β * x) ^ 4 - cosh (β * x) ^ 2) * hg₁₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₁
  · intro x
    refine hypCoshSinhProfile_ode hB β ω₂
      (fun x ↦ g₂₁ * -1 * (A * hypSinhProfile B β x) ^ 2 +
        g₂₂ * -1 * (D * hypCoshSinhProfile B β x) ^ 2) x ?_
    simp only [hypSinhProfile_apply, hypCoshSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    apply mul_left_cancel₀ hB1
    linear_combination -(cosh (β * x) ^ 2 - 1) * hg₂₁ -
      (cosh (β * x) ^ 4 - cosh (β * x) ^ 2) * hg₂₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₂

/-- Superposition form (Eq. `(1.15)`) of Solution IV with `B = sinh Δ ^ 2`. -/
theorem hyperbolicSolutionIV_superposition
    {B β g₁₁ g₁₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hg₁₁_neg : g₁₁ < 0) (hg₁₂_pos : 0 < g₁₂)
    (hB : B = sinh Δ ^ 2) (hg₁₁ : (1 + B) * g₁₁ * A ^ 2 = -2 * B * (1 + 4 * B) * β ^ 2)
    (hg₁₂ : (1 + B) * g₁₂ * D ^ 2 = 6 * β ^ 2) :
    A * hypSinhProfile B β x =
        (√(1 + 4 * B) * β / √(2 * (1 + B) * |g₁₁|)) *
          ((cosh (β * x - Δ))⁻¹ - (cosh (β * x + Δ))⁻¹) ∧
      D * hypCoshSinhProfile B β x =
        (√3 * β / (√(2 * g₁₂) * cosh Δ)) * (tanh (β * x + Δ) + tanh (β * x - Δ)) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hch : 0 < cosh Δ := cosh_pos Δ
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have habs : |g₁₁| = -g₁₁ := abs_of_neg hg₁₁_neg
  have hsq1 : 0 < √(2 * (1 + B) * |g₁₁|) := sqrt_pos.mpr (by nlinarith)
  have hsq2 : 0 < √(2 * g₁₂) := sqrt_pos.mpr (by linarith)
  have hA_eq : √(2 * (1 + B) * |g₁₁|) * A = 2 * √(1 + 4 * B) * β * sinh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq1 hA) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), habs, sq_sqrt (by positivity)]
    linear_combination -2 * hg₁₁ + 4 * (1 + 4 * B) * β ^ 2 * hB
  have hD_eq : √(2 * g₁₂) * cosh Δ * D = 2 * √3 * β := by
    refine eq_of_sq_eq_of_pos (mul_pos (mul_pos hsq2 hch) hD) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by norm_num)]
    linear_combination 2 * hg₁₂ - 2 * g₁₂ * D ^ 2 * hB1
  refine ⟨?_, ?_⟩
  · rw [hypSinhProfile_apply, inv_cosh_sub_sub_inv_cosh_add (β * x) Δ, ← hB]
    field_simp [hsq1.ne']
    rw [show 1 + B * 4 = 1 + 4 * B by ring]
    linear_combination sinh (β * x) * hA_eq
  · rw [hypCoshSinhProfile_apply, tanh_add_add_tanh_sub (β * x) Δ, ← hB]
    field_simp [hsq2.ne', hch.ne']; linear_combination sinh (β * x) * hD_eq

/-- Parameter non-vacuity witness for Superposed Solution IV at `B = 1`, `β = 1`,
`A = 1`, `D = 1`. -/
theorem hyperbolicSolutionIV_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      (B + 1) * ω₁ = -(5 - B) * β ^ 2 ∧
      (1 + B) * g₁₁ * A ^ 2 = -2 * B * (1 + 4 * B) * β ^ 2 ∧
      (1 + B) * g₁₂ * D ^ 2 = 6 * β ^ 2 ∧
      (1 + B) * ω₂ = 2 * (2 * B - 1) * β ^ 2 ∧
      (B + 1) * g₂₁ * A ^ 2 = -6 * B * (2 * B + 1) * β ^ 2 ∧
      (B + 1) * g₂₂ * D ^ 2 = -2 * (2 * B - 1) * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * hypSinhProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypCoshSinhProfile B β x : ℝ) : ℂ)) :=
  ⟨1, 1, -2, 1, -5, 3, -9, -1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hyperbolicSolutionIV_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Superposed Solution V (`(1.16)`–`(1.18)`) -/

/-- Superposed Solution V (Eqs. `(1.16)`–`(1.17)`):
`u(x,t) = exp(i ω₁ t) A cosh(β x) / (B + cosh²(β x))`,
`v(x,t) = exp(i ω₂ t) D sinh(β x) cosh(β x) / (B + cosh²(β x))`
solves `IsCoupledNonlocalNLS` under Eq. `(1.17)`. -/
theorem hyperbolicSolutionV_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B)
    (hω₁ : B * ω₁ = (6 + B) * β ^ 2)
    (hg₁₁ : B * g₁₁ * A ^ 2 = 2 * (B + 1) * (4 * B + 3) * β ^ 2)
    (hg₁₂ : B * g₁₂ * D ^ 2 = -6 * β ^ 2)
    (hω₂ : B * ω₂ = 2 * (2 * B + 3) * β ^ 2)
    (hg₂₁ : B * g₂₁ * A ^ 2 = 6 * (B + 1) * (2 * B + 1) * β ^ 2)
    (hg₂₂ : B * g₂₂ * D ^ 2 = -2 * (3 + 2 * B) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypCoshProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypCoshSinhProfile B β x : ℝ) : ℂ)) := by
  have hD : ∀ x, B + cosh (β * x) ^ 2 ≠ 0 := fun x ↦ add_cosh_sq_ne_zero hB (β * x)
  refine scaled_profile_isCoupledNonlocalNLS 1 (-1)
    (differentiable_hypCoshProfile hB β) (differentiable_deriv_hypCoshProfile hB β)
    (differentiable_hypCoshSinhProfile hB β) (differentiable_deriv_hypCoshSinhProfile hB β)
    (fun x ↦ by rw [hypCoshProfile_neg]; ring) (fun x ↦ by rw [hypCoshSinhProfile_neg]; ring) ?_ ?_
  · intro x
    refine hypCoshProfile_ode hB β ω₁
      (fun x ↦ g₁₁ * 1 * (A * hypCoshProfile B β x) ^ 2 +
        g₁₂ * -1 * (D * hypCoshSinhProfile B β x) ^ 2) x ?_
    simp only [hypCoshProfile_apply, hypCoshSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    apply mul_left_cancel₀ hB.ne'
    linear_combination cosh (β * x) ^ 2 * hg₁₁ -
      (cosh (β * x) ^ 4 - cosh (β * x) ^ 2) * hg₁₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₁
  · intro x
    refine hypCoshSinhProfile_ode hB β ω₂
      (fun x ↦ g₂₁ * 1 * (A * hypCoshProfile B β x) ^ 2 +
        g₂₂ * -1 * (D * hypCoshSinhProfile B β x) ^ 2) x ?_
    simp only [hypCoshProfile_apply, hypCoshSinhProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    apply mul_left_cancel₀ hB.ne'
    linear_combination cosh (β * x) ^ 2 * hg₂₁ -
      (cosh (β * x) ^ 4 - cosh (β * x) ^ 2) * hg₂₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₂

/-- Superposition form (Eq. `(1.18)`) of Solution V with `B = sinh Δ ^ 2`. -/
theorem hyperbolicSolutionV_superposition
    {B β g₂₁ g₁₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hg₂₁_pos : 0 < g₂₁) (hg₁₂_neg : g₁₂ < 0)
    (hB : B = sinh Δ ^ 2) (hg₂₁ : B * g₂₁ * A ^ 2 = 6 * (B + 1) * (2 * B + 1) * β ^ 2)
    (hg₁₂ : B * g₁₂ * D ^ 2 = -6 * β ^ 2) :
    A * hypCoshProfile B β x =
        (√(3 * cosh (2 * Δ)) * β / (√(2 * g₂₁) * sinh Δ)) *
          ((cosh (β * x + Δ))⁻¹ + (cosh (β * x - Δ))⁻¹) ∧
      D * hypCoshSinhProfile B β x =
        (√3 * β / (√(2 * |g₁₂|) * sinh Δ)) * (tanh (β * x + Δ) + tanh (β * x - Δ)) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hch : 0 < cosh Δ := cosh_pos Δ
  have hch2 : 0 < cosh (2 * Δ) := cosh_pos (2 * Δ)
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have h2B1 : cosh (2 * Δ) = 2 * B + 1 := cosh_two_mul_of_sinh_sq hB
  have habs : |g₁₂| = -g₁₂ := abs_of_neg hg₁₂_neg
  have hsq1 : 0 < √(2 * g₂₁) := sqrt_pos.mpr (by linarith)
  have hsq2 : 0 < √(2 * |g₁₂|) := sqrt_pos.mpr (by linarith)
  have hA_eq : √(2 * g₂₁) * sinh Δ * A = 2 * √(3 * cosh (2 * Δ)) * β * cosh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos (mul_pos hsq1 hsh) hA) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    linear_combination 2 * hg₂₁ - 2 * g₂₁ * A ^ 2 * hB +
      12 * (2 * B + 1) * β ^ 2 * hB1 - 12 * cosh Δ ^ 2 * β ^ 2 * h2B1
  have hD_eq : √(2 * |g₁₂|) * sinh Δ * D = 2 * √3 * β := by
    refine eq_of_sq_eq_of_pos (mul_pos (mul_pos hsq2 hsh) hD) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), habs, sq_sqrt (by norm_num)]
    linear_combination -2 * hg₁₂ + 2 * g₁₂ * D ^ 2 * hB
  refine ⟨?_, ?_⟩
  · rw [hypCoshProfile_apply, inv_cosh_add_add_inv_cosh_sub (β * x) Δ, ← hB]
    field_simp [hsq1.ne', hsh.ne']
    linear_combination (B + cosh (β * x) ^ 2)⁻¹ * hA_eq
  · rw [hypCoshSinhProfile_apply, tanh_add_add_tanh_sub (β * x) Δ, ← hB]
    field_simp [hsq2.ne', hsh.ne']
    linear_combination sinh (β * x) * (B + cosh (β * x) ^ 2)⁻¹ * hD_eq

/-- Parameter non-vacuity witness for Superposed Solution V at `B = 1`, `β = 1`,
`A = 1`, `D = 1`. -/
theorem hyperbolicSolutionV_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      B * ω₁ = (6 + B) * β ^ 2 ∧ B * g₁₁ * A ^ 2 = 2 * (B + 1) * (4 * B + 3) * β ^ 2 ∧
      B * g₁₂ * D ^ 2 = -6 * β ^ 2 ∧ B * ω₂ = 2 * (2 * B + 3) * β ^ 2 ∧
      B * g₂₁ * A ^ 2 = 6 * (B + 1) * (2 * B + 1) * β ^ 2 ∧
      B * g₂₂ * D ^ 2 = -2 * (3 + 2 * B) * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * hypCoshProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypCoshSinhProfile B β x : ℝ) : ℂ)) :=
  ⟨1, 1, 7, 10, 28, -6, 36, -10, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hyperbolicSolutionV_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Superposed Solution VI (`(1.19)`–`(1.21)`) -/

/-- Superposed Solution VI (Eqs. `(1.19)`–`(1.20)`):
`u(x,t) = exp(i ω₁ t) A sinh(β x) / (B + cosh²(β x))`,
`v(x,t) = exp(i ω₂ t) D cosh(β x) / (B + cosh²(β x))`
solves `IsCoupledNonlocalNLS` under Eq. `(1.20)`. -/
theorem hyperbolicSolutionVI_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B)
    (hω₁ : ω₁ = β ^ 2) (hg₁₁ : g₁₁ * A ^ 2 = -2 * B * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = 6 * (B + 1) * β ^ 2) (hω₂ : ω₂ = β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = -6 * B * β ^ 2) (hg₂₂ : g₂₂ * D ^ 2 = 2 * (B + 1) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypSinhProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypCoshProfile B β x : ℝ) : ℂ)) := by
  have hD : ∀ x, B + cosh (β * x) ^ 2 ≠ 0 := fun x ↦ add_cosh_sq_ne_zero hB (β * x)
  refine scaled_profile_isCoupledNonlocalNLS (-1) 1
    (differentiable_hypSinhProfile hB β) (differentiable_deriv_hypSinhProfile hB β)
    (differentiable_hypCoshProfile hB β) (differentiable_deriv_hypCoshProfile hB β)
    (fun x ↦ by rw [hypSinhProfile_neg]; ring) (fun x ↦ by rw [hypCoshProfile_neg]; ring) ?_ ?_
  · intro x
    refine hypSinhProfile_ode hB β ω₁
      (fun x ↦ g₁₁ * -1 * (A * hypSinhProfile B β x) ^ 2 +
        g₁₂ * 1 * (D * hypCoshProfile B β x) ^ 2) x ?_
    simp only [hypSinhProfile_apply, hypCoshProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination -(cosh (β * x) ^ 2 - 1) * hg₁₁ + cosh (β * x) ^ 2 * hg₁₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₁
  · intro x
    refine hypCoshProfile_ode hB β ω₂
      (fun x ↦ g₂₁ * -1 * (A * hypSinhProfile B β x) ^ 2 +
        g₂₂ * 1 * (D * hypCoshProfile B β x) ^ 2) x ?_
    simp only [hypSinhProfile_apply, hypCoshProfile_apply]
    field_simp [hD x]; rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination -(cosh (β * x) ^ 2 - 1) * hg₂₁ + cosh (β * x) ^ 2 * hg₂₂ -
      ((B + cosh (β * x) ^ 2) ^ 2) * hω₂

/-- Superposition form (Eq. `(1.21)`) of Solution VI with `B = sinh Δ ^ 2`. -/
theorem hyperbolicSolutionVI_superposition
    {B β g₁₁ g₂₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hg₁₁_neg : g₁₁ < 0) (hg₂₂_pos : 0 < g₂₂)
    (hB : B = sinh Δ ^ 2) (hg₁₁ : g₁₁ * A ^ 2 = -2 * B * β ^ 2)
    (hg₂₂ : g₂₂ * D ^ 2 = 2 * (B + 1) * β ^ 2) :
    A * hypSinhProfile B β x =
        (β / √(2 * |g₁₁|)) * ((cosh (β * x - Δ))⁻¹ - (cosh (β * x + Δ))⁻¹) ∧
      D * hypCoshProfile B β x =
        (β / √(2 * g₂₂)) * ((cosh (β * x + Δ))⁻¹ + (cosh (β * x - Δ))⁻¹) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hch : 0 < cosh Δ := cosh_pos Δ
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have habs : |g₁₁| = -g₁₁ := abs_of_neg hg₁₁_neg
  have hsq1 : 0 < √(2 * |g₁₁|) := sqrt_pos.mpr (by linarith)
  have hsq2 : 0 < √(2 * g₂₂) := sqrt_pos.mpr (by linarith)
  have hA_eq : √(2 * |g₁₁|) * A = 2 * β * sinh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq1 hA) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), habs]
    linear_combination -2 * hg₁₁ + 4 * β ^ 2 * hB
  have hD_eq : √(2 * g₂₂) * D = 2 * β * cosh Δ := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq2 hD) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity)]
    linear_combination 2 * hg₂₂ + 4 * β ^ 2 * hB1
  refine ⟨?_, ?_⟩
  · rw [hypSinhProfile_apply, inv_cosh_sub_sub_inv_cosh_add (β * x) Δ, ← hB]
    field_simp [hsq1.ne']
    linear_combination sinh (β * x) * (B + cosh (β * x) ^ 2)⁻¹ * hA_eq
  · rw [hypCoshProfile_apply, inv_cosh_add_add_inv_cosh_sub (β * x) Δ, ← hB]
    field_simp [hsq2.ne']
    linear_combination (B + cosh (β * x) ^ 2)⁻¹ * hD_eq

/-- Parameter non-vacuity witness for Superposed Solution VI at `B = 1`, `β = 1`,
`A = 1`, `D = 1`. -/
theorem hyperbolicSolutionVI_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      ω₁ = β ^ 2 ∧ g₁₁ * A ^ 2 = -2 * B * β ^ 2 ∧
      g₁₂ * D ^ 2 = 6 * (B + 1) * β ^ 2 ∧ ω₂ = β ^ 2 ∧
      g₂₁ * A ^ 2 = -6 * B * β ^ 2 ∧ g₂₂ * D ^ 2 = 2 * (B + 1) * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((A * hypSinhProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypCoshProfile B β x : ℝ) : ℂ)) :=
  ⟨1, 1, 1, 1, -2, 12, -6, 4, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hyperbolicSolutionVI_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Superposed Solution VII (`(1.22)`–`(1.26)`) -/

/-- Superposed Solution VII (Eqs. `(1.22)`–`(1.23)`):
`u(x,t) = exp(i ω₁ t) (1 - A / (B + cosh²(β x)))`, `v(x,t) = exp(i ω₂ t) D / (B + cosh²(β x))`
solves `IsCoupledNonlocalNLS` under Eq. `(1.23)` (with exact positive sign in `g₁₂ D²`). -/
theorem hyperbolicSolutionVII_isCoupledNonlocalNLS
    {B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ} (hB : 0 < B) (hA : A ≠ 0)
    (hg₁₁ : g₁₁ = -2 * β ^ 2) (hω₁ : ω₁ = -2 * β ^ 2)
    (hA_eq : A = (3 * (1 + 2 * B) + √(8 + (2 * B + 1) ^ 2)) / 4)
    (hg₁₂ : g₁₂ * D ^ 2 = (√(8 + (2 * B + 1) ^ 2) - (2 * B + 1)) * (3 * A * β ^ 2 / 2))
    (hω₂ : ω₂ - g₂₁ = 4 * β ^ 2) (hg₂₁ : g₂₁ * A = -3 * (2 * B + 1) * β ^ 2)
    (hg₂₂ : g₂₁ * A ^ 2 + g₂₂ * D ^ 2 = -8 * B * (B + 1) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((1 - A * hypInvProfile B β x : ℝ) : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypInvProfile B β x : ℝ) : ℂ)) := by
  have hP := differentiable_hypInvProfile hB β
  have hP1 := differentiable_deriv_hypInvProfile hB β
  have hf : Differentiable ℝ (fun x ↦ 1 - A * hypInvProfile B β x) :=
    (differentiable_const 1).sub ((differentiable_const A).mul hP)
  have hh : Differentiable ℝ (fun x ↦ D * hypInvProfile B β x) :=
    (differentiable_const D).mul hP
  have hfd : deriv (fun x ↦ 1 - A * hypInvProfile B β x) =
      fun x ↦ -(A * deriv (hypInvProfile B β) x) :=
    funext fun x ↦ by rw [deriv_const_sub, deriv_const_mul A (hP x)]
  have hhd : deriv (fun x ↦ D * hypInvProfile B β x) =
      fun x ↦ D * deriv (hypInvProfile B β) x :=
    funext fun x ↦ deriv_const_mul D (hP x)
  have hroot : √(8 + (2 * B + 1) ^ 2) = 4 * A - 3 * (1 + 2 * B) := by linarith
  have hA_quad : 2 * A ^ 2 - 3 * (2 * B + 1) * A + 4 * B * (B + 1) = 0 := by
    have hsq : (4 * A - 3 * (1 + 2 * B)) ^ 2 = 8 + (2 * B + 1) ^ 2 := by
      rw [← hroot, sq_sqrt (by positivity)]
    linarith
  have hg₁₂' : g₁₂ * D ^ 2 = 6 * A * (A - (2 * B + 1)) * β ^ 2 := by
    rw [hg₁₂, hroot]; ring
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := 1) hf ?_ hh ?_
    (fun x ↦ by rw [hypInvProfile_neg]; ring) (fun x ↦ by rw [hypInvProfile_neg]; ring) ?_
  · rw [hfd]; exact ((differentiable_const A).mul hP1).neg
  · rw [hhd]; exact (differentiable_const D).mul hP1
  · intro x
    have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
    set Den := B + cosh (β * x) ^ 2
    rw [hfd, hhd, deriv.fun_neg, deriv_const_mul A (hP1 x), deriv_const_mul D (hP1 x),
      deriv_deriv_hypInvProfile hB β x]
    simp only [hypInvProfile_apply]
    refine ⟨?_, ?_⟩
    · field_simp [hD]
      rw [hg₁₁, hω₁]
      linear_combination (Den - A) * hg₁₂' - 2 * A * β ^ 2 * hA_quad
    · field_simp [hD]
      apply mul_left_cancel₀ hA
      linear_combination D * (-A * Den ^ 2 * hω₂ - 2 * A * Den * hg₂₁ + A * hg₂₂)

/-- Superposition form (Eqs. `(1.24)`–`(1.26)`) of Solution VII with `B = sinh Δ ^ 2`,
`K₁ = 3 cosh(2Δ) + √(8 + cosh(2Δ)²)`, and `K₃ = √(8 + cosh(2Δ)²) - cosh(2Δ)`. -/
theorem hyperbolicSolutionVII_superposition
    {B β g₁₁ g₁₂ A D Δ x : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D)
    (hB : B = sinh Δ ^ 2) (hg₁₁ : g₁₁ = -2 * β ^ 2)
    (hA_eq : A = (3 * (1 + 2 * B) + √(8 + (2 * B + 1) ^ 2)) / 4)
    (hg₁₂ : g₁₂ * D ^ 2 = (√(8 + (2 * B + 1) ^ 2) - (2 * B + 1)) * (3 * A * β ^ 2 / 2)) :
    let K₁ := 3 * cosh (2 * Δ) + √(8 + cosh (2 * Δ) ^ 2)
    let K₃ := √(8 + cosh (2 * Δ) ^ 2) - cosh (2 * Δ)
    1 - A * hypInvProfile B β x =
        1 - (K₁ * β / (2 * sinh (2 * Δ) * √(2 * |g₁₁|))) *
          (tanh (β * x + Δ) - tanh (β * x - Δ)) ∧
      D * hypInvProfile B β x =
        (√(3 * K₁ * K₃) * β / (2 * sinh (2 * Δ) * √(2 * |g₁₂|))) *
          (tanh (β * x + Δ) - tanh (β * x - Δ)) := by
  intro K₁ K₃
  have hsh2 : 0 < sinh (2 * Δ) := sinh_pos_iff.mpr (by linarith)
  have hch2 : 0 < cosh (2 * Δ) := cosh_pos (2 * Δ)
  have h2B1 : cosh (2 * Δ) = 2 * B + 1 := cosh_two_mul_of_sinh_sq hB
  have hK₁_eq : K₁ = 4 * A := by
    dsimp [K₁]; rw [h2B1, hA_eq]; ring
  have hK₁_pos : 0 < K₁ := by linarith
  have hK₃_pos : 0 < K₃ := by
    dsimp [K₃]
    have hlt : cosh (2 * Δ) < √(8 + cosh (2 * Δ) ^ 2) := by
      rw [lt_sqrt hch2.le]; linarith
    linarith
  have hg₁₂_pos : 0 < g₁₂ := by
    have hprod : 0 < g₁₂ * D ^ 2 := by
      rw [hg₁₂, ← h2B1]; change 0 < K₃ * (3 * A * β ^ 2 / 2); positivity
    exact pos_of_mul_pos_left hprod (sq_nonneg D)
  have habs₁₁ : |g₁₁| = 2 * β ^ 2 := by
    have hneg11 : g₁₁ < 0 := by
      have : 0 < 2 * β ^ 2 := by positivity
      linarith
    rw [abs_of_neg hneg11, hg₁₁]; ring
  have habs₁₂ : |g₁₂| = g₁₂ := abs_of_pos hg₁₂_pos
  have hsq1 : √(2 * |g₁₁|) = 2 * β := by
    rw [habs₁₁, show 2 * (2 * β ^ 2) = (2 * β) ^ 2 by ring, sqrt_sq (by positivity)]
  have hsq2 : 0 < √(2 * |g₁₂|) := sqrt_pos.mpr (by linarith)
  have hg₁₂_K : g₁₂ * D ^ 2 = K₃ * (3 * A * β ^ 2 / 2) := by rw [hg₁₂, ← h2B1]
  have hD_eq : 2 * √(2 * |g₁₂|) * D = √(3 * K₁ * K₃) * β := by
    refine eq_of_sq_eq_of_pos (by positivity) (by positivity) ?_
    repeat rw [mul_pow]
    rw [sq_sqrt (by positivity), habs₁₂, sq_sqrt (by positivity)]
    dsimp [K₁, K₃] at hg₁₂_K hK₁_eq ⊢
    linear_combination 8 * hg₁₂_K -
      3 * (√(8 + cosh (2 * Δ) ^ 2) - cosh (2 * Δ)) * β ^ 2 * hK₁_eq
  refine ⟨?_, ?_⟩
  · rw [hypInvProfile_apply, tanh_add_sub_tanh_sub (β * x) Δ, ← hB, hsq1, hK₁_eq]
    field_simp [hsh2.ne', hβ.ne']; ring
  · rw [hypInvProfile_apply, tanh_add_sub_tanh_sub (β * x) Δ, ← hB]
    field_simp [hsh2.ne', hsq2.ne']
    linear_combination (B + cosh (β * x) ^ 2)⁻¹ * hD_eq

/-- Parameter non-vacuity witness for Superposed Solution VII at `B = 1`, `β = 1`, `D = 1`. -/
theorem hyperbolicSolutionVII_exists :
    ∃ (B β ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ A D : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧
      g₁₁ = -2 * β ^ 2 ∧ ω₁ = -2 * β ^ 2 ∧
      A = (3 * (1 + 2 * B) + √(8 + (2 * B + 1) ^ 2)) / 4 ∧
      g₁₂ * D ^ 2 = (√(8 + (2 * B + 1) ^ 2) - (2 * B + 1)) * (3 * A * β ^ 2 / 2) ∧
      ω₂ - g₂₁ = 4 * β ^ 2 ∧ g₂₁ * A = -3 * (2 * B + 1) * β ^ 2 ∧
      g₂₁ * A ^ 2 + g₂₂ * D ^ 2 = -8 * B * (B + 1) * β ^ 2 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
          ((1 - A * hypInvProfile B β x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((D * hypInvProfile B β x : ℝ) : ℂ)) := by
  let A₀ : ℝ := (9 + √17) / 4
  have hA₀_pos : 0 < A₀ := by
    have : 0 < √17 := sqrt_pos.mpr (by norm_num)
    dsimp [A₀]; linarith
  let g₁₂₀ : ℝ := (√17 - 3) * (3 * A₀ / 2)
  let g₂₁₀ : ℝ := -9 / A₀
  let ω₂₀ : ℝ := 4 + g₂₁₀
  let g₂₂₀ : ℝ := -16 - g₂₁₀ * A₀ ^ 2
  refine ⟨1, 1, -2, ω₂₀, -2, g₁₂₀, g₂₁₀, g₂₂₀, A₀, 1,
    by norm_num, by norm_num, hA₀_pos, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [A₀]; norm_num
  · dsimp [g₁₂₀]; norm_num
  · dsimp [ω₂₀]; ring
  · dsimp [g₂₁₀]; field_simp [hA₀_pos.ne']; ring
  · dsimp [g₂₂₀]; ring
  · exact hyperbolicSolutionVII_isCoupledNonlocalNLS (by norm_num) hA₀_pos.ne'
      (by norm_num) (by norm_num) (by dsimp [A₀]; norm_num) (by dsimp [g₁₂₀]; norm_num)
      (by dsimp [ω₂₀]; ring)
      (by dsimp [g₂₁₀]; field_simp [hA₀_pos.ne']; ring)
      (by dsimp [g₂₂₀]; ring)

end Papers.arxiv_2209_06976
