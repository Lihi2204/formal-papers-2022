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

import Papers.arxiv_2209_06976.HyperbolicCalculus
import Papers.arxiv_2209_06976.EllipticCalculus
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superposed Solutions of a Coupled Nonlocal mKdV Model (Section 3.1)

This module formalizes Section 3.1 ("Solutions When `u(x,t)` and `v(x,t)` are Distinct",
Solutions I–VIII, Eqs. `(5.1)`–`(5.29)`) of Khare–Saxena (`arXiv:2209.06976v1`) for the coupled
nonlocal modified Korteweg–de Vries system `IsCoupledNonlocalMKdV` under standard Lean axioms.

For each of the eight traveling-wave families (`ξ = β (x - c t)`, elliptic parameter `m = k ^ 2`),
we prove:

1. satisfaction of `IsCoupledNonlocalMKdV` via `isCoupledNonlocalMKdV_of_traveling_wave`,
2. hyperbolic limits (`k → 1⁻`, Eqs. `(5.7)`–`(5.8)`) for Solutions I and II and kink–antikink
   superposition rewritings (`(5.24)`–`(5.25)` and `(5.28)`–`(5.29)`) for Solutions VII and VIII
   (`B = sinh Δ ^ 2`), and
3. explicit real parameter non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2209_06976.mkdvSolutionI_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionI_exists`: Solution I (`(5.1)`–`(5.4)`).
* `Papers.arxiv_2209_06976.mkdvSolutionII_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionII_exists`,
  `Papers.arxiv_2209_06976.mkdvSolutionII_hyperbolic_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionI_II_tendsto_hyperbolic`,
  `Papers.arxiv_2209_06976.mkdvSolutionII_hyperbolic_exists`: Solution II (`(5.5)`–`(5.8)`).
* `Papers.arxiv_2209_06976.mkdvSolutionIII_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionIII_exists`: Solution III (`(5.9)`–`(5.10)`).
* `Papers.arxiv_2209_06976.mkdvSolutionIV_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionIV_exists`: Solution IV (`(5.11)`–`(5.14)`).
* `Papers.arxiv_2209_06976.mkdvSolutionV_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionV_exists`: Solution V (`(5.15)`–`(5.17)`).
* `Papers.arxiv_2209_06976.mkdvSolutionVI_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionVI_exists`: Solution VI (`(5.18)`–`(5.21)`).
* `Papers.arxiv_2209_06976.mkdvSolutionVII_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionVII_superposition`,
  `Papers.arxiv_2209_06976.mkdvSolutionVII_exists`: Solution VII (`(5.22)`–`(5.25)`).
* `Papers.arxiv_2209_06976.mkdvSolutionVIII_isCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.mkdvSolutionVIII_superposition`,
  `Papers.arxiv_2209_06976.mkdvSolutionVIII_exists`: Solution VIII (`(5.26)`–`(5.29)`).

## Source correspondence

* `main.tex` (v1), Section 3.1 (with `m = k ^ 2`):
  - Eqs. `(5.1)`–`(5.4)`: Solution I.
  - Eqs. `(5.5)`–`(5.8)`: Solution II and its hyperbolic limit (under the explicit
    `m = 1` limit, the residual `(1 - m) g₁₁ A²` in `(5.8)` vanishes to `c = β² - 6 g₁₂ B²`).
  - Eqs. `(5.9)`–`(5.10)`: Solution III.
  - Eqs. `(5.11)`–`(5.14)`: Solution IV.
  - Eqs. `(5.15)`–`(5.17)`: Solution V.
  - Eqs. `(5.18)`–`(5.21)`: Solution VI.
  - Eqs. `(5.22)`–`(5.25)`: Solution VII and its kink–antikink superposition.
  - Eqs. `(5.26)`–`(5.29)`: Solution VIII and its kink–antikink superposition.

## Formalization Notes

* Eq. `(5.10)` (Solution III): prints `c = (5 - 4m) β² - 6 [g₁₂ B² + (1 - m) g₁₁ A²]`
  (copied from Eq. `(5.6)`); exact traveling-wave ODE consistency requires
  `c = (5m - 4) β² + 6 (1 - m) g₁₁ A²` (with `m = k²`).
* Eq. `(5.14)` (Solution IV): prints `2 (g₂₂ - g₁₂) B² = (1 - m) β²`; exact PDE
  consistency requires `2 (g₂₂ - g₁₂) B² = -(1 - m) β²`.
* Eq. `(5.21)` (Solution VI): prints `2 (g₁₁ - g₂₁) A² - 2 (g₁₂ - g₂₂) B² = m β²`;
  exact PDE consistency requires `2 (g₁₁ - g₂₁) A² + 2 (g₁₂ - g₂₂) B² = m β²`.
* Eq. `(5.27)` (Solution VIII): omits the factor `6` and prints `g₁₂ + b² g₂₂` instead of
  `6 (g₂₁ + b² g₂₂)` in `c - 4 β² = 6 (g₁₁ + b² g₁₂) = 6 (g₂₁ + b² g₂₂)`, and omits `A²` on
  `(g₂₁ + α² g₂₂) A² = -4 B (B + 1) β²`.
* Eqs. `(5.28)`–`(5.29)` (Solution VIII superposition): print `√|g₁₁ + α² g₂₂|`
  instead of `√|g₁₁ + α² g₁₂|`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real Filter TauCeti.Real
open scoped Topology

/-! ### Private algebraic, derivative, and traveling-wave scaling helpers -/

private lemma jacobiSn_sq_sub (k ξ : ℝ) : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma jacobiDn_sq_sub {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
  linear_combination jacobiDn_sq hk.le ξ - k ^ 2 * jacobiSn_sq_sub k ξ

private lemma sinh_sq_eq_cosh_sq_sub_one (ξ : ℝ) : sinh ξ ^ 2 = cosh ξ ^ 2 - 1 := by
  linarith [cosh_sq_sub_sinh_sq ξ]

private lemma add_one_of_sinh_sq {B Δ : ℝ} (hB : B = sinh Δ ^ 2) : B + 1 = cosh Δ ^ 2 := by
  rw [hB, sinh_sq_eq_cosh_sq_sub_one]; ring

private lemma eq_of_sq_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma scaled_traveling_wave_isCoupledNonlocalMKdV
    {β c g₁₁ g₁₂ g₂₁ g₂₂ a b : ℝ} (ε₁ ε₂ : ℝ) {P Q : ℝ → ℝ}
    (hP0 : Differentiable ℝ P) (hP1 : Differentiable ℝ (deriv P))
    (hP2 : Differentiable ℝ (deriv (deriv P)))
    (hQ0 : Differentiable ℝ Q) (hQ1 : Differentiable ℝ (deriv Q))
    (hQ2 : Differentiable ℝ (deriv (deriv Q)))
    (hP_par : ∀ ξ : ℝ, P (-ξ) = ε₁ * P ξ) (hQ_par : ∀ ξ : ℝ, Q (-ξ) = ε₂ * Q ξ)
    (hodeP : ∀ ξ : ℝ,
      -c * deriv P ξ + β ^ 2 * deriv (deriv (deriv P)) ξ +
        6 * (g₁₁ * ε₁ * (a * P ξ) ^ 2 + g₁₂ * ε₂ * (b * Q ξ) ^ 2) * deriv P ξ = 0)
    (hodeQ : ∀ ξ : ℝ,
      -c * deriv Q ξ + β ^ 2 * deriv (deriv (deriv Q)) ξ +
        6 * (g₂₁ * ε₁ * (a * P ξ) ^ 2 + g₂₂ * ε₂ * (b * Q ξ) ^ 2) * deriv Q ξ = 0) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ a * P (β * (x - c * t)))
      (fun x t ↦ b * Q (β * (x - c * t))) := by
  have hdP1 : deriv (fun ξ ↦ a * P ξ) = fun ξ ↦ a * deriv P ξ :=
    funext fun ξ ↦ deriv_const_mul a (hP0 ξ)
  have hdP2 : deriv (deriv (fun ξ ↦ a * P ξ)) = fun ξ ↦ a * deriv (deriv P) ξ := by
    rw [hdP1]; exact funext fun ξ ↦ deriv_const_mul a (hP1 ξ)
  have hdQ1 : deriv (fun ξ ↦ b * Q ξ) = fun ξ ↦ b * deriv Q ξ :=
    funext fun ξ ↦ deriv_const_mul b (hQ0 ξ)
  have hdQ2 : deriv (deriv (fun ξ ↦ b * Q ξ)) = fun ξ ↦ b * deriv (deriv Q) ξ := by
    rw [hdQ1]; exact funext fun ξ ↦ deriv_const_mul b (hQ1 ξ)
  refine isCoupledNonlocalMKdV_of_traveling_wave (ε₁ := ε₁) (ε₂ := ε₂)
    (F := fun ξ ↦ a * P ξ) (H := fun ξ ↦ b * Q ξ)
    ((differentiable_const a).mul hP0) ?_ ?_
    ((differentiable_const b).mul hQ0) ?_ ?_
    (fun ξ ↦ by simp [hP_par ξ, mul_left_comm])
    (fun ξ ↦ by simp [hQ_par ξ, mul_left_comm]) ?_
  · rw [hdP1]; exact (differentiable_const a).mul hP1
  · rw [hdP2]; exact (differentiable_const a).mul hP2
  · rw [hdQ1]; exact (differentiable_const b).mul hQ1
  · rw [hdQ2]; exact (differentiable_const b).mul hQ2
  · intro ξ
    rw [hdP2, hdP1, hdQ2, hdQ1, deriv_const_mul a (hP2 ξ), deriv_const_mul b (hQ2 ξ)]
    refine ⟨?_, ?_⟩
    · linear_combination a * hodeP ξ
    · linear_combination b * hodeQ ξ

/-! ### Higher-derivative helpers for `sech` and `tanh` -/

private lemma hasDerivAt_inv_cosh (ξ : ℝ) :
    HasDerivAt (fun x ↦ (cosh x)⁻¹) (-sinh ξ / cosh ξ ^ 2) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  convert (hasDerivAt_cosh ξ).inv hc using 1

private lemma hasDerivAt_inv_cosh' (ξ : ℝ) :
    HasDerivAt (fun x ↦ -sinh x / cosh x ^ 2) ((cosh ξ ^ 2 - 2) / cosh ξ ^ 3) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  convert ((hasDerivAt_sinh ξ).neg).div ((hasDerivAt_cosh ξ).pow 2) (pow_ne_zero 2 hc) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp [hc]
  rw [sinh_sq_eq_cosh_sq_sub_one]; ring

private lemma hasDerivAt_inv_cosh'' (ξ : ℝ) :
    HasDerivAt (fun x ↦ (cosh x ^ 2 - 2) / cosh x ^ 3)
      (-sinh ξ * (cosh ξ ^ 2 - 6) / cosh ξ ^ 4) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  have hnum : HasDerivAt (fun x ↦ cosh x ^ 2 - 2) (2 * cosh ξ * sinh ξ) ξ := by
    convert ((hasDerivAt_cosh ξ).pow 2).sub_const 2 using 1
    ring
  convert hnum.div ((hasDerivAt_cosh ξ).pow 3) (pow_ne_zero 3 hc) using 1
  simp only [Pi.pow_apply]
  field_simp [hc]; ring

private lemma hasDerivAt_tanh' (ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 / cosh x ^ 2) (-2 * sinh ξ / cosh ξ ^ 3) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  convert ((hasDerivAt_cosh ξ).pow 2).inv (pow_ne_zero 2 hc) using 1
  · ext x; simp [one_div]
  · simp only [Pi.pow_apply]; field_simp [hc]; ring

private lemma hasDerivAt_tanh'' (ξ : ℝ) :
    HasDerivAt (fun x ↦ -2 * sinh x / cosh x ^ 3) ((4 * cosh ξ ^ 2 - 6) / cosh ξ ^ 4) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  convert ((hasDerivAt_sinh ξ).const_mul (-2)).div ((hasDerivAt_cosh ξ).pow 3)
    (pow_ne_zero 3 hc) using 1
  simp only [Pi.pow_apply]
  field_simp [hc]
  rw [sinh_sq_eq_cosh_sq_sub_one]; ring

/-! ### Solution I (`(5.1)`–`(5.4)`) -/

/-- Solution I (Eqs. `(5.1)`–`(5.4)`):
`u(x,t) = A dn(ξ, k)`, `v(x,t) = B k sn(ξ, k)` with `ξ = β (x - c t)` (`m = k ^ 2`) solves
`IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionI_isCoupledNonlocalMKdV
    {k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ} (hk : k ^ 2 < 1)
    (hg₁ : g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2)
    (hc : c = (2 - k ^ 2) * β ^ 2 - 6 * g₁₂ * B ^ 2)
    (hdiff : 2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)))
      (fun x t ↦ B * k * jacobiSn k (β * (x - c * t))) := by
  refine scaled_traveling_wave_isCoupledNonlocalMKdV 1 (-1)
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk)
    (differentiable_deriv2_jacobiDn hk)
    (differentiable_jacobiSn hk) (differentiable_deriv_jacobiSn hk)
    (differentiable_deriv2_jacobiSn hk)
    (fun ξ ↦ by simp [jacobiDn_neg]) (fun ξ ↦ by simp [jacobiSn_neg]) ?_ ?_
  · intro ξ
    rw [(hasDerivAt_jacobiDn hk ξ).deriv, deriv3_jacobiDn hk ξ]
    simp only [mul_pow]
    rw [jacobiDn_sq_sub hk ξ, jacobiSn_sq_sub k ξ]
    linear_combination
      (k ^ 2 * jacobiSn k ξ * jacobiCn k ξ) * hc -
      (6 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ *
        (k ^ 2 * jacobiCn k ξ ^ 2 - k ^ 2 + 1)) * hg₁
  · intro ξ
    rw [(hasDerivAt_jacobiSn hk ξ).deriv, deriv3_jacobiSn hk ξ]
    simp only [mul_pow]
    rw [jacobiDn_sq_sub hk ξ, jacobiSn_sq_sub k ξ]
    linear_combination
      -(jacobiCn k ξ * jacobiDn k ξ) * hc +
      (6 * jacobiCn k ξ * jacobiDn k ξ *
        (k ^ 2 * jacobiCn k ξ ^ 2 - k ^ 2 + 1)) * hg₂ -
      (3 * jacobiCn k ξ * jacobiDn k ξ) * hdiff

/-- Non-vacuity witness for Solution I at `k = 1 / 2`, `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionI_exists :
    ∃ (k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < k ∧ k ^ 2 < 1 ∧ 0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2 ∧
      g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2 ∧
      c = (2 - k ^ 2) * β ^ 2 - 6 * g₁₂ * B ^ 2 ∧
      2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A * jacobiDn k (β * (x - c * t)))
        (fun x t ↦ B * k * jacobiSn k (β * (x - c * t))) := by
  refine ⟨1 / 2, 1, 7 / 4, 1, 0, 1 / 2, 1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionI_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Solution II (`(5.5)`–`(5.6)`) and Hyperbolic Limit (`(5.7)`–`(5.8)`) -/

/-- Solution II (Eqs. `(5.5)`–`(5.6)`):
`u(x,t) = A k cn(ξ, k)`, `v(x,t) = B k sn(ξ, k)` with `ξ = β (x - c t)` (`m = k ^ 2`) solves
`IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionII_isCoupledNonlocalMKdV
    {k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ} (hk : k ^ 2 < 1)
    (hg₁ : g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2)
    (hc : c = (5 - 4 * k ^ 2) * β ^ 2 - 6 * (g₁₂ * B ^ 2 + (1 - k ^ 2) * g₁₁ * A ^ 2))
    (hdiff : 2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)))
      (fun x t ↦ B * k * jacobiSn k (β * (x - c * t))) := by
  refine scaled_traveling_wave_isCoupledNonlocalMKdV 1 (-1)
    (differentiable_jacobiCn hk) (differentiable_deriv_jacobiCn hk)
    (differentiable_deriv2_jacobiCn hk)
    (differentiable_jacobiSn hk) (differentiable_deriv_jacobiSn hk)
    (differentiable_deriv2_jacobiSn hk)
    (fun ξ ↦ by simp [jacobiCn_neg]) (fun ξ ↦ by simp [jacobiSn_neg]) ?_ ?_
  · intro ξ
    rw [(hasDerivAt_jacobiCn hk ξ).deriv, deriv3_jacobiCn hk ξ]
    simp only [mul_pow]
    rw [jacobiSn_sq_sub k ξ]
    linear_combination
      (jacobiSn k ξ * jacobiDn k ξ) * hc -
      (6 * jacobiSn k ξ * jacobiDn k ξ * (k ^ 2 * jacobiCn k ξ ^ 2 - k ^ 2 + 1)) * hg₁
  · intro ξ
    rw [(hasDerivAt_jacobiSn hk ξ).deriv, deriv3_jacobiSn hk ξ]
    simp only [mul_pow]
    rw [jacobiSn_sq_sub k ξ]
    linear_combination
      -(jacobiCn k ξ * jacobiDn k ξ) * hc +
      (6 * jacobiCn k ξ * jacobiDn k ξ * k ^ 2 * jacobiCn k ξ ^ 2) * hg₂ -
      (3 * k ^ 2 * jacobiCn k ξ * jacobiDn k ξ) * hdiff +
      (6 * (1 - k ^ 2) * jacobiCn k ξ * jacobiDn k ξ) * hg₁

/-- Non-vacuity witness for periodic Solution II at `k = 1 / 2`, `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionII_exists :
    ∃ (k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < k ∧ k ^ 2 < 1 ∧ 0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2 ∧
      g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2 ∧
      c = (5 - 4 * k ^ 2) * β ^ 2 - 6 * (g₁₂ * B ^ 2 + (1 - k ^ 2) * g₁₁ * A ^ 2) ∧
      2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)))
        (fun x t ↦ B * k * jacobiSn k (β * (x - c * t))) := by
  refine ⟨1 / 2, 1, -1 / 2, 1, 0, 1 / 2, 1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionII_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hyperbolic limit (`m = k ^ 2 → 1`, Eqs. `(5.7)`–`(5.8)`) of Solution II:
`u(x,t) = A sech(ξ)`, `v(x,t) = B tanh(ξ)` with `ξ = β (x - c t)` solves
`IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionII_hyperbolic_isCoupledNonlocalMKdV
    {β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ}
    (hg₁ : g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2)
    (hc : c = β ^ 2 - 6 * g₁₂ * B ^ 2)
    (hdiff : 2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * (cosh (β * (x - c * t)))⁻¹)
      (fun x t ↦ B * tanh (β * (x - c * t))) := by
  have hP0 : Differentiable ℝ (fun ξ ↦ (cosh ξ)⁻¹) :=
    fun ξ ↦ (hasDerivAt_inv_cosh ξ).differentiableAt
  have hP1 : Differentiable ℝ (deriv (fun ξ ↦ (cosh ξ)⁻¹)) := by
    rw [funext fun ξ ↦ (hasDerivAt_inv_cosh ξ).deriv]
    exact fun ξ ↦ (hasDerivAt_inv_cosh' ξ).differentiableAt
  have hP2 : Differentiable ℝ (deriv (deriv (fun ξ ↦ (cosh ξ)⁻¹))) := by
    rw [funext fun ξ ↦ (hasDerivAt_inv_cosh ξ).deriv,
      funext fun ξ ↦ (hasDerivAt_inv_cosh' ξ).deriv]
    exact fun ξ ↦ (hasDerivAt_inv_cosh'' ξ).differentiableAt
  have hQ0 : Differentiable ℝ tanh := fun ξ ↦ (hasDerivAt_tanh ξ).differentiableAt
  have hQ1 : Differentiable ℝ (deriv tanh) := by
    rw [funext fun ξ ↦ (hasDerivAt_tanh ξ).deriv]
    exact fun ξ ↦ (hasDerivAt_tanh' ξ).differentiableAt
  have hQ2 : Differentiable ℝ (deriv (deriv tanh)) := by
    rw [funext fun ξ ↦ (hasDerivAt_tanh ξ).deriv, funext fun ξ ↦ (hasDerivAt_tanh' ξ).deriv]
    exact fun ξ ↦ (hasDerivAt_tanh'' ξ).differentiableAt
  refine scaled_traveling_wave_isCoupledNonlocalMKdV 1 (-1) hP0 hP1 hP2 hQ0 hQ1 hQ2
    (fun ξ ↦ by simp [cosh_neg]) (fun ξ ↦ by simp [tanh_neg]) ?_ ?_
  · intro ξ
    have hch : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
    rw [(hasDerivAt_inv_cosh ξ).deriv,
      funext fun x ↦ (hasDerivAt_inv_cosh x).deriv,
      funext fun x ↦ (hasDerivAt_inv_cosh' x).deriv,
      (hasDerivAt_inv_cosh'' ξ).deriv, tanh_eq_sinh_div_cosh]
    field_simp [hch]
    rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination
      (sinh ξ * cosh ξ ^ 2) * hc - (6 * sinh ξ) * hg₁
  · intro ξ
    have hch : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
    rw [(hasDerivAt_tanh ξ).deriv,
      funext fun x ↦ (hasDerivAt_tanh x).deriv,
      funext fun x ↦ (hasDerivAt_tanh' x).deriv,
      (hasDerivAt_tanh'' ξ).deriv, tanh_eq_sinh_div_cosh]
    field_simp [hch]
    rw [sinh_sq_eq_cosh_sq_sub_one]
    linear_combination
      -(cosh ξ ^ 2) * hc + 6 * hg₂ - (3 * cosh ξ ^ 2) * hdiff

/-- Non-vacuity witness for hyperbolic Solution II at `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionII_hyperbolic_exists :
    ∃ (β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2 ∧
      g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2 ∧
      c = β ^ 2 - 6 * g₁₂ * B ^ 2 ∧
      2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A * (cosh (β * (x - c * t)))⁻¹)
        (fun x t ↦ B * tanh (β * (x - c * t))) := by
  refine ⟨1, 1, 1, 0, 1 / 2, 1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionII_hyperbolic_isCoupledNonlocalMKdV
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hyperbolic limit (`k → 1⁻`, Eq. `(5.7)`) of Solutions I and II:
`A dn(ξ, k) → A sech(ξ)`, `A k cn(ξ, k) → A sech(ξ)`, and `B k sn(ξ, k) → B tanh(ξ)`. -/
theorem mkdvSolutionI_II_tendsto_hyperbolic (A B β c x t : ℝ) :
    Tendsto (fun k ↦ A * jacobiDn k (β * (x - c * t))) (𝓝[<] 1)
      (𝓝 (A * (cosh (β * (x - c * t)))⁻¹)) ∧
    Tendsto (fun k ↦ A * k * jacobiCn k (β * (x - c * t))) (𝓝[<] 1)
      (𝓝 (A * (cosh (β * (x - c * t)))⁻¹)) ∧
    Tendsto (fun k ↦ B * k * jacobiSn k (β * (x - c * t))) (𝓝[<] 1)
      (𝓝 (B * tanh (β * (x - c * t)))) := by
  set ξ := β * (x - c * t)
  have hid : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_div] using (tendsto_jacobiDn_nhdsLT_one ξ).const_mul A
  · simpa only [one_div, mul_one] using
      ((hid.const_mul A).mul (tendsto_jacobiCn_nhdsLT_one ξ))
  · simpa only [mul_one] using ((hid.const_mul B).mul (tendsto_jacobiSn_nhdsLT_one ξ))

/-! ### Solution III (`(5.9)`–`(5.10)`) -/

/-- Solution III (Eqs. `(5.9)`–`(5.10)`, corrected speed):
`u(x,t) = A dn(ξ, k)`, `v(x,t) = B k cn(ξ, k)` for `0 < k ^ 2 < 1` (`0 < m < 1`) with
`ξ = β (x - c t)` and `c = (5 k ^ 2 - 4) β ^ 2 + 6 (1 - k ^ 2) g₁₁ A ^ 2` solves
`IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionIII_isCoupledNonlocalMKdV
    {k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ} (hk1 : k ^ 2 < 1)
    (hg₁ : g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2)
    (hc : c = (5 * k ^ 2 - 4) * β ^ 2 + 6 * (1 - k ^ 2) * g₁₁ * A ^ 2)
    (hdiff : 2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)))
      (fun x t ↦ B * k * jacobiCn k (β * (x - c * t))) := by
  refine scaled_traveling_wave_isCoupledNonlocalMKdV 1 1
    (differentiable_jacobiDn hk1) (differentiable_deriv_jacobiDn hk1)
    (differentiable_deriv2_jacobiDn hk1)
    (differentiable_jacobiCn hk1) (differentiable_deriv_jacobiCn hk1)
    (differentiable_deriv2_jacobiCn hk1)
    (fun ξ ↦ by simp [jacobiDn_neg]) (fun ξ ↦ by simp [jacobiCn_neg]) ?_ ?_
  · intro ξ
    rw [(hasDerivAt_jacobiDn hk1 ξ).deriv, deriv3_jacobiDn hk1 ξ]
    simp only [mul_pow]
    rw [jacobiDn_sq_sub hk1 ξ]
    linear_combination
      (k ^ 2 * jacobiSn k ξ * jacobiCn k ξ) * hc -
      (6 * k ^ 4 * jacobiSn k ξ * jacobiCn k ξ ^ 3) * hg₁
  · intro ξ
    rw [(hasDerivAt_jacobiCn hk1 ξ).deriv, deriv3_jacobiCn hk1 ξ]
    simp only [mul_pow]
    rw [jacobiDn_sq_sub hk1 ξ]
    linear_combination
      (jacobiSn k ξ * jacobiDn k ξ) * hc -
      (6 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ ^ 2 * jacobiDn k ξ) * hg₂ +
      (6 * (1 - k ^ 2) * jacobiSn k ξ * jacobiDn k ξ) * (hg₁ - hg₂) +
      (3 * (1 - k ^ 2) * jacobiSn k ξ * jacobiDn k ξ) * hdiff

/-- Non-vacuity witness for Solution III at `k = 1 / 2`, `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionIII_exists :
    ∃ (k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < k ∧ 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 + g₁₂ * B ^ 2 = β ^ 2 ∧
      g₂₁ * A ^ 2 + g₂₂ * B ^ 2 = β ^ 2 ∧
      c = (5 * k ^ 2 - 4) * β ^ 2 + 6 * (1 - k ^ 2) * g₁₁ * A ^ 2 ∧
      2 * (g₂₂ - g₁₂) * B ^ 2 = β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A * jacobiDn k (β * (x - c * t)))
        (fun x t ↦ B * k * jacobiCn k (β * (x - c * t))) := by
  refine ⟨1 / 2, 1, 7 / 4, 1, 0, 1 / 2, 1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionIII_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Solution IV (`(5.11)`–`(5.14)`) -/

/-- Solution IV (Eqs. `(5.11)`–`(5.14)`, corrected sign in `(5.14)`):
`u(x,t) = A / dn(ξ, k)`, `v(x,t) = B k sn(ξ, k) / dn(ξ, k)` with `ξ = β (x - c t)` (`m = k ^ 2`)
solves `IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionIV_isCoupledNonlocalMKdV
    {k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ} (hk : k ^ 2 < 1)
    (hg₁ : g₁₁ * A ^ 2 - g₁₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 - g₂₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hc : c = (2 - k ^ 2) * β ^ 2 + 6 * g₁₂ * B ^ 2)
    (hdiff : 2 * (g₂₂ - g₁₂) * B ^ 2 = -(1 - k ^ 2) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ B * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  have heq₁ :
      (fun x t ↦ A / jacobiDn k (β * (x - c * t))) =
      (fun x t ↦ A * (1 / jacobiDn k (β * (x - c * t)))) := by
    ext x t; ring
  have heq₂ :
      (fun x t ↦ B * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) =
      (fun x t ↦ (B * k) * (jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))) := by
    ext x t; ring
  rw [heq₁, heq₂]
  refine scaled_traveling_wave_isCoupledNonlocalMKdV 1 (-1)
    (differentiable_inv_jacobiDn hk) (differentiable_deriv_inv_jacobiDn hk)
    (differentiable_deriv2_inv_jacobiDn hk)
    (differentiable_jacobiSn_div_jacobiDn hk)
    (differentiable_deriv_jacobiSn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiSn_div_jacobiDn hk)
    (fun ξ ↦ by simp [jacobiDn_neg])
    (fun ξ ↦ by simp [jacobiSn_neg, jacobiDn_neg, neg_div]) ?_ ?_
  · intro ξ
    have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
    have hd1 : deriv (fun x ↦ 1 / jacobiDn k x) ξ =
        k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
      have h1 : HasDerivAt (fun x ↦ 1 / jacobiDn k x)
          (k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2) ξ := by
        convert (hasDerivAt_jacobiDn hk ξ).inv hdn using 1
        · ext x; simp [one_div]
        · ring
      exact h1.deriv
    rw [hd1, deriv3_inv_jacobiDn hk ξ]
    field_simp [hdn]
    rw [jacobiSn_sq_sub k ξ, jacobiDn_sq_sub hk ξ]
    linear_combination
      -(k ^ 2 * jacobiSn k ξ * jacobiCn k ξ *
        (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hc +
      (6 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ) * hg₁
  · intro ξ
    have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
    have hd1 : deriv (fun x ↦ jacobiSn k x / jacobiDn k x) ξ =
        jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
      have h1 := (hasDerivAt_jacobiSn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hdn
      convert h1.deriv using 1
      field_simp [hdn]
      rw [jacobiSn_sq_sub k ξ, jacobiDn_sq_sub hk ξ]; ring
    rw [hd1, deriv3_jacobiSn_div_jacobiDn hk ξ]
    field_simp [hdn]
    rw [jacobiSn_sq_sub k ξ, jacobiDn_sq_sub hk ξ]
    linear_combination
      -(jacobiCn k ξ * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hc +
      (6 * jacobiCn k ξ) * hg₂ +
      (3 * jacobiCn k ξ * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hdiff

/-- Non-vacuity witness for Solution IV at `k = 1 / 2`, `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionIV_exists :
    ∃ (k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < k ∧ k ^ 2 < 1 ∧ 0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 - g₁₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2 ∧
      g₂₁ * A ^ 2 - g₂₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2 ∧
      c = (2 - k ^ 2) * β ^ 2 + 6 * g₁₂ * B ^ 2 ∧
      2 * (g₂₂ - g₁₂) * B ^ 2 = -(1 - k ^ 2) * β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A / jacobiDn k (β * (x - c * t)))
        (fun x t ↦ B * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  refine ⟨1 / 2, 1, 7 / 4, 3 / 4, 0, 3 / 8, -3 / 8, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionIV_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Solution V (`(5.15)`–`(5.17)`) -/

/-- Solution V (Eqs. `(5.15)`–`(5.17)`):
`u(x,t) = A / dn(ξ, k)`, `v(x,t) = B k cn(ξ, k) / dn(ξ, k)` with `ξ = β (x - c t)` (`m = k ^ 2`)
solves `IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionV_isCoupledNonlocalMKdV
    {k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ} (hk : k ^ 2 < 1)
    (hg₁ : g₁₁ * A ^ 2 - (1 - k ^ 2) * g₁₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 - (1 - k ^ 2) * g₂₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hc : c = (2 - k ^ 2) * β ^ 2 + 6 * g₁₂ * B ^ 2)
    (hdiff : 2 * (g₂₂ - g₁₂) * B ^ 2 = -β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ B * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  have heq₁ :
      (fun x t ↦ A / jacobiDn k (β * (x - c * t))) =
      (fun x t ↦ A * (1 / jacobiDn k (β * (x - c * t)))) := by
    ext x t; ring
  have heq₂ :
      (fun x t ↦ B * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) =
      (fun x t ↦ (B * k) * (jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))) := by
    ext x t; ring
  rw [heq₁, heq₂]
  refine scaled_traveling_wave_isCoupledNonlocalMKdV 1 1
    (differentiable_inv_jacobiDn hk) (differentiable_deriv_inv_jacobiDn hk)
    (differentiable_deriv2_inv_jacobiDn hk)
    (differentiable_jacobiCn_div_jacobiDn hk)
    (differentiable_deriv_jacobiCn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiCn_div_jacobiDn hk)
    (fun ξ ↦ by simp [jacobiDn_neg])
    (fun ξ ↦ by simp [jacobiCn_neg, jacobiDn_neg]) ?_ ?_
  · intro ξ
    have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
    have hd1 : deriv (fun x ↦ 1 / jacobiDn k x) ξ =
        k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
      have h1 : HasDerivAt (fun x ↦ 1 / jacobiDn k x)
          (k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2) ξ := by
        convert (hasDerivAt_jacobiDn hk ξ).inv hdn using 1
        · ext x; simp [one_div]
        · ring
      exact h1.deriv
    rw [hd1, deriv3_inv_jacobiDn hk ξ]
    field_simp [hdn]
    rw [jacobiDn_sq_sub hk ξ]
    linear_combination
      -(k ^ 2 * jacobiSn k ξ * jacobiCn k ξ *
        (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hc +
      (6 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ) * hg₁
  · intro ξ
    have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
    have hd1 : deriv (fun x ↦ jacobiCn k x / jacobiDn k x) ξ =
        (k - 1) * (k + 1) * jacobiSn k ξ / jacobiDn k ξ ^ 2 := by
      have h1 := (hasDerivAt_jacobiCn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hdn
      convert h1.deriv using 1
      field_simp [hdn]
      rw [jacobiDn_sq_sub hk ξ]; ring
    rw [hd1, deriv3_jacobiCn_div_jacobiDn hk ξ]
    field_simp [hdn]
    rw [jacobiDn_sq_sub hk ξ]
    linear_combination
      -((k - 1) * (k + 1) * jacobiSn k ξ *
        (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hc +
      (6 * (k - 1) * (k + 1) * jacobiSn k ξ) * hg₂ +
      (3 * (k - 1) * (k + 1) * jacobiSn k ξ *
        (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hdiff

/-- Non-vacuity witness for Solution V at `k = 1 / 2`, `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionV_exists :
    ∃ (k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < k ∧ k ^ 2 < 1 ∧ 0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 - (1 - k ^ 2) * g₁₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2 ∧
      g₂₁ * A ^ 2 - (1 - k ^ 2) * g₂₂ * B ^ 2 = (1 - k ^ 2) * β ^ 2 ∧
      c = (2 - k ^ 2) * β ^ 2 + 6 * g₁₂ * B ^ 2 ∧
      2 * (g₂₂ - g₁₂) * B ^ 2 = -β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A / jacobiDn k (β * (x - c * t)))
        (fun x t ↦ B * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  refine ⟨1 / 2, 1, 7 / 4, 3 / 4, 0, 3 / 8, -1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionV_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Solution VI (`(5.18)`–`(5.21)`) -/

/-- Solution VI (Eqs. `(5.18)`–`(5.21)`, corrected sign in `(5.21)`):
`u(x,t) = A k sn(ξ, k) / dn(ξ, k)`, `v(x,t) = B k cn(ξ, k) / dn(ξ, k)` with `ξ = β (x - c t)`
(`m = k ^ 2`) solves `IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionVI_isCoupledNonlocalMKdV
    {k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ} (hk : k ^ 2 < 1)
    (hg₁ : g₁₁ * A ^ 2 + (1 - k ^ 2) * g₁₂ * B ^ 2 = -(1 - k ^ 2) * β ^ 2)
    (hg₂ : g₂₁ * A ^ 2 + (1 - k ^ 2) * g₂₂ * B ^ 2 = -(1 - k ^ 2) * β ^ 2)
    (hc : c = (5 - 4 * k ^ 2) * β ^ 2 + 6 * (g₁₁ * A ^ 2 + g₁₂ * B ^ 2))
    (hdiff : 2 * (g₁₁ - g₂₁) * A ^ 2 + 2 * (g₁₂ - g₂₂) * B ^ 2 = k ^ 2 * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ B * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  have heq :
      (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) =
      (fun x t ↦ (A * k) * (jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))) := by
    ext x t; ring
  have heq' :
      (fun x t ↦ B * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) =
      (fun x t ↦ (B * k) * (jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))) := by
    ext x t; ring
  rw [heq, heq']
  refine scaled_traveling_wave_isCoupledNonlocalMKdV (-1) 1
    (differentiable_jacobiSn_div_jacobiDn hk)
    (differentiable_deriv_jacobiSn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiSn_div_jacobiDn hk)
    (differentiable_jacobiCn_div_jacobiDn hk)
    (differentiable_deriv_jacobiCn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiCn_div_jacobiDn hk)
    (fun ξ ↦ by simp [jacobiSn_neg, jacobiDn_neg, neg_div])
    (fun ξ ↦ by simp [jacobiCn_neg, jacobiDn_neg]) ?_ ?_
  · intro ξ
    have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
    have hd1 : deriv (fun x ↦ jacobiSn k x / jacobiDn k x) ξ =
        jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
      have h1 := (hasDerivAt_jacobiSn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hdn
      convert h1.deriv using 1
      field_simp [hdn]
      rw [jacobiSn_sq_sub k ξ, jacobiDn_sq_sub hk ξ]; ring
    rw [hd1, deriv3_jacobiSn_div_jacobiDn hk ξ]
    field_simp [hdn]
    rw [jacobiSn_sq_sub k ξ, jacobiDn_sq_sub hk ξ]
    linear_combination
      -(jacobiCn k ξ * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hc -
      (6 * jacobiCn k ξ) * hg₁
  · intro ξ
    have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
    have hd1 : deriv (fun x ↦ jacobiCn k x / jacobiDn k x) ξ =
        (k - 1) * (k + 1) * jacobiSn k ξ / jacobiDn k ξ ^ 2 := by
      have h1 := (hasDerivAt_jacobiCn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hdn
      convert h1.deriv using 1
      field_simp [hdn]
      rw [jacobiDn_sq_sub hk ξ]; ring
    rw [hd1, deriv3_jacobiCn_div_jacobiDn hk ξ]
    field_simp [hdn]
    rw [jacobiSn_sq_sub k ξ, jacobiDn_sq_sub hk ξ]
    linear_combination
      -((k - 1) * (k + 1) * jacobiSn k ξ *
        (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hc -
      (6 * (k - 1) * (k + 1) * jacobiSn k ξ) * hg₂ -
      (3 * (k - 1) * (k + 1) * jacobiSn k ξ *
        (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2)) * hdiff

/-- Non-vacuity witness for Solution VI at `k = 1 / 2`, `β = 1`, `A = 1`, `B = 1`. -/
theorem mkdvSolutionVI_exists :
    ∃ (k β c g₁₁ g₁₂ g₂₁ g₂₂ A B : ℝ),
      0 < k ∧ k ^ 2 < 1 ∧ 0 < β ∧ 0 < A ∧ 0 < B ∧
      g₁₁ * A ^ 2 + (1 - k ^ 2) * g₁₂ * B ^ 2 = -(1 - k ^ 2) * β ^ 2 ∧
      g₂₁ * A ^ 2 + (1 - k ^ 2) * g₂₂ * B ^ 2 = -(1 - k ^ 2) * β ^ 2 ∧
      c = (5 - 4 * k ^ 2) * β ^ 2 + 6 * (g₁₁ * A ^ 2 + g₁₂ * B ^ 2) ∧
      2 * (g₁₁ - g₂₁) * A ^ 2 + 2 * (g₁₂ - g₂₂) * B ^ 2 = k ^ 2 * β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))
        (fun x t ↦ B * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  refine ⟨1 / 2, 1, -1 / 2, -3 / 4, 0, -3 / 8, -1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionVI_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Private helper for hyperbolic offset-denominator profiles (Solutions VII–VIII) -/

private lemma hypOffset_isCoupledNonlocalMKdV
    {β c g₁₁ g₁₂ g₂₁ g₂₂ A B b α : ℝ} (hB : 0 < B)
    (hc₁ : c - 4 * β ^ 2 = 6 * (g₁₁ + b ^ 2 * g₁₂))
    (hc₂ : c - 4 * β ^ 2 = 6 * (g₂₁ + b ^ 2 * g₂₂))
    (hlin₁ : A * (g₁₁ - g₁₂ * α * b) = -(2 * B + 1) * β ^ 2)
    (hlin₂ : A * (g₂₁ - g₂₂ * α * b) = -(2 * B + 1) * β ^ 2)
    (hquad₁ : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2)
    (hquad₂ : (g₂₁ + α ^ 2 * g₂₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ 1 - A * hypInvProfile B 1 (β * (x - c * t)))
      (fun x t ↦ -b - α * A * hypInvProfile B 1 (β * (x - c * t))) := by
  have hP0 := differentiable_hypInvProfile hB 1
  have hP1 := differentiable_deriv_hypInvProfile hB 1
  have hP2 := differentiable_deriv_deriv_hypInvProfile hB 1
  have hdF1 : deriv (fun ξ ↦ 1 - A * hypInvProfile B 1 ξ) =
      fun ξ ↦ -A * deriv (hypInvProfile B 1) ξ := by
    ext ξ
    rw [deriv_const_sub, deriv_const_mul A (hP0 ξ)]
    ring
  have hdF2 : deriv (deriv (fun ξ ↦ 1 - A * hypInvProfile B 1 ξ)) =
      fun ξ ↦ -A * deriv (deriv (hypInvProfile B 1)) ξ := by
    rw [hdF1]; ext ξ; exact deriv_const_mul (-A) (hP1 ξ)
  have hdH1 : deriv (fun ξ ↦ -b - α * A * hypInvProfile B 1 ξ) =
      fun ξ ↦ -(α * A) * deriv (hypInvProfile B 1) ξ := by
    ext ξ
    rw [deriv_const_sub, deriv_const_mul (α * A) (hP0 ξ)]
    ring
  have hdH2 : deriv (deriv (fun ξ ↦ -b - α * A * hypInvProfile B 1 ξ)) =
      fun ξ ↦ -(α * A) * deriv (deriv (hypInvProfile B 1)) ξ := by
    rw [hdH1]; ext ξ; exact deriv_const_mul (-(α * A)) (hP1 ξ)
  refine isCoupledNonlocalMKdV_of_traveling_wave (ε₁ := 1) (ε₂ := 1)
    (F := fun ξ ↦ 1 - A * hypInvProfile B 1 ξ)
    (H := fun ξ ↦ -b - α * A * hypInvProfile B 1 ξ)
    ((differentiable_const 1).sub ((differentiable_const A).mul hP0)) ?_ ?_
    ((differentiable_const (-b)).sub ((differentiable_const (α * A)).mul hP0)) ?_ ?_
    (fun ξ ↦ by simp only [hypInvProfile_neg, one_mul])
    (fun ξ ↦ by simp only [hypInvProfile_neg, one_mul]) ?_
  · rw [hdF1]; exact (differentiable_const (-A)).mul hP1
  · rw [hdF2]; exact (differentiable_const (-A)).mul hP2
  · rw [hdH1]; exact (differentiable_const (-(α * A))).mul hP1
  · rw [hdH2]; exact (differentiable_const (-(α * A))).mul hP2
  · intro ξ
    have hD : B + cosh (1 * ξ) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (1 * ξ)
    rw [hdF2, hdF1, hdH2, hdH1]
    dsimp only
    rw [deriv_const_mul (-A) (hP2 ξ), deriv_const_mul (-(α * A)) (hP2 ξ),
      deriv_hypInvProfile hB 1 ξ, deriv_deriv_deriv_hypInvProfile hB 1 ξ, hypInvProfile_apply]
    simp only [one_mul]
    refine ⟨?_, ?_⟩
    · field_simp [hD]
      linear_combination
        -(2 * A * cosh ξ * sinh ξ * (B + cosh ξ ^ 2) ^ 2) * hc₁ -
        (24 * A * cosh ξ * sinh ξ * (B + cosh ξ ^ 2)) * hlin₁ +
        (12 * A * cosh ξ * sinh ξ) * hquad₁
    · field_simp [hD]
      linear_combination
        -(2 * α * A * cosh ξ * sinh ξ * (B + cosh ξ ^ 2) ^ 2) * hc₂ -
        (24 * α * A * cosh ξ * sinh ξ * (B + cosh ξ ^ 2)) * hlin₂ +
        (12 * α * A * cosh ξ * sinh ξ) * hquad₂

/-! ### Solution VII (`(5.22)`–`(5.25)`) -/

/-- Solution VII (Eqs. `(5.22)`–`(5.23)`):
`u(x,t) = 1 - A / (B + cosh²(ξ))`, `v(x,t) = α A / (B + cosh²(ξ))` with `ξ = β (x - c t)`
solves `IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionVII_isCoupledNonlocalMKdV
    {β c g₁₁ g₁₂ g₂₁ g₂₂ A B α : ℝ} (hB : 0 < B)
    (hc : c = 4 * β ^ 2 + 6 * g₁₁)
    (hg₂₁ : g₂₁ = g₁₁)
    (hg₂₂ : g₂₂ = g₁₂)
    (hAg : A * g₁₁ = -(2 * B + 1) * β ^ 2)
    (hcomb : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2))
      (fun x t ↦ α * A / (B + cosh (β * (x - c * t)) ^ 2)) := by
  have heq₁ : (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2)) =
      (fun x t ↦ 1 - A * hypInvProfile B 1 (β * (x - c * t))) := by
    ext x t; simp [hypInvProfile_apply, div_eq_mul_inv]
  have heq₂ : (fun x t ↦ α * A / (B + cosh (β * (x - c * t)) ^ 2)) =
      (fun x t ↦ -(0 : ℝ) - (-α) * A * hypInvProfile B 1 (β * (x - c * t))) := by
    ext x t; simp [hypInvProfile_apply]; ring
  rw [heq₁, heq₂]
  refine hypOffset_isCoupledNonlocalMKdV (b := 0) (α := -α) hB ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination hc
  · linear_combination hc - 6 * hg₂₁
  · linear_combination hAg
  · linear_combination hAg + A * hg₂₁
  · linear_combination hcomb
  · linear_combination hcomb + A ^ 2 * (hg₂₁ + α ^ 2 * hg₂₂)

/-- Kink–antikink superposition rewrite (Eqs. `(5.24)`–`(5.25)`) for Solution VII with
`B = sinh Δ ^ 2` and `g₂₂ = g₁₂`. -/
theorem mkdvSolutionVII_superposition
    {β g₁₁ g₁₂ g₂₂ A B α Δ ξ : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A)
    (hB : B = sinh Δ ^ 2) (hg₂₂ : g₂₂ = g₁₂)
    (hcomb : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2) :
    1 - A / (B + cosh ξ ^ 2) =
        1 - (β / √|g₁₁ + α ^ 2 * g₂₂|) * (tanh (ξ + Δ) - tanh (ξ - Δ)) ∧
      α * A / (B + cosh ξ ^ 2) =
        (α * β / √|g₁₁ + α ^ 2 * g₂₂|) * (tanh (ξ + Δ) - tanh (ξ - Δ)) := by
  have hsh : 0 < sinh Δ := sinh_pos_iff.mpr hΔ
  have hsh2 : 0 < sinh (2 * Δ) := sinh_pos_iff.mpr (by linarith)
  have hB1 : B + 1 = cosh Δ ^ 2 := add_one_of_sinh_sq hB
  have hD : B + cosh ξ ^ 2 ≠ 0 := by
    have : 0 ≤ B := by rw [hB]; positivity
    have : 0 < cosh ξ := cosh_pos ξ
    positivity
  have hneg : g₁₁ + α ^ 2 * g₁₂ < 0 := by
    have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
    have hB0 : 0 < B := by rw [hB]; positivity
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
    have hrhs : -4 * B * (B + 1) * β ^ 2 < 0 := by
      have hpos : 0 < 4 * B * (B + 1) * β ^ 2 := by positivity
      linarith
    nlinarith
  have habs : |g₁₁ + α ^ 2 * g₂₂| = -(g₁₁ + α ^ 2 * g₁₂) := by
    rw [hg₂₂, abs_of_neg hneg]
  have hsq : 0 < √|g₁₁ + α ^ 2 * g₂₂| := sqrt_pos.mpr (by linarith)
  have hA_eq : √|g₁₁ + α ^ 2 * g₂₂| * A = β * sinh (2 * Δ) := by
    refine eq_of_sq_eq_of_pos (mul_pos hsq hA) (mul_pos hβ hsh2) ?_
    rw [mul_pow, sq_sqrt (by linarith), habs, sinh_two_mul]
    linear_combination -hcomb + 4 * β ^ 2 * B * hB1 + 4 * β ^ 2 * cosh Δ ^ 2 * hB
  refine ⟨?_, ?_⟩
  · rw [tanh_add_sub_tanh_sub ξ Δ, ← hB]
    field_simp [hD, hsq.ne']; linarith [hA_eq]
  · rw [tanh_add_sub_tanh_sub ξ Δ, ← hB]
    field_simp [hD, hsq.ne']; linear_combination α * hA_eq

/-- Non-vacuity witness for Solution VII at `B = 1`, `β = 1`, `A = 1`, `α = 1`. -/
theorem mkdvSolutionVII_exists :
    ∃ (β c g₁₁ g₁₂ g₂₁ g₂₂ A B α : ℝ),
      0 < β ∧ 0 < A ∧ 0 < B ∧ g₁₁ < 0 ∧
      c = 4 * β ^ 2 + 6 * g₁₁ ∧ g₂₁ = g₁₁ ∧ g₂₂ = g₁₂ ∧
      A * g₁₁ = -(2 * B + 1) * β ^ 2 ∧
      (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2))
        (fun x t ↦ α * A / (B + cosh (β * (x - c * t)) ^ 2)) := by
  refine ⟨1, -14, -3, -5, -3, -5, 1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionVII_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Solution VIII (`(5.26)`–`(5.29)`) -/

/-- Solution VIII (Eqs. `(5.26)`–`(5.27)`, corrected coupling factors):
`u(x,t) = 1 - A / (B + cosh²(ξ))`, `v(x,t) = -b - α A / (B + cosh²(ξ))` with `ξ = β (x - c t)`
solves `IsCoupledNonlocalMKdV`. -/
theorem mkdvSolutionVIII_isCoupledNonlocalMKdV
    {β c g₁₁ g₁₂ g₂₁ g₂₂ A B b α : ℝ} (hB : 0 < B)
    (hc₁ : c - 4 * β ^ 2 = 6 * (g₁₁ + b ^ 2 * g₁₂))
    (hc₂ : c - 4 * β ^ 2 = 6 * (g₂₁ + b ^ 2 * g₂₂))
    (hlin₁ : A * (g₁₁ - g₁₂ * α * b) = -(2 * B + 1) * β ^ 2)
    (hlin₂ : A * (g₂₁ - g₂₂ * α * b) = -(2 * B + 1) * β ^ 2)
    (hquad₁ : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2)
    (hquad₂ : (g₂₁ + α ^ 2 * g₂₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2))
      (fun x t ↦ -b - α * A / (B + cosh (β * (x - c * t)) ^ 2)) := by
  have heq₁ : (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2)) =
      (fun x t ↦ 1 - A * hypInvProfile B 1 (β * (x - c * t))) := by
    ext x t; simp [hypInvProfile_apply, div_eq_mul_inv]
  have heq₂ : (fun x t ↦ -b - α * A / (B + cosh (β * (x - c * t)) ^ 2)) =
      (fun x t ↦ -b - α * A * hypInvProfile B 1 (β * (x - c * t))) := by
    ext x t; simp [hypInvProfile_apply]; ring
  rw [heq₁, heq₂]
  exact hypOffset_isCoupledNonlocalMKdV hB hc₁ hc₂ hlin₁ hlin₂ hquad₁ hquad₂

/-- Kink–antikink superposition rewrite (Eqs. `(5.28)`–`(5.29)`, corrected denominator
`√|g₁₁ + α² g₁₂|`) for Solution VIII with `B = sinh Δ ^ 2`. -/
theorem mkdvSolutionVIII_superposition
    {β g₁₁ g₁₂ A B b α Δ ξ : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hA : 0 < A)
    (hB : B = sinh Δ ^ 2)
    (hquad₁ : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2) :
    1 - A / (B + cosh ξ ^ 2) =
        1 - (β / √|g₁₁ + α ^ 2 * g₁₂|) * (tanh (ξ + Δ) - tanh (ξ - Δ)) ∧
      -b - α * A / (B + cosh ξ ^ 2) =
        -b - (α * β / √|g₁₁ + α ^ 2 * g₁₂|) * (tanh (ξ + Δ) - tanh (ξ - Δ)) := by
  simpa using mkdvSolutionVII_superposition (g₂₂ := g₁₂) hΔ hβ hA hB rfl hquad₁

/-- Non-vacuity witness for Solution VIII at `B = 1`, `β = 1`, `A = 1`, `b = 1`, `α = 2`. -/
theorem mkdvSolutionVIII_exists :
    ∃ (β c g₁₁ g₁₂ g₂₁ g₂₂ A B b α : ℝ),
      0 < β ∧ 0 < A ∧ 0 < B ∧ 0 < b ∧
      c - 4 * β ^ 2 = 6 * (g₁₁ + b ^ 2 * g₁₂) ∧
      c - 4 * β ^ 2 = 6 * (g₂₁ + b ^ 2 * g₂₂) ∧
      A * (g₁₁ - g₁₂ * α * b) = -(2 * B + 1) * β ^ 2 ∧
      A * (g₂₁ - g₂₂ * α * b) = -(2 * B + 1) * β ^ 2 ∧
      (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2 ∧
      (g₂₁ + α ^ 2 * g₂₂) * A ^ 2 = -4 * B * (B + 1) * β ^ 2 ∧
      IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦ 1 - A / (B + cosh (β * (x - c * t)) ^ 2))
        (fun x t ↦ -b - α * A / (B + cosh (β * (x - c * t)) ^ 2)) := by
  refine ⟨1, -29, -14 / 3, -5 / 6, -14 / 3, -5 / 6, 1, 1, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact mkdvSolutionVIII_isCoupledNonlocalMKdV (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2209_06976
