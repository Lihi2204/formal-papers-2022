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
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod

import Papers.arxiv_2209_06976.EllipticCalculus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superposed Periodic Kink and Pulse Solutions (Solutions VIII–XIV)

This module formalizes the first seven superposed periodic kink and pulse solutions
(Solutions VIII–XIV, Eqs. `(2.22)`–`(2.36a)`) of the coupled Ablowitz–Musslimani nonlocal
nonlinear Schrödinger system from Section 2.2 of Khare–Saxena (`arXiv:2209.06976v1`), together
with their rationalized sum-and-difference superposition rewrites and their hyperbolic limits
(`k → 1⁻`, corresponding to elliptic parameter `m = k² → 1`).

## Main declarations

* `Papers.arxiv_2209_06976.ellCnProfile`, `Papers.arxiv_2209_06976.ellDnProfile`,
  `Papers.arxiv_2209_06976.ellSnProfile`, `Papers.arxiv_2209_06976.ellSnDnProfile`,
  `Papers.arxiv_2209_06976.ellSnCnProfile`, `Papers.arxiv_2209_06976.ellCnDnProfile`:
  the six rational Jacobi elliptic spatial profiles with denominator `1 + B * cn(β x, k)²`.
* `Papers.arxiv_2209_06976.solutionVIII_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionVIII_superposition_amp`,
  `Papers.arxiv_2209_06976.solutionVIII_superposition`,
  `Papers.arxiv_2209_06976.solutionVIII_nonempty`: Solution VIII (`(2.22)`–`(2.24)`).
* `Papers.arxiv_2209_06976.solutionIX_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionIX_superposition_amp`,
  `Papers.arxiv_2209_06976.solutionIX_superposition`,
  `Papers.arxiv_2209_06976.solutionIX_nonempty`: Solution IX (`(2.54)`–`(2.56)`).
* `Papers.arxiv_2209_06976.solutionX_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionX_superposition`,
  `Papers.arxiv_2209_06976.solutionX_nonempty`: Solution X (`(2.16)`–`(2.18a)`).
* `Papers.arxiv_2209_06976.solutionXI_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionXI_superposition`,
  `Papers.arxiv_2209_06976.solutionXI_nonempty`: Solution XI (`(2.29)`–`(2.31a)`).
* `Papers.arxiv_2209_06976.tendsto_ellCnProfile_nhdsLT_one`,
  `Papers.arxiv_2209_06976.tendsto_ellDnProfile_nhdsLT_one`,
  `Papers.arxiv_2209_06976.tendsto_ellSnDnProfile_nhdsLT_one`,
  `Papers.arxiv_2209_06976.tendsto_ellSnCnProfile_nhdsLT_one`,
  `Papers.arxiv_2209_06976.solutionsVIII_to_XI_hyperbolic_params`,
  `Papers.arxiv_2209_06976.solutionsVIII_to_XI_hyperbolic_params_tendsto`:
  hyperbolic limit `k → 1⁻` of Solutions VIII–XI to Hyperbolic Solution VI.
* `Papers.arxiv_2209_06976.solutionXII_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionXII_superposition`,
  `Papers.arxiv_2209_06976.solutionXII_nonempty`: Solution XII (`(2.32)`–`(2.32b)`).
* `Papers.arxiv_2209_06976.solutionXIII_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionXIII_superposition`,
  `Papers.arxiv_2209_06976.solutionXIII_nonempty`: Solution XIII (`(2.36)`–`(2.38a)`).
* `Papers.arxiv_2209_06976.tendsto_ellSnProfile_nhdsLT_one`,
  `Papers.arxiv_2209_06976.solutionsXII_to_XIII_hyperbolic_params`,
  `Papers.arxiv_2209_06976.solutionsXII_to_XIII_hyperbolic_params_tendsto`:
  hyperbolic limit `k → 1⁻` of Solutions XII–XIII to Hyperbolic Solution V.
* `Papers.arxiv_2209_06976.solutionXIV_isCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.solutionXIV_superposition`,
  `Papers.arxiv_2209_06976.tendsto_ellCnDnProfile_nhdsLT_one`,
  `Papers.arxiv_2209_06976.solutionXIV_tendsto_hyperbolicIII`,
  `Papers.arxiv_2209_06976.solutionXIV_nonempty`,
  `Papers.arxiv_2209_06976.jacobiShiftParam_half_legendreK_div_two_pos`:
  Solution XIV (`(2.33)`–`(2.36a)`), its hyperbolic limit `k → 1⁻` to Hyperbolic Solution III,
  and half-quarter-period shift witness.

## Source correspondence

* `main.tex` (v1), Section 2.2 (with `m = k²`):
  - Eqs. `(2.22)`–`(2.24)`: Solution VIII.
  - Eqs. `(2.54)`–`(2.56)`: Solution IX.
  - Eqs. `(2.16)`–`(2.18a)`: Solution X.
  - Eqs. `(2.29)`–`(2.31a)`: Solution XI.
  - Eqs. `(2.32)`–`(2.33a)`: Solution XII.
  - Eqs. `(2.36)`–`(2.38a)`: Solution XIII.
  - Eqs. `(2.33)`–`(2.36a)`: Solution XIV.

## Formalization Notes

* Eq. `(2.24)` (Solution VIII): swaps `g₂₁ ↔ g₁₁` and `|g₁₂| ↔ |g₂₂|` in the square-root
  prefactors; from `(2.23)` and `B = m sn²(Δ)/dn²(Δ)`, exact prefactors use `√(2 g₁₁)` and
  `√(2 |g₂₂|)`.
* Eq. `(2.55)` (Solution IX): prints `g₂₁ D²` instead of `g₁₂ D²`.
* Eq. `(2.30)` (Solution XI): omits `β²` in `g₁₁ A²`, includes an extraneous factor `m` on
  the left-hand sides of `g₁₂ D²` and `g₂₂ D²`, and misprints the polynomials for `g₂₁ A²` and
  `g₂₂ D²` (exact relations `[m - (1 - m)B] g₂₁ A² = 6(B + 1)[m + (1 - m)B²] β²` and
  `[m - (1 - m)B] g₂₂ D² = -2 B[m - 4(1 - m)B - 3(1 - m)B²] β²`).
* Eq. `(2.33a)` (Solution XII): omits `β²` in `g₁₁ A²` and `g₂₁ A²` and prints `(1 - m) B`
  instead of `(1 - m) B²` in `B g₁₂ D² = -6[m + (1 - m) B²] β²`.
* Eq. `(2.37)` (Solution XIII): prints `[(5m - 4)B + 6] β²` instead of `[(5m - 4)B + 6m] β²`
  in `B ω₁`, and omits `B³ β²` in the trailing term of `B g₂₂ D²`.
* Eq. `(2.34)` (Solution XIV): swaps `g₂₁ A² ↔ g₂₂ D²` (with an extraneous `B` and `2`
  instead of `6` in `g₂₁ A²`), flips `m + (1 - m) B²` to `m - (1 - m) B²` in `m g₁₂ D²`, omits
  `β²` in `m g₁₁ A²`, and reverses the sign of the `B³` term in `m g₁₁ A²`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real Filter
open scoped Topology

/-! ### Rational Jacobi elliptic profiles and derivative scaling -/

/-- Even rational profile `x ↦ cn(β x, k) / (1 + B cn(β x, k)²)`. -/
@[expose] noncomputable def ellCnProfile (k B β x : ℝ) : ℝ :=
  jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2)

/-- Unapplied function identity for `ellCnProfile`. -/
theorem ellCnProfile_def (k B β : ℝ) :
    ellCnProfile k B β = fun x ↦ jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Evaluation lemma for `ellCnProfile`. -/
@[simp] theorem ellCnProfile_apply (k B β x : ℝ) :
    ellCnProfile k B β x = jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Even parity of `ellCnProfile`. -/
theorem ellCnProfile_neg (k B β x : ℝ) : ellCnProfile k B β (-x) = ellCnProfile k B β x := by
  simp only [ellCnProfile_apply, mul_neg, jacobiCn_neg]

/-- Even rational profile `x ↦ dn(β x, k) / (1 + B cn(β x, k)²)`. -/
@[expose] noncomputable def ellDnProfile (k B β x : ℝ) : ℝ :=
  jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2)

/-- Unapplied function identity for `ellDnProfile`. -/
theorem ellDnProfile_def (k B β : ℝ) :
    ellDnProfile k B β = fun x ↦ jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Evaluation lemma for `ellDnProfile`. -/
@[simp] theorem ellDnProfile_apply (k B β x : ℝ) :
    ellDnProfile k B β x = jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Even parity of `ellDnProfile`. -/
theorem ellDnProfile_neg (k B β x : ℝ) : ellDnProfile k B β (-x) = ellDnProfile k B β x := by
  simp only [ellDnProfile_apply, mul_neg, jacobiDn_neg, jacobiCn_neg]

/-- Odd rational profile `x ↦ sn(β x, k) / (1 + B cn(β x, k)²)`. -/
@[expose] noncomputable def ellSnProfile (k B β x : ℝ) : ℝ :=
  jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2)

/-- Unapplied function identity for `ellSnProfile`. -/
theorem ellSnProfile_def (k B β : ℝ) :
    ellSnProfile k B β = fun x ↦ jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Evaluation lemma for `ellSnProfile`. -/
@[simp] theorem ellSnProfile_apply (k B β x : ℝ) :
    ellSnProfile k B β x = jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Odd parity of `ellSnProfile`. -/
theorem ellSnProfile_neg (k B β x : ℝ) : ellSnProfile k B β (-x) = -ellSnProfile k B β x := by
  simp only [ellSnProfile_apply, mul_neg, jacobiSn_neg, jacobiCn_neg, neg_div]

/-- Odd rational profile `x ↦ sn(β x, k) dn(β x, k) / (1 + B cn(β x, k)²)`. -/
@[expose] noncomputable def ellSnDnProfile (k B β x : ℝ) : ℝ :=
  jacobiSn k (β * x) * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2)

/-- Unapplied function identity for `ellSnDnProfile`. -/
theorem ellSnDnProfile_def (k B β : ℝ) : ellSnDnProfile k B β =
    fun x ↦ jacobiSn k (β * x) * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Evaluation lemma for `ellSnDnProfile`. -/
@[simp] theorem ellSnDnProfile_apply (k B β x : ℝ) : ellSnDnProfile k B β x =
    jacobiSn k (β * x) * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Odd parity of `ellSnDnProfile`. -/
theorem ellSnDnProfile_neg (k B β x : ℝ) : ellSnDnProfile k B β (-x) = -ellSnDnProfile k B β x := by
  simp only [ellSnDnProfile_apply, mul_neg, jacobiSn_neg, jacobiDn_neg, jacobiCn_neg, neg_mul,
    neg_div]

/-- Odd rational profile `x ↦ sn(β x, k) cn(β x, k) / (1 + B cn(β x, k)²)`. -/
@[expose] noncomputable def ellSnCnProfile (k B β x : ℝ) : ℝ :=
  jacobiSn k (β * x) * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2)

/-- Unapplied function identity for `ellSnCnProfile`. -/
theorem ellSnCnProfile_def (k B β : ℝ) : ellSnCnProfile k B β =
    fun x ↦ jacobiSn k (β * x) * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Evaluation lemma for `ellSnCnProfile`. -/
@[simp] theorem ellSnCnProfile_apply (k B β x : ℝ) : ellSnCnProfile k B β x =
    jacobiSn k (β * x) * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Odd parity of `ellSnCnProfile`. -/
theorem ellSnCnProfile_neg (k B β x : ℝ) : ellSnCnProfile k B β (-x) = -ellSnCnProfile k B β x := by
  simp only [ellSnCnProfile_apply, mul_neg, jacobiSn_neg, jacobiCn_neg, neg_mul, neg_div]

/-- Even rational profile `x ↦ cn(β x, k) dn(β x, k) / (1 + B cn(β x, k)²)`. -/
@[expose] noncomputable def ellCnDnProfile (k B β x : ℝ) : ℝ :=
  jacobiCn k (β * x) * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2)

/-- Unapplied function identity for `ellCnDnProfile`. -/
theorem ellCnDnProfile_def (k B β : ℝ) : ellCnDnProfile k B β =
    fun x ↦ jacobiCn k (β * x) * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Evaluation lemma for `ellCnDnProfile`. -/
@[simp] theorem ellCnDnProfile_apply (k B β x : ℝ) : ellCnDnProfile k B β x =
    jacobiCn k (β * x) * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) := rfl
/-- Even parity of `ellCnDnProfile`. -/
theorem ellCnDnProfile_neg (k B β x : ℝ) : ellCnDnProfile k B β (-x) = ellCnDnProfile k B β x := by
  simp only [ellCnDnProfile_apply, mul_neg, jacobiCn_neg, jacobiDn_neg]

private lemma jacobiSn_sq_sub (k u : ℝ) : jacobiSn k u ^ 2 = 1 - jacobiCn k u ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k u

private lemma jacobiDn_sq_sub {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k u ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k u ^ 2 := by
  linear_combination jacobiDn_sq hk.le u - k ^ 2 * jacobiSn_sq_sub k u

private lemma ellDenom_ne_zero {B : ℝ} (hB : 0 < B) (k u : ℝ) :
    B * jacobiCn k u ^ 2 + 1 ≠ 0 := by
  have h1 : 0 ≤ jacobiCn k u ^ 2 := sq_nonneg _
  positivity

private lemma diff_const_mul_comp {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * F (β * x)) :=
  (differentiable_const c).mul (hF.comp (differentiable_id.const_mul β))

private lemma diff_deriv_const_mul_comp {F : ℝ → ℝ} (hF0 : Differentiable ℝ F)
    (hF1 : Differentiable ℝ (deriv F)) (c β : ℝ) :
    Differentiable ℝ (deriv (fun x ↦ c * F (β * x))) := by
  have h1 : deriv (fun x ↦ c * F (β * x)) = fun x ↦ c * β * deriv F (β * x) := funext fun x ↦ by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (((hF0 (β * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul β)).const_mul c).deriv
  rw [h1]; exact diff_const_mul_comp hF1 (c * β) β

private lemma deriv2_const_mul_comp {F : ℝ → ℝ} (hF0 : Differentiable ℝ F)
    (hF1 : Differentiable ℝ (deriv F)) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * F (β * ξ))) x = c * β ^ 2 * deriv (deriv F) (β * x) := by
  have h1 : deriv (fun ξ ↦ c * F (β * ξ)) = fun ξ ↦ c * deriv (fun y ↦ F (β * y)) ξ :=
    funext fun ξ ↦ deriv_const_mul c ((hF0 (β * ξ)).hasDerivAt.comp ξ
      ((hasDerivAt_id ξ).const_mul β)).differentiableAt
  rw [h1, deriv_const_mul c (by
    have hd : deriv (fun y ↦ F (β * y)) = fun y ↦ β * deriv F (β * y) := funext fun y ↦ by
      simpa [Function.comp_def, mul_comm] using
        ((hF0 (β * y)).hasDerivAt.comp y ((hasDerivAt_id y).const_mul β)).deriv
    rw [hd]; exact diff_const_mul_comp hF1 β β x), deriv2_comp_mul F hF0 hF1 β x]
  ring

private lemma diff_ellCn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * ellCnProfile k B β x) ∧
      Differentiable ℝ (deriv (fun x ↦ c * ellCnProfile k B β x)) := by
  rw [ellCnProfile_def]
  exact ⟨diff_const_mul_comp (differentiable_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB) c β,
    diff_deriv_const_mul_comp (differentiable_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB) c β⟩

private lemma diff_ellDn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * ellDnProfile k B β x) ∧
      Differentiable ℝ (deriv (fun x ↦ c * ellDnProfile k B β x)) := by
  rw [ellDnProfile_def]
  exact ⟨diff_const_mul_comp (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β,
    diff_deriv_const_mul_comp (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β⟩

private lemma diff_ellSn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * ellSnProfile k B β x) ∧
      Differentiable ℝ (deriv (fun x ↦ c * ellSnProfile k B β x)) := by
  rw [ellSnProfile_def]
  exact ⟨diff_const_mul_comp (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB) c β,
    diff_deriv_const_mul_comp (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB) c β⟩

private lemma diff_ellSnDn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * ellSnDnProfile k B β x) ∧
      Differentiable ℝ (deriv (fun x ↦ c * ellSnDnProfile k B β x)) := by
  rw [ellSnDnProfile_def]
  exact ⟨diff_const_mul_comp
      (differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β,
    diff_deriv_const_mul_comp
      (differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β⟩

private lemma diff_ellSnCn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * ellSnCnProfile k B β x) ∧
      Differentiable ℝ (deriv (fun x ↦ c * ellSnCnProfile k B β x)) := by
  rw [ellSnCnProfile_def]
  exact ⟨diff_const_mul_comp
      (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB) c β,
    diff_deriv_const_mul_comp
      (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB) c β⟩

private lemma diff_ellCnDn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β : ℝ) :
    Differentiable ℝ (fun x ↦ c * ellCnDnProfile k B β x) ∧
      Differentiable ℝ (deriv (fun x ↦ c * ellCnDnProfile k B β x)) := by
  rw [ellCnDnProfile_def]
  exact ⟨diff_const_mul_comp
      (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β,
    diff_deriv_const_mul_comp
      (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β⟩

private lemma deriv2_ellCn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * ellCnProfile k B β ξ)) x =
      c * β ^ 2 * (jacobiCn k (β * x) *
        (2 * B ^ 2 * jacobiCn k (β * x) ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k (β * x) ^ 4 -
          2 * B ^ 2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 2 * B ^ 2 * jacobiCn k (β * x) ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 4 * k ^ 2 - 12 * B * jacobiCn k (β * x) ^ 2 * k ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 2 + 6 * B * k ^ 2 - 6 * B -
          2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 2 * k ^ 2 - 1) /
        (B * jacobiCn k (β * x) ^ 2 + 1) ^ 3) := by
  rw [ellCnProfile_def,
    deriv2_const_mul_comp (differentiable_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB) c β x,
    deriv2_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB (β * x)]

private lemma deriv2_ellDn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * ellDnProfile k B β ξ)) x =
      c * β ^ 2 * (jacobiDn k (β * x) *
        (5 * B ^ 2 * jacobiCn k (β * x) ^ 4 * k ^ 2 - 4 * B ^ 2 * jacobiCn k (β * x) ^ 4 -
          6 * B ^ 2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k (β * x) ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 4 * k ^ 2 - 10 * B * jacobiCn k (β * x) ^ 2 * k ^ 2 +
          4 * B * jacobiCn k (β * x) ^ 2 + 2 * B * k ^ 2 - 2 * B -
          2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + k ^ 2) /
        (B * jacobiCn k (β * x) ^ 2 + 1) ^ 3) := by
  rw [ellDnProfile_def,
    deriv2_const_mul_comp (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β x,
    deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x)]

private lemma deriv2_ellSn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * ellSnProfile k B β ξ)) x =
      c * β ^ 2 * (jacobiSn k (β * x) *
        (5 * B ^ 2 * jacobiCn k (β * x) ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k (β * x) ^ 4 -
          6 * B ^ 2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k (β * x) ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 4 * k ^ 2 - 10 * B * jacobiCn k (β * x) ^ 2 * k ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 2 + 2 * B * k ^ 2 - 2 * B -
          2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + k ^ 2 - 1) /
        (B * jacobiCn k (β * x) ^ 2 + 1) ^ 3) := by
  rw [ellSnProfile_def,
    deriv2_const_mul_comp (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB) c β x,
    deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq hk hB (β * x)]

private lemma deriv2_ellSnDn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * ellSnDnProfile k B β ξ)) x =
      c * β ^ 2 * (jacobiDn k (β * x) * jacobiSn k (β * x) *
        (2 * B ^ 2 * jacobiCn k (β * x) ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k (β * x) ^ 4 -
          6 * B ^ 2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k (β * x) ^ 2 +
          2 * B * jacobiCn k (β * x) ^ 4 * k ^ 2 - 12 * B * jacobiCn k (β * x) ^ 2 * k ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 2 + 2 * B * k ^ 2 - 2 * B -
          6 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 2 * k ^ 2 - 1) /
        (B * jacobiCn k (β * x) ^ 2 + 1) ^ 3) := by
  rw [ellSnDnProfile_def,
    deriv2_const_mul_comp
      (differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β x,
    deriv2_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x)]

private lemma deriv2_ellSnCn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * ellSnCnProfile k B β ξ)) x =
      c * β ^ 2 * (jacobiCn k (β * x) * jacobiSn k (β * x) *
        (B ^ 2 * jacobiCn k (β * x) ^ 4 * k ^ 2 - 2 * B ^ 2 * jacobiCn k (β * x) ^ 2 * k ^ 2 +
          2 * B ^ 2 * jacobiCn k (β * x) ^ 2 + 2 * B * jacobiCn k (β * x) ^ 4 * k ^ 2 -
          10 * B * jacobiCn k (β * x) ^ 2 * k ^ 2 + 4 * B * jacobiCn k (β * x) ^ 2 +
          6 * B * k ^ 2 - 6 * B - 6 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 5 * k ^ 2 - 4) /
        (B * jacobiCn k (β * x) ^ 2 + 1) ^ 3) := by
  rw [ellSnCnProfile_def,
    deriv2_const_mul_comp
      (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB) c β x,
    deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk hB (β * x)]

private lemma deriv2_ellCnDn {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (c β x : ℝ) :
    deriv (deriv (fun ξ ↦ c * ellCnDnProfile k B β ξ)) x =
      c * β ^ 2 * (jacobiCn k (β * x) * jacobiDn k (β * x) *
        (B ^ 2 * jacobiCn k (β * x) ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k (β * x) ^ 4 -
          2 * B ^ 2 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 2 * B ^ 2 * jacobiCn k (β * x) ^ 2 +
          2 * B * jacobiCn k (β * x) ^ 4 * k ^ 2 - 10 * B * jacobiCn k (β * x) ^ 2 * k ^ 2 +
          6 * B * jacobiCn k (β * x) ^ 2 + 6 * B * k ^ 2 - 6 * B -
          6 * jacobiCn k (β * x) ^ 2 * k ^ 2 + 5 * k ^ 2 - 1) /
        (B * jacobiCn k (β * x) ^ 2 + 1) ^ 3) := by
  rw [ellCnDnProfile_def,
    deriv2_const_mul_comp
      (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB)
      (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB) c β x,
    deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk hB (β * x)]

/-! ### Solution VIII (`(2.22)`–`(2.24)`) -/

/-- Solution VIII (Eqs. `(2.22)`–`(2.23)`): coupled rational `cn` and `sn dn` wave solution. -/
theorem solutionVIII_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : ω₁ = (2 * k ^ 2 - 1) * β ^ 2) (hω₂ : ω₂ = (2 * k ^ 2 - 1) * β ^ 2)
    (hg₁₁ : g₁₁ * A ^ 2 = 2 * (B + 1) * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = -6 * B * β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = 6 * (B + 1) * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
    (hg₂₂ : g₂₂ * D ^ 2 = -2 * B * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnDnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := -1)
    (diff_ellCn hk hB A β).1 (diff_ellCn hk hB A β).2
    (diff_ellSnDn hk hB D β).1 (diff_ellSnDn hk hB D β).2
    (fun x ↦ by rw [ellCnProfile_neg]; ring) (fun x ↦ by rw [ellSnDnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellCn hk hB A β x]; simp only [ellCnProfile_apply, ellSnDnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiCn k (β * x) * A * hω₁ -
      jacobiCn k (β * x) ^ 3 * A * hg₁₁ + (1 - jacobiCn k (β * x) ^ 2) *
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) * A * hg₁₂)
  · rw [deriv2_ellSnDn hk hB D β x]; simp only [ellCnProfile_apply, ellSnDnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    linear_combination
      -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiSn k (β * x) * jacobiDn k (β * x) * D * hω₂ -
      jacobiCn k (β * x) ^ 2 * jacobiSn k (β * x) * jacobiDn k (β * x) * D * hg₂₁ +
      (1 - jacobiCn k (β * x) ^ 2) * (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) *
        jacobiSn k (β * x) * jacobiDn k (β * x) * D * hg₂₂)

/-- Amplitude superposition rewrite for Solution VIII (`(2.22)` → `(2.24)`). -/
theorem solutionVIII_superposition_amp {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k Δ ≠ 0) (hsn : jacobiSn k Δ ≠ 0) :
    A * ellCnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) *
          (jacobiCn k (β * x + Δ) + jacobiCn k (β * x - Δ)) ∧
      D * ellSnDnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ / (2 * jacobiSn k Δ) *
          (jacobiCn k (β * x - Δ) - jacobiCn k (β * x + Δ)) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 :=
    (one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  refine ⟨?_, ?_⟩
  · rw [jacobiCn_add_jacobiCn_sub hk (β * x) Δ, ellCnProfile_apply]; field_simp [hcn, hdn, hden]
  · rw [jacobiCn_sub_sub_jacobiCn_add hk (β * x) Δ, ellSnDnProfile_apply]
    field_simp [hsn, hdn, hden]

/-- Square-root coupling superposition rewrite for Solution VIII (corrected Eq. `(2.24)`). -/
theorem solutionVIII_superposition {k Δ A D β g₁₁ g₂₂ x : ℝ} (hk : k ^ 2 < 1)
    (hβ : 0 ≤ β) (hg₁₁ : 0 < g₁₁) (hg₂₂ : g₂₂ < 0)
    (hA_sign : 0 ≤ A * jacobiCn k Δ) (hD_sign : 0 ≤ D * jacobiSn k Δ)
    (hcn : jacobiCn k Δ ≠ 0) (hsn : jacobiSn k Δ ≠ 0)
    (hgA : g₁₁ * A ^ 2 =
      2 * (jacobiShiftParam k Δ + 1) * (k ^ 2 - (1 - k ^ 2) * jacobiShiftParam k Δ) * β ^ 2)
    (hgD : g₂₂ * D ^ 2 = -2 * jacobiShiftParam k Δ * β ^ 2) :
    A * ellCnProfile k (jacobiShiftParam k Δ) β x =
        √(k ^ 2 / (2 * g₁₁)) * β * (jacobiCn k (β * x + Δ) + jacobiCn k (β * x - Δ)) ∧
      D * ellSnDnProfile k (jacobiShiftParam k Δ) β x =
        √(k ^ 2 / (2 * |g₂₂|)) * β * (jacobiCn k (β * x - Δ) - jacobiCn k (β * x + Δ)) := by
  obtain ⟨hu, hv⟩ := solutionVIII_superposition_amp (A := A) (D := D) (β := β) (x := x) hk hcn hsn
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hdn_sq : jacobiDn k Δ ^ 2 = 1 - k ^ 2 * jacobiSn k Δ ^ 2 := jacobiDn_sq hk.le Δ
  have hpyth : jacobiSn k Δ ^ 2 + jacobiCn k Δ ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k Δ
  refine ⟨?_, ?_⟩
  · rw [hu]; congr 1
    have hsqA : (A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ)) ^ 2 =
        (√(k ^ 2 / (2 * g₁₁)) * β) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity)]
      rw [jacobiShiftParam_def] at hgA
      field_simp [hg₁₁.ne', hcn, hdn] at hgA ⊢
      rw [hdn_sq] at hgA
      linear_combination hgA - 2 * k ^ 2 * β ^ 2 * hpyth
    have hnonnegA : 0 ≤ A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) := by
      rw [show A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) =
        (A * jacobiCn k Δ) * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ ^ 2) by field_simp [hcn]]
      positivity
    exact (sq_eq_sq₀ hnonnegA (by positivity)).mp hsqA
  · rw [hv]; congr 1
    have habs : |g₂₂| = -g₂₂ := abs_of_neg hg₂₂
    have hsqD : (D * jacobiDn k Δ / (2 * jacobiSn k Δ)) ^ 2 =
        (√(k ^ 2 / (2 * |g₂₂|)) * β) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), habs]
      rw [jacobiShiftParam_def] at hgD
      field_simp [hg₂₂.ne, neg_ne_zero.mpr hg₂₂.ne, hsn, hdn] at hgD ⊢
      linear_combination hgD
    have hnonnegD : 0 ≤ D * jacobiDn k Δ / (2 * jacobiSn k Δ) := by
      rw [show D * jacobiDn k Δ / (2 * jacobiSn k Δ) =
        (D * jacobiSn k Δ) * jacobiDn k Δ / (2 * jacobiSn k Δ ^ 2) by field_simp [hsn]]
      have hdn_pos : 0 < jacobiDn k Δ := jacobiDn_pos hk Δ
      positivity
    exact (sq_eq_sq₀ hnonnegD (by positivity)).mp hsqD

/-- Non-vacuity witness for Solution VIII (`k = 1/2, B = 1, β = 1`). -/
theorem solutionVIII_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnDnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -1 / 2, -1 / 2, -2, -6, -6, -2, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionVIII_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Solution IX (`(2.54)`–`(2.56)`) -/

/-- Solution IX (Eqs. `(2.54)`–`(2.55)` with `g₁₂ D²` corrected): coupled `dn` and `sn cn` wave
solution. -/
theorem solutionIX_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : ω₁ = (2 - k ^ 2) * β ^ 2) (hω₂ : ω₂ = (2 - k ^ 2) * β ^ 2)
    (hg₁₁ : g₁₁ * A ^ 2 = 2 * (1 + B) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = -6 * B * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = 6 * (1 + B) * β ^ 2)
    (hg₂₂ : g₂₂ * D ^ 2 = -2 * B * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellDnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnCnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := -1)
    (diff_ellDn hk hB A β).1 (diff_ellDn hk hB A β).2
    (diff_ellSnCn hk hB D β).1 (diff_ellSnCn hk hB D β).2
    (fun x ↦ by rw [ellDnProfile_neg]; ring) (fun x ↦ by rw [ellSnCnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellDn hk hB A β x]; simp only [ellDnProfile_apply, ellSnCnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiDn k (β * x) * A * hω₁ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) * jacobiDn k (β * x) * A * hg₁₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) ^ 2 * jacobiDn k (β * x) * A * hg₁₂)
  · rw [deriv2_ellSnCn hk hB D β x]; simp only [ellDnProfile_apply, ellSnCnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    linear_combination
      -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiSn k (β * x) * jacobiCn k (β * x) * D * hω₂ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) *
        jacobiSn k (β * x) * jacobiCn k (β * x) * D * hg₂₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) ^ 3 * jacobiSn k (β * x) * D * hg₂₂)

/-- Amplitude superposition rewrite for Solution IX (`(2.54)` → `(2.56)`). -/
theorem solutionIX_superposition_amp {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hk0 : k ≠ 0) (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) :
    A * ellDnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ / 2 * (jacobiDn k (β * x + Δ) + jacobiDn k (β * x - Δ)) ∧
      D * ellSnCnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiSn k Δ * jacobiCn k Δ) *
          (jacobiDn k (β * x - Δ) - jacobiDn k (β * x + Δ)) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 :=
    (one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  refine ⟨?_, ?_⟩
  · rw [jacobiDn_add_jacobiDn_sub hk (β * x) Δ, ellDnProfile_apply]; field_simp [hdn, hden]
  · rw [jacobiDn_sub_sub_jacobiDn_add hk (β * x) Δ, ellSnCnProfile_apply]
    field_simp [hk0, hsn, hcn, hdn, hden]

/-- Square-root coupling superposition rewrite for Solution IX (Eq. `(2.56)`). -/
theorem solutionIX_superposition {k Δ A D β g₁₁ g₂₂ x : ℝ} (hk : k ^ 2 < 1)
    (hk0 : k ≠ 0) (hβ : 0 ≤ β) (hg₁₁ : 0 < g₁₁) (hg₂₂ : g₂₂ < 0)
    (hA : 0 ≤ A) (hD_sign : 0 ≤ D * jacobiSn k Δ * jacobiCn k Δ)
    (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0)
    (hgA : g₁₁ * A ^ 2 = 2 * (1 + jacobiShiftParam k Δ) * β ^ 2)
    (hgD : g₂₂ * D ^ 2 =
      -2 * jacobiShiftParam k Δ * (k ^ 2 - (1 - k ^ 2) * jacobiShiftParam k Δ) * β ^ 2) :
    A * ellDnProfile k (jacobiShiftParam k Δ) β x =
        β / √(2 * g₁₁) * (jacobiDn k (β * x + Δ) + jacobiDn k (β * x - Δ)) ∧
      D * ellSnCnProfile k (jacobiShiftParam k Δ) β x =
        β / √(2 * |g₂₂|) * (jacobiDn k (β * x - Δ) - jacobiDn k (β * x + Δ)) := by
  obtain ⟨hu, hv⟩ :=
    solutionIX_superposition_amp (A := A) (D := D) (β := β) (x := x) hk hk0 hsn hcn
  have hdn_pos : 0 < jacobiDn k Δ := jacobiDn_pos hk Δ
  have hdn : jacobiDn k Δ ≠ 0 := hdn_pos.ne'
  have hdn_sq : jacobiDn k Δ ^ 2 = 1 - k ^ 2 * jacobiSn k Δ ^ 2 := jacobiDn_sq hk.le Δ
  have hpyth : jacobiSn k Δ ^ 2 + jacobiCn k Δ ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k Δ
  refine ⟨?_, ?_⟩
  · rw [hu]; congr 1
    have hsqA : (A * jacobiDn k Δ / 2) ^ 2 = (β / √(2 * g₁₁)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, sq_sqrt (by positivity)]
      rw [jacobiShiftParam_def] at hgA
      field_simp [hg₁₁.ne', hdn] at hgA ⊢
      linear_combination hgA + 2 * β ^ 2 * hdn_sq
    have hnonnegA : 0 ≤ A * jacobiDn k Δ / 2 := by positivity
    exact (sq_eq_sq₀ hnonnegA (by positivity)).mp hsqA
  · rw [hv]; congr 1
    have habs : |g₂₂| = -g₂₂ := abs_of_neg hg₂₂
    have hgD' : g₂₂ * D ^ 2 * jacobiDn k Δ ^ 4 =
        -2 * k ^ 4 * jacobiSn k Δ ^ 2 * jacobiCn k Δ ^ 2 * β ^ 2 := by
      rw [jacobiShiftParam_def] at hgD
      field_simp [hdn] at hgD
      linear_combination hgD + 2 * k ^ 4 * jacobiSn k Δ ^ 2 * β ^ 2 * (hpyth - hdn_sq)
    have hsqD : (D * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiSn k Δ * jacobiCn k Δ)) ^ 2 =
        (β / √(2 * |g₂₂|)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), habs]
      field_simp [hg₂₂.ne, neg_ne_zero.mpr hg₂₂.ne, hk0, hsn, hcn]
      linear_combination hgD'
    have hnonnegD : 0 ≤ D * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiSn k Δ * jacobiCn k Δ) := by
      rw [show D * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiSn k Δ * jacobiCn k Δ) =
        (D * jacobiSn k Δ * jacobiCn k Δ) * jacobiDn k Δ ^ 2 /
          (2 * k ^ 2 * jacobiSn k Δ ^ 2 * jacobiCn k Δ ^ 2) by field_simp [hk0, hsn, hcn]]
      positivity
    exact (sq_eq_sq₀ hnonnegD (by positivity)).mp hsqD

/-- Non-vacuity witness for Solution IX (`k = 1/2, B = 1, β = 1`). -/
theorem solutionIX_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellDnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnCnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, 7 / 4, 7 / 4, 4, 3, 12, 1, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionIX_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Solution X (`(2.16)`–`(2.18a)`) -/

/-- Solution X (Eqs. `(2.16)`–`(2.17)`): coupled `cn` and `sn cn` wave solution. -/
theorem solutionX_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : ω₁ = ((2 * k ^ 2 - 1) - 6 * (1 - k ^ 2) * B) * β ^ 2)
    (hω₂ : ω₂ = ((5 * k ^ 2 - 4) - 6 * (1 - k ^ 2) * B) * β ^ 2)
    (hg₁₁ : g₁₁ * A ^ 2 = -2 * (3 * (1 - k ^ 2) * B ^ 3 +
      7 * (1 - k ^ 2) * B ^ 2 + (4 - 5 * k ^ 2) * B - k ^ 2) * β ^ 2)
    (hg₁₂ : g₁₂ * D ^ 2 = -6 * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * B * β ^ 2)
    (hg₂₁ : g₂₁ * A ^ 2 = -6 * ((1 - k ^ 2) * B ^ 3 +
      3 * (1 - k ^ 2) * B ^ 2 + (2 - 3 * k ^ 2) * B - k ^ 2) * β ^ 2)
    (hg₂₂ : g₂₂ * D ^ 2 =
      -2 * (3 * (1 - k ^ 2) * B ^ 2 + 2 * (1 - k ^ 2) * B + k ^ 2) * B * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnCnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := -1)
    (diff_ellCn hk hB A β).1 (diff_ellCn hk hB A β).2
    (diff_ellSnCn hk hB D β).1 (diff_ellSnCn hk hB D β).2
    (fun x ↦ by rw [ellCnProfile_neg]; ring) (fun x ↦ by rw [ellSnCnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellCn hk hB A β x]; simp only [ellCnProfile_apply, ellSnCnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]; rw [jacobiSn_sq_sub k (β * x)]
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiCn k (β * x) * A * hω₁ -
      jacobiCn k (β * x) ^ 3 * A * hg₁₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) ^ 3 * A * hg₁₂)
  · rw [deriv2_ellSnCn hk hB D β x]; simp only [ellCnProfile_apply, ellSnCnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]; rw [jacobiSn_sq_sub k (β * x)]
    linear_combination
      -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiSn k (β * x) * jacobiCn k (β * x) * D * hω₂ -
      jacobiCn k (β * x) ^ 3 * jacobiSn k (β * x) * D * hg₂₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) ^ 3 * jacobiSn k (β * x) * D * hg₂₂)

/-- Superposition rewrite for Solution X (`(2.16)` → `(2.18)`–`(2.18a)`). -/
theorem solutionX_superposition {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hk0 : k ≠ 0) (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) :
    A * ellCnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) *
          (jacobiCn k (β * x + Δ) + jacobiCn k (β * x - Δ)) ∧
      D * ellSnCnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiSn k Δ * jacobiCn k Δ) *
          (jacobiDn k (β * x - Δ) - jacobiDn k (β * x + Δ)) :=
  ⟨(solutionVIII_superposition_amp (D := 0) hk hcn hsn).1,
   (solutionIX_superposition_amp (A := 0) hk hk0 hsn hcn).2⟩

/-- Non-vacuity witness for Solution X (`k = 1/2, B = 1, β = 1`). -/
theorem solutionX_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnCnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -5, -29 / 4, -20, -6, -24, -8, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionX_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Solution XI (`(2.29)`–`(2.31a)`) -/

/-- Solution XI (Eqs. `(2.29)`–`(2.30)` with exact coupling polynomials): coupled `dn` and `sn dn`
wave solution. -/
theorem solutionXI_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B) (hQ : k ^ 2 - (1 - k ^ 2) * B ≠ 0)
    (hω₁ : (k ^ 2 - (1 - k ^ 2) * B) * ω₁ =
      ((1 - k ^ 2) * (4 + k ^ 2) * B + k ^ 2 * (2 - k ^ 2)) * β ^ 2)
    (hω₂ : (k ^ 2 - (1 - k ^ 2) * B) * ω₂ =
      ((1 - k ^ 2) * (4 * k ^ 2 + 1) * B + k ^ 2 * (5 - 4 * k ^ 2)) * β ^ 2)
    (hg₁₁ : (k ^ 2 - (1 - k ^ 2) * B) * g₁₁ * A ^ 2 =
      2 * (B + 1) * (3 * (1 - k ^ 2) * B ^ 2 + 2 * (1 - k ^ 2) * B + k ^ 2) * β ^ 2)
    (hg₁₂ : (k ^ 2 - (1 - k ^ 2) * B) * g₁₂ * D ^ 2 =
      -6 * B * (k ^ 2 - 2 * (1 - k ^ 2) * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₁ : (k ^ 2 - (1 - k ^ 2) * B) * g₂₁ * A ^ 2 =
      6 * (B + 1) * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : (k ^ 2 - (1 - k ^ 2) * B) * g₂₂ * D ^ 2 =
      -2 * B * (k ^ 2 - 4 * (1 - k ^ 2) * B - 3 * (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellDnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnDnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := -1)
    (diff_ellDn hk hB A β).1 (diff_ellDn hk hB A β).2
    (diff_ellSnDn hk hB D β).1 (diff_ellSnDn hk hB D β).2
    (fun x ↦ by rw [ellDnProfile_neg]; ring) (fun x ↦ by rw [ellSnDnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellDn hk hB A β x]; simp only [ellDnProfile_apply, ellSnDnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    apply mul_left_cancel₀ hQ
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiDn k (β * x) * A * hω₁ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) * jacobiDn k (β * x) * A * hg₁₁ +
      (1 - jacobiCn k (β * x) ^ 2) * (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) *
        jacobiDn k (β * x) * A * hg₁₂)
  · rw [deriv2_ellSnDn hk hB D β x]; simp only [ellDnProfile_apply, ellSnDnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    apply mul_left_cancel₀ hQ
    linear_combination
      -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiSn k (β * x) * jacobiDn k (β * x) * D * hω₂ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) *
        jacobiSn k (β * x) * jacobiDn k (β * x) * D * hg₂₁ +
      (1 - jacobiCn k (β * x) ^ 2) * (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) *
        jacobiSn k (β * x) * jacobiDn k (β * x) * D * hg₂₂)

/-- Superposition rewrite for Solution XI (`(2.29)` → `(2.31)`–`(2.31a)`). -/
theorem solutionXI_superposition {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hk0 : k ≠ 0) (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) :
    A * ellDnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ / 2 * (jacobiDn k (β * x + Δ) + jacobiDn k (β * x - Δ)) ∧
      D * ellSnDnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ / (2 * jacobiSn k Δ) *
          (jacobiCn k (β * x - Δ) - jacobiCn k (β * x + Δ)) :=
  ⟨(solutionIX_superposition_amp (D := 0) hk hk0 hsn hcn).1,
   (solutionVIII_superposition_amp (A := 0) hk hcn hsn).2⟩

/-- Non-vacuity witness for Solution XI (`k = 1/2, B = 1, β = 1`). -/
theorem solutionXI_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellDnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnDnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -29 / 4, -5, -32, -24, -24, -20, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionXI_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-! ### Hyperbolic limit of Solutions VIII–XI (`k → 1⁻`) -/

private lemma tendsto_ellDenom_nhdsLT_one (B y : ℝ) :
    Tendsto (fun k ↦ 1 + B * jacobiCn k y ^ 2) (𝓝[<] 1)
      (𝓝 (1 + B * (1 / cosh y) ^ 2)) :=
  tendsto_const_nhds.add (tendsto_const_nhds.mul ((tendsto_jacobiCn_nhdsLT_one y).pow 2))

private lemma one_add_mul_inv_cosh_sq_ne_zero {B : ℝ} (hB : 0 < B) (y : ℝ) :
    1 + B * (1 / cosh y) ^ 2 ≠ 0 := by
  have : 0 ≤ (1 / cosh y) ^ 2 := sq_nonneg _
  positivity

/-- Hyperbolic limit `k → 1⁻` of `ellCnProfile`: converges to `hypCoshProfile`. -/
theorem tendsto_ellCnProfile_nhdsLT_one {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    Tendsto (fun k ↦ ellCnProfile k B β x) (𝓝[<] 1) (𝓝 (hypCoshProfile B β x)) := by
  have hlim := (tendsto_jacobiCn_nhdsLT_one (β * x)).div (tendsto_ellDenom_nhdsLT_one B (β * x))
    (one_add_mul_inv_cosh_sq_ne_zero hB (β * x))
  have heq : (1 / cosh (β * x)) / (1 + B * (1 / cosh (β * x)) ^ 2) = hypCoshProfile B β x := by
    rw [hypCoshProfile_apply]; field_simp [(cosh_pos (β * x)).ne']; ring
  exact heq ▸ hlim

/-- Hyperbolic limit `k → 1⁻` of `ellDnProfile`: converges to `hypCoshProfile`. -/
theorem tendsto_ellDnProfile_nhdsLT_one {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    Tendsto (fun k ↦ ellDnProfile k B β x) (𝓝[<] 1) (𝓝 (hypCoshProfile B β x)) := by
  have hlim := (tendsto_jacobiDn_nhdsLT_one (β * x)).div (tendsto_ellDenom_nhdsLT_one B (β * x))
    (one_add_mul_inv_cosh_sq_ne_zero hB (β * x))
  have heq : (1 / cosh (β * x)) / (1 + B * (1 / cosh (β * x)) ^ 2) = hypCoshProfile B β x := by
    rw [hypCoshProfile_apply]; field_simp [(cosh_pos (β * x)).ne']; ring
  exact heq ▸ hlim

/-- Hyperbolic limit `k → 1⁻` of `ellSnDnProfile`: converges to `hypSinhProfile`. -/
theorem tendsto_ellSnDnProfile_nhdsLT_one {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    Tendsto (fun k ↦ ellSnDnProfile k B β x) (𝓝[<] 1) (𝓝 (hypSinhProfile B β x)) := by
  have hlim := ((tendsto_jacobiSn_nhdsLT_one (β * x)).mul (tendsto_jacobiDn_nhdsLT_one (β * x))).div
    (tendsto_ellDenom_nhdsLT_one B (β * x)) (one_add_mul_inv_cosh_sq_ne_zero hB (β * x))
  have heq : (tanh (β * x) * (1 / cosh (β * x))) / (1 + B * (1 / cosh (β * x)) ^ 2) =
      hypSinhProfile B β x := by
    rw [hypSinhProfile_apply, tanh_eq_sinh_div_cosh]; field_simp [(cosh_pos (β * x)).ne']; ring
  exact heq ▸ hlim

/-- Hyperbolic limit `k → 1⁻` of `ellSnCnProfile`: converges to `hypSinhProfile`. -/
theorem tendsto_ellSnCnProfile_nhdsLT_one {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    Tendsto (fun k ↦ ellSnCnProfile k B β x) (𝓝[<] 1) (𝓝 (hypSinhProfile B β x)) := by
  have hlim := ((tendsto_jacobiSn_nhdsLT_one (β * x)).mul (tendsto_jacobiCn_nhdsLT_one (β * x))).div
    (tendsto_ellDenom_nhdsLT_one B (β * x)) (one_add_mul_inv_cosh_sq_ne_zero hB (β * x))
  have heq : (tanh (β * x) * (1 / cosh (β * x))) / (1 + B * (1 / cosh (β * x)) ^ 2) =
      hypSinhProfile B β x := by
    rw [hypSinhProfile_apply, tanh_eq_sinh_div_cosh]; field_simp [(cosh_pos (β * x)).ne']; ring
  exact heq ▸ hlim

/-- At `m = k² = 1`, all four parameter systems of Solutions VIII–XI collapse to the parameter
relations of Hyperbolic Solution VI (`ω₁ = ω₂ = β²`, `g₁₁ A² = 2(B + 1)β²`,
`g₂₁ A² = 6(B + 1)β²`, `g₁₂ D² = -6 B β²`, `g₂₂ D² = -2 B β²`). -/
theorem solutionsVIII_to_XI_hyperbolic_params (B β : ℝ) :
    (2 * (1 : ℝ) - 1) * β ^ 2 = β ^ 2 ∧
    (2 - (1 : ℝ)) * β ^ 2 = β ^ 2 ∧
    ((2 * (1 : ℝ) - 1) - 6 * (1 - 1) * B) * β ^ 2 = β ^ 2 ∧
    ((5 * (1 : ℝ) - 4) - 6 * (1 - 1) * B) * β ^ 2 = β ^ 2 ∧
    2 * (B + 1) * (1 - (1 - 1) * B) * β ^ 2 = 2 * (B + 1) * β ^ 2 ∧
    -6 * B * (1 - (1 - 1) * B) * β ^ 2 = -6 * B * β ^ 2 ∧
    -2 * (3 * (1 - 1) * B ^ 3 + 7 * (1 - 1) * B ^ 2 + (4 - 5 * 1) * B - 1) * β ^ 2 =
      2 * (B + 1) * β ^ 2 ∧
    -6 * (1 + (1 - 1) * B ^ 2) * B * β ^ 2 = -6 * B * β ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma tendsto_nhdsLT_one_of_eq {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ}
    (hL : f 1 = L) : Tendsto f (𝓝[<] 1) (𝓝 L) :=
  hL ▸ hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_nhdsLT_one_div_of_eq {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {L : ℝ} (hL : f 1 = L) (hg1 : g 1 = 1) :
    Tendsto (fun k ↦ f k / g k) (𝓝[<] 1) (𝓝 L) := by
  have hdiv := (tendsto_nhdsLT_one_of_eq hf hL).div (tendsto_nhdsLT_one_of_eq hg hg1) one_ne_zero
  simpa only [div_one] using (show Tendsto (fun k ↦ f k / g k) (𝓝[<] 1) (𝓝 (L / 1)) from hdiv)

/-- Full `k → 1⁻` parameter convergence for Solutions VIII–XI (all 6 parameters of each
solution, including Solution XI's `k² - (1 - k²) B → 1` denominator) to Hyperbolic Solution VI. -/
theorem solutionsVIII_to_XI_hyperbolic_params_tendsto (B β : ℝ) :
    Tendsto (fun k ↦ (2 * k ^ 2 - 1) * β ^ 2) (𝓝[<] 1) (𝓝 (β ^ 2)) ∧
    Tendsto (fun k ↦ (2 - k ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 (β ^ 2)) ∧
    Tendsto (fun k ↦ 2 * (B + 1) * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
      (𝓝[<] 1) (𝓝 (2 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun _ : ℝ ↦ -6 * B * β ^ 2) (𝓝[<] 1) (𝓝 (-6 * B * β ^ 2)) ∧
    Tendsto (fun k ↦ 6 * (B + 1) * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
      (𝓝[<] 1) (𝓝 (6 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun _ : ℝ ↦ -2 * B * β ^ 2) (𝓝[<] 1) (𝓝 (-2 * B * β ^ 2)) ∧
    Tendsto (fun _ : ℝ ↦ 2 * (1 + B) * β ^ 2) (𝓝[<] 1) (𝓝 (2 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ -6 * B * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
      (𝓝[<] 1) (𝓝 (-6 * B * β ^ 2)) ∧
    Tendsto (fun _ : ℝ ↦ 6 * (1 + B) * β ^ 2) (𝓝[<] 1) (𝓝 (6 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ -2 * B * (k ^ 2 - (1 - k ^ 2) * B) * β ^ 2)
      (𝓝[<] 1) (𝓝 (-2 * B * β ^ 2)) ∧
    Tendsto (fun k ↦ ((2 * k ^ 2 - 1) - 6 * (1 - k ^ 2) * B) * β ^ 2)
      (𝓝[<] 1) (𝓝 (β ^ 2)) ∧
    Tendsto (fun k ↦ ((5 * k ^ 2 - 4) - 6 * (1 - k ^ 2) * B) * β ^ 2)
      (𝓝[<] 1) (𝓝 (β ^ 2)) ∧
    Tendsto (fun k ↦ -2 * (3 * (1 - k ^ 2) * B ^ 3 + 7 * (1 - k ^ 2) * B ^ 2 +
        (4 - 5 * k ^ 2) * B - k ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 (2 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ -6 * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * B * β ^ 2)
      (𝓝[<] 1) (𝓝 (-6 * B * β ^ 2)) ∧
    Tendsto (fun k ↦ -6 * ((1 - k ^ 2) * B ^ 3 + 3 * (1 - k ^ 2) * B ^ 2 +
        (2 - 3 * k ^ 2) * B - k ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 (6 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ -2 * (3 * (1 - k ^ 2) * B ^ 2 + 2 * (1 - k ^ 2) * B + k ^ 2) *
        B * β ^ 2) (𝓝[<] 1) (𝓝 (-2 * B * β ^ 2)) ∧
    Tendsto (fun k ↦ k ^ 2 - (1 - k ^ 2) * B) (𝓝[<] 1) (𝓝 1) ∧
    Tendsto (fun k ↦ (((1 - k ^ 2) * (4 + k ^ 2) * B + k ^ 2 * (2 - k ^ 2)) * β ^ 2) /
        (k ^ 2 - (1 - k ^ 2) * B)) (𝓝[<] 1) (𝓝 (β ^ 2)) ∧
    Tendsto (fun k ↦ (((1 - k ^ 2) * (4 * k ^ 2 + 1) * B +
        k ^ 2 * (5 - 4 * k ^ 2)) * β ^ 2) / (k ^ 2 - (1 - k ^ 2) * B))
      (𝓝[<] 1) (𝓝 (β ^ 2)) ∧
    Tendsto (fun k ↦ (2 * (B + 1) * (3 * (1 - k ^ 2) * B ^ 2 + 2 * (1 - k ^ 2) * B +
        k ^ 2) * β ^ 2) / (k ^ 2 - (1 - k ^ 2) * B))
      (𝓝[<] 1) (𝓝 (2 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ (-6 * B * (k ^ 2 - 2 * (1 - k ^ 2) * B -
        (1 - k ^ 2) * B ^ 2) * β ^ 2) / (k ^ 2 - (1 - k ^ 2) * B))
      (𝓝[<] 1) (𝓝 (-6 * B * β ^ 2)) ∧
    Tendsto (fun k ↦ (6 * (B + 1) * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2) /
        (k ^ 2 - (1 - k ^ 2) * B)) (𝓝[<] 1) (𝓝 (6 * (B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ (-2 * B * (k ^ 2 - 4 * (1 - k ^ 2) * B -
        3 * (1 - k ^ 2) * B ^ 2) * β ^ 2) / (k ^ 2 - (1 - k ^ 2) * B))
      (𝓝[<] 1) (𝓝 (-2 * B * β ^ 2)) :=
  ⟨tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_div_of_eq (by fun_prop) (by fun_prop) (by ring) (by ring),
   tendsto_nhdsLT_one_div_of_eq (by fun_prop) (by fun_prop) (by ring) (by ring),
   tendsto_nhdsLT_one_div_of_eq (by fun_prop) (by fun_prop) (by ring) (by ring),
   tendsto_nhdsLT_one_div_of_eq (by fun_prop) (by fun_prop) (by ring) (by ring),
   tendsto_nhdsLT_one_div_of_eq (by fun_prop) (by fun_prop) (by ring) (by ring),
   tendsto_nhdsLT_one_div_of_eq (by fun_prop) (by fun_prop) (by ring) (by ring)⟩

/-! ### Solution XII (`(2.32)`–`(2.32b)`) -/

/-- Solution XII (Eqs. `(2.32)`–`(2.33a)` with exact coupling polynomials): coupled `cn` and `sn`
wave solution. -/
theorem solutionXII_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : B * ω₁ = ((2 * k ^ 2 - 1) * B + 6 * k ^ 2) * β ^ 2)
    (hω₂ : B * ω₂ = ((5 * k ^ 2 - 1) * B + 6 * k ^ 2) * β ^ 2)
    (hg₁₁ : B * g₁₁ * A ^ 2 =
      2 * (B + 1) * (3 * k ^ 2 + 4 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : B * g₁₂ * D ^ 2 = -6 * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₁ : B * g₂₁ * A ^ 2 =
      6 * (B + 1) * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : B * g₂₂ * D ^ 2 = -2 * (3 * k ^ 2 + 2 * k ^ 2 * B + (1 - k ^ 2) * B ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := -1)
    (diff_ellCn hk hB A β).1 (diff_ellCn hk hB A β).2
    (diff_ellSn hk hB D β).1 (diff_ellSn hk hB D β).2
    (fun x ↦ by rw [ellCnProfile_neg]; ring) (fun x ↦ by rw [ellSnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellCn hk hB A β x]; simp only [ellCnProfile_apply, ellSnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]; rw [jacobiSn_sq_sub k (β * x)]
    apply mul_left_cancel₀ hB.ne'
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiCn k (β * x) * A * hω₁ -
      jacobiCn k (β * x) ^ 3 * A * hg₁₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) * A * hg₁₂)
  · rw [deriv2_ellSn hk hB D β x]; simp only [ellCnProfile_apply, ellSnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]; rw [jacobiSn_sq_sub k (β * x)]
    apply mul_left_cancel₀ hB.ne'
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiSn k (β * x) * D * hω₂ -
      jacobiCn k (β * x) ^ 2 * jacobiSn k (β * x) * D * hg₂₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiSn k (β * x) * D * hg₂₂)

/-- Superposition rewrite for Solution XII (`(2.32)` → `(2.32a)`–`(2.32b)`). -/
theorem solutionXII_superposition {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k Δ ≠ 0) :
    A * ellCnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) *
          (jacobiCn k (β * x + Δ) + jacobiCn k (β * x - Δ)) ∧
      D * ellSnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ / (2 * jacobiCn k Δ) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 :=
    (one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  refine ⟨?_, ?_⟩
  · rw [jacobiCn_add_jacobiCn_sub hk (β * x) Δ, ellCnProfile_apply]; field_simp [hcn, hdn, hden]
  · rw [jacobiSn_add_jacobiSn_sub hk (β * x) Δ, ellSnProfile_apply]; field_simp [hcn, hdn, hden]

/-- Non-vacuity witness for Solution XII (`k = 1/2, B = 1, β = 1`). -/
theorem solutionXII_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, 1, 7 / 4, 4, -6, 0, -4, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionXII_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Solution XIII (`(2.36)`–`(2.38a)`) -/

/-- Solution XIII (Eqs. `(2.36)`–`(2.37)` with exact `B ω₁` and `B g₂₂ D²`): coupled `dn` and `sn`
wave solution. -/
theorem solutionXIII_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B)
    (hω₁ : B * ω₁ = ((5 * k ^ 2 - 4) * B + 6 * k ^ 2) * β ^ 2)
    (hω₂ : B * ω₂ = ((5 * k ^ 2 - 1) * B + 6 * k ^ 2) * β ^ 2)
    (hg₁₁ : B * g₁₁ * A ^ 2 =
      2 * (B + 1) * (3 * k ^ 2 + 2 * (3 * k ^ 2 - 1) * B - 3 * (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₁₂ : B * g₁₂ * D ^ 2 = -6 * ((1 - k ^ 2) ^ 2 * B ^ 3 +
      (1 - k ^ 2) * (2 - 3 * k ^ 2) * B ^ 2 - 3 * k ^ 2 * (1 - k ^ 2) * B + k ^ 4) * β ^ 2)
    (hg₂₁ : B * g₂₁ * A ^ 2 =
      6 * (B + 1) * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₂ : B * g₂₂ * D ^ 2 = -2 * (3 * k ^ 4 + k ^ 2 * (9 * k ^ 2 - 7) * B +
      (4 - 9 * k ^ 2) * (1 - k ^ 2) * B ^ 2 + 3 * (1 - k ^ 2) ^ 2 * B ^ 3) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellDnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := -1)
    (diff_ellDn hk hB A β).1 (diff_ellDn hk hB A β).2
    (diff_ellSn hk hB D β).1 (diff_ellSn hk hB D β).2
    (fun x ↦ by rw [ellDnProfile_neg]; ring) (fun x ↦ by rw [ellSnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellDn hk hB A β x]; simp only [ellDnProfile_apply, ellSnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    apply mul_left_cancel₀ hB.ne'
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiDn k (β * x) * A * hω₁ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) * jacobiDn k (β * x) * A * hg₁₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiDn k (β * x) * A * hg₁₂)
  · rw [deriv2_ellSn hk hB D β x]; simp only [ellDnProfile_apply, ellSnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]
    rw [jacobiSn_sq_sub k (β * x), jacobiDn_sq_sub hk (β * x)]
    apply mul_left_cancel₀ hB.ne'
    linear_combination -((B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiSn k (β * x) * D * hω₂ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) * jacobiSn k (β * x) * D * hg₂₁ +
      (1 - jacobiCn k (β * x) ^ 2) * jacobiSn k (β * x) * D * hg₂₂)

/-- Superposition rewrite for Solution XIII (`(2.36)` → `(2.38)`–`(2.38a)`). -/
theorem solutionXIII_superposition {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hk0 : k ≠ 0) (hsn : jacobiSn k Δ ≠ 0) (hcn : jacobiCn k Δ ≠ 0) :
    A * ellDnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ / 2 * (jacobiDn k (β * x + Δ) + jacobiDn k (β * x - Δ)) ∧
      D * ellSnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ / (2 * jacobiCn k Δ) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) :=
  ⟨(solutionIX_superposition_amp (D := 0) hk hk0 hsn hcn).1,
   (solutionXII_superposition (A := 0) hk hcn).2⟩

/-- Non-vacuity witness for Solution XIII (`k = 1/2, B = 1, β = 1`). -/
theorem solutionXIII_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellDnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellSnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -5 / 4, 7 / 4, -8, -6, 0, -4, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionXIII_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Hyperbolic limit of Solutions XII–XIII (`k → 1⁻`) -/

/-- Hyperbolic limit `k → 1⁻` of `ellSnProfile`: converges to `hypCoshSinhProfile`. -/
theorem tendsto_ellSnProfile_nhdsLT_one {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    Tendsto (fun k ↦ ellSnProfile k B β x) (𝓝[<] 1) (𝓝 (hypCoshSinhProfile B β x)) := by
  have hlim := (tendsto_jacobiSn_nhdsLT_one (β * x)).div (tendsto_ellDenom_nhdsLT_one B (β * x))
    (one_add_mul_inv_cosh_sq_ne_zero hB (β * x))
  have heq : tanh (β * x) / (1 + B * (1 / cosh (β * x)) ^ 2) = hypCoshSinhProfile B β x := by
    rw [hypCoshSinhProfile_apply, tanh_eq_sinh_div_cosh]; field_simp [(cosh_pos (β * x)).ne']; ring
  exact heq ▸ hlim

/-- At `m = k² = 1`, both parameter systems of Solutions XII and XIII collapse to the parameter
relations of Hyperbolic Solution V (`B ω₁ = (6 + B)β²`, `B ω₂ = 2(2B + 3)β²`,
`B g₁₁ A² = 2(B + 1)(4B + 3)β²`, `B g₁₂ D² = -6 β²`, `B g₂₁ A² = 6(B + 1)(2B + 1)β²`,
`B g₂₂ D² = -2(3 + 2B)β²`). -/
theorem solutionsXII_to_XIII_hyperbolic_params (B β : ℝ) :
    ((2 * (1 : ℝ) - 1) * B + 6 * 1) * β ^ 2 = (6 + B) * β ^ 2 ∧
    ((5 * (1 : ℝ) - 4) * B + 6 * 1) * β ^ 2 = (6 + B) * β ^ 2 ∧
    ((5 * (1 : ℝ) - 1) * B + 6 * 1) * β ^ 2 = 2 * (2 * B + 3) * β ^ 2 ∧
    2 * (B + 1) * (3 * (1 : ℝ) + 4 * 1 * B - (1 - 1) * B ^ 2) * β ^ 2 =
      2 * (B + 1) * (4 * B + 3) * β ^ 2 ∧
    2 * (B + 1) * (3 * (1 : ℝ) + 2 * (3 * 1 - 1) * B - 3 * (1 - 1) * B ^ 2) * β ^ 2 =
      2 * (B + 1) * (4 * B + 3) * β ^ 2 ∧
    -6 * ((1 : ℝ) + (1 - 1) * B ^ 2) * β ^ 2 = -6 * β ^ 2 ∧
    6 * (B + 1) * ((1 : ℝ) + 2 * 1 * B - (1 - 1) * B ^ 2) * β ^ 2 =
      6 * (B + 1) * (2 * B + 1) * β ^ 2 ∧
    -2 * (3 * (1 : ℝ) + 2 * 1 * B + (1 - 1) * B ^ 2) * β ^ 2 = -2 * (3 + 2 * B) * β ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Full `k → 1⁻` parameter convergence for Solutions XII and XIII (covering all six `B ωᵢ` and
`B gᵢⱼ A² / D²` relations of each solution) to Hyperbolic Solution V. -/
theorem solutionsXII_to_XIII_hyperbolic_params_tendsto (B β : ℝ) :
    Tendsto (fun k ↦ ((2 * k ^ 2 - 1) * B + 6 * k ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 ((6 + B) * β ^ 2)) ∧
    Tendsto (fun k ↦ ((5 * k ^ 2 - 1) * B + 6 * k ^ 2) * β ^ 2)
      (𝓝[<] 1) (𝓝 (2 * (2 * B + 3) * β ^ 2)) ∧
    Tendsto (fun k ↦ 2 * (B + 1) * (3 * k ^ 2 + 4 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
      (𝓝[<] 1) (𝓝 (2 * (B + 1) * (4 * B + 3) * β ^ 2)) ∧
    Tendsto (fun k ↦ -6 * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 (-6 * β ^ 2)) ∧
    Tendsto (fun k ↦ 6 * (B + 1) * (k ^ 2 + 2 * k ^ 2 * B - (1 - k ^ 2) * B ^ 2) * β ^ 2)
      (𝓝[<] 1) (𝓝 (6 * (B + 1) * (2 * B + 1) * β ^ 2)) ∧
    Tendsto (fun k ↦ -2 * (3 * k ^ 2 + 2 * k ^ 2 * B + (1 - k ^ 2) * B ^ 2) * β ^ 2)
      (𝓝[<] 1) (𝓝 (-2 * (3 + 2 * B) * β ^ 2)) ∧
    Tendsto (fun k ↦ ((5 * k ^ 2 - 4) * B + 6 * k ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 ((6 + B) * β ^ 2)) ∧
    Tendsto (fun k ↦ 2 * (B + 1) * (3 * k ^ 2 + 2 * (3 * k ^ 2 - 1) * B -
        3 * (1 - k ^ 2) * B ^ 2) * β ^ 2) (𝓝[<] 1) (𝓝 (2 * (B + 1) * (4 * B + 3) * β ^ 2)) ∧
    Tendsto (fun k ↦ -6 * ((1 - k ^ 2) ^ 2 * B ^ 3 + (1 - k ^ 2) * (2 - 3 * k ^ 2) * B ^ 2 -
        3 * k ^ 2 * (1 - k ^ 2) * B + k ^ 4) * β ^ 2) (𝓝[<] 1) (𝓝 (-6 * β ^ 2)) ∧
    Tendsto (fun k ↦ -2 * (3 * k ^ 4 + k ^ 2 * (9 * k ^ 2 - 7) * B +
        (4 - 9 * k ^ 2) * (1 - k ^ 2) * B ^ 2 + 3 * (1 - k ^ 2) ^ 2 * B ^ 3) * β ^ 2)
      (𝓝[<] 1) (𝓝 (-2 * (3 + 2 * B) * β ^ 2)) :=
  ⟨tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring),
   tendsto_nhdsLT_one_of_eq (by fun_prop) (by ring)⟩

/-! ### Solution XIV (`(2.33)`–`(2.36a)`) -/

/-- Solution XIV (Eqs. `(2.33)`–`(2.34)` with exact coupling polynomials): coupled `cn` and `cn dn`
wave solution. -/
theorem solutionXIV_isCoupledNonlocalNLS {k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ}
    (hk : k ^ 2 < 1) (hk0 : k ^ 2 ≠ 0) (hB : 0 < B)
    (hω₁ : ω₁ = ((2 * k ^ 2 - 1) - 6 * (1 - k ^ 2) * B) * β ^ 2)
    (hω₂ : ω₂ = ((5 * k ^ 2 - 1) - 6 * (1 - k ^ 2) * B) * β ^ 2)
    (hg₁₁ : k ^ 2 * g₁₁ * A ^ 2 = 2 * (k ^ 4 + k ^ 2 * (5 * k ^ 2 - 1) * B -
      7 * k ^ 2 * (1 - k ^ 2) * B ^ 2 + 3 * (1 - k ^ 2) ^ 2 * B ^ 3) * β ^ 2)
    (hg₁₂ : k ^ 2 * g₁₂ * D ^ 2 = -6 * B * (k ^ 2 + (1 - k ^ 2) * B ^ 2) * β ^ 2)
    (hg₂₁ : k ^ 2 * g₂₁ * A ^ 2 = 6 * (k ^ 4 + k ^ 2 * (3 * k ^ 2 - 1) * B -
      3 * k ^ 2 * (1 - k ^ 2) * B ^ 2 + (1 - k ^ 2) ^ 2 * B ^ 3) * β ^ 2)
    (hg₂₂ : k ^ 2 * g₂₂ * D ^ 2 =
      2 * B * (-3 * (1 - k ^ 2) * B ^ 2 + 2 * k ^ 2 * B - k ^ 2) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
      (fun x t ↦
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellCnDnProfile k B β x : ℝ) : ℂ)) := by
  refine isCoupledNonlocalNLS_of_real_parity (ε₁ := 1) (ε₂ := 1)
    (diff_ellCn hk hB A β).1 (diff_ellCn hk hB A β).2
    (diff_ellCnDn hk hB D β).1 (diff_ellCnDn hk hB D β).2
    (fun x ↦ by rw [ellCnProfile_neg]; ring) (fun x ↦ by rw [ellCnDnProfile_neg]; ring) ?_
  intro x
  have hden : B * jacobiCn k (β * x) ^ 2 + 1 ≠ 0 := ellDenom_ne_zero hB k (β * x)
  refine ⟨?_, ?_⟩
  · rw [deriv2_ellCn hk hB A β x]; simp only [ellCnProfile_apply, ellCnDnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]; rw [jacobiDn_sq_sub hk (β * x)]
    apply mul_left_cancel₀ hk0
    linear_combination
      -(k ^ 2 * (B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiCn k (β * x) * A * hω₁ -
      jacobiCn k (β * x) ^ 3 * A * hg₁₁ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) * jacobiCn k (β * x) ^ 3 * A * hg₁₂)
  · rw [deriv2_ellCnDn hk hB D β x]; simp only [ellCnProfile_apply, ellCnDnProfile_apply]
    rw [add_comm (1 : ℝ)]; field_simp [hden]; rw [jacobiDn_sq_sub hk (β * x)]
    apply mul_left_cancel₀ hk0
    linear_combination
      -(k ^ 2 * (B * jacobiCn k (β * x) ^ 2 + 1) ^ 2 * jacobiCn k (β * x) * jacobiDn k (β * x) * D *
        hω₂ -
      jacobiCn k (β * x) ^ 3 * jacobiDn k (β * x) * D * hg₂₁ -
      (1 - k ^ 2 + k ^ 2 * jacobiCn k (β * x) ^ 2) *
        jacobiCn k (β * x) ^ 3 * jacobiDn k (β * x) * D * hg₂₂)

/-- Superposition rewrite for Solution XIV (`(2.33)` → `(2.35)`–`(2.36a)`). -/
theorem solutionXIV_superposition {k Δ A D β x : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k Δ ≠ 0) (hsn : jacobiSn k Δ ≠ 0) :
    A * ellCnProfile k (jacobiShiftParam k Δ) β x =
        A * jacobiDn k Δ ^ 2 / (2 * jacobiCn k Δ) *
          (jacobiCn k (β * x + Δ) + jacobiCn k (β * x - Δ)) ∧
      D * ellCnDnProfile k (jacobiShiftParam k Δ) β x =
        D * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) := by
  have hdn : jacobiDn k Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden : 1 + jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2 ≠ 0 :=
    (one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  refine ⟨(solutionVIII_superposition_amp (D := 0) hk hcn hsn).1, ?_⟩
  rw [jacobiSn_sub_jacobiSn_sub hk (β * x) Δ, ellCnDnProfile_apply]; field_simp [hsn, hdn, hden]

/-- Non-vacuity witness for Solution XIV (`k = 1/2, B = 1, β = 1`). -/
theorem solutionXIV_nonempty :
    ∃ (k B β A D ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < B ∧ β ≠ 0 ∧ A ≠ 0 ∧ D ≠ 0 ∧
      IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
        (fun x t ↦
          Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * ((A * ellCnProfile k B β x : ℝ) : ℂ))
        (fun x t ↦
          Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * ((D * ellCnDnProfile k B β x : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, 1, 1, -5, -17 / 4, 4, -24, 0, -16, by norm_num, by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, solutionXIV_isCoupledNonlocalNLS (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- Hyperbolic limit `k → 1⁻` of `ellCnDnProfile`: converges to `hypInvProfile`. -/
theorem tendsto_ellCnDnProfile_nhdsLT_one {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    Tendsto (fun k ↦ ellCnDnProfile k B β x) (𝓝[<] 1) (𝓝 (hypInvProfile B β x)) := by
  have hlim := ((tendsto_jacobiCn_nhdsLT_one (β * x)).mul (tendsto_jacobiDn_nhdsLT_one (β * x))).div
    (tendsto_ellDenom_nhdsLT_one B (β * x)) (one_add_mul_inv_cosh_sq_ne_zero hB (β * x))
  have heq : ((1 / cosh (β * x)) * (1 / cosh (β * x))) / (1 + B * (1 / cosh (β * x)) ^ 2) =
      hypInvProfile B β x := by
    rw [hypInvProfile_apply]; field_simp [(cosh_pos (β * x)).ne']; ring
  exact heq ▸ hlim

/-- Hyperbolic limit `k → 1⁻` of **Solution XIV** yielding **Hyperbolic Solution III** (`(1.10)`
with components `(u, v)` interchanged). -/
theorem solutionXIV_tendsto_hyperbolicIII {B β A D ω₁ ω₂ : ℝ} (hB : 0 < B) (x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * ellCnProfile k B β x : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) *
        ((A * hypCoshProfile B β x : ℝ) : ℂ))) ∧
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * ellCnDnProfile k B β x : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
        ((D * hypInvProfile B β x : ℝ) : ℂ))) :=
  ⟨tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_ellCnProfile_nhdsLT_one hB β x))),
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_ellCnDnProfile_nhdsLT_one hB β x)))⟩

/-- Half-quarter-period shift witness showing `0 < Real.jacobiShiftParam (1 / 2) (K(1/2) / 2)`. -/
theorem jacobiShiftParam_half_legendreK_div_two_pos :
    0 < Real.jacobiShiftParam (1 / 2) (legendreK (1 / 2) / 2) := by
  rw [Real.jacobiShiftParam_def, jacobiSn_legendreK_div_two_sq (by norm_num)]
  have hdn : 0 < jacobiDn (1 / 2) (legendreK (1 / 2) / 2) :=
    jacobiDn_pos (by norm_num) (legendreK (1 / 2) / 2)
  positivity

end Papers.arxiv_2209_06976
