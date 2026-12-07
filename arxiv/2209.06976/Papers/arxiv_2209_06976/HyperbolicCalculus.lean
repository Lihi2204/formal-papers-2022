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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Papers.arxiv_2209_06976.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Denominator Profile Calculus

This module defines the four hyperbolic rational building blocks
`1 / (B + cosh(β x)^2)`, `sinh(β x) / (B + cosh(β x)^2)`,
`cosh(β x) / (B + cosh(β x)^2)`, and `cosh(β x) * sinh(β x) / (B + cosh(β x)^2)`
used in the solitary-wave constructions of Khare–Saxena (`arXiv:2209.06976v1`),
and establishes their parity, smoothness, first, second, and third derivative identities
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06976.hypInvProfile`: `x ↦ 1 / (B + cosh(β x)^2)`.
* `Papers.arxiv_2209_06976.hypSinhProfile`: `x ↦ sinh(β x) / (B + cosh(β x)^2)`.
* `Papers.arxiv_2209_06976.hypCoshProfile`: `x ↦ cosh(β x) / (B + cosh(β x)^2)`.
* `Papers.arxiv_2209_06976.hypCoshSinhProfile`:
  `x ↦ cosh(β x) * sinh(β x) / (B + cosh(β x)^2)`.
* Second- and third-derivative identities `deriv_deriv_hypInvProfile`,
  `deriv_deriv_deriv_hypInvProfile`, `deriv_deriv_hypSinhProfile`,
  `deriv_deriv_hypCoshProfile`, and `deriv_deriv_hypCoshSinhProfile`.

## Source correspondence

* `main.tex` (v1):
  - Section 2.1, Eqs. `(1.4)`–`(1.26)`: hyperbolic superposed NLS profiles.
  - Section 3.1, Eqs. `(5.22)`–`(5.29)`: hyperbolic nonlocal mKdV profiles.
  - Appendix A, Eqs. `(3.12)`–`(3.16)`: uncoupled nonlocal NLS hyperbolic profiles.
  - Appendix B, Eqs. `(4.51)`–`(4.53)`: uncoupled nonlocal mKdV hyperbolic profiles.
-/

public section

namespace Papers.arxiv_2209_06976

open Real

/-! ### Denominator positivity and basic hyperbolic differentiability -/

/-- For `B > 0`, `B + cosh(y)^2` is strictly positive everywhere. -/
theorem add_cosh_sq_pos {B : ℝ} (hB : 0 < B) (y : ℝ) : 0 < B + cosh y ^ 2 := by
  have hsq : 0 ≤ cosh y ^ 2 := sq_nonneg (cosh y)
  linarith

/-- For `B > 0`, `B + cosh(y)^2` is nonzero everywhere. -/
theorem add_cosh_sq_ne_zero {B : ℝ} (hB : 0 < B) (y : ℝ) : B + cosh y ^ 2 ≠ 0 :=
  (add_cosh_sq_pos hB y).ne'

private lemma sinh_sq_eq (y : ℝ) : sinh y ^ 2 = cosh y ^ 2 - 1 := by
  linarith [cosh_sq_sub_sinh_sq y]

private lemma differentiable_cosh_comp (β : ℝ) : Differentiable ℝ (fun x ↦ cosh (β * x)) :=
  fun x ↦ (hasDerivAt_cosh (β * x)).differentiableAt.comp x
    ((hasDerivAt_id x).const_mul β).differentiableAt

private lemma differentiable_sinh_comp (β : ℝ) : Differentiable ℝ (fun x ↦ sinh (β * x)) :=
  fun x ↦ (hasDerivAt_sinh (β * x)).differentiableAt.comp x
    ((hasDerivAt_id x).const_mul β).differentiableAt

private lemma differentiable_cosh_sq (β : ℝ) : Differentiable ℝ (fun x ↦ cosh (β * x) ^ 2) :=
  (differentiable_cosh_comp β).pow 2

private lemma differentiable_cosh_pow_four (β : ℝ) :
    Differentiable ℝ (fun x ↦ cosh (β * x) ^ 4) :=
  (differentiable_cosh_comp β).pow 4

private lemma deriv_cosh_sq (β x : ℝ) :
    deriv (fun ξ ↦ cosh (β * ξ) ^ 2) x = 2 * β * cosh (β * x) * sinh (β * x) := by
  rw [deriv_fun_pow (differentiable_cosh_comp β x) 2, deriv_cosh_comp]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma deriv_cosh_pow_four (β x : ℝ) :
    deriv (fun ξ ↦ cosh (β * ξ) ^ 4) x = 4 * β * cosh (β * x) ^ 3 * sinh (β * x) := by
  rw [deriv_fun_pow (differentiable_cosh_comp β x) 4, deriv_cosh_comp]
  norm_num
  ring

private lemma differentiable_denom (B β : ℝ) :
    Differentiable ℝ (fun x ↦ B + cosh (β * x) ^ 2) :=
  (differentiable_const B).add (differentiable_cosh_sq β)

private lemma differentiable_denom_pow (B β : ℝ) (n : ℕ) :
    Differentiable ℝ (fun x ↦ (B + cosh (β * x) ^ 2) ^ n) :=
  (differentiable_denom B β).pow n

private lemma denom_pow_ne_zero {B : ℝ} (hB : 0 < B) (β x : ℝ) (n : ℕ) :
    (B + cosh (β * x) ^ 2) ^ n ≠ 0 :=
  pow_ne_zero n (add_cosh_sq_ne_zero hB (β * x))

private lemma deriv_denom_pow (B β x : ℝ) (n : ℕ) :
    deriv (fun ξ ↦ (B + cosh (β * ξ) ^ 2) ^ n) x =
      (n : ℝ) * (B + cosh (β * x) ^ 2) ^ (n - 1) * (2 * β * cosh (β * x) * sinh (β * x)) := by
  have hdbase : deriv (fun ξ ↦ B + cosh (β * ξ) ^ 2) x =
      2 * β * cosh (β * x) * sinh (β * x) := by
    rw [deriv_const_add, deriv_cosh_sq]
  rw [deriv_fun_pow (differentiable_denom B β x) n, hdbase]

private lemma deriv_cosh_mul_sinh_comp (β x : ℝ) :
    deriv (fun ξ ↦ cosh (β * ξ) * sinh (β * ξ)) x = β * (2 * cosh (β * x) ^ 2 - 1) := by
  rw [deriv_fun_mul (differentiable_cosh_comp β x) (differentiable_sinh_comp β x),
    deriv_cosh_comp, deriv_sinh_comp]
  calc
    β * sinh (β * x) * sinh (β * x) + cosh (β * x) * (β * cosh (β * x))
        = β * (sinh (β * x) ^ 2 + cosh (β * x) ^ 2) := by ring
    _ = β * (2 * cosh (β * x) ^ 2 - 1) := by rw [sinh_sq_eq]; ring

/-! ### Profile 1: `1 / (B + cosh(β x)^2)` -/

/-- The reciprocal hyperbolic denominator profile `x ↦ 1 / (B + cosh(β x)^2)`. -/
@[expose] noncomputable def hypInvProfile (B β x : ℝ) : ℝ :=
  1 / (B + cosh (β * x) ^ 2)

/-- Unapplied function identity for `hypInvProfile`. -/
theorem hypInvProfile_def (B β : ℝ) :
    hypInvProfile B β = fun x ↦ 1 / (B + cosh (β * x) ^ 2) := rfl
/-- Evaluation lemma for `hypInvProfile`. -/
@[simp] theorem hypInvProfile_apply (B β x : ℝ) :
    hypInvProfile B β x = 1 / (B + cosh (β * x) ^ 2) := rfl
/-- Even parity of `hypInvProfile`. -/
theorem hypInvProfile_neg (B β x : ℝ) :
    hypInvProfile B β (-x) = hypInvProfile B β x := by
  simp only [hypInvProfile_apply, mul_neg, cosh_neg]

/-- Differentiability of `hypInvProfile B β` for `B > 0`. -/
theorem differentiable_hypInvProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (hypInvProfile B β) :=
  (differentiable_const (1 : ℝ)).div (differentiable_denom B β)
    (fun x ↦ add_cosh_sq_ne_zero hB (β * x))

/-- First derivative of `hypInvProfile B β`. -/
theorem deriv_hypInvProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (hypInvProfile B β) x =
      -2 * β * cosh (β * x) * sinh (β * x) / (B + cosh (β * x) ^ 2) ^ 2 := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [hypInvProfile_def, deriv_fun_div (differentiableAt_const 1) (differentiable_denom B β x) hD,
    deriv_const, deriv_const_add, deriv_cosh_sq]
  ring

/-- Differentiability of `deriv (hypInvProfile B β)` for `B > 0`. -/
theorem differentiable_deriv_hypInvProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (hypInvProfile B β)) := by
  rw [funext (deriv_hypInvProfile hB β)]
  have hnum : Differentiable ℝ (fun x ↦ -2 * β * cosh (β * x) * sinh (β * x)) :=
    ((differentiable_const (-2 * β)).mul (differentiable_cosh_comp β)).mul
      (differentiable_sinh_comp β)
  exact hnum.div (differentiable_denom_pow B β 2) (fun x ↦ denom_pow_ne_zero hB β x 2)

/-- Closed-form second derivative of `hypInvProfile B β`. -/
theorem deriv_deriv_hypInvProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (deriv (hypInvProfile B β)) x =
      -2 * β ^ 2 * (2 * B * cosh (β * x) ^ 2 - B - 2 * cosh (β * x) ^ 4 +
        3 * cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 3 := by
  rw [funext (deriv_hypInvProfile hB β)]
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  have hcsprod : Differentiable ℝ (fun ξ ↦ cosh (β * ξ) * sinh (β * ξ)) :=
    (differentiable_cosh_comp β).mul (differentiable_sinh_comp β)
  have hnum : Differentiable ℝ (fun ξ ↦ -2 * β * cosh (β * ξ) * sinh (β * ξ)) :=
    ((differentiable_const (-2 * β)).mul (differentiable_cosh_comp β)).mul
      (differentiable_sinh_comp β)
  rw [deriv_fun_div (hnum x) (differentiable_denom_pow B β 2 x) (denom_pow_ne_zero hB β x 2)]
  have hdnum : deriv (fun ξ ↦ -2 * β * cosh (β * ξ) * sinh (β * ξ)) x =
      -2 * β ^ 2 * (2 * cosh (β * x) ^ 2 - 1) := by
    have hmul : (fun ξ ↦ -2 * β * cosh (β * ξ) * sinh (β * ξ)) =
        fun ξ ↦ (-2 * β) * (cosh (β * ξ) * sinh (β * ξ)) := by ext ξ; ring
    rw [hmul, deriv_const_mul (-2 * β) (hcsprod x), deriv_cosh_mul_sinh_comp]
    ring
  rw [hdnum, deriv_denom_pow B β x 2]
  field_simp [hD]
  rw [sinh_sq_eq]
  ring

/-- Differentiability of `deriv (deriv (hypInvProfile B β))` for `B > 0`. -/
theorem differentiable_deriv_deriv_hypInvProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (deriv (hypInvProfile B β))) := by
  rw [funext (deriv_deriv_hypInvProfile hB β)]
  have hpoly : Differentiable ℝ (fun x ↦
      -2 * β ^ 2 * (2 * B * cosh (β * x) ^ 2 - B - 2 * cosh (β * x) ^ 4 +
        3 * cosh (β * x) ^ 2)) :=
    (differentiable_const _).mul
      (((((differentiable_const (2 * B)).mul (differentiable_cosh_sq β)).sub
        (differentiable_const B)).sub
        ((differentiable_const (2 : ℝ)).mul (differentiable_cosh_pow_four β))).add
        ((differentiable_const (3 : ℝ)).mul (differentiable_cosh_sq β)))
  exact hpoly.div (differentiable_denom_pow B β 3) (fun x ↦ denom_pow_ne_zero hB β x 3)

/-- Closed-form third derivative of `hypInvProfile B β`. -/
theorem deriv_deriv_deriv_hypInvProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (deriv (deriv (hypInvProfile B β))) x =
      -8 * cosh (β * x) * sinh (β * x) * β ^ 3 *
        (B ^ 2 - 4 * B * cosh (β * x) ^ 2 + 3 * B + cosh (β * x) ^ 4 -
          3 * cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 4 := by
  rw [funext (deriv_deriv_hypInvProfile hB β)]
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  have hinner : Differentiable ℝ (fun ξ ↦
      2 * B * cosh (β * ξ) ^ 2 - B - 2 * cosh (β * ξ) ^ 4 + 3 * cosh (β * ξ) ^ 2) :=
    ((((differentiable_const (2 * B)).mul (differentiable_cosh_sq β)).sub
      (differentiable_const B)).sub
      ((differentiable_const (2 : ℝ)).mul (differentiable_cosh_pow_four β))).add
      ((differentiable_const (3 : ℝ)).mul (differentiable_cosh_sq β))
  have hnum : Differentiable ℝ (fun ξ ↦
      -2 * β ^ 2 * (2 * B * cosh (β * ξ) ^ 2 - B - 2 * cosh (β * ξ) ^ 4 +
        3 * cosh (β * ξ) ^ 2)) :=
    (differentiable_const _).mul hinner
  rw [deriv_fun_div (hnum x) (differentiable_denom_pow B β 3 x) (denom_pow_ne_zero hB β x 3)]
  have hdinner : deriv (fun ξ ↦
      2 * B * cosh (β * ξ) ^ 2 - B - 2 * cosh (β * ξ) ^ 4 + 3 * cosh (β * ξ) ^ 2) x =
      2 * β * cosh (β * x) * sinh (β * x) * (2 * B - 4 * cosh (β * x) ^ 2 + 3) := by
    have hC2 := (differentiable_cosh_sq β x).hasDerivAt.congr_deriv (deriv_cosh_sq β x)
    have hC4 :=
      (differentiable_cosh_pow_four β x).hasDerivAt.congr_deriv (deriv_cosh_pow_four β x)
    convert ((((hC2.const_mul (2 * B)).sub_const B).sub (hC4.const_mul 2)).add
      (hC2.const_mul 3)).deriv using 1
    ring
  have hdnum : deriv (fun ξ ↦
      -2 * β ^ 2 * (2 * B * cosh (β * ξ) ^ 2 - B - 2 * cosh (β * ξ) ^ 4 +
        3 * cosh (β * ξ) ^ 2)) x =
      -4 * β ^ 3 * cosh (β * x) * sinh (β * x) * (2 * B - 4 * cosh (β * x) ^ 2 + 3) := by
    rw [deriv_const_mul (-2 * β ^ 2) (hinner x), hdinner]
    ring
  rw [hdnum, deriv_denom_pow B β x 3]
  field_simp [hD]
  ring

/-! ### Profile 2: `sinh(β x) / (B + cosh(β x)^2)` -/

/-- The odd hyperbolic sine quotient profile `x ↦ sinh(β x) / (B + cosh(β x)^2)`. -/
@[expose] noncomputable def hypSinhProfile (B β x : ℝ) : ℝ :=
  sinh (β * x) / (B + cosh (β * x) ^ 2)

/-- Unapplied function identity for `hypSinhProfile`. -/
theorem hypSinhProfile_def (B β : ℝ) :
    hypSinhProfile B β = fun x ↦ sinh (β * x) / (B + cosh (β * x) ^ 2) := rfl
/-- Evaluation lemma for `hypSinhProfile`. -/
@[simp] theorem hypSinhProfile_apply (B β x : ℝ) :
    hypSinhProfile B β x = sinh (β * x) / (B + cosh (β * x) ^ 2) := rfl
/-- Odd parity of `hypSinhProfile`. -/
theorem hypSinhProfile_neg (B β x : ℝ) :
    hypSinhProfile B β (-x) = -hypSinhProfile B β x := by
  simp only [hypSinhProfile_apply, mul_neg, sinh_neg, cosh_neg, neg_div]

/-- Differentiability of `hypSinhProfile B β` for `B > 0`. -/
theorem differentiable_hypSinhProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (hypSinhProfile B β) :=
  (differentiable_sinh_comp β).div (differentiable_denom B β)
    (fun x ↦ add_cosh_sq_ne_zero hB (β * x))

/-- First derivative of `hypSinhProfile B β`. -/
theorem deriv_hypSinhProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (hypSinhProfile B β) x =
      β * cosh (β * x) * (B + 2 - cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 2 := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [hypSinhProfile_def,
    deriv_fun_div (differentiable_sinh_comp β x) (differentiable_denom B β x) hD,
    deriv_sinh_comp, deriv_const_add, deriv_cosh_sq]
  field_simp [hD]
  rw [sinh_sq_eq]
  ring

/-- Differentiability of `deriv (hypSinhProfile B β)` for `B > 0`. -/
theorem differentiable_deriv_hypSinhProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (hypSinhProfile B β)) := by
  rw [funext (deriv_hypSinhProfile hB β)]
  have hnum : Differentiable ℝ (fun x ↦ β * cosh (β * x) * (B + 2 - cosh (β * x) ^ 2)) :=
    ((differentiable_const β).mul (differentiable_cosh_comp β)).mul
      ((differentiable_const (B + 2)).sub (differentiable_cosh_sq β))
  exact hnum.div (differentiable_denom_pow B β 2) (fun x ↦ denom_pow_ne_zero hB β x 2)

/-- Closed-form second derivative of `hypSinhProfile B β`. -/
theorem deriv_deriv_hypSinhProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (deriv (hypSinhProfile B β)) x =
      sinh (β * x) * β ^ 2 *
        (B ^ 2 - 6 * B * cosh (β * x) ^ 2 + 2 * B + cosh (β * x) ^ 4 -
          6 * cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 3 := by
  rw [funext (deriv_hypSinhProfile hB β)]
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  have hleft : Differentiable ℝ (fun ξ ↦ β * cosh (β * ξ)) :=
    (differentiable_const β).mul (differentiable_cosh_comp β)
  have hfactor : Differentiable ℝ (fun ξ ↦ B + 2 - cosh (β * ξ) ^ 2) :=
    (differentiable_const (B + 2)).sub (differentiable_cosh_sq β)
  have hnum : Differentiable ℝ (fun ξ ↦ β * cosh (β * ξ) * (B + 2 - cosh (β * ξ) ^ 2)) :=
    hleft.mul hfactor
  rw [deriv_fun_div (hnum x) (differentiable_denom_pow B β 2 x) (denom_pow_ne_zero hB β x 2)]
  have hdfactor : deriv (fun ξ ↦ B + 2 - cosh (β * ξ) ^ 2) x =
      -2 * β * cosh (β * x) * sinh (β * x) := by
    rw [deriv_const_sub, deriv_cosh_sq]; ring
  have hdnum : deriv (fun ξ ↦ β * cosh (β * ξ) * (B + 2 - cosh (β * ξ) ^ 2)) x =
      β ^ 2 * sinh (β * x) * (B + 2 - 3 * cosh (β * x) ^ 2) := by
    rw [deriv_fun_mul (hleft x) (hfactor x), deriv_const_mul β (differentiable_cosh_comp β x),
      deriv_cosh_comp, hdfactor]
    ring
  rw [hdnum, deriv_denom_pow B β x 2]
  field_simp [hD]; ring

/-- Differentiability of `deriv (deriv (hypSinhProfile B β))` for `B > 0`. -/
theorem differentiable_deriv_deriv_hypSinhProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (deriv (hypSinhProfile B β))) := by
  rw [funext (deriv_deriv_hypSinhProfile hB β)]
  have hC2 := differentiable_cosh_sq β
  have hnum : Differentiable ℝ (fun x ↦ sinh (β * x) * β ^ 2 *
      (B ^ 2 - 6 * B * cosh (β * x) ^ 2 + 2 * B + cosh (β * x) ^ 4 - 6 * cosh (β * x) ^ 2)) :=
    ((differentiable_sinh_comp β).mul (differentiable_const (β ^ 2))).mul
      (((((differentiable_const (B ^ 2)).sub ((differentiable_const (6 * B)).mul hC2)).add
        (differentiable_const (2 * B))).add (differentiable_cosh_pow_four β)).sub
        ((differentiable_const (6 : ℝ)).mul hC2))
  exact hnum.div (differentiable_denom_pow B β 3) (fun x ↦ denom_pow_ne_zero hB β x 3)

/-! ### Profile 3: `cosh(β x) / (B + cosh(β x)^2)` -/

/-- The even hyperbolic cosine quotient profile `x ↦ cosh(β x) / (B + cosh(β x)^2)`. -/
@[expose] noncomputable def hypCoshProfile (B β x : ℝ) : ℝ :=
  cosh (β * x) / (B + cosh (β * x) ^ 2)

/-- Unapplied function identity for `hypCoshProfile`. -/
theorem hypCoshProfile_def (B β : ℝ) :
    hypCoshProfile B β = fun x ↦ cosh (β * x) / (B + cosh (β * x) ^ 2) := rfl
/-- Evaluation lemma for `hypCoshProfile`. -/
@[simp] theorem hypCoshProfile_apply (B β x : ℝ) :
    hypCoshProfile B β x = cosh (β * x) / (B + cosh (β * x) ^ 2) := rfl
/-- Even parity of `hypCoshProfile`. -/
theorem hypCoshProfile_neg (B β x : ℝ) :
    hypCoshProfile B β (-x) = hypCoshProfile B β x := by
  simp only [hypCoshProfile_apply, mul_neg, cosh_neg]

/-- Differentiability of `hypCoshProfile B β` for `B > 0`. -/
theorem differentiable_hypCoshProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (hypCoshProfile B β) :=
  (differentiable_cosh_comp β).div (differentiable_denom B β)
    (fun x ↦ add_cosh_sq_ne_zero hB (β * x))

/-- First derivative of `hypCoshProfile B β`. -/
theorem deriv_hypCoshProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (hypCoshProfile B β) x =
      β * sinh (β * x) * (B - cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 2 := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  rw [hypCoshProfile_def,
    deriv_fun_div (differentiable_cosh_comp β x) (differentiable_denom B β x) hD,
    deriv_cosh_comp, deriv_const_add, deriv_cosh_sq]
  ring

/-- Differentiability of `deriv (hypCoshProfile B β)` for `B > 0`. -/
theorem differentiable_deriv_hypCoshProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (hypCoshProfile B β)) := by
  rw [funext (deriv_hypCoshProfile hB β)]
  have hnum : Differentiable ℝ (fun x ↦ β * sinh (β * x) * (B - cosh (β * x) ^ 2)) :=
    ((differentiable_const β).mul (differentiable_sinh_comp β)).mul
      ((differentiable_const B).sub (differentiable_cosh_sq β))
  exact hnum.div (differentiable_denom_pow B β 2) (fun x ↦ denom_pow_ne_zero hB β x 2)

/-- Closed-form second derivative of `hypCoshProfile B β`. -/
theorem deriv_deriv_hypCoshProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (deriv (hypCoshProfile B β)) x =
      cosh (β * x) * β ^ 2 *
        (B ^ 2 - 6 * B * cosh (β * x) ^ 2 + 6 * B + cosh (β * x) ^ 4 -
          2 * cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 3 := by
  rw [funext (deriv_hypCoshProfile hB β)]
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  have hleft : Differentiable ℝ (fun ξ ↦ β * sinh (β * ξ)) :=
    (differentiable_const β).mul (differentiable_sinh_comp β)
  have hfactor : Differentiable ℝ (fun ξ ↦ B - cosh (β * ξ) ^ 2) :=
    (differentiable_const B).sub (differentiable_cosh_sq β)
  have hnum : Differentiable ℝ (fun ξ ↦ β * sinh (β * ξ) * (B - cosh (β * ξ) ^ 2)) :=
    hleft.mul hfactor
  rw [deriv_fun_div (hnum x) (differentiable_denom_pow B β 2 x) (denom_pow_ne_zero hB β x 2)]
  have hdfactor : deriv (fun ξ ↦ B - cosh (β * ξ) ^ 2) x =
      -2 * β * cosh (β * x) * sinh (β * x) := by
    rw [deriv_const_sub, deriv_cosh_sq]; ring
  have hdnum : deriv (fun ξ ↦ β * sinh (β * ξ) * (B - cosh (β * ξ) ^ 2)) x =
      β ^ 2 * cosh (β * x) * (B + 2 - 3 * cosh (β * x) ^ 2) := by
    rw [deriv_fun_mul (hleft x) (hfactor x), deriv_const_mul β (differentiable_sinh_comp β x),
      deriv_sinh_comp, hdfactor]
    calc
      β * (β * cosh (β * x)) * (B - cosh (β * x) ^ 2) +
          β * sinh (β * x) * (-2 * β * cosh (β * x) * sinh (β * x))
          = β ^ 2 * cosh (β * x) * (B - cosh (β * x) ^ 2 - 2 * sinh (β * x) ^ 2) := by ring
      _ = β ^ 2 * cosh (β * x) * (B + 2 - 3 * cosh (β * x) ^ 2) := by rw [sinh_sq_eq]; ring
  rw [hdnum, deriv_denom_pow B β x 2]
  field_simp [hD]; rw [sinh_sq_eq]; ring

/-- Differentiability of `deriv (deriv (hypCoshProfile B β))` for `B > 0`. -/
theorem differentiable_deriv_deriv_hypCoshProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (deriv (hypCoshProfile B β))) := by
  rw [funext (deriv_deriv_hypCoshProfile hB β)]
  have hC2 := differentiable_cosh_sq β
  have hnum : Differentiable ℝ (fun x ↦ cosh (β * x) * β ^ 2 *
      (B ^ 2 - 6 * B * cosh (β * x) ^ 2 + 6 * B + cosh (β * x) ^ 4 - 2 * cosh (β * x) ^ 2)) :=
    ((differentiable_cosh_comp β).mul (differentiable_const (β ^ 2))).mul
      (((((differentiable_const (B ^ 2)).sub ((differentiable_const (6 * B)).mul hC2)).add
        (differentiable_const (6 * B))).add (differentiable_cosh_pow_four β)).sub
        ((differentiable_const (2 : ℝ)).mul hC2))
  exact hnum.div (differentiable_denom_pow B β 3) (fun x ↦ denom_pow_ne_zero hB β x 3)

/-! ### Profile 4: `cosh(β x) * sinh(β x) / (B + cosh(β x)^2)` -/

/-- The odd hyperbolic product quotient profile
`x ↦ cosh(β x) * sinh(β x) / (B + cosh(β x)^2)`. -/
@[expose] noncomputable def hypCoshSinhProfile (B β x : ℝ) : ℝ :=
  cosh (β * x) * sinh (β * x) / (B + cosh (β * x) ^ 2)

/-- Unapplied function identity for `hypCoshSinhProfile`. -/
theorem hypCoshSinhProfile_def (B β : ℝ) :
    hypCoshSinhProfile B β = fun x ↦ cosh (β * x) * sinh (β * x) / (B + cosh (β * x) ^ 2) := rfl
/-- Evaluation lemma for `hypCoshSinhProfile`. -/
@[simp] theorem hypCoshSinhProfile_apply (B β x : ℝ) :
    hypCoshSinhProfile B β x = cosh (β * x) * sinh (β * x) / (B + cosh (β * x) ^ 2) := rfl
/-- Odd parity of `hypCoshSinhProfile`. -/
theorem hypCoshSinhProfile_neg (B β x : ℝ) :
    hypCoshSinhProfile B β (-x) = -hypCoshSinhProfile B β x := by
  simp only [hypCoshSinhProfile_apply, mul_neg, cosh_neg, sinh_neg, neg_div]

/-- Differentiability of `hypCoshSinhProfile B β` for `B > 0`. -/
theorem differentiable_hypCoshSinhProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (hypCoshSinhProfile B β) :=
  ((differentiable_cosh_comp β).mul (differentiable_sinh_comp β)).div
    (differentiable_denom B β) (fun x ↦ add_cosh_sq_ne_zero hB (β * x))

/-- First derivative of `hypCoshSinhProfile B β`. -/
theorem deriv_hypCoshSinhProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (hypCoshSinhProfile B β) x =
      β * (2 * B * cosh (β * x) ^ 2 - B + cosh (β * x) ^ 2) / (B + cosh (β * x) ^ 2) ^ 2 := by
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  have hnum : Differentiable ℝ (fun ξ ↦ cosh (β * ξ) * sinh (β * ξ)) :=
    (differentiable_cosh_comp β).mul (differentiable_sinh_comp β)
  rw [hypCoshSinhProfile_def, deriv_fun_div (hnum x) (differentiable_denom B β x) hD,
    deriv_cosh_mul_sinh_comp, deriv_const_add, deriv_cosh_sq]
  field_simp [hD]
  rw [sinh_sq_eq]
  ring

/-- Differentiability of `deriv (hypCoshSinhProfile B β)` for `B > 0`. -/
theorem differentiable_deriv_hypCoshSinhProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (hypCoshSinhProfile B β)) := by
  rw [funext (deriv_hypCoshSinhProfile hB β)]
  have hnum : Differentiable ℝ (fun x ↦
      β * (2 * B * cosh (β * x) ^ 2 - B + cosh (β * x) ^ 2)) :=
    (differentiable_const β).mul
      ((((differentiable_const (2 * B)).mul (differentiable_cosh_sq β)).sub
        (differentiable_const B)).add (differentiable_cosh_sq β))
  exact hnum.div (differentiable_denom_pow B β 2) (fun x ↦ denom_pow_ne_zero hB β x 2)

/-- Closed-form second derivative of `hypCoshSinhProfile B β`. -/
theorem deriv_deriv_hypCoshSinhProfile {B : ℝ} (hB : 0 < B) (β x : ℝ) :
    deriv (deriv (hypCoshSinhProfile B β)) x =
      2 * cosh (β * x) * sinh (β * x) * β ^ 2 *
        (2 * B ^ 2 - 2 * B * cosh (β * x) ^ 2 + 3 * B - cosh (β * x) ^ 2) /
          (B + cosh (β * x) ^ 2) ^ 3 := by
  rw [funext (deriv_hypCoshSinhProfile hB β)]
  have hD : B + cosh (β * x) ^ 2 ≠ 0 := add_cosh_sq_ne_zero hB (β * x)
  have hfactor : Differentiable ℝ (fun ξ ↦ 2 * B * cosh (β * ξ) ^ 2 - B + cosh (β * ξ) ^ 2) :=
    (((differentiable_const (2 * B)).mul (differentiable_cosh_sq β)).sub
      (differentiable_const B)).add (differentiable_cosh_sq β)
  rw [deriv_fun_div ((hfactor x).const_mul β) (differentiable_denom_pow B β 2 x)
    (denom_pow_ne_zero hB β x 2)]
  have hdfactor : deriv (fun ξ ↦ 2 * B * cosh (β * ξ) ^ 2 - B + cosh (β * ξ) ^ 2) x =
      2 * β * (2 * B + 1) * cosh (β * x) * sinh (β * x) := by
    have hC2 := (differentiable_cosh_sq β x).hasDerivAt.congr_deriv (deriv_cosh_sq β x)
    convert (((hC2.const_mul (2 * B)).sub_const B).add hC2).deriv using 1; ring
  have hdnum : deriv (fun ξ ↦ β * (2 * B * cosh (β * ξ) ^ 2 - B + cosh (β * ξ) ^ 2)) x =
      2 * β ^ 2 * (2 * B + 1) * cosh (β * x) * sinh (β * x) := by
    rw [deriv_const_mul β (hfactor x), hdfactor]; ring
  rw [hdnum, deriv_denom_pow B β x 2]
  field_simp [hD]; ring

/-- Differentiability of `deriv (deriv (hypCoshSinhProfile B β))` for `B > 0`. -/
theorem differentiable_deriv_deriv_hypCoshSinhProfile {B : ℝ} (hB : 0 < B) (β : ℝ) :
    Differentiable ℝ (deriv (deriv (hypCoshSinhProfile B β))) := by
  rw [funext (deriv_deriv_hypCoshSinhProfile hB β)]
  have hC2 := differentiable_cosh_sq β
  have hnum : Differentiable ℝ (fun x ↦ 2 * cosh (β * x) * sinh (β * x) * β ^ 2 *
      (2 * B ^ 2 - 2 * B * cosh (β * x) ^ 2 + 3 * B - cosh (β * x) ^ 2)) :=
    ((((differentiable_const (2 : ℝ)).mul (differentiable_cosh_comp β)).mul
      (differentiable_sinh_comp β)).mul (differentiable_const (β ^ 2))).mul
      ((((differentiable_const (2 * B ^ 2)).sub ((differentiable_const (2 * B)).mul hC2)).add
        (differentiable_const (3 * B))).sub hC2)
  exact hnum.div (differentiable_denom_pow B β 3) (fun x ↦ denom_pow_ne_zero hB β x 3)

end Papers.arxiv_2209_06976
