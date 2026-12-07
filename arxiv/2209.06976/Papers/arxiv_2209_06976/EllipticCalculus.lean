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

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt

import Papers.arxiv_2209_06976.Defs
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Identities
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Derivative Calculus for Jacobi Elliptic Profiles

This module proves differentiability and closed-form second- and third-order derivative formulas
for the Jacobi elliptic profiles (`sn`, `cn`, `dn`), their quotients (`1 / dn`, `sn / dn`,
`cn / dn`), and rational combinations with denominator `1 + B * cn ^ 2` (`B > 0`) used in
Sections 2.2, 3.1, Appendix A, and Appendix B of Khare–Saxena (`arXiv:2209.06976v1`).

## Main declarations

* `Papers.arxiv_2209_06976.deriv2_comp_mul`: second-derivative scaling rule for `ξ ↦ F (β * ξ)`.
* `Papers.arxiv_2209_06976.deriv2_jacobiSn`, `Papers.arxiv_2209_06976.deriv3_jacobiSn`,
  `Papers.arxiv_2209_06976.deriv2_jacobiCn`, `Papers.arxiv_2209_06976.deriv3_jacobiCn`,
  `Papers.arxiv_2209_06976.deriv2_jacobiDn`, `Papers.arxiv_2209_06976.deriv3_jacobiDn`:
  second and third derivatives of the basic Jacobi elliptic functions.
* `Papers.arxiv_2209_06976.deriv2_inv_jacobiDn`,
  `Papers.arxiv_2209_06976.deriv3_inv_jacobiDn`,
  `Papers.arxiv_2209_06976.deriv2_jacobiSn_div_jacobiDn`,
  `Papers.arxiv_2209_06976.deriv3_jacobiSn_div_jacobiDn`,
  `Papers.arxiv_2209_06976.deriv2_jacobiCn_div_jacobiDn`,
  `Papers.arxiv_2209_06976.deriv3_jacobiCn_div_jacobiDn`:
  second and third derivatives of `1 / dn`, `sn / dn`, and `cn / dn`.
* `Papers.arxiv_2209_06976.deriv2_jacobiCn_div_one_add_mul_jacobiCn_sq`,
  `Papers.arxiv_2209_06976.deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq`,
  `Papers.arxiv_2209_06976.deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq`,
  `Papers.arxiv_2209_06976.deriv2_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq`,
  `Papers.arxiv_2209_06976.deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq`,
  `Papers.arxiv_2209_06976.deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq`:
  second derivatives of the rational Jacobi elliptic profiles with denominator `1 + B * cn ^ 2`.

## Source correspondence

* `main.tex` (v1):
  - Section 2.2 (periodic coupled nonlocal NLS profiles `cn`, `dn`, `sn`, `sn dn`, `sn cn`,
    `cn dn`, and rational profiles divided by `1 + B cn^2`), Section 3.1 (coupled nonlocal
    mKdV third-order ODEs), Appendix A, and Appendix B.
-/

public section

namespace Papers.arxiv_2209_06976

open TauCeti.Real

/-! ### General higher-derivative helpers and Jacobi elliptic identities -/

private lemma differentiable_of_hasDerivAt {F F' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ) : Differentiable ℝ F :=
  fun ξ ↦ (hF ξ).differentiableAt

private lemma deriv_eq_of_hasDerivAt {F F' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ) : deriv F = F' :=
  funext fun ξ ↦ (hF ξ).deriv

private lemma differentiable_deriv_of_hasDerivAt {F F' F'' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ)
    (hF' : ∀ ξ : ℝ, HasDerivAt F' (F'' ξ) ξ) : Differentiable ℝ (deriv F) := by
  rw [deriv_eq_of_hasDerivAt hF]
  exact differentiable_of_hasDerivAt hF'

private lemma differentiable_deriv2_of_hasDerivAt {F F' F'' F''' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ)
    (hF' : ∀ ξ : ℝ, HasDerivAt F' (F'' ξ) ξ)
    (hF'' : ∀ ξ : ℝ, HasDerivAt F'' (F''' ξ) ξ) : Differentiable ℝ (deriv (deriv F)) := by
  rw [deriv_eq_of_hasDerivAt hF, deriv_eq_of_hasDerivAt hF']
  exact differentiable_of_hasDerivAt hF''

private lemma deriv2_eq_of_hasDerivAt {F F' F'' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ)
    (hF' : ∀ ξ : ℝ, HasDerivAt F' (F'' ξ) ξ) (ξ : ℝ) :
    deriv (deriv F) ξ = F'' ξ := by
  rw [deriv_eq_of_hasDerivAt hF, deriv_eq_of_hasDerivAt hF']

private lemma deriv3_eq_of_hasDerivAt {F F' F'' F''' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ)
    (hF' : ∀ ξ : ℝ, HasDerivAt F' (F'' ξ) ξ)
    (hF'' : ∀ ξ : ℝ, HasDerivAt F'' (F''' ξ) ξ) (ξ : ℝ) :
    deriv (deriv (deriv F)) ξ = F''' ξ := by
  rw [deriv_eq_of_hasDerivAt hF, deriv_eq_of_hasDerivAt hF', deriv_eq_of_hasDerivAt hF'']

private lemma jacobiSn_sq_eq (k ξ : ℝ) :
    jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma jacobiDn_sq_eq {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
  have hd := jacobiDn_sq hk.le ξ
  have hs := jacobiSn_sq_eq k ξ
  linear_combination hd - k ^ 2 * hs

private lemma jacobiDn_cube_eq {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 3 = jacobiDn k ξ * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) := by
  calc
    jacobiDn k ξ ^ 3 = jacobiDn k ξ * jacobiDn k ξ ^ 2 := by ring
    _ = jacobiDn k ξ * (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) := by rw [jacobiDn_sq_eq hk ξ]

private lemma jacobiDn_fourth_eq {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 4 = (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) ^ 2 := by
  calc
    jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 := by ring
    _ = (1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2) ^ 2 := by rw [jacobiDn_sq_eq hk ξ]

private lemma one_add_mul_jacobiCn_sq_pos {B : ℝ} (hB : 0 < B) (k ξ : ℝ) :
    0 < 1 + B * jacobiCn k ξ ^ 2 := by
  have hc : 0 ≤ jacobiCn k ξ ^ 2 := sq_nonneg _
  positivity

private lemma hasDerivAt_jacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x ^ 2)
      (-2 * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ) ξ := by
  convert (hasDerivAt_jacobiCn hk ξ).pow 2 using 1
  ring

private lemma hasDerivAt_jacobiDn_sq {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiDn k x ^ 2)
      (-2 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ) ξ := by
  convert (hasDerivAt_jacobiDn hk ξ).pow 2 using 1
  ring

private lemma hasDerivAt_jacobiSn_mul_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiSn k x * jacobiDn k x)
      (jacobiCn k ξ * jacobiDn k ξ ^ 2 - k ^ 2 * jacobiSn k ξ ^ 2 * jacobiCn k ξ) ξ := by
  convert (hasDerivAt_jacobiSn hk ξ).mul (hasDerivAt_jacobiDn hk ξ) using 1
  ring

private lemma hasDerivAt_jacobiSn_mul_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiSn k x * jacobiCn k x)
      (jacobiCn k ξ ^ 2 * jacobiDn k ξ - jacobiSn k ξ ^ 2 * jacobiDn k ξ) ξ := by
  convert (hasDerivAt_jacobiSn hk ξ).mul (hasDerivAt_jacobiCn hk ξ) using 1
  ring

private lemma hasDerivAt_jacobiCn_mul_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x * jacobiDn k x)
      (-jacobiSn k ξ * jacobiDn k ξ ^ 2 - k ^ 2 * jacobiSn k ξ * jacobiCn k ξ ^ 2) ξ := by
  convert (hasDerivAt_jacobiCn hk ξ).mul (hasDerivAt_jacobiDn hk ξ) using 1
  ring

/-- Second-derivative rescaling rule for `ξ ↦ F (β * ξ)`. -/
theorem deriv2_comp_mul (F : ℝ → ℝ) (hF0 : Differentiable ℝ F)
    (hF1 : Differentiable ℝ (deriv F)) (β x : ℝ) :
    deriv (deriv (fun ξ ↦ F (β * ξ))) x = β ^ 2 * deriv (deriv F) (β * x) := by
  have hd1_at : ∀ ξ : ℝ, deriv (fun y ↦ F (β * y)) ξ = β * deriv F (β * ξ) := by
    intro ξ
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) (β * 1) ξ := (hasDerivAt_id ξ).const_mul β
    have hcomp := ((hF0 (β * ξ)).hasDerivAt.comp ξ hlin).deriv
    simpa [Function.comp_def, mul_comm] using hcomp
  have hd1 : deriv (fun y ↦ F (β * y)) = fun ξ ↦ β * deriv F (β * ξ) := funext hd1_at
  rw [hd1]
  have hlin2 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) x := (hasDerivAt_id x).const_mul β
  have hcomp2 : HasDerivAt (fun ξ : ℝ ↦ deriv F (β * ξ)) (deriv (deriv F) (β * x) * (β * 1)) x :=
    (hF1 (β * x)).hasDerivAt.comp x hlin2
  have hmul := (hcomp2.const_mul β).deriv
  simpa [Function.comp_def, sq, mul_assoc, mul_left_comm, mul_comm] using hmul

/-! ### Basic Jacobi elliptic functions (`sn`, `cn`, `dn`) -/

private lemma hasDerivAt_jacobiSn' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x * jacobiDn k x)
      (-jacobiSn k ξ * (2 * jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 2 + 1)) ξ := by
  convert hasDerivAt_jacobiCn_mul_jacobiDn hk ξ using 1
  simp only [jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_jacobiSn'' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -jacobiSn k x * (2 * jacobiCn k x ^ 2 * k ^ 2 - k ^ 2 + 1))
      (-jacobiCn k ξ * jacobiDn k ξ * (6 * jacobiCn k ξ ^ 2 * k ^ 2 - 5 * k ^ 2 + 1)) ξ := by
  have hc2 := (((hasDerivAt_jacobiCn_sq hk ξ).const_mul 2).mul_const (k ^ 2)).sub_const (k ^ 2)
    |>.add_const 1
  convert ((hasDerivAt_jacobiSn hk ξ).neg).mul hc2 using 1
  simp only [Pi.neg_apply]
  ring_nf
  simp only [jacobiSn_sq_eq k ξ]; ring

/-- Differentiability of `jacobiSn k` for `k ^ 2 < 1`. -/
theorem differentiable_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiSn k) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiSn hk)

/-- Differentiability of `deriv (jacobiSn k)` for `k ^ 2 < 1`. -/
theorem differentiable_deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (jacobiSn k)) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiSn hk) (hasDerivAt_jacobiSn' hk)

/-- Differentiability of `deriv (deriv (jacobiSn k))` for `k ^ 2 < 1`. -/
theorem differentiable_deriv2_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (deriv (jacobiSn k))) :=
  differentiable_deriv2_of_hasDerivAt (hasDerivAt_jacobiSn hk) (hasDerivAt_jacobiSn' hk)
    (hasDerivAt_jacobiSn'' hk)

/-- Second derivative of `jacobiSn k` for `k ^ 2 < 1`. -/
theorem deriv2_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (jacobiSn k)) ξ =
      -jacobiSn k ξ * (2 * jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 2 + 1) :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiSn hk) (hasDerivAt_jacobiSn' hk) ξ

/-- Third derivative of `jacobiSn k` for `k ^ 2 < 1`. -/
theorem deriv3_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (deriv (jacobiSn k))) ξ =
      -jacobiCn k ξ * jacobiDn k ξ * (6 * jacobiCn k ξ ^ 2 * k ^ 2 - 5 * k ^ 2 + 1) :=
  deriv3_eq_of_hasDerivAt (hasDerivAt_jacobiSn hk) (hasDerivAt_jacobiSn' hk)
    (hasDerivAt_jacobiSn'' hk) ξ

private lemma hasDerivAt_jacobiCn' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -jacobiSn k x * jacobiDn k x)
      (-jacobiCn k ξ * (2 * jacobiCn k ξ ^ 2 * k ^ 2 - 2 * k ^ 2 + 1)) ξ := by
  convert ((hasDerivAt_jacobiSn hk ξ).neg).mul (hasDerivAt_jacobiDn hk ξ) using 1
  simp only [Pi.neg_apply]
  ring_nf
  simp only [jacobiSn_sq_eq k ξ, jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_jacobiCn'' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -jacobiCn k x * (2 * jacobiCn k x ^ 2 * k ^ 2 - 2 * k ^ 2 + 1))
      (jacobiDn k ξ * jacobiSn k ξ * (6 * jacobiCn k ξ ^ 2 * k ^ 2 - 2 * k ^ 2 + 1)) ξ := by
  have hc2 := (((hasDerivAt_jacobiCn_sq hk ξ).const_mul 2).mul_const (k ^ 2)).sub_const (2 * k ^ 2)
    |>.add_const 1
  convert ((hasDerivAt_jacobiCn hk ξ).neg).mul hc2 using 1
  simp only [Pi.neg_apply]; ring

/-- Differentiability of `jacobiCn k` for `k ^ 2 < 1`. -/
theorem differentiable_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiCn k) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiCn hk)

/-- Differentiability of `deriv (jacobiCn k)` for `k ^ 2 < 1`. -/
theorem differentiable_deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (jacobiCn k)) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiCn hk) (hasDerivAt_jacobiCn' hk)

/-- Differentiability of `deriv (deriv (jacobiCn k))` for `k ^ 2 < 1`. -/
theorem differentiable_deriv2_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (deriv (jacobiCn k))) :=
  differentiable_deriv2_of_hasDerivAt (hasDerivAt_jacobiCn hk) (hasDerivAt_jacobiCn' hk)
    (hasDerivAt_jacobiCn'' hk)

/-- Second derivative of `jacobiCn k` for `k ^ 2 < 1`. -/
theorem deriv2_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (jacobiCn k)) ξ =
      -jacobiCn k ξ * (2 * jacobiCn k ξ ^ 2 * k ^ 2 - 2 * k ^ 2 + 1) :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiCn hk) (hasDerivAt_jacobiCn' hk) ξ

/-- Third derivative of `jacobiCn k` for `k ^ 2 < 1`. -/
theorem deriv3_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (deriv (jacobiCn k))) ξ =
      jacobiDn k ξ * jacobiSn k ξ * (6 * jacobiCn k ξ ^ 2 * k ^ 2 - 2 * k ^ 2 + 1) :=
  deriv3_eq_of_hasDerivAt (hasDerivAt_jacobiCn hk) (hasDerivAt_jacobiCn' hk)
    (hasDerivAt_jacobiCn'' hk) ξ

private lemma hasDerivAt_jacobiDn' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -k ^ 2 * jacobiSn k x * jacobiCn k x)
      (-jacobiDn k ξ * k ^ 2 * (2 * jacobiCn k ξ ^ 2 - 1)) ξ := by
  convert (((hasDerivAt_jacobiSn hk ξ).const_mul (-k ^ 2)).mul (hasDerivAt_jacobiCn hk ξ)) using 1
  ring_nf
  simp only [jacobiSn_sq_eq k ξ]; ring

private lemma hasDerivAt_jacobiDn'' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -jacobiDn k x * k ^ 2 * (2 * jacobiCn k x ^ 2 - 1))
      (jacobiCn k ξ * k ^ 2 * jacobiSn k ξ *
        (6 * jacobiCn k ξ ^ 2 * k ^ 2 - 5 * k ^ 2 + 4)) ξ := by
  have hc2 := ((hasDerivAt_jacobiCn_sq hk ξ).const_mul 2).sub_const 1
  convert (((hasDerivAt_jacobiDn hk ξ).neg).mul_const (k ^ 2)).mul hc2 using 1
  simp only [Pi.neg_apply]
  ring_nf
  simp only [jacobiDn_sq_eq hk ξ]; ring

/-- Differentiability of `jacobiDn k` for `k ^ 2 < 1`. -/
theorem differentiable_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) : Differentiable ℝ (jacobiDn k) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiDn hk)

/-- Differentiability of `deriv (jacobiDn k)` for `k ^ 2 < 1`. -/
theorem differentiable_deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (jacobiDn k)) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiDn hk) (hasDerivAt_jacobiDn' hk)

/-- Differentiability of `deriv (deriv (jacobiDn k))` for `k ^ 2 < 1`. -/
theorem differentiable_deriv2_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (deriv (jacobiDn k))) :=
  differentiable_deriv2_of_hasDerivAt (hasDerivAt_jacobiDn hk) (hasDerivAt_jacobiDn' hk)
    (hasDerivAt_jacobiDn'' hk)

/-- Second derivative of `jacobiDn k` for `k ^ 2 < 1`. -/
theorem deriv2_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (jacobiDn k)) ξ =
      -jacobiDn k ξ * k ^ 2 * (2 * jacobiCn k ξ ^ 2 - 1) :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiDn hk) (hasDerivAt_jacobiDn' hk) ξ

/-- Third derivative of `jacobiDn k` for `k ^ 2 < 1`. -/
theorem deriv3_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (deriv (jacobiDn k))) ξ =
      jacobiCn k ξ * k ^ 2 * jacobiSn k ξ *
        (6 * jacobiCn k ξ ^ 2 * k ^ 2 - 5 * k ^ 2 + 4) :=
  deriv3_eq_of_hasDerivAt (hasDerivAt_jacobiDn hk) (hasDerivAt_jacobiDn' hk)
    (hasDerivAt_jacobiDn'' hk) ξ

/-! ### Quotient Jacobi elliptic functions (`1 / dn`, `sn / dn`, `cn / dn`) -/

private lemma hasDerivAt_inv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 / jacobiDn k x)
      (k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  simp only [one_div]
  convert (hasDerivAt_jacobiDn hk ξ).inv hd using 1
  ring

private lemma hasDerivAt_inv_jacobiDn' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ k ^ 2 * jacobiSn k x * jacobiCn k x / jacobiDn k x ^ 2)
      (-k ^ 2 * (jacobiCn k ξ ^ 2 * k ^ 2 - 2 * jacobiCn k ξ ^ 2 - k ^ 2 + 1) /
        jacobiDn k ξ ^ 3) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hnum := ((hasDerivAt_jacobiSn hk ξ).const_mul (k ^ 2)).mul (hasDerivAt_jacobiCn hk ξ)
  convert hnum.div (hasDerivAt_jacobiDn_sq hk ξ) (pow_ne_zero 2 hd) using 1
  simp only [Pi.mul_apply]
  field_simp [hd]
  ring_nf
  simp only [jacobiSn_sq_eq k ξ, jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_inv_jacobiDn'' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ -k ^ 2 * (jacobiCn k x ^ 2 * k ^ 2 - 2 * jacobiCn k x ^ 2 - k ^ 2 + 1) /
        jacobiDn k x ^ 3)
      (-jacobiCn k ξ * k ^ 2 * jacobiSn k ξ *
        (jacobiCn k ξ ^ 2 * k ^ 4 - 2 * jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 4 - 3 * k ^ 2 + 4) /
        jacobiDn k ξ ^ 4) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hc2 := hasDerivAt_jacobiCn_sq hk ξ
  have hpoly := (((hc2.mul_const (k ^ 2)).sub (hc2.const_mul 2)).sub_const (k ^ 2)
    |>.add_const 1).const_mul (-k ^ 2)
  convert hpoly.div ((hasDerivAt_jacobiDn hk ξ).pow 3) (pow_ne_zero 3 hd) using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp [hd]
  ring_nf
  simp only [jacobiDn_fourth_eq hk ξ, jacobiDn_sq_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ 1 / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem differentiable_inv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (fun ξ ↦ 1 / jacobiDn k ξ) :=
  differentiable_of_hasDerivAt (hasDerivAt_inv_jacobiDn hk)

/-- Differentiability of `deriv (fun ξ ↦ 1 / jacobiDn k ξ)` for `k ^ 2 < 1`. -/
theorem differentiable_deriv_inv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (fun ξ ↦ 1 / jacobiDn k ξ)) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_inv_jacobiDn hk) (hasDerivAt_inv_jacobiDn' hk)

/-- Differentiability of `deriv (deriv (fun ξ ↦ 1 / jacobiDn k ξ))` for `k ^ 2 < 1`. -/
theorem differentiable_deriv2_inv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (deriv (fun ξ ↦ 1 / jacobiDn k ξ))) :=
  differentiable_deriv2_of_hasDerivAt (hasDerivAt_inv_jacobiDn hk) (hasDerivAt_inv_jacobiDn' hk)
    (hasDerivAt_inv_jacobiDn'' hk)

/-- Second derivative of `ξ ↦ 1 / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem deriv2_inv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (fun x ↦ 1 / jacobiDn k x)) ξ =
      -k ^ 2 * (jacobiCn k ξ ^ 2 * k ^ 2 - 2 * jacobiCn k ξ ^ 2 - k ^ 2 + 1) /
        jacobiDn k ξ ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_inv_jacobiDn hk) (hasDerivAt_inv_jacobiDn' hk) ξ

/-- Third derivative of `ξ ↦ 1 / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem deriv3_inv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (deriv (fun x ↦ 1 / jacobiDn k x))) ξ =
      -jacobiCn k ξ * k ^ 2 * jacobiSn k ξ *
        (jacobiCn k ξ ^ 2 * k ^ 4 - 2 * jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 4 - 3 * k ^ 2 + 4) /
        jacobiDn k ξ ^ 4 :=
  deriv3_eq_of_hasDerivAt (hasDerivAt_inv_jacobiDn hk) (hasDerivAt_inv_jacobiDn' hk)
    (hasDerivAt_inv_jacobiDn'' hk) ξ

private lemma hasDerivAt_jacobiSn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiSn k x / jacobiDn k x)
      (jacobiCn k ξ / jacobiDn k ξ ^ 2) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  convert (hasDerivAt_jacobiSn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hd using 1
  field_simp [hd]
  simp only [jacobiSn_sq_eq k ξ, jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_jacobiSn_div_jacobiDn' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x / jacobiDn k x ^ 2)
      (jacobiSn k ξ * (jacobiCn k ξ ^ 2 * k ^ 2 + k ^ 2 - 1) / jacobiDn k ξ ^ 3) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  convert (hasDerivAt_jacobiCn hk ξ).div (hasDerivAt_jacobiDn_sq hk ξ) (pow_ne_zero 2 hd) using 1
  field_simp [hd]
  simp only [jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_jacobiSn_div_jacobiDn'' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ jacobiSn k x * (jacobiCn k x ^ 2 * k ^ 2 + k ^ 2 - 1) / jacobiDn k x ^ 3)
      (-jacobiCn k ξ *
        (4 * jacobiCn k ξ ^ 2 * k ^ 4 - 5 * jacobiCn k ξ ^ 2 * k ^ 2 - 4 * k ^ 4 + 3 * k ^ 2 + 1) /
        jacobiDn k ξ ^ 4) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hpoly := (((hasDerivAt_jacobiCn_sq hk ξ).mul_const (k ^ 2)).add_const (k ^ 2)).sub_const 1
  convert ((hasDerivAt_jacobiSn hk ξ).mul hpoly).div ((hasDerivAt_jacobiDn hk ξ).pow 3)
    (pow_ne_zero 3 hd) using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp [hd]
  ring_nf
  simp only [jacobiDn_fourth_eq hk ξ, jacobiDn_sq_eq hk ξ, jacobiSn_sq_eq k ξ]; ring

/-- Differentiability of `ξ ↦ jacobiSn k ξ / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem differentiable_jacobiSn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (fun ξ ↦ jacobiSn k ξ / jacobiDn k ξ) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiSn_div_jacobiDn hk)

/-- Differentiability of `deriv (fun ξ ↦ jacobiSn k ξ / jacobiDn k ξ)` for `k ^ 2 < 1`. -/
theorem differentiable_deriv_jacobiSn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (fun ξ ↦ jacobiSn k ξ / jacobiDn k ξ)) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiSn_div_jacobiDn hk)
    (hasDerivAt_jacobiSn_div_jacobiDn' hk)

/-- Differentiability of `deriv (deriv (fun ξ ↦ jacobiSn k ξ / jacobiDn k ξ))` for `k ^ 2 < 1`. -/
theorem differentiable_deriv2_jacobiSn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (deriv (fun ξ ↦ jacobiSn k ξ / jacobiDn k ξ))) :=
  differentiable_deriv2_of_hasDerivAt (hasDerivAt_jacobiSn_div_jacobiDn hk)
    (hasDerivAt_jacobiSn_div_jacobiDn' hk) (hasDerivAt_jacobiSn_div_jacobiDn'' hk)

/-- Second derivative of `ξ ↦ jacobiSn k ξ / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem deriv2_jacobiSn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiSn k x / jacobiDn k x)) ξ =
      jacobiSn k ξ * (jacobiCn k ξ ^ 2 * k ^ 2 + k ^ 2 - 1) / jacobiDn k ξ ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiSn_div_jacobiDn hk)
    (hasDerivAt_jacobiSn_div_jacobiDn' hk) ξ

/-- Third derivative of `ξ ↦ jacobiSn k ξ / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem deriv3_jacobiSn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (deriv (fun x ↦ jacobiSn k x / jacobiDn k x))) ξ =
      -jacobiCn k ξ *
        (4 * jacobiCn k ξ ^ 2 * k ^ 4 - 5 * jacobiCn k ξ ^ 2 * k ^ 2 - 4 * k ^ 4 + 3 * k ^ 2 + 1) /
        jacobiDn k ξ ^ 4 :=
  deriv3_eq_of_hasDerivAt (hasDerivAt_jacobiSn_div_jacobiDn hk)
    (hasDerivAt_jacobiSn_div_jacobiDn' hk) (hasDerivAt_jacobiSn_div_jacobiDn'' hk) ξ

private lemma hasDerivAt_jacobiCn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x / jacobiDn k x)
      ((k - 1) * (k + 1) * jacobiSn k ξ / jacobiDn k ξ ^ 2) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  convert (hasDerivAt_jacobiCn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hd using 1
  field_simp [hd]
  simp only [jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_jacobiCn_div_jacobiDn' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ (k - 1) * (k + 1) * jacobiSn k x / jacobiDn k x ^ 2)
      (-jacobiCn k ξ * (k - 1) * (k + 1) * (jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 2 - 1) /
        jacobiDn k ξ ^ 3) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hnum := (hasDerivAt_jacobiSn hk ξ).const_mul ((k - 1) * (k + 1))
  convert hnum.div (hasDerivAt_jacobiDn_sq hk ξ) (pow_ne_zero 2 hd) using 1
  field_simp [hd]
  simp only [jacobiSn_sq_eq k ξ, jacobiDn_sq_eq hk ξ]; ring

private lemma hasDerivAt_jacobiCn_div_jacobiDn'' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ -jacobiCn k x * (k - 1) * (k + 1) * (jacobiCn k x ^ 2 * k ^ 2 - k ^ 2 - 1) /
        jacobiDn k x ^ 3)
      (-jacobiSn k ξ * (k - 1) * (k + 1) *
        (jacobiCn k ξ ^ 2 * k ^ 4 - 5 * jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 4 + 1) /
        jacobiDn k ξ ^ 4) ξ := by
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hpoly := (((hasDerivAt_jacobiCn_sq hk ξ).mul_const (k ^ 2)).sub_const (k ^ 2)).sub_const 1
  have hnum := ((((hasDerivAt_jacobiCn hk ξ).neg).mul_const (k - 1)).mul_const (k + 1)).mul hpoly
  convert hnum.div ((hasDerivAt_jacobiDn hk ξ).pow 3) (pow_ne_zero 3 hd) using 1
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp [hd]
  ring_nf
  simp only [jacobiDn_fourth_eq hk ξ, jacobiDn_sq_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ jacobiCn k ξ / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem differentiable_jacobiCn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (fun ξ ↦ jacobiCn k ξ / jacobiDn k ξ) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiCn_div_jacobiDn hk)

/-- Differentiability of `deriv (fun ξ ↦ jacobiCn k ξ / jacobiDn k ξ)` for `k ^ 2 < 1`. -/
theorem differentiable_deriv_jacobiCn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (fun ξ ↦ jacobiCn k ξ / jacobiDn k ξ)) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiCn_div_jacobiDn hk)
    (hasDerivAt_jacobiCn_div_jacobiDn' hk)

/-- Differentiability of `deriv (deriv (fun ξ ↦ jacobiCn k ξ / jacobiDn k ξ))` for `k ^ 2 < 1`. -/
theorem differentiable_deriv2_jacobiCn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (deriv (deriv (fun ξ ↦ jacobiCn k ξ / jacobiDn k ξ))) :=
  differentiable_deriv2_of_hasDerivAt (hasDerivAt_jacobiCn_div_jacobiDn hk)
    (hasDerivAt_jacobiCn_div_jacobiDn' hk) (hasDerivAt_jacobiCn_div_jacobiDn'' hk)

/-- Second derivative of `ξ ↦ jacobiCn k ξ / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem deriv2_jacobiCn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiCn k x / jacobiDn k x)) ξ =
      -jacobiCn k ξ * (k - 1) * (k + 1) * (jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 2 - 1) /
        jacobiDn k ξ ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiCn_div_jacobiDn hk)
    (hasDerivAt_jacobiCn_div_jacobiDn' hk) ξ

/-- Third derivative of `ξ ↦ jacobiCn k ξ / jacobiDn k ξ` for `k ^ 2 < 1`. -/
theorem deriv3_jacobiCn_div_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    deriv (deriv (deriv (fun x ↦ jacobiCn k x / jacobiDn k x))) ξ =
      -jacobiSn k ξ * (k - 1) * (k + 1) *
        (jacobiCn k ξ ^ 2 * k ^ 4 - 5 * jacobiCn k ξ ^ 2 * k ^ 2 - k ^ 4 + 1) /
        jacobiDn k ξ ^ 4 :=
  deriv3_eq_of_hasDerivAt (hasDerivAt_jacobiCn_div_jacobiDn hk)
    (hasDerivAt_jacobiCn_div_jacobiDn' hk) (hasDerivAt_jacobiCn_div_jacobiDn'' hk) ξ

/-! ### Rational Jacobi elliptic functions with denominator `1 + B * cn ^ 2` (`B > 0`) -/

private lemma hasDerivAt_one_add_mul_jacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) (B ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 + B * jacobiCn k x ^ 2)
      (-2 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ) ξ := by
  convert ((hasDerivAt_jacobiCn_sq hk ξ).const_mul B).const_add 1 using 1
  ring

private lemma hasDerivAt_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    {f f' : ℝ → ℝ} (hf : ∀ ξ : ℝ, HasDerivAt f (f' ξ) ξ) (ξ : ℝ) :
    HasDerivAt (fun x ↦ f x / (1 + B * jacobiCn k x ^ 2))
      ((f' ξ * (1 + B * jacobiCn k ξ ^ 2) +
          2 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * f ξ) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  have hg : 1 + B * jacobiCn k ξ ^ 2 ≠ 0 := (one_add_mul_jacobiCn_sq_pos hB k ξ).ne'
  convert (hf ξ).div (hasDerivAt_one_add_mul_jacobiCn_sq hk B ξ) hg using 1
  field_simp [hg]; ring

private lemma hasDerivAt_div_one_add_mul_jacobiCn_sq_sq {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    {N N' : ℝ → ℝ} (hN : ∀ ξ : ℝ, HasDerivAt N (N' ξ) ξ) (ξ : ℝ) :
    HasDerivAt (fun x ↦ N x / (1 + B * jacobiCn k x ^ 2) ^ 2)
      ((N' ξ * (1 + B * jacobiCn k ξ ^ 2) +
          4 * B * jacobiSn k ξ * jacobiCn k ξ * jacobiDn k ξ * N ξ) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hg : 1 + B * jacobiCn k ξ ^ 2 ≠ 0 := (one_add_mul_jacobiCn_sq_pos hB k ξ).ne'
  have hg' : B * jacobiCn k ξ ^ 2 + 1 ≠ 0 := by linarith [one_add_mul_jacobiCn_sq_pos hB k ξ]
  convert (hN ξ).div ((hasDerivAt_one_add_mul_jacobiCn_sq hk B ξ).pow 2) (pow_ne_zero 2 hg) using 1
  simp only [Pi.pow_apply]
  have hpow : (1 + B * jacobiCn k ξ ^ 2) ^ 3 = (B * jacobiCn k ξ ^ 2 + 1) ^ 3 := by ring
  rw [← hpow]
  field_simp [hg]; ring

/-! #### `cn / (1 + B * cn ^ 2)` -/

private lemma hasDerivAt_jacobiCn_div_denom {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x / (1 + B * jacobiCn k x ^ 2))
      ((jacobiSn k ξ * jacobiDn k ξ * (B * jacobiCn k ξ ^ 2 - 1)) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq hk hB (hasDerivAt_jacobiCn hk) ξ using 3
  ring

private lemma hasDerivAt_jacobiCn_div_denom' {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ (jacobiSn k x * jacobiDn k x * (B * jacobiCn k x ^ 2 - 1)) /
        (1 + B * jacobiCn k x ^ 2) ^ 2)
      (jacobiCn k ξ *
        (2 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          2 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 2 * B ^ 2 * jacobiCn k ξ ^ 2 +
          6 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 12 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 6 * B * k ^ 2 - 6 * B - 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          2 * k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hnum : ∀ x : ℝ, HasDerivAt _ _ x := fun x ↦
    (hasDerivAt_jacobiSn_mul_jacobiDn hk x).mul
      (((hasDerivAt_jacobiCn_sq hk x).const_mul B).sub_const 1)
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq_sq hk hB hnum ξ using 3
  simp only [Pi.mul_apply]
  ring_nf
  simp only [jacobiSn_sq_eq k ξ, jacobiDn_sq_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)` for `k ^ 2 < 1`,
`B > 0`. -/
theorem differentiable_jacobiCn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (fun ξ ↦ jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiCn_div_denom hk hB)

/-- Differentiability of `deriv (fun ξ ↦ jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2))`. -/
theorem differentiable_deriv_jacobiCn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (deriv (fun ξ ↦ jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2))) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiCn_div_denom hk hB)
    (hasDerivAt_jacobiCn_div_denom' hk hB)

/-- Second derivative of `ξ ↦ jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)` for `k ^ 2 < 1`,
`B > 0`. -/
theorem deriv2_jacobiCn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiCn k x / (1 + B * jacobiCn k x ^ 2))) ξ =
      jacobiCn k ξ *
        (2 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          2 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 2 * B ^ 2 * jacobiCn k ξ ^ 2 +
          6 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 12 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 6 * B * k ^ 2 - 6 * B - 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          2 * k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiCn_div_denom hk hB)
    (hasDerivAt_jacobiCn_div_denom' hk hB) ξ

/-! #### `dn / (1 + B * cn ^ 2)` -/

private lemma hasDerivAt_jacobiDn_div_denom {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiDn k x / (1 + B * jacobiCn k x ^ 2))
      ((jacobiSn k ξ * jacobiCn k ξ *
          (2 * B * jacobiDn k ξ ^ 2 - k ^ 2 * (1 + B * jacobiCn k ξ ^ 2))) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq hk hB (hasDerivAt_jacobiDn hk) ξ using 3
  ring

private lemma hasDerivAt_jacobiDn_div_denom' {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦
        (jacobiSn k x * jacobiCn k x *
            (2 * B * jacobiDn k x ^ 2 - k ^ 2 * (1 + B * jacobiCn k x ^ 2))) /
          (1 + B * jacobiCn k x ^ 2) ^ 2)
      (jacobiDn k ξ *
        (5 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - 4 * B ^ 2 * jacobiCn k ξ ^ 4 -
          6 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k ξ ^ 2 +
          6 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 10 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          4 * B * jacobiCn k ξ ^ 2 + 2 * B * k ^ 2 - 2 * B - 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          k ^ 2) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hnum : ∀ x : ℝ, HasDerivAt _ _ x := fun x ↦
    (hasDerivAt_jacobiSn_mul_jacobiCn hk x).mul
      (((hasDerivAt_jacobiDn_sq hk x).const_mul (2 * B)).sub
        ((((hasDerivAt_jacobiCn_sq hk x).const_mul B).const_add 1).const_mul (k ^ 2)))
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq_sq hk hB hnum ξ using 3
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring_nf
  simp only [jacobiSn_sq_eq k ξ, jacobiDn_cube_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)` for `k ^ 2 < 1`,
`B > 0`. -/
theorem differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (fun ξ ↦ jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiDn_div_denom hk hB)

/-- Differentiability of `deriv (fun ξ ↦ jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2))`. -/
theorem differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (deriv (fun ξ ↦ jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2))) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiDn_div_denom hk hB)
    (hasDerivAt_jacobiDn_div_denom' hk hB)

/-- Second derivative of `ξ ↦ jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)` for `k ^ 2 < 1`,
`B > 0`. -/
theorem deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiDn k x / (1 + B * jacobiCn k x ^ 2))) ξ =
      jacobiDn k ξ *
        (5 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - 4 * B ^ 2 * jacobiCn k ξ ^ 4 -
          6 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k ξ ^ 2 +
          6 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 10 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          4 * B * jacobiCn k ξ ^ 2 + 2 * B * k ^ 2 - 2 * B - 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          k ^ 2) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiDn_div_denom hk hB)
    (hasDerivAt_jacobiDn_div_denom' hk hB) ξ

/-! #### `sn / (1 + B * cn ^ 2)` -/

private lemma hasDerivAt_jacobiSn_div_denom {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiSn k x / (1 + B * jacobiCn k x ^ 2))
      ((jacobiCn k ξ * jacobiDn k ξ * (1 + B * (2 - jacobiCn k ξ ^ 2))) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq hk hB (hasDerivAt_jacobiSn hk) ξ using 3
  ring_nf
  simp only [jacobiSn_sq_eq k ξ]; ring

private lemma hasDerivAt_jacobiSn_div_denom' {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ (jacobiCn k x * jacobiDn k x * (1 + B * (2 - jacobiCn k x ^ 2))) /
        (1 + B * jacobiCn k x ^ 2) ^ 2)
      (jacobiSn k ξ *
        (5 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          6 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k ξ ^ 2 +
          6 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 10 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 2 * B * k ^ 2 - 2 * B - 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hnum : ∀ x : ℝ, HasDerivAt _ _ x := fun x ↦
    (hasDerivAt_jacobiCn_mul_jacobiDn hk x).mul
      ((((hasDerivAt_jacobiCn_sq hk x).const_sub 2).const_mul B).const_add 1)
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq_sq hk hB hnum ξ using 3
  simp only [Pi.mul_apply]
  ring_nf
  simp only [jacobiDn_sq_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2)` for `k ^ 2 < 1`,
`B > 0`. -/
theorem differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (fun ξ ↦ jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2)) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiSn_div_denom hk hB)

/-- Differentiability of `deriv (fun ξ ↦ jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2))`. -/
theorem differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (deriv (fun ξ ↦ jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2))) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiSn_div_denom hk hB)
    (hasDerivAt_jacobiSn_div_denom' hk hB)

/-- Second derivative of `ξ ↦ jacobiSn k ξ / (1 + B * jacobiCn k ξ ^ 2)` for `k ^ 2 < 1`,
`B > 0`. -/
theorem deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiSn k x / (1 + B * jacobiCn k x ^ 2))) ξ =
      jacobiSn k ξ *
        (5 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          6 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k ξ ^ 2 +
          6 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 10 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 2 * B * k ^ 2 - 2 * B - 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiSn_div_denom hk hB)
    (hasDerivAt_jacobiSn_div_denom' hk hB) ξ

/-! #### `(sn * dn) / (1 + B * cn ^ 2)` -/

private lemma hasDerivAt_jacobiSn_mul_jacobiDn_div_denom {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiSn k x * jacobiDn k x / (1 + B * jacobiCn k x ^ 2))
      ((jacobiCn k ξ * (jacobiDn k ξ ^ 2 * (1 + B * (2 - jacobiCn k ξ ^ 2)) -
          k ^ 2 * (1 - jacobiCn k ξ ^ 2) * (1 + B * jacobiCn k ξ ^ 2))) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq hk hB (hasDerivAt_jacobiSn_mul_jacobiDn hk) ξ
    using 3
  ring_nf
  simp only [jacobiSn_sq_eq k ξ]; ring

private lemma hasDerivAt_jacobiSn_mul_jacobiDn_div_denom' {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ (jacobiCn k x * (jacobiDn k x ^ 2 * (1 + B * (2 - jacobiCn k x ^ 2)) -
          k ^ 2 * (1 - jacobiCn k x ^ 2) * (1 + B * jacobiCn k x ^ 2))) /
        (1 + B * jacobiCn k x ^ 2) ^ 2)
      (jacobiDn k ξ * jacobiSn k ξ *
        (2 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          6 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k ξ ^ 2 +
          2 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 12 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 2 * B * k ^ 2 - 2 * B - 6 * jacobiCn k ξ ^ 2 * k ^ 2 +
          2 * k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hnum : ∀ x : ℝ, HasDerivAt _ _ x := fun x ↦
    (hasDerivAt_jacobiCn hk x).mul
      (((hasDerivAt_jacobiDn_sq hk x).mul
          ((((hasDerivAt_jacobiCn_sq hk x).const_sub 2).const_mul B).const_add 1)).sub
        ((((hasDerivAt_jacobiCn_sq hk x).const_sub 1).const_mul (k ^ 2)).mul
          (((hasDerivAt_jacobiCn_sq hk x).const_mul B).const_add 1)))
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq_sq hk hB hnum ξ using 3
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring_nf
  simp only [jacobiDn_cube_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ jacobiSn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)`. -/
theorem differentiable_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (fun ξ ↦ jacobiSn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiSn_mul_jacobiDn_div_denom hk hB)

/-- Differentiability of `deriv (fun ξ ↦ jacobiSn k ξ * jacobiDn k ξ / (1 + B * cn^2))`. -/
theorem differentiable_deriv_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B) :
    Differentiable ℝ
      (deriv (fun ξ ↦ jacobiSn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2))) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiSn_mul_jacobiDn_div_denom hk hB)
    (hasDerivAt_jacobiSn_mul_jacobiDn_div_denom' hk hB)

/-- Second derivative of `ξ ↦ jacobiSn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)`. -/
theorem deriv2_jacobiSn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiSn k x * jacobiDn k x / (1 + B * jacobiCn k x ^ 2))) ξ =
      jacobiDn k ξ * jacobiSn k ξ *
        (2 * B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          6 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 6 * B ^ 2 * jacobiCn k ξ ^ 2 +
          2 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 12 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 2 * B * k ^ 2 - 2 * B - 6 * jacobiCn k ξ ^ 2 * k ^ 2 +
          2 * k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiSn_mul_jacobiDn_div_denom hk hB)
    (hasDerivAt_jacobiSn_mul_jacobiDn_div_denom' hk hB) ξ

/-! #### `(sn * cn) / (1 + B * cn ^ 2)` -/

private lemma hasDerivAt_jacobiSn_mul_jacobiCn_div_denom {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiSn k x * jacobiCn k x / (1 + B * jacobiCn k x ^ 2))
      ((jacobiDn k ξ * ((2 * jacobiCn k ξ ^ 2 - 1) * (1 + B * jacobiCn k ξ ^ 2) +
          2 * B * (1 - jacobiCn k ξ ^ 2) * jacobiCn k ξ ^ 2)) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq hk hB (hasDerivAt_jacobiSn_mul_jacobiCn hk) ξ
    using 3
  ring_nf
  simp only [jacobiSn_sq_eq k ξ]; ring

private lemma hasDerivAt_jacobiSn_mul_jacobiCn_div_denom' {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ (jacobiDn k x * ((2 * jacobiCn k x ^ 2 - 1) * (1 + B * jacobiCn k x ^ 2) +
          2 * B * (1 - jacobiCn k x ^ 2) * jacobiCn k x ^ 2)) /
        (1 + B * jacobiCn k x ^ 2) ^ 2)
      (jacobiCn k ξ * jacobiSn k ξ *
        (B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - 2 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          2 * B ^ 2 * jacobiCn k ξ ^ 2 + 2 * B * jacobiCn k ξ ^ 4 * k ^ 2 -
          10 * B * jacobiCn k ξ ^ 2 * k ^ 2 + 4 * B * jacobiCn k ξ ^ 2 + 6 * B * k ^ 2 -
          6 * B - 6 * jacobiCn k ξ ^ 2 * k ^ 2 + 5 * k ^ 2 - 4) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hnum : ∀ x : ℝ, HasDerivAt _ _ x := fun x ↦
    (hasDerivAt_jacobiDn hk x).mul
      (((((hasDerivAt_jacobiCn_sq hk x).const_mul 2).sub_const 1).mul
          (((hasDerivAt_jacobiCn_sq hk x).const_mul B).const_add 1)).add
        ((((hasDerivAt_jacobiCn_sq hk x).const_sub 1).const_mul (2 * B)).mul
          (hasDerivAt_jacobiCn_sq hk x)))
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq_sq hk hB hnum ξ using 3
  simp only [Pi.mul_apply, Pi.add_apply]
  ring_nf
  simp only [jacobiDn_sq_eq hk ξ]; ring

/-- Differentiability of `ξ ↦ jacobiSn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)`. -/
theorem differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (fun ξ ↦ jacobiSn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiSn_mul_jacobiCn_div_denom hk hB)

/-- Differentiability of `deriv (fun ξ ↦ jacobiSn k ξ * jacobiCn k ξ / (1 + B * cn^2))`. -/
theorem differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq {k B : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B) :
    Differentiable ℝ
      (deriv (fun ξ ↦ jacobiSn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2))) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiSn_mul_jacobiCn_div_denom hk hB)
    (hasDerivAt_jacobiSn_mul_jacobiCn_div_denom' hk hB)

/-- Second derivative of `ξ ↦ jacobiSn k ξ * jacobiCn k ξ / (1 + B * jacobiCn k ξ ^ 2)`. -/
theorem deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiSn k x * jacobiCn k x / (1 + B * jacobiCn k x ^ 2))) ξ =
      jacobiCn k ξ * jacobiSn k ξ *
        (B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - 2 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 +
          2 * B ^ 2 * jacobiCn k ξ ^ 2 + 2 * B * jacobiCn k ξ ^ 4 * k ^ 2 -
          10 * B * jacobiCn k ξ ^ 2 * k ^ 2 + 4 * B * jacobiCn k ξ ^ 2 + 6 * B * k ^ 2 -
          6 * B - 6 * jacobiCn k ξ ^ 2 * k ^ 2 + 5 * k ^ 2 - 4) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiSn_mul_jacobiCn_div_denom hk hB)
    (hasDerivAt_jacobiSn_mul_jacobiCn_div_denom' hk hB) ξ

/-! #### `(cn * dn) / (1 + B * cn ^ 2)` -/

private lemma hasDerivAt_jacobiCn_mul_jacobiDn_div_denom {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x * jacobiDn k x / (1 + B * jacobiCn k x ^ 2))
      ((jacobiSn k ξ * jacobiDn k ξ ^ 2 *
          (2 * B * jacobiCn k ξ ^ 2 - (1 + B * jacobiCn k ξ ^ 2)) -
        k ^ 2 * jacobiSn k ξ * jacobiCn k ξ ^ 2 * (1 + B * jacobiCn k ξ ^ 2)) /
        (1 + B * jacobiCn k ξ ^ 2) ^ 2) ξ := by
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq hk hB (hasDerivAt_jacobiCn_mul_jacobiDn hk) ξ
    using 3
  ring

private lemma hasDerivAt_jacobiCn_mul_jacobiDn_div_denom' {k B : ℝ} (hk : k ^ 2 < 1) (hB : 0 < B)
    (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ (jacobiSn k x * jacobiDn k x ^ 2 *
            (2 * B * jacobiCn k x ^ 2 - (1 + B * jacobiCn k x ^ 2)) -
          k ^ 2 * jacobiSn k x * jacobiCn k x ^ 2 * (1 + B * jacobiCn k x ^ 2)) /
        (1 + B * jacobiCn k x ^ 2) ^ 2)
      (jacobiCn k ξ * jacobiDn k ξ *
        (B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          2 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 2 * B ^ 2 * jacobiCn k ξ ^ 2 +
          2 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 10 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 6 * B * k ^ 2 - 6 * B - 6 * jacobiCn k ξ ^ 2 * k ^ 2 +
          5 * k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3) ξ := by
  have hnum : ∀ x : ℝ, HasDerivAt _ _ x := fun x ↦
    (((hasDerivAt_jacobiSn hk x).mul (hasDerivAt_jacobiDn_sq hk x)).mul
        (((hasDerivAt_jacobiCn_sq hk x).const_mul (2 * B)).sub
          (((hasDerivAt_jacobiCn_sq hk x).const_mul B).const_add 1))).sub
      ((((hasDerivAt_jacobiSn hk x).const_mul (k ^ 2)).mul (hasDerivAt_jacobiCn_sq hk x)).mul
        (((hasDerivAt_jacobiCn_sq hk x).const_mul B).const_add 1))
  convert hasDerivAt_div_one_add_mul_jacobiCn_sq_sq hk hB hnum ξ using 3
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring_nf
  simp only [jacobiDn_cube_eq hk ξ, jacobiSn_sq_eq k ξ]; ring

/-- Differentiability of `ξ ↦ jacobiCn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)`. -/
theorem differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) :
    Differentiable ℝ (fun ξ ↦ jacobiCn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)) :=
  differentiable_of_hasDerivAt (hasDerivAt_jacobiCn_mul_jacobiDn_div_denom hk hB)

/-- Differentiability of `deriv (fun ξ ↦ jacobiCn k ξ * jacobiDn k ξ / (1 + B * cn^2))`. -/
theorem differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ}
    (hk : k ^ 2 < 1) (hB : 0 < B) :
    Differentiable ℝ
      (deriv (fun ξ ↦ jacobiCn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2))) :=
  differentiable_deriv_of_hasDerivAt (hasDerivAt_jacobiCn_mul_jacobiDn_div_denom hk hB)
    (hasDerivAt_jacobiCn_mul_jacobiDn_div_denom' hk hB)

/-- Second derivative of `ξ ↦ jacobiCn k ξ * jacobiDn k ξ / (1 + B * jacobiCn k ξ ^ 2)`. -/
theorem deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq {k B : ℝ} (hk : k ^ 2 < 1)
    (hB : 0 < B) (ξ : ℝ) :
    deriv (deriv (fun x ↦ jacobiCn k x * jacobiDn k x / (1 + B * jacobiCn k x ^ 2))) ξ =
      jacobiCn k ξ * jacobiDn k ξ *
        (B ^ 2 * jacobiCn k ξ ^ 4 * k ^ 2 - B ^ 2 * jacobiCn k ξ ^ 4 -
          2 * B ^ 2 * jacobiCn k ξ ^ 2 * k ^ 2 + 2 * B ^ 2 * jacobiCn k ξ ^ 2 +
          2 * B * jacobiCn k ξ ^ 4 * k ^ 2 - 10 * B * jacobiCn k ξ ^ 2 * k ^ 2 +
          6 * B * jacobiCn k ξ ^ 2 + 6 * B * k ^ 2 - 6 * B - 6 * jacobiCn k ξ ^ 2 * k ^ 2 +
          5 * k ^ 2 - 1) /
        (B * jacobiCn k ξ ^ 2 + 1) ^ 3 :=
  deriv2_eq_of_hasDerivAt (hasDerivAt_jacobiCn_mul_jacobiDn_div_denom hk hB)
    (hasDerivAt_jacobiCn_mul_jacobiDn_div_denom' hk hB) ξ

/-! ### Complex shift `Δ = K(k) + i K'(k) / 2` for `JacobiElliptic.complexSn` -/

private lemma comp_modulus_sq_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.sqrt (1 - k ^ 2) ^ 2 < 1 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  rw [Real.sq_sqrt (by linarith)]
  nlinarith [sq_pos_of_pos hk0]

private lemma sqrt_one_sub_comp_sq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.sqrt (1 - Real.sqrt (1 - k ^ 2) ^ 2) = k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  rw [Real.sq_sqrt (by linarith), show 1 - (1 - k ^ 2) = k ^ 2 by ring, Real.sqrt_sq hk0.le]

private lemma jacobiDn_comp_halfK' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiDn (Real.sqrt (1 - k ^ 2)) (legendreK (Real.sqrt (1 - k ^ 2)) / 2) =
      Real.sqrt k := by
  rw [Real.jacobiDn_legendreK_div_two (comp_modulus_sq_lt_one hk0 hk1),
    sqrt_one_sub_comp_sq hk0 hk1]

private lemma jacobiSn_comp_halfK' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiSn (Real.sqrt (1 - k ^ 2)) (legendreK (Real.sqrt (1 - k ^ 2)) / 2) =
      1 / Real.sqrt (1 + k) := by
  rw [Real.jacobiSn_legendreK_div_two (comp_modulus_sq_lt_one hk0 hk1),
    sqrt_one_sub_comp_sq hk0 hk1]

private lemma jacobiCn_comp_halfK' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiCn (Real.sqrt (1 - k ^ 2)) (legendreK (Real.sqrt (1 - k ^ 2)) / 2) =
      Real.sqrt k / Real.sqrt (1 + k) := by
  rw [Real.jacobiCn_legendreK_div_two (comp_modulus_sq_lt_one hk0 hk1),
    sqrt_one_sub_comp_sq hk0 hk1, Real.sqrt_div hk0.le (1 + k)]

private lemma complexDen_real_add_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ξ : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I
    JacobiElliptic.complexDen k ((ξ : ℂ) + Δ) =
      k * (1 - k) * (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2) / jacobiDn k ξ ^ 2 := by
  intro Δ
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have h1pk : 0 < 1 + k := by linarith
  have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk2 ξ).ne'
  have hdn_sq : jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
    have h1 := jacobiDn_sq hk2.le ξ
    have h2 := jacobiSn_sq_eq k ξ
    nlinarith
  have hre : ((ξ : ℂ) + Δ).re = ξ + legendreK k := by
    simp [Δ, Complex.add_re, Complex.mul_re]
  have him : ((ξ : ℂ) + Δ).im = legendreK (Real.sqrt (1 - k ^ 2)) / 2 := by
    simp [Δ, Complex.add_im, Complex.mul_im]
  rw [JacobiElliptic.complexDen_def, hre, him,
    JacobiElliptic.jacobiSn_add_quarterPeriod hk2 ξ,
    jacobiSn_comp_halfK' hk0 hk1, jacobiCn_comp_halfK' hk0 hk1]
  have hsk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hs1k : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt h1pk.le
  have hs1k_ne : Real.sqrt (1 + k) ≠ 0 := (Real.sqrt_pos.mpr h1pk).ne'
  field_simp [hdn, h1k.ne', h1pk.ne', hs1k_ne]
  rw [hsk, hs1k, hdn_sq]
  ring

private lemma complexDen_real_sub_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ξ : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I
    JacobiElliptic.complexDen k ((ξ : ℂ) - Δ) =
      k * (1 - k) * (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2) / jacobiDn k ξ ^ 2 := by
  intro Δ
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have h1pk : 0 < 1 + k := by linarith
  have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk2 ξ).ne'
  have hdn_sq : jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
    have h1 := jacobiDn_sq hk2.le ξ
    have h2 := jacobiSn_sq_eq k ξ
    nlinarith
  have hre : ((ξ : ℂ) - Δ).re = ξ - legendreK k := by
    simp [Δ, Complex.sub_re, Complex.mul_re]
  have him : ((ξ : ℂ) - Δ).im = -(legendreK (Real.sqrt (1 - k ^ 2)) / 2) := by
    simp [Δ, Complex.sub_im, Complex.mul_im]
  rw [JacobiElliptic.complexDen_def, hre, him, jacobiCn_neg, jacobiSn_neg, neg_sq,
    JacobiElliptic.jacobiSn_sub_quarterPeriod hk2 ξ,
    jacobiSn_comp_halfK' hk0 hk1, jacobiCn_comp_halfK' hk0 hk1]
  have hsk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hs1k : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt h1pk.le
  have hs1k_ne : Real.sqrt (1 + k) ≠ 0 := (Real.sqrt_pos.mpr h1pk).ne'
  field_simp [hdn, h1k.ne', h1pk.ne', hs1k_ne]
  rw [hsk, hs1k, hdn_sq]
  ring

/-- The complex shift `Δ = K(k) + i K'(k) / 2` is not a pole of `JacobiElliptic.complexSn k`
when `0 < k < 1`. -/
theorem not_isComplexPole_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ JacobiElliptic.IsComplexPole k
      ((legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hden := complexDen_real_add_quarterHalfShift hk0 hk1 0
  simp only [Complex.ofReal_zero, zero_add, jacobiCn_zero, one_pow, mul_one,
    jacobiDn_zero] at hden
  rw [JacobiElliptic.isComplexPole_iff_den_eq_zero, hden]
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hB : 0 < 1 + k / (1 - k) := by positivity
  positivity

/-- For every real `ξ`, `ξ + (K(k) + i K'(k) / 2)` is not a pole of `JacobiElliptic.complexSn k`.
-/
theorem not_isComplexPole_real_add_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ξ : ℝ) :
    ¬ JacobiElliptic.IsComplexPole k
      ((ξ : ℂ) +
        ((legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I)) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hdn : 0 < jacobiDn k ξ ^ 2 := sq_pos_of_pos (jacobiDn_pos hk2 ξ)
  have hden : 0 < 1 + (k / (1 - k)) * jacobiCn k ξ ^ 2 := by positivity
  rw [JacobiElliptic.isComplexPole_iff_den_eq_zero, complexDen_real_add_quarterHalfShift hk0 hk1 ξ]
  positivity

/-- For every real `ξ`, `ξ - (K(k) + i K'(k) / 2)` is not a pole of `JacobiElliptic.complexSn k`.
-/
theorem not_isComplexPole_real_sub_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ξ : ℝ) :
    ¬ JacobiElliptic.IsComplexPole k
      ((ξ : ℂ) -
        ((legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I)) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hdn : 0 < jacobiDn k ξ ^ 2 := sq_pos_of_pos (jacobiDn_pos hk2 ξ)
  have hden : 0 < 1 + (k / (1 - k)) * jacobiCn k ξ ^ 2 := by positivity
  rw [JacobiElliptic.isComplexPole_iff_den_eq_zero, complexDen_real_sub_quarterHalfShift hk0 hk1 ξ]
  positivity

/-- Exact value of `JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2`:
`sn(Δ, k) = 1 / √k` (so `sn(Δ, k)² = 1 / k`, equivalently `sn(√m Δ, 1/m) = m^{1/4}`). -/
theorem complexSn_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    JacobiElliptic.complexSn k
      ((legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I) =
      ((Real.sqrt k)⁻¹ : ℂ) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hden_val : JacobiElliptic.complexDen k
      ((legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I) = k := by
    have h0 := complexDen_real_add_quarterHalfShift hk0 hk1 0
    simp only [Complex.ofReal_zero, zero_add, jacobiCn_zero, one_pow, mul_one,
      jacobiDn_zero] at h0
    rw [h0]
    have h1k : 1 - k ≠ 0 := (sub_pos.mpr hk1).ne'
    field_simp [h1k]
    ring
  have hre : ((legendreK k : ℂ) +
      (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I).re = legendreK k := by
    simp [Complex.add_re, Complex.mul_re]
  have him : ((legendreK k : ℂ) +
      (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I).im =
      legendreK (Real.sqrt (1 - k ^ 2)) / 2 := by
    simp [Complex.add_im, Complex.mul_im]
  rw [JacobiElliptic.complexSn_def, hden_val, hre, him,
    jacobiSn_legendreK hk2, jacobiCn_legendreK hk2, jacobiDn_comp_halfK' hk0 hk1]
  have hsk : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hk0).ne'
  have hk_eq : (k : ℂ) = (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hk0.le).symm
  simp only [zero_mul, Complex.ofReal_zero, add_zero]
  rw [hk_eq]
  field_simp [hsk]

/-- Explicit real-and-imaginary decomposition of `JacobiElliptic.complexSn k (ξ + Δ)` for real
`ξ` and `Δ = K(k) + i K'(k) / 2`. -/
theorem complexSn_real_add_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ξ : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I
    JacobiElliptic.complexSn k ((ξ : ℂ) + Δ) =
      (((Real.sqrt k)⁻¹ / (1 - k) * (jacobiDn k ξ * jacobiCn k ξ /
        (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) -
      Complex.I * (((Real.sqrt k)⁻¹ * (jacobiSn k ξ /
        (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) := by
  intro Δ
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have h1pk : 0 < 1 + k := by linarith
  have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk2 ξ).ne'
  have hden_pos : 0 < 1 + (k / (1 - k)) * jacobiCn k ξ ^ 2 := by positivity
  have hre : ((ξ : ℂ) + Δ).re = ξ + legendreK k := by simp [Δ, Complex.add_re, Complex.mul_re]
  have him : ((ξ : ℂ) + Δ).im = legendreK (Real.sqrt (1 - k ^ 2)) / 2 := by
    simp [Δ, Complex.add_im, Complex.mul_im]
  rw [JacobiElliptic.complexSn_def, complexDen_real_add_quarterHalfShift hk0 hk1 ξ, hre, him,
    JacobiElliptic.jacobiSn_add_quarterPeriod hk2 ξ,
    JacobiElliptic.jacobiCn_add_quarterPeriod hk2 ξ,
    JacobiElliptic.jacobiDn_add_quarterPeriod hk2 ξ,
    jacobiDn_comp_halfK' hk0 hk1, jacobiSn_comp_halfK' hk0 hk1, jacobiCn_comp_halfK' hk0 hk1]
  have hsqrt1k2 : Real.sqrt (1 - k ^ 2) ^ 2 = (1 - k) * (1 + k) := by
    rw [Real.sq_sqrt (by linarith)]; ring
  have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hs1pk2 : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt h1pk.le
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
  have hs1pk_ne : Real.sqrt (1 + k) ≠ 0 := (Real.sqrt_pos.mpr h1pk).ne'
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_mul, sub_zero,
    add_zero]
  · field_simp [hk0.ne', h1k.ne', hdn, hden_pos.ne', hsk_ne]
    rw [hsk2]
  · field_simp [hk0.ne', h1k.ne', hdn, hden_pos.ne', hsk_ne, hs1pk_ne]
    rw [hsqrt1k2]
    ring_nf
    rw [hsk2, hs1pk2]
    ring

/-- Explicit real-and-imaginary decomposition of `JacobiElliptic.complexSn k (ξ - Δ)` for real
`ξ` and `Δ = K(k) + i K'(k) / 2`. -/
theorem complexSn_real_sub_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ξ : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I
    JacobiElliptic.complexSn k ((ξ : ℂ) - Δ) =
      -(((Real.sqrt k)⁻¹ / (1 - k) * (jacobiDn k ξ * jacobiCn k ξ /
        (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) -
      Complex.I * (((Real.sqrt k)⁻¹ * (jacobiSn k ξ /
        (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) := by
  intro Δ
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have h1pk : 0 < 1 + k := by linarith
  have hdn : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk2 ξ).ne'
  have hden_pos : 0 < 1 + (k / (1 - k)) * jacobiCn k ξ ^ 2 := by positivity
  have hre : ((ξ : ℂ) - Δ).re = ξ - legendreK k := by simp [Δ, Complex.sub_re, Complex.mul_re]
  have him : ((ξ : ℂ) - Δ).im = -(legendreK (Real.sqrt (1 - k ^ 2)) / 2) := by
    simp [Δ, Complex.sub_im, Complex.mul_im]
  rw [JacobiElliptic.complexSn_def, complexDen_real_sub_quarterHalfShift hk0 hk1 ξ, hre, him,
    jacobiDn_neg, jacobiSn_neg, jacobiCn_neg,
    JacobiElliptic.jacobiSn_sub_quarterPeriod hk2 ξ,
    JacobiElliptic.jacobiCn_sub_quarterPeriod hk2 ξ,
    JacobiElliptic.jacobiDn_sub_quarterPeriod hk2 ξ,
    jacobiDn_comp_halfK' hk0 hk1, jacobiSn_comp_halfK' hk0 hk1, jacobiCn_comp_halfK' hk0 hk1]
  have hsqrt1k2 : Real.sqrt (1 - k ^ 2) ^ 2 = (1 - k) * (1 + k) := by
    rw [Real.sq_sqrt (by linarith)]; ring
  have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hs1pk2 : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt h1pk.le
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
  have hs1pk_ne : Real.sqrt (1 + k) ≠ 0 := (Real.sqrt_pos.mpr h1pk).ne'
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    mul_one, zero_mul, sub_zero, add_zero]
  · field_simp [hk0.ne', h1k.ne', hdn, hden_pos.ne', hsk_ne]
    rw [hsk2]
  · field_simp [hk0.ne', h1k.ne', hdn, hden_pos.ne', hsk_ne, hs1pk_ne]
    rw [hsqrt1k2]
    ring_nf
    rw [hsk2, hs1pk2]
    ring

/-- Complex-shift difference identity at `Δ = K(k) + i K'(k) / 2` and `B = k / (1 - k)`:
`sn(ξ + Δ, k) - sn(ξ - Δ, k) = (2 / (√k * (1 - k))) * dn(ξ, k) * cn(ξ, k) / (1 + B cn(ξ, k)²)`.
-/
theorem complexSn_add_sub_sub_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ξ : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I
    JacobiElliptic.complexSn k ((ξ : ℂ) + Δ) - JacobiElliptic.complexSn k ((ξ : ℂ) - Δ) =
      ((2 / (Real.sqrt k * (1 - k)) * (jacobiDn k ξ * jacobiCn k ξ /
        (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) := by
  intro Δ
  rw [complexSn_real_add_quarterHalfShift hk0 hk1 ξ,
    complexSn_real_sub_quarterHalfShift hk0 hk1 ξ]
  have hsk_ne : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hk0).ne'
  have h1k_ne : (1 - (k : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hk1).ne'
  push_cast
  field_simp [hsk_ne, h1k_ne]
  ring

/-- Complex-shift sum identity at `Δ = K(k) + i K'(k) / 2` and `B = k / (1 - k)`:
`sn(ξ + Δ, k) + sn(ξ - Δ, k) = -(2 i / √k) * sn(ξ, k) / (1 + B cn(ξ, k)²)`. -/
theorem complexSn_add_add_sub_quarterHalfShift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ξ : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK (Real.sqrt (1 - k ^ 2)) / 2 : ℂ) * Complex.I
    JacobiElliptic.complexSn k ((ξ : ℂ) + Δ) + JacobiElliptic.complexSn k ((ξ : ℂ) - Δ) =
      -Complex.I * ((2 / Real.sqrt k * (jacobiSn k ξ /
        (1 + (k / (1 - k)) * jacobiCn k ξ ^ 2)) : ℝ) : ℂ) := by
  intro Δ
  rw [complexSn_real_add_quarterHalfShift hk0 hk1 ξ,
    complexSn_real_sub_quarterHalfShift hk0 hk1 ξ]
  have hsk_ne : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hk0).ne'
  push_cast
  field_simp [hsk_ne]
  ring

end Papers.arxiv_2209_06976
