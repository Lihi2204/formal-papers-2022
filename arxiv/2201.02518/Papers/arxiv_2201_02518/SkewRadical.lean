module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v1),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Instances.Rat
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Skew Dyck Radical Series, Laurent Kernel Roots, and Rationalized Generating Series

This module constructs the formal power series radical
$\sqrt{1 - 6z^2 + 5z^4} \in \mathbb{Q}\llbracket X \rrbracket$, the kernel roots
$r_1, r_2 \in \mathbb{Q}\llparenthesis X \rrparenthesis$ together with their power-series
realizations $r_1^{-1}, r_2 \in \mathbb{Q}\llbracket X \rrbracket$, the bivariate and Laurent kernel
factorizations, geometric `tsum` evaluations in the coefficientwise topology on
$\mathbb{Q}\llbracket X \rrbracket$, the rationalized closed-form generating series for skew Dyck
paths with catastrophes, and their initial series expansions, formalizing the algebraic and
analytic-combinatorial core of Sections 3 and 4 of Helmut Prodinger,
*Skew Dyck paths with catastrophes* (`arXiv:2201.02518v1`).

## Main declarations

* `Papers.arxiv_2201_02518.skewRadical`: the unique formal power series
  $S \in \mathbb{Q}\llbracket X \rrbracket$ with constant term $1$ satisfying
  $S^2 = 1 - 6X^2 + 5X^4$, constructed from `TauCeti.sqrtOneAddFour` via substitution of
  $-X^2 (1 - X^2)^{-1}$.
* `Papers.arxiv_2201_02518.constantCoeff_skewRadical`,
  `Papers.arxiv_2201_02518.skewRadical_sq`,
  `Papers.arxiv_2201_02518.existsUnique_sq_eq_skewQuartic`: canonical characterization of
  `skewRadical`.
* `Papers.arxiv_2201_02518.skewInvRoot1Series`,
  `Papers.arxiv_2201_02518.skewRoot2Series`: formal power series representing
  $r_1^{-1} = 2X (1 + X^2 + S)^{-1}$ and $r_2 = (2 - X^2) r_1^{-1}$ in
  $\mathbb{Q}\llbracket X \rrbracket$, together with the kernel root identity
  `Papers.arxiv_2201_02518.skewKernel_eval_skewRoot2Series`, the bivariate kernel factorization
  `Papers.arxiv_2201_02518.bivariate_skewKernel_factor` in
  $(\mathbb{Q}\llbracket X \rrbracket)\llbracket X \rrbracket$, and geometric series evaluations
  `Papers.arxiv_2201_02518.summable_pow_skewInvRoot1Series`,
  `Papers.arxiv_2201_02518.tsum_pow_skewInvRoot1Series`,
  `Papers.arxiv_2201_02518.tsum_pow_add_skewInvRoot1Series`, and
  `Papers.arxiv_2201_02518.tsum_even_pow_add_two_skewInvRoot1Series`.
* `Papers.arxiv_2201_02518.laurentZ`, `Papers.arxiv_2201_02518.skewRoot1`,
  `Papers.arxiv_2201_02518.skewRoot2`: the Laurent indeterminate
  $z \in \mathbb{Q}\llparenthesis X \rrparenthesis$ and kernel roots
  $r_{1,2} = (1 + z^2 \pm \sqrt{1 - 6z^2 + 5z^4}) / (2z)$, bridged to `skewRoot2Series` and
  `skewInvRoot1Series` via `Papers.arxiv_2201_02518.coe_skewRoot2Series` and
  `Papers.arxiv_2201_02518.coe_skewInvRoot1Series`, with Vieta relations and kernel
  factorization `Papers.arxiv_2201_02518.laurent_skewKernel_factor`.
* `Papers.arxiv_2201_02518.skewCatDenom`, `Papers.arxiv_2201_02518.skewClosedF0`,
  `Papers.arxiv_2201_02518.skewPrintedTypoF0`,
  `Papers.arxiv_2201_02518.skewClosedExcursion`,
  `Papers.arxiv_2201_02518.skewClosedOpen`: the common sextic denominator and rationalized
  closed-form generating series, with rationalization identities
  `Papers.arxiv_2201_02518.skewClosedF0_linear_eq`,
  `Papers.arxiv_2201_02518.eq_skewClosedF0_of_linear_eq`,
  `Papers.arxiv_2201_02518.skewClosedExcursion_eq`,
  `Papers.arxiv_2201_02518.skewClosedOpen_eq`, and initial coefficient expansions through degrees
  $13$, $12$, and $11$.

## Source correspondence

* `arXiv:2201.02518v1`, Section 3 (lines 540–548) and Section 3 Theorem 1 (line 629):
  `skewRadical`, `skewInvRoot1Series`, `skewRoot2Series`, `bivariate_skewKernel_factor`,
  `skewRoot1`, `skewRoot2`, `laurent_skewKernel_factor`.
* `arXiv:2201.02518v1`, Section 3 (lines 555–590) and Section 4 (lines 645–647):
  `one_add_X_sq_sub_X_mul_skewRoot2Series_mul_skewInvRoot1Series`,
  `one_sub_X_mul_skewRoot2Series`, `one_sub_laurentZ_mul_skewRoot1_div_laurentZ`,
  `tsum_pow_skewInvRoot1Series`, `tsum_pow_add_skewInvRoot1Series`,
  `tsum_even_pow_add_two_skewInvRoot1Series`.
* `arXiv:2201.02518v1`, Section 3 (lines 593–619) and Theorem 1 (lines 632–640):
  `skewClosedF0`, `skewClosedF0_linear_eq`, `skewClosedExcursion`, `skewClosedExcursion_eq`,
  `skewClosedOpen`, `skewClosedOpen_eq`, `trunc_skewClosedF0`, `trunc_skewClosedExcursion`,
  `trunc_skewClosedOpen`, `map_coeff_skewClosedF0_range`,
  `map_coeff_skewClosedExcursion_range`, `map_coeff_skewClosedOpen_range`.

## Formalization Notes

* In Section 3 (`main.tex`, line 594 of `arXiv:2201.02518v1`), the displayed rationalized formula
  for $f_0$ prints a minus sign before $(1 - z^2 - z^3)\sqrt{1 - 6z^2 + 5z^4}$ in the numerator
  (`skewPrintedTypoF0`), which has constant coefficient $0$ (`constantCoeff_skewPrintedTypoF0`)
  instead of $1$. Solving the linear equation for $f_0$ gives a plus sign before
  $(1 - z^2 - z^3)\sqrt{1 - 6z^2 + 5z^4}$ (`skewClosedF0`, `skewClosedF0_linear_eq`), matching
  the paper's own series expansion on lines 598–599 (`map_coeff_skewClosedF0_range`) and downstream
  closed forms on lines 604, 614, 634, and 639.
-/

public section

namespace Papers.arxiv_2201_02518

noncomputable section

section SkewRadicalPowerSeries

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Formal power series radical $\sqrt{1 - 6X^2 + 5X^4}$ -/

private lemma eq_of_mul_unit_eq {a b u : ℚ⟦X⟧} (hu : constantCoeff u ≠ 0)
    (hmul : a * u = b * u) : a = b := by
  have hinv := PowerSeries.mul_inv_cancel u hu
  calc a = a * (u * u⁻¹) := by rw [hinv, mul_one]
    _ = (a * u) * u⁻¹ := by ring
    _ = (b * u) * u⁻¹ := by rw [hmul]
    _ = b * (u * u⁻¹) := by ring
    _ = b := by rw [hinv, mul_one]

private lemma one_sub_X_sq_sq_mul_one_add_four_neg_X_sq_inv :
    ((1 - X ^ 2 : ℚ⟦X⟧) ^ 2) * (1 + 4 * (-X ^ 2 * (1 - X ^ 2)⁻¹)) =
      1 - 6 * X ^ 2 + 5 * X ^ 4 := by
  have hinv : (1 - X ^ 2 : ℚ⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  linear_combination -4 * X ^ 2 * (1 - X ^ 2) * hinv

/-- The formal power series $\sqrt{1 - 6X^2 + 5X^4} \in \mathbb{Q}\llbracket X \rrbracket$ with
constant coefficient $1$, constructed as $(1 - X^2) \sqrt{1 + 4(-X^2 (1 - X^2)^{-1})}$ via
`TauCeti.sqrtOneAddFour`. -/
def skewRadical : ℚ⟦X⟧ :=
  (1 - X ^ 2) * (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)).subst (-X ^ 2 * (1 - X ^ 2)⁻¹)

/-- Unfolding identity for `skewRadical`. -/
theorem skewRadical_def :
    skewRadical =
      (1 - X ^ 2) *
        (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)).subst (-X ^ 2 * (1 - X ^ 2)⁻¹) := by
  rfl

/-- `skewRadical` has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_skewRadical : constantCoeff skewRadical = 1 := by
  have ha : constantCoeff (-X ^ 2 * (1 - X ^ 2)⁻¹ : ℚ⟦X⟧) = 0 := by simp
  have hc : constantCoeff (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      TauCeti.constantCoeff_sqrtOneAddFour, map_one]
  have hsub := constantCoeff_subst_of_constantCoeff_zero ha
    (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ))
  rw [Algebra.algebraMap_self_apply] at hsub
  rw [skewRadical_def, map_mul,
    show constantCoeff
        ((TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)).subst (-X ^ 2 * (1 - X ^ 2)⁻¹)) =
      constantCoeff (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)) from hsub, hc]
  simp

/-- The square of `skewRadical` in $\mathbb{Q}\llbracket X \rrbracket$ is
$1 - 6X^2 + 5X^4$. -/
@[simp]
theorem skewRadical_sq : skewRadical ^ 2 = 1 - 6 * X ^ 2 + 5 * X ^ 4 := by
  set a : ℚ⟦X⟧ := -X ^ 2 * (1 - X ^ 2)⁻¹
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero' (by simp [a])
  have hf_sq : (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)) ^ 2 = 1 + 4 * X := by
    rw [← map_pow, TauCeti.sqrtOneAddFour_sq, map_add, map_one, map_mul, map_ofNat, map_X]
  rw [skewRadical_def, mul_pow, ← subst_pow ha, hf_sq, ← coe_substAlgHom ha, map_add, map_one,
    map_mul, map_ofNat, substAlgHom_X]
  exact one_sub_X_sq_sq_mul_one_add_four_neg_X_sq_inv

/-- `skewRadical` is the unique series in $\mathbb{Q}\llbracket X \rrbracket$
with constant coefficient $1$ whose square is $1 - 6X^2 + 5X^4$. -/
theorem existsUnique_sq_eq_skewQuartic :
    ∃! S : ℚ⟦X⟧, constantCoeff S = 1 ∧ S ^ 2 = 1 - 6 * X ^ 2 + 5 * X ^ 4 := by
  refine ⟨skewRadical, ⟨constantCoeff_skewRadical, skewRadical_sq⟩, ?_⟩
  rintro S ⟨hS, hsq⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans skewRadical_sq.symm) with h | h
  · exact h
  · have hc := congrArg constantCoeff h
    rw [hS, map_neg, constantCoeff_skewRadical] at hc
    norm_num at hc

/-- `skewRadical` is an even formal power series: all odd-degree coefficients vanish. -/
@[simp, grind =]
theorem coeff_odd_skewRadical (k : ℕ) : coeff (2 * k + 1) skewRadical = 0 := by
  have heven : rescale (-1 : ℚ) skewRadical = skewRadical := by
    refine existsUnique_sq_eq_skewQuartic.unique ⟨?_, ?_⟩
      ⟨constantCoeff_skewRadical, skewRadical_sq⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_skewRadical]
    · rw [← coe_rescaleAlgHom, ← map_pow, skewRadical_sq, map_add, map_sub, map_one,
        map_mul, map_mul, map_ofNat, map_ofNat, map_pow, map_pow, coe_rescaleAlgHom,
        rescale_neg_one_X]
      ring
  have hc := congrArg (coeff (2 * k + 1)) heven
  rw [coeff_rescale, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul] at hc
  linarith

/-! ### Power-series kernel roots and geometric `tsum` identities -/

/-- The constant coefficient of $1 + X^2 + \sqrt{1 - 6X^2 + 5X^4}$ is $2$. -/
@[simp, grind =]
theorem constantCoeff_one_add_X_sq_add_skewRadical :
    constantCoeff (1 + X ^ 2 + skewRadical) = 2 := by
  simp
  norm_num

/-- The series $1 + X^2 + \sqrt{1 - 6X^2 + 5X^4}$ has nonzero constant coefficient, so it is a unit
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem constantCoeff_one_add_X_sq_add_skewRadical_ne_zero :
    constantCoeff (1 + X ^ 2 + skewRadical) ≠ 0 := by
  simp

/-- Power-series realization of the reciprocal dominant kernel root
$r_1^{-1} = 2X (1 + X^2 + \sqrt{1 - 6X^2 + 5X^4})^{-1} \in \mathbb{Q}\llbracket X \rrbracket$. -/
def skewInvRoot1Series : ℚ⟦X⟧ :=
  2 * X * (1 + X ^ 2 + skewRadical)⁻¹

/-- Unfolding identity for `skewInvRoot1Series`. -/
theorem skewInvRoot1Series_def :
    skewInvRoot1Series = 2 * X * (1 + X ^ 2 + skewRadical)⁻¹ := by
  rfl

/-- Power-series realization of the small kernel root
$r_2 = (2 - X^2) r_1^{-1} \in \mathbb{Q}\llbracket X \rrbracket$. -/
def skewRoot2Series : ℚ⟦X⟧ :=
  (2 - X ^ 2) * skewInvRoot1Series

/-- Unfolding identity for `skewRoot2Series`. -/
theorem skewRoot2Series_def :
    skewRoot2Series = (2 - X ^ 2) * skewInvRoot1Series := by
  rfl

/-- `skewInvRoot1Series` has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_skewInvRoot1Series : constantCoeff skewInvRoot1Series = 0 := by
  simp [skewInvRoot1Series_def]

/-- `skewRoot2Series` has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_skewRoot2Series : constantCoeff skewRoot2Series = 0 := by
  simp [skewRoot2Series_def]

/-- `skewInvRoot1Series` can be substituted into formal power series. -/
theorem hasSubst_skewInvRoot1Series : HasSubst skewInvRoot1Series :=
  HasSubst.of_constantCoeff_zero' constantCoeff_skewInvRoot1Series

/-- `skewRoot2Series` can be substituted into formal power series. -/
theorem hasSubst_skewRoot2Series : HasSubst skewRoot2Series :=
  HasSubst.of_constantCoeff_zero' constantCoeff_skewRoot2Series

/-- Clearing the denominator of `skewInvRoot1Series` gives
$r_1^{-1} (1 + X^2 + \sqrt{1 - 6X^2 + 5X^4}) = 2X$. -/
theorem skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical :
    skewInvRoot1Series * (1 + X ^ 2 + skewRadical) = 2 * X := by
  rw [skewInvRoot1Series_def, mul_assoc,
    PowerSeries.inv_mul_cancel _ constantCoeff_one_add_X_sq_add_skewRadical_ne_zero, mul_one]

/-- The small kernel root series satisfies
$2X r_2 = 1 + X^2 - \sqrt{1 - 6X^2 + 5X^4}$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem two_mul_X_mul_skewRoot2Series :
    2 * X * skewRoot2Series = 1 + X ^ 2 - skewRadical := by
  refine eq_of_mul_unit_eq constantCoeff_one_add_X_sq_add_skewRadical_ne_zero ?_
  calc (2 * X * skewRoot2Series) * (1 + X ^ 2 + skewRadical)
      = 2 * X * (2 - X ^ 2) * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by
        rw [skewRoot2Series_def] ; ring
    _ = 2 * X * (2 - X ^ 2) * (2 * X) := by
        rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
    _ = (1 + X ^ 2 - skewRadical) * (1 + X ^ 2 + skewRadical) := by
        linear_combination skewRadical_sq

/-- Expressing $1 + X^2 - X r_2$ as half of $1 + X^2 + \sqrt{1 - 6X^2 + 5X^4}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_skewRoot2Series :
    1 + X ^ 2 - X * skewRoot2Series = (1 + X ^ 2 + skewRadical) * (2 : ℚ⟦X⟧)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [map_ofNat])]
  linear_combination -two_mul_X_mul_skewRoot2Series

/-- The linear kernel quotient factor $1 + X^2 - X r_2$ has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_one_add_X_sq_sub_X_mul_skewRoot2Series :
    constantCoeff (1 + X ^ 2 - X * skewRoot2Series) = 1 := by
  simp

/-- The linear kernel quotient factor $1 + X^2 - X r_2$ has nonzero constant coefficient. -/
theorem constantCoeff_one_add_X_sq_sub_X_mul_skewRoot2Series_ne_zero :
    constantCoeff (1 + X ^ 2 - X * skewRoot2Series) ≠ 0 := by
  simp

/-- Multiplying $1 + X^2 - X r_2$ by $r_1^{-1}$ gives $X$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_add_X_sq_sub_X_mul_skewRoot2Series_mul_skewInvRoot1Series :
    (1 + X ^ 2 - X * skewRoot2Series) * skewInvRoot1Series = X := by
  have h2 : (2 : ℚ⟦X⟧)⁻¹ * 2 = 1 := PowerSeries.inv_mul_cancel 2 (by simp [map_ofNat])
  calc (1 + X ^ 2 - X * skewRoot2Series) * skewInvRoot1Series
      = (2 : ℚ⟦X⟧)⁻¹ * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by
        rw [one_sub_X_mul_skewRoot2Series] ; ring
    _ = (2 : ℚ⟦X⟧)⁻¹ * (2 * X) := by
        rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
    _ = X := by
        rw [← mul_assoc, h2, one_mul]

/-- Dividing $X$ by the unit $1 + X^2 - X r_2$ in $\mathbb{Q}\llbracket X \rrbracket$ yields
`skewInvRoot1Series`. -/
theorem X_mul_inv_one_add_X_sq_sub_X_mul_skewRoot2Series :
    X * (1 + X ^ 2 - X * skewRoot2Series)⁻¹ = skewInvRoot1Series := by
  rw [eq_comm,
    PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_add_X_sq_sub_X_mul_skewRoot2Series_ne_zero,
    mul_comm]
  exact one_add_X_sq_sub_X_mul_skewRoot2Series_mul_skewInvRoot1Series

/-- Relation $r_1^{-1} - X = X (r_2 - X) r_1^{-1}$ in $\mathbb{Q}\llbracket X \rrbracket$
governing the first step recursion $f_{j+1} = X f_j + X g_j$. -/
theorem skewInvRoot1Series_sub_X :
    skewInvRoot1Series - X = X * (skewRoot2Series - X) * skewInvRoot1Series := by
  linear_combination one_add_X_sq_sub_X_mul_skewRoot2Series_mul_skewInvRoot1Series

/-- Relation $r_2 - 2X = X (2 r_2 - 3X) r_1^{-1}$ in $\mathbb{Q}\llbracket X \rrbracket$
governing the third step recursion $h_j = X h_{j+1} + X g_{j+1}$. -/
theorem skewRoot2Series_sub_two_mul_X :
    skewRoot2Series - 2 * X = X * (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series := by
  refine eq_of_mul_unit_eq constantCoeff_one_add_X_sq_add_skewRadical_ne_zero ?_
  have h1 := two_mul_X_mul_skewRoot2Series
  have h2 := skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical
  calc (skewRoot2Series - 2 * X) * (1 + X ^ 2 + skewRadical)
      = (2 - X ^ 2) * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) -
          2 * X * (1 + X ^ 2 + skewRadical) := by rw [skewRoot2Series_def] ; ring
    _ = (2 - X ^ 2) * (2 * X) - 2 * X * (1 + X ^ 2 + skewRadical) := by rw [h2]
    _ = X * (2 * X * skewRoot2Series - 3 * X ^ 2) * 2 := by linear_combination -2 * X * h1
    _ = (X * (2 * skewRoot2Series - 3 * X)) *
          (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by rw [h2] ; ring
    _ = (X * (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
          (1 + X ^ 2 + skewRadical) := by ring

/-- `skewRoot2Series` annihilates the quadratic kernel
$-X^2 u + 2X - X^3 + X u^2 - u$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewKernel_eval_skewRoot2Series :
    -X ^ 2 * skewRoot2Series + 2 * X - X ^ 3 + X * skewRoot2Series ^ 2 - skewRoot2Series = 0 := by
  linear_combination
    -(2 - X ^ 2) * one_add_X_sq_sub_X_mul_skewRoot2Series_mul_skewInvRoot1Series -
      (1 + X ^ 2 - X * skewRoot2Series) * skewRoot2Series_def

/-- Factorization of the bivariate kernel polynomial
$-z^2 u + 2z - z^3 + z u^2 - u = (u - r_2)(z u - (1 + z^2 - z r_2))$ in
$(\mathbb{Q}\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
theorem bivariate_skewKernel_factor :
    (-C (X ^ 2) * X + C (2 * X - X ^ 3) + C X * X ^ 2 - X : (ℚ⟦X⟧)⟦X⟧) =
      (X - C skewRoot2Series) * (C X * X - C (1 + X ^ 2 - X * skewRoot2Series)) := by
  have h := congrArg (C (R := ℚ⟦X⟧)) skewKernel_eval_skewRoot2Series
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_zero] at h
  simp only [map_sub, map_add, map_one, map_mul, map_pow, map_ofNat]
  linear_combination h

/-- The series $1 - r_1^{-1} \in \mathbb{Q}\llbracket X \rrbracket$ has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_one_sub_skewInvRoot1Series :
    constantCoeff (1 - skewInvRoot1Series) = 1 := by
  simp

/-- The series $1 - r_1^{-1} \in \mathbb{Q}\llbracket X \rrbracket$ has nonzero constant
coefficient. -/
theorem constantCoeff_one_sub_skewInvRoot1Series_ne_zero :
    constantCoeff (1 - skewInvRoot1Series) ≠ 0 := by
  simp

/-- The geometric family $j \mapsto r_1^{-j}$ is summable in the coefficientwise topology on
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem summable_pow_skewInvRoot1Series :
    Summable (fun j : ℕ ↦ skewInvRoot1Series ^ j) :=
  WithPiTopology.summable_pow_of_constantCoeff_eq_zero constantCoeff_skewInvRoot1Series

/-- Geometric series evaluation $\sum_{j \ge 0} r_1^{-j} = (1 - r_1^{-1})^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_pow_skewInvRoot1Series :
    (∑' j : ℕ, skewInvRoot1Series ^ j) = (1 - skewInvRoot1Series)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one constantCoeff_one_sub_skewInvRoot1Series_ne_zero]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    constantCoeff_skewInvRoot1Series

/-- Shifted geometric family $j \mapsto r_1^{-(j + k)}$ is summable in the coefficientwise topology
on $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem summable_pow_add_skewInvRoot1Series (k : ℕ) :
    Summable (fun j : ℕ ↦ skewInvRoot1Series ^ (j + k)) := by
  have heq : (fun j : ℕ ↦ skewInvRoot1Series ^ (j + k)) =
      fun j : ℕ ↦ skewInvRoot1Series ^ k * skewInvRoot1Series ^ j := by
    ext j ; rw [pow_add, mul_comm]
  rw [heq]
  exact ⟨skewInvRoot1Series ^ k * ∑' j : ℕ, skewInvRoot1Series ^ j,
    summable_pow_skewInvRoot1Series.hasSum.mul_left (skewInvRoot1Series ^ k)⟩

/-- Shifted geometric series evaluation
$\sum_{j \ge 0} r_1^{-(j + k)} = r_1^{-k} (1 - r_1^{-1})^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_pow_add_skewInvRoot1Series (k : ℕ) :
    (∑' j : ℕ, skewInvRoot1Series ^ (j + k)) =
      skewInvRoot1Series ^ k * (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewInvRoot1Series ^ (j + k)) =
      fun j : ℕ ↦ skewInvRoot1Series ^ k * skewInvRoot1Series ^ j := by
    ext j ; rw [pow_add, mul_comm]
  rw [heq, (summable_pow_skewInvRoot1Series.hasSum.mul_left (skewInvRoot1Series ^ k)).tsum_eq,
    tsum_pow_skewInvRoot1Series]

/-- The even-indexed geometric family $k \mapsto r_1^{-(2k + 2)}$ is summable in the coefficientwise
topology on $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem summable_even_pow_add_two_skewInvRoot1Series :
    Summable (fun k : ℕ ↦ skewInvRoot1Series ^ (2 * k + 2)) := by
  have hsq : Summable (fun k : ℕ ↦ (skewInvRoot1Series ^ 2) ^ k) :=
    WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  have heq : (fun k : ℕ ↦ skewInvRoot1Series ^ (2 * k + 2)) =
      fun k : ℕ ↦ skewInvRoot1Series ^ 2 * (skewInvRoot1Series ^ 2) ^ k := by
    ext k ; rw [add_comm, pow_add, pow_mul]
  rw [heq]
  exact ⟨skewInvRoot1Series ^ 2 * ∑' k : ℕ, (skewInvRoot1Series ^ 2) ^ k,
    hsq.hasSum.mul_left (skewInvRoot1Series ^ 2)⟩

/-- Even-indexed geometric series evaluation
$\sum_{k \ge 0} r_1^{-(2k + 2)} = r_1^{-2} (1 - r_1^{-2})^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_even_pow_add_two_skewInvRoot1Series :
    (∑' k : ℕ, skewInvRoot1Series ^ (2 * k + 2)) =
      skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series ^ 2)⁻¹ := by
  have h0 : constantCoeff (skewInvRoot1Series ^ 2) = 0 := by simp
  have hne : constantCoeff (1 - skewInvRoot1Series ^ 2) ≠ 0 := by simp
  have hsq : Summable (fun k : ℕ ↦ (skewInvRoot1Series ^ 2) ^ k) :=
    WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
  have htsum : (∑' k : ℕ, (skewInvRoot1Series ^ 2) ^ k) = (1 - skewInvRoot1Series ^ 2)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hne]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0
  have heq : (fun k : ℕ ↦ skewInvRoot1Series ^ (2 * k + 2)) =
      fun k : ℕ ↦ skewInvRoot1Series ^ 2 * (skewInvRoot1Series ^ 2) ^ k := by
    ext k ; rw [add_comm, pow_add, pow_mul]
  rw [heq, (hsq.hasSum.mul_left (skewInvRoot1Series ^ 2)).tsum_eq, htsum]

/-! ### Rationalized closed-form generating series -/

/-- The common rationalized denominator
$2(1 - 2X^2 - 6X^3 - 3X^4 + X^5 + X^6) \in \mathbb{Q}\llbracket X \rrbracket$ of the generating
series for skew Dyck paths with catastrophes. -/
def skewCatDenom : ℚ⟦X⟧ :=
  2 * (1 - 2 * X ^ 2 - 6 * X ^ 3 - 3 * X ^ 4 + X ^ 5 + X ^ 6)

/-- Unfolding identity for `skewCatDenom`. -/
theorem skewCatDenom_def :
    skewCatDenom = 2 * (1 - 2 * X ^ 2 - 6 * X ^ 3 - 3 * X ^ 4 + X ^ 5 + X ^ 6) := by
  rfl

/-- `skewCatDenom` has constant coefficient $2$. -/
@[simp, grind =]
theorem constantCoeff_skewCatDenom : constantCoeff skewCatDenom = 2 := by
  simp [skewCatDenom_def, map_ofNat]

/-- `skewCatDenom` has nonzero constant coefficient, so it is invertible in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem constantCoeff_skewCatDenom_ne_zero : constantCoeff skewCatDenom ≠ 0 := by
  simp

/-- Rationalized closed-form generating series $f_0 \in \mathbb{Q}\llbracket X \rrbracket$ for
skew Dyck paths with catastrophes returning to the origin via an up/catastrophe layer state:
$$f_0 = \frac{1 - 9X^3 - 5X^4 + 3X^5 + 2X^6 + (1 - X^2 - X^3)\sqrt{1 - 6X^2 + 5X^4}}
  {2(1 - 2X^2 - 6X^3 - 3X^4 + X^5 + X^6)}.$$ -/
def skewClosedF0 : ℚ⟦X⟧ :=
  (1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 +
    (1 - X ^ 2 - X ^ 3) * skewRadical) * skewCatDenom⁻¹

/-- Unfolding identity for `skewClosedF0`. -/
theorem skewClosedF0_def :
    skewClosedF0 =
      (1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 +
        (1 - X ^ 2 - X ^ 3) * skewRadical) * skewCatDenom⁻¹ := by
  rfl

/-- `skewClosedF0` has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_skewClosedF0 : constantCoeff skewClosedF0 = 1 := by
  simp [skewClosedF0_def]
  norm_num

/-- The literal expression with a minus sign before $(1 - X^2 - X^3)\sqrt{1 - 6X^2 + 5X^4}$ in the
numerator:
$$\frac{1 - 9X^3 - 5X^4 + 3X^5 + 2X^6 - (1 - X^2 - X^3)\sqrt{1 - 6X^2 + 5X^4}}
  {2(1 - 2X^2 - 6X^3 - 3X^4 + X^5 + X^6)}.$$ -/
def skewPrintedTypoF0 : ℚ⟦X⟧ :=
  (1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 -
    (1 - X ^ 2 - X ^ 3) * skewRadical) * skewCatDenom⁻¹

/-- Unfolding identity for `skewPrintedTypoF0`. -/
theorem skewPrintedTypoF0_def :
    skewPrintedTypoF0 =
      (1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 -
        (1 - X ^ 2 - X ^ 3) * skewRadical) * skewCatDenom⁻¹ := by
  rfl

/-- `skewPrintedTypoF0` has constant coefficient $0$, distinguishing it from
`skewClosedF0` (which has constant coefficient $1$). -/
@[simp, grind =]
theorem constantCoeff_skewPrintedTypoF0 : constantCoeff skewPrintedTypoF0 = 0 := by
  simp [skewPrintedTypoF0_def]

/-- `skewPrintedTypoF0` is distinct from `skewClosedF0`. -/
theorem skewPrintedTypoF0_ne_skewClosedF0 : skewPrintedTypoF0 ≠ skewClosedF0 := by
  intro h
  have hc := congrArg constantCoeff h
  simp at hc

/-- Rationalized closed-form series $f_0 + g_0 + h_0 \in \mathbb{Q}\llbracket X \rrbracket$
enumerating skew Dyck excursions with catastrophes returning to level $0$:
$$\frac{(1 - X^2)(3 - X)(1 - X - 2X^2 - X^3) - (1 - 4X - 3X^2 + X^3 + X^4)\sqrt{1 - 6X^2 + 5X^4}}
  {2(1 - 2X^2 - 6X^3 - 3X^4 + X^5 + X^6)}.$$ -/
def skewClosedExcursion : ℚ⟦X⟧ :=
  ((1 - X ^ 2) * (3 - X) * (1 - X - 2 * X ^ 2 - X ^ 3) -
    (1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * skewRadical) * skewCatDenom⁻¹

/-- Unfolding identity for `skewClosedExcursion`. -/
theorem skewClosedExcursion_def :
    skewClosedExcursion =
      ((1 - X ^ 2) * (3 - X) * (1 - X - 2 * X ^ 2 - X ^ 3) -
        (1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * skewRadical) * skewCatDenom⁻¹ := by
  rfl

/-- `skewClosedExcursion` has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_skewClosedExcursion : constantCoeff skewClosedExcursion = 1 := by
  simp [skewClosedExcursion_def, map_ofNat]
  norm_num

/-- Rationalized closed-form generating series
$\sum_{j \ge 0} (f_j + g_j + h_j) \in \mathbb{Q}\llbracket X \rrbracket$ enumerating open-ended
skew Dyck paths with catastrophes ending at any level:
$$\frac{(1 + X)(1 - 4X + 4X^2 + 4X^3 - X^5) + (1 + 5X + 3X^2 - X^3 - X^4)\sqrt{1 - 6X^2 + 5X^4}}
  {2(1 - 2X^2 - 6X^3 - 3X^4 + X^5 + X^6)}.$$ -/
def skewClosedOpen : ℚ⟦X⟧ :=
  ((1 + X) * (1 - 4 * X + 4 * X ^ 2 + 4 * X ^ 3 - X ^ 5) +
    (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * skewRadical) * skewCatDenom⁻¹

/-- Unfolding identity for `skewClosedOpen`. -/
theorem skewClosedOpen_def :
    skewClosedOpen =
      ((1 + X) * (1 - 4 * X + 4 * X ^ 2 + 4 * X ^ 3 - X ^ 5) +
        (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * skewRadical) * skewCatDenom⁻¹ := by
  rfl

/-- `skewClosedOpen` has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_skewClosedOpen : constantCoeff skewClosedOpen = 1 := by
  simp [skewClosedOpen_def]
  norm_num

private lemma skewClosedF0_mul_denom :
    skewClosedF0 * skewCatDenom =
      1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 +
        (1 - X ^ 2 - X ^ 3) * skewRadical := by
  rw [skewClosedF0_def, mul_assoc,
    PowerSeries.inv_mul_cancel _ constantCoeff_skewCatDenom_ne_zero, mul_one]

private lemma skewClosedExcursion_mul_denom :
    skewClosedExcursion * skewCatDenom =
      (1 - X ^ 2) * (3 - X) * (1 - X - 2 * X ^ 2 - X ^ 3) -
        (1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * skewRadical := by
  rw [skewClosedExcursion_def, mul_assoc,
    PowerSeries.inv_mul_cancel _ constantCoeff_skewCatDenom_ne_zero, mul_one]

private lemma skewClosedOpen_mul_denom :
    skewClosedOpen * skewCatDenom =
      (1 + X) * (1 - 4 * X + 4 * X ^ 2 + 4 * X ^ 3 - X ^ 5) +
        (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * skewRadical := by
  rw [skewClosedOpen_def, mul_assoc,
    PowerSeries.inv_mul_cancel _ constantCoeff_skewCatDenom_ne_zero, mul_one]

private lemma skewRoot2Series_mul_skewInvRoot1Series_mul_unit :
    (skewRoot2Series * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical) =
      1 + X ^ 2 - skewRadical := by
  calc (skewRoot2Series * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)
      = skewRoot2Series * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by ring
    _ = skewRoot2Series * (2 * X) := by rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
    _ = 2 * X * skewRoot2Series := by ring
    _ = 1 + X ^ 2 - skewRadical := two_mul_X_mul_skewRoot2Series

/-- Rationalization identity expressing the total return-to-zero series
$f_0 + (r_2 - X) f_0 r_1^{-1} + (r_2 - 2X) f_0 r_1^{-1}$ as `skewClosedExcursion`. -/
theorem skewClosedExcursion_eq :
    skewClosedF0 + (skewRoot2Series - X) * skewClosedF0 * skewInvRoot1Series +
      (skewRoot2Series - 2 * X) * skewClosedF0 * skewInvRoot1Series =
    skewClosedExcursion := by
  refine eq_of_mul_unit_eq constantCoeff_skewCatDenom_ne_zero
    (eq_of_mul_unit_eq constantCoeff_one_add_X_sq_add_skewRadical_ne_zero ?_)
  have hfactor : (1 + (skewRoot2Series - X) * skewInvRoot1Series +
      (skewRoot2Series - 2 * X) * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical) =
      3 - 3 * X ^ 2 - skewRadical := by
    calc (1 + (skewRoot2Series - X) * skewInvRoot1Series +
          (skewRoot2Series - 2 * X) * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)
        = (1 + X ^ 2 + skewRadical) +
            2 * ((skewRoot2Series * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)) -
            3 * X * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by ring
      _ = (1 + X ^ 2 + skewRadical) + 2 * (1 + X ^ 2 - skewRadical) - 3 * X * (2 * X) := by
          rw [skewRoot2Series_mul_skewInvRoot1Series_mul_unit,
            skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 3 - 3 * X ^ 2 - skewRadical := by ring
  calc (skewClosedF0 + (skewRoot2Series - X) * skewClosedF0 * skewInvRoot1Series +
        (skewRoot2Series - 2 * X) * skewClosedF0 * skewInvRoot1Series) * skewCatDenom *
        (1 + X ^ 2 + skewRadical)
      = (skewClosedF0 * skewCatDenom) *
          ((1 + (skewRoot2Series - X) * skewInvRoot1Series +
            (skewRoot2Series - 2 * X) * skewInvRoot1Series) *
            (1 + X ^ 2 + skewRadical)) := by ring
    _ = (1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 +
          (1 - X ^ 2 - X ^ 3) * skewRadical) * (3 - 3 * X ^ 2 - skewRadical) := by
        rw [skewClosedF0_mul_denom, hfactor]
    _ = ((1 - X ^ 2) * (3 - X) * (1 - X - 2 * X ^ 2 - X ^ 3) -
          (1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * skewRadical) *
          (1 + X ^ 2 + skewRadical) := by
        linear_combination (-4 * X - 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * skewRadical_sq
    _ = skewClosedExcursion * skewCatDenom * (1 + X ^ 2 + skewRadical) := by
        rw [skewClosedExcursion_mul_denom]

/-- Rationalization identity expressing the open-ended generating series
$(f_0 + g_0 + h_0)(1 - r_1^{-1})^{-1}$ as `skewClosedOpen`. -/
theorem skewClosedOpen_eq :
    skewClosedExcursion * (1 - skewInvRoot1Series)⁻¹ = skewClosedOpen := by
  rw [eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_skewInvRoot1Series_ne_zero]
  refine eq_of_mul_unit_eq constantCoeff_skewCatDenom_ne_zero
    (eq_of_mul_unit_eq constantCoeff_one_add_X_sq_add_skewRadical_ne_zero ?_)
  have h1sub : (1 - skewInvRoot1Series) * (1 + X ^ 2 + skewRadical) =
      1 - 2 * X + X ^ 2 + skewRadical := by
    calc (1 - skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)
        = (1 + X ^ 2 + skewRadical) - skewInvRoot1Series * (1 + X ^ 2 + skewRadical) := by ring
      _ = 1 - 2 * X + X ^ 2 + skewRadical := by
          rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical] ; ring
  calc (skewClosedOpen * (1 - skewInvRoot1Series)) * skewCatDenom * (1 + X ^ 2 + skewRadical)
      = (skewClosedOpen * skewCatDenom) *
          ((1 - skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)) := by ring
    _ = ((1 + X) * (1 - 4 * X + 4 * X ^ 2 + 4 * X ^ 3 - X ^ 5) +
          (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * skewRadical) *
          (1 - 2 * X + X ^ 2 + skewRadical) := by
        rw [skewClosedOpen_mul_denom, h1sub]
    _ = ((1 - X ^ 2) * (3 - X) * (1 - X - 2 * X ^ 2 - X ^ 3) -
          (1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * skewRadical) *
          (1 + X ^ 2 + skewRadical) := by
        linear_combination (2 + X) * skewRadical_sq
    _ = skewClosedExcursion * skewCatDenom * (1 + X ^ 2 + skewRadical) := by
        rw [skewClosedExcursion_mul_denom]

/-- `skewClosedF0` satisfies the linear catastrophe recursion equation
$f_0 = 1 + X \bigl(f_0 r_1^{-2} (1 - r_1^{-1})^{-1} + (r_2 - X) f_0 r_1^{-3} (1 - r_1^{-1})^{-1}
+ (r_2 - 2X) f_0 r_1^{-3} (1 - r_1^{-1})^{-1}\bigr)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewClosedF0_linear_eq :
    skewClosedF0 =
      1 + X * (skewClosedF0 * skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series)⁻¹ +
        (skewRoot2Series - X) * skewClosedF0 * skewInvRoot1Series ^ 3 *
          (1 - skewInvRoot1Series)⁻¹ +
        (skewRoot2Series - 2 * X) * skewClosedF0 * skewInvRoot1Series ^ 3 *
          (1 - skewInvRoot1Series)⁻¹) := by
  have hfact : skewClosedF0 * skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series)⁻¹ +
      (skewRoot2Series - X) * skewClosedF0 * skewInvRoot1Series ^ 3 * (1 - skewInvRoot1Series)⁻¹ +
      (skewRoot2Series - 2 * X) * skewClosedF0 * skewInvRoot1Series ^ 3 *
        (1 - skewInvRoot1Series)⁻¹ =
      (skewClosedExcursion * (1 - skewInvRoot1Series)⁻¹) * skewInvRoot1Series ^ 2 := by
    rw [← skewClosedExcursion_eq] ; ring
  rw [hfact, skewClosedOpen_eq]
  refine eq_of_mul_unit_eq constantCoeff_skewCatDenom_ne_zero
    (eq_of_mul_unit_eq (u := (1 + X ^ 2 + skewRadical) ^ 2) (by simp) ?_)
  have hr1_sq : skewInvRoot1Series ^ 2 * (1 + X ^ 2 + skewRadical) ^ 2 = 4 * X ^ 2 := by
    calc skewInvRoot1Series ^ 2 * (1 + X ^ 2 + skewRadical) ^ 2
        = (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) ^ 2 := by ring
      _ = (2 * X) ^ 2 := by rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 4 * X ^ 2 := by ring
  calc skewClosedF0 * skewCatDenom * (1 + X ^ 2 + skewRadical) ^ 2
      = (1 - 9 * X ^ 3 - 5 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 +
          (1 - X ^ 2 - X ^ 3) * skewRadical) * (1 + X ^ 2 + skewRadical) ^ 2 := by
        rw [skewClosedF0_mul_denom]
    _ = skewCatDenom * (1 + X ^ 2 + skewRadical) ^ 2 +
          X * ((1 + X) * (1 - 4 * X + 4 * X ^ 2 + 4 * X ^ 3 - X ^ 5) +
            (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * skewRadical) * (4 * X ^ 2) := by
        rw [skewCatDenom_def]
        linear_combination ((1 + 4 * X ^ 2 + X ^ 3 - X ^ 4 - X ^ 5) +
          (1 - X ^ 2 - X ^ 3) * skewRadical) * skewRadical_sq
    _ = skewCatDenom * (1 + X ^ 2 + skewRadical) ^ 2 +
          X * (skewClosedOpen * skewCatDenom) *
            (skewInvRoot1Series ^ 2 * (1 + X ^ 2 + skewRadical) ^ 2) := by
        rw [skewClosedOpen_mul_denom, hr1_sq]
    _ = (1 + X * (skewClosedOpen * skewInvRoot1Series ^ 2)) * skewCatDenom *
          (1 + X ^ 2 + skewRadical) ^ 2 := by ring

/-- The linear coefficient factor
$1 - X (r_1^{-2} + (r_2 - X) r_1^{-3} + (r_2 - 2X) r_1^{-3}) (1 - r_1^{-1})^{-1}$
multiplying $f_0$ in the catastrophe equation has constant coefficient $1$. -/
@[simp, grind =]
theorem constantCoeff_skewF0LinearFactor :
    constantCoeff (1 - X * (skewInvRoot1Series ^ 2 +
      (skewRoot2Series - X) * skewInvRoot1Series ^ 3 +
      (skewRoot2Series - 2 * X) * skewInvRoot1Series ^ 3) *
      (1 - skewInvRoot1Series)⁻¹) = 1 := by
  simp

/-- The linear coefficient factor in the catastrophe equation for $f_0$ has nonzero constant
coefficient, hence is a unit in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem constantCoeff_skewF0LinearFactor_ne_zero :
    constantCoeff (1 - X * (skewInvRoot1Series ^ 2 +
      (skewRoot2Series - X) * skewInvRoot1Series ^ 3 +
      (skewRoot2Series - 2 * X) * skewInvRoot1Series ^ 3) *
      (1 - skewInvRoot1Series)⁻¹) ≠ 0 := by
  simp

/-- `skewClosedF0` is the multiplicative inverse of the linear factor
$1 - X (r_1^{-2} + (r_2 - X) r_1^{-3} + (r_2 - 2X) r_1^{-3}) (1 - r_1^{-1})^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewClosedF0_mul_linear_factor_eq_one :
    skewClosedF0 * (1 - X * (skewInvRoot1Series ^ 2 +
      (skewRoot2Series - X) * skewInvRoot1Series ^ 3 +
      (skewRoot2Series - 2 * X) * skewInvRoot1Series ^ 3) *
      (1 - skewInvRoot1Series)⁻¹) = 1 := by
  linear_combination skewClosedF0_linear_eq

/-- Explicit inverse formula expressing `skewClosedF0` as the inverse of the linear
catastrophe factor in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewClosedF0_eq_inv_linear_factor :
    skewClosedF0 = (1 - X * (skewInvRoot1Series ^ 2 +
      (skewRoot2Series - X) * skewInvRoot1Series ^ 3 +
      (skewRoot2Series - 2 * X) * skewInvRoot1Series ^ 3) *
      (1 - skewInvRoot1Series)⁻¹)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one constantCoeff_skewF0LinearFactor_ne_zero).mpr
    skewClosedF0_mul_linear_factor_eq_one

/-- Uniqueness of the solution to the linear catastrophe equation for $f_0$ in
$\mathbb{Q}\llbracket X \rrbracket$: any series $f_0$ satisfying the linear catastrophe equation
equals `skewClosedF0`. -/
theorem eq_skewClosedF0_of_linear_eq {f₀ : ℚ⟦X⟧}
    (hf₀ : f₀ = 1 + X * (f₀ * skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series)⁻¹ +
      (skewRoot2Series - X) * f₀ * skewInvRoot1Series ^ 3 * (1 - skewInvRoot1Series)⁻¹ +
      (skewRoot2Series - 2 * X) * f₀ * skewInvRoot1Series ^ 3 *
        (1 - skewInvRoot1Series)⁻¹)) :
    f₀ = skewClosedF0 := by
  rw [skewClosedF0_eq_inv_linear_factor,
    PowerSeries.eq_inv_iff_mul_eq_one constantCoeff_skewF0LinearFactor_ne_zero]
  linear_combination hf₀

/-- Existence and uniqueness of the solution $f_0 \in \mathbb{Q}\llbracket X \rrbracket$ to the
linear catastrophe equation. -/
theorem existsUnique_skewClosedF0_linear_eq :
    ∃! f₀ : ℚ⟦X⟧,
      f₀ = 1 + X * (f₀ * skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series)⁻¹ +
        (skewRoot2Series - X) * f₀ * skewInvRoot1Series ^ 3 * (1 - skewInvRoot1Series)⁻¹ +
        (skewRoot2Series - 2 * X) * f₀ * skewInvRoot1Series ^ 3 *
          (1 - skewInvRoot1Series)⁻¹) :=
  ⟨skewClosedF0, skewClosedF0_linear_eq, fun _ hf₀ ↦ eq_skewClosedF0_of_linear_eq hf₀⟩

/-! ### Initial power-series expansions -/

private lemma dvd_of_mul_unit_eq {m : ℕ} {f p u q : ℚ⟦X⟧} (hu : constantCoeff u ≠ 0)
    (hmul : (f - p) * u = X ^ m * q) : X ^ m ∣ f - p := by
  refine ⟨q * u⁻¹, eq_of_mul_unit_eq hu ?_⟩
  rw [hmul, mul_assoc, mul_assoc, PowerSeries.inv_mul_cancel u hu, mul_one]

/-- Congruence modulo $X^{14}$ for `skewRadical`:
$$\sqrt{1 - 6X^2 + 5X^4} \equiv 1 - 3X^2 - 2X^4 - 6X^6 - 20X^8 - 72X^{10} - 274X^{12}
  \pmod{X^{14}}.$$ -/
theorem X_pow_fourteen_dvd_skewRadical_sub :
    X ^ 14 ∣ skewRadical -
      (1 - 3 * X ^ 2 - 2 * X ^ 4 - 6 * X ^ 6 - 20 * X ^ 8 - 72 * X ^ 10 - 274 * X ^ 12) := by
  set pS : ℚ⟦X⟧ :=
    1 - 3 * X ^ 2 - 2 * X ^ 4 - 6 * X ^ 6 - 20 * X ^ 8 - 72 * X ^ 10 - 274 * X ^ 12
  refine dvd_of_mul_unit_eq (u := skewRadical + pS) (by simp [pS])
    (q := -2172 - 2360 * X ^ 2 - 6168 * X ^ 4 - 16144 * X ^ 6 - 39456 * X ^ 8 - 75076 * X ^ 10) ?_
  dsimp [pS]
  linear_combination skewRadical_sq

/-- Congruence modulo $X^{14}$ for `skewClosedF0` matching its initial expansion
$1 + X^3 + X^4 + 4X^5 + 6X^6 + 18X^7 + 31X^8 + 85X^9 + 157X^{10} + 410X^{11} + 792X^{12}
+ 2004X^{13}$. -/
theorem X_pow_fourteen_dvd_skewClosedF0_sub :
    X ^ 14 ∣ skewClosedF0 -
      (1 + X ^ 3 + X ^ 4 + 4 * X ^ 5 + 6 * X ^ 6 + 18 * X ^ 7 + 31 * X ^ 8 + 85 * X ^ 9 +
        157 * X ^ 10 + 410 * X ^ 11 + 792 * X ^ 12 + 2004 * X ^ 13) := by
  obtain ⟨rS, hrS⟩ := X_pow_fourteen_dvd_skewRadical_sub
  refine dvd_of_mul_unit_eq constantCoeff_skewCatDenom_ne_zero
    (q := 9072 + 19770 * X + 27666 * X ^ 2 + 9620 * X ^ 3 - 5592 * X ^ 4 - 4008 * X ^ 5 +
      (1 - X ^ 2 - X ^ 3) * rS) ?_
  rw [sub_mul, skewClosedF0_mul_denom, skewCatDenom_def]
  linear_combination (1 - X ^ 2 - X ^ 3) * hrS

/-- Congruence modulo $X^{13}$ for `skewClosedExcursion` matching its initial expansion
$1 + X^2 + X^3 + 4X^4 + 5X^5 + 17X^6 + 25X^7 + 76X^8 + 125X^9 + 353X^{10} + 625X^{11}
+ 1681X^{12}$. -/
theorem X_pow_thirteen_dvd_skewClosedExcursion_sub :
    X ^ 13 ∣ skewClosedExcursion -
      (1 + X ^ 2 + X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 17 * X ^ 6 + 25 * X ^ 7 + 76 * X ^ 8 +
        125 * X ^ 9 + 353 * X ^ 10 + 625 * X ^ 11 + 1681 * X ^ 12) := by
  obtain ⟨rS, hrS⟩ := X_pow_fourteen_dvd_skewRadical_sub
  refine dvd_of_mul_unit_eq constantCoeff_skewCatDenom_ne_zero
    (q := 6260 + 15190 * X + 23240 * X ^ 2 + 8404 * X ^ 3 - 4612 * X ^ 4 - 3362 * X ^ 5 -
      X * (1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * rS) ?_
  rw [sub_mul, skewClosedExcursion_mul_denom, skewCatDenom_def]
  linear_combination -(1 - 4 * X - 3 * X ^ 2 + X ^ 3 + X ^ 4) * hrS

/-- Congruence modulo $X^{12}$ for `skewClosedOpen` matching its initial expansion
$1 + X + 2X^2 + 4X^3 + 9X^4 + 18X^5 + 41X^6 + 85X^7 + 193X^8 + 410X^9 + 929X^{10} + 2004X^{11}$. -/
theorem X_pow_twelve_dvd_skewClosedOpen_sub :
    X ^ 12 ∣ skewClosedOpen -
      (1 + X + 2 * X ^ 2 + 4 * X ^ 3 + 9 * X ^ 4 + 18 * X ^ 5 + 41 * X ^ 6 + 85 * X ^ 7 +
        193 * X ^ 8 + 410 * X ^ 9 + 929 * X ^ 10 + 2004 * X ^ 11) := by
  obtain ⟨rS, hrS⟩ := X_pow_fourteen_dvd_skewRadical_sub
  refine dvd_of_mul_unit_eq constantCoeff_skewCatDenom_ne_zero
    (q := 9072 + 19770 * X + 27666 * X ^ 2 + 9620 * X ^ 3 - 5592 * X ^ 4 - 4008 * X ^ 5 +
      X ^ 2 * (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * rS) ?_
  rw [sub_mul, skewClosedOpen_mul_denom, skewCatDenom_def]
  linear_combination (1 + 5 * X + 3 * X ^ 2 - X ^ 3 - X ^ 4) * hrS

private lemma coeff_eq_of_X_pow_dvd {n m : ℕ} {f p : ℚ⟦X⟧}
    (hdvd : X ^ m ∣ f - p) (hn : n < m) : coeff n f = coeff n p :=
  sub_eq_zero.mp (by simpa using X_pow_dvd_iff.mp hdvd n hn)

@[simp] theorem coeff_one_skewRadical : coeff 1 skewRadical = 0 := coeff_odd_skewRadical 0
@[simp] theorem coeff_two_skewRadical : coeff 2 skewRadical = -3 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewRadical_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_three_skewRadical : coeff 3 skewRadical = 0 := coeff_odd_skewRadical 1
@[simp] theorem coeff_four_skewRadical : coeff 4 skewRadical = -2 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewRadical_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_five_skewRadical : coeff 5 skewRadical = 0 := coeff_odd_skewRadical 2
@[simp] theorem coeff_six_skewRadical : coeff 6 skewRadical = -6 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewRadical_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_seven_skewRadical : coeff 7 skewRadical = 0 := coeff_odd_skewRadical 3
@[simp] theorem coeff_eight_skewRadical : coeff 8 skewRadical = -20 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewRadical_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_nine_skewRadical : coeff 9 skewRadical = 0 := coeff_odd_skewRadical 4
@[simp] theorem coeff_ten_skewRadical : coeff 10 skewRadical = -72 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewRadical_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_eleven_skewRadical : coeff 11 skewRadical = 0 := coeff_odd_skewRadical 5
@[simp] theorem coeff_twelve_skewRadical : coeff 12 skewRadical = -274 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewRadical_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_thirteen_skewRadical : coeff 13 skewRadical = 0 := coeff_odd_skewRadical 6

/-- Initial coefficients $[X^0, \dots, X^{13}]$ of `skewRadical`. -/
theorem map_coeff_skewRadical_range :
    (List.range 14).map (fun n ↦ coeff n skewRadical) =
      [1, 0, -3, 0, -2, 0, -6, 0, -20, 0, -72, 0, -274, 0] := by
  simp [List.range_succ]

/-- Degree-$14$ polynomial truncation of `skewRadical`. -/
theorem trunc_skewRadical :
    trunc 14 skewRadical =
      1 - 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 6 -
        20 * Polynomial.X ^ 8 - 72 * Polynomial.X ^ 10 - 274 * Polynomial.X ^ 12 := by
  rw [trunc_apply, Nat.Ico_zero_eq_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    coeff_zero_eq_constantCoeff, constantCoeff_skewRadical, coeff_one_skewRadical,
    coeff_two_skewRadical, coeff_three_skewRadical, coeff_four_skewRadical, coeff_five_skewRadical,
    coeff_six_skewRadical, coeff_seven_skewRadical, coeff_eight_skewRadical, coeff_nine_skewRadical,
    coeff_ten_skewRadical, coeff_eleven_skewRadical, coeff_twelve_skewRadical,
    coeff_thirteen_skewRadical, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_0,
    Polynomial.C_1, Polynomial.C_neg, Polynomial.C_ofNat]
  ring

@[simp] theorem coeff_one_skewClosedF0 : coeff 1 skewClosedF0 = 0 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_two_skewClosedF0 : coeff 2 skewClosedF0 = 0 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_three_skewClosedF0 : coeff 3 skewClosedF0 = 1 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_four_skewClosedF0 : coeff 4 skewClosedF0 = 1 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_five_skewClosedF0 : coeff 5 skewClosedF0 = 4 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_six_skewClosedF0 : coeff 6 skewClosedF0 = 6 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_seven_skewClosedF0 : coeff 7 skewClosedF0 = 18 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_eight_skewClosedF0 : coeff 8 skewClosedF0 = 31 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_nine_skewClosedF0 : coeff 9 skewClosedF0 = 85 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_ten_skewClosedF0 : coeff 10 skewClosedF0 = 157 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_eleven_skewClosedF0 : coeff 11 skewClosedF0 = 410 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_twelve_skewClosedF0 : coeff 12 skewClosedF0 = 792 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]
@[simp] theorem coeff_thirteen_skewClosedF0 : coeff 13 skewClosedF0 = 2004 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_fourteen_dvd_skewClosedF0_sub (by omega)] ; simp [← map_ofNat C]

/-- Initial coefficients $[X^0, \dots, X^{13}]$ of `skewClosedF0`. -/
theorem map_coeff_skewClosedF0_range :
    (List.range 14).map (fun n ↦ coeff n skewClosedF0) =
      [1, 0, 0, 1, 1, 4, 6, 18, 31, 85, 157, 410, 792, 2004] := by
  simp [List.range_succ]

/-- Degree-$14$ polynomial truncation of `skewClosedF0`. -/
theorem trunc_skewClosedF0 :
    trunc 14 skewClosedF0 =
      1 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 +
        18 * Polynomial.X ^ 7 + 31 * Polynomial.X ^ 8 + 85 * Polynomial.X ^ 9 +
        157 * Polynomial.X ^ 10 + 410 * Polynomial.X ^ 11 + 792 * Polynomial.X ^ 12 +
        2004 * Polynomial.X ^ 13 := by
  rw [trunc_apply, Nat.Ico_zero_eq_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    coeff_zero_eq_constantCoeff, constantCoeff_skewClosedF0, coeff_one_skewClosedF0,
    coeff_two_skewClosedF0, coeff_three_skewClosedF0, coeff_four_skewClosedF0,
    coeff_five_skewClosedF0, coeff_six_skewClosedF0, coeff_seven_skewClosedF0,
    coeff_eight_skewClosedF0, coeff_nine_skewClosedF0, coeff_ten_skewClosedF0,
    coeff_eleven_skewClosedF0, coeff_twelve_skewClosedF0, coeff_thirteen_skewClosedF0,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_0, Polynomial.C_1, Polynomial.C_ofNat]
  ring

@[simp] theorem coeff_one_skewClosedExcursion : coeff 1 skewClosedExcursion = 0 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_two_skewClosedExcursion : coeff 2 skewClosedExcursion = 1 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_three_skewClosedExcursion : coeff 3 skewClosedExcursion = 1 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_four_skewClosedExcursion : coeff 4 skewClosedExcursion = 4 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_five_skewClosedExcursion : coeff 5 skewClosedExcursion = 5 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_six_skewClosedExcursion : coeff 6 skewClosedExcursion = 17 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_seven_skewClosedExcursion : coeff 7 skewClosedExcursion = 25 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_eight_skewClosedExcursion : coeff 8 skewClosedExcursion = 76 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_nine_skewClosedExcursion : coeff 9 skewClosedExcursion = 125 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_ten_skewClosedExcursion : coeff 10 skewClosedExcursion = 353 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_eleven_skewClosedExcursion : coeff 11 skewClosedExcursion = 625 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]
@[simp] theorem coeff_twelve_skewClosedExcursion : coeff 12 skewClosedExcursion = 1681 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_thirteen_dvd_skewClosedExcursion_sub (by omega)]
  simp [← map_ofNat C]

/-- Initial coefficients $[X^0, \dots, X^{12}]$ of `skewClosedExcursion`. -/
theorem map_coeff_skewClosedExcursion_range :
    (List.range 13).map (fun n ↦ coeff n skewClosedExcursion) =
      [1, 0, 1, 1, 4, 5, 17, 25, 76, 125, 353, 625, 1681] := by
  simp [List.range_succ]

/-- Degree-$13$ polynomial truncation of `skewClosedExcursion`. -/
theorem trunc_skewClosedExcursion :
    trunc 13 skewClosedExcursion =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 +
        17 * Polynomial.X ^ 6 + 25 * Polynomial.X ^ 7 + 76 * Polynomial.X ^ 8 +
        125 * Polynomial.X ^ 9 + 353 * Polynomial.X ^ 10 + 625 * Polynomial.X ^ 11 +
        1681 * Polynomial.X ^ 12 := by
  rw [trunc_apply, Nat.Ico_zero_eq_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    coeff_zero_eq_constantCoeff, constantCoeff_skewClosedExcursion,
    coeff_one_skewClosedExcursion, coeff_two_skewClosedExcursion, coeff_three_skewClosedExcursion,
    coeff_four_skewClosedExcursion, coeff_five_skewClosedExcursion, coeff_six_skewClosedExcursion,
    coeff_seven_skewClosedExcursion, coeff_eight_skewClosedExcursion,
    coeff_nine_skewClosedExcursion, coeff_ten_skewClosedExcursion, coeff_eleven_skewClosedExcursion,
    coeff_twelve_skewClosedExcursion, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_0,
    Polynomial.C_1, Polynomial.C_ofNat]
  ring

@[simp] theorem coeff_one_skewClosedOpen : coeff 1 skewClosedOpen = 1 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_two_skewClosedOpen : coeff 2 skewClosedOpen = 2 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_three_skewClosedOpen : coeff 3 skewClosedOpen = 4 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_four_skewClosedOpen : coeff 4 skewClosedOpen = 9 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_five_skewClosedOpen : coeff 5 skewClosedOpen = 18 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_six_skewClosedOpen : coeff 6 skewClosedOpen = 41 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_seven_skewClosedOpen : coeff 7 skewClosedOpen = 85 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_eight_skewClosedOpen : coeff 8 skewClosedOpen = 193 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_nine_skewClosedOpen : coeff 9 skewClosedOpen = 410 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_ten_skewClosedOpen : coeff 10 skewClosedOpen = 929 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]
@[simp] theorem coeff_eleven_skewClosedOpen : coeff 11 skewClosedOpen = 2004 := by
  rw [coeff_eq_of_X_pow_dvd X_pow_twelve_dvd_skewClosedOpen_sub (by omega)]
  simp [← map_ofNat C, coeff_X]

/-- Initial coefficients $[X^0, \dots, X^{11}]$ of `skewClosedOpen`. -/
theorem map_coeff_skewClosedOpen_range :
    (List.range 12).map (fun n ↦ coeff n skewClosedOpen) =
      [1, 1, 2, 4, 9, 18, 41, 85, 193, 410, 929, 2004] := by
  simp [List.range_succ]

/-- Degree-$12$ polynomial truncation of `skewClosedOpen`. -/
theorem trunc_skewClosedOpen :
    trunc 12 skewClosedOpen =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 4 +
        18 * Polynomial.X ^ 5 + 41 * Polynomial.X ^ 6 + 85 * Polynomial.X ^ 7 +
        193 * Polynomial.X ^ 8 + 410 * Polynomial.X ^ 9 + 929 * Polynomial.X ^ 10 +
        2004 * Polynomial.X ^ 11 := by
  rw [trunc_apply, Nat.Ico_zero_eq_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    coeff_zero_eq_constantCoeff, constantCoeff_skewClosedOpen, coeff_one_skewClosedOpen,
    coeff_two_skewClosedOpen, coeff_three_skewClosedOpen, coeff_four_skewClosedOpen,
    coeff_five_skewClosedOpen, coeff_six_skewClosedOpen, coeff_seven_skewClosedOpen,
    coeff_eight_skewClosedOpen, coeff_nine_skewClosedOpen, coeff_ten_skewClosedOpen,
    coeff_eleven_skewClosedOpen, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1,
    Polynomial.C_ofNat]
  ring

end SkewRadicalPowerSeries

/-! ### Laurent-series kernel roots in $\mathbb{Q}\llparenthesis X \rrparenthesis$ -/

section SkewRadicalLaurent

open scoped LaurentSeries PowerSeries

/-- The formal Laurent indeterminate $z \in \mathbb{Q}\llparenthesis X \rrparenthesis$, defined as
the coercion of `PowerSeries.X : ℚ⟦X⟧`. -/
def laurentZ : ℚ⸨X⸩ :=
  ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)

/-- Unfolding identity for `laurentZ`. -/
theorem laurentZ_def : laurentZ = ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rfl

/-- The formal Laurent indeterminate `laurentZ` is nonzero in
$\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem laurentZ_ne_zero : laurentZ ≠ 0 := by
  rw [laurentZ_def, PowerSeries.coe_X]
  exact HahnSeries.single_ne_zero one_ne_zero

/-- The dominant Laurent kernel root
$r_1 = (1 + z^2 + \sqrt{1 - 6z^2 + 5z^4}) / (2z) \in \mathbb{Q}\llparenthesis X \rrparenthesis$. -/
def skewRoot1 : ℚ⸨X⸩ :=
  (1 + laurentZ ^ 2 + (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ)

/-- Unfolding identity for `skewRoot1`. -/
theorem skewRoot1_def :
    skewRoot1 = (1 + laurentZ ^ 2 + (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ) := by
  rfl

/-- The small Laurent kernel root
$r_2 = (1 + z^2 - \sqrt{1 - 6z^2 + 5z^4}) / (2z) \in \mathbb{Q}\llparenthesis X \rrparenthesis$. -/
def skewRoot2 : ℚ⸨X⸩ :=
  (1 + laurentZ ^ 2 - (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ)

/-- Unfolding identity for `skewRoot2`. -/
theorem skewRoot2_def :
    skewRoot2 = (1 + laurentZ ^ 2 - (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ) := by
  rfl

private lemma two_ne_zero_laurent : (2 : ℚ⸨X⸩) ≠ 0 := by
  intro h
  have h' : ((2 : ℚ⟦X⟧) : ℚ⸨X⸩) = ((0 : ℚ⟦X⟧) : ℚ⸨X⸩) := by simpa [map_ofNat] using h
  have hc := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h')
  simp [map_ofNat] at hc

private lemma two_mul_laurentZ_ne_zero : (2 : ℚ⸨X⸩) * laurentZ ≠ 0 :=
  mul_ne_zero two_ne_zero_laurent laurentZ_ne_zero

private lemma coe_skewRadical_sq :
    ((skewRadical : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2 =
      1 - 6 * laurentZ ^ 2 + 5 * laurentZ ^ 4 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewRadical_sq
  simp only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat] at h
  exact h

private lemma coe_skewInvRoot1Series_mul_skewRoot1 :
    ((skewInvRoot1Series : ℚ⟦X⟧) : ℚ⸨X⸩) * skewRoot1 = 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
    skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at h
  rw [skewRoot1_def, ← mul_div_assoc, laurentZ_def, h,
    div_self (laurentZ_def ▸ two_mul_laurentZ_ne_zero)]

/-- The dominant Laurent root `skewRoot1` is nonzero in
$\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem skewRoot1_ne_zero : skewRoot1 ≠ 0 :=
  right_ne_zero_of_mul_eq_one coe_skewInvRoot1Series_mul_skewRoot1

/-- Coercing `skewInvRoot1Series` into $\mathbb{Q}\llparenthesis X \rrparenthesis$ gives
the inverse $r_1^{-1}$ of `skewRoot1`. -/
theorem coe_skewInvRoot1Series :
    ((skewInvRoot1Series : ℚ⟦X⟧) : ℚ⸨X⸩) = skewRoot1⁻¹ :=
  eq_inv_of_mul_eq_one_left coe_skewInvRoot1Series_mul_skewRoot1

/-- Coercing `skewRoot2Series` into $\mathbb{Q}\llparenthesis X \rrparenthesis$ gives
`skewRoot2`. -/
theorem coe_skewRoot2Series :
    ((skewRoot2Series : ℚ⟦X⟧) : ℚ⸨X⸩) = skewRoot2 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) two_mul_X_mul_skewRoot2Series
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat] at h
  rw [skewRoot2_def, eq_div_iff two_mul_laurentZ_ne_zero, mul_comm, laurentZ_def]
  exact h

/-- Sum of the Laurent kernel roots: $r_1 + r_2 = (1 + z^2) / z$. -/
theorem skewRoot1_add_skewRoot2 :
    skewRoot1 + skewRoot2 = (1 + laurentZ ^ 2) / laurentZ := by
  have h2 := two_ne_zero_laurent
  have hz := laurentZ_ne_zero
  rw [skewRoot1_def, skewRoot2_def]
  field_simp
  ring

/-- Product of the Laurent kernel roots: $r_1 r_2 = 2 - z^2$. -/
theorem skewRoot1_mul_skewRoot2 :
    skewRoot1 * skewRoot2 = 2 - laurentZ ^ 2 := by
  have h2 := two_ne_zero_laurent
  have hz := laurentZ_ne_zero
  rw [skewRoot1_def, skewRoot2_def]
  field_simp
  linear_combination -coe_skewRadical_sq

/-- Laurent-field identity $(1 - z r_1) / z = r_2 - z$ used in the elimination of $G(u)$. -/
theorem one_sub_laurentZ_mul_skewRoot1_div_laurentZ :
    (1 - laurentZ * skewRoot1) / laurentZ = skewRoot2 - laurentZ := by
  have hz := laurentZ_ne_zero
  have hsum : (skewRoot1 + skewRoot2) * laurentZ = 1 + laurentZ ^ 2 :=
    (div_eq_iff hz).mp skewRoot1_add_skewRoot2.symm |>.symm
  rw [div_eq_iff hz]
  linear_combination -hsum

/-- Factorization of the quadratic kernel over the Laurent field
$\mathbb{Q}\llparenthesis X \rrparenthesis$:
$$z (u - r_1) (u - r_2) = -z^2 u + 2z - z^3 + z u^2 - u.$$ -/
theorem laurent_skewKernel_factor (u : ℚ⸨X⸩) :
    laurentZ * (u - skewRoot1) * (u - skewRoot2) =
      -laurentZ ^ 2 * u + 2 * laurentZ - laurentZ ^ 3 + laurentZ * u ^ 2 - u := by
  have hz := laurentZ_ne_zero
  have hsum : (skewRoot1 + skewRoot2) * laurentZ = 1 + laurentZ ^ 2 :=
    (div_eq_iff hz).mp skewRoot1_add_skewRoot2.symm |>.symm
  have hprod := skewRoot1_mul_skewRoot2
  linear_combination -u * hsum + laurentZ * hprod

end SkewRadicalLaurent

end

end Papers.arxiv_2201_02518

end
