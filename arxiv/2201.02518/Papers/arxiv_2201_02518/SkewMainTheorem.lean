module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v2),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_02518.SkewSeries

import Mathlib.Tactic.LinearCombination

/-!
# Closed-Form Generating Functions and Theorem 1 for Skew Dyck Paths with Catastrophes

This module completes Section 3 of Helmut Prodinger, *Skew Dyck paths with catastrophes*
(`arXiv:2201.02518v2`), evaluating the tail sums `∑_{j ≥ 2} f_j`, `∑_{j ≥ 2} g_j`,
`∑_{j ≥ 2} h_j`, solving the linear equation for `f_0`, identifying `f_0`, `f_0 + g_0 + h_0`,
and `∑_{j ≥ 0} (f_j + g_j + h_j)` with the rationalized closed-form power and Laurent series from
Theorem 1, and refuting the sign typo on line 594 of `main.tex`.

## Main declarations

- `Papers.arxiv_2201_02518.tsum_skewFSeries_add_two`,
  `Papers.arxiv_2201_02518.tsum_skewGSeries_add_two`,
  `Papers.arxiv_2201_02518.tsum_skewHSeries_add_two`, and Laurent counterparts
  `Papers.arxiv_2201_02518.coe_tsum_skewFSeries_add_two`,
  `Papers.arxiv_2201_02518.coe_tsum_skewGSeries_add_two`,
  `Papers.arxiv_2201_02518.coe_tsum_skewHSeries_add_two`: geometric evaluations of the tails
  for `j ≥ 2`.
- `Papers.arxiv_2201_02518.skewFSeries_zero_linear_eq`,
  `Papers.arxiv_2201_02518.skewFSeries_zero_eq_skewClosedF0`,
  `Papers.arxiv_2201_02518.skewFSeries_zero_ne_printed_line594`,
  `Papers.arxiv_2201_02518.map_coeff_skewFSeries_zero_range`: closed form for `f_0(z)`,
  counterexample to the line-594 sign typo, and expansion through degree `13`.
- `Papers.arxiv_2201_02518.skewExcursionSeries_eq_skewClosedExcursion`,
  `Papers.arxiv_2201_02518.skewOpenSeries_eq_skewClosedOpen`,
  `Papers.arxiv_2201_02518.coe_skewExcursionSeries_closedForm`,
  `Papers.arxiv_2201_02518.coe_skewOpenSeries_closedForm`: closed-form series for excursions
  and open-ended walks in `ℚ⟦X⟧` and `ℚ⸨X⸩`.
- `Papers.arxiv_2201_02518.skew_dyck_catastrophes_theorem`,
  `Papers.arxiv_2201_02518.skew_dyck_catastrophes_laurent_theorem`: Theorem 1 of
  `arXiv:2201.02518v2` in `ℚ⟦X⟧` and `ℚ⸨X⸩`.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v2`):

- Section 3, tail series (lines 585–590): `tsum_skewFSeries_add_two`,
  `tsum_skewGSeries_add_two`, `tsum_skewHSeries_add_two`, `coe_tsum_skewFSeries_add_two`,
  `coe_tsum_skewGSeries_add_two`, `coe_tsum_skewHSeries_add_two`.
- Section 3, solving for `f_0`, `f_0 + g_0 + h_0`, and open-ended series (lines 592–619):
  `skewFSeries_zero_linear_eq`, `skewFSeries_zero_eq_skewClosedF0`,
  `skewExcursionSeries_eq_skewClosedExcursion`, `tsum_skewFSeries`, `tsum_skewGSeries`,
  `tsum_skewHSeries`, `skewOpenSeries_eq_skewClosedOpen`, `map_coeff_skewFSeries_zero_range`,
  `map_coeff_skewExcursionSeries_range`, `map_coeff_skewOpenSeries_range`.
- Section 3, Theorem 1 (lines 620–642): `coe_skewFSeries_eq`, `coe_skewGSeries_eq`,
  `coe_skewHSeries_eq`, `coe_skewExcursionSeries_closedForm`, `coe_skewOpenSeries_closedForm`,
  `skew_dyck_catastrophes_theorem`, `skew_dyck_catastrophes_laurent_theorem`.

## Formalization Notes

* In Section 3 (`main.tex`, line 594 of `arXiv:2201.02518v2`), the formula for $f_0$ prints a minus
  sign before $(1 - z^2 - z^3)\sqrt{1 - 6z^2 + 5z^4}$ (`skewPrintedTypoF0`, whose constant term
  is $0$), whereas the true series `skewFSeries 0 = skewClosedF0` has a plus sign and constant
  term $1$ (`skewFSeries_zero_ne_printed_line594`), matching lines 598–640.
-/

public section

namespace Papers.arxiv_2201_02518

noncomputable section

open PowerSeries (X coeff constantCoeff)
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Tail Evaluations for `j ≥ 2` and Solving `f_0` -/

/-- Tail sum for the top layer:
$\sum_{j \ge 2} f_j = f_0 r_1^{-2} (1 - r_1^{-1})^{-1}$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_skewFSeries_add_two :
    (∑' j : ℕ, skewFSeries (j + 2)) =
      skewFSeries 0 * skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewFSeries (j + 2)) =
      fun j : ℕ ↦ skewFSeries 0 * skewInvRoot1Series ^ (j + 2) := by
    funext j; exact skewFSeries_eq (j + 2)
  rw [heq, ((summable_pow_add_skewInvRoot1Series 2).hasSum.mul_left (skewFSeries 0)).tsum_eq,
    tsum_pow_add_skewInvRoot1Series 2, mul_assoc]

/-- Tail sum for the middle layer:
$\sum_{j \ge 2} g_j = (r_2 - z) f_0 r_1^{-3} (1 - r_1^{-1})^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_skewGSeries_add_two :
    (∑' j : ℕ, skewGSeries (j + 2)) =
      (skewRoot2Series - X) * skewFSeries 0 * skewInvRoot1Series ^ 3 *
        (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewGSeries (j + 2)) =
      fun j : ℕ ↦ ((skewRoot2Series - X) * skewFSeries 0) * skewInvRoot1Series ^ (j + 3) := by
    funext j; exact skewGSeries_eq_closed (j + 2)
  rw [heq, ((summable_pow_add_skewInvRoot1Series 3).hasSum.mul_left _).tsum_eq,
    tsum_pow_add_skewInvRoot1Series 3]
  ring

/-- Tail sum for the bottom layer:
$\sum_{j \ge 2} h_j = (r_2 - 2z) f_0 r_1^{-3} (1 - r_1^{-1})^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_skewHSeries_add_two :
    (∑' j : ℕ, skewHSeries (j + 2)) =
      (skewRoot2Series - 2 * X) * skewFSeries 0 * skewInvRoot1Series ^ 3 *
        (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewHSeries (j + 2)) =
      fun j : ℕ ↦ ((skewRoot2Series - 2 * X) * skewFSeries 0) * skewInvRoot1Series ^ (j + 3) := by
    funext j; exact skewHSeries_eq_closed (j + 2)
  rw [heq, ((summable_pow_add_skewInvRoot1Series 3).hasSum.mul_left _).tsum_eq,
    tsum_pow_add_skewInvRoot1Series 3]
  ring

private lemma coe_ne_zero_of_constantCoeff_ne_zero {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    (f : ℚ⸨X⸩) ≠ 0 := by
  intro h
  apply hf
  have hps : f = 0 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa only [map_zero] using h)
  rw [hps, map_zero]

private lemma coe_one_sub_skewInvRoot1Series :
    ((1 - skewInvRoot1Series : ℚ⟦X⟧) : ℚ⸨X⸩) = 1 - 1 / skewRoot1 := by
  simp only [map_sub, map_one, coe_skewInvRoot1Series, one_div]

private lemma coe_inv_one_sub_skewInvRoot1Series :
    (((1 - skewInvRoot1Series)⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩) = (1 - 1 / skewRoot1)⁻¹ := by
  have hne : (1 - 1 / skewRoot1 : ℚ⸨X⸩) ≠ 0 := by
    rw [← coe_one_sub_skewInvRoot1Series]
    exact coe_ne_zero_of_constantCoeff_ne_zero constantCoeff_one_sub_skewInvRoot1Series_ne_zero
  apply eq_inv_of_mul_eq_one_left
  have hmul := congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
    (PowerSeries.inv_mul_cancel _ constantCoeff_one_sub_skewInvRoot1Series_ne_zero)
  simpa only [map_mul, map_one, coe_one_sub_skewInvRoot1Series] using hmul

/-- Laurent-field tail sum for the top layer (`main.tex`, L587):
$\sum_{j \ge 2} f_j = (f_0 / r_1^2) / (1 - 1 / r_1)$ in $\mathbb{Q}\llparenthesis X \rrparenthesis$.
-/
theorem coe_tsum_skewFSeries_add_two :
    ((∑' j : ℕ, skewFSeries (j + 2) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ 2) / (1 - 1 / skewRoot1) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) tsum_skewFSeries_add_two
  simp only [map_mul, map_pow, coe_skewInvRoot1Series, coe_inv_one_sub_skewInvRoot1Series] at h
  rw [h, inv_pow]
  ring

/-- Laurent-field tail sum for the middle layer (`main.tex`, L588):
$\sum_{j \ge 2} g_j = (r_2 - z) (f_0 / r_1^3) / (1 - 1 / r_1)$ in
$\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem coe_tsum_skewGSeries_add_two :
    ((∑' j : ℕ, skewGSeries (j + 2) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (skewRoot2 - laurentZ) * ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ 3) /
        (1 - 1 / skewRoot1) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) tsum_skewGSeries_add_two
  simp only [map_mul, map_sub, map_pow, coe_skewRoot2Series, ← laurentZ_def,
    coe_skewInvRoot1Series, coe_inv_one_sub_skewInvRoot1Series] at h
  rw [h, inv_pow]
  ring

/-- Laurent-field tail sum for the bottom layer (`main.tex`, L589):
$\sum_{j \ge 2} h_j = (r_2 - 2z) (f_0 / r_1^3) / (1 - 1 / r_1)$ in
$\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem coe_tsum_skewHSeries_add_two :
    ((∑' j : ℕ, skewHSeries (j + 2) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (skewRoot2 - 2 * laurentZ) * ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ 3) /
        (1 - 1 / skewRoot1) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) tsum_skewHSeries_add_two
  simp only [map_mul, map_sub, map_pow, map_ofNat, coe_skewRoot2Series, ← laurentZ_def,
    coe_skewInvRoot1Series, coe_inv_one_sub_skewInvRoot1Series] at h
  rw [h, inv_pow]
  ring

/-- Linear equation satisfied by `skewFSeries 0` after substituting the tail sums `j ≥ 2` into
`skewFSeries_zero_eq`. -/
theorem skewFSeries_zero_linear_eq :
    skewFSeries 0 =
      1 + X * (skewFSeries 0 * skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series)⁻¹ +
        (skewRoot2Series - X) * skewFSeries 0 * skewInvRoot1Series ^ 3 *
          (1 - skewInvRoot1Series)⁻¹ +
        (skewRoot2Series - 2 * X) * skewFSeries 0 * skewInvRoot1Series ^ 3 *
          (1 - skewInvRoot1Series)⁻¹) := by
  have h0 := skewFSeries_zero_eq
  rw [tsum_skewFSeries_add_two, tsum_skewGSeries_add_two, tsum_skewHSeries_add_two] at h0
  linear_combination h0

/-- Closed-form power series identity `skewFSeries 0 = skewClosedF0` (`main.tex`, L594 repaired). -/
theorem skewFSeries_zero_eq_skewClosedF0 : skewFSeries 0 = skewClosedF0 :=
  eq_skewClosedF0_of_linear_eq skewFSeries_zero_linear_eq

/-- Counterexample showing that the literal line-594 expression `skewPrintedTypoF0` (with minus
before `(1 - z^2 - z^3)√(1 - 6z^2 + 5z^4)`) differs from `skewFSeries 0` at constant order. -/
theorem skewFSeries_zero_ne_printed_line594 : skewFSeries 0 ≠ skewPrintedTypoF0 := by
  rw [skewFSeries_zero_eq_skewClosedF0]
  exact skewPrintedTypoF0_ne_skewClosedF0.symm

/-- Initial coefficients $[z^0, \dots, z^{13}]$ of `skewFSeries 0` (`main.tex`, L598–599). -/
theorem map_coeff_skewFSeries_zero_range :
    (List.range 14).map (fun n ↦ coeff n (skewFSeries 0)) =
      [1, 0, 0, 1, 1, 4, 6, 18, 31, 85, 157, 410, 792, 2004] := by
  rw [skewFSeries_zero_eq_skewClosedF0, map_coeff_skewClosedF0_range]

/-! ### 2. Excursion and Open-Ended Closed Forms (`main.tex`, Lines 601–619) -/

/-- Closed-form power series for return-to-zero skew Dyck excursions with catastrophes:
$f_0 + g_0 + h_0 = \mathrm{skewClosedExcursion}$. -/
theorem skewExcursionSeries_eq_skewClosedExcursion :
    skewExcursionSeries = skewClosedExcursion := by
  rw [skewExcursionSeries_eq, skewFSeries_eq 0, skewGSeries_eq_closed 0,
    skewHSeries_eq_closed 0, skewFSeries_zero_eq_skewClosedF0, pow_zero, mul_one, pow_one]
  exact skewClosedExcursion_eq

/-- Initial coefficients $[z^0, \dots, z^{12}]$ of `skewExcursionSeries` (`main.tex`, L608). -/
theorem map_coeff_skewExcursionSeries_range :
    (List.range 13).map (fun n ↦ coeff n skewExcursionSeries) =
      [1, 0, 1, 1, 4, 5, 17, 25, 76, 125, 353, 625, 1681] := by
  rw [skewExcursionSeries_eq_skewClosedExcursion, map_coeff_skewClosedExcursion_range]

/-- Total sum of the top layer: $\sum_{j \ge 0} f_j = f_0 (1 - r_1^{-1})^{-1}$. -/
theorem tsum_skewFSeries :
    (∑' j : ℕ, skewFSeries j) = skewFSeries 0 * (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewFSeries j) =
      fun j : ℕ ↦ skewFSeries 0 * skewInvRoot1Series ^ j := by
    funext j; exact skewFSeries_eq j
  rw [heq, (summable_pow_skewInvRoot1Series.hasSum.mul_left (skewFSeries 0)).tsum_eq,
    tsum_pow_skewInvRoot1Series]

/-- Total sum of the middle layer:
$\sum_{j \ge 0} g_j = (r_2 - z) f_0 r_1^{-1} (1 - r_1^{-1})^{-1}$. -/
theorem tsum_skewGSeries :
    (∑' j : ℕ, skewGSeries j) =
      (skewRoot2Series - X) * skewFSeries 0 * skewInvRoot1Series * (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewGSeries j) =
      fun j : ℕ ↦ ((skewRoot2Series - X) * skewFSeries 0) * skewInvRoot1Series ^ (j + 1) := by
    funext j; exact skewGSeries_eq_closed j
  rw [heq, ((summable_pow_add_skewInvRoot1Series 1).hasSum.mul_left _).tsum_eq,
    tsum_pow_add_skewInvRoot1Series 1, pow_one]
  ring

/-- Total sum of the bottom layer:
$\sum_{j \ge 0} h_j = (r_2 - 2z) f_0 r_1^{-1} (1 - r_1^{-1})^{-1}$. -/
theorem tsum_skewHSeries :
    (∑' j : ℕ, skewHSeries j) =
      (skewRoot2Series - 2 * X) * skewFSeries 0 * skewInvRoot1Series *
        (1 - skewInvRoot1Series)⁻¹ := by
  have heq : (fun j : ℕ ↦ skewHSeries j) =
      fun j : ℕ ↦ ((skewRoot2Series - 2 * X) * skewFSeries 0) * skewInvRoot1Series ^ (j + 1) := by
    funext j; exact skewHSeries_eq_closed j
  rw [heq, ((summable_pow_add_skewInvRoot1Series 1).hasSum.mul_left _).tsum_eq,
    tsum_pow_add_skewInvRoot1Series 1, pow_one]
  ring

/-- Factorization of the open-ended series in terms of the excursion series:
$\sum_{j \ge 0} (f_j + g_j + h_j) = (f_0 + g_0 + h_0)(1 - r_1^{-1})^{-1}$. -/
theorem skewOpenSeries_eq_skewExcursionSeries_mul_inv :
    skewOpenSeries = skewExcursionSeries * (1 - skewInvRoot1Series)⁻¹ := by
  rw [skewOpenSeries_eq_tsum, tsum_skewFSeries, tsum_skewGSeries, tsum_skewHSeries,
    skewExcursionSeries_eq, skewFSeries_eq 0, skewGSeries_eq_closed 0, skewHSeries_eq_closed 0,
    pow_zero, mul_one, pow_one]
  ring

/-- Closed-form power series for open-ended skew Dyck walks with catastrophes:
$\sum_{j \ge 0} (f_j + g_j + h_j) = \mathrm{skewClosedOpen}$. -/
theorem skewOpenSeries_eq_skewClosedOpen : skewOpenSeries = skewClosedOpen := by
  rw [skewOpenSeries_eq_skewExcursionSeries_mul_inv, skewExcursionSeries_eq_skewClosedExcursion]
  exact skewClosedOpen_eq

/-- Initial coefficients $[z^0, \dots, z^{11}]$ of `skewOpenSeries` (`main.tex`, L618). -/
theorem map_coeff_skewOpenSeries_range :
    (List.range 12).map (fun n ↦ coeff n skewOpenSeries) =
      [1, 1, 2, 4, 9, 18, 41, 85, 193, 410, 929, 2004] := by
  rw [skewOpenSeries_eq_skewClosedOpen, map_coeff_skewClosedOpen_range]

/-! ### 3. Laurent Formulations and Theorem 1 (`main.tex`, Lines 620–642) -/

/-- Laurent-field level formula for the top layer (`Theorem 1`, L623):
$f_j = f_0 / r_1^j$ in $\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem coe_skewFSeries_eq (j : ℕ) :
    (skewFSeries j : ℚ⸨X⸩) = (skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ j := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (skewFSeries_eq j)
  simp only [map_mul, map_pow, coe_skewInvRoot1Series, inv_pow, div_eq_mul_inv] at h ⊢
  exact h

/-- Laurent-field level formula for the middle layer (`Theorem 1`, L624):
$g_j = (r_2 - z) f_0 / r_1^{j + 1}$ in $\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem coe_skewGSeries_eq (j : ℕ) :
    (skewGSeries j : ℚ⸨X⸩) =
      (skewRoot2 - laurentZ) * ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ (j + 1)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (skewGSeries_eq_closed j)
  simp only [map_mul, map_sub, map_pow, coe_skewRoot2Series, ← laurentZ_def,
    coe_skewInvRoot1Series, inv_pow] at h
  rw [h, div_eq_mul_inv]
  ring

/-- Laurent-field level formula for the bottom layer (`Theorem 1`, L625):
$h_j = (r_2 - 2z) f_0 / r_1^{j + 1}$ in $\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem coe_skewHSeries_eq (j : ℕ) :
    (skewHSeries j : ℚ⸨X⸩) =
      (skewRoot2 - 2 * laurentZ) * ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ (j + 1)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (skewHSeries_eq_closed j)
  simp only [map_mul, map_sub, map_pow, map_ofNat, coe_skewRoot2Series, ← laurentZ_def,
    coe_skewInvRoot1Series, inv_pow] at h
  rw [h, div_eq_mul_inv]
  ring

private lemma eq_div_skewCatDenom {f num : ℚ⟦X⟧} (hmul : f * skewCatDenom = num) :
    (f : ℚ⸨X⸩) = (num : ℚ⸨X⸩) /
      (2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
        laurentZ ^ 5 + laurentZ ^ 6)) := by
  have hden : (skewCatDenom : ℚ⸨X⸩) ≠ 0 :=
    coe_ne_zero_of_constantCoeff_ne_zero constantCoeff_skewCatDenom_ne_zero
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hmul
  rw [map_mul] at hm
  have hden_eq : (skewCatDenom : ℚ⸨X⸩) =
      2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
        laurentZ ^ 5 + laurentZ ^ 6) := by
    have hd := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewCatDenom_def
    simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] using hd
  rw [← hden_eq]
  exact eq_div_of_mul_eq hden hm

/-- Closed-form Laurent-field formula for `f_0` (`main.tex`, L594 repaired). -/
theorem coe_skewFSeries_zero_closedForm :
    (skewFSeries 0 : ℚ⸨X⸩) =
      (1 - 9 * laurentZ ^ 3 - 5 * laurentZ ^ 4 + 3 * laurentZ ^ 5 + 2 * laurentZ ^ 6 +
          (1 - laurentZ ^ 2 - laurentZ ^ 3) * (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
          laurentZ ^ 5 + laurentZ ^ 6)) := by
  rw [skewFSeries_zero_eq_skewClosedF0,
    eq_div_skewCatDenom (by rw [skewClosedF0_def, mul_assoc,
      PowerSeries.inv_mul_cancel _ constantCoeff_skewCatDenom_ne_zero, mul_one])]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat, ← laurentZ_def]

/-- Closed-form Laurent-field formula for return-to-zero skew Dyck excursions with catastrophes
(`Theorem 1`, L633–634). -/
theorem coe_skewExcursionSeries_closedForm :
    (skewExcursionSeries : ℚ⸨X⸩) =
      ((1 - laurentZ ^ 2) * (3 - laurentZ) * (1 - laurentZ - 2 * laurentZ ^ 2 - laurentZ ^ 3) -
          (1 - 4 * laurentZ - 3 * laurentZ ^ 2 + laurentZ ^ 3 + laurentZ ^ 4) *
            (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
          laurentZ ^ 5 + laurentZ ^ 6)) := by
  rw [skewExcursionSeries_eq_skewClosedExcursion,
    eq_div_skewCatDenom (by rw [skewClosedExcursion_def, mul_assoc,
      PowerSeries.inv_mul_cancel _ constantCoeff_skewCatDenom_ne_zero, mul_one])]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat, ← laurentZ_def]

/-- Closed-form Laurent-field formula for open-ended skew Dyck paths with catastrophes
(`Theorem 1`, L638–639). -/
theorem coe_skewOpenSeries_closedForm :
    (skewOpenSeries : ℚ⸨X⸩) =
      ((1 + laurentZ) * (1 - 4 * laurentZ + 4 * laurentZ ^ 2 + 4 * laurentZ ^ 3 - laurentZ ^ 5) +
          (1 + 5 * laurentZ + 3 * laurentZ ^ 2 - laurentZ ^ 3 - laurentZ ^ 4) *
            (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
          laurentZ ^ 5 + laurentZ ^ 6)) := by
  rw [skewOpenSeries_eq_skewClosedOpen,
    eq_div_skewCatDenom (by rw [skewClosedOpen_def, mul_assoc,
      PowerSeries.inv_mul_cancel _ constantCoeff_skewCatDenom_ne_zero, mul_one])]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat, ← laurentZ_def]

/-- **Theorem 1** (`arXiv:2201.02518v2`, Section 3, `main.tex:620–642`) in $\mathbb{Q}\llbracket X
\rrbracket$: for every height $j \ge 0$, the layer generating functions $f_j, g_j, h_j$, the
excursion generating function $f_0 + g_0 + h_0$, and the open-ended generating function
$\sum_{j \ge 0} (f_j + g_j + h_j)$ equal their rational-radical closed forms. -/
theorem skew_dyck_catastrophes_theorem :
    (∀ j : ℕ, skewFSeries j = skewFSeries 0 * skewInvRoot1Series ^ j) ∧
    (∀ j : ℕ, skewGSeries j =
      (skewRoot2Series - X) * skewFSeries 0 * skewInvRoot1Series ^ (j + 1)) ∧
    (∀ j : ℕ, skewHSeries j =
      (skewRoot2Series - 2 * X) * skewFSeries 0 * skewInvRoot1Series ^ (j + 1)) ∧
    skewFSeries 0 = skewClosedF0 ∧
    skewFSeries 0 + skewGSeries 0 + skewHSeries 0 = skewClosedExcursion ∧
    (∑' j : ℕ, skewFSeries j) + (∑' j : ℕ, skewGSeries j) + (∑' j : ℕ, skewHSeries j) =
      skewClosedOpen := by
  refine ⟨skewFSeries_eq, skewGSeries_eq_closed, skewHSeries_eq_closed,
    skewFSeries_zero_eq_skewClosedF0, ?_, ?_⟩
  · rw [← skewExcursionSeries_eq, skewExcursionSeries_eq_skewClosedExcursion]
  · rw [← skewOpenSeries_eq_tsum, skewOpenSeries_eq_skewClosedOpen]

/-- **Theorem 1** (`arXiv:2201.02518v2`, Section 3, `main.tex:620–642`) in the Laurent field
$\mathbb{Q}\llparenthesis X \rrparenthesis$, with $r_{1,2} = (1 + z^2 \pm \sqrt{1 - 6z^2 + 5z^4}) /
(2z)$, level formulas $f_j, g_j, h_j$, excursion generating series `skewExcursionSeries`, and
open-ended generating series `skewOpenSeries`. -/
theorem skew_dyck_catastrophes_laurent_theorem :
    skewRoot1 = (1 + laurentZ ^ 2 + (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ) ∧
    skewRoot2 = (1 + laurentZ ^ 2 - (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ) ∧
    (∀ j : ℕ, (skewFSeries j : ℚ⸨X⸩) = (skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ j) ∧
    (∀ j : ℕ, (skewGSeries j : ℚ⸨X⸩) =
      (skewRoot2 - laurentZ) * ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ (j + 1))) ∧
    (∀ j : ℕ, (skewHSeries j : ℚ⸨X⸩) =
      (skewRoot2 - 2 * laurentZ) * ((skewFSeries 0 : ℚ⸨X⸩) / skewRoot1 ^ (j + 1))) ∧
    ((skewFSeries 0 + skewGSeries 0 + skewHSeries 0 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ((1 - laurentZ ^ 2) * (3 - laurentZ) * (1 - laurentZ - 2 * laurentZ ^ 2 - laurentZ ^ 3) -
          (1 - 4 * laurentZ - 3 * laurentZ ^ 2 + laurentZ ^ 3 + laurentZ ^ 4) *
            (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
          laurentZ ^ 5 + laurentZ ^ 6)) ∧
    (((∑' j : ℕ, skewFSeries j) + (∑' j : ℕ, skewGSeries j) +
        (∑' j : ℕ, skewHSeries j) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ((1 + laurentZ) * (1 - 4 * laurentZ + 4 * laurentZ ^ 2 + 4 * laurentZ ^ 3 - laurentZ ^ 5) +
          (1 + 5 * laurentZ + 3 * laurentZ ^ 2 - laurentZ ^ 3 - laurentZ ^ 4) *
            (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 - 2 * laurentZ ^ 2 - 6 * laurentZ ^ 3 - 3 * laurentZ ^ 4 +
          laurentZ ^ 5 + laurentZ ^ 6)) := by
  refine ⟨skewRoot1_def, skewRoot2_def, coe_skewFSeries_eq, coe_skewGSeries_eq,
    coe_skewHSeries_eq, ?_, ?_⟩
  · rw [← skewExcursionSeries_eq]
    exact coe_skewExcursionSeries_closedForm
  · rw [← skewOpenSeries_eq_tsum]
    exact coe_skewOpenSeries_closedForm

end

end Papers.arxiv_2201_02518

end
