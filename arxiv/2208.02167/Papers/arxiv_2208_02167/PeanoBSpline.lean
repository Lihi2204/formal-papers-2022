module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Peano B-Splines and Integral Representation of Divided Differences

This module develops the truncated power function `truncatedPower`, the sorted and
permutation-invariant Peano B-splines `sortedPeanoBSpline` and
`peanoBSpline` of arbitrary order $m \ge 1$, their divided-difference
characterization, recurrence relation, support, strict positivity, $L^\infty$ bound, continuity,
joint measurability, integrability, normalization $\int_{\mathbb{R}} M_m = (m!)^{-1}$, and the
Peano kernel integral representation of `Lagrange.simplexAverage`, `Lagrange.hermiteGenocchi`,
`Lagrange.dividedDiffVec`, and `Lagrange.dividedDiff`.

## Main declarations

* `truncatedPower`, `truncatedPower_def`,
  `truncatedPower_apply`, `truncatedPower_succ_eq`:
  normalized truncated power function $(t - u)_+^r / r!$ and its basic properties.
* `sortedPeanoBSpline`, `peanoBSpline`,
  `peanoBSpline_def`, `peanoBSpline_comp_equiv`,
  `peanoBSpline_succ_recurrence_of_monotone`,
  `peanoBSpline_eq_dividedDiff_truncatedPower`,
  `peanoBSpline_succ_recurrence_of_injective`:
  Peano B-spline of order $m$ on $m + 1$ knots, symmetry under knot permutations, exact
  recurrence relation, and identification with the divided difference of the truncated power.
* `powell_recurrence_missing_factor_counterexample`:
  explicit witness showing that omitting the factor $m^{-1}$ from the recurrence fails at $m = 2$.
* `peanoBSpline_nonneg`, `peanoBSpline_eq_zero_of_notMem_Icc`,
  `peanoBSpline_pos_of_mem_Ioo`,
  `peanoBSpline_succ_le_add_of_monotone`,
  `peanoBSpline_le_inv_sub_of_monotone`,
  `continuous_peanoBSpline_left`, `measurable_peanoBSpline`,
  `integrable_peanoBSpline`, `integral_peanoBSpline_eq_inv_factorial`,
  `intervalIntegral_peanoBSpline_eq_inv_factorial`:
  analytic and measure-theoretic properties of the Peano B-spline.
* `simplexAverage_eq_intervalIntegral_peanoBSpline`,
  `simplexAverage_eq_integral_peanoBSpline`,
  `hermiteGenocchi_eq_integral_peanoBSpline`,
  `hermiteGenocchi_eq_intervalIntegral_peanoBSpline`,
  `hermiteGenocchi_eq_intervalIntegral_peanoBSpline_of_contDiffOn`,
  `dividedDiffVec_eq_intervalIntegral_peanoBSpline_Icc`,
  `dividedDiff_eq_intervalIntegral_peanoBSpline_Icc`,
  `dividedDiffVec_eq_integral_peanoBSpline`,
  `dividedDiff_eq_integral_peanoBSpline`,
  `hermiteGenocchi_const_nodes_eq_inv_factorial_smul`:
  Peano kernel integral representations of divided differences and coalescing-knot limit.

## Source correspondence

* Section 2 (Divided differences and B-splines) of Buhmann--Jäger--Xu (`arXiv:2208.02167v1`):
  - Eq. (2.3) (`main.tex` line 327):
    `hermiteGenocchi_const_nodes_eq_inv_factorial_smul`.
  - Definition of $M_m(u \mid x_0, \dots, x_m)$ and its support, positivity, and normalization:
    `truncatedPower`, `peanoBSpline`,
    `peanoBSpline_eq_dividedDiff_truncatedPower`,
    `peanoBSpline_eq_zero_of_notMem_Icc`,
    `peanoBSpline_pos_of_mem_Ioo`,
    `integral_peanoBSpline_eq_inv_factorial`.
  - Lemma 2.2 (Peano kernel integral representation of divided differences, lines 342–347):
    `hermiteGenocchi_eq_integral_peanoBSpline`,
    `dividedDiffVec_eq_integral_peanoBSpline`,
    `dividedDiff_eq_integral_peanoBSpline`.
  - B-spline recurrence relation (lines 348–352):
    `peanoBSpline_succ_recurrence_of_monotone`,
    `peanoBSpline_succ_recurrence_of_injective`.

## Formalization notes

* In Section 2 of `arXiv:2208.02167v1` (lines 348–352, immediately after Lemma 2.2), the recurrence
  expressing $M_{m+1}(u \mid x_0, \dots, x_{m+1})$ in terms of $M_m$ under
  $M_m(u \mid x_0, \dots, x_m) = [x_0, \dots, x_m]\{(\,\cdot\, - u)_+^{m-1} / (m - 1)!\}$ is stated
  without the factor $1 / m$ on the right-hand side; the factor $1 / m$ ($m \ge 1$) is required
  under the $(m - 1)!$-normalized definition (without it, the recurrence holds instead for
  $(m - 1)!\, M_m$). This is witnessed at $m = 2$, knots $(0, 1, 2, 3)$, and $u = 3 / 2$ by
  `powell_recurrence_missing_factor_counterexample`.
-/

public section

open Finset Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2208_02167

section TruncatedPower

/-- The normalized truncated power function $(t - u)_+^r / r!$, equal to $(t - u)^r / r!$ for
$u < t$ and $0$ for $t \le u$. -/
@[expose]
noncomputable def truncatedPower (r : ℕ) (u t : ℝ) : ℝ :=
  if u < t then (t - u) ^ r / (r.factorial : ℝ) else 0

/-- Unapplied definitional unfolding of `truncatedPower`. -/
theorem truncatedPower_def (r : ℕ) :
    truncatedPower r = fun u t ↦ if u < t then (t - u) ^ r / (r.factorial : ℝ) else 0 := rfl

/-- Pointwise evaluation of `truncatedPower`. -/
@[simp, grind =]
theorem truncatedPower_apply (r : ℕ) (u t : ℝ) :
    truncatedPower r u t = if u < t then (t - u) ^ r / (r.factorial : ℝ) else 0 := rfl

/-- At order `r = 0`, `truncatedPower 0 u t` is the indicator of `u < t`. -/
theorem truncatedPower_zero_apply (u t : ℝ) :
    truncatedPower 0 u t = if u < t then 1 else 0 := by
  simp [truncatedPower_apply]

/-- Nonnegativity of `truncatedPower`. -/
theorem truncatedPower_nonneg (r : ℕ) (u t : ℝ) : 0 ≤ truncatedPower r u t := by
  rw [truncatedPower_apply]
  split_ifs with h
  · exact div_nonneg (pow_nonneg (sub_nonneg.mpr h.le) r) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `truncatedPower` vanishes when `t ≤ u`. -/
theorem truncatedPower_eq_zero_of_le (r : ℕ) {u t : ℝ} (h : t ≤ u) :
    truncatedPower r u t = 0 := by
  simp [truncatedPower_apply, not_lt.mpr h]

/-- Explicit formula for `truncatedPower` when `u < t`. -/
theorem truncatedPower_eq_of_lt (r : ℕ) {u t : ℝ} (h : u < t) :
    truncatedPower r u t = (t - u) ^ r / (r.factorial : ℝ) := by
  simp [truncatedPower_apply, h]

/-- Degree-raising identity:
`truncatedPower (r + 1) u t = (r + 1)⁻¹ * (t - u) * truncatedPower r u t`. -/
theorem truncatedPower_succ_eq (r : ℕ) (u t : ℝ) :
    truncatedPower (r + 1) u t = ((r + 1 : ℕ) : ℝ)⁻¹ * (t - u) * truncatedPower r u t := by
  rw [truncatedPower_apply, truncatedPower_apply]
  split_ifs with h
  · have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [pow_succ', Nat.factorial_succ]; push_cast; field_simp [hr1, hrf]
  · simp

/-- For `1 ≤ r`, `truncatedPower r u t = (max 0 (t - u)) ^ r / r!`. -/
theorem truncatedPower_eq_max_pow_div {r : ℕ} (hr : 1 ≤ r) (u t : ℝ) :
    truncatedPower r u t = (max 0 (t - u)) ^ r / (r.factorial : ℝ) := by
  rw [truncatedPower_apply]
  split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
  · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp h)), zero_pow (by omega), zero_div]

/-- Continuity of `u ↦ truncatedPower r u t` for `1 ≤ r`. -/
theorem continuous_truncatedPower_left {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    Continuous (fun u ↦ truncatedPower r u t) := by
  simp_rw [truncatedPower_eq_max_pow_div hr]; fun_prop

/-- Away from the knot `u = t`, `u ↦ truncatedPower r u t` (`1 ≤ r`) has derivative
`-truncatedPower (r - 1) u t`. -/
theorem hasDerivAt_truncatedPower_left {r : ℕ} (hr : 1 ≤ r) {u t : ℝ} (hne : u ≠ t) :
    HasDerivAt (fun s ↦ truncatedPower r s t) (-truncatedPower (r - 1) u t) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hloc : (fun s ↦ truncatedPower (k + 1) s t) =ᶠ[𝓝 u]
        fun s ↦ (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with _ hs
      exact truncatedPower_eq_of_lt (k + 1) hs
    have hd : HasDerivAt (fun s ↦ (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (((k + 1 : ℕ) * (t - u) ^ k * (-1)) / ((k + 1).factorial : ℝ)) u :=
      (((hasDerivAt_id u).const_sub t).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    refine (hd.congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [truncatedPower_eq_of_lt k hlt, Nat.factorial_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast; field_simp [hk1, hkf]
  · have hloc : (fun s ↦ truncatedPower (k + 1) s t) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with _ hs
      exact truncatedPower_eq_zero_of_le (k + 1) hs.le
    rw [truncatedPower_eq_zero_of_le k hgt.le, neg_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hloc

end TruncatedPower

section PeanoBSplineDef

/-- The Peano B-spline of order `m` on an already sorted knot tuple `y : Fin (m + 1) → ℝ`, defined
recursively via the de Boor--Cox recurrence with the Peano normalization factor `1 / (m - 1)`. -/
@[expose]
noncomputable def sortedPeanoBSpline : (m : ℕ) → ℝ → (Fin (m + 1) → ℝ) → ℝ
  | 0 => fun _ _ ↦ 0
  | 1 => fun u y ↦ if y 0 ≤ u ∧ u < y 1 then (y 1 - y 0)⁻¹ else 0
  | m + 2 => fun u y ↦
      if y (Fin.last (m + 2)) = y 0 then 0
      else ((m + 1 : ℕ) : ℝ)⁻¹ *
        ((u - y 0) * sortedPeanoBSpline (m + 1) u (Fin.init y) +
          (y (Fin.last (m + 2)) - u) * sortedPeanoBSpline (m + 1) u (Fin.tail y)) /
        (y (Fin.last (m + 2)) - y 0)

/-- Evaluation of `sortedPeanoBSpline` at order `0`. -/
@[simp]
theorem sortedPeanoBSpline_zero (u : ℝ) (y : Fin 1 → ℝ) : sortedPeanoBSpline 0 u y = 0 := rfl

/-- Evaluation of `sortedPeanoBSpline` at order `1`. -/
@[simp]
theorem sortedPeanoBSpline_one (u : ℝ) (y : Fin 2 → ℝ) :
    sortedPeanoBSpline 1 u y = if y 0 ≤ u ∧ u < y 1 then (y 1 - y 0)⁻¹ else 0 := rfl

/-- Recursive unfolding of `sortedPeanoBSpline` at order `m + 2`. -/
theorem sortedPeanoBSpline_succ_succ (m : ℕ) (u : ℝ) (y : Fin (m + 3) → ℝ) :
    sortedPeanoBSpline (m + 2) u y =
      if y (Fin.last (m + 2)) = y 0 then 0
      else ((m + 1 : ℕ) : ℝ)⁻¹ *
        ((u - y 0) * sortedPeanoBSpline (m + 1) u (Fin.init y) +
          (y (Fin.last (m + 2)) - u) * sortedPeanoBSpline (m + 1) u (Fin.tail y)) /
        (y (Fin.last (m + 2)) - y 0) := rfl

/-- The permutation-invariant Peano B-spline $M_m(u \mid x_0, \dots, x_m)$ of order `m` with knots
`x : Fin (m + 1) → ℝ`, defined by sorting the knots via `Tuple.sort` and evaluating
`sortedPeanoBSpline`. -/
@[expose]
noncomputable def peanoBSpline (m : ℕ) (u : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  sortedPeanoBSpline m u (x ∘ Tuple.sort x)

/-- Unapplied definitional unfolding of `peanoBSpline`. -/
theorem peanoBSpline_def (m : ℕ) :
    peanoBSpline m = fun u x ↦ sortedPeanoBSpline m u (x ∘ Tuple.sort x) := rfl

/-- Pointwise unfolding of `peanoBSpline`. -/
@[grind =]
theorem peanoBSpline_apply (m : ℕ) (u : ℝ) (x : Fin (m + 1) → ℝ) :
    peanoBSpline m u x = sortedPeanoBSpline m u (x ∘ Tuple.sort x) := rfl

/-- On a monotone knot tuple, `peanoBSpline` agrees with `sortedPeanoBSpline`. -/
theorem peanoBSpline_eq_sortedPeanoBSpline_of_monotone {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) (u : ℝ) :
    peanoBSpline m u x = sortedPeanoBSpline m u x := by
  rw [peanoBSpline_apply, Tuple.sort_eq_refl_iff_monotone.mpr hx]; rfl

/-- Symmetry of `peanoBSpline` under arbitrary knot permutations. -/
theorem peanoBSpline_comp_equiv (m : ℕ) (u : ℝ) (x : Fin (m + 1) → ℝ)
    (e : Equiv.Perm (Fin (m + 1))) :
    peanoBSpline m u (x ∘ e) = peanoBSpline m u x := by
  rw [peanoBSpline_apply, peanoBSpline_apply, Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- Explicit evaluation of `peanoBSpline 1` on ordered knots `x 0 < x 1`. -/
theorem peanoBSpline_one_of_lt {x : Fin 2 → ℝ} (hx : x 0 < x 1) (u : ℝ) :
    peanoBSpline 1 u x = if x 0 ≤ u ∧ u < x 1 then (x 1 - x 0)⁻¹ else 0 := by
  have hmono : Monotone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hx.le
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hmono, sortedPeanoBSpline_one]

/-- Explicit evaluation of `peanoBSpline 1` on any two distinct knots `x 0 ≠ x 1`. -/
theorem peanoBSpline_one_of_ne {x : Fin 2 → ℝ} (hx : x 0 ≠ x 1) (u : ℝ) :
    peanoBSpline 1 u x =
      if min (x 0) (x 1) ≤ u ∧ u < max (x 0) (x 1) then |x 1 - x 0|⁻¹ else 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [peanoBSpline_one_of_lt hlt, min_eq_left hlt.le, max_eq_right hlt.le,
      abs_of_pos (sub_pos.mpr hlt)]
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    rw [← peanoBSpline_comp_equiv 1 u x σ, peanoBSpline_one_of_lt (by simpa [σ] using hgt)]
    have h0 : (x ∘ σ) 0 = x 1 := by simp [σ]
    have h1 : (x ∘ σ) 1 = x 0 := by simp [σ]
    rw [h0, h1, min_eq_right hgt.le, max_eq_left hgt.le, abs_of_neg (sub_neg.mpr hgt), neg_sub]

/-- Peano B-spline recurrence on monotone knots with `x 0 < x (Fin.last (m + 1))`. -/
theorem peanoBSpline_succ_recurrence_of_monotone {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx : Monotone x) (hlt : x 0 < x (Fin.last (m + 1))) (u : ℝ) :
    peanoBSpline (m + 1) u x =
      (m : ℝ)⁻¹ *
        ((u - x 0) * peanoBSpline m u (Fin.init x) +
          (x (Fin.last (m + 1)) - u) * peanoBSpline m u (Fin.tail x)) /
        (x (Fin.last (m + 1)) - x 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  have hinit : Monotone (Fin.init x) := fun _ _ hij ↦ hx (Fin.castSucc_le_castSucc_iff.mpr hij)
  have htail : Monotone (Fin.tail x) := fun _ _ hij ↦ hx (Fin.succ_le_succ_iff.mpr hij)
  rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hx,
    peanoBSpline_eq_sortedPeanoBSpline_of_monotone hinit,
    peanoBSpline_eq_sortedPeanoBSpline_of_monotone htail, sortedPeanoBSpline_succ_succ]
  simp only [hlt.ne', ↓reduceIte]

end PeanoBSplineDef

section DividedDifferenceCharacterization

private lemma iteratedDeriv_linear_eq_zero (k : ℕ) (c u : ℝ) :
    iteratedDeriv (k + 2) (fun t : ℝ ↦ c * (t - u)) = fun _ ↦ (0 : ℝ) := by
  have hd1 : deriv (fun t : ℝ ↦ c * (t - u)) = fun _ ↦ c := by
    ext t; simp
  induction k with
  | zero => ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  | succ k ih =>
    ext t; rw [show k + 1 + 2 = (k + 2) + 1 by omega, iteratedDeriv_succ, ih, deriv_const]

private lemma dividedDiff_linear_eq_zero {k : ℕ} {y : Fin (k + 3) → ℝ}
    (hy : Function.Injective y) (c u : ℝ) :
    Lagrange.dividedDiff y (fun t ↦ c * (t - u)) = 0 := by
  have hcd : ContDiff ℝ (k + 2 : ℕ) (fun t : ℝ ↦ c * (t - u)) := by fun_prop
  rw [Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hcd hy,
    Lagrange.hermiteGenocchi_apply, iteratedDeriv_linear_eq_zero,
    Lagrange.simplexAverage_const, smul_zero]

private lemma dividedDiff_linear_two {y : Fin 2 → ℝ} (hy : Function.Injective y) (c u : ℝ) :
    Lagrange.dividedDiff y (fun t ↦ c * (t - u)) = c := by
  rw [Lagrange.dividedDiff_apply, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
    Finset.prod_singleton, Finset.prod_singleton]
  have h01 : y 0 - y 1 ≠ 0 := sub_ne_zero.mpr (hy.ne (by decide))
  have h10 : y 1 - y 0 ≠ 0 := sub_ne_zero.mpr (hy.ne (by decide))
  field_simp [h01, h10]; ring

private lemma dividedDiff_truncatedPower_succ_recurrence {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 2) → ℝ} (hx : Function.Injective x) (u : ℝ) :
    Lagrange.dividedDiff x (truncatedPower m u) =
      (m : ℝ)⁻¹ *
        ((u - x 0) * Lagrange.dividedDiff (Fin.init x) (truncatedPower (m - 1) u) +
          (x (Fin.last (m + 1)) - u) *
            Lagrange.dividedDiff (Fin.tail x) (truncatedPower (m - 1) u)) /
        (x (Fin.last (m + 1)) - x 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  rw [Nat.add_sub_cancel]
  have hne : x (Fin.last (k + 2)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')
  have hfac : truncatedPower (k + 1) u =
      (fun t ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (t - u)) * truncatedPower k u :=
    funext fun t ↦ truncatedPower_succ_eq k u t
  rw [hfac, Lagrange.dividedDiff_mul hx, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hzero : ∀ j : Fin (k + 1),
      Lagrange.dividedDiff (fun i : Fin (j.succ.succ.1 + 1) ↦ x ⟨i.1, by omega⟩)
          (fun t ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (t - u)) *
        Lagrange.dividedDiff (fun i : Fin (k + 2 - j.succ.succ.1 + 1) ↦
          x ⟨j.succ.succ.1 + i.1, by omega⟩) (truncatedPower k u) = 0 := fun j ↦ by
    let e : Fin (j.1 + 3) ≃ Fin (j.succ.succ.1 + 1) := finCongr (by simp)
    have hy : Function.Injective
        ((fun i : Fin (j.succ.succ.1 + 1) ↦ x ⟨i.1, by omega⟩) ∘ e) := fun a b hab ↦
      Fin.ext (by simpa [e] using congrArg Fin.val (hx hab))
    rw [← Lagrange.dividedDiff_comp_equiv _ e, dividedDiff_linear_eq_zero hy, zero_mul]
  rw [Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  have hterm0 : Lagrange.dividedDiff (fun i : Fin 1 ↦ x ⟨i.1, by omega⟩)
        (fun t ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (t - u)) = ((k + 1 : ℕ) : ℝ)⁻¹ * (x 0 - u) := by
    simp [Lagrange.dividedDiff_apply]
  have hterm0_g : Lagrange.dividedDiff (fun i : Fin (k + 2 - 0 + 1) ↦ x ⟨0 + i.1, by omega⟩)
        (truncatedPower k u) = Lagrange.dividedDiff x (truncatedPower k u) := by
    congr 1; ext i; simp
  have hinj1 : Function.Injective (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩) := fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val (hx hab))
  have hterm1 : Lagrange.dividedDiff (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩)
        (fun t ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (t - u)) = ((k + 1 : ℕ) : ℝ)⁻¹ :=
    dividedDiff_linear_two hinj1 _ u
  have hterm1_g : Lagrange.dividedDiff (fun i : Fin (k + 2 - 1 + 1) ↦ x ⟨1 + i.1, by omega⟩)
        (truncatedPower k u) = Lagrange.dividedDiff (Fin.tail x) (truncatedPower k u) := by
    congr 1; ext i; simp [Fin.tail, Fin.succ, add_comm]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [hterm0, hterm0_g, hterm1, hterm1_g]
  have hrec := Lagrange.sub_mul_dividedDiff_tail_init hx (truncatedPower k u)
  refine eq_div_of_mul_eq hne ?_
  linear_combination ((k + 1 : ℕ) : ℝ)⁻¹ * (x 0 - u) * hrec

private lemma peanoBSpline_eq_dividedDiff_truncatedPower_of_strictMono {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) (u : ℝ) :
    peanoBSpline m u x = Lagrange.dividedDiff x (truncatedPower (m - 1) u) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    have h01 : x 0 < x 1 := hx (by decide)
    rw [peanoBSpline_one_of_lt h01, Nat.add_sub_cancel, Lagrange.dividedDiff_apply,
      Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton,
      truncatedPower_zero_apply, truncatedPower_zero_apply]
    by_cases h0 : u < x 0
    · have h1 : u < x 1 := h0.trans h01
      simp only [h0, h1, not_le.mpr h0, false_and, ↓reduceIte, one_mul]
      have hne : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr h01.ne'
      have hne' : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr h01.ne
      field_simp [hne, hne']; ring
    · by_cases h1 : u < x 1
      · simp [not_lt.mp h0, h0, h1]
      · simp [h0, h1]
  | succ k ih =>
    have hm1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hinit : StrictMono (Fin.init x) := fun _ _ hij ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have htail : StrictMono (Fin.tail x) := fun _ _ hij ↦ hx (Fin.succ_lt_succ_iff.mpr hij)
    rw [peanoBSpline_succ_recurrence_of_monotone hm1 hx.monotone (hx Fin.last_pos),
      ih hinit, ih htail, show k + 1 + 1 - 1 = k + 1 by omega,
      dividedDiff_truncatedPower_succ_recurrence hm1 hx.injective, Nat.add_sub_cancel]

/-- **Divided-difference characterization of the Peano B-spline:** for `1 ≤ m` and pairwise
distinct knots `x : Fin (m + 1) → ℝ`,
`peanoBSpline m u x = Lagrange.dividedDiff x (truncatedPower (m - 1) u)`. -/
theorem peanoBSpline_eq_dividedDiff_truncatedPower {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : Function.Injective x) (u : ℝ) :
    peanoBSpline m u x = Lagrange.dividedDiff x (truncatedPower (m - 1) u) := by
  have hy_sm : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  rw [← peanoBSpline_comp_equiv m u x (Tuple.sort x),
    peanoBSpline_eq_dividedDiff_truncatedPower_of_strictMono hm hy_sm u,
    Lagrange.dividedDiff_comp_equiv]

/-- **Peano B-spline recurrence on arbitrary pairwise distinct knots:** for `1 ≤ m` and injective
`x : Fin (m + 2) → ℝ`, `peanoBSpline (m + 1) u x` equals the `m⁻¹`-scaled recurrence of
`Fin.init x` and `Fin.tail x`. -/
theorem peanoBSpline_succ_recurrence_of_injective {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx : Function.Injective x) (u : ℝ) :
    peanoBSpline (m + 1) u x =
      (m : ℝ)⁻¹ *
        ((u - x 0) * peanoBSpline m u (Fin.init x) +
          (x (Fin.last (m + 1)) - u) * peanoBSpline m u (Fin.tail x)) /
        (x (Fin.last (m + 1)) - x 0) := by
  rw [peanoBSpline_eq_dividedDiff_truncatedPower (by omega) hx,
    peanoBSpline_eq_dividedDiff_truncatedPower (x := Fin.init x) hm
      (hx.comp (Fin.castSucc_injective _)),
    peanoBSpline_eq_dividedDiff_truncatedPower (x := Fin.tail x) hm
      (hx.comp (Fin.succ_injective _)),
    Nat.add_sub_cancel]
  exact dividedDiff_truncatedPower_succ_recurrence hm hx u

/-- **Counterexample for unscaled B-spline recurrence:** at `m = 2`, knots `x = ![0, 1, 2, 3]`,
and `u = 3 / 2`, we have `peanoBSpline 3 u x = 1 / 8 > 0`, whereas omitting `1 / m` gives
`2 * peanoBSpline 3 u x ≠ peanoBSpline 3 u x`. -/
theorem powell_recurrence_missing_factor_counterexample :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let u : ℝ := 3 / 2
    peanoBSpline 3 u x = 1 / 8 ∧
      ((u - x 0) * peanoBSpline 2 u (Fin.init x) +
        (x (Fin.last 3) - u) * peanoBSpline 2 u (Fin.tail x)) / (x (Fin.last 3) - x 0) =
        2 * peanoBSpline 3 u x ∧
      ((u - x 0) * peanoBSpline 2 u (Fin.init x) +
        (x (Fin.last 3) - u) * peanoBSpline 2 u (Fin.tail x)) / (x (Fin.last 3) - x 0) ≠
        peanoBSpline 3 u x := by
  intro x u
  have hx_mono : Monotone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢; norm_num
  have hinit : Monotone (Fin.init x) := fun _ _ h ↦ hx_mono (Fin.castSucc_le_castSucc_iff.mpr h)
  have htail : Monotone (Fin.tail x) := fun _ _ h ↦ hx_mono (Fin.succ_le_succ_iff.mpr h)
  have hii : Monotone (Fin.init (Fin.init x)) :=
    fun _ _ h ↦ hinit (Fin.castSucc_le_castSucc_iff.mpr h)
  have hit : Monotone (Fin.tail (Fin.init x)) := fun _ _ h ↦ hinit (Fin.succ_le_succ_iff.mpr h)
  have hti : Monotone (Fin.init (Fin.tail x)) :=
    fun _ _ h ↦ htail (Fin.castSucc_le_castSucc_iff.mpr h)
  have htt : Monotone (Fin.tail (Fin.tail x)) := fun _ _ h ↦ htail (Fin.succ_le_succ_iff.mpr h)
  have h1_01 : peanoBSpline 1 u (Fin.init (Fin.init x)) = 0 := by
    rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hii, sortedPeanoBSpline_one]
    simp [x, u, Fin.init]; norm_num
  have h1_12 : peanoBSpline 1 u (Fin.tail (Fin.init x)) = 1 := by
    rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hit, sortedPeanoBSpline_one]
    simp [x, u, Fin.init, Fin.tail]; norm_num
  have h1_12' : peanoBSpline 1 u (Fin.init (Fin.tail x)) = 1 := by
    rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hti, sortedPeanoBSpline_one]
    simp [x, u, Fin.init, Fin.tail]; norm_num
  have h1_23 : peanoBSpline 1 u (Fin.tail (Fin.tail x)) = 0 := by
    rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone htt, sortedPeanoBSpline_one]
    simp [x, u, Fin.tail]; norm_num
  have h2_init : peanoBSpline 2 u (Fin.init x) = 1 / 4 := by
    rw [peanoBSpline_succ_recurrence_of_monotone (m := 1) le_rfl hinit (by simp [x, Fin.init]),
      h1_01, h1_12]; simp [x, u, Fin.init]; norm_num
  have h2_tail : peanoBSpline 2 u (Fin.tail x) = 1 / 4 := by
    rw [peanoBSpline_succ_recurrence_of_monotone (m := 1) le_rfl htail (by simp [x, Fin.tail]),
      h1_12', h1_23]; simp [x, u, Fin.tail]; norm_num
  have h3 : peanoBSpline 3 u x = 1 / 8 := by
    rw [peanoBSpline_succ_recurrence_of_monotone (m := 2) (by omega) hx_mono (by simp [x]),
      h2_init, h2_tail]; simp [x, u]; norm_num
  refine ⟨h3, ?_, ?_⟩ <;> (rw [h2_init, h2_tail, h3]; simp [x, u]; norm_num)

end DividedDifferenceCharacterization

section SupportPositivityAndRegularity

private lemma sortedPeanoBSpline_eq_zero_of_lt {m : ℕ} (hm : 1 ≤ m) {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) {u : ℝ} (hu : u < y 0) : sortedPeanoBSpline m u y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero => simp [sortedPeanoBSpline_one, not_le.mpr hu]
  | succ k ih =>
    rw [sortedPeanoBSpline_succ_succ]
    split_ifs with heq
    · rfl
    · rw [ih (y := Fin.init y) (fun _ _ h ↦ hy (Fin.castSucc_le_castSucc_iff.mpr h)) hu,
        ih (y := Fin.tail y) (fun _ _ h ↦ hy (Fin.succ_le_succ_iff.mpr h))
          (lt_of_lt_of_le hu (hy (Fin.zero_le 1)))]
      simp

private lemma sortedPeanoBSpline_eq_zero_of_le_right {m : ℕ} (hm : 1 ≤ m) {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) {u : ℝ} (hu : y (Fin.last m) ≤ u) : sortedPeanoBSpline m u y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    have h1 : y 1 ≤ u := hu
    simp [sortedPeanoBSpline_one, not_lt.mpr h1]
  | succ k ih =>
    rw [sortedPeanoBSpline_succ_succ]
    split_ifs with heq
    · rfl
    · rw [ih (y := Fin.init y) (fun _ _ h ↦ hy (Fin.castSucc_le_castSucc_iff.mpr h))
          ((hy (Fin.le_last _)).trans hu),
        ih (y := Fin.tail y) (fun _ _ h ↦ hy (Fin.succ_le_succ_iff.mpr h))
          (by simpa [Fin.tail] using hu)]
      simp

private lemma sortedPeanoBSpline_nonneg (m : ℕ) {y : Fin (m + 1) → ℝ} (hy : Monotone y) (u : ℝ) :
    0 ≤ sortedPeanoBSpline m u y := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero =>
      rw [sortedPeanoBSpline_one]
      split_ifs
      · exact inv_nonneg.mpr (sub_nonneg.mpr (hy (Fin.zero_le 1)))
      · exact le_rfl
    | succ k =>
      rw [sortedPeanoBSpline_succ_succ]
      split_ifs with heq
      · exact le_rfl
      · have hlt : y 0 < y (Fin.last (k + 2)) :=
          lt_of_le_of_ne (hy (Fin.zero_le _)) (Ne.symm heq)
        have hinit : Monotone (Fin.init y) := fun _ _ h ↦ hy (Fin.castSucc_le_castSucc_iff.mpr h)
        have htail : Monotone (Fin.tail y) := fun _ _ h ↦ hy (Fin.succ_le_succ_iff.mpr h)
        by_cases hu0 : u < y 0
        · rw [sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) hinit hu0,
            sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) htail
              (lt_of_lt_of_le hu0 (hy (Fin.zero_le 1)))]
          simp
        · by_cases hu1 : y (Fin.last (k + 2)) ≤ u
          · rw [sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) hinit
              ((hy (Fin.le_last _)).trans hu1),
              sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) htail
              (by simpa [Fin.tail] using hu1)]
            simp
          · push Not at hu0 hu1
            exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (add_nonneg (mul_nonneg (sub_nonneg.mpr hu0) (ih hinit))
                (mul_nonneg (sub_nonneg.mpr hu1.le) (ih htail)))) (sub_nonneg.mpr hlt.le)

/-- Nonnegativity of `peanoBSpline`. -/
theorem peanoBSpline_nonneg (m : ℕ) (u : ℝ) (x : Fin (m + 1) → ℝ) :
    0 ≤ peanoBSpline m u x :=
  sortedPeanoBSpline_nonneg m (Tuple.monotone_sort x) u

/-- On monotone knots, `peanoBSpline m u x = 0` for `u < x 0` (`1 ≤ m`). -/
theorem peanoBSpline_eq_zero_of_lt_of_monotone {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) {u : ℝ} (hu : u < x 0) : peanoBSpline m u x = 0 := by
  rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hx]
  exact sortedPeanoBSpline_eq_zero_of_lt hm hx hu

/-- On monotone knots with `x 0 < x 1`, `peanoBSpline m u x = 0` for `u ≤ x 0` (`2 ≤ m`). -/
theorem peanoBSpline_eq_zero_of_le_left_of_monotone {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) (hx01 : x 0 < x 1) {u : ℝ} (hu : u ≤ x 0) :
    peanoBSpline m u x = 0 := by
  rcases hu.lt_or_eq with hlt | rfl
  · exact peanoBSpline_eq_zero_of_lt_of_monotone (by omega) hx hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
    have hlt_last : x 0 < x (Fin.last (k + 2)) := lt_of_lt_of_le hx01 (hx (Fin.le_last 1))
    rw [peanoBSpline_succ_recurrence_of_monotone (by omega) hx hlt_last, sub_self, zero_mul,
      zero_add, peanoBSpline_eq_zero_of_lt_of_monotone (x := Fin.tail x) (by omega)
        (fun _ _ h ↦ hx (Fin.succ_le_succ_iff.mpr h)) (by simpa [Fin.tail] using hx01)]
    simp

/-- On strictly increasing knots, `peanoBSpline m u x = 0` for `u ≤ x 0` (`2 ≤ m`). -/
theorem peanoBSpline_eq_zero_of_le_left_of_strictMono {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : StrictMono x) {u : ℝ} (hu : u ≤ x 0) : peanoBSpline m u x = 0 :=
  peanoBSpline_eq_zero_of_le_left_of_monotone hm hx.monotone
    (hx (Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]))) hu

/-- On monotone knots, `peanoBSpline m u x = 0` for `x (Fin.last m) ≤ u` (`1 ≤ m`). -/
theorem peanoBSpline_eq_zero_of_le_right_of_monotone {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) {u : ℝ} (hu : x (Fin.last m) ≤ u) : peanoBSpline m u x = 0 := by
  rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hx]
  exact sortedPeanoBSpline_eq_zero_of_le_right hm hx hu

/-- Support bound: if all knots lie in `[a, b]` and `u < a` or `b ≤ u`, then
`peanoBSpline m u x = 0` (`1 ≤ m`). -/
theorem peanoBSpline_eq_zero_of_notMem_Icc {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} {x : Fin (m + 1) → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) {u : ℝ} (hu : u < a ∨ b ≤ u) : peanoBSpline m u x = 0 := by
  rw [peanoBSpline_apply]
  rcases hu with hlt | hle
  · exact sortedPeanoBSpline_eq_zero_of_lt hm (Tuple.monotone_sort x)
      (lt_of_lt_of_le hlt (hx (Tuple.sort x 0)).1)
  · exact sortedPeanoBSpline_eq_zero_of_le_right hm (Tuple.monotone_sort x)
      ((hx (Tuple.sort x (Fin.last m))).2.trans hle)

/-- Open-interval support bound for `2 ≤ m` and pairwise distinct knots in `[a, b]`:
`u ∉ (a, b)` implies `peanoBSpline m u x = 0`. -/
theorem peanoBSpline_eq_zero_of_notMem_Ioo {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} {x : Fin (m + 1) → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (hinj : Function.Injective x) {u : ℝ} (hu : u ∉ Set.Ioo a b) :
    peanoBSpline m u x = 0 := by
  have hy_sm : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
  rw [← peanoBSpline_comp_equiv m u x (Tuple.sort x)]
  by_cases hua : u ≤ a
  · exact peanoBSpline_eq_zero_of_le_left_of_strictMono hm hy_sm
      (hua.trans (hx (Tuple.sort x 0)).1)
  · have hbu : b ≤ u := by by_contra hlt; exact hu ⟨not_le.mp hua, not_le.mp hlt⟩
    exact peanoBSpline_eq_zero_of_le_right_of_monotone (by omega) hy_sm.monotone
      ((hx (Tuple.sort x (Fin.last m))).2.trans hbu)

private lemma sortedPeanoBSpline_pos_aux {m : ℕ} (hm : 1 ≤ m) {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) {u : ℝ} (hu_right : u < y (Fin.last m))
    (hu_left : y 0 < u ∨ ∀ i : Fin m, y i.castSucc = u) : 0 < sortedPeanoBSpline m u y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    have h0 : y 0 ≤ u := hu_left.elim le_of_lt fun heq ↦ (heq 0).le
    have h1 : u < y 1 := hu_right
    rw [sortedPeanoBSpline_one]; simp only [h0, h1, and_self, ↓reduceIte]
    exact inv_pos.mpr (sub_pos.mpr (lt_of_le_of_lt h0 h1))
  | succ k ih =>
    have h0_le : y 0 ≤ u := hu_left.elim le_of_lt fun heq ↦ (heq 0).le
    have hlt_last : y 0 < y (Fin.last (k + 2)) := lt_of_le_of_lt h0_le hu_right
    have hinit : Monotone (Fin.init y) := fun _ _ h ↦ hy (Fin.castSucc_le_castSucc_iff.mpr h)
    have htail : Monotone (Fin.tail y) := fun _ _ h ↦ hy (Fin.succ_le_succ_iff.mpr h)
    rw [sortedPeanoBSpline_succ_succ]; simp only [hlt_last.ne', ↓reduceIte]
    have h1_nn : 0 ≤ (u - y 0) * sortedPeanoBSpline (k + 1) u (Fin.init y) :=
      mul_nonneg (sub_nonneg.mpr h0_le) (sortedPeanoBSpline_nonneg (k + 1) hinit u)
    have h2_nn : 0 ≤ (y (Fin.last (k + 2)) - u) * sortedPeanoBSpline (k + 1) u (Fin.tail y) :=
      mul_nonneg (sub_nonneg.mpr hu_right.le) (sortedPeanoBSpline_nonneg (k + 1) htail u)
    refine div_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) ?_)
      (sub_pos.mpr hlt_last)
    rcases hu_left with hlt | heq
    · by_cases hmid : u < y (Fin.castSucc (Fin.last (k + 1)))
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr hlt) (ih hinit hmid (Or.inl hlt))) h2_nn
      · push Not at hmid
        have hpos2 : 0 < sortedPeanoBSpline (k + 1) u (Fin.tail y) := by
          refine ih htail (by simpa [Fin.tail] using hu_right) ?_
          by_cases h1u : y 1 < u
          · exact Or.inl (by simpa [Fin.tail] using h1u)
          · push Not at h1u
            refine Or.inr fun i ↦ le_antisymm ?_ ?_
            · exact (hy (Fin.le_def.mpr (by simp; omega))).trans hmid
            · exact h1u.trans (hy (Fin.le_def.mpr (by
                simp [Nat.mod_eq_of_lt (by omega : 1 < k + 3)])))
        exact add_pos_of_nonneg_of_pos h1_nn (mul_pos (sub_pos.mpr hu_right) hpos2)
    · have hpos2 : 0 < sortedPeanoBSpline (k + 1) u (Fin.tail y) :=
        ih htail (by simpa [Fin.tail] using hu_right)
          (Or.inr fun i ↦ by simpa [Fin.tail, Fin.castSucc_succ] using heq i.succ)
      exact add_pos_of_nonneg_of_pos h1_nn (mul_pos (sub_pos.mpr hu_right) hpos2)

/-- Strict positivity of `peanoBSpline` on the open span `(x 0, x (Fin.last m))`
for monotone knots (`1 ≤ m`). -/
theorem peanoBSpline_pos_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : Monotone x)
    {u : ℝ} (hu : u ∈ Set.Ioo (x 0) (x (Fin.last m))) : 0 < peanoBSpline m u x := by
  rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hx]
  exact sortedPeanoBSpline_pos_aux hm hx hu.2 (Or.inl hu.1)

/-- Upper recurrence bound on monotone knots:
`peanoBSpline (m + 1) u x ≤ m⁻¹ * (peanoBSpline m u (init x) + peanoBSpline m u (tail x))`. -/
theorem peanoBSpline_succ_le_add_of_monotone {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx : Monotone x) (hlt : x 0 < x (Fin.last (m + 1))) (u : ℝ) :
    peanoBSpline (m + 1) u x ≤
      (m : ℝ)⁻¹ * (peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x)) := by
  have hi_nn := peanoBSpline_nonneg m u (Fin.init x)
  have ht_nn := peanoBSpline_nonneg m u (Fin.tail x)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  by_cases hu0 : u < x 0
  · rw [peanoBSpline_eq_zero_of_lt_of_monotone (by omega) hx hu0]
    exact mul_nonneg hm_nn (add_nonneg hi_nn ht_nn)
  · by_cases hu1 : x (Fin.last (m + 1)) ≤ u
    · rw [peanoBSpline_eq_zero_of_le_right_of_monotone (by omega) hx hu1]
      exact mul_nonneg hm_nn (add_nonneg hi_nn ht_nn)
    · push Not at hu0 hu1
      rw [peanoBSpline_succ_recurrence_of_monotone hm hx hlt, div_le_iff₀ (sub_pos.mpr hlt)]
      have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hu1.le (x 0)) hi_nn
      have h2 := mul_le_mul_of_nonneg_right (sub_le_sub_left hu0 (x (Fin.last (m + 1)))) ht_nn
      calc (m : ℝ)⁻¹ * ((u - x 0) * peanoBSpline m u (Fin.init x) +
              (x (Fin.last (m + 1)) - u) * peanoBSpline m u (Fin.tail x))
          ≤ (m : ℝ)⁻¹ * ((x (Fin.last (m + 1)) - x 0) * peanoBSpline m u (Fin.init x) +
              (x (Fin.last (m + 1)) - x 0) * peanoBSpline m u (Fin.tail x)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm_nn
        _ = (m : ℝ)⁻¹ * (peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x)) *
              (x (Fin.last (m + 1)) - x 0) := by ring

/-- Unscaled upper recurrence bound:
`peanoBSpline (m + 1) u x ≤ peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x)`. -/
theorem peanoBSpline_succ_le_add_of_monotone' {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx : Monotone x) (hlt : x 0 < x (Fin.last (m + 1))) (u : ℝ) :
    peanoBSpline (m + 1) u x ≤ peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x) := by
  have hm_le : (m : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hm
  calc peanoBSpline (m + 1) u x
      ≤ (m : ℝ)⁻¹ * (peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x)) :=
        peanoBSpline_succ_le_add_of_monotone hm hx hlt u
    _ ≤ 1 * (peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x)) :=
        mul_le_mul_of_nonneg_right hm_le
          (add_nonneg (peanoBSpline_nonneg m u _) (peanoBSpline_nonneg m u _))
    _ = peanoBSpline m u (Fin.init x) + peanoBSpline m u (Fin.tail x) := one_mul _

private lemma sortedPeanoBSpline_le_inv_sub {m : ℕ} (hm : 1 ≤ m) {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) (hlt : y 0 < y (Fin.last m)) (u : ℝ) :
    sortedPeanoBSpline m u y ≤ (y (Fin.last m) - y 0)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    rw [sortedPeanoBSpline_one]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  | succ k ih =>
    have hinit : Monotone (Fin.init y) := fun _ _ h ↦ hy (Fin.castSucc_le_castSucc_iff.mpr h)
    have htail : Monotone (Fin.tail y) := fun _ _ h ↦ hy (Fin.succ_le_succ_iff.mpr h)
    have hterm_init : (u - y 0) * sortedPeanoBSpline (k + 1) u (Fin.init y) ≤ 1 := by
      by_cases hlt1 : y 0 < (Fin.init y) (Fin.last (k + 1))
      · by_cases hu1 : (Fin.init y) (Fin.last (k + 1)) ≤ u
        · rw [sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) hinit hu1, mul_zero]
          norm_num
        · push Not at hu1
          by_cases hu0 : u < y 0
          · rw [sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) hinit hu0, mul_zero]; norm_num
          · push Not at hu0
            calc (u - y 0) * sortedPeanoBSpline (k + 1) u (Fin.init y)
                ≤ ((Fin.init y) (Fin.last (k + 1)) - y 0) *
                    ((Fin.init y) (Fin.last (k + 1)) - y 0)⁻¹ :=
                  mul_le_mul (sub_le_sub_right hu1.le (y 0)) (ih hinit hlt1)
                    (sortedPeanoBSpline_nonneg (k + 1) hinit u) (sub_nonneg.mpr hlt1.le)
              _ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hlt1.ne')
      · have heq1 : (Fin.init y) (Fin.last (k + 1)) = y 0 :=
          le_antisymm (not_lt.mp hlt1) (hinit (Fin.zero_le _))
        by_cases hu0 : u < y 0
        · rw [sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) hinit hu0, mul_zero]; norm_num
        · rw [sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) hinit
            (heq1.trans_le (not_lt.mp hu0)), mul_zero]; norm_num
    have hterm_tail :
        (y (Fin.last (k + 2)) - u) * sortedPeanoBSpline (k + 1) u (Fin.tail y) ≤ 1 := by
      by_cases hlt2 : (Fin.tail y) 0 < (Fin.tail y) (Fin.last (k + 1))
      · by_cases hu0 : u < (Fin.tail y) 0
        · rw [sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) htail hu0, mul_zero]; norm_num
        · push Not at hu0
          by_cases hu1 : (Fin.tail y) (Fin.last (k + 1)) ≤ u
          · rw [sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) htail hu1, mul_zero]
            norm_num
          · push Not at hu1
            calc (y (Fin.last (k + 2)) - u) * sortedPeanoBSpline (k + 1) u (Fin.tail y)
                ≤ ((Fin.tail y) (Fin.last (k + 1)) - (Fin.tail y) 0) *
                    ((Fin.tail y) (Fin.last (k + 1)) - (Fin.tail y) 0)⁻¹ :=
                  mul_le_mul (sub_le_sub_left hu0 _) (ih htail hlt2)
                    (sortedPeanoBSpline_nonneg (k + 1) htail u) (sub_nonneg.mpr hlt2.le)
              _ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hlt2.ne')
      · have heq2 : (Fin.tail y) (Fin.last (k + 1)) = (Fin.tail y) 0 :=
          le_antisymm (not_lt.mp hlt2) (htail (Fin.zero_le _))
        by_cases hu0 : u < (Fin.tail y) 0
        · rw [sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) htail hu0, mul_zero]; norm_num
        · rw [sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) htail
            (heq2.trans_le (not_lt.mp hu0)), mul_zero]; norm_num
    rw [sortedPeanoBSpline_succ_succ]; simp only [hlt.ne', ↓reduceIte, div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) ?_
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, inv_one, one_mul]
      by_cases hu1 : u < y 1
      · rw [sortedPeanoBSpline_eq_zero_of_lt le_rfl htail (by simpa [Fin.tail] using hu1),
          mul_zero, add_zero]; exact hterm_init
      · rw [sortedPeanoBSpline_eq_zero_of_le_right le_rfl hinit
          (by simpa [Fin.init] using not_lt.mp hu1), mul_zero, zero_add]; exact hterm_tail
    | succ k' =>
      have hinv2 : ((k' + 2 : ℕ) : ℝ)⁻¹ * 2 ≤ 1 := by
        rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_one]
        exact_mod_cast (by omega : 2 ≤ k' + 2)
      calc ((k' + 2 : ℕ) : ℝ)⁻¹ *
            ((u - y 0) * sortedPeanoBSpline (k' + 2) u (Fin.init y) +
              (y (Fin.last (k' + 3)) - u) * sortedPeanoBSpline (k' + 2) u (Fin.tail y))
          ≤ ((k' + 2 : ℕ) : ℝ)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ 1 := hinv2

/-- Uniform $L^\infty$ upper bound on `peanoBSpline`: for `1 ≤ m` and monotone knots
with `x 0 < x (Fin.last m)`, `peanoBSpline m u x ≤ (x (Fin.last m) - x 0)⁻¹`. -/
theorem peanoBSpline_le_inv_sub_of_monotone {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) (hlt : x 0 < x (Fin.last m)) (u : ℝ) :
    peanoBSpline m u x ≤ (x (Fin.last m) - x 0)⁻¹ := by
  rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hx]
  exact sortedPeanoBSpline_le_inv_sub hm hx hlt u

/-- Continuity of `u ↦ peanoBSpline m u x` for `2 ≤ m` and pairwise distinct knots `x`. -/
theorem continuous_peanoBSpline_left {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : Function.Injective x) : Continuous (fun u ↦ peanoBSpline m u x) := by
  simp_rw [peanoBSpline_eq_dividedDiff_truncatedPower (by omega) hx, Lagrange.dividedDiff_apply]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_truncatedPower_left (by omega) (x i)).mul continuous_const

private lemma continuous_sortTuple (n : ℕ) :
    Continuous (fun x : Fin n → ℝ ↦ x ∘ Tuple.sort x) := by
  rw [continuous_iff_isClosed]
  intro C hC
  let S : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦ {x | Monotone (x ∘ σ)}
  have hS_closed : ∀ σ : Equiv.Perm (Fin n), IsClosed (S σ) := fun σ ↦ by
    rw [show S σ = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
        {x : Fin n → ℝ | x (σ i) ≤ x (σ j)} by ext x; simp [S, Monotone]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply (σ i)) (continuous_apply (σ j))
  have hpre : (fun x : Fin n → ℝ ↦ x ∘ Tuple.sort x) ⁻¹' C =
      ⋃ σ : Equiv.Perm (Fin n), (S σ ∩ (fun x : Fin n → ℝ ↦ x ∘ σ) ⁻¹' C) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hxC ↦ ⟨Tuple.sort x, Tuple.monotone_sort x, hxC⟩,
      fun ⟨σ, hσ, hxC⟩ ↦ (Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ) ▸ hxC⟩
  rw [hpre]
  exact isClosed_iUnion_of_finite fun σ ↦
    (hS_closed σ).inter (hC.preimage (continuous_pi fun i ↦ continuous_apply (σ i)))

private lemma measurable_sortedPeanoBSpline (m : ℕ) :
    Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ sortedPeanoBSpline m p.1 p.2) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    cases m with
    | zero =>
      change Measurable (fun p : ℝ × (Fin 2 → ℝ) ↦
        if p.2 0 ≤ p.1 ∧ p.1 < p.2 1 then (p.2 1 - p.2 0)⁻¹ else 0)
      have h0 : Measurable (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have h1 : Measurable (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
        (measurable_pi_apply 1).comp measurable_snd
      exact Measurable.ite
        ((measurableSet_le h0 measurable_fst).inter (measurableSet_lt measurable_fst h1))
        (h1.sub h0).inv measurable_const
    | succ k =>
      change Measurable (fun p : ℝ × (Fin (k + 3) → ℝ) ↦
        if p.2 (Fin.last (k + 2)) = p.2 0 then 0
        else ((k + 1 : ℕ) : ℝ)⁻¹ *
          ((p.1 - p.2 0) * sortedPeanoBSpline (k + 1) p.1 (Fin.init p.2) +
            (p.2 (Fin.last (k + 2)) - p.1) * sortedPeanoBSpline (k + 1) p.1 (Fin.tail p.2)) /
          (p.2 (Fin.last (k + 2)) - p.2 0))
      have h0 : Measurable (fun p : ℝ × (Fin (k + 3) → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have hlast : Measurable (fun p : ℝ × (Fin (k + 3) → ℝ) ↦ p.2 (Fin.last (k + 2))) :=
        (measurable_pi_apply (Fin.last (k + 2))).comp measurable_snd
      have hinit : Measurable (fun p : ℝ × (Fin (k + 3) → ℝ) ↦ (p.1, Fin.init p.2)) :=
        measurable_fst.prodMk
          ((continuous_pi (f := fun (v : Fin (k + 3) → ℝ) (i : Fin (k + 2)) ↦ v i.castSucc)
            fun i ↦ continuous_apply i.castSucc).measurable.comp measurable_snd)
      have htail : Measurable (fun p : ℝ × (Fin (k + 3) → ℝ) ↦ (p.1, Fin.tail p.2)) :=
        measurable_fst.prodMk
          ((continuous_pi (f := fun (v : Fin (k + 3) → ℝ) (i : Fin (k + 2)) ↦ v i.succ)
            fun i ↦ continuous_apply i.succ).measurable.comp measurable_snd)
      exact Measurable.ite (measurableSet_eq_fun hlast h0) measurable_const
        ((measurable_const.mul
          (((measurable_fst.sub h0).mul (ih.comp hinit)).add
            ((hlast.sub measurable_fst).mul (ih.comp htail)))).div (hlast.sub h0))

/-- Joint Borel measurability of `(u, x) ↦ peanoBSpline m u x`. -/
theorem measurable_peanoBSpline (m : ℕ) :
    Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ peanoBSpline m p.1 p.2) :=
  (measurable_sortedPeanoBSpline m).comp
    (measurable_fst.prodMk ((continuous_sortTuple (m + 1)).measurable.comp measurable_snd))

/-- Lebesgue integrability of `u ↦ peanoBSpline m u x` on `ℝ` for every `m` and `x`. -/
theorem integrable_peanoBSpline (m : ℕ) (x : Fin (m + 1) → ℝ) :
    Integrable (fun u ↦ peanoBSpline m u x) volume := by
  cases m with
  | zero => simp [peanoBSpline_apply]
  | succ k =>
    let y : Fin (k + 2) → ℝ := x ∘ Tuple.sort x
    have hy_mono : Monotone y := Tuple.monotone_sort x
    by_cases heq : y 0 = y (Fin.last (k + 1))
    · have hzero : (fun u ↦ peanoBSpline (k + 1) u x) = fun _ ↦ (0 : ℝ) := by
        ext u; rw [peanoBSpline_apply]
        by_cases hu : u < y 0
        · exact sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) hy_mono hu
        · exact sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) hy_mono
            (heq.symm.trans_le (not_lt.mp hu))
      rw [hzero]; exact integrable_zero ℝ ℝ volume
    · have hlt : y 0 < y (Fin.last (k + 1)) := lt_of_le_of_ne (hy_mono (Fin.zero_le _)) heq
      have hdom : Integrable ((Set.Icc (y 0) (y (Fin.last (k + 1)))).indicator
          (fun _ ↦ (y (Fin.last (k + 1)) - y 0)⁻¹)) volume :=
        (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      refine hdom.mono' (((measurable_peanoBSpline (k + 1)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (peanoBSpline_nonneg (k + 1) u x)]
      by_cases hu : u ∈ Set.Icc (y 0) (y (Fin.last (k + 1)))
      · rw [Set.indicator_of_mem hu, peanoBSpline_apply]
        exact sortedPeanoBSpline_le_inv_sub (Nat.succ_pos k) hy_mono hlt u
      · rw [Set.indicator_of_notMem hu, peanoBSpline_apply]
        by_cases h1 : u < y 0
        · exact (sortedPeanoBSpline_eq_zero_of_lt (Nat.succ_pos k) hy_mono h1).le
        · have h2 : y (Fin.last (k + 1)) ≤ u := by
            by_contra h; exact hu ⟨not_lt.mp h1, (not_le.mp h).le⟩
          exact (sortedPeanoBSpline_eq_zero_of_le_right (Nat.succ_pos k) hy_mono h2).le

end SupportPositivityAndRegularity

section PeanoKernelRepresentation

/-- Derivative of `u ↦ peanoBSpline (m + 1) u x` away from the knot set `Set.range x` for
`1 ≤ m` and pairwise distinct knots `x`. -/
theorem hasDerivAt_peanoBSpline_succ_of_notMem_range {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx : Function.Injective x) {u : ℝ} (hu : u ∉ Set.range x) :
    HasDerivAt (fun s ↦ peanoBSpline (m + 1) s x)
      ((peanoBSpline m u (Fin.init x) - peanoBSpline m u (Fin.tail x)) /
        (x (Fin.last (m + 1)) - x 0)) u := by
  have hfun : (fun s ↦ peanoBSpline (m + 1) s x) =
      fun s ↦ ∑ i : Fin (m + 2),
        truncatedPower m s (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := funext fun s ↦ by
    rw [peanoBSpline_eq_dividedDiff_truncatedPower (by omega) hx, Nat.add_sub_cancel,
      Lagrange.dividedDiff_apply]
  rw [hfun]
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin (m + 2),
        truncatedPower m s (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹)
      (∑ i : Fin (m + 2),
        (-truncatedPower (m - 1) u (x i)) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) u := by
    simpa only [Finset.sum_fn] using HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_truncatedPower_left hm (fun h ↦ hu ⟨i, h.symm⟩)).mul_const _
  refine hsum.congr_deriv ?_
  have hneg : (∑ i : Fin (m + 2),
      (-truncatedPower (m - 1) u (x i)) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
      -Lagrange.dividedDiff x (truncatedPower (m - 1) u) := by
    rw [Lagrange.dividedDiff_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg,
    peanoBSpline_eq_dividedDiff_truncatedPower (x := Fin.init x) hm
      (hx.comp (Fin.castSucc_injective _)),
    peanoBSpline_eq_dividedDiff_truncatedPower (x := Fin.tail x) hm
      (hx.comp (Fin.succ_injective _))]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr (hx.ne Fin.last_pos.ne'))
    (by linear_combination -Lagrange.sub_mul_dividedDiff_tail_init hx (truncatedPower (m - 1) u))

/-- For `1 ≤ m` and all knots in `[a, b]`, integrating `peanoBSpline m u x • g u` over `ℝ` equals
its interval integral over `a..b`. -/
theorem integral_peanoBSpline_smul_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a ≤ b) {x : Fin (m + 1) → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (g : ℝ → F) :
    ∫ u : ℝ, peanoBSpline m u x • g u = ∫ u in a..b, peanoBSpline m u x • g u := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ico_ae_eq_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
    have hor : u < a ∨ b ≤ u := by by_contra h; push Not at h; exact hu ⟨h.1, h.2⟩
    rw [peanoBSpline_eq_zero_of_notMem_Icc hm hx hor, zero_smul]).symm

private lemma hasDerivWithinAt_intervalIntegral_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} {g : ℝ → F}
    (hg : ContinuousOn g (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ u in a..s, g u) (g t) (Set.Icc a b) t := by
  have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma intervalIntegrable_peanoBSpline_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {a b : ℝ} (hab : a ≤ b) (x : Fin (m + 1) → ℝ) {g : ℝ → F}
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun u ↦ peanoBSpline m u x • g u) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  refine ((integrable_peanoBSpline m x).integrableOn.mul_const (max M 0)).mono'
    ((((measurable_peanoBSpline m).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict).smul
      (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [norm_smul, Real.norm_of_nonneg (peanoBSpline_nonneg m u x)]
  exact mul_le_mul_of_nonneg_left ((hM ⟨u, hu, rfl⟩).trans (le_max_left M 0))
    (peanoBSpline_nonneg m u x)

private lemma simplexAverage_eq_intervalIntegral_peanoBSpline_of_strictMono {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) {g : ℝ → F}
    (hg : ContinuousOn g (Set.Icc (x 0) (x (Fin.last m)))) :
    Lagrange.simplexAverage g x =
      ∫ u in x 0..x (Fin.last m), peanoBSpline m u x • g u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k generalizing g with
  | zero =>
    have h01 : x 0 < x 1 := hx (by decide)
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast] at hg ⊢
    let G : ℝ → F := fun t ↦ ∫ s in x 0..t, g s
    have hx_mem : ∀ i : Fin 2, x i ∈ Set.Icc (x 0) (x 1) := fun i ↦
      ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩
    have hconv_sub : convexHull ℝ (Set.range x) ⊆ Set.Icc (x 0) (x 1) :=
      (convex_Icc _ _).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx_mem)
    have hrec := Lagrange.sub_smul_simplexAverage_deriv_tail_init (m := 0) (h := G) (h' := g)
      (convex_Icc (x 0) (x 1)) hx_mem
      (fun _ ht ↦ hasDerivWithinAt_intervalIntegral_Icc hg (hconv_sub ht)) (hg.mono hconv_sub)
    rw [hlast, Lagrange.simplexAverage_zero, Lagrange.simplexAverage_zero] at hrec
    have hG0 : G (Fin.init x 0) = 0 := by simp [G, Fin.init]
    have hG1 : G (Fin.tail x 0) = ∫ u in x 0..x 1, g u := rfl
    rw [hG0, hG1, sub_zero] at hrec
    have hpeano : ∫ u in x 0..x 1, peanoBSpline 1 u x • g u =
        (x 1 - x 0)⁻¹ • ∫ u in x 0..x 1, g u := by
      rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le h01.le,
        intervalIntegral.integral_of_le h01.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [peanoBSpline_one_of_lt h01]; simp [hu.1.le, hu.2]
    rw [hpeano, ← hrec, inv_smul_smul₀ (sub_ne_zero.mpr h01.ne')]
  | succ k ih =>
    have hlt : x 0 < x (Fin.last (k + 2)) := hx Fin.last_pos
    have hinit_sm : StrictMono (Fin.init x) := fun _ _ h ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr h)
    have htail_sm : StrictMono (Fin.tail x) := fun _ _ h ↦ hx (Fin.succ_lt_succ_iff.mpr h)
    let G : ℝ → F := fun t ↦ ∫ s in x 0..t, g s
    have hG_cont : ContinuousOn G (Set.Icc (x 0) (x (Fin.last (k + 2)))) :=
      fun _ ht ↦ (hasDerivWithinAt_intervalIntegral_Icc hg ht).continuousWithinAt
    have hx_mem : ∀ i : Fin (k + 3), x i ∈ Set.Icc (x 0) (x (Fin.last (k + 2))) := fun i ↦
      ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩
    have hconv_sub : convexHull ℝ (Set.range x) ⊆ Set.Icc (x 0) (x (Fin.last (k + 2))) :=
      (convex_Icc _ _).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx_mem)
    have hrec := Lagrange.sub_smul_simplexAverage_deriv_tail_init (m := k + 1) (h := G) (h' := g)
      (convex_Icc (x 0) (x (Fin.last (k + 2)))) hx_mem
      (fun _ ht ↦ hasDerivWithinAt_intervalIntegral_Icc hg (hconv_sub ht)) (hg.mono hconv_sub)
    have hih_init : Lagrange.simplexAverage G (Fin.init x) =
        ∫ u in x 0..x (Fin.last (k + 2)), peanoBSpline (k + 1) u (Fin.init x) • G u := by
      rw [ih hinit_sm (hG_cont.mono (Set.Icc_subset_Icc le_rfl (hx.monotone (Fin.le_last _)))),
        ← integral_peanoBSpline_smul_eq_intervalIntegral (x := Fin.init x) (Nat.succ_pos k)
          (hinit_sm.monotone (Fin.zero_le _))
          (fun i ↦ ⟨hinit_sm.monotone (Fin.zero_le i), hinit_sm.monotone (Fin.le_last i)⟩),
        integral_peanoBSpline_smul_eq_intervalIntegral (x := Fin.init x) (Nat.succ_pos k) hlt.le
          (fun i ↦ hx_mem i.castSucc)]
    have hih_tail : Lagrange.simplexAverage G (Fin.tail x) =
        ∫ u in x 0..x (Fin.last (k + 2)), peanoBSpline (k + 1) u (Fin.tail x) • G u := by
      rw [ih htail_sm (hG_cont.mono (Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) le_rfl)),
        ← integral_peanoBSpline_smul_eq_intervalIntegral (x := Fin.tail x) (Nat.succ_pos k)
          (htail_sm.monotone (Fin.zero_le _))
          (fun i ↦ ⟨htail_sm.monotone (Fin.zero_le i), htail_sm.monotone (Fin.le_last i)⟩),
        integral_peanoBSpline_smul_eq_intervalIntegral (x := Fin.tail x) (Nat.succ_pos k) hlt.le
          (fun i ↦ hx_mem i.succ)]
    let M' : ℝ → ℝ := fun u ↦
      (peanoBSpline (k + 1) u (Fin.init x) - peanoBSpline (k + 1) u (Fin.tail x)) /
        (x (Fin.last (k + 2)) - x 0)
    have hM'_eq : (fun u ↦ M' u • G u) = fun u ↦
        (x (Fin.last (k + 2)) - x 0)⁻¹ •
          (peanoBSpline (k + 1) u (Fin.init x) • G u -
            peanoBSpline (k + 1) u (Fin.tail x) • G u) := by
      ext u; dsimp only [M']; rw [div_eq_inv_mul, mul_smul, sub_smul]
    have hM_cont := continuous_peanoBSpline_left (m := k + 2) (by omega) hx.injective
    have hint_Mg : ∀ j : Fin (k + 2),
        IntervalIntegrable (fun u ↦ peanoBSpline (k + 2) u x • g u) volume
          (x j.castSucc) (x j.succ) := fun j ↦
      intervalIntegrable_peanoBSpline_smul (hx Fin.castSucc_lt_succ).le x
        (hg.mono (Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))))
    have hint_M'G : ∀ j : Fin (k + 2),
        IntervalIntegrable (fun u ↦ M' u • G u) volume (x j.castSucc) (x j.succ) := fun j ↦ by
      have hsubj : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc (x 0) (x (Fin.last (k + 2))) :=
        Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
      rw [hM'_eq]
      exact ((intervalIntegrable_peanoBSpline_smul (hx Fin.castSucc_lt_succ).le (Fin.init x)
        (hG_cont.mono hsubj)).sub
        (intervalIntegrable_peanoBSpline_smul (hx Fin.castSucc_lt_succ).le (Fin.tail x)
          (hG_cont.mono hsubj))).smul _
    have hpiece : ∀ j : Fin (k + 2),
        ∫ u in x j.castSucc..x j.succ, (peanoBSpline (k + 2) u x • g u + M' u • G u) =
          peanoBSpline (k + 2) (x j.succ) x • G (x j.succ) -
            peanoBSpline (k + 2) (x j.castSucc) x • G (x j.castSucc) := fun j ↦ by
      have hsubj : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc (x 0) (x (Fin.last (k + 2))) :=
        Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hx Fin.castSucc_lt_succ).le
        (hM_cont.continuousOn.smul (hG_cont.mono hsubj)) (fun u hu ↦ ?_)
        ((hint_Mg j).add (hint_M'G j))
      have hu_nr : u ∉ Set.range x := by
        rintro ⟨i, rfl⟩
        rcases lt_or_ge i j.succ with hi | hi
        · exact not_le.mpr hu.1 (hx.monotone (Fin.le_castSucc_iff.mpr hi))
        · exact not_le.mpr hu.2 (hx.monotone hi)
      have hu_Ioo : u ∈ Set.Ioo (x 0) (x (Fin.last (k + 2))) :=
        ⟨lt_of_le_of_lt (hx.monotone (Fin.zero_le _)) hu.1,
          lt_of_lt_of_le hu.2 (hx.monotone (Fin.le_last _))⟩
      exact (hasDerivAt_peanoBSpline_succ_of_notMem_range (Nat.succ_pos k) hx.injective hu_nr).smul
        ((hasDerivWithinAt_intervalIntegral_Icc hg (Set.Ioo_subset_Icc_self hu_Ioo)).hasDerivAt
          (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2))
    let idx : ℕ → Fin (k + 3) := fun i ↦ ⟨min i (k + 2), by omega⟩
    have hidx0 : idx 0 = 0 := Fin.ext (by simp [idx])
    have hidxl : idx (k + 2) = Fin.last (k + 2) := Fin.ext (by simp [idx])
    have hidx_cs : ∀ j : Fin (k + 2), idx j.1 = j.castSucc := fun j ↦
      Fin.ext (by dsimp [idx]; omega)
    have hidx_s : ∀ j : Fin (k + 2), idx (j.1 + 1) = j.succ := fun j ↦
      Fin.ext (by dsimp [idx]; omega)
    have hsum_int :
        ∑ j : Fin (k + 2),
          ∫ u in x j.castSucc..x j.succ, (peanoBSpline (k + 2) u x • g u + M' u • G u) =
        ∫ u in x 0..x (Fin.last (k + 2)), (peanoBSpline (k + 2) u x • g u + M' u • G u) := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := k + 2)
        (a := fun i ↦ x (idx i)) (f := fun u ↦ peanoBSpline (k + 2) u x • g u + M' u • G u)
        fun i hi ↦ by
          rw [hidx_cs ⟨i, hi⟩, hidx_s ⟨i, hi⟩]; exact (hint_Mg ⟨i, hi⟩).add (hint_M'G ⟨i, hi⟩)
      rw [hidx0, hidxl] at hadj
      rw [← hadj, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hidx_cs j, hidx_s j]
    have htelescope :
        ∑ j : Fin (k + 2),
          (peanoBSpline (k + 2) (x j.succ) x • G (x j.succ) -
            peanoBSpline (k + 2) (x j.castSucc) x • G (x j.castSucc)) = 0 := by
      let H : ℕ → F := fun i ↦ peanoBSpline (k + 2) (x (idx i)) x • G (x (idx i))
      have hsum_eq :
          ∑ j : Fin (k + 2),
            (peanoBSpline (k + 2) (x j.succ) x • G (x j.succ) -
              peanoBSpline (k + 2) (x j.castSucc) x • G (x j.castSucc)) =
          ∑ i ∈ Finset.range (k + 2), (H (i + 1) - H i) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [H, hidx_cs j, hidx_s j]
      rw [hsum_eq, Finset.sum_range_sub]
      simp only [H, hidx0, hidxl,
        peanoBSpline_eq_zero_of_le_left_of_strictMono (by omega) hx le_rfl,
        peanoBSpline_eq_zero_of_le_right_of_monotone (by omega) hx.monotone le_rfl,
        zero_smul, sub_zero]
    have hibp :
        ∫ u in x 0..x (Fin.last (k + 2)), (peanoBSpline (k + 2) u x • g u + M' u • G u) = 0 := by
      rw [← hsum_int, Finset.sum_congr rfl fun j _ ↦ hpiece j, htelescope]
    have hint_init := intervalIntegrable_peanoBSpline_smul hlt.le (Fin.init x) hG_cont
    have hint_tail := intervalIntegrable_peanoBSpline_smul hlt.le (Fin.tail x) hG_cont
    have hint_M'G_all : IntervalIntegrable (fun u ↦ M' u • G u)
        volume (x 0) (x (Fin.last (k + 2))) := by
      rw [hM'_eq]; exact (hint_init.sub hint_tail).smul _
    rw [intervalIntegral.integral_add (intervalIntegrable_peanoBSpline_smul hlt.le x hg)
      hint_M'G_all] at hibp
    have hM'G_eval : ∫ u in x 0..x (Fin.last (k + 2)), M' u • G u =
        (x (Fin.last (k + 2)) - x 0)⁻¹ •
          (Lagrange.simplexAverage G (Fin.init x) - Lagrange.simplexAverage G (Fin.tail x)) := by
      rw [hM'_eq, intervalIntegral.integral_smul, intervalIntegral.integral_sub hint_init hint_tail,
        hih_init, hih_tail]
    rw [eq_neg_of_add_eq_zero_left hibp, hM'G_eval, ← smul_neg, neg_sub, ← hrec,
      inv_smul_smul₀ (sub_ne_zero.mpr hlt.ne')]

private lemma tendsto_sortedPeanoBSpline_of_notMem_range {m : ℕ} (hm : 1 ≤ m)
    {y : ℕ → Fin (m + 1) → ℝ} {x : Fin (m + 1) → ℝ}
    (hy_mono : ∀ n, Monotone (y n)) (hx_mono : Monotone x)
    (htend : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (x i))) {u : ℝ} (hu : u ∉ Set.range x) :
    Tendsto (fun n ↦ sortedPeanoBSpline m u (y n)) atTop (𝓝 (sortedPeanoBSpline m u x)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    rcases lt_or_gt_of_ne (fun h ↦ hu ⟨0, h.symm⟩) with hlt0 | hgt0
    · rw [sortedPeanoBSpline_eq_zero_of_lt le_rfl hx_mono hlt0]
      exact tendsto_const_nhds.congr' (((htend 0).eventually (Ioi_mem_nhds hlt0)).mono
        fun n hn ↦ (sortedPeanoBSpline_eq_zero_of_lt le_rfl (hy_mono n) hn).symm)
    · rcases lt_or_gt_of_ne (fun h ↦ hu ⟨1, h.symm⟩) with hlt1 | hgt1
      · rw [sortedPeanoBSpline_one]; simp only [hgt0.le, hlt1, and_self, ↓reduceIte]
        have hev : ∀ᶠ n in atTop, sortedPeanoBSpline 1 u (y n) = (y n 1 - y n 0)⁻¹ := by
          filter_upwards [(htend 0).eventually (Iio_mem_nhds hgt0),
            (htend 1).eventually (Ioi_mem_nhds hlt1)] with n h0 h1
          rw [sortedPeanoBSpline_one]; simp [h0.le, h1]
        exact (((htend 1).sub (htend 0)).inv₀ (sub_ne_zero.mpr (hgt0.trans hlt1).ne')).congr'
          (hev.mono fun _ h ↦ h.symm)
      · rw [sortedPeanoBSpline_eq_zero_of_le_right le_rfl hx_mono hgt1.le]
        exact tendsto_const_nhds.congr' (((htend 1).eventually (Iio_mem_nhds hgt1)).mono
          fun n hn ↦ (sortedPeanoBSpline_eq_zero_of_le_right le_rfl (hy_mono n) hn.le).symm)
  | succ k ih =>
    by_cases heq : x (Fin.last (k + 2)) = x 0
    · rw [sortedPeanoBSpline_succ_succ]; simp only [heq, ↓reduceIte]
      rcases lt_or_gt_of_ne (fun h ↦ hu ⟨0, h.symm⟩) with hlt0 | hgt0
      · exact tendsto_const_nhds.congr' (((htend 0).eventually (Ioi_mem_nhds hlt0)).mono
          fun n hn ↦ (sortedPeanoBSpline_eq_zero_of_lt (by omega) (hy_mono n) hn).symm)
      · exact tendsto_const_nhds.congr'
          (((htend (Fin.last (k + 2))).eventually (Iio_mem_nhds (heq.symm ▸ hgt0))).mono
            fun n hn ↦ (sortedPeanoBSpline_eq_zero_of_le_right (by omega) (hy_mono n) hn.le).symm)
    · have hlt : x 0 < x (Fin.last (k + 2)) :=
        lt_of_le_of_ne (hx_mono (Fin.zero_le _)) (Ne.symm heq)
      have hinit_tend := ih (fun n _ _ h ↦ hy_mono n (Fin.castSucc_le_castSucc_iff.mpr h))
        (fun _ _ h ↦ hx_mono (Fin.castSucc_le_castSucc_iff.mpr h))
        (fun i ↦ htend i.castSucc) (fun ⟨i, hi⟩ ↦ hu ⟨i.castSucc, hi⟩)
      have htail_tend := ih (fun n _ _ h ↦ hy_mono n (Fin.succ_le_succ_iff.mpr h))
        (fun _ _ h ↦ hx_mono (Fin.succ_le_succ_iff.mpr h))
        (fun i ↦ htend i.succ) (fun ⟨i, hi⟩ ↦ hu ⟨i.succ, hi⟩)
      rw [sortedPeanoBSpline_succ_succ]; simp only [heq, ↓reduceIte]
      have hmain := ((tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ)⁻¹)).mul
        ((((tendsto_const_nhds (x := u)).sub (htend 0)).mul hinit_tend).add
          (((htend (Fin.last (k + 2))).sub (tendsto_const_nhds (x := u))).mul htail_tend))).div
        ((htend (Fin.last (k + 2))).sub (htend 0)) (sub_ne_zero.mpr hlt.ne')
      refine hmain.congr' ?_
      filter_upwards [((htend (Fin.last (k + 2))).sub (htend 0)).eventually
        (Ioi_mem_nhds (sub_pos.mpr hlt))] with n hn
      rw [sortedPeanoBSpline_succ_succ]; simp only [(sub_pos.mp hn).ne', ↓reduceIte]; rfl

private lemma simplexAverage_eq_intervalIntegral_peanoBSpline_of_monotone {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : Monotone x) (hlt : x 0 < x (Fin.last m)) {g : ℝ → F}
    (hg : ContinuousOn g (Set.Icc (x 0) (x (Fin.last m)))) :
    Lagrange.simplexAverage g x = ∫ u in x 0..x (Fin.last m), peanoBSpline m u x • g u := by
  let a₀ : ℝ := x 0
  let b₀ : ℝ := x (Fin.last m)
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let y : ℕ → Fin (m + 1) → ℝ := fun n i ↦
    (1 - ε n) * x i + ε n * (a₀ + (i.1 : ℝ) / (m : ℝ) * (b₀ - a₀))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_lt : ∀ n, ε n < 1 := fun n ↦ by dsimp [ε]; rw [inv_lt_one₀ (by positivity)]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy0 : ∀ n, y n 0 = a₀ := fun n ↦ by
    simp only [y, Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, add_zero, a₀]; ring
  have hylast : ∀ n, y n (Fin.last m) = b₀ := fun n ↦ by
    simp only [y, Fin.val_last, div_self hm_pos.ne', one_mul, b₀, a₀]; ring
  have hy_sm : ∀ n, StrictMono (y n) := fun n i j hij ↦ by
    dsimp only [y]
    have h1 : (1 - ε n) * x i ≤ (1 - ε n) * x j :=
      mul_le_mul_of_nonneg_left (hx hij.le) (sub_nonneg.mpr (hε_lt n).le)
    have h2 : (i.1 : ℝ) / (m : ℝ) * (b₀ - a₀) < (j.1 : ℝ) / (m : ℝ) * (b₀ - a₀) :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm_pos)
        (sub_pos.mpr hlt)
    have h3 : ε n * (a₀ + (i.1 : ℝ) / (m : ℝ) * (b₀ - a₀)) <
        ε n * (a₀ + (j.1 : ℝ) / (m : ℝ) * (b₀ - a₀)) :=
      mul_lt_mul_of_pos_left (by linarith) (hε_pos n)
    linarith
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hy_tend : ∀ i : Fin (m + 1), Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)) := fun i ↦ by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_tend).mul
        (tendsto_const_nhds (x := x i))).add
      (hε_tend.mul (tendsto_const_nhds (x := a₀ + (i.1 : ℝ) / (m : ℝ) * (b₀ - a₀))))
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using h
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  let M₀ : ℝ := max M 0
  have hM_bound : ∀ t ∈ Set.Icc a₀ b₀, ‖g t‖ ≤ M₀ := fun t ht ↦
    (hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)
  have hyn_sub : ∀ n, convexHull ℝ (Set.range (y n)) ⊆ Set.Icc a₀ b₀ := fun n ↦
    (convex_Icc a₀ b₀).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr fun i ↦
      ⟨hy0 n ▸ (hy_sm n).monotone (Fin.zero_le i), hylast n ▸ (hy_sm n).monotone (Fin.le_last i)⟩)
  have hlhs_tend : Tendsto (fun n ↦ Lagrange.simplexAverage g (y n)) atTop
      (𝓝 (Lagrange.simplexAverage g x)) := by
    simp_rw [Lagrange.simplexAverage_apply]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M₀)
      (fun n ↦ (Lagrange.integrableOn_comp_simplexBarycenter
        (hg.mono (hyn_sub n))).aestronglyMeasurable)
      (integrableOn_const (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne)
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem (TauCeti.isClosed_fullSimplex m).measurableSet] with v hv
      exact hM_bound _ (hyn_sub n (Lagrange.simplexBarycenter_mem_convexHull (y n) hv))
    · filter_upwards [ae_restrict_mem (TauCeti.isClosed_fullSimplex m).measurableSet] with v hv
      have hmem : Lagrange.simplexBarycenter x v ∈ Set.Icc a₀ b₀ :=
        ((convex_Icc a₀ b₀).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr fun i ↦
          ⟨hx (Fin.zero_le i), hx (Fin.le_last i)⟩))
          (Lagrange.simplexBarycenter_mem_convexHull x hv)
      have hbary_tend : Tendsto (fun n ↦ Lagrange.simplexBarycenter (y n) v) atTop
          (𝓝 (Lagrange.simplexBarycenter x v)) := by
        simp_rw [Lagrange.simplexBarycenter_apply, smul_eq_mul]
        exact (tendsto_const_nhds.mul (hy_tend 0)).add
          (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hy_tend i.succ))
      exact (hg _ hmem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbary_tend
          (Filter.Eventually.of_forall fun n ↦
            hyn_sub n (Lagrange.simplexBarycenter_mem_convexHull (y n) hv)))
  have hrhs_tend : Tendsto (fun n ↦ ∫ u in a₀..b₀, peanoBSpline m u (y n) • g u) atTop
      (𝓝 (∫ u in a₀..b₀, peanoBSpline m u x • g u)) := by
    have hlt' : a₀ < b₀ := hlt
    simp_rw [intervalIntegral.integral_of_le hlt'.le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (b₀ - a₀)⁻¹ * M₀)
      (fun n ↦ ((intervalIntegrable_peanoBSpline_smul hlt'.le (y n) hg).1).aestronglyMeasurable)
      (integrableOn_const measure_Ioc_lt_top.ne) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul, Real.norm_of_nonneg (peanoBSpline_nonneg m u (y n))]
      have h1 : peanoBSpline m u (y n) ≤ (b₀ - a₀)⁻¹ := by
        simpa only [hy0 n, hylast n] using
          peanoBSpline_le_inv_sub_of_monotone hm (hy_sm n).monotone
            (by rw [hy0 n, hylast n]; exact hlt) u
      exact mul_le_mul h1 (hM_bound u (Set.Ioc_subset_Icc_self hu)) (norm_nonneg _)
        (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
    · have hae : ∀ᵐ u ∂volume, u ∉ Set.range x := by
        rw [ae_iff, show {u : ℝ | ¬u ∉ Set.range x} = Set.range x by ext; simp]
        exact (Set.finite_range x).measure_zero volume
      filter_upwards [ae_restrict_of_ae hae] with u hu
      have ht : Tendsto (fun n ↦ peanoBSpline m u (y n)) atTop (𝓝 (peanoBSpline m u x)) := by
        simp_rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone (hy_sm _).monotone,
          peanoBSpline_eq_sortedPeanoBSpline_of_monotone hx]
        exact tendsto_sortedPeanoBSpline_of_notMem_range hm (fun n ↦ (hy_sm n).monotone) hx
          hy_tend hu
      exact ht.smul_const (g u)
  have heq : ∀ n, Lagrange.simplexAverage g (y n) = ∫ u in a₀..b₀, peanoBSpline m u (y n) • g u :=
    fun n ↦ by
      simpa only [hy0 n, hylast n] using
        simplexAverage_eq_intervalIntegral_peanoBSpline_of_strictMono hm (hy_sm n)
          (by simpa only [hy0 n, hylast n] using hg)
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (heq n).symm)

/-- **Simplex average as a Peano B-spline interval integral:** for `1 ≤ m`, a Banach space `F`,
knots `x` in `[a, b]` with at least two distinct entries, and `g` continuous on `[a, b]`,
`Lagrange.simplexAverage g x = ∫ u in a..b, peanoBSpline m u x • g u`. -/
theorem simplexAverage_eq_intervalIntegral_peanoBSpline {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a ≤ b)
    {x : Fin (m + 1) → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hne : ∃ i j, x i ≠ x j)
    {g : ℝ → F} (hg : ContinuousOn g (Set.Icc a b)) :
    Lagrange.simplexAverage g x = ∫ u in a..b, peanoBSpline m u x • g u := by
  let σ : Equiv.Perm (Fin (m + 1)) := Tuple.sort x
  let y : Fin (m + 1) → ℝ := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy_lt : y 0 < y (Fin.last m) := by
    by_contra hle
    have heq : y 0 = y (Fin.last m) := le_antisymm (hy_mono (Fin.zero_le _)) (not_lt.mp hle)
    obtain ⟨i, j, hij⟩ := hne
    have hconst : ∀ k : Fin (m + 1), y k = y 0 := fun k ↦
      le_antisymm ((hy_mono (Fin.le_last k)).trans heq.symm.le) (hy_mono (Fin.zero_le k))
    have hxi : x i = y 0 := by simpa [y] using hconst (σ.symm i)
    have hxj : x j = y 0 := by simpa [y] using hconst (σ.symm j)
    exact hij (hxi.trans hxj.symm)
  rw [← Lagrange.simplexAverage_comp_perm g x σ,
    simplexAverage_eq_intervalIntegral_peanoBSpline_of_monotone hm hy_mono hy_lt
      (hg.mono (Set.Icc_subset_Icc (hx_mem (σ 0)).1 (hx_mem (σ (Fin.last m))).2)),
    ← integral_peanoBSpline_smul_eq_intervalIntegral hm hy_lt.le
      (fun i ↦ ⟨hy_mono (Fin.zero_le i), hy_mono (Fin.le_last i)⟩),
    show (fun u ↦ peanoBSpline m u y • g u) = fun u ↦ peanoBSpline m u x • g u from
      funext fun u ↦ by rw [peanoBSpline_comp_equiv],
    integral_peanoBSpline_smul_eq_intervalIntegral hm hab hx_mem]

/-- **Simplex average as a Peano B-spline integral over `ℝ`:** for `1 ≤ m`, a Banach space `F`,
knots `x` with at least two distinct entries, and `g` continuous on `convexHull ℝ (Set.range x)`,
`Lagrange.simplexAverage g x = ∫ u : ℝ, peanoBSpline m u x • g u`. -/
theorem simplexAverage_eq_integral_peanoBSpline {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hne : ∃ i j, x i ≠ x j) {g : ℝ → F}
    (hg : ContinuousOn g (convexHull ℝ (Set.range x))) :
    Lagrange.simplexAverage g x = ∫ u : ℝ, peanoBSpline m u x • g u := by
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hx_mem : ∀ i, x i ∈ Set.Icc a b := fun i ↦
    ⟨Finset.inf'_le x (Finset.mem_univ i), Finset.le_sup' x (Finset.mem_univ i)⟩
  have hab : a ≤ b := (hx_mem 0).1.trans (hx_mem 0).2
  have hsub : Set.Icc a b ⊆ convexHull ℝ (Set.range x) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    exact (convex_convexHull ℝ (Set.range x)).ordConnected.out
      (subset_convexHull ℝ (Set.range x) ⟨i₀, hi₀.symm⟩)
      (subset_convexHull ℝ (Set.range x) ⟨i₁, hi₁.symm⟩)
  rw [simplexAverage_eq_intervalIntegral_peanoBSpline hm hab hx_mem hne (hg.mono hsub),
    integral_peanoBSpline_smul_eq_intervalIntegral hm hab hx_mem]

/-- **Normalization of the Peano B-spline:** for `1 ≤ m` and knots with at least two distinct
entries, `∫ u : ℝ, peanoBSpline m u x = (m.factorial : ℝ)⁻¹`. -/
theorem integral_peanoBSpline_eq_inv_factorial {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hne : ∃ i j, x i ≠ x j) : ∫ u : ℝ, peanoBSpline m u x = (m.factorial : ℝ)⁻¹ := by
  have h := simplexAverage_eq_integral_peanoBSpline (F := ℝ) hm hne
    (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa only [Lagrange.simplexAverage_const, smul_eq_mul, mul_one] using h.symm

/-- **Interval normalization of the Peano B-spline:** for `1 ≤ m`, `a ≤ b`, knots in `[a, b]`
with at least two distinct entries, `∫ u in a..b, peanoBSpline m u x = (m.factorial : ℝ)⁻¹`. -/
theorem intervalIntegral_peanoBSpline_eq_inv_factorial {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a ≤ b) {x : Fin (m + 1) → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hne : ∃ i j, x i ≠ x j) : ∫ u in a..b, peanoBSpline m u x = (m.factorial : ℝ)⁻¹ := by
  have h := integral_peanoBSpline_smul_eq_intervalIntegral (F := ℝ) hm hab hx_mem (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [← h, integral_peanoBSpline_eq_inv_factorial hm hne]

/-- **Hermite--Genocchi Peano kernel representation on `ℝ`:** for `1 ≤ m`, a Banach
space `F`, `f ∈ C^m(ℝ, F)`, and knots `x` with at least two distinct entries,
`Lagrange.hermiteGenocchi m f x = ∫ u : ℝ, peanoBSpline m u x • iteratedDeriv m f u`. -/
theorem hermiteGenocchi_eq_integral_peanoBSpline {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) {f : ℝ → F} (hf : ContDiff ℝ m f)
    {x : Fin (m + 1) → ℝ} (hne : ∃ i j, x i ≠ x j) :
    Lagrange.hermiteGenocchi m f x = ∫ u : ℝ, peanoBSpline m u x • iteratedDeriv m f u := by
  rw [Lagrange.hermiteGenocchi_apply]
  exact simplexAverage_eq_integral_peanoBSpline hm hne
    (hf.continuous_iteratedDeriv m le_rfl).continuousOn

/-- **Interval Peano kernel representation for global `C^m` maps:** for `1 ≤ m`, `a ≤ b`,
`f ∈ C^m(ℝ, F)`, and knots in `[a, b]` with at least two distinct entries,
`Lagrange.hermiteGenocchi m f x = ∫ u in a..b, peanoBSpline m u x • iteratedDeriv m f u`. -/
theorem hermiteGenocchi_eq_intervalIntegral_peanoBSpline {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → F} (hf : ContDiff ℝ m f) {x : Fin (m + 1) → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hne : ∃ i j, x i ≠ x j) :
    Lagrange.hermiteGenocchi m f x = ∫ u in a..b, peanoBSpline m u x • iteratedDeriv m f u := by
  rw [hermiteGenocchi_eq_integral_peanoBSpline hm hf hne,
    integral_peanoBSpline_smul_eq_intervalIntegral hm hab hx_mem]

/-- **Local `ContDiffOn` Peano kernel representation on an open neighborhood `U ⊇ [a, b]`:**
for `1 ≤ m`, open `U` containing `[a, b]`, `f ∈ C^m(U, F)`, and knots in `[a, b]` with at least
two distinct entries,
`Lagrange.hermiteGenocchi m f x = ∫ u in a..b, peanoBSpline m u x • iteratedDeriv m f u`. -/
theorem hermiteGenocchi_eq_intervalIntegral_peanoBSpline_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a ≤ b) {U : Set ℝ} (hU_open : IsOpen U) (hsub : Set.Icc a b ⊆ U) {f : ℝ → F}
    (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hne : ∃ i j, x i ≠ x j) :
    Lagrange.hermiteGenocchi m f x = ∫ u in a..b, peanoBSpline m u x • iteratedDeriv m f u := by
  have hcont : ContinuousOn (iteratedDeriv m f) (Set.Icc a b) :=
    ((hf.continuousOn_iteratedDerivWithin le_rfl hU_open.uniqueDiffOn).congr
      fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm).mono hsub
  rw [Lagrange.hermiteGenocchi_apply]
  exact simplexAverage_eq_intervalIntegral_peanoBSpline hm hab hx_mem hne hcont

private lemma dividedDiffVec_eq_simplexAverage_iteratedDerivWithin_Icc {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f (Set.Icc a b)) {x : Fin (m + 1) → ℝ}
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hx_inj : Function.Injective x) :
    Lagrange.dividedDiffVec x f =
      Lagrange.simplexAverage (iteratedDerivWithin m f (Set.Icc a b)) x := by
  induction m with
  | zero =>
    rw [Lagrange.dividedDiffVec_fin_one, Lagrange.simplexAverage_zero, iteratedDerivWithin_zero]
  | succ m ih =>
    have hne : x (Fin.last (m + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne Fin.last_pos.ne')
    have hf_le : ContDiffOn ℝ m f (Set.Icc a b) := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hconv_sub : convexHull ℝ (Set.range x) ⊆ Set.Icc a b :=
      (convex_Icc a b).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx_mem)
    have hderiv : ∀ t ∈ convexHull ℝ (Set.range x),
        HasDerivWithinAt (iteratedDerivWithin m f (Set.Icc a b))
          (iteratedDerivWithin (m + 1) f (Set.Icc a b) t) (Set.Icc a b) t := fun t ht ↦ by
      rw [iteratedDerivWithin_succ]
      exact (hf.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_self m) huniq t (hconv_sub ht)).hasDerivWithinAt
    have hstep := Lagrange.sub_smul_simplexAverage_deriv_tail_init (convex_Icc a b) hx_mem hderiv
      ((hf.continuousOn_iteratedDerivWithin le_rfl huniq).mono hconv_sub)
    have htail_eq := ih (x := Fin.tail x) hf_le (fun i ↦ hx_mem i.succ)
      (hx_inj.comp (Fin.succ_injective _))
    have hinit_eq := ih (x := Fin.init x) hf_le (fun i ↦ hx_mem i.castSucc)
      (hx_inj.comp (Fin.castSucc_injective _))
    have hsmul : (x (Fin.last (m + 1)) - x 0) • Lagrange.dividedDiffVec x f =
        (x (Fin.last (m + 1)) - x 0) •
          Lagrange.simplexAverage (iteratedDerivWithin (m + 1) f (Set.Icc a b)) x := by
      rw [Lagrange.sub_smul_dividedDiffVec_tail_init hx_inj f, htail_eq, hinit_eq, hstep]
    simpa [inv_smul_smul₀ hne] using congrArg ((x (Fin.last (m + 1)) - x 0)⁻¹ • ·) hsmul

/-- **Closed-interval `ContDiffOn` Peano kernel representation (vector-valued):** for `1 ≤ m`,
`a < b`, `f ∈ C^m([a, b], F)`, and pairwise distinct knots in `[a, b]`,
`Lagrange.dividedDiffVec x f` equals the Peano B-spline integral of `iteratedDerivWithin`. -/
theorem dividedDiffVec_eq_intervalIntegral_peanoBSpline_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f (Set.Icc a b)) {x : Fin (m + 1) → ℝ}
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hx_inj : Function.Injective x) :
    Lagrange.dividedDiffVec x f =
      ∫ u in a..b, peanoBSpline m u x • iteratedDerivWithin m f (Set.Icc a b) u := by
  have hne : ∃ i j, x i ≠ x j :=
    ⟨0, Fin.last m, hx_inj.ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [dividedDiffVec_eq_simplexAverage_iteratedDerivWithin_Icc hab hf hx_mem hx_inj]
  exact simplexAverage_eq_intervalIntegral_peanoBSpline hm hab.le hx_mem hne
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))

/-- **Closed-interval `ContDiffOn` Peano kernel representation (real scalar):** for `1 ≤ m`,
`a < b`, `f ∈ C^m([a, b], ℝ)`, and pairwise distinct knots in `[a, b]`,
`Lagrange.dividedDiff x f` equals the Peano B-spline integral of `iteratedDerivWithin`. -/
theorem dividedDiff_eq_intervalIntegral_peanoBSpline_Icc {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a b)) {x : Fin (m + 1) → ℝ}
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hx_inj : Function.Injective x) :
    Lagrange.dividedDiff x f =
      ∫ u in a..b, iteratedDerivWithin m f (Set.Icc a b) u * peanoBSpline m u x := by
  rw [← Lagrange.dividedDiffVec_eq_dividedDiff,
    dividedDiffVec_eq_intervalIntegral_peanoBSpline_Icc hm hab hf hx_mem hx_inj]
  congr 1; ext u; rw [smul_eq_mul, mul_comm]

/-- **Complex-valued divided-difference Peano kernel representation:** for `1 ≤ m`, `f ∈ C^m(ℝ, ℂ)`,
and pairwise distinct knots `x`,
`Lagrange.dividedDiffVec x f = ∫ u : ℝ, iteratedDeriv m f u * (peanoBSpline m u x : ℂ)`. -/
theorem dividedDiffVec_eq_integral_peanoBSpline {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ m f) {x : Fin (m + 1) → ℝ} (hx_inj : Function.Injective x) :
    Lagrange.dividedDiffVec x f = ∫ u : ℝ, iteratedDeriv m f u * (peanoBSpline m u x : ℂ) := by
  have hne : ∃ i j, x i ≠ x j :=
    ⟨0, Fin.last m, hx_inj.ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [Lagrange.dividedDiffVec_eq_hermiteGenocchi_of_contDiff hf hx_inj,
    hermiteGenocchi_eq_integral_peanoBSpline hm hf hne]
  congr 1; ext u; rw [Complex.real_smul, mul_comm]

/-- **Real-valued divided-difference Peano kernel representation:** for `1 ≤ m`, `f ∈ C^m(ℝ, ℝ)`,
and pairwise distinct knots `x`,
`Lagrange.dividedDiff x f = ∫ u : ℝ, iteratedDeriv m f u * peanoBSpline m u x`. -/
theorem dividedDiff_eq_integral_peanoBSpline {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ m f) {x : Fin (m + 1) → ℝ} (hx_inj : Function.Injective x) :
    Lagrange.dividedDiff x f = ∫ u : ℝ, iteratedDeriv m f u * peanoBSpline m u x := by
  have hne : ∃ i j, x i ≠ x j :=
    ⟨0, Fin.last m, hx_inj.ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hf hx_inj,
    hermiteGenocchi_eq_integral_peanoBSpline hm hf hne]
  congr 1; ext u; rw [smul_eq_mul, mul_comm]

/-- **Coalescing-knot Hermite--Genocchi evaluation:** when all `m + 1` knots coalesce to `a`,
`Lagrange.hermiteGenocchi m f (fun _ ↦ a) = (m.factorial : ℝ)⁻¹ • iteratedDeriv m f a`. -/
theorem hermiteGenocchi_const_nodes_eq_inv_factorial_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (m : ℕ) (f : ℝ → F) (a : ℝ) :
    Lagrange.hermiteGenocchi m f (fun _ ↦ a) = (m.factorial : ℝ)⁻¹ • iteratedDeriv m f a :=
  Lagrange.hermiteGenocchi_const_nodes m f a

end PeanoKernelRepresentation

end Papers.arxiv_2208_02167
