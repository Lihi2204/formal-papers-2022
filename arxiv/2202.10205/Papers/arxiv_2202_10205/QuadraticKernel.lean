module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
   "Partial Dyck paths with Air Pockets", arXiv:2202.10205 (v1),
   https://arxiv.org/abs/2202.10205. Original paper copyright (c) 2022
   Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.RingTheory.LaurentSeries
public import PaperLib.RingTheory.PowerSeries.Sqrt

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic and Cubic Kernel Roots for Partial Dyck Paths with Air Pockets

Formal power series and Laurent series kernel roots for Helmut Prodinger, *Partial Dyck paths with
Air Pockets* (`arXiv:2202.10205v1`):

1. **Sections 2 & 3 quadratic kernel**: `airPocketDisc`, `airPocketRootSub` ($s_2 \in R[\![X]\!]$),
   quadratic equation $X s_2^2 - (1 + X - X^2) s_2 + 1 = 0$, factored telescoping identity
   $(s_2 - 1)(1 - X s_2) = X^2 s_2$, uniqueness, OEIS A004148 initial coefficients (`n = 0..11`),
   and Laurent roots `airPocketLaurentRootAdd` ($s_1$) and `airPocketLaurentRootSub` ($s_2$) with
   Vieta relations, $z/(s_1 - 1) = s_2 - 1$, and bivariate kernel factorizations.
2. **Section 4 skew kernel roots**: the cubic root `skewKernelRoot` ($w \in R[\![X]\!]$) solving
   $1 - (1 + X) w + X(1 + X + X^2 - 2X^3) w^2 - X^3(1 - X) w^3 = 0$ (`n = 0..11`), alongside the
   quadratic root `paperSkewRootSub`, Laurent counterparts `paperSkewLaurentRootSub` /
   `paperSkewLaurentRootAdd`, and level-$k$ series `paperSkewFormulaSeries` (`n = 0..6` at $k = 0$).

## Main declarations

* `airPocketDisc`, `airPocketRootSub`, `airPocketRootSub_quadratic`,
  `airPocketRootSub_sub_one_mul_one_sub_X_mul`, `eq_airPocketRootSub_of_quadratic`.
* `laurentZ`, `coe_powerSeries_injective`, `airPocketLaurentRootAdd`, `airPocketLaurentRootSub`,
  `laurentZ_div_airPocketLaurentRootAdd_sub_one`,
  `airPocketLaurent_bivariate_kernel_factorization`,
  `airPocketLaurent_bivariate_reverse_kernel_factorization`.
* `skewKernelRootCoeff`, `skewKernelRoot`, `skewKernelRoot_cubic`, `eq_skewKernelRoot_of_cubic`,
  `skewKernelRoot_factored_eq`.
* `paperSkewDisc`, `paperSkewRootSub`, `paperSkewLaurentRootSub`, `paperSkewLaurentRootAdd`,
  `paperSkewFormulaSeries`, `coeff_five_paperSkewFormulaSeries_zero`.

## Source correspondence

* `main.tex`, Sections 2–3 (lines 207–248, 341–366):
  `airPocketDisc`, `airPocketRootSub`, `airPocketLaurentRootAdd`, `airPocketLaurentRootSub`,
  `laurentZ_div_airPocketLaurentRootAdd_sub_one`, and OEIS A004148 initial coefficients.
* `main.tex`, Section 4 (lines 569–617): `skewKernelRoot`,
  `paperSkewDisc`, `paperSkewRootSub`, `paperSkewFormulaSeries`,
  `coeff_five_paperSkewFormulaSeries_zero`.

## Formalization Notes

In Section 4 (`main.tex` lines 572 and 578), summing $c_k = z b_{k+1} + z c_{k+1}$ gives
$C(u) = \frac{z}{u}(B(u) - b_0 + C(u) - c_0)$ with cubic kernel root `skewKernelRoot`, whereas
line 578 writes $C(u) = z u B(u) + z u C(u)$ leading to `paperSkewDisc`, `paperSkewRootSub`, and
`paperSkewFormulaSeries` (with $[z^5] = 7$ at $k = 0$ as in line 616, vs.\ `5` for lines 570–572);
line 591 also omits the leading factor $z$ in $z u^2 + 2 z^2 u - z u - u + 1 = z(u - s_1)(u - s_2)$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2202_10205

open scoped PowerSeries LaurentSeries

section Helpers

private lemma eq_zero_of_four_mul_X_mul_eq_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    {Q : R⟦X⟧} (h : 4 * PowerSeries.X * Q = 0) : Q = 0 := by
  ext n
  have hn : PowerSeries.coeff (n + 1) (4 * PowerSeries.X * Q) = 0 := by rw [h, map_zero]
  have hmul : 4 * PowerSeries.coeff n Q = 0 := by
    have hx : 4 * PowerSeries.X * Q = PowerSeries.X * (PowerSeries.C (4 : R) * Q) := by
      rw [map_ofNat]; ring
    rwa [hx, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul] at hn
  have h4 : ⅟(2 : R) * ⅟(2 : R) * 4 = 1 := by
    linear_combination (1 + ⅟(2 : R) * 2) * invOf_mul_self (2 : R)
  calc
    PowerSeries.coeff n Q = (⅟(2 : R) * ⅟(2 : R) * 4) * PowerSeries.coeff n Q := by rw [h4, one_mul]
    _ = ⅟(2 : R) * ⅟(2 : R) * (4 * PowerSeries.coeff n Q) := by ring
    _ = 0 := by rw [hmul, mul_zero]

private lemma two_mul_X_mul_mk_half {R : Type*} [CommRing R] [Invertible (2 : R)] {G : R⟦X⟧}
    (hG : PowerSeries.constantCoeff G = 0) :
    2 * PowerSeries.X * (PowerSeries.mk fun n ↦ ⅟(2 : R) * PowerSeries.coeff (n + 1) G) = G := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG]
  | succ n =>
    have h2 : 2 * PowerSeries.X * (PowerSeries.mk fun k ↦ ⅟(2 : R) * PowerSeries.coeff (k + 1) G) =
        PowerSeries.X * (PowerSeries.C (2 : R) *
          PowerSeries.mk fun k ↦ ⅟(2 : R) * PowerSeries.coeff (k + 1) G) := by rw [map_ofNat]; ring
    rw [h2, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      ← mul_assoc, mul_invOf_self, one_mul]

private lemma eq_of_sub_mul_unit_eq_zero {R : Type*} [CommRing R] {A B U : R⟦X⟧}
    (hU : IsUnit U) (h : (A - B) * U = 0) : A = B :=
  sub_eq_zero.mp <| by
    calc
      A - B = (A - B) * (U * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [IsUnit.mul_val_inv, mul_one]
      _ = ((A - B) * U) * (↑(hU.unit⁻¹) : R⟦X⟧) := by ring
      _ = 0 := by rw [h, zero_mul]

private lemma coeff_eq_of_X_pow_dvd_sub_mul_unit {R : Type*} [CommRing R] {A B U : R⟦X⟧}
    {N : ℕ} (hU : IsUnit U) {W : R⟦X⟧} (h : (A - B) * U = PowerSeries.X ^ N * W)
    {n : ℕ} (hn : n < N) : PowerSeries.coeff n A = PowerSeries.coeff n B := by
  have hdiff : A - B = PowerSeries.X ^ N * (W * (↑(hU.unit⁻¹) : R⟦X⟧)) := by
    calc
      A - B = (A - B) * (U * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [IsUnit.mul_val_inv, mul_one]
      _ = ((A - B) * U) * (↑(hU.unit⁻¹) : R⟦X⟧) := by ring
      _ = PowerSeries.X ^ N * (W * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [h, mul_assoc]
  have hc : PowerSeries.coeff n (A - B) = 0 := by
    rw [hdiff, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  exact sub_eq_zero.mp (by simpa [map_sub] using hc)
end Helpers

/-! ### 1. Sections 2 & 3 Discriminant and Formal Power Series Root `airPocketRootSub` -/

section AirPocketRootSub

/-- Discriminant `1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4` (`main.tex`, line 212). -/
noncomputable def airPocketDisc (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4

/-- Definitional expansion of `airPocketDisc`. -/
theorem airPocketDisc_def (R : Type*) [CommRing R] : airPocketDisc R =
    1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := rfl

@[simp, grind =]
theorem constantCoeff_airPocketDisc (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (airPocketDisc R) = 1 := by simp [airPocketDisc_def]

private lemma coeff_one_airPocketDisc (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (airPocketDisc R) = -2 := by
  have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat PowerSeries.C 2).symm
  simp [airPocketDisc_def, h2, PowerSeries.coeff_X_pow]

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The canonical formal square root of `airPocketDisc R` squares to `airPocketDisc R`. -/
@[simp, grind =]
theorem posSqrt_airPocketDisc_sq :
    (PowerSeries.posSqrt (airPocketDisc R)) ^ 2 = airPocketDisc R :=
  PowerSeries.posSqrt_sq (constantCoeff_airPocketDisc R)

/-- Regular formal power series root
$s_2(z) = \frac{1 + z - z^2 - \sqrt{1 - 2z - z^2 - 2z^3 + z^4}}{2z} \in R[\![X]\!]$ (`main.tex`,
line 214). -/
noncomputable def airPocketRootSub : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ⅟(2 : R) * PowerSeries.coeff (n + 1)
    (1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.posSqrt (airPocketDisc R))

/-- Definitional expansion of `airPocketRootSub`. -/
theorem airPocketRootSub_def : airPocketRootSub R = PowerSeries.mk fun n ↦
    ⅟(2 : R) * PowerSeries.coeff (n + 1)
      (1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.posSqrt (airPocketDisc R)) := rfl

theorem coeff_airPocketRootSub (n : ℕ) : PowerSeries.coeff n (airPocketRootSub R) =
    ⅟(2 : R) * PowerSeries.coeff (n + 1)
      (1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.posSqrt (airPocketDisc R)) :=
  PowerSeries.coeff_mk n _

/-- Clearing `2 * X` in the radical definition of `airPocketRootSub R`. -/
theorem two_mul_X_mul_airPocketRootSub : 2 * PowerSeries.X * airPocketRootSub R =
    1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.posSqrt (airPocketDisc R) :=
  two_mul_X_mul_mk_half (by simp)

@[simp, grind =]
theorem constantCoeff_airPocketRootSub : PowerSeries.constantCoeff (airPocketRootSub R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_airPocketRootSub, Nat.zero_add]
  have hc1 : PowerSeries.coeff 1 (1 + PowerSeries.X - PowerSeries.X ^ 2 : R⟦X⟧) = 1 := by
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rw [map_sub, hc1, PowerSeries.coeff_one_posSqrt, coeff_one_airPocketDisc]
  linear_combination (1 + ⅟(2 : R)) * invOf_mul_self (2 : R)

@[simp]
theorem coeff_zero_airPocketRootSub : PowerSeries.coeff 0 (airPocketRootSub R) = 1 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `airPocketRootSub R` is a unit in `R⟦X⟧`. -/
theorem isUnit_airPocketRootSub : IsUnit (airPocketRootSub R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- `1 - X * airPocketRootSub R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_mul_airPocketRootSub : IsUnit (1 - PowerSeries.X * airPocketRootSub R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- `airPocketRootSub R` satisfies `X * s₂ ^ 2 - (1 + X - X ^ 2) * s₂ + 1 = 0`. -/
theorem airPocketRootSub_quadratic : PowerSeries.X * (airPocketRootSub R) ^ 2 -
    (1 + PowerSeries.X - PowerSeries.X ^ 2) * airPocketRootSub R + 1 = 0 := by
  refine eq_zero_of_four_mul_X_mul_eq_zero ?_
  have hrad : 1 + PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X * airPocketRootSub R =
      PowerSeries.posSqrt (airPocketDisc R) := by
    linear_combination -two_mul_X_mul_airPocketRootSub R
  have hsq : (1 + PowerSeries.X - PowerSeries.X ^ 2 -
      2 * PowerSeries.X * airPocketRootSub R) ^ 2 = airPocketDisc R := by
    rw [hrad, posSqrt_airPocketDisc_sq]
  rw [airPocketDisc_def] at hsq; linear_combination hsq

/-- Factored telescoping form `(s₂ - 1) * (1 - X * s₂) = X ^ 2 * s₂`. -/
theorem airPocketRootSub_sub_one_mul_one_sub_X_mul :
    (airPocketRootSub R - 1) * (1 - PowerSeries.X * airPocketRootSub R) =
      PowerSeries.X ^ 2 * airPocketRootSub R := by
  linear_combination -airPocketRootSub_quadratic R

/-- The linear coefficient of `airPocketRootSub R` is `0`. -/
theorem coeff_one_airPocketRootSub : PowerSeries.coeff 1 (airPocketRootSub R) = 0 := by
  have h := congrArg (PowerSeries.coeff 1) (airPocketRootSub_sub_one_mul_one_sub_X_mul R)
  have hexp : (airPocketRootSub R - 1) * (1 - PowerSeries.X * airPocketRootSub R) =
      (airPocketRootSub R - 1) - PowerSeries.X * (airPocketRootSub R * (airPocketRootSub R - 1)) :=
    by ring
  rw [hexp, map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
    constantCoeff_airPocketRootSub, map_one, sub_self, mul_zero, sub_zero,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at h
  exact h

/-- Recursive convolution formula for `airPocketRootSub R` derived from
`airPocketRootSub_sub_one_mul_one_sub_X_mul`. -/
theorem coeff_add_two_airPocketRootSub (n : ℕ) :
    PowerSeries.coeff (n + 2) (airPocketRootSub R) = PowerSeries.coeff n (airPocketRootSub R) +
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (airPocketRootSub R) *
          PowerSeries.coeff (n + 1 - i) (airPocketRootSub R) := by
  have hrel : airPocketRootSub R - 1 = PowerSeries.X ^ 2 * airPocketRootSub R +
      PowerSeries.X * (airPocketRootSub R * (airPocketRootSub R - 1)) := by
    linear_combination airPocketRootSub_sub_one_mul_one_sub_X_mul R
  have hc := congrArg (PowerSeries.coeff (n + 2)) hrel
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero, map_add,
    PowerSeries.coeff_X_pow_mul, show n + 2 = (n + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.sub_self, map_sub, coeff_zero_airPocketRootSub, PowerSeries.coeff_zero_one, sub_self,
    mul_zero, add_zero] at hc
  rw [hc]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < n + 1 := Finset.mem_range.mp hi
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]

private lemma coeff_airPocket_eval {n : ℕ} {v : R} (hn : n < 12)
    (hv : PowerSeries.coeff n (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 +
      4 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 + 17 * PowerSeries.X ^ 7 +
      37 * PowerSeries.X ^ 8 + 82 * PowerSeries.X ^ 9 + 185 * PowerSeries.X ^ 10 +
      423 * PowerSeries.X ^ 11 : R⟦X⟧) = v) :
    PowerSeries.coeff n (airPocketRootSub R) = v := by
  let P : R⟦X⟧ := 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 +
    4 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 + 17 * PowerSeries.X ^ 7 +
    37 * PowerSeries.X ^ 8 + 82 * PowerSeries.X ^ 9 + 185 * PowerSeries.X ^ 10 +
    423 * PowerSeries.X ^ 11
  let s := airPocketRootSub R
  let U : R⟦X⟧ := PowerSeries.X * (s + P) - (1 + PowerSeries.X - PowerSeries.X ^ 2)
  have hU : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])
  let W : R⟦X⟧ :=
    -(978 : R⟦X⟧) - 1305 * PowerSeries.X - 2112 * PowerSeries.X ^ 2 - 3123 * PowerSeries.X ^ 3 -
      5742 * PowerSeries.X ^ 4 - 10501 * PowerSeries.X ^ 5 - 19126 * PowerSeries.X ^ 6 -
      34796 * PowerSeries.X ^ 7 - 61642 * PowerSeries.X ^ 8 - 103597 * PowerSeries.X ^ 9 -
      156510 * PowerSeries.X ^ 10 - 178929 * PowerSeries.X ^ 11
  have hdiv : (s - P) * U = PowerSeries.X ^ 12 * W := by
    have hs := airPocketRootSub_quadratic R; dsimp only [s, U, P, W] at hs ⊢; linear_combination hs
  exact (coeff_eq_of_X_pow_dvd_sub_mul_unit hU hdiv hn).trans hv

/-- Degree-`2` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_two_airPocketRootSub : PowerSeries.coeff 2 (airPocketRootSub R) = 1 := by
  rw [coeff_add_two_airPocketRootSub R 0, Finset.sum_range_one, Nat.sub_zero,
    coeff_zero_airPocketRootSub, coeff_one_airPocketRootSub, mul_zero, add_zero]
/-- Degree-`3` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_three_airPocketRootSub : PowerSeries.coeff 3 (airPocketRootSub R) = 1 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`4` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_four_airPocketRootSub : PowerSeries.coeff 4 (airPocketRootSub R) = 2 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`5` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_five_airPocketRootSub : PowerSeries.coeff 5 (airPocketRootSub R) = 4 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`6` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_six_airPocketRootSub : PowerSeries.coeff 6 (airPocketRootSub R) = 8 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`7` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_seven_airPocketRootSub : PowerSeries.coeff 7 (airPocketRootSub R) = 17 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`8` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_eight_airPocketRootSub : PowerSeries.coeff 8 (airPocketRootSub R) = 37 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`9` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_nine_airPocketRootSub : PowerSeries.coeff 9 (airPocketRootSub R) = 82 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`10` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_ten_airPocketRootSub : PowerSeries.coeff 10 (airPocketRootSub R) = 185 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`11` coefficient of `airPocketRootSub R` (OEIS A004148). -/
theorem coeff_eleven_airPocketRootSub : PowerSeries.coeff 11 (airPocketRootSub R) = 423 :=
  coeff_airPocket_eval R (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
end AirPocketRootSub

/-- Uniqueness of `airPocketRootSub R` among formal power series solutions to
`X * S ^ 2 - (1 + X - X ^ 2) * S + 1 = 0`. -/
theorem eq_airPocketRootSub_of_quadratic {R : Type*} [CommRing R] [Invertible (2 : R)] {S : R⟦X⟧}
    (h : PowerSeries.X * S ^ 2 - (1 + PowerSeries.X - PowerSeries.X ^ 2) * S + 1 = 0) :
    S = airPocketRootSub R := by
  refine eq_of_sub_mul_unit_eq_zero (U := PowerSeries.X * (S + airPocketRootSub R) -
      (1 + PowerSeries.X - PowerSeries.X ^ 2))
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)) ?_
  linear_combination h - airPocketRootSub_quadratic R

/-! ### 2. Laurent Series Roots `airPocketLaurentRootAdd` and `airPocketLaurentRootSub` -/

section LaurentZ

variable (K : Type*) [Semiring K]

/-- The Laurent series indeterminate $z \in K(\!(X)\!)$, defined as `↑(PowerSeries.X : K⟦X⟧)`. -/
noncomputable def laurentZ : K⸨X⸩ := ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)

theorem laurentZ_def : laurentZ K = ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := rfl

/-- `laurentZ K` equals `HahnSeries.single 1 1`. -/
theorem laurentZ_eq_single : laurentZ K = HahnSeries.single 1 1 := PowerSeries.coe_X

/-- Over a nontrivial semiring `K`, `laurentZ K` is nonzero. -/
theorem laurentZ_ne_zero [Nontrivial K] : laurentZ K ≠ 0 := by
  intro h; have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 1) h; simp [laurentZ_eq_single] at hc

/-- The coercion from formal power series `K⟦X⟧` into Laurent series `K⸨X⸩` is injective. -/
theorem coe_powerSeries_injective : Function.Injective ((↑) : K⟦X⟧ → K⸨X⸩) :=
  HahnSeries.ofPowerSeries_injective

end LaurentZ

section AirPocketLaurent

variable (K : Type*) [Field K] [CharZero K]

private lemma two_laurent_ne_zero : (2 : K⸨X⸩) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) h
  have h2 : ((2 : K⸨X⸩)).coeff 0 = (2 : K) := by rw [← map_ofNat HahnSeries.C 2]; simp
  rw [h2, HahnSeries.coeff_zero] at hc; exact two_ne_zero hc

/-- Over a characteristic-zero field `K`, `2 * laurentZ K` is nonzero in `K⸨X⸩`. -/
theorem two_mul_laurentZ_ne_zero : 2 * laurentZ K ≠ 0 :=
  mul_ne_zero (two_laurent_ne_zero K) (laurentZ_ne_zero K)

/-- Singular Laurent series root
$s_1(z) = \frac{1 + z - z^2 + \sqrt{1 - 2z - z^2 - 2z^3 + z^4}}{2z} \in K(\!(X)\!)$
(`main.tex`, line 212). -/
noncomputable def airPocketLaurentRootAdd : K⸨X⸩ :=
  (1 + laurentZ K - (laurentZ K) ^ 2 +
      ((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K)

theorem airPocketLaurentRootAdd_def : airPocketLaurentRootAdd K =
    (1 + laurentZ K - (laurentZ K) ^ 2 +
      ((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K) := rfl

/-- Regular Laurent series root
$s_2(z) = \frac{1 + z - z^2 - \sqrt{1 - 2z - z^2 - 2z^3 + z^4}}{2z} \in K(\!(X)\!)$
(`main.tex`, line 214). -/
noncomputable def airPocketLaurentRootSub : K⸨X⸩ :=
  (1 + laurentZ K - (laurentZ K) ^ 2 -
      ((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K)

theorem airPocketLaurentRootSub_def : airPocketLaurentRootSub K =
    (1 + laurentZ K - (laurentZ K) ^ 2 -
      ((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K) := rfl

@[simp, grind =]
theorem coe_airPocketRootSub :
    ((airPocketRootSub K : K⟦X⟧) : K⸨X⸩) = airPocketLaurentRootSub K := by
  rw [airPocketLaurentRootSub_def, eq_div_iff (two_mul_laurentZ_ne_zero K), laurentZ_def]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (two_mul_X_mul_airPocketRootSub K)
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat] at h; linear_combination h

/-- Vieta sum relation `s₁ + s₂ = (1 + z - z ^ 2) / z` in `K⸨X⸩`. -/
theorem airPocketLaurentRootAdd_add_sub : airPocketLaurentRootAdd K + airPocketLaurentRootSub K =
    (1 + laurentZ K - (laurentZ K) ^ 2) / laurentZ K := by
  rw [airPocketLaurentRootAdd_def, airPocketLaurentRootSub_def]
  have hz := laurentZ_ne_zero K; have h2 := two_laurent_ne_zero K; field_simp [hz, h2]; ring

/-- Vieta product relation `s₁ * s₂ = 1 / z` in `K⸨X⸩` (`main.tex`, line 217). -/
theorem airPocketLaurentRootAdd_mul_sub :
    airPocketLaurentRootAdd K * airPocketLaurentRootSub K = 1 / laurentZ K := by
  rw [airPocketLaurentRootAdd_def, airPocketLaurentRootSub_def, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (two_mul_laurentZ_ne_zero K) (two_mul_laurentZ_ne_zero K))
      (laurentZ_ne_zero K)]
  have hsq : (((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩)) ^ 2 =
      1 - 2 * laurentZ K - (laurentZ K) ^ 2 - 2 * (laurentZ K) ^ 3 + (laurentZ K) ^ 4 := by
    have hp := congrArg (HahnSeries.ofPowerSeries ℤ K) (posSqrt_airPocketDisc_sq K)
    conv_rhs at hp => rw [airPocketDisc_def]
    simpa only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, ← laurentZ_def] using hp
  linear_combination -laurentZ K * hsq

private lemma laurentZ_mul_add_roots :
    laurentZ K * (airPocketLaurentRootAdd K + airPocketLaurentRootSub K) =
      1 + laurentZ K - (laurentZ K) ^ 2 := by
  rw [airPocketLaurentRootAdd_add_sub, mul_div_cancel₀ _ (laurentZ_ne_zero K)]

private lemma laurentZ_mul_mul_roots :
    laurentZ K * (airPocketLaurentRootAdd K * airPocketLaurentRootSub K) = 1 := by
  rw [airPocketLaurentRootAdd_mul_sub, mul_one_div_cancel (laurentZ_ne_zero K)]

/-- `airPocketLaurentRootAdd K` is nonzero in `K⸨X⸩`. -/
theorem airPocketLaurentRootAdd_ne_zero : airPocketLaurentRootAdd K ≠ 0 := by
  refine left_ne_zero_of_mul (b := airPocketLaurentRootSub K) ?_
  rw [airPocketLaurentRootAdd_mul_sub]; exact one_div_ne_zero (laurentZ_ne_zero K)

/-- `airPocketLaurentRootSub K` is nonzero in `K⸨X⸩`. -/
theorem airPocketLaurentRootSub_ne_zero : airPocketLaurentRootSub K ≠ 0 := by
  refine right_ne_zero_of_mul (a := airPocketLaurentRootAdd K) ?_
  rw [airPocketLaurentRootAdd_mul_sub]; exact one_div_ne_zero (laurentZ_ne_zero K)

private lemma inv_airPocketLaurentRootAdd :
    (airPocketLaurentRootAdd K)⁻¹ = laurentZ K * airPocketLaurentRootSub K := by
  rw [inv_eq_iff_eq_inv]; have hp := laurentZ_mul_mul_roots K
  have hz := laurentZ_ne_zero K; have hs2 := airPocketLaurentRootSub_ne_zero K
  field_simp [hz, hs2]; linear_combination hp

private lemma inv_airPocketLaurentRootSub :
    (airPocketLaurentRootSub K)⁻¹ = laurentZ K * airPocketLaurentRootAdd K := by
  rw [inv_eq_iff_eq_inv]; have hp := laurentZ_mul_mul_roots K
  have hz := laurentZ_ne_zero K; have hs1 := airPocketLaurentRootAdd_ne_zero K
  field_simp [hz, hs1]; linear_combination hp

/-- `1 - z * s₂` is nonzero in `K⸨X⸩`. -/
theorem one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero :
    1 - laurentZ K * airPocketLaurentRootSub K ≠ 0 := by
  rw [← coe_airPocketRootSub, laurentZ_def, ← PowerSeries.coe_mul, ← PowerSeries.coe_one,
    ← PowerSeries.coe_sub]
  exact fun h ↦ (isUnit_one_sub_X_mul_airPocketRootSub K).ne_zero
    ((coe_powerSeries_injective K) (by simpa only [PowerSeries.coe_zero] using h))

/-- `s₁ - 1` is nonzero in `K⸨X⸩`. -/
theorem airPocketLaurentRootAdd_sub_one_ne_zero : airPocketLaurentRootAdd K - 1 ≠ 0 := by
  intro h; have hmul := laurentZ_mul_mul_roots K; rw [sub_eq_zero.mp h, one_mul] at hmul
  exact one_sub_laurentZ_mul_airPocketLaurentRootSub_ne_zero K (by linear_combination -hmul)

/-- The two Laurent roots `s₁` and `s₂` are distinct in `K⸨X⸩`. -/
theorem airPocketLaurentRootAdd_ne_airPocketLaurentRootSub :
    airPocketLaurentRootAdd K ≠ airPocketLaurentRootSub K := by
  intro h
  have hdiff : airPocketLaurentRootAdd K - airPocketLaurentRootSub K =
      ((PowerSeries.posSqrt (airPocketDisc K) : K⟦X⟧) : K⸨X⸩) / laurentZ K := by
    rw [airPocketLaurentRootAdd_def, airPocketLaurentRootSub_def]
    have hz := laurentZ_ne_zero K; have h2 := two_laurent_ne_zero K; field_simp [hz, h2]; ring
  rw [h, sub_self, eq_comm, div_eq_zero_iff] at hdiff
  rcases hdiff with hsqrt | hz
  · exact (PowerSeries.isUnit_posSqrt (airPocketDisc K)).ne_zero
      ((coe_powerSeries_injective K) (by simpa only [PowerSeries.coe_zero] using hsqrt))
  · exact laurentZ_ne_zero K hz

/-- Section 3 right-to-left boundary identity `z / (s₁ - 1) = s₂ - 1` (`main.tex`, line 352). -/
theorem laurentZ_div_airPocketLaurentRootAdd_sub_one :
    laurentZ K / (airPocketLaurentRootAdd K - 1) = airPocketLaurentRootSub K - 1 := by
  rw [div_eq_iff (airPocketLaurentRootAdd_sub_one_ne_zero K)]
  apply mul_left_cancel₀ (laurentZ_ne_zero K)
  linear_combination -laurentZ_mul_mul_roots K + laurentZ_mul_add_roots K

end AirPocketLaurent

section AirPocketLaurentFactorizations

variable {K : Type*} [Field K] [CharZero K]

/-- Univariate Section 2 quadratic kernel factorization in `K⸨X⸩` (`main.tex`, line 208). -/
theorem airPocketLaurent_kernel_factorization (u : K⸨X⸩) :
    -laurentZ K * u + laurentZ K * u ^ 2 + (laurentZ K) ^ 2 * u + 1 - u =
      laurentZ K * (u - airPocketLaurentRootAdd K) * (u - airPocketLaurentRootSub K) := by
  linear_combination u * laurentZ_mul_add_roots K - laurentZ_mul_mul_roots K

/-- Bivariate Section 2 quadratic kernel factorization over `LaurentSeries (K⸨X⸩)` (`main.tex`,
line 208). -/
theorem airPocketLaurent_bivariate_kernel_factorization (u : LaurentSeries (K⸨X⸩)) :
    -(HahnSeries.C (laurentZ K)) * u + (HahnSeries.C (laurentZ K)) * u ^ 2 +
        (HahnSeries.C (laurentZ K)) ^ 2 * u + 1 - u =
      (HahnSeries.C (laurentZ K)) * (u - HahnSeries.C (airPocketLaurentRootAdd K)) *
        (u - HahnSeries.C (airPocketLaurentRootSub K)) := by
  have hsum := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) (laurentZ_mul_add_roots K)
  have hprod := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) (laurentZ_mul_mul_roots K)
  simp only [map_mul, map_add, map_sub, map_pow, map_one] at hsum hprod
  linear_combination u * hsum - hprod

/-- Univariate Section 3 reverse quadratic kernel factorization in `K⸨X⸩` (`main.tex`, line 344). -/
theorem airPocketLaurent_reverse_kernel_factorization (u : K⸨X⸩) :
    laurentZ K - laurentZ K * u + (laurentZ K) ^ 2 * u - u + u ^ 2 =
      (u - (airPocketLaurentRootAdd K)⁻¹) * (u - (airPocketLaurentRootSub K)⁻¹) := by
  rw [inv_airPocketLaurentRootAdd, inv_airPocketLaurentRootSub]
  linear_combination u * laurentZ_mul_add_roots K - laurentZ K * laurentZ_mul_mul_roots K

/-- Bivariate Section 3 reverse quadratic kernel factorization over `LaurentSeries (K⸨X⸩)`
(`main.tex`, line 344). -/
theorem airPocketLaurent_bivariate_reverse_kernel_factorization (u : LaurentSeries (K⸨X⸩)) :
    (HahnSeries.C (laurentZ K)) - (HahnSeries.C (laurentZ K)) * u +
        (HahnSeries.C (laurentZ K)) ^ 2 * u - u + u ^ 2 =
      (u - (HahnSeries.C (airPocketLaurentRootAdd K))⁻¹) *
        (u - (HahnSeries.C (airPocketLaurentRootSub K))⁻¹) := by
  have hi1 : (HahnSeries.C (Γ := ℤ) (airPocketLaurentRootAdd K))⁻¹ =
      HahnSeries.C (laurentZ K) * HahnSeries.C (airPocketLaurentRootSub K) := by
    rw [← map_inv₀ (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)), inv_airPocketLaurentRootAdd, map_mul]
  have hi2 : (HahnSeries.C (Γ := ℤ) (airPocketLaurentRootSub K))⁻¹ =
      HahnSeries.C (laurentZ K) * HahnSeries.C (airPocketLaurentRootAdd K) := by
    rw [← map_inv₀ (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)), inv_airPocketLaurentRootSub, map_mul]
  have hsum := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) (laurentZ_mul_add_roots K)
  have hprod := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) (laurentZ_mul_mul_roots K)
  simp only [map_mul, map_add, map_sub, map_pow, map_one] at hsum hprod
  rw [hi1, hi2]; linear_combination u * hsum - HahnSeries.C (laurentZ K) * hprod

end AirPocketLaurentFactorizations

/-! ### 3. Section 4 Repaired Cubic Kernel Root `skewKernelRoot` -/

section SkewKernelRoot

variable (R : Type*) [CommRing R]

/-- Structural-recursion prefix table computing `skewKernelRootCoeff`. -/
def skewKernelRootAux : ℕ → ℕ → R
  | 0 => fun _ ↦ 1
  | m + 1 =>
    let c := skewKernelRootAux m
    let sq (k : ℕ) : R := ∑ i ∈ Finset.range (k + 1), c i * c (k - i)
    let cb (k : ℕ) : R := ∑ i ∈ Finset.range (k + 1), sq i * c (k - i)
    fun j ↦ if j ≤ m then c j else
      -c m + sq m + (if 1 ≤ m then sq (m - 1) else 0) +
        (if 2 ≤ m then sq (m - 2) - cb (m - 2) else 0) +
        (if 3 ≤ m then -2 * sq (m - 3) + cb (m - 3) else 0)

/-- Recursive coefficient sequence of `skewKernelRoot`. -/
def skewKernelRootCoeff (n : ℕ) : R := skewKernelRootAux R n n

@[simp, grind =]
theorem skewKernelRootCoeff_zero : skewKernelRootCoeff R 0 = 1 := rfl

private lemma skewKernelRootAux_eq_of_le {j n : ℕ} (h : j ≤ n) :
    skewKernelRootAux R n j = skewKernelRootCoeff R j := by
  induction n with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; rfl
  | succ m ih =>
    by_cases hjm : j ≤ m
    · dsimp only [skewKernelRootAux]; rw [ite_eq_left hjm]; exact ih hjm
    · have hjeq : j = m + 1 := by omega
      subst hjeq; rfl

/-- Formal power series root `w : R⟦X⟧` solving the Section 4 cubic kernel equation. -/
noncomputable def skewKernelRoot : R⟦X⟧ := PowerSeries.mk (skewKernelRootCoeff R)

theorem skewKernelRoot_def : skewKernelRoot R = PowerSeries.mk (skewKernelRootCoeff R) := rfl

theorem coeff_skewKernelRoot (n : ℕ) :
    PowerSeries.coeff n (skewKernelRoot R) = skewKernelRootCoeff R n := PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewKernelRoot : PowerSeries.constantCoeff (skewKernelRoot R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewKernelRoot,
    skewKernelRootCoeff_zero]

@[simp]
theorem coeff_zero_skewKernelRoot : PowerSeries.coeff 0 (skewKernelRoot R) = 1 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `skewKernelRoot R` satisfies the cubic kernel equation
`1 - (1 + X) * w + X * (1 + X + X ^ 2 - 2 * X ^ 3) * w ^ 2 - X ^ 3 * (1 - X) * w ^ 3 = 0`. -/
theorem skewKernelRoot_cubic :
    1 - (1 + PowerSeries.X) * skewKernelRoot R +
      PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
        (skewKernelRoot R) ^ 2 -
      PowerSeries.X ^ 3 * (1 - PowerSeries.X) * (skewKernelRoot R) ^ 3 = 0 := by
  let w := skewKernelRoot R
  have hsq : ∀ {m k : ℕ}, k ≤ m →
      ∑ i ∈ Finset.range (k + 1), skewKernelRootAux R m i * skewKernelRootAux R m (k - i) =
        PowerSeries.coeff k (w ^ 2) := fun {m k} hkm ↦ by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [skewKernelRootAux_eq_of_le R (by omega), skewKernelRootAux_eq_of_le R (by omega),
      ← coeff_skewKernelRoot, ← coeff_skewKernelRoot]
  have hcb : ∀ {m k : ℕ}, k ≤ m →
      ∑ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (i + 1), skewKernelRootAux R m j * skewKernelRootAux R m (i - j)) *
          skewKernelRootAux R m (k - i) = PowerSeries.coeff k (w ^ 3) := fun {m k} hkm ↦ by
    rw [show w ^ 3 = w ^ 2 * w by ring, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [hsq (by omega), skewKernelRootAux_eq_of_le R (by omega), ← coeff_skewKernelRoot]
  have hrec : w - 1 = PowerSeries.X * (-w + w ^ 2 + PowerSeries.X * w ^ 2 +
      PowerSeries.X ^ 2 * (w ^ 2 - w ^ 3) +
      PowerSeries.X ^ 3 * (w ^ 3 - w ^ 2 - w ^ 2)) := by
    ext n; cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, w]
    | succ m =>
      have hcw : PowerSeries.coeff (m + 1) w = skewKernelRootCoeff R (m + 1) :=
        coeff_skewKernelRoot R (m + 1)
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero,
        PowerSeries.coeff_succ_X_mul, hcw]
      dsimp only [skewKernelRootCoeff, skewKernelRootAux]
      rw [ite_eq_right (Nat.not_succ_le_self m)]
      have hcm : skewKernelRootAux R m m = PowerSeries.coeff m w := by
        rw [skewKernelRootAux_eq_of_le R le_rfl, ← coeff_skewKernelRoot]
      have hx1 : PowerSeries.coeff m (PowerSeries.X * w ^ 2) =
          if 1 ≤ m then PowerSeries.coeff (m - 1) (w ^ 2) else 0 := by
        simpa using PowerSeries.coeff_X_pow_mul' (w ^ 2) 1 m
      simp only [map_add, map_sub, map_neg, PowerSeries.coeff_X_pow_mul', hx1]
      rw [hcm, hsq le_rfl, hsq (Nat.sub_le m 1), hsq (Nat.sub_le m 2), hcb (Nat.sub_le m 2),
        hsq (Nat.sub_le m 3), hcb (Nat.sub_le m 3)]
      split_ifs <;> ring
  dsimp only [w] at hrec; linear_combination -hrec

/-- `1 - X ^ 2 * skewKernelRoot R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_sq_mul_skewKernelRoot :
    IsUnit (1 - PowerSeries.X ^ 2 * skewKernelRoot R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Section 4 factored cubic identity
`(w - 1) * (1 - X * w) * (1 - X ^ 2 * w) = X ^ 2 * w * (1 - 2 * X ^ 2 * w + X ^ 2 * w ^ 2)`. -/
theorem skewKernelRoot_factored_eq :
    (skewKernelRoot R - 1) * (1 - PowerSeries.X * skewKernelRoot R) *
        (1 - PowerSeries.X ^ 2 * skewKernelRoot R) =
      PowerSeries.X ^ 2 * skewKernelRoot R *
        (1 - 2 * PowerSeries.X ^ 2 * skewKernelRoot R +
          PowerSeries.X ^ 2 * (skewKernelRoot R) ^ 2) := by
  linear_combination -skewKernelRoot_cubic R

end SkewKernelRoot

/-- Uniqueness of `skewKernelRoot R` among formal power series solutions to the cubic kernel. -/
theorem eq_skewKernelRoot_of_cubic {R : Type*} [CommRing R] {S : R⟦X⟧}
    (h : 1 - (1 + PowerSeries.X) * S +
      PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) * S ^ 2 -
      PowerSeries.X ^ 3 * (1 - PowerSeries.X) * S ^ 3 = 0) :
    S = skewKernelRoot R := by
  let w := skewKernelRoot R
  let U : R⟦X⟧ := -(1 + PowerSeries.X) +
    PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) * (S + w) -
    PowerSeries.X ^ 3 * (1 - PowerSeries.X) * (S ^ 2 + S * w + w ^ 2)
  refine eq_of_sub_mul_unit_eq_zero (U := U)
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])) ?_
  dsimp only [U, w]; linear_combination h - skewKernelRoot_cubic R

section SkewKernelRootCoeffs

variable (R : Type*) [CommRing R]

private lemma coeff_skewKernelRoot_eq_intCast (n : ℕ) :
    PowerSeries.coeff n (skewKernelRoot R) = (skewKernelRootCoeff ℤ n : R) := by
  have hmap : PowerSeries.map (Int.castRingHom R) (skewKernelRoot ℤ) = skewKernelRoot R := by
    refine eq_skewKernelRoot_of_cubic ?_
    have hc := congrArg (PowerSeries.map (Int.castRingHom R)) (skewKernelRoot_cubic ℤ)
    simpa only [map_zero, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.map_X] using hc
  rw [← hmap, PowerSeries.coeff_map, coeff_skewKernelRoot, Int.coe_castRingHom]

/-- Degree-`1` coefficient of `skewKernelRoot R`. -/
theorem coeff_one_skewKernelRoot : PowerSeries.coeff 1 (skewKernelRoot R) = 0 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 1 = 0)]; simp
/-- Degree-`2` coefficient of `skewKernelRoot R`. -/
theorem coeff_two_skewKernelRoot : PowerSeries.coeff 2 (skewKernelRoot R) = 1 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 2 = 1)]; simp
/-- Degree-`3` coefficient of `skewKernelRoot R`. -/
theorem coeff_three_skewKernelRoot : PowerSeries.coeff 3 (skewKernelRoot R) = 1 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 3 = 1)]; simp
/-- Degree-`4` coefficient of `skewKernelRoot R`. -/
theorem coeff_four_skewKernelRoot : PowerSeries.coeff 4 (skewKernelRoot R) = 2 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 4 = 2)]; simp
/-- Degree-`5` coefficient of `skewKernelRoot R`. -/
theorem coeff_five_skewKernelRoot : PowerSeries.coeff 5 (skewKernelRoot R) = 4 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 5 = 4)]; simp
/-- Degree-`6` coefficient of `skewKernelRoot R`. -/
theorem coeff_six_skewKernelRoot : PowerSeries.coeff 6 (skewKernelRoot R) = 9 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 6 = 9)]; simp
/-- Degree-`7` coefficient of `skewKernelRoot R`. -/
theorem coeff_seven_skewKernelRoot : PowerSeries.coeff 7 (skewKernelRoot R) = 19 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 7 = 19)]; simp
/-- Degree-`8` coefficient of `skewKernelRoot R`. -/
theorem coeff_eight_skewKernelRoot : PowerSeries.coeff 8 (skewKernelRoot R) = 45 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 8 = 45)]; simp
/-- Degree-`9` coefficient of `skewKernelRoot R`. -/
theorem coeff_nine_skewKernelRoot : PowerSeries.coeff 9 (skewKernelRoot R) = 103 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 9 = 103)]; simp
/-- Degree-`10` coefficient of `skewKernelRoot R`. -/
theorem coeff_ten_skewKernelRoot : PowerSeries.coeff 10 (skewKernelRoot R) = 246 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 10 = 246)]; simp
/-- Degree-`11` coefficient of `skewKernelRoot R`. -/
theorem coeff_eleven_skewKernelRoot : PowerSeries.coeff 11 (skewKernelRoot R) = 586 := by
  rw [coeff_skewKernelRoot_eq_intCast, (by decide : skewKernelRootCoeff ℤ 11 = 586)]; simp
end SkewKernelRootCoeffs

/-! ### 4. Section 4 Paper Quadratic Root `paperSkewRootSub` and Formula Series -/

section PaperSkewRoot

/-- Discriminant `4 * X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 - 2 * X + 1` (`main.tex`, line 594). -/
noncomputable def paperSkewDisc (R : Type*) [CommRing R] : R⟦X⟧ :=
  4 * PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1

theorem paperSkewDisc_def (R : Type*) [CommRing R] : paperSkewDisc R =
    4 * PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 -
      2 * PowerSeries.X + 1 := rfl

@[simp, grind =]
theorem constantCoeff_paperSkewDisc (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (paperSkewDisc R) = 1 := by simp [paperSkewDisc_def]

private lemma coeff_one_paperSkewDisc (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (paperSkewDisc R) = -2 := by
  have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat PowerSeries.C 2).symm
  have h3 : (3 : R⟦X⟧) = PowerSeries.C (3 : R) := (map_ofNat PowerSeries.C 3).symm
  have h4 : (4 : R⟦X⟧) = PowerSeries.C (4 : R) := (map_ofNat PowerSeries.C 4).symm
  simp [paperSkewDisc_def, h2, h3, h4, PowerSeries.coeff_X_pow]

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The canonical formal square root of `paperSkewDisc R` squares to `paperSkewDisc R`. -/
@[simp, grind =]
theorem posSqrt_paperSkewDisc_sq :
    (PowerSeries.posSqrt (paperSkewDisc R)) ^ 2 = paperSkewDisc R :=
  PowerSeries.posSqrt_sq (constantCoeff_paperSkewDisc R)

/-- Formal power series root
$s_2(z) = \frac{-2z^2 + z + 1 - \sqrt{4z^4 - 4z^3 - 3z^2 - 2z + 1}}{2z} \in R[\![X]\!]$
of Section 4 (`main.tex`, line 594). -/
noncomputable def paperSkewRootSub : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ⅟(2 : R) * PowerSeries.coeff (n + 1)
    (-2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 - PowerSeries.posSqrt (paperSkewDisc R))

theorem paperSkewRootSub_def : paperSkewRootSub R = PowerSeries.mk fun n ↦
    ⅟(2 : R) * PowerSeries.coeff (n + 1)
      (-2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 - PowerSeries.posSqrt (paperSkewDisc R)) := rfl

theorem coeff_paperSkewRootSub (n : ℕ) : PowerSeries.coeff n (paperSkewRootSub R) =
    ⅟(2 : R) * PowerSeries.coeff (n + 1)
      (-2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 - PowerSeries.posSqrt (paperSkewDisc R)) :=
  PowerSeries.coeff_mk n _

/-- Clearing `2 * X` in the radical definition of `paperSkewRootSub R`. -/
theorem two_mul_X_mul_paperSkewRootSub : 2 * PowerSeries.X * paperSkewRootSub R =
    -2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 - PowerSeries.posSqrt (paperSkewDisc R) :=
  two_mul_X_mul_mk_half (by simp)

@[simp, grind =]
theorem constantCoeff_paperSkewRootSub : PowerSeries.constantCoeff (paperSkewRootSub R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_paperSkewRootSub, Nat.zero_add]
  have h2 : (-2 : R⟦X⟧) = PowerSeries.C (-2 : R) := by rw [map_neg, map_ofNat]
  have hc1 : PowerSeries.coeff 1 (-2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 : R⟦X⟧) = 1 := by
    simp [h2, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rw [map_sub, hc1, PowerSeries.coeff_one_posSqrt, coeff_one_paperSkewDisc]
  linear_combination (1 + ⅟(2 : R)) * invOf_mul_self (2 : R)

@[simp]
theorem coeff_zero_paperSkewRootSub : PowerSeries.coeff 0 (paperSkewRootSub R) = 1 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `paperSkewRootSub R` is a unit in `R⟦X⟧`. -/
theorem isUnit_paperSkewRootSub : IsUnit (paperSkewRootSub R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- `1 - X * paperSkewRootSub R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_mul_paperSkewRootSub :
    IsUnit (1 - PowerSeries.X * paperSkewRootSub R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- `paperSkewRootSub R` satisfies `X * s₂ ^ 2 + (2 * X ^ 2 - X - 1) * s₂ + 1 = 0`
(`main.tex`, line 591). -/
theorem paperSkewRootSub_quadratic : PowerSeries.X * (paperSkewRootSub R) ^ 2 +
    (2 * PowerSeries.X ^ 2 - PowerSeries.X - 1) * paperSkewRootSub R + 1 = 0 := by
  refine eq_zero_of_four_mul_X_mul_eq_zero ?_
  have hrad : -2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 -
      2 * PowerSeries.X * paperSkewRootSub R = PowerSeries.posSqrt (paperSkewDisc R) := by
    linear_combination -two_mul_X_mul_paperSkewRootSub R
  have hsq : (-2 * PowerSeries.X ^ 2 + PowerSeries.X + 1 -
      2 * PowerSeries.X * paperSkewRootSub R) ^ 2 = paperSkewDisc R := by
    rw [hrad, posSqrt_paperSkewDisc_sq]
  rw [paperSkewDisc_def] at hsq; linear_combination hsq

/-- Factored telescoping form `(s₂ - 1) * (1 - X * s₂) = 2 * X ^ 2 * s₂`. -/
theorem paperSkewRootSub_sub_one_mul_one_sub_X_mul :
    (paperSkewRootSub R - 1) * (1 - PowerSeries.X * paperSkewRootSub R) =
      2 * PowerSeries.X ^ 2 * paperSkewRootSub R := by
  linear_combination -paperSkewRootSub_quadratic R

/-- Closed-form level-`k` formal power series
$z^k s_2^{k+1}(1 - z^2 - z s_2)/(1 - z s_2) \in R[\![X]\!]$ (`main.tex`, line 611). -/
noncomputable def paperSkewFormulaSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.X ^ k * (paperSkewRootSub R) ^ (k + 1) *
    (1 - PowerSeries.X ^ 2 - PowerSeries.X * paperSkewRootSub R) *
    (↑((isUnit_one_sub_X_mul_paperSkewRootSub R).unit⁻¹) : R⟦X⟧)

theorem paperSkewFormulaSeries_def (k : ℕ) : paperSkewFormulaSeries R k =
    PowerSeries.X ^ k * (paperSkewRootSub R) ^ (k + 1) *
      (1 - PowerSeries.X ^ 2 - PowerSeries.X * paperSkewRootSub R) *
      (↑((isUnit_one_sub_X_mul_paperSkewRootSub R).unit⁻¹) : R⟦X⟧) := rfl

/-- Algebraic simplification `paperSkewFormulaSeries R k = C (⅟2) * X ^ k * s₂ ^ k * (1 + s₂)`. -/
theorem paperSkewFormulaSeries_eq (k : ℕ) : paperSkewFormulaSeries R k =
    PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k * (paperSkewRootSub R) ^ k *
      (1 + paperSkewRootSub R) := by
  let p := paperSkewRootSub R
  have hU := isUnit_one_sub_X_mul_paperSkewRootSub R
  have hrel : (1 + p) * (1 - PowerSeries.X * p) =
      2 * p * (1 - PowerSeries.X ^ 2 - PowerSeries.X * p) := by
    dsimp only [p]; linear_combination paperSkewRootSub_quadratic R
  have hc2 : PowerSeries.C (⅟(2 : R)) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, invOf_mul_self (2 : R), map_one]
  have hmul : PowerSeries.X ^ k * p ^ (k + 1) * (1 - PowerSeries.X ^ 2 - PowerSeries.X * p) =
      (PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k * p ^ k * (1 + p)) * (1 - PowerSeries.X * p) :=
    calc
      PowerSeries.X ^ k * p ^ (k + 1) * (1 - PowerSeries.X ^ 2 - PowerSeries.X * p)
          = (PowerSeries.C (⅟(2 : R)) * 2) * PowerSeries.X ^ k * p ^ (k + 1) *
              (1 - PowerSeries.X ^ 2 - PowerSeries.X * p) := by rw [hc2, one_mul]
      _ = PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k * p ^ k *
            (2 * p * (1 - PowerSeries.X ^ 2 - PowerSeries.X * p)) := by ring
      _ = (PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k * p ^ k * (1 + p)) *
            (1 - PowerSeries.X * p) := by rw [← hrel]; ring
  rw [paperSkewFormulaSeries_def]
  change PowerSeries.X ^ k * p ^ (k + 1) * (1 - PowerSeries.X ^ 2 - PowerSeries.X * p) *
    (↑(hU.unit⁻¹) : R⟦X⟧) = _
  rw [hmul, mul_assoc, IsUnit.mul_val_inv, mul_one]

/-- At level `k = 0`, `paperSkewFormulaSeries R 0 = C (⅟2) * (1 + paperSkewRootSub R)`. -/
theorem paperSkewFormulaSeries_zero :
    paperSkewFormulaSeries R 0 = PowerSeries.C (⅟(2 : R)) * (1 + paperSkewRootSub R) := by
  simpa using paperSkewFormulaSeries_eq R 0

private lemma coeff_paperSkewRootSub_lt_seven :
    let P : R⟦X⟧ := 1 + 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 +
      14 * PowerSeries.X ^ 5 + 34 * PowerSeries.X ^ 6
    ∀ {n : ℕ}, n < 7 → PowerSeries.coeff n (paperSkewRootSub R) = PowerSeries.coeff n P := by
  intro P n hn
  let p := paperSkewRootSub R
  let U : R⟦X⟧ := PowerSeries.X * (p + P) + (2 * PowerSeries.X ^ 2 - PowerSeries.X - 1)
  have hU : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])
  let W : R⟦X⟧ :=
    -(90 : R⟦X⟧) - 148 * PowerSeries.X - 228 * PowerSeries.X ^ 2 - 304 * PowerSeries.X ^ 3 -
      604 * PowerSeries.X ^ 4 - 952 * PowerSeries.X ^ 5 - 1156 * PowerSeries.X ^ 6
  have hdiv : (p - P) * U = PowerSeries.X ^ 7 * W := by
    have hp := paperSkewRootSub_quadratic R; dsimp only [p, U, P, W] at hp ⊢; linear_combination hp
  exact coeff_eq_of_X_pow_dvd_sub_mul_unit hU hdiv hn

/-- The linear coefficient of `paperSkewRootSub R` is `0`. -/
theorem coeff_one_paperSkewRootSub : PowerSeries.coeff 1 (paperSkewRootSub R) = 0 := by
  simpa [PowerSeries.coeff_X_pow, PowerSeries.coeff_one] using
    coeff_paperSkewRootSub_lt_seven R (n := 1) (by omega)
end PaperSkewRoot

/-- Uniqueness of `paperSkewRootSub R` among formal power series solutions to
`X * S ^ 2 + (2 * X ^ 2 - X - 1) * S + 1 = 0`. -/
theorem eq_paperSkewRootSub_of_quadratic {R : Type*} [CommRing R] [Invertible (2 : R)] {S : R⟦X⟧}
    (h : PowerSeries.X * S ^ 2 + (2 * PowerSeries.X ^ 2 - PowerSeries.X - 1) * S + 1 = 0) :
    S = paperSkewRootSub R := by
  refine eq_of_sub_mul_unit_eq_zero (U := PowerSeries.X * (S + paperSkewRootSub R) +
      (2 * PowerSeries.X ^ 2 - PowerSeries.X - 1))
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)) ?_
  linear_combination h - paperSkewRootSub_quadratic R

private lemma coeff_paperSkewZero_eval {n : ℕ} {v : ℚ} (hn : n < 7)
    (hv : PowerSeries.coeff n (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 4 +
      7 * PowerSeries.X ^ 5 + 17 * PowerSeries.X ^ 6 : ℚ⟦X⟧) = v) :
    PowerSeries.coeff n (paperSkewFormulaSeries ℚ 0) = v := by
  refine Eq.trans ?_ hv
  rw [paperSkewFormulaSeries_zero, PowerSeries.coeff_C_mul, map_add,
    coeff_paperSkewRootSub_lt_seven ℚ hn, show (⅟(2 : ℚ)) = 1 / 2 by norm_num]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp only [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, map_add]; norm_num

/-- Degree-`0` coefficient of `paperSkewFormulaSeries ℚ 0` (`main.tex`, line 616). -/
theorem coeff_zero_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 0 (paperSkewFormulaSeries ℚ 0) = 1 :=
  coeff_paperSkewZero_eval (by omega) (by simp)
/-- Degree-`1` coefficient of `paperSkewFormulaSeries ℚ 0` (`main.tex`, line 616). -/
theorem coeff_one_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 1 (paperSkewFormulaSeries ℚ 0) = 0 :=
  coeff_paperSkewZero_eval (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`2` coefficient of `paperSkewFormulaSeries ℚ 0` (`main.tex`, line 616). -/
theorem coeff_two_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 2 (paperSkewFormulaSeries ℚ 0) = 1 :=
  coeff_paperSkewZero_eval (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`3` coefficient of `paperSkewFormulaSeries ℚ 0` (`main.tex`, line 616). -/
theorem coeff_three_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 3 (paperSkewFormulaSeries ℚ 0) = 1 :=
  coeff_paperSkewZero_eval (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`4` coefficient of `paperSkewFormulaSeries ℚ 0` (`main.tex`, line 616). -/
theorem coeff_four_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 4 (paperSkewFormulaSeries ℚ 0) = 3 :=
  coeff_paperSkewZero_eval (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`5` coefficient of `paperSkewFormulaSeries ℚ 0`, equal to `7` (`main.tex`, line 616). -/
theorem coeff_five_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 5 (paperSkewFormulaSeries ℚ 0) = 7 :=
  coeff_paperSkewZero_eval (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])
/-- Degree-`6` coefficient of `paperSkewFormulaSeries ℚ 0` (`main.tex`, line 616). -/
theorem coeff_six_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 6 (paperSkewFormulaSeries ℚ 0) = 17 :=
  coeff_paperSkewZero_eval (by omega) (by simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one])

section PaperSkewLaurent
variable (K : Type*) [Field K] [CharZero K]

/-- Regular Laurent series root
$s_2(z) = \frac{-2z^2 + z + 1 - \sqrt{4z^4 - 4z^3 - 3z^2 - 2z + 1}}{2z} \in K(\!(X)\!)$ (`main.tex`,
line 594). -/
noncomputable def paperSkewLaurentRootSub : K⸨X⸩ :=
  (-2 * (laurentZ K) ^ 2 + laurentZ K + 1 -
      ((PowerSeries.posSqrt (paperSkewDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K)

theorem paperSkewLaurentRootSub_def : paperSkewLaurentRootSub K =
    (-2 * (laurentZ K) ^ 2 + laurentZ K + 1 -
      ((PowerSeries.posSqrt (paperSkewDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K) := rfl

@[simp, grind =]
theorem coe_paperSkewRootSub :
    ((paperSkewRootSub K : K⟦X⟧) : K⸨X⸩) = paperSkewLaurentRootSub K := by
  rw [paperSkewLaurentRootSub_def, eq_div_iff (two_mul_laurentZ_ne_zero K), laurentZ_def]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (two_mul_X_mul_paperSkewRootSub K)
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat] at h
  linear_combination h

/-- `paperSkewLaurentRootSub K` is nonzero in `K⸨X⸩`. -/
theorem paperSkewLaurentRootSub_ne_zero : paperSkewLaurentRootSub K ≠ 0 := by
  rw [← coe_paperSkewRootSub]; exact fun h ↦ (isUnit_paperSkewRootSub K).ne_zero
    ((coe_powerSeries_injective K) (by simpa only [PowerSeries.coe_zero] using h))

/-- Singular Laurent series root $s_1(z) = \frac{1}{z s_2(z)} \in K(\!(X)\!)$ (`main.tex`,
line 594). -/
noncomputable def paperSkewLaurentRootAdd : K⸨X⸩ := 1 / (laurentZ K * paperSkewLaurentRootSub K)

theorem paperSkewLaurentRootAdd_def :
    paperSkewLaurentRootAdd K = 1 / (laurentZ K * paperSkewLaurentRootSub K) := rfl

/-- Radical expression $s_1(z) = \frac{-2z^2 + z + 1 + \sqrt{4z^4 - 4z^3 - 3z^2 - 2z + 1}}{2z}$. -/
theorem paperSkewLaurentRootAdd_eq_div : paperSkewLaurentRootAdd K =
    (-2 * (laurentZ K) ^ 2 + laurentZ K + 1 +
      ((PowerSeries.posSqrt (paperSkewDisc K) : K⟦X⟧) : K⸨X⸩)) / (2 * laurentZ K) := by
  have hz := laurentZ_ne_zero K; have h2 := two_laurent_ne_zero K
  have hs2 := paperSkewLaurentRootSub_ne_zero K
  have hsq : (((PowerSeries.posSqrt (paperSkewDisc K) : K⟦X⟧) : K⸨X⸩)) ^ 2 =
      4 * (laurentZ K) ^ 4 - 4 * (laurentZ K) ^ 3 - 3 * (laurentZ K) ^ 2 - 2 * laurentZ K + 1 := by
    have hp := congrArg (HahnSeries.ofPowerSeries ℤ K) (posSqrt_paperSkewDisc_sq K)
    conv_rhs at hp => rw [paperSkewDisc_def]
    simpa only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, ← laurentZ_def] using hp
  rw [paperSkewLaurentRootAdd_def, div_eq_iff (mul_ne_zero hz hs2), eq_comm,
    paperSkewLaurentRootSub_def]
  field_simp [hz, h2]; linear_combination -hsq

/-- Vieta product relation `s₁ * s₂ = 1 / z` for the Section 4 Laurent roots. -/
theorem paperSkewLaurentRootAdd_mul_sub :
    paperSkewLaurentRootAdd K * paperSkewLaurentRootSub K = 1 / laurentZ K := by
  rw [paperSkewLaurentRootAdd_def]
  have hz := laurentZ_ne_zero K; have hs2 := paperSkewLaurentRootSub_ne_zero K; field_simp [hz, hs2]

/-- Vieta sum relation `s₁ + s₂ = (-2 * z ^ 2 + z + 1) / z` for the Section 4 Laurent roots. -/
theorem paperSkewLaurentRootAdd_add_sub : paperSkewLaurentRootAdd K + paperSkewLaurentRootSub K =
    (-2 * (laurentZ K) ^ 2 + laurentZ K + 1) / laurentZ K := by
  rw [paperSkewLaurentRootAdd_eq_div, paperSkewLaurentRootSub_def]
  have hz := laurentZ_ne_zero K; have h2 := two_laurent_ne_zero K; field_simp [hz, h2]; ring

/-- `paperSkewLaurentRootAdd K` is nonzero in `K⸨X⸩`. -/
theorem paperSkewLaurentRootAdd_ne_zero : paperSkewLaurentRootAdd K ≠ 0 := by
  rw [paperSkewLaurentRootAdd_def]
  exact one_div_ne_zero (mul_ne_zero (laurentZ_ne_zero K) (paperSkewLaurentRootSub_ne_zero K))

/-- `1 - z * paperSkewLaurentRootSub K` is nonzero in `K⸨X⸩`. -/
theorem one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero :
    1 - laurentZ K * paperSkewLaurentRootSub K ≠ 0 := by
  rw [← coe_paperSkewRootSub, laurentZ_def, ← PowerSeries.coe_mul, ← PowerSeries.coe_one,
    ← PowerSeries.coe_sub]
  exact fun h ↦ (isUnit_one_sub_X_mul_paperSkewRootSub K).ne_zero
    ((coe_powerSeries_injective K) (by simpa only [PowerSeries.coe_zero] using h))
end PaperSkewLaurent

/-- Bivariate Section 4 quadratic kernel factorization over `LaurentSeries (K⸨X⸩)`. -/
theorem paperSkewLaurent_bivariate_kernel_factorization {K : Type*} [Field K] [CharZero K]
    (u : LaurentSeries (K⸨X⸩)) :
    (HahnSeries.C (laurentZ K)) * u ^ 2 + 2 * (HahnSeries.C (laurentZ K)) ^ 2 * u -
        (HahnSeries.C (laurentZ K)) * u - u + 1 =
      (HahnSeries.C (laurentZ K)) * (u - HahnSeries.C (paperSkewLaurentRootAdd K)) *
        (u - HahnSeries.C (paperSkewLaurentRootSub K)) := by
  have hz := laurentZ_ne_zero K
  have hsum := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩))
    (show laurentZ K * (paperSkewLaurentRootAdd K + paperSkewLaurentRootSub K) =
      -2 * (laurentZ K) ^ 2 + laurentZ K + 1 by
        rw [paperSkewLaurentRootAdd_add_sub, mul_div_cancel₀ _ hz])
  have hprod := congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩))
    (show laurentZ K * (paperSkewLaurentRootAdd K * paperSkewLaurentRootSub K) = 1 by
      rw [paperSkewLaurentRootAdd_mul_sub, mul_one_div_cancel hz])
  simp only [map_mul, map_add, map_neg, map_pow, map_one, map_ofNat] at hsum hprod
  linear_combination u * hsum - hprod

end Papers.arxiv_2202_10205
