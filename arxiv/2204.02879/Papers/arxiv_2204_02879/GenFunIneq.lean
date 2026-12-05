module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2204_02879.GenFunIneqDif

import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Generating-Function Proof of $\sum \mathrm{mod}'_d \le \sum \mathrm{dif}_d$ (Theorem `thm:ineq`)

This module completes Section 3.1 (`main.tex:595-675`) of Lin--Xiong--Yan (`arXiv:2204.02879`)
under standard Lean axioms:

- **Derivative identities (`eq:nmod1`, `eq:difd1`)**: `sumModComplPeriSeries_eq` and
  `sumDifPeriSeries_eq`, together with the difference factorization
  `sumDifPeriSeries_sub_sumModComplPeriSeries` via `Delta d`.
- **Coefficientwise positivity (`lem:bino`, `thm:ration`)**: `NonnegCoeffs`, `SeriesLe`,
  `lem_bino`, `nonnegCoeffs_Delta`, initial coefficients for `Delta 0`..`Delta 4`, and
  closed-form binomial-sum formulas `coeff_Delta_two`, `coeff_Delta_three`, `coeff_Delta_four`.
- **Theorem `thm:ineq`**: generating-function proof `sum_modComplCount_le_sum_difCount_gf`.

## Source correspondence

Corresponds to Section 3.1 (`main.tex:595-675`, Lemma `lem:bino`, Theorem `thm:ration`, and the
analytic proof of Theorem `thm:ineq`) of `arXiv:2204.02879`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

private theorem ps_eq_mul_invOfUnit_left {R : Type*} [CommRing R] (a : PowerSeries R)
    {b c : PowerSeries R} (u : Rˣ) (hab : a * b = c)
    (ha : PowerSeries.constantCoeff a = u) : b = c * PowerSeries.invOfUnit a u := by
  calc b = b * (a * PowerSeries.invOfUnit a u) := by
          rw [PowerSeries.mul_invOfUnit a u ha, mul_one]
    _ = c * PowerSeries.invOfUnit a u := by rw [← mul_assoc, mul_comm b a, hab]

private theorem ps_invOfUnit_eq {R : Type*} [CommRing R] (a : PowerSeries R) {b : PowerSeries R}
    (u : Rˣ) (hab : a * b = 1) (ha : PowerSeries.constantCoeff a = u) :
    PowerSeries.invOfUnit a u = b := by
  calc PowerSeries.invOfUnit a u
      = PowerSeries.invOfUnit a u * (a * b) := by rw [hab, mul_one]
    _ = b := by rw [← mul_assoc, PowerSeries.invOfUnit_mul a u ha, one_mul]

/-! ### Derivative-at-`t = 1` identities (`eq:nmod1`, `eq:difd1`) & `Delta d` -/

/-- Perimeter generating series of total $\mathrm{mod}'_d(\lambda)$ over $\mathcal{H}_n$. -/
def sumModComplPeriSeries (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, (modComplCount d lam.2 : ℤ)

theorem sumModComplPeriSeries_def (d : ℕ) :
    sumModComplPeriSeries d = PowerSeries.mk (fun n ↦
      if n = 0 then 0 else ∑ lam ∈ H n, (modComplCount d lam.2 : ℤ)) := by rfl

@[simp]
theorem coeff_sumModComplPeriSeries (d n : ℕ) :
    PowerSeries.coeff n (sumModComplPeriSeries d) =
      if n = 0 then 0 else ∑ lam ∈ H n, (modComplCount d lam.2 : ℤ) := by
  rw [sumModComplPeriSeries_def, PowerSeries.coeff_mk]

/-- Perimeter generating series of total $\mathrm{dif}_d(\lambda)$ over $\mathcal{H}_n$. -/
def sumDifPeriSeries (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, (difCount d lam.2 : ℤ)

theorem sumDifPeriSeries_def (d : ℕ) :
    sumDifPeriSeries d = PowerSeries.mk (fun n ↦
      if n = 0 then 0 else ∑ lam ∈ H n, (difCount d lam.2 : ℤ)) := by rfl

@[simp]
theorem coeff_sumDifPeriSeries (d n : ℕ) :
    PowerSeries.coeff n (sumDifPeriSeries d) =
      if n = 0 then 0 else ∑ lam ∈ H n, (difCount d lam.2 : ℤ) := by
  rw [sumDifPeriSeries_def, PowerSeries.coeff_mk]

private theorem coeff_one_mul_ps (a b : PowerSeries ℤ) :
    PowerSeries.coeff 1 (a * b) =
      PowerSeries.constantCoeff a * PowerSeries.coeff 1 b +
        PowerSeries.coeff 1 a * PowerSeries.constantCoeff b := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide), ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem coeff_one_one_add_X_pow (k : ℕ) :
    PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ) ^ k) = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, coeff_one_mul_ps, ih]; simp [map_pow, add_comm]

private noncomputable def eval1 : PowerSeries (PowerSeries ℤ) →+* PowerSeries ℤ :=
  PowerSeries.map PowerSeries.constantCoeff

private noncomputable def deriv1 (F : PowerSeries (PowerSeries ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff 1 (PowerSeries.coeff n F)

private theorem deriv1_one : deriv1 1 = 0 := by
  ext n; simp only [deriv1, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
  split_ifs <;> simp

private theorem deriv1_add (F G : PowerSeries (PowerSeries ℤ)) :
    deriv1 (F + G) = deriv1 F + deriv1 G := by ext n; simp [deriv1]

private theorem deriv1_sub (F G : PowerSeries (PowerSeries ℤ)) :
    deriv1 (F - G) = deriv1 F - deriv1 G := by ext n; simp [deriv1]

private theorem deriv1_X : deriv1 PowerSeries.X = 0 := by
  ext n; simp only [deriv1, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  by_cases hn : n = 1 <;> simp [hn]

private theorem deriv1_C (a : PowerSeries ℤ) :
    deriv1 (PowerSeries.C a) = PowerSeries.C (PowerSeries.coeff 1 a) := by
  ext n; simp only [deriv1, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> simp [hn]

private theorem deriv1_mul (F G : PowerSeries (PowerSeries ℤ)) :
    deriv1 (F * G) = eval1 F * deriv1 G + deriv1 F * eval1 G := by
  ext n; simp only [deriv1, eval1, map_add]
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, coeff_one_mul_ps,
    Finset.sum_add_distrib]

private theorem deriv1_pow (F : PowerSeries (PowerSeries ℤ)) (k : ℕ) :
    deriv1 (F ^ k) = (k : PowerSeries ℤ) * eval1 F ^ (k - 1) * deriv1 F := by
  induction k with
  | zero => simp [deriv1_one]
  | succ k ih =>
    rw [pow_succ, deriv1_mul, ih, map_pow, Nat.add_sub_cancel]
    cases k with | zero => simp | succ k => push_cast; ring

private theorem deriv1_X_pow (m : ℕ) : deriv1 (PowerSeries.X ^ m) = 0 := by
  rw [deriv1_pow, deriv1_X, mul_zero]

/-- **Equation `eq:difd1` (`main.tex:609`)**: generating series identity for total `dif_d`. -/
theorem sumDifPeriSeries_eq {d : ℕ} (hd : 1 ≤ d) :
    (1 - 2 * PowerSeries.X) ^ 2 * sumDifPeriSeries d =
      PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ d) := by
  let T : PowerSeries ℤ := 1 + PowerSeries.X
  have hT0 : PowerSeries.constantCoeff T = 1 := by simp [T]
  have hT1 : PowerSeries.coeff 1 T = 1 := by simp [T]
  have hid := difPeriSeries_mul_denom hd T
  have hevD : eval1 (1 - PowerSeries.X - PowerSeries.C T * PowerSeries.X *
      (1 - PowerSeries.X ^ d) - PowerSeries.X ^ (d + 1)) = 1 - 2 * PowerSeries.X := by
    simp only [eval1, map_sub, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, hT0]
    rw [one_mul, pow_succ']; ring
  have hevF_mul : eval1 (difPeriSeries d T) * (1 - 2 * PowerSeries.X) = PowerSeries.X := by
    have h := congrArg eval1 hid
    rwa [map_mul, hevD, show eval1 PowerSeries.X = PowerSeries.X by simp [eval1]] at h
  have hdF : deriv1 (difPeriSeries d T) = sumDifPeriSeries d := by
    ext n; simp only [deriv1, sumDifPeriSeries, PowerSeries.coeff_mk, coeff_difPeriSeries]
    split_ifs
    · simp
    · rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ coeff_one_one_add_X_pow _
  have hdCT : deriv1 (PowerSeries.C T * PowerSeries.X * (1 - PowerSeries.X ^ d)) =
      PowerSeries.X * (1 - PowerSeries.X ^ d) := by
    rw [deriv1_mul, deriv1_sub, deriv1_one, deriv1_X_pow d, sub_zero, mul_zero, zero_add,
      deriv1_mul, deriv1_X, mul_zero, zero_add, deriv1_C, hT1]; simp [eval1]
  have hdD : deriv1 (1 - PowerSeries.X - PowerSeries.C T * PowerSeries.X *
      (1 - PowerSeries.X ^ d) - PowerSeries.X ^ (d + 1)) =
      - PowerSeries.X * (1 - PowerSeries.X ^ d) := by
    rw [deriv1_sub, deriv1_sub, deriv1_sub, deriv1_one, deriv1_X, sub_zero, hdCT,
      deriv1_X_pow (d + 1), sub_zero]; ring
  have hderiv := congrArg deriv1 hid
  rw [deriv1_mul, deriv1_X, hevD, hdD, hdF] at hderiv
  have hmul := congrArg (· * (1 - 2 * PowerSeries.X)) hderiv
  rw [zero_mul] at hmul
  have hsum : (1 - 2 * PowerSeries.X) ^ 2 * sumDifPeriSeries d =
      (eval1 (difPeriSeries d T) * (1 - 2 * PowerSeries.X)) *
        (PowerSeries.X * (1 - PowerSeries.X ^ d)) := by linear_combination hmul
  rw [hsum, hevF_mul]; ring

private theorem sumModComplPeriSeries_eq_aux {d : ℕ} (hd : 1 ≤ d)
    (M : PowerSeries (PowerSeries ℤ)) (T : PowerSeries ℤ)
    (hT0 : PowerSeries.constantCoeff T = 1) (hT1 : PowerSeries.coeff 1 T = 1)
    (hdM : deriv1 M = sumModComplPeriSeries d)
    (hid : M * ((1 - PowerSeries.X - PowerSeries.C T * PowerSeries.X) *
        ((1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1) +
          PowerSeries.X ^ (d + 1))) =
      PowerSeries.X * (PowerSeries.C T * PowerSeries.X ^ (d + 1) +
        (1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1))) :
    (1 - 2 * PowerSeries.X) ^ 2 * (PowerSeries.X ^ (d + 1) - (1 - PowerSeries.X) ^ (d + 1)) *
        sumModComplPeriSeries d =
      PowerSeries.X * (1 - PowerSeries.X) *
        (PowerSeries.X ^ (d + 1) - PowerSeries.X * (1 - PowerSeries.X) ^ d) := by
  let A : PowerSeries (PowerSeries ℤ) := 1 - PowerSeries.X - PowerSeries.C T * PowerSeries.X
  let B : PowerSeries (PowerSeries ℤ) :=
    (1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1) + PowerSeries.X ^ (d + 1)
  let B_eval : PowerSeries ℤ := PowerSeries.X ^ (d + 1) - (1 - PowerSeries.X) ^ (d + 1)
  have hevA : eval1 A = 1 - 2 * PowerSeries.X := by
    simp only [A, eval1, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, hT0]; ring
  have hevB : eval1 B = B_eval := by
    simp only [B, B_eval, eval1, map_add, map_mul, map_pow, map_sub, map_one, PowerSeries.map_C,
      PowerSeries.map_X, hT0]; rw [one_mul, pow_succ']; ring
  have hevM_mul : eval1 M * (1 - 2 * PowerSeries.X) = PowerSeries.X := by
    have h := congrArg eval1 hid
    have hevN : eval1 (PowerSeries.X * (PowerSeries.C T * PowerSeries.X ^ (d + 1) +
        (1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1))) =
        PowerSeries.X * B_eval := by
      simp only [B_eval, eval1, map_mul, map_add, map_pow, map_sub, map_one, PowerSeries.map_C,
        PowerSeries.map_X, hT0]; rw [one_mul, pow_succ']; ring
    rw [map_mul, map_mul] at h; change eval1 M * (eval1 A * eval1 B) = _ at h
    rw [hevA, hevB, hevN] at h
    have h1 := ps_eq_mul_invOfUnit_left B_eval (-1)
      (by rw [mul_comm B_eval, mul_assoc, h] :
        B_eval * (eval1 M * (1 - 2 * PowerSeries.X)) = PowerSeries.X * B_eval)
      (by simp [B_eval])
    rwa [mul_assoc, PowerSeries.mul_invOfUnit B_eval (-1) (by simp [B_eval]), mul_one] at h1
  have hdCT : deriv1 (PowerSeries.C T * PowerSeries.X) = PowerSeries.X := by
    rw [deriv1_mul, deriv1_X, mul_zero, zero_add, deriv1_C, hT1]; simp [eval1]
  have hdA : deriv1 A = -PowerSeries.X := by
    simp only [A]; rw [deriv1_sub, deriv1_sub, deriv1_one, deriv1_X, hdCT]; ring
  have hdPow : deriv1 ((1 - PowerSeries.C T * PowerSeries.X) ^ d) =
      - (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ (d - 1) := by
    rw [deriv1_pow, deriv1_sub, deriv1_one, hdCT, zero_sub,
      show eval1 (1 - PowerSeries.C T * PowerSeries.X) = 1 - PowerSeries.X by simp [eval1, hT0]]
    ring
  have hdB : deriv1 B = (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ d := by
    simp only [B]; rw [deriv1_add, deriv1_X_pow (d + 1), add_zero, deriv1_mul,
      show deriv1 (PowerSeries.X - 1 : PowerSeries (PowerSeries ℤ)) = 0 by
        rw [deriv1_sub, deriv1_X, deriv1_one, sub_zero],
      mul_zero, zero_add, hdPow,
      show eval1 (PowerSeries.X - 1 : PowerSeries (PowerSeries ℤ)) = PowerSeries.X - 1 by
        simp [eval1]]
    calc (- (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ (d - 1)) *
          (PowerSeries.X - 1)
        = (d : PowerSeries ℤ) * PowerSeries.X * ((1 - PowerSeries.X) ^ (d - 1) *
            (1 - PowerSeries.X)) := by ring
      _ = (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel hd]
  have hdN : deriv1 (PowerSeries.X * (PowerSeries.C T * PowerSeries.X ^ (d + 1) +
        (1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1))) =
      PowerSeries.X * (PowerSeries.X ^ (d + 1) +
        (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ d) := by
    have hd_sub : deriv1 ((1 - PowerSeries.C T * PowerSeries.X) ^ d * (PowerSeries.X - 1)) =
        (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ d := by
      have h := hdB; simp only [B] at h; rwa [deriv1_add, deriv1_X_pow (d + 1), add_zero] at h
    rw [deriv1_mul, deriv1_X, zero_mul, add_zero, deriv1_add, deriv1_mul, deriv1_X_pow (d + 1),
      mul_zero, zero_add, deriv1_C, hT1, hd_sub]; simp [eval1]
  have hderiv := congrArg deriv1 hid
  change deriv1 (M * (A * B)) = _ at hderiv
  rw [deriv1_mul, deriv1_mul, map_mul eval1 A B, hdM, hevA, hevB, hdA, hdB, hdN] at hderiv
  have hmul := congrArg (· * (1 - 2 * PowerSeries.X)) hderiv
  set D_eval : PowerSeries ℤ := (d : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) ^ d
  have hsolve : (1 - 2 * PowerSeries.X) ^ 2 * B_eval * sumModComplPeriSeries d =
      PowerSeries.X * (PowerSeries.X ^ (d + 1) + D_eval) * (1 - 2 * PowerSeries.X) -
        (eval1 M * (1 - 2 * PowerSeries.X)) * ((1 - 2 * PowerSeries.X) * D_eval -
          PowerSeries.X * B_eval) := by linear_combination hmul
  rw [hevM_mul] at hsolve
  change (1 - 2 * PowerSeries.X) ^ 2 * B_eval * sumModComplPeriSeries d = _
  rw [hsolve]; dsimp only [B_eval]; rw [pow_succ (1 - PowerSeries.X : PowerSeries ℤ) d]; ring

/-- **Equation `eq:nmod1` (`main.tex:605`)**: generating series identity for total `mod'_d`. -/
theorem sumModComplPeriSeries_eq {d : ℕ} (hd : 1 ≤ d) :
    (1 - 2 * PowerSeries.X) ^ 2 * (PowerSeries.X ^ (d + 1) - (1 - PowerSeries.X) ^ (d + 1)) *
        sumModComplPeriSeries d =
      PowerSeries.X * (1 - PowerSeries.X) *
        (PowerSeries.X ^ (d + 1) - PowerSeries.X * (1 - PowerSeries.X) ^ d) := by
  let T : PowerSeries ℤ := 1 + PowerSeries.X
  have hdM : deriv1 (modComplPeriSeries d T) = sumModComplPeriSeries d := by
    ext n; simp only [deriv1, sumModComplPeriSeries, PowerSeries.coeff_mk, coeff_modComplPeriSeries]
    split_ifs
    · simp
    · rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ coeff_one_one_add_X_pow _
  exact sumModComplPeriSeries_eq_aux hd (modComplPeriSeries d T) T (by simp [T]) (by simp [T])
    hdM (modComplPeriSeries_mul_denom hd T)

/-- The difference rational power series $\Delta_d(x) = \frac{1}{(1-x)^{d+1} - x^{d+1}} -
\frac{1}{1 - 2x}$ (`main.tex:625`). -/
noncomputable def Delta (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)) 1 -
    PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1

theorem Delta_def (d : ℕ) :
    Delta d =
      PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)) 1 -
        PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1 := by rfl

/-- Difference identity (`main.tex:613, 617`): `sumDifPeriSeries d - sumModComplPeriSeries d =
X ^ (d + 2) * (1 - 2 * X)⁻¹ * Delta d`. -/
theorem sumDifPeriSeries_sub_sumModComplPeriSeries {d : ℕ} (hd : 1 ≤ d) :
    sumDifPeriSeries d - sumModComplPeriSeries d =
      PowerSeries.X ^ (d + 2) * PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1 * Delta d := by
  let A : PowerSeries ℤ := 1 - 2 * PowerSeries.X
  let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)
  have hA : A * PowerSeries.invOfUnit A 1 = 1 := PowerSeries.mul_invOfUnit A 1 (by simp [A])
  have hB : B * PowerSeries.invOfUnit B 1 = 1 := PowerSeries.mul_invOfUnit B 1 (by simp [B])
  have hDif : A ^ 2 * sumDifPeriSeries d = PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ d) :=
    sumDifPeriSeries_eq hd
  have hMod : A ^ 2 * B * sumModComplPeriSeries d =
      PowerSeries.X * (1 - PowerSeries.X) *
        (PowerSeries.X * (1 - PowerSeries.X) ^ d - PowerSeries.X ^ (d + 1)) := by
    have h := sumModComplPeriSeries_eq hd; dsimp [B]; linear_combination -h
  have hpoly :
      B * (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ d)) -
          PowerSeries.X * (1 - PowerSeries.X) *
            (PowerSeries.X * (1 - PowerSeries.X) ^ d - PowerSeries.X ^ (d + 1)) =
        PowerSeries.X ^ (d + 2) * (A - B) := by
    dsimp [A, B]; rw [show d + 2 = d + 1 + 1 by ring, pow_succ PowerSeries.X (d + 1),
      pow_succ PowerSeries.X d, pow_succ (1 - PowerSeries.X) d]; ring
  have hcleared : A * (A * (B * (sumDifPeriSeries d - sumModComplPeriSeries d))) =
      PowerSeries.X ^ (d + 2) * (A - B) := by
    calc A * (A * (B * (sumDifPeriSeries d - sumModComplPeriSeries d)))
        = B * (A ^ 2 * sumDifPeriSeries d) - A ^ 2 * B * sumModComplPeriSeries d := by ring
      _ = _ := by rw [hDif, hMod, hpoly]
  have hDelta : Delta d = (A - B) * (PowerSeries.invOfUnit A 1 * PowerSeries.invOfUnit B 1) := by
    rw [Delta_def]
    linear_combination PowerSeries.invOfUnit A 1 * hB - PowerSeries.invOfUnit B 1 * hA
  have h1 := ps_eq_mul_invOfUnit_left A 1 hcleared (by simp [A])
  have h2 := ps_eq_mul_invOfUnit_left A 1 h1 (by simp [A])
  have h3 := ps_eq_mul_invOfUnit_left B 1 h2 (by simp [B])
  rw [h3, hDelta]; ring

/-! ### Positivity order, Lemma `lem:bino`, Theorem `thm:ration`, & `thm:ineq` -/

/-- Coefficientwise nonnegativity `0 ≤_x f` on `PowerSeries ℤ`. -/
def NonnegCoeffs (f : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, 0 ≤ PowerSeries.coeff n f

theorem nonnegCoeffs_def (f : PowerSeries ℤ) :
    NonnegCoeffs f ↔ ∀ n : ℕ, 0 ≤ PowerSeries.coeff n f := by rfl

/-- Coefficientwise partial order `g ≤_x f` on `PowerSeries ℤ` (`main.tex:638`). -/
def SeriesLe (g f : PowerSeries ℤ) : Prop :=
  NonnegCoeffs (f - g)

theorem seriesLe_def (g f : PowerSeries ℤ) : SeriesLe g f ↔ NonnegCoeffs (f - g) := by rfl
theorem seriesLe_iff (g f : PowerSeries ℤ) : SeriesLe g f ↔ NonnegCoeffs (f - g) := by rfl

theorem nonnegCoeffs_zero : NonnegCoeffs 0 := fun _ ↦ by simp
theorem nonnegCoeffs_one : NonnegCoeffs 1 := fun n ↦ by
  rw [PowerSeries.coeff_one]; split_ifs <;> omega
theorem nonnegCoeffs_X : NonnegCoeffs PowerSeries.X := fun n ↦ by
  rw [PowerSeries.coeff_X]; split_ifs <;> omega
theorem nonnegCoeffs_X_pow (k : ℕ) : NonnegCoeffs (PowerSeries.X ^ k) := fun n ↦ by
  rw [PowerSeries.coeff_X_pow]; split_ifs <;> omega
theorem nonnegCoeffs_C_of_nonneg {c : ℤ} (hc : 0 ≤ c) : NonnegCoeffs (PowerSeries.C c) :=
  fun n ↦ by rw [PowerSeries.coeff_C]; split_ifs <;> [exact hc; exact le_rfl]
theorem nonnegCoeffs_add {f g : PowerSeries ℤ} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f + g) := fun n ↦ by rw [map_add]; exact add_nonneg (hf n) (hg n)
theorem nonnegCoeffs_mul {f g : PowerSeries ℤ} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f * g) := fun n ↦ by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf x.1) (hg x.2)
theorem nonnegCoeffs_pow {f : PowerSeries ℤ} (hf : NonnegCoeffs f) (k : ℕ) :
    NonnegCoeffs (f ^ k) := by
  induction k with | zero => simpa using nonnegCoeffs_one | succ k ih =>
    rw [pow_succ]; exact nonnegCoeffs_mul ih hf
theorem nonnegCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, NonnegCoeffs (f i)) : NonnegCoeffs (∑ i ∈ s, f i) := fun n ↦ by
  rw [map_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi n

theorem nonnegCoeffs_invOfUnit_one_sub {h : PowerSeries ℤ} (hh : NonnegCoeffs h)
    (h0 : PowerSeries.constantCoeff h = 0) :
    NonnegCoeffs (PowerSeries.invOfUnit (1 - h) 1) := by
  let f := PowerSeries.invOfUnit (1 - h) 1
  have hf : f = 1 + h * f := by
    linear_combination PowerSeries.mul_invOfUnit (1 - h) 1 (by simp [h0])
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      change 0 ≤ PowerSeries.coeff 0 f
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [f]
    | succ n =>
      change 0 ≤ PowerSeries.coeff (n + 1) f
      rw [hf, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
        PowerSeries.coeff_mul]
      refine Finset.sum_nonneg fun x hx ↦ ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 = 0
      · rw [hx1, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
      · exact mul_nonneg (hh x.1) (ih x.2 (by omega))

private theorem invOfUnit_one_sub_pow (d : ℕ) :
    PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) 1 =
      (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) ^ d :=
  ps_invOfUnit_eq _ 1 (by
    rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 (by simp), one_pow]) (by simp)

theorem invOfUnit_one_sub_pow_eq_invOneSubPow (d : ℕ) :
    PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) 1 =
      (PowerSeries.invOneSubPow ℤ d).val :=
  ps_invOfUnit_eq _ 1 (by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ d, Units.inv_eq_val_inv]
    exact (PowerSeries.invOneSubPow ℤ d).inv_val) (by simp)

/-- Generalized Lemma `lem:bino`: `x^m / (1-x)^d ≤_x x / (1-x)^d` for all `1 ≤ d` and `1 ≤ m`. -/
theorem seriesLe_X_pow_mul_invOfUnit {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    SeriesLe (PowerSeries.X ^ m * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ d) 1)
      (PowerSeries.X * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ d) 1) := by
  let U : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hU : NonnegCoeffs U := nonnegCoeffs_invOfUnit_one_sub nonnegCoeffs_X (by simp)
  have hmulU : (1 - PowerSeries.X : PowerSeries ℤ) * U = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hgeom : (1 - PowerSeries.X : PowerSeries ℤ) * ∑ i ∈ Finset.range (m - 1), PowerSeries.X ^ i =
      1 - PowerSeries.X ^ (m - 1) := by
    have h := geom_sum_mul (PowerSeries.X : PowerSeries ℤ) (m - 1); linear_combination -h
  have hdiff :
      PowerSeries.X * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ d) 1 -
          PowerSeries.X ^ m * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ d) 1 =
        PowerSeries.X * (∑ i ∈ Finset.range (m - 1), PowerSeries.X ^ i) * U ^ (d - 1) := by
    rw [invOfUnit_one_sub_pow]
    calc PowerSeries.X * U ^ d - PowerSeries.X ^ m * U ^ d
        = PowerSeries.X * (1 - PowerSeries.X ^ (m - 1)) * U ^ d := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            ring
      _ = PowerSeries.X * (∑ i ∈ Finset.range (m - 1), PowerSeries.X ^ i) *
            ((1 - PowerSeries.X) * U ^ d) := by rw [← hgeom]; ring
      _ = PowerSeries.X * (∑ i ∈ Finset.range (m - 1), PowerSeries.X ^ i) * U ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
            rw [← mul_assoc (1 - PowerSeries.X), hmulU, one_mul]
  rw [seriesLe_iff, hdiff]
  exact nonnegCoeffs_mul
    (nonnegCoeffs_mul nonnegCoeffs_X (nonnegCoeffs_sum _ _ fun i _ ↦ nonnegCoeffs_X_pow i))
    (nonnegCoeffs_pow hU (d - 1))

/-- **Lemma `lem:bino` (`main.tex:642-654`)**: for `1 ≤ d`, `x^d / (1-x)^d ≤_x x / (1-x)^d`. -/
theorem lem_bino {d : ℕ} (hd : 1 ≤ d) :
    SeriesLe (PowerSeries.X ^ d * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ d) 1)
      (PowerSeries.X * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ d) 1) :=
  seriesLe_X_pow_mul_invOfUnit hd hd

/-- **Theorem `thm:ration` (`main.tex:622-628, 657-674`)**: `Delta d` has nonnegative coefficients
for every `d : ℕ`. -/
theorem nonnegCoeffs_Delta (d : ℕ) : NonnegCoeffs (Delta d) := by
  let U : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hU : NonnegCoeffs U := nonnegCoeffs_invOfUnit_one_sub nonnegCoeffs_X (by simp)
  have hmulU : (1 - PowerSeries.X : PowerSeries ℤ) * U = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  let P : ℕ → PowerSeries ℤ := fun k ↦ U ^ k - U * ∑ j ∈ Finset.range k, (PowerSeries.X * U) ^ j
  have hP : ∀ k ≥ 1, NonnegCoeffs (P k) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simpa [P] using nonnegCoeffs_zero
    | succ k hk ih =>
      have hsub : U ^ (k + 1) - PowerSeries.X * U ^ (k + 1) = U ^ k := by
        rw [pow_succ']; linear_combination U ^ k * hmulU
      have hdecomp : P (k + 1) =
          (PowerSeries.X * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ (k + 1)) 1 -
            PowerSeries.X ^ k * PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ (k + 1)) 1) +
          P k := by
        dsimp only [P]; rw [invOfUnit_one_sub_pow, Finset.sum_range_succ, mul_add, mul_pow]
        linear_combination hsub
      rw [hdecomp]
      exact nonnegCoeffs_add (seriesLe_X_pow_mul_invOfUnit (by omega : 1 ≤ k + 1) hk) ih
  let Q : PowerSeries ℤ := (PowerSeries.X * U) ^ (d + 1)
  have hQ_0 : PowerSeries.constantCoeff Q = 0 := by simp [Q, map_pow, map_mul]
  have hinvQ_nn : NonnegCoeffs (PowerSeries.invOfUnit (1 - Q) 1) :=
    nonnegCoeffs_invOfUnit_one_sub
      (nonnegCoeffs_pow (nonnegCoeffs_mul nonnegCoeffs_X hU) (d + 1)) hQ_0
  have hfac : PowerSeries.invOfUnit (1 - Q) 1 * P (d + 1) = Delta d := by
    let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)
    let A : PowerSeries ℤ := 1 - 2 * PowerSeries.X
    have hmulQ : (1 - Q) * PowerSeries.invOfUnit (1 - Q) 1 = 1 :=
      PowerSeries.mul_invOfUnit (1 - Q) 1 (by simp [hQ_0])
    have h1 : PowerSeries.invOfUnit (1 - Q) 1 * U ^ (d + 1) = PowerSeries.invOfUnit B 1 := by
      have hB_eq : B = (1 - PowerSeries.X) ^ (d + 1) * (1 - Q) := by
        dsimp only [B, Q]
        calc (1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)
            = (1 - PowerSeries.X) ^ (d + 1) -
                PowerSeries.X ^ (d + 1) * (((1 - PowerSeries.X) * U) ^ (d + 1)) := by
                rw [hmulU, one_pow, mul_one]
          _ = _ := by rw [mul_pow, mul_pow]; ring
      have hBU : B * (PowerSeries.invOfUnit (1 - Q) 1 * U ^ (d + 1)) = 1 := by
        calc B * (PowerSeries.invOfUnit (1 - Q) 1 * U ^ (d + 1))
            = (((1 - PowerSeries.X) * U) ^ (d + 1)) *
                ((1 - Q) * PowerSeries.invOfUnit (1 - Q) 1) := by rw [hB_eq, mul_pow]; ring
          _ = 1 := by rw [hmulU, hmulQ, one_pow, one_mul]
      exact (ps_invOfUnit_eq B 1 hBU (by simp [B])).symm
    have h2 : PowerSeries.invOfUnit (1 - Q) 1 *
          (U * ∑ j ∈ Finset.range (d + 1), (PowerSeries.X * U) ^ j) =
          PowerSeries.invOfUnit A 1 := by
      have hAU : A * U = 1 - PowerSeries.X * U := by dsimp only [A]; linear_combination hmulU
      have hgeom : (1 - PowerSeries.X * U) *
          ∑ j ∈ Finset.range (d + 1), (PowerSeries.X * U) ^ j = 1 - Q := by
        have h := geom_sum_mul (PowerSeries.X * U) (d + 1); dsimp only [Q]; linear_combination -h
      have hAs : A * (PowerSeries.invOfUnit (1 - Q) 1 *
          (U * ∑ j ∈ Finset.range (d + 1), (PowerSeries.X * U) ^ j)) = 1 := by
        calc _ = PowerSeries.invOfUnit (1 - Q) 1 *
              ((A * U) * ∑ j ∈ Finset.range (d + 1), (PowerSeries.X * U) ^ j) := by ring
          _ = PowerSeries.invOfUnit (1 - Q) 1 * (1 - Q) := by rw [hAU, hgeom]
          _ = 1 := by rw [mul_comm, hmulQ]
      exact (ps_invOfUnit_eq A 1 hAs (by simp [A])).symm
    rw [mul_sub, h1, h2]; rfl
  rw [← hfac]; exact nonnegCoeffs_mul hinvQ_nn (hP (d + 1) (Nat.succ_pos d))

@[simp]
theorem Delta_zero : Delta 0 = 0 := by
  rw [Delta_def, pow_one, pow_one,
    show (1 - PowerSeries.X : PowerSeries ℤ) - PowerSeries.X = 1 - 2 * PowerSeries.X by ring,
    sub_self]

@[simp]
theorem Delta_one : Delta 1 = 0 := by
  rw [Delta_def, show (1 - PowerSeries.X : PowerSeries ℤ) ^ 2 - PowerSeries.X ^ 2 =
    1 - 2 * PowerSeries.X by ring, sub_self]

private theorem coeff_eq_of_mul_le {D F G : PowerSeries ℤ} (hD : PowerSeries.constantCoeff D = 1)
    (N : ℕ) (h : ∀ k ≤ N, PowerSeries.coeff k (D * F) = PowerSeries.coeff k (D * G)) :
    ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hmul := h k hk; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hmem : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
    rw [← Finset.insert_erase hmem, Finset.sum_insert (Finset.notMem_erase _ _),
      Finset.sum_insert (Finset.notMem_erase _ _), PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hD, one_mul, one_mul] at hmul
    have hsum : ∑ x ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 D * PowerSeries.coeff x.2 F =
        ∑ x ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 D * PowerSeries.coeff x.2 G :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_erase.mp hx; have hadd := Finset.mem_antidiagonal.mp hx'.2
        have hx1 : x.1 ≠ 0 := fun h0 ↦ hx'.1 (Prod.ext h0 (by omega))
        rw [ih x.2 (by omega) (by omega)]
    linear_combination hmul - hsum

private theorem coeff_Delta_eq_of_trunc {d N : ℕ} {P E : PowerSeries ℤ}
    (hPE : (1 - 2 * PowerSeries.X) *
        ((1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)) * P =
      (1 - 2 * PowerSeries.X) - ((1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)) +
        PowerSeries.X ^ (N + 1) * E) :
    ∀ k ≤ N, PowerSeries.coeff k (Delta d) = PowerSeries.coeff k P := by
  let A : PowerSeries ℤ := 1 - 2 * PowerSeries.X
  let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)
  have hmul : (A * B) * Delta d = A - B := by
    rw [Delta_def]
    linear_combination A * (PowerSeries.mul_invOfUnit B 1 (by simp [B])) -
      B * (PowerSeries.mul_invOfUnit A 1 (by simp [A]))
  have hAB : PowerSeries.constantCoeff (A * B) = 1 := by simp [A, B]
  refine coeff_eq_of_mul_le hAB N fun k hk ↦ ?_
  have h1 : PowerSeries.coeff k (PowerSeries.X ^ (N + 1) * E) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro x hx; have hx' := Finset.mem_antidiagonal.mp hx
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_mul]
  change PowerSeries.coeff k ((A * B) * Delta d) = PowerSeries.coeff k ((A * B) * P)
  rw [hmul, hPE, map_add, h1, add_zero]

/-- Initial coefficients `1..6` of `Delta 2` (`main.tex:632`):
`Delta 2 = x + 2x^2 + 3x^3 + 5x^4 + 10x^5 + 21x^6 + ...`. -/
theorem Delta_two_coeffs :
    PowerSeries.coeff 1 (Delta 2) = 1 ∧ PowerSeries.coeff 2 (Delta 2) = 2 ∧
      PowerSeries.coeff 3 (Delta 2) = 3 ∧ PowerSeries.coeff 4 (Delta 2) = 5 ∧
      PowerSeries.coeff 5 (Delta 2) = 10 ∧ PowerSeries.coeff 6 (Delta 2) = 21 := by
  let P : PowerSeries ℤ := PowerSeries.X + 2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 +
    5 * PowerSeries.X ^ 4 + 10 * PowerSeries.X ^ 5 + 21 * PowerSeries.X ^ 6
  let E : PowerSeries ℤ := -43 + 129 * PowerSeries.X - 128 * PowerSeries.X ^ 2 +
    84 * PowerSeries.X ^ 3
  have hc := coeff_Delta_eq_of_trunc (d := 2) (N := 6) (P := P) (E := E) (by dsimp [P, E]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hc _ (by omega)]; simp [P, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

/-- Initial coefficients `1..6` of `Delta 3` (`main.tex:633`):
`Delta 3 = 2x + 6x^2 + 12x^3 + 20x^4 + 32x^5 + 56x^6 + ...`. -/
theorem Delta_three_coeffs :
    PowerSeries.coeff 1 (Delta 3) = 2 ∧ PowerSeries.coeff 2 (Delta 3) = 6 ∧
      PowerSeries.coeff 3 (Delta 3) = 12 ∧ PowerSeries.coeff 4 (Delta 3) = 20 ∧
      PowerSeries.coeff 5 (Delta 3) = 32 ∧ PowerSeries.coeff 6 (Delta 3) = 56 := by
  let P : PowerSeries ℤ := 2 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 12 * PowerSeries.X ^ 3 +
    20 * PowerSeries.X ^ 4 + 32 * PowerSeries.X ^ 5 + 56 * PowerSeries.X ^ 6
  let E : PowerSeries ℤ := -112 + 432 * PowerSeries.X - 640 * PowerSeries.X ^ 2 +
    448 * PowerSeries.X ^ 3
  have hc := coeff_Delta_eq_of_trunc (d := 3) (N := 6) (P := P) (E := E) (by dsimp [P, E]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hc _ (by omega)]; simp [P, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

/-- Initial coefficients `1..6` of `Delta 4` (`main.tex:634`):
`Delta 4 = 3x + 11x^2 + 27x^3 + 54x^4 + 95x^5 + 156x^6 + ...`. -/
theorem Delta_four_coeffs :
    PowerSeries.coeff 1 (Delta 4) = 3 ∧ PowerSeries.coeff 2 (Delta 4) = 11 ∧
      PowerSeries.coeff 3 (Delta 4) = 27 ∧ PowerSeries.coeff 4 (Delta 4) = 54 ∧
      PowerSeries.coeff 5 (Delta 4) = 95 ∧ PowerSeries.coeff 6 (Delta 4) = 156 := by
  let P : PowerSeries ℤ := 3 * PowerSeries.X + 11 * PowerSeries.X ^ 2 + 27 * PowerSeries.X ^ 3 +
    54 * PowerSeries.X ^ 4 + 95 * PowerSeries.X ^ 5 + 156 * PowerSeries.X ^ 6
  let E : PowerSeries ℤ := -257 + 1340 * PowerSeries.X - 2845 * PowerSeries.X ^ 2 +
    2976 * PowerSeries.X ^ 3 - 1492 * PowerSeries.X ^ 4 + 624 * PowerSeries.X ^ 5
  have hc := coeff_Delta_eq_of_trunc (d := 4) (N := 6) (P := P) (E := E) (by dsimp [P, E]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hc _ (by omega)]; simp [P, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

private def binomModSum (m r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if k % m = r then n.choose k else 0

private theorem binomModSum_eq_sum_range {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) (n : ℕ) :
    binomModSum m r n = ∑ i ∈ Finset.range (n + 1), n.choose (m * i + r) := by
  rw [binomModSum, ← Finset.sum_filter]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ m * i + r ≤ n)
    fun i _ hne ↦ not_lt.mp fun hlt ↦ hne (Nat.choose_eq_zero_of_lt hlt)]
  refine Finset.sum_bij (fun i _ ↦ m * i + r)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr])
    (fun i₁ _ i₂ _ heq ↦ mul_left_cancel₀ (by omega) (by omega : m * i₁ = m * i₂))
    (fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hdiv := Nat.div_add_mod k m
      rw [hk.2] at hdiv
      refine ⟨k / m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.div_le_self k m).trans (by omega))), by omega⟩, hdiv⟩)
    (fun _ _ ↦ rfl)

private theorem binomModSum_succ {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) (n : ℕ) :
    binomModSum m r (n + 1) = binomModSum m r n + binomModSum m ((r + m - 1) % m) n := by
  have hmod_iff : ∀ j : ℕ, (j + 1) % m = r ↔ j % m = (r + m - 1) % m := by
    intro j
    have hlt := Nat.mod_lt j (by omega : 0 < m)
    rw [Nat.add_mod]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp; omega
    · rw [Nat.mod_eq_of_lt hm2]
      by_cases hj : j % m + 1 < m
      · rw [Nat.mod_eq_of_lt hj]
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
        · rw [Nat.zero_add, Nat.mod_eq_of_lt (a := m - 1) (by omega)]
          constructor <;> intro h <;> omega
        · have heq : (r + m - 1) % m = r - 1 := by
            rw [show r + m - 1 = (r - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [heq]; omega
      · have hj' : j % m = m - 1 := by omega
        rw [hj', show m - 1 + 1 = m by omega, Nat.mod_self]
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
        · simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
        · have heq : (r + m - 1) % m = r - 1 := by
            rw [show r + m - 1 = (r - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [heq]; constructor <;> intro h <;> omega
  rw [binomModSum, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.zero_mod]
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      (if (j + 1) % m = r then (n + 1).choose (j + 1) else 0) =
      ∑ j ∈ Finset.range (n + 1), (if (j + 1) % m = r then n.choose j else 0) +
        ∑ j ∈ Finset.range (n + 1), (if (j + 1) % m = r then n.choose (j + 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [Nat.choose_succ_succ]
  have h1 : ∑ j ∈ Finset.range (n + 1), (if (j + 1) % m = r then n.choose j else 0) =
      binomModSum m ((r + m - 1) % m) n := by
    rw [binomModSum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [hmod_iff j]
  have h2 : (if 0 = r then 1 else 0) +
      ∑ j ∈ Finset.range (n + 1), (if (j + 1) % m = r then n.choose (j + 1) else 0) =
      binomModSum m r n := by
    rw [binomModSum, Finset.sum_range_succ, Nat.choose_succ_self, ite_self, add_zero,
      Finset.sum_range_succ']
    simp [Nat.add_comm]
  omega

private noncomputable def binomModSeries (m r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (binomModSum m r n : ℤ)

private theorem coeff_one_sub_X_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

private theorem one_sub_X_mul_binomModSeries_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - PowerSeries.X) * binomModSeries m 0 = 1 + PowerSeries.X * binomModSeries m (m - 1) := by
  ext n; cases n with
  | zero => simp [binomModSeries, binomModSum]
  | succ n =>
    rw [coeff_one_sub_X_mul, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul]
    simp only [binomModSeries, PowerSeries.coeff_mk]
    have h := binomModSum_succ hm (by omega : 0 < m) n
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at h
    omega

private theorem one_sub_X_mul_binomModSeries_succ {m r : ℕ} (hm : 1 ≤ m) (hr1 : 1 ≤ r)
    (hr : r < m) :
    (1 - PowerSeries.X) * binomModSeries m r = PowerSeries.X * binomModSeries m (r - 1) := by
  ext n; cases n with
  | zero => simp [binomModSeries, binomModSum, show 0 ≠ r from by omega]
  | succ n =>
    rw [coeff_one_sub_X_mul, PowerSeries.coeff_succ_X_mul]
    simp only [binomModSeries, PowerSeries.coeff_mk]
    have h := binomModSum_succ hm hr n
    have hmod : (r + m - 1) % m = r - 1 := by
      rw [show r + m - 1 = (r - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h
    omega

private theorem pow_mul_binomModSeries_eq {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    ((1 - PowerSeries.X : PowerSeries ℤ) ^ m - PowerSeries.X ^ m) * binomModSeries m r =
      PowerSeries.X ^ r * (1 - PowerSeries.X) ^ (m - 1 - r) := by
  have hshift : ∀ k < m, (1 - PowerSeries.X) ^ k * binomModSeries m k =
      PowerSeries.X ^ k * binomModSeries m 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have h1 := one_sub_X_mul_binomModSeries_succ hm (by omega) hk
      rw [Nat.add_sub_cancel] at h1
      calc (1 - PowerSeries.X) ^ (k + 1) * binomModSeries m (k + 1)
          = (1 - PowerSeries.X) ^ k * ((1 - PowerSeries.X) * binomModSeries m (k + 1)) := by
              ring
        _ = PowerSeries.X * ((1 - PowerSeries.X) ^ k * binomModSeries m k) := by rw [h1]; ring
        _ = PowerSeries.X ^ (k + 1) * binomModSeries m 0 := by rw [ih (by omega)]; ring
  have hbase : ((1 - PowerSeries.X : PowerSeries ℤ) ^ m - PowerSeries.X ^ m) *
      binomModSeries m 0 = (1 - PowerSeries.X) ^ (m - 1) := by
    have hm_pow : (1 - PowerSeries.X : PowerSeries ℤ) ^ m =
        (1 - PowerSeries.X) ^ (m - 1) * (1 - PowerSeries.X) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hxm : (PowerSeries.X : PowerSeries ℤ) ^ m = PowerSeries.X * PowerSeries.X ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h1 : (1 - PowerSeries.X) ^ m * binomModSeries m 0 =
        (1 - PowerSeries.X) ^ (m - 1) * (1 + PowerSeries.X * binomModSeries m (m - 1)) := by
      rw [hm_pow, mul_assoc, one_sub_X_mul_binomModSeries_zero hm]
    have h2 := hshift (m - 1) (by omega)
    rw [sub_mul, h1, mul_add, mul_one,
      show (1 - PowerSeries.X) ^ (m - 1) * (PowerSeries.X * binomModSeries m (m - 1)) =
        PowerSeries.X * ((1 - PowerSeries.X) ^ (m - 1) * binomModSeries m (m - 1)) by ring,
      h2, ← mul_assoc, ← hxm]; ring
  have hmul : (1 - PowerSeries.X) ^ r *
      (((1 - PowerSeries.X : PowerSeries ℤ) ^ m - PowerSeries.X ^ m) * binomModSeries m r) =
      (1 - PowerSeries.X) ^ r * (PowerSeries.X ^ r * (1 - PowerSeries.X) ^ (m - 1 - r)) := by
    calc _ = ((1 - PowerSeries.X) ^ m - PowerSeries.X ^ m) *
          ((1 - PowerSeries.X) ^ r * binomModSeries m r) := by ring
      _ = ((1 - PowerSeries.X) ^ m - PowerSeries.X ^ m) *
          (PowerSeries.X ^ r * binomModSeries m 0) := by rw [hshift r hr]
      _ = PowerSeries.X ^ r * (1 - PowerSeries.X) ^ (m - 1) := by
          rw [← mul_assoc, mul_comm _ (PowerSeries.X ^ r), mul_assoc, hbase]
      _ = _ := by
          conv_lhs => rw [show m - 1 = r + (m - 1 - r) by omega, pow_add]
          ring
  have hinv := PowerSeries.mul_invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ r) 1 (by simp)
  calc ((1 - PowerSeries.X : PowerSeries ℤ) ^ m - PowerSeries.X ^ m) * binomModSeries m r
      = ((1 - PowerSeries.X : PowerSeries ℤ) ^ r *
          PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ r) 1) *
          (((1 - PowerSeries.X : PowerSeries ℤ) ^ m - PowerSeries.X ^ m) * binomModSeries m r) := by
            rw [hinv, one_mul]
    _ = PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ r) 1 *
          ((1 - PowerSeries.X) ^ r *
            (((1 - PowerSeries.X : PowerSeries ℤ) ^ m - PowerSeries.X ^ m) *
              binomModSeries m r)) := by ring
    _ = PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ r) 1 *
          ((1 - PowerSeries.X) ^ r *
            (PowerSeries.X ^ r * (1 - PowerSeries.X) ^ (m - 1 - r))) := by rw [hmul]
    _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ r *
          PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ r) 1) *
          (PowerSeries.X ^ r * (1 - PowerSeries.X) ^ (m - 1 - r)) := by ring
    _ = PowerSeries.X ^ r * (1 - PowerSeries.X) ^ (m - 1 - r) := by rw [hinv, one_mul]

private theorem ps_cancel_X_pow (k : ℕ) {f g : PowerSeries ℤ}
    (h : PowerSeries.X ^ k * f = PowerSeries.X ^ k * g) : f = g := by
  ext n
  have h1 := congrArg (PowerSeries.coeff (n + k)) h
  simpa [PowerSeries.coeff_X_pow_mul'] using h1

private theorem Delta_mul_denom_eq {d : ℕ} (Q : PowerSeries ℤ)
    (hQ : (1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1) =
      (1 - 2 * PowerSeries.X) * Q) :
    ((1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)) * Delta d = 1 - Q := by
  let A : PowerSeries ℤ := 1 - 2 * PowerSeries.X
  let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ (d + 1) - PowerSeries.X ^ (d + 1)
  have hA : A * PowerSeries.invOfUnit A 1 = 1 := PowerSeries.mul_invOfUnit A 1 (by simp [A])
  have hB : B * PowerSeries.invOfUnit B 1 = 1 := PowerSeries.mul_invOfUnit B 1 (by simp [B])
  change B * (PowerSeries.invOfUnit B 1 - PowerSeries.invOfUnit A 1) = 1 - Q
  rw [mul_sub, hB]
  dsimp only [B]
  rw [hQ, mul_assoc, mul_comm Q, ← mul_assoc, hA, one_mul]

/-- Exact binomial-sum formula for every coefficient of `Delta 2` (`main.tex:632`):
$[x^n]\Delta_2(x) = \sum_{i \ge 0} \binom{n}{3i+1}$. -/
theorem coeff_Delta_two (n : ℕ) :
    PowerSeries.coeff n (Delta 2) = ∑ i ∈ Finset.range (n + 1), (n.choose (3 * i + 1) : ℤ) := by
  let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ 3 - PowerSeries.X ^ 3
  have hD : B * Delta 2 = PowerSeries.X * (1 - PowerSeries.X) := by
    have h := Delta_mul_denom_eq (d := 2) (1 - PowerSeries.X + PowerSeries.X ^ 2) (by ring)
    linear_combination h
  have hS : B * binomModSeries 3 1 = PowerSeries.X * (1 - PowerSeries.X) := by
    simpa [B] using pow_mul_binomModSeries_eq (m := 3) (r := 1) (by omega) (by omega)
  have heq : Delta 2 = binomModSeries 3 1 := by
    have hinv := PowerSeries.mul_invOfUnit B 1 (by simp [B])
    have hc := congrArg (· * PowerSeries.invOfUnit B 1) (hD.trans hS.symm)
    linear_combination hc - Delta 2 * hinv + binomModSeries 3 1 * hinv
  rw [heq, binomModSeries, PowerSeries.coeff_mk,
    binomModSum_eq_sum_range (m := 3) (r := 1) (by omega) (by omega)]
  push_cast; rfl

/-- Exact binomial-sum formula for every coefficient of `Delta 3` (`main.tex:633`):
$[x^n]\Delta_3(x) = \sum_{i \ge 0} 2\binom{n+1}{4i+2}$. -/
theorem coeff_Delta_three (n : ℕ) :
    PowerSeries.coeff n (Delta 3) =
      ∑ i ∈ Finset.range (n + 2), 2 * ((n + 1).choose (4 * i + 2) : ℤ) := by
  let S : PowerSeries ℤ := PowerSeries.mk fun k ↦ (2 * binomModSum 4 2 (k + 1) : ℤ)
  have hXS : PowerSeries.X * S = 2 * binomModSeries 4 2 := by
    ext k; cases k with
    | zero => simp [S, binomModSeries, binomModSum]
    | succ k => simp [S, binomModSeries, PowerSeries.coeff_succ_X_mul]
  let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ 4 - PowerSeries.X ^ 4
  have hD : B * Delta 3 = 2 * PowerSeries.X * (1 - PowerSeries.X) := by
    have h := Delta_mul_denom_eq (d := 3) (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2)
      (by ring)
    linear_combination h
  have hB2 : B * (2 * binomModSeries 4 2) = 2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X) := by
    have h : B * binomModSeries 4 2 = PowerSeries.X ^ 2 * (1 - PowerSeries.X) := by
      simpa [B] using pow_mul_binomModSeries_eq (m := 4) (r := 2) (by omega) (by omega)
    linear_combination 2 * h
  have heq : Delta 3 = S := by
    have hX : PowerSeries.X * (B * Delta 3) = PowerSeries.X * (B * S) := by
      calc PowerSeries.X * (B * Delta 3) = 2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X) := by
            rw [hD]; ring
        _ = B * (PowerSeries.X * S) := by rw [hXS, hB2]
        _ = PowerSeries.X * (B * S) := by ring
    have hB : B * Delta 3 = B * S := ps_cancel_X_pow 1 (by simpa using hX)
    have hinv := PowerSeries.mul_invOfUnit B 1 (by simp [B])
    have hc := congrArg (· * PowerSeries.invOfUnit B 1) hB
    linear_combination hc - Delta 3 * hinv + S * hinv
  rw [heq, PowerSeries.coeff_mk, binomModSum_eq_sum_range (m := 4) (r := 2) (by omega) (by omega)]
  push_cast; rw [Finset.mul_sum]

/-- Exact binomial-sum formula for every coefficient of `Delta 4` (`main.tex:634`):
$[x^n]\Delta_4(x) = \sum_{i \ge 0} \bigl(3\binom{n+2}{5i+3} - \binom{n}{5i+2}\bigr)$. -/
theorem coeff_Delta_four (n : ℕ) :
    PowerSeries.coeff n (Delta 4) =
      ∑ i ∈ Finset.range (n + 3),
        (3 * ((n + 2).choose (5 * i + 3) : ℤ) - (n.choose (5 * i + 2) : ℤ)) := by
  let S : PowerSeries ℤ := PowerSeries.mk fun k ↦
    3 * (binomModSum 5 3 (k + 2) : ℤ) - (binomModSum 5 2 k : ℤ)
  have h53_0 : binomModSum 5 3 0 = 0 := by decide
  have h53_1 : binomModSum 5 3 1 = 0 := by decide
  have hX2S : PowerSeries.X ^ 2 * S =
      3 * binomModSeries 5 3 - PowerSeries.X ^ 2 * binomModSeries 5 2 := by
    ext k; rcases k with _ | _ | k
    · simp [PowerSeries.coeff_X_pow_mul', binomModSeries, h53_0]
    · simp [PowerSeries.coeff_X_pow_mul', binomModSeries, h53_1]
    · simp only [PowerSeries.coeff_X_pow_mul', show 2 ≤ k + 1 + 1 from by omega, ↓reduceIte,
        show k + 1 + 1 - 2 = k from by omega, map_sub]
      simp [S, binomModSeries]
  let B : PowerSeries ℤ := (1 - PowerSeries.X) ^ 5 - PowerSeries.X ^ 5
  have hD : B * Delta 4 =
      3 * PowerSeries.X - 4 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 := by
    have h := Delta_mul_denom_eq (d := 4)
      (1 - 3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)
      (by ring)
    linear_combination h
  have hB3 : B * binomModSeries 5 3 = PowerSeries.X ^ 3 * (1 - PowerSeries.X) := by
    simpa [B] using pow_mul_binomModSeries_eq (m := 5) (r := 3) (by omega) (by omega)
  have hB2 : B * binomModSeries 5 2 = PowerSeries.X ^ 2 * (1 - PowerSeries.X) ^ 2 := by
    simpa [B] using pow_mul_binomModSeries_eq (m := 5) (r := 2) (by omega) (by omega)
  have heq : Delta 4 = S := by
    have hX : PowerSeries.X ^ 2 * (B * Delta 4) = PowerSeries.X ^ 2 * (B * S) := by
      have h1 : B * (PowerSeries.X ^ 2 * S) =
          3 * (B * binomModSeries 5 3) - PowerSeries.X ^ 2 * (B * binomModSeries 5 2) := by
        rw [hX2S]; ring
      rw [hB3, hB2] at h1
      calc PowerSeries.X ^ 2 * (B * Delta 4)
          = 3 * (PowerSeries.X ^ 3 * (1 - PowerSeries.X)) -
              PowerSeries.X ^ 2 * (PowerSeries.X ^ 2 * (1 - PowerSeries.X) ^ 2) := by
            rw [hD]; ring
        _ = B * (PowerSeries.X ^ 2 * S) := h1.symm
        _ = PowerSeries.X ^ 2 * (B * S) := by ring
    have hB : B * Delta 4 = B * S := ps_cancel_X_pow 2 hX
    have hinv := PowerSeries.mul_invOfUnit B 1 (by simp [B])
    have hc := congrArg (· * PowerSeries.invOfUnit B 1) hB
    linear_combination hc - Delta 4 * hinv + S * hinv
  rw [heq, PowerSeries.coeff_mk,
    binomModSum_eq_sum_range (m := 5) (r := 3) (by omega) (by omega),
    binomModSum_eq_sum_range (m := 5) (r := 2) (by omega) (by omega)]
  have htail : ∑ i ∈ Finset.range (n + 3), n.choose (5 * i + 2) =
      ∑ i ∈ Finset.range (n + 1), n.choose (5 * i + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (by omega : n < 5 * (n + 1) + 2),
      Nat.choose_eq_zero_of_lt (by omega : n < 5 * (n + 2) + 2), add_zero, add_zero]
  rw [← htail]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Theorem `thm:ineq` (`main.tex:269-271, 548`), generating-function proof**: for all `d ≥ 1`
and `n ≥ 1`, $\sum_{\lambda \in \mathcal{H}_n} \mathrm{mod}'_d(\lambda) \le
\sum_{\lambda \in \mathcal{H}_n} \mathrm{dif}_d(\lambda)$. -/
theorem sum_modComplCount_le_sum_difCount_gf {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∑ lam ∈ H n, modComplCount d lam.2 ≤ ∑ lam ∈ H n, difCount d lam.2 := by
  have hinv2 : NonnegCoeffs (PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1) :=
    nonnegCoeffs_invOfUnit_one_sub
      (nonnegCoeffs_mul (nonnegCoeffs_C_of_nonneg (by norm_num)) nonnegCoeffs_X) (by simp)
  have hdiff_nn : NonnegCoeffs (sumDifPeriSeries d - sumModComplPeriSeries d) := by
    rw [sumDifPeriSeries_sub_sumModComplPeriSeries hd]
    exact nonnegCoeffs_mul
      (nonnegCoeffs_mul (nonnegCoeffs_X_pow (d + 2)) hinv2) (nonnegCoeffs_Delta d)
  have hcn := hdiff_nn n
  simp only [map_sub, coeff_sumDifPeriSeries, coeff_sumModComplPeriSeries, Nat.ne_of_gt hn,
    ↓reduceIte] at hcn
  have hle : (∑ lam ∈ H n, (modComplCount d lam.2 : ℤ)) ≤
      ∑ lam ∈ H n, (difCount d lam.2 : ℤ) := by linarith
  exact_mod_cast hle

end Papers.arxiv_2204_02879
