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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2204_02879.GenFunEven

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Generating-Function Consequences: `h_n(p)` and Odd/Even Part Totals

This module formalizes Remark 2.2 (`main.tex:415-438`) and Corollary `thm:diff_even_odd`
(`main.tex:440-448`) from Section 2.2 of Lin--Xiong--Yan (`arXiv:2204.02879`):

- `hPoly`, `powerSeries_hPoly_eq`, `hPoly_recurrence`, `hPoly_zero_eval`, `hPoly_one_eval`,
  `natAbs_hPoly_two`: Remark 2.2 on the alternating-length polynomial `h_n(p)`, including the
  Fu--Tang pentagonal analog at `p = 0`, vanishing at `p = 1` for `n ≥ 2` (with counterexample at
  `n = 1`), and the Fibonacci identity `|h_n(2)| = F_n`.
- `totalOddParts`, `totalEvenParts`, `two_mul_totalOddParts`, `two_mul_totalEvenParts`,
  `totalOddParts_eq`, `totalEvenParts_eq`, `totalOddParts_rat_eq`, `totalEvenParts_rat_eq`,
  `diff_even_odd_avg`: Corollary `thm:diff_even_odd`, giving exact formulas for the total numbers
  of odd and even parts in `H_n` (`n ≥ 2`) and their average difference `1 / 2`.

## Main declarations

- `hPoly`, `hPoly_eq_sum_even_sub_odd`, `powerSeries_hPoly_eq`, `hPoly_one`, `hPoly_two`,
  `hPoly_recurrence`, `hPoly_zero_eval`, `hPoly_zero_eval_pentagonal`, `hPoly_one_eval`,
  `hPoly_one_at_one`, `hPoly_two_eval`, `natAbs_hPoly_two`
- `totalOddParts`, `totalEvenParts`, `two_mul_totalOddParts`, `two_mul_totalEvenParts`,
  `totalOddParts_eq`, `totalEvenParts_eq`, `totalOddParts_rat_eq`, `totalEvenParts_rat_eq`,
  `diff_even_odd_avg`

## Source correspondence

Corresponds to Remark 2.2 (`main.tex:415-438`) and Corollary `thm:diff_even_odd`
(`main.tex:440-448`) of `arXiv:2204.02879`.

## Formalization Notes

- Remark 2.2 (`main.tex:435`) states `h_n(1) = 0` without a lower bound on `n`. For `n = 1`,
  `H_1` consists of the single partition `(1)`, so `h_1(1) = -1 ≠ 0` (`hPoly_one_at_one`). The
  vanishing identity `h_n(1) = 0` holds for all `n ≥ 2` (`hPoly_one_eval`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### Part 3: Remark 2.2 on `h_n(p)`, pentagonal analog, `h_n(1)`, Fibonacci `|h_n(2)|` -/

/-- Alternating-length polynomial $h_n(p) = \sum_{\lambda \in \mathcal{H}_n} (-1)^{\ell(\lambda)}
p^{\mathrm{rep}(\lambda)}$ (`main.tex:420`), set to `0` at `n = 0`. -/
def hPoly {R : Type*} [CommRing R] (n : ℕ) (p : R) : R :=
  if n = 0 then 0 else ∑ lam ∈ H n, (-1 : R) ^ lam.2.parts.card * p ^ rep lam.2

theorem hPoly_def {R : Type*} [CommRing R] (n : ℕ) (p : R) :
    hPoly n p =
      if n = 0 then 0 else ∑ lam ∈ H n, (-1 : R) ^ lam.2.parts.card * p ^ rep lam.2 := by rfl

@[simp]
theorem hPoly_zero {R : Type*} [CommRing R] (p : R) : hPoly 0 p = 0 := by simp [hPoly_def]

theorem hPoly_eq_sum_even_sub_odd {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (p : R) :
    hPoly n p =
      (∑ lam ∈ (H n).filter (fun lam ↦ Even lam.2.parts.card), p ^ rep lam.2) -
        ∑ lam ∈ (H n).filter (fun lam ↦ Odd lam.2.parts.card), p ^ rep lam.2 := by
  rw [hPoly_def, ite_eq_right_iff.mpr (by omega),
    ← Finset.sum_filter_add_sum_filter_not (H n) (fun lam ↦ Even lam.2.parts.card)]
  have hev :
      ∑ lam ∈ (H n).filter (fun lam ↦ Even lam.2.parts.card),
          (-1 : R) ^ lam.2.parts.card * p ^ rep lam.2 =
        ∑ lam ∈ (H n).filter (fun lam ↦ Even lam.2.parts.card), p ^ rep lam.2 :=
    Finset.sum_congr rfl fun lam hlam ↦ by
      rw [(Finset.mem_filter.mp hlam).2.neg_one_pow, one_mul]
  have hodd :
      ∑ lam ∈ (H n).filter (fun lam ↦ ¬ Even lam.2.parts.card),
          (-1 : R) ^ lam.2.parts.card * p ^ rep lam.2 =
        - ∑ lam ∈ (H n).filter (fun lam ↦ Odd lam.2.parts.card), p ^ rep lam.2 := by
    rw [← Finset.sum_neg_distrib, show (H n).filter (fun lam ↦ ¬ Even lam.2.parts.card) =
        (H n).filter (fun lam ↦ Odd lam.2.parts.card) from by ext; simp [Nat.not_even_iff_odd]]
    exact Finset.sum_congr rfl fun lam hlam ↦ by
      rw [(Finset.mem_filter.mp hlam).2.neg_one_pow, neg_one_mul]
  rw [hev, hodd, sub_eq_add_neg]

private theorem hPoly_powerSeries_mul_eq :
    PowerSeries.mk (fun n ↦ hPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)) *
      (PowerSeries.C (MvPolynomial.X 0 - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1) =
      PowerSeries.X := by
  let A := MvPolynomial (Fin 2) ℤ
  let K := FractionRing A
  let f : A →+* K := algebraMap A K
  have hf_inj : Function.Injective f := IsFractionRing.injective A K
  let P : K := f (MvPolynomial.X 0)
  have hP_ne : P ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero 0 (hf_inj (h.trans (map_zero f).symm))
  have hPinv : P⁻¹ * P = 1 := inv_mul_cancel₀ hP_ne
  have hPinv' : P * P⁻¹ = 1 := mul_inv_cancel₀ hP_ne
  have hpoly := subst_distEvenBivSeries_poly_eq P⁻¹ (1 : K) (-P)
  have hLHS :
      (PowerSeries.mk fun n ↦
        if n = 0 then 0
        else ∑ lam ∈ H n,
          (-P) ^ lam.2.parts.card * (P⁻¹) ^ lam.2.numDistinctParts * (1 : K) ^ evenCount lam.2) =
        PowerSeries.mk fun n ↦ hPoly n P := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hPoly_def]
    split_ifs with hn
    · rfl
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one]
      have hcard : lam.2.parts.card = rep lam.2 + lam.2.numDistinctParts :=
        (rep_add_numDistinctParts lam.2).symm
      calc (-1 : K) ^ lam.2.parts.card * P ^ lam.2.parts.card * (P⁻¹) ^ lam.2.numDistinctParts
          = (-1 : K) ^ lam.2.parts.card *
              (P ^ (rep lam.2 + lam.2.numDistinctParts) * (P⁻¹) ^ lam.2.numDistinctParts) := by
              rw [hcard]; ring
        _ = (-1 : K) ^ lam.2.parts.card *
              (P ^ rep lam.2 * (P ^ lam.2.numDistinctParts * (P⁻¹) ^ lam.2.numDistinctParts)) := by
              rw [pow_add, mul_assoc]
        _ = (-1 : K) ^ lam.2.parts.card * P ^ rep lam.2 := by
              rw [← mul_pow, hPinv', one_pow, mul_one]
  rw [hLHS] at hpoly
  have h1 : P⁻¹ * (-P) = -1 := by rw [mul_neg, hPinv]
  have h2 : (P⁻¹ - 1) * (-P) = P - 1 := by
    calc (P⁻¹ - 1) * (-P) = -(P⁻¹ * P) + P := by ring
      _ = P - 1 := by rw [hPinv]; ring
  have h3 : P⁻¹ * 1 * -P = -1 := by rw [mul_one, h1]
  have h4 : (P⁻¹ - 1) * 1 * -P = P - 1 := by rw [mul_one, h2]
  rw [h1, h2, h3, h4, one_mul] at hpoly
  let g : PowerSeries K := 1 + PowerSeries.C (P + 1) * PowerSeries.X +
    PowerSeries.C (P - 1) * PowerSeries.X ^ 2
  have hD_fac :
      (1 - PowerSeries.C (-P) * PowerSeries.X) * (1 - PowerSeries.C (-P) * PowerSeries.X) -
        (1 + PowerSeries.C (P - 1) * PowerSeries.X) *
          (1 + PowerSeries.C (P - 1) * PowerSeries.X) * PowerSeries.X ^ 2 =
        -g * (PowerSeries.C (P - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1) := by
    simp only [g, map_neg, map_add, map_sub, map_one]; ring
  have hN_fac :
      PowerSeries.C (-1 : K) * PowerSeries.X ^ 2 * (1 - PowerSeries.C (-P) * PowerSeries.X) +
        (1 + PowerSeries.C (P - 1) * PowerSeries.X) * PowerSeries.C (-1 : K) * PowerSeries.X ^ 3 =
        -g * (PowerSeries.X * PowerSeries.X) := by
    simp only [g, map_neg, map_add, map_sub, map_one]; ring
  rw [hD_fac, hN_fac] at hpoly
  have hinvg : PowerSeries.invOfUnit (-g) (-1) * (-g) = 1 :=
    PowerSeries.invOfUnit_mul (-g) (-1) (by simp [g])
  have hcancel :
      (PowerSeries.X * PowerSeries.mk fun n ↦ hPoly n P) *
          (PowerSeries.C (P - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1) =
        PowerSeries.X * PowerSeries.X := by
    calc (PowerSeries.X * PowerSeries.mk fun n ↦ hPoly n P) *
          (PowerSeries.C (P - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1)
        = PowerSeries.invOfUnit (-g) (-1) * (-g) *
            ((PowerSeries.X * PowerSeries.mk fun n ↦ hPoly n P) *
              (PowerSeries.C (P - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1)) := by
            rw [hinvg, one_mul]
      _ = PowerSeries.invOfUnit (-g) (-1) *
            ((PowerSeries.X * PowerSeries.mk fun n ↦ hPoly n P) *
              (-g * (PowerSeries.C (P - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1))) := by
            ring
      _ = (PowerSeries.invOfUnit (-g) (-1) * (-g)) * (PowerSeries.X * PowerSeries.X) := by
            rw [hpoly]; ring
      _ = PowerSeries.X * PowerSeries.X := by rw [hinvg, one_mul]
  rw [mul_assoc] at hcancel
  have hK := PowerSeries.X_mul_cancel hcancel
  refine PowerSeries.map_injective f hf_inj ?_
  have hmap : PowerSeries.map f (PowerSeries.mk fun n ↦ hPoly n (MvPolynomial.X 0 : A)) =
      PowerSeries.mk fun n ↦ hPoly n P := by
    ext n; simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, hPoly_def]
    split_ifs with hn
    · simp
    · simp only [map_sum, map_mul, map_pow, map_neg, map_one, P]
  simpa [map_mul, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmap, P] using hK

/-- Generating function for $h_n(p)$ (`main.tex:418`):
$\sum_{n \ge 1} h_n(p) x^n = x / ((p - 1)(x^2 - x) - 1)$. -/
theorem powerSeries_hPoly_eq {R : Type*} [CommRing R] (p : R) :
    PowerSeries.mk (fun n ↦ hPoly n p) =
      PowerSeries.X *
        PowerSeries.invOfUnit (PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1)
          (-1) := by
  let ev : MvPolynomial (Fin 2) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![p, 1]
  have hmap : PowerSeries.map ev
      (PowerSeries.mk fun n ↦ hPoly n (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)) =
      PowerSeries.mk fun n ↦ hPoly n p := by
    ext n; simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, hPoly_def]
    split_ifs with hn
    · simp
    · simp only [map_sum, map_mul, map_pow, map_neg, map_one]
      simp [ev]
  have hD : PowerSeries.map ev
      (PowerSeries.C (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) *
        (PowerSeries.X ^ 2 - PowerSeries.X) - 1) =
      PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1 := by
    simp [ev]
  have hid := congrArg (PowerSeries.map ev) hPoly_powerSeries_mul_eq
  rw [map_mul, hmap, hD, PowerSeries.map_X] at hid
  let denom : PowerSeries R := PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1
  have hinv : denom * PowerSeries.invOfUnit denom (-1) = 1 :=
    PowerSeries.mul_invOfUnit denom (-1) (by simp [denom])
  calc PowerSeries.mk (fun n ↦ hPoly n p)
      = (PowerSeries.mk (fun n ↦ hPoly n p) * denom) * PowerSeries.invOfUnit denom (-1) := by
          rw [mul_assoc, hinv, mul_one]
    _ = PowerSeries.X * PowerSeries.invOfUnit denom (-1) := by rw [hid]

private theorem powerSeries_hPoly_mul_eq {R : Type*} [CommRing R] (p : R) :
    PowerSeries.mk (fun n ↦ hPoly n p) *
      (PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1) = PowerSeries.X := by
  rw [powerSeries_hPoly_eq, mul_assoc, PowerSeries.invOfUnit_mul _ (-1) (by simp), mul_one]

private theorem coeff_hPoly_mul_denom {R : Type*} [CommRing R] (p : R) (n : ℕ) :
    PowerSeries.coeff (n + 2)
        (PowerSeries.mk (fun k ↦ hPoly k p) *
          (PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1)) =
      (p - 1) * hPoly n p - (p - 1) * hPoly (n + 1) p - hPoly (n + 2) p := by
  have hdecomp :
      PowerSeries.mk (fun k ↦ hPoly k p) *
          (PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1) =
        PowerSeries.C (p - 1) * ((PowerSeries.mk (fun k ↦ hPoly k p) * PowerSeries.X) *
            PowerSeries.X) -
          PowerSeries.C (p - 1) * (PowerSeries.mk (fun k ↦ hPoly k p) * PowerSeries.X) -
          PowerSeries.mk fun k ↦ hPoly k p := by ring
  rw [hdecomp, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

@[simp]
theorem hPoly_one {R : Type*} [CommRing R] (p : R) : hPoly 1 p = -1 := by
  have h := congrArg (PowerSeries.coeff 1) (powerSeries_hPoly_mul_eq p)
  have h1 :
      PowerSeries.mk (fun k ↦ hPoly k p) *
          (PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 - PowerSeries.X) - 1) =
        PowerSeries.C (p - 1) * ((PowerSeries.mk (fun k ↦ hPoly k p) * PowerSeries.X) *
            PowerSeries.X) -
          PowerSeries.C (p - 1) * (PowerSeries.mk (fun k ↦ hPoly k p) * PowerSeries.X) -
          PowerSeries.mk fun k ↦ hPoly k p := by ring
  rw [h1, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, hPoly_zero, PowerSeries.coeff_one_X] at h
  linear_combination -h

@[simp]
theorem hPoly_two {R : Type*} [CommRing R] (p : R) : hPoly 2 p = p - 1 := by
  have h := congrArg (PowerSeries.coeff 2) (powerSeries_hPoly_mul_eq p)
  rw [coeff_hPoly_mul_denom, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr (fun h ↦ by cases h), hPoly_zero, hPoly_one] at h
  linear_combination -h

/-- Recurrence relation for $h_n(p)$ (`main.tex:423`): for $n \ge 3$,
$h_n(p) = (1 - p)(h_{n-1}(p) - h_{n-2}(p))$. -/
theorem hPoly_recurrence {R : Type*} [CommRing R] (p : R) {n : ℕ} (hn : 3 ≤ n) :
    hPoly n p = (1 - p) * (hPoly (n - 1) p - hPoly (n - 2) p) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff (k + 3)) (powerSeries_hPoly_mul_eq p)
  rw [show k + 3 = (k + 1) + 2 by ring, coeff_hPoly_mul_denom, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr (by omega)] at h
  rw [show (k + 1) + 2 - 1 = k + 2 by omega, show (k + 1) + 2 - 2 = k + 1 by omega]
  linear_combination -h

private theorem hPoly_zero_add_three (n : ℕ) (hn : 1 ≤ n) :
    hPoly (n + 3) (0 : ℤ) = - hPoly n (0 : ℤ) := by
  have h1 := hPoly_recurrence (0 : ℤ) (by omega : 3 ≤ n + 3)
  have h2 := hPoly_recurrence (0 : ℤ) (by omega : 3 ≤ n + 2)
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at h1
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h2
  linarith

theorem hPoly_zero_eval_cases (m : ℕ) (hm : 1 ≤ m) :
    hPoly (3 * m - 2) (0 : ℤ) = (-1 : ℤ) ^ m ∧
      hPoly (3 * m - 1) (0 : ℤ) = (-1 : ℤ) ^ m ∧
      hPoly (3 * m) (0 : ℤ) = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h3 : hPoly 3 (0 : ℤ) = 0 := by simpa using hPoly_recurrence (0 : ℤ) (by omega : 3 ≤ 3)
    simp [h3]
  | succ m hm ih =>
    rw [show 3 * (m + 1) - 2 = (3 * m - 2) + 3 by omega,
      show 3 * (m + 1) - 1 = (3 * m - 1) + 3 by omega, show 3 * (m + 1) = 3 * m + 3 by omega,
      hPoly_zero_add_three _ (by omega), hPoly_zero_add_three _ (by omega),
      hPoly_zero_add_three _ (by omega), ih.1, ih.2.1, ih.2.2, pow_succ']
    exact ⟨by ring, by ring, neg_zero⟩

/-- **Fu--Tang pentagonal analog (`main.tex:426-432`)**: for $n \ge 1$, $h_n(0)$ equals `0` if
$3 \mid n$, and $(-1)^m$ if $n \in \{3m - 2, 3m - 1\}$ (i.e. $m = (n + 2) / 3$). -/
theorem hPoly_zero_eval {n : ℕ} (hn : 1 ≤ n) :
    hPoly n (0 : ℤ) = if 3 ∣ n then 0 else (-1 : ℤ) ^ ((n + 2) / 3) := by
  set m := (n + 2) / 3
  have hcases := hPoly_zero_eval_cases m (by omega)
  by_cases hd : 3 ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 3 k) h]
    exact (hPoly_zero_eval_cases k (by omega)).2.2
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    rcases show n % 3 = 1 ∨ n % 3 = 2 by omega with h1 | h2
    · rw [show n = 3 * m - 2 by omega]; exact hcases.1
    · rw [show n = 3 * m - 1 by omega]; exact hcases.2.1

/-- Fu--Tang pentagonal formulation matching $n = (6m - 3 \pm 1)/2$ (`main.tex:429`). -/
theorem hPoly_zero_eval_pentagonal {n : ℕ} (hn : 1 ≤ n) :
    (∀ m : ℕ, 1 ≤ m → (2 * n = 6 * m - 3 - 1 ∨ 2 * n = 6 * m - 3 + 1) →
      hPoly n (0 : ℤ) = (-1 : ℤ) ^ m) ∧
      (3 ∣ n → hPoly n (0 : ℤ) = 0) := by
  refine ⟨fun m hm h ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hcases := hPoly_zero_eval_cases m hm
    rcases h with hminus | hplus
    · rw [show n = 3 * m - 2 by omega]; exact hcases.1
    · rw [show n = 3 * m - 1 by omega]; exact hcases.2.1
  · subst hm; exact (hPoly_zero_eval_cases m (by omega)).2.2

/-- Vanishing of $h_n(1)$ for all $n \ge 2$ (`main.tex:435`, corrected for $n = 1$). -/
theorem hPoly_one_eval {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    hPoly n (1 : R) = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · rw [hPoly_recurrence (1 : R) hgt, sub_self, zero_mul]

/-- Counterexample to the unguarded statement `h_n(1) = 0` (`main.tex:435`) at `n = 1`:
`h_1(1) = -1 ≠ 0`. -/
theorem hPoly_one_at_one : hPoly 1 (1 : ℤ) = -1 := hPoly_one (1 : ℤ)

theorem hPoly_one_at_one_ne_zero : hPoly 1 (1 : ℤ) ≠ 0 := by
  rw [hPoly_one_at_one]; decide

/-- Signed Fibonacci evaluation $h_n(2) = (-1)^n F_n$ (`main.tex:436`). -/
theorem hPoly_two_eval (n : ℕ) : hPoly n (2 : ℤ) = (-1 : ℤ) ^ n * (Nat.fib n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 =>
      have hrec := hPoly_recurrence (2 : ℤ) (by omega : 3 ≤ k + 3)
      rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hrec
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        rw [show k + 3 = (k + 1) + 2 by ring, Nat.fib_add_two, add_comm]
      rw [hrec, ih (k + 2) (by omega), ih (k + 1) (by omega), hfib, Nat.cast_add]
      ring

/-- Fibonacci magnitude identity $|h_n(2)| = F_n$ for all $n : \mathbb{N}$ (generalizing
$n \ge 1$, `main.tex:436`). -/
theorem natAbs_hPoly_two (n : ℕ) :
    Int.natAbs (hPoly n (2 : ℤ)) = Nat.fib n := by
  rw [hPoly_two_eval, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]

/-! ### Part 4: Corollary `thm:diff_even_odd` (`main.tex:440-448`) -/

/-- Total number of odd parts across all partitions in $\mathcal{H}_n$ (`a_o`, `main.tex:440`). -/
def totalOddParts (n : ℕ) : ℕ := ∑ lam ∈ H n, oddCount lam.2

theorem totalOddParts_def (n : ℕ) : totalOddParts n = ∑ lam ∈ H n, oddCount lam.2 := by rfl

/-- Total number of even parts across all partitions in $\mathcal{H}_n$ (`a_e`, `main.tex:440`). -/
def totalEvenParts (n : ℕ) : ℕ := ∑ lam ∈ H n, evenCount lam.2

theorem totalEvenParts_def (n : ℕ) : totalEvenParts n = ∑ lam ∈ H n, evenCount lam.2 := by rfl

private theorem coeff_one_add_X_pow (k : ℕ) :
    PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ) ^ k) = (k : ℤ) := by
  have h0 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ) ^ k) =
      PowerSeries.constantCoeff
        (PowerSeries.derivative ((1 + PowerSeries.X : PowerSeries ℤ) ^ k)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]; simp
  rw [h0, PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
    PowerSeries.derivative_X, zero_add, mul_one, map_mul, map_natCast, map_pow, map_add,
    map_one, PowerSeries.constantCoeff_X, add_zero, one_pow, mul_one]

private theorem card_H_and_totalEvenParts_rec :
    (∀ {n : ℕ}, 1 ≤ n → (H n).card = 2 ^ (n - 1)) ∧
      (∀ {n : ℕ}, 2 ≤ n → 2 * totalEvenParts n = n * 2 ^ (n - 2)) := by
  let t : PowerSeries ℤ := PowerSeries.X
  let S : PowerSeries (PowerSeries ℤ) := repEvenPeriSeries (1 : PowerSeries ℤ) (1 + t)
  have hS_eq : S * (1 - PowerSeries.C (2 + t) * PowerSeries.X -
      PowerSeries.C (-t) * PowerSeries.X ^ 2) = PowerSeries.X := by
    have h := evenPeriSeries_eq (1 + t)
    rw [evenPeriSeries_eq_repEvenPeriSeries, show (1 : PowerSeries ℤ) + (1 + t) = 2 + t by ring,
      show (1 : PowerSeries ℤ) - (1 + t) = -t by ring] at h
    dsimp [S]
    rw [h, mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]
  let a : ℕ → PowerSeries ℤ := fun n ↦ PowerSeries.coeff n S
  have ha_def : ∀ n ≥ 1, a n = ∑ lam ∈ H n, (1 + t) ^ evenCount lam.2 := fun n hn ↦ by
    simp [a, S, coeff_repEvenPeriSeries, Nat.ne_of_gt hn]
  have ha0 : a 0 = 0 := by simp [a, S]
  have hS_split : S * (1 - PowerSeries.C (2 + t) * PowerSeries.X -
      PowerSeries.C (-t) * PowerSeries.X ^ 2) =
      S - PowerSeries.C (2 + t) * (S * PowerSeries.X) -
        PowerSeries.C (-t) * ((S * PowerSeries.X) * PowerSeries.X) := by ring
  have ha1 : a 1 = 1 := by
    have h := congrArg (PowerSeries.coeff 1) hS_eq
    rw [hS_split, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X,
      PowerSeries.coeff_one_X] at h
    change a 1 - (2 + t) * a 0 - (-t) * 0 = 1 at h
    rw [ha0, mul_zero, mul_zero, sub_zero, sub_zero] at h
    exact h
  have ha2 : a 2 = 2 + t := by
    have h := congrArg (PowerSeries.coeff 2) hS_eq
    rw [hS_split, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ by cases h)] at h
    change a 2 - (2 + t) * a 1 - (-t) * a 0 = 0 at h
    rw [ha1, ha0, mul_one, mul_zero, sub_zero, sub_eq_zero] at h
    exact h
  have ha_rec : ∀ n ≥ 1, a (n + 2) = (2 + t) * a (n + 1) - t * a n := fun n _ ↦ by
    have h := congrArg (PowerSeries.coeff (n + 2)) hS_eq
    rw [hS_split, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega)] at h
    change a (n + 2) - (2 + t) * a (n + 1) - (-t) * a n = 0 at h
    linear_combination h
  have hconst : ∀ n ≥ 1, PowerSeries.constantCoeff (a n) = ((H n).card : ℤ) := fun n hn ↦ by
    rw [ha_def n hn, map_sum]; simp [t]
  have hderiv : ∀ n ≥ 1, PowerSeries.coeff 1 (a n) = (totalEvenParts n : ℤ) := fun n hn ↦ by
    rw [ha_def n hn, totalEvenParts_def, Nat.cast_sum, map_sum]
    exact Finset.sum_congr rfl fun lam _ ↦ coeff_one_add_X_pow (evenCount lam.2)
  have h2C : (2 : PowerSeries ℤ) = PowerSeries.C 2 := by simp
  have hcard : ∀ {n : ℕ}, 1 ≤ n → (H n).card = 2 ^ (n - 1) := by
    intro n hn
    have hz : ((H n).card : ℤ) = (2 ^ (n - 1) : ℕ) := by
      induction n, hn using Nat.le_induction with
      | base =>
        have hc := congrArg PowerSeries.constantCoeff ha1
        rw [hconst 1 le_rfl] at hc; simpa using hc
      | succ k hk ih =>
        rcases eq_or_lt_of_le hk with rfl | hk2
        · have hc := congrArg PowerSeries.constantCoeff ha2
          rw [hconst 2 (by omega), map_add, h2C, PowerSeries.constantCoeff_C] at hc
          simpa [t] using hc
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have hc := congrArg PowerSeries.constantCoeff (ha_rec m (by omega))
          rw [hconst (m + 2) (by omega), map_sub, map_mul, map_mul, hconst (m + 1) (by omega),
            map_add, h2C, PowerSeries.constantCoeff_C] at hc
          simp only [PowerSeries.constantCoeff_X, add_zero, zero_mul, sub_zero, t] at hc
          rw [show m + 1 - 1 = m by omega, Nat.cast_pow, Nat.cast_ofNat] at ih
          rw [ih] at hc
          simpa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] using hc
    exact Nat.cast_injective hz
  have heven : ∀ {n : ℕ}, 2 ≤ n → 2 * totalEvenParts n = n * 2 ^ (n - 2) := by
    intro n hn
    have hz : ((2 * totalEvenParts n : ℕ) : ℤ) = ((n * 2 ^ (n - 2) : ℕ) : ℤ) := by
      induction n, hn using Nat.le_induction with
      | base =>
        have hc := congrArg (PowerSeries.coeff 1) ha2
        rw [hderiv 2 (by omega), map_add, h2C, PowerSeries.coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ by cases h), zero_add, PowerSeries.coeff_X,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
        change (totalEvenParts 2 : ℤ) = 1 at hc
        simp [hc]
      | succ k hk ih =>
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : 1 ≤ m := by omega
        have hd := congrArg PowerSeries.derivative (ha_rec m hm)
        have h2t : PowerSeries.derivative (2 + t) = 1 := by
          rw [map_add, h2C, PowerSeries.derivative_C, zero_add, PowerSeries.derivative_X]
        rw [map_sub, Derivation.leibniz, Derivation.leibniz, h2t, PowerSeries.derivative_X,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hd
        have hc := congrArg PowerSeries.constantCoeff hd
        have hcd : ∀ f : PowerSeries ℤ,
            PowerSeries.constantCoeff (PowerSeries.derivative f) = PowerSeries.coeff 1 f :=
          fun f ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_derivative]; simp
        rw [hcd, map_sub, map_add, map_add, map_mul, map_mul, hcd, hcd,
          hconst (m + 1) (by omega), hconst m hm, hderiv (m + 2) (by omega),
          hderiv (m + 1) (by omega), hcard (by omega : 1 ≤ m + 1), hcard hm] at hc
        have h2t0 : PowerSeries.constantCoeff (2 + t) = 2 := by
          rw [map_add, h2C, PowerSeries.constantCoeff_C]; simp [t]
        have ht0 : PowerSeries.constantCoeff t = 0 := by simp [t]
        rw [h2t0, ht0, zero_mul] at hc
        have hpow_m : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [show m + 1 - 1 = m by omega] at hc
        rw [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 = m + 2 by ring]
        push_cast at hc ih ⊢
        calc 2 * (totalEvenParts (m + 2) : ℤ)
            = 2 * (2 * (totalEvenParts (m + 1) : ℤ) + (2 : ℤ) ^ m -
                (0 + (2 : ℤ) ^ (m - 1))) := by rw [hc]
          _ = 2 * ((m : ℤ) + 1) * (2 : ℤ) ^ (m - 1) + 2 * (2 : ℤ) ^ m -
                2 * (2 : ℤ) ^ (m - 1) := by
              rw [show 2 * ((m : ℤ) + 1) * (2 : ℤ) ^ (m - 1) =
                2 * (((m : ℤ) + 1) * (2 : ℤ) ^ (m - 1)) by ring, ← ih]
              ring
          _ = ((m : ℤ) + 2) * (2 : ℤ) ^ m := by rw [hpow_m]; ring
    exact Nat.cast_injective hz
  exact ⟨hcard, heven⟩

private theorem sum_parts_card_H {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ lam ∈ H n, lam.2.parts.card = (n + 1) * (H n).card := by
  have hconj_mem : ∀ lam ∈ H n, (⟨lam.1, lam.2.conjugate⟩ : SizedPartition) ∈ H n := by
    intro lam hlam
    rw [mem_H_iff hn] at hlam ⊢
    rw [perimeter_def, Nat.Partition.largestPart_conjugate, Nat.Partition.card_conjugate_parts,
      add_comm, ← perimeter_def]
    exact hlam
  have hsum_conj :
      ∑ lam ∈ H n, lam.2.conjugate.parts.card = ∑ lam ∈ H n, lam.2.parts.card := by
    refine Finset.sum_bij (fun lam _ ↦ ⟨lam.1, lam.2.conjugate⟩) hconj_mem ?_ ?_ ?_
    · rintro ⟨m₁, p₁⟩ _ ⟨m₂, p₂⟩ _ heq
      have hm : m₁ = m₂ := congrArg Sigma.fst heq
      subst hm
      have hp : p₁.conjugate = p₂.conjugate := eq_of_heq (Sigma.ext_iff.mp heq).2
      have hp' : p₁ = p₂ := by simpa using congrArg Nat.Partition.conjugate hp
      subst hp'; rfl
    · exact fun lam hlam ↦ ⟨⟨lam.1, lam.2.conjugate⟩, hconj_mem lam hlam, by simp⟩
    · exact fun _ _ ↦ rfl
  calc 2 * ∑ lam ∈ H n, lam.2.parts.card
      = (∑ lam ∈ H n, lam.2.parts.card) + ∑ lam ∈ H n, lam.2.parts.card := two_mul _
    _ = (∑ lam ∈ H n, lam.2.parts.card) + ∑ lam ∈ H n, lam.2.conjugate.parts.card := by
          rw [hsum_conj]
    _ = ∑ lam ∈ H n, (lam.2.parts.card + lam.2.conjugate.parts.card) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ _lam ∈ H n, (n + 1) := by
          refine Finset.sum_congr rfl fun lam hlam ↦ ?_
          have hpos := (mem_H_iff_pos.mp hlam).1
          have hper := (mem_H_iff_pos.mp hlam).2
          have ⟨_, _⟩ := largestPart_add_card_of_pos hpos lam.2
          rw [Nat.Partition.card_conjugate_parts, perimeter_def] at *
          omega
    _ = (n + 1) * (H n).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Corollary `thm:diff_even_odd` (`main.tex:442-448`)**: in `ℕ`,
$2 \cdot a_e = n \cdot 2^{n-2}$ for all $n \ge 2$. -/
theorem two_mul_totalEvenParts {n : ℕ} (hn : 2 ≤ n) :
    2 * totalEvenParts n = n * 2 ^ (n - 2) :=
  card_H_and_totalEvenParts_rec.2 hn

/-- **Corollary `thm:diff_even_odd` (`main.tex:442-448`)**: in `ℕ`,
$2 \cdot a_o = (n + 2) \cdot 2^{n-2}$ for all $n \ge 2$. -/
theorem two_mul_totalOddParts {n : ℕ} (hn : 2 ≤ n) :
    2 * totalOddParts n = (n + 2) * 2 ^ (n - 2) := by
  have hadd : totalOddParts n + totalEvenParts n = ∑ lam ∈ H n, lam.2.parts.card := by
    rw [totalOddParts_def, totalEvenParts_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun lam _ ↦ oddCount_add_evenCount lam.2
  have hparts := sum_parts_card_H (by omega : 1 ≤ n)
  have hcard := card_H_and_totalEvenParts_rec.1 (by omega : 1 ≤ n)
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [hcard, hpow] at hparts
  have h2 : 2 * totalOddParts n + 2 * totalEvenParts n = (2 * n + 2) * 2 ^ (n - 2) := by
    calc 2 * totalOddParts n + 2 * totalEvenParts n
        = 2 * ∑ lam ∈ H n, lam.2.parts.card := by rw [← mul_add, hadd]
      _ = (2 * n + 2) * 2 ^ (n - 2) := by rw [hparts]; ring
  rw [two_mul_totalEvenParts hn] at h2
  have hsub : 2 * totalOddParts n = (2 * n + 2) * 2 ^ (n - 2) - n * 2 ^ (n - 2) := by omega
  rw [hsub, ← Nat.sub_mul]
  congr 1; omega

/-- Closed formula in `ℕ` for $a_o$ (`main.tex:445`) when $n \ge 3$. -/
theorem totalOddParts_eq {n : ℕ} (hn : 3 ≤ n) :
    totalOddParts n = (n + 2) * 2 ^ (n - 3) := by
  have h := two_mul_totalOddParts (by omega : 2 ≤ n)
  rw [show n - 2 = (n - 3) + 1 by omega, pow_succ'] at h
  have h' : 2 * totalOddParts n = 2 * ((n + 2) * 2 ^ (n - 3)) := by rw [h]; ring
  exact Nat.mul_left_cancel Nat.two_pos h'

/-- Closed formula in `ℕ` for $a_e$ (`main.tex:445`) when $n \ge 3$. -/
theorem totalEvenParts_eq {n : ℕ} (hn : 3 ≤ n) :
    totalEvenParts n = n * 2 ^ (n - 3) := by
  have h := two_mul_totalEvenParts (by omega : 2 ≤ n)
  rw [show n - 2 = (n - 3) + 1 by omega, pow_succ'] at h
  have h' : 2 * totalEvenParts n = 2 * (n * 2 ^ (n - 3)) := by rw [h]; ring
  exact Nat.mul_left_cancel Nat.two_pos h'

/-- Rational closed formula for $a_o$ (`main.tex:445`) valid for all $n \ge 2$. -/
theorem totalOddParts_rat_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalOddParts n : ℚ) = (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
  have hq : (2 : ℚ) * (totalOddParts n : ℚ) = ((n + 2 : ℕ) : ℚ) * (2 : ℚ) ^ (n - 2) := by
    exact_mod_cast two_mul_totalOddParts hn
  have hpow : (2 : ℚ) ^ ((n : ℤ) - 2) = (2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
    rw [show ((n : ℤ) - 2) = ((n : ℤ) - 3) + 1 by omega,
      zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
  have hpow' : (2 : ℚ) ^ (n - 2) = (2 : ℚ) ^ ((n : ℤ) - 2) := by
    rw [← zpow_natCast (2 : ℚ) (n - 2), show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
  rw [hpow', hpow] at hq
  push_cast at hq
  linarith

/-- Rational closed formula for $a_e$ (`main.tex:445`) valid for all $n \ge 2$. -/
theorem totalEvenParts_rat_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalEvenParts n : ℚ) = (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
  have hq : (2 : ℚ) * (totalEvenParts n : ℚ) = (n : ℚ) * (2 : ℚ) ^ (n - 2) := by
    exact_mod_cast two_mul_totalEvenParts hn
  have hpow : (2 : ℚ) ^ ((n : ℤ) - 2) = (2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
    rw [show ((n : ℤ) - 2) = ((n : ℤ) - 3) + 1 by omega,
      zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
  have hpow' : (2 : ℚ) ^ (n - 2) = (2 : ℚ) ^ ((n : ℤ) - 2) := by
    rw [← zpow_natCast (2 : ℚ) (n - 2), show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
  rw [hpow', hpow] at hq
  linarith

/-- Average difference between the numbers of odd parts and even parts over $\mathcal{H}_n$
equals $1/2$ for all $n \ge 2$ (`main.tex:447`). -/
theorem diff_even_odd_avg {n : ℕ} (hn : 2 ≤ n) :
    (totalOddParts n : ℚ) / (H n).card - (totalEvenParts n : ℚ) / (H n).card = 1 / 2 := by
  rw [card_H_and_totalEvenParts_rec.1 (by omega), totalOddParts_rat_eq hn, totalEvenParts_rat_eq hn]
  have hpow : ((2 ^ (n - 1) : ℕ) : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1) := by
    push_cast
    rw [← zpow_natCast (2 : ℚ) (n - 1), show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
  have hpow2 : (2 : ℚ) ^ ((n : ℤ) - 1) = (4 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3) := by
    rw [show ((n : ℤ) - 1) = ((n : ℤ) - 3) + 2 by omega, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num; ring
  have hne : (2 : ℚ) ^ ((n : ℤ) - 3) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [hpow, hpow2]
  field_simp
  ring

end Papers.arxiv_2204_02879
