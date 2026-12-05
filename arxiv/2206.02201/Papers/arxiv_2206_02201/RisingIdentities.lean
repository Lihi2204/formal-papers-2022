module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2206_02201.Defs

import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Rising-Factorial Identities, Double-Factorial Reductions, and Pole/Index Discrepancies

This module formalizes assertions (iii), (iv), and (v) of the main theorem together with Remarks
6, 7, and 8 of Paweł J. Szabłowski,
*Polynomial identities that involve binomial coefficients, double and rising factorials and their
probabilistic interpretations and proofs* (`arXiv:2206.02201`), under standard Lean axioms.

## Main declarations

- **Assertion (iii) and pole discrepancy witnesses**:
  `sum_neg_one_pow_choose_mul_zPochhammer_div`,
  `sum_neg_one_pow_choose_mul_ascPochhammer_div`,
  `sum_zPochhammer_div_ne_at_one_neg_one`,
  `tendsto_abs_zPochhammer_neg_one_nhdsNE_one`.
- **Remark 8(i), (iii) and alternating rising-factorial convolution**:
  `sum_neg_one_pow_choose_ascPochhammer_mul`,
  `sum_neg_one_pow_choose_sub_ascPochhammer_mul`.
- **Assertions (iv)–(v) and Remark 8(ii)**:
  `sum_neg_one_pow_choose_ascPochhammer_mul_sum_div_cancelled`,
  `sum_neg_one_pow_choose_ascPochhammer_mul_sum_div`,
  `sum_neg_one_pow_choose_sum_choose_pow_ascPochhammer`,
  `sum_neg_one_pow_choose_inv_two_pow_sum_ascPochhammer`.

## Source correspondence

- `main.tex`:
  - `\label{Ex1}` (lines 130–136): `sum_neg_one_pow_choose_mul_zPochhammer_div`,
    `sum_neg_one_pow_choose_mul_ascPochhammer_div`, together with pole witnesses
    `sum_zPochhammer_div_ne_at_one_neg_one` and
    `tendsto_abs_zPochhammer_neg_one_nhdsNE_one`.
  - `\label{Ex2}` (lines 138–151): `sum_neg_one_pow_choose_ascPochhammer_mul_sum_div` and
    `sum_neg_one_pow_choose_ascPochhammer_mul_sum_div_cancelled`.
  - `\label{Ex3}` (lines 153–165):
    `sum_neg_one_pow_choose_sum_choose_pow_ascPochhammer`.
  - Remark 8(i) (lines 326–343): `sum_neg_one_pow_choose_ascPochhammer_mul` (first
    display; the Chu–Vandermonde identity in lines 340–342 is `ascPochhammer_eval_add`
    in `Papers.arxiv_2206_02201.Defs`).
  - Remark 8(ii) (lines 345–358):
    `sum_neg_one_pow_choose_inv_two_pow_sum_ascPochhammer`.
  - Remark 8(iii) (lines 360–374): `sum_neg_one_pow_choose_sub_ascPochhammer_mul`.

## Formalization notes

- Section 2, Theorem 1 assertion (iii) (`\label{Ex1}`, lines 130–136): stated without pole
  exclusions on `β` and `m`. At `n = 1`, `m = -1`, `β = 1` (`β ≠ 0`), `(1)^(-1)` has a simple
  pole at `β = 1`, and the literal quotient evaluates to `-1 ≠ 0`
  (`sum_zPochhammer_div_ne_at_one_neg_one`,
  `tendsto_abs_zPochhammer_neg_one_nhdsNE_one`).
- Section 2, Remark 8(iii) (lines 360–374): the displayed sum is indexed up to `n` relying on
  `1 / (-r)! = 0`; in `ℕ`, the truncated subtraction `n - m - k` is avoided by summing over
  `Finset.Icc k (n - k)`.
-/

@[expose] public section

namespace Papers.arxiv_2206_02201

open Polynomial Filter

open scoped Nat

/-! ### 0. Shared algebraic and sign helpers -/

private lemma neg_one_pow_eq_neg_one_pow_mul_sub {R : Type*} [Ring R] {n j : ℕ} (hjn : j ≤ n) :
    (-1 : R) ^ j = (-1 : R) ^ n * (-1 : R) ^ (n - j) := by
  have h1 : (-1 : R) ^ j * ((-1 : R) ^ (n - j) * (-1 : R) ^ (n - j)) = (-1 : R) ^ j := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  have hn_eq : (-1 : R) ^ n = (-1 : R) ^ j * (-1 : R) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hn_eq, mul_assoc, h1]

private lemma ascPochhammer_eval_ne_zero_of_le {K : Type*} [Field K] {β : K} {j n : ℕ}
    (hjn : j ≤ n) (hβ : (_root_.ascPochhammer K n).eval β ≠ 0) :
    (_root_.ascPochhammer K j).eval β ≠ 0 := by
  have hsplit :
      (_root_.ascPochhammer K n).eval β =
        (_root_.ascPochhammer K j).eval β *
          (_root_.ascPochhammer K (n - j)).eval (β + j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjn, ascPochhammer_eval_add_right]
  exact left_ne_zero_of_mul (hsplit ▸ hβ)

private lemma zNonpole_add_natCast_sub_natCast {K : Type*} [Field K] {β : K} {m : ℤ} {n : ℕ}
    (hβ : (_root_.ascPochhammer K n).eval β ≠ 0) (hm : ∀ j ≤ n, ZNonpole (β + j) m) :
    ZNonpole (β + n) (m - n) := by
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · rcases le_or_gt 0 (m - n) with hmn_nn | hmn_neg
    · exact zNonpole_of_nonneg hmn_nn
    · intro _
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm_nn).symm⟩
      have hkn : k ≤ n := by omega
      have hlen : (-((k : ℤ) - (n : ℤ))).toNat = n - k := by omega
      have harg : β + (n : K) + (((k : ℤ) - (n : ℤ) : ℤ) : K) = β + (k : K) := by
        push_cast; ring
      rw [hlen, harg]
      have hsplit :
          (_root_.ascPochhammer K n).eval β =
            (_root_.ascPochhammer K k).eval β *
              (_root_.ascPochhammer K (n - k)).eval (β + k) := by
        conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add_right]
      exact right_ne_zero_of_mul (hsplit ▸ hβ)
  · clear hβ
    induction n generalizing β m with
    | zero => simpa using hm 0 le_rfl
    | succ n ih =>
      have h1 : ZNonpole (β + n) (m - n) :=
        ih (fun j hj ↦ hm j (Nat.le_succ_of_le hj)) hm_neg
      have h2 : ZNonpole (β + 1 + n) (m - n) := by
        have hm' : ∀ j ≤ n, ZNonpole ((β + 1) + j) m := fun j hj ↦ by
          simpa [Nat.cast_succ, add_assoc, add_comm (1 : K)] using
            hm (j + 1) (Nat.succ_le_succ hj)
        exact ih hm' hm_neg
      have hmn_neg : m - (n : ℤ) < 0 := by omega
      have h2' : ZNonpole ((β + n) + 1) (m - n) := by
        simpa [add_assoc, add_comm (1 : K)] using h2
      have hprop := zNonpole_add_one_sub_one hmn_neg h1 h2'
      simpa [Nat.cast_succ, add_assoc, sub_sub] using hprop

private lemma sum_neg_one_pow_choose_mul_zPochhammer_div_field {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (m : ℤ) {β : K} (hβ : (_root_.ascPochhammer K n).eval β ≠ 0)
    (hm : ∀ j ≤ n, ZNonpole (β + j) m) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * (n.choose j : K) *
          (zPochhammer β ((j : ℤ) + m) / zPochhammer β (j : ℤ)) =
      (-1 : K) ^ n * (n.factorial : K) * Ring.choose (m : K) n *
        (zPochhammer β m / zPochhammer β (n : ℤ)) := by
  have hterm :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : K) ^ j * (n.choose j : K) *
            (zPochhammer β ((j : ℤ) + m) / zPochhammer β (j : ℤ))) =
        (-1 : K) ^ n *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : K) ^ (n - j) * (n.choose j : K) * zPochhammer (β + j) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hj_ne : (_root_.ascPochhammer K j).eval β ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hjn hβ
    rw [zPochhammer_add_div_zPochhammer_natCast β j m hj_ne (hm j hjn),
      neg_one_pow_eq_neg_one_pow_mul_sub (R := K) hjn]
    ring
  rw [hterm, sum_neg_one_pow_choose_mul_zPochhammer_shift β m n hm,
    ← zPochhammer_div_zPochhammer_natCast β n m hβ
      (zNonpole_add_natCast_sub_natCast hβ hm)]
  ring

private lemma nat_choose_mul_choose_mul_choose_factorial {n m k : ℕ} (hkm : k ≤ m)
    (hmnk : m ≤ n - k) :
    n.choose m * m.choose k * (n - m).choose k * k ! * (m - k)! * (n - m - k)! =
      n.choose k * (n - k)! := by
  have hmn : m ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hknm : k ≤ n - m := by omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  calc
    n.choose m * m.choose k * (n - m).choose k * k ! * (m - k)! * (n - m - k)! * k !
      = n.choose m * (m.choose k * k ! * (m - k)!) *
          ((n - m).choose k * k ! * (n - m - k)!) := by ring
    _ = n.choose m * m ! * (n - m)! := by
        rw [Nat.choose_mul_factorial_mul_factorial hkm,
          Nat.choose_mul_factorial_mul_factorial hknm]
    _ = n ! := Nat.choose_mul_factorial_mul_factorial hmn
    _ = n.choose k * k ! * (n - k)! := (Nat.choose_mul_factorial_mul_factorial hkn).symm
    _ = n.choose k * (n - k)! * k ! := by ring

private lemma nat_factorial_div_mul_choose_even {r k : ℕ} (hkr : k ≤ r) :
    (2 * r - k).choose r * r ! * (r - k)! = (2 * r - k)! := by
  have hle : r ≤ 2 * r - k := by omega
  have hsub : 2 * r - k - r = r - k := by omega
  simpa [hsub] using Nat.choose_mul_factorial_mul_factorial hle

private lemma nat_factorial_mul_choose_even {r k : ℕ} (hkr : k ≤ r) :
    (2 * r).choose k * r ! * (2 * r - k).choose r =
      ((2 * r)! / r !) * r.choose k := by
  have hr_dvd : r ! ∣ (2 * r)! := by
    have h1 : (2 * r).choose r * r ! * r ! = (2 * r)! := by
      simpa [show 2 * r - r = r by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    exact ⟨(2 * r).choose r * r !, by linarith⟩
  have hpos : 0 < (2 * r - k)! * (r - k)! * k ! * r ! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * r)
  have h2 := nat_factorial_div_mul_choose_even hkr
  have h3 := Nat.choose_mul_factorial_mul_factorial hkr
  have hsub : 2 * r - k - r = r - k := by omega
  calc
    (2 * r).choose k * r ! * (2 * r - k).choose r * ((2 * r - k)! * (r - k)! * k ! * r !)
      = ((2 * r).choose k * k ! * (2 * r - k)!) *
          ((2 * r - k).choose r * r ! * (r - k)!) * r ! := by ring
    _ = (2 * r)! * (2 * r - k)! * r ! := by rw [h1, h2]
    _ = ((2 * r)! / r ! * r !) * (2 * r - k)! * r ! := by
        rw [Nat.div_mul_cancel hr_dvd]
    _ = ((2 * r)! / r !) * (r.choose k * k ! * (r - k)!) * (2 * r - k)! * r ! := by
        rw [h3]
    _ = (2 * r)! / r ! * r.choose k * ((2 * r - k)! * (r - k)! * k ! * r !) := by ring

/-! ### 1. Assertion (iii) and pole discrepancy witnesses -/



/-- **Assertion (iii) of the main theorem** for integer-order rising factorials over `ℂ`: when
`(_root_.ascPochhammer ℂ n).eval β ≠ 0` and `∀ j ≤ n, ZNonpole (β + j) m`,
`∑ j ∈ range (n + 1), (-1)^j * n.choose j * zPochhammer β (j + m) / zPochhammer β j =
(-1)^n * n! * Ring.choose m n * zPochhammer β m / zPochhammer β n`. -/
theorem sum_neg_one_pow_choose_mul_zPochhammer_div (n : ℕ) (m : ℤ) {β : ℂ}
    (hβ : (_root_.ascPochhammer ℂ n).eval β ≠ 0) (hm : ∀ j ≤ n, ZNonpole (β + j) m) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ j * (n.choose j : ℂ) *
          (zPochhammer β ((j : ℤ) + m) / zPochhammer β (j : ℤ)) =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * Ring.choose (m : ℂ) n *
        (zPochhammer β m / zPochhammer β (n : ℤ)) :=
  sum_neg_one_pow_choose_mul_zPochhammer_div_field n m hβ hm

/-- **Nonnegative-order specialization of assertion (iii)** using `ascPochhammer` over `ℂ`: when
`(ascPochhammer ℂ n).eval β ≠ 0`,
`∑ j ∈ range (n + 1), (-1)^j * n.choose j * (β)^{(j + m)} / (β)^{(j)} =
(-1)^n * n! * m.choose n * (β)^{(m)} / (β)^{(n)}`. -/
theorem sum_neg_one_pow_choose_mul_ascPochhammer_div (n m : ℕ) {β : ℂ}
    (hβ : (_root_.ascPochhammer ℂ n).eval β ≠ 0) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ j * (n.choose j : ℂ) *
          ((_root_.ascPochhammer ℂ (j + m)).eval β / (_root_.ascPochhammer ℂ j).eval β) =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (m.choose n : ℂ) *
        ((_root_.ascPochhammer ℂ m).eval β / (_root_.ascPochhammer ℂ n).eval β) := by
  have hm : ∀ j ≤ n, ZNonpole (β + j) (m : ℤ) :=
    fun j _ ↦ zNonpole_of_nonneg (Int.natCast_nonneg m)
  have h := sum_neg_one_pow_choose_mul_zPochhammer_div n (m : ℤ) hβ hm
  simp only [← Int.natCast_add, zPochhammer_natCast, Int.cast_natCast,
    Ring.choose_natCast] at h
  exact h

/-- **Pole discrepancy witness for the unguarded quotient identity** at `n = 1`, `m = -1`, and
`β = 1 ≠ 0`: the left-hand side evaluates to `-1` while the right-hand side evaluates to `0` at
the simple pole `β = 1` of `(β)^{(-1)}`. -/
theorem sum_zPochhammer_div_ne_at_one_neg_one :
    (1 : ℂ) ≠ 0 ∧
      (∑ j ∈ Finset.range (1 + 1),
          (-1 : ℂ) ^ j * ((1 : ℕ).choose j : ℂ) *
            (zPochhammer (1 : ℂ) ((j : ℤ) + (-1 : ℤ)) /
              zPochhammer (1 : ℂ) (j : ℤ))) = -1 ∧
      (-1 : ℂ) ^ (1 : ℕ) * ((1 : ℕ).factorial : ℂ) * Ring.choose ((-1 : ℤ) : ℂ) 1 *
        (zPochhammer (1 : ℂ) (-1 : ℤ) / zPochhammer (1 : ℂ) ((1 : ℕ) : ℤ)) = 0 ∧
      (∑ j ∈ Finset.range (1 + 1),
          (-1 : ℂ) ^ j * ((1 : ℕ).choose j : ℂ) *
            (zPochhammer (1 : ℂ) ((j : ℤ) + (-1 : ℤ)) /
              zPochhammer (1 : ℂ) (j : ℤ))) ≠
        (-1 : ℂ) ^ (1 : ℕ) * ((1 : ℕ).factorial : ℂ) * Ring.choose ((-1 : ℤ) : ℂ) 1 *
          (zPochhammer (1 : ℂ) (-1 : ℤ) / zPochhammer (1 : ℂ) ((1 : ℕ) : ℤ)) := by
  have hpole : zPochhammer (1 : ℂ) (-1 : ℤ) = 0 := by
    have hneg : (-1 : ℤ) = -((1 : ℕ) : ℤ) := rfl
    rw [hneg, zPochhammer_neg_natCast]
    simp
  have hlhs :
      (∑ j ∈ Finset.range (1 + 1),
          (-1 : ℂ) ^ j * ((1 : ℕ).choose j : ℂ) *
            (zPochhammer (1 : ℂ) ((j : ℤ) + (-1 : ℤ)) /
              zPochhammer (1 : ℂ) (j : ℤ))) = -1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hpole]
  have hrhs :
      (-1 : ℂ) ^ (1 : ℕ) * ((1 : ℕ).factorial : ℂ) * Ring.choose ((-1 : ℤ) : ℂ) 1 *
        (zPochhammer (1 : ℂ) (-1 : ℤ) / zPochhammer (1 : ℂ) ((1 : ℕ) : ℤ)) = 0 := by
    simp [hpole]
  refine ⟨one_ne_zero, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num




open scoped Topology

/-- **Genuine simple-pole blow-up witness at `β = 1` for `(β)^{(-1)}`:** as `x → 1` along `≠ 1`,
`|zPochhammer x (-1)| → +∞`. -/
theorem tendsto_abs_zPochhammer_neg_one_nhdsNE_one :
    Tendsto (fun x : ℝ ↦ |zPochhammer x (-1)|) (nhdsWithin 1 {1}ᶜ) atTop := by
  have hfun : (fun x : ℝ ↦ |zPochhammer x (-1)|) = fun x : ℝ ↦ ‖(x - 1)⁻¹‖ := by
    ext x
    have hneg : (-1 : ℤ) = -((1 : ℕ) : ℤ) := rfl
    rw [hneg, zPochhammer_neg_natCast]
    simp [Real.norm_eq_abs]
  rw [hfun]
  have hsub : Tendsto (fun x : ℝ ↦ x - 1) (nhdsWithin 1 {1}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ ↦ x - 1) := continuous_id.sub continuous_const
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_ne_zero.mpr hx
  exact tendsto_norm_inv_nhdsNE_zero_atTop.comp hsub


/-! ### 2. Alternating rising-factorial convolutions -/


private lemma ascPochhammer_eval_neg_natCast (d m : ℕ) :
    (ascPochhammer ℂ m).eval (-(d : ℂ)) =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * (d.choose m : ℂ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private lemma coeff_one_sub_X_pow (d k : ℕ) :
    ((1 - X : ℂ[X]) ^ d).coeff k = (-1 : ℂ) ^ k * (d.choose k : ℂ) := by
  have hrew : (1 - X : ℂ[X]) = C (-1 : ℂ) * (X + C (-1 : ℂ)) := by
    simp only [map_neg, map_one]; ring
  rw [hrew, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hkd : k ≤ d
  · have hpow : (-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - k) = (-1 : ℂ) ^ k :=
      (neg_one_pow_eq_neg_one_pow_mul_sub (R := ℂ) hkd).symm
    calc
      (-1 : ℂ) ^ d * ((-1 : ℂ) ^ (d - k) * (d.choose k : ℂ))
        = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - k)) * (d.choose k : ℂ) := by ring
      _ = (-1 : ℂ) ^ k * (d.choose k : ℂ) := by rw [hpow]
  · have hlt : d < k := not_le.mp hkd
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    ring

private lemma coeff_one_sub_X_sq_pow (d n : ℕ) :
    ((1 - X ^ 2 : ℂ[X]) ^ d).coeff n =
      if Odd n then 0 else (-1 : ℂ) ^ (n / 2) * (d.choose (n / 2) : ℂ) := by
  have hrew : (1 - X ^ 2 : ℂ[X]) = C (1 : ℂ) + C (-1 : ℂ) * X ^ 2 := by
    simp only [map_one, map_neg]; ring
  have hcomm : Commute (C (1 : ℂ)) (C (-1 : ℂ) * X ^ 2) := Commute.all _ _
  rw [hrew, hcomm.add_pow, finsetSum_coeff]
  have hterm :
      (∑ i ∈ Finset.range (d + 1),
          (C (1 : ℂ) ^ i * (C (-1 : ℂ) * X ^ 2) ^ (d - i) * (d.choose i : ℂ[X])).coeff n) =
        ∑ j ∈ Finset.range (d + 1),
          (if 2 * j = n then (-1 : ℂ) ^ j * (d.choose j : ℂ) else 0) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsub : d - (d - j) = j := Nat.sub_sub_self hjd
    simp only [Nat.add_sub_cancel]
    rw [hsub, ← C_pow, one_pow, C_1, mul_pow, ← C_pow, ← pow_mul, mul_comm 2 j, one_mul,
      ← C_eq_natCast, mul_assoc, mul_comm (X ^ (j * 2)), ← mul_assoc, ← map_mul,
      coeff_C_mul_X_pow, Nat.choose_symm hjd]
    simp only [eq_comm (a := n)]
  rw [hterm]
  split_ifs with hodd
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]
    intro h2j
    exact absurd ⟨j, by omega⟩ (Nat.not_even_iff_odd.mpr hodd)
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have huniq :
        (∑ j ∈ Finset.range (d + 1),
            if 2 * j = n then (-1 : ℂ) ^ j * (d.choose j : ℂ) else 0) =
          ∑ j ∈ Finset.range (d + 1),
            if j = n / 2 then (-1 : ℂ) ^ j * (d.choose j : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : 2 * j = n ↔ j = n / 2 := by
        rcases heven with ⟨k, rfl⟩
        omega
      simp [hiff]
    rw [huniq, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_range, not_lt] at hmem
      rw [Nat.choose_eq_zero_of_lt hmem, Nat.cast_zero, mul_zero]

/-- **Alternating rising-factorial convolution:** unconditionally for all `n : ℕ` and `β : ℂ`,
`∑ m ∈ range (n + 1), (-1)^(n - m) * n.choose m * (β)^{(n - m)} * (β)^{(m)}` vanishes for odd
`n` and equals `(n! / (n / 2)!) * (β)^{(n / 2)}` for even `n`. -/
theorem sum_neg_one_pow_choose_ascPochhammer_mul (n : ℕ) (β : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
          (ascPochhammer ℂ (n - m)).eval β * (ascPochhammer ℂ m).eval β =
      if Odd n then 0 else ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) *
        (ascPochhammer ℂ (n / 2)).eval β := by
  let P : ℂ[X] := ∑ m ∈ Finset.range (n + 1),
    C ((-1 : ℂ) ^ (n - m) * (n.choose m : ℂ)) * ascPochhammer ℂ (n - m) * ascPochhammer ℂ m
  let Q : ℂ[X] := if Odd n then 0
    else C ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) * ascPochhammer ℂ (n / 2)
  have heval_P : ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
        (ascPochhammer ℂ (n - m)).eval z * (ascPochhammer ℂ m).eval z := fun z ↦ by
    simp [P, eval_finsetSum, mul_assoc]
  have heval_Q : ∀ z : ℂ, Q.eval z = if Odd n then 0
      else ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) * (ascPochhammer ℂ (n / 2)).eval z := by
    intro z
    by_cases hodd : Odd n <;> simp [Q, hodd]
  rw [← heval_P β, ← heval_Q β]
  have hneg_nat : ∀ d : ℕ, P.eval (-(d : ℂ)) = Q.eval (-(d : ℂ)) := by
    intro d
    rw [heval_P, heval_Q]
    have hpoly : ((1 - X : ℂ[X]) ^ d * (1 + X : ℂ[X]) ^ d).coeff n =
        ((1 - X ^ 2 : ℂ[X]) ^ d).coeff n := by
      rw [← mul_pow]
      congr 2
      ring
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      ((1 - X : ℂ[X]) ^ d).coeff a * ((1 + X : ℂ[X]) ^ d).coeff b),
      Nat.succ_eq_add_one, ← Finset.sum_range_reflect] at hpoly
    have hcoeff_sum :
        (∑ m ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (n - m) * (d.choose (n - m) : ℂ) * (d.choose m : ℂ)) =
          if Odd n then 0 else (-1 : ℂ) ^ (n / 2) * (d.choose (n / 2) : ℂ) := by
      have hterm :
          (∑ m ∈ Finset.range (n + 1),
              ((1 - X : ℂ[X]) ^ d).coeff (n - m) * ((1 + X : ℂ[X]) ^ d).coeff m) =
            ∑ m ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ (n - m) * (d.choose (n - m) : ℂ) * (d.choose m : ℂ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [coeff_one_sub_X_pow, coeff_one_add_X_pow]
      have hrefl :
          (∑ m ∈ Finset.range (n + 1),
              ((1 - X : ℂ[X]) ^ d).coeff (n - m) * ((1 + X : ℂ[X]) ^ d).coeff m) =
            ∑ x ∈ Finset.range (n + 1),
              ((1 - X : ℂ[X]) ^ d).coeff (n + 1 - 1 - x) *
                ((1 + X : ℂ[X]) ^ d).coeff (n - (n + 1 - 1 - x)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hmn]
      rw [← hterm, hrefl]
      exact hpoly.trans (coeff_one_sub_X_sq_pow d n)
    have hmatch :
        (∑ m ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
              (ascPochhammer ℂ (n - m)).eval (-(d : ℂ)) *
              (ascPochhammer ℂ m).eval (-(d : ℂ))) =
          (-1 : ℂ) ^ n * (n.factorial : ℂ) *
            ∑ m ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ (n - m) * (d.choose (n - m) : ℂ) * (d.choose m : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast]
      have hfac : (n.choose m : ℂ) * ((n - m).factorial : ℂ) * (m.factorial : ℂ) =
          (n.factorial : ℂ) := by
        rw [mul_right_comm]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
      have hsign : (-1 : ℂ) ^ (n - m) * ((-1 : ℂ) ^ (n - m) * (-1 : ℂ) ^ m) =
          (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - m) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
          neg_one_pow_eq_neg_one_pow_mul_sub (R := ℂ) hmn]
      calc
        (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
            ((-1 : ℂ) ^ (n - m) * ((n - m).factorial : ℂ) * (d.choose (n - m) : ℂ)) *
            ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (d.choose m : ℂ))
          = ((-1 : ℂ) ^ (n - m) * ((-1 : ℂ) ^ (n - m) * (-1 : ℂ) ^ m)) *
              ((n.choose m : ℂ) * ((n - m).factorial : ℂ) * (m.factorial : ℂ)) *
              (d.choose (n - m) : ℂ) * (d.choose m : ℂ) := by ring
        _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - m) * (n.factorial : ℂ) *
              (d.choose (n - m) : ℂ) * (d.choose m : ℂ) := by rw [hsign, hfac]
        _ = (-1 : ℂ) ^ n * (n.factorial : ℂ) *
              ((-1 : ℂ) ^ (n - m) * (d.choose (n - m) : ℂ) * (d.choose m : ℂ)) := by ring
    rw [hmatch, hcoeff_sum]
    split_ifs with hodd
    · simp
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      have hpow : (-1 : ℂ) ^ n = 1 := heven.neg_one_pow
      have hne : ((n / 2).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n / 2))
      rw [hpow, one_mul, ascPochhammer_eval_neg_natCast]
      field_simp [hne]
  have hinf : ((fun d : ℕ ↦ -(d : ℂ)) '' Set.univ).Infinite :=
    Set.infinite_univ.image fun a _ b _ hab ↦ Nat.cast_injective (neg_inj.mp hab)
  have hsub : (fun d : ℕ ↦ -(d : ℂ)) '' Set.univ ⊆ { z : ℂ | P.eval z = Q.eval z } := by
    rintro _ ⟨d, _, rfl⟩
    exact hneg_nat d
  rw [Polynomial.eq_of_infinite_eval_eq P Q (hinf.mono hsub)]

private lemma sum_neg_one_pow_factorial_div_ascPochhammer_cancelled {n k : ℕ} (hkn : k ≤ n)
    (β : ℂ) :
    ∑ m ∈ Finset.Icc k (n - k),
        (-1 : ℂ) ^ (m - k) *
          (((n - k).factorial : ℂ) / (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
          (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β =
      if Odd n then 0
      else (((n / 2).factorial : ℂ) * ((n - k).choose (n / 2) : ℂ)) *
        (ascPochhammer ℂ (n / 2)).eval β := by
  by_cases h2k : 2 * k ≤ n
  · set N : ℕ := n - 2 * k
    have hIcc_eq : Finset.Icc k (n - k) = (Finset.range (N + 1)).image (fun s ↦ k + s) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        exact ⟨m - k, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩
        omega
    rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hconv :
        (∑ s ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ (k + s - k) *
              (((n - k).factorial : ℂ) /
                (((k + s - k).factorial : ℂ) * ((n - (k + s) - k).factorial : ℂ))) *
              (ascPochhammer ℂ (k + s - k)).eval (β + k) *
              (ascPochhammer ℂ (n - (k + s))).eval β) =
          (((n - k).factorial : ℂ) / (N.factorial : ℂ)) * (ascPochhammer ℂ k).eval β *
            ∑ s ∈ Finset.range (N + 1),
              (-1 : ℂ) ^ s * (N.choose s : ℂ) *
                (ascPochhammer ℂ (N - s)).eval (β + k) *
                (ascPochhammer ℂ s).eval (β + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsN : s ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hsub1 : k + s - k = s := by omega
      have hsub2 : n - (k + s) - k = N - s := by omega
      have hsub3 : n - (k + s) = k + (N - s) := by omega
      rw [hsub1, hsub2, hsub3, ascPochhammer_eval_add_right]
      have hchoose : (N.choose s : ℂ) * (s.factorial : ℂ) * ((N - s).factorial : ℂ) =
          (N.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsN
      have hs_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hNs_ne : ((N - s).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - s))
      have hN_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      field_simp [hs_ne, hNs_ne, hN_ne]
      calc
        ((n - k).factorial : ℂ) * (ascPochhammer ℂ s).eval (β + k) *
            (ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (N - s)).eval (β + k) * (N.factorial : ℂ)
          = ((n - k).factorial : ℂ) * (ascPochhammer ℂ s).eval (β + k) *
              (ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (N - s)).eval (β + k) *
              ((N.choose s : ℂ) * (s.factorial : ℂ) * ((N - s).factorial : ℂ)) := by rw [hchoose]
        _ = ((n - k).factorial : ℂ) * (s.factorial : ℂ) * ((N - s).factorial : ℂ) *
              (ascPochhammer ℂ s).eval (β + k) * (ascPochhammer ℂ k).eval β *
              (ascPochhammer ℂ (N - s)).eval (β + k) * (N.choose s : ℂ) := by ring
    have hsign :
        (∑ s ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ s * (N.choose s : ℂ) *
              (ascPochhammer ℂ (N - s)).eval (β + k) *
              (ascPochhammer ℂ s).eval (β + k)) =
          (-1 : ℂ) ^ N *
            ∑ s ∈ Finset.range (N + 1),
              (-1 : ℂ) ^ (N - s) * (N.choose s : ℂ) *
                (ascPochhammer ℂ (N - s)).eval (β + k) *
                (ascPochhammer ℂ s).eval (β + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsN : s ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      rw [neg_one_pow_eq_neg_one_pow_mul_sub (R := ℂ) hsN]
      ring
    rw [hconv, hsign, sum_neg_one_pow_choose_ascPochhammer_mul]
    have hodd_iff : Odd N ↔ Odd n := by
      have hN_eq : n = N + 2 * k := by omega
      rw [hN_eq, Nat.odd_add]
      simp
    split_ifs with hodd_N hodd_n hodd_n2
    · simp
    · exact absurd (hodd_iff.mp hodd_N) hodd_n
    · exact absurd (hodd_iff.mpr hodd_n2) hodd_N
    · have heven_n : Even n := Nat.not_odd_iff_even.mp hodd_n2
      have heven_N : Even N := Nat.not_odd_iff_even.mp hodd_N
      obtain ⟨r, rfl⟩ := heven_n
      rw [← two_mul]
      have hN_eq : N = 2 * r - 2 * k := by dsimp only [N]; omega
      have hr : 2 * r / 2 = r := by omega
      have hN_half : N / 2 = r - k := by omega
      have hkr : k ≤ r := by omega
      have hN_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hN2_ne : ((N / 2).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N / 2))
      have hpoch : (ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (N / 2)).eval (β + k) =
          (ascPochhammer ℂ r).eval β := by
        rw [← ascPochhammer_eval_add_right, show k + N / 2 = r by omega]
      have hnat : (2 * r - k).factorial =
          (2 * r - k).choose r * r.factorial * (N / 2).factorial := by
        rw [hN_half]
        exact (nat_factorial_div_mul_choose_even hkr).symm
      have hcast : ((2 * r - k).factorial : ℂ) =
          ((2 * r - k).choose r : ℂ) * (r.factorial : ℂ) * ((N / 2).factorial : ℂ) := by
        exact_mod_cast hnat
      have hN_fac_eq : (N.factorial : ℂ) = ((2 * r - 2 * k).factorial : ℂ) := by rw [hN_eq]
      rw [hr, heven_N.neg_one_pow, one_mul, hN_fac_eq]
      calc
        ((2 * r - k).factorial : ℂ) / ((2 * r - 2 * k).factorial : ℂ) *
            (ascPochhammer ℂ k).eval β *
            (((2 * r - 2 * k).factorial : ℂ) / ((N / 2).factorial : ℂ) *
              (ascPochhammer ℂ (N / 2)).eval (β + k))
          = ((2 * r - k).factorial : ℂ) / ((N / 2).factorial : ℂ) *
              (((2 * r - 2 * k).factorial : ℂ) / ((2 * r - 2 * k).factorial : ℂ)) *
              ((ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (N / 2)).eval (β + k)) := by ring
        _ = ((2 * r - k).factorial : ℂ) / ((N / 2).factorial : ℂ) *
              (ascPochhammer ℂ r).eval β := by
            rw [← hN_fac_eq, div_self hN_ne, mul_one, hpoch]
        _ = (r.factorial : ℂ) * ((2 * r - k).choose r : ℂ) * (ascPochhammer ℂ r).eval β := by
            rw [hcast]
            field_simp [hN2_ne]
  · have hlt : n - k < k := by omega
    rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]
    symm
    split_ifs with hodd
    · rfl
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      rcases heven with ⟨r, rfl⟩
      rw [← two_mul]
      have hchoose : (2 * r - k).choose (2 * r / 2) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [hchoose]
      simp

/-- **Sub-range alternating rising-factorial convolution:** for all `k ≤ n` and `β : ℂ`,
`∑ m ∈ Finset.Icc k (n - k), (-1)^(m - k) * ((n - k)! / ((m - k)! * (n - m - k)!)) *
(β)^{(m)} * (β)^{(n - m)}` vanishes for odd `n` and equals
`(n / 2)! * (n - k).choose (n / 2) * (β)^{(k)} * (β)^{(n / 2)}` for even `n`. -/
theorem sum_neg_one_pow_choose_sub_ascPochhammer_mul {n k : ℕ} (hkn : k ≤ n) (β : ℂ) :
    ∑ m ∈ Finset.Icc k (n - k),
        (-1 : ℂ) ^ (m - k) *
          (((n - k).factorial : ℂ) / (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
          (ascPochhammer ℂ m).eval β * (ascPochhammer ℂ (n - m)).eval β =
      if Odd n then 0
      else (((n / 2).factorial : ℂ) * ((n - k).choose (n / 2) : ℂ)) *
        (ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (n / 2)).eval β := by
  have h := congrArg ((ascPochhammer ℂ k).eval β * ·)
    (sum_neg_one_pow_factorial_div_ascPochhammer_cancelled hkn β)
  rw [Finset.mul_sum] at h
  have h1 :
      (∑ m ∈ Finset.Icc k (n - k),
          (ascPochhammer ℂ k).eval β *
            ((-1 : ℂ) ^ (m - k) *
              (((n - k).factorial : ℂ) /
                (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
              (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β)) =
        ∑ m ∈ Finset.Icc k (n - k),
          (-1 : ℂ) ^ (m - k) *
            (((n - k).factorial : ℂ) /
              (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
            (ascPochhammer ℂ m).eval β * (ascPochhammer ℂ (n - m)).eval β := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hm).1
    have hsplit : (ascPochhammer ℂ m).eval β =
        (ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (m - k)).eval (β + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_eval_add_right]
    rw [hsplit]
    ring
  rw [h1] at h
  rw [h]
  split_ifs <;> ring


/-! ### 3. Assertions (iv)–(v) and Remark 8(ii) -/



/-- **Pole-free cancelled form of assertion (iv):** unconditionally for all `n : ℕ` and
`β, ρ : ℂ`,
`∑ m ∈ range (n + 1), (-1)^m * n.choose m * ∑ k ∈ range (m + 1),
  m.choose k * (n - m).choose k * ρ^k * k! * (β + k)^{(m - k)} * (β)^{(n - m)}`
vanishes for odd `n` and equals `(n! / (n / 2)!) * (β)^{(n / 2)} * (1 - ρ)^(n / 2)` for even
`n`. -/
theorem sum_neg_one_pow_choose_ascPochhammer_mul_sum_div_cancelled (n : ℕ) (β ρ : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ m * (n.choose m : ℂ) *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
              (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β =
      if Odd n then 0
      else ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) *
        (ascPochhammer ℂ (n / 2)).eval β * (1 - ρ) ^ (n / 2) := by
  have hext :
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ m * (n.choose m : ℂ) *
            ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
                (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ m * (n.choose m : ℂ) *
              ((m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
                (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [Finset.mul_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt hnot, Nat.cast_zero]
    ring
  rw [hext, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ m * (n.choose m : ℂ) *
            ((m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
              (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β)) =
        if Odd n then 0
        else if 2 * k ≤ n then
          ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) *
            (ascPochhammer ℂ (n / 2)).eval β * (((n / 2).choose k : ℂ) * (-ρ) ^ k)
        else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsub_m :
        (∑ m ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ m * (n.choose m : ℂ) *
              ((m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
                (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β)) =
          ∑ m ∈ Finset.Icc k (n - k),
            (-1 : ℂ) ^ m * (n.choose m : ℂ) *
              ((m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
                (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β) := by
      symm
      refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
      · rw [Finset.mem_Icc] at hm
        rw [Finset.mem_range]
        omega
      · have hm_le : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        rw [Finset.mem_Icc, not_and, not_le] at hnot
        by_cases hmk : k ≤ m
        · have h1 : n - k < m := hnot hmk
          have hlt : n - m < k := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
          ring
        · have hlt : m < k := not_le.mp hmk
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
          ring
    have hfact_m :
        (∑ m ∈ Finset.Icc k (n - k),
            (-1 : ℂ) ^ m * (n.choose m : ℂ) *
              ((m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
                (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β)) =
          ((n.choose k : ℂ) * (-ρ) ^ k) *
            ∑ m ∈ Finset.Icc k (n - k),
              (-1 : ℂ) ^ (m - k) *
                (((n - k).factorial : ℂ) /
                  (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
                (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hkm : k ≤ m := hm.1
      have hmnk : m ≤ n - k := hm.2
      have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hnmk_ne : ((n - m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m - k))
      have hnat :
          (n.choose m : ℂ) * (m.choose k : ℂ) * ((n - m).choose k : ℂ) * (k.factorial : ℂ) =
            (n.choose k : ℂ) * ((n - k).factorial : ℂ) /
              (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ)) := by
        rw [eq_div_iff (mul_ne_zero hmk_ne hnmk_ne),
          ← mul_assoc _ ((m - k).factorial : ℂ) ((n - m - k).factorial : ℂ)]
        exact_mod_cast nat_choose_mul_choose_mul_choose_factorial hkm hmnk
      have hsign : (-1 : ℂ) ^ m * ρ ^ k = (-ρ) ^ k * (-1 : ℂ) ^ (m - k) := by
        rw [show (-ρ : ℂ) = (-1 : ℂ) * ρ by ring, mul_pow,
          show (-1 : ℂ) ^ m = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m - k) by
            rw [← pow_add, Nat.add_sub_of_le hkm]]
        ring
      calc
        (-1 : ℂ) ^ m * (n.choose m : ℂ) *
            ((m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k * (k.factorial : ℂ) *
              (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β)
          = ((-1 : ℂ) ^ m * ρ ^ k) *
              ((n.choose m : ℂ) * (m.choose k : ℂ) * ((n - m).choose k : ℂ) * (k.factorial : ℂ)) *
              (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β := by ring
        _ = (-ρ) ^ k * (-1 : ℂ) ^ (m - k) *
              ((n.choose k : ℂ) * ((n - k).factorial : ℂ) /
                (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
              (ascPochhammer ℂ (m - k)).eval (β + k) * (ascPochhammer ℂ (n - m)).eval β := by
            rw [hsign, hnat]
        _ = (n.choose k : ℂ) * (-ρ) ^ k *
              ((-1 : ℂ) ^ (m - k) *
                (((n - k).factorial : ℂ) /
                  (((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ))) *
                (ascPochhammer ℂ (m - k)).eval (β + k) *
                (ascPochhammer ℂ (n - m)).eval β) := by
            field_simp [hmk_ne, hnmk_ne]
    rw [hsub_m, hfact_m, sum_neg_one_pow_factorial_div_ascPochhammer_cancelled hkn β]
    split_ifs with hodd h2k
    · simp
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      rcases heven with ⟨r, rfl⟩
      rw [← two_mul]
      have hkr : k ≤ r := by omega
      have hhalf : 2 * r / 2 = r := by omega
      have hr_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hnat : (2 * r).choose k * r.factorial * (2 * r - k).choose r =
          ((2 * r).factorial / r.factorial) * r.choose k :=
        nat_factorial_mul_choose_even hkr
      have hr_dvd : r.factorial ∣ (2 * r).factorial := by
        have h1 : (2 * r).choose r * r ! * r ! = (2 * r)! := by
          simpa [show 2 * r - r = r by omega] using
            Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
        exact ⟨(2 * r).choose r * r !, by linarith⟩
      have hcast : ((2 * r).choose k : ℂ) * (r.factorial : ℂ) * ((2 * r - k).choose r : ℂ) =
          (((2 * r).factorial : ℂ) / (r.factorial : ℂ)) * (r.choose k : ℂ) := by
        have hc : ((2 * r).choose k : ℂ) * (r.factorial : ℂ) * ((2 * r - k).choose r : ℂ) =
            (((2 * r).factorial / r.factorial : ℕ) : ℂ) * (r.choose k : ℂ) := by
          exact_mod_cast hnat
        rw [hc, Nat.cast_div hr_dvd hr_ne]
      rw [hhalf]
      calc
        (2 * r).choose k * (-ρ) ^ k *
            ((r.factorial : ℂ) * ((2 * r - k).choose r : ℂ) * (ascPochhammer ℂ r).eval β)
          = (((2 * r).choose k : ℂ) * (r.factorial : ℂ) * ((2 * r - k).choose r : ℂ)) *
              (ascPochhammer ℂ r).eval β * (-ρ) ^ k := by ring
        _ = ((2 * r).factorial : ℂ) / (r.factorial : ℂ) *
              (ascPochhammer ℂ r).eval β * ((r.choose k : ℂ) * (-ρ) ^ k) := by
            rw [hcast]; ring
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      rcases heven with ⟨r, rfl⟩
      rw [← two_mul]
      have hlt : 2 * r - k < r := by omega
      rw [show 2 * r / 2 = r by omega, Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [Finset.sum_congr rfl hinner]
  split_ifs with hodd
  · simp
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    rcases heven with ⟨r, rfl⟩
    rw [← two_mul]
    have hhalf : 2 * r / 2 = r := by omega
    have hr2r : r ≤ 2 * r := by omega
    have hsum_k :
        (∑ k ∈ Finset.range (2 * r + 1),
            if 2 * k ≤ 2 * r then
              ((2 * r).factorial : ℂ) / (r.factorial : ℂ) * (ascPochhammer ℂ r).eval β *
                ((r.choose k : ℂ) * (-ρ) ^ k)
            else 0) =
          ((2 * r).factorial : ℂ) / (r.factorial : ℂ) * (ascPochhammer ℂ r).eval β *
            ∑ k ∈ Finset.range (r + 1), (r.choose k : ℂ) * (-ρ) ^ k := by
      have hsub :
          (∑ k ∈ Finset.range (2 * r + 1),
              if 2 * k ≤ 2 * r then
                ((2 * r).factorial : ℂ) / (r.factorial : ℂ) * (ascPochhammer ℂ r).eval β *
                  ((r.choose k : ℂ) * (-ρ) ^ k)
              else 0) =
            ∑ k ∈ Finset.range (r + 1),
              ((2 * r).factorial : ℂ) / (r.factorial : ℂ) * (ascPochhammer ℂ r).eval β *
                ((r.choose k : ℂ) * (-ρ) ^ k) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp; omega) fun _ _ ↦ rfl
      rw [hsub, Finset.mul_sum]
    have hbin : (1 - ρ) ^ r = ∑ k ∈ Finset.range (r + 1), (r.choose k : ℂ) * (-ρ) ^ k := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hhalf, hsum_k, hbin]

/-- **Assertion (iv) of the main theorem:** unconditionally for all `n : ℕ` and `β, ρ : ℂ`,
`∑ m ∈ range (n + 1), (-1)^m * n.choose m * (β)^{(m)} * (β)^{(n - m)} *
  ∑ k ∈ range (m + 1), m.choose k * (n - m).choose k * (ρ^k * k! / (β)^{(k)})`
vanishes for odd `n` and equals `(n! / (n / 2)!) * (β)^{(n / 2)} * (1 - ρ)^(n / 2)` for even
`n`. -/
theorem sum_neg_one_pow_choose_ascPochhammer_mul_sum_div (n : ℕ) (β ρ : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ m * (n.choose m : ℂ) *
          (ascPochhammer ℂ m).eval β * (ascPochhammer ℂ (n - m)).eval β *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
              (ρ ^ k * (k.factorial : ℂ) / (ascPochhammer ℂ k).eval β) =
      if Odd n then 0
      else ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) *
        (ascPochhammer ℂ (n / 2)).eval β * (1 - ρ) ^ (n / 2) := by
  rw [← sum_neg_one_pow_choose_ascPochhammer_mul_sum_div_cancelled n β ρ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases hknm : k ≤ n - m
  · by_cases hk0 : (ascPochhammer ℂ k).eval β = 0
    · have hm0 : (ascPochhammer ℂ m).eval β = 0 := by
        conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_eval_add_right]
        rw [hk0, zero_mul]
      have hnm0 : (ascPochhammer ℂ (n - m)).eval β = 0 := by
        conv_lhs => rw [← Nat.add_sub_of_le hknm, ascPochhammer_eval_add_right]
        rw [hk0, zero_mul]
      simp [hm0, hnm0]
    · have hm_split : (ascPochhammer ℂ m).eval β =
          (ascPochhammer ℂ k).eval β * (ascPochhammer ℂ (m - k)).eval (β + k) := by
        conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_eval_add_right]
      rw [hm_split]
      field_simp [hk0]
  · have hlt : n - m < k := not_le.mp hknm
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- **Assertion (v) of the main theorem:** unconditionally for all `n : ℕ` and `β, ρ : ℂ`,
`∑ m ∈ range (n + 1), (-1)^(n - m) * n.choose m *
  ∑ j ∈ range (m + 1), m.choose j * (1 - ρ)^j * ρ^(m - j) * (β)^{(n - j)} * (β + m - j)^{(j)}`
vanishes for odd `n` and equals `(n! / (n / 2)!) * (β)^{(n / 2)} * (1 - ρ)^(n / 2)` for even
`n`. -/
theorem sum_neg_one_pow_choose_sum_choose_pow_ascPochhammer (n : ℕ) (β ρ : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℂ) * (1 - ρ) ^ j * ρ ^ (m - j) *
              (ascPochhammer ℂ (n - j)).eval β *
              (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ)) =
      if Odd n then 0
      else ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) *
        (ascPochhammer ℂ (n / 2)).eval β * (1 - ρ) ^ (n / 2) := by
  set u : ℂ := 1 - ρ
  have hρ : ρ = 1 - u := by dsimp only [u]; ring
  have h1 :
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
            ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℂ) * u ^ j * ρ ^ (m - j) *
                (ascPochhammer ℂ (n - j)).eval β *
                (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * u ^ j * (ascPochhammer ℂ (n - j)).eval β *
            ∑ r ∈ Finset.range (n - j + 1),
              (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) * ρ ^ r *
                (ascPochhammer ℂ j).eval (β + r) := by
    have hext :
        (∑ m ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : ℂ) * u ^ j * ρ ^ (m - j) *
                  (ascPochhammer ℂ (n - j)).eval β *
                  (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) =
          ∑ m ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
                ((m.choose j : ℂ) * u ^ j * ρ ^ (m - j) *
                  (ascPochhammer ℂ (n - j)).eval β *
                  (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [Finset.mul_sum]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [Nat.choose_eq_zero_of_lt hnot, Nat.cast_zero]
      ring
    rw [hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hIcc :
        (∑ m ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
              ((m.choose j : ℂ) * u ^ j * ρ ^ (m - j) *
                (ascPochhammer ℂ (n - j)).eval β *
                (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ)))) =
          ∑ m ∈ (Finset.range (n - j + 1)).image (fun r ↦ j + r),
            (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
              ((m.choose j : ℂ) * u ^ j * ρ ^ (m - j) *
                (ascPochhammer ℂ (n - j)).eval β *
                (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) := by
      symm
      refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
      · rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        rw [Finset.mem_range] at hr ⊢
        omega
      · rw [Finset.mem_range] at hm
        · have hlt : m < j := by
            by_contra hjm
            push Not at hjm
            exact hnot (Finset.mem_image.mpr ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩)
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
          ring
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n - j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have harg : β + ((j + r : ℕ) : ℂ) - (j : ℂ) = β + (r : ℂ) := by push_cast; ring
    have hch : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
      have h1 := Nat.choose_mul (n := n) (k := j + r) (s := j) (by omega)
      rwa [Nat.add_sub_cancel_left] at h1
    have hch_c : (n.choose (j + r) : ℂ) * ((j + r).choose j : ℂ) =
        (n.choose j : ℂ) * ((n - j).choose r : ℂ) := by
      exact_mod_cast hch
    rw [Nat.add_sub_cancel_left, harg, show n - (j + r) = n - j - r by omega]
    calc
      (-1 : ℂ) ^ (n - j - r) * (n.choose (j + r) : ℂ) *
          (((j + r).choose j : ℂ) * u ^ j * ρ ^ r *
            (ascPochhammer ℂ (n - j)).eval β * (ascPochhammer ℂ j).eval (β + r))
        = (-1 : ℂ) ^ (n - j - r) * ((n.choose (j + r) : ℂ) * ((j + r).choose j : ℂ)) *
            u ^ j * ρ ^ r * (ascPochhammer ℂ (n - j)).eval β *
            (ascPochhammer ℂ j).eval (β + r) := by
          ring
      _ = (-1 : ℂ) ^ (n - j - r) * ((n.choose j : ℂ) * ((n - j).choose r : ℂ)) *
            u ^ j * ρ ^ r * (ascPochhammer ℂ (n - j)).eval β *
            (ascPochhammer ℂ j).eval (β + r) := by
          rw [hch_c]
      _ = (n.choose j : ℂ) * u ^ j * (ascPochhammer ℂ (n - j)).eval β *
            ((-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) * ρ ^ r *
              (ascPochhammer ℂ j).eval (β + r)) := by ring
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (∑ r ∈ Finset.range (n - j + 1),
          (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) * ρ ^ r *
            (ascPochhammer ℂ j).eval (β + r)) =
        ∑ l ∈ Finset.range (n - j + 1),
          ((n - j).choose l : ℂ) * (-u) ^ l *
            if n - j - l ≤ j then
              ((n - j - l).factorial : ℂ) * (j.choose (n - j - l) : ℂ) *
                (ascPochhammer ℂ (j - (n - j - l))).eval (β + (n - j : ℕ))
            else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hexp :
        (∑ r ∈ Finset.range (n - j + 1),
            (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) * ρ ^ r *
              (ascPochhammer ℂ j).eval (β + r)) =
          ∑ r ∈ Finset.range (n - j + 1),
            ∑ l ∈ Finset.range (n - j + 1),
              (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) *
                ((r.choose l : ℂ) * (-u) ^ l) * (ascPochhammer ℂ j).eval (β + r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n - j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hbin : ρ ^ r = ∑ l ∈ Finset.range (r + 1), (r.choose l : ℂ) * (-u) ^ l := by
        rw [hρ, sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      have hbin2 : (∑ l ∈ Finset.range (r + 1), (r.choose l : ℂ) * (-u) ^ l) =
          ∑ l ∈ Finset.range (n - j + 1), (r.choose l : ℂ) * (-u) ^ l := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        rw [Nat.choose_eq_zero_of_lt hnot, Nat.cast_zero, zero_mul]
      rw [hbin, hbin2, Finset.mul_sum, Finset.sum_mul]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n - j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hsub_r :
        (∑ r ∈ Finset.range (n - j + 1),
            (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) *
              ((r.choose l : ℂ) * (-u) ^ l) * (ascPochhammer ℂ j).eval (β + r)) =
          ((n - j).choose l : ℂ) * (-u) ^ l *
            ∑ t ∈ Finset.range (n - j - l + 1),
              (-1 : ℂ) ^ (n - j - l - t) * ((n - j - l).choose t : ℂ) *
                (ascPochhammer ℂ j).eval (β + (l : ℂ) + (t : ℂ)) := by
      have himg :
          (∑ r ∈ Finset.range (n - j + 1),
              (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) *
                ((r.choose l : ℂ) * (-u) ^ l) * (ascPochhammer ℂ j).eval (β + r)) =
            ∑ r ∈ (Finset.range (n - j - l + 1)).image (fun t ↦ l + t),
              (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) *
                ((r.choose l : ℂ) * (-u) ^ l) * (ascPochhammer ℂ j).eval (β + r) := by
        symm
        refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
        · rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
          rw [Finset.mem_range] at ht ⊢
          omega
        · rw [Finset.mem_range] at hr
          have hlt : r < l := by
            by_contra hlr
            push Not at hlr
            exact hnot (Finset.mem_image.mpr ⟨r - l, Finset.mem_range.mpr (by omega), by omega⟩)
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
          ring
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htl : t ≤ n - j - l := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      have hch : (n - j).choose (l + t) * (l + t).choose l =
          (n - j).choose l * (n - j - l).choose t := by
        have h1 := Nat.choose_mul (n := n - j) (k := l + t) (s := l) (by omega)
        rwa [Nat.add_sub_cancel_left] at h1
      have hch_c : ((n - j).choose (l + t) : ℂ) * ((l + t).choose l : ℂ) =
          ((n - j).choose l : ℂ) * ((n - j - l).choose t : ℂ) := by
        exact_mod_cast hch
      have hsub_t : n - j - (l + t) = n - j - l - t := by omega
      have harg_t : β + ((l + t : ℕ) : ℂ) = β + (l : ℂ) + (t : ℂ) := by push_cast; ring
      rw [hsub_t, harg_t]
      calc
        (-1 : ℂ) ^ (n - j - l - t) * ((n - j).choose (l + t) : ℂ) *
            (((l + t).choose l : ℂ) * (-u) ^ l) *
            (ascPochhammer ℂ j).eval (β + (l : ℂ) + (t : ℂ))
          = (-1 : ℂ) ^ (n - j - l - t) *
              (((n - j).choose (l + t) : ℂ) * ((l + t).choose l : ℂ)) * (-u) ^ l *
              (ascPochhammer ℂ j).eval (β + (l : ℂ) + (t : ℂ)) := by ring
        _ = (-1 : ℂ) ^ (n - j - l - t) *
              (((n - j).choose l : ℂ) * ((n - j - l).choose t : ℂ)) * (-u) ^ l *
              (ascPochhammer ℂ j).eval (β + (l : ℂ) + (t : ℂ)) := by rw [hch_c]
        _ = ((n - j).choose l : ℂ) * (-u) ^ l *
              ((-1 : ℂ) ^ (n - j - l - t) * ((n - j - l).choose t : ℂ) *
                (ascPochhammer ℂ j).eval (β + (l : ℂ) + (t : ℂ))) := by ring
    rw [hsub_r, sum_neg_one_pow_choose_mul_ascPochhammer_shift]
    have hshift : β + (l : ℂ) + ((n - j - l : ℕ) : ℂ) = β + ((n - j : ℕ) : ℂ) := by
      have hsum : (l : ℂ) + ((n - j - l : ℕ) : ℂ) = ((n - j : ℕ) : ℂ) := by
        exact_mod_cast Nat.add_sub_of_le hln
      linear_combination hsum
    rw [hshift]
  rw [h1]
  have h3 :
      (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * u ^ j * (ascPochhammer ℂ (n - j)).eval β *
            ∑ r ∈ Finset.range (n - j + 1),
              (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) * ρ ^ r *
                (ascPochhammer ℂ j).eval (β + r)) =
        ∑ k ∈ Finset.range (n + 1),
          u ^ k * (ascPochhammer ℂ k).eval β *
            ∑ j ∈ Finset.range (k + 1),
              if n - k ≤ j then
                (-1 : ℂ) ^ (k - j) * (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) *
                  ((n - k).factorial : ℂ) * (j.choose (n - k) : ℂ)
              else 0 := by
    have hsub1 :
        (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * u ^ j * (ascPochhammer ℂ (n - j)).eval β *
              ∑ r ∈ Finset.range (n - j + 1),
                (-1 : ℂ) ^ (n - j - r) * ((n - j).choose r : ℂ) * ρ ^ r *
                  (ascPochhammer ℂ j).eval (β + r)) =
          ∑ j ∈ Finset.range (n + 1),
            ∑ l ∈ Finset.range (n - j + 1),
              if n - j - l ≤ j then
                (-1 : ℂ) ^ l * (n.choose j : ℂ) * ((n - j).choose l : ℂ) *
                  ((n - j - l).factorial : ℂ) * (j.choose (n - j - l) : ℂ) *
                  u ^ (j + l) * (ascPochhammer ℂ (j + l)).eval β
              else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [h2 j hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hln : l ≤ n - j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      split_ifs with hle
      · have hpoch :
            (ascPochhammer ℂ (n - j)).eval β *
                (ascPochhammer ℂ (j - (n - j - l))).eval (β + (n - j : ℕ)) =
              (ascPochhammer ℂ (j + l)).eval β := by
          rw [← ascPochhammer_eval_add_right, show n - j + (j - (n - j - l)) = j + l by omega]
        have hupow : u ^ j * (-u) ^ l = (-1 : ℂ) ^ l * u ^ (j + l) := by
          rw [show (-u : ℂ) = (-1 : ℂ) * u by ring, mul_pow, pow_add]
          ring
        calc
          (n.choose j : ℂ) * u ^ j * (ascPochhammer ℂ (n - j)).eval β *
              (((n - j).choose l : ℂ) * (-u) ^ l *
                (((n - j - l).factorial : ℂ) * (j.choose (n - j - l) : ℂ) *
                  (ascPochhammer ℂ (j - (n - j - l))).eval (β + ((n - j : ℕ) : ℂ))))
            = (n.choose j : ℂ) * ((n - j).choose l : ℂ) * ((n - j - l).factorial : ℂ) *
                (j.choose (n - j - l) : ℂ) * (u ^ j * (-u) ^ l) *
                ((ascPochhammer ℂ (n - j)).eval β *
                  (ascPochhammer ℂ (j - (n - j - l))).eval (β + (n - j : ℕ))) := by ring
          _ = (-1 : ℂ) ^ l * (n.choose j : ℂ) * ((n - j).choose l : ℂ) *
                ((n - j - l).factorial : ℂ) * (j.choose (n - j - l) : ℂ) *
                u ^ (j + l) * (ascPochhammer ℂ (j + l)).eval β := by rw [hupow, hpoch]; ring
      · ring
    rw [hsub1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (Finset.range (n + 1)) (fun j ↦ Finset.range (n - j + 1)),
      Finset.sum_sigma' (Finset.range (n + 1)) (fun k ↦ Finset.range (k + 1))]
    have hbij :
        (∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (n - j + 1)),
            if n - p.1 - p.2 ≤ p.1 then
              (-1 : ℂ) ^ p.2 * (n.choose p.1 : ℂ) * ((n - p.1).choose p.2 : ℂ) *
                ((n - p.1 - p.2).factorial : ℂ) * (p.1.choose (n - p.1 - p.2) : ℂ) *
                u ^ (p.1 + p.2) * (ascPochhammer ℂ (p.1 + p.2)).eval β
            else 0) =
          ∑ q ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (k + 1)),
            if n - q.1 ≤ q.2 then
              (-1 : ℂ) ^ (q.1 - q.2) * (n.choose q.2 : ℂ) * ((n - q.2).choose (q.1 - q.2) : ℂ) *
                ((n - q.1).factorial : ℂ) * (q.2.choose (n - q.1) : ℂ) *
                u ^ q.1 * (ascPochhammer ℂ q.1).eval β
            else 0 := by
      refine Finset.sum_bij'
        (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
        (fun q _ ↦ ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
        omega
      · intro p _
        rcases p with ⟨a, b⟩
        simp only [Nat.add_sub_cancel_left]
      · intro q hq
        rcases q with ⟨k, j⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.inj_iff] at hq ⊢
        exact ⟨by omega, heq_of_eq rfl⟩
      · intro p _
        rcases p with ⟨a, b⟩
        simp only [Nat.add_sub_cancel_left, Nat.sub_sub]
    rw [hbij]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  rw [h3]
  have h4 : ∀ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1),
          if n - k ≤ j then
            (-1 : ℂ) ^ (k - j) * (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) *
              ((n - k).factorial : ℂ) * (j.choose (n - k) : ℂ)
          else 0) =
        if 2 * k = n then ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases h2k : n ≤ 2 * k
    · have hIcc :
          (∑ j ∈ Finset.range (k + 1),
              if n - k ≤ j then
                (-1 : ℂ) ^ (k - j) * (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) *
                  ((n - k).factorial : ℂ) * (j.choose (n - k) : ℂ)
              else 0) =
            ∑ j ∈ (Finset.range (2 * k - n + 1)).image (fun s ↦ k - s),
              (-1 : ℂ) ^ (k - j) * (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) *
                ((n - k).factorial : ℂ) * (j.choose (n - k) : ℂ) := by
        rw [← Finset.sum_filter]
        have hset : Finset.filter (fun j ↦ n - k ≤ j) (Finset.range (k + 1)) =
            (Finset.range (2 * k - n + 1)).image (fun s ↦ k - s) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro hj
            exact ⟨k - j, by omega, by omega⟩
          · rintro ⟨s, hs, rfl⟩
            omega
        rw [hset]
      rw [hIcc, Finset.sum_image (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        omega)]
      have hfac_term :
          (∑ s ∈ Finset.range (2 * k - n + 1),
              (-1 : ℂ) ^ (k - (k - s)) * (n.choose (k - s) : ℂ) *
                ((n - (k - s)).choose (k - (k - s)) : ℂ) *
                ((n - k).factorial : ℂ) * ((k - s).choose (n - k) : ℂ)) =
            ((n.factorial : ℂ) / (((n - k).factorial : ℂ) * ((2 * k - n).factorial : ℂ))) *
              ∑ s ∈ Finset.range (2 * k - n + 1),
                (-1 : ℂ) ^ s * ((2 * k - n).choose s : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s ≤ 2 * k - n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
        have hks : k - (k - s) = s := by omega
        have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        have h2kn_ne : ((2 * k - n).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k - n))
        have hnat :
            n.choose (k - s) * (n - (k - s)).choose s * (n - k)! * (k - s).choose (n - k) *
                (n - k)! * (2 * k - n)! =
              n ! * (2 * k - n).choose s := by
          have hch1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - s ≤ n)
          have hch2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n - (k - s))
          have hch3 := Nat.choose_mul_factorial_mul_factorial (by omega : n - k ≤ k - s)
          have hch4 := Nat.choose_mul_factorial_mul_factorial hs_le
          have ha : n - (k - s) - s = n - k := by omega
          have hb : k - s - (n - k) = 2 * k - n - s := by omega
          rw [ha] at hch2
          rw [hb] at hch3
          apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (k - s)! * (n - (k - s))! *
            (2 * k - n - s)! * s !)
          calc
            n.choose (k - s) * (n - (k - s)).choose s * (n - k)! * (k - s).choose (n - k) *
                (n - k)! * (2 * k - n)! * ((k - s)! * (n - (k - s))! * (2 * k - n - s)! * s !)
              = (n.choose (k - s) * (k - s)! * (n - (k - s))!) *
                  ((n - (k - s)).choose s * s ! * (n - k)!) *
                  ((k - s).choose (n - k) * (n - k)! * (2 * k - n - s)!) * (2 * k - n)! := by ring
            _ = n ! * (n - (k - s))! * (k - s)! * (2 * k - n)! := by rw [hch1, hch2, hch3]
            _ = n ! * (n - (k - s))! * (k - s)! *
                  ((2 * k - n).choose s * s ! * (2 * k - n - s)!) := by rw [hch4]
            _ = n ! * (2 * k - n).choose s *
                  ((k - s)! * (n - (k - s))! * (2 * k - n - s)! * s !) := by ring
        have hcast :
            (n.choose (k - s) : ℂ) * ((n - (k - s)).choose s : ℂ) * ((n - k).factorial : ℂ) *
                ((k - s).choose (n - k) : ℂ) =
              ((n.factorial : ℂ) / (((n - k).factorial : ℂ) * ((2 * k - n).factorial : ℂ))) *
                ((2 * k - n).choose s : ℂ) := by
          rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hnk_ne h2kn_ne)]
          have h1 :
              (n.choose (k - s) : ℂ) * ((n - (k - s)).choose s : ℂ) * ((n - k).factorial : ℂ) *
                  ((k - s).choose (n - k) : ℂ) *
                  (((n - k).factorial : ℂ) * ((2 * k - n).factorial : ℂ)) =
                (n.factorial : ℂ) * ((2 * k - n).choose s : ℂ) := by
            exact_mod_cast (by simpa only [mul_assoc] using hnat)
          linear_combination h1
        rw [hks, mul_assoc ((-1 : ℂ) ^ s), mul_assoc ((-1 : ℂ) ^ s), mul_assoc ((-1 : ℂ) ^ s),
          hcast]
        ring
      rw [hfac_term]
      have halt :
          (∑ s ∈ Finset.range (2 * k - n + 1), (-1 : ℂ) ^ s * ((2 * k - n).choose s : ℂ)) =
            if 2 * k - n = 0 then 1 else 0 := by
        split_ifs with hz
        · rw [hz]; simp
        · have hbin := add_pow (-1 : ℂ) (1 : ℂ) (2 * k - n)
          rw [neg_add_cancel, zero_pow hz] at hbin
          rw [hbin]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
      rw [halt]
      split_ifs with hzero h2kn
      · have hn_sub : n - k = n / 2 := by omega
        rw [hzero, hn_sub]
        simp
      · exfalso; omega
      · exfalso; omega
      · simp
    · have hzero :
          (∑ j ∈ Finset.range (k + 1),
              if n - k ≤ j then
                (-1 : ℂ) ^ (k - j) * (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) *
                  ((n - k).factorial : ℂ) * (j.choose (n - k) : ℂ)
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact ite_eq_right (by omega)
      rw [hzero, ite_eq_right (by omega)]
  have h4' : ∀ k ∈ Finset.range (n + 1),
      u ^ k * (ascPochhammer ℂ k).eval β *
        (∑ j ∈ Finset.range (k + 1),
          if n - k ≤ j then
            (-1 : ℂ) ^ (k - j) * (n.choose j : ℂ) * ((n - j).choose (k - j) : ℂ) *
              ((n - k).factorial : ℂ) * (j.choose (n - k) : ℂ)
          else 0) =
      u ^ k * (ascPochhammer ℂ k).eval β *
        if 2 * k = n then ((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) else 0 :=
    fun k hk ↦ by rw [h4 k hk]
  rw [Finset.sum_congr rfl h4']
  split_ifs with hodd
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h2k
    · exfalso
      exact (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩) hodd
    · simp
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    rcases heven with ⟨r, rfl⟩
    rw [← two_mul]
    have huniq :
        (∑ k ∈ Finset.range (2 * r + 1),
            u ^ k * (ascPochhammer ℂ k).eval β *
              if 2 * k = 2 * r then ((2 * r).factorial : ℂ) / ((2 * r / 2).factorial : ℂ) else 0) =
          ∑ k ∈ Finset.range (2 * r + 1),
            if k = r then
              u ^ k * (ascPochhammer ℂ k).eval β *
                (((2 * r).factorial : ℂ) / ((2 * r / 2).factorial : ℂ))
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkr : k = r
      · subst hkr; simp
      · have h2kr : 2 * k ≠ 2 * r := by omega
        simp [hkr, h2kr]
    rw [huniq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
      show 2 * r / 2 = r by omega]
    ring

/-- **Specialization of assertion (v) at `ρ = 1 / 2`** for all `n : ℕ` and `β : ℂ`:
`∑ m ∈ range (n + 1), (-1)^(n - m) * n.choose m * 2^(-(m : ℤ)) *
  ∑ j ∈ range (m + 1), m.choose j * (β)^{(n - j)} * (β + m - j)^{(j)}`
vanishes for odd `n` and equals `(n! / (2^(n / 2) * (n / 2)!)) * (β)^{(n / 2)}` for even `n`. -/
theorem sum_neg_one_pow_choose_inv_two_pow_sum_ascPochhammer (n : ℕ) (β : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) * (2 : ℂ) ^ (-(m : ℤ)) *
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval β *
              (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ)) =
      if Odd n then 0
      else ((n.factorial : ℂ) / ((2 : ℂ) ^ (n / 2) * ((n / 2).factorial : ℂ))) *
        (ascPochhammer ℂ (n / 2)).eval β := by
  have h := sum_neg_one_pow_choose_sum_choose_pow_ascPochhammer n β (1 / 2)
  have hlhs :
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
            ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℂ) * (1 - 1 / 2 : ℂ) ^ j * (1 / 2 : ℂ) ^ (m - j) *
                (ascPochhammer ℂ (n - j)).eval β *
                (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) =
        ∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) * (2 : ℂ) ^ (-(m : ℤ)) *
            ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval β *
                (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hpow : (1 - 1 / 2 : ℂ) ^ j * (1 / 2 : ℂ) ^ (m - j) = (2 : ℂ) ^ (-(m : ℤ)) := by
      rw [show (1 - 1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num, ← pow_add, Nat.add_sub_of_le hjm,
        one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    calc
      (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
          ((m.choose j : ℂ) * (1 - 1 / 2 : ℂ) ^ j * (1 / 2 : ℂ) ^ (m - j) *
            (ascPochhammer ℂ (n - j)).eval β *
            (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ)))
        = (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) *
            ((1 - 1 / 2 : ℂ) ^ j * (1 / 2 : ℂ) ^ (m - j)) *
            ((m.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval β *
              (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) := by ring
      _ = (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) * (2 : ℂ) ^ (-(m : ℤ)) *
            ((m.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval β *
              (ascPochhammer ℂ j).eval (β + (m : ℂ) - (j : ℂ))) := by
          rw [hpow]
  rw [hlhs] at h
  rw [h]
  split_ifs with hodd
  · rfl
  · rw [show (1 - 1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_pow]
    ring


end Papers.arxiv_2206_02201
