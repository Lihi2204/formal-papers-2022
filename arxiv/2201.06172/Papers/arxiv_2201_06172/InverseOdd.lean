module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Multiset.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2201_06172.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2201_06172.InverseCharTwo
import Papers.arxiv_2201_06172.Lemmas
import Papers.arxiv_2201_06172.SpectrumProperties

/-!
# The $c$-Differential Spectrum of the Inverse Function in Odd Characteristic

This module formalizes Subsection 4.1, `Lemma 5` (`[2020CEP]`) and `Theorem 3` (`thm-oddAPcN1`), of
Zhang–Yan (`arXiv:2201.06172v1`): the $c$-differential uniformity and $c$-differential spectrum of
the inverse power function $F(x) = x^{p^n-2}$ over finite fields $\mathbb{F}_{p^n}$ of odd
characteristic.

## Main declarations

* `Papers.arxiv_2201_06172.isPcN_inv_odd_zero`,
  `Papers.arxiv_2201_06172.isAPcN_inv_odd_of_chi_neg_one`,
  `Papers.arxiv_2201_06172.isAPcN_inv_odd_four`:
  Lemma 5 (`[2020CEP]`) on the $c$-differential uniformity of $x^{p^n-2}$ over $\mathbb{F}_{p^n}$
  ($p$ odd).
* `Papers.arxiv_2201_06172.cDiffSpectrumCount_inv_odd_case1` through
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_inv_odd_case6`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_inv_odd_eq_filter`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_inv_odd_case1` through
  `Papers.arxiv_2201_06172.cDiffSpectrum_inv_odd_case6`:
  **Theorem 3** (`thm-oddAPcN1`) giving the six $c$-differential spectra of $x^{p^n-2}$ over
  $\mathbb{F}_{p^n}$ ($p$ odd) for $c \ne 0, 1, 4, 4^{-1}$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Subsection 4.1, Lemma 5 (`lines 346–357`): `isPcN_inv_odd_zero`,
    `isAPcN_inv_odd_of_chi_neg_one`, `isAPcN_inv_odd_four`.
  * Subsection 4.1, Theorem 3 (`thm-oddAPcN1`, `lines 416–432`):
    `cDiffSpectrumCount_inv_odd_case1`–`cDiffSpectrumCount_inv_odd_case6`,
    `cDiffSpectrum_inv_odd_eq_filter`, and
    `cDiffSpectrum_inv_odd_case1`–`cDiffSpectrum_inv_odd_case6`.

## Formalization Notes

* In Lemma 5(iii) (`line 353`), for $c \in \{4, 4^{-1}\}$ in odd characteristic, the discriminant
  of $c x^2 + (2c - 1) x + c = 0$ (at $c = 4$) and $x^2 + c x + c = 0$ (at $c = 4^{-1}$) is $-15$
  up to a nonzero square, so $\chi(-15) \ne 1$ is required for ${}_c\Delta_F = 2$ (when
  $\chi(-15) = 1$, e.g. over $\mathbb{F}_{17}$, ${}_4\Delta_F = 3$; see
  `errata_lem5_iii_c_eq_four_counterexample` in `Papers.arxiv_2201_06172.Errata`).
* In Theorem 3 (`thm-oddAPcN1`), $9 < p^n$ ensures all listed spectrum counts are strictly
  positive; the count identities hold for all $n \ge 1$.
-/

public section

namespace Papers.arxiv_2201_06172

section OddCharacteristic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma natCard_option (α : Type*) [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

omit [Fintype F] [DecidableEq F] in
private lemma ringChar_ne_two_of_card_pow [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hq : Nat.card F = p ^ n) : ringChar F ≠ 2 := by
  classical
  let _ := Fintype.ofFinite F
  intro h2
  have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
  have hq_odd : Odd (Nat.card F) := by rw [hq]; exact hp_odd'.pow
  obtain ⟨m, _, hm⟩ := FiniteField.card F (ringChar F)
  rw [← Nat.card_eq_fintype_card, h2] at hm
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have hpow2 : 2 ^ (m : ℕ) = 2 * 2 ^ ((m : ℕ) - 1) := by
    conv_lhs => rw [show (m : ℕ) = ((m : ℕ) - 1) + 1 by omega, pow_succ']
  have hq_even : Even (Nat.card F) := ⟨2 ^ ((m : ℕ) - 1), by omega⟩
  exact (Nat.not_even_iff_odd.mpr hq_odd) hq_even

omit [Field F] [Fintype F] [DecidableEq F] in
private lemma two_lt_card_of_odd_prime_pow {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) : 2 < Nat.card F := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rw [hq]
  calc
    2 < 3 ^ 1 := by norm_num
    _ ≤ p ^ 1 := Nat.pow_le_pow_left hp3 1
    _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn

omit [Fintype F] [DecidableEq F] in
private lemma odd_pow_of_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (n : ℕ) :
    Odd (p ^ n) :=
  (hp.odd_of_ne_two hp_odd).pow

omit [Fintype F] [DecidableEq F] in
private lemma two_ne_zero_odd (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero hF

omit [Fintype F] [DecidableEq F] in
private lemma four_ne_zero_odd (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h4 : (4 : F) = 2 * 2 := by ring
  rw [h4]
  exact mul_ne_zero (two_ne_zero_odd hF) (two_ne_zero_odd hF)

private lemma quadraticChar_le_one_odd (a : F) : quadraticChar F a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases quadraticChar_dichotomy (F := F) ha with h | h <;> omega

omit [Fintype F] [DecidableEq F] in
private lemma inv_eq_cross_iff_odd {x c b : F} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    (x + 1)⁻¹ - c * x⁻¹ = b ↔ b * x ^ 2 + (b + c - 1) * x + c = 0 := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  constructor
  · intro h
    have hmul : x * (x + 1) * ((x + 1)⁻¹ - c * x⁻¹) = x * (x + 1) * b :=
      congrArg (x * (x + 1) * ·) h
    have hlhs : x * (x + 1) * ((x + 1)⁻¹ - c * x⁻¹) = x - c * (x + 1) := by
      calc
        x * (x + 1) * ((x + 1)⁻¹ - c * x⁻¹) =
            x * ((x + 1) * (x + 1)⁻¹) - c * ((x * x⁻¹) * (x + 1)) := by ring
        _ = x - c * (x + 1) := by rw [mul_inv_cancel₀ hx1', mul_inv_cancel₀ hx0]; ring
    rw [hlhs] at hmul
    linear_combination -hmul
  · intro h
    have hmul : x * (x + 1) * ((x + 1)⁻¹ - c * x⁻¹) = x * (x + 1) * b := by
      calc
        x * (x + 1) * ((x + 1)⁻¹ - c * x⁻¹) =
            x * ((x + 1) * (x + 1)⁻¹) - c * ((x * x⁻¹) * (x + 1)) := by ring
        _ = x - c * (x + 1) := by rw [mul_inv_cancel₀ hx1', mul_inv_cancel₀ hx0]; ring
        _ = x * (x + 1) * b - (b * x ^ 2 + (b + c - 1) * x + c) := by ring
        _ = x * (x + 1) * b := by rw [h, sub_zero]
    exact mul_left_cancel₀ (mul_ne_zero hx0 hx1') hmul

omit [Fintype F] [DecidableEq F] in
private lemma card_inv_eq_one_odd [Finite F] {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Nat.card {x : F // (x + 1)⁻¹ - c * x⁻¹ = (1 : F)} =
      Nat.card {x : F // x ^ 2 + c * x + c = 0} + 1 := by
  classical
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = (1 : F)} ≃
      Option {x : F // x ^ 2 + c * x + c = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hx0 : x = 0 then none
        else some ⟨x, by
          have hx1 : x ≠ -1 := by
            rintro rfl
            simp only [neg_add_cancel, inv_zero, inv_neg, inv_one, mul_neg, mul_one, zero_sub,
              neg_neg] at hx
            exact hc1 hx
          rw [inv_eq_cross_iff_odd hx0 hx1] at hx
          linear_combination hx⟩
      invFun := fun
        | none => ⟨0, by simp⟩
        | some ⟨x, hx⟩ => ⟨x, by
            have hx0 : x ≠ 0 := by rintro rfl; simp [hc0] at hx
            have hx1 : x ≠ -1 := by
              rintro rfl
              exact one_ne_zero (by linear_combination hx : (1 : F) = 0)
            rw [inv_eq_cross_iff_odd hx0 hx1]
            linear_combination hx⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        dsimp only
        split_ifs with hx0
        · subst hx0; rfl
        · rfl
      right_inv := fun
        | none => (by simp)
        | some ⟨x, hx⟩ => by
            have hx0 : x ≠ 0 := by rintro rfl; simp [hc0] at hx
            simp [hx0] }
  rw [Nat.card_congr e, natCard_option]

omit [Fintype F] [DecidableEq F] in
private lemma card_inv_eq_self_odd [Finite F] {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Nat.card {x : F // (x + 1)⁻¹ - c * x⁻¹ = c} =
      Nat.card {x : F // c * x ^ 2 + (2 * c - 1) * x + c = 0} + 1 := by
  classical
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = c} ≃
      Option {x : F // c * x ^ 2 + (2 * c - 1) * x + c = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hx1 : x = -1 then none
        else some ⟨x, by
          have hx0 : x ≠ 0 := by
            rintro rfl
            simp only [zero_add, inv_one, inv_zero, mul_zero, sub_zero] at hx
            exact hc1 hx.symm
          rw [inv_eq_cross_iff_odd hx0 hx1] at hx
          linear_combination hx⟩
      invFun := fun
        | none => ⟨-1, by
            simp only [neg_add_cancel, inv_zero, inv_neg, inv_one, mul_neg, mul_one, zero_sub,
              neg_neg]⟩
        | some ⟨x, hx⟩ => ⟨x, by
            have hx0 : x ≠ 0 := by rintro rfl; simp [hc0] at hx
            have hx1 : x ≠ -1 := by
              rintro rfl
              exact one_ne_zero (by linear_combination hx : (1 : F) = 0)
            rw [inv_eq_cross_iff_odd hx0 hx1]
            linear_combination hx⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        dsimp only
        split_ifs with hx1
        · subst hx1; rfl
        · rfl
      right_inv := fun
        | none => (by simp)
        | some ⟨x, hx⟩ => by
            have hx1 : x ≠ -1 := by
              rintro rfl
              exact one_ne_zero (by linear_combination hx : (1 : F) = 0)
            simp [hx1] }
  rw [Nat.card_congr e, natCard_option]

omit [Fintype F] [DecidableEq F] in
/-- **Lemma 5(i)** (`[2020CEP]`): over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$), the inverse
function $F(x) = x^{p^n-2}$ is $\mathrm{P}c\mathrm{N}$ for $c = 0$. -/
theorem isPcN_inv_odd_zero [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) :
    IsPcN (fun x : F ↦ x ^ (p ^ n - 2)) 0 := by
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [← hq]
  exact isPcN_pow_card_sub_two_zero hgt

omit [Fintype F] [DecidableEq F] in
/-- **Theorem 3, Case 1**: over $\mathbb{F}_{p^n}$ ($p$ odd) with $c \ne 0, 1$,
${}_c\delta_{F_{\mathrm{inv}}}(1, 0) = 1$. -/
theorem cDiffEntry_inv_odd_zero [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 0 = 1 := by
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hx0_ne0 : c / (1 - c) ≠ 0 := div_ne_zero hc0 h1c
  have hx0_ne1 : c / (1 - c) ≠ -1 := by
    intro h
    rw [div_eq_iff h1c, neg_one_mul] at h
    exact one_ne_zero (by linear_combination h : (1 : F) = 0)
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = (0 : F)} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨c / (1 - c), by
        rw [inv_eq_cross_iff_odd hx0_ne0 hx0_ne1]
        calc
          0 * (c / (1 - c)) ^ 2 + (0 + c - 1) * (c / (1 - c)) + c =
              -((1 - c) * (c / (1 - c))) + c := by ring
          _ = 0 := by rw [mul_div_cancel₀ c h1c, neg_add_cancel]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx
        have hx1 : x ≠ -1 := by
          rintro rfl
          simp only [neg_add_cancel, inv_zero, inv_neg, inv_one, mul_neg, mul_one, zero_sub,
            neg_neg] at hx
          exact hc0 hx
        rw [inv_eq_cross_iff_odd hx0 hx1] at hx
        have hlin : c = x * (1 - c) := by linear_combination hx
        exact Subtype.ext ((eq_div_iff h1c).mpr hlin.symm).symm
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- **Theorem 3, Case 2**: over $\mathbb{F}_{p^n}$ ($p$ odd) with $c \ne 0, 1, 4$,
${}_c\delta_{F_{\mathrm{inv}}}(1, 1) = 3$ if $\chi(c^2 - 4c) = 1$ and `1` otherwise. -/
theorem cDiffEntry_inv_odd_one {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) :
    cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 1 =
      if quadraticChar F (c ^ 2 - 4 * c) = 1 then 3 else 1 := by
  have hF := ringChar_ne_two_of_card_pow hp hp_odd hq
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt, card_inv_eq_one_odd hc0 hc1]
  have hint := card_quadratic_eq_zero_odd_int hF c c
  have hdisc : c ^ 2 - 4 * c ≠ 0 := by
    have hfac : c ^ 2 - 4 * c = c * (c - 4) := by ring
    rw [hfac]
    exact mul_ne_zero hc0 (sub_ne_zero.mpr hc4)
  rcases quadraticChar_dichotomy (F := F) hdisc with hchi | hchi
  · rw [hchi] at hint
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hchi h)]
    omega
  · rw [hchi] at hint
    have hne : quadraticChar F (c ^ 2 - 4 * c) ≠ 1 := by rw [hchi]; decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    omega

/-- **Theorem 3, Case 3**: over $\mathbb{F}_{p^n}$ ($p$ odd) with $c \ne 0, 1, 4^{-1}$,
${}_c\delta_{F_{\mathrm{inv}}}(1, c) = 3$ if $\chi(1 - 4c) = 1$ and `1` otherwise. -/
theorem cDiffEntry_inv_odd_self {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hc4inv : c ≠ (4 : F)⁻¹) :
    cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 c =
      if quadraticChar F (1 - 4 * c) = 1 then 3 else 1 := by
  have hF := ringChar_ne_two_of_card_pow hp hp_odd hq
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt, card_inv_eq_self_odd hc0 hc1]
  have hint := card_quadratic_general_odd_int hF hc0 (2 * c - 1) c
  have hdisc_eq : (2 * c - 1) ^ 2 - 4 * c * c = 1 - 4 * c := by ring
  rw [hdisc_eq] at hint
  have hdisc : 1 - 4 * c ≠ 0 := by
    intro h
    apply hc4inv
    have h4c : 4 * c = 1 := by linear_combination -h
    exact eq_inv_of_mul_eq_one_right h4c
  rcases quadraticChar_dichotomy (F := F) hdisc with hchi | hchi
  · rw [hchi] at hint
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hchi h)]
    omega
  · rw [hchi] at hint
    have hne : quadraticChar F (1 - 4 * c) ≠ 1 := by rw [hchi]; decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    omega

/-- **Theorem 3, Case 4**: over $\mathbb{F}_{p^n}$ ($p$ odd) with $c \ne 0, 1$ and
$b \notin \{0, 1, c\}$,
${}_c\delta_{F_{\mathrm{inv}}}(1, b) = \chi(b^2 - 2(c + 1)b + (c - 1)^2) + 1$. -/
theorem cDiffEntry_inv_odd_other_int {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbc : b ≠ c) :
    (cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b : ℤ) =
      quadraticChar F (b ^ 2 - 2 * (c + 1) * b + (c - 1) ^ 2) + 1 := by
  have _ := hc1
  have hF := ringChar_ne_two_of_card_pow hp hp_odd hq
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = b} ≃
      {x : F // b * x ^ 2 + (b + c - 1) * x + c = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      constructor
      · intro hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp only [zero_add, inv_one, inv_zero, mul_zero, sub_zero] at hx
          exact hb1 hx.symm
        have hx1 : x ≠ -1 := by
          rintro rfl
          simp only [neg_add_cancel, inv_zero, inv_neg, inv_one, mul_neg, mul_one, zero_sub,
            neg_neg] at hx
          exact hbc hx.symm
        exact (inv_eq_cross_iff_odd hx0 hx1).mp hx
      · intro hx
        have hx0 : x ≠ 0 := by rintro rfl; simp [hc0] at hx
        have hx1 : x ≠ -1 := by
          rintro rfl
          exact one_ne_zero (by linear_combination hx : (1 : F) = 0)
        exact (inv_eq_cross_iff_odd hx0 hx1).mpr hx
  rw [Nat.card_congr e, card_quadratic_general_odd_int hF hb0 (b + c - 1) c]
  have hdisc : (b + c - 1) ^ 2 - 4 * b * c = b ^ 2 - 2 * (c + 1) * b + (c - 1) ^ 2 := by ring
  rw [hdisc]

omit [Fintype F] [DecidableEq F] in
private lemma cDiffEntry_inv_odd_other_le_two [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbc : b ≠ c) :
    cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b ≤ 2 := by
  classical
  let _ := Fintype.ofFinite F
  have hint := cDiffEntry_inv_odd_other_int hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc
  have hle := quadraticChar_le_one_odd (b ^ 2 - 2 * (c + 1) * b + (c - 1) ^ 2)
  omega

omit [Fintype F] [DecidableEq F] in
private lemma cDiffEntry_inv_odd_le_three [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b ≤ 3 := by
  classical
  let _ := Fintype.ofFinite F
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [cDiffEntry_inv_odd_zero hp hp_odd hn hq hc0 hc1]; decide
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [cDiffEntry_inv_odd_one hp hp_odd hn hq hc0 hc1 hc4]; split_ifs <;> decide
  rcases eq_or_ne b c with rfl | hbc
  · rw [cDiffEntry_inv_odd_self hp hp_odd hn hq hc0 hc1 hc4inv]; split_ifs <;> decide
  have := cDiffEntry_inv_odd_other_le_two hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc
  omega

private lemma card_other_eq_one_odd {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹) :
    Nat.card {b : F // b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧
      cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b = 1} =
    if quadraticChar F c = 1 then 2 else 0 := by
  have hF := ringChar_ne_two_of_card_pow hp hp_odd hq
  have h4 : (4 : F) ≠ 0 := four_ne_zero_odd hF
  have h1c : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have e : {b : F // b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧
      cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b = 1} ≃
      {b : F // b ^ 2 + (-2 * (c + 1)) * b + (c - 1) ^ 2 = 0} :=
    { toFun := fun ⟨b, hb0, hb1, hbc, h1⟩ ↦ ⟨b, by
        have hint := cDiffEntry_inv_odd_other_int hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc
        rw [h1] at hint
        have hchi0 : quadraticChar F (b ^ 2 - 2 * (c + 1) * b + (c - 1) ^ 2) = 0 := by omega
        have hzero := (quadraticChar_eq_zero_iff (F := F)).mp hchi0
        linear_combination hzero⟩
      invFun := fun ⟨b, hb⟩ ↦
        have hb0 : b ≠ 0 := by
          rintro rfl
          exact pow_ne_zero 2 h1c (by linear_combination hb : (c - 1) ^ 2 = 0)
        have hb1 : b ≠ 1 := by
          rintro rfl
          exact mul_ne_zero hc0 (sub_ne_zero.mpr hc4)
            (by linear_combination hb : c * (c - 4) = 0)
        have hbc : b ≠ c := by
          intro hEq
          subst hEq
          apply hc4inv
          have h4c : 4 * b = 1 := by linear_combination -hb
          exact eq_inv_of_mul_eq_one_right h4c
        ⟨b, hb0, hb1, hbc, by
          have hint := cDiffEntry_inv_odd_other_int hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc
          have hzero : b ^ 2 - 2 * (c + 1) * b + (c - 1) ^ 2 = 0 := by linear_combination hb
          rw [hzero, MulChar.map_zero, zero_add] at hint
          omega⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]
  have hint := card_quadratic_eq_zero_odd_int hF (-2 * (c + 1)) ((c - 1) ^ 2)
  have hdisc : (-2 * (c + 1)) ^ 2 - 4 * (c - 1) ^ 2 = (4 : F) ^ 2 * c := by ring
  rw [hdisc, map_mul, quadraticChar_sq_one' h4, one_mul] at hint
  rcases quadraticChar_dichotomy (F := F) hc0 with hchi | hchi
  · rw [hchi] at hint
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hchi h)]
    omega
  · rw [hchi] at hint
    have hne : quadraticChar F c ≠ 1 := by rw [hchi]; decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    omega

/-- Exact value of ${}_c\omega_1$ and ${}_c\omega_3$ for $x^{p^n-2}$ over $\mathbb{F}_{p^n}$
($p$ odd) with $c \ne 0, 1, 4, 4^{-1}$. -/
theorem cDiffSpectrumCount_inv_odd_one_and_three {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹) :
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 1 =
      1 + (if quadraticChar F (c ^ 2 - 4 * c) = 1 then 0 else 1) +
        (if quadraticChar F (1 - 4 * c) = 1 then 0 else 1) +
        (if quadraticChar F c = 1 then 2 else 0) ∧
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 3 =
      (if quadraticChar F (c ^ 2 - 4 * c) = 1 then 1 else 0) +
        (if quadraticChar F (1 - 4 * c) = 1 then 1 else 0) := by
  classical
  have hcount : ∀ i : ℕ, cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c i =
      (Finset.univ.filter fun b : F ↦
        cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b = i).card := by
    intro i
    rw [cDiffSpectrumCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S : Finset F := {0, 1, c}
  have hS_part : ∀ (P : F → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P c then 1 else 0) +
          (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧ P b).card := by
    intro P _
    have hunion : Finset.univ.filter P =
        (S.filter P) ∪ (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧ P b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hdisj : Disjoint (S.filter P)
        (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧ P b) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_singleton] at hb1 hb2
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    dsimp only [S]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    split_ifs with h0 h1 hc <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        zero_ne_one, hc0.symm, hc1.symm, or_self, not_false_eq_true,
        Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_empty,
        Nat.add_zero, Nat.zero_add]
  have h0_eq := cDiffEntry_inv_odd_zero hp hp_odd hn hq hc0 hc1
  have h1_eq := cDiffEntry_inv_odd_one hp hp_odd hn hq hc0 hc1 hc4
  have hc_eq := cDiffEntry_inv_odd_self hp hp_odd hn hq hc0 hc1 hc4inv
  constructor
  · rw [hcount 1, hS_part]
    have hother : (Finset.univ.filter fun b : F ↦
        b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧ cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b = 1).card =
        if quadraticChar F c = 1 then 2 else 0 := by
      have hcard := card_other_eq_one_odd hp hp_odd hn hq hc0 hc1 hc4 hc4inv
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
      exact hcard
    rw [hother]
    simp only [h0_eq, h1_eq, hc_eq]
    split_ifs <;> omega
  · rw [hcount 3, hS_part]
    have hother : (Finset.univ.filter fun b : F ↦
        b ≠ 0 ∧ b ≠ 1 ∧ b ≠ c ∧ cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b = 3).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ h
      rcases h with ⟨hb0, hb1, hbc, h3⟩
      have hle := cDiffEntry_inv_odd_other_le_two hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc
      omega
    rw [hother]
    simp only [h0_eq, h1_eq, hc_eq]
    split_ifs <;> omega

omit [Fintype F] [DecidableEq F] in
/-- For `4 ≤ i`, `cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c i = 0` over $\mathbb{F}_{p^n}$
($p$ odd) with $c \ne 0, 1, 4, 4^{-1}$. -/
theorem cDiffSpectrumCount_inv_odd_of_four_le [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    {i : ℕ} (hi : 4 ≤ i) :
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c i = 0 := by
  refine cDiffSpectrumCount_eq_zero_of_forall_ne _ c i fun b hb ↦ ?_
  have hle := cDiffEntry_inv_odd_le_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv b
  omega

omit [Fintype F] [DecidableEq F] in
private lemma cDiffSpectrumCount_inv_odd_solve_zero_two [Finite F] {p n : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2) (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    {w1 w3 : ℕ}
    (hw1 : cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 1 = w1)
    (hw3 : cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 3 = w3) :
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 0 = (p ^ n - w1 - 3 * w3) / 2 + 2 * w3 ∧
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 2 = (p ^ n - w1 - 3 * w3) / 2 ∧
    w1 + 3 * w3 ≤ p ^ n := by
  set F_inv := fun x : F ↦ x ^ (p ^ n - 2)
  have h0 := sum_cDiffSpectrumCount_eq_card_of_le F_inv c 3
    (cDiffEntry_inv_odd_le_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv)
  have h1 := sum_mul_cDiffSpectrumCount_eq_card_of_le F_inv c 3
    (cDiffEntry_inv_odd_le_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv)
  rw [hq] at h0 h1
  have hIcc : Finset.Icc 0 3 = {0, 1, 2, 3} := by decide
  rw [hIcc] at h0 h1
  simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff] at h0 h1
  dsimp only [F_inv] at h0 h1 ⊢
  rw [hw1, hw3] at h0 h1
  refine ⟨by omega, by omega, by omega⟩

private lemma cDiffSpectrumCount_inv_odd_of_both_eq {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    {s1 s2 : ℤ} (h1 : quadraticChar F (c ^ 2 - 4 * c) = s1)
    (h2 : quadraticChar F (1 - 4 * c) = s2) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    let w1 := 1 + (if s1 = 1 then 0 else 1) + (if s2 = 1 then 0 else 1) +
      (if quadraticChar F c = 1 then 2 else 0)
    let w3 := (if s1 = 1 then 1 else 0) + (if s2 = 1 then 1 else 0)
    cDiffSpectrumCount F_inv c 0 = (p ^ n + w3 - w1) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = w1 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - w1 - 3 * w3) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = w3 := by
  obtain ⟨hw1, hw3⟩ := cDiffSpectrumCount_inv_odd_one_and_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv
  rw [h1, h2] at hw1 hw3
  obtain ⟨hw0, hw2, hle⟩ :=
    cDiffSpectrumCount_inv_odd_solve_zero_two hp hp_odd hn hq hc0 hc1 hc4 hc4inv hw1 hw3
  intro _ w1 w3
  refine ⟨?_, hw1, hw2, hw3⟩
  have hdiv0 : (p ^ n - w1 - 3 * w3) / 2 + 2 * w3 = (p ^ n + w3 - w1) / 2 := by omega
  exact hw0.trans hdiv0

/-- **Theorem 3, Case (i) counts**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = -1$, and $\chi(c) = -1$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_odd_case1 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = -1) (h2 : quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = -1) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = (p ^ n - 3) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = 3 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - 3) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = 0 := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_of_both_eq hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2
  rw [hc] at hw0 hw1 hw2; norm_num at hw0 hw1 hw2 hw3
  exact ⟨hw0, hw1, hw2, hw3⟩

/-- **Theorem 3, Case (ii) counts**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = -1$, and $\chi(c) = 1$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_odd_case2 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = -1) (h2 : quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = 1) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = (p ^ n - 5) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = 5 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - 5) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = 0 := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_of_both_eq hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2
  rw [hc] at hw0 hw1 hw2; norm_num at hw0 hw1 hw2 hw3
  exact ⟨hw0, hw1, hw2, hw3⟩

private lemma one_three_of_prod_neg_one {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h12 : quadraticChar F (c ^ 2 - 4 * c) * quadraticChar F (1 - 4 * c) = -1) :
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 1 =
      2 + (if quadraticChar F c = 1 then 2 else 0) ∧
    cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 3 = 1 := by
  obtain ⟨hw1, hw3⟩ := cDiffSpectrumCount_inv_odd_one_and_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv
  have hd1 : c ^ 2 - 4 * c ≠ 0 := by
    have hfac : c ^ 2 - 4 * c = c * (c - 4) := by ring
    rw [hfac]
    exact mul_ne_zero hc0 (sub_ne_zero.mpr hc4)
  have hd2 : 1 - 4 * c ≠ 0 := by
    intro h
    apply hc4inv
    have h4c : 4 * c = 1 := by linear_combination -h
    exact eq_inv_of_mul_eq_one_right h4c
  rcases quadraticChar_dichotomy (F := F) hd1 with ha | ha <;>
    rcases quadraticChar_dichotomy (F := F) hd2 with hb | hb <;>
    rw [ha, hb] at h12 hw1 hw3
  all_goals norm_num at h12
  all_goals
    norm_num at hw1 hw3
    exact ⟨hw1, hw3⟩

/-- **Theorem 3, Case (iii) counts**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c)\chi(1 - 4c) = -1$, and $\chi(c) = -1$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_odd_case3 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h12 : quadraticChar F (c ^ 2 - 4 * c) * quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = -1) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = (p ^ n - 1) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = 2 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - 5) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = 1 := by
  obtain ⟨hw1, hw3⟩ := one_three_of_prod_neg_one hp hp_odd hn hq hc0 hc1 hc4 hc4inv h12
  rw [hc] at hw1
  norm_num at hw1
  obtain ⟨hw0, hw2, hle⟩ :=
    cDiffSpectrumCount_inv_odd_solve_zero_two hp hp_odd hn hq hc0 hc1 hc4 hc4inv hw1 hw3
  exact ⟨by omega, hw1, by omega, hw3⟩

/-- **Theorem 3, Case (iv) counts**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c)\chi(1 - 4c) = -1$, and $\chi(c) = 1$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_odd_case4 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h12 : quadraticChar F (c ^ 2 - 4 * c) * quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = 1) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = (p ^ n - 3) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = 4 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - 7) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = 1 := by
  obtain ⟨hw1, hw3⟩ := one_three_of_prod_neg_one hp hp_odd hn hq hc0 hc1 hc4 hc4inv h12
  rw [hc] at hw1
  norm_num at hw1
  obtain ⟨hw0, hw2, hle⟩ :=
    cDiffSpectrumCount_inv_odd_solve_zero_two hp hp_odd hn hq hc0 hc1 hc4 hc4inv hw1 hw3
  exact ⟨by omega, hw1, by omega, hw3⟩

/-- **Theorem 3, Case (v) counts**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = 1$, and $\chi(c) = -1$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_odd_case5 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = 1) (h2 : quadraticChar F (1 - 4 * c) = 1)
    (hc : quadraticChar F c = -1) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = (p ^ n + 1) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = 1 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - 7) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = 2 := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_of_both_eq hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2
  rw [hc] at hw0 hw1 hw2; norm_num at hw0 hw1 hw2 hw3
  exact ⟨hw0, hw1, by omega, hw3⟩

/-- **Theorem 3, Case (vi) counts**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = 1$, and $\chi(c) = 1$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_odd_case6 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = 1) (h2 : quadraticChar F (1 - 4 * c) = 1)
    (hc : quadraticChar F c = 1) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = (p ^ n - 1) / 2 ∧
    cDiffSpectrumCount F_inv c 1 = 3 ∧
    cDiffSpectrumCount F_inv c 2 = (p ^ n - 9) / 2 ∧
    cDiffSpectrumCount F_inv c 3 = 2 := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_of_both_eq hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2
  rw [hc] at hw0 hw1 hw2; norm_num at hw0 hw1 hw2 hw3
  exact ⟨hw0, hw1, by omega, hw3⟩

omit [Fintype F] [DecidableEq F] in
/-- **Theorem 3 (filtered form for all $n \ge 1$)**: over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$)
with $c \ne 0, 1, 4, 4^{-1}$, the $c$-differential spectrum $\mathbb{S}$ of $x^{p^n-2}$ is the
multiset of positive counts ${}_c\omega_i$ for $i \in \{0, 1, 2, 3\}$. -/
theorem cDiffSpectrum_inv_odd_eq_filter [Finite F] {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹) :
    let F_inv := fun x : F ↦ x ^ (p ^ n - 2)
    cDiffSpectrum F_inv c =
      (Finset.Icc 0 3).val.filterMap fun i ↦
        if 0 < cDiffSpectrumCount F_inv c i then some (cDiffSpectrumCount F_inv c i) else none := by
  classical
  intro F_inv
  have hunif_le : cDiffUniformity F_inv c ≤ 3 := by
    rw [cDiffUniformity_le_iff]
    intro a b _
    rcases eq_or_ne a 0 with rfl | ha
    · dsimp only [F_inv]
      rw [← hq, cDiffEntry_pow_card_sub_two_zero
        (two_lt_card_of_odd_prime_pow hp hp_odd hn hq) hc1 b]
      decide
    · rw [cDiffEntry_pow_eq_one (p ^ n - 2) c ha b]
      exact cDiffEntry_inv_odd_le_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv (b / a ^ (p ^ n - 2))
  rw [cDiffSpectrum_def]
  have hfilter :
      (@Finset.filter ℕ (fun i ↦ 0 < cDiffSpectrumCount F_inv c i)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 0 (cDiffUniformity F_inv c))) =
      ((Finset.Icc 0 3).filter fun i ↦ 0 < cDiffSpectrumCount F_inv c i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
    refine ⟨fun ⟨hle, hpos⟩ ↦ ⟨le_trans hle hunif_le, hpos⟩, fun ⟨_, hpos⟩ ↦ ⟨?_, hpos⟩⟩
    by_contra hnot
    have hgt : cDiffUniformity F_inv c < i := by omega
    have h0 := cDiffSpectrumCount_eq_zero_of_lt_cDiffUniformity F_inv c hgt one_ne_zero
    omega
  change Multiset.map (cDiffSpectrumCount F_inv c)
      (@Finset.filter ℕ (fun i ↦ 0 < cDiffSpectrumCount F_inv c i)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 0 (cDiffUniformity F_inv c))).val = _
  rw [hfilter]
  have hIcc : (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} := by decide
  have hval : ({0, 1, 2, 3} : Finset ℕ).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 : Multiset ℕ) := by
    decide
  have hsing3 :
      Multiset.filterMap (fun i ↦
        if 0 < cDiffSpectrumCount F_inv c i then some (cDiffSpectrumCount F_inv c i) else none)
        ({3} : Multiset ℕ) =
      if 0 < cDiffSpectrumCount F_inv c 3 then {cDiffSpectrumCount F_inv c 3} else 0 := by
    by_cases h3' : 0 < cDiffSpectrumCount F_inv c 3
    · simp only [h3', ↓reduceIte]
      rw [show ({3} : Multiset ℕ) = 3 ::ₘ 0 from rfl,
        Multiset.filterMap_cons_some _ 3 0 (b := cDiffSpectrumCount F_inv c 3)
          (by simp only [h3', ↓reduceIte]),
        Multiset.filterMap_zero, Multiset.cons_zero]
    · simp only [h3', ↓reduceIte]
      rw [show ({3} : Multiset ℕ) = 3 ::ₘ 0 from rfl,
        Multiset.filterMap_cons_none 3 0 (by simp only [h3', ↓reduceIte]),
        Multiset.filterMap_zero]
  rw [hIcc]
  by_cases h0 : 0 < cDiffSpectrumCount F_inv c 0 <;>
    by_cases h1 : 0 < cDiffSpectrumCount F_inv c 1 <;>
    by_cases h2 : 0 < cDiffSpectrumCount F_inv c 2 <;>
    by_cases h3 : 0 < cDiffSpectrumCount F_inv c 3 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hval, hsing3, h0, h1, h2, h3]

private lemma isAPcN_inv_odd_of_two_pos {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = -1) (h2 : quadraticChar F (1 - 4 * c) = -1)
    (hpos2 : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 2) :
    IsAPcN (fun x : F ↦ x ^ (p ^ n - 2)) c := by
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [isAPcN_iff, ← hq]
  refine cDiffUniformity_pow_card_sub_two_eq_of_le hgt hc1 (by decide) (fun b ↦ ?_)
    (by rw [hq]; exact hpos2)
  rw [hq]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [cDiffEntry_inv_odd_zero hp hp_odd hn hq hc0 hc1]; decide
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [cDiffEntry_inv_odd_one hp hp_odd hn hq hc0 hc1 hc4, h1]; norm_num
  rcases eq_or_ne b c with rfl | hbc
  · rw [cDiffEntry_inv_odd_self hp hp_odd hn hq hc0 hc1 hc4inv, h2]; norm_num
  exact cDiffEntry_inv_odd_other_le_two hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc

omit [Fintype F] [DecidableEq F] in
private lemma cDiffUniformity_inv_odd_eq_three_of_three_pos [Finite F] {p n : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (hpos3 : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (p ^ n - 2)) c 3) :
    cDiffUniformity (fun x : F ↦ x ^ (p ^ n - 2)) c = 3 := by
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  rw [← hq]
  exact cDiffUniformity_pow_card_sub_two_eq_of_le hgt hc1 (by decide)
    (fun b ↦ by rw [hq]; exact cDiffEntry_inv_odd_le_three hp hp_odd hn hq hc0 hc1 hc4 hc4inv b)
    (by rw [hq]; exact hpos3)

/-- **Lemma 5(iv)** (`[2020CEP]`): over $\mathbb{F}_{p^n}$ ($p$ odd, $5 < p^n$) with $c \ne 0, 1$
and $\chi(c^2 - 4c) = \chi(1 - 4c) = -1$, $F(x) = x^{p^n-2}$ is $\mathrm{AP}c\mathrm{N}$. -/
theorem isAPcN_inv_odd_of_chi_neg_one {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq5 : 5 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = -1) (h2 : quadraticChar F (1 - 4 * c) = -1) :
    IsAPcN (fun x : F ↦ x ^ (p ^ n - 2)) c := by
  obtain ⟨k, hk⟩ := odd_pow_of_odd_prime hp hp_odd n
  have hc4 : c ≠ 4 := by
    rintro rfl
    have : (4 : F) ^ 2 - 4 * 4 = 0 := by ring
    rw [this, MulChar.map_zero] at h1
    omega
  have hc4inv : c ≠ (4 : F)⁻¹ := by
    rintro rfl
    have hF := ringChar_ne_two_of_card_pow hp hp_odd hq
    have h4 := four_ne_zero_odd hF
    have : 1 - 4 * (4 : F)⁻¹ = 0 := by rw [mul_inv_cancel₀ h4, sub_self]
    rw [this, MulChar.map_zero] at h2
    omega
  rcases quadraticChar_dichotomy (F := F) hc0 with hc | hc
  · obtain ⟨_, _, hw2, _⟩ :=
      cDiffSpectrumCount_inv_odd_case2 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 hc
    exact isAPcN_inv_odd_of_two_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 (by omega)
  · obtain ⟨_, _, hw2, _⟩ :=
      cDiffSpectrumCount_inv_odd_case1 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 hc
    exact isAPcN_inv_odd_of_two_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 (by omega)

/-- **Lemma 5(iii)** (`[2020CEP]`): over $\mathbb{F}_{p^n}$ ($p$ odd, $n \ge 1$) with $c \ne 0, 1$,
$c \in \{4, 4^{-1}\}$, and $\chi(-15) \ne 1$, $F(x) = x^{p^n-2}$ is $\mathrm{AP}c\mathrm{N}$. -/
theorem isAPcN_inv_odd_four {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hc4 : c = 4 ∨ c = (4 : F)⁻¹) (h15 : quadraticChar F (-15) ≠ 1) :
    IsAPcN (fun x : F ↦ x ^ (p ^ n - 2)) c := by
  have hF := ringChar_ne_two_of_card_pow hp hp_odd hq
  have hgt := two_lt_card_of_odd_prime_pow hp hp_odd hn hq
  have h4 := four_ne_zero_odd hF
  have h15_le : quadraticChar F (-15) ≤ 0 := by
    have hle := quadraticChar_le_one_odd (-15 : F)
    omega
  have hall_le : ∀ b : F, cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b ≤ 2 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [cDiffEntry_inv_odd_zero hp hp_odd hn hq hc0 hc1]; decide
    rcases eq_or_ne b 1 with rfl | hb1
    · rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt, card_inv_eq_one_odd hc0 hc1]
      have hint := card_quadratic_eq_zero_odd_int hF c c
      have hdisc_le : quadraticChar F (c ^ 2 - 4 * c) ≤ 0 := by
        rcases hc4 with hc4_eq | hc4_eq
        · rw [hc4_eq, show (4 : F) ^ 2 - 4 * 4 = 0 by ring, MulChar.map_zero]
        · rw [hc4_eq]
          have hid : ((4 : F)⁻¹) ^ 2 - 4 * (4 : F)⁻¹ = (-15) * ((4 : F)⁻¹) ^ 2 := by
            linear_combination (4 * (4 : F)⁻¹) * mul_inv_cancel₀ h4
          rw [hid, map_mul, quadraticChar_sq_one' (inv_ne_zero h4), mul_one]
          exact h15_le
      zify
      omega
    rcases eq_or_ne b c with hbc_eq | hbc
    · subst hbc_eq
      rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt, card_inv_eq_self_odd hc0 hc1]
      have hint := card_quadratic_general_odd_int hF hc0 (2 * b - 1) b
      have hdisc_eq : (2 * b - 1) ^ 2 - 4 * b * b = 1 - 4 * b := by ring
      rw [hdisc_eq] at hint
      have hdisc_le : quadraticChar F (1 - 4 * b) ≤ 0 := by
        rcases hc4 with hc4_eq | hc4_eq
        · rw [hc4_eq, show (1 : F) - 4 * 4 = -15 by ring]
          exact h15_le
        · rw [hc4_eq, mul_inv_cancel₀ h4, sub_self, MulChar.map_zero]
      zify
      omega
    exact cDiffEntry_inv_odd_other_le_two hp hp_odd hn hq hc0 hc1 hb0 hb1 hbc
  have hex2 : ∃ b : F, cDiffEntry (fun x : F ↦ x ^ (p ^ n - 2)) c 1 b = 2 := by
    rcases hc4 with hc4_eq | hc4_eq
    · subst hc4_eq
      refine ⟨1, ?_⟩
      rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt, card_inv_eq_one_odd hc0 hc1]
      have e : {x : F // x ^ 2 + 4 * x + 4 = 0} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨-2, by ring⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have hsq : (x + 2) ^ 2 = 0 := by linear_combination hx
            exact Subtype.ext (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)).symm
          right_inv := fun () ↦ rfl }
      rw [Nat.card_congr e, Nat.card_unique]
    · subst hc4_eq
      refine ⟨(4 : F)⁻¹, ?_⟩
      rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt, card_inv_eq_self_odd hc0 hc1]
      have e : {x : F // (4 : F)⁻¹ * x ^ 2 + (2 * (4 : F)⁻¹ - 1) * x + (4 : F)⁻¹ = 0} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨1, by
            have hid : (4 : F)⁻¹ * (1 : F) ^ 2 + (2 * (4 : F)⁻¹ - 1) * 1 + (4 : F)⁻¹ =
                4 * (4 : F)⁻¹ - 1 := by ring
            rw [hid, mul_inv_cancel₀ h4, sub_self]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have hsq : (x - 1) ^ 2 = 0 := by
              apply mul_left_cancel₀ (inv_ne_zero h4)
              rw [mul_zero]
              have hid : (4 : F)⁻¹ * (x - 1) ^ 2 =
                  (4 : F)⁻¹ * x ^ 2 + (2 * (4 : F)⁻¹ - 1) * x + (4 : F)⁻¹ +
                    (1 - 4 * (4 : F)⁻¹) * x := by ring
              rw [hid, hx, mul_inv_cancel₀ h4, sub_self, zero_mul, add_zero]
            exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
          right_inv := fun () ↦ rfl }
      rw [Nat.card_congr e, Nat.card_unique]
  rw [isAPcN_iff, ← hq]
  exact cDiffUniformity_pow_eq_of_zero_le (Nat.card F - 2) c 2
    (fun b ↦ by rw [cDiffEntry_pow_card_sub_two_zero hgt hc1 b]; decide)
    (fun b ↦ by rw [hq]; exact hall_le b)
    (by obtain ⟨b, hb⟩ := hex2; exact ⟨b, by rw [hq]; exact hb⟩)

/-- **Theorem 3, Case (i)** (`thm-oddAPcN1`): over $\mathbb{F}_{p^n}$ ($p$ odd, $9 < p^n$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = -1$, and $\chi(c) = -1$,
$F(x) = x^{p^n-2}$ is $\mathrm{AP}c\mathrm{N}$ with
$\mathbb{S} = \{\frac{p^n - 3}{2}, 3, \frac{p^n - 3}{2}\}$. -/
theorem cDiffSpectrum_inv_odd_case1 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq9 : 9 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = -1) (h2 : quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = -1) :
    IsAPcN (fun x : F ↦ x ^ (p ^ n - 2)) c ∧
    cDiffSpectrum (fun x : F ↦ x ^ (p ^ n - 2)) c =
      {(p ^ n - 3) / 2, 3, (p ^ n - 3) / 2} := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_case1 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 hc
  have hapcn := isAPcN_inv_odd_of_two_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 (by omega)
  refine ⟨hapcn, cDiffSpectrum_eq_three_of_counts _ c ((isAPcN_iff _ _).mp hapcn) hw0 hw1 hw2 hw3
    (fun _ hi ↦ cDiffSpectrumCount_inv_odd_of_four_le hp hp_odd hn hq hc0 hc1 hc4 hc4inv hi)
    (by omega) (by omega) (by omega)⟩

/-- **Theorem 3, Case (ii)** (`thm-oddAPcN1`): over $\mathbb{F}_{p^n}$ ($p$ odd, $9 < p^n$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = -1$, and $\chi(c) = 1$,
$F(x) = x^{p^n-2}$ is $\mathrm{AP}c\mathrm{N}$ with
$\mathbb{S} = \{\frac{p^n - 5}{2}, 5, \frac{p^n - 5}{2}\}$. -/
theorem cDiffSpectrum_inv_odd_case2 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq9 : 9 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = -1) (h2 : quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = 1) :
    IsAPcN (fun x : F ↦ x ^ (p ^ n - 2)) c ∧
    cDiffSpectrum (fun x : F ↦ x ^ (p ^ n - 2)) c =
      {(p ^ n - 5) / 2, 5, (p ^ n - 5) / 2} := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_case2 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 hc
  have hapcn := isAPcN_inv_odd_of_two_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 (by omega)
  refine ⟨hapcn, cDiffSpectrum_eq_three_of_counts _ c ((isAPcN_iff _ _).mp hapcn) hw0 hw1 hw2 hw3
    (fun _ hi ↦ cDiffSpectrumCount_inv_odd_of_four_le hp hp_odd hn hq hc0 hc1 hc4 hc4inv hi)
    (by omega) (by omega) (by omega)⟩

/-- **Theorem 3, Case (iii)** (`thm-oddAPcN1`): over $\mathbb{F}_{p^n}$ ($p$ odd, $9 < p^n$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c)\chi(1 - 4c) = -1$, and $\chi(c) = -1$,
${}_c\Delta_F = 3$ and
$\mathbb{S} = \{\frac{p^n - 1}{2}, 2, \frac{p^n - 5}{2}, 1\}$. -/
theorem cDiffSpectrum_inv_odd_case3 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq9 : 9 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h12 : quadraticChar F (c ^ 2 - 4 * c) * quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = -1) :
    cDiffUniformity (fun x : F ↦ x ^ (p ^ n - 2)) c = 3 ∧
    cDiffSpectrum (fun x : F ↦ x ^ (p ^ n - 2)) c =
      {(p ^ n - 1) / 2, 2, (p ^ n - 5) / 2, 1} := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_case3 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h12 hc
  have hunif := cDiffUniformity_inv_odd_eq_three_of_three_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv
    (by omega)
  refine ⟨hunif, cDiffSpectrum_eq_four_of_counts _ c hunif hw0 hw1 hw2 hw3
    (fun _ hi ↦ cDiffSpectrumCount_inv_odd_of_four_le hp hp_odd hn hq hc0 hc1 hc4 hc4inv hi)
    (by omega) (by omega) (by omega) (by omega)⟩

/-- **Theorem 3, Case (iv)** (`thm-oddAPcN1`): over $\mathbb{F}_{p^n}$ ($p$ odd, $9 < p^n$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c)\chi(1 - 4c) = -1$, and $\chi(c) = 1$,
${}_c\Delta_F = 3$ and
$\mathbb{S} = \{\frac{p^n - 3}{2}, 4, \frac{p^n - 7}{2}, 1\}$. -/
theorem cDiffSpectrum_inv_odd_case4 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq9 : 9 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h12 : quadraticChar F (c ^ 2 - 4 * c) * quadraticChar F (1 - 4 * c) = -1)
    (hc : quadraticChar F c = 1) :
    cDiffUniformity (fun x : F ↦ x ^ (p ^ n - 2)) c = 3 ∧
    cDiffSpectrum (fun x : F ↦ x ^ (p ^ n - 2)) c =
      {(p ^ n - 3) / 2, 4, (p ^ n - 7) / 2, 1} := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_case4 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h12 hc
  have hunif := cDiffUniformity_inv_odd_eq_three_of_three_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv
    (by omega)
  refine ⟨hunif, cDiffSpectrum_eq_four_of_counts _ c hunif hw0 hw1 hw2 hw3
    (fun _ hi ↦ cDiffSpectrumCount_inv_odd_of_four_le hp hp_odd hn hq hc0 hc1 hc4 hc4inv hi)
    (by omega) (by omega) (by omega) (by omega)⟩

/-- **Theorem 3, Case (v)** (`thm-oddAPcN1`): over $\mathbb{F}_{p^n}$ ($p$ odd, $9 < p^n$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = 1$, and $\chi(c) = -1$,
${}_c\Delta_F = 3$ and
$\mathbb{S} = \{\frac{p^n + 1}{2}, 1, \frac{p^n - 7}{2}, 2\}$. -/
theorem cDiffSpectrum_inv_odd_case5 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq9 : 9 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = 1) (h2 : quadraticChar F (1 - 4 * c) = 1)
    (hc : quadraticChar F c = -1) :
    cDiffUniformity (fun x : F ↦ x ^ (p ^ n - 2)) c = 3 ∧
    cDiffSpectrum (fun x : F ↦ x ^ (p ^ n - 2)) c =
      {(p ^ n + 1) / 2, 1, (p ^ n - 7) / 2, 2} := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_case5 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 hc
  have hunif := cDiffUniformity_inv_odd_eq_three_of_three_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv
    (by omega)
  refine ⟨hunif, cDiffSpectrum_eq_four_of_counts _ c hunif hw0 hw1 hw2 hw3
    (fun _ hi ↦ cDiffSpectrumCount_inv_odd_of_four_le hp hp_odd hn hq hc0 hc1 hc4 hc4inv hi)
    (by omega) (by omega) (by omega) (by omega)⟩

/-- **Theorem 3, Case (vi)** (`thm-oddAPcN1`): over $\mathbb{F}_{p^n}$ ($p$ odd, $9 < p^n$) with
$c \ne 0, 1, 4, 4^{-1}$, $\chi(c^2 - 4c) = \chi(1 - 4c) = 1$, and $\chi(c) = 1$,
${}_c\Delta_F = 3$ and
$\mathbb{S} = \{\frac{p^n - 1}{2}, 3, \frac{p^n - 9}{2}, 2\}$. -/
theorem cDiffSpectrum_inv_odd_case6 {p n : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) (hq9 : 9 < p ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc4 : c ≠ 4) (hc4inv : c ≠ (4 : F)⁻¹)
    (h1 : quadraticChar F (c ^ 2 - 4 * c) = 1) (h2 : quadraticChar F (1 - 4 * c) = 1)
    (hc : quadraticChar F c = 1) :
    cDiffUniformity (fun x : F ↦ x ^ (p ^ n - 2)) c = 3 ∧
    cDiffSpectrum (fun x : F ↦ x ^ (p ^ n - 2)) c =
      {(p ^ n - 1) / 2, 3, (p ^ n - 9) / 2, 2} := by
  obtain ⟨k, hk⟩ := odd_pow_of_odd_prime hp hp_odd n
  obtain ⟨hw0, hw1, hw2, hw3⟩ :=
    cDiffSpectrumCount_inv_odd_case6 hp hp_odd hn hq hc0 hc1 hc4 hc4inv h1 h2 hc
  have hunif := cDiffUniformity_inv_odd_eq_three_of_three_pos hp hp_odd hn hq hc0 hc1 hc4 hc4inv
    (by omega)
  refine ⟨hunif, cDiffSpectrum_eq_four_of_counts _ c hunif hw0 hw1 hw2 hw3
    (fun _ hi ↦ cDiffSpectrumCount_inv_odd_of_four_le hp hp_odd hn hq hc0 hc1 hc4 hc4inv hi)
    (by omega) (by omega) (by omega) (by omega)⟩

end OddCharacteristic

end Papers.arxiv_2201_06172

end
