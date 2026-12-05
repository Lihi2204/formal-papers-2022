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

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2201_06172.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_06172.Lemmas
import Papers.arxiv_2201_06172.SpectrumProperties

/-!
# Almost Perfect $(-1)$-Nonlinearity of $x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$

This module formalizes the first part of Section 5 of Zhang–Yan (`arXiv:2201.06172v1`):
Lemma 6 (`p=5lemma`) on quadratic character values of roots of the auxiliary quadratic equation
in characteristic $5$, and Theorem 8 (`p=5theorem`) proving that the power function
$F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$ ($n \ge 2$) is almost perfect $(-1)$-nonlinear
($\mathrm{AP}c\mathrm{N}$ with $c = -1$).

## Main declarations

* `Papers.arxiv_2201_06172.quinary_quadraticChar_root_mul_add_one`:
  **Lemma 6** (`p=5lemma`).
* `Papers.arxiv_2201_06172.cDiffEntry_quinaryHalf_le_two`:
  upper bound ${}_{-1}\delta_F(1, b) \le 2$ for all $b \in \mathbb{F}_{5^n}$ ($n \ge 1$).
* `Papers.arxiv_2201_06172.cDiffEntry_quinaryHalf_one`:
  ${}_{-1}\delta_F(1, 1) = 2$ for even $n$ and $1$ for odd $n$.
* `Papers.arxiv_2201_06172.isAPcN_quinaryHalf`:
  **Theorem 8** (`p=5theorem`), proving `IsAPcN (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1)`
  for $2 \le n$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 5, Lemma 6 (`p=5lemma`): `quinary_quadraticChar_root_mul_add_one`.
  * Section 5, Theorem 8 (`p=5theorem`): `isAPcN_quinaryHalf`,
    `cDiffUniformity_quinaryHalf`.

## Formalization Notes

* In `arXiv:2201.06172v1`, Theorem 8 (`p=5theorem`) omits the bound $n \ge 2$: when $n = 1$,
  $d = (5^1 - 3)/2 = 1$, so $F(x) = x$ is $\mathrm{P}c\mathrm{N}$ (${}_{-1}\Delta_F = 1$)
  rather than $\mathrm{AP}c\mathrm{N}$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_06172

section CharFiveHelpers

variable {F : Type*} [Field F] [Algebra (ZMod 5) F]

private lemma five_eq_zero_charFive : (5 : F) = 0 := by
  have h := (map_natCast (algebraMap (ZMod 5) F) 5).symm
  simp only [Nat.cast_ofNat] at h
  rw [h, show (5 : ZMod 5) = 0 from rfl, map_zero]

private lemma four_eq_neg_one_charFive : (4 : F) = -1 := by
  have h5 := five_eq_zero_charFive (F := F)
  linear_combination h5

private lemma two_ne_zero_charFive : (2 : F) ≠ 0 := by
  intro h2
  have h5 := five_eq_zero_charFive (F := F)
  have h1 : (1 : F) = 0 := by linear_combination h5 - 2 * h2
  exact one_ne_zero h1

private lemma ringChar_ne_two_charFive : ringChar F ≠ 2 := by
  intro h2
  have h5 : ((5 : ℕ) : F) = 0 := by exact_mod_cast five_eq_zero_charFive (F := F)
  have hdvd : ringChar F ∣ 5 := ringChar.dvd h5
  rw [h2] at hdvd
  norm_num at hdvd

private lemma five_pow_mod_four (n : ℕ) : 5 ^ n % 4 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma five_pow_sub_one_eq_four_mul (n : ℕ) :
    5 ^ n - 1 = 4 * ∑ i ∈ Finset.range n, 5 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

variable [Fintype F] [DecidableEq F]

private lemma quadraticChar_neg_one_charFive : quadraticChar F (-1) = 1 := by
  refine (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))).mpr ⟨2, ?_⟩
  have h5 := five_eq_zero_charFive (F := F)
  linear_combination -h5

private lemma quadraticChar_two_charFive {n : ℕ} (hq : Nat.card F = 5 ^ n) :
    quadraticChar F 2 = if Even n then 1 else -1 := by
  have hparity : Even (∑ i ∈ Finset.range n, 5 ^ i) ↔ Even n := by
    clear hq
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.even_add, ih, Nat.even_add_one]
      have hodd5 : ¬ Even (5 ^ k) := by
        rw [Nat.not_even_iff_odd]
        exact (by decide : Odd 5).pow
      tauto
  have hcard : Fintype.card F = 5 ^ n := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  rw [quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two_charFive (F := F))
    (two_ne_zero_charFive (F := F)), hcard]
  have hgeom := five_pow_sub_one_eq_four_mul n
  have hodd : Odd (5 ^ n) := (by decide : Odd 5).pow
  rcases hodd with ⟨m, hm⟩
  have hdiv2 : 5 ^ n / 2 = 2 * ∑ i ∈ Finset.range n, 5 ^ i := by omega
  rw [hdiv2, pow_mul]
  have h2sq : (2 : F) ^ 2 = -1 := by
    have h5 := five_eq_zero_charFive (F := F)
    linear_combination h5
  rw [h2sq]
  by_cases hn_even : Even n
  · have h1 : (-1 : F) ^ ∑ i ∈ Finset.range n, 5 ^ i = 1 := (hparity.mpr hn_even).neg_one_pow
    simp only [h1, hn_even, ↓reduceIte]
  · have h1 : (-1 : F) ^ ∑ i ∈ Finset.range n, 5 ^ i = -1 :=
      (Nat.not_even_iff_odd.mp (mt hparity.mp hn_even)).neg_one_pow
    have hm1_ne1 : (-1 : F) ≠ 1 := fun h ↦ two_ne_zero_charFive (F := F) (by linear_combination -h)
    simp only [h1, hm1_ne1, hn_even, ↓reduceIte]

omit [Algebra (ZMod 5) F] in
private lemma quadraticChar_inv_eq {b : F} (hb0 : b ≠ 0) :
    quadraticChar F b⁻¹ = quadraticChar F b := by
  have hmul : quadraticChar F b * quadraticChar F b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb0, MulChar.map_one]
  rcases quadraticChar_dichotomy (F := F) hb0 with hb | hb <;>
    rcases quadraticChar_dichotomy (F := F) (inv_ne_zero hb0) with hbi | hbi
  · rw [hb, hbi]
  · rw [hb, hbi] at hmul
    linarith
  · rw [hb, hbi] at hmul
    linarith
  · rw [hb, hbi]

/-- For $x \in \mathbb{F}_{5^n}$ and $1 \le n$, $x^{(5^n - 3)/2} = \chi(x) x^{-1}$. -/
theorem quinaryHalf_pow_eq_quadraticChar_mul_inv {n : ℕ} (hn : 1 ≤ n)
    (hq : Nat.card F = 5 ^ n) (x : F) :
    x ^ ((5 ^ n - 3) / 2) = quadraticChar F x * x⁻¹ := by
  have hcard : Fintype.card F = 5 ^ n := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have h5n : 5 ≤ 5 ^ n := by
    calc
      5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hd_pos : 0 < (5 ^ n - 3) / 2 := by omega
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hd_pos.ne']
  · have hodd : Odd (5 ^ n) := (by decide : Odd 5).pow
    rcases hodd with ⟨m, hm⟩
    have hd_add : (5 ^ n - 3) / 2 + 1 = 5 ^ n / 2 := by omega
    have hmul : x ^ ((5 ^ n - 3) / 2) * x = quadraticChar F x := by
      rw [← pow_succ, hd_add, ← hcard,
        ← quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two_charFive (F := F)) x]
    calc
      x ^ ((5 ^ n - 3) / 2) = (x ^ ((5 ^ n - 3) / 2) * x) * x⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hx0, mul_one]
      _ = quadraticChar F x * x⁻¹ := by rw [hmul]

end CharFiveHelpers

section Lemma6

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F]

/-- **Lemma 6** (`p=5lemma`): over a field $F$ of characteristic $5$, let
$b \in F \setminus \{0, \pm 1\}$ be a nonsquare (`quadraticChar F b = -1`). If both
$x^2 + x - b^{-1} = 0$ and $y^2 + y + b^{-1} = 0$ have solutions in $F$, then any solution
$z \in F$ to $z^2 + (1 - 2 b^{-1}) z - b^{-1} = 0$ satisfies $\chi(z(z + 1)) = -1$. -/
theorem quinary_quadraticChar_root_mul_add_one {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbm1 : b ≠ -1) (hb_nsq : quadraticChar F b = -1)
    (hx_ex : ∃ x : F, x ^ 2 + x - b⁻¹ = 0)
    (hy_ex : ∃ y : F, y ^ 2 + y + b⁻¹ = 0)
    {z : F} (hz : z ^ 2 + (1 - 2 * b⁻¹) * z - b⁻¹ = 0) :
    quadraticChar F (z * (z + 1)) = -1 := by
  have hb_ne_pm1 : b ≠ 1 ∧ b ≠ -1 := ⟨hb1, hbm1⟩
  have h5 := five_eq_zero_charFive (F := F)
  obtain ⟨x, hx⟩ := hx_ex
  obtain ⟨y, hy⟩ := hy_ex
  set u : F := 2 * x + 1
  set v : F := 2 * y + 1
  have hu2 : u ^ 2 = 1 - b⁻¹ := by
    dsimp only [u]
    linear_combination 4 * hx + b⁻¹ * h5
  have hv2 : v ^ 2 = 1 + b⁻¹ := by
    dsimp only [v]
    linear_combination 4 * hy - b⁻¹ * h5
  have huv_sq : (2 * z + (1 - 2 * b⁻¹)) ^ 2 = (u * v) ^ 2 := by
    rw [mul_pow, hu2, hv2]
    linear_combination 4 * hz + b⁻¹ ^ 2 * h5
  have h2z1_sq : ∃ w : F, 2 * z + 1 = w ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with hpos | hneg
    · refine ⟨v - 2 * u, ?_⟩
      linear_combination hpos - hv2 - 4 * hu2 + (u * v + b⁻¹ - 1) * h5
    · refine ⟨v + 2 * u, ?_⟩
      linear_combination hneg - hv2 - 4 * hu2 + (b⁻¹ - u * v - 1) * h5
  obtain ⟨w, hw⟩ := h2z1_sq
  have hzz1 : z * (z + 1) = b⁻¹ * w ^ 2 := by
    linear_combination hz + b⁻¹ * hw
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : b⁻¹ = 0 := by linear_combination -hz
    exact inv_ne_zero hb0 this
  have hz1 : z + 1 ≠ 0 := by
    intro h0
    have hzm1 : z = -1 := eq_neg_of_add_eq_zero_left h0
    have : b⁻¹ = 0 := by
      rw [hzm1] at hz
      linear_combination hz
    exact inv_ne_zero hb0 this
  have hw0 : w ≠ 0 := by
    intro hwz
    have hprod0 : z * (z + 1) = 0 := by rw [hzz1, hwz]; ring
    rcases mul_eq_zero.mp hprod0 with h | h
    · exact hz0 h
    · exact hz1 h
  rw [hzz1, map_mul, quadraticChar_sq_one' hw0, mul_one, quadraticChar_inv_eq hb0, hb_nsq]

end Lemma6

section Theorem8

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 5) F]

private lemma quinaryHalf_odd_pow {n : ℕ} (hn : 1 ≤ n) : Odd ((5 ^ n - 3) / 2) := by
  have h5n : 5 ≤ 5 ^ n := by
    calc
      5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hmod := five_pow_mod_four n
  exact ⟨(5 ^ n - 5) / 4, by omega⟩

omit [Algebra (ZMod 5) F] in
private lemma quinaryHalf_bijective {n : ℕ} (hn : 1 ≤ n) (hq : Nat.card F = 5 ^ n) :
    Function.Bijective (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have h5n : 5 ≤ 5 ^ n := by
    calc
      5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hmod := five_pow_mod_four n
  have hd_pos : 0 < (5 ^ n - 3) / 2 := by omega
  have hcop : Nat.Coprime ((5 ^ n - 3) / 2) (Nat.card F - 1) := by
    rw [hq, Nat.coprime_iff_gcd_eq_one]
    have hodd_d : Odd ((5 ^ n - 3) / 2) := quinaryHalf_odd_pow hn
    have hdvd2 : Nat.gcd ((5 ^ n - 3) / 2) (5 ^ n - 1) ∣ 2 := by
      have hrel : 2 * ((5 ^ n - 3) / 2) + 2 = 5 ^ n - 1 := by omega
      have h1 := Nat.gcd_dvd_left ((5 ^ n - 3) / 2) (5 ^ n - 1)
      have h2 := Nat.gcd_dvd_right ((5 ^ n - 3) / 2) (5 ^ n - 1)
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 2)).mp (hrel.symm ▸ h2)
    have hodd_g : Odd (Nat.gcd ((5 ^ n - 3) / 2) (5 ^ n - 1)) :=
      hodd_d.of_dvd_nat (Nat.gcd_dvd_left _ _)
    have hle : Nat.gcd ((5 ^ n - 3) / 2) (5 ^ n - 1) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    rcases hodd_g with ⟨r, hr⟩
    omega
  refine (Finite.injective_iff_bijective).mp fun x y hxy ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_pow hd_pos.ne'] at hxy
    exact ((pow_eq_zero_iff hd_pos.ne').mp hxy.symm).symm
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [zero_pow hd_pos.ne'] at hxy
    exact (pow_eq_zero_iff hd_pos.ne').mp hxy
  have hdiv_d : (x / y) ^ ((5 ^ n - 3) / 2) = 1 := by
    rw [div_pow, hxy, div_self (pow_ne_zero _ hy0)]
  have hdiv_q : (x / y) ^ (Nat.card F - 1) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one (x / y) (div_ne_zero hx0 hy0)
  have hord : orderOf (x / y) ∣ Nat.gcd ((5 ^ n - 3) / 2) (Nat.card F - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hdiv_d) (orderOf_dvd_of_pow_eq_one hdiv_q)
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hord
  exact (div_eq_one_iff_eq hy0).mp hord

omit [Finite F] [Algebra (ZMod 5) F] in
private lemma quinaryHalf_neg {n : ℕ} (hn : 1 ≤ n) (x : F) :
    (-x) ^ ((5 ^ n - 3) / 2) = -(x ^ ((5 ^ n - 3) / 2)) :=
  (quinaryHalf_odd_pow hn).neg_pow x

/-- At $b = 0$, ${}_{-1}\delta_F(1, 0) = 1$ for $F(x) = x^{(5^n - 3)/2}$. -/
theorem cDiffEntry_quinaryHalf_zero {n : ℕ} (hn : 1 ≤ n) (hq : Nat.card F = 5 ^ n) :
    cDiffEntry (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 0 = 1 := by
  have hbij := quinaryHalf_bijective (F := F) hn hq
  have h2 := two_ne_zero_charFive (F := F)
  rw [cDiffEntry_def]
  have e : {x : F // (x + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x ^ ((5 ^ n - 3) / 2) = 0} ≃
      Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨-(2 : F)⁻¹, by
        have hstep : -(2 : F)⁻¹ + 1 = -(-(2 : F)⁻¹) := by field_simp [h2]; ring
        rw [hstep, quinaryHalf_neg hn]
        ring⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        have heq : (x + 1) ^ ((5 ^ n - 3) / 2) = (-x) ^ ((5 ^ n - 3) / 2) := by
          rw [quinaryHalf_neg hn]
          linear_combination hx
        have hx1 : x + 1 = -x := hbij.injective heq
        field_simp [h2]
        linear_combination -hx1
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

omit [Finite F] in
private lemma quinaryHalf_sharp_eq_iff [Fintype F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n)
    (hq : Nat.card F = 5 ^ n) {x b : F} (hx0 : x ≠ 0) (hx1 : x ≠ -1) (hb0 : b ≠ 0) :
    ((x + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x ^ ((5 ^ n - 3) / 2) = b) ↔
      (quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = 1 ∧
          x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = 0) ∨
        (quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = -1 ∧
          x ^ 2 + x - b⁻¹ = 0) ∨
        (quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = 1 ∧
          x ^ 2 + x + b⁻¹ = 0) ∨
        (quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = -1 ∧
          x ^ 2 + (1 + 2 * b⁻¹) * x + b⁻¹ = 0) := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  rw [neg_one_mul, sub_neg_eq_add, quinaryHalf_pow_eq_quadraticChar_mul_inv hn hq (x + 1),
    quinaryHalf_pow_eq_quadraticChar_mul_inv hn hq x]
  rcases quadraticChar_dichotomy (F := F) hx0 with hcx | hcx <;>
    rcases quadraticChar_dichotomy (F := F) hx1' with hcx1 | hcx1
  · simp only [hcx, hcx1, Int.cast_one, one_mul, true_and]
    norm_num
    constructor <;> intro h
    · calc
        x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ =
            -(x * (x + 1) * b⁻¹ * ((x + 1)⁻¹ + x⁻¹ - b)) := by
          field_simp [hx0, hx1', hb0]
          ring
        _ = 0 := by rw [h, sub_self, mul_zero, neg_zero]
    · have hmul : x * (x + 1) * b⁻¹ * ((x + 1)⁻¹ + x⁻¹ - b) = 0 := by
        calc
          x * (x + 1) * b⁻¹ * ((x + 1)⁻¹ + x⁻¹ - b) =
              -(x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹) := by
            field_simp [hx0, hx1', hb0]
            ring
          _ = 0 := by rw [h, neg_zero]
      have hne : x * (x + 1) * b⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hx1') (inv_ne_zero hb0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  · simp only [hcx, hcx1, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, true_and]
    norm_num
    constructor <;> intro h
    · calc
        x ^ 2 + x - b⁻¹ = -(x * (x + 1) * b⁻¹ * (-(x + 1)⁻¹ + x⁻¹ - b)) := by
          field_simp [hx0, hx1', hb0]
          ring
        _ = 0 := by rw [h, sub_self, mul_zero, neg_zero]
    · have hmul : x * (x + 1) * b⁻¹ * (-(x + 1)⁻¹ + x⁻¹ - b) = 0 := by
        calc
          x * (x + 1) * b⁻¹ * (-(x + 1)⁻¹ + x⁻¹ - b) = -(x ^ 2 + x - b⁻¹) := by
            field_simp [hx0, hx1', hb0]
            ring
          _ = 0 := by rw [h, neg_zero]
      have hne : x * (x + 1) * b⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hx1') (inv_ne_zero hb0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  · simp only [hcx, hcx1, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, true_and]
    norm_num
    constructor <;> intro h
    · calc
        x ^ 2 + x + b⁻¹ = -(x * (x + 1) * b⁻¹ * ((x + 1)⁻¹ + -x⁻¹ - b)) := by
          field_simp [hx0, hx1', hb0]
          ring
        _ = 0 := by rw [h, sub_self, mul_zero, neg_zero]
    · have hmul : x * (x + 1) * b⁻¹ * ((x + 1)⁻¹ + -x⁻¹ - b) = 0 := by
        calc
          x * (x + 1) * b⁻¹ * ((x + 1)⁻¹ + -x⁻¹ - b) = -(x ^ 2 + x + b⁻¹) := by
            field_simp [hx0, hx1', hb0]
            ring
          _ = 0 := by rw [h, neg_zero]
      have hne : x * (x + 1) * b⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hx1') (inv_ne_zero hb0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  · simp only [hcx, hcx1, Int.cast_neg, Int.cast_one, neg_one_mul, true_and]
    norm_num
    constructor <;> intro h
    · calc
        x ^ 2 + (1 + 2 * b⁻¹) * x + b⁻¹ =
            -(x * (x + 1) * b⁻¹ * (-(x + 1)⁻¹ + -x⁻¹ - b)) := by
          field_simp [hx0, hx1', hb0]
          ring
        _ = 0 := by rw [h, sub_self, mul_zero, neg_zero]
    · have hmul : x * (x + 1) * b⁻¹ * (-(x + 1)⁻¹ + -x⁻¹ - b) = 0 := by
        calc
          x * (x + 1) * b⁻¹ * (-(x + 1)⁻¹ + -x⁻¹ - b) =
              -(x ^ 2 + (1 + 2 * b⁻¹) * x + b⁻¹) := by
            field_simp [hx0, hx1', hb0]
            ring
          _ = 0 := by rw [h, neg_zero]
      have hne : x * (x + 1) * b⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hx1') (inv_ne_zero hb0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

/-- At $b = 1$, ${}_{-1}\delta_F(1, 1)$ equals $2$ when $n$ is even and $1$ when $n$ is odd. -/
theorem cDiffEntry_quinaryHalf_one {n : ℕ} (hn : 1 ≤ n) (hq : Nat.card F = 5 ^ n) :
    cDiffEntry (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 1 =
      if Even n then 2 else 1 := by
  classical
  let _ := Fintype.ofFinite F
  have h5 := five_eq_zero_charFive (F := F)
  have h2 := two_ne_zero_charFive (F := F)
  have h5n : 5 ≤ 5 ^ n := by
    calc
      5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hd_pos : 0 < (5 ^ n - 3) / 2 := by omega
  have h0_sol : (0 + 1 : F) ^ ((5 ^ n - 3) / 2) - (-1) * (0 : F) ^ ((5 ^ n - 3) / 2) = 1 := by
    simp [hd_pos.ne']
  have hm1_not :
      ¬ ((-1 + 1 : F) ^ ((5 ^ n - 3) / 2) - (-1) * (-1 : F) ^ ((5 ^ n - 3) / 2) = 1) := by
    rw [neg_add_cancel, zero_pow hd_pos.ne', quinaryHalf_neg hn, one_pow]
    intro h
    have : (2 : F) = 0 := by linear_combination -h
    exact h2 this
  have hsol_iff : ∀ x : F,
      ((x + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x ^ ((5 ^ n - 3) / 2) = 1) ↔
        x = 0 ∨ (Even n ∧ x = -2) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact iff_of_true h0_sol (Or.inl rfl)
    rcases eq_or_ne x (-1) with rfl | hx1
    · refine iff_of_false hm1_not ?_
      rintro (h0 | ⟨_, h2'⟩)
      · exact one_ne_zero (by linear_combination -h0)
      · exact one_ne_zero (by linear_combination h2')
    rw [quinaryHalf_sharp_eq_iff hn hq hx0 hx1 one_ne_zero, inv_one]
    simp only [hx0, false_or]
    constructor
    · rintro (⟨hcx, _, hq1⟩ | ⟨hcx, hcx1, hq2⟩ | ⟨hcx, hcx1, hq3⟩ | ⟨hcx, _, hq4⟩)
      · have hsq : (x + 2) ^ 2 = 0 := by linear_combination hq1 + (x + 1) * h5
        have hxm2 : x = -2 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
        subst hxm2
        have hc2 : quadraticChar F 2 = 1 := by
          have h2eq : (2 : F) = (-1) * (-2) := by ring
          rw [h2eq, map_mul, quadraticChar_neg_one_charFive, one_mul, hcx]
        rw [quadraticChar_two_charFive hq] at hc2
        split_ifs at hc2 with heven
        exact ⟨heven, rfl⟩
      · exfalso
        have hsq : (x - 2) ^ 2 = 0 := by linear_combination hq2 + (1 - x) * h5
        have hx2 : x = 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        subst hx2
        have h3eq : (2 : F) + 1 = (-1) * 2 := by linear_combination h5
        rw [h3eq, map_mul, quadraticChar_neg_one_charFive, one_mul, hcx] at hcx1
        omega
      · exfalso
        have hprod : x * (x + 1) = -1 := by linear_combination hq3
        have hmul := congrArg (quadraticChar F) hprod
        rw [map_mul, hcx, hcx1, quadraticChar_neg_one_charFive] at hmul
        omega
      · exfalso
        have hsq : (x - 1) ^ 2 = 0 := by linear_combination hq4 - x * h5
        have hx1_eq : x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        subst hx1_eq
        rw [MulChar.map_one] at hcx
        norm_num at hcx
    · rintro ⟨heven, rfl⟩
      refine Or.inl ⟨?_, ?_, ?_⟩
      · have hneg2 : (-2 : F) = (-1) * 2 := by ring
        rw [hneg2, map_mul, quadraticChar_neg_one_charFive, one_mul,
          quadraticChar_two_charFive hq, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
      · have hm1 : (-2 : F) + 1 = -1 := by ring
        rw [hm1, quadraticChar_neg_one_charFive]
      · linear_combination h5
  rw [cDiffEntry_eq_card_filter]
  split_ifs with heven
  · have hfilt : (Finset.univ.filter fun x : F ↦
        (x + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x ^ ((5 ^ n - 3) / 2) = 1) = {0, -2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hsol_iff, heven, true_and]
    rw [hfilt, Finset.card_pair]
    intro h02
    exact h2 (by linear_combination h02)
  · have hfilt : (Finset.univ.filter fun x : F ↦
        (x + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x ^ ((5 ^ n - 3) / 2) = 1) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hsol_iff, heven, false_and, or_false]
    rw [hfilt, Finset.card_singleton]

/-- At $b = -1$, ${}_{-1}\delta_F(1, -1)$ equals $2$ when $n$ is even and $1$ when $n$ is odd. -/
theorem cDiffEntry_quinaryHalf_neg_one {n : ℕ} (hn : 1 ≤ n) (hq : Nat.card F = 5 ^ n) :
    cDiffEntry (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 (-1) =
      if Even n then 2 else 1 := by
  have h1 := cDiffEntry_quinaryHalf_one (F := F) hn hq
  rw [cDiffEntry_def] at h1
  rw [← h1]
  refine cDiffEntry_eq_card_equiv (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 (-1) ?_
  refine
    { toFun := fun ⟨x, hx⟩ ↦ ⟨-x - 1, ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨-y - 1, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by ring)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by ring) }
  · have h1' : -x - 1 + 1 = -x := by ring
    have h2' : -x - 1 = -(x + 1) := by ring
    rw [h1', h2', quinaryHalf_neg hn, quinaryHalf_neg hn]
    linear_combination -hx
  · have h1' : -y - 1 + 1 = -y := by ring
    have h2' : -y - 1 = -(y + 1) := by ring
    rw [h1', h2', quinaryHalf_neg hn, quinaryHalf_neg hn]
    linear_combination -hy

omit [Finite F] in
private lemma card_caseI_le_one_of_nsq [Fintype F] [DecidableEq F] {b : F} (hb0 : b ≠ 0)
    (hb_nsq : quadraticChar F b = -1) :
    Nat.card {x : F // quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = 1 ∧
      x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = 0} ≤ 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨x₁, hx₁_c, _, hq₁⟩ ⟨x₂, hx₂_c, _, hq₂⟩ ↦ ?_⟩
  apply Subtype.ext
  by_contra hne
  have hdiff : (x₁ - x₂) * (x₁ + x₂ + (1 - 2 * b⁻¹)) = 0 := by linear_combination hq₁ - hq₂
  have hprod : x₁ * x₂ = -b⁻¹ := by
    linear_combination -hq₁ + x₁ * (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hm := congrArg (quadraticChar F) hprod
  rw [map_mul, hx₁_c, hx₂_c, mul_one, show (-b⁻¹ : F) = (-1) * b⁻¹ by ring, map_mul,
    quadraticChar_inv_eq hb0, hb_nsq, quadraticChar_neg_one_charFive] at hm
  norm_num at hm

omit [Finite F] [Algebra (ZMod 5) F] in
private lemma card_caseIV_le_one_of_nsq [Fintype F] [DecidableEq F] {b : F} (hb0 : b ≠ 0)
    (hb_nsq : quadraticChar F b = -1) :
    Nat.card {x : F // quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = -1 ∧
      x ^ 2 + (1 + 2 * b⁻¹) * x + b⁻¹ = 0} ≤ 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨x₁, hx₁_c, _, hq₁⟩ ⟨x₂, hx₂_c, _, hq₂⟩ ↦ ?_⟩
  apply Subtype.ext
  by_contra hne
  have hdiff : (x₁ - x₂) * (x₁ + x₂ + (1 + 2 * b⁻¹)) = 0 := by linear_combination hq₁ - hq₂
  have hprod : x₁ * x₂ = b⁻¹ := by
    linear_combination -hq₁ + x₁ * (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hm := congrArg (quadraticChar F) hprod
  rw [map_mul, hx₁_c, hx₂_c, quadraticChar_inv_eq hb0, hb_nsq] at hm
  norm_num at hm

omit [Finite F] in
private lemma card_caseII_le_one_of_nsq [Fintype F] [DecidableEq F] :
    ∀ {b : F}, Nat.card {x : F // quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = -1 ∧
      x ^ 2 + x - b⁻¹ = 0} ≤ 1 := by
  intro b
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨x₁, _, hx₁_c1, hq₁⟩ ⟨x₂, hx₂_c, _, hq₂⟩ ↦ ?_⟩
  apply Subtype.ext
  by_contra hne
  have hdiff : (x₁ - x₂) * (x₁ + x₂ + 1) = 0 := by linear_combination hq₁ - hq₂
  have hx₂_eq : x₂ = (-1) * (x₁ + 1) := by
    have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linear_combination this
  rw [hx₂_eq, map_mul, quadraticChar_neg_one_charFive, one_mul, hx₁_c1] at hx₂_c
  omega

omit [Finite F] in
private lemma card_caseIII_le_one_of_nsq [Fintype F] [DecidableEq F] :
    ∀ {b : F}, Nat.card {x : F // quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = 1 ∧
      x ^ 2 + x + b⁻¹ = 0} ≤ 1 := by
  intro b
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨x₁, _, hx₁_c1, hq₁⟩ ⟨x₂, hx₂_c, _, hq₂⟩ ↦ ?_⟩
  apply Subtype.ext
  by_contra hne
  have hdiff : (x₁ - x₂) * (x₁ + x₂ + 1) = 0 := by linear_combination hq₁ - hq₂
  have hx₂_eq : x₂ = (-1) * (x₁ + 1) := by
    have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linear_combination this
  rw [hx₂_eq, map_mul, quadraticChar_neg_one_charFive, one_mul, hx₁_c1] at hx₂_c
  omega

omit [Finite F] [Algebra (ZMod 5) F] in
private lemma quadraticChar_le_one [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases quadraticChar_dichotomy (F := F) hx with h | h <;> omega

private lemma cDiffEntry_quinaryHalf_ne_zero_pm_one_le_two {n : ℕ} (hn : 1 ≤ n)
    (hq : Nat.card F = 5 ^ n) {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    cDiffEntry (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 b ≤ 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have h5 : (5 : F) = 0 := five_eq_zero_charFive (F := F)
  have h5n : 5 ≤ 5 ^ n := by
    calc
      5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hd_pos : 0 < (5 ^ n - 3) / 2 := by omega
  have hx0_not : ¬ ((0 + 1 : F) ^ ((5 ^ n - 3) / 2) - (-1) * (0 : F) ^ ((5 ^ n - 3) / 2) = b) := by
    simp [hd_pos.ne', hb1.symm]
  have hxm1_not :
      ¬ ((-1 + 1 : F) ^ ((5 ^ n - 3) / 2) - (-1) * (-1 : F) ^ ((5 ^ n - 3) / 2) = b) := by
    rw [neg_add_cancel, zero_pow hd_pos.ne', quinaryHalf_neg hn, one_pow]
    intro h
    have : (-1 : F) = b := by linear_combination h
    exact hbm1 this.symm
  let P1 : F → Prop := fun x ↦
    quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = 1 ∧ x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = 0
  let P2 : F → Prop := fun x ↦
    quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = -1 ∧ x ^ 2 + x - b⁻¹ = 0
  let P3 : F → Prop := fun x ↦
    quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = 1 ∧ x ^ 2 + x + b⁻¹ = 0
  let P4 : F → Prop := fun x ↦
    quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = -1 ∧ x ^ 2 + (1 + 2 * b⁻¹) * x + b⁻¹ = 0
  have heq_or : cDiffEntry (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 b =
      Nat.card {x : F // P1 x ∨ P2 x ∨ P3 x ∨ P4 x} := by
    rw [cDiffEntry_def]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨fun h ↦ absurd h hx0_not, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp at h
    rcases eq_or_ne x (-1) with rfl | hx1
    · refine ⟨fun h ↦ absurd h hxm1_not, ?_⟩
      rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> simp at h
    exact quinaryHalf_sharp_eq_iff hn hq hx0 hx1 hb0
  rw [heq_or]
  rcases quadraticChar_dichotomy (F := F) hb0 with hb_sq | hb_nsq
  · have hP23 : ∀ x : F, ¬ P2 x ∧ ¬ P3 x := by
      intro x
      refine ⟨?_, ?_⟩
      · rintro ⟨hcx, hcx1, hq2⟩
        have hprod : x * (x + 1) = b⁻¹ := by linear_combination hq2
        have hm := congrArg (quadraticChar F) hprod
        rw [map_mul, hcx, hcx1, quadraticChar_inv_eq hb0, hb_sq] at hm
        norm_num at hm
      · rintro ⟨hcx, hcx1, hq3⟩
        have hprod : x * (x + 1) = -b⁻¹ := by linear_combination hq3
        have hm := congrArg (quadraticChar F) hprod
        rw [map_mul, hcx, hcx1, show (-b⁻¹ : F) = (-1) * b⁻¹ by ring, map_mul,
          quadraticChar_inv_eq hb0, hb_sq, quadraticChar_neg_one_charFive] at hm
        norm_num at hm
    have hsub : Nat.card {x : F // P1 x ∨ P2 x ∨ P3 x ∨ P4 x} ≤
        Nat.card {x : F // x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = 0} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective
        (fun ⟨x, hx⟩ ↦ ⟨if P1 x then x else -(x + 1), ?_⟩) ?_
      · split_ifs with hp1
        · exact hp1.2.2
        · rcases hx with hp1' | hp2 | hp3 | hp4
          · exact absurd hp1' hp1
          · exact absurd hp2 (hP23 x).1
          · exact absurd hp3 (hP23 x).2
          · linear_combination hp4.2.2
      · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
        have hval : (if P1 x₁ then x₁ else -(x₁ + 1)) = (if P1 x₂ then x₂ else -(x₂ + 1)) :=
          congrArg Subtype.val hfeq
        apply Subtype.ext
        split_ifs at hval with hp1 hp2 hp2
        · exact hval
        · exfalso
          rcases hx₂ with hp2' | h2 | h3 | hp4₂
          · exact absurd hp2' hp2
          · exact absurd h2 (hP23 x₂).1
          · exact absurd h3 (hP23 x₂).2
          · have hx2_eq : x₂ = -(x₁ + 1) := by linear_combination hval
            have hc := hp4₂.1
            rw [hx2_eq, show -(x₁ + 1) = (-1) * (x₁ + 1) by ring, map_mul,
              quadraticChar_neg_one_charFive, one_mul, hp1.2.1] at hc
            norm_num at hc
        · exfalso
          rcases hx₁ with hp1' | h2 | h3 | hp4₁
          · exact absurd hp1' hp1
          · exact absurd h2 (hP23 x₁).1
          · exact absurd h3 (hP23 x₁).2
          · have hx1_eq : x₁ = -(x₂ + 1) := by linear_combination -hval
            have hc := hp4₁.1
            rw [hx1_eq, show -(x₂ + 1) = (-1) * (x₂ + 1) by ring, map_mul,
              quadraticChar_neg_one_charFive, one_mul, hp2.2.1] at hc
            norm_num at hc
        · linear_combination -hval
    have hquad_le : Nat.card {x : F // x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = 0} ≤ 2 := by
      have hint := card_quadratic_eq_zero_odd_int (ringChar_ne_two_charFive (F := F))
        (1 - 2 * b⁻¹) (-b⁻¹)
      have hbd := quadraticChar_le_one ((1 - 2 * b⁻¹) ^ 2 - 4 * -b⁻¹)
      simp_rw [← sub_eq_add_neg] at hint
      omega
    exact le_trans hsub hquad_le
  · have hbound4 : Nat.card {x : F // P1 x ∨ P2 x ∨ P3 x ∨ P4 x} ≤
        Nat.card {x : F // P1 x} + Nat.card {x : F // P2 x} +
          Nat.card {x : F // P3 x} + Nat.card {x : F // P4 x} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
        Fintype.card_subtype, Fintype.card_subtype]
      have h1234 : (Finset.univ.filter fun x : F ↦ P1 x ∨ P2 x ∨ P3 x ∨ P4 x) ⊆
          (Finset.univ.filter P1) ∪ ((Finset.univ.filter P2) ∪
            ((Finset.univ.filter P3) ∪ (Finset.univ.filter P4))) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
        tauto
      calc
        (Finset.univ.filter fun x : F ↦ P1 x ∨ P2 x ∨ P3 x ∨ P4 x).card ≤
            ((Finset.univ.filter P1) ∪ ((Finset.univ.filter P2) ∪
              ((Finset.univ.filter P3) ∪ (Finset.univ.filter P4)))).card :=
          Finset.card_le_card h1234
        _ ≤ (Finset.univ.filter P1).card +
              ((Finset.univ.filter P2) ∪
                ((Finset.univ.filter P3) ∪ (Finset.univ.filter P4))).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter P1).card + ((Finset.univ.filter P2).card +
              ((Finset.univ.filter P3) ∪ (Finset.univ.filter P4)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ (Finset.univ.filter P1).card + ((Finset.univ.filter P2).card +
              ((Finset.univ.filter P3).card + (Finset.univ.filter P4).card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
        _ = (Finset.univ.filter P1).card + (Finset.univ.filter P2).card +
              (Finset.univ.filter P3).card + (Finset.univ.filter P4).card := by ring
    have h1mb_ne : 1 - b⁻¹ ≠ 0 := by
      intro h0
      apply hb1
      have hinv : b⁻¹ = 1 := by linear_combination -h0
      calc
        b = (b⁻¹)⁻¹ := (inv_inv b).symm
        _ = 1⁻¹ := by rw [hinv]
        _ = 1 := inv_one
    have h1pb_ne : 1 + b⁻¹ ≠ 0 := by
      intro h0
      apply hbm1
      have hinv : b⁻¹ = -1 := by linear_combination h0
      calc
        b = (b⁻¹)⁻¹ := (inv_inv b).symm
        _ = (-1 : F)⁻¹ := by rw [hinv]
        _ = -1 := inv_neg_one
    by_cases h14 : Nonempty {x : F // P1 x} ∨ Nonempty {x : F // P4 x}
    · have hsq_prod : quadraticChar F ((1 - b⁻¹) * (1 + b⁻¹)) = 1 := by
        rcases h14 with ⟨⟨z, _, _, hqz⟩⟩ | ⟨⟨z, _, _, hqz⟩⟩
        · have hint := card_quadratic_eq_zero_odd_int
            (ringChar_ne_two_charFive (F := F)) (1 - 2 * b⁻¹) (-b⁻¹)
          have hpos : 0 < Nat.card {x : F // x ^ 2 + (1 - 2 * b⁻¹) * x + -b⁻¹ = 0} :=
            Nat.card_pos_iff.mpr ⟨⟨z, by linear_combination hqz⟩, Finite.of_fintype _⟩
          have hd_eq : (1 - 2 * b⁻¹) ^ 2 - 4 * -b⁻¹ = (1 - b⁻¹) * (1 + b⁻¹) := by
            linear_combination b⁻¹ ^ 2 * h5
          rw [hd_eq] at hint
          rcases quadraticChar_dichotomy (F := F) (mul_ne_zero h1mb_ne h1pb_ne) with h | h
          · exact h
          · rw [h] at hint
            omega
        · have hint := card_quadratic_eq_zero_odd_int
            (ringChar_ne_two_charFive (F := F)) (1 + 2 * b⁻¹) b⁻¹
          have hpos : 0 < Nat.card {x : F // x ^ 2 + (1 + 2 * b⁻¹) * x + b⁻¹ = 0} :=
            Nat.card_pos_iff.mpr ⟨⟨z, by linear_combination hqz⟩, Finite.of_fintype _⟩
          have hd_eq : (1 + 2 * b⁻¹) ^ 2 - 4 * b⁻¹ = (1 - b⁻¹) * (1 + b⁻¹) := by
            linear_combination b⁻¹ ^ 2 * h5
          rw [hd_eq] at hint
          rcases quadraticChar_dichotomy (F := F) (mul_ne_zero h1mb_ne h1pb_ne) with h | h
          · exact h
          · rw [h] at hint
            omega
      have hc2 : Nat.card {x : F // P2 x} = 0 := by
        rw [Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨w, _, _, hq2⟩ ↦ ?_⟩
        have hdisc2 : quadraticChar F (1 - b⁻¹) = 1 := by
          have hint := card_quadratic_eq_zero_odd_int (ringChar_ne_two_charFive (F := F)) 1 (-b⁻¹)
          have hpos : 0 < Nat.card {x : F // x ^ 2 + 1 * x + -b⁻¹ = 0} :=
            Nat.card_pos_iff.mpr ⟨⟨w, by linear_combination hq2⟩, Finite.of_fintype _⟩
          have hd_eq : (1 : F) ^ 2 - 4 * -b⁻¹ = 1 - b⁻¹ := by linear_combination b⁻¹ * h5
          rw [hd_eq] at hint
          rcases quadraticChar_dichotomy (F := F) h1mb_ne with h | h
          · exact h
          · rw [h] at hint
            omega
        have hdisc3 : quadraticChar F (1 + b⁻¹) = 1 := by
          rw [map_mul, hdisc2, one_mul] at hsq_prod
          exact hsq_prod
        have hint3 := card_quadratic_eq_zero_odd_int (ringChar_ne_two_charFive (F := F)) 1 b⁻¹
        have hd3 : (1 : F) ^ 2 - 4 * b⁻¹ = 1 + b⁻¹ := by linear_combination -b⁻¹ * h5
        rw [hd3, hdisc3] at hint3
        have hpos3 : 0 < Nat.card {x : F // x ^ 2 + 1 * x + b⁻¹ = 0} := by omega
        obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos3
        have hy' : y ^ 2 + y + b⁻¹ = 0 := by linear_combination hy
        rcases h14 with ⟨⟨z, hcz, hcz1, hqz⟩⟩ | ⟨⟨z, hcz, hcz1, hqz⟩⟩
        · have hlem := quinary_quadraticChar_root_mul_add_one hb0 hb1 hbm1 hb_nsq ⟨w, hq2⟩
            ⟨y, hy'⟩ hqz
          rw [map_mul, hcz, hcz1] at hlem
          norm_num at hlem
        · set u := -(z + 1)
          have hqu : u ^ 2 + (1 - 2 * b⁻¹) * u - b⁻¹ = 0 := by
            dsimp only [u]; linear_combination hqz
          have hlem := quinary_quadraticChar_root_mul_add_one hb0 hb1 hbm1 hb_nsq ⟨w, hq2⟩
            ⟨y, hy'⟩ hqu
          have hu_prod : u * (u + 1) = z * (z + 1) := by dsimp only [u]; ring
          rw [hu_prod, map_mul, hcz, hcz1] at hlem
          norm_num at hlem
      have hc3 : Nat.card {x : F // P3 x} = 0 := by
        rw [Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨w, _, _, hq3⟩ ↦ ?_⟩
        have hdisc3 : quadraticChar F (1 + b⁻¹) = 1 := by
          have hint := card_quadratic_eq_zero_odd_int (ringChar_ne_two_charFive (F := F)) 1 b⁻¹
          have hpos : 0 < Nat.card {x : F // x ^ 2 + 1 * x + b⁻¹ = 0} :=
            Nat.card_pos_iff.mpr ⟨⟨w, by linear_combination hq3⟩, Finite.of_fintype _⟩
          have hd_eq : (1 : F) ^ 2 - 4 * b⁻¹ = 1 + b⁻¹ := by linear_combination -b⁻¹ * h5
          rw [hd_eq] at hint
          rcases quadraticChar_dichotomy (F := F) h1pb_ne with h | h
          · exact h
          · rw [h] at hint
            omega
        have hdisc2 : quadraticChar F (1 - b⁻¹) = 1 := by
          rw [map_mul, hdisc3, mul_one] at hsq_prod
          exact hsq_prod
        have hint2 := card_quadratic_eq_zero_odd_int (ringChar_ne_two_charFive (F := F)) 1 (-b⁻¹)
        have hd2 : (1 : F) ^ 2 - 4 * -b⁻¹ = 1 - b⁻¹ := by linear_combination b⁻¹ * h5
        rw [hd2, hdisc2] at hint2
        have hpos2 : 0 < Nat.card {x : F // x ^ 2 + 1 * x + -b⁻¹ = 0} := by omega
        obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos2
        have hy' : y ^ 2 + y - b⁻¹ = 0 := by linear_combination hy
        rcases h14 with ⟨⟨z, hcz, hcz1, hqz⟩⟩ | ⟨⟨z, hcz, hcz1, hqz⟩⟩
        · have hlem := quinary_quadraticChar_root_mul_add_one hb0 hb1 hbm1 hb_nsq ⟨y, hy'⟩
            ⟨w, hq3⟩ hqz
          rw [map_mul, hcz, hcz1] at hlem
          norm_num at hlem
        · set u := -(z + 1)
          have hqu : u ^ 2 + (1 - 2 * b⁻¹) * u - b⁻¹ = 0 := by
            dsimp only [u]; linear_combination hqz
          have hlem := quinary_quadraticChar_root_mul_add_one hb0 hb1 hbm1 hb_nsq ⟨y, hy'⟩
            ⟨w, hq3⟩ hqu
          have hu_prod : u * (u + 1) = z * (z + 1) := by dsimp only [u]; ring
          rw [hu_prod, map_mul, hcz, hcz1] at hlem
          norm_num at hlem
      have hc1 : Nat.card {x : F // P1 x} ≤ 1 := card_caseI_le_one_of_nsq hb0 hb_nsq
      have hc4 : Nat.card {x : F // P4 x} ≤ 1 := card_caseIV_le_one_of_nsq hb0 hb_nsq
      omega
    · push Not at h14
      have hc1 : Nat.card {x : F // P1 x} = 0 := @Nat.card_of_isEmpty _ h14.1
      have hc4 : Nat.card {x : F // P4 x} = 0 := @Nat.card_of_isEmpty _ h14.2
      have hc2 : Nat.card {x : F // P2 x} ≤ 1 := card_caseII_le_one_of_nsq (b := b)
      have hc3 : Nat.card {x : F // P3 x} ≤ 1 := card_caseIII_le_one_of_nsq (b := b)
      omega

/-- Every entry ${}_{-1}\delta_F(1, b)$ of $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$
($1 \le n$) is at most `2`. -/
theorem cDiffEntry_quinaryHalf_le_two {n : ℕ} (hn : 1 ≤ n) (hq : Nat.card F = 5 ^ n) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) 1 b ≤ 2 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [cDiffEntry_quinaryHalf_zero hn hq]
    decide
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [cDiffEntry_quinaryHalf_one hn hq]
    split_ifs <;> decide
  rcases eq_or_ne b (-1) with rfl | hbm1
  · rw [cDiffEntry_quinaryHalf_neg_one hn hq]
    split_ifs <;> decide
  exact cDiffEntry_quinaryHalf_ne_zero_pm_one_le_two hn hq hb0 hb1 hbm1

/-- **Theorem 8** (`p=5theorem`): for $2 \le n$, the power function $F(x) = x^{(5^n - 3)/2}$ over
$\mathbb{F}_{5^n}$ has $(-1)$-differential uniformity ${}_{-1}\Delta_F = 2$. -/
theorem cDiffUniformity_quinaryHalf {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 5 ^ n) :
    cDiffUniformity (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) = 2 := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  refine cDiffUniformity_pow_eq_of_zero_le _ (-1) 2
    (fun b ↦ ?_) (cDiffEntry_quinaryHalf_le_two hn1 hq) ?_
  · rw [cDiffEntry_pow_zero_eq_one_of_bijective (quinaryHalf_bijective hn1 hq)
      (by intro h; exact two_ne_zero_charFive (F := F) (by linear_combination -h)) b]
    decide
  · by_cases heven : Even n
    · refine ⟨1, ?_⟩
      rw [cDiffEntry_quinaryHalf_one hn1 hq, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
    · classical
      have : Fintype F := Fintype.ofFinite F
      have hcard : Fintype.card F = 5 ^ n := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
      have h5 := five_eq_zero_charFive (F := F)
      have h5n : 125 ≤ 5 ^ n := by
        have hn3 : 3 ≤ n := by
          rcases Nat.eq_or_lt_of_le hn with rfl | hgt
          · exact absurd (by decide : Even 2) heven
          · exact hgt
        calc
          125 = 5 ^ 3 := by norm_num
          _ ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hn3
      have hsum_s11 :
          (4 : ℤ) * ((chiPairSet F 1 1).card : ℤ) = (5 : ℤ) ^ n - 5 := by
        have hfilter :
            (4 : ℤ) * ((chiPairSet F 1 1).card : ℤ) =
              ∑ x ∈ (Finset.univ.erase (0 : F)).erase (-1),
                (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1) := by
          have h1 :
              ∑ x ∈ chiPairSet F 1 1, (4 : ℤ) =
                ∑ x ∈ (Finset.univ.erase (0 : F)).erase (-1),
                  (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1) := by
            rw [← Finset.sum_subset (s₁ := chiPairSet F 1 1)
              (s₂ := (Finset.univ.erase (0 : F)).erase (-1))]
            · refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨_, _, hcx, hcx1⟩ := (mem_chiPairSet F).mp hx
              rw [hcx, hcx1]
              norm_num
            · intro x hx
              obtain ⟨hx0, hxm1, _, _⟩ := (mem_chiPairSet F).mp hx
              exact Finset.mem_erase.mpr ⟨hxm1, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
            · intro x hx hx_not
              have hx_ne : x ≠ 0 ∧ x ≠ -1 := by
                have h1 := Finset.mem_erase.mp hx
                have h2' := Finset.mem_erase.mp h1.2
                exact ⟨h2'.1, h1.1⟩
              have hx1_ne : x + 1 ≠ 0 := fun h ↦ hx_ne.2 (eq_neg_of_add_eq_zero_left h)
              rw [mem_chiPairSet] at hx_not
              rcases quadraticChar_dichotomy (F := F) hx_ne.1 with hcx | hcx <;>
                rcases quadraticChar_dichotomy (F := F) hx1_ne with hcx1 | hcx1
              · exact absurd ⟨hx_ne.1, hx_ne.2, hcx, hcx1⟩ hx_not
              · rw [hcx1]; ring
              · rw [hcx]; ring
              · rw [hcx]; ring
          simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h1
        rw [hfilter]
        have hm1_ne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        have hfull :
            ∑ x : F, (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1) =
              (∑ x ∈ (Finset.univ.erase (0 : F)).erase (-1),
                (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1)) + 4 := by
          let f : F → ℤ := fun x ↦ (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1)
          change ∑ x : F, f x = (∑ x ∈ (Finset.univ.erase (0 : F)).erase (-1), f x) + 4
          have h0 : ∑ x : F, f x =
              f 0 + ∑ x ∈ Finset.univ.erase (0 : F), f x :=
            (Finset.add_sum_erase _ f (Finset.mem_univ (0 : F))).symm
          have hm1 : ∑ x ∈ Finset.univ.erase (0 : F), f x =
              f (-1) + ∑ x ∈ (Finset.univ.erase (0 : F)).erase (-1), f x :=
            (Finset.add_sum_erase _ f
              (Finset.mem_erase.mpr ⟨hm1_ne0, Finset.mem_univ (-1 : F)⟩)).symm
          have hf0 : f 0 = 2 := by
            simp only [f, quadraticChar_zero, zero_add, MulChar.map_one]
            norm_num
          have hfm1 : f (-1) = 2 := by
            simp only [f, quadraticChar_neg_one_charFive (F := F), neg_add_cancel,
              quadraticChar_zero]
            norm_num
          rw [h0, hm1, hf0, hfm1]
          ring
        have hexp :
            ∑ x : F, (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1) =
              (∑ x : F, quadraticChar F (1 * x ^ 2 + 1 * x + 0)) +
                (∑ x : F, quadraticChar F x) +
                (∑ x : F, quadraticChar F (x + 1)) +
                (Fintype.card F : ℤ) := by
          have hterm : ∀ x : F,
              (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1) =
                quadraticChar F (1 * x ^ 2 + 1 * x + 0) +
                  quadraticChar F x + quadraticChar F (x + 1) + 1 := by
            intro x
            have hsq : 1 * x ^ 2 + 1 * x + 0 = x * (x + 1) := by ring
            rw [hsq, map_mul]
            ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
        have hshift :
            ∑ x : F, quadraticChar F (x + 1) = ∑ x : F, quadraticChar F x :=
          Equiv.sum_comp (Equiv.addRight (1 : F)) (quadraticChar F)
        rw [sum_quadraticChar_quadratic (ringChar_ne_two_charFive (F := F)) one_ne_zero 1 0,
          ite_eq_right_iff.mpr (by norm_num [one_ne_zero]), MulChar.map_one,
          quadraticChar_sum_zero (ringChar_ne_two_charFive (F := F)),
          hshift, quadraticChar_sum_zero (ringChar_ne_two_charFive (F := F)), hcard] at hexp
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hexp
        norm_num at hexp
        change ∑ x : F, (quadraticChar F x + 1) * (quadraticChar F (x + 1) + 1) =
          -1 + (5 : ℤ) ^ n at hexp
        have h5n_int : (125 : ℤ) ≤ (5 : ℤ) ^ n := by exact_mod_cast h5n
        linarith
      have hcard_gt : ({1, 2, -2} : Finset F).card < (chiPairSet F 1 1).card := by
        have hle3 : ({1, 2, -2} : Finset F).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        have h5n_int : (125 : ℤ) ≤ (5 : ℤ) ^ n := by exact_mod_cast h5n
        have hcard_s11 : 30 ≤ (chiPairSet F 1 1).card := by linarith
        omega
      obtain ⟨x, hx_s11, hx_not3⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_gt
      obtain ⟨hx0, hxm1, hcx, hcx1⟩ := (mem_chiPairSet F).mp hx_s11
      have hx1_ne : x + 1 ≠ 0 := fun h ↦ hxm1 (eq_neg_of_add_eq_zero_left h)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not3
      obtain ⟨hx_ne1, hx_ne2, hx_nem2⟩ := hx_not3
      obtain ⟨b, hb_def⟩ : ∃ b : F, b = (x + 1)⁻¹ + x⁻¹ := ⟨_, rfl⟩
      have h2x1_ne : 2 * x + 1 ≠ 0 := by
        intro h0
        apply hx_ne2
        linear_combination 3 * h0 - (x + 1) * h5
      have hb0 : b ≠ 0 := by
        have heq : b = (2 * x + 1) / (x * (x + 1)) := by
          rw [hb_def]
          field_simp [hx0, hx1_ne]
          ring
        rw [heq]
        exact div_ne_zero h2x1_ne (mul_ne_zero hx0 hx1_ne)
      have hfx : (x + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x ^ ((5 ^ n - 3) / 2) = b := by
        rw [neg_one_mul, sub_neg_eq_add, quinaryHalf_pow_eq_quadraticChar_mul_inv hn1 hq (x + 1),
          quinaryHalf_pow_eq_quadraticChar_mul_inv hn1 hq x, hcx1, hcx, hb_def]
        simp
      have hb_mul : b * (x * (x + 1)) = 2 * x + 1 := by
        rw [hb_def]
        field_simp [hx0, hx1_ne]
        ring
      have hbinv : b⁻¹ = x * (x + 1) / (2 * x + 1) := by
        rw [eq_div_iff h2x1_ne, inv_mul_eq_iff_eq_mul₀ hb0]
        linear_combination -hb_mul
      have hqx : x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = 0 := by
        calc
          x ^ 2 + (1 - 2 * b⁻¹) * x - b⁻¹ = x ^ 2 + x - b⁻¹ * (2 * x + 1) := by ring
          _ = x ^ 2 + x - (x * (x + 1) / (2 * x + 1)) * (2 * x + 1) := by rw [hbinv]
          _ = x ^ 2 + x - x * (x + 1) := by rw [div_mul_cancel₀ _ h2x1_ne]
          _ = 0 := by ring
      obtain ⟨x', hx'_def⟩ : ∃ x' : F, x' = -(1 - 2 * b⁻¹) - x := ⟨_, rfl⟩
      have hqx' : x' ^ 2 + (1 - 2 * b⁻¹) * x' - b⁻¹ = 0 := by
        rw [hx'_def]
        linear_combination hqx
      have hxx' : x' ≠ x := by
        intro heq
        have h1 : 2 * x + 1 = 2 * b⁻¹ := by
          rw [hx'_def] at heq
          linear_combination -heq
        have hnum : (2 * x + 1) ^ 2 = 2 * (x * (x + 1)) := by
          calc
            (2 * x + 1) ^ 2 = (2 * x + 1) * (2 * x + 1) := sq _
            _ = (2 * b⁻¹) * (2 * x + 1) := by rw [h1]
            _ = 2 * (b⁻¹ * (2 * x + 1)) := by ring
            _ = 2 * ((x * (x + 1) / (2 * x + 1)) * (2 * x + 1)) := by rw [hbinv]
            _ = 2 * (x * (x + 1)) := by rw [div_mul_cancel₀ _ h2x1_ne]
        have hfac : 2 * (x - 1) * (x + 2) = 0 := by
          linear_combination hnum - h5
        rcases mul_eq_zero.mp hfac with h2x | hxm2
        · exact hx_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp h2x).resolve_left
            (two_ne_zero_charFive (F := F))))
        · exact hx_nem2 (eq_neg_of_add_eq_zero_left hxm2)
      have hprod_xx' : x * x' = -b⁻¹ := by
        rw [hx'_def]
        linear_combination -hqx
      have hprod_x1x'1 : (x + 1) * (x' + 1) = b⁻¹ := by
        rw [hx'_def]
        linear_combination -hqx
      have hx'0 : x' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod_xx'
        exact inv_ne_zero hb0 (by linear_combination hprod_xx')
      have hx'1_ne : x' + 1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod_x1x'1
        exact inv_ne_zero hb0 hprod_x1x'1.symm
      have hchar_pair : quadraticChar F x' * quadraticChar F (x' + 1) = 1 := by
        have htot : (x * (x + 1)) * (x' * (x' + 1)) = -(b⁻¹ ^ 2) := by
          calc
            (x * (x + 1)) * (x' * (x' + 1)) = (x * x') * ((x + 1) * (x' + 1)) := by ring
            _ = (-b⁻¹) * b⁻¹ := by rw [hprod_xx', hprod_x1x'1]
            _ = -(b⁻¹ ^ 2) := by ring
        have hm := congrArg (quadraticChar F) htot
        rw [map_mul, map_mul, map_mul, hcx, hcx1, one_mul, one_mul,
          show -(b⁻¹ ^ 2) = (-1) * (b⁻¹ ^ 2) by ring, map_mul,
          quadraticChar_sq_one' (inv_ne_zero hb0), quadraticChar_neg_one_charFive] at hm
        exact hm
      refine ⟨b, le_antisymm (cDiffEntry_quinaryHalf_le_two hn1 hq b) ?_⟩
      rcases quadraticChar_dichotomy (F := F) hx'0 with hcx' | hcx'
      · have hcx'1 : quadraticChar F (x' + 1) = 1 := by
          rw [hcx', one_mul] at hchar_pair
          exact hchar_pair
        have hfx' : (x' + 1) ^ ((5 ^ n - 3) / 2) - (-1) * x' ^ ((5 ^ n - 3) / 2) = b := by
          have hx'm1 : x' ≠ -1 := fun h ↦ hx'1_ne (by linear_combination h)
          exact (quinaryHalf_sharp_eq_iff hn1 hq hx'0 hx'm1 hb0).mpr
            (Or.inl ⟨hcx', hcx'1, hqx'⟩)
        rw [cDiffEntry_eq_card_filter]
        have hsub2 : ({x, x'} : Finset F) ⊆ Finset.univ.filter fun u : F ↦
            (u + 1) ^ ((5 ^ n - 3) / 2) - (-1) * u ^ ((5 ^ n - 3) / 2) = b := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hu with rfl | rfl <;> assumption
        calc
          2 = ({x, x'} : Finset F).card := (Finset.card_pair hxx'.symm).symm
          _ ≤ _ := Finset.card_le_card hsub2
      · have hcx'1 : quadraticChar F (x' + 1) = -1 := by
          rw [hcx'] at hchar_pair
          omega
        obtain ⟨y, hy_def⟩ : ∃ y : F, y = -(x' + 1) := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by rw [hy_def]; exact neg_ne_zero.mpr hx'1_ne
        have hym1 : y ≠ -1 := by
          intro h
          exact hx'0 (by rw [hy_def] at h; linear_combination -h)
        have hcy : quadraticChar F y = -1 := by
          rw [hy_def, show -(x' + 1) = (-1) * (x' + 1) by ring, map_mul,
            quadraticChar_neg_one_charFive, one_mul, hcx'1]
        have hcy1 : quadraticChar F (y + 1) = -1 := by
          have hy1_eq : y + 1 = (-1) * x' := by rw [hy_def]; ring
          rw [hy1_eq, map_mul, quadraticChar_neg_one_charFive, one_mul, hcx']
        have hqy : y ^ 2 + (1 + 2 * b⁻¹) * y + b⁻¹ = 0 := by
          rw [hy_def]
          linear_combination hqx'
        have hfy : (y + 1) ^ ((5 ^ n - 3) / 2) - (-1) * y ^ ((5 ^ n - 3) / 2) = b :=
          (quinaryHalf_sharp_eq_iff hn1 hq hy0 hym1 hb0).mpr
            (Or.inr (Or.inr (Or.inr ⟨hcy, hcy1, hqy⟩)))
        have hxy : y ≠ x := by
          intro heq
          rw [heq, hcx] at hcy
          norm_num at hcy
        rw [cDiffEntry_eq_card_filter]
        have hsub2 : ({x, y} : Finset F) ⊆ Finset.univ.filter fun u : F ↦
            (u + 1) ^ ((5 ^ n - 3) / 2) - (-1) * u ^ ((5 ^ n - 3) / 2) = b := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hu with rfl | rfl <;> assumption
        calc
          2 = ({x, y} : Finset F).card := (Finset.card_pair hxy.symm).symm
          _ ≤ _ := Finset.card_le_card hsub2

/-- **Theorem 8** (`p=5theorem`, predicate form): for $2 \le n$, the power function
$F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$ is almost perfect $(-1)$-nonlinear (`IsAPcN`). -/
theorem isAPcN_quinaryHalf {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 5 ^ n) :
    IsAPcN (fun x : F ↦ x ^ ((5 ^ n - 3) / 2)) (-1) :=
  (isAPcN_iff _ _).mpr (cDiffUniformity_quinaryHalf hn hq)

end Theorem8

end Papers.arxiv_2201_06172

end
