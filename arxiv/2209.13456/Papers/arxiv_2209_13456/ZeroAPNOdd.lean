module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjiang Qu, Kangquan Li, "More infinite
   classes of APN-like Power Functions", arXiv:2209.13456 (v1),
   https://arxiv.org/abs/2209.13456. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13456.Defs

import PaperLib.Algebra.CharP.Two
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Three Infinite Classes of $0$-APN Power Functions over $\mathbb{F}_{2^{2m + 1}}$

This module formalizes Theorem 3.2 (`More_APN-like_Power_Functions.tex:745-836`) of Longjiang Qu
and Kangquan Li, *"More infinite classes of APN-like Power Functions"* (`arXiv:2209.13456v1`),
proving that three explicit infinite families of power functions $F(x) = x^d$ over
$\mathbb{F}_{2^{2m + 1}}$ are $0$-APN (`IsZeroAPN`):

1. **Class 3.2(1)** (`add_one_pow_add_pow_add_one_ne_zero_odd_class1`,
   `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd`):
   $m \not\equiv 1 \pmod 3$ and $d = 2^{2m} - 2^m - 1$.
2. **Class 3.2(2)** (`add_one_pow_add_pow_add_one_ne_zero_odd_class2`,
   `isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd`):
   $m \ge 2$ (ensuring $d > 0$) and $d = 2^{2m - 1} - 2^{m - 1} - 1$.
3. **Class 3.2(3)** (`add_one_pow_add_pow_add_one_ne_zero_odd_class3`,
   `isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd`):
   $m \ge 2$ (ensuring $d > 0$) and $d = 2^{2m - 1} - 2^m - 1$.
4. **Combined Theorem 3.2**
   (`add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul_add_one`,
   `isZeroAPN_pow_of_card_eq_two_pow_two_mul_add_one`), $m = 1$ counterexamples over
   `GaloisField 2 3` (`not_isZeroAPN_galoisField_two_three_odd_class2`,
   `not_isZeroAPN_galoisField_two_three_odd_class3`), and concrete `GaloisField 2 7` non-vacuity
   instantiations ($d = 55, 27, 23$).

## Main declarations

* `add_one_pow_add_pow_add_one_ne_zero_odd_class1`
* `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd`
* `add_one_pow_add_pow_add_one_ne_zero_odd_class2`
* `isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd`
* `add_one_pow_add_pow_add_one_ne_zero_odd_class3`
* `isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd`
* `add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul_add_one`
* `isZeroAPN_pow_of_card_eq_two_pow_two_mul_add_one`
* `not_isZeroAPN_galoisField_two_three_odd_class2`
* `not_isZeroAPN_galoisField_two_three_odd_class3`
* `isZeroAPN_galoisField_two_seven_pow_55`
* `isZeroAPN_galoisField_two_seven_pow_27`
* `isZeroAPN_galoisField_two_seven_pow_23`

## Source correspondence

* Paper: Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*,
  `arXiv:2209.13456v1` (`More_APN-like_Power_Functions.tex`).
* Theorem 3.2 (`More_APN-like_Power_Functions.tex:745-836`):
  * Class 1 (line 749): `add_one_pow_add_pow_add_one_ne_zero_odd_class1`,
    `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd`.
  * Class 2 (line 750): `add_one_pow_add_pow_add_one_ne_zero_odd_class2`,
    `isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd`.
  * Class 3 (line 751): `add_one_pow_add_pow_add_one_ne_zero_odd_class3`,
    `isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd`.
  * Combined statement: `add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul_add_one`,
    `isZeroAPN_pow_of_card_eq_two_pow_two_mul_add_one`.

## Formalization Notes

* In Theorem 3.2(1) (`More_APN-like_Power_Functions.tex:749`), at $m = 0$ ($n = 1$,
  $\mathbb{F}_2$), the integer expression $2^{2m} - 2^m - 1 = -1$ truncates in $\mathbb{N}$ to $0$,
  and every function on $\mathbb{F}_2$ is vacuously $0$-APN, so no extra $m > 0$ guard is needed.
* In Theorems 3.2(2) and 3.2(3) (`More_APN-like_Power_Functions.tex:750-751`), $m = 0$ makes
  $2m - 1 = -1 < 0$, and $m = 1$ ($n = 3$, $\mathbb{F}_8$) gives $d = 0$ in (2) and $d = -1$
  ($\mathbb{N}$-truncated to $0$) in (3), producing the constant map $x \mapsto x^0 = 1$ which is
  not $0$-APN over $\mathbb{F}_8$ (`not_isZeroAPN_galoisField_two_three_odd_class2`,
  `not_isZeroAPN_galoisField_two_three_odd_class3`). The formalized statements therefore include the
  sharp guard $2 \le m$, ensuring $d > 0$ without $\mathbb{N}$-subtraction underflow.
-/

public section

namespace Papers.arxiv_2209_13456

open FiniteField

section OddZeroAPN

variable {K : Type*} [Field K] [CharP K 2]

private lemma two_eq_zero_odd : (2 : K) = 0 := CharTwo.two_eq_zero

private lemma eq_of_sub_eq_mul_two_odd {a b r : K} (h : a - b = r * 2) : a = b := by
  rw [two_eq_zero_odd, mul_zero, sub_eq_zero] at h
  exact h

private lemma cube_add_one_eq_odd (x : K) : x ^ 3 + 1 = (x + 1) * (x ^ 2 + x + 1) :=
  eq_of_sub_eq_mul_two_odd (r := -(x ^ 2 + x)) (by ring)

private lemma eq_one_of_pow_eq_one_of_coprime_odd {M : Type*} [Monoid M] {u : M} {k n : ℕ}
    (hcop : Nat.Coprime k n) (uk : u ^ k = 1) (un : u ^ n = 1) : u = 1 :=
  orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one uk) (orderOf_dvd_of_pow_eq_one un)

private lemma add_one_ne_zero_of_ne_one_odd {x : K} (hx1 : x ≠ 1) : x + 1 ≠ 0 :=
  fun h ↦ hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h)

omit [CharP K 2] in
private lemma eq_zero_of_pow_eq_zero_odd {n : ℕ} {a : K} (h : a ^ n = 0) : a = 0 :=
  Classical.byContradiction fun ha ↦ pow_ne_zero n ha h

omit [CharP K 2] in
private lemma pow_two_pow_sub_one_eq_one_odd [Fintype K] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) {z : K} (hz : z ≠ 0) :
    z ^ (2 ^ n - 1) = 1 := by
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one z hz

omit [CharP K 2] in
private lemma pow_two_pow_eq_self_odd [Fintype K] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) (z : K) :
    z ^ 2 ^ n = z := by
  rw [← hcard]
  exact FiniteField.pow_card z

private lemma clear_denom_of_pow_add_eq_odd [Fintype K] {N d k r : ℕ}
    (hcard : Fintype.card K = 2 ^ N) (hexp : k * d + r = 2 ^ N - 1)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hk : (x + 1) ^ (k * d) + x ^ (k * d) + 1 = 0) :
    x ^ r + (x + 1) ^ r + (x + 1) ^ r * x ^ r = 0 := by
  have hx10 : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one_odd hx1
  have hmul := congrArg (fun z : K ↦ z * ((x + 1) ^ r * x ^ r)) hk
  have h1 : (x + 1) ^ (k * d) * ((x + 1) ^ r * x ^ r) = x ^ r := by
    rw [← mul_assoc, ← pow_add, hexp, pow_two_pow_sub_one_eq_one_odd hcard hx10, one_mul]
  have h2 : x ^ (k * d) * ((x + 1) ^ r * x ^ r) = (x + 1) ^ r := by
    rw [mul_left_comm, ← pow_add, hexp, pow_two_pow_sub_one_eq_one_odd hcard hx0, mul_one]
  rw [add_mul, add_mul, one_mul, zero_mul, h1, h2] at hmul
  exact hmul

private lemma sq_add_pow_eq_zero_odd {d : ℕ} {x : K}
    (heq : (x + 1) ^ d + x ^ d + 1 = 0) :
    (x + 1) ^ (2 * d) + x ^ (2 * d) + 1 = 0 := by
  have hsq : ((x + 1) ^ d + x ^ d + 1) ^ 2 = 0 := by rw [heq, zero_pow (by decide)]
  have hexp : ((x + 1) ^ d + x ^ d + 1) ^ 2 = (x + 1) ^ (2 * d) + x ^ (2 * d) + 1 := by
    rw [mul_comm 2 d, pow_mul, pow_mul]
    exact eq_of_sub_eq_mul_two_odd (r := (x + 1) ^ d * x ^ d + (x + 1) ^ d + x ^ d) (by ring)
  rwa [hexp] at hsq

private lemma pow_four_add_pow_eq_zero_odd {d : ℕ} {x : K}
    (heq : (x + 1) ^ d + x ^ d + 1 = 0) :
    (x + 1) ^ (4 * d) + x ^ (4 * d) + 1 = 0 := by
  have h2 := sq_add_pow_eq_zero_odd heq
  have h4 := sq_add_pow_eq_zero_odd h2
  rwa [← mul_assoc] at h4

private lemma two_pow_two_mul_mod_three_odd : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1
  | 0 => rfl
  | k + 1 => by
    have ih := two_pow_two_mul_mod_three_odd k
    have hstep : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
      rfl
    omega

private lemma two_pow_two_mul_add_one_mod_three_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  have h := two_pow_two_mul_mod_three_odd k
  rw [pow_succ]
  omega

private lemma coprime_three_two_pow_two_mul_add_one_sub_one (m : ℕ) :
    Nat.Coprime 3 (2 ^ (2 * m + 1) - 1) := by
  have hmod := two_pow_two_mul_add_one_mod_three_odd m
  have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

private lemma two_pow_two_mul_add_one_mod_five :
    ∀ m : ℕ, 2 ^ (2 * m + 1) % 5 = 2 ∨ 2 ^ (2 * m + 1) % 5 = 3
  | 0 => Or.inl rfl
  | m + 1 => by
    have ih := two_pow_two_mul_add_one_mod_five m
    have hstep : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [this, pow_add, mul_comm]
      rfl
    omega

private lemma coprime_five_two_pow_two_mul_add_one_sub_one (m : ℕ) :
    Nat.Coprime 5 (2 ^ (2 * m + 1) - 1) := by
  have hmod := two_pow_two_mul_add_one_mod_five m
  have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  exact Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)

private lemma coprime_fifteen_two_pow_two_mul_add_one_sub_one (m : ℕ) :
    Nat.Coprime 15 (2 ^ (2 * m + 1) - 1) :=
  (coprime_three_two_pow_two_mul_add_one_sub_one m).mul_left
    (coprime_five_two_pow_two_mul_add_one_sub_one m)

private lemma two_pow_three_mul_mod_seven_odd : ∀ q : ℕ, 2 ^ (3 * q) % 7 = 1
  | 0 => rfl
  | q + 1 => by
    have ih := two_pow_three_mul_mod_seven_odd q
    have hstep : 2 ^ (3 * (q + 1)) = 8 * 2 ^ (3 * q) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
      rfl
    omega

private lemma coprime_seven_two_pow_sub_one_of_not_three_dvd_odd {n : ℕ} (hn : ¬ 3 ∣ n) :
    Nat.Coprime 7 (2 ^ n - 1) := by
  have hprime7 : Nat.Prime 7 := by decide
  refine hprime7.coprime_iff_not_dvd.mpr ?_
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hq := two_pow_three_mul_mod_seven_odd (n / 3)
  have hpow : 2 ^ n = 2 ^ (3 * (n / 3)) * 2 ^ (n % 3) := by rw [← pow_add, hdiv]
  rcases hmod3 with h1 | h2
  · rw [h1] at hpow
    omega
  · rw [h2] at hpow
    omega

/-! ### Resultant Cofactor Identities in Characteristic $2$ -/

private lemma resultant_cofactor_odd_class1 (x y : K) :
    let F1 := x ^ 2 * y ^ 2 + x * y ^ 2 + x ^ 2 * y + x * y + y + x + 1
    let F2 := y ^ 2 * x ^ 4 + y * x ^ 4 + y ^ 2 * x ^ 2 + y * x ^ 2 + x ^ 2 + y + 1
    let A := (x ^ 7 + x ^ 5 + x ^ 2 + x + 1) + (x ^ 6 + x ^ 5 + x ^ 3 + x ^ 2) * y
    let B := (x ^ 5 + x ^ 4 + x ^ 2 + x + 1) + (x ^ 4 + x) * y
    A * F1 + B * F2 = x * (x ^ 7 + 1) := by
  dsimp only
  exact eq_of_sub_eq_mul_two_odd (r :=
      1 + y + x + x * y * 2 + x * y ^ 2 + x ^ 2 * 2 + x ^ 2 * y * 3 + x ^ 2 * y ^ 2 * 2 +
      x ^ 3 + x ^ 3 * y * 3 + x ^ 3 * y ^ 2 * 3 + x ^ 3 * y ^ 3 + x ^ 4 + x ^ 4 * y * 3 +
      x ^ 4 * y ^ 2 * 3 + x ^ 4 * y ^ 3 + x ^ 5 + x ^ 5 * y * 2 + x ^ 5 * y ^ 2 * 2 +
      x ^ 5 * y ^ 3 + x ^ 6 + x ^ 6 * y * 3 + x ^ 6 * y ^ 2 * 3 + x ^ 6 * y ^ 3 + x ^ 7 +
      x ^ 7 * y * 2 + x ^ 7 * y ^ 2 * 2 + x ^ 7 * y ^ 3 + x ^ 8 * y + x ^ 8 * y ^ 2 * 2 +
      x ^ 8 * y ^ 3 + x ^ 9 * y + x ^ 9 * y ^ 2)
    (by ring)

private def oddClass2R1 (x y : K) : K :=
  (1 + x * 2 + x ^ 2 * 3 + x ^ 3 * 3 + x ^ 4 * 3 + x ^ 5 * 3 + x ^ 6 * 3 + x ^ 7 * 3 +
      x ^ 8 * 4 + x ^ 9 * 5 + x ^ 10 * 4 + x ^ 11 * 3 + x ^ 12 * 3 + x ^ 13 * 4 + x ^ 14 * 5 +
      x ^ 15 * 4 + x ^ 16 * 3 + x ^ 18) +
    (2 + x * 2 + x ^ 2 * 5 + x ^ 3 * 7 + x ^ 4 * 8 + x ^ 5 * 9 + x ^ 6 * 9 + x ^ 7 * 10 +
      x ^ 8 * 10 + x ^ 9 * 11 + x ^ 10 * 9 + x ^ 11 * 10 + x ^ 12 * 11 + x ^ 13 * 11 +
      x ^ 14 * 13 + x ^ 15 * 10 + x ^ 16 * 10 + x ^ 17 * 5 + x ^ 18 * 7 + x ^ 19 * 2 +
      x ^ 20 * 2) * y +
    (2 + x * 2 + x ^ 2 * 5 + x ^ 3 * 7 + x ^ 4 * 6 + x ^ 5 * 10 + x ^ 6 * 11 + x ^ 7 * 12 +
      x ^ 8 * 10 + x ^ 9 * 11 + x ^ 10 * 11 + x ^ 11 * 13 + x ^ 12 * 12 + x ^ 13 * 11 +
      x ^ 14 * 13 + x ^ 15 * 11 + x ^ 16 * 14 + x ^ 17 * 10 + x ^ 18 * 12 + x ^ 19 * 3 +
      x ^ 20 * 2) * y ^ 2 +
    (1 + x * 2 + x ^ 2 * 5 + x ^ 3 * 7 + x ^ 4 * 8 + x ^ 5 * 12 + x ^ 6 * 11 + x ^ 7 * 10 +
      x ^ 8 * 10 + x ^ 9 * 14 + x ^ 10 * 14 + x ^ 11 * 13 + x ^ 12 * 10 + x ^ 13 * 9 +
      x ^ 14 * 12 + x ^ 15 * 12 + x ^ 16 * 14 + x ^ 17 * 10 + x ^ 18 * 11 + x ^ 19 * 4 +
      x ^ 20 * 5 + x ^ 21 * 2 + x ^ 22) * y ^ 3

private def oddClass2R2 (x y : K) : K :=
  (x ^ 2 * 2 + x ^ 3 * 3 + x ^ 4 * 7 + x ^ 5 * 11 + x ^ 6 * 10 + x ^ 7 * 11 + x ^ 8 * 11 +
      x ^ 9 * 12 + x ^ 10 * 11 + x ^ 11 * 13 + x ^ 12 * 11 + x ^ 13 * 11 + x ^ 14 * 12 +
      x ^ 15 * 11 + x ^ 16 * 13 + x ^ 17 * 11 + x ^ 18 * 12 + x ^ 19 * 5 + x ^ 20 * 7 +
      x ^ 21 * 2 + x ^ 22 * 2) * y ^ 4 +
    (x ^ 2 * 2 + x ^ 3 * 2 + x ^ 4 * 5 + x ^ 5 * 8 + x ^ 6 * 9 + x ^ 7 * 12 + x ^ 8 * 10 +
      x ^ 9 * 8 + x ^ 10 * 8 + x ^ 11 * 12 + x ^ 12 * 11 + x ^ 13 * 11 + x ^ 14 * 11 +
      x ^ 15 * 10 + x ^ 16 * 11 + x ^ 17 * 9 + x ^ 18 * 11 + x ^ 19 * 5 + x ^ 20 * 8 +
      x ^ 21 * 2 + x ^ 22 * 2) * y ^ 5 +
    (x ^ 2 + x ^ 3 * 2 + x ^ 4 * 4 + x ^ 5 * 7 + x ^ 6 * 7 + x ^ 7 * 10 + x ^ 8 * 9 +
      x ^ 9 * 9 + x ^ 10 * 9 + x ^ 11 * 10 + x ^ 12 * 9 + x ^ 13 * 9 + x ^ 14 * 10 +
      x ^ 15 * 9 + x ^ 16 * 9 + x ^ 17 * 7 + x ^ 18 * 7 + x ^ 19 * 4 + x ^ 20 * 6 +
      x ^ 21 * 2 + x ^ 22) * y ^ 6 +
    (x ^ 5 + x ^ 6 * 2 + x ^ 7 * 4 + x ^ 8 * 4 + x ^ 9 * 4 + x ^ 10 * 4 + x ^ 11 * 4 +
      x ^ 12 * 3 + x ^ 13 * 3 + x ^ 14 * 4 + x ^ 15 * 4 + x ^ 16 * 4 + x ^ 17 * 4 +
      x ^ 18 * 4 + x ^ 19 * 2 + x ^ 20) * y ^ 7

private lemma resultant_cofactor_odd_class2 (x y : K) :
    let F1 := x ^ 3 * y + (y + 1) * (x + 1) ^ 3 + (y ^ 2 + y) * (x ^ 2 + x) ^ 3
    let F2 := y ^ 3 * x ^ 2 + (x ^ 2 + 1) * (y + 1) ^ 3 + (x ^ 4 + x ^ 2) * (y ^ 2 + y) ^ 3
    let A1 := (x ^ 14 + x ^ 13 + x ^ 12 + x ^ 11 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 +
        x + 1) +
      (x ^ 13 + x ^ 12 + x ^ 10 + x ^ 6 + x ^ 5 + x ^ 2) * y +
      (x ^ 16 + x ^ 15 + x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x + 1) * y ^ 2
    let A2 := (x ^ 14 + x ^ 13 + x ^ 11 + x ^ 10 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x ^ 2) *
        y ^ 3 +
      (x ^ 16 + x ^ 15 + x ^ 12 + x ^ 5) * y ^ 4 +
      (x ^ 14 + x ^ 13 + x ^ 12 + x ^ 11 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 +
        x ^ 2) * y ^ 5
    let B := (x ^ 18 + x ^ 16 + x ^ 14 + x ^ 13 + x ^ 12 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 4 + x ^ 3 +
        1) +
      (x ^ 16 + x ^ 10 + x ^ 9 + x ^ 3) * y
    (A1 + A2) * F1 + B * F2 = x ^ 2 * (x ^ 15 + 1) * (x ^ 3 + 1) := by
  dsimp only
  refine eq_of_sub_eq_mul_two_odd (r := oddClass2R1 x y + oddClass2R2 x y) ?_
  unfold oddClass2R1 oddClass2R2
  ring

private def oddClass3G1 (x y : K) : K :=
  (x ^ 3 + x ^ 2 + x + 1) + (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) * y ^ 4 +
    (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3) * y ^ 8

private def oddClass3G2 (x y : K) : K :=
  (x ^ 2 + 1) + (x ^ 2 + 1) * y + (x ^ 2 + 1) * y ^ 2 + (x ^ 4 + x ^ 2 + 1) * y ^ 3 +
    (x ^ 4 + x ^ 2) * y ^ 4 + (x ^ 4 + x ^ 2) * y ^ 5 + (x ^ 4 + x ^ 2) * y ^ 6

private def oddClass3A (x y : K) : K :=
  (x ^ 14 - x ^ 13 - x ^ 12 + x ^ 11 - x ^ 10 - x ^ 9 - x ^ 8 - x ^ 6 + x ^ 5 - x ^ 3 - x - 1) +
    (-x ^ 15 - x ^ 12 - x ^ 10 - x ^ 9 - x ^ 8 - x ^ 6 + x ^ 5 - x ^ 3 - x ^ 2 - x) * y +
    (x ^ 16 - x ^ 15 - x ^ 14 - x ^ 13 + x ^ 11 - x ^ 10 - x ^ 9 + x ^ 7 - x ^ 5 - x ^ 4 -
      1) * y ^ 2 +
    (-x ^ 14 - x ^ 13 - x ^ 12 + x ^ 11 - x ^ 10 - x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 -
      x ^ 3 - x ^ 2) * y ^ 3 +
    (-x ^ 16 + x ^ 10 - x ^ 9 + x ^ 8 - x ^ 6 - x ^ 3) * y ^ 4 +
    (-x ^ 4 - x ^ 2) * y ^ 5

private def oddClass3B (x y : K) : K :=
  (x ^ 16 + x ^ 13 + x ^ 11 + x ^ 9 + x ^ 8 + x ^ 3 + x ^ 2 + 1) +
    (x ^ 15 + x ^ 12 + x ^ 9 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x - 1) * y +
    (x ^ 17 + x ^ 16 + x ^ 15 + x ^ 11 + x ^ 9 + x ^ 6 - x ^ 5 + 1) * y ^ 2 +
    (x ^ 18 - x ^ 17 - x ^ 16 + x ^ 14 + x ^ 13 - x ^ 11 - x ^ 9 + x ^ 6 + x ^ 2 + x -
      1) * y ^ 3 +
    (-x ^ 18 + x ^ 16 + x ^ 14 + x ^ 13 + x ^ 8 + x ^ 7 + x ^ 5 + x ^ 3) * y ^ 4 +
    (-x ^ 18 + x ^ 17 - x ^ 16 + x ^ 12 + x ^ 10 + x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 +
      x ^ 3) * y ^ 5 +
    (x ^ 18 - x ^ 17 - x ^ 12 + x ^ 9 + x ^ 8 - x ^ 7 + x ^ 6 + x ^ 3) * y ^ 6 +
    (x ^ 6 + x ^ 5 + x ^ 4 - x ^ 3) * y ^ 7

private def oddClass3R1 (x y : K) : K :=
  (-x ^ 12 - x ^ 10 - x ^ 9 - x ^ 6 - x ^ 4 - x ^ 3 - x) +
    (-x ^ 12 - x ^ 10 + x ^ 7 + x ^ 5) * y +
    (x ^ 19 + x ^ 18 + x ^ 17 + x ^ 13 + x ^ 11 * 2 + x ^ 9 * 2 + x ^ 8 + x ^ 4 + x ^ 3 +
      x ^ 2) * y ^ 2 +
    (x ^ 20 + x ^ 18 + x ^ 17 + x ^ 15 + x ^ 13 + x ^ 11 - x ^ 10 - x ^ 7 - x ^ 5 + x ^ 4 +
      x ^ 3 + x ^ 2 + x) * y ^ 3 +
    (x ^ 20 + x ^ 17 + x ^ 16 + x ^ 15 * 2 + x ^ 13 - x ^ 12 + x ^ 11 + x ^ 8 + x ^ 7 + x ^ 5 -
      1) * y ^ 4 +
    (x ^ 19 - x ^ 18 + x ^ 17 + x ^ 15 + x ^ 13 - x ^ 12 + x ^ 10 + x ^ 8 + x ^ 7 + x ^ 6 +
      x ^ 5 - x ^ 2) * y ^ 5 +
    (x ^ 22 + x ^ 17 + x ^ 13 * 2 + x ^ 12 + x ^ 11 + x ^ 10 * 2 + x ^ 8 * 3 + x ^ 7 * 2 +
      x ^ 6 * 2 + x ^ 5 * 3 + x ^ 4 + x ^ 3 * 2 - 1) * y ^ 6

private def oddClass3R2 (x y : K) : K :=
  (-x ^ 18 + x ^ 17 - x ^ 15 - x ^ 14 - x ^ 13 - x ^ 12 - x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 * 2 +
      x ^ 3 - x ^ 2) * y ^ 7 +
    (-x ^ 22 + x ^ 17 - x ^ 13 + x ^ 11 + x ^ 10 * 3 + x ^ 8 * 3 + x ^ 5) * y ^ 8 +
    (-x ^ 21 - x ^ 20 - x ^ 19 - x ^ 15 - x ^ 14 - x ^ 13 * 2 + x ^ 10 * 2 + x ^ 9 + x ^ 8 -
      x ^ 4 - x ^ 2) * y ^ 9 +
    (-x ^ 20 - x ^ 19 - x ^ 18 + x ^ 12 * 2 + x ^ 11 + x ^ 10 * 2 + x ^ 9 + x ^ 8 + x ^ 7 * 2 +
      x ^ 6 + x ^ 5 - x ^ 3) * y ^ 10 +
    (-x ^ 20 - x ^ 19 - x ^ 18 * 2 - x ^ 17 - x ^ 16 - x ^ 15 - x ^ 13 - x ^ 11 -
      x ^ 9) * y ^ 11 +
    (-x ^ 21 - x ^ 19 + x ^ 13 + x ^ 10 - x ^ 9 + x ^ 8) * y ^ 12 +
    (-x ^ 7 - x ^ 5) * y ^ 13

private lemma oddClass3_expand (x y : K) :
    (x ^ 3 * y ^ 4 + (y ^ 4 + 1) * (x + 1) ^ 3 + (y ^ 8 + y ^ 4) * (x ^ 2 + x) ^ 3 =
      oddClass3G1 x y) ∧
    (y ^ 3 * x ^ 2 + (x ^ 2 + 1) * (y + 1) ^ 3 + (x ^ 4 + x ^ 2) * (y ^ 2 + y) ^ 3 =
      oddClass3G2 x y) ∧
    (x ^ 4 * (x ^ 3 + 1) ^ 4 * (x ^ 2 + x + 1) =
      x ^ 18 + x ^ 17 + x ^ 16 + x ^ 6 + x ^ 5 + x ^ 4) := by
  unfold oddClass3G1 oddClass3G2
  refine ⟨?_, ?_, ?_⟩
  · exact eq_of_sub_eq_mul_two_odd (r :=
        x + x * y ^ 4 + x ^ 2 + x ^ 2 * y ^ 4 + x ^ 3 * y ^ 4 + x ^ 4 * y ^ 4 + x ^ 4 * y ^ 8 +
        x ^ 5 * y ^ 4 + x ^ 5 * y ^ 8)
      (by ring)
  · exact eq_of_sub_eq_mul_two_odd (r :=
        y + y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2 + x ^ 2 * y ^ 3 + x ^ 2 * y ^ 4 + x ^ 2 * y ^ 5 +
        x ^ 4 * y ^ 4 + x ^ 4 * y ^ 5)
      (by ring)
  · exact eq_of_sub_eq_mul_two_odd (r :=
        x ^ 7 * 2 + x ^ 8 * 2 + x ^ 9 * 2 + x ^ 10 * 3 + x ^ 11 * 3 + x ^ 12 * 3 + x ^ 13 * 2 +
        x ^ 14 * 2 + x ^ 15 * 2)
      (by ring)

omit [CharP K 2] in
private lemma oddClass3_ring_identity (x y : K) :
    oddClass3A x y * oddClass3G1 x y + oddClass3B x y * oddClass3G2 x y =
      (x ^ 18 + x ^ 17 + x ^ 16 + x ^ 6 + x ^ 5 + x ^ 4) +
        (oddClass3R1 x y + oddClass3R2 x y) * 2 := by
  unfold oddClass3A oddClass3G1 oddClass3B oddClass3G2 oddClass3R1 oddClass3R2
  ring

private lemma resultant_cofactor_odd_class3_eq_zero {x y : K}
    (hG1 : x ^ 3 * y ^ 4 + (y ^ 4 + 1) * (x + 1) ^ 3 + (y ^ 8 + y ^ 4) * (x ^ 2 + x) ^ 3 = 0)
    (hG2 : y ^ 3 * x ^ 2 + (x ^ 2 + 1) * (y + 1) ^ 3 + (x ^ 4 + x ^ 2) * (y ^ 2 + y) ^ 3 = 0) :
    x ^ 4 * (x ^ 3 + 1) ^ 4 * (x ^ 2 + x + 1) = 0 := by
  obtain ⟨h1, h2, h3⟩ := oddClass3_expand x y
  rw [h1] at hG1
  rw [h2] at hG2
  have hring := (oddClass3_ring_identity x y).symm
  rw [hG1, hG2, mul_zero, mul_zero, add_zero, two_eq_zero_odd, mul_zero, add_zero] at hring
  rw [h3, hring]

/-! ### Theorem 3.2: Three Infinite Classes -/

omit [CharP K 2] in
private lemma eq_zero_or_one_of_card_eq_two_odd [Fintype K] (hcard : Fintype.card K = 2)
    (x : K) : x = 0 ∨ x = 1 := by
  classical
  have hsub : ({0, 1} : Finset K) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_pair zero_ne_one, hcard])
  have hx : x ∈ ({0, 1} : Finset K) := hsub ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma isZeroAPN_of_card_eq_two_odd [Fintype K] (hcard : Fintype.card K = 2)
    (F : K → K) : IsZeroAPN F := by
  rw [isZeroAPN_iff, isPartialAPN_iff]
  intro x y _
  rcases eq_zero_or_one_of_card_eq_two_odd hcard x with rfl | rfl <;>
    rcases eq_zero_or_one_of_card_eq_two_odd hcard y with rfl | rfl <;>
    simp [TauCeti.add_self_eq_zero_of_charTwo K]

private lemma two_pow_add_one_lt_two_pow_two_mul {m : ℕ} (hm : 0 < m) :
    2 ^ m + 1 < 2 ^ (2 * m) := by
  have h1 : m + 1 ≤ 2 * m := by omega
  have h2 : 2 ^ (m + 1) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2 ≤ 2 ^ m := le_self_pow₀ (by omega) (by omega)
  have h4 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  omega

private lemma two_pow_pred_add_one_lt_two_pow_two_mul_sub_one_odd {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m - 1) + 1 < 2 ^ (2 * m - 1) := by
  have h1 : m ≤ 2 * m - 1 := by omega
  have h2 : 2 ^ m ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2 ≤ 2 ^ (m - 1) := le_self_pow₀ (by omega) (by omega)
  have h4 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    nth_rw 1 [show m = (m - 1) + 1 by omega, pow_succ, mul_two]
  omega

private lemma two_pow_add_one_lt_two_pow_two_mul_sub_one_odd {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m + 1 < 2 ^ (2 * m - 1) := by
  have h1 : m + 1 ≤ 2 * m - 1 := by omega
  have h2 : 2 ^ (m + 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2 ≤ 2 ^ m := le_self_pow₀ (by omega) (by omega)
  have h4 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  omega

/-- **Theorem 3.2(1), reduced-equation form (`More_APN-like_Power_Functions.tex:749`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m + 1}$ with $m \not\equiv 1 \pmod 3$,
the equation $(x + 1)^d + x^d + 1 = 0$ with $d = 2^{2m} - 2^m - 1$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_odd_class1 [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1)) (hm_mod : m % 3 ≠ 1) :
    ∀ x : K, x ≠ 0 → x ≠ 1 →
      (x + 1) ^ (2 ^ (2 * m) - 2 ^ m - 1) + x ^ (2 ^ (2 * m) - 2 ^ m - 1) + 1 ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · intro x hx0 hx1 _
    exact (eq_zero_or_one_of_card_eq_two_odd (by simpa using hcard) x).elim hx0 hx1
  · have hlt := two_pow_add_one_lt_two_pow_two_mul hm_pos
    have hexp : 2 * (2 ^ (2 * m) - 2 ^ m - 1) + (2 ^ (m + 1) + 1) = 2 ^ (2 * m + 1) - 1 := by
      have h2m1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ, mul_comm]
      have hm1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      omega
    intro x hx0 hx1 heq
    have hclr := clear_denom_of_pow_add_eq_odd hcard hexp hx0 hx1 (sq_add_pow_eq_zero_odd heq)
    set y : K := x ^ 2 ^ (m + 1)
    have hy_pow : y ^ 2 ^ (m + 1) = x ^ 2 := by
      dsimp only [y]
      rw [← pow_mul, ← pow_add, show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega, pow_succ,
        pow_mul, pow_two_pow_eq_self_odd hcard]
    have hxr : x ^ (2 ^ (m + 1) + 1) = y * x := by rw [pow_add, pow_one]
    have hx1r : (x + 1) ^ (2 ^ (m + 1) + 1) = (y + 1) * (x + 1) := by
      dsimp only [y]
      rw [pow_add, pow_one, add_pow_expChar_pow, one_pow]
    have hF1 : x ^ 2 * y ^ 2 + x * y ^ 2 + x ^ 2 * y + x * y + y + x + 1 = 0 := by
      have hpoly : x ^ 2 * y ^ 2 + x * y ^ 2 + x ^ 2 * y + x * y + y + x + 1 =
          y * x + (y + 1) * (x + 1) + (y + 1) * (x + 1) * (y * x) :=
        eq_of_sub_eq_mul_two_odd (r := -(x * y)) (by ring)
      rw [hpoly, ← hxr, ← hx1r]
      exact hclr
    have hF2 : y ^ 2 * x ^ 4 + y * x ^ 4 + y ^ 2 * x ^ 2 + y * x ^ 2 + x ^ 2 + y + 1 = 0 := by
      have hpow := congrArg (fun z : K ↦ z ^ 2 ^ (m + 1)) hF1
      rw [zero_pow (Nat.two_pow_pos (m + 1)).ne'] at hpow
      have hy2 : (y ^ 2) ^ 2 ^ (m + 1) = x ^ 4 := by
        rw [pow_right_comm, hy_pow, ← pow_mul]
      simpa only [add_pow_expChar_pow, mul_pow, one_pow, hy2, hy_pow,
        pow_right_comm x 2 (2 ^ (m + 1))] using hpow
    have hres := (resultant_cofactor_odd_class1 x y).symm
    rw [hF1, hF2, mul_zero, mul_zero, add_zero] at hres
    have hx7 : x ^ 7 = 1 :=
      (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp ((mul_eq_zero.mp hres).resolve_left hx0)
    have hnot3 : ¬ 3 ∣ 2 * m + 1 := by omega
    have hcop := coprime_seven_two_pow_sub_one_of_not_three_dvd_odd hnot3
    exact hx1 (eq_one_of_pow_eq_one_of_coprime_odd hcop hx7
      (pow_two_pow_sub_one_eq_one_odd hcard hx0))

/-- **Theorem 3.2(1) (`More_APN-like_Power_Functions.tex:749`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m + 1}$ where $m \not\equiv 1 \pmod 3$, the power function
$F(x) = x^d$ with $d = 2^{2m} - 2^m - 1$ is $0$-APN. -/
theorem isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1)) (hm_mod : m % 3 ≠ 1) :
    IsZeroAPN (fun x : K ↦ x ^ (2 ^ (2 * m) - 2 ^ m - 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact isZeroAPN_of_card_eq_two_odd (by simpa using hcard) _
  · have hlt := two_pow_add_one_lt_two_pow_two_mul hm_pos
    rw [isZeroAPN_pow_iff (by omega)]
    exact add_one_pow_add_pow_add_one_ne_zero_odd_class1 hcard hm_mod

/-- **Theorem 3.2(2), reduced-equation form (`More_APN-like_Power_Functions.tex:750`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m + 1}$ with $m \ge 2$, the equation
$(x + 1)^d + x^d + 1 = 0$ with $d = 2^{2m - 1} - 2^{m - 1} - 1 > 0$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_odd_class2 [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1)) (hm : 2 ≤ m) :
    ∀ x : K, x ≠ 0 → x ≠ 1 →
      (x + 1) ^ (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) +
        x ^ (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) + 1 ≠ 0 := by
  have hlt := two_pow_pred_add_one_lt_two_pow_two_mul_sub_one_odd hm
  have hexp :
      4 * (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) + (2 ^ (m + 1) + 3) = 2 ^ (2 * m + 1) - 1 := by
    have h2m1 : 2 ^ (2 * m + 1) = 4 * 2 ^ (2 * m - 1) := by
      nth_rw 1 [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add, mul_comm]
      rfl
    have hm1 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      nth_rw 1 [show m + 1 = (m - 1) + 2 by omega, pow_add, mul_comm]
      rfl
    omega
  intro x hx0 hx1 heq
  have hclr := clear_denom_of_pow_add_eq_odd hcard hexp hx0 hx1 (pow_four_add_pow_eq_zero_odd heq)
  set y : K := x ^ 2 ^ (m + 1)
  have hy_pow : y ^ 2 ^ (m + 1) = x ^ 2 := by
    dsimp only [y]
    rw [← pow_mul, ← pow_add, show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega, pow_succ,
      pow_mul, pow_two_pow_eq_self_odd hcard]
  have hxr : x ^ (2 ^ (m + 1) + 3) = x ^ 3 * y := by rw [pow_add, mul_comm]
  have hx1r : (x + 1) ^ (2 ^ (m + 1) + 3) = (y + 1) * (x + 1) ^ 3 := by
    dsimp only [y]
    rw [pow_add, add_pow_expChar_pow, one_pow]
  have hF1 : x ^ 3 * y + (y + 1) * (x + 1) ^ 3 + (y ^ 2 + y) * (x ^ 2 + x) ^ 3 = 0 := by
    have hpoly : x ^ 3 * y + (y + 1) * (x + 1) ^ 3 + (y ^ 2 + y) * (x ^ 2 + x) ^ 3 =
        x ^ 3 * y + (y + 1) * (x + 1) ^ 3 + (y + 1) * (x + 1) ^ 3 * (x ^ 3 * y) := by ring
    rw [hpoly, ← hxr, ← hx1r]
    exact hclr
  have hF2 : y ^ 3 * x ^ 2 + (x ^ 2 + 1) * (y + 1) ^ 3 + (x ^ 4 + x ^ 2) * (y ^ 2 + y) ^ 3 =
      0 := by
    have hpow := congrArg (fun z : K ↦ z ^ 2 ^ (m + 1)) hF1
    rw [zero_pow (Nat.two_pow_pos (m + 1)).ne'] at hpow
    have hy2 : (y ^ 2) ^ 2 ^ (m + 1) = x ^ 4 := by
      rw [pow_right_comm, hy_pow, ← pow_mul]
    simpa only [add_pow_expChar_pow, mul_pow, one_pow, hy2, hy_pow,
      pow_right_comm x _ (2 ^ (m + 1)), pow_right_comm (x + 1) 3 (2 ^ (m + 1)),
      pow_right_comm (x ^ 2 + x) 3 (2 ^ (m + 1))] using hpow
  have hres := (resultant_cofactor_odd_class2 x y).symm
  rw [hF1, hF2, mul_zero, mul_zero, add_zero] at hres
  have hx15 : x ^ 15 = 1 := by
    rcases mul_eq_zero.mp hres with hleft | hx3
    · rcases mul_eq_zero.mp hleft with hx2 | hx15'
      · exact False.elim (hx0 (eq_zero_of_pow_eq_zero_odd hx2))
      · exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hx15'
    · have hx3_eq : x ^ 3 = 1 := (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hx3
      rw [show (15 : ℕ) = 3 * 5 by decide, pow_mul, hx3_eq, one_pow]
  exact hx1 (eq_one_of_pow_eq_one_of_coprime_odd
    (coprime_fifteen_two_pow_two_mul_add_one_sub_one m) hx15
    (pow_two_pow_sub_one_eq_one_odd hcard hx0))

/-- **Theorem 3.2(2) (`More_APN-like_Power_Functions.tex:750`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m + 1}$ with $m \ge 2$, the power function $F(x) = x^d$
with $d = 2^{2m - 1} - 2^{m - 1} - 1$ is $0$-APN. -/
theorem isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1)) (hm : 2 ≤ m) :
    IsZeroAPN (fun x : K ↦ x ^ (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1)) := by
  have hlt := two_pow_pred_add_one_lt_two_pow_two_mul_sub_one_odd hm
  rw [isZeroAPN_pow_iff (by omega)]
  exact add_one_pow_add_pow_add_one_ne_zero_odd_class2 hcard hm

/-- **Theorem 3.2(3), reduced-equation form (`More_APN-like_Power_Functions.tex:751`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m + 1}$ with $m \ge 2$, the equation
$(x + 1)^d + x^d + 1 = 0$ with $d = 2^{2m - 1} - 2^m - 1 > 0$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_odd_class3 [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1)) (hm : 2 ≤ m) :
    ∀ x : K, x ≠ 0 → x ≠ 1 →
      (x + 1) ^ (2 ^ (2 * m - 1) - 2 ^ m - 1) + x ^ (2 ^ (2 * m - 1) - 2 ^ m - 1) + 1 ≠ 0 := by
  have hlt := two_pow_add_one_lt_two_pow_two_mul_sub_one_odd hm
  have hexp :
      4 * (2 ^ (2 * m - 1) - 2 ^ m - 1) + (2 ^ (m + 2) + 3) = 2 ^ (2 * m + 1) - 1 := by
    have h2m1 : 2 ^ (2 * m + 1) = 4 * 2 ^ (2 * m - 1) := by
      nth_rw 1 [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add, mul_comm]
      rfl
    have hm2' : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [pow_add, mul_comm]
      rfl
    omega
  intro x hx0 hx1 heq
  have hclr := clear_denom_of_pow_add_eq_odd hcard hexp hx0 hx1 (pow_four_add_pow_eq_zero_odd heq)
  set y : K := x ^ 2 ^ m
  have hy4_pow : (y ^ 4) ^ 2 ^ m = x ^ 2 := by
    dsimp only [y]
    rw [← pow_mul, ← pow_mul, show 2 ^ m * (4 * 2 ^ m) = 2 ^ (2 * m + 1) * 2 by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_add, ← pow_add, ← pow_succ,
        show m + (2 + m) = 2 * m + 1 + 1 by omega],
      pow_mul, pow_two_pow_eq_self_odd hcard]
  have hy8_pow : (y ^ 8) ^ 2 ^ m = x ^ 4 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, pow_right_comm (y ^ 4) 2 (2 ^ m), hy4_pow,
      ← pow_mul]
  have hxr : x ^ (2 ^ (m + 2) + 3) = x ^ 3 * y ^ 4 := by
    dsimp only [y]
    rw [pow_add, mul_comm, show 2 ^ (m + 2) = 2 ^ m * 4 by rw [pow_add]; rfl, pow_mul]
  have hx1r : (x + 1) ^ (2 ^ (m + 2) + 3) = (y ^ 4 + 1) * (x + 1) ^ 3 := by
    dsimp only [y]
    rw [pow_add, add_pow_expChar_pow, one_pow,
      show 2 ^ (m + 2) = 2 ^ m * 4 by rw [pow_add]; rfl, pow_mul]
  have hG1 : x ^ 3 * y ^ 4 + (y ^ 4 + 1) * (x + 1) ^ 3 + (y ^ 8 + y ^ 4) * (x ^ 2 + x) ^ 3 =
      0 := by
    have hpoly : x ^ 3 * y ^ 4 + (y ^ 4 + 1) * (x + 1) ^ 3 + (y ^ 8 + y ^ 4) * (x ^ 2 + x) ^ 3 =
        x ^ 3 * y ^ 4 + (y ^ 4 + 1) * (x + 1) ^ 3 +
          (y ^ 4 + 1) * (x + 1) ^ 3 * (x ^ 3 * y ^ 4) := by ring
    rw [hpoly, ← hxr, ← hx1r]
    exact hclr
  have hG2 : y ^ 3 * x ^ 2 + (x ^ 2 + 1) * (y + 1) ^ 3 + (x ^ 4 + x ^ 2) * (y ^ 2 + y) ^ 3 =
      0 := by
    have hpow := congrArg (fun z : K ↦ z ^ 2 ^ m) hG1
    rw [zero_pow (Nat.two_pow_pos m).ne'] at hpow
    simpa only [add_pow_expChar_pow, mul_pow, one_pow, hy4_pow, hy8_pow,
      pow_right_comm x _ (2 ^ m), pow_right_comm (x + 1) 3 (2 ^ m),
      pow_right_comm (x ^ 2 + x) 3 (2 ^ m)] using hpow
  have hres := resultant_cofactor_odd_class3_eq_zero hG1 hG2
  have hx3 : x ^ 3 = 1 := by
    rcases mul_eq_zero.mp hres with hleft | htri
    · rcases mul_eq_zero.mp hleft with hx4 | hx3_4
      · exact False.elim (hx0 (eq_zero_of_pow_eq_zero_odd hx4))
      · exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp (eq_zero_of_pow_eq_zero_odd hx3_4)
    · apply (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp
      rw [cube_add_one_eq_odd, htri, mul_zero]
  exact hx1 (eq_one_of_pow_eq_one_of_coprime_odd
    (coprime_three_two_pow_two_mul_add_one_sub_one m) hx3
    (pow_two_pow_sub_one_eq_one_odd hcard hx0))

/-- **Theorem 3.2(3) (`More_APN-like_Power_Functions.tex:751`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m + 1}$ with $m \ge 2$, the power function $F(x) = x^d$
with $d = 2^{2m - 1} - 2^m - 1$ is $0$-APN. -/
theorem isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1)) (hm : 2 ≤ m) :
    IsZeroAPN (fun x : K ↦ x ^ (2 ^ (2 * m - 1) - 2 ^ m - 1)) := by
  have hlt := two_pow_add_one_lt_two_pow_two_mul_sub_one_odd hm
  rw [isZeroAPN_pow_iff (by omega)]
  exact add_one_pow_add_pow_add_one_ne_zero_odd_class3 hcard hm

/-- **Theorem 3.2, combined reduced-equation form (`More_APN-like_Power_Functions.tex:745-753`)**:
over a finite field $K$ of characteristic $2$ and cardinality $2^{2m + 1}$, if one of the three
exponent conditions of Theorem 3.2 holds (with $m \ge 2$ in Classes 2 and 3 ensuring $d > 0$ without
$\mathbb{N}$-subtraction underflow), then $(x + 1)^d + x^d + 1 = 0$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul_add_one [Fintype K]
    {m d : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m + 1))
    (hd : (m % 3 ≠ 1 ∧ d = 2 ^ (2 * m) - 2 ^ m - 1) ∨
      (2 ≤ m ∧ d = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) ∨
      (2 ≤ m ∧ d = 2 ^ (2 * m - 1) - 2 ^ m - 1)) :
    ∀ x : K, x ≠ 0 → x ≠ 1 → (x + 1) ^ d + x ^ d + 1 ≠ 0 := by
  rcases hd with ⟨hm_mod, rfl⟩ | ⟨hm, rfl⟩ | ⟨hm, rfl⟩
  · exact add_one_pow_add_pow_add_one_ne_zero_odd_class1 hcard hm_mod
  · exact add_one_pow_add_pow_add_one_ne_zero_odd_class2 hcard hm
  · exact add_one_pow_add_pow_add_one_ne_zero_odd_class3 hcard hm

/-- **Theorem 3.2 (`More_APN-like_Power_Functions.tex:745-753`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m + 1}$, $F(x) = x^d$ is $0$-APN whenever one of the three
infinite-class conditions of Theorem 3.2 holds (with $m \ge 2$ in Classes 2 and 3 ensuring $d > 0$
without $\mathbb{N}$-subtraction underflow). -/
theorem isZeroAPN_pow_of_card_eq_two_pow_two_mul_add_one [Fintype K] {m d : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m + 1))
    (hd : (m % 3 ≠ 1 ∧ d = 2 ^ (2 * m) - 2 ^ m - 1) ∨
      (2 ≤ m ∧ d = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) ∨
      (2 ≤ m ∧ d = 2 ^ (2 * m - 1) - 2 ^ m - 1)) :
    IsZeroAPN (fun x : K ↦ x ^ d) := by
  rcases hd with ⟨hm_mod, rfl⟩ | ⟨hm, rfl⟩ | ⟨hm, rfl⟩
  · exact isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd hcard hm_mod
  · exact isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd hcard hm
  · exact isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd hcard hm

private lemma not_isZeroAPN_pow_zero_of_two_lt_card_odd {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hcard : 2 < Fintype.card F) :
    ¬ IsZeroAPN (fun x : F ↦ x ^ 0) := by
  classical
  have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_pair zero_ne_one, Finset.card_univ]
    exact hcard
  obtain ⟨x, -, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
  intro h0
  rw [isZeroAPN_iff, isPartialAPN_iff] at h0
  have hsum : (0 : F) ^ 0 + x ^ 0 + (1 : F) ^ 0 + (0 + x + 1) ^ 0 = 0 := by
    simp only [pow_zero]
    rw [add_assoc (1 : F), TauCeti.add_self_eq_zero_of_charTwo F, add_zero,
      TauCeti.add_self_eq_zero_of_charTwo F]
  have hprod := h0 x 1 hsum
  simp only [zero_add, mul_one, mul_eq_zero] at hprod
  rcases hprod with hx0 | hx1
  · exact hx_not.1 hx0
  · exact hx_not.2 ((TauCeti.add_eq_zero_iff_eq_of_charTwo F).mp hx1)

end OddZeroAPN

/-! ### Concrete Intended-Domain Non-Vacuity Benchmarks on `GaloisField 2 n` -/

section Benchmarks

/-- Counterexample at $m = 1$ to the unguarded statement of Theorem 3.2(2)
(`More_APN-like_Power_Functions.tex:750`): over `GaloisField 2 3` ($\mathbb{F}_8$),
$d = 2^{2 \cdot 1 - 1} - 2^{1 - 1} - 1 = 0$, and the constant map $x \mapsto x^0 = 1$ is not
$0$-APN. -/
theorem not_isZeroAPN_galoisField_two_three_odd_class2 :
    ¬ IsZeroAPN (fun x : GaloisField 2 3 ↦ x ^ (2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1)) := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : 2 < Fintype.card (GaloisField 2 3) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    decide
  rw [show 2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1 = 0 by decide]
  exact not_isZeroAPN_pow_zero_of_two_lt_card_odd hcard

/-- Counterexample at $m = 1$ to the unguarded statement of Theorem 3.2(3)
(`More_APN-like_Power_Functions.tex:751`): over `GaloisField 2 3` ($\mathbb{F}_8$), the
$\mathbb{N}$-truncated exponent $d = 2^{2 \cdot 1 - 1} - 2^1 - 1 = 0$ gives the constant map
$x \mapsto x^0 = 1$, which is not $0$-APN. -/
theorem not_isZeroAPN_galoisField_two_three_odd_class3 :
    ¬ IsZeroAPN (fun x : GaloisField 2 3 ↦ x ^ (2 ^ (2 * 1 - 1) - 2 ^ 1 - 1)) := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : 2 < Fintype.card (GaloisField 2 3) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    decide
  rw [show 2 ^ (2 * 1 - 1) - 2 ^ 1 - 1 = 0 by decide]
  exact not_isZeroAPN_pow_zero_of_two_lt_card_odd hcard

/-- Concrete instantiation of Theorem 3.2(1) on `GaloisField 2 7` ($m = 3, n = 7, d = 55$). -/
theorem isZeroAPN_galoisField_two_seven_pow_55 :
    IsZeroAPN (fun x : GaloisField 2 7 ↦ x ^ 55) := by
  let _ : Fintype (GaloisField 2 7) := Fintype.ofFinite (GaloisField 2 7)
  have hcard : Fintype.card (GaloisField 2 7) = 2 ^ (2 * 3 + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 7 (by decide)]
  exact isZeroAPN_pow_two_pow_sub_two_pow_sub_one_odd hcard (by decide)

/-- Concrete instantiation of Theorem 3.2(2) on `GaloisField 2 7` ($m = 3, n = 7, d = 27$). -/
theorem isZeroAPN_galoisField_two_seven_pow_27 :
    IsZeroAPN (fun x : GaloisField 2 7 ↦ x ^ 27) := by
  let _ : Fintype (GaloisField 2 7) := Fintype.ofFinite (GaloisField 2 7)
  have hcard : Fintype.card (GaloisField 2 7) = 2 ^ (2 * 3 + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 7 (by decide)]
  exact isZeroAPN_pow_two_pow_pred_sub_two_pow_pred_sub_one_odd hcard (by decide)

/-- Concrete instantiation of Theorem 3.2(3) on `GaloisField 2 7` ($m = 3, n = 7, d = 23$). -/
theorem isZeroAPN_galoisField_two_seven_pow_23 :
    IsZeroAPN (fun x : GaloisField 2 7 ↦ x ^ 23) := by
  let _ : Fintype (GaloisField 2 7) := Fintype.ofFinite (GaloisField 2 7)
  have hcard : Fintype.card (GaloisField 2 7) = 2 ^ (2 * 3 + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 7 (by decide)]
  exact isZeroAPN_pow_two_pow_pred_sub_two_pow_sub_one_odd hcard (by decide)

end Benchmarks

end Papers.arxiv_2209_13456

end
