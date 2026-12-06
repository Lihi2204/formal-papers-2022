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
import Papers.arxiv_2209_13456.Preliminaries

/-!
# Three Infinite Classes of $0$-APN Power Functions over $\mathbb{F}_{2^{2m}}$

This module formalizes Theorem 3.1 (`More_APN-like_Power_Functions.tex:622-742`) of Longjiang Qu
and Kangquan Li, *"More infinite classes of APN-like Power Functions"* (`arXiv:2209.13456v1`),
proving that three explicit infinite families of power functions $F(x) = x^d$ over
$\mathbb{F}_{2^{2m}}$ are $0$-APN (`IsZeroAPN`):

1. **Class 3.1(1)** (`add_one_pow_add_pow_add_one_ne_zero_of_even_of_not_three_dvd`,
   `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even`):
   $m$ even with $3 \nmid m$, and $d = 2^{2m - 1} - 2^m - 1$.
2. **Class 3.1(2)** (`add_one_pow_add_pow_add_one_ne_zero_of_odd`,
   `isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd`):
   $m$ odd with $1 < m$ (the sharp positivity bound $d > 0$), and $d = 2^{2m - 1} - 2^{m - 1} - 1$.
3. **Class 3.1(3)** (`add_one_pow_add_pow_add_one_ne_zero_alternating_of_even`,
   `isZeroAPN_pow_alternating_of_even`):
   $m = 2k$ with $k$ even, and $d = 2^{3k} - 2^{2k} + 2^k - 1$.
4. **Combined Theorem 3.1**
   (`add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul`,
   `isZeroAPN_pow_of_card_eq_two_pow_two_mul`), the $m = 1$ counterexample
   `not_isZeroAPN_galoisField_two_two_pow_zero`, and concrete `GaloisField 2 n` non-vacuity
   instantiations over $\mathbb{F}_{2^4}$, $\mathbb{F}_{2^6}$, and $\mathbb{F}_{2^8}$.

## Main declarations

* `add_one_pow_add_pow_add_one_ne_zero_of_even_of_not_three_dvd`
* `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even`
* `add_one_pow_add_pow_add_one_ne_zero_of_odd`
* `isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd`
* `add_one_pow_add_pow_add_one_ne_zero_alternating_of_even`
* `isZeroAPN_pow_alternating_of_even`
* `add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul`
* `isZeroAPN_pow_of_card_eq_two_pow_two_mul`
* `not_isZeroAPN_galoisField_two_two_pow_zero`
* `isZeroAPN_galoisField_two_four_pow_three`
* `isZeroAPN_galoisField_two_eight_pow_111`
* `isZeroAPN_galoisField_two_six_pow_27`
* `isZeroAPN_galoisField_two_eight_pow_51`

## Source correspondence

* Paper: Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*,
  `arXiv:2209.13456v1` (`More_APN-like_Power_Functions.tex`).
* Theorem 3.1 (`More_APN-like_Power_Functions.tex:622-742`):
  * Class 1 (line 626): `add_one_pow_add_pow_add_one_ne_zero_of_even_of_not_three_dvd`,
    `isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even`.
  * Class 2 (line 627): `add_one_pow_add_pow_add_one_ne_zero_of_odd`,
    `isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd`.
  * Class 3 (line 628): `add_one_pow_add_pow_add_one_ne_zero_alternating_of_even`,
    `isZeroAPN_pow_alternating_of_even`.
  * Combined statement: `add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul`,
    `isZeroAPN_pow_of_card_eq_two_pow_two_mul`.

## Formalization Notes

* Theorem 3.1(2) (`More_APN-like_Power_Functions.tex:627`) states only "$m$ is odd" for
  $d = 2^{2m - 1} - 2^{m - 1} - 1$. At $m = 1$ ($n = 2$, $\mathbb{F}_4$), however, $d = 0$ and the
  constant map $x \mapsto x^0 = 1$ is not $0$-APN (`not_isZeroAPN_galoisField_two_two_pow_zero`).
  The repaired `IsZeroAPN` theorems therefore include the sharp guard $1 < m$, whereas the
  reduced equation $(x + 1)^d + x^d + 1 \neq 0$ on $K \setminus \{0, 1\}$ holds for all odd $m$
  including $m = 1$ (`add_one_pow_add_pow_add_one_ne_zero_of_odd`).
-/

public section

namespace Papers.arxiv_2209_13456

open FiniteField

section EvenZeroAPN

variable {K : Type*} [Field K] [CharP K 2]

private lemma two_eq_zero_even : (2 : K) = 0 := CharTwo.two_eq_zero

private lemma eq_of_sub_eq_mul_two_even {a b r : K} (h : a - b = r * 2) : a = b := by
  rw [two_eq_zero_even, mul_zero, sub_eq_zero] at h
  exact h

private lemma cube_add_one_eq_even (x : K) : x ^ 3 + 1 = (x + 1) * (x ^ 2 + x + 1) :=
  eq_of_sub_eq_mul_two_even (r := -(x ^ 2 + x)) (by ring)

private lemma eq_one_of_pow_eq_one_of_coprime_even {M : Type*} [Monoid M] {u : M} {k n : ℕ}
    (hcop : Nat.Coprime k n) (uk : u ^ k = 1) (un : u ^ n = 1) : u = 1 :=
  orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one uk) (orderOf_dvd_of_pow_eq_one un)

private lemma add_one_ne_zero_of_ne_one_even {x : K} (hx1 : x ≠ 1) : x + 1 ≠ 0 :=
  fun h ↦ hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h)

omit [CharP K 2] in
private lemma eq_zero_of_pow_eq_zero_even {n : ℕ} {a : K} (h : a ^ n = 0) : a = 0 :=
  Classical.byContradiction fun ha ↦ pow_ne_zero n ha h

omit [CharP K 2] in
private lemma pow_two_pow_sub_one_eq_one_even [Fintype K] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) {z : K} (hz : z ≠ 0) :
    z ^ (2 ^ n - 1) = 1 := by
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one z hz

omit [CharP K 2] in
private lemma pow_two_pow_eq_self_even [Fintype K] {n : ℕ}
    (hcard : Fintype.card K = 2 ^ n) (z : K) :
    z ^ 2 ^ n = z := by
  rw [← hcard]
  exact FiniteField.pow_card z

omit [CharP K 2] in
private lemma m_ne_zero_of_card_eq_two_pow_two_mul [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) : m ≠ 0 := by
  rintro rfl
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard] at h1
  norm_num at h1

private lemma clear_denom_of_pow_add_eq_even [Fintype K] {N d k r : ℕ}
    (hcard : Fintype.card K = 2 ^ N) (hexp : k * d + r = 2 ^ N - 1)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hk : (x + 1) ^ (k * d) + x ^ (k * d) + 1 = 0) :
    x ^ r + (x + 1) ^ r + (x + 1) ^ r * x ^ r = 0 := by
  have hx10 : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one_even hx1
  have hmul := congrArg (fun z : K ↦ z * ((x + 1) ^ r * x ^ r)) hk
  have h1 : (x + 1) ^ (k * d) * ((x + 1) ^ r * x ^ r) = x ^ r := by
    rw [← mul_assoc, ← pow_add, hexp, pow_two_pow_sub_one_eq_one_even hcard hx10, one_mul]
  have h2 : x ^ (k * d) * ((x + 1) ^ r * x ^ r) = (x + 1) ^ r := by
    rw [mul_left_comm, ← pow_add, hexp, pow_two_pow_sub_one_eq_one_even hcard hx0, mul_one]
  rw [add_mul, add_mul, one_mul, zero_mul, h1, h2] at hmul
  exact hmul

private lemma sq_add_pow_eq_zero_even {d : ℕ} {x : K}
    (heq : (x + 1) ^ d + x ^ d + 1 = 0) :
    (x + 1) ^ (2 * d) + x ^ (2 * d) + 1 = 0 := by
  have hsq : ((x + 1) ^ d + x ^ d + 1) ^ 2 = 0 := by rw [heq, zero_pow (by decide)]
  have hexp : ((x + 1) ^ d + x ^ d + 1) ^ 2 = (x + 1) ^ (2 * d) + x ^ (2 * d) + 1 := by
    rw [mul_comm 2 d, pow_mul, pow_mul]
    exact eq_of_sub_eq_mul_two_even (r := (x + 1) ^ d * x ^ d + (x + 1) ^ d + x ^ d) (by ring)
  rwa [hexp] at hsq

private lemma two_pow_two_mul_mod_three_even : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1
  | 0 => rfl
  | k + 1 => by
    have ih := two_pow_two_mul_mod_three_even k
    have hstep : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
      rfl
    omega

private lemma two_pow_two_mul_add_one_mod_three_even (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  have h := two_pow_two_mul_mod_three_even k
  rw [pow_succ]
  omega

private lemma three_dvd_two_pow_add_one_of_odd {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  rcases hm with ⟨k, rfl⟩
  have h := two_pow_two_mul_add_one_mod_three_even k
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

private lemma three_dvd_two_pow_succ_add_one_of_even {m : ℕ} (hm : Even m) :
    3 ∣ 2 ^ (m + 1) + 1 :=
  three_dvd_two_pow_add_one_of_odd hm.add_one

private lemma coprime_three_two_pow_add_one_of_even_zeroAPN {k : ℕ} (hk : Even k) :
    Nat.Coprime 3 (2 ^ k + 1) := by
  rcases hk with ⟨j, rfl⟩
  rw [← two_mul]
  have hmod := two_pow_two_mul_mod_three_even j
  exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

private lemma two_pow_three_mul_mod_seven_even : ∀ q : ℕ, 2 ^ (3 * q) % 7 = 1
  | 0 => rfl
  | q + 1 => by
    have ih := two_pow_three_mul_mod_seven_even q
    have hstep : 2 ^ (3 * (q + 1)) = 8 * 2 ^ (3 * q) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
      rfl
    omega

private lemma coprime_seven_two_pow_sub_one_of_not_three_dvd_even {n : ℕ} (hn : ¬ 3 ∣ n) :
    Nat.Coprime 7 (2 ^ n - 1) := by
  have hprime7 : Nat.Prime 7 := by decide
  refine hprime7.coprime_iff_not_dvd.mpr ?_
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hq := two_pow_three_mul_mod_seven_even (n / 3)
  have hpow : 2 ^ n = 2 ^ (3 * (n / 3)) * 2 ^ (n % 3) := by rw [← pow_add, hdiv]
  rcases hmod3 with h1 | h2
  · rw [h1] at hpow
    omega
  · rw [h2] at hpow
    omega

private lemma false_of_sq_add_self_add_one_eq_zero_of_three_dvd {r : ℕ} (hr : 3 ∣ r) {x : K}
    (heq : x ^ r + (x + 1) ^ r + (x + 1) ^ r * x ^ r = 0)
    (htri : x ^ 2 + x + 1 = 0) : False := by
  have hx1_sq : x + 1 = x ^ 2 := by
    apply (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp
    calc (x + 1) + x ^ 2 = x ^ 2 + x + 1 := by ring
      _ = 0 := htri
  have hx3 : x ^ 3 = 1 := by
    apply (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp
    rw [cube_add_one_eq_even, htri, mul_zero]
  rcases hr with ⟨c, rfl⟩
  have hxr : x ^ (3 * c) = 1 := by rw [pow_mul, hx3, one_pow]
  have hx1r : (x + 1) ^ (3 * c) = 1 := by
    rw [hx1_sq, ← pow_mul, mul_comm 2, pow_mul, hxr, one_pow]
  rw [hxr, hx1r, mul_one, TauCeti.add_self_eq_zero_of_charTwo K, zero_add] at heq
  exact one_ne_zero heq

omit [CharP K 2] in
private lemma pow_two_pow_mul_eq_self {a : ℕ} {x : K} (hx : x ^ 2 ^ a = x) :
    ∀ q : ℕ, x ^ 2 ^ (a * q) = x
  | 0 => by simp
  | q + 1 => by
    rw [mul_add, mul_one, pow_add, pow_mul, pow_two_pow_mul_eq_self hx q, hx]

private lemma resultant_cofactor_even_class1 (x y : K) :
    let F1 := x ^ 2 * y ^ 4 + x * y ^ 4 + x ^ 2 * y ^ 2 + x * y ^ 2 + y ^ 2 + x + 1
    let F2 := y ^ 2 * x ^ 4 + y * x ^ 4 + y ^ 2 * x ^ 2 + y * x ^ 2 + x ^ 2 + y + 1
    let A := (x ^ 11 + x ^ 10 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 3 + 1) +
      (x ^ 10 + x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 2) * y
    let B := (x ^ 2 + 1) + (x ^ 9 + x ^ 5 + x ^ 4 + x ^ 3 + 1) * y +
      (x ^ 9 + x ^ 8 + x ^ 5 + x ^ 3 + x ^ 2 + x) * y ^ 2 +
      (x ^ 8 + x ^ 4 + x ^ 2 + x) * y ^ 3
    A * F1 + B * F2 = x * (x ^ 2 + x + 1) ^ 2 * (x ^ 7 + 1) := by
  dsimp only
  exact eq_of_sub_eq_mul_two_even (r :=
      1 + y + y ^ 2 + x * y ^ 2 + x * y ^ 3 + x * y ^ 4 + x ^ 2 * y * 2 +
      x ^ 2 * y ^ 2 * 2 + x ^ 2 * y ^ 3 * 2 + x ^ 2 * y ^ 4 - x ^ 3 + x ^ 3 * y +
      x ^ 3 * y ^ 2 * 2 + x ^ 3 * y ^ 3 * 2 + x ^ 3 * y ^ 4 + x ^ 3 * y ^ 5 +
      x ^ 4 * y * 2 + x ^ 4 * y ^ 2 * 3 + x ^ 4 * y ^ 3 * 3 + x ^ 4 * y ^ 4 * 2 +
      x ^ 4 * y ^ 5 + x ^ 5 * y * 2 + x ^ 5 * y ^ 2 * 3 + x ^ 5 * y ^ 3 * 3 +
      x ^ 5 * y ^ 4 * 2 + x ^ 5 * y ^ 5 + x ^ 6 + x ^ 6 * y * 2 + x ^ 6 * y ^ 2 * 2 +
      x ^ 6 * y ^ 3 * 3 + x ^ 6 * y ^ 4 * 2 + x ^ 6 * y ^ 5 * 2 + x ^ 7 + x ^ 7 * y +
      x ^ 7 * y ^ 2 * 3 + x ^ 7 * y ^ 3 * 3 + x ^ 7 * y ^ 4 * 2 + x ^ 7 * y ^ 5 +
      x ^ 8 * y ^ 2 * 2 + x ^ 8 * y ^ 3 * 2 + x ^ 8 * y ^ 4 * 2 + x ^ 8 * y ^ 5 - x ^ 9 +
      x ^ 9 * y + x ^ 9 * y ^ 2 * 2 + x ^ 9 * y ^ 3 * 2 + x ^ 9 * y ^ 4 - x ^ 10 +
      x ^ 10 * y + x ^ 10 * y ^ 2 + x ^ 10 * y ^ 3 * 2 + x ^ 10 * y ^ 4 + x ^ 10 * y ^ 5 +
      x ^ 11 * y + x ^ 11 * y ^ 2 * 2 + x ^ 11 * y ^ 3 * 2 + x ^ 11 * y ^ 4 +
      x ^ 11 * y ^ 5 + x ^ 12 * y ^ 2 + x ^ 12 * y ^ 3 + x ^ 12 * y ^ 4 * 2 +
      x ^ 12 * y ^ 5 + x ^ 13 * y ^ 2 + x ^ 13 * y ^ 3 + x ^ 13 * y ^ 4)
    (by ring)

private lemma two_pow_add_one_lt_two_pow_two_mul_sub_one_even {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m + 1 < 2 ^ (2 * m - 1) := by
  have h1 : m + 1 ≤ 2 * m - 1 := by omega
  have h2 : 2 ^ (m + 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2 ≤ 2 ^ m := le_self_pow₀ (by omega) (by omega)
  have h4 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  omega

/-- **Theorem 3.1(1), reduced-equation form (`More_APN-like_Power_Functions.tex:626`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m}$ where $m$ is even and $3 \nmid m$,
the equation $(x + 1)^d + x^d + 1 = 0$ with $d = 2^{2m - 1} - 2^m - 1$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_of_even_of_not_three_dvd [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (h3 : ¬ 3 ∣ m) :
    ∀ x : K, x ≠ 0 → x ≠ 1 →
      (x + 1) ^ (2 ^ (2 * m - 1) - 2 ^ m - 1) + x ^ (2 ^ (2 * m - 1) - 2 ^ m - 1) + 1 ≠ 0 := by
  have hm2 : 2 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  have hlt := two_pow_add_one_lt_two_pow_two_mul_sub_one_even hm2
  have hexp : 2 * (2 ^ (2 * m - 1) - 2 ^ m - 1) + (2 ^ (m + 1) + 1) = 2 ^ (2 * m) - 1 := by
    have h2m : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      nth_rw 1 [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
    have hm1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    omega
  intro x hx0 hx1 heq
  have hclr := clear_denom_of_pow_add_eq_even hcard hexp hx0 hx1 (sq_add_pow_eq_zero_even heq)
  set y : K := x ^ 2 ^ m
  have hy_pow : y ^ 2 ^ m = x := by
    dsimp only [y]
    rw [← pow_mul, ← pow_add, ← two_mul, pow_two_pow_eq_self_even hcard]
  have hxr : x ^ (2 ^ (m + 1) + 1) = y ^ 2 * x := by
    dsimp only [y]
    rw [pow_add, pow_one, pow_succ, pow_mul]
  have hx1r : (x + 1) ^ (2 ^ (m + 1) + 1) = (y ^ 2 + 1) * (x + 1) := by
    dsimp only [y]
    rw [pow_add, pow_one, add_pow_expChar_pow, one_pow, pow_succ, pow_mul]
  have hF1 : x ^ 2 * y ^ 4 + x * y ^ 4 + x ^ 2 * y ^ 2 + x * y ^ 2 + y ^ 2 + x + 1 = 0 := by
    have hpoly : x ^ 2 * y ^ 4 + x * y ^ 4 + x ^ 2 * y ^ 2 + x * y ^ 2 + y ^ 2 + x + 1 =
        y ^ 2 * x + (y ^ 2 + 1) * (x + 1) + (y ^ 2 + 1) * (x + 1) * (y ^ 2 * x) :=
      eq_of_sub_eq_mul_two_even (r := -(x * y ^ 2)) (by ring)
    rw [hpoly, ← hxr, ← hx1r]
    exact hclr
  have hF2 : y ^ 2 * x ^ 4 + y * x ^ 4 + y ^ 2 * x ^ 2 + y * x ^ 2 + x ^ 2 + y + 1 = 0 := by
    have hpow := congrArg (fun z : K ↦ z ^ 2 ^ m) hF1
    rw [zero_pow (Nat.two_pow_pos m).ne'] at hpow
    simpa only [add_pow_expChar_pow, mul_pow, one_pow, pow_right_comm _ _ (2 ^ m), hy_pow]
      using hpow
  have hres := (resultant_cofactor_even_class1 x y).symm
  rw [hF1, hF2, mul_zero, mul_zero, add_zero] at hres
  rcases mul_eq_zero.mp hres with hleft | hx7
  · rcases mul_eq_zero.mp hleft with hx0' | htri2
    · exact hx0 hx0'
    · exact false_of_sq_add_self_add_one_eq_zero_of_three_dvd
        (three_dvd_two_pow_succ_add_one_of_even hm) hclr (eq_zero_of_pow_eq_zero_even htri2)
  · have hx7_eq : x ^ 7 = 1 := (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hx7
    have hnot3 : ¬ 3 ∣ 2 * m := fun hdvd ↦
      h3 ((Nat.Prime.dvd_mul Nat.prime_three).mp hdvd |>.resolve_left (by decide))
    have hcop := coprime_seven_two_pow_sub_one_of_not_three_dvd_even hnot3
    exact hx1 (eq_one_of_pow_eq_one_of_coprime_even hcop hx7_eq
      (pow_two_pow_sub_one_eq_one_even hcard hx0))

/-- **Theorem 3.1(1) (`More_APN-like_Power_Functions.tex:626`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$ where $m$ is even and $3 \nmid m$, the power function
$F(x) = x^d$ with $d = 2^{2m - 1} - 2^m - 1$ is $0$-APN. -/
theorem isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (h3 : ¬ 3 ∣ m) :
    IsZeroAPN (fun x : K ↦ x ^ (2 ^ (2 * m - 1) - 2 ^ m - 1)) := by
  have hm2 : 2 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  have hlt := two_pow_add_one_lt_two_pow_two_mul_sub_one_even hm2
  rw [isZeroAPN_pow_iff (by omega)]
  exact add_one_pow_add_pow_add_one_ne_zero_of_even_of_not_three_dvd hcard hm h3

private lemma two_pow_pred_add_one_lt_two_pow_two_mul_sub_one_even {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m - 1) + 1 < 2 ^ (2 * m - 1) := by
  have h1 : m ≤ 2 * m - 1 := by omega
  have h2 : 2 ^ m ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 2 ≤ 2 ^ (m - 1) := le_self_pow₀ (by omega) (by omega)
  have h4 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    nth_rw 1 [show m = (m - 1) + 1 by omega, pow_succ, mul_two]
  omega

/-- **Theorem 3.1(2), reduced-equation form (`More_APN-like_Power_Functions.tex:627`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m}$ with $m$ odd, the equation
$(x + 1)^d + x^d + 1 = 0$ with $d = 2^{2m - 1} - 2^{m - 1} - 1$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_of_odd [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Odd m) :
    ∀ x : K, x ≠ 0 → x ≠ 1 →
      (x + 1) ^ (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) +
        x ^ (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) + 1 ≠ 0 := by
  have hm0 : m ≠ 0 := m_ne_zero_of_card_eq_two_pow_two_mul hcard
  rcases eq_or_ne m 1 with rfl | hm_ne
  · intro x _ _ heq
    rw [show 2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1 = 0 by decide, pow_zero, pow_zero] at heq
    have h1 : (1 : K) + 1 + 1 = 1 := by
      rw [TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
    exact one_ne_zero (h1.symm.trans heq)
  · have hm_gt : 1 < m := by omega
    have hlt := two_pow_pred_add_one_lt_two_pow_two_mul_sub_one_even hm_gt
    have hexp : 2 * (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) + (2 ^ m + 1) = 2 ^ (2 * m) - 1 := by
      have h2m : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
        nth_rw 1 [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
      have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        nth_rw 1 [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    intro x hx0 hx1 heq
    have hclr := clear_denom_of_pow_add_eq_even hcard hexp hx0 hx1 (sq_add_pow_eq_zero_even heq)
    by_cases hx_sub : x ^ 2 ^ m = x
    · have hxr : x ^ (2 ^ m + 1) = x ^ 2 := by rw [pow_add, pow_one, hx_sub, sq]
      have hx1r : (x + 1) ^ (2 ^ m + 1) = x ^ 2 + 1 := by
        rw [pow_add, pow_one, add_pow_expChar_pow, hx_sub, one_pow]
        exact eq_of_sub_eq_mul_two_even (r := x) (by ring)
      have htri2 : (x ^ 2 + x + 1) ^ 2 = 0 := by
        have hstep : (x ^ 2 + x + 1) ^ 2 = x ^ 2 + (x ^ 2 + 1) + (x ^ 2 + 1) * x ^ 2 :=
          eq_of_sub_eq_mul_two_even (r := x ^ 3 + x) (by ring)
        rw [hstep, ← hx1r, ← hxr]
        exact hclr
      exact false_of_sq_add_self_add_one_eq_zero_of_three_dvd
        (three_dvd_two_pow_add_one_of_odd hm) hclr (eq_zero_of_pow_eq_zero_even htri2)
    · obtain ⟨hα_pow, hβ_pow, hα_ne, -, -, -, htr⟩ :=
        quadratic_trace_one_of_not_mem_subfield hcard hx_sub
      set α : K := x + x ^ 2 ^ m
      set β : K := x ^ (2 ^ m + 1)
      have hx1r : (x + 1) ^ (2 ^ m + 1) = β + α + 1 := by
        dsimp only [α, β]
        rw [pow_add, pow_one, add_pow_expChar_pow, one_pow]
        ring
      rw [hx1r] at hclr
      have hdiv : β / α ^ 2 + ((β / α) ^ 2 + β / α) + ((α⁻¹) ^ 2 + α⁻¹) = 0 := by
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
        apply mul_right_cancel₀ hα2
        rw [zero_mul]
        have hstep : β + β ^ 2 + β * α + 1 ^ 2 + 1 * α = β + (β + α + 1) + (β + α + 1) * β :=
          eq_of_sub_eq_mul_two_even (r := -β) (by ring)
        calc (β / α ^ 2 + ((β / α) ^ 2 + β / α) + ((α⁻¹) ^ 2 + α⁻¹)) * α ^ 2 =
            β / α ^ 2 * α ^ 2 + (β / α * α) ^ 2 + (β / α * α) * α +
              (α⁻¹ * α) ^ 2 + (α⁻¹ * α) * α := by ring
          _ = β + β ^ 2 + β * α + 1 ^ 2 + 1 * α := by
            rw [div_mul_cancel₀ β hα2, div_mul_cancel₀ β hα_ne, inv_mul_cancel₀ hα_ne]
          _ = β + (β + α + 1) + (β + α + 1) * β := hstep
          _ = 0 := hclr
      have hba_pow : (β / α) ^ 2 ^ m = β / α := by rw [div_pow, hβ_pow, hα_pow]
      have hainv_pow : (α⁻¹) ^ 2 ^ m = α⁻¹ := by rw [inv_pow, hα_pow]
      have htr0 := congrArg (ExpChar.frobeniusTrace K 2 m) hdiv
      rw [map_add, map_add, map_zero, htr, frobeniusTrace_add_sq_eq_zero hba_pow,
        frobeniusTrace_add_sq_eq_zero hainv_pow, add_zero, add_zero] at htr0
      exact one_ne_zero htr0

/-- **Theorem 3.1(2) (`More_APN-like_Power_Functions.tex:627`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$ where $m > 1$ is odd, the power function
$F(x) = x^d$ with $d = 2^{2m - 1} - 2^{m - 1} - 1$ is $0$-APN. -/
theorem isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Odd m) (hm_gt : 1 < m) :
    IsZeroAPN (fun x : K ↦ x ^ (2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1)) := by
  have hlt := two_pow_pred_add_one_lt_two_pow_two_mul_sub_one_even hm_gt
  rw [isZeroAPN_pow_iff (by omega)]
  exact add_one_pow_add_pow_add_one_ne_zero_of_odd hcard hm

/-- **Theorem 3.1(3), reduced-equation form (`More_APN-like_Power_Functions.tex:628`)**: over a
finite field $K$ of characteristic $2$ and cardinality $2^{2m}$ where $m = 2k$ with $k$ even, the
equation $(x + 1)^d + x^d + 1 = 0$ with $d = 2^{3k} - 2^{2k} + 2^k - 1$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_alternating_of_even [Fintype K] {m k : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : m = 2 * k) (hk : Even k) :
    ∀ x : K, x ≠ 0 → x ≠ 1 →
      (x + 1) ^ (2 ^ (3 * k) - 2 ^ (2 * k) + 2 ^ k - 1) +
        x ^ (2 ^ (3 * k) - 2 ^ (2 * k) + 2 ^ k - 1) + 1 ≠ 0 := by
  have hm0 : m ≠ 0 := m_ne_zero_of_card_eq_two_pow_two_mul hcard
  have hk2 : 2 ≤ k := by
    rcases hk with ⟨j, rfl⟩
    omega
  have hlt1 : 2 ^ (2 * k) < 2 ^ (3 * k) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  set d : ℕ := 2 ^ (3 * k) - 2 ^ (2 * k) + 2 ^ k - 1
  have hd_add : d + (2 ^ (2 * k) + 1) = (2 ^ (2 * k) + 1) * 2 ^ k := by
    dsimp only [d]
    have hmul : (2 ^ (2 * k) + 1) * 2 ^ k = 2 ^ (3 * k) + 2 ^ k := by
      rw [add_mul, one_mul, ← pow_add, show 2 * k + k = 3 * k by omega]
    omega
  intro x hx0 hx1 heq
  set u : K := x ^ (2 ^ (2 * k) + 1)
  set v : K := (x + 1) ^ (2 ^ (2 * k) + 1)
  have hxdu : x ^ d * u = u ^ 2 ^ k := by
    dsimp only [u]
    rw [← pow_add, hd_add, pow_mul]
  have hx1dv : (x + 1) ^ d * v = v ^ 2 ^ k := by
    dsimp only [v]
    rw [← pow_add, hd_add, pow_mul]
  have huv : v ^ 2 ^ k * u + v * u ^ 2 ^ k + v * u = 0 := by
    have hmul := congrArg (fun z : K ↦ z * (v * u)) heq
    rw [add_mul, add_mul, one_mul, zero_mul, ← mul_assoc, hx1dv,
      mul_left_comm (x ^ d), hxdu] at hmul
    exact hmul
  by_cases hx_sub : x ^ 2 ^ (2 * k) = x
  · have hu : u = x ^ 2 := by
      dsimp only [u]
      rw [pow_add, pow_one, hx_sub, sq]
    have hv : v = x ^ 2 + 1 := by
      dsimp only [v]
      rw [pow_add, pow_one, add_pow_expChar_pow, hx_sub, one_pow]
      exact eq_of_sub_eq_mul_two_even (r := x) (by ring)
    have hu_k : u ^ 2 ^ k = (x ^ 2 ^ (k - 1)) ^ 4 := by
      rw [hu, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k - 1) * 4 by
        rw [show 4 = 2 ^ 2 from rfl, ← pow_add, ← pow_succ', show k - 1 + 2 = k + 1 by omega],
        pow_mul]
    have hv_k : v ^ 2 ^ k = (x ^ 2 ^ (k - 1)) ^ 4 + 1 := by
      rw [hv, add_pow_expChar_pow, one_pow, ← hu, hu_k]
    have hpow4 : (x ^ 2 ^ (k - 1) + x) ^ 4 = 0 := by
      have hstep : (x ^ 2 ^ (k - 1) + x) ^ 4 =
          ((x ^ 2 ^ (k - 1)) ^ 4 + 1) * x ^ 2 + (x ^ 2 + 1) * (x ^ 2 ^ (k - 1)) ^ 4 +
            (x ^ 2 + 1) * x ^ 2 :=
        eq_of_sub_eq_mul_two_even (r :=
          2 * (x ^ 2 ^ (k - 1)) ^ 3 * x + 3 * (x ^ 2 ^ (k - 1)) ^ 2 * x ^ 2 +
            2 * x ^ 2 ^ (k - 1) * x ^ 3 - (x ^ 2 ^ (k - 1)) ^ 4 * x ^ 2 - x ^ 2)
          (by ring)
      rw [hstep]
      rw [hu_k, hv_k, hu, hv] at huv
      exact huv
    have hx_k1 : x ^ 2 ^ (k - 1) = x :=
      (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp (eq_zero_of_pow_eq_zero_even hpow4)
    have hx4 : x ^ 2 ^ 2 = x := by
      have h2 : x ^ 2 ^ ((k - 1) * 2) = x := pow_two_pow_mul_eq_self hx_k1 2
      have h4 := congrArg (fun z : K ↦ z ^ 2 ^ 2) h2
      rw [← pow_mul, ← pow_add, show (k - 1) * 2 + 2 = 2 * k by omega, hx_sub] at h4
      exact h4.symm
    rcases hk with ⟨j, rfl⟩
    have hxj : x ^ 2 ^ (2 * (j - 1)) = x := pow_two_pow_mul_eq_self hx4 (j - 1)
    have hx2 : x ^ 2 = x := by
      have h2 := congrArg (fun z : K ↦ z ^ 2) hxj
      rw [← pow_mul, ← pow_succ, show 2 * (j - 1) + 1 = (j + j) - 1 by omega, hx_k1] at h2
      exact h2.symm
    have hx_eq1 : x = 1 := mul_right_cancel₀ hx0 (by rw [← sq, hx2, one_mul])
    exact hx1 hx_eq1
  · have hcard2k : Fintype.card K = 2 ^ (2 * (2 * k)) := by rwa [← hm]
    obtain ⟨hα_pow, hβ_pow, hα_ne, hβ_ne, -, -, htr⟩ :=
      quadratic_trace_one_of_not_mem_subfield hcard2k hx_sub
    set α : K := x + x ^ 2 ^ (2 * k)
    set β : K := x ^ (2 ^ (2 * k) + 1)
    have hv : v = β + α + 1 := by
      dsimp only [v, α, β]
      rw [pow_add, pow_one, add_pow_expChar_pow, one_pow]
      ring
    have hv_k : v ^ 2 ^ k = β ^ 2 ^ k + α ^ 2 ^ k + 1 := by
      rw [hv, add_pow_expChar_pow, add_pow_expChar_pow, one_pow]
    change (v ^ 2 ^ k) * β + v * β ^ 2 ^ k + v * β = 0 at huv
    rw [hv_k, hv] at huv
    set a : K := α ^ 2 ^ k
    set b : K := β ^ 2 ^ k
    have ha_k : a ^ 2 ^ k = α := by dsimp only [a]; rw [← pow_mul, ← pow_add, ← two_mul, hα_pow]
    have hb_k : b ^ 2 ^ k = β := by dsimp only [b]; rw [← pow_mul, ← pow_add, ← two_mul, hβ_pow]
    have hE1 : (b + a + 1) * β + (β + α + 1) * b + (β + α + 1) * β = 0 := huv
    have hE2 : (β + α + 1) * b + (b + a + 1) * β + (b + a + 1) * b = 0 := by
      have hpow := congrArg (fun z : K ↦ z ^ 2 ^ k) hE1
      rw [zero_pow (Nat.two_pow_pos k).ne'] at hpow
      simpa only [add_pow_expChar_pow, mul_pow, one_pow, ha_k, hb_k] using hpow
    have hfac : (α + β + 1) * (b ^ 2 + β ^ 2 + b * β) = 0 := by
      have hstep : (α + β + 1) * (b ^ 2 + β ^ 2 + b * β) =
          (β + b) * ((b + a + 1) * β + (β + α + 1) * b + (β + α + 1) * β) +
            β * ((β + α + 1) * b + (b + a + 1) * β + (b + a + 1) * b) :=
        eq_of_sub_eq_mul_two_even
          (r := -(α * β * b) - 2 * β * b - β * b * a - β * b ^ 2 - β ^ 2 - 2 * β ^ 2 * b -
            β ^ 2 * a)
          (by ring)
      rw [hstep, hE1, hE2, mul_zero, mul_zero, add_zero]
    rcases mul_eq_zero.mp hfac with hab1 | hbb
    · have hβ_eq : β = α + 1 := by
        apply (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp
        calc β + (α + 1) = α + β + 1 := by ring
          _ = 0 := hab1
      have hdiv : β / α ^ 2 = (α⁻¹) ^ 2 + α⁻¹ := by
        rw [hβ_eq]
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
        apply mul_right_cancel₀ hα2
        rw [div_mul_cancel₀ _ hα2]
        symm
        calc ((α⁻¹) ^ 2 + α⁻¹) * α ^ 2 = (α⁻¹ * α) ^ 2 + (α⁻¹ * α) * α := by ring
          _ = 1 ^ 2 + 1 * α := by rw [inv_mul_cancel₀ hα_ne]
          _ = α + 1 := by ring
      have hainv_pow : (α⁻¹) ^ 2 ^ (2 * k) = α⁻¹ := by rw [inv_pow, hα_pow]
      rw [hdiv, frobeniusTrace_add_sq_eq_zero hainv_pow] at htr
      exact zero_ne_one htr
    · have hb3 : b ^ 3 = β ^ 3 := by
        apply (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp
        have hstep : b ^ 3 + β ^ 3 = (b + β) * (b ^ 2 + β ^ 2 + b * β) :=
          eq_of_sub_eq_mul_two_even (r := -(b ^ 2 * β + b * β ^ 2)) (by ring)
        rw [hstep, hbb, mul_zero]
      set w : K := β ^ (2 ^ k - 1)
      have hwβ : w * β = b := by
        dsimp only [w, b]
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      have hw3 : w ^ 3 = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero 3 hβ_ne)
        rw [← mul_pow, hwβ, hb3, one_mul]
      have hw_norm : w ^ (2 ^ k + 1) = 1 := by
        dsimp only [w]
        have hprod : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
          zify [Nat.one_le_two_pow (n := k), Nat.one_le_two_pow (n := 2 * k)]
          rw [two_mul, pow_add]
          ring
        rw [← pow_mul, hprod]
        exact mul_right_cancel₀ hβ_ne
          (by rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hβ_pow, one_mul])
      have hw1 : w = 1 :=
        eq_one_of_pow_eq_one_of_coprime_even (coprime_three_two_pow_add_one_of_even_zeroAPN hk)
          hw3 hw_norm
      have hb_eq : b = β := by rw [← hwβ, hw1, one_mul]
      have hxd1 : x ^ d = 1 :=
        mul_right_cancel₀ hβ_ne (by rw [hxdu, hb_eq, one_mul])
      rw [hxd1, add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, add_zero] at heq
      exact add_one_ne_zero_of_ne_one_even hx1 (eq_zero_of_pow_eq_zero_even heq)

/-- **Theorem 3.1(3) (`More_APN-like_Power_Functions.tex:628`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$ where $m = 2k$ with $k$ even, the power function
$F(x) = x^d$ with $d = 2^{3k} - 2^{2k} + 2^k - 1$ is $0$-APN. -/
theorem isZeroAPN_pow_alternating_of_even [Fintype K] {m k : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : m = 2 * k) (hk : Even k) :
    IsZeroAPN (fun x : K ↦ x ^ (2 ^ (3 * k) - 2 ^ (2 * k) + 2 ^ k - 1)) := by
  have hm0 : m ≠ 0 := m_ne_zero_of_card_eq_two_pow_two_mul hcard
  have hk2 : 2 ≤ k := by
    rcases hk with ⟨j, rfl⟩
    omega
  have hlt1 : 2 ^ (2 * k) < 2 ^ (3 * k) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [isZeroAPN_pow_iff (by omega)]
  exact add_one_pow_add_pow_add_one_ne_zero_alternating_of_even hcard hm hk

/-- **Theorem 3.1, combined reduced-equation form (`More_APN-like_Power_Functions.tex:622-630`)**:
over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$, if one of the three
exponent conditions of Theorem 3.1 holds, then $(x + 1)^d + x^d + 1 = 0$ has no solution in
$K \setminus \{0, 1\}$. -/
theorem add_one_pow_add_pow_add_one_ne_zero_of_card_eq_two_pow_two_mul [Fintype K] {m d : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m))
    (hd : (Even m ∧ ¬ 3 ∣ m ∧ d = 2 ^ (2 * m - 1) - 2 ^ m - 1) ∨
      (Odd m ∧ d = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) ∨
      (∃ k : ℕ, m = 2 * k ∧ Even k ∧ d = 2 ^ (3 * k) - 2 ^ (2 * k) + 2 ^ k - 1)) :
    ∀ x : K, x ≠ 0 → x ≠ 1 → (x + 1) ^ d + x ^ d + 1 ≠ 0 := by
  rcases hd with ⟨hm, h3, rfl⟩ | ⟨hm, rfl⟩ | ⟨k, hm, hk, rfl⟩
  · exact add_one_pow_add_pow_add_one_ne_zero_of_even_of_not_three_dvd hcard hm h3
  · exact add_one_pow_add_pow_add_one_ne_zero_of_odd hcard hm
  · exact add_one_pow_add_pow_add_one_ne_zero_alternating_of_even hcard hm hk

/-- **Theorem 3.1 (`More_APN-like_Power_Functions.tex:622-630`)**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$, $F(x) = x^d$ is $0$-APN whenever one of the three
infinite-class conditions of Theorem 3.1 holds (with $1 < m$ in Class 2 ensuring $d > 0$). -/
theorem isZeroAPN_pow_of_card_eq_two_pow_two_mul [Fintype K] {m d : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m))
    (hd : (Even m ∧ ¬ 3 ∣ m ∧ d = 2 ^ (2 * m - 1) - 2 ^ m - 1) ∨
      (Odd m ∧ 1 < m ∧ d = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1) ∨
      (∃ k : ℕ, m = 2 * k ∧ Even k ∧ d = 2 ^ (3 * k) - 2 ^ (2 * k) + 2 ^ k - 1)) :
    IsZeroAPN (fun x : K ↦ x ^ d) := by
  rcases hd with ⟨hm, h3, rfl⟩ | ⟨hm, hm_gt, rfl⟩ | ⟨k, hm, hk, rfl⟩
  · exact isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even hcard hm h3
  · exact isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd hcard hm hm_gt
  · exact isZeroAPN_pow_alternating_of_even hcard hm hk

end EvenZeroAPN

/-! ### Concrete Intended-Domain Non-Vacuity Benchmarks on `GaloisField 2 n` -/

section Benchmarks

/-- Counterexample at $m = 1$ to the unguarded statement of Theorem 3.1(2)
(`More_APN-like_Power_Functions.tex:627`): over `GaloisField 2 2` ($\mathbb{F}_4$),
$d = 2^{2 \cdot 1 - 1} - 2^{1 - 1} - 1 = 0$, and the constant map $x \mapsto x^0 = 1$ is not
$0$-APN. -/
theorem not_isZeroAPN_galoisField_two_two_pow_zero :
    ¬ IsZeroAPN (fun x : GaloisField 2 2 ↦ x ^ (2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1)) := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : 2 < (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    decide
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_pair zero_ne_one]
    exact hcard
  obtain ⟨x, -, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
  intro h0
  rw [isZeroAPN_iff, isPartialAPN_iff] at h0
  have hsum : (0 : GaloisField 2 2) ^ (2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1) +
      x ^ (2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1) +
      (1 : GaloisField 2 2) ^ (2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1) +
      (0 + x + 1) ^ (2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1) = 0 := by
    rw [show 2 ^ (2 * 1 - 1) - 2 ^ (1 - 1) - 1 = 0 by decide]
    simp only [pow_zero]
    rw [add_assoc (1 : GaloisField 2 2), TauCeti.add_self_eq_zero_of_charTwo (GaloisField 2 2),
      add_zero, TauCeti.add_self_eq_zero_of_charTwo (GaloisField 2 2)]
  have hprod := h0 x 1 hsum
  simp only [zero_add, mul_one, mul_eq_zero] at hprod
  rcases hprod with hx0 | hx1
  · exact hx_not.1 hx0
  · exact hx_not.2 ((TauCeti.add_eq_zero_iff_eq_of_charTwo (GaloisField 2 2)).mp hx1)

/-- Concrete instantiation of Theorem 3.1(1) on `GaloisField 2 4` ($m = 2, n = 4, d = 3$). -/
theorem isZeroAPN_galoisField_two_four_pow_three :
    IsZeroAPN (fun x : GaloisField 2 4 ↦ x ^ 3) := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ (2 * 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
  exact isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even hcard (by decide) (by decide)

/-- Concrete instantiation of Theorem 3.1(1) on `GaloisField 2 8` ($m = 4, n = 8, d = 111$). -/
theorem isZeroAPN_galoisField_two_eight_pow_111 :
    IsZeroAPN (fun x : GaloisField 2 8 ↦ x ^ 111) := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ (2 * 4) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  exact isZeroAPN_pow_two_pow_sub_two_pow_sub_one_of_even hcard (by decide) (by decide)

/-- Concrete instantiation of Theorem 3.1(2) on `GaloisField 2 6` ($m = 3, n = 6, d = 27$). -/
theorem isZeroAPN_galoisField_two_six_pow_27 :
    IsZeroAPN (fun x : GaloisField 2 6 ↦ x ^ 27) := by
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hcard : Fintype.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  exact isZeroAPN_pow_two_pow_sub_two_pow_pred_sub_one_of_odd hcard (by decide) (by decide)

/-- Concrete instantiation of Theorem 3.1(3) on `GaloisField 2 8` ($k = 2, m = 4, d = 51$). -/
theorem isZeroAPN_galoisField_two_eight_pow_51 :
    IsZeroAPN (fun x : GaloisField 2 8 ↦ x ^ 51) := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ (2 * 4) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  exact isZeroAPN_pow_alternating_of_even (m := 4) (k := 2) hcard rfl (by decide)

end Benchmarks

end Papers.arxiv_2209_13456

end
