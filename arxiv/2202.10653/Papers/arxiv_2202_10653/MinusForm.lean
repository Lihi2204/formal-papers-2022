module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poo-Sung Park, "Multiplicative functions
   commutable with binary quadratic forms $x^2 \pm xy + y^2$", arXiv:2202.10653,
   https://arxiv.org/abs/2202.10653. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10653.Defs

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Multiplicative Functions Commuting with $x^2 - x y + y^2$

This file formalizes the classification of multiplicative arithmetic functions
$f : \mathbb{N} \to \mathbb{C}$ satisfying the functional equation
$$f(x^2 - x y + y^2) = f(x)^2 - f(x) f(y) + f(y)^2$$
for all positive integers $x, y$, proving unconditionally under standard Lean axioms that $f$
must be the identity arithmetic function, the constant-$1$ arithmetic function $\zeta$, or
`nonDvdIndicator p` for some prime $p \equiv 2 \pmod{3}$.

## Main declarations

* `Papers.arxiv_2202_10653.map_sq_sub_mul_add_sq_id`,
  `Papers.arxiv_2202_10653.map_sq_sub_mul_add_sq_zeta`,
  `Papers.arxiv_2202_10653.map_sq_sub_mul_add_sq_nonDvdIndicator`: verification that the
  identity function, $\zeta$, and `nonDvdIndicator p` (for prime $p \equiv 2 \pmod{3}$) satisfy
  the functional equation.
* `Papers.arxiv_2202_10653.map_sq_eq_sq_of_map_sq_sub_mul_add_sq`: proves $f(n^2) = f(n)^2$
  for all $n \in \mathbb{N}$.
* `Papers.arxiv_2202_10653.map_two_cases_of_map_sq_sub_mul_add_sq`: restricts $f(2)$ to
  $\{0, 1, 2\}$.
* `Papers.arxiv_2202_10653.eq_one_or_map_succ_eq_add_one`: proves the recurrence dichotomy
  $f(m) = 1$ or $f(m + 1) = f(m) + 1$ for all $m > 0$.
* `Papers.arxiv_2202_10653.eq_id_of_map_two_eq_two`,
  `Papers.arxiv_2202_10653.eq_nonDvdIndicator_two_of_map_two_eq_zero`,
  `Papers.arxiv_2202_10653.eq_zeta_or_nonDvdIndicator_of_map_two_eq_one`: branch
  classifications for $f(2) \in \{2, 0, 1\}$.
* `Papers.arxiv_2202_10653.map_sq_sub_mul_add_sq_iff` and
  `Papers.arxiv_2202_10653.isMultiplicative_and_map_sq_sub_mul_add_sq_iff`: main classification
  theorem and its unbundled joint formulation.

## Source correspondence

* Section 2, Theorem 2.2 (`main.tex`, lines 222–347 of
  `arXiv:2202.10653v1`): `map_sq_sub_mul_add_sq_iff` and its forward and converse lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_10653

/-! ### Forward direction -/

/-- The complex-valued identity arithmetic function satisfies
$f(x^2 - x y + y^2) = f(x)^2 - f(x) f(y) + f(y)^2$ on all natural numbers. -/
lemma map_sq_sub_mul_add_sq_id (x y : ℕ) :
    (ArithmeticFunction.id : ArithmeticFunction ℂ) (x ^ 2 + y ^ 2 - x * y) =
      (ArithmeticFunction.id : ArithmeticFunction ℂ) x ^ 2 -
        (ArithmeticFunction.id : ArithmeticFunction ℂ) x *
          (ArithmeticFunction.id : ArithmeticFunction ℂ) y +
        (ArithmeticFunction.id : ArithmeticFunction ℂ) y ^ 2 := by
  simp [complexCast_sq_add_sq_sub_mul]

/-- The complex-valued constant-$1$ arithmetic function $\zeta$ satisfies
$f(x^2 - x y + y^2) = f(x)^2 - f(x) f(y) + f(y)^2$ on all natural numbers. -/
lemma map_sq_sub_mul_add_sq_zeta (x y : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (x ^ 2 + y ^ 2 - x * y) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x ^ 2 -
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ) y +
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) y ^ 2 := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx hy
    simp
  · subst hx
    have hsq : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    simp [ArithmeticFunction.zeta_apply_ne hy, ArithmeticFunction.zeta_apply_ne hsq]
  · subst hy
    have hsq : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    simp [ArithmeticFunction.zeta_apply_ne hx, ArithmeticFunction.zeta_apply_ne hsq]
  · have hpos : 0 < x ^ 2 + y ^ 2 - x * y :=
      sq_add_sq_sub_mul_pos (Or.inl (Nat.pos_of_ne_zero hx))
    simp [ArithmeticFunction.zeta_apply_ne hx, ArithmeticFunction.zeta_apply_ne hy,
      ArithmeticFunction.zeta_apply_ne hpos.ne']

/-- For any prime $p \equiv 2 \pmod{3}$, `nonDvdIndicator p` satisfies
$f(x^2 - x y + y^2) = f(x)^2 - f(x) f(y) + f(y)^2$ on all natural numbers. -/
theorem map_sq_sub_mul_add_sq_nonDvdIndicator {p : ℕ} (hp : p.Prime) (hp3 : p ≡ 2 [MOD 3])
    (x y : ℕ) :
    nonDvdIndicator p (x ^ 2 + y ^ 2 - x * y) =
      nonDvdIndicator p x ^ 2 - nonDvdIndicator p x * nonDvdIndicator p y +
        nonDvdIndicator p y ^ 2 := by
  simp only [nonDvdIndicator_apply, dvd_sq_add_sq_sub_mul_iff_of_prime_modEq_two hp hp3]
  by_cases hx : p ∣ x <;> by_cases hy : p ∣ y <;> simp [hx, hy]

/-! ### Structural properties of solutions -/

/-- Any arithmetic function commuting with $x^2 - x y + y^2$ on positive integers satisfies
$f(n^2) = f(n)^2$ for every natural number $n$. -/
lemma map_sq_eq_sq_of_map_sq_sub_mul_add_sq {f : ArithmeticFunction ℂ}
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (n : ℕ) :
    f (n ^ 2) = f n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := hcomm n n hn hn
    have heq : n ^ 2 + n ^ 2 - n * n = n ^ 2 := by
      rw [sq, Nat.add_sub_cancel]
    rw [heq] at h
    linear_combination h

/-- Any multiplicative arithmetic function commuting with $x^2 - x y + y^2$ on positive integers
satisfies $f(2) \in \{0, 1, 2\}$. -/
lemma map_two_cases_of_map_sq_sub_mul_add_sq {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2) :
    f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by
  have h3 : f 3 = 1 - f 2 + f 2 ^ 2 := by
    have h := hcomm 1 2 (by decide) (by decide)
    norm_num [hf.map_one] at h
    exact h
  have h7a : f 7 = 1 - f 3 + f 3 ^ 2 := by
    have h := hcomm 1 3 (by decide) (by decide)
    norm_num [hf.map_one] at h
    exact h
  have h7b : f 7 = f 2 ^ 2 - f 2 * f 3 + f 3 ^ 2 := by
    have h := hcomm 2 3 (by decide) (by decide)
    norm_num at h
    exact h
  have hpoly : (f 2 - 1) * f 2 * (f 2 - 2) = 0 := by
    linear_combination h7b - h7a - (f 2 - 1) * h3
  rcases mul_eq_zero.mp hpoly with h12 | h2
  · rcases mul_eq_zero.mp h12 with h1 | h0
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inl h0
  · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

/-- Any multiplicative arithmetic function commuting with $x^2 - x y + y^2$ on positive integers
satisfies the dichotomy $f(m) = 1$ or $f(m + 1) = f(m) + 1$ for every positive integer $m$. -/
lemma eq_one_or_map_succ_eq_add_one {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {m : ℕ} (hm : 0 < m) :
    f m = 1 ∨ f (m + 1) = f m + 1 := by
  have heq : 1 ^ 2 + (m + 1) ^ 2 - 1 * (m + 1) = m ^ 2 + (m + 1) ^ 2 - m * (m + 1) := by
    rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul, intCast_sq_add_sq_sub_mul]
    push_cast
    ring
  have h1 := hcomm 1 (m + 1) zero_lt_one (Nat.succ_pos m)
  have h2 := hcomm m (m + 1) hm (Nat.succ_pos m)
  rw [hf.map_one] at h1
  rw [heq] at h1
  have hfac : (f m - 1) * (f m - f (m + 1) + 1) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp hfac with hm1 | hsucc
  · exact Or.inl (sub_eq_zero.mp hm1)
  · right
    linear_combination -hsucc

/-! ### Branches `f 2 = 2` and `f 2 = 0` -/

/-- If a multiplicative arithmetic function commuting with $x^2 - x y + y^2$ satisfies $f(2) = 2$,
then it is the identity arithmetic function. -/
lemma eq_id_of_map_two_eq_two {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 2) :
    f = (ArithmeticFunction.id : ArithmeticFunction ℂ) := by
  have hshift : ∀ k : ℕ, f (k + 2) = ((k + 2 : ℕ) : ℂ) := by
    intro k
    induction k with
    | zero => simpa using hf2
    | succ k ih =>
      have hne : f (k + 2) ≠ 1 := by
        rw [ih]
        norm_cast
        omega
      have hdich := (eq_one_or_map_succ_eq_add_one hf hcomm (by omega : 0 < k + 2)).resolve_left hne
      rw [show k + 1 + 2 = k + 2 + 1 by omega, hdich, ih]
      push_cast
      ring
  ext n
  rcases n with _ | _ | k
  · simp
  · simp [hf.map_one]
  · have h := hshift k
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
    rw [show k + 1 + 1 = k + 2 by omega, h]

/-- If a multiplicative arithmetic function commuting with $x^2 - x y + y^2$ satisfies $f(2) = 0$,
then it equals `nonDvdIndicator 2`. -/
lemma eq_nonDvdIndicator_two_of_map_two_eq_zero {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 0) :
    f = nonDvdIndicator 2 := by
  have hf4 : f 4 = 0 := by
    have h := map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm 2
    norm_num [hf2] at h
    exact h
  have heven : ∀ k : ℕ, f (2 * k) = 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk_le : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
      have hk_mod : k ^ 2 % 2 = k % 2 := by
        rw [sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
      have hodd : (k ^ 2 + 1 - k) % 2 = 1 := by omega
      have hcop2 : Nat.Coprime 2 (k ^ 2 + 1 - k) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hcop4 : Nat.Coprime 4 (k ^ 2 + 1 - k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact hcop2.pow_left 2
      have hid : 2 ^ 2 + (2 * k) ^ 2 - 2 * (2 * k) = 4 * (k ^ 2 + 1 - k) := by
        rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul]
        have hsub : ((k ^ 2 + 1 - k : ℕ) : ℤ) = (k : ℤ) ^ 2 - k + 1 := by
          rw [Nat.cast_sub (by omega : k ≤ k ^ 2 + 1)]
          push_cast
          ring
        push_cast
        rw [hsub]
        ring
      have hquad := hcomm 2 (2 * k) (by decide) (by omega)
      rw [hf2, hid, hf.map_mul_of_coprime hcop4, hf4, zero_mul] at hquad
      have hsq : f (2 * k) ^ 2 = 0 := by linear_combination -hquad
      exact sq_eq_zero_iff.mp hsq
  have hodd : ∀ k : ℕ, f (2 * k + 1) = 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hf.map_one
    · have hne : f (2 * k) ≠ 1 := by
        rw [heven k]
        norm_num
      have hdich :=
        (eq_one_or_map_succ_eq_add_one hf hcomm (by omega : 0 < 2 * k)).resolve_left hne
      rw [hdich, heven k, zero_add]
  ext n
  rw [nonDvdIndicator_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [heven k]
  · have hndvd : ¬ 2 ∣ (2 * k + 1) := by omega
    simp [hndvd, hodd k]

/-! ### Branch `f 2 = 1` -/

/-- When `f(2) = 1`, repeated squaring yields `f(2 ^ (2 ^ N)) = 1` for every `N : ℕ`. -/
private lemma map_two_pow_two_pow_eq_one {f : ArithmeticFunction ℂ}
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 1) (N : ℕ) :
    f (2 ^ (2 ^ N)) = 1 := by
  induction N with
  | zero => simpa using hf2
  | succ N ih =>
    have hexp : 2 ^ (2 ^ (N + 1)) = (2 ^ (2 ^ N)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hexp, map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm, ih, one_pow]

/-- When `f(2) = 1`, every positive value `f(n)` has the form `1 - d` for some `d : ℕ`. -/
private lemma exists_nat_eq_one_sub_of_map_two_eq_one {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 1) {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, f n = 1 - (d : ℂ) := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ j : ℕ, f (n + j) = f n + (j : ℂ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hne : f (n + j) ≠ 1 := by
        intro h1
        apply hnot j
        linear_combination h1 - ih
      have hdich :=
        (eq_one_or_map_succ_eq_add_one hf hcomm (by omega : 0 < n + j)).resolve_left hne
      rw [← add_assoc, hdich, ih]
      push_cast
      ring
  have hlt1 : n < 2 ^ n := Nat.lt_two_pow_self
  have hlt2 : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
  have hle : n ≤ 2 ^ (2 ^ n) := by omega
  let j : ℕ := 2 ^ (2 ^ n) - n
  have hj : n + j = 2 ^ (2 ^ n) := Nat.add_sub_of_le hle
  have hval := hstep j
  rw [hj, map_two_pow_two_pow_eq_one hcomm hf2 n] at hval
  exact hnot j (by linear_combination -hval)

/-- If `f(2) = 1` and `f` never vanishes on positive integers, then `f = ζ`. -/
private lemma eq_zeta_of_map_two_eq_one_of_forall_ne_zero {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 1) (hne : ∀ s : ℕ, 0 < s → f s ≠ 0) :
    f = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  have hval : ∀ n : ℕ, 0 < n → f n = 1 := by
    intro n hn
    obtain ⟨d, hd⟩ := exists_nat_eq_one_sub_of_map_two_eq_one hf hcomm hf2 hn
    by_cases hd0 : d = 0
    · subst hd0
      simpa using hd
    · exfalso
      have hwalk : ∀ j : ℕ, j ≤ d - 1 → f (n + j) = 1 - (d : ℂ) + (j : ℂ) := by
        intro j hj
        induction j with
        | zero => simpa using hd
        | succ j ih =>
          have hj_lt : j < d - 1 := by omega
          have hprev := ih hj_lt.le
          have hne1 : f (n + j) ≠ 1 := by
            rw [hprev]
            intro h1
            have hcast : ((j : ℤ) : ℂ) = ((d : ℤ) : ℂ) := by linear_combination h1
            have hjd : (j : ℤ) = d := Int.cast_injective hcast
            omega
          have hdich :=
            (eq_one_or_map_succ_eq_add_one hf hcomm (by omega : 0 < n + j)).resolve_left hne1
          rw [← add_assoc, hdich, hprev]
          push_cast
          ring
      have hzero := hwalk (d - 1) le_rfl
      have hcast : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast] at hzero
      have hzero' : f (n + (d - 1)) = 0 := by linear_combination hzero
      exact hne (n + (d - 1)) (by omega) hzero'
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [ArithmeticFunction.zeta_apply_ne hn.ne', hval n hn]

/-- Any integer `m > 1` that is not a prime power splits as a coprime product `a * b` with
`1 < a < m` and `1 < b < m`. -/
private lemma exists_coprime_factor_of_not_isPrimePow {m : ℕ} (hm1 : 1 < m)
    (hm : ¬ IsPrimePow m) :
    ∃ a b : ℕ, a.Coprime b ∧ 1 < a ∧ a < m ∧ 1 < b ∧ b < m ∧ a * b = m := by
  let q : ℕ := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm1.ne'
  let a : ℕ := ordProj[q] m
  let b : ℕ := ordCompl[q] m
  have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hm0 : m ≠ 0 := by omega
  have hcop : a.Coprime b := (Nat.coprime_ordCompl hq hm0).pow_left _
  have hqdvd : q ∣ a := Nat.dvd_ordProj_of_dvd hm0 hq (Nat.minFac_dvd m)
  have ha_pos : 0 < a := Nat.ordProj_pos m q
  have hb_pos : 0 < b := Nat.ordCompl_pos q hm0
  have ha1 : 1 < a := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd ha_pos hqdvd)
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    rw [hb1, mul_one] at hab
    exact hm (isPrimePow_of_minFac_pow_factorization_eq hab hm1.ne')
  have hb1 : 1 < b := by omega
  have ha_lt : a < m := by
    rw [← hab]
    exact lt_mul_of_one_lt_right ha_pos hb1
  have hb_lt : b < m := by
    rw [← hab]
    exact lt_mul_of_one_lt_left hb_pos ha1
  exact ⟨a, b, hcop, ha1, ha_lt, hb1, hb_lt, hab⟩

/-- If `q ≥ 2` and `f(q ^ k) = 0`, then `f(q ^ (k + 1)) = 0`. -/
private lemma map_pow_succ_eq_zero_of_map_pow_eq_zero {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {q k : ℕ} (hq : 2 ≤ q) (hfk : f (q ^ k) = 0) :
    f (q ^ (k + 1)) = 0 := by
  have hpos1 : 0 < q ^ (k + 1) := pow_pos (by omega) _
  have hpos2 : 0 < q ^ k := pow_pos (by omega) _
  have hquad := hcomm (q ^ (k + 1)) (q ^ k) hpos1 hpos2
  have hid :
      (q ^ (k + 1)) ^ 2 + (q ^ k) ^ 2 - q ^ (k + 1) * q ^ k =
        (q ^ k) ^ 2 * (q ^ 2 + 1 - q) := by
    rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul]
    have hsub : ((q ^ 2 + 1 - q : ℕ) : ℤ) = (q : ℤ) ^ 2 - q + 1 := by
      rw [Nat.cast_sub (by nlinarith : q ≤ q ^ 2 + 1)]
      push_cast
      ring
    push_cast
    rw [hsub]
    ring
  have hcop_base : q.Coprime (q ^ 2 + 1 - q) := by
    have hrew : q ^ 2 + 1 - q = q * (q - 1) + 1 := by
      rw [← Nat.cast_inj (R := ℤ), Nat.cast_sub (by nlinarith : q ≤ q ^ 2 + 1)]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      ring
    rw [hrew]
    refine Nat.coprime_of_dvd' fun d _ hdq hdsum ↦ ?_
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdq (q - 1))).mp hdsum
  have hcop : ((q ^ k) ^ 2).Coprime (q ^ 2 + 1 - q) :=
    (hcop_base.pow_left k).pow_left 2
  have hsq : f ((q ^ k) ^ 2) = 0 := by
    rw [map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm, hfk, zero_pow (by decide)]
  rw [hid, hf.map_mul_of_coprime hcop, hsq, zero_mul, hfk] at hquad
  have hpow2 : f (q ^ (k + 1)) ^ 2 = 0 := by linear_combination -hquad
  exact sq_eq_zero_iff.mp hpow2

/-- When `f(2) = 1` and `f` vanishes at some positive integer, the least positive zero of `f` is a
prime `p ≥ 5`. -/
private lemma exists_min_zero_prime {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 1) (hex : ∃ s : ℕ, 0 < s ∧ f s = 0) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ f p = 0 := by
  classical
  let p : ℕ := Nat.find hex
  have hp_spec : 0 < p ∧ f p = 0 := Nat.find_spec hex
  have hp_pos : 0 < p := hp_spec.1
  have hfp : f p = 0 := hp_spec.2
  have hp_min : ∀ m : ℕ, 0 < m → m < p → f m ≠ 0 := by
    intro m hm hlt hfm
    exact Nat.find_min hex hlt ⟨hm, hfm⟩
  have hf1 : f 1 = 1 := hf.map_one
  have hf3 : f 3 = 1 := by
    have h := hcomm 1 2 (by decide) (by decide)
    norm_num [hf1, hf2] at h
    exact h
  have hf4 : f 4 = 1 := by
    have h := map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm 2
    norm_num [hf2] at h
    exact h
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp_le4 : p ≤ 4 := by omega
    interval_cases p
    · simp [hf1] at hfp
    · simp [hf2] at hfp
    · simp [hf3] at hfp
    · simp [hf4] at hfp
  have hppow : IsPrimePow p := by
    by_contra hnot
    obtain ⟨a, b, hcop, ha1, ha_lt, hb1, hb_lt, hab⟩ :=
      exists_coprime_factor_of_not_isPrimePow (by omega : 1 < p) hnot
    have hmul : f a * f b = 0 := by
      rw [← hf.map_mul_of_coprime hcop, hab, hfp]
    rcases mul_eq_zero.mp hmul with hfa | hfb
    · exact hp_min a (by omega) ha_lt hfa
    · exact hp_min b (by omega) hb_lt hfb
  obtain ⟨q, e, hq, he, hqe⟩ := (isPrimePow_nat_iff p).mp hppow
  have hp_prime : p.Prime := by
    rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
    · exfalso
      have hm : 1 ≤ m := by omega
      have hsq : f (q ^ m) ^ 2 = 0 := by
        rw [← map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm]
        have hpow : (q ^ m) ^ 2 = p := by
          rw [← hqe]
          ring
        rw [hpow, hfp]
      have hfqm : f (q ^ m) = 0 := sq_eq_zero_iff.mp hsq
      have hlt : q ^ m < p := by
        rw [← hqe]
        exact Nat.pow_lt_pow_right hq.one_lt (by omega)
      exact hp_min (q ^ m) (pow_pos hq.pos m) hlt hfqm
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [mul_zero, zero_add, pow_one] at hqe
        exact hqe ▸ hq
      · exfalso
        have hsucc : f (q ^ (2 * m + 2)) = 0 :=
          map_pow_succ_eq_zero_of_map_pow_eq_zero hf hcomm hq.two_le (hqe ▸ hfp)
        have hsq : f (q ^ (m + 1)) ^ 2 = 0 := by
          rw [← map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm]
          have hpow : (q ^ (m + 1)) ^ 2 = q ^ (2 * m + 2) := by ring
          rw [hpow, hsucc]
        have hfqm : f (q ^ (m + 1)) = 0 := sq_eq_zero_iff.mp hsq
        have hlt : q ^ (m + 1) < p := by
          rw [← hqe]
          exact Nat.pow_lt_pow_right hq.one_lt (by omega)
        exact hp_min (q ^ (m + 1)) (pow_pos hq.pos _) hlt hfqm
  exact ⟨p, hp_prime, hp5, hfp⟩

/-- When `p` is prime and `f(p) = 0`, `f` vanishes on every multiple of `p`. -/
private lemma map_eq_zero_of_dvd {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {p : ℕ} (hp : p.Prime) (hfp : f p = 0) {m : ℕ} (hm : p ∣ m) :
    f m = 0 := by
  have hpow : ∀ k : ℕ, 1 ≤ k → f (p ^ k) = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hfp
      · exact map_pow_succ_eq_zero_of_map_pow_eq_zero hf hcomm hp.two_le (ih hkpos)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · let a : ℕ := ordProj[p] m
    let b : ℕ := ordCompl[p] m
    have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm_pos.ne').pow_left _
    have hdvd_a : p ∣ a := Nat.dvd_ordProj_of_dvd hm_pos.ne' hp hm
    have hexp : 1 ≤ m.factorization p := by
      by_contra h0
      have hfz : m.factorization p = 0 := by omega
      have h1 : a = 1 := by simp [a, hfz]
      rw [h1] at hdvd_a
      exact hp.not_dvd_one hdvd_a
    rw [← hab, hf.map_mul_of_coprime hcop, hpow (m.factorization p) hexp, zero_mul]

/-- When `p` is prime and `f` vanishes on multiples of `p`, every positive `n` not divisible by `p`
satisfies `f(n) = 1` or `f(n) = -1`. -/
private lemma map_eq_one_or_neg_one_of_not_dvd {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 1) {p : ℕ} (hp : p.Prime) (hfp_dvd : ∀ m : ℕ, p ∣ m → f m = 0)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) :
    f n = 1 ∨ f n = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  let k₀ : ℕ := ((1 - (n : ZMod p)) * ((n : ZMod p) ^ 2)⁻¹).val + p
  let m : ℕ := 1 + k₀ * n
  have hm_pos : 0 < m := by omega
  have hcop : n.Coprime m := by
    refine Nat.coprime_of_dvd' fun q _ hqn hqm ↦ ?_
    dsimp [m] at hqm
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hqn k₀)).mp hqm
  have hn_ne : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hpn
  have hn2_ne : (n : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  have hk0 : (k₀ : ZMod p) = (1 - (n : ZMod p)) * ((n : ZMod p) ^ 2)⁻¹ := by
    dsimp [k₀]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hnm_zmod : ((n * m : ℕ) : ZMod p) = 1 := by
    dsimp [m]
    push_cast
    rw [hk0]
    calc
      (n : ZMod p) * (1 + (1 - (n : ZMod p)) * ((n : ZMod p) ^ 2)⁻¹ * (n : ZMod p))
          = (n : ZMod p) + (1 - (n : ZMod p)) * (((n : ZMod p) ^ 2)⁻¹ * (n : ZMod p) ^ 2) := by
            ring
      _ = (n : ZMod p) + (1 - (n : ZMod p)) * 1 := by rw [inv_mul_cancel₀ hn2_ne]
      _ = 1 := by ring
  have hp_lt_m : p < m := by
    have hk0_ge : p ≤ k₀ := by
      dsimp [k₀]
      omega
    have hkn : p ≤ k₀ * n := le_trans hk0_ge (Nat.le_mul_of_pos_right k₀ hn)
    dsimp [m]
    omega
  have hp_lt_nm : p < n * m := lt_of_lt_of_le hp_lt_m (Nat.le_mul_of_pos_left m hn)
  have hnm_pos : 1 ≤ n * m := Nat.mul_pos hn hm_pos
  have hdvd_pred : p ∣ (n * m - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hnm_pos, Nat.cast_one, hnm_zmod, sub_self]
  rcases hdvd_pred with ⟨ℓ, hℓ⟩
  have hℓ_pos : 0 < ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    rw [hℓ0, mul_zero] at hℓ
    omega
  have hnm_eq : n * m = p * ℓ + 1 := by omega
  have hpred_zero : f (p * ℓ) = 0 := hfp_dvd (p * ℓ) (dvd_mul_right p ℓ)
  have hpred_ne1 : f (p * ℓ) ≠ 1 := by
    rw [hpred_zero]
    norm_num
  have hsucc1 : f (n * m) = 1 := by
    rw [hnm_eq]
    have hdich :=
      (eq_one_or_map_succ_eq_add_one hf hcomm (mul_pos hp.pos hℓ_pos)).resolve_left hpred_ne1
    rw [hdich, hpred_zero, zero_add]
  have hmul1 : f n * f m = 1 := by
    rw [← hf.map_mul_of_coprime hcop, hsucc1]
  obtain ⟨d₁, hd₁⟩ := exists_nat_eq_one_sub_of_map_two_eq_one hf hcomm hf2 hn
  obtain ⟨d₂, hd₂⟩ := exists_nat_eq_one_sub_of_map_two_eq_one hf hcomm hf2 hm_pos
  have hcast : (((1 - (d₁ : ℤ)) * (1 - (d₂ : ℤ)) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [← hd₁, ← hd₂, hmul1]
  have hint : (1 - (d₁ : ℤ)) * (1 - (d₂ : ℤ)) = 1 := Int.cast_injective hcast
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hint with h1 | h1
  · left
    rw [hd₁]
    exact_mod_cast h1
  · right
    rw [hd₁]
    exact_mod_cast h1

/-- If `f` vanishes on multiples of a prime `p ≥ 5` and takes values in `{1, -1}` outside `pℕ`,
then `p ≡ 2 [MOD 3]`. -/
private lemma prime_modEq_two_of_map_pm_one {f : ArithmeticFunction ℂ}
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hfp : f p = 0)
    (hpm : ∀ n : ℕ, 0 < n → ¬ p ∣ n → f n = 1 ∨ f n = -1) :
    p ≡ 2 [MOD 3] := by
  by_contra hp3
  obtain ⟨x, y, hx, hy, hxy⟩ := (exists_pos_sq_add_sq_sub_mul_eq_prime_iff hp).mpr hp3
  have hcast : (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 = (p : ℤ) := by
    rw [← intCast_sq_add_sq_sub_mul, hxy]
  have hpx : ¬ p ∣ x := by
    rintro ⟨a, rfl⟩
    have ha : 1 ≤ a := Nat.pos_of_mul_pos_left hx
    have hpx_le : (p : ℤ) ≤ (p * a : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right p ha
    have h4 : 4 * (p : ℤ) = (2 * (y : ℤ) - ((p * a : ℕ) : ℤ)) ^ 2 + 3 * ((p * a : ℕ) : ℤ) ^ 2 := by
      linear_combination -4 * hcast
    have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    nlinarith [sq_nonneg (2 * (y : ℤ) - ((p * a : ℕ) : ℤ))]
  have hpy : ¬ p ∣ y := by
    rintro ⟨b, rfl⟩
    have hb : 1 ≤ b := Nat.pos_of_mul_pos_left hy
    have hpy_le : (p : ℤ) ≤ (p * b : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right p hb
    have h4 : 4 * (p : ℤ) = (2 * (x : ℤ) - ((p * b : ℕ) : ℤ)) ^ 2 + 3 * ((p * b : ℕ) : ℤ) ^ 2 := by
      linear_combination -4 * hcast
    have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    nlinarith [sq_nonneg (2 * (x : ℤ) - ((p * b : ℕ) : ℤ))]
  have hquad := hcomm x y hx hy
  rw [hxy, hfp] at hquad
  rcases hpm x hx hpx with hx1 | hx1 <;> rcases hpm y hy hpy with hy1 | hy1 <;>
    · rw [hx1, hy1] at hquad
      norm_num at hquad

/-- If `f(k) ∈ {1, -1}` and `f(k + 1) ∈ {1, -1}` for a positive integer `k`, then `f(k) = 1`. -/
private lemma map_eq_one_of_not_dvd_pair {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {p k : ℕ} (hk : 0 < k) (hpk : ¬ p ∣ k) (hpk1 : ¬ p ∣ (k + 1))
    (hpm : ∀ n : ℕ, 0 < n → ¬ p ∣ n → f n = 1 ∨ f n = -1) :
    f k = 1 := by
  rcases hpm k hk hpk with h1 | hneg
  · exact h1
  · exfalso
    have hne : f k ≠ 1 := by
      rw [hneg]
      norm_num
    have hdich := (eq_one_or_map_succ_eq_add_one hf hcomm hk).resolve_left hne
    rw [hneg, neg_add_cancel] at hdich
    rcases hpm (k + 1) (Nat.succ_pos k) hpk1 with h2 | h2 <;>
      · rw [h2] at hdich
        norm_num at hdich

/-- Under the `f(2) = 1` branch with prime zero `p ≥ 5`, `f(n) = 1` for all `0 < n < p`. -/
private lemma map_eq_one_of_pos_of_lt {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : ∀ n : ℕ, 0 < n → ¬ p ∣ n → f n = 1 ∨ f n = -1)
    {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    f n = 1 := by
  have hle_pred : ∀ m : ℕ, 0 < m → m ≤ p - 2 → f m = 1 := by
    intro m hm hmp
    exact map_eq_one_of_not_dvd_pair hf hcomm hm (Nat.not_dvd_of_pos_of_lt hm (by omega))
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (by omega)) hpm
  by_cases hlt : n ≤ p - 2
  · exact hle_pred n hn hlt
  · have hn_eq : n = p - 1 := by omega
    subst hn_eq
    by_cases hpow : IsPrimePow (p - 1)
    · obtain ⟨q, k, hq, _hk, hqk⟩ := (isPrimePow_nat_iff (p - 1)).mp hpow
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have h2_dvd : 2 ∣ q ^ k := by
        rw [hqk]
        omega
      have hq_eq : q = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
          (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd)).symm
      subst hq_eq
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hsq_eq : p - 1 = (2 ^ m) ^ 2 := by
          rw [← hqk]
          ring
        have h2m_pos : 0 < 2 ^ m := pow_pos (by decide) m
        have h2m_le : 2 ^ m ≤ (2 ^ m) ^ 2 := by
          rw [sq]
          exact Nat.le_mul_self (2 ^ m)
        have h2m_lt : 2 ^ m < p := by omega
        have h2m_pm := hpm (2 ^ m) h2m_pos (Nat.not_dvd_of_pos_of_lt h2m_pos h2m_lt)
        rw [hsq_eq, map_sq_eq_sq_of_map_sq_sub_mul_add_sq hcomm]
        rcases h2m_pm with h1 | h1 <;> simp [h1]
      · exfalso
        have hp_eq : p = 2 ^ (2 * m + 1) + 1 := by omega
        have h3_zmod : (p : ZMod 3) = 0 := by
          rw [hp_eq]
          push_cast
          rw [pow_succ, pow_mul]
          have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
          rw [h2sq, one_pow, one_mul]
          decide
        have hdvd3 : 3 ∣ p := (ZMod.natCast_eq_zero_iff p 3).mp h3_zmod
        have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd3
        omega
    · obtain ⟨a, b, hcop, ha1, ha_lt, hb1, hb_lt, hab⟩ :=
        exists_coprime_factor_of_not_isPrimePow (by omega : 1 < p - 1) hpow
      rw [← hab, hf.map_mul_of_coprime hcop, hle_pred a (by omega) (by omega),
        hle_pred b (by omega) (by omega), one_mul]

/-- Under the `f(2) = 1` branch with prime zero `p ≥ 5`, `f(n) = 1` for every positive `n` not
divisible by `p`. -/
private lemma map_eq_one_of_not_dvd {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : ∀ n : ℕ, 0 < n → ¬ p ∣ n → f n = 1 ∨ f n = -1)
    (hlt : ∀ n : ℕ, 0 < n → n < p → f n = 1)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) :
    f n = 1 := by
  rcases hpm n hn hpn with h1 | hneg
  · exact h1
  · exfalso
    have hp_lt_n : p < n := by
      by_contra hle
      have hlt_n : n < p := lt_of_le_of_ne (by omega) fun h ↦ hpn (h ▸ dvd_refl p)
      have h1 := hlt n hn hlt_n
      rw [h1] at hneg
      norm_num at hneg
    have hpdvd_succ : p ∣ (n + 1) := by
      by_contra hndvd
      have h1 := map_eq_one_of_not_dvd_pair hf hcomm hn hpn hndvd hpm
      rw [h1] at hneg
      norm_num at hneg
    have : Fact p.Prime := ⟨hp⟩
    have hn_zmod : (n : ZMod p) = -1 := by
      have hz : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (n + 1) p).mpr hpdvd_succ
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h3_ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hp_not_pred : ¬ p ∣ (n - 1) := by
      intro hdvd
      have hz : ((n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (n - 1) p).mpr hdvd
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hn_zmod] at hz
      exact h2_ne (by linear_combination -hz)
    have hp_not_prod : ¬ p ∣ ((n - 1) * n) := by
      intro hdvd
      have hz : (((n - 1) * n : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff ((n - 1) * n) p).mpr hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hn_zmod] at hz
      exact h2_ne (by linear_combination hz)
    have hp_not_prod_succ : ¬ p ∣ ((n - 1) * n + 1) := by
      intro hdvd
      have hz : (((n - 1) * n + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff ((n - 1) * n + 1) p).mpr hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hn_zmod] at hz
      exact h3_ne (by linear_combination hz)
    have hpred1 : f (n - 1) = 1 := by
      refine map_eq_one_of_not_dvd_pair hf hcomm (by omega : 0 < n - 1) hp_not_pred ?_ hpm
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hprod1 : f ((n - 1) * n) = 1 :=
      map_eq_one_of_not_dvd_pair hf hcomm (Nat.mul_pos (by omega) hn) hp_not_prod
        hp_not_prod_succ hpm
    have hcop : (n - 1).Coprime n :=
      (Nat.coprime_self_sub_left (by omega : 1 ≤ n)).mpr (Nat.coprime_one_left n)
    rw [hf.map_mul_of_coprime hcop, hpred1, hneg, one_mul] at hprod1
    norm_num at hprod1

/-- If a multiplicative arithmetic function commuting with $x^2 - x y + y^2$ satisfies $f(2) = 1$,
then either $f = \zeta$ or $f = \mathrm{nonDvdIndicator}\ p$ for some prime
$p \equiv 2 \pmod{3}$. -/
lemma eq_zeta_or_nonDvdIndicator_of_map_two_eq_one {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2)
    (hf2 : f 2 = 1) :
    f = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ∨
      ∃ p : ℕ, p.Prime ∧ p ≡ 2 [MOD 3] ∧ f = nonDvdIndicator p := by
  by_cases hex : ∃ s : ℕ, 0 < s ∧ f s = 0
  · right
    obtain ⟨p, hp, hp5, hfp⟩ := exists_min_zero_prime hf hcomm hf2 hex
    have hfp_dvd : ∀ m : ℕ, p ∣ m → f m = 0 :=
      fun _ hm ↦ map_eq_zero_of_dvd hf hcomm hp hfp hm
    have hpm : ∀ n : ℕ, 0 < n → ¬ p ∣ n → f n = 1 ∨ f n = -1 :=
      fun _ hn hpn ↦ map_eq_one_or_neg_one_of_not_dvd hf hcomm hf2 hp hfp_dvd hn hpn
    have hp3 : p ≡ 2 [MOD 3] := prime_modEq_two_of_map_pm_one hcomm hp hp5 hfp hpm
    have hlt : ∀ n : ℕ, 0 < n → n < p → f n = 1 :=
      fun _ hn hnp ↦ map_eq_one_of_pos_of_lt hf hcomm hp hp5 hpm hn hnp
    have hnot_dvd : ∀ n : ℕ, 0 < n → ¬ p ∣ n → f n = 1 :=
      fun _ hn hpn ↦ map_eq_one_of_not_dvd hf hcomm hp hp5 hpm hlt hn hpn
    refine ⟨p, hp, hp3, ?_⟩
    ext n
    rw [nonDvdIndicator_apply]
    by_cases hpn : p ∣ n
    · simp [hpn, hfp_dvd n hpn]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hpn (h0 ▸ dvd_zero p)
      simp [hpn, hnot_dvd n hn0 hpn]
  · left
    push Not at hex
    exact eq_zeta_of_map_two_eq_one_of_forall_ne_zero hf hcomm hf2 hex

/-! ### Main classification theorem -/

/-- A multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ satisfies
$f(x^2 - x y + y^2) = f(x)^2 - f(x) f(y) + f(y)^2$ on positive integers if and only if $f$ is
the identity arithmetic function, the constant-$1$ arithmetic function $\zeta$, or
`nonDvdIndicator p` for some prime $p \equiv 2 \pmod{3}$. -/
theorem map_sq_sub_mul_add_sq_iff {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) :
    (∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2) ↔
      f = (ArithmeticFunction.id : ArithmeticFunction ℂ) ∨
        f = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ∨
        ∃ p : ℕ, p.Prime ∧ p ≡ 2 [MOD 3] ∧ f = nonDvdIndicator p := by
  constructor
  · intro hcomm
    rcases map_two_cases_of_map_sq_sub_mul_add_sq hf hcomm with hf2 | hf2 | hf2
    · right
      right
      exact ⟨2, Nat.prime_two, by decide, eq_nonDvdIndicator_two_of_map_two_eq_zero hf hcomm hf2⟩
    · right
      exact eq_zeta_or_nonDvdIndicator_of_map_two_eq_one hf hcomm hf2
    · left
      exact eq_id_of_map_two_eq_two hf hcomm hf2
  · rintro (rfl | rfl | ⟨p, hp, hp3, rfl⟩) x y _ _
    · exact map_sq_sub_mul_add_sq_id x y
    · exact map_sq_sub_mul_add_sq_zeta x y
    · exact map_sq_sub_mul_add_sq_nonDvdIndicator hp hp3 x y

/-- An arithmetic function $f : \mathbb{N} \to \mathbb{C}$ is multiplicative and commutes with
$x^2 - x y + y^2$ on positive integers if and only if $f$ is the identity arithmetic function,
the constant-$1$ arithmetic function $\zeta$, or `nonDvdIndicator p` for some prime
$p \equiv 2 \pmod{3}$. -/
theorem isMultiplicative_and_map_sq_sub_mul_add_sq_iff {f : ArithmeticFunction ℂ} :
    (f.IsMultiplicative ∧ ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + y ^ 2 - x * y) = f x ^ 2 - f x * f y + f y ^ 2) ↔
      f = (ArithmeticFunction.id : ArithmeticFunction ℂ) ∨
        f = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ∨
        ∃ p : ℕ, p.Prime ∧ p ≡ 2 [MOD 3] ∧ f = nonDvdIndicator p := by
  constructor
  · rintro ⟨hf, hcomm⟩
    exact (map_sq_sub_mul_add_sq_iff hf).mp hcomm
  · rintro (rfl | rfl | ⟨p, hp, hp3, rfl⟩)
    · exact ⟨ArithmeticFunction.isMultiplicative_id.natCast,
        fun x y _ _ ↦ map_sq_sub_mul_add_sq_id x y⟩
    · exact ⟨ArithmeticFunction.isMultiplicative_zeta.natCast,
        fun x y _ _ ↦ map_sq_sub_mul_add_sq_zeta x y⟩
    · exact ⟨isMultiplicative_nonDvdIndicator hp,
        fun x y _ _ ↦ map_sq_sub_mul_add_sq_nonDvdIndicator hp hp3 x y⟩

end Papers.arxiv_2202_10653
