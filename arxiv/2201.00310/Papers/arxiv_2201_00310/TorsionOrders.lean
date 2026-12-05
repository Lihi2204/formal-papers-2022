module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2201_00310.Curve

import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
# Absence of Rational Torsion Points of Orders 2, 3, 5, and 7

This module formalizes Lemmas `\ref{l2}`, `\ref{l3}`, `\ref{l5}`, and `\ref{l7}` of Section 3 of
`arXiv:2201.00310v1` under standard Lean axioms for the rational elliptic curve family
`familyCurveRat m p q : y^2 = x^3 - m^2 x + (p * q)^2`.

## Main declarations

* `two_nsmul_ne_zero_of_ne_zero`, `no_point_order_two` (Lemma `\ref{l2}`): for odd distinct
  primes `p ≠ q` and `¬ (4 : ℤ) ∣ m`, `C_m(ℚ)` has no rational point of order `2`.
* `three_nsmul_ne_zero_of_ne_zero`, `no_point_order_three`, `no_point_order_three_of_mod_64`
  (Lemma `\ref{l3}`): for odd primes `p, q` not dividing `m` with `m % 4 = 2` (in particular
  `m % 64 = 2`), `C_m(ℚ)` has no rational point of order `3`.
* `five_nsmul_ne_zero_of_ne_zero`, `no_point_order_five`, `no_point_order_five_of_mod_4`,
  `no_point_order_five_of_mod_64` (Lemma `\ref{l5}`): for odd primes `p, q` and `2 ∣ m`,
  `C_m(ℚ)` has no rational point of order `5`.
* `seven_nsmul_ne_zero_of_ne_zero`, `no_point_order_seven`, `no_point_order_seven_of_mod_4`,
  `no_point_order_seven_of_mod_64` (Lemma `\ref{l7}`): for odd primes `p, q` and `2 ∣ m`,
  `C_m(ℚ)` has no rational point of order `7`.

## Source correspondence

* Lemma `\ref{l2}` (`main.tex`, Section 3): `two_nsmul_ne_zero_of_ne_zero`, `no_point_order_two`.
* Lemma `\ref{l3}` (`main.tex`, Section 3): `three_nsmul_ne_zero_of_ne_zero`,
  `no_point_order_three`, `no_point_order_three_of_mod_64`.
* Lemma `\ref{l5}` (`main.tex`, Section 3): `five_nsmul_ne_zero_of_ne_zero`,
  `no_point_order_five`, `no_point_order_five_of_mod_4`, `no_point_order_five_of_mod_64`.
* Lemma `\ref{l7}` (`main.tex`, Section 3): `seven_nsmul_ne_zero_of_ne_zero`,
  `no_point_order_seven`, `no_point_order_seven_of_mod_4`, `no_point_order_seven_of_mod_64`.

## Formalization notes

The proofs of Lemma 3.2, Lemma 3.3, and Lemma 3.4 avoid the false intermediate congruences
in the preprint (such as reducing (3.6) modulo `12` or (3.13) modulo `4` when `x` is even),
using instead a 3-adic/factorization descent for order `3` and 2-adic valuation of the
division polynomials `preΨ' 5` and `preΨ' 7` for orders `5` and `7`.
-/

public section

namespace Papers.arxiv_2201_00310

section Helpers

private theorem isInteger_of_torsion_aux {m p q : ℤ} {W : WeierstrassCurve ℚ}
    (hW : W = (familyCurve m p q).baseChange ℚ) {x y : ℚ}
    {hns : W.toAffine.Nonsingular x y}
    (htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns)) :
    ∃ x₀ y₀ : ℤ, (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y := by
  subst hW
  have _ : (familyCurve m p q).IsCharNeTwoNF :=
    ⟨familyCurve_a₁ m p q, familyCurve_a₃ m p q⟩
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := WeierstrassCurve.isInteger_of_torsion hns htor
  exact ⟨x₀, y₀, by simpa using hx₀, by simpa using hy₀⟩

private theorem isInteger_of_nsmul_eq_zero {m : ℤ} {p q n : ℕ} (hn : n ≠ 0) {x y : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    (hnP : n • (WeierstrassCurve.Affine.Point.some x y hns) = 0) :
    ∃ x₀ y₀ : ℤ, (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y ∧
      y₀ ^ 2 = x₀ ^ 3 - m ^ 2 * x₀ + (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
  have htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hnP⟩
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ :=
    isInteger_of_torsion_aux (familyCurveRat_def m p q) htor
  have heq := (equation_familyCurveRat_iff m p q x y).mp hns.left
  rw [← hx₀, ← hy₀] at heq
  refine ⟨x₀, y₀, hx₀, hy₀, ?_⟩
  exact_mod_cast heq

private theorem int_sq_mod_eight_cases (a : ℤ) :
    (a % 4 = 0 ∧ a ^ 2 % 8 = 0) ∨
      ((a % 4 = 1 ∨ a % 4 = 3) ∧ a ^ 2 % 8 = 1) ∨
      (a % 4 = 2 ∧ a ^ 2 % 8 = 4) := by
  let q : ℤ := a / 4
  have hr : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · have hq : a = 4 * q := by omega
    have hsq : a ^ 2 = 8 * (2 * q ^ 2) := by rw [hq]; ring
    exact Or.inl ⟨hr, by omega⟩
  · have hq : a = 4 * q + 1 := by omega
    have hsq : a ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hq]; ring
    exact Or.inr (Or.inl ⟨Or.inl hr, by omega⟩)
  · have hq : a = 4 * q + 2 := by omega
    have hsq : a ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hq]; ring
    exact Or.inr (Or.inr ⟨hr, by omega⟩)
  · have hq : a = 4 * q + 3 := by omega
    have hsq : a ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hq]; ring
    exact Or.inr (Or.inl ⟨Or.inr hr, by omega⟩)

private theorem int_sq_mod_eight (a : ℤ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  rcases int_sq_mod_eight_cases a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

private theorem int_odd_sq_mod_eight {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  rcases int_sq_mod_eight_cases a with ⟨h4, _⟩ | ⟨_, h8⟩ | ⟨h4, _⟩ <;> omega

private theorem four_dvd_of_eight_dvd_sq {a : ℤ} (h : (8 : ℤ) ∣ a ^ 2) : (4 : ℤ) ∣ a := by
  have h0 : a ^ 2 % 8 = 0 := Int.emod_eq_zero_of_dvd h
  rcases int_sq_mod_eight_cases a with ⟨h4, _⟩ | ⟨_, h8⟩ | ⟨_, h8⟩
  · exact ⟨a / 4, by omega⟩
  · omega
  · omega

private theorem nat_odd_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | h
  · exact absurd rfl hp2
  · exact h

private theorem nat_odd_sq_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have hz := int_odd_sq_mod_eight (a := (n : ℤ)) (by omega)
  exact_mod_cast hz

private theorem nat_pow_odd_mod_two {a : ℕ} (ha : a % 2 = 1) (k : ℕ) : a ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha]

private theorem isSquare_of_mul_sq_eq_sq {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * b ^ 2 = c ^ 2) : IsSquare a := by
  rw [Nat.isSquare_iff_even_factorization]
  intro r _
  have hfac := congrArg (fun n ↦ n.factorization r) h
  rw [Nat.factorization_mul ha (pow_ne_zero 2 hb), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  refine ⟨c.factorization r - b.factorization r, ?_⟩
  omega

private theorem isSquare_of_sq_mul {c a : ℕ} (hc : c ≠ 0) (h : IsSquare (c ^ 2 * a)) :
    IsSquare a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  rw [Nat.isSquare_iff_even_factorization] at h ⊢
  intro r hr
  have hfac := h r hr
  rw [Nat.factorization_mul (pow_ne_zero 2 hc) ha, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  rcases hfac with ⟨t, ht⟩
  refine ⟨t - c.factorization r, ?_⟩
  omega

private theorem dvd_of_sq_dvd_sq {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact dvd_zero a
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using h
  rw [← Nat.factorization_le_iff_dvd ha hb]
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)).mpr h
  intro r
  have hr := hle r
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hr
  omega

private theorem coprime_mul_split {A B M R : ℕ} (hAB : A.Coprime B) (hM : M ≠ 0) (hR : R ≠ 0)
    (heq : A * B = M * R) :
    ∃ c₁ c₂ e₁ e₂ : ℕ, A = c₁ * e₁ ∧ B = c₂ * e₂ ∧ c₁ * c₂ = M ∧ e₁ * e₂ = R ∧
      c₁.Coprime c₂ ∧ e₁.Coprime e₂ := by
  obtain ⟨c₁, e₁, hc₁M, he₁R, rfl⟩ := Nat.dvd_mul.mp (⟨B, heq.symm⟩ : A ∣ M * R)
  obtain ⟨c₂, e₂, hc₂M, he₂R, rfl⟩ := Nat.dvd_mul.mp (⟨c₁ * e₁, by linarith⟩ : B ∣ M * R)
  have hc₁c₂ : c₁.Coprime c₂ :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right c₁ e₁)
      (Nat.Coprime.coprime_dvd_right (dvd_mul_right c₂ e₂) hAB)
  have he₁e₂ : e₁.Coprime e₂ :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left e₁ c₁)
      (Nat.Coprime.coprime_dvd_right (dvd_mul_left e₂ c₂) hAB)
  have hcM : c₁ * c₂ ∣ M := hc₁c₂.mul_dvd_of_dvd_of_dvd hc₁M hc₂M
  have heR : e₁ * e₂ ∣ R := he₁e₂.mul_dvd_of_dvd_of_dvd he₁R he₂R
  have hleM : c₁ * c₂ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hcM
  have hleR : e₁ * e₂ ≤ R := Nat.le_of_dvd (Nat.pos_of_ne_zero hR) heR
  have hprod : (c₁ * c₂) * (e₁ * e₂) = M * R := by linarith
  have hc_pos : 0 < c₁ * c₂ := by
    by_contra h0
    have h0' : c₁ * c₂ = 0 := by omega
    rw [h0', zero_mul] at hprod
    exact mul_ne_zero hM hR hprod.symm
  have he_pos : 0 < e₁ * e₂ := by
    by_contra h0
    have h0' : e₁ * e₂ = 0 := by omega
    rw [h0', mul_zero] at hprod
    exact mul_ne_zero hM hR hprod.symm
  have hc_eq : c₁ * c₂ = M := by nlinarith
  have he_eq : e₁ * e₂ = R := by nlinarith
  exact ⟨c₁, c₂, e₁, e₂, rfl, rfl, hc_eq, he_eq, hc₁c₂, he₁e₂⟩

private theorem no_order_of_nsmul_ne_zero {m : ℤ} {p q n : ℕ} (hn : n ≠ 1)
    (hnsmul : ∀ P : (familyCurveRat m p q).toAffine.Point, P ≠ 0 → n • P ≠ 0)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ n := by
  intro hord
  have hP : P ≠ 0 := by
    intro h0
    subst h0
    simp only [addOrderOf_zero] at hord
    exact hn hord.symm
  have hnP : n • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  exact hnsmul P hP hnP

end Helpers

section OrderTwo

private theorem orderTwo_odd_prime_dvd_sq_case {m : ℤ} {r t : ℕ} (hr : r.Prime) (ht : t.Prime)
    (hrt : r ≠ t) {d d₂' s : ℤ} (hs : s = 1 ∨ s = -1) (hrd : (r : ℤ) ∣ d)
    (hd₂' : d₂' ∣ (t : ℤ) ^ 2) (hm_eq : m ^ 2 = d ^ 2 + s * ((r : ℤ) * d₂')) : False := by
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hrm2 : (r : ℤ) ∣ m ^ 2 := by
    rw [hm_eq]
    exact dvd_add (dvd_pow hrd (by decide)) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hrm : (r : ℤ) ∣ m := (hr_int.dvd_or_dvd (by simpa [sq] using hrm2)).elim id id
  have hr2m2 : (r : ℤ) ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hrm 2
  have hr2d2 : (r : ℤ) ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hrd 2
  have hr2_rhs : (r : ℤ) ^ 2 ∣ s * ((r : ℤ) * d₂') := by
    have : s * ((r : ℤ) * d₂') = m ^ 2 - d ^ 2 := by linear_combination -hm_eq
    rw [this]
    exact dvd_sub hr2m2 hr2d2
  have hr2_prod : (r : ℤ) ^ 2 ∣ (r : ℤ) * (s * d₂') := by
    have heq : (r : ℤ) * (s * d₂') = s * ((r : ℤ) * d₂') := by ring
    rwa [heq]
  have hr_pos : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr.ne_zero
  have hrd₂' : (r : ℤ) ∣ s * d₂' := by
    rw [sq] at hr2_prod
    exact (mul_dvd_mul_iff_left hr_pos).mp hr2_prod
  have hrd₂'' : (r : ℤ) ∣ d₂' := by
    rcases hs with rfl | rfl <;> simpa using hrd₂'
  have hrd_t2 : (r : ℤ) ∣ (t : ℤ) ^ 2 := dvd_trans hrd₂'' hd₂'
  have hrd_t : (r : ℤ) ∣ (t : ℤ) := (hr_int.dvd_or_dvd (by simpa [sq] using hrd_t2)).elim id id
  have hnat : r ∣ t := Int.natCast_dvd_natCast.mp hrd_t
  exact hrt (((Nat.dvd_prime ht).mp hnat).resolve_left hr.ne_one)

/-- For odd distinct primes `p ≠ q` and `¬ (4 : ℤ) ∣ m`, doubling any nonzero rational point on
`familyCurveRat m p q` never yields `0`. -/
theorem two_nsmul_ne_zero_of_ne_zero {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    {P : (familyCurveRat m p q).toAffine.Point} (hP : P ≠ 0) :
    2 • P ≠ 0 := by
  intro h2
  cases P with
  | zero => exact absurd rfl hP
  | some x y hns =>
    have hy : y = 0 := (two_nsmul_some_eq_zero_iff hns).mp h2
    obtain ⟨x₀, y₀, _, hy₀, heq⟩ :=
      isInteger_of_nsmul_eq_zero (by decide : (2 : ℕ) ≠ 0) h2
    have hy₀0 : y₀ = 0 := by exact_mod_cast hy₀.trans hy
    have hprod : x₀ * (m ^ 2 - x₀ ^ 2) = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
      rw [hy₀0] at heq
      linear_combination heq
    let d : ℕ := x₀.natAbs
    have hd_dvd_int : (d : ℤ) ∣ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 :=
      Int.natAbs_dvd.mpr ⟨m ^ 2 - x₀ ^ 2, hprod.symm⟩
    have hd_dvd : d ∣ p ^ 2 * q ^ 2 := by exact_mod_cast hd_dvd_int
    obtain ⟨d₁, d₂, hd₁, hd₂, hd_eq⟩ := Nat.dvd_mul.mp hd_dvd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
    let d₁' : ℕ := p ^ (2 - i)
    let d₂' : ℕ := q ^ (2 - j)
    let d' : ℕ := d₁' * d₂'
    have hdd' : d * d' = p ^ 2 * q ^ 2 := by
      calc
        d * d' = (p ^ i * p ^ (2 - i)) * (q ^ j * q ^ (2 - j)) := by
          dsimp [d']; rw [← hd_eq]; ring
        _ = p ^ (i + (2 - i)) * q ^ (j + (2 - j)) := by rw [← pow_add, ← pow_add]
        _ = p ^ 2 * q ^ 2 := by rw [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
    let s : ℤ := if 0 ≤ x₀ then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
    have hx₀_eq : x₀ = s * (d : ℤ) := by
      dsimp [s, d]
      split_ifs with hx
      · rw [one_mul, Int.natAbs_of_nonneg hx]
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hx), neg_one_mul, neg_neg]
    have hd_ne : (d : ℤ) ≠ 0 := by
      have hd_nat : d ≠ 0 := by
        intro hd0
        rw [hd0, zero_mul] at hdd'
        exact mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero) hdd'.symm
      exact Int.natCast_ne_zero.mpr hd_nat
    have hm_eq : m ^ 2 = (d : ℤ) ^ 2 + s * (d' : ℤ) := by
      have hdd'_int : (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = (d : ℤ) * (d' : ℤ) := by
        exact_mod_cast hdd'.symm
      have hmul : (d : ℤ) * (s * (m ^ 2 - (d : ℤ) ^ 2)) = (d : ℤ) * (d' : ℤ) := by
        calc
          (d : ℤ) * (s * (m ^ 2 - (d : ℤ) ^ 2))
              = (s * (d : ℤ)) * (m ^ 2 - (s * (d : ℤ)) ^ 2) := by
                rw [mul_pow, hs2, one_mul]; ring
          _ = x₀ * (m ^ 2 - x₀ ^ 2) := by rw [← hx₀_eq]
          _ = (d : ℤ) * (d' : ℤ) := by rw [hprod, hdd'_int]
      have hcancel : s * (m ^ 2 - (d : ℤ) ^ 2) = (d' : ℤ) := mul_left_cancel₀ hd_ne hmul
      have hs2' : s * s = 1 := by simpa [sq] using hs2
      calc
        m ^ 2 = (d : ℤ) ^ 2 + (s * s) * (m ^ 2 - (d : ℤ) ^ 2) := by
          rw [hs2', one_mul]; ring
        _ = (d : ℤ) ^ 2 + s * (s * (m ^ 2 - (d : ℤ) ^ 2)) := by ring
        _ = (d : ℤ) ^ 2 + s * (d' : ℤ) := by rw [hcancel]
    by_cases hi1 : i = 1
    · have hrd : (p : ℤ) ∣ (d : ℤ) := by
        have hnat : p ∣ d := ⟨q ^ j, by rw [← hd_eq, hi1, pow_one]⟩
        exact_mod_cast hnat
      have hd'_eq : (d' : ℤ) = (p : ℤ) * (d₂' : ℤ) := by
        have hnat : d' = p * d₂' := by dsimp [d', d₁']; rw [hi1]; norm_num
        exact_mod_cast hnat
      rw [hd'_eq] at hm_eq
      have hd₂' : (d₂' : ℤ) ∣ (q : ℤ) ^ 2 := by
        exact_mod_cast (pow_dvd_pow q (Nat.sub_le 2 j) : d₂' ∣ q ^ 2)
      exact orderTwo_odd_prime_dvd_sq_case hp hq hpq hs hrd hd₂' hm_eq
    · by_cases hj1 : j = 1
      · have hqd : (q : ℤ) ∣ (d : ℤ) := by
          have hnat : q ∣ d := ⟨p ^ i, by rw [← hd_eq, hj1, pow_one, mul_comm]⟩
          exact_mod_cast hnat
        have hd'_eq : (d' : ℤ) = (q : ℤ) * (d₁' : ℤ) := by
          have hnat : d' = q * d₁' := by dsimp [d', d₂']; rw [hj1, mul_comm]; norm_num
          exact_mod_cast hnat
        rw [hd'_eq] at hm_eq
        have hd₁' : (d₁' : ℤ) ∣ (p : ℤ) ^ 2 := by
          exact_mod_cast (pow_dvd_pow p (Nat.sub_le 2 i) : d₁' ∣ p ^ 2)
        exact orderTwo_odd_prime_dvd_sq_case hq hp hpq.symm hs hqd hd₁' hm_eq
      · have hi2 : p ^ (2 - i) = (p ^ ((2 - i) / 2)) ^ 2 := by
          rw [← pow_mul, show (2 - i) / 2 * 2 = 2 - i by omega]
        have hj2 : q ^ (2 - j) = (q ^ ((2 - j) / 2)) ^ 2 := by
          rw [← pow_mul, show (2 - j) / 2 * 2 = 2 - j by omega]
        let u : ℕ := p ^ ((2 - i) / 2) * q ^ ((2 - j) / 2)
        have hu_sq : d' = u ^ 2 := by
          dsimp [d', d₁', d₂', u]
          rw [hi2, hj2, mul_pow]
        have hp_odd : p % 2 = 1 := nat_odd_mod_two hp hp2
        have hq_odd : q % 2 = 1 := nat_odd_mod_two hq hq2
        have hd_odd : d % 2 = 1 := by
          rw [← hd_eq, Nat.mul_mod, nat_pow_odd_mod_two hp_odd i,
            nat_pow_odd_mod_two hq_odd j]
        have hu_odd : u % 2 = 1 := by
          dsimp [u]
          rw [Nat.mul_mod, nat_pow_odd_mod_two hp_odd _, nat_pow_odd_mod_two hq_odd _]
        have hd_mod8 : (d : ℤ) ^ 2 % 8 = 1 := int_odd_sq_mod_eight (by omega)
        have hu_mod8 : (u : ℤ) ^ 2 % 8 = 1 := int_odd_sq_mod_eight (by omega)
        rw [hu_sq] at hm_eq
        rcases hs with hs1 | hs1
        · rw [hs1, one_mul, Nat.cast_pow] at hm_eq
          have hm2_mod8 : m ^ 2 % 8 = 2 := by rw [hm_eq]; omega
          rcases int_sq_mod_eight m with h0 | h1 | h4 <;> omega
        · rw [hs1, Nat.cast_pow] at hm_eq
          have hm2_mod8 : m ^ 2 % 8 = 0 := by rw [hm_eq]; omega
          exact hm4 (four_dvd_of_eight_dvd_sq (Int.dvd_of_emod_eq_zero hm2_mod8))

/-- For odd distinct primes `p ≠ q` and `¬ (4 : ℤ) ∣ m`, `familyCurveRat m p q` has no rational
point of exact order `2`. -/
theorem no_point_order_two {m : ℤ} {p q : ℕ} (hm4 : ¬ (4 : ℤ) ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 2 :=
  no_order_of_nsmul_ne_zero (by decide)
    (fun Q hQ ↦ two_nsmul_ne_zero_of_ne_zero hm4 hp hq hp2 hq2 hpq hQ) P

end OrderTwo

section OrderThree

private theorem orderThree_eq_of_nsmul {m : ℤ} {p q : ℕ} {x y : ℚ}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    (h3 : 3 • (WeierstrassCurve.Affine.Point.some x y hns) = 0) :
    ∃ x₀ y₀ : ℤ,
      y₀ ^ 2 = x₀ ^ 3 - m ^ 2 * x₀ + (p : ℤ) ^ 2 * (q : ℤ) ^ 2 ∧
      m ^ 4 + 6 * m ^ 2 * x₀ ^ 2 - 3 * x₀ ^ 4 -
        12 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * x₀ = 0 := by
  obtain ⟨x₀, y₀, hx₀, hy₀, heq⟩ :=
    isInteger_of_nsmul_eq_zero (by decide : (3 : ℕ) ≠ 0) h3
  have h2P : 2 • (WeierstrassCurve.Affine.Point.some x y hns) =
      -(WeierstrassCurve.Affine.Point.some x y hns) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [succ_nsmul] using h3
  rw [neg_some_familyCurveRat hns] at h2P
  have hx2 := two_nsmul_some_x_eq h2P
  rw [← hx₀, ← hy₀] at hx2
  have hx2Z : x₀ * (4 * y₀ ^ 2) =
      x₀ ^ 4 + m ^ 4 + 2 * m ^ 2 * x₀ ^ 2 -
        8 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * x₀ := by
    exact_mod_cast hx2
  refine ⟨x₀, y₀, heq, ?_⟩
  linear_combination -hx2Z + 4 * x₀ * heq

private theorem orderThree_div_four {m₀ x₀ : ℤ} {p q : ℕ} (hp_odd : (p : ℤ) % 2 = 1)
    (hq_odd : (q : ℤ) % 2 = 1)
    (heq3 : (2 * m₀) ^ 4 + 6 * (2 * m₀) ^ 2 * x₀ ^ 2 - 3 * x₀ ^ 4 -
      12 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * x₀ = 0) :
    ∃ k : ℤ, x₀ = 4 * k := by
  have hx₀_even : x₀ % 2 = 0 := by
    by_contra hne
    have hx_odd : x₀ % 2 = 1 := by omega
    let t : ℤ := x₀ / 2
    have hx_eq : x₀ = 2 * t + 1 := by omega
    have h4 : 4 * (4 * m₀ ^ 4 + 6 * m₀ ^ 2 * (2 * t + 1) ^ 2 -
        12 * t ^ 4 - 24 * t ^ 3 - 18 * t ^ 2 - 6 * t -
        3 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * (2 * t + 1)) - 3 = 0 := by
      rw [hx_eq] at heq3
      linear_combination heq3
    omega
  let k₀ : ℤ := x₀ / 2
  have hx₀_eq : x₀ = 2 * k₀ := by omega
  have heq_div8 : 2 * m₀ ^ 4 + 12 * m₀ ^ 2 * k₀ ^ 2 - 6 * k₀ ^ 4 -
      3 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * k₀ = 0 := by
    apply mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0)
    rw [hx₀_eq] at heq3
    rw [mul_zero]
    linear_combination heq3
  have hk₀_even : k₀ % 2 = 0 := by
    by_contra hne
    have hk_odd : k₀ % 2 = 1 := by omega
    let s : ℤ := k₀ / 2
    let p' : ℤ := (p : ℤ) / 2
    let q' : ℤ := (q : ℤ) / 2
    have hk_eq : k₀ = 2 * s + 1 := by omega
    have hp_eq : (p : ℤ) = 2 * p' + 1 := by omega
    have hq_eq : (q : ℤ) = 2 * q' + 1 := by omega
    have hmod2 : 2 * (m₀ ^ 4 + 6 * m₀ ^ 2 * (2 * s + 1) ^ 2 - 3 * (2 * s + 1) ^ 4 -
        3 * (2 * p' ^ 2 + 2 * p') * (2 * q' + 1) ^ 2 * (2 * s + 1) -
        3 * (2 * q' ^ 2 + 2 * q') * (2 * s + 1) - 3 * s - 1) - 1 = 0 := by
      rw [hp_eq, hq_eq, hk_eq] at heq_div8
      linear_combination heq_div8
    omega
  exact ⟨k₀ / 2, by omega⟩

private theorem orderThree_isSquare_factor {u d₁ d₂ c₁ c₂ M₃ e : ℕ} (hu : u ≠ 0)
    (hd₁ : d₁ ≠ 0) (hcop : d₁.Coprime d₂) (h2d : ¬ 2 ∣ d₁) (h3d : ¬ 3 ∣ d₁)
    (hc₂_dvd : c₂ ∣ 16 * 3 ^ e)
    (heq : u ^ 2 + M₃ * d₁ ^ 4 * d₂ ^ 4 = c₁ * d₁ ^ 7 * d₂ + c₂ * d₁ * d₂ ^ 7) :
    IsSquare d₁ := by
  rw [Nat.isSquare_iff_even_factorization]
  intro ℓ hℓ
  by_cases hℓd₁ : ℓ ∣ d₁
  · have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact h2d hℓd₁
    have hℓ3 : ℓ ≠ 3 := by rintro rfl; exact h3d hℓd₁
    have hℓd₂ : ¬ ℓ ∣ d₂ := fun h ↦ hℓ.not_dvd_one (hcop ▸ Nat.dvd_gcd hℓd₁ h)
    have hℓc₂ : ¬ ℓ ∣ c₂ := by
      intro h
      have hdiv : ℓ ∣ 16 * 3 ^ e := dvd_trans h hc₂_dvd
      rcases hℓ.dvd_mul.mp hdiv with h16 | h3e
      · have h16' : ℓ ∣ 2 ^ 4 := by simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h16
        exact hℓ2 (((Nat.dvd_prime Nat.prime_two).mp
          (hℓ.dvd_of_dvd_pow h16')).resolve_left hℓ.ne_one)
      · exact hℓ3 (((Nat.dvd_prime Nat.prime_three).mp
          (hℓ.dvd_of_dvd_pow h3e)).resolve_left hℓ.ne_one)
    obtain ⟨v, w, hℓw, hd₁_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd₁ ℓ hℓ.ne_one
    have hv : 1 ≤ v := by
      by_contra hv0
      have hv' : v = 0 := by omega
      rw [hv', pow_zero, one_mul] at hd₁_eq
      rw [hd₁_eq] at hℓd₁
      exact hℓw hℓd₁
    have hℓv_d₁ : ℓ ^ v ∣ d₁ := ⟨w, hd₁_eq⟩
    have hℓv1_term1 : ℓ ^ (v + 1) ∣ M₃ * d₁ ^ 4 * d₂ ^ 4 := by
      have h4v : ℓ ^ (v + 1) ∣ d₁ ^ 4 :=
        dvd_trans (Nat.pow_dvd_pow ℓ (by omega : v + 1 ≤ 4 * v))
          (by rw [Nat.mul_comm 4 v, pow_mul]; exact pow_dvd_pow_of_dvd hℓv_d₁ 4)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4v M₃) (d₂ ^ 4)
    have hℓv1_term2 : ℓ ^ (v + 1) ∣ c₁ * d₁ ^ 7 * d₂ := by
      have h7v : ℓ ^ (v + 1) ∣ d₁ ^ 7 :=
        dvd_trans (Nat.pow_dvd_pow ℓ (by omega : v + 1 ≤ 7 * v))
          (by rw [Nat.mul_comm 7 v, pow_mul]; exact pow_dvd_pow_of_dvd hℓv_d₁ 7)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h7v c₁) d₂
    have hℓv_u2 : ℓ ^ v ∣ u ^ 2 := by
      have hsub : u ^ 2 = (c₁ * d₁ ^ 7 * d₂ + c₂ * d₁ * d₂ ^ 7) - M₃ * d₁ ^ 4 * d₂ ^ 4 := by
        omega
      rw [hsub]
      refine Nat.dvd_sub (dvd_add ?_ ?_) ?_
      · exact dvd_trans (Nat.pow_dvd_pow ℓ (by omega : v ≤ v + 1)) hℓv1_term2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓv_d₁ c₂) (d₂ ^ 7)
      · exact dvd_trans (Nat.pow_dvd_pow ℓ (by omega : v ≤ v + 1)) hℓv1_term1
    have hℓv1_not_u2 : ¬ ℓ ^ (v + 1) ∣ u ^ 2 := by
      intro hdiv
      have hc₂_rhs : ℓ ^ (v + 1) ∣ c₂ * d₁ * d₂ ^ 7 := by
        have hsub : c₂ * d₁ * d₂ ^ 7 = u ^ 2 + M₃ * d₁ ^ 4 * d₂ ^ 4 - c₁ * d₁ ^ 7 * d₂ := by
          omega
        rw [hsub]
        exact Nat.dvd_sub (dvd_add hdiv hℓv1_term1) hℓv1_term2
      have hc₂_eq : c₂ * d₁ * d₂ ^ 7 = ℓ ^ v * (c₂ * w * d₂ ^ 7) := by
        rw [hd₁_eq]; ring
      rw [hc₂_eq, pow_succ] at hc₂_rhs
      have hℓ_mul : ℓ ∣ c₂ * w * d₂ ^ 7 :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hℓ.pos v)).mp hc₂_rhs
      rcases hℓ.dvd_mul.mp hℓ_mul with hcw | hd₂7
      · rcases hℓ.dvd_mul.mp hcw with hc | hw
        · exact hℓc₂ hc
        · exact hℓw hw
      · exact hℓd₂ (hℓ.dvd_of_dvd_pow hd₂7)
    have hfac_u2 : (u ^ 2).factorization ℓ = v := by
      have hle : v ≤ (u ^ 2).factorization ℓ :=
        (hℓ.pow_dvd_iff_le_factorization (pow_ne_zero 2 hu)).mp hℓv_u2
      have hlt : ¬ v + 1 ≤ (u ^ 2).factorization ℓ := by
        intro hge
        exact hℓv1_not_u2 ((hℓ.pow_dvd_iff_le_factorization (pow_ne_zero 2 hu)).mpr hge)
      omega
    have hv_even : Even v := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac_u2
      exact ⟨u.factorization ℓ, by omega⟩
    have hd₁_fac : d₁.factorization ℓ = v := by
      have hw0 : w ≠ 0 := by rintro rfl; exact hℓw (dvd_zero ℓ)
      rw [hd₁_eq, Nat.factorization_mul (pow_ne_zero v hℓ.ne_zero) hw0,
        Finsupp.add_apply, hℓ.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hℓw, add_zero]
    rwa [hd₁_fac]
  · rw [Nat.factorization_eq_zero_of_not_dvd hℓd₁]
    exact Even.zero

private theorem orderThree_c_sum_mod_eight {c₁ c₂ e : ℕ} (hcop : c₁.Coprime c₂)
    (he_odd : e % 2 = 1) (hmul : c₁ * c₂ = 16 * 3 ^ e) :
    (c₁ + c₂) % 8 = 1 ∨ (c₁ + c₂) % 8 = 3 := by
  have h3_mod8 : 3 ^ e % 8 = 3 := by
    have hq : e = 2 * (e / 2) + 1 := by omega
    rw [hq, pow_add, pow_one, pow_mul]
    have h9 : 9 ^ (e / 2) % 8 = 1 := by
      induction e / 2 with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod, show (3 ^ 2 : ℕ) = 9 by norm_num, h9]
  have h16_ne : (16 : ℕ) ≠ 0 := by decide
  by_cases h2 : 2 ∣ c₁ <;> by_cases h3 : 3 ∣ c₁
  · have hc₂_not2 : ¬ 2 ∣ c₂ := fun h ↦ Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2 h)
    have hc₂_not3 : ¬ 3 ∣ c₂ := fun h ↦ Nat.prime_three.not_dvd_one (hcop ▸ Nat.dvd_gcd h3 h)
    have hc₂_cop : c₂.Coprime (16 * 3 ^ e) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hc₂_not2).symm.pow_right 4
      · exact (Nat.prime_three.coprime_iff_not_dvd.mpr hc₂_not3).symm.pow_right e
    have hc₂_1 : c₂ = 1 :=
      Nat.eq_one_of_dvd_one
        (hc₂_cop.symm ▸ Nat.dvd_gcd ⟨c₁, by rw [mul_comm c₂ c₁]; exact hmul.symm⟩ (dvd_refl c₂))
    have hc₁_eq : c₁ = 16 * 3 ^ e := by rw [hc₂_1, mul_one] at hmul; exact hmul
    left
    rw [hc₁_eq, hc₂_1, Nat.add_mod, Nat.mul_mod, h3_mod8]
  · have hc₂_not2 : ¬ 2 ∣ c₂ := fun h ↦ Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2 h)
    have hc₁_cop3 : c₁.Coprime (3 ^ e) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right e
    have hc₂_cop2 : c₂.Coprime 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hc₂_not2).symm.pow_right 4
    have hc₁_dvd : c₁ ∣ 16 := hc₁_cop3.dvd_of_dvd_mul_right ⟨c₂, hmul.symm⟩
    have h16_dvd : 16 ∣ c₁ := hc₂_cop2.symm.dvd_of_dvd_mul_right ⟨3 ^ e, hmul⟩
    have hc₁_16 : c₁ = 16 := Nat.dvd_antisymm hc₁_dvd h16_dvd
    have hc₂_eq : c₂ = 3 ^ e := by
      rw [hc₁_16] at hmul
      exact mul_left_cancel₀ h16_ne hmul
    right
    rw [hc₁_16, hc₂_eq, Nat.add_mod, h3_mod8]
  · have hc₂_not3 : ¬ 3 ∣ c₂ := fun h ↦ Nat.prime_three.not_dvd_one (hcop ▸ Nat.dvd_gcd h3 h)
    have hc₁_cop2 : c₁.Coprime 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right 4
    have hc₂_cop3 : c₂.Coprime (3 ^ e) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hc₂_not3).symm.pow_right e
    have hc₂_dvd : c₂ ∣ 16 :=
      hc₂_cop3.dvd_of_dvd_mul_right ⟨c₁, by rw [mul_comm c₂ c₁]; exact hmul.symm⟩
    have h16_dvd : 16 ∣ c₂ :=
      hc₁_cop2.symm.dvd_of_dvd_mul_left ⟨3 ^ e, hmul⟩
    have hc₂_16 : c₂ = 16 := Nat.dvd_antisymm hc₂_dvd h16_dvd
    have hc₁_eq : c₁ = 3 ^ e := by
      rw [hc₂_16] at hmul
      exact mul_right_cancel₀ h16_ne (hmul.trans (mul_comm 16 (3 ^ e)))
    right
    rw [hc₁_eq, hc₂_16, Nat.add_mod, h3_mod8]
  · have hc₁_cop : c₁.Coprime (16 * 3 ^ e) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right 4
      · exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right e
    have hc₁_1 : c₁ = 1 :=
      Nat.eq_one_of_dvd_one (hc₁_cop.symm ▸ Nat.dvd_gcd ⟨c₂, hmul.symm⟩ (dvd_refl c₁))
    have hc₂_eq : c₂ = 16 * 3 ^ e := by rw [hc₁_1, one_mul] at hmul; exact hmul
    left
    rw [hc₁_1, hc₂_eq, Nat.add_mod, Nat.mul_mod, h3_mod8]

private theorem orderThree_nat_descent {uN kN p q : ℕ} (huN_odd : uN % 2 = 1) (hkN_pos : 0 < kN)
    (hkN_mod4 : kN % 4 = 3) (hsq_3k : IsSquare (3 * kN)) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpu : ¬ p ∣ uN) (hqu : ¬ q ∣ uN)
    (heqN : (uN ^ 2 + 12 * kN ^ 2) ^ 2 = 3 * kN * (64 * kN ^ 3 + p ^ 2 * q ^ 2)) : False := by
  have h3k : 3 ∣ kN := by
    rcases hsq_3k with ⟨z, hz⟩
    have h3z2 : 3 ∣ z ^ 2 := ⟨kN, by rw [sq, ← hz]⟩
    have h3z : 3 ∣ z := Nat.prime_three.dvd_of_dvd_pow h3z2
    rcases h3z with ⟨z₀, rfl⟩
    have hk_eq : kN = 3 * z₀ ^ 2 := by
      apply mul_left_cancel₀ (by decide : (3 : ℕ) ≠ 0)
      linarith [hz]
    exact ⟨z₀ ^ 2, hk_eq⟩
  have h3u : 3 ∣ uN := by
    have h3lhs : 3 ∣ (uN ^ 2 + 12 * kN ^ 2) ^ 2 := by
      rw [heqN]
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 kN) _
    have h3sum : 3 ∣ uN ^ 2 + 12 * kN ^ 2 := Nat.prime_three.dvd_of_dvd_pow h3lhs
    have h3u2 : 3 ∣ uN ^ 2 := (Nat.dvd_add_left ⟨4 * kN ^ 2, by ring⟩).mp h3sum
    exact Nat.prime_three.dvd_of_dvd_pow h3u2
  have hp3 : p ≠ 3 := by rintro rfl; exact hpu h3u
  have hq3 : q ≠ 3 := by rintro rfl; exact hqu h3u
  have huN_ne : uN ≠ 0 := by omega
  have hkN_ne : kN ≠ 0 := hkN_pos.ne'
  obtain ⟨a, u, hu3, huN_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd huN_ne 3 (by decide)
  obtain ⟨b, r_nat, hr3, hkN_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hkN_ne 3 (by decide)
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha' : a = 0 := by omega
    rw [ha', pow_zero, one_mul] at huN_eq
    rw [huN_eq] at h3u
    exact hu3 h3u
  have hu_odd : u % 2 = 1 := by
    have hpow := nat_pow_odd_mod_two (by decide : 3 % 2 = 1) a
    rw [huN_eq, Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at huN_odd
    exact huN_odd
  have hu_ne : u ≠ 0 := by omega
  let T : ℕ := 64 * kN ^ 3 + p ^ 2 * q ^ 2
  have h3T : ¬ 3 ∣ T := by
    intro hdiv
    have h3pq : 3 ∣ p ^ 2 * q ^ 2 := by
      have h3k3 : 3 ∣ 64 * kN ^ 3 :=
        dvd_mul_of_dvd_right (dvd_pow h3k (by decide)) 64
      exact (Nat.dvd_add_right h3k3).mp hdiv
    rcases Nat.prime_three.dvd_mul.mp h3pq with hp2d | hq2d
    · exact hp3.symm (((Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow hp2d)).resolve_left
        (by decide))
    · exact hq3.symm (((Nat.dvd_prime hq).mp (Nat.prime_three.dvd_of_dvd_pow hq2d)).resolve_left
        (by decide))
  have hT_ne : T ≠ 0 := by intro h0; rw [h0] at h3T; exact h3T (dvd_zero 3)
  have hr_ne : r_nat ≠ 0 := by intro h0; rw [h0, mul_zero] at hkN_eq; exact hkN_ne hkN_eq
  have hfac_rhs : (3 * kN * T).factorization 3 = b + 1 := by
    have h_eq : 3 * kN * T = 3 ^ (b + 1) * (r_nat * T) := by
      rw [hkN_eq, pow_succ]; ring
    have h3_not : ¬ 3 ∣ r_nat * T := fun h ↦
      (Nat.prime_three.dvd_mul.mp h).elim hr3 h3T
    rw [h_eq, Nat.factorization_mul (pow_ne_zero (b + 1) (by decide)) (mul_ne_zero hr_ne hT_ne),
      Finsupp.add_apply, Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h3_not, add_zero]
  have hb_eq : b = 4 * a - 1 := by
    have hfac_eq := congrArg (fun n ↦ n.factorization 3) heqN
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac_rhs] at hfac_eq
    by_cases hlt : 2 * b + 1 < 2 * a
    · let W : ℕ := 3 ^ (2 * a - (2 * b + 1)) * u ^ 2 + 4 * r_nat ^ 2
      have h_eq : uN ^ 2 + 12 * kN ^ 2 = 3 ^ (2 * b + 1) * W := by
        have hpow : 3 ^ (2 * a) = 3 ^ (2 * b + 1) * 3 ^ (2 * a - (2 * b + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        dsimp [W]
        calc
          uN ^ 2 + 12 * kN ^ 2 = (3 ^ a * u) ^ 2 + 12 * (3 ^ b * r_nat) ^ 2 := by
            rw [huN_eq, hkN_eq]
          _ = 3 ^ (2 * a) * u ^ 2 + 3 ^ (2 * b + 1) * (4 * r_nat ^ 2) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ]
            ring
          _ = 3 ^ (2 * b + 1) * (3 ^ (2 * a - (2 * b + 1)) * u ^ 2 + 4 * r_nat ^ 2) := by
            rw [hpow]; ring
      have h3W : ¬ 3 ∣ W := by
        intro hdiv
        have h1 : 3 ∣ 3 ^ (2 * a - (2 * b + 1)) * u ^ 2 :=
          dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        have h2 : 3 ∣ 4 * r_nat ^ 2 := (Nat.dvd_add_right h1).mp hdiv
        rcases Nat.prime_three.dvd_mul.mp h2 with h4 | hr2
        · revert h4; decide
        · exact hr3 (Nat.prime_three.dvd_of_dvd_pow hr2)
      have hW_ne : W ≠ 0 := by intro h0; rw [h0] at h3W; exact h3W (dvd_zero 3)
      have hfac_lhs : (uN ^ 2 + 12 * kN ^ 2).factorization 3 = 2 * b + 1 := by
        rw [h_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) hW_ne, Finsupp.add_apply,
          Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd h3W, add_zero]
      rw [hfac_lhs] at hfac_eq
      omega
    · let W : ℕ := u ^ 2 + 4 * 3 ^ (2 * b + 1 - 2 * a) * r_nat ^ 2
      have hle : 2 * a ≤ 2 * b + 1 := by omega
      have h_eq : uN ^ 2 + 12 * kN ^ 2 = 3 ^ (2 * a) * W := by
        have hpow : 3 ^ (2 * b + 1) = 3 ^ (2 * a) * 3 ^ (2 * b + 1 - 2 * a) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        dsimp [W]
        calc
          uN ^ 2 + 12 * kN ^ 2 = (3 ^ a * u) ^ 2 + 12 * (3 ^ b * r_nat) ^ 2 := by
            rw [huN_eq, hkN_eq]
          _ = 3 ^ (2 * a) * u ^ 2 + 3 ^ (2 * b + 1) * (4 * r_nat ^ 2) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ]
            ring
          _ = 3 ^ (2 * a) * (u ^ 2 + 4 * 3 ^ (2 * b + 1 - 2 * a) * r_nat ^ 2) := by
            rw [hpow]; ring
      have h3W : ¬ 3 ∣ W := by
        intro hdiv
        have h1 : 3 ∣ 4 * 3 ^ (2 * b + 1 - 2 * a) * r_nat ^ 2 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 4) _
        have h2 : 3 ∣ u ^ 2 := (Nat.dvd_add_left h1).mp hdiv
        exact hu3 (Nat.prime_three.dvd_of_dvd_pow h2)
      have hW_ne : W ≠ 0 := by intro h0; rw [h0] at h3W; exact h3W (dvd_zero 3)
      have hfac_lhs : (uN ^ 2 + 12 * kN ^ 2).factorization 3 = 2 * a := by
        rw [h_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) hW_ne, Finsupp.add_apply,
          Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd h3W, add_zero]
      rw [hfac_lhs] at hfac_eq
      omega
  have hsq_r : IsSquare r_nat := by
    refine isSquare_of_sq_mul (c := 3 ^ (2 * a)) (pow_ne_zero _ (by decide)) ?_
    have h_eq : (3 ^ (2 * a)) ^ 2 * r_nat = 3 * kN := by
      rw [hkN_eq, hb_eq, ← pow_mul, ← mul_assoc, ← pow_succ']
      have hexp : 4 * a - 1 + 1 = 2 * a * 2 := by omega
      rw [hexp]
    rwa [h_eq]
  obtain ⟨r₀, hr₀_sq⟩ := hsq_r
  have hr₀_eq : r_nat = r₀ ^ 2 := by rw [hr₀_sq, sq]
  have hr₀_ne : r₀ ≠ 0 := by rintro rfl; exact hr_ne (by simpa using hr₀_eq)
  have hr₀_3 : ¬ 3 ∣ r₀ := fun h ↦ hr3 (by rw [hr₀_eq]; exact dvd_pow h (by decide))
  have hr₀_odd : r₀ % 2 = 1 := by
    have hk_odd : kN % 2 = 1 := by omega
    have h3pow := nat_pow_odd_mod_two (by decide : 3 % 2 = 1) b
    rw [hkN_eq, hr₀_eq, Nat.mul_mod, h3pow, one_mul, Nat.mod_mod, sq, Nat.mul_mod] at hk_odd
    rcases Nat.mod_two_eq_zero_or_one r₀ with h | h
    · simp [h] at hk_odd
    · exact h
  let S : ℕ := u ^ 2 + 4 * 3 ^ (6 * a - 1) * r₀ ^ 4
  have hS_eq : uN ^ 2 + 12 * kN ^ 2 = 3 ^ (2 * a) * S := by
    have hexp : 2 * b + 1 = 2 * a + (6 * a - 1) := by omega
    calc
      uN ^ 2 + 12 * kN ^ 2 = (3 ^ a * u) ^ 2 + 12 * (3 ^ b * r₀ ^ 2) ^ 2 := by
        rw [huN_eq, hkN_eq, hr₀_eq]
      _ = 3 ^ (2 * a) * u ^ 2 + 3 ^ (2 * b + 1) * (4 * r₀ ^ 4) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ]
        ring
      _ = 3 ^ (2 * a) * (u ^ 2 + 4 * 3 ^ (6 * a - 1) * r₀ ^ 4) := by
        rw [hexp, pow_add]; ring
  have h3k_eq : 3 * kN = 3 ^ (4 * a) * r₀ ^ 2 := by
    have hexp : b + 1 = 4 * a := by omega
    rw [hkN_eq, hr₀_eq, ← mul_assoc, ← pow_succ', hexp]
  have hS2 : S ^ 2 = r₀ ^ 2 * T := by
    apply mul_left_cancel₀ (pow_ne_zero (4 * a) (by decide : 3 ≠ 0))
    calc
      3 ^ (4 * a) * S ^ 2 = (3 ^ (2 * a) * S) ^ 2 := by
        rw [mul_pow, ← pow_mul, show 2 * a * 2 = 4 * a by omega]
      _ = (uN ^ 2 + 12 * kN ^ 2) ^ 2 := by rw [← hS_eq]
      _ = 3 * kN * T := heqN
      _ = 3 ^ (4 * a) * (r₀ ^ 2 * T) := by rw [h3k_eq]; ring
  have hr₀_dvd_S : r₀ ∣ S := dvd_of_sq_dvd_sq ⟨T, hS2⟩
  obtain ⟨β, hS_mul⟩ := hr₀_dvd_S
  have hβ2 : β ^ 2 = T := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr₀_ne)
    rw [← mul_pow, ← hS_mul, hS2]
  have hp_odd : p % 2 = 1 := nat_odd_mod_two hp hp2
  have hq_odd : q % 2 = 1 := nat_odd_mod_two hq hq2
  have hpq_lt : p * q < β := by
    have hlt : (p * q) ^ 2 < β ^ 2 := by
      rw [hβ2]
      dsimp [T]
      have hpos : 0 < 64 * kN ^ 3 := by positivity
      calc
        (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
        _ < 64 * kN ^ 3 + p ^ 2 * q ^ 2 := Nat.lt_add_of_pos_left hpos
    nlinarith
  have hpq_odd : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hq_odd]
  have hβ_odd : β % 2 = 1 := by
    have hβ2_mod : β ^ 2 % 2 = 1 := by
      rw [hβ2]
      dsimp [T]
      rw [Nat.add_mod, Nat.mul_mod, show 64 % 2 = 0 by decide, zero_mul, Nat.zero_mod, zero_add,
        Nat.mod_mod, show p ^ 2 * q ^ 2 = (p * q) ^ 2 by ring, sq, Nat.mul_mod, hpq_odd]
    rw [sq, Nat.mul_mod] at hβ2_mod
    rcases Nat.mod_two_eq_zero_or_one β with h | h
    · simp [h] at hβ2_mod
    · exact h
  let A : ℕ := (β - p * q) / 2
  let B : ℕ := (β + p * q) / 2
  have h2A : 2 * A = β - p * q := by dsimp [A]; omega
  have h2B : 2 * B = β + p * q := by dsimp [B]; omega
  have hAB_sum : A + B = β := by omega
  have hAB_sub : B - A = p * q := by omega
  have hAB_prod : A * B = 16 * 3 ^ (12 * a - 3) * r₀ ^ 6 := by
    have h4 : 4 * (A * B) = 4 * (16 * 3 ^ (12 * a - 3) * r₀ ^ 6) := by
      have hexp : 3 * b = 12 * a - 3 := by omega
      have hle1 : p * q ≤ β := le_of_lt hpq_lt
      have hle2 : p ^ 2 * q ^ 2 ≤ β ^ 2 := by
        rw [show p ^ 2 * q ^ 2 = (p * q) ^ 2 by ring]
        exact Nat.pow_le_pow_left hle1 2
      calc
        4 * (A * B) = (2 * A) * (2 * B) := by ring
        _ = (β - p * q) * (β + p * q) := by rw [h2A, h2B]
        _ = β ^ 2 - p ^ 2 * q ^ 2 := by zify [hle1, hle2]; ring
        _ = 64 * kN ^ 3 := by rw [hβ2]; dsimp [T]; omega
        _ = 64 * (3 ^ b * r₀ ^ 2) ^ 3 := by rw [hkN_eq, hr₀_eq]
        _ = 4 * (16 * 3 ^ (12 * a - 3) * r₀ ^ 6) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b 3, hexp]
          ring
    exact mul_left_cancel₀ (by decide : (4 : ℕ) ≠ 0) h4
  have hAB_cop : A.Coprime B := by
    by_contra hnc
    obtain ⟨ℓ, hℓ, hℓA, hℓB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hℓβ : ℓ ∣ β := hAB_sum ▸ dvd_add hℓA hℓB
    have hℓpq : ℓ ∣ p * q := hAB_sub ▸ Nat.dvd_sub hℓB hℓA
    have hℓ_eq : ℓ = p ∨ ℓ = q := by
      rcases hℓ.dvd_mul.mp hℓpq with hpℓ | hqℓ
      · left; exact ((Nat.dvd_prime hp).mp hpℓ).resolve_left hℓ.ne_one
      · right; exact ((Nat.dvd_prime hq).mp hqℓ).resolve_left hℓ.ne_one
    have hℓ2 : ℓ ≠ 2 := by rcases hℓ_eq with rfl | rfl <;> assumption
    have hℓ3 : ℓ ≠ 3 := by rcases hℓ_eq with rfl | rfl <;> assumption
    have hℓ_prod : ℓ ∣ 16 * 3 ^ (12 * a - 3) * r₀ ^ 6 :=
      hAB_prod ▸ dvd_mul_of_dvd_left hℓA B
    have hℓr₀ : ℓ ∣ r₀ := by
      rcases hℓ.dvd_mul.mp hℓ_prod with h16_3 | hr6
      · rcases hℓ.dvd_mul.mp h16_3 with h16 | h3e
        · have h16' : ℓ ∣ 2 ^ 4 := by simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h16
          exact absurd (((Nat.dvd_prime Nat.prime_two).mp
            (hℓ.dvd_of_dvd_pow h16')).resolve_left hℓ.ne_one) hℓ2
        · exact absurd (((Nat.dvd_prime Nat.prime_three).mp
            (hℓ.dvd_of_dvd_pow h3e)).resolve_left hℓ.ne_one) hℓ3
      · exact hℓ.dvd_of_dvd_pow hr6
    have hℓu2 : ℓ ∣ u ^ 2 := by
      have hsub : u ^ 2 = r₀ * β - 4 * 3 ^ (6 * a - 1) * r₀ ^ 4 := by
        rw [← hS_mul]
        dsimp [S]
        omega
      rw [hsub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left hℓr₀ β)
        (dvd_mul_of_dvd_right (dvd_pow hℓr₀ (by decide)) _)
    have hℓuN : ℓ ∣ uN := by
      rw [huN_eq]
      exact dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hℓu2) _
    rcases hℓ_eq with rfl | rfl
    · exact hpu hℓuN
    · exact hqu hℓuN
  let M : ℕ := 16 * 3 ^ (12 * a - 3)
  let R : ℕ := r₀ ^ 6
  have hM_ne : M ≠ 0 := by positivity
  have hR_ne : R ≠ 0 := pow_ne_zero 6 hr₀_ne
  obtain ⟨c₁, c₂, e₁, e₂, hA_eq, hB_eq, hc_mul, he_mul, hc_cop, he_cop⟩ :=
    coprime_mul_split hAB_cop hM_ne hR_ne hAB_prod
  obtain ⟨d₁, hd₁_eq⟩ := exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr he_cop) he_mul
  obtain ⟨d₂, hd₂_eq⟩ :=
    exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr he_cop.symm)
      (by rw [mul_comm]; exact he_mul)
  have hd_mul : d₁ * d₂ = r₀ := by
    apply Nat.pow_left_injective (by decide : 6 ≠ 0)
    calc
      (d₁ * d₂) ^ 6 = d₁ ^ 6 * d₂ ^ 6 := mul_pow d₁ d₂ 6
      _ = e₁ * e₂ := by rw [← hd₁_eq, ← hd₂_eq]
      _ = r₀ ^ 6 := he_mul
  have hd_cop : d₁.Coprime d₂ := by
    have h6 : (d₁ ^ 6).Coprime (d₂ ^ 6) := by rwa [← hd₁_eq, ← hd₂_eq]
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 6) d₁ d₂).mp
      ((Nat.coprime_pow_right_iff (by decide : 0 < 6) (d₁ ^ 6) d₂).mp h6)
  have hd₁_ne : d₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hd_mul; exact hr₀_ne hd_mul.symm
  have hd₂_ne : d₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hd_mul; exact hr₀_ne hd_mul.symm
  have hd_odds : d₁ % 2 = 1 ∧ d₂ % 2 = 1 := by
    have hr := hr₀_odd; rw [← hd_mul, Nat.mul_mod] at hr
    rcases Nat.mod_two_eq_zero_or_one d₁ with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one d₂ with h2 | h2 <;> simp_all
  have hd₁_odd : d₁ % 2 = 1 := hd_odds.1
  have hd₂_odd : d₂ % 2 = 1 := hd_odds.2
  have h2d₁ : ¬ 2 ∣ d₁ := by omega
  have h2d₂ : ¬ 2 ∣ d₂ := by omega
  have h3d₁ : ¬ 3 ∣ d₁ := fun h ↦ hr₀_3 (hd_mul ▸ dvd_mul_of_dvd_left h d₂)
  have h3d₂ : ¬ 3 ∣ d₂ := fun h ↦ hr₀_3 (hd_mul ▸ dvd_mul_of_dvd_right h d₁)
  have hβ_split : β = c₁ * d₁ ^ 6 + c₂ * d₂ ^ 6 := by
    rw [← hAB_sum, hA_eq, hB_eq, hd₁_eq, hd₂_eq]
  have heq_main : u ^ 2 + (4 * 3 ^ (6 * a - 1)) * d₁ ^ 4 * d₂ ^ 4 =
      c₁ * d₁ ^ 7 * d₂ + c₂ * d₁ * d₂ ^ 7 := by
    have hS' : S = r₀ * β := hS_mul
    dsimp [S] at hS'
    rw [← hd_mul, hβ_split] at hS'
    linarith
  have hc₂_dvd : c₂ ∣ 16 * 3 ^ (12 * a - 3) :=
    ⟨c₁, by dsimp [M] at hc_mul; rw [mul_comm c₂ c₁]; exact hc_mul.symm⟩
  have hc₁_dvd : c₁ ∣ 16 * 3 ^ (12 * a - 3) := ⟨c₂, by dsimp [M] at hc_mul; exact hc_mul.symm⟩
  have hsq_d₁ : IsSquare d₁ :=
    orderThree_isSquare_factor hu_ne hd₁_ne hd_cop h2d₁ h3d₁ hc₂_dvd heq_main
  have hsq_d₂ : IsSquare d₂ := by
    refine orderThree_isSquare_factor (M₃ := 4 * 3 ^ (6 * a - 1)) (c₁ := c₂)
      hu_ne hd₂_ne hd_cop.symm h2d₂ h3d₂ hc₁_dvd ?_
    calc
      u ^ 2 + (4 * 3 ^ (6 * a - 1)) * d₂ ^ 4 * d₁ ^ 4
          = u ^ 2 + (4 * 3 ^ (6 * a - 1)) * d₁ ^ 4 * d₂ ^ 4 := by ring
      _ = c₁ * d₁ ^ 7 * d₂ + c₂ * d₁ * d₂ ^ 7 := heq_main
      _ = c₂ * d₂ ^ 7 * d₁ + c₁ * d₂ * d₁ ^ 7 := by ring
  rcases hsq_d₁ with ⟨s₁, hs₁⟩
  rcases hsq_d₂ with ⟨s₂, hs₂⟩
  have hs₁_odd : s₁ % 2 = 1 := by
    have h1 := hd₁_odd; rw [hs₁, Nat.mul_mod] at h1
    rcases Nat.mod_two_eq_zero_or_one s₁ with h | h <;> simp_all
  have hs₂_odd : s₂ % 2 = 1 := by
    have h2 := hd₂_odd; rw [hs₂, Nat.mul_mod] at h2
    rcases Nat.mod_two_eq_zero_or_one s₂ with h | h <;> simp_all
  have hd₁_mod8 : d₁ % 8 = 1 := by rw [hs₁, ← sq]; exact nat_odd_sq_mod_eight hs₁_odd
  have hd₂_mod8 : d₂ % 8 = 1 := by rw [hs₂, ← sq]; exact nat_odd_sq_mod_eight hs₂_odd
  have hr₀_mod8 : r₀ % 8 = 1 := by
    rw [← hd_mul, Nat.mul_mod, hd₁_mod8, hd₂_mod8]
  have hd₁_pow6_mod8 : d₁ ^ 6 % 8 = 1 := by
    have hmod : d₁ ^ 6 % 8 = (d₁ % 8) ^ 6 % 8 := Nat.pow_mod d₁ 6 8
    rw [hd₁_mod8] at hmod; exact hmod
  have hd₂_pow6_mod8 : d₂ ^ 6 % 8 = 1 := by
    have hmod : d₂ ^ 6 % 8 = (d₂ % 8) ^ 6 % 8 := Nat.pow_mod d₂ 6 8
    rw [hd₂_mod8] at hmod; exact hmod
  have hβ_mod8 : β % 8 = 5 := by
    have hS' : u ^ 2 + 4 * 3 ^ (6 * a - 1) * r₀ ^ 4 = r₀ * β := hS_mul
    have hu2_mod8 : u ^ 2 % 8 = 1 := nat_odd_sq_mod_eight hu_odd
    have h3pow_odd : 3 ^ (6 * a - 1) % 2 = 1 := nat_pow_odd_mod_two (by decide) _
    have h4_mod8 : (4 * 3 ^ (6 * a - 1)) % 8 = 4 := by
      have hq : 3 ^ (6 * a - 1) = 2 * (3 ^ (6 * a - 1) / 2) + 1 := by omega
      rw [hq]
      omega
    have hr₀4_mod8 : r₀ ^ 4 % 8 = 1 := by
      have hmod : r₀ ^ 4 % 8 = (r₀ % 8) ^ 4 % 8 := Nat.pow_mod r₀ 4 8
      rw [hr₀_mod8] at hmod; exact hmod
    have hlhs_mod8 : (u ^ 2 + 4 * 3 ^ (6 * a - 1) * r₀ ^ 4) % 8 = 5 := by
      rw [Nat.add_mod, hu2_mod8, Nat.mul_mod, h4_mod8, hr₀4_mod8]
    have hrhs_mod8 : (r₀ * β) % 8 = β % 8 := by
      rw [Nat.mul_mod, hr₀_mod8, one_mul, Nat.mod_mod]
    rw [← hS'] at hrhs_mod8
    omega
  have hc_sum_mod8 : (c₁ + c₂) % 8 = 1 ∨ (c₁ + c₂) % 8 = 3 :=
    orderThree_c_sum_mod_eight hc_cop (by omega : (12 * a - 3) % 2 = 1) hc_mul
  have hβ_c_mod8 : β % 8 = (c₁ + c₂) % 8 := by
    rw [hβ_split, Nat.add_mod, Nat.mul_mod c₁, hd₁_pow6_mod8, mul_one, Nat.mod_mod,
      Nat.mul_mod c₂, hd₂_pow6_mod8, mul_one, Nat.mod_mod, ← Nat.add_mod]
  omega

/-- For odd primes `p, q` not dividing `m` with `m % 4 = 2`, tripling any nonzero rational
point on `familyCurveRat m p q` never yields `0`. -/
theorem three_nsmul_ne_zero_of_ne_zero {m : ℤ} {p q : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m)
    {P : (familyCurveRat m p q).toAffine.Point} (hP : P ≠ 0) :
    3 • P ≠ 0 := by
  intro h3
  cases P with
  | zero => exact absurd rfl hP
  | some x y hns =>
    obtain ⟨x₀, y₀, heq, heq3⟩ := orderThree_eq_of_nsmul h3
    let m₀ : ℤ := m / 2
    have hm_eq : m = 2 * m₀ := by omega
    have hm₀_odd : m₀ % 2 = 1 := by omega
    have hp_odd : (p : ℤ) % 2 = 1 := by have := nat_odd_mod_two hp hp2; omega
    have hq_odd : (q : ℤ) % 2 = 1 := by have := nat_odd_mod_two hq hq2; omega
    rw [hm_eq] at heq heq3
    obtain ⟨k, rfl⟩ := orderThree_div_four hp_odd hq_odd heq3
    have hsq1 : (m₀ ^ 2 + 12 * k ^ 2) ^ 2 =
        3 * k * (64 * k ^ 3 + (p : ℤ) ^ 2 * (q : ℤ) ^ 2) := by
      have h16 : 16 * ((m₀ ^ 2 + 12 * k ^ 2) ^ 2 -
          3 * k * (64 * k ^ 3 + (p : ℤ) ^ 2 * (q : ℤ) ^ 2)) = 0 := by
        linear_combination heq3
      have hsub := mul_left_cancel₀ (by norm_num : (16 : ℤ) ≠ 0) (h16.trans (mul_zero 16).symm)
      linear_combination hsub
    have hsq2 : 3 * k * y₀ ^ 2 = (m₀ ^ 2 - 12 * k ^ 2) ^ 2 := by
      have h3k := congrArg (fun z ↦ 3 * k * z) heq
      linear_combination h3k - hsq1
    have hdiff_ne : m₀ ^ 2 - 12 * k ^ 2 ≠ 0 := by
      let m₁ : ℤ := m₀ / 2
      have hm₁ : m₀ = 2 * m₁ + 1 := by omega
      have hodd : m₀ ^ 2 - 12 * k ^ 2 = 2 * (2 * m₁ ^ 2 + 2 * m₁ - 6 * k ^ 2) + 1 := by
        rw [hm₁]; ring
      omega
    have hpos : 0 < 3 * k * y₀ ^ 2 := by rw [hsq2]; exact sq_pos_of_ne_zero hdiff_ne
    have hk_pos : 0 < k := by
      by_contra hk_le
      have hle : 3 * k * y₀ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg y₀)
      omega
    have hy₀_ne : y₀ ≠ 0 := by
      intro hy0; rw [hy0] at hpos; simp at hpos
    have hk_mod4 : k % 4 = 3 := by
      let m₁ : ℤ := m₀ / 2
      let p₁ : ℤ := (p : ℤ) / 2
      let q₁ : ℤ := (q : ℤ) / 2
      have hm₁ : m₀ = 2 * m₁ + 1 := by omega
      have hp₁ : (p : ℤ) = 2 * p₁ + 1 := by omega
      have hq₁ : (q : ℤ) = 2 * q₁ + 1 := by omega
      have h4_lhs : ∃ A : ℤ, (m₀ ^ 2 + 12 * k ^ 2) ^ 2 = 4 * A + 1 := by
        refine ⟨(m₁ ^ 2 + m₁ + 3 * k ^ 2) ^ 2 * 4 + 2 * (m₁ ^ 2 + m₁ + 3 * k ^ 2), ?_⟩
        rw [hm₁]; ring
      have h4_rhs : ∃ B : ℤ,
          3 * k * (64 * k ^ 3 + (p : ℤ) ^ 2 * (q : ℤ) ^ 2) = 4 * B + 3 * k := by
        refine ⟨3 * k * (16 * k ^ 3 + (p₁ ^ 2 + p₁) * (2 * q₁ + 1) ^ 2 + q₁ ^ 2 + q₁), ?_⟩
        rw [hp₁, hq₁]; ring
      obtain ⟨A, hA⟩ := h4_lhs
      obtain ⟨B, hB⟩ := h4_rhs
      rw [hA, hB] at hsq1
      omega
    let uN : ℕ := m₀.natAbs
    let kN : ℕ := k.natAbs
    have hkN_cast : (kN : ℤ) = k := Int.natAbs_of_nonneg hk_pos.le
    have hkN_pos : 0 < kN := by omega
    have hkN_mod4 : kN % 4 = 3 := by omega
    have huN_odd : uN % 2 = 1 := by omega
    have hsq_3k : IsSquare (3 * kN) := by
      refine isSquare_of_mul_sq_eq_sq (c := (m₀ ^ 2 - 12 * k ^ 2).natAbs)
        (by omega) (Int.natAbs_ne_zero.mpr hy₀_ne) ?_
      zify
      rw [hkN_cast, sq_abs, sq_abs]
      exact hsq2
    have hpu : ¬ p ∣ uN := by
      intro hdiv
      have h1 : (p : ℤ) ∣ m₀ := Int.natCast_dvd.mpr hdiv
      exact hpm (hm_eq ▸ dvd_mul_of_dvd_right h1 2)
    have hqu : ¬ q ∣ uN := by
      intro hdiv
      have h1 : (q : ℤ) ∣ m₀ := Int.natCast_dvd.mpr hdiv
      exact hqm (hm_eq ▸ dvd_mul_of_dvd_right h1 2)
    have heqN : (uN ^ 2 + 12 * kN ^ 2) ^ 2 = 3 * kN * (64 * kN ^ 3 + p ^ 2 * q ^ 2) := by
      zify
      rw [hkN_cast, Int.natAbs_sq m₀]
      exact hsq1
    exact orderThree_nat_descent huN_odd hkN_pos hkN_mod4 hsq_3k hp hq hp2 hq2 hpu hqu heqN

/-- For odd primes `p, q` not dividing `m` with `m % 4 = 2`, `familyCurveRat m p q` has no
rational point of exact order `3`. -/
theorem no_point_order_three {m : ℤ} {p q : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 3 :=
  no_order_of_nsmul_ne_zero (by decide)
    (fun Q hQ ↦ three_nsmul_ne_zero_of_ne_zero hm4 hp hq hp2 hq2 hpm hqm hQ) P

/-- For primes `p, q` not dividing `m` with `m % 64 = 2`, `familyCurveRat m p q` has no rational
point of exact order `3`. -/
theorem no_point_order_three_of_mod_64 {m : ℤ} {p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hpm : ¬ (p : ℤ) ∣ m) (hqm : ¬ (q : ℤ) ∣ m)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 3 := by
  have hm4 : m % 4 = 2 := by omega
  have hm2 : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpm hm2
  have hq2 : q ≠ 2 := by rintro rfl; exact hqm hm2
  exact no_point_order_three hm4 hp hq hp2 hq2 hpm hqm P

end OrderThree

section OrderFiveAndSeven

private theorem eval_preΨ'_eq_zero_of_odd_nsmul_eq_zero {m : ℤ} {p q n : ℕ} (hn_odd : Odd n)
    (hn0 : n ≠ 0) {x y : ℚ} {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    (hnP : n • (WeierstrassCurve.Affine.Point.some x y hns) = 0) :
    ∃ x₀ : ℤ, (x₀ : ℚ) = x ∧ ((familyCurve m p q).preΨ' n).eval x₀ = 0 := by
  have htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn0, hnP⟩
  obtain ⟨x₀, _, hx₀, _⟩ := isInteger_of_torsion_aux (familyCurveRat_def m p q) htor
  refine ⟨x₀, hx₀, ?_⟩
  have hj : (n : ℤ) • WeierstrassCurve.Jacobian.Point.fromAffine
      (WeierstrassCurve.Affine.Point.some x y hns) = 0 :=
    WeierstrassCurve.zsmul_fromAffine_eq_zero_iff.mpr hnP
  have hΨ : ((familyCurveRat m p q).ΨSq (n : ℤ)).eval (x₀ : ℚ) = 0 := by
    rw [hx₀, WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero]
    exact hj
  rw [← familyCurve_map_rat m p q, WeierstrassCurve.map_ΨSq] at hΨ
  change ((((familyCurve m p q).ΨSq (n : ℤ)).map (Int.castRingHom ℚ)).eval
    (Int.castRingHom ℚ x₀)) = 0 at hΨ
  rw [Polynomial.eval_map_apply] at hΨ
  have hΨZ : ((familyCurve m p q).ΨSq (n : ℤ)).eval x₀ = 0 := by
    simpa using hΨ
  rw [WeierstrassCurve.ΨSq_ofNat,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn_odd)), mul_one,
    Polynomial.eval_pow] at hΨZ
  exact sq_eq_zero_iff.mp hΨZ

private theorem eval_Ψ₂Sq_familyCurve (m p q x₀ : ℤ) :
    (familyCurve m p q).Ψ₂Sq.eval x₀ =
      4 * (x₀ ^ 3 - m ^ 2 * x₀ + (p * q) ^ 2) := by
  rw [WeierstrassCurve.Ψ₂Sq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, familyCurve_b₂, familyCurve_b₄, familyCurve_b₆]
  ring

private theorem eval_Ψ₃_familyCurve (m p q x₀ : ℤ) :
    (familyCurve m p q).Ψ₃.eval x₀ =
      3 * x₀ ^ 4 - 6 * m ^ 2 * x₀ ^ 2 + 12 * (p * q) ^ 2 * x₀ - m ^ 4 := by
  rw [WeierstrassCurve.Ψ₃]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X, familyCurve_b₂,
    familyCurve_b₄, familyCurve_b₆, familyCurve_b₈]
  ring

private theorem eval_preΨ₄_familyCurve (m p q x₀ : ℤ) :
    (familyCurve m p q).preΨ₄.eval x₀ =
      2 * x₀ ^ 6 - 10 * m ^ 2 * x₀ ^ 4 + 40 * (p * q) ^ 2 * x₀ ^ 3 - 10 * m ^ 4 * x₀ ^ 2 +
        8 * m ^ 2 * (p * q) ^ 2 * x₀ + 2 * m ^ 6 - 16 * (p * q) ^ 4 := by
  rw [WeierstrassCurve.preΨ₄]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X, familyCurve_b₂,
    familyCurve_b₄, familyCurve_b₆, familyCurve_b₈]
  ring

private theorem preΨ'_five_eq (m p q : ℤ) :
    (familyCurve m p q).preΨ' 5 =
      (familyCurve m p q).preΨ₄ * (familyCurve m p q).Ψ₂Sq ^ 2 -
        (familyCurve m p q).Ψ₃ ^ 3 := by
  have h := (familyCurve m p q).preΨ'_odd 0
  simpa using h

private theorem preΨ'_seven_eq (m p q : ℤ) :
    (familyCurve m p q).preΨ' 7 =
      (familyCurve m p q).preΨ' 5 * (familyCurve m p q).Ψ₃ ^ 3 -
        (familyCurve m p q).preΨ₄ ^ 3 * (familyCurve m p q).Ψ₂Sq ^ 2 := by
  have h := (familyCurve m p q).preΨ'_odd 1
  simpa [show ¬ Even (1 : ℕ) by decide] using h

private theorem eval_preΨ'_five_mod_two_of_odd {m₀ p q x₀ : ℤ} (hx : x₀ % 2 = 1) :
    ((familyCurve (2 * m₀) p q).preΨ' 5).eval x₀ % 2 = 1 := by
  let t : ℤ := x₀ / 2
  have hx_eq : x₀ = 2 * t + 1 := by omega
  have h4 : ∃ A : ℤ, (familyCurve (2 * m₀) p q).preΨ₄.eval x₀ = 2 * A := by
    rw [eval_preΨ₄_familyCurve]
    refine ⟨x₀ ^ 6 - 20 * m₀ ^ 2 * x₀ ^ 4 + 20 * (p * q) ^ 2 * x₀ ^ 3 -
      80 * m₀ ^ 4 * x₀ ^ 2 + 16 * m₀ ^ 2 * (p * q) ^ 2 * x₀ + 64 * m₀ ^ 6 -
      8 * (p * q) ^ 4, by ring⟩
  have h3 : ∃ B : ℤ, (familyCurve (2 * m₀) p q).Ψ₃.eval x₀ = 2 * B + 1 := by
    rw [eval_Ψ₃_familyCurve, hx_eq]
    refine ⟨24 * t ^ 4 + 48 * t ^ 3 + 36 * t ^ 2 + 12 * t + 1 -
      12 * m₀ ^ 2 * (2 * t + 1) ^ 2 + 6 * (p * q) ^ 2 * (2 * t + 1) - 8 * m₀ ^ 4, by ring⟩
  obtain ⟨A, hA⟩ := h4
  obtain ⟨B, hB⟩ := h3
  rw [preΨ'_five_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_pow, hA, hB]
  have hmod : 2 * A * ((familyCurve (2 * m₀) p q).Ψ₂Sq.eval x₀) ^ 2 - (2 * B + 1) ^ 3 =
      2 * (A * ((familyCurve (2 * m₀) p q).Ψ₂Sq.eval x₀) ^ 2 -
        (4 * B ^ 3 + 6 * B ^ 2 + 3 * B + 1)) + 1 := by
    ring
  rw [hmod]
  omega

private theorem eval_preΨ'_five_two_adic {m₀ p q k : ℤ} (hpq : (p * q) % 2 = 1) :
    ∃ t₂ t₃ t₄ t₅ : ℤ,
      ((familyCurve (2 * m₀) p q).Ψ₂Sq.eval (2 * k)) ^ 2 = 64 * t₂ + 16 ∧
      (familyCurve (2 * m₀) p q).Ψ₃.eval (2 * k) = 8 * t₃ ∧
      (familyCurve (2 * m₀) p q).preΨ₄.eval (2 * k) = 32 * t₄ + 16 ∧
      ((familyCurve (2 * m₀) p q).preΨ' 5).eval (2 * k) = 512 * t₅ + 256 := by
  let s : ℤ := (p * q) / 2
  have hpq_eq : p * q = 2 * s + 1 := by omega
  let A₂ : ℤ := 4 * k ^ 3 - 4 * m₀ ^ 2 * k + 2 * s ^ 2 + 2 * s
  have hΨ₂ : (familyCurve (2 * m₀) p q).Ψ₂Sq.eval (2 * k) = 8 * A₂ + 4 := by
    rw [eval_Ψ₂Sq_familyCurve, hpq_eq]
    dsimp [A₂]; ring
  let t₂ : ℤ := A₂ ^ 2 + A₂
  have hΨ₂_sq : ((familyCurve (2 * m₀) p q).Ψ₂Sq.eval (2 * k)) ^ 2 = 64 * t₂ + 16 := by
    rw [hΨ₂]; dsimp [t₂]; ring
  let t₃ : ℤ := 6 * k ^ 4 - 12 * m₀ ^ 2 * k ^ 2 + 3 * (p * q) ^ 2 * k - 2 * m₀ ^ 4
  have hΨ₃ : (familyCurve (2 * m₀) p q).Ψ₃.eval (2 * k) = 8 * t₃ := by
    rw [eval_Ψ₃_familyCurve]; dsimp [t₃]; ring
  let C₄ : ℤ := 8 * s ^ 4 + 16 * s ^ 3 + 12 * s ^ 2 + 4 * s
  have hpq4 : (p * q) ^ 4 = 2 * C₄ + 1 := by
    rw [hpq_eq]; dsimp [C₄]; ring
  let t₄ : ℤ := 4 * k ^ 6 - 20 * m₀ ^ 2 * k ^ 4 + 10 * (p * q) ^ 2 * k ^ 3 -
    20 * m₀ ^ 4 * k ^ 2 + 2 * m₀ ^ 2 * (p * q) ^ 2 * k + 4 * m₀ ^ 6 - C₄ - 1
  have hpreΨ₄ : (familyCurve (2 * m₀) p q).preΨ₄.eval (2 * k) = 32 * t₄ + 16 := by
    rw [eval_preΨ₄_familyCurve, hpq4]; dsimp [t₄]; ring
  let t₅ : ℤ := 4 * t₄ * t₂ + t₄ + 2 * t₂ - t₃ ^ 3
  have hpreΨ₅ : ((familyCurve (2 * m₀) p q).preΨ' 5).eval (2 * k) = 512 * t₅ + 256 := by
    rw [preΨ'_five_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, hpreΨ₄, hΨ₂_sq, hΨ₃]
    dsimp [t₅]; ring
  exact ⟨t₂, t₃, t₄, t₅, hΨ₂_sq, hΨ₃, hpreΨ₄, hpreΨ₅⟩

/-- For odd primes `p, q` and `2 ∣ m`, multiplying any nonzero rational point on
`familyCurveRat m p q` by `5` never yields `0`. -/
theorem five_nsmul_ne_zero_of_ne_zero {m : ℤ} {p q : ℕ} (hm2 : (2 : ℤ) ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {P : (familyCurveRat m p q).toAffine.Point} (hP : P ≠ 0) :
    5 • P ≠ 0 := by
  intro h5
  cases P with
  | zero => exact absurd rfl hP
  | some x y hns =>
    obtain ⟨x₀, _, heval⟩ :=
      eval_preΨ'_eq_zero_of_odd_nsmul_eq_zero (by decide : Odd 5) (by decide) h5
    obtain ⟨m₀, rfl⟩ := hm2
    have hx_even : x₀ % 2 = 0 := by
      by_contra hne
      have hmod := eval_preΨ'_five_mod_two_of_odd (m₀ := m₀) (p := (p : ℤ)) (q := (q : ℤ))
        (by omega : x₀ % 2 = 1)
      rw [heval] at hmod
      omega
    let k : ℤ := x₀ / 2
    have hx_eq : x₀ = 2 * k := by omega
    have hp_odd : (p : ℤ) % 2 = 1 := by have := nat_odd_mod_two hp hp2; omega
    have hq_odd : (q : ℤ) % 2 = 1 := by have := nat_odd_mod_two hq hq2; omega
    have hpq_odd : ((p : ℤ) * (q : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, hp_odd, hq_odd]; norm_num
    obtain ⟨_, _, _, t₅, _, _, _, hpreΨ₅⟩ :=
      eval_preΨ'_five_two_adic (m₀ := m₀) (k := k) hpq_odd
    rw [hx_eq, hpreΨ₅] at heval
    omega

/-- For odd primes `p, q` and `2 ∣ m`, `familyCurveRat m p q` has no rational point of exact
order `5`. -/
theorem no_point_order_five {m : ℤ} {p q : ℕ} (hm2 : (2 : ℤ) ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 5 :=
  no_order_of_nsmul_ne_zero (by decide)
    (fun Q hQ ↦ five_nsmul_ne_zero_of_ne_zero hm2 hp hq hp2 hq2 hQ) P

/-- For odd primes `p, q` and `m % 4 = 2`, `familyCurveRat m p q` has no rational point of exact
order `5`. -/
theorem no_point_order_five_of_mod_4 {m : ℤ} {p q : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 5 :=
  no_point_order_five ⟨m / 2, by omega⟩ hp hq hp2 hq2 P

/-- For odd primes `p, q` and `m % 64 = 2`, `familyCurveRat m p q` has no rational point of
exact order `5`. -/
theorem no_point_order_five_of_mod_64 {m : ℤ} {p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 5 :=
  no_point_order_five ⟨m / 2, by omega⟩ hp hq hp2 hq2 P

/-- For odd primes `p, q` and `2 ∣ m`, multiplying any nonzero rational point on
`familyCurveRat m p q` by `7` never yields `0`. -/
theorem seven_nsmul_ne_zero_of_ne_zero {m : ℤ} {p q : ℕ} (hm2 : (2 : ℤ) ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {P : (familyCurveRat m p q).toAffine.Point} (hP : P ≠ 0) :
    7 • P ≠ 0 := by
  intro h7
  cases P with
  | zero => exact absurd rfl hP
  | some x y hns =>
    obtain ⟨x₀, _, heval⟩ :=
      eval_preΨ'_eq_zero_of_odd_nsmul_eq_zero (by decide : Odd 7) (by decide) h7
    obtain ⟨m₀, rfl⟩ := hm2
    have hp_odd : (p : ℤ) % 2 = 1 := by have := nat_odd_mod_two hp hp2; omega
    have hq_odd : (q : ℤ) % 2 = 1 := by have := nat_odd_mod_two hq hq2; omega
    have hpq_odd : ((p : ℤ) * (q : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, hp_odd, hq_odd]; norm_num
    have hx_even : x₀ % 2 = 0 := by
      by_contra hne
      have hx_odd : x₀ % 2 = 1 := by omega
      let t : ℤ := x₀ / 2
      have hx_eq : x₀ = 2 * t + 1 := by omega
      have h5 : ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).preΨ' 5).eval x₀ % 2 = 1 :=
        eval_preΨ'_five_mod_two_of_odd hx_odd
      have h3 : ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).Ψ₃).eval x₀ % 2 = 1 := by
        rw [eval_Ψ₃_familyCurve, hx_eq]
        have h3' : 3 * (2 * t + 1) ^ 4 - 6 * (2 * m₀) ^ 2 * (2 * t + 1) ^ 2 +
            12 * ((p : ℤ) * (q : ℤ)) ^ 2 * (2 * t + 1) - (2 * m₀) ^ 4 =
            2 * (24 * t ^ 4 + 48 * t ^ 3 + 36 * t ^ 2 + 12 * t + 1 -
              12 * m₀ ^ 2 * (2 * t + 1) ^ 2 + 6 * ((p : ℤ) * (q : ℤ)) ^ 2 * (2 * t + 1) -
              8 * m₀ ^ 4) + 1 := by
          ring
        rw [h3']
        omega
      have h4 : ∃ A : ℤ, ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).preΨ₄).eval x₀ = 2 * A := by
        rw [eval_preΨ₄_familyCurve]
        refine ⟨x₀ ^ 6 - 20 * m₀ ^ 2 * x₀ ^ 4 + 20 * ((p : ℤ) * (q : ℤ)) ^ 2 * x₀ ^ 3 -
          80 * m₀ ^ 4 * x₀ ^ 2 + 16 * m₀ ^ 2 * ((p : ℤ) * (q : ℤ)) ^ 2 * x₀ + 64 * m₀ ^ 6 -
          8 * ((p : ℤ) * (q : ℤ)) ^ 4, by ring⟩
      obtain ⟨A, hA⟩ := h4
      let s₅ : ℤ := ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).preΨ' 5).eval x₀ / 2
      let s₃ : ℤ := ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).Ψ₃).eval x₀ / 2
      have hs₅ : ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).preΨ' 5).eval x₀ = 2 * s₅ + 1 := by
        omega
      have hs₃ : ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).Ψ₃).eval x₀ = 2 * s₃ + 1 := by
        omega
      rw [preΨ'_seven_eq] at heval
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] at heval
      rw [hs₅, hs₃, hA] at heval
      have heval' : 2 * ((s₅ * (2 * s₃ + 1) ^ 3 + 4 * s₃ ^ 3 + 6 * s₃ ^ 2 + 3 * s₃) -
          4 * A ^ 3 * ((familyCurve (2 * m₀) (p : ℤ) (q : ℤ)).Ψ₂Sq.eval x₀) ^ 2) + 1 = 0 := by
        linear_combination heval
      omega
    let k : ℤ := x₀ / 2
    have hx_eq : x₀ = 2 * k := by omega
    obtain ⟨t₂, t₃, t₄, t₅, hΨ₂_sq, hΨ₃, hpreΨ₄, hpreΨ₅⟩ :=
      eval_preΨ'_five_two_adic (m₀ := m₀) (k := k) hpq_odd
    rw [hx_eq, preΨ'_seven_eq] at heval
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] at heval
    rw [hpreΨ₅, hΨ₃, hpreΨ₄, hΨ₂_sq] at heval
    let C : ℤ := 4 * t₄ ^ 3 * (4 * t₂ + 1) + 6 * t₄ ^ 2 * (4 * t₂ + 1) +
      3 * t₄ * (4 * t₂ + 1) + 2 * t₂
    have heval' : 131072 * ((2 * t₅ + 1) * t₃ ^ 3) - 65536 * (2 * C + 1) = 0 := by
      dsimp [C]
      linear_combination heval
    omega

/-- For odd primes `p, q` and `2 ∣ m`, `familyCurveRat m p q` has no rational point of exact
order `7`. -/
theorem no_point_order_seven {m : ℤ} {p q : ℕ} (hm2 : (2 : ℤ) ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 7 :=
  no_order_of_nsmul_ne_zero (by decide)
    (fun Q hQ ↦ seven_nsmul_ne_zero_of_ne_zero hm2 hp hq hp2 hq2 hQ) P

/-- For odd primes `p, q` and `m % 4 = 2`, `familyCurveRat m p q` has no rational point of exact
order `7`. -/
theorem no_point_order_seven_of_mod_4 {m : ℤ} {p q : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 7 :=
  no_point_order_seven ⟨m / 2, by omega⟩ hp hq hp2 hq2 P

/-- For odd primes `p, q` and `m % 64 = 2`, `familyCurveRat m p q` has no rational point of
exact order `7`. -/
theorem no_point_order_seven_of_mod_64 {m : ℤ} {p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (P : (familyCurveRat m p q).toAffine.Point) :
    addOrderOf P ≠ 7 :=
  no_point_order_seven ⟨m / 2, by omega⟩ hp hq hp2 hq2 P

end OrderFiveAndSeven

end Papers.arxiv_2201_00310
