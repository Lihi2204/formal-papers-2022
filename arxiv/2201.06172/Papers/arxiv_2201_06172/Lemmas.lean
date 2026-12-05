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
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Preliminary Number-Theoretic and Finite-Field Lemmas

This module proves the three preliminary lemmas of Section 2 of Zhang–Yan (`arXiv:2201.06172v1`):
greatest common divisor identities for $p^k + 1$ and $p^n - 1$, solution counts of quadratic
equations over finite fields of characteristic two and odd characteristic, and the Lidl–Niederreiter
character sum formula for quadratic polynomials.

## Main declarations

* `Papers.arxiv_2201_06172.gcd_pow_sub_one`: $\gcd(m^a - 1, m^b - 1) = m^{\gcd(a, b)} - 1$.
* `Papers.arxiv_2201_06172.gcd_pow_add_one_pow_sub_one`:
  $\gcd(p^k + 1, p^n - 1)$ for $p = 2$ or odd $p$ and $k, n \ge 1$.
* `Papers.arxiv_2201_06172.card_quadratic_eq_zero_charTwo`: solution count of
  $x^2 + ax + b = 0$ over a finite field of characteristic $2$.
* `Papers.arxiv_2201_06172.card_sq_eq_charTwo`: unique square roots in characteristic $2$.
* `Papers.arxiv_2201_06172.card_quadratic_eq_zero_odd`,
  `Papers.arxiv_2201_06172.card_quadratic_eq_zero_odd_int`,
  `Papers.arxiv_2201_06172.card_quadratic_general_odd_int`: solution counts of quadratic
  equations over finite fields of odd characteristic.
* `Papers.arxiv_2201_06172.sum_quadraticChar_quadratic`: Lidl–Niederreiter Theorem 5.48
  evaluation of $\sum_{x \in \mathbb{F}_q} \chi(a_2 x^2 + a_1 x + a_0)$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 2, Lemma 1 (`lines 253–260`): `gcd_pow_add_one_pow_sub_one`.
  * Section 2, Lemma 2 (`quadraticequationsolution`):
    `card_quadratic_eq_zero_charTwo`, `card_quadratic_eq_zero_odd`.
  * Section 2, Lemma 3 (`charactersumquadratic`): `sum_quadraticChar_quadratic`.

## Formalization Notes

None in this module (Lemma 1 carries the standing finite-field assumption that $p = 2$ or $p$
is odd).
-/

public section

namespace Papers.arxiv_2201_06172

section GCDIdentities

private lemma gcd_dvd_add_mul_left (x y k : ℕ) :
    Nat.gcd x (k * x + y) = Nat.gcd x y := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) k)).mp
      (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) k) (Nat.gcd_dvd_right _ _)

private lemma gcd_sub_right_of_le {a b : ℕ} (hab : a ≤ b) :
    Nat.gcd a (b - a) = Nat.gcd a b := by
  have h := gcd_dvd_add_mul_left a (b - a) 1
  rw [one_mul, Nat.add_sub_of_le hab] at h
  exact h.symm

/-- For any natural numbers `m, a, b`, `Nat.gcd (m ^ a - 1) (m ^ b - 1) = m ^ Nat.gcd a b - 1`. -/
theorem gcd_pow_sub_one (m a b : ℕ) :
    Nat.gcd (m ^ a - 1) (m ^ b - 1) = m ^ Nat.gcd a b - 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hz : ∀ k : ℕ, (0 : ℕ) ^ k - 1 = 0 := fun k ↦ by
      cases k <;> simp
    rw [hz a, hz b, hz (Nat.gcd a b), Nat.gcd_zero_left]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    suffices h : ∀ s a b : ℕ, a + b ≤ s →
        Nat.gcd (m ^ a - 1) (m ^ b - 1) = m ^ Nat.gcd a b - 1 from
      h (a + b) a b le_rfl
    intro s
    induction s with
    | zero =>
      intro a b hs
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      simp
    | succ s ih =>
      intro a b hs
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      rcases le_total a b with hab | hba
      · have hdecomp : m ^ b - 1 = m ^ (b - a) * (m ^ a - 1) + (m ^ (b - a) - 1) := by
          have h1 : 1 ≤ m ^ a := Nat.one_le_pow a m hm
          have h2 : 1 ≤ m ^ b := Nat.one_le_pow b m hm
          have h3 : 1 ≤ m ^ (b - a) := Nat.one_le_pow (b - a) m hm
          zify [h1, h2, h3]
          calc
            (m : ℤ) ^ b - 1 = (m : ℤ) ^ (a + (b - a)) - 1 := by
              rw [Nat.add_sub_of_le hab]
            _ = (m : ℤ) ^ (b - a) * ((m : ℤ) ^ a - 1) + ((m : ℤ) ^ (b - a) - 1) := by
              rw [pow_add]
              ring
        rw [hdecomp, gcd_dvd_add_mul_left, ← gcd_sub_right_of_le hab]
        exact ih a (b - a) (by omega)
      · rw [Nat.gcd_comm, Nat.gcd_comm a b]
        have hdecomp : m ^ a - 1 = m ^ (a - b) * (m ^ b - 1) + (m ^ (a - b) - 1) := by
          have h1 : 1 ≤ m ^ b := Nat.one_le_pow b m hm
          have h2 : 1 ≤ m ^ a := Nat.one_le_pow a m hm
          have h3 : 1 ≤ m ^ (a - b) := Nat.one_le_pow (a - b) m hm
          zify [h1, h2, h3]
          calc
            (m : ℤ) ^ a - 1 = (m : ℤ) ^ (b + (a - b)) - 1 := by
              rw [Nat.add_sub_of_le hba]
            _ = (m : ℤ) ^ (a - b) * ((m : ℤ) ^ b - 1) + ((m : ℤ) ^ (a - b) - 1) := by
              rw [pow_add]
              ring
        rw [hdecomp, gcd_dvd_add_mul_left, ← gcd_sub_right_of_le hba]
        exact ih b (a - b) (by omega)

/-- Characteristic-two case of Lemma 1: for `1 ≤ k`,
`Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = (2 ^ Nat.gcd (2 * k) n - 1) / (2 ^ Nat.gcd k n - 1)`. -/
theorem gcd_two_pow_add_one_two_pow_sub_one {k : ℕ} (n : ℕ) (hk : 1 ≤ k) :
    Nat.gcd (2 ^ k + 1) (2 ^ n - 1) =
      (2 ^ Nat.gcd (2 * k) n - 1) / (2 ^ Nat.gcd k n - 1) := by
  have hodd : Odd (2 ^ k - 1) := by
    have hk' : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
    exact ⟨2 ^ (k - 1) - 1, by omega⟩
  have hcop : Nat.Coprime (2 ^ k + 1) (2 ^ k - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd2 : Nat.gcd (2 ^ k + 1) (2 ^ k - 1) ∣ 2 := by
      have hsum : (2 ^ k - 1) + 2 = 2 ^ k + 1 := by
        have := Nat.one_le_pow k 2 (by decide)
        omega
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp
        (hsum.symm ▸ Nat.gcd_dvd_left _ _)
    have hdvd_odd : Odd (Nat.gcd (2 ^ k + 1) (2 ^ k - 1)) :=
      hodd.of_dvd_nat (Nat.gcd_dvd_right _ _)
    have hle : Nat.gcd (2 ^ k + 1) (2 ^ k - 1) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    rcases hdvd_odd with ⟨m, hm⟩
    omega
  have hmul : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by decide)
    zify [h1, h2]
    rw [two_mul, pow_add]
    ring
  have hprod : Nat.gcd (2 ^ (2 * k) - 1) (2 ^ n - 1) =
      Nat.gcd (2 ^ k + 1) (2 ^ n - 1) * Nat.gcd (2 ^ k - 1) (2 ^ n - 1) := by
    rw [← hmul, Nat.gcd_comm, hcop.gcd_mul (2 ^ n - 1), Nat.gcd_comm (2 ^ n - 1),
      Nat.gcd_comm (2 ^ n - 1)]
  rw [gcd_pow_sub_one 2 (2 * k) n, gcd_pow_sub_one 2 k n] at hprod
  have hg : 1 ≤ Nat.gcd k n := Nat.gcd_pos_of_pos_left n hk
  have hpos : 0 < 2 ^ Nat.gcd k n - 1 := by
    have : 2 ≤ 2 ^ Nat.gcd k n := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.gcd k n := Nat.pow_le_pow_right (by decide) hg
    omega
  rw [hprod, Nat.mul_div_cancel _ hpos]

private lemma odd_pow_add_one_even {p k : ℕ} (hp : Odd p) : Even (p ^ k + 1) :=
  (hp.pow).add_odd odd_one

private lemma odd_pow_sub_one_even {p n : ℕ} (hp : Odd p) : Even (p ^ n - 1) := by
  rcases (hp.pow : Odd (p ^ n)) with ⟨r, hr⟩
  exact ⟨r, by rw [hr]; omega⟩

private lemma pow_sub_one_dvd_pow_mul_sub_one (a r : ℕ) : a - 1 ∣ a ^ r - 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · cases r <;> simp
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  induction r with
  | zero => simp
  | succ r ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨a * t + 1, ?_⟩
    have h1 : 1 ≤ a ^ r := Nat.one_le_pow r a ha
    have h2 : 1 ≤ a ^ (r + 1) := Nat.one_le_pow (r + 1) a ha
    zify [ha, h1, h2] at ht ⊢
    calc
      (a : ℤ) ^ (r + 1) - 1 = a * (a ^ r - 1) + (a - 1) := by ring
      _ = a * ((a - 1) * t) + (a - 1) := by rw [ht]
      _ = (a - 1) * (a * t + 1) := by ring

private lemma gcd_setup {k n : ℕ} (hn : 1 ≤ n) :
    0 < Nat.gcd n k ∧ Nat.gcd n k ∣ k ∧ Nat.gcd n k ∣ n ∧ Nat.gcd k n = Nat.gcd n k :=
  ⟨Nat.gcd_pos_of_pos_left k hn, Nat.gcd_dvd_right n k, Nat.gcd_dvd_left n k, Nat.gcd_comm k n⟩

private lemma gcd_two_mul_eq_gcd_of_odd_div {k n : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n)
    (hodd : Odd (n / Nat.gcd n k)) : Nat.gcd (2 * k) n = Nat.gcd k n := by
  set g := Nat.gcd n k
  obtain ⟨hg_pos, hg_k, hg_n, hgn⟩ := gcd_setup (k := k) hn
  rw [hgn]
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_of_dvd_right hg_k 2) hg_n)
  set d := Nat.gcd (2 * k) n
  have hgd : g ∣ d := Nat.dvd_gcd (dvd_mul_of_dvd_right hg_k 2) hg_n
  rcases hgd with ⟨m, hm⟩
  have hmn : m ∣ n / g := by
    have : g * m ∣ g * (n / g) := by
      rw [← hm, Nat.mul_div_cancel' hg_n]
      exact Nat.gcd_dvd_right _ _
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos this
  have hm_odd : Odd m := hodd.of_dvd_nat hmn
  have hm_cop : Nat.Coprime m 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd2 : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
    have hodd_gcd : Odd (Nat.gcd m 2) := hm_odd.of_dvd_nat (Nat.gcd_dvd_left m 2)
    have hle : Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    rcases hodd_gcd with ⟨r, hr⟩
    omega
  have hmk2 : m ∣ 2 * (k / g) := by
    have : g * m ∣ g * (2 * (k / g)) := by
      rw [← hm, mul_left_comm, Nat.mul_div_cancel' hg_k]
      exact Nat.gcd_dvd_left _ _
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos this
  have hmk : m ∣ k / g := hm_cop.dvd_of_dvd_mul_left hmk2
  have hdk : d ∣ k := by
    rw [hm, ← Nat.mul_div_cancel' hg_k]
    exact Nat.mul_dvd_mul_left g hmk
  exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hdk

/-- Odd-characteristic Lemma 1 (`n / gcd(n, k)` odd): for odd `p` and `1 ≤ k, n` with
`Odd (n / Nat.gcd n k)`, `Nat.gcd (p ^ k + 1) (p ^ n - 1) = 2`. -/
theorem gcd_pow_add_one_pow_sub_one_of_odd_div {p k n : ℕ} (hp : Odd p) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hodd : Odd (n / Nat.gcd n k)) :
    Nat.gcd (p ^ k + 1) (p ^ n - 1) = 2 := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
  have h2_left : 2 ∣ p ^ k + 1 := even_iff_two_dvd.mp (odd_pow_add_one_even hp)
  have h2_right : 2 ∣ p ^ n - 1 := even_iff_two_dvd.mp (odd_pow_sub_one_even hp)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd h2_left h2_right)
  set d := Nat.gcd (p ^ k + 1) (p ^ n - 1)
  have hd_mul : d ∣ p ^ (2 * k) - 1 := by
    have hmul : (p ^ k + 1) * (p ^ k - 1) = p ^ (2 * k) - 1 := by
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
      have h2 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p hp1
      zify [h1, h2]
      rw [two_mul, pow_add]
      ring
    rw [← hmul]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hdg : d ∣ p ^ Nat.gcd k n - 1 := by
    have h1 := Nat.dvd_gcd hd_mul (Nat.gcd_dvd_right _ _)
    rwa [gcd_pow_sub_one p (2 * k) n, gcd_two_mul_eq_gcd_of_odd_div hk hn hodd] at h1
  set g := Nat.gcd k n
  have hgk : g ∣ k := Nat.gcd_dvd_left k n
  have hg_sub : p ^ g - 1 ∣ p ^ k - 1 := by
    rcases hgk with ⟨r, hr⟩
    rw [hr, pow_mul]
    exact pow_sub_one_dvd_pow_mul_sub_one (p ^ g) r
  have hdk_sub : d ∣ p ^ k - 1 := dvd_trans hdg hg_sub
  have hdk_add : d ∣ p ^ k + 1 := Nat.gcd_dvd_left _ _
  have hsum : (p ^ k - 1) + 2 = p ^ k + 1 := by
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
    omega
  exact (Nat.dvd_add_right hdk_sub).mp (hsum.symm ▸ hdk_add)

private lemma int_pow_odd_add_one_factor (a : ℤ) (r : ℕ) :
    ∃ S : ℤ, a ^ (2 * r + 1) + 1 = (a + 1) * S ∧ (a - 1) ∣ (S - 1) := by
  induction r with
  | zero => exact ⟨1, by ring, by simp⟩
  | succ r ih =>
    rcases ih with ⟨S, hmul, hdvd⟩
    refine ⟨a ^ 2 * S - (a - 1), ?_, ?_⟩
    · calc
        a ^ (2 * (r + 1) + 1) + 1 = a ^ 2 * (a ^ (2 * r + 1) + 1) - (a ^ 2 - 1) := by
          rw [mul_add, mul_one, pow_add]
          ring
        _ = a ^ 2 * ((a + 1) * S) - (a + 1) * (a - 1) := by
          rw [hmul]
          ring
        _ = (a + 1) * (a ^ 2 * S - (a - 1)) := by ring
    · have hsub : (a ^ 2 * S - (a - 1)) - 1 = a ^ 2 * (S - 1) + a * (a - 1) := by ring
      rw [hsub]
      exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_left _ _)

private lemma gcd_two_mul_eq_two_mul_gcd_of_even_div {k n : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n)
    (heven : Even (n / Nat.gcd n k)) : Nat.gcd (2 * k) n = 2 * Nat.gcd k n := by
  set g := Nat.gcd n k
  obtain ⟨hg_pos, hg_k, hg_n, hgn⟩ := gcd_setup (k := k) hn
  rw [hgn]
  rcases heven with ⟨m, hm⟩
  have hn_eq : n = 2 * g * m := by
    calc
      n = g * (n / g) := (Nat.mul_div_cancel' hg_n).symm
      _ = g * (m + m) := by rw [hm]
      _ = 2 * g * m := by ring
  have hk_odd : Odd (k / g) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨r, hr⟩
    have h2g_k : 2 * g ∣ k := by
      refine ⟨r, ?_⟩
      calc
        k = g * (k / g) := (Nat.mul_div_cancel' hg_k).symm
        _ = g * (r + r) := by rw [hr]
        _ = 2 * g * r := by ring
    have h2g_n : 2 * g ∣ n := ⟨m, hn_eq⟩
    have h2g_g : 2 * g ∣ g := Nat.dvd_gcd h2g_n h2g_k
    have hle : 2 * g ≤ g := Nat.le_of_dvd hg_pos h2g_g
    omega
  refine Nat.dvd_antisymm ?_ ?_
  · set d := Nat.gcd (2 * k) n
    have h2g_d : 2 * g ∣ d := by
      refine Nat.dvd_gcd ?_ ⟨m, hn_eq⟩
      rcases hg_k with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    rcases h2g_d with ⟨q, hq⟩
    have hqm : q ∣ m := by
      have : 2 * g * q ∣ 2 * g * m := by
        rw [← hq, ← hn_eq]
        exact Nat.gcd_dvd_right _ _
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
    have hqk : q ∣ k / g := by
      have : 2 * g * q ∣ 2 * g * (k / g) := by
        rw [← hq, mul_assoc, Nat.mul_div_cancel' hg_k]
        exact Nat.gcd_dvd_left _ _
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
    have hqg_n : g * q ∣ n := by
      rw [hn_eq]
      exact ⟨2 * (m / q), by
        calc
          2 * g * m = 2 * g * (q * (m / q)) := by rw [Nat.mul_div_cancel' hqm]
          _ = g * q * (2 * (m / q)) := by ring⟩
    have hqg_k : g * q ∣ k := by
      calc
        g * q ∣ g * (k / g) := Nat.mul_dvd_mul_left g hqk
        _ = k := Nat.mul_div_cancel' hg_k
    have hqg_g : g * q ∣ g := Nat.dvd_gcd hqg_n hqg_k
    have hq_le : g * q ≤ g := Nat.le_of_dvd hg_pos hqg_g
    have hq1 : q = 1 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · exfalso
        have hpos_d : 0 < d := Nat.gcd_pos_of_pos_right _ hn
        rw [hq, mul_zero] at hpos_d
        exact (lt_irrefl 0) hpos_d
      · have hq_le' : g * q ≤ g * 1 := by simpa only [mul_one] using hq_le
        have : q ≤ 1 := Nat.le_of_mul_le_mul_left hq_le' hg_pos
        omega
    rw [hq, hq1, mul_one]
  · refine Nat.dvd_gcd ?_ ⟨m, hn_eq⟩
    have hg_k' : g ∣ k := hg_k
    rcases hg_k' with ⟨t, ht⟩
    exact ⟨t, by conv_lhs => rw [ht]; exact (mul_assoc 2 g t).symm⟩

/-- Odd-characteristic Lemma 1 (`n / gcd(n, k)` even): for odd `p` and `1 ≤ k, n` with
`Even (n / Nat.gcd n k)`, `Nat.gcd (p ^ k + 1) (p ^ n - 1) = p ^ Nat.gcd k n + 1`. -/
theorem gcd_pow_add_one_pow_sub_one_of_even_div {p k n : ℕ} (hp : Odd p) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (heven : Even (n / Nat.gcd n k)) :
    Nat.gcd (p ^ k + 1) (p ^ n - 1) = p ^ Nat.gcd k n + 1 := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
  set g := Nat.gcd n k
  obtain ⟨hg_pos, hg_k, hg_n, hgn⟩ := gcd_setup (k := k) hn
  rw [hgn]
  rcases heven with ⟨m, hm⟩
  have hn_eq : n = (2 * g) * m := by
    calc
      n = g * (n / g) := (Nat.mul_div_cancel' hg_n).symm
      _ = g * (m + m) := by rw [hm]
      _ = 2 * g * m := by ring
  have hk_odd : Odd (k / g) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨r, hr⟩
    have h2g_k : 2 * g ∣ k := by
      refine ⟨r, ?_⟩
      calc
        k = g * (k / g) := (Nat.mul_div_cancel' hg_k).symm
        _ = g * (r + r) := by rw [hr]
        _ = 2 * g * r := by ring
    have h2g_n : 2 * g ∣ n := ⟨m, hn_eq⟩
    have h2g_g : 2 * g ∣ g := Nat.dvd_gcd h2g_n h2g_k
    have hle : 2 * g ≤ g := Nat.le_of_dvd hg_pos h2g_g
    omega
  rcases hk_odd with ⟨r, hr⟩
  have hk_eq : k = g * (2 * r + 1) := by
    rw [← hr, Nat.mul_div_cancel' hg_k]
  obtain ⟨S, hS_eq, hS_dvd⟩ := int_pow_odd_add_one_factor (p ^ g : ℤ) r
  have hS_nonneg : 0 ≤ S := by
    have hpg : (0 : ℤ) < (p : ℤ) ^ g + 1 := by positivity
    have hpk : (0 : ℤ) < ((p ^ g : ℤ)) ^ (2 * r + 1) + 1 := by positivity
    nlinarith
  set Sn : ℕ := S.toNat
  have hSn_coe : (Sn : ℤ) = S := Int.toNat_of_nonneg hS_nonneg
  have hpk_mul : p ^ k + 1 = (p ^ g + 1) * Sn := by
    zify
    rw [hSn_coe, hk_eq, pow_mul, ← hS_eq]
  have h2g_mul : (p ^ g + 1) * (p ^ g - 1) = p ^ (2 * g) - 1 := by
    have h1 : 1 ≤ p ^ g := Nat.one_le_pow g p hp1
    have h2 : 1 ≤ p ^ (2 * g) := Nat.one_le_pow (2 * g) p hp1
    zify [h1, h2]
    rw [two_mul, pow_add]
    ring
  have hpn_dvd : p ^ g + 1 ∣ p ^ n - 1 := by
    refine dvd_trans ⟨p ^ g - 1, h2g_mul.symm⟩ ?_
    conv_rhs => rw [hn_eq, pow_mul]
    exact pow_sub_one_dvd_pow_mul_sub_one (p ^ (2 * g)) m
  have hpk_dvd : p ^ g + 1 ∣ p ^ k + 1 := ⟨Sn, hpk_mul⟩
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hpk_dvd hpn_dvd)
  set d := Nat.gcd (p ^ k + 1) (p ^ n - 1)
  have hd_mul : d ∣ p ^ (2 * k) - 1 := by
    have hmul : (p ^ k + 1) * (p ^ k - 1) = p ^ (2 * k) - 1 := by
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
      have h2 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p hp1
      zify [h1, h2]
      rw [two_mul, pow_add]
      ring
    rw [← hmul]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hd_p2g : d ∣ (p ^ g + 1) * (p ^ g - 1) := by
    rw [h2g_mul]
    have h1 := Nat.dvd_gcd hd_mul (Nat.gcd_dvd_right _ _)
    rwa [gcd_pow_sub_one p (2 * k) n,
      gcd_two_mul_eq_two_mul_gcd_of_even_div hk hn (⟨m, hm⟩), hgn] at h1
  have hcop : Nat.Coprime Sn (p ^ g - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : 1 ≤ p ^ g := Nat.one_le_pow g p hp1
    rcases hS_dvd with ⟨t, ht⟩
    have h1 : (Nat.gcd Sn (p ^ g - 1) : ℤ) ∣ 1 := by
      have hd1 : (Nat.gcd Sn (p ^ g - 1) : ℤ) ∣ (Sn : ℤ) := Int.natCast_dvd_natCast.mpr
        (Nat.gcd_dvd_left _ _)
      have hd2 : (Nat.gcd Sn (p ^ g - 1) : ℤ) ∣ ((p ^ g - 1 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      rw [Nat.cast_sub hg1, Nat.cast_pow, Nat.cast_one] at hd2
      have hd3 : (Nat.gcd Sn (p ^ g - 1) : ℤ) ∣ S - 1 := dvd_trans hd2 (ht ▸ dvd_mul_right _ _)
      rw [← hSn_coe] at hd3
      exact (dvd_sub_right hd1).mp hd3
    have hd1_nat : Nat.gcd Sn (p ^ g - 1) ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact Nat.dvd_one.mp hd1_nat
  have hd_pk : d ∣ (p ^ g + 1) * Sn := by
    rw [← hpk_mul]
    exact Nat.gcd_dvd_left _ _
  have hgcd_eq : Nat.gcd ((p ^ g + 1) * Sn) ((p ^ g + 1) * (p ^ g - 1)) = p ^ g + 1 := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  rw [← hgcd_eq]
  exact Nat.dvd_gcd hd_pk hd_p2g

/-- **Lemma 1** (`arXiv:2201.06172v1`, Section 2): for `p = 2` or odd `p` and `1 ≤ k, n`,
evaluates `Nat.gcd (p ^ k + 1) (p ^ n - 1)`. -/
theorem gcd_pow_add_one_pow_sub_one {p k n : ℕ} (hp : p = 2 ∨ Odd p) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Nat.gcd (p ^ k + 1) (p ^ n - 1) =
      if p = 2 then (2 ^ Nat.gcd (2 * k) n - 1) / (2 ^ Nat.gcd k n - 1)
      else if Odd (n / Nat.gcd n k) then 2
      else p ^ Nat.gcd k n + 1 := by
  split_ifs with hp2 hodd
  · subst hp2
    exact gcd_two_pow_add_one_two_pow_sub_one n hk
  · have hp_odd : Odd p := hp.resolve_left hp2
    exact gcd_pow_add_one_pow_sub_one_of_odd_div hp_odd hk hn hodd
  · have hp_odd : Odd p := hp.resolve_left hp2
    exact gcd_pow_add_one_pow_sub_one_of_even_div hp_odd hk hn
      (Nat.not_odd_iff_even.mp hodd)

end GCDIdentities

section QuadraticEquations

private lemma two_eq_zero_of_algebra_zmod_two {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    (2 : F) = 0 := by
  have h := (map_natCast (algebraMap (ZMod 2) F) 2).symm
  simp only [Nat.cast_ofNat] at h
  rw [h, show (2 : ZMod 2) = 0 from rfl, map_zero]

private lemma add_self_eq_zero_of_algebra_zmod_two {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (x : F) : x + x = 0 := by
  calc
    x + x = (2 : F) * x := (two_mul x).symm
    _ = 0 := by rw [two_eq_zero_of_algebra_zmod_two, zero_mul]

private lemma neg_eq_self_of_algebra_zmod_two {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (x : F) : -x = x := by
  exact neg_eq_of_add_eq_zero_right (add_self_eq_zero_of_algebra_zmod_two x)

/-- In characteristic two, every element of a finite field has a unique square root:
`Nat.card {x : F // x ^ 2 = b} = 1`. -/
theorem card_sq_eq_charTwo {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (b : F) :
    Nat.card {x : F // x ^ 2 = b} = 1 := by
  have hbij : Function.Bijective (fun x : F ↦ x ^ 2) := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro x y hxy
    dsimp only at hxy
    have hsub : (x - y) ^ 2 = 0 := by
      have hsq : (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
      rw [hsq, two_eq_zero_of_algebra_zmod_two, zero_mul, zero_mul, sub_zero, hxy,
        add_self_eq_zero_of_algebra_zmod_two]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  obtain ⟨x₀, hx₀⟩ := hbij.surjective b
  have e : {x : F // x ^ 2 = b} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨x₀, hx₀⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.injective (hx₀.trans hx.symm))
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- **Lemma 2(i)** (`quadraticequationsolution` (i)): over a finite field of characteristic `2`,
for `a ≠ 0`, `x ^ 2 + a * x + b = 0` has `2` solutions if
`Algebra.trace (ZMod 2) F (b / a ^ 2) = 0`, and `0` solutions otherwise. -/
theorem card_quadratic_eq_zero_charTwo {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {a : F} (ha : a ≠ 0) (b : F) :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} =
      if Algebra.trace (ZMod 2) F (b / a ^ 2) = 0 then 2 else 0 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have e : {x : F // x ^ 2 + a * x + b = 0} ≃
      {y : F // y ^ Nat.card (ZMod 2) - y = b / a ^ 2} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x / a, by
        rw [Nat.card_zmod]
        have heq : (x / a) ^ 2 - x / a = (x ^ 2 + a * x + b - b) / a ^ 2 := by
          rw [add_sub_cancel_right]
          have hsub : x / a = -(x / a) := (neg_eq_self_of_algebra_zmod_two _).symm
          rw [sub_eq_add_neg, ← hsub]
          field_simp [ha]
        rw [heq, hx, zero_sub, neg_eq_self_of_algebra_zmod_two, eq_div_iff ha2]
        field_simp [ha]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨a * y, by
        rw [Nat.card_zmod] at hy
        have hsub : y = -y := (neg_eq_self_of_algebra_zmod_two y).symm
        have hy' : y ^ 2 + y + b / a ^ 2 = 0 := by
          calc
            y ^ 2 + y + b / a ^ 2 = (y ^ 2 - y) + b / a ^ 2 := by
              rw [sub_eq_add_neg, ← hsub]
            _ = b / a ^ 2 + b / a ^ 2 := by rw [hy]
            _ = 0 := add_self_eq_zero_of_algebra_zmod_two _
        calc
          (a * y) ^ 2 + a * (a * y) + b = a ^ 2 * (y ^ 2 + y + b / a ^ 2) := by
            field_simp [ha]
          _ = 0 := by rw [hy', mul_zero]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (mul_div_cancel₀ x ha)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (mul_div_cancel_left₀ y ha) }
  rw [Nat.card_congr e, FiniteField.natCard_pow_natCard_sub_fiber, Nat.card_zmod]

/-- In characteristic `2`, `x ^ 2 + a * x + b = 0` (`a ≠ 0`) has `2` solutions iff
`Algebra.trace (ZMod 2) F (b / a ^ 2) = 0`. -/
theorem card_quadratic_eq_zero_charTwo_eq_two_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) (b : F) :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} = 2 ↔
      Algebra.trace (ZMod 2) F (b / a ^ 2) = 0 := by
  rw [card_quadratic_eq_zero_charTwo ha b]
  split_ifs with h <;> simp [h]

/-- In characteristic `2`, `x ^ 2 + a * x + b = 0` (`a ≠ 0`) has `0` solutions iff
`Algebra.trace (ZMod 2) F (b / a ^ 2) ≠ 0`. -/
theorem card_quadratic_eq_zero_charTwo_eq_zero_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) (b : F) :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} = 0 ↔
      Algebra.trace (ZMod 2) F (b / a ^ 2) ≠ 0 := by
  rw [card_quadratic_eq_zero_charTwo ha b]
  split_ifs with h <;> simp [h]

/-- **Lemma 2(ii)** (integer form): over a finite field `F` of odd characteristic, the number of
solutions to `x ^ 2 + a * x + b = 0` equals `quadraticChar F (a ^ 2 - 4 * b) + 1`. -/
theorem card_quadratic_eq_zero_odd_int {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : F) :
    (Nat.card {x : F // x ^ 2 + a * x + b = 0} : ℤ) =
      quadraticChar F (a ^ 2 - 4 * b) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have e : {x : F // x ^ 2 + a * x + b = 0} ≃ {y : F // y ^ 2 = a ^ 2 - 4 * b} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨2 * x + a, by linear_combination 4 * hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(y - a) / 2, by
        have h4 : (4 : F) ≠ 0 := by
          have : (4 : F) = 2 * 2 := by ring
          rw [this]
          exact mul_ne_zero h2 h2
        calc
          ((y - a) / 2) ^ 2 + a * ((y - a) / 2) + b = (y ^ 2 - (a ^ 2 - 4 * b)) / 4 := by
            field_simp [h2]
            ring
          _ = 0 := by rw [hy, sub_self, zero_div]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by field_simp [h2]; ring)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by field_simp [h2]; ring) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun y : F ↦ y ^ 2 = a ^ 2 - 4 * b).card =
      ({y : F | y ^ 2 = a ^ 2 - 4 * b}.toFinset).card := by
    congr 1
    ext y
    simp
  rw [hcard, quadraticChar_card_sqrts hF (a ^ 2 - 4 * b)]

/-- **Lemma 2(ii)** (`quadraticequationsolution` (ii)): over a finite field `F` of odd
characteristic, `x ^ 2 + a * x + b = 0` has `1` solution if `a ^ 2 - 4 * b = 0`, `2` solutions if
`a ^ 2 - 4 * b` is a nonzero square, and `0` solutions otherwise. -/
theorem card_quadratic_eq_zero_odd {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (a b : F) [Decidable (a ^ 2 - 4 * b = 0)]
    [Decidable (IsSquare (a ^ 2 - 4 * b))] :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} =
      if a ^ 2 - 4 * b = 0 then 1 else if IsSquare (a ^ 2 - 4 * b) then 2 else 0 := by
  classical
  let _ := Fintype.ofFinite F
  have hint := card_quadratic_eq_zero_odd_int hF a b
  split_ifs with hd hsq
  · rw [hd, MulChar.map_zero, zero_add] at hint
    omega
  · rw [(quadraticChar_one_iff_isSquare hd).mpr hsq] at hint
    omega
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq] at hint
    omega

/-- Over a finite field of odd characteristic, `x ^ 2 + a * x + b = 0` has `2` solutions iff
`quadraticChar F (a ^ 2 - 4 * b) = 1`. -/
theorem card_quadratic_eq_zero_odd_eq_two_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : F) :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} = 2 ↔
      quadraticChar F (a ^ 2 - 4 * b) = 1 := by
  have hint := card_quadratic_eq_zero_odd_int hF a b
  omega

/-- Over a finite field of odd characteristic, `x ^ 2 + a * x + b = 0` has `1` solution iff
`a ^ 2 - 4 * b = 0`. -/
theorem card_quadratic_eq_zero_odd_eq_one_iff {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (a b : F) :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} = 1 ↔ a ^ 2 - 4 * b = 0 := by
  classical
  let _ := Fintype.ofFinite F
  have hint := card_quadratic_eq_zero_odd_int hF a b
  rw [← quadraticChar_eq_zero_iff (F := F)]
  omega

/-- Over a finite field of odd characteristic, `x ^ 2 + a * x + b = 0` has `0` solutions iff
`quadraticChar F (a ^ 2 - 4 * b) = -1`. -/
theorem card_quadratic_eq_zero_odd_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : F) :
    Nat.card {x : F // x ^ 2 + a * x + b = 0} = 0 ↔
      quadraticChar F (a ^ 2 - 4 * b) = -1 := by
  have hint := card_quadratic_eq_zero_odd_int hF a b
  omega

/-- Over a finite field of odd characteristic, for `a₂ ≠ 0`, the number of solutions to
`a₂ * x ^ 2 + a₁ * x + a₀ = 0` equals `quadraticChar F (a₁ ^ 2 - 4 * a₂ * a₀) + 1`. -/
theorem card_quadratic_general_odd_int {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    (Nat.card {x : F // a₂ * x ^ 2 + a₁ * x + a₀ = 0} : ℤ) =
      quadraticChar F (a₁ ^ 2 - 4 * a₂ * a₀) + 1 := by
  have e : {x : F // a₂ * x ^ 2 + a₁ * x + a₀ = 0} ≃
      {x : F // x ^ 2 + (a₁ / a₂) * x + (a₀ / a₂) = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      constructor <;> intro hx
      · calc
          x ^ 2 + (a₁ / a₂) * x + (a₀ / a₂) = (a₂ * x ^ 2 + a₁ * x + a₀) / a₂ := by
            field_simp [ha₂]
          _ = 0 := by rw [hx, zero_div]
      · calc
          a₂ * x ^ 2 + a₁ * x + a₀ = a₂ * (x ^ 2 + (a₁ / a₂) * x + (a₀ / a₂)) := by
            field_simp [ha₂]
          _ = 0 := by rw [hx, mul_zero]
  rw [Nat.card_congr e, card_quadratic_eq_zero_odd_int hF (a₁ / a₂) (a₀ / a₂)]
  have hdisc : (a₁ / a₂) ^ 2 - 4 * (a₀ / a₂) = (a₁ ^ 2 - 4 * a₂ * a₀) * (a₂⁻¹) ^ 2 := by
    field_simp [ha₂]
  rw [hdisc, map_mul, quadraticChar_sq_one' (inv_ne_zero ha₂), mul_one]

end QuadraticEquations

section CharacterSum

/-- **Lemma 3** (`charactersumquadratic`, Lidl–Niederreiter Theorem 5.48): over a finite field `F`
of odd characteristic with `a₂ ≠ 0` and discriminant `d = a₁ ^ 2 - 4 * a₀ * a₂`,
`∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀)` equals
`((Fintype.card F : ℤ) - 1) * quadraticChar F a₂` when `d = 0` and `-quadraticChar F a₂`
when `d ≠ 0`. -/
theorem sum_quadraticChar_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    ∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F a₂
      else -quadraticChar F a₂ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h4a : (4 : F) * a₂ ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 ha₂)
  set c : F := (a₁ ^ 2 - 4 * a₀ * a₂) / (4 * a₂ ^ 2)
  have hshift : ∀ x : F,
      a₂ * x ^ 2 + a₁ * x + a₀ = a₂ * ((x + a₁ / (2 * a₂)) ^ 2 - c) := by
    intro x
    dsimp only [c]
    field_simp [h2, h4, ha₂]
    ring
  have hsum_eq : ∑ x : F, quadraticChar F (a₂ * x ^ 2 + a₁ * x + a₀) =
      quadraticChar F a₂ * ∑ u : F, quadraticChar F (u ^ 2 - c) := by
    simp_rw [hshift, map_mul, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (a₁ / (2 * a₂))) (fun u : F ↦ quadraticChar F (u ^ 2 - c))
  rw [hsum_eq]
  split_ifs with hd
  · have hc0 : c = 0 := by simp [c, hd]
    have hsub0 : ∀ u : F, quadraticChar F (u ^ 2 - c) = quadraticChar F (u ^ 2) := by
      intro u; rw [hc0, sub_zero]
    simp_rw [hsub0]
    have hsum_sq : ∑ u : F, quadraticChar F (u ^ 2) = (Fintype.card F : ℤ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_pow two_ne_zero,
        quadraticChar_zero, zero_add]
      have hconst : ∀ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u ^ 2) = 1 := by
        intro u hu
        exact quadraticChar_sq_one' (Finset.mem_erase.mp hu).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, nsmul_eq_mul, mul_one]
      have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
      zify [h1]
    rw [hsum_sq, mul_comm]
  · have hc0 : c ≠ 0 := div_ne_zero hd h4a
    have hsum_neq : ∑ u : F, quadraticChar F (u ^ 2 - c) = -1 := by
      have hpair : ∑ u : F, (quadraticChar F (u ^ 2 - c) + 1) =
          (Nat.card {p : F × F // p.1 ^ 2 - p.2 ^ 2 = c} : ℤ) := by
        have hfib : ∀ u : F, quadraticChar F (u ^ 2 - c) + 1 =
            (Nat.card {y : F // y ^ 2 = u ^ 2 - c} : ℤ) := by
          intro u
          have := quadraticChar_card_sqrts hF (u ^ 2 - c)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hcard : (Finset.univ.filter fun y : F ↦ y ^ 2 = u ^ 2 - c).card =
              ({y : F | y ^ 2 = u ^ 2 - c}.toFinset).card := by
            congr 1; ext y; simp
          rw [hcard]
          exact this.symm
        simp_rw [hfib, ← Nat.cast_sum]
        congr 1
        have esig : {p : F × F // p.1 ^ 2 - p.2 ^ 2 = c} ≃
            Σ u : F, {y : F // y ^ 2 = u ^ 2 - c} :=
          { toFun := fun ⟨⟨u, y⟩, h⟩ ↦ ⟨u, ⟨y, by linear_combination -h⟩⟩
            invFun := fun ⟨u, ⟨y, h⟩⟩ ↦ ⟨(u, y), by linear_combination -h⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
        rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp_rw [Nat.card_eq_fintype_card]
      have e_st : {p : F × F // p.1 ^ 2 - p.2 ^ 2 = c} ≃ {s : F // s ≠ 0} :=
        { toFun := fun ⟨⟨u, y⟩, h⟩ ↦ ⟨u - y, fun h0 ↦ hc0 (by
            have h1 : u ^ 2 - y ^ 2 = (u - y) * (u + y) := by ring
            rw [← h, h1, h0, zero_mul])⟩
          invFun := fun ⟨s, hs⟩ ↦ ⟨((s + c / s) / 2, (c / s - s) / 2), by
            field_simp [h2, hs]
            ring⟩
          left_inv := fun ⟨⟨u, y⟩, h⟩ ↦ Subtype.ext <| Prod.ext
            (by
              dsimp only
              have hs0 : u - y ≠ 0 := fun h0 ↦ hc0 (by
                have h1 : u ^ 2 - y ^ 2 = (u - y) * (u + y) := by ring
                rw [← h, h1, h0, zero_mul])
              have hprod : (u + y) * (u - y) = c := by linear_combination h
              have hdiv : c / (u - y) = u + y := div_eq_of_eq_mul hs0 hprod.symm
              rw [hdiv]
              field_simp [h2]
              ring)
            (by
              dsimp only
              have hs0 : u - y ≠ 0 := fun h0 ↦ hc0 (by
                have h1 : u ^ 2 - y ^ 2 = (u - y) * (u + y) := by ring
                rw [← h, h1, h0, zero_mul])
              have hprod : (u + y) * (u - y) = c := by linear_combination h
              have hdiv : c / (u - y) = u + y := div_eq_of_eq_mul hs0 hprod.symm
              rw [hdiv]
              field_simp [h2]
              ring)
          right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by field_simp [h2, hs]; ring) }
      have hcard_s : Nat.card {s : F // s ≠ 0} = Fintype.card F - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hpart : Finset.univ.filter (fun s : F ↦ s ≠ 0) = Finset.univ.erase (0 : F) := by
          ext s; simp
        rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      rw [Nat.card_congr e_st, hcard_s] at hpair
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        at hpair
      have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
      zify [h1] at hpair
      omega
    rw [hsum_neq, mul_neg_one]

end CharacterSum

end Papers.arxiv_2201_06172

end
