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

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2201_06172.Defs

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2201_06172.Lemmas
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Quadratic-Extension Image Parameterization for $x^{(p^k + 1)/2}$

This module defines the half-power function $F(x) = x^{(p^k + 1)/2}$ and establishes the
number-theoretic gcd identities, finite-field quadratic-extension existence, cyclic-unit kernel
counting formulas, and quadratic-extension $\theta$-parameterization of
$\Delta_{-1}(x) = (x + 1)^{(p^k + 1)/2} + x^{(p^k + 1)/2}$ used in the proofs of `Theorem 6`
(`poddp+1/2-1`) and `Theorem 7` (`poddp+1/2-3`) of Zhang–Yan (`arXiv:2201.06172v1`).

## Main declarations

* `Papers.arxiv_2201_06172.halfPow`: the power function $F(x) = x^{(p^k + 1)/2}$.
* `Papers.arxiv_2201_06172.odd_k_of_coprime_even_div`,
  `Papers.arxiv_2201_06172.odd_pow_add_one_div_add_one`,
  `Papers.arxiv_2201_06172.two_mul_add_one_dvd_pow_even_sub_one`,
  `Papers.arxiv_2201_06172.gcd_s1_s2_counts`,
  `Papers.arxiv_2201_06172.gcd_halfPow_sub_one_le`:
  number-theoretic parity and greatest common divisor identities for $p^k + 1$ and $2(p^n \pm 1)$.
* `Papers.arxiv_2201_06172.exists_quadratic_extension`: existence of a quadratic extension
  $E / F$ of cardinality $p^{2n}$ in which every element of $F$ is a square.
* `Papers.arxiv_2201_06172.unitPowKer`,
  `Papers.arxiv_2201_06172.card_unitPowKer`,
  `Papers.arxiv_2201_06172.card_subgroup_map_pow_mul`,
  `Papers.arxiv_2201_06172.card_subgroup_pred_pow`:
  power-map kernel and fiber-counting lemmas in finite cyclic groups.
* `Papers.arxiv_2201_06172.psiUnit`,
  `Papers.arxiv_2201_06172.phiUnit`,
  `Papers.arxiv_2201_06172.psiUnit_mem_range_iff`,
  `Papers.arxiv_2201_06172.algebraMap_halfPow_diff_eq_phi`,
  `Papers.arxiv_2201_06172.four_mul_cDiffEntry_eq`:
  quadratic-extension parameterization reducing $4 \cdot {}_{-1}\Delta(1, b)$ to unit fibers of
  $\phi(\theta^{p^k + 1}) = b$ over $S_1 \cup S_2 \subseteq E^\times$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 4.2, proof setup for Theorem 6 (`poddp+1/2-1`, lines 583–665) and Theorem 7
    (`poddp+1/2-3`, lines 667–680): `halfPow`, `gcd_s1_s2_counts`, `algebraMap_halfPow_diff_eq_phi`,
    `four_mul_cDiffEntry_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2201_06172

section Definition

/-- The half-power function $F(x) = x^{(p^k + 1)/2}$ over a field $F$. -/
def halfPow {F : Type*} [Field F] (p k : ℕ) (x : F) : F :=
  x ^ ((p ^ k + 1) / 2)

theorem halfPow_def {F : Type*} [Field F] (p k : ℕ) (x : F) :
    halfPow p k x = x ^ ((p ^ k + 1) / 2) := by rfl

@[simp, grind =]
theorem halfPow_apply {F : Type*} [Field F] (p k : ℕ) (x : F) :
    halfPow p k x = x ^ ((p ^ k + 1) / 2) := by rfl

end Definition

section NumberTheoryHelpers

/-- If $\gcd(n, k) = 1$ and $2n / \gcd(2n, k)$ is even, then $k$ is odd. -/
lemma odd_k_of_coprime_even_div {n k : ℕ}
    (hcop : Nat.Coprime n k) (heven : Even (2 * n / Nat.gcd (2 * n) k)) : Odd k := by
  rw [← Nat.not_even_iff_odd]
  rintro ⟨r, hr⟩
  have h2k : 2 ∣ k := ⟨r, by omega⟩
  have h2g : 2 ∣ Nat.gcd (2 * n) k := Nat.dvd_gcd (dvd_mul_right 2 n) h2k
  have hg2 : Nat.gcd (2 * n) k ∣ 2 :=
    (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (2 * n) k) hcop.symm).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left (2 * n) k)
  rw [Nat.dvd_antisymm hg2 h2g, Nat.mul_div_right n (by decide)] at heven
  rcases heven with ⟨s, hs⟩
  have h2_gcd : 2 ∣ Nat.gcd n k := Nat.dvd_gcd ⟨s, by omega⟩ h2k
  rw [hcop.gcd_eq_one] at h2_gcd
  omega

private lemma coprime_two_mul_of_coprime_odd {n k : ℕ} (hcop : Nat.Coprime n k) (hk : Odd k) :
    Nat.Coprime (2 * n) k :=
  (Nat.coprime_two_left.mpr hk).mul_left hcop

private lemma two_mul_half_pow_add_one {p k : ℕ} (hp : Odd p) :
    2 * ((p ^ k + 1) / 2) = p ^ k + 1 := by
  rcases (hp.pow (n := k)).add_odd odd_one with ⟨r, hr⟩
  omega

/-- For odd $p$ and odd $k$, $p^k + 1 = (p + 1) A$ for an odd natural number $A$. -/
lemma odd_pow_add_one_div_add_one {p k : ℕ} (hp : Odd p) (hk : Odd k) :
    ∃ A : ℕ, p ^ k + 1 = (p + 1) * A ∧ Odd A := by
  rcases hk with ⟨m, rfl⟩
  induction m with
  | zero => refine ⟨1, by simp, odd_one⟩
  | succ m ih =>
    rcases ih with ⟨A, hA, hAodd⟩
    have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
    have hA1 : 1 ≤ A := by rcases hAodd with ⟨t, rfl⟩; omega
    have hp_ge : p - 1 ≤ p ^ 2 * A := by
      have hp2 : p ≤ p ^ 2 := by nlinarith
      have hmul : p ^ 2 * 1 ≤ p ^ 2 * A := Nat.mul_le_mul_left (p ^ 2) hA1
      omega
    refine ⟨p ^ 2 * A - (p - 1), ?_, ?_⟩
    · zify [hp_ge, hp1] at hA ⊢
      calc
        (p : ℤ) ^ (2 * (m + 1) + 1) + 1 =
            (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * m + 1) + 1) - ((p : ℤ) ^ 2 - 1) := by
          rw [mul_add, mul_one, pow_add]; ring
        _ = (p : ℤ) ^ 2 * ((p + 1) * (A : ℤ)) - (p + 1) * (p - 1) := by rw [hA]; ring
        _ = (p + 1) * ((p : ℤ) ^ 2 * (A : ℤ) - (p - 1)) := by ring
    · rcases (hp.pow (n := 2)).mul hAodd with ⟨u, hu⟩
      rcases (show Even (p - 1) from by rcases hp with ⟨r, rfl⟩; exact ⟨r, by omega⟩) with ⟨v, hv⟩
      exact ⟨u - v, by omega⟩

/-- For odd $p$ and even $n$, $2(p + 1)$ divides $p^n - 1$. -/
lemma two_mul_add_one_dvd_pow_even_sub_one {p n : ℕ} (hp : Odd p) (hn : Even n) :
    2 * (p + 1) ∣ p ^ n - 1 := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
  rcases (show Even (p - 1) from by rcases hp with ⟨r, rfl⟩; exact ⟨r, by omega⟩) with ⟨r, hr⟩
  have hp2_dvd : p ^ 2 - 1 ∣ p ^ n - 1 := by
    rcases hn with ⟨m, rfl⟩
    rw [← two_mul, pow_mul]
    induction m with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨p ^ 2 * t + 1, ?_⟩
      have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp1
      have h2 : 1 ≤ (p ^ 2) ^ m := Nat.one_le_pow m (p ^ 2) h1
      have h3 : 1 ≤ (p ^ 2) ^ (m + 1) := Nat.one_le_pow (m + 1) (p ^ 2) h1
      zify [h1, h2, h3] at ht ⊢
      calc
        ((p : ℤ) ^ 2) ^ (m + 1) - 1 =
            (p : ℤ) ^ 2 * (((p : ℤ) ^ 2) ^ m - 1) + ((p : ℤ) ^ 2 - 1) := by
          rw [pow_succ']; ring
        _ = (p : ℤ) ^ 2 * (((p : ℤ) ^ 2 - 1) * t) + ((p : ℤ) ^ 2 - 1) := by rw [ht]
        _ = ((p : ℤ) ^ 2 - 1) * ((p : ℤ) ^ 2 * t + 1) := by ring
  refine dvd_trans ⟨r, ?_⟩ hp2_dvd
  zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp1] at hr ⊢
  calc
    (p : ℤ) ^ 2 - 1 = (p + 1) * (p - 1) := by ring
    _ = (p + 1) * ((r : ℤ) + (r : ℤ)) := by rw [hr]
    _ = 2 * (p + 1) * (r : ℤ) := by ring

/-- For odd $p$ and any $n$, $(p^n - 1)(p^n + 1) = p^{2n} - 1$. -/
lemma mul_sub_add_eq_pow_two_mul_sub_one {p n : ℕ} (hp : Odd p) :
    (p ^ n - 1) * (p ^ n + 1) = p ^ (2 * n) - 1 := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp1
  have h2 : 1 ≤ p ^ (2 * n) := Nat.one_le_pow (2 * n) p hp1
  zify [h1, h2]
  rw [two_mul, pow_add]
  ring

private lemma gcd_pow_add_one_pow_add_one_of_odd {p k n : ℕ} (hp : Odd p) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hcop : Nat.Coprime n k) (hk_odd : Odd k) (hn_odd : Odd n) :
    Nat.gcd (p ^ k + 1) (p ^ n + 1) = p + 1 := by
  have h2n_cop : Nat.Coprime (2 * n) k := coprime_two_mul_of_coprime_odd hcop hk_odd
  have h2n_even : Even (2 * n / Nat.gcd (2 * n) k) := by
    rw [h2n_cop.gcd_eq_one, Nat.div_one]; exact even_two_mul n
  have hgcd_2n : Nat.gcd (p ^ k + 1) (p ^ (2 * n) - 1) = p + 1 := by
    rw [gcd_pow_add_one_pow_sub_one_of_even_div hp hk (by omega) h2n_even,
      h2n_cop.symm.gcd_eq_one, pow_one]
  obtain ⟨A, hA, _⟩ := odd_pow_add_one_div_add_one hp hk_odd
  obtain ⟨B, hB, _⟩ := odd_pow_add_one_div_add_one hp hn_odd
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd ⟨A, hA⟩ ⟨B, hB⟩)
  rw [← hgcd_2n]
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
  exact dvd_trans (Nat.gcd_dvd_right _ _)
    ⟨p ^ n - 1, by rw [← mul_sub_add_eq_pow_two_mul_sub_one hp, mul_comm]⟩

private lemma gcd_pow_add_one_pow_add_one_of_even {p k n : ℕ} (hp : Odd p) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hcop : Nat.Coprime n k) (hk_odd : Odd k) (hn_even : Even n) :
    Nat.gcd (p ^ k + 1) (p ^ n + 1) = 2 := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
  have h2n_cop : Nat.Coprime (2 * n) k := coprime_two_mul_of_coprime_odd hcop hk_odd
  have h2n_even : Even (2 * n / Nat.gcd (2 * n) k) := by
    rw [h2n_cop.gcd_eq_one, Nat.div_one]; exact even_two_mul n
  have hgcd_2n : Nat.gcd (p ^ k + 1) (p ^ (2 * n) - 1) = p + 1 := by
    rw [gcd_pow_add_one_pow_sub_one_of_even_div hp hk (by omega) h2n_even,
      h2n_cop.symm.gcd_eq_one, pow_one]
  refine Nat.dvd_antisymm ?_
    (Nat.dvd_gcd (even_iff_two_dvd.mp ((hp.pow).add_odd odd_one))
      (even_iff_two_dvd.mp ((hp.pow).add_odd odd_one)))
  set g := Nat.gcd (p ^ k + 1) (p ^ n + 1)
  have hg_p1 : g ∣ p + 1 := by
    rw [← hgcd_2n]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _)
        ⟨p ^ n - 1, by rw [← mul_sub_add_eq_pow_two_mul_sub_one hp, mul_comm]⟩)
  have hp1_sub : p + 1 ∣ p ^ n - 1 :=
    dvd_trans (dvd_mul_left (p + 1) 2) (two_mul_add_one_dvd_pow_even_sub_one hp hn_even)
  have hsum : (p ^ n - 1) + 2 = p ^ n + 1 := by
    have : 1 ≤ p ^ n := Nat.one_le_pow n p hp1; omega
  exact (Nat.dvd_add_right (dvd_trans hg_p1 hp1_sub)).mp (hsum.symm ▸ Nat.gcd_dvd_right _ _)

/-- Greatest common divisor values of $p^k + 1$ with $2(p^n + 1)$ and $2(p^n - 1)$ for odd
prime-power parameters with $\gcd(n, k) = 1$ and odd $k$. -/
lemma gcd_s1_s2_counts {p k n : ℕ} (hp : Odd p) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hcop : Nat.Coprime n k) (hk_odd : Odd k) :
    (if Odd n then
        Nat.gcd (p ^ k + 1) (2 * (p ^ n + 1)) = p + 1 ∧
          Nat.gcd (p ^ k + 1) (2 * (p ^ n - 1)) = (if p % 4 = 1 then 2 else 4)
      else
        Nat.gcd (p ^ k + 1) (2 * (p ^ n + 1)) = (if p % 4 = 1 then 2 else 4) ∧
          Nat.gcd (p ^ k + 1) (2 * (p ^ n - 1)) = p + 1) := by
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp with ⟨r, rfl⟩; omega
  obtain ⟨A, hA, hAodd⟩ := odd_pow_add_one_div_add_one hp hk_odd
  have hA_cop2 : Nat.Coprime A 2 := Nat.coprime_two_right.mpr hAodd
  have helper_mod : ∀ (X : ℕ), Nat.gcd (p ^ k + 1) X = 2 →
      Nat.gcd (p ^ k + 1) (2 * X) = (if p % 4 = 1 then 2 else 4) := by
    intro X hgcdX
    rcases hp_mod with hp4 | hp4
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp4 h)]
      obtain ⟨q, hq, hqodd⟩ : ∃ q, p + 1 = 2 * q ∧ Odd q :=
        ⟨(p + 1) / 2, by omega, ⟨p / 4, by omega⟩⟩
      rcases (even_iff_two_dvd.mpr (hgcdX ▸ Nat.gcd_dvd_right _ _)) with ⟨e, he⟩
      have hqA_e : Nat.Coprime (q * A) e := by
        have h2 : Nat.gcd (2 * (q * A)) (2 * e) = 2 := by
          rw [show 2 * (q * A) = p ^ k + 1 by rw [hA, hq]; ring, show 2 * e = X by omega]
          exact hgcdX
        rw [Nat.gcd_mul_left] at h2
        rw [Nat.Coprime]; omega
      rw [show p ^ k + 1 = 2 * (q * A) by rw [hA, hq]; ring,
        show 2 * X = 2 * (2 * e) by rw [he]; ring, Nat.gcd_mul_left,
        ((Nat.coprime_two_right.mpr (hqodd.mul hAodd)).mul_right hqA_e).gcd_eq_one, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      obtain ⟨q, hq⟩ : 4 ∣ p + 1 := ⟨(p + 1) / 4, by omega⟩
      rcases (even_iff_two_dvd.mpr (hgcdX ▸ Nat.gcd_dvd_right _ _)) with ⟨e, he⟩
      have hqA_e : Nat.Coprime (q * A) e := by
        have h2 : Nat.gcd (2 * (2 * (q * A))) (2 * e) = 2 := by
          rw [show 2 * (2 * (q * A)) = p ^ k + 1 by rw [hA, hq]; ring, show 2 * e = X by omega]
          exact hgcdX
        rw [Nat.gcd_mul_left] at h2
        have h2' : Nat.gcd (2 * (q * A)) e = 1 := by omega
        exact Nat.Coprime.coprime_dvd_left (dvd_mul_left (q * A) 2) h2'
      rw [show p ^ k + 1 = 4 * (q * A) by rw [hA, hq]; ring,
        show 2 * X = 4 * e by omega, Nat.gcd_mul_left, hqA_e.gcd_eq_one, mul_one]
  by_cases hn_odd : Odd n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_odd h)]
    have hgcd1 := gcd_pow_add_one_pow_add_one_of_odd hp hk hn hcop hk_odd hn_odd
    obtain ⟨B, hB, _⟩ := odd_pow_add_one_div_add_one hp hn_odd
    have hAB : Nat.Coprime A B := by
      rw [hA, hB, Nat.gcd_mul_left] at hgcd1
      rw [Nat.Coprime]
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) (hgcd1.trans (mul_one (p + 1)).symm)
    have hn_odd' : Odd (n / Nat.gcd n k) := by rw [hcop.gcd_eq_one, Nat.div_one]; exact hn_odd
    refine ⟨?_, helper_mod _ (gcd_pow_add_one_pow_sub_one_of_odd_div hp hk hn hn_odd')⟩
    rw [hA, show 2 * (p ^ n + 1) = (p + 1) * (2 * B) by rw [hB]; ring,
      Nat.gcd_mul_left, (hA_cop2.mul_right hAB).gcd_eq_one, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_odd)]
    have hn_even : Even n := Nat.not_odd_iff_even.mp hn_odd
    have hn_even' : Even (n / Nat.gcd n k) := by rw [hcop.gcd_eq_one, Nat.div_one]; exact hn_even
    have hgcd2 : Nat.gcd (p ^ k + 1) (p ^ n - 1) = p + 1 := by
      have h := gcd_pow_add_one_pow_sub_one_of_even_div hp hk hn hn_even'
      rwa [hcop.symm.gcd_eq_one, pow_one] at h
    obtain ⟨C, hC⟩ := two_mul_add_one_dvd_pow_even_sub_one hp hn_even
    have hAC : Nat.Coprime A (2 * C) := by
      rw [hA, hC, show 2 * (p + 1) * C = (p + 1) * (2 * C) by ring, Nat.gcd_mul_left] at hgcd2
      rw [Nat.Coprime]
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) (hgcd2.trans (mul_one (p + 1)).symm)
    have hAC4 : Nat.Coprime A (4 * C) := by
      rw [show 4 * C = 2 * (2 * C) by ring]
      exact hA_cop2.mul_right hAC
    refine ⟨helper_mod _ (gcd_pow_add_one_pow_add_one_of_even hp hk hn hcop hk_odd hn_even), ?_⟩
    rw [hA, show 2 * (p ^ n - 1) = (p + 1) * (4 * C) by rw [hC]; ring,
      Nat.gcd_mul_left, hAC4.gcd_eq_one, mul_one]

/-- Upper bound $\gcd((p^k + 1)/2, p^n - 1) \le u$ when $\gcd(n, k) = 1$, $u \ge 2$, and
$(p + 1)/2 \le u$. -/
lemma gcd_halfPow_sub_one_le {p k n : ℕ} (hp : Odd p) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hcop : Nat.Coprime n k) {u : ℕ} (hu : 2 ≤ u) (hu2 : (p + 1) / 2 ≤ u) :
    Nat.gcd ((p ^ k + 1) / 2) (p ^ n - 1) ≤ u := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨r, rfl⟩; omega
  set d := (p ^ k + 1) / 2
  have hd : 2 * d = p ^ k + 1 := two_mul_half_pow_add_one hp
  set g := Nat.gcd d (p ^ n - 1)
  have hg_dvd : g ∣ Nat.gcd (p ^ k + 1) (p ^ n - 1) :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left d (p ^ n - 1)) ⟨2, by omega⟩)
      (Nat.gcd_dvd_right d (p ^ n - 1))
  by_cases hn_odd : Odd n
  · have hn_odd' : Odd (n / Nat.gcd n k) := by rw [hcop.gcd_eq_one, Nat.div_one]; exact hn_odd
    rw [gcd_pow_add_one_pow_sub_one_of_odd_div hp hk hn hn_odd'] at hg_dvd
    have := Nat.le_of_dvd (by decide) hg_dvd
    omega
  · have hn_even : Even n := Nat.not_odd_iff_even.mp hn_odd
    have hn_even' : Even (n / Nat.gcd n k) := by rw [hcop.gcd_eq_one, Nat.div_one]; exact hn_even
    have hgcd := gcd_pow_add_one_pow_sub_one_of_even_div hp hk hn hn_even'
    rw [hcop.symm.gcd_eq_one, pow_one] at hgcd
    rw [hgcd] at hg_dvd
    have hg_ne : g ≠ p + 1 := by
      intro heq
      have hp1_d : p + 1 ∣ d := heq ▸ Nat.gcd_dvd_left d (p ^ n - 1)
      have h2p1_pk : 2 * (p + 1) ∣ p ^ k + 1 := by
        rcases hp1_d with ⟨t, ht⟩
        exact ⟨t, by rw [← hd, ht]; ring⟩
      have h2p1_gcd : 2 * (p + 1) ∣ p + 1 := by
        calc 2 * (p + 1) ∣ Nat.gcd (p ^ k + 1) (p ^ n - 1) :=
              Nat.dvd_gcd h2p1_pk (two_mul_add_one_dvd_pow_even_sub_one hp hn_even)
          _ = p + 1 := hgcd
      have := Nat.le_of_dvd (by omega) h2p1_gcd
      omega
    rcases hg_dvd with ⟨t, ht⟩
    have ht_ne0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by
        have : 1 ≤ p ^ k := Nat.one_le_pow k p hp1; omega)
      omega
    have ht_ge2 : 2 ≤ t := by
      rcases eq_or_ne t 1 with rfl | _
      · exact absurd (by rw [mul_one] at ht; exact ht.symm) hg_ne
      · omega
    have : g * 2 ≤ g * t := Nat.mul_le_mul_left g ht_ge2
    omega

end NumberTheoryHelpers

section QuadraticExtension

/-- A finite field of cardinality $p^n$ with $p$ prime and $n \ge 1$ has characteristic $p$. -/
lemma charP_of_natCard_prime_pow (F : Type*) [Field F] [Finite F] {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) : CharP F p := by
  let _ := Fintype.ofFinite F
  rcases FiniteField.card F (ringChar F) with ⟨m, hq_prime, hcard⟩
  rw [← Nat.card_eq_fintype_card, hq] at hcard
  have hdvd : ringChar F ∣ p ^ n := by
    rw [hcard]
    exact dvd_pow_self _ (fun hm0 ↦ by
      rw [hm0, pow_zero] at hcard
      have : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt; omega)
  rw [(hp.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hdvd)]
  exact ringChar.charP F

/-- Existence of a quadratic extension $E / F$ of cardinality $p^{2n}$ in which every element of
$F$ is a square. -/
lemma exists_quadratic_extension (F : Type*) [Field F] [Finite F] {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hq : Nat.card F = p ^ n) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E),
      Nat.card E = p ^ (2 * n) ∧ ∀ y : F, ∃ z : E, z ^ 2 = algebraMap F E y := by
  let _ := Fintype.ofFinite F
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hq
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinrank_F : Module.finrank (ZMod p) F = n := by
    have hpow := FiniteField.pow_finrank_eq_natCard p F
    rw [hq] at hpow
    exact Nat.pow_right_injective hp.one_lt hpow
  let E := GaloisField p (2 * n)
  let _ := Fintype.ofFinite E
  have h2n : 2 * n ≠ 0 := by omega
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E)
    (by rw [hfinrank_F, GaloisField.finrank p h2n]; exact dvd_mul_left n 2)
  algebraize [φ.toRingHom]
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    GaloisField.card p (2 * n) h2n, fun y ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  · have hy_pow : y ^ (p ^ n - 1) = 1 := by
      rw [← hq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one y hy
    have hchar_E : ringChar E ≠ 2 := by
      have hchE : CharP E p := (RingHom.charP_iff_charP (algebraMap F E) p).mp hcharF
      rw [ringChar.eq_iff.mpr hchE]; exact hp2
    have hcard_E : Fintype.card E / 2 = (p ^ n - 1) * ((p ^ n + 1) / 2) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * n) h2n]
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      rcases (hp_odd.pow (n := n)).add_odd odd_one with ⟨r, hr⟩
      have hdiv : (p ^ n + 1) / 2 = r := by omega
      have hdiv2 : p ^ (2 * n) / 2 = (p ^ (2 * n) - 1) / 2 := by
        rcases hp_odd.pow (n := 2 * n) with ⟨t, ht⟩; omega
      rw [hdiv, hdiv2, ← mul_sub_add_eq_pow_two_mul_sub_one hp_odd, hr,
        show (p ^ n - 1) * (r + r) = 2 * ((p ^ n - 1) * r) by ring, Nat.mul_div_right _ (by decide)]
    have hsq : IsSquare (algebraMap F E y) := by
      rw [FiniteField.isSquare_iff hchar_E ((map_ne_zero_iff _ (RingHom.injective _)).mpr hy),
        hcard_E, pow_mul, ← map_pow, hy_pow, map_one, one_pow]
    rcases hsq with ⟨z, hz⟩
    exact ⟨z, by rw [sq, ← hz]⟩

end QuadraticExtension

section CyclicUnitsHelpers

/-- The kernel subgroup $\{x \in G \mid x^m = 1\}$ of the $m$-th power endomorphism. -/
def unitPowKer (G : Type*) [CommGroup G] (m : ℕ) : Subgroup G :=
  (powMonoidHom m).ker

/-- Membership characterization for `unitPowKer`. -/
lemma mem_unitPowKer {G : Type*} [CommGroup G] {m : ℕ} {x : G} :
    x ∈ unitPowKer G m ↔ x ^ m = 1 :=
  Iff.rfl

/-- Cardinality of `unitPowKer G m` in a finite cyclic abelian group $G$. -/
lemma card_unitPowKer (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] (m : ℕ) :
    Nat.card (unitPowKer G m) = Nat.gcd m (Nat.card G) := by
  rw [unitPowKer, IsCyclic.card_powMonoidHom_ker G m, Nat.gcd_comm]

/-- Every subgroup $H$ of a finite cyclic abelian group $G$ equals `unitPowKer G (Nat.card H)`. -/
lemma subgroup_eq_unitPowKer_card {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (H : Subgroup G) : H = unitPowKer G (Nat.card H) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Fintype H := Subtype.fintype _
  refine Subgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_) ?_
  · rw [mem_unitPowKer, Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hx⟩ : H)))
  · rw [card_unitPowKer, Nat.gcd_eq_left (Subgroup.card_subgroup_dvd_card H)]

/-- Cardinality relation for the image of a subgroup under the $m$-th power map in a finite
cyclic abelian group. -/
lemma card_subgroup_map_pow_mul {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (H : Subgroup G) (m : ℕ) :
    Nat.card (H.map (powMonoidHom m)) * Nat.gcd m (Nat.card H) = Nat.card H := by
  let f : H →* G := (powMonoidHom m).comp H.subtype
  have hrange : f.range = H.map (powMonoidHom m) := by ext x; simp [f, Subgroup.mem_map]
  have hker : Nat.card f.ker = Nat.gcd m (Nat.card H) := by
    have heq : f.ker = unitPowKer H m := by ext x; simp [f, mem_unitPowKer, Subtype.ext_iff]
    rw [heq, card_unitPowKer]
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hrange, hker] at hquot
  exact hquot.symm

private lemma card_subgroup_fiber_pow {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (H : Subgroup G) (m : ℕ) (u : G) :
    let _ := Classical.propDecidable
    Nat.card {θ : H // (θ : G) ^ m = u} =
      if u ∈ H.map (powMonoidHom m) then Nat.gcd m (Nat.card H) else 0 := by
  classical
  dsimp only
  by_cases hu : u ∈ H.map (powMonoidHom m)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := Subgroup.mem_map.mp hu
    rw [powMonoidHom_apply] at hθ₀_eq
    let f : H →* H := powMonoidHom m
    have e : {θ : H // (θ : G) ^ m = u} ≃ f.ker :=
      { toFun := fun ⟨θ, hθ⟩ ↦ ⟨θ * ⟨θ₀, hθ₀_mem⟩⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          apply Subtype.ext
          change (θ : G) ^ m * (θ₀ ^ m)⁻¹ = 1
          rw [hθ, hθ₀_eq, mul_inv_cancel]⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z * ⟨θ₀, hθ₀_mem⟩, by
          have hz1 : (z : G) ^ m = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
          change ((z : G) * θ₀) ^ m = u
          rw [mul_pow, hz1, one_mul, hθ₀_eq]⟩
        left_inv := fun ⟨θ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right θ ⟨θ₀, hθ₀_mem⟩)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (mul_inv_cancel_right z ⟨θ₀, hθ₀_mem⟩) }
    rw [Nat.card_congr e, show f.ker = unitPowKer H m from rfl, card_unitPowKer]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨θ, hθ⟩ ↦ hu (Subgroup.mem_map.mpr ⟨θ, θ.2, hθ⟩)⟩

/-- Fiber-counting identity for a predicate evaluated on $m$-th powers in a subgroup of a finite
cyclic abelian group. -/
lemma card_subgroup_pred_pow {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (H : Subgroup G) (m : ℕ) (R : G → Prop) :
    Nat.card {θ : H // R ((θ : G) ^ m)} =
      Nat.gcd m (Nat.card H) * Nat.card {u : H.map (powMonoidHom m) // R (u : G)} := by
  classical
  let _ := Fintype.ofFinite G
  let C := H.map (powMonoidHom m)
  let _ : Fintype H := Subtype.fintype _
  let _ : Fintype C := Subtype.fintype _
  let g : {θ : H // R ((θ : G) ^ m)} → {u : C // R (u : G)} := fun ⟨θ, hθ⟩ ↦
    ⟨⟨(θ : G) ^ m, Subgroup.mem_map.mpr ⟨θ, θ.2, rfl⟩⟩, hθ⟩
  have heq : {θ : H // R ((θ : G) ^ m)} ≃
      Σ u : {u : C // R (u : G)}, {θ : H // (θ : G) ^ m = (u.1 : G)} :=
    { toFun := fun x ↦ ⟨g x, ⟨x.1, rfl⟩⟩
      invFun := fun ⟨u, θ, hθ⟩ ↦ ⟨θ, hθ ▸ u.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨u, hu_mem⟩, hu⟩, θ, hθ⟩ ↦ by cases hθ; rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ u : {u : C // R (u : G)},
      Fintype.card {θ : H // (θ : G) ^ m = (u.1 : G)} = Nat.gcd m (Nat.card H) := by
    intro u
    rw [← Nat.card_eq_fintype_card, card_subgroup_fiber_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd u.1.2 h)]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_comm]
  convert rfl

end CyclicUnitsHelpers

section ThetaParameterization

/-- The quadratic-extension parameterization $\psi(\theta) = (\theta - \theta^{-1})^2 / 4$. -/
noncomputable def psiUnit {E : Type*} [Field E] (θ : Eˣ) : E :=
  ((θ : E) - (θ : E)⁻¹) ^ 2 / 4

/-- The symmetrized unit trace $\phi(u) = (u + u^{-1}) / 2$ in a field. -/
noncomputable def phiUnit {E : Type*} [Field E] (u : Eˣ) : E :=
  ((u : E) + (u : E)⁻¹) / 2

private lemma psiUnit_eq_iff {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (θ θ₀ : Eˣ) :
    psiUnit θ = psiUnit θ₀ ↔ θ = θ₀ ∨ θ = -θ₀ ∨ θ = θ₀⁻¹ ∨ θ = -θ₀⁻¹ := by
  have h4 : (4 : E) ≠ 0 := by
    have : (4 : E) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  dsimp only [psiUnit]
  rw [div_left_inj₀ h4]
  set u : E := (θ : E)
  set v : E := (θ₀ : E)
  have hu0 : u ≠ 0 := θ.ne_zero
  have hv0 : v ≠ 0 := θ₀.ne_zero
  have hfactor :
      ((u - u⁻¹) ^ 2 - (v - v⁻¹) ^ 2) * (u ^ 2 * v ^ 2) =
        (u - v) * (u + v) * (u * v - 1) * (u * v + 1) := by
    field_simp [hu0, hv0]; ring
  constructor
  · intro hsq
    have hzero : (u - v) * (u + v) * (u * v - 1) * (u * v + 1) = 0 := by
      rw [← hfactor, hsq, sub_self, zero_mul]
    rcases mul_eq_zero.mp hzero with h123 | h4'
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2'
        · left; exact Units.ext (sub_eq_zero.mp h1)
        · right; left; exact Units.ext (eq_neg_of_add_eq_zero_left h2')
      · right; right; left
        apply Units.ext; rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h3)
    · right; right; right
      apply Units.ext; rw [Units.val_neg, Units.val_inv_eq_inv_val]
      have hmul : u * (-v) = 1 := by linear_combination -h4'
      have hinv := eq_inv_of_mul_eq_one_left hmul
      rwa [inv_neg] at hinv
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · dsimp only [u]; rw [show ((-θ₀ : Eˣ) : E) = -v from rfl, inv_neg]; ring
    · dsimp only [u]; rw [Units.val_inv_eq_inv_val, inv_inv]; ring
    · dsimp only [u]; rw [show ((-θ₀⁻¹ : Eˣ) : E) = -v⁻¹ by simp [v], inv_neg, inv_inv]; ring

/-- Equality criterion $\phi(u) = \phi(v) \iff u = v \lor u = v^{-1}$ in characteristic $\ne 2$. -/
lemma phiUnit_eq_iff {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (u v : Eˣ) :
    phiUnit u = phiUnit v ↔ u = v ∨ u = v⁻¹ := by
  dsimp only [phiUnit]
  rw [div_left_inj₀ h2]
  set a : E := (u : E)
  set b : E := (v : E)
  have ha0 : a ≠ 0 := u.ne_zero
  have hb0 : b ≠ 0 := v.ne_zero
  have hfactor : ((a + a⁻¹) - (b + b⁻¹)) * (a * b) = (a - b) * (a * b - 1) := by
    field_simp [ha0, hb0]; ring
  constructor
  · intro heq
    have hzero : (a - b) * (a * b - 1) = 0 := by rw [← hfactor, heq, sub_self, zero_mul]
    rcases mul_eq_zero.mp hzero with h1 | h2'
    · left; exact Units.ext (sub_eq_zero.mp h1)
    · right; apply Units.ext; rw [Units.val_inv_eq_inv_val]
      exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h2')
  · rintro (rfl | rfl)
    · rfl
    · dsimp only [a]; rw [Units.val_inv_eq_inv_val, inv_inv, add_comm]

/-- Characterization $\phi(u) = 1 \iff u = 1$ in characteristic $\ne 2$. -/
lemma phiUnit_eq_one_iff {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (u : Eˣ) :
    phiUnit u = 1 ↔ u = 1 := by
  have h1 : phiUnit (1 : Eˣ) = 1 := by
    dsimp only [phiUnit]; simp only [Units.val_one, inv_one]; field_simp [h2]; ring
  rw [← h1, phiUnit_eq_iff h2 u 1, inv_one, or_self]

/-- Characterization $\phi(u) = -1 \iff u = -1$ in characteristic $\ne 2$. -/
lemma phiUnit_eq_neg_one_iff {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (u : Eˣ) :
    phiUnit u = -1 ↔ u = -1 := by
  have h1 : phiUnit (-1 : Eˣ) = -1 := by
    dsimp only [phiUnit]; simp only [Units.val_neg, Units.val_one, inv_neg, inv_one]
    field_simp [h2]; ring
  rw [← h1, phiUnit_eq_iff h2 u (-1), inv_neg, inv_one, or_self]

/-- In a field, a unit satisfies $u^2 = 1$ if and only if $u = 1$ or $u = -1$. -/
lemma units_sq_eq_one_iff {E : Type*} [Field E] (u : Eˣ) :
    u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro h
    have hv : (u : E) * (u : E) = 1 := by
      simpa [sq, Units.val_pow_eq_pow_val] using congrArg Units.val h
    rcases mul_self_eq_one_iff.mp hv with h1 | h2
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h2)
  · rintro (rfl | rfl) <;> simp

private lemma four_ne_zero_ext {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hqF : Nat.card F = p ^ n) :
    CharP E p ∧ (2 : E) ≠ 0 ∧ (4 : E) ≠ 0 := by
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hqF
  have hcharE : CharP E p := (RingHom.charP_iff_charP (algebraMap F E) p).mp hcharF
  have h2E : (2 : E) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq_iff.mpr hcharE]; exact hp2)
  have h4E : (4 : E) ≠ 0 := by
    have : (4 : E) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2E h2E
  exact ⟨hcharE, h2E, h4E⟩

/-- Rationality criterion: $\psi(\theta)$ lies in $F$ if and only if $\theta$ has order dividing
$2(p^n + 1)$ or $2(p^n - 1)$. -/
lemma psiUnit_mem_range_iff {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hqF : Nat.card F = p ^ n) (θ : Eˣ) :
    psiUnit θ ∈ Set.range (algebraMap F E) ↔
      θ ∈ unitPowKer Eˣ (2 * (p ^ n + 1)) ∨ θ ∈ unitPowKer Eˣ (2 * (p ^ n - 1)) := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcharE, h2E, h4E⟩ := four_ne_zero_ext (F := F) (E := E) hp hp2 hn hqF
  rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (L := E), hqF]
  have h4_pow : (4 : E) ^ (p ^ n) = 4 := by
    have h4F : (4 : F) ^ (p ^ n) = 4 := by
      rw [← hqF]
      exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
        (K := F) (L := F) 4).mpr ⟨4, rfl⟩
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap F E) h4F
  dsimp only [psiUnit]
  rw [div_pow, h4_pow, div_left_inj₀ h4E, pow_right_comm, sub_pow_char_pow, inv_pow]
  have heq :
      ((θ : E) ^ (p ^ n) - ((θ : E) ^ (p ^ n))⁻¹) ^ 2 = ((θ : E) - (θ : E)⁻¹) ^ 2 ↔
        psiUnit (θ ^ (p ^ n)) = psiUnit θ := by
    dsimp only [psiUnit]; push_cast; rw [div_left_inj₀ h4E]
  rw [heq, psiUnit_eq_iff h2E]
  have hp1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  have hsub_add : θ ^ (2 * (p ^ n - 1)) * θ ^ 2 = θ ^ (2 * p ^ n) := by
    rw [← pow_add]; congr 1; omega
  have hmul_add : θ ^ (2 * (p ^ n + 1)) = (θ ^ (p ^ n) * θ) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_add]; congr 1; omega
  constructor
  · rintro (h | h | h | h)
    · right; rw [mem_unitPowKer]
      exact mul_right_cancel (by rw [hsub_add, mul_comm 2, pow_mul, h, one_mul])
    · right; rw [mem_unitPowKer]
      exact mul_right_cancel (by rw [hsub_add, mul_comm 2, pow_mul, h, neg_sq, one_mul])
    · left; rw [mem_unitPowKer, hmul_add, h, inv_mul_cancel, one_pow]
    · left; rw [mem_unitPowKer, hmul_add, h, neg_mul, inv_mul_cancel, neg_sq, one_pow]
  · rintro (h1 | h2)
    · rw [mem_unitPowKer, hmul_add, units_sq_eq_one_iff] at h1
      rcases h1 with hp' | hn'
      · right; right; left; exact eq_inv_of_mul_eq_one_left hp'
      · right; right; right
        exact eq_inv_of_mul_eq_one_left
          (show θ ^ (p ^ n) * (-θ) = 1 by rw [mul_neg, hn', neg_neg])
    · rw [mem_unitPowKer] at h2
      have hsq : (θ ^ (p ^ n) * θ⁻¹) ^ 2 = 1 := by
        rw [mul_pow, ← pow_mul, inv_pow, mul_inv_eq_one, mul_comm (p ^ n) 2,
          ← hsub_add, h2, one_mul]
      rcases (units_sq_eq_one_iff _).mp hsq with hp' | hn'
      · left; exact mul_inv_eq_one.mp hp'
      · right; left; rwa [mul_inv_eq_iff_eq_mul, neg_one_mul] at hn'

private lemma exists_theta_of_F {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hqF : Nat.card F = p ^ n)
    (hsq : ∀ y : F, ∃ z : E, z ^ 2 = algebraMap F E y) (x : F) :
    ∃ θ : Eˣ,
      (θ ∈ unitPowKer Eˣ (2 * (p ^ n + 1)) ∨ θ ∈ unitPowKer Eˣ (2 * (p ^ n - 1))) ∧
        psiUnit θ = algebraMap F E x := by
  obtain ⟨_, _, h4E⟩ := four_ne_zero_ext (F := F) (E := E) hp hp2 hn hqF
  obtain ⟨α, hα⟩ := hsq (x + 1)
  obtain ⟨β, hβ⟩ := hsq x
  have hdiff : (α - β) * (α + β) = 1 := by
    calc (α - β) * (α + β) = α ^ 2 - β ^ 2 := by ring
      _ = algebraMap F E (x + 1) - algebraMap F E x := by rw [hα, hβ]
      _ = 1 := by rw [map_add, map_one]; ring
  let θ : Eˣ := Units.mk0 (α - β) (left_ne_zero_of_mul_eq_one hdiff)
  have hpsi : psiUnit θ = algebraMap F E x := by
    dsimp only [psiUnit, θ]
    rw [Units.val_mk0, inv_eq_of_mul_eq_one_right hdiff,
      show α - β - (α + β) = -2 * β by ring,
      show (-2 * β) ^ 2 / 4 = (4 * β ^ 2) / 4 by ring, mul_div_cancel_left₀ _ h4E, hβ]
  refine ⟨θ, (psiUnit_mem_range_iff hp hp2 hn hqF θ).mp ⟨x, hpsi.symm⟩, hpsi⟩

/-- On $x = \psi(\theta)$, the $(-1)$-difference $\Delta_{-1}(x)$ maps to
$\phi(\theta^{p^k + 1})$ in the quadratic extension. -/
lemma algebraMap_halfPow_diff_eq_phi {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] {p n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hqF : Nat.card F = p ^ n) (x : F) (θ : Eˣ) (hpsi : psiUnit θ = algebraMap F E x) :
    algebraMap F E (halfPow p k (x + 1) - (-1) * halfPow p k x) =
      phiUnit (θ ^ (p ^ k + 1)) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcharE, h2E, h4E⟩ := four_ne_zero_ext (F := F) (E := E) hp hp2 hn hqF
  set u : E := (θ : E)
  have hu_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ θ.ne_zero
  have hx : algebraMap F E x = ((u - u⁻¹) / 2) ^ 2 := by
    rw [← hpsi]; dsimp only [psiUnit, u]; field_simp [h2E, h4E]; ring
  have hx1 : algebraMap F E (x + 1) = ((u + u⁻¹) / 2) ^ 2 := by
    rw [map_add, map_one, hx]; field_simp [h2E]
    linear_combination -4 * (1 + u * u⁻¹) * hu_inv
  have h2_pow : (2 : E) ^ (p ^ k) = 2 := by
    let _ : Algebra (ZMod p) E := ZMod.algebra E p
    have h2z : (2 : ZMod p) ^ (p ^ k) = 2 := ZMod.pow_card_pow 2
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (ZMod p) E) h2z
  calc
    algebraMap F E (halfPow p k (x + 1) - (-1) * halfPow p k x) =
        (algebraMap F E (x + 1)) ^ ((p ^ k + 1) / 2) + (algebraMap F E x) ^ ((p ^ k + 1) / 2) := by
      simp only [halfPow_apply, neg_one_mul, sub_neg_eq_add, map_add, map_pow]
    _ = ((u + u⁻¹) / 2) ^ (p ^ k + 1) + ((u - u⁻¹) / 2) ^ (p ^ k + 1) := by
      rw [hx1, hx, ← pow_mul, ← pow_mul, two_mul_half_pow_add_one hp_odd]
    _ = ((u ^ (p ^ k) + (u⁻¹) ^ (p ^ k)) / 2) * ((u + u⁻¹) / 2) +
          ((u ^ (p ^ k) - (u⁻¹) ^ (p ^ k)) / 2) * ((u - u⁻¹) / 2) := by
      rw [pow_succ, pow_succ, div_pow, div_pow, h2_pow, add_pow_char_pow, sub_pow_char_pow]
    _ = (u ^ (p ^ k + 1) + (u ^ (p ^ k + 1))⁻¹) / 2 := by
      rw [pow_succ, inv_pow]
      field_simp [h2E, pow_ne_zero (p ^ k) θ.ne_zero, θ.ne_zero]; ring
    _ = phiUnit (θ ^ (p ^ k + 1)) := by dsimp only [phiUnit, u]; push_cast; rfl

/-- Four-to-one fiber count expressing $4 \cdot {}_{-1}\Delta(1, b)$ as the total number of
solutions $\theta \in S_1 \cup S_2$ to $\phi(\theta^{p^k + 1}) = b$. -/
lemma four_mul_cDiffEntry_eq {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {p n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hqF : Nat.card F = p ^ n) (hqE : Nat.card E = p ^ (2 * n))
    (hsq : ∀ y : F, ∃ z : E, z ^ 2 = algebraMap F E y) (b : F) :
    4 * cDiffEntry (halfPow p k : F → F) (-1) 1 b =
      Nat.card {θ : unitPowKer Eˣ (2 * (p ^ n + 1)) //
        phiUnit ((θ : Eˣ) ^ (p ^ k + 1)) = algebraMap F E b} +
      Nat.card {θ : unitPowKer Eˣ (2 * (p ^ n - 1)) //
        phiUnit ((θ : Eˣ) ^ (p ^ k + 1)) = algebraMap F E b} := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite Eˣ
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨_, h2E, h4E⟩ := four_ne_zero_ext (F := F) (E := E) hp hp2 hn hqF
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hqF
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq_iff.mpr hcharF]; exact hp2)
  have h1E_ne_neg1 : (1 : Eˣ) ≠ -1 := fun h1 ↦ h2E (by
    have hv : (1 : E) = -1 := congrArg Units.val h1
    have h2' : (2 : E) = 1 - (-1) := by ring
    rw [h2', sub_eq_zero]; exact hv)
  have hinj : Function.Injective (algebraMap F E) := RingHom.injective _
  set S1 : Subgroup Eˣ := unitPowKer Eˣ (2 * (p ^ n + 1))
  set S2 : Subgroup Eˣ := unitPowKer Eˣ (2 * (p ^ n - 1))
  set F1 : Finset Eˣ := Finset.univ.filter (· ∈ S1)
  set F2 : Finset Eˣ := Finset.univ.filter (· ∈ S2)
  set F12 : Finset Eˣ := F1 ∪ F2
  let P : F → Prop := fun x ↦ halfPow p k (x + 1) - (-1) * halfPow p k x = b
  let Q : Eˣ → Prop := fun θ ↦ phiUnit (θ ^ (p ^ k + 1)) = algebraMap F E b
  have hS12_mem : ∀ θ : Eˣ, θ ∈ F12 ↔ θ ∈ S1 ∨ θ ∈ S2 := fun θ ↦ by simp [F12, F1, F2]
  have hpow4_eq : ∀ θ : Eˣ, θ ^ 4 = (θ ^ 2) ^ 2 := fun θ ↦ by rw [← pow_mul]
  have hsq_1_S1 : ∀ θ : Eˣ, θ ^ 2 = 1 → θ ∈ S1 := fun θ h2' ↦ by
    rw [mem_unitPowKer, pow_mul, h2', one_pow]
  have hsq_neg1_S1 : ∀ θ : Eˣ, θ ^ 2 = -1 → θ ∈ S1 := by
    intro θ h2'
    rcases (hp_odd.pow (n := n)).add_odd odd_one with ⟨a, ha⟩
    rw [mem_unitPowKer, show 2 * (p ^ n + 1) = 4 * a by omega, pow_mul, hpow4_eq, h2', neg_sq]
    simp only [one_pow]
  have hcard_sq1 : (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1).card = 2 := by
    have heq : (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1) = ({1, -1} : Finset Eˣ) := by
      ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; exact units_sq_eq_one_iff θ
    rw [heq, Finset.card_pair h1E_ne_neg1]
  have hcard_sq4 : (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 4 = 1).card = 4 := by
    have hsub : (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 4 = 1).card =
        Nat.card (unitPowKer Eˣ 4) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_unitPowKer]
    rw [hsub, card_unitPowKer, Nat.card_units, hqE]
    have h4_dvd : 4 ∣ p ^ (2 * n) - 1 := by
      have hp2_mod : p ^ 2 % 4 = 1 := by
        rcases hp_odd with ⟨r, rfl⟩
        have : (2 * r + 1) ^ 2 = 4 * (r * (r + 1)) + 1 := by ring
        omega
      have hmod : p ^ (2 * n) % 4 = 1 := by
        rw [pow_mul, Nat.pow_mod, hp2_mod, one_pow, Nat.one_mod]
      have h1 : 1 ≤ p ^ (2 * n) := Nat.one_le_pow (2 * n) p hp.pos
      omega
    exact Nat.gcd_eq_left h4_dvd
  have hcard_sq_neg1 : (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = -1).card = 2 := by
    have hunion : (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 4 = 1) =
        (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1) ∪
          (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = -1) := by
      ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        hpow4_eq]; exact units_sq_eq_one_iff _
    have hdisj : Disjoint (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1)
        (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = -1) := by
      rw [Finset.disjoint_left]; intro θ h1 h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
      rw [h1] at h2'; exact h1E_ne_neg1 h2'
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_sq1] at hcard_sq4
    omega
  have hpsi_zero : ∀ θ : Eˣ, psiUnit θ = algebraMap F E 0 ↔ θ ^ 2 = 1 := by
    intro θ; dsimp only [psiUnit]
    rw [map_zero, div_eq_zero_iff, or_iff_left h4E, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, sq]
      have hm := congrArg ((θ : E) * ·) h
      rwa [mul_inv_cancel₀ θ.ne_zero] at hm
    · intro h
      have hv : (θ : E) * (θ : E) = 1 := by
        simpa [sq, Units.val_pow_eq_pow_val] using congrArg Units.val h
      exact eq_inv_of_mul_eq_one_left hv
  have hpsi_neg_one : ∀ θ : Eˣ, psiUnit θ = algebraMap F E (-1) ↔ θ ^ 2 = -1 := by
    intro θ; dsimp only [psiUnit]
    rw [map_neg, map_one, div_eq_iff h4E, neg_one_mul]
    constructor
    · intro h
      have hmul1 : (θ : E) * (θ : E)⁻¹ = 1 := mul_inv_cancel₀ θ.ne_zero
      have hsum0 : (θ : E) + (θ : E)⁻¹ = 0 :=
        sq_eq_zero_iff.mp (by linear_combination h + 4 * hmul1)
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      have hmul := congrArg ((θ : E) * ·) hsum0
      rw [mul_add, mul_inv_cancel₀ θ.ne_zero, mul_zero] at hmul; linear_combination hmul
    · intro h
      have hval : (θ : E) ^ 2 = -1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
      have hinv : (θ : E)⁻¹ = -(θ : E) :=
        (eq_inv_of_mul_eq_one_right (show (θ : E) * -(θ : E) = 1 by linear_combination -hval)).symm
      rw [hinv]
      calc ((θ : E) - -(θ : E)) ^ 2 = 4 * (θ : E) ^ 2 := by ring
        _ = -4 := by rw [hval]; ring
  have hfib_x : ∀ x : F, (F12.filter fun θ : Eˣ ↦ psiUnit θ = algebraMap F E x).card =
      4 - (if x = 0 then 2 else 0) - (if x = -1 then 2 else 0) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · have hne : (0 : F) ≠ -1 := fun h ↦ zero_ne_one (by linear_combination -h)
      simp only [↓reduceIte, hne]
      have heq : (F12.filter fun θ : Eˣ ↦ psiUnit θ = algebraMap F E 0) =
          Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1 := by
        ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpsi_zero,
          and_iff_right_iff_imp]
        exact fun h2 ↦ (hS12_mem θ).mpr (Or.inl (hsq_1_S1 θ h2))
      rw [heq, hcard_sq1]
    · have hne_neg1_0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rcases eq_or_ne x (-1) with rfl | hx1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_neg1_0),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have heq : (F12.filter fun θ : Eˣ ↦ psiUnit θ = algebraMap F E (-1)) =
            Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = -1 := by
          ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpsi_neg_one,
            and_iff_right_iff_imp]
          exact fun h2 ↦ (hS12_mem θ).mpr (Or.inl (hsq_neg1_S1 θ h2))
        rw [heq, hcard_sq_neg1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx1)]
        obtain ⟨θ₀, _, hθ₀_psi⟩ := exists_theta_of_F hp hp2 hn hqF hsq x
        have hsq_ne1 : θ₀ ^ 2 ≠ 1 := fun h ↦ hx0 (hinj (hθ₀_psi.symm.trans ((hpsi_zero θ₀).mpr h)))
        have hsq_neneg1 : θ₀ ^ 2 ≠ -1 := fun h ↦
          hx1 (hinj (hθ₀_psi.symm.trans ((hpsi_neg_one θ₀).mpr h)))
        have hset : (F12.filter fun θ : Eˣ ↦ psiUnit θ = algebraMap F E x) =
            ({θ₀, -θ₀, θ₀⁻¹, -θ₀⁻¹} : Finset Eˣ) := by
          ext θ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨_, hpsi⟩ ↦ (psiUnit_eq_iff h2E θ θ₀).mp (hpsi.trans hθ₀_psi.symm),
            fun hmem ↦ ?_⟩
          have hpsi_eq : psiUnit θ = psiUnit θ₀ := (psiUnit_eq_iff h2E θ θ₀).mpr hmem
          refine ⟨(hS12_mem θ).mpr ((psiUnit_mem_range_iff hp hp2 hn hqF θ).mp
            ⟨x, (hpsi_eq.trans hθ₀_psi).symm⟩), hpsi_eq.trans hθ₀_psi⟩
        rw [hset]
        have hd1 : θ₀ ≠ -θ₀ := fun h ↦ by
          have hv : (θ₀ : E) = -(θ₀ : E) := congrArg Units.val h
          exact h2E (mul_right_cancel₀ θ₀.ne_zero (by linear_combination hv))
        have hd2 : θ₀ ≠ θ₀⁻¹ := fun h ↦ hsq_ne1 (by
          calc θ₀ ^ 2 = θ₀ * θ₀ := sq θ₀
            _ = θ₀ * θ₀⁻¹ := by nth_rw 2 [h]
            _ = 1 := mul_inv_cancel θ₀)
        have hd3 : θ₀ ≠ -θ₀⁻¹ := fun h ↦ hsq_neneg1 (by
          apply Units.ext
          have hv : (θ₀ : E) = -(θ₀ : E)⁻¹ := by simpa using congrArg Units.val h
          have hm := congrArg ((θ₀ : E) * ·) hv
          rw [mul_neg, mul_inv_cancel₀ θ₀.ne_zero] at hm; simpa [sq] using hm)
        have hd4 : -θ₀ ≠ θ₀⁻¹ := fun h ↦ hd3 (by
          have h' := congrArg Neg.neg h; simpa using h')
        have hd5 : -θ₀ ≠ -θ₀⁻¹ := fun h ↦ hd2 (neg_injective h)
        have hd6 : θ₀⁻¹ ≠ -θ₀⁻¹ := fun h ↦ hd1 (inv_injective (by rw [inv_neg]; exact h))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hd6]
        · simp [hd4, hd5]
        · simp [hd1, hd2, hd3]
  let xOf : Eˣ → F := fun θ ↦ Function.invFun (algebraMap F E) (psiUnit θ)
  have hxOf_spec : ∀ θ ∈ F12, algebraMap F E (xOf θ) = psiUnit θ := fun θ hθ ↦
    Function.invFun_eq ((psiUnit_mem_range_iff hp hp2 hn hqF θ).mpr
      (by simpa [S1, S2] using (hS12_mem θ).mp hθ))
  have hQ_iff_P : ∀ θ ∈ F12, Q θ ↔ P (xOf θ) := by
    intro θ hθ; dsimp only [Q, P]
    rw [← algebraMap_halfPow_diff_eq_phi hp hp2 hn hqF (xOf θ) θ (hxOf_spec θ hθ).symm, hinj.eq_iff]
  have hfib_sum : (F12.filter Q).card =
      ∑ x ∈ Finset.univ.filter P, ((F12.filter Q).filter fun θ ↦ xOf θ = x).card :=
    Finset.card_eq_sum_card_fiberwise fun θ hθ ↦ by
      rcases Finset.mem_filter.mp hθ with ⟨hθ12, hQ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_iff_P θ hθ12).mp hQ⟩
  have hfib_eq : ∀ x ∈ Finset.univ.filter P,
      ((F12.filter Q).filter fun θ ↦ xOf θ = x).card =
        4 - (if x = 0 then 2 else 0) - (if x = -1 then 2 else 0) := by
    intro x hx
    have hPx : P x := (Finset.mem_filter.mp hx).2
    have hset : ((F12.filter Q).filter fun θ ↦ xOf θ = x) =
        (F12.filter fun θ ↦ psiUnit θ = algebraMap F E x) := by
      ext θ; simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨h12, _⟩, rfl⟩ ↦ ⟨h12, (hxOf_spec θ h12).symm⟩, fun ⟨h12, hpsi⟩ ↦ ?_⟩
      have hxEq : xOf θ = x := hinj ((hxOf_spec θ h12).trans hpsi)
      exact ⟨⟨h12, (hQ_iff_P θ h12).mpr (hxEq ▸ hPx)⟩, hxEq⟩
    rw [hset, hfib_x x]
  have hsum_ind : ∀ x₀ : F,
      (∑ x ∈ Finset.univ.filter P, (if x = x₀ then 2 else 0)) = if P x₀ then 2 else 0 := by
    intro x₀; rw [← Finset.sum_filter]
    by_cases hP : P x₀
    · have hf : ((Finset.univ.filter P).filter (· = x₀)) = {x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hP, h⟩⟩
      rw [hf, ite_eq_left_iff.mpr (fun h ↦ absurd hP h), Finset.sum_singleton]
    · have hf : ((Finset.univ.filter P).filter (· = x₀)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        rintro hPx rfl; exact hP hPx
      rw [hf, ite_eq_right_iff.mpr (fun h ↦ absurd h hP), Finset.sum_empty]
  have hS12_Q : (F12.filter Q).card + (if P 0 then 2 else 0) + (if P (-1) then 2 else 0) =
      4 * (Finset.univ.filter P).card := by
    rw [hfib_sum, Finset.sum_congr rfl hfib_eq]
    have hsum_add :
        (∑ x ∈ Finset.univ.filter P,
          (4 - (if x = 0 then 2 else 0) - (if x = -1 then 2 else 0))) +
        (∑ x ∈ Finset.univ.filter P, (if x = 0 then 2 else 0)) +
        (∑ x ∈ Finset.univ.filter P, (if x = -1 then 2 else 0)) =
        ∑ _x ∈ Finset.univ.filter P, 4 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0
        have hne : (0 : F) ≠ -1 := fun h ↦ zero_ne_one (by linear_combination -h)
        simp [hne]
      · by_cases hx1 : x = -1
        · subst hx1; simp [hx0]
        · simp [hx0, hx1]
    rw [hsum_ind 0, hsum_ind (-1), Finset.sum_const, smul_eq_mul, mul_comm] at hsum_add
    exact hsum_add
  have hinter : (F1.filter Q) ∩ (F2.filter Q) =
      ((Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1).filter Q) ∪
        ((Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = -1).filter Q) := by
    ext θ; simp only [F1, F2, S1, S2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, mem_unitPowKer]
    constructor
    · rintro ⟨⟨h1, hQ⟩, ⟨h2', _⟩⟩
      have h4 : θ ^ 4 = 1 := by
        have hsub : θ ^ (2 * (p ^ n + 1)) * (θ ^ (2 * (p ^ n - 1)))⁻¹ = θ ^ (4 : ℤ) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub]
          refine congrArg (θ ^ ·) ?_
          have : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub this]; push_cast; ring
        rw [h1, h2', inv_one, mul_one] at hsub; exact hsub.symm
      rw [hpow4_eq, units_sq_eq_one_iff] at h4
      rcases h4 with hp' | hn'
      · exact Or.inl ⟨hp', hQ⟩
      · exact Or.inr ⟨hn', hQ⟩
    · rintro (⟨h2', hQ⟩ | ⟨h2', hQ⟩)
      · exact ⟨⟨by rw [pow_mul, h2', one_pow], hQ⟩, ⟨by rw [pow_mul, h2', one_pow], hQ⟩⟩
      · rcases (show Even (p ^ n - 1) from by
          rcases (hp_odd.pow (n := n)) with ⟨r, hr⟩; exact ⟨r, by rw [hr]; omega⟩) with ⟨c, hc⟩
        have hS1_neg1 : θ ^ (2 * (p ^ n + 1)) = 1 := by
          have hmem := hsq_neg1_S1 θ h2'
          rwa [show S1 = unitPowKer Eˣ (2 * (p ^ n + 1)) from rfl, mem_unitPowKer] at hmem
        refine ⟨⟨hS1_neg1, hQ⟩, ⟨?_, hQ⟩⟩
        rw [show 2 * (p ^ n - 1) = 4 * c by omega, pow_mul, hpow4_eq, h2', neg_sq]
        simp only [one_pow]
  have hsq_Q_card : ∀ (c : Eˣ) (x₀ : F),
      (∀ θ : Eˣ, θ ^ 2 = c → θ ∈ S1 ∧ psiUnit θ = algebraMap F E x₀) →
      (Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = c).card = 2 →
      ((Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = c).filter Q).card = if P x₀ then 2 else 0 := by
    intro c x₀ hspec hcard
    by_cases hP : P x₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]
      have heq : ((Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = c).filter Q) =
          Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = c := by
        ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro h2'
        have h12 : θ ∈ F12 := (hS12_mem θ).mpr (Or.inl (hspec θ h2').1)
        exact (hQ_iff_P θ h12).mpr ((hinj ((hxOf_spec θ h12).trans (hspec θ h2').2)) ▸ hP)
      rw [heq, hcard]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro θ hθ hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
      have h12 : θ ∈ F12 := (hS12_mem θ).mpr (Or.inl (hspec θ hθ).1)
      exact hP ((hinj ((hxOf_spec θ h12).trans (hspec θ hθ).2)) ▸ (hQ_iff_P θ h12).mp hQ)
  have hinter_disj : Disjoint ((Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = 1).filter Q)
      ((Finset.univ.filter fun θ : Eˣ ↦ θ ^ 2 = -1).filter Q) := by
    rw [Finset.disjoint_left]; intro θ h1 h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
    rw [h1.1] at h2'; exact h1E_ne_neg1 h2'.1
  have hinter_card : ((F1.filter Q) ∩ (F2.filter Q)).card =
      (if P 0 then 2 else 0) + (if P (-1) then 2 else 0) := by
    rw [hinter, Finset.card_union_of_disjoint hinter_disj,
      hsq_Q_card 1 0 (fun θ h ↦ ⟨hsq_1_S1 θ h, (hpsi_zero θ).mpr h⟩) hcard_sq1,
      hsq_Q_card (-1) (-1) (fun θ h ↦ ⟨hsq_neg1_S1 θ h, (hpsi_neg_one θ).mpr h⟩) hcard_sq_neg1]
  have hunion_Q : (F1.filter Q) ∪ (F2.filter Q) = F12.filter Q := by
    ext θ; simp only [F12, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_union := Finset.card_union_add_card_inter (F1.filter Q) (F2.filter Q)
  rw [hunion_Q, hinter_card, ← add_assoc, hS12_Q] at hcard_union
  rw [cDiffEntry_eq_card_filter, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hfilter_eq :
      (Finset.univ.filter fun x : F ↦ halfPow p k (x + 1) - (-1) * halfPow p k x = b) =
        Finset.univ.filter P := by ext x; simp [P]
  have hF1_eq : (Finset.univ.filter fun θ : S1 ↦ Q (θ : Eˣ)).card = (F1.filter Q).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext θ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, F1]
    exact ⟨fun ⟨a, hQ, hEq⟩ ↦ hEq ▸ ⟨a.2, hQ⟩, fun ⟨hθ, hQ⟩ ↦ ⟨⟨θ, hθ⟩, hQ, rfl⟩⟩
  have hF2_eq : (Finset.univ.filter fun θ : S2 ↦ Q (θ : Eˣ)).card = (F2.filter Q).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext θ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, F2]
    exact ⟨fun ⟨a, hQ, hEq⟩ ↦ hEq ▸ ⟨a.2, hQ⟩, fun ⟨hθ, hQ⟩ ↦ ⟨⟨θ, hθ⟩, hQ, rfl⟩⟩
  rw [hfilter_eq, hF1_eq, hF2_eq]
  exact hcard_union

end ThetaParameterization

end Papers.arxiv_2201_06172

end
