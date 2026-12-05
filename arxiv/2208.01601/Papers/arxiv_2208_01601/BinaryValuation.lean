module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael E. Zieve,
"A note on the paper arXiv:2207.13335", arXiv:2208.01601 (v1),
https://arxiv.org/abs/2208.01601. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.GCD.Basic

/-!
# Binary Valuation and Mersenne/Fermat-Type Coprimality

For a positive integer $n$, let $\mathrm{ord}_2(n)$ (`padicValNat 2 n`) denote the largest
$i \in \mathbb{N}$ such that $2^i \mid n$. This module establishes the divisibility characterization
of $\mathrm{ord}_2(n)$, parity characterizations of $\mathrm{ord}_2(n) = 0$ and
$\mathrm{ord}_2(n) \ne 0$, and exact binary-valuation criteria for coprimality of $2^\ell \pm 1$
with $2^k + 1$:
- $\gcd(2^\ell - 1, 2^k + 1) = 1 \iff \mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$,
- $\gcd(2^\ell + 1, 2^k + 1) = 1 \iff \mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$.

## Main declarations

- `Papers.arxiv_2208_01601.two_pow_dvd_iff_le_padicValNat_two`: for $0 < n$,
  $2^i \mid n \iff i \le \mathrm{ord}_2(n)$.
- `Papers.arxiv_2208_01601.padicValNat_two_eq_zero_iff_odd`: for $0 < n$,
  $\mathrm{ord}_2(n) = 0 \iff \mathrm{Odd}(n)$.
- `Papers.arxiv_2208_01601.padicValNat_two_ne_zero_iff_even`: for $0 < n$,
  $\mathrm{ord}_2(n) \ne 0 \iff \mathrm{Even}(n)$.
- `Papers.arxiv_2208_01601.coprime_two_pow_sub_one_two_pow_add_one_iff`: for $0 < \ell$ and
  $0 < k$, $\gcd(2^\ell - 1, 2^k + 1) = 1 \iff \mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$.
- `Papers.arxiv_2208_01601.coprime_two_pow_add_one_two_pow_add_one_iff`: for $0 < \ell$ and
  $0 < k$, $\gcd(2^\ell + 1, 2^k + 1) = 1 \iff \mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$.

## Source correspondence

- `main.tex` (line 129, definition of $\mathrm{ord}_2(n)$ and
  binary-valuation coprimality identities used in ):
  `Papers.arxiv_2208_01601.two_pow_dvd_iff_le_padicValNat_two`,
  `Papers.arxiv_2208_01601.padicValNat_two_eq_zero_iff_odd`,
  `Papers.arxiv_2208_01601.padicValNat_two_ne_zero_iff_even`,
  `Papers.arxiv_2208_01601.coprime_two_pow_sub_one_two_pow_add_one_iff`,
  `Papers.arxiv_2208_01601.coprime_two_pow_add_one_two_pow_add_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01601

/-- For any positive integer $n$ and exponent $i \in \mathbb{N}$, $2^i \mid n$ if and only if
$i \le \mathrm{ord}_2(n)$ (`padicValNat 2 n`). -/
theorem two_pow_dvd_iff_le_padicValNat_two {n i : ℕ} (hn : 0 < n) :
    2 ^ i ∣ n ↔ i ≤ padicValNat 2 n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne'

/-- For any positive integer $n$, $\mathrm{ord}_2(n) = 0$ if and only if $n$ is odd. -/
theorem padicValNat_two_eq_zero_iff_odd {n : ℕ} (hn : 0 < n) :
    padicValNat 2 n = 0 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  have h := two_pow_dvd_iff_le_padicValNat_two (i := 1) hn
  rw [pow_one] at h
  rw [h]
  omega

/-- For any positive integer $n$, $\mathrm{ord}_2(n) \ne 0$ if and only if $n$ is even. -/
theorem padicValNat_two_ne_zero_iff_even {n : ℕ} (hn : 0 < n) :
    padicValNat 2 n ≠ 0 ↔ Even n := by
  rw [Ne, padicValNat_two_eq_zero_iff_odd hn, Nat.not_odd_iff_even]

private lemma padicValNat_two_mul_two {n : ℕ} (hn : 0 < n) :
    padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
  simp only [Nat.padicValNat_def]
  exact multiplicity_base_mul (by decide) hn.ne'

private lemma padicValNat_two_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    padicValNat 2 (a.gcd b) = min (padicValNat 2 a) (padicValNat 2 b) := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [← two_pow_dvd_iff_le_padicValNat_two ha]
    exact ((two_pow_dvd_iff_le_padicValNat_two hg).mpr le_rfl).trans (Nat.gcd_dvd_left a b)
  · rw [← two_pow_dvd_iff_le_padicValNat_two hb]
    exact ((two_pow_dvd_iff_le_padicValNat_two hg).mpr le_rfl).trans (Nat.gcd_dvd_right a b)
  · rw [← two_pow_dvd_iff_le_padicValNat_two hg]
    exact Nat.dvd_gcd ((two_pow_dvd_iff_le_padicValNat_two ha).mpr (min_le_left _ _))
      ((two_pow_dvd_iff_le_padicValNat_two hb).mpr (min_le_right _ _))

private lemma two_pow_sub_one_mul_two_pow_add_one (k : ℕ) :
    (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
  rw [mul_comm (2 ^ k - 1), mul_comm 2 k, pow_mul]
  simpa only [one_pow] using (Nat.sq_sub_sq (2 ^ k) 1).symm

private lemma coprime_two_pow_sub_one_two_pow_add_one_self {k : ℕ} (hk : 0 < k) :
    (2 ^ k - 1).Coprime (2 ^ k + 1) := by
  rw [Nat.Coprime]
  set d := (2 ^ k - 1).gcd (2 ^ k + 1)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hsum : 2 ^ k + 1 = (2 ^ k - 1) + 2 := by omega
  have hd2 : d ∣ 2 :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (hsum ▸ Nat.gcd_dvd_right (2 ^ k - 1) (2 ^ k + 1))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd2 (by decide)
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hnot2 : ¬ 2 ∣ d := fun h2d ↦ by
    have h2pow : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp (h2d.trans (Nat.gcd_dvd_right _ _))
    omega
  omega

private lemma coprime_iff_gcd_mul_eq_gcd {a b c : ℕ} (hbc : b.Coprime c) :
    a.Coprime c ↔ a.gcd (b * c) = a.gcd b := by
  refine ⟨fun hac ↦ Nat.dvd_antisymm ?_ ?_, fun heq ↦ ?_⟩
  · have hcop_g : (a.gcd (b * c)).Coprime c := hac.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (hcop_g.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right b c))
  · rw [Nat.Coprime, ← Nat.dvd_one, ← hbc.gcd_eq_one]
    have hd_bc : a.gcd c ∣ a.gcd (b * c) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left c b))
    rw [heq] at hd_bc
    exact Nat.dvd_gcd (hd_bc.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)

/-- For positive integers $\ell$ and $k$, $2^\ell - 1$ and $2^k + 1$ are coprime if and only if
$\mathrm{ord}_2(\ell) \le \mathrm{ord}_2(k)$. -/
theorem coprime_two_pow_sub_one_two_pow_add_one_iff {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (2 ^ ℓ - 1).Coprime (2 ^ k + 1) ↔ padicValNat 2 ℓ ≤ padicValNat 2 k := by
  rw [coprime_iff_gcd_mul_eq_gcd (coprime_two_pow_sub_one_two_pow_add_one_self hk),
    two_pow_sub_one_mul_two_pow_add_one, Nat.pow_sub_one_gcd_pow_sub_one,
    Nat.pow_sub_one_gcd_pow_sub_one]
  set g₁ := ℓ.gcd k
  set g₂ := ℓ.gcd (2 * k)
  have hg₁ : 0 < g₁ := Nat.gcd_pos_of_pos_left k hℓ
  have hg₂ : 0 < g₂ := Nat.gcd_pos_of_pos_left (2 * k) hℓ
  have hpow_eq : 2 ^ g₂ - 1 = 2 ^ g₁ - 1 ↔ g₂ = g₁ := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h1 : 1 ≤ 2 ^ g₂ := Nat.one_le_pow g₂ 2 (by decide)
    have h2 : 1 ≤ 2 ^ g₁ := Nat.one_le_pow g₁ 2 (by decide)
    exact Nat.pow_right_injective (by decide) (by omega : 2 ^ g₂ = 2 ^ g₁)
  rw [hpow_eq]
  have hdvd₁₂ : g₁ ∣ g₂ :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left k 2))
  have hdvd₂₁ : g₂ ∣ g₁ * 2 := by
    have h2g₁ : g₁ * 2 = (2 * ℓ).gcd (2 * k) := by rw [mul_comm g₁ 2, Nat.gcd_mul_left]
    rw [h2g₁]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left ℓ 2)) (Nat.gcd_dvd_right _ _)
  obtain ⟨t, ht⟩ := hdvd₁₂
  have ht_dvd2 : t ∣ 2 := (Nat.mul_dvd_mul_iff_left hg₁).mp (ht ▸ hdvd₂₁)
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd2 (by decide)
  have ht_le : t ≤ 2 := Nat.le_of_dvd (by decide) ht_dvd2
  have hv₁ : padicValNat 2 g₁ = min (padicValNat 2 ℓ) (padicValNat 2 k) :=
    padicValNat_two_gcd hℓ hk
  have hv₂ : padicValNat 2 g₂ = min (padicValNat 2 ℓ) (padicValNat 2 k + 1) := by
    rw [padicValNat_two_gcd hℓ (by omega : 0 < 2 * k), padicValNat_two_mul_two hk]
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
  · rw [mul_one] at ht
    rw [ht] at hv₂
    omega
  · have hmul2 : padicValNat 2 g₂ = padicValNat 2 g₁ + 1 := by
      rw [ht, mul_comm, padicValNat_two_mul_two hg₁]
    omega

/-- For positive integers $\ell$ and $k$, $2^\ell + 1$ and $2^k + 1$ are coprime if and only if
$\mathrm{ord}_2(\ell) \ne \mathrm{ord}_2(k)$. -/
theorem coprime_two_pow_add_one_two_pow_add_one_iff {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 0 < k) :
    (2 ^ ℓ + 1).Coprime (2 ^ k + 1) ↔ padicValNat 2 ℓ ≠ padicValNat 2 k := by
  refine ⟨fun hcop hval ↦ ?_, fun hne ↦ ?_⟩
  · set g := ℓ.gcd k
    have hg : 0 < g := Nat.gcd_pos_of_pos_left k hℓ
    have hvg : padicValNat 2 g = padicValNat 2 ℓ := by
      rw [padicValNat_two_gcd hℓ hk, ← hval, min_self]
    have hodd_div : ∀ {m : ℕ}, 0 < m → g ∣ m → padicValNat 2 m = padicValNat 2 g →
        Odd (m / g) := fun {m} hm hgm hvm ↦ by
      refine Nat.not_even_iff_odd.mp fun hev ↦ ?_
      obtain ⟨c, hc⟩ := even_iff_two_dvd.mp hev
      have hdvd_g : 2 ^ padicValNat 2 g ∣ g :=
        (two_pow_dvd_iff_le_padicValNat_two hg).mpr le_rfl
      have hdvd_m : 2 ^ (padicValNat 2 g + 1) ∣ m := by
        rw [← Nat.mul_div_cancel' hgm, hc, pow_succ, ← mul_assoc]
        exact (Nat.mul_dvd_mul hdvd_g dvd_rfl).trans (dvd_mul_right _ c)
      have hle := (two_pow_dvd_iff_le_padicValNat_two hm).mp hdvd_m
      omega
    have hℓ_odd : Odd (ℓ / g) := hodd_div hℓ (Nat.gcd_dvd_left ℓ k) hvg.symm
    have hk_odd : Odd (k / g) := hodd_div hk (Nat.gcd_dvd_right ℓ k) (hval.symm.trans hvg.symm)
    have hdvd_ℓ : 2 ^ g + 1 ∣ 2 ^ ℓ + 1 := by
      conv_rhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left ℓ k), pow_mul]
      simpa only [one_pow] using hℓ_odd.nat_add_dvd_pow_add_pow (x := 2 ^ g) (y := 1)
    have hdvd_k : 2 ^ g + 1 ∣ 2 ^ k + 1 := by
      conv_rhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right ℓ k), pow_mul]
      simpa only [one_pow] using hk_odd.nat_add_dvd_pow_add_pow (x := 2 ^ g) (y := 1)
    have hdvd1 : 2 ^ g + 1 ∣ 1 := by
      have hdvd_g : 2 ^ g + 1 ∣ (2 ^ ℓ + 1).gcd (2 ^ k + 1) := Nat.dvd_gcd hdvd_ℓ hdvd_k
      rwa [hcop.gcd_eq_one] at hdvd_g
    have hge : 2 ≤ 2 ^ g := Nat.le_self_pow hg.ne' 2
    have hle1 : 2 ^ g + 1 ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  · rcases lt_trichotomy (padicValNat 2 ℓ) (padicValNat 2 k) with hlt | heq | hgt
    · have h2ℓ : padicValNat 2 (2 * ℓ) ≤ padicValNat 2 k := by
        rw [padicValNat_two_mul_two hℓ]
        omega
      have hcop2 :=
        (coprime_two_pow_sub_one_two_pow_add_one_iff (by omega : 0 < 2 * ℓ) hk).mpr h2ℓ
      have hdvd : 2 ^ ℓ + 1 ∣ 2 ^ (2 * ℓ) - 1 :=
        ⟨2 ^ ℓ - 1, by rw [← two_pow_sub_one_mul_two_pow_add_one, mul_comm]⟩
      exact hcop2.coprime_dvd_left hdvd
    · exact absurd heq hne
    · have h2k : padicValNat 2 (2 * k) ≤ padicValNat 2 ℓ := by
        rw [padicValNat_two_mul_two hk]
        omega
      have hcop2 :=
        (coprime_two_pow_sub_one_two_pow_add_one_iff (by omega : 0 < 2 * k) hℓ).mpr h2k
      have hdvd : 2 ^ k + 1 ∣ 2 ^ (2 * k) - 1 :=
        ⟨2 ^ k - 1, by rw [← two_pow_sub_one_mul_two_pow_add_one, mul_comm]⟩
      exact (hcop2.coprime_dvd_left hdvd).symm

end Papers.arxiv_2208_01601
