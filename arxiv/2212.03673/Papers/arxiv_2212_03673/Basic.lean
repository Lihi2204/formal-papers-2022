module

/- Source paper attribution (adapted work):
Title: On some results on Practical Numbers
Authors: Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
Source: arXiv:2212.03673 (staged source dated 2022-12-07), https://arxiv.org/abs/2212.03673
Copyright: Copyright (c) 2022 Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Stewart

import Mathlib.Data.Nat.ChineseRemainder

/-!
# Shared Practical-Number Lemmas (`arXiv:2212.03673`)

Shared practical-number bounds, prime-power extension, Stewart-criterion obstructions, greatest
practical divisors, and finite prime-power Chinese remainder theorem congruences used across the
formalization of Sai Teja Somu, Ting Hon Stanford Li, and Andrzej Kukla, *On some results on
Practical Numbers* (`main.tex`, `arXiv:2212.03673`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `Papers.arxiv_2212_03673.two_mul_sub_one_le_sigma_one`: lower bound `2 * n - 1 ≤ σ 1 n` for
  practical numbers `n`.
- `Papers.arxiv_2212_03673.isPractical_mul_prime_pow`: practicality of `n * p ^ k` for practical
  `n` and prime `p ≤ 1 + σ 1 n`, without requiring `¬ p ∣ n`.
- `Papers.arxiv_2212_03673.not_isPractical_mul_of_primeFactors_gt`: non-practicality of `d * q`
  when `0 < d`, `1 < q`, and every prime factor of `q` strictly exceeds `1 + σ 1 d`.
- `Papers.arxiv_2212_03673.exists_eq_two_pow_of_not_two_pow_dvd` and
  `Papers.arxiv_2212_03673.dvd_two_pow_of_not_two_pow_dvd`: classification of practical numbers
  `m` with `¬ 2 ^ a ∣ m` and no odd prime factor `≤ 2 ^ a` as powers `2 ^ i` (`i < a`) dividing
  `2 ^ (a - 1)`.
- `Papers.arxiv_2212_03673.exists_isGreatest_isPractical_dvd`: existence of the greatest practical
  divisor of any positive natural number.
- `Papers.arxiv_2212_03673.exists_modEq_finset_prime_pow`: simultaneous congruence solution modulo
  prime powers over a finite set of primes.

## Source correspondence

- `main.tex`:
  - Section 2, polynomial non-practicality (`main.tex` lines 56–58):
    `Papers.arxiv_2212_03673.exists_modEq_finset_prime_pow`,
    `Papers.arxiv_2212_03673.not_isPractical_mul_of_primeFactors_gt`.
  - Subsection 2.1, arithmetic progressions (`main.tex` lines 63–91):
    `Papers.arxiv_2212_03673.exists_isGreatest_isPractical_dvd`,
    `Papers.arxiv_2212_03673.isPractical_mul_prime_pow`,
    `Papers.arxiv_2212_03673.not_isPractical_mul_of_primeFactors_gt`.
  - Subsection 2.2, quadratic polynomials (`main.tex` lines 110–115):
    `Papers.arxiv_2212_03673.isPractical_mul_prime_pow`,
    `Papers.arxiv_2212_03673.not_isPractical_mul_of_primeFactors_gt`,
    `Papers.arxiv_2212_03673.exists_modEq_finset_prime_pow`.
  - Subsection 2.3, palindromic practical numbers (`main.tex` line 145):
    `Papers.arxiv_2212_03673.two_mul_sub_one_le_sigma_one`.
  - Section 3, sums of a square and a practical number (`main.tex` lines 184–203):
    `Papers.arxiv_2212_03673.exists_eq_two_pow_of_not_two_pow_dvd`,
    `Papers.arxiv_2212_03673.dvd_two_pow_of_not_two_pow_dvd`,
    `Papers.arxiv_2212_03673.exists_modEq_finset_prime_pow`.

## Formalization Notes

None.
-/

public section

namespace Nat
abbrev IsPractical := PaperLib.Nat.IsPractical
end Nat

namespace Papers.arxiv_2212_03673

open Nat Finset
open PaperLib.Nat hiding IsPractical
open scoped ArithmeticFunction.sigma

private lemma sigma_one_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    σ 1 a ≤ σ 1 b := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
  exact sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hb hab)

private lemma sigma_one_two_pow_eq (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (a + 1)
  norm_num at h
  omega

/-- Every practical number `n` satisfies `2 * n - 1 ≤ σ 1 n`. -/
theorem two_mul_sub_one_le_sigma_one {n : ℕ} (hn : n.IsPractical) :
    2 * n - 1 ≤ σ 1 n := by
  have hnpos : 0 < n := hn.pos
  rcases Nat.eq_or_lt_of_le hnpos with rfl | hn1
  · simp
  · have hsub_sum : SubsetSum n.divisors (n - 1) :=
      (isPractical_iff.mp hn).2 (n - 1) (by omega) (by omega)
    rcases subsetSum_iff.mp hsub_sum with ⟨S, hS, hSsum⟩
    have hS_sub : S ⊆ n.divisors.erase n := by
      intro d hd
      have hd_le : d ≤ n - 1 :=
        hSsum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
      exact mem_erase.mpr ⟨by omega, hS hd⟩
    have hsum_le : n - 1 ≤ ∑ d ∈ n.divisors.erase n, d := by
      rw [← hSsum]
      exact sum_le_sum_of_subset hS_sub
    have hsplit : n + ∑ d ∈ n.divisors.erase n, d = σ 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact add_sum_erase n.divisors (fun d ↦ d) (mem_divisors_self n hnpos.ne')
    omega

/-- If `n` is practical and `p` is a prime satisfying `p ≤ 1 + σ 1 n`, then `n * p ^ k` is
practical for every `k : ℕ`, regardless of whether `p ∣ n`. -/
theorem isPractical_mul_prime_pow {n p : ℕ} (hn : n.IsPractical) (hp : p.Prime)
    (hle : p ≤ 1 + σ 1 n) (k : ℕ) : (n * p ^ k).IsPractical := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one]
    exact hn
  | succ k ih =>
    have hnz : n * p ^ k ≠ 0 := ih.ne_zero
    have hσ_le : σ 1 n ≤ σ 1 (n * p ^ k) :=
      sigma_one_le_of_dvd hnz (dvd_mul_right n (p ^ k))
    rw [pow_succ, ← mul_assoc]
    exact ih.mul_of_le_one_add_sigma hp.pos (by omega)

/-- If `0 < d`, `1 < q`, and every prime factor of `q` is strictly greater than `1 + σ 1 d`,
then `d * q` is not practical. -/
theorem not_isPractical_mul_of_primeFactors_gt {d q : ℕ} (hd : 0 < d) (hq : 1 < q)
    (hgt : ∀ p ∈ q.primeFactors, 1 + σ 1 d < p) : ¬ (d * q).IsPractical := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [one_mul]
    have hndvd2 : ¬ 2 ∣ q := by
      intro h2q
      have hmem2 : 2 ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨prime_two, h2q, by omega⟩
      have hlt := hgt 2 hmem2
      have hσ1 : σ 1 1 = 1 := ArithmeticFunction.sigma_one 1
      omega
    have hodd : Odd q := Nat.odd_iff.mpr (by omega)
    exact not_isPractical_of_odd_of_one_lt hq hodd
  · have hd2 : 2 ≤ d := by omega
    have q_ne : q ≠ 0 := by omega
    have hd_ne : d ≠ 0 := hd.ne'
    have hdq_ne : d * q ≠ 0 := mul_ne_zero hd_ne q_ne
    have hdq2 : 2 ≤ d * q := le_trans hd2 (Nat.le_mul_of_pos_right d (by omega))
    let p : ℕ := q.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
    have hp_mem_q : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_q, q_ne⟩
    have hp_gt : 1 + σ 1 d < p := hgt p hp_mem_q
    have hd_le_σ : d ≤ σ 1 d := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (mem_divisors_self d hd_ne)
    have h2p : 2 < p := by omega
    have hp_mem_dq : p ∈ (d * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_mul_of_dvd_right hp_dvd_q d, hdq_ne⟩
    have hprefix : prefixPrimeProd (d * q) p = d := by
      refine Nat.eq_of_factorization_eq (prefixPrimeProd_ne_zero hdq_ne) hd_ne fun r ↦ ?_
      rw [factorization_prefixPrimeProd]
      by_cases hrp : r < p
      · simp only [hrp, ↓reduceIte]
        rw [Nat.factorization_mul hd_ne q_ne, Finsupp.coe_add, Pi.add_apply]
        have hr_fac_q : q.factorization r = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          by_cases hr_prime : r.Prime
          · right; left
            intro hrdvd
            have hpr : p ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hrdvd
            omega
          · exact Or.inl hr_prime
        rw [hr_fac_q, add_zero]
      · simp only [hrp, ↓reduceIte]
        symm
        rw [Nat.factorization_eq_zero_iff]
        by_cases hr_prime : r.Prime
        · right; left
          intro hrdvd
          have hr_le_d : r ≤ d := Nat.le_of_dvd hd hrdvd
          omega
        · exact Or.inl hr_prime
    intro hprac
    have hst : IsStewartPractical (d * q) := (isPractical_iff_stewart hdq2).mp hprac
    have hp_le : p ≤ 1 + σ 1 (prefixPrimeProd (d * q) p) :=
      (isStewartPractical_iff.mp hst).2.2 p hp_mem_dq h2p
    rw [hprefix] at hp_le
    omega

/-- If `m` is practical, `1 ≤ a`, `¬ 2 ^ a ∣ m`, and no odd prime `p ≤ 2 ^ a` divides `m`, then
`m = 2 ^ i` for some `i < a`. -/
theorem exists_eq_two_pow_of_not_two_pow_dvd {m a : ℕ} (hm : m.IsPractical)
    (ha : 1 ≤ a) (h2 : ¬ 2 ^ a ∣ m)
    (hodd : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 2 ^ a → ¬ p ∣ m) : ∃ i < a, m = 2 ^ i := by
  have hmpos : 0 < m := hm.pos
  by_cases hm1 : m = 1
  · exact ⟨0, by omega, by simp [hm1]⟩
  · have hm2 : 2 ≤ m := by omega
    let S : Finset ℕ := m.primeFactors.filter (2 < ·)
    have hS_empty : S = ∅ := by
      by_contra hne
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      let p : ℕ := S.min' hS_ne
      have hp_mem_S : p ∈ S := min'_mem S hS_ne
      have hp_mem : p ∈ m.primeFactors := (mem_filter.mp hp_mem_S).1
      have h2p : 2 < p := (mem_filter.mp hp_mem_S).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_gt : 2 ^ a < p := by
        by_contra hle
        exact hodd p hp_prime h2p (le_of_not_gt hle) hp_dvd
      have hprefix : prefixPrimeProd m p = 2 ^ (m.factorization 2) := by
        refine Nat.eq_of_factorization_eq (prefixPrimeProd_ne_zero hm.ne_zero)
          (pow_ne_zero _ (by decide)) fun q ↦ ?_
        rw [factorization_prefixPrimeProd, prime_two.factorization_pow, Finsupp.single_apply]
        by_cases hq2 : q = 2
        · subst hq2
          simp [h2p]
        · simp only [Ne.symm hq2, ↓reduceIte]
          split_ifs with hqp
          · rw [Nat.factorization_eq_zero_iff]
            by_cases hq_prime : q.Prime
            · right; left
              intro hqdvd
              have hq_mem_m : q ∈ m.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, hqdvd, hm.ne_zero⟩
              have h2q : 2 < q := lt_of_le_of_ne hq_prime.two_le (Ne.symm hq2)
              have hqS : q ∈ S := mem_filter.mpr ⟨hq_mem_m, h2q⟩
              have hpq : p ≤ q := min'_le S q hqS
              omega
            · exact Or.inl hq_prime
          · rfl
      have hfac_lt : m.factorization 2 < a := by
        by_contra hle
        have h2a_dvd : 2 ^ a ∣ m :=
          dvd_trans (Nat.pow_dvd_pow 2 (le_of_not_gt hle)) (Nat.ordProj_dvd m 2)
        exact h2 h2a_dvd
      have hpow_le : 2 ^ (m.factorization 2 + 1) ≤ 2 ^ a :=
        Nat.pow_le_pow_right (by omega) hfac_lt
      have hst : IsStewartPractical m := (isPractical_iff_stewart hm2).mp hm
      have hp_le : p ≤ 1 + σ 1 (prefixPrimeProd m p) :=
        (isStewartPractical_iff.mp hst).2.2 p hp_mem h2p
      rw [hprefix, sigma_one_two_pow_eq] at hp_le
      have hpow_pos : 0 < 2 ^ (m.factorization 2 + 1) := by positivity
      omega
    have hm_eq : m = 2 ^ (m.factorization 2) := by
      refine Nat.eq_of_factorization_eq hm.ne_zero (pow_ne_zero _ (by decide)) fun q ↦ ?_
      rw [prime_two.factorization_pow, Finsupp.single_apply]
      by_cases hq2 : q = 2
      · subst hq2
        simp
      · simp only [Ne.symm hq2, ↓reduceIte]
        rw [Nat.factorization_eq_zero_iff]
        by_cases hq_prime : q.Prime
        · right; left
          intro hqdvd
          have hq_mem : q ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, hqdvd, hm.ne_zero⟩
          have h2q : 2 < q := lt_of_le_of_ne hq_prime.two_le (Ne.symm hq2)
          have hqS : q ∈ S := mem_filter.mpr ⟨hq_mem, h2q⟩
          rw [hS_empty] at hqS
          exact absurd hqS (notMem_empty q)
        · exact Or.inl hq_prime
    have hfac_lt : m.factorization 2 < a := by
      by_contra hle
      exact h2 (dvd_trans (Nat.pow_dvd_pow 2 (le_of_not_gt hle)) (hm_eq ▸ dvd_rfl))
    exact ⟨m.factorization 2, hfac_lt, hm_eq⟩

/-- If `m` is practical, `1 ≤ a`, `¬ 2 ^ a ∣ m`, and no odd prime `p ≤ 2 ^ a` divides `m`, then
`m ∣ 2 ^ (a - 1)`. -/
theorem dvd_two_pow_of_not_two_pow_dvd {m a : ℕ} (hm : m.IsPractical)
    (ha : 1 ≤ a) (h2 : ¬ 2 ^ a ∣ m)
    (hodd : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 2 ^ a → ¬ p ∣ m) : m ∣ 2 ^ (a - 1) := by
  rcases exists_eq_two_pow_of_not_two_pow_dvd hm ha h2 hodd with ⟨i, hi, rfl⟩
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Every positive natural number `m` has a greatest practical divisor. -/
theorem exists_isGreatest_isPractical_dvd {m : ℕ} (hm : 0 < m) :
    ∃ d : ℕ, IsGreatest {d : ℕ | d.IsPractical ∧ d ∣ m} d := by
  let S : Finset ℕ := m.divisors.filter IsPractical
  have h1 : 1 ∈ S := mem_filter.mpr ⟨one_mem_divisors.mpr hm.ne', isPractical_one⟩
  have hne : S.Nonempty := ⟨1, h1⟩
  let d : ℕ := S.max' hne
  have hd_mem : d ∈ S := max'_mem S hne
  refine ⟨d, ⟨(mem_filter.mp hd_mem).2, dvd_of_mem_divisors (mem_filter.mp hd_mem).1⟩, ?_⟩
  rintro x ⟨hx_prac, hx_dvd⟩
  exact le_max' S x (mem_filter.mpr ⟨mem_divisors.mpr ⟨hx_dvd, hm.ne'⟩, hx_prac⟩)

/-- For any finite set `s` of primes and functions `e r : ℕ → ℕ`, there exists a natural number
`x` satisfying `x ≡ r p [MOD p ^ e p]` for all `p ∈ s`. -/
theorem exists_modEq_finset_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (e r : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ s, x ≡ r p [MOD p ^ e p] := by
  have hnz : ∀ p ∈ s, p ^ e p ≠ 0 := fun p hp ↦ pow_ne_zero (e p) (hs p hp).ne_zero
  have hcop : Set.Pairwise (s : Set ℕ) (Function.onFun Coprime fun p ↦ p ^ e p) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow (e p) (e q)
  rcases chineseRemainderOfFinset r (fun p ↦ p ^ e p) s hnz hcop with ⟨x, hx⟩
  exact ⟨x, hx⟩

end Papers.arxiv_2212_03673
