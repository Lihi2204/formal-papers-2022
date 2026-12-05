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

public import Papers.arxiv_2212_03673.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.GCD

/-!
# Polynomial Non-Practicality and Linear Forms (`arXiv:2212.03673`)

Formalization of Section 2 (Proposition 2.1) and Subsection 2.1 (Theorem 2.2 and Corollary 2.3)
of Sai Teja Somu, Ting Hon Stanford Li, and Andrzej Kukla, *On some results on Practical Numbers*
(`main.tex`, lines 52–91, `arXiv:2212.03673`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `Papers.arxiv_2212_03673.exists_ge_not_isPractical_eval` and
  `Papers.arxiv_2212_03673.exists_not_isPractical_eval`: every non-constant integer polynomial
  with positive leading coefficient takes arbitrarily large positive non-practical values at
  natural-number inputs.
- `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_of_exists_prime_not_dvd`: if `d` is
  the greatest practical divisor of `Nat.gcd a b` and some prime `p ≤ σ 1 d + 1` does not divide
  `a / d`, then `{m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b}` is infinite.
- `Papers.arxiv_2212_03673.setOf_isPractical_linearForm_eq_singleton` and
  `Papers.arxiv_2212_03673.existsUnique_isPractical_linearForm_of_isPractical`: if all primes
  `p ≤ σ 1 d + 1` divide `a / d` and `b` is practical, then `b` is the unique practical number of
  the form `a * n + b`.
- `Papers.arxiv_2212_03673.not_exists_isPractical_linearForm_of_not_isPractical` and
  `Papers.arxiv_2212_03673.setOf_isPractical_linearForm_eq_empty`: if all primes `p ≤ σ 1 d + 1`
  divide `a / d` and `b` is not practical, then no number of the form `a * n + b` is practical.
- `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_iff` and
  `Papers.arxiv_2212_03673.isPractical_linearForm_trichotomy`: characterization and three-way
  trichotomy for practical numbers in an arithmetic progression `a * n + b`.
- `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_of_odd`: for odd `a > 0` and `b > 0`,
  infinitely many values `a * n + b` are practical.

## Source correspondence

- `main.tex`:
  - Section 2, `NoPolynomialRepresentation` (`main.tex` lines 52–59):
    `Papers.arxiv_2212_03673.exists_not_isPractical_eval`,
    `Papers.arxiv_2212_03673.exists_ge_not_isPractical_eval`.
  - Subsection 2.1, `ArithmeticProgressions` (`main.tex` lines 63–83):
    `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_of_exists_prime_not_dvd`,
    `Papers.arxiv_2212_03673.setOf_isPractical_linearForm_eq_singleton`,
    `Papers.arxiv_2212_03673.existsUnique_isPractical_linearForm_of_isPractical`,
    `Papers.arxiv_2212_03673.not_exists_isPractical_linearForm_of_not_isPractical`,
    `Papers.arxiv_2212_03673.setOf_isPractical_linearForm_eq_empty`,
    `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_iff`,
    `Papers.arxiv_2212_03673.isPractical_linearForm_trichotomy`.
  - Subsection 2.1,  (`main.tex` lines 85–91):
    `Papers.arxiv_2212_03673.infinite_isPractical_linearForm_of_odd`.

## Formalization Notes

- Section 2, proof of `NoPolynomialRepresentation` (`main.tex` lines 56, 58): the source paper
  chooses `m ≡ n [MOD d * ∏ t ∈ T, t]` where `d = gcd {P(1), P(2), ...}` and `T` consists of
  primes `≤ σ(d) + 1` not dividing `d`. When a prime `p ∣ d`, this congruence only controls `m`
  modulo `p ^ (v_p(d))` rather than `p ^ (v_p(d) + 1)` and does not prevent `p ^ (v_p(d) + 1)`
  from dividing `P(m)` (for example, `P = X ^ 2 - X` gives `d = 2`, `d * ∏ t = 6`, and
  `m = 8 ≡ 2 [MOD 6]` yields `P(8) = 56 = 2 * 28` with `2 ∣ 28`). Replacing the modulus by
  `∏ p ∈ d.primeFactors ∪ (σ 1 d + 1).primesLE, p ^ (d.factorization p + 1)` ensures that
  `p ^ (d.factorization p + 1) ∤ P(m)` for every prime `p ≤ σ 1 d + 1`, yielding `P(m) = d * q`
  with `1 < q` and every prime factor of `q` strictly greater than `1 + σ 1 d`.
-/

public section

namespace Papers.arxiv_2212_03673

open Finset
open scoped Polynomial ArithmeticFunction.sigma

private lemma eventually_eval_gt (P : ℤ[X]) (hdeg : 1 ≤ P.degree) (hlc : 0 < P.leadingCoeff)
    (C : ℤ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, C < P.eval (n : ℤ) := by
  have hP_ne : P ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  have hdeg_eq : P.degree = (P.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hP_ne
  have hnatdeg : 1 ≤ P.natDegree := by
    rw [hdeg_eq] at hdeg
    exact_mod_cast hdeg
  set k : ℕ := P.natDegree
  let B : ℤ := ∑ i ∈ Finset.range k, |P.coeff i|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B.natAbs + C.natAbs + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnz1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
  have hpow_ge1 : (1 : ℤ) ≤ (n : ℤ) ^ (k - 1) := one_le_pow₀ hnz1
  have hsum_lower : -(B * (n : ℤ) ^ (k - 1)) ≤ ∑ i ∈ Finset.range k, P.coeff i * (n : ℤ) ^ i := by
    have hneg_sum : -(B * (n : ℤ) ^ (k - 1)) =
        ∑ i ∈ Finset.range k, -(|P.coeff i| * (n : ℤ) ^ (k - 1)) := by
      dsimp only [B]
      rw [Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hneg_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k - 1 := by
      have hi' := Finset.mem_range.mp hi
      omega
    have hpow_le : (n : ℤ) ^ i ≤ (n : ℤ) ^ (k - 1) := pow_le_pow_right₀ hnz1 hik
    have hpow_nonneg : 0 ≤ (n : ℤ) ^ i := pow_nonneg (by omega) i
    have h1 : -(|P.coeff i| * (n : ℤ) ^ (k - 1)) ≤ -(|P.coeff i| * (n : ℤ) ^ i) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
    have h2 : -(|P.coeff i| * (n : ℤ) ^ i) ≤ P.coeff i * (n : ℤ) ^ i := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le (P.coeff i)) hpow_nonneg
    exact h1.trans h2
  have heval_eq :
      P.eval (n : ℤ) =
        (∑ i ∈ Finset.range k, P.coeff i * (n : ℤ) ^ i) + P.leadingCoeff * (n : ℤ) ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]
  have hpow_k : (n : ℤ) ^ k = (n : ℤ) * (n : ℤ) ^ (k - 1) := by
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hnatdeg
    nth_rw 1 [← hk_eq, pow_succ']
  have hlead_ge : (n : ℤ) ≤ P.leadingCoeff * (n : ℤ) := by
    have hlc1 : (1 : ℤ) ≤ P.leadingCoeff := by omega
    nlinarith
  have hB_le : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
  have hC_le : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
  have hn_cast : (B.natAbs : ℤ) + (C.natAbs : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
  have hdiff_ge : (C.natAbs : ℤ) + 1 ≤ P.leadingCoeff * (n : ℤ) - B := by linarith
  have hdiff_pos : 1 ≤ P.leadingCoeff * (n : ℤ) - B := by omega
  have hmul_ge : (C.natAbs : ℤ) + 1 ≤ (P.leadingCoeff * (n : ℤ) - B) * (n : ℤ) ^ (k - 1) := by
    calc (C.natAbs : ℤ) + 1
        ≤ P.leadingCoeff * (n : ℤ) - B := hdiff_ge
      _ = (P.leadingCoeff * (n : ℤ) - B) * 1 := (mul_one _).symm
      _ ≤ (P.leadingCoeff * (n : ℤ) - B) * (n : ℤ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hpow_ge1 (by omega)
  have heval_ge :
      (P.leadingCoeff * (n : ℤ) - B) * (n : ℤ) ^ (k - 1) ≤ P.eval (n : ℤ) := by
    rw [heval_eq, hpow_k]
    nlinarith
  omega

/-- Every non-constant integer polynomial with positive leading coefficient takes non-practical
positive values at arbitrarily large natural-number inputs. -/
theorem exists_ge_not_isPractical_eval (P : ℤ[X]) (hdeg : 1 ≤ P.degree)
    (hlc : 0 < P.leadingCoeff) (N : ℕ) :
    ∃ n ≥ N, ∃ m : ℕ, 0 < m ∧ P.eval (n : ℤ) = (m : ℤ) ∧ ¬ m.IsPractical := by
  classical
  obtain ⟨N₁, hN₁⟩ := eventually_eval_gt P hdeg hlc 0
  let k₀ : ℕ := max N₁ 1
  have hk₀_ge1 : 1 ≤ k₀ := le_max_right N₁ 1
  have hk₀_pos : 0 < P.eval (k₀ : ℤ) := hN₁ k₀ (le_max_left N₁ 1)
  let A : ℕ := (P.eval (k₀ : ℤ)).natAbs
  have hA_eq : (A : ℤ) = P.eval (k₀ : ℤ) := Int.natAbs_of_nonneg hk₀_pos.le
  have hA_pos : 0 < A := by omega
  let D : Finset ℕ := A.divisors.filter (fun m ↦ ∀ n : ℕ, 1 ≤ n → (m : ℤ) ∣ P.eval (n : ℤ))
  let d : ℕ := D.lcm id
  have hd_dvd_A : d ∣ A := by
    refine Finset.lcm_dvd fun m hm ↦ ?_
    have hm_dvd : (m : ℤ) ∣ P.eval (k₀ : ℤ) := (Finset.mem_filter.mp hm).2 k₀ hk₀_ge1
    rw [← hA_eq] at hm_dvd
    exact Int.ofNat_dvd.mp hm_dvd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_A hA_pos
  have hd_dvd_eval : ∀ n : ℕ, 1 ≤ n → (d : ℤ) ∣ P.eval (n : ℤ) := by
    intro n hn
    rw [Int.natCast_dvd]
    refine Finset.lcm_dvd fun m hm ↦ ?_
    exact Int.natCast_dvd.mp ((Finset.mem_filter.mp hm).2 n hn)
  have hd_max : ∀ m : ℕ, (∀ n : ℕ, 1 ≤ n → (m : ℤ) ∣ P.eval (n : ℤ)) → m ∣ d := by
    intro m hm
    have hm_dvd_A : m ∣ A := Int.ofNat_dvd.mp (hA_eq ▸ hm k₀ hk₀_ge1)
    have hm_mem_D : m ∈ D :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd_A, hA_pos.ne'⟩, hm⟩
    exact Finset.dvd_lcm hm_mem_D
  let S : Finset ℕ := d.primeFactors ∪ (σ 1 d + 1).primesLE
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primesLE hp
  let e : ℕ → ℕ := fun p ↦ d.factorization p + 1
  have h_ex : ∀ p : ℕ, ∃ r : ℕ, p ∈ S → ¬ ((p ^ e p : ℕ) : ℤ) ∣ P.eval (r : ℤ) := by
    intro p
    by_cases hpS : p ∈ S
    · have hp : p.Prime := hS_prime p hpS
      by_contra h_all
      push Not at h_all
      have hpow_dvd_d : p ^ e p ∣ d := hd_max (p ^ e p) fun n _ ↦ (h_all n).2
      have hle_fac : e p ≤ d.factorization p := by
        have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hd_pos.ne').mpr
          hpow_dvd_d p
        simpa [hp.factorization_pow] using hfac
      dsimp only [e] at hle_fac
      omega
    · exact ⟨0, fun hp ↦ absurd hp hpS⟩
  choose r hr using h_ex
  obtain ⟨x₀, hx₀⟩ := exists_modEq_finset_prime_pow S hS_prime e r
  let M : ℕ := ∏ p ∈ S, p ^ e p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ pow_pos (hS_prime p hp).pos (e p)
  obtain ⟨N₂, hN₂⟩ := eventually_eval_gt P hdeg hlc (d : ℤ)
  let t : ℕ := max N₂ (max 1 N)
  let x : ℕ := x₀ + t * M
  have hx_ge_t : t ≤ x := le_trans (Nat.le_mul_of_pos_right t hM_pos) (Nat.le_add_left _ x₀)
  have hx_ge_N₂ : N₂ ≤ x := le_trans (le_max_left N₂ (max 1 N)) hx_ge_t
  have hx_ge1 : 1 ≤ x := le_trans (le_trans (le_max_left 1 N) (le_max_right N₂ _)) hx_ge_t
  have hx_ge_N : N ≤ x := le_trans (le_trans (le_max_right 1 N) (le_max_right N₂ _)) hx_ge_t
  have heval_gt_d : (d : ℤ) < P.eval (x : ℤ) := hN₂ x hx_ge_N₂
  have heval_pos : 0 < P.eval (x : ℤ) := lt_of_le_of_lt (Int.natCast_nonneg d) heval_gt_d
  let m : ℕ := (P.eval (x : ℤ)).natAbs
  have hm_eq : (m : ℤ) = P.eval (x : ℤ) := Int.natAbs_of_nonneg heval_pos.le
  have hm_pos : 0 < m := by omega
  have hd_lt_m : d < m := by omega
  have hd_dvd_m : d ∣ m := Int.ofNat_dvd.mp (hm_eq ▸ hd_dvd_eval x hx_ge1)
  let q : ℕ := m / d
  have hmq : d * q = m := Nat.mul_div_cancel' hd_dvd_m
  have hq_gt1 : 1 < q := by
    by_contra hq_le
    have hmq_le : m ≤ d := by
      calc m = d * q := hmq.symm
        _ ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
        _ = d := mul_one d
    omega
  have hq_gt : ∀ p ∈ q.primeFactors, 1 + σ 1 d < p := by
    intro p hpq
    by_contra hle
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpq
    have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    have hp_mem_S : p ∈ S :=
      Finset.mem_union.mpr (Or.inr (Nat.mem_primesLE.mpr ⟨by omega, hp_prime⟩))
    have hpow_dvd_M : p ^ e p ∣ M := Finset.dvd_prod_of_mem (fun s ↦ s ^ e s) hp_mem_S
    have hx_mod_x₀ : x ≡ x₀ [MOD p ^ e p] := by
      have hx_mod_M : x ≡ x₀ [MOD M] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact hx_mod_M.of_dvd hpow_dvd_M
    have hx_mod_r : x ≡ r p [MOD p ^ e p] := hx_mod_x₀.trans (hx₀ p hp_mem_S)
    have hsub_dvd : ((p ^ e p : ℕ) : ℤ) ∣ (x : ℤ) - (r p : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hx_mod_r.symm)
    have heval_sub_dvd : ((p ^ e p : ℕ) : ℤ) ∣ P.eval (x : ℤ) - P.eval (r p : ℤ) :=
      hsub_dvd.trans (Polynomial.sub_dvd_eval_sub (x : ℤ) (r p : ℤ) P)
    have hp_pow_dvd_m : p ^ e p ∣ m := by
      have hfac_dvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
      rw [← hmq, show e p = d.factorization p + 1 from rfl, pow_succ]
      exact Nat.mul_dvd_mul hfac_dvd hp_dvd_q
    have hp_pow_dvd_eval_x : ((p ^ e p : ℕ) : ℤ) ∣ P.eval (x : ℤ) := by
      rw [← hm_eq]
      exact Int.ofNat_dvd.mpr hp_pow_dvd_m
    have hp_pow_dvd_eval_r : ((p ^ e p : ℕ) : ℤ) ∣ P.eval (r p : ℤ) := by
      have h := dvd_sub hp_pow_dvd_eval_x heval_sub_dvd
      simpa using h
    exact hr p hp_mem_S hp_pow_dvd_eval_r
  have hnot_prac : ¬ m.IsPractical := by
    rw [← hmq]
    exact not_isPractical_mul_of_primeFactors_gt hd_pos hq_gt1 hq_gt
  exact ⟨x, hx_ge_N, m, hm_pos, hm_eq.symm, hnot_prac⟩

/-- Every non-constant integer polynomial with positive leading coefficient takes a positive
non-practical value at some natural number. -/
theorem exists_not_isPractical_eval (P : ℤ[X]) (hdeg : 1 ≤ P.degree)
    (hlc : 0 < P.leadingCoeff) :
    ∃ n m : ℕ, 0 < m ∧ P.eval (n : ℤ) = (m : ℤ) ∧ ¬ m.IsPractical := by
  obtain ⟨n, _, m, hm, heval, hnp⟩ := exists_ge_not_isPractical_eval P hdeg hlc 0
  exact ⟨n, m, hm, heval, hnp⟩

private lemma not_isPractical_linearForm_of_pos {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) :
    ∀ n : ℕ, 1 ≤ n → ¬ (a * n + b).IsPractical := by
  have hd_prac : d.IsPractical := hd.1.1
  have hd_pos : 0 < d := hd_prac.pos
  have hd_a : d ∣ a := hd.1.2.trans (Nat.gcd_dvd_left a b)
  have hd_b : d ∣ b := hd.1.2.trans (Nat.gcd_dvd_right a b)
  set a₁ : ℕ := a / d
  set b₁ : ℕ := b / d
  have ha_eq : d * a₁ = a := Nat.mul_div_cancel' hd_a
  have hb_eq : d * b₁ = b := Nat.mul_div_cancel' hd_b
  have ha₁_pos : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd ha hd_a) hd_pos
  have hb₁_pos : 0 < b₁ := Nat.div_pos (Nat.le_of_dvd hb hd_b) hd_pos
  have hp_ndvd_b₁ : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → ¬ p ∣ b₁ := by
    intro p hp hle hp_dvd_b₁
    have hdp_prac : (d * p).IsPractical :=
      hd_prac.mul_of_le_one_add_sigma hp.pos (by omega)
    have hp_dvd_a₁ : p ∣ a₁ := hdiv p hp hle
    have hdp_dvd_a : d * p ∣ a := ha_eq ▸ Nat.mul_dvd_mul_left d hp_dvd_a₁
    have hdp_dvd_b : d * p ∣ b := hb_eq ▸ Nat.mul_dvd_mul_left d hp_dvd_b₁
    have hdp_le : d * p ≤ d := hd.2 ⟨hdp_prac, Nat.dvd_gcd hdp_dvd_a hdp_dvd_b⟩
    have h2p : 2 ≤ p := hp.two_le
    nlinarith
  intro n hn
  set q : ℕ := a₁ * n + b₁
  have hlin_eq : a * n + b = d * q := by
    dsimp only [q]
    rw [← ha_eq, ← hb_eq]
    ring
  have hq_gt1 : 1 < q := by
    dsimp only [q]
    nlinarith
  have hgt : ∀ p ∈ q.primeFactors, 1 + σ 1 d < p := by
    intro p hpq
    by_contra hle
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpq
    have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    have hp_dvd_a₁n : p ∣ a₁ * n := dvd_mul_of_dvd_left (hdiv p hp_prime (by omega)) n
    have hp_dvd_b₁ : p ∣ b₁ := (Nat.dvd_add_right hp_dvd_a₁n).mp hp_dvd_q
    exact hp_ndvd_b₁ p hp_prime (by omega) hp_dvd_b₁
  rw [hlin_eq]
  exact not_isPractical_mul_of_primeFactors_gt hd_pos hq_gt1 hgt

/-- If `d` is the greatest practical divisor of `Nat.gcd a b` and some prime `p ≤ σ 1 d + 1`
does not divide `a / d`, then there are infinitely many practical numbers of the form
`a * n + b`. -/
theorem infinite_isPractical_linearForm_of_exists_prime_not_dvd {a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d)
    (hp : ∃ p : ℕ, p.Prime ∧ p ≤ σ 1 d + 1 ∧ ¬ p ∣ (a / d)) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b}.Infinite := by
  have hd_prac : d.IsPractical := hd.1.1
  have hd_pos : 0 < d := hd_prac.pos
  have hd_a : d ∣ a := hd.1.2.trans (Nat.gcd_dvd_left a b)
  have hd_b : d ∣ b := hd.1.2.trans (Nat.gcd_dvd_right a b)
  set a₁ : ℕ := a / d
  set b₁ : ℕ := b / d
  have ha_eq : d * a₁ = a := Nat.mul_div_cancel' hd_a
  have hb_eq : d * b₁ = b := Nat.mul_div_cancel' hd_b
  have ha₁_pos : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd ha hd_a) hd_pos
  have hb₁_pos : 0 < b₁ := Nat.div_pos (Nat.le_of_dvd hb hd_b) hd_pos
  rcases hp with ⟨p, hp_prime, hp_le, hp_ndvd⟩
  have hcop_p : Nat.Coprime a₁ p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd).symm
  refine Set.infinite_of_forall_exists_gt fun A ↦ ?_
  let k : ℕ := max (A + 1) (max b₁ a₁)
  have hpk_ge_A1 : A + 1 ≤ p ^ k :=
    le_trans (le_max_left (A + 1) _)
      (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp_prime.two_le k))
  have hpk_ge_b₁ : b₁ ≤ p ^ k :=
    le_trans (le_trans (le_max_left b₁ a₁) (le_max_right (A + 1) _))
      (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp_prime.two_le k))
  have hpk_ge_a₁ : a₁ ≤ p ^ k :=
    le_trans (le_trans (le_max_right b₁ a₁) (le_max_right (A + 1) _))
      (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp_prime.two_le k))
  have hpk_pos : 0 < p ^ k := pow_pos hp_prime.pos k
  have hdpk_prac : (d * p ^ k).IsPractical :=
    isPractical_mul_prime_pow hd_prac hp_prime (by omega) k
  have hdpk_le_σ : d * p ^ k ≤ σ 1 (d * p ^ k) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors_self (d * p ^ k) hdpk_prac.ne_zero)
  have ha₁_le_σ : a₁ + 1 ≤ 1 + σ 1 (d * p ^ k) := by
    have hpk_le_dpk : p ^ k ≤ d * p ^ k := Nat.le_mul_of_pos_left (p ^ k) hd_pos
    omega
  let r : ℕ := p ^ k - b₁ % p ^ k
  have hcop_pk : Nat.Coprime a₁ (p ^ k) := hcop_p.pow_right k
  obtain ⟨m, hm_lt, hm_mod⟩ := Nat.exists_mul_mod_eq_of_coprime r hcop_pk hpk_pos.ne'
  let n : ℕ := if m = 0 then p ^ k else m
  have hn_pos : 1 ≤ n := by
    dsimp only [n]
    split_ifs with hm0
    · exact hpk_pos
    · omega
  have hn_le : n ≤ p ^ k := by
    dsimp only [n]
    split_ifs
    · exact le_rfl
    · exact hm_lt.le
  have hpk_dvd : p ^ k ∣ a₁ * n + b₁ := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have h_mod_m : (a₁ * m + b₁) % p ^ k = 0 := by
      have hbmod : b₁ % p ^ k < p ^ k := Nat.mod_lt b₁ hpk_pos
      have hr_eq : r + b₁ % p ^ k = p ^ k := Nat.sub_add_cancel hbmod.le
      rw [Nat.add_mod, hm_mod, Nat.mod_add_mod, hr_eq, Nat.mod_self]
    dsimp only [n]
    split_ifs with hm0
    · rw [hm0, mul_zero, zero_add] at h_mod_m
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
      exact h_mod_m
    · exact h_mod_m
  let q : ℕ := (a₁ * n + b₁) / p ^ k
  have hq_mul : p ^ k * q = a₁ * n + b₁ := Nat.mul_div_cancel' hpk_dvd
  have hsum_pos : 0 < a₁ * n + b₁ :=
    Nat.add_lt_add (Nat.mul_pos ha₁_pos hn_pos) hb₁_pos
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hsum_pos hpk_dvd) hpk_pos
  have hq_le : q ≤ a₁ + 1 := by
    have hle_prod : p ^ k * q ≤ p ^ k * (a₁ + 1) := by
      rw [hq_mul]
      calc a₁ * n + b₁
          ≤ a₁ * p ^ k + p ^ k := Nat.add_le_add (Nat.mul_le_mul_left a₁ hn_le) hpk_ge_b₁
        _ = p ^ k * (a₁ + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hle_prod hpk_pos
  have hprod_prac : (d * p ^ k * q).IsPractical :=
    hdpk_prac.mul_of_le_one_add_sigma hq_pos (hq_le.trans ha₁_le_σ)
  have hval_eq : d * p ^ k * q = a * n + b := by
    calc d * p ^ k * q
        = d * (p ^ k * q) := mul_assoc d (p ^ k) q
      _ = d * (a₁ * n + b₁) := by rw [hq_mul]
      _ = d * a₁ * n + d * b₁ := by ring
      _ = a * n + b := by rw [ha_eq, hb_eq]
  have hgt_A : A < a * n + b := by
    have hle_val : p ^ k ≤ d * p ^ k * q :=
      le_trans (Nat.le_mul_of_pos_left (p ^ k) hd_pos) (Nat.le_mul_of_pos_right (d * p ^ k) hq_pos)
    rw [hval_eq] at hle_val
    omega
  exact ⟨a * n + b, ⟨hval_eq ▸ hprod_prac, ⟨n, rfl⟩⟩, hgt_A⟩

/-- If `d` is the greatest practical divisor of `Nat.gcd a b`, every prime `p ≤ σ 1 d + 1`
divides `a / d`, and `b` is practical, then `{b}` is the set of practical numbers of the form
`a * n + b`. -/
theorem setOf_isPractical_linearForm_eq_singleton {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d) (hb_prac : b.IsPractical)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b} = {b} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm_prac, n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact absurd hm_prac (not_isPractical_linearForm_of_pos ha hb hd hdiv n hn)
  · rintro rfl
    exact ⟨hb_prac, 0, by simp⟩

/-- If `d` is the greatest practical divisor of `Nat.gcd a b`, every prime `p ≤ σ 1 d + 1`
divides `a / d`, and `b` is practical, then `b` is the unique practical number of the form
`a * n + b`. -/
theorem existsUnique_isPractical_linearForm_of_isPractical {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d) (hb_prac : b.IsPractical)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) :
    ∃! m : ℕ, m.IsPractical ∧ ∃ n : ℕ, m = a * n + b := by
  have hset := setOf_isPractical_linearForm_eq_singleton ha hb hd hb_prac hdiv
  refine ⟨b, ⟨hb_prac, 0, by simp⟩, fun m hm ↦ ?_⟩
  have hm_mem : m ∈ ({b} : Set ℕ) := hset ▸ hm
  exact Set.mem_singleton_iff.mp hm_mem

/-- If `d` is the greatest practical divisor of `Nat.gcd a b`, every prime `p ≤ σ 1 d + 1`
divides `a / d`, and `b` is not practical, then no number of the form `a * n + b` is practical. -/
theorem not_exists_isPractical_linearForm_of_not_isPractical {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d) (hb_not : ¬ b.IsPractical)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) :
    ¬ ∃ n : ℕ, (a * n + b).IsPractical := by
  rintro ⟨n, hn_prac⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, zero_add] at hn_prac
    exact hb_not hn_prac
  · exact not_isPractical_linearForm_of_pos ha hb hd hdiv n hn hn_prac

/-- If `d` is the greatest practical divisor of `Nat.gcd a b`, every prime `p ≤ σ 1 d + 1`
divides `a / d`, and `b` is not practical, then no practical number has the form `a * n + b`. -/
theorem setOf_isPractical_linearForm_eq_empty {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d) (hb_not : ¬ b.IsPractical)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b} = ∅ := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hm_prac, n, rfl⟩
  exact not_exists_isPractical_linearForm_of_not_isPractical ha hb hd hb_not hdiv ⟨n, hm_prac⟩

/-- Necessary and sufficient condition for `{m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b}` to
be infinite in terms of the greatest practical divisor `d` of `Nat.gcd a b`. -/
theorem infinite_isPractical_linearForm_iff {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b}.Infinite ↔
      ∃ p : ℕ, p.Prime ∧ p ≤ σ 1 d + 1 ∧ ¬ p ∣ (a / d) := by
  constructor
  · intro hinf
    by_contra hno
    push Not at hno
    by_cases hb_prac : b.IsPractical
    · have hset := setOf_isPractical_linearForm_eq_singleton ha hb hd hb_prac hno
      rw [hset] at hinf
      exact Set.not_infinite.mpr (Set.finite_singleton b) hinf
    · have hset := setOf_isPractical_linearForm_eq_empty ha hb hd hb_prac hno
      rw [hset] at hinf
      exact Set.not_infinite.mpr Set.finite_empty hinf
  · exact infinite_isPractical_linearForm_of_exists_prime_not_dvd ha hb hd

/-- Trichotomy for the set of practical numbers of the form `a * n + b` relative to the greatest
practical divisor `d` of `Nat.gcd a b`. -/
theorem isPractical_linearForm_trichotomy {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : IsGreatest {x : ℕ | x.IsPractical ∧ x ∣ Nat.gcd a b} d) :
    ({m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b}.Infinite ∧
      ∃ p : ℕ, p.Prime ∧ p ≤ σ 1 d + 1 ∧ ¬ p ∣ (a / d)) ∨
    ({m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b} = {b} ∧
      b.IsPractical ∧ ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) ∨
    ({m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b} = ∅ ∧
      ¬ b.IsPractical ∧ ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d)) := by
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p ≤ σ 1 d + 1 ∧ ¬ p ∣ (a / d)
  · exact Or.inl ⟨infinite_isPractical_linearForm_of_exists_prime_not_dvd ha hb hd hex, hex⟩
  · have hdiv : ∀ p : ℕ, p.Prime → p ≤ σ 1 d + 1 → p ∣ (a / d) := by
      push Not at hex
      exact hex
    by_cases hb_prac : b.IsPractical
    · exact Or.inr (Or.inl ⟨setOf_isPractical_linearForm_eq_singleton ha hb hd hb_prac hdiv,
        hb_prac, hdiv⟩)
    · exact Or.inr (Or.inr ⟨setOf_isPractical_linearForm_eq_empty ha hb hd hb_prac hdiv,
        hb_prac, hdiv⟩)

/-- For every odd positive integer `a` and every positive integer `b`, there are infinitely many
practical numbers of the form `a * n + b`. -/
theorem infinite_isPractical_linearForm_of_odd {a b : ℕ} (ha : 0 < a) (ha_odd : Odd a)
    (hb : 0 < b) : {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n + b}.Infinite := by
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨d, hd⟩ := exists_isGreatest_isPractical_dvd hgcd_pos
  have hd_pos : 0 < d := hd.1.1.pos
  have hd_a : d ∣ a := hd.1.2.trans (Nat.gcd_dvd_left a b)
  have hσ_pos : 1 ≤ σ 1 d := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.one_mem_divisors.mpr hd_pos.ne')
  have h2_le : 2 ≤ σ 1 d + 1 := by omega
  have h2_ndvd : ¬ 2 ∣ (a / d) := by
    intro h2
    have h2_a : 2 ∣ a := dvd_trans h2 ⟨d, (Nat.div_mul_cancel hd_a).symm⟩
    exact (Nat.not_even_iff_odd.mpr ha_odd) (even_iff_two_dvd.mpr h2_a)
  exact infinite_isPractical_linearForm_of_exists_prime_not_dvd ha hb hd
    ⟨2, Nat.prime_two, h2_le, h2_ndvd⟩

end Papers.arxiv_2212_03673
