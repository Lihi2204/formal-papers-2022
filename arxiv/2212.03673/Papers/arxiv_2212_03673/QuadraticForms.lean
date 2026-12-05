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
public import Papers.arxiv_2212_03673.QuadraticModExp

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
public import Papers.arxiv_2212_03673.Basic

/-!
# Practical Numbers Represented by Quadratic Polynomials (`arXiv:2212.03673`)

Formalization of Theorem 2.5, Lemma 2.6, and Corollary 2.7 of Subsection 2.2 (*Practical numbers
of the form $an^2+bn+c$*) of Sai Teja Somu, Ting Hon Stanford Li, and Andrzej Kukla,
*On some results on Practical Numbers* (`main.tex`,
`arXiv:2212.03673`), using the modular exponent $m_q(p)$, Lemma 2.4, Hensel existence, and
obstruction number from `Papers.arxiv_2212_03673.QuadraticModExp`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `Papers.arxiv_2212_03673.infinite_isPractical_eval_quad_iff` and
  `Papers.arxiv_2212_03673.infinite_isPractical_eval_quad_iff_obstruction`: Stewart-type
  characterization of quadratic polynomials representing infinitely many practical numbers
  (Theorem 2.5).
- `Papers.arxiv_2212_03673.exists_two_pow_dvd_quad` and
  `Papers.arxiv_2212_03673.infinite_isPractical_quad_of_odd_odd_even`: $2$-adic lifting and
  infinitely many practical representations for $a n^2 + b n + c$ with $2 \nmid a b$ and $2 \mid c$
  (Lemma 2.6 and Corollary 2.7).

## Source correspondence

- `main.tex` Subsection 2.2 (`main.tex` lines 93–135):
  - Theorem 2.5 (`main.tex` lines 103–105):
    `Papers.arxiv_2212_03673.infinite_isPractical_eval_quad_iff`,
    `Papers.arxiv_2212_03673.infinite_isPractical_eval_quad_iff_obstruction`.
  - Lemma 2.6 (`main.tex` lines 118–120):
    `Papers.arxiv_2212_03673.exists_two_pow_dvd_quad`.
  - Corollary 2.7 (`main.tex` lines 126–128):
    `Papers.arxiv_2212_03673.infinite_isPractical_quad_of_odd_odd_even`.

## Formalization Notes

In `main.tex` (`arXiv:2212.03673`), the statements of Theorem 2.5,
Lemma 2.6, and Corollary 2.7 are formalized faithfully, while two proof steps in Theorem 2.5 are
repaired in the formalization:
- `main.tex` line 110 reverses the inequality between $\sigma(p_1^{a_1}\cdots p_{i-1}^{a_{i-1}})$
  and $\sigma(p_1^{m_q(p_1)}\cdots p_{i-1}^{m_q(p_{i-1})})$; since $a_j \le m_q(p_j)$, the former
  divides and is $\le$ the latter, which suffices to deduce non-practicality of $q(n)$.
- `main.tex` lines 113–115 use $a+b+c$ as a positive upper bound for $q(n)/n^2$ and compare $q(n)$
  against $D$ without guarding against negative $b, c$ or $n$ small; replacing $a+b+c$ by
  $4(|a|+|b|+|c|)+1$ and choosing $n \in [D, 2D)$ above a positivity/growth threshold $N_0$
  repairs the bound.
-/

public section

namespace Papers.arxiv_2212_03673

open Polynomial Finset Filter
open scoped ArithmeticFunction.sigma

/-! ### Private Algebraic Helpers -/

private lemma le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn)

private lemma sigma_one_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    σ 1 a ≤ σ 1 b := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
  exact sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hb hab)

private lemma sigma_one_prod_primes :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → σ 1 (∏ p ∈ s, p) = ∏ p ∈ s, (p + 1) := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr fun h ↦ ha (h.symm ▸ hp)
    have hσa : σ 1 a = a + 1 := by
      rw [ArithmeticFunction.sigma_one_apply, ha_prime.divisors, sum_pair ha_prime.ne_one.symm,
        add_comm]
    rw [prod_insert ha, prod_insert ha,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hσa, ih hs_prime]

private lemma natDegree_eq_two_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q.natDegree = 2 := natDegree_eq_of_degree_eq_some hq

private lemma eq_quadratic_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have hnat : q.natDegree = 2 := natDegree_eq_two_of_degree_eq_two hq
  ext n
  rcases lt_trichotomy n 2 with hn2 | rfl | hn2
  · interval_cases n <;> simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] <;>
      norm_num
  · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have hne0 : n ≠ 0 := by omega
    have hne1 : n ≠ 1 := by omega
    have hne2 : n ≠ 2 := by omega
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, hne0, hne1, hne2,
      ↓reduceIte, add_zero]

private lemma eval_quadratic_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) (x : ℤ) :
    q.eval x = q.coeff 2 * x ^ 2 + q.coeff 1 * x + q.coeff 0 := by
  conv_lhs => rw [eq_quadratic_of_degree_eq_two hq]
  simp

private lemma eval_map_zmod_natCast_eq_zero_iff (q : ℤ[X]) (m n : ℕ) :
    (q.map (Int.castRingHom (ZMod m))).eval (n : ZMod m) = 0 ↔ (m : ℤ) ∣ q.eval (n : ℤ) := by
  rw [eval_map, show (n : ZMod m) = Int.castRingHom (ZMod m) (n : ℤ) from by simp,
    eval₂_at_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ### Characterization of Quadratic Polynomials with Infinitely Many Practical Values -/

private lemma prime_nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma factorization_prod_prime_pow_of_lt {r : ℕ} (e : ℕ → ℕ) {t : ℕ}
    (ht : t.Prime) (ht_lt : t < Nat.nth Nat.Prime r) :
    (∏ i ∈ Finset.range r, (Nat.nth Nat.Prime i) ^ e i).factorization t =
      e (Nat.count Nat.Prime t) := by
  have hnz : ∀ i ∈ Finset.range r, (Nat.nth Nat.Prime i) ^ e i ≠ 0 := fun i _ ↦
    pow_ne_zero _ (prime_nth_prime i).ne_zero
  rw [Nat.factorization_prod hnz, Finset.sum_apply']
  have hcount_lt : Nat.count Nat.Prime t < r := by
    rw [← strictMono_nth_prime.lt_iff_lt, Nat.nth_count ht]
    exact ht_lt
  have hterm :
      ∑ i ∈ Finset.range r, ((Nat.nth Nat.Prime i) ^ e i).factorization t =
        ∑ i ∈ Finset.range r, if i = Nat.count Nat.Prime t then e i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(prime_nth_prime i).factorization_pow, Finsupp.single_apply]
    by_cases hi : i = Nat.count Nat.Prime t
    · subst hi; rw [Nat.nth_count ht]; simp
    · have hne : Nat.nth Nat.Prime i ≠ t := fun h ↦
        hi (by rw [← strictMono_nth_prime.injective.eq_iff, Nat.nth_count ht]; exact h)
      simp [hi, hne]
  rw [hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hcount_lt]

private lemma factorization_prod_prime_pow_of_ge {r : ℕ} (e : ℕ → ℕ) {t : ℕ}
    (ht_ge : Nat.nth Nat.Prime r ≤ t) :
    (∏ i ∈ Finset.range r, (Nat.nth Nat.Prime i) ^ e i).factorization t = 0 := by
  have hnz : ∀ i ∈ Finset.range r, (Nat.nth Nat.Prime i) ^ e i ≠ 0 := fun i _ ↦
    pow_ne_zero _ (prime_nth_prime i).ne_zero
  rw [Nat.factorization_prod hnz, Finset.sum_apply']
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [(prime_nth_prime i).factorization_pow, Finsupp.single_apply]
  have hi_lt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime r :=
    strictMono_nth_prime (Finset.mem_range.mp hi)
  have hne : Nat.nth Nat.Prime i ≠ t := ne_of_lt (lt_of_lt_of_le hi_lt ht_ge)
  simp [hne]

private lemma quad_eval_pos_and_le {q : ℤ[X]} (hq : q.degree = 2) (hlc : 0 < q.leadingCoeff) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < q.eval (n : ℤ) ∧ (n : ℤ) ≤ q.eval (n : ℤ) := by
  have hnat : q.natDegree = 2 := natDegree_eq_two_of_degree_eq_two hq
  have ha_pos : 1 ≤ q.coeff 2 := by
    have : q.coeff 2 = q.leadingCoeff := by rw [← hnat]; rfl
    omega
  refine ⟨(q.coeff 1).natAbs + (q.coeff 0).natAbs + 2, fun n hn ↦ ?_⟩
  have hev := eval_quadratic_of_degree_eq_two hq (n : ℤ)
  have hb_le : -((q.coeff 1).natAbs : ℤ) ≤ q.coeff 1 := by
    simpa only [Int.natCast_natAbs] using neg_abs_le (q.coeff 1)
  have hc_le : -((q.coeff 0).natAbs : ℤ) ≤ q.coeff 0 := by
    simpa only [Int.natCast_natAbs] using neg_abs_le (q.coeff 0)
  have hn_int : ((q.coeff 1).natAbs : ℤ) + ((q.coeff 0).natAbs : ℤ) + 2 ≤ (n : ℤ) := by
    exact_mod_cast hn
  have h1 : (n : ℤ) ≤ q.coeff 2 * (n : ℤ) ^ 2 + q.coeff 1 * (n : ℤ) + q.coeff 0 := by nlinarith
  have hn_pos : (0 : ℤ) < (n : ℤ) := by linarith
  rw [hev]
  exact ⟨lt_of_lt_of_le hn_pos h1, h1⟩

private lemma not_infinite_isPractical_eval_quad_of_not_isPractical (q : ℤ[X]) {r : ℕ}
    (hr : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} r)
    (hnotM : ¬ ((∏ i ∈ Finset.range r,
      (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
        Nat.nth Nat.Prime r).IsPractical) :
    ¬ {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, q.eval (n : ℤ) = (m : ℤ)}.Infinite := by
  intro hinf
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let e : ℕ → ℕ := fun i ↦ quadModExp q (p i)
  let B_prod : ℕ := ∏ i ∈ Finset.range r, (p i) ^ e i
  let M : ℕ := B_prod * p r
  have hp_prime : ∀ i, (p i).Prime := prime_nth_prime
  have hp_mono : StrictMono p := strictMono_nth_prime
  have hne_top_lt : ∀ i < r, quadModMaxExp q (p i) ≠ ⊤ := fun i hi heq ↦
    not_lt_of_ge (hr.2 heq) hi
  have hB_pos : 0 < B_prod := Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos (e i)
  have hM_pos : 0 < M := mul_pos hB_pos (hp_prime r).pos
  change ¬ M.IsPractical at hnotM
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hM2 : M = 2 := by simp [M, B_prod, p, Nat.nth_prime_zero_eq_two]
    rw [hM2] at hnotM
    exact hnotM PaperLib.Nat.isPractical_two
  · by_cases he0 : e 0 = 0
    · have h2_eq : p 0 = 2 := Nat.nth_prime_zero_eq_two
      have hne_top_0 : quadModMaxExp q 2 ≠ ⊤ := by
        simpa [p, h2_eq] using hne_top_lt 0 hr_pos
      have hzero : quadModMaxExp q 2 = 0 := by
        rw [← coe_quadModExp_of_ne_top hne_top_0]
        have he0' : quadModExp q 2 = 0 := by simpa [e, p, h2_eq] using he0
        rw [he0', Nat.cast_zero]
      have hndvd2 : ∀ n : ℕ, ¬ (2 : ℤ) ∣ q.eval (n : ℤ) :=
        (quadModMaxExp_eq_zero_iff q 2).mp hzero
      have hsub : {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, q.eval (n : ℤ) = (m : ℤ)} ⊆ {0, 1} := by
        rintro m ⟨hm_prac, n, hn⟩
        by_contra hm_gt
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm_gt
        have hm1 : 1 < m := by omega
        have h2m : 2 ∣ m := hm_prac.two_dvd_of_one_lt hm1
        exact hndvd2 n (hn ▸ Int.ofNat_dvd.mpr h2m)
      exact hinf ((Set.Finite.insert 0 (Set.finite_singleton 1)).subset hsub)
    · have h2_dvd_M : 2 ∣ M := by
        have h0_mem : 0 ∈ Finset.range r := Finset.mem_range.mpr hr_pos
        have h2_pow : 2 ^ e 0 ∣ B_prod := by
          rw [← Nat.nth_prime_zero_eq_two]
          exact Finset.dvd_prod_of_mem (fun i ↦ (p i) ^ e i) h0_mem
        have h2_dvd_pow : 2 ∣ 2 ^ e 0 := dvd_pow_self 2 he0
        exact dvd_mul_of_dvd_left (dvd_trans h2_dvd_pow h2_pow) (p r)
      have hM2 : 2 ≤ M := Nat.le_of_dvd hM_pos h2_dvd_M
      have hst : ¬ PaperLib.Nat.IsStewartPractical M := by
        rwa [← PaperLib.Nat.isPractical_iff_stewart hM2]
      rw [PaperLib.Nat.isStewartPractical_iff] at hst
      push Not at hst
      obtain ⟨q_star, hq_mem, h2q, hq_gt⟩ := hst hM2 h2_dvd_M
      have hq_prime : q_star.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd : q_star ∣ M := Nat.dvd_of_mem_primeFactors hq_mem
      let i_star : ℕ := Nat.count Nat.Prime q_star
      have hi_star_eq : p i_star = q_star := Nat.nth_count hq_prime
      have hi_star_le : i_star ≤ r := by
        rcases hq_prime.dvd_mul.mp hq_dvd with hB | hpr
        · rcases (hq_prime.prime.dvd_finsetProd_iff (fun i ↦ (p i) ^ e i)).mp hB with
            ⟨i, hi_mem, hi_dvd⟩
          have hi_eq : q_star = p i :=
            (Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime i)).mp (hq_prime.dvd_of_dvd_pow hi_dvd)
          have hi_idx : i_star = i := hp_mono.injective (hi_star_eq.trans hi_eq)
          exact (hi_idx ▸ Finset.mem_range.mp hi_mem).le
        · have hr_eq : q_star = p r :=
            (Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime r)).mp hpr
          have hi_idx : i_star = r := hp_mono.injective (hi_star_eq.trans hr_eq)
          exact hi_idx.le
      let D_star : ℕ := ∏ j ∈ Finset.range i_star, (p j) ^ e j
      have hD_star_pos : 0 < D_star :=
        Finset.prod_pos fun j _ ↦ pow_pos (hp_prime j).pos (e j)
      have hprefix_eq : PaperLib.Nat.prefixPrimeProd M q_star = D_star := by
        refine Nat.eq_of_factorization_eq (PaperLib.Nat.prefixPrimeProd_ne_zero hM_pos.ne')
          hD_star_pos.ne' fun t ↦ ?_
        rw [PaperLib.Nat.factorization_prefixPrimeProd]
        by_cases ht_lt : t < q_star
        · simp only [ht_lt, ↓reduceIte]
          by_cases ht_prime : t.Prime
          · have ht_lt_pi : t < p i_star := by rwa [hi_star_eq]
            have ht_lt_pr : t < p r := lt_of_lt_of_le ht_lt_pi (hp_mono.monotone hi_star_le)
            have hpr_fac : (p r).factorization t = 0 := by
              rw [(hp_prime r).factorization, Finsupp.single_eq_of_ne (ne_of_lt ht_lt_pr)]
            rw [Nat.factorization_mul hB_pos.ne' (hp_prime r).ne_zero, Finsupp.coe_add,
              Pi.add_apply, hpr_fac, add_zero,
              factorization_prod_prime_pow_of_lt e ht_prime ht_lt_pr,
              factorization_prod_prime_pow_of_lt e ht_prime ht_lt_pi]
          · simp [Nat.factorization_eq_zero_of_not_prime _ ht_prime]
        · simp only [ht_lt, ↓reduceIte]
          symm
          have hpi_le_t : p i_star ≤ t := by rw [hi_star_eq]; exact le_of_not_gt ht_lt
          exact factorization_prod_prime_pow_of_ge e hpi_le_t
      rw [hprefix_eq] at hq_gt
      obtain ⟨m, ⟨hm_prac, n, hn⟩, hm_gt⟩ := hinf.exists_gt D_star
      let d : ℕ := PaperLib.Nat.prefixPrimeProd m q_star
      have hd_pos : 0 < d := PaperLib.Nat.prefixPrimeProd_pos hm_prac.ne_zero
      have hd_dvd_m : d ∣ m := PaperLib.Nat.prefixPrimeProd_dvd hm_prac.ne_zero
      have hd_dvd_D : d ∣ D_star := by
        refine (Nat.factorization_le_iff_dvd hd_pos.ne' hD_star_pos.ne').mp fun t ↦ ?_
        rw [PaperLib.Nat.factorization_prefixPrimeProd]
        by_cases ht_lt : t < q_star
        · simp only [ht_lt, ↓reduceIte]
          by_cases ht_prime : t.Prime
          · have ht_lt_pi : t < p i_star := by rwa [hi_star_eq]
            rw [factorization_prod_prime_pow_of_lt e ht_prime ht_lt_pi]
            let j : ℕ := Nat.count Nat.Prime t
            have hj_eq : p j = t := Nat.nth_count ht_prime
            have hj_lt_i : j < i_star := by
              rw [← hp_mono.lt_iff_lt, hj_eq]
              exact ht_lt_pi
            have hj_lt_r : j < r := lt_of_lt_of_le hj_lt_i hi_star_le
            have hpow_dvd_m : t ^ (m.factorization t) ∣ m := Nat.ordProj_dvd m t
            have hpow_dvd_eval : (p j : ℤ) ^ (m.factorization t) ∣ q.eval (n : ℤ) := by
              rw [hn, hj_eq]
              exact Int.ofNat_dvd.mpr hpow_dvd_m
            exact le_quadModExp_of_pow_dvd (hne_top_lt j hj_lt_r) hpow_dvd_eval
          · simp [Nat.factorization_eq_zero_of_not_prime _ ht_prime]
        · simp [ht_lt]
      have hd_le_D : d ≤ D_star := Nat.le_of_dvd hD_star_pos hd_dvd_D
      have hq_rem_gt : 1 < m / d := by
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        by_contra hle
        have hle' : m / d ≤ 1 := le_of_not_gt hle
        have hm_le : m ≤ d := by
          calc m = d * (m / d) := hmul.symm
            _ ≤ d * 1 := Nat.mul_le_mul_left d hle'
            _ = d := mul_one d
        omega
      have hσ_le : σ 1 d ≤ σ 1 D_star := sigma_one_le_of_dvd hD_star_pos.ne' hd_dvd_D
      have hprime_gt : ∀ t ∈ (m / d).primeFactors, 1 + σ 1 d < t := by
        intro t ht
        have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht
        have ht_dvd_rem : t ∣ m / d := Nat.dvd_of_mem_primeFactors ht
        have hfac_rem_pos : 0 < (m / d).factorization t :=
          ht_prime.factorization_pos_of_dvd (by omega) ht_dvd_rem
        have hq_le_t : q_star ≤ t := by
          by_contra ht_lt
          rw [not_le] at ht_lt
          have hfac_d : d.factorization t = m.factorization t := by
            simp [d, PaperLib.Nat.factorization_prefixPrimeProd, ht_lt]
          have hfac_m : m.factorization t = d.factorization t + (m / d).factorization t := by
            conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd_m]
            rw [Nat.factorization_mul hd_pos.ne' (by omega), Finsupp.coe_add, Pi.add_apply]
          omega
        omega
      have hnot_prac := not_isPractical_mul_of_primeFactors_gt hd_pos hq_rem_gt hprime_gt
      rw [Nat.mul_div_cancel' hd_dvd_m] at hnot_prac
      exact hnot_prac hm_prac

private lemma exists_crt_quad_multiple (q : ℤ[X]) (r : ℕ)
    (hr_top : quadModMaxExp q (Nat.nth Nat.Prime r) = ⊤)
    {T : Finset ℕ} (hT_prime : ∀ t ∈ T, t.Prime)
    (hT_gt : ∀ t ∈ T, Nat.nth Nat.Prime r < t)
    (hT_dvd : ∀ t ∈ T, ∃ n : ℕ, (t : ℤ) ∣ q.eval (n : ℤ)) (k : ℕ) :
    let D : ℕ :=
      (∏ i ∈ Finset.range r, (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
        (Nat.nth Nat.Prime r) ^ k * ∏ t ∈ T, t
    ∃ n : ℕ, D ≤ n ∧ n < 2 * D ∧ (D : ℤ) ∣ q.eval (n : ℤ) := by
  classical
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let e : ℕ → ℕ := fun i ↦ quadModExp q (p i)
  let B_prod : ℕ := ∏ i ∈ Finset.range r, (p i) ^ e i
  let prodT : ℕ := ∏ t ∈ T, t
  let D : ℕ := B_prod * (p r) ^ k * prodT
  have hp_prime : ∀ i, (p i).Prime := prime_nth_prime
  have hp_mono : StrictMono p := strictMono_nth_prime
  have hB_pos : 0 < B_prod := Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos (e i)
  have hprodT_pos : 0 < prodT := Finset.prod_pos fun t ht ↦ (hT_prime t ht).pos
  have hD_pos : 0 < D := mul_pos (mul_pos hB_pos (pow_pos (hp_prime r).pos k)) hprodT_pos
  let S : Finset ℕ := (Finset.range r).image p ∪ insert (p r) T
  have hS_prime : ∀ u ∈ S, u.Prime := by
    intro u hu
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert] at hu
    rcases hu with ⟨i, _, rfl⟩ | rfl | huT
    · exact hp_prime i
    · exact hp_prime r
    · exact hT_prime u huT
  have hdisj_img : Disjoint ((Finset.range r).image p) (insert (p r) T) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_image, Finset.mem_range] at hu1
    simp only [Finset.mem_insert] at hu2
    rcases hu1 with ⟨i, hi, rfl⟩
    have hlt_pr : p i < p r := hp_mono hi
    rcases hu2 with h_eq | huT
    · omega
    · have hgt_pr : p r < p i := hT_gt (p i) huT
      omega
  have hpr_notMem_T : p r ∉ T := fun h ↦ lt_irrefl (p r) (hT_gt (p r) h)
  let expFn : ℕ → ℕ := fun u ↦ if u = p r then k else if u ∈ T then 1 else quadModExp q u
  have hex_sol : ∀ u ∈ S, ∃ y : ℕ, (u : ℤ) ^ expFn u ∣ q.eval (y : ℤ) := by
    intro u hu
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert] at hu
    rcases hu with ⟨i, hi, rfl⟩ | rfl | huT
    · have hne_pr : p i ≠ p r := (hp_mono hi).ne
      have hnot_T : p i ∉ T := fun h ↦ lt_asymm (hp_mono hi) (hT_gt (p i) h)
      simp only [expFn, hne_pr, ↓reduceIte, hnot_T]
      exact exists_pow_dvd_quadModExp q (p i)
    · simp only [expFn, ↓reduceIte]
      exact (quadModMaxExp_eq_top_iff q (p r)).mp hr_top k
    · have hne_pr : u ≠ p r := (hT_gt u huT).ne'
      simp only [expFn, hne_pr, ↓reduceIte, huT, pow_one]
      exact hT_dvd u huT
  let resFn : ℕ → ℕ := fun u ↦
    if h : ∃ y : ℕ, (u : ℤ) ^ expFn u ∣ q.eval (y : ℤ) then h.choose else 0
  have hres_dvd : ∀ u ∈ S, (u : ℤ) ^ expFn u ∣ q.eval ((resFn u : ℕ) : ℤ) := by
    intro u hu
    have h := hex_sol u hu
    dsimp only [resFn]
    split_ifs
    exact h.choose_spec
  obtain ⟨x, hx⟩ := exists_modEq_finset_prime_pow S hS_prime expFn resFn
  have hD_eq_prod : D = ∏ u ∈ S, u ^ expFn u := by
    rw [Finset.prod_union hdisj_img, Finset.prod_insert hpr_notMem_T,
      Finset.prod_image (fun a _ b _ hab ↦ hp_mono.injective hab)]
    have h1 : ∏ i ∈ Finset.range r, (p i) ^ expFn (p i) = B_prod := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < r := Finset.mem_range.mp hi
      have hne_pr : p i ≠ p r := (hp_mono hi_lt).ne
      have hnot_T : p i ∉ T := fun h ↦ lt_asymm (hp_mono hi_lt) (hT_gt (p i) h)
      simp [expFn, hne_pr, hnot_T, e]
    have h2 : (p r) ^ expFn (p r) = (p r) ^ k := by simp [expFn]
    have h3 : ∏ t ∈ T, t ^ expFn t = prodT := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hne_pr : t ≠ p r := (hT_gt t ht).ne'
      simp [expFn, hne_pr, ht]
    rw [h1, h2, h3]
    dsimp [D]
    ring
  let n : ℕ := x % D + D
  have hmod : x % D < D := Nat.mod_lt x hD_pos
  change ∃ n : ℕ, D ≤ n ∧ n < 2 * D ∧ (D : ℤ) ∣ q.eval (n : ℤ)
  refine ⟨n, Nat.le_add_left D (x % D), by dsimp only [n]; omega, ?_⟩
  have hcop : Set.Pairwise (S : Set ℕ) (Function.onFun IsCoprime fun u ↦ (u : ℤ) ^ expFn u) := by
    intro u hu v hv huv
    have hbase : IsCoprime (u : ℤ) (v : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
      simpa only [Int.natAbs_natCast] using
        (Nat.coprime_primes (hS_prime u hu) (hS_prime v hv)).mpr huv)
    exact hbase.pow
  have hu_dvd_eval : ∀ u ∈ S, (u : ℤ) ^ expFn u ∣ q.eval (n : ℤ) := by
    intro u hu
    have hu_dvd_D : u ^ expFn u ∣ D := hD_eq_prod ▸ Finset.dvd_prod_of_mem _ hu
    have hn_mod_D : n ≡ x [MOD D] := by
      rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
    have hn_mod_u : n ≡ resFn u [MOD u ^ expFn u] :=
      (hn_mod_D.of_dvd hu_dvd_D).trans (hx u hu)
    have hu_nz : NeZero (u ^ expFn u) := ⟨pow_ne_zero _ (hS_prime u hu).ne_zero⟩
    have hcong_zmod : (n : ZMod (u ^ expFn u)) = (resFn u : ZMod (u ^ expFn u)) :=
      (ZMod.natCast_eq_natCast_iff n (resFn u) (u ^ expFn u)).mpr hn_mod_u
    rw [← Nat.cast_pow, ← eval_map_zmod_natCast_eq_zero_iff, hcong_zmod,
      eval_map_zmod_natCast_eq_zero_iff]
    simpa using hres_dvd u hu
  have hprod_dvd : (∏ u ∈ S, (u : ℤ) ^ expFn u) ∣ q.eval (n : ℤ) :=
    Finset.prod_dvd_of_coprime hcop hu_dvd_eval
  have hD_cast : (D : ℤ) = ∏ u ∈ S, (u : ℤ) ^ expFn u := by
    rw [hD_eq_prod]
    push_cast
    rfl
  rwa [hD_cast]

private lemma infinite_isPractical_eval_quad_of_isPractical (q : ℤ[X]) (hq : q.degree = 2)
    (hlc : 0 < q.leadingCoeff) {r : ℕ}
    (hr : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} r)
    (hM_prac : ((∏ i ∈ Finset.range r,
      (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
        Nat.nth Nat.Prime r).IsPractical) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, q.eval (n : ℤ) = (m : ℤ)}.Infinite := by
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let e : ℕ → ℕ := fun i ↦ quadModExp q (p i)
  let B_prod : ℕ := ∏ i ∈ Finset.range r, (p i) ^ e i
  let M : ℕ := B_prod * p r
  have hp_prime : ∀ i, (p i).Prime := prime_nth_prime
  have hp_mono : StrictMono p := strictMono_nth_prime
  have hB_pos : 0 < B_prod := Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos (e i)
  have hM_pos : 0 < M := mul_pos hB_pos (hp_prime r).pos
  rw [Set.infinite_iff_exists_gt]
  intro A
  obtain ⟨N₀, hN₀⟩ := quad_eval_pos_and_le hq hlc
  let C_bound : ℝ := 4 * ((q.coeff 2).natAbs + (q.coeff 1).natAbs + (q.coeff 0).natAbs : ℝ) + 1
  obtain ⟨T, hT_prime, hT_gt, hT_dvd, hT_prod⟩ :=
    exists_finset_prime_gt_prod_one_add_inv_gt q hq (p r) C_bound
  let prodT : ℕ := ∏ t ∈ T, t
  have hprodT_pos : 0 < prodT := Finset.prod_pos fun t ht ↦ (hT_prime t ht).pos
  let k : ℕ := max A N₀ + prodT + 1
  have hk_pos : 1 ≤ k := by omega
  have hpr_pow_gt_k : k < (p r) ^ k := by
    calc k < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ (p r) ^ k := Nat.pow_le_pow_left (hp_prime r).two_le k
  have hpr_pow_gt_max : max A N₀ < (p r) ^ k := by omega
  let M_part : ℕ := B_prod * (p r) ^ k
  have hM_part_pos : 0 < M_part := mul_pos hB_pos (pow_pos (hp_prime r).pos k)
  have hprodT_le_M_part : prodT ≤ M_part := by
    calc prodT ≤ k := by omega
      _ ≤ (p r) ^ k := hpr_pow_gt_k.le
      _ = 1 * (p r) ^ k := (one_mul _).symm
      _ ≤ B_prod * (p r) ^ k := Nat.mul_le_mul_right _ hB_pos
  have hM_part_prac : M_part.IsPractical := by
    have hpr_le_σ : p r ≤ 1 + σ 1 M := by
      have hpr_le_M : p r ≤ M := Nat.le_of_dvd hM_pos (dvd_mul_left (p r) B_prod)
      have hM_le_σ : M ≤ σ 1 M := le_sigma_one hM_pos.ne'
      omega
    have heq : M_part = M * (p r) ^ (k - 1) := by
      have hk_split : k = 1 + (k - 1) := by omega
      calc M_part = B_prod * (p r) ^ (1 + (k - 1)) := by rw [← hk_split]
        _ = B_prod * (p r * (p r) ^ (k - 1)) := by rw [pow_add, pow_one]
        _ = M * (p r) ^ (k - 1) := by ring
    rw [heq]
    exact isPractical_mul_prime_pow hM_prac (hp_prime r) hpr_le_σ (k - 1)
  let D : ℕ := M_part * prodT
  have hD_pos : 0 < D := mul_pos hM_part_pos hprodT_pos
  have hD_prac : D.IsPractical := by
    have hM_part_le_σ : M_part ≤ σ 1 M_part := le_sigma_one hM_part_pos.ne'
    exact hM_part_prac.mul_of_le_one_add_sigma hprodT_pos (by omega)
  obtain ⟨n, hn_ge_D, hn_lt_2D, hD_dvd_eval⟩ :=
    exists_crt_quad_multiple q r hr.1 hT_prime hT_gt hT_dvd k
  have hn_ge_N₀ : N₀ ≤ n := by
    calc N₀ ≤ max A N₀ := le_max_right A N₀
      _ ≤ (p r) ^ k := hpr_pow_gt_max.le
      _ ≤ M_part := Nat.le_mul_of_pos_left _ hB_pos
      _ ≤ D := Nat.le_mul_of_pos_right _ hprodT_pos
      _ ≤ n := hn_ge_D
  have hq_pos : 0 < q.eval (n : ℤ) := (hN₀ n hn_ge_N₀).1
  have hq_ge_n : (n : ℤ) ≤ q.eval (n : ℤ) := (hN₀ n hn_ge_N₀).2
  let m : ℕ := (q.eval (n : ℤ)).natAbs
  have hm_cast : (m : ℤ) = q.eval (n : ℤ) := Int.natAbs_of_nonneg hq_pos.le
  have hA_lt_m : A < m := by
    have hA_lt_n : A < n := by
      calc A ≤ max A N₀ := le_max_left A N₀
        _ < (p r) ^ k := hpr_pow_gt_max
        _ ≤ M_part := Nat.le_mul_of_pos_left _ hB_pos
        _ ≤ D := Nat.le_mul_of_pos_right _ hprodT_pos
        _ ≤ n := hn_ge_D
    have hnm : n ≤ m := by exact_mod_cast (hm_cast ▸ hq_ge_n)
    omega
  have hD_dvd_m : D ∣ m := Int.ofNat_dvd.mp (hm_cast ▸ hD_dvd_eval)
  let m_quot : ℕ := m / D
  have hm_eq : m = D * m_quot := (Nat.mul_div_cancel' hD_dvd_m).symm
  have hm_quot_pos : 1 ≤ m_quot := by
    have hm_ge_D : D ≤ m := le_trans hn_ge_D (by exact_mod_cast (hm_cast ▸ hq_ge_n))
    exact Nat.div_pos hm_ge_D hD_pos
  let S_coeff : ℝ := (q.coeff 2).natAbs + (q.coeff 1).natAbs + (q.coeff 0).natAbs
  have hm_upper : (m : ℝ) ≤ 4 * S_coeff * (D : ℝ) ^ 2 := by
    have hq_abs : q.eval (n : ℤ) ≤
        ((q.coeff 2).natAbs + (q.coeff 1).natAbs + (q.coeff 0).natAbs : ℤ) * (n : ℤ) ^ 2 := by
      rw [eval_quadratic_of_degree_eq_two hq]
      have ha_le : q.coeff 2 ≤ ((q.coeff 2).natAbs : ℤ) := Int.le_natAbs
      have hb_le : q.coeff 1 ≤ ((q.coeff 1).natAbs : ℤ) := Int.le_natAbs
      have hc_le : q.coeff 0 ≤ ((q.coeff 0).natAbs : ℤ) := Int.le_natAbs
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
        have h2le : 2 ≤ D := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
            _ ≤ (p r) ^ k := Nat.pow_le_pow_left (hp_prime r).two_le k
            _ ≤ M_part := Nat.le_mul_of_pos_left _ hB_pos
            _ ≤ D := Nat.le_mul_of_pos_right _ hprodT_pos
        omega
      have hn_sq_ge : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      have h1_sq : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hm_le_real : (m : ℝ) ≤ S_coeff * (n : ℝ) ^ 2 := by
      dsimp only [S_coeff]
      exact_mod_cast (hm_cast ▸ hq_abs)
    have hn_le_2D : (n : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hn_lt_2D.le
    have hn_sq : (n : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by nlinarith
    have hcoeff_nn : 0 ≤ S_coeff := by positivity
    calc (m : ℝ) ≤ S_coeff * (n : ℝ) ^ 2 := hm_le_real
      _ ≤ S_coeff * (4 * (D : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hn_sq hcoeff_nn
      _ = 4 * S_coeff * (D : ℝ) ^ 2 := by ring
  have hcop_MD : Nat.Coprime M_part prodT := by
    refine Nat.Coprime.prod_right fun t ht ↦ ?_
    have ht_gt_pr : p r < t := hT_gt t ht
    have hB_cop : Nat.Coprime B_prod t := by
      refine Nat.Coprime.prod_left fun i hi ↦ ?_
      have hi_lt : p i < p r := hp_mono (Finset.mem_range.mp hi)
      exact ((Nat.coprime_primes (hp_prime i) (hT_prime t ht)).mpr (by omega)).pow_left _
    have hpr_cop : Nat.Coprime ((p r) ^ k) t :=
      ((Nat.coprime_primes (hp_prime r) (hT_prime t ht)).mpr (by omega)).pow_left _
    exact hB_cop.mul_left hpr_cop
  have hσD : σ 1 D = σ 1 M_part * ∏ t ∈ T, (t + 1) := by
    rw [show D = M_part * prodT from rfl,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_MD,
      sigma_one_prod_primes T hT_prime]
  have hσD_lower : (D : ℝ) * C_bound < (σ 1 D : ℝ) := by
    have hM_part_le_σ : M_part ≤ σ 1 M_part := le_sigma_one hM_part_pos.ne'
    have hprod_eq : (∏ t ∈ T, ((t : ℝ) + 1)) = (prodT : ℝ) * ∏ t ∈ T, (1 + (t : ℝ)⁻¹) := by
      rw [show (prodT : ℝ) = ∏ t ∈ T, (t : ℝ) by dsimp only [prodT]; push_cast; rfl,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (hT_prime t ht).ne_zero
      field_simp [ht_ne]
    have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    calc (D : ℝ) * C_bound < (D : ℝ) * ∏ t ∈ T, (1 + (t : ℝ)⁻¹) :=
          mul_lt_mul_of_pos_left hT_prod hD_pos_real
      _ = (M_part : ℝ) * ((prodT : ℝ) * ∏ t ∈ T, (1 + (t : ℝ)⁻¹)) := by
          push_cast [D]; ring
      _ = (M_part : ℝ) * ∏ t ∈ T, ((t : ℝ) + 1) := by rw [← hprod_eq]
      _ ≤ (σ 1 M_part : ℝ) * ∏ t ∈ T, ((t : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hM_part_le_σ) ?_
          exact Finset.prod_nonneg fun _ _ ↦ by positivity
      _ = (σ 1 D : ℝ) := by rw [hσD]; push_cast; rfl
  have hm_quot_le : m_quot ≤ 1 + σ 1 D := by
    have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hm_quot_real : (m_quot : ℝ) * (D : ℝ) = (m : ℝ) := by
      exact_mod_cast (show m_quot * D = m by rw [mul_comm, ← hm_eq])
    have h1 : (m_quot : ℝ) * (D : ℝ) < (σ 1 D : ℝ) * (D : ℝ) := by
      calc (m_quot : ℝ) * (D : ℝ) = (m : ℝ) := hm_quot_real
        _ ≤ 4 * S_coeff * (D : ℝ) ^ 2 := hm_upper
        _ ≤ C_bound * (D : ℝ) ^ 2 := by
            have hC_le : 4 * S_coeff ≤ C_bound := by dsimp [C_bound, S_coeff]; linarith
            exact mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
        _ = ((D : ℝ) * C_bound) * (D : ℝ) := by ring
        _ < (σ 1 D : ℝ) * (D : ℝ) := mul_lt_mul_of_pos_right hσD_lower hD_pos_real
    have h2 : (m_quot : ℝ) < (σ 1 D : ℝ) := lt_of_mul_lt_mul_right h1 hD_pos_real.le
    have h3 : m_quot < σ 1 D := by exact_mod_cast h2
    omega
  have hm_prac : m.IsPractical := by
    rw [hm_eq]
    exact hD_prac.mul_of_le_one_add_sigma hm_quot_pos hm_quot_le
  exact ⟨m, ⟨hm_prac, n, hm_cast.symm⟩, hA_lt_m⟩

/-- Characterization of quadratic polynomials `q` with integer coefficients and positive leading
coefficient that represent infinitely many practical numbers. -/
theorem infinite_isPractical_eval_quad_iff (q : ℤ[X]) (hq : q.degree = 2)
    (hlc : 0 < q.leadingCoeff) {r : ℕ}
    (hr : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} r) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, q.eval (n : ℤ) = (m : ℤ)}.Infinite ↔
      ((∏ i ∈ Finset.range r,
          (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
        Nat.nth Nat.Prime r).IsPractical := by
  constructor
  · intro hinf
    by_contra hnotM
    exact not_infinite_isPractical_eval_quad_of_not_isPractical q hr hnotM hinf
  · exact infinite_isPractical_eval_quad_of_isPractical q hq hlc hr

/-- `quadObstructionNumber` characterization of quadratic polynomials `q` with positive leading
coefficient that represent infinitely many practical numbers. -/
theorem infinite_isPractical_eval_quad_iff_obstruction (q : ℤ[X]) (hq : q.degree = 2)
    (hlc : 0 < q.leadingCoeff) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, q.eval (n : ℤ) = (m : ℤ)}.Infinite ↔
      (quadObstructionNumber q).IsPractical := by
  rw [quadObstructionNumber_def]
  exact infinite_isPractical_eval_quad_iff q hq hlc (isLeast_quadObstructionIdx hq)

private lemma exists_pos_two_pow_dvd_quad {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : ¬ 2 ∣ a * b) (hc2 : 2 ∣ c) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ 2 ^ k ∣ a * n ^ 2 + b * n + c ∧ 3 ≤ a * n ^ 2 + b * n + c := by
  have hb_odd : ¬ 2 ∣ b := fun hb2 ↦ hab (dvd_mul_of_dvd_right hb2 a)
  have ha_odd : ¬ 2 ∣ a := fun ha2 ↦ hab (dvd_mul_of_dvd_left ha2 b)
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨1, one_pos, ?_, ?_⟩
      · simp only [zero_add, pow_one, one_pow, mul_one]
        omega
      · simp only [one_pow, mul_one]
        omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases ih hk1 with ⟨n, hn_pos, ⟨q, hq⟩, hval_ge⟩
      by_cases hq2 : 2 ∣ q
      · rcases hq2 with ⟨t, rfl⟩
        exact ⟨n, hn_pos, ⟨t, by rw [hq, pow_succ]; ring⟩, hval_ge⟩
      · refine ⟨n + 2 ^ k, Nat.add_pos_left hn_pos _, ?_, ?_⟩
        · have h2k_even : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
          have hsum_even : 2 ∣ q + b := by omega
          rcases hsum_even with ⟨t, ht⟩
          rcases h2k_even with ⟨u, hu⟩
          refine ⟨t + a * n + a * u, ?_⟩
          calc a * (n + 2 ^ k) ^ 2 + b * (n + 2 ^ k) + c
              = (a * n ^ 2 + b * n + c) + 2 ^ k * (2 * a * n + a * 2 ^ k + b) := by ring
            _ = 2 ^ k * q + 2 ^ k * (2 * a * n + a * (2 * u) + b) := by rw [hq, hu]
            _ = 2 ^ k * (2 * (a * n + a * u) + (q + b)) := by ring
            _ = 2 ^ (k + 1) * (t + a * n + a * u) := by rw [ht, pow_succ]; ring
        · have hm_ge : 1 ≤ n + 2 ^ k := Nat.le_add_right_of_le hn_pos
          nlinarith

/-- If `a, b, c > 0`, `2 ∤ a * b`, and `2 ∣ c`, then `a * n ^ 2 + b * n + c ≡ 0 [MOD 2 ^ k]` has a
natural number solution `n` for every `k ≥ 1`. -/
theorem exists_two_pow_dvd_quad {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : ¬ 2 ∣ a * b) (hc2 : 2 ∣ c) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, 2 ^ k ∣ a * n ^ 2 + b * n + c := by
  rcases exists_pos_two_pow_dvd_quad ha hb hc hab hc2 hk with ⟨n, _, hdvd, _⟩
  exact ⟨n, hdvd⟩

/-- If `a, b, c > 0`, `2 ∤ a * b`, and `2 ∣ c`, then infinitely many numbers of the form
`a * n ^ 2 + b * n + c` (`n : ℕ`) are practical. -/
theorem infinite_isPractical_quad_of_odd_odd_even {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : ¬ 2 ∣ a * b) (hc2 : 2 ∣ c) :
    {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n ^ 2 + b * n + c}.Infinite := by
  let q : ℤ[X] := C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (c : ℤ)
  have ha_ne : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha.ne'
  have hdeg_lin : (C (b : ℤ) * X + C (c : ℤ)).degree < (2 : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le (b : ℤ)).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have hdeg_lead : (C (a : ℤ) * X ^ 2).degree = 2 := by
    rw [degree_C_mul_X_pow 2 ha_ne]
    norm_num
  have hq : q.degree = 2 := by
    rw [show q = C (a : ℤ) * X ^ 2 + (C (b : ℤ) * X + C (c : ℤ)) from add_assoc _ _ _,
      degree_add_eq_left_of_degree_lt (hdeg_lead ▸ hdeg_lin), hdeg_lead]
  have hlc : 0 < q.leadingCoeff := by
    have hnat : q.natDegree = 2 := natDegree_eq_of_degree_eq_some hq
    have hcoeff2 : q.coeff 2 = (a : ℤ) := by simp [q, coeff_X_pow]
    rw [leadingCoeff, hnat, hcoeff2]
    exact_mod_cast ha
  have htop2 : quadModMaxExp q 2 = ⊤ := by
    refine (quadModMaxExp_eq_top_iff q 2).mpr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨0, by simp⟩
    · rcases exists_two_pow_dvd_quad ha hb hc hab hc2 (Nat.pos_of_ne_zero hk0) with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have heval : q.eval (n : ℤ) = ((a * n ^ 2 + b * n + c : ℕ) : ℤ) := by simp [q]
      rw [heval]
      exact_mod_cast hn
  have hr0 : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} 0 :=
    ⟨by simpa [Nat.nth_prime_zero_eq_two] using htop2, fun _ _ ↦ Nat.zero_le _⟩
  have hiff := (infinite_isPractical_eval_quad_iff q hq hlc hr0).mpr (by
    simp [Nat.nth_prime_zero_eq_two, PaperLib.Nat.isPractical_two])
  have hset_eq :
      {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, q.eval (n : ℤ) = (m : ℤ)} =
        {m : ℕ | m.IsPractical ∧ ∃ n : ℕ, m = a * n ^ 2 + b * n + c} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ exists_congr fun n ↦ ?_
    have heval : q.eval (n : ℤ) = ((a * n ^ 2 + b * n + c : ℕ) : ℤ) := by simp [q]
    rw [heval, Int.natCast_inj, eq_comm]
  rwa [← hset_eq]

end Papers.arxiv_2212_03673
