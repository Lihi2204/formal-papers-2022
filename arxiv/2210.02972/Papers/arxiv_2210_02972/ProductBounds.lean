module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Spiga, "An explicit upper bound on
   the number of subgroups of a finite group", arXiv:2210.02972,
   https://arxiv.org/abs/2210.02972, DOI: https://doi.org/10.1016/j.jpaa.2022.107312. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02972.GroupReductions
public import Papers.arxiv_2210_02972.PrimePowerBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Spiga's Product Function, Odd Exceptional Primes, and Weighted Bounds

This module defines Spiga's Sylow-tuple product function
$f(r) = r^{-1} \prod_{p \mid r} r \cdot S(p, v_p(r))$ (`subgroupProdBound`) from Sections 2 and 3
of Pablo Spiga, *An explicit upper bound on the number of subgroups of a finite group*
(`arXiv:2210.02972`), proves the Section 2 large-prime bound ($p_1 > 23$), and develops the
analytic odd-prime factorization machinery (`oddBadPrimes`, weighted product bounds, and
prime-weight sum estimates) used to prove Corollary 3.9 without brute-force
enumeration.

## Main declarations

- `Papers.arxiv_2210_02972.subgroupProdBound`,
  `Papers.arxiv_2210_02972.subgroupProdBound_def`,
  `Papers.arxiv_2210_02972.subgroupProdBound_eq_pow_mul_prod`: Spiga's product bound
  $f(r) = r^{-1} \prod_{p \mid r} r \cdot S(p, v_p(r))
  = r^{\ell - 1} \prod_{p \mid r} S(p, v_p(r))$.
- `Papers.arxiv_2210_02972.natCard_subgroup_le_subgroupProdBound`: $|\mathrm{Sub}(R)| \le f(|R|)$.
- `Papers.arxiv_2210_02972.natCard_subgroup_le_of_primeFactors_gt_23`: Section 2 remark that if
  every prime factor of $|R|$ exceeds $23$, then $|\mathrm{Sub}(R)| \le |R|^{\log_2(|R|) / 4 - 1}$.
- `Papers.arxiv_2210_02972.oddBadPrimes`,
  `Papers.arxiv_2210_02972.mem_oddBadPrimes_iff`: the finite set of odd prime divisors $q \mid r$
  exceeding the threshold $r S(q, v_q(r)) > q^{v_q(r) \log_2(r) / 4}$.
- `Papers.arxiv_2210_02972.factor_le_or_small_prime`: unified case split combining Lemmas
  `\label{lemma1}`–`\label{lemma6}`.
- `Papers.arxiv_2210_02972.oddBadPrimes_subset_small`,
  `Papers.arxiv_2210_02972.subgroupProdBound_le_oddBadPrimes_weighted`,
  `Papers.arxiv_2210_02972.subgroupProdBound_le_oddBadPrimes`: analytic upper bounds on $f(r)$
  factored across `oddBadPrimes r`.
- `Papers.arxiv_2210_02972.sum_weight_le_15315`,
  `Papers.arxiv_2210_02972.sum_weight_le_09278`,
  `Papers.arxiv_2210_02972.sum_weight_le_of_missing_two`,
  `Papers.arxiv_2210_02972.sum_weight_le_of_missing_one_three_free`: prime-weight sum bounds on
  subsets of $\{3, 5, 7, 11, 13, 17, 19, 23\}$.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{group}`, lines 108–118): `subgroupProdBound`,
    `subgroupProdBound_eq_pow_mul_prod`, `natCard_subgroup_le_subgroupProdBound`,
    `natCard_subgroup_le_of_primeFactors_gt_23`.
  - Section 3 (`\label{arithmetic}`, lines 187–303): `factor_le_or_small_prime`, `oddBadPrimes`,
    `subgroupProdBound_le_oddBadPrimes_weighted`, and prime-weight estimates supporting Corollary
    `\label{corollary1}`.

## Formalization Notes

None beyond Erratum 1 (`\eqref{variousS}`, `main.tex` line 139) already repaired in
`subgroupBoundS`.
-/

public section

namespace Papers.arxiv_2210_02972

/-! ### Spiga's product function $f(r)$ -/

/-- Spiga's Sylow-tuple product upper bound
$f(r) = r^{-1} \prod_{p \in r.\mathrm{primeFactors}} r \cdot S(p, v_p(r))$. -/
noncomputable def subgroupProdBound (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((r : ℝ) * subgroupBoundS p (r.factorization p))

/-- Definitional unfolding of `subgroupProdBound`. -/
theorem subgroupProdBound_def (r : ℕ) :
    subgroupProdBound r =
      (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((r : ℝ) * subgroupBoundS p (r.factorization p)) := by rfl

/-- Equivalent power form $f(r) = r^{\ell - 1} \prod_{p \mid r} S(p, v_p(r))$ for $r > 0$ with
at least one prime factor ($\ell = |r.\mathrm{primeFactors}|$). -/
theorem subgroupProdBound_eq_pow_mul_prod {r : ℕ} (hr : 0 < r)
    (hfac : r.primeFactors.Nonempty) :
    subgroupProdBound r =
      (r : ℝ) ^ (r.primeFactors.card - 1) *
        ∏ p ∈ r.primeFactors, subgroupBoundS p (r.factorization p) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hcard : 1 ≤ r.primeFactors.card := Finset.card_pos.mpr hfac
  rw [subgroupProdBound_def, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]
  congr 1
  calc (r : ℝ)⁻¹ * (r : ℝ) ^ r.primeFactors.card
      = (r : ℝ)⁻¹ * ((r : ℝ) * (r : ℝ) ^ (r.primeFactors.card - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel hcard]
    _ = (r : ℝ) ^ (r.primeFactors.card - 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]

/-- The number of subgroups of a finite group $R$ is at most `subgroupProdBound (Nat.card R)`. -/
theorem natCard_subgroup_le_subgroupProdBound {R : Type*} [Group R] [Finite R] :
    (Nat.card (Subgroup R) : ℝ) ≤ subgroupProdBound (Nat.card R) := by
  rw [subgroupProdBound_def]
  exact natCard_subgroup_le_inv_mul_prod_subgroupBoundS

/-! ### Multiplicative exponent identities -/

/-- Symmetry identity $p^{c \log_2 r} = r^{c \log_2 p}$ for positive reals $p, r$. -/
theorem rpow_logb_comm {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (c : ℝ) :
    p ^ (c * Real.logb 2 r) = r ^ (c * Real.logb 2 p) := by
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hr, Real.logb, Real.logb]
  congr 1
  ring

/-- Prime-factorization power identity
$\prod_{p \mid r} p^{v_p(r) \cdot t} = r^t$ for $r > 0$. -/
theorem prod_rpow_factorization_eq {r : ℕ} (hr : 0 < r) (t : ℝ) :
    ∏ p ∈ r.primeFactors, (p : ℝ) ^ ((r.factorization p : ℝ) * t) = (r : ℝ) ^ t := by
  have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) →
      ∏ x ∈ s, (f x) ^ t = (∏ x ∈ s, f x) ^ t := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        ih (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)),
        ← Real.mul_rpow (hf a (Finset.mem_cons_self a _))
          (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))]
  have hterm : ∀ p ∈ r.primeFactors,
      (p : ℝ) ^ ((r.factorization p : ℝ) * t) =
        (((p ^ (r.factorization p) : ℕ) : ℝ)) ^ t := by
    intro p _
    rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
  rw [Finset.prod_congr rfl hterm,
    hprod_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _),
    ← Nat.cast_prod]
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hr.ne').symm

private lemma mul_subgroupBoundS_one_eq {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (r : ℝ) * subgroupBoundS p 1 =
      2 * (r : ℝ) ^ (1 - Real.logb 2 (p : ℝ) / 4) *
        (p : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hcomm : (p : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) =
      (r : ℝ) ^ (Real.logb 2 (p : ℝ) / 4) := by
    have h1 : Real.logb 2 (r : ℝ) / 4 = (1 / 4) * Real.logb 2 (r : ℝ) := by ring
    have h2 : Real.logb 2 (p : ℝ) / 4 = (1 / 4) * Real.logb 2 (p : ℝ) := by ring
    rw [h1, h2, rpow_logb_comm hp0 hr0]
  rw [subgroupBoundS_one, hcomm, mul_assoc, ← Real.rpow_add hr0]
  have hexp : 1 - Real.logb 2 (p : ℝ) / 4 + Real.logb 2 (p : ℝ) / 4 = 1 := by ring
  rw [hexp, Real.rpow_one]
  ring

private lemma prod_rpow_factorization_sdiff {r : ℕ} (hr : 0 < r) {s : Finset ℕ}
    (hs : s ⊆ r.primeFactors) (t : ℝ) :
    (∏ p ∈ s, (p : ℝ) ^ ((r.factorization p : ℝ) * t)) *
        (∏ p ∈ r.primeFactors \ s, (p : ℝ) ^ ((r.factorization p : ℝ) * t)) =
      (r : ℝ) ^ t := by
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs,
    prod_rpow_factorization_eq hr t]

/-! ### Section 2 large-prime corollary -/

/-- If every prime divisor of the order of a finite group $R$ exceeds $23$, then
$|\mathrm{Sub}(R)| \le |R|^{\log_2(|R|) / 4 - 1}$. -/
theorem natCard_subgroup_le_of_primeFactors_gt_23 {R : Type*} [Group R] [Finite R]
    (hgt : ∀ p ∈ (Nat.card R).primeFactors, 23 < p) :
    (Nat.card (Subgroup R) : ℝ) ≤
      (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 - 1) := by
  set r : ℕ := Nat.card R
  have hr : 0 < r := Nat.card_pos
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hfactor : ∀ p ∈ r.primeFactors,
      (r : ℝ) * subgroupBoundS p (r.factorization p) ≤
        (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp23 : 23 < p := hgt p hp_mem
    have ha_pos : 1 ≤ r.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp_mem)
    have hdvd : p ^ r.factorization p ∣ r := Nat.ordProj_dvd r p
    have hcop : p.Coprime (r / p ^ r.factorization p) := Nat.coprime_ordCompl hp hr.ne'
    have hmul_div : (r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4) =
        (r.factorization p : ℝ) * Real.logb 2 (r : ℝ) / 4 := by ring
    rw [hmul_div]
    rcases lt_or_ge (r.factorization p) 6 with ha6 | ha6
    · interval_cases ha : r.factorization p
      · rcases mul_subgroupBoundS_one_le_or hp hr (by simpa [ha] using hdvd) with h | h | h | h
        · simpa using h
        · omega
        · omega
        · omega
      · rcases mul_subgroupBoundS_two_le_or hp hr (by simpa [ha] using hdvd) with h | h | h | h
        · simpa using h
        · omega
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      · rcases mul_subgroupBoundS_three_le_or hp hr (by simpa [ha] using hdvd) with h | h | h
        · simpa using h
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      · rcases mul_subgroupBoundS_four_le_or hp hr (by simpa [ha] using hdvd)
            (by simpa [ha] using hcop) with h | h | h
        · simpa using h
        · omega
        · omega
      · rcases mul_subgroupBoundS_five_le_or hp hr (by simpa [ha] using hdvd)
            (by simpa [ha] using hcop) with h | h | h
        · simpa using h
        · omega
        · omega
    · rcases mul_subgroupBoundS_of_six_le_or hp ha6 hr hdvd with h | h | h
      · exact h
      · omega
      · omega
  calc (Nat.card (Subgroup R) : ℝ)
      ≤ subgroupProdBound r := natCard_subgroup_le_subgroupProdBound
    _ = (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((r : ℝ) * subgroupBoundS p (r.factorization p)) := by
        rw [subgroupProdBound_def]
    _ ≤ (r : ℝ)⁻¹ *
          ∏ p ∈ r.primeFactors,
            (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hr0).le
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hfactor
        exact mul_nonneg hr0.le (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors hp).two_le _).le
    _ = (r : ℝ)⁻¹ * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) := by
        rw [prod_rpow_factorization_eq hr]
    _ = (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 - 1) := by
        rw [Real.rpow_sub hr0, Real.rpow_one]
        ring

/-! ### Unified prime-power classification and `oddBadPrimes` -/

/-- Unified prime-power classification: for any prime power $p^a \parallel r$ ($p$ prime, $a \ge 1$,
$r > 0$), either $r S(p, a) \le p^{a \log_2(r) / 4}$ or $(p, a, r)$ falls into one of the
small-prime or finite-exception cases. -/
theorem factor_le_or_small_prime {p a r : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hr : 0 < r)
    (hdvd : p ^ a ∣ r) (hcop : p.Coprime (r / p ^ a)) :
    (r : ℝ) * subgroupBoundS p a ≤ (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) ∨
      p = 2 ∨
      (p = 3 ∧ a ≤ 3) ∨
      (p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) ∧ a = 1) ∨
      (p = 23 ∧ a = 1 ∧ 1 ≤ r / 23 ∧ r / 23 ≤ 8) ∨
      (p = 19 ∧ a = 1 ∧ 1 ≤ r / 19 ∧ r / 19 ≤ 3784) ∨
      (p = 7 ∧ a = 2 ∧ 1 ≤ r / 49 ∧ r / 49 ≤ 6) ∨
      (p = 5 ∧ a = 2 ∧ 1 ≤ r / 25 ∧ r / 25 ≤ 16314) ∨
      (p = 5 ∧ a = 3 ∧ 1 ≤ r / 125 ∧ r / 125 ≤ 2) ∨
      (p = 3 ∧ a = 4 ∧ 1 ≤ r / 81 ∧ r / 81 ≤ 116) ∨
      (p = 3 ∧ a = 5 ∧ 1 ≤ r / 243 ∧ r / 243 ≤ 11) ∨
      (p = 3 ∧ 6 ≤ a ∧ r ∈ ({729, 1458, 2187, 2916} : Finset ℕ)) := by
  rcases lt_or_ge a 6 with ha6 | ha6
  · interval_cases a
    · rcases mul_subgroupBoundS_one_le_or hp hr (by simpa using hdvd) with h | h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, rfl, by simpa [h.1] using h.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h.1, rfl, by simpa [h.1] using h.2⟩)))))
      · have hp2 := hp.two_le
        interval_cases p
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
    · rcases mul_subgroupBoundS_two_le_or hp hr hdvd with h | h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h.1, rfl, by simpa [h.1] using h.2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h.1, rfl, by simpa [h.1] using h.2⟩)))))))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
    · rcases mul_subgroupBoundS_three_le_or hp hr hdvd with h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h.1, rfl, by simpa [h.1] using h.2⟩))))))))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
    · rcases mul_subgroupBoundS_four_le_or hp hr hdvd hcop with h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h.1, rfl, by simpa [h.1] using h.2⟩)))))))))
      · exact Or.inr (Or.inl h)
    · rcases mul_subgroupBoundS_five_le_or hp hr hdvd hcop with h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨h.1, rfl, by simpa [h.1] using h.2⟩))))))))))
      · exact Or.inr (Or.inl h)
  · rcases mul_subgroupBoundS_of_six_le_or hp ha6 hr hdvd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h.1, ha6, h.2⟩))))))))))
    · exact Or.inr (Or.inl h)

/-- The finite set of odd prime divisors $q \mid r$ at which the threshold inequality
$r S(q, v_q(r)) \le q^{v_q(r) \log_2(r) / 4}$ fails. -/
noncomputable def oddBadPrimes (r : ℕ) : Finset ℕ := by
  classical
  exact r.primeFactors.filter fun q : ℕ ↦
    q ≠ 2 ∧ (q : ℝ) ^ ((r.factorization q : ℝ) * Real.logb 2 (r : ℝ) / 4) <
      (r : ℝ) * subgroupBoundS q (r.factorization q)

/-- Membership characterization for `oddBadPrimes r`. -/
@[simp, grind =]
theorem mem_oddBadPrimes_iff {r q : ℕ} :
    q ∈ oddBadPrimes r ↔
      q ∈ r.primeFactors ∧ q ≠ 2 ∧
        (q : ℝ) ^ ((r.factorization q : ℝ) * Real.logb 2 (r : ℝ) / 4) <
          (r : ℝ) * subgroupBoundS q (r.factorization q) := by
  classical
  simp only [oddBadPrimes, Finset.mem_filter]

/-- Every element of `oddBadPrimes r` is a prime divisor of $r$. -/
theorem oddBadPrimes_subset_primeFactors (r : ℕ) : oddBadPrimes r ⊆ r.primeFactors := by
  intro q hq
  exact (mem_oddBadPrimes_iff.mp hq).1

/-! ### Uniform odd-prime factor bound and weighted product inequality -/

private lemma odd_prime_factor_le_two_mul_rpow {q b r : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    (hr : 19 ≤ r) (hdvd : q ^ b ∣ r) (hcop : q.Coprime (r / q ^ b))
    (hgt : (q : ℝ) ^ ((b : ℝ) * Real.logb 2 (r : ℝ) / 4) < (r : ℝ) * subgroupBoundS q b)
    (hq2 : q ≠ 2) (h33 : q = 3 → b = 3 → 68 ≤ r) :
    q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ∧
      (r : ℝ) * subgroupBoundS q b ≤
        2 * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4) *
          (q : ℝ) ^ ((b : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
  have hr_pos : 0 < r := by omega
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hcls := factor_le_or_small_prime hq hb hr_pos hdvd hcop
  have hnot_le : ¬ (r : ℝ) * subgroupBoundS q b ≤
      (q : ℝ) ^ ((b : ℝ) * Real.logb 2 (r : ℝ) / 4) := not_le.mpr hgt
  have hb1_eq : ∀ (hq_mem : q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)), b = 1 →
      q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ∧
        (r : ℝ) * subgroupBoundS q b ≤
          2 * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4) *
            (q : ℝ) ^ ((b : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
    intro hq_mem hb1
    subst hb1
    refine ⟨hq_mem, ?_⟩
    rw [Nat.cast_one, one_mul, mul_subgroupBoundS_one_eq hq hr_pos]
  have hlog_step : ∀ {S : ℝ}, (0 : ℝ) < (q : ℝ) →
      S ≤ 2 * (r : ℝ) ^ (((b : ℝ) - 1) * Real.logb 2 (q : ℝ) / 4) →
      (r : ℝ) * S ≤
        2 * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4) *
          (q : ℝ) ^ ((b : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
    intro S hq0 hS
    have hcomm : (q : ℝ) ^ ((b : ℝ) * Real.logb 2 (r : ℝ) / 4) =
        (r : ℝ) ^ ((b : ℝ) * Real.logb 2 (q : ℝ) / 4) := by
      have h1 : (b : ℝ) * Real.logb 2 (r : ℝ) / 4 = ((b : ℝ) / 4) * Real.logb 2 (r : ℝ) := by ring
      have h2 : (b : ℝ) * Real.logb 2 (q : ℝ) / 4 = ((b : ℝ) / 4) * Real.logb 2 (q : ℝ) := by ring
      rw [h1, h2, rpow_logb_comm hq0 hr0]
    rw [hcomm, mul_assoc, ← Real.rpow_add hr0]
    have hexp : 1 - Real.logb 2 (q : ℝ) / 4 + (b : ℝ) * Real.logb 2 (q : ℝ) / 4 =
        1 + ((b : ℝ) - 1) * Real.logb 2 (q : ℝ) / 4 := by ring
    rw [hexp, Real.rpow_add hr0, Real.rpow_one]
    calc (r : ℝ) * S
        ≤ (r : ℝ) * (2 * (r : ℝ) ^ (((b : ℝ) - 1) * Real.logb 2 (q : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hS hr0.le
      _ = 2 * ((r : ℝ) * (r : ℝ) ^ (((b : ℝ) - 1) * Real.logb 2 (q : ℝ) / 4)) := by ring
  rcases hcls with hle | h2 | ⟨rfl, hb3⟩ | ⟨hq_mem, rfl⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, hb6, hr_mem⟩
  · exact absurd hle hnot_le
  · exact absurd h2 hq2
  · interval_cases b
    · exact hb1_eq (by decide) rfl
    · refine ⟨by decide, ?_⟩
      have h := half_mul_subgroupBoundS_three_two_le (r := r) (by omega)
      have h2 : (r : ℝ) * subgroupBoundS 3 2 = 2 * (((r : ℝ) / 2) * subgroupBoundS 3 2) := by ring
      rw [h2]
      calc 2 * (((r : ℝ) / 2) * subgroupBoundS 3 2)
          ≤ 2 * ((r : ℝ) ^ (1 - Real.logb 2 3 / 4) * (3 : ℝ) ^ (2 * Real.logb 2 (r : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = 2 * (r : ℝ) ^ (1 - Real.logb 2 ((3 : ℕ) : ℝ) / 4) *
              ((3 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
            push_cast; ring
    · refine ⟨by decide, ?_⟩
      have h := mul_subgroupBoundS_three_three_le (h33 rfl rfl)
      have h3_hi := logb_two_prime_bounds.1.2
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hrpow_le : (r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) ≤
          2 * (r : ℝ) ^ (1 - Real.logb 2 3 / 4) := by
        have h1 : (r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) ≤ (r : ℝ) ^ (1 - Real.logb 2 3 / 4) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        have hpos : 0 ≤ (r : ℝ) ^ (1 - Real.logb 2 3 / 4) := Real.rpow_nonneg hr0.le _
        linarith
      calc (r : ℝ) * subgroupBoundS 3 3
          ≤ (r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) * (3 : ℝ) ^ (3 * Real.logb 2 (r : ℝ) / 4) := h
        _ ≤ (2 * (r : ℝ) ^ (1 - Real.logb 2 3 / 4)) *
              (3 : ℝ) ^ (3 * Real.logb 2 (r : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hrpow_le (by positivity)
        _ = 2 * (r : ℝ) ^ (1 - Real.logb 2 ((3 : ℕ) : ℝ) / 4) *
              ((3 : ℕ) : ℝ) ^ (((3 : ℕ) : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
            push_cast; ring
  · refine hb1_eq ?_ rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
    omega
  · exact hb1_eq (by decide) rfl
  · exact hb1_eq (by decide) rfl
  · refine ⟨by decide, hlog_step (by norm_num) ?_⟩
    rw [subgroupBoundS_two, Nat.cast_ofNat]
    have hr49 : (49 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr_pos hdvd
    have hlog7 : 2.80734 < Real.logb 2 7 := logb_two_prime_bounds.2.2.1.1
    have hpow : (5 : ℝ) ≤ (r : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) * Real.logb 2 ((7 : ℕ) : ℝ) / 4) := by
      calc (5 : ℝ)
          ≤ (49 : ℝ) ^ ((1 : ℝ) / 2) := by
            have hsq : (5 : ℝ) ^ 2 ≤ ((49 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
              conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.rpow_nonneg (by norm_num) _) hsq
        _ ≤ (r : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hr49 (by norm_num)
        _ ≤ (r : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) * Real.logb 2 ((7 : ℕ) : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; linarith
    linarith
  · refine ⟨by decide, hlog_step (by norm_num) ?_⟩
    rw [subgroupBoundS_two, Nat.cast_ofNat]
    have hr25 : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr_pos hdvd
    have hlog5 : 2.32192 < Real.logb 2 5 := logb_two_prime_bounds.2.1.1
    have hpow : (4 : ℝ) ≤ (r : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) * Real.logb 2 ((5 : ℕ) : ℝ) / 4) := by
      calc (4 : ℝ)
          ≤ (25 : ℝ) ^ ((1 : ℝ) / 2) := by
            have hsq : (4 : ℝ) ^ 2 ≤ ((25 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
              conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.rpow_nonneg (by norm_num) _) hsq
        _ ≤ (r : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hr25 (by norm_num)
        _ ≤ (r : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) * Real.logb 2 ((5 : ℕ) : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; linarith
    linarith
  · refine ⟨by decide, hlog_step (by norm_num) ?_⟩
    rw [subgroupBoundS_three, Nat.cast_ofNat]
    have hr125 : (125 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr_pos hdvd
    have hlog5 : 2.32192 < Real.logb 2 5 := logb_two_prime_bounds.2.1.1
    have hpow : (32 : ℝ) ≤ (r : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) * Real.logb 2 ((5 : ℕ) : ℝ) / 4) := by
      calc (32 : ℝ)
          ≤ (125 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hr125 (by norm_num)
        _ ≤ (r : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) * Real.logb 2 ((5 : ℕ) : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; linarith
    linarith
  · refine ⟨by decide, hlog_step (by norm_num) ?_⟩
    rw [subgroupBoundS_four, Nat.cast_ofNat]
    have hr81 : (81 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr_pos hdvd
    have hlog3 : 1.58495 < Real.logb 2 3 := logb_two_prime_bounds.1.1
    have hpow : (106 : ℝ) ≤ (r : ℝ) ^ ((((4 : ℕ) : ℝ) - 1) * Real.logb 2 ((3 : ℕ) : ℝ) / 4) := by
      calc (106 : ℝ)
          ≤ (81 : ℝ) ^ ((9 : ℝ) / 8) := by
            have h8 : (106 : ℝ) ^ 8 ≤ ((81 : ℝ) ^ ((9 : ℝ) / 8)) ^ 8 := by
              conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (Real.rpow_nonneg (by norm_num) _) h8
        _ ≤ (r : ℝ) ^ ((9 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hr81 (by norm_num)
        _ ≤ (r : ℝ) ^ ((((4 : ℕ) : ℝ) - 1) * Real.logb 2 ((3 : ℕ) : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; linarith
    linarith
  · refine ⟨by decide, hlog_step (by norm_num) ?_⟩
    rw [subgroupBoundS_five, Nat.cast_ofNat]
    have hr243 : (243 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr_pos hdvd
    have hlog3 : 1.58495 < Real.logb 2 3 := logb_two_prime_bounds.1.1
    have hpow : (1332 : ℝ) ≤ (r : ℝ) ^ ((((5 : ℕ) : ℝ) - 1) * Real.logb 2 ((3 : ℕ) : ℝ) / 4) := by
      calc (1332 : ℝ)
          ≤ (243 : ℝ) ^ ((3 : ℝ) / 2) := by
            have h2 : (1332 : ℝ) ^ 2 ≤ ((243 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
              conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.rpow_nonneg (by norm_num) _) h2
        _ ≤ (r : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hr243 (by norm_num)
        _ ≤ (r : ℝ) ^ ((((5 : ℕ) : ℝ) - 1) * Real.logb 2 ((3 : ℕ) : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; linarith
    linarith
  · refine ⟨by decide, hlog_step (by norm_num) ?_⟩
    rw [subgroupBoundS_of_six_le hb6, Nat.cast_ofNat]
    have hr729 : (3 : ℝ) ^ b ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr_pos hdvd
    have hlog3 : 1.58495 < Real.logb 2 3 := logb_two_prime_bounds.1.1
    have hc3 : subgroupBoundConst 3 ≤ 4 := subgroupBoundConst_three_lt_four.le
    have hb_real : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb6
    have hb_sq : 6 * (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have hexp : 1 + (b : ℝ) ^ 2 / 4 ≤ (b : ℝ) * (((b : ℝ) - 1) * Real.logb 2 3 / 4) := by
      have h1 : (b : ℝ) * ((b : ℝ) - 1) * 1.58495 ≤ (b : ℝ) * ((b : ℝ) - 1) * Real.logb 2 3 :=
        mul_le_mul_of_nonneg_left hlog3.le (by nlinarith)
      nlinarith
    have hexp_nn : 0 ≤ ((b : ℝ) - 1) * Real.logb 2 3 / 4 := by nlinarith
    calc subgroupBoundConst 3 * (3 : ℝ) ^ ((b : ℝ) ^ 2 / 4)
        ≤ 4 * (3 : ℝ) ^ ((b : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg (by norm_num) _)
      _ = 2 * (2 * (3 : ℝ) ^ ((b : ℝ) ^ 2 / 4)) := by ring
      _ ≤ 2 * ((3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ ((b : ℝ) ^ 2 / 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      _ = 2 * (3 : ℝ) ^ (1 + (b : ℝ) ^ 2 / 4) := by rw [Real.rpow_add (by norm_num)]
      _ ≤ 2 * (3 : ℝ) ^ ((b : ℝ) * (((b : ℝ) - 1) * Real.logb 2 3 / 4)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
      _ = 2 * ((3 : ℝ) ^ b) ^ (((b : ℝ) - 1) * Real.logb 2 3 / 4) := by
          rw [← Real.rpow_natCast (3 : ℝ) b, ← Real.rpow_mul (by norm_num)]
      _ ≤ 2 * (r : ℝ) ^ (((b : ℝ) - 1) * Real.logb 2 3 / 4) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hr729 hexp_nn) (by norm_num)

private lemma two_factor_bound_of_odd_dvd {r d : ℕ} {c : ℝ} (hr : 0 < r)
    (hd : d ∣ r) (hodd : Odd d) (hinv : (r : ℝ)⁻¹ ≤ c)
    (h2 : ∀ a, 1 ≤ a → d * 2 ^ a ≤ r →
      subgroupBoundS 2 a ≤ c * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4)) :
    (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors ∩ {2}, ((r : ℝ) * subgroupBoundS p (r.factorization p))) ≤
      c * ∏ p ∈ r.primeFactors ∩ {2},
        (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  by_cases h2mem : 2 ∈ r.primeFactors
  · have hinter : r.primeFactors ∩ {2} = {2} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h2mem, h⟩⟩
    rw [hinter, Finset.prod_singleton, Finset.prod_singleton, ← mul_assoc,
      inv_mul_cancel₀ hr0.ne', one_mul]
    set a := r.factorization 2
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2mem)
    have hnot2 : ¬ 2 ∣ d := by
      rintro ⟨k, hk⟩
      obtain ⟨m, hm⟩ := hodd
      omega
    have hcop : Nat.Coprime d (2 ^ a) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm.pow_right a
    have hmul_dvd : d * 2 ^ a ∣ r := hcop.mul_dvd_of_dvd_of_dvd hd (Nat.ordProj_dvd r 2)
    have hmul_le : d * 2 ^ a ≤ r := Nat.le_of_dvd hr hmul_dvd
    simpa only [Nat.cast_ofNat, mul_div_assoc] using h2 a ha hmul_le
  · have hinter : r.primeFactors ∩ {2} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hx, rfl⟩
      exact h2mem hx
    simp only [hinter, Finset.prod_empty, mul_one]
    exact hinv

/-- Every odd prime in `oddBadPrimes r` belongs to `{3, 5, 7, 11, 13, 17, 19, 23}` whenever
$r \ge 19$ and ($3^3 \mid r \to 68 \le r$). -/
theorem oddBadPrimes_subset_small {r : ℕ} (hr : 19 ≤ r) (h33 : 3 ^ 3 ∣ r → 68 ≤ r) :
    oddBadPrimes r ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
  intro q hqI
  obtain ⟨hq_pf, hq2, hgt⟩ := mem_oddBadPrimes_iff.mp hqI
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hb : 1 ≤ r.factorization q :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq_pf)
  have hdvd_q : q ^ r.factorization q ∣ r := Nat.ordProj_dvd r q
  have hcop_q : q.Coprime (r / q ^ r.factorization q) := Nat.coprime_ordCompl hq (by omega)
  exact (odd_prime_factor_le_two_mul_rpow hq hb hr hdvd_q hcop_q hgt hq2 fun hq3 hb3 ↦ by
    apply h33; rwa [hb3, hq3] at hdvd_q).1

/-- Weighted analytic upper bound on `subgroupProdBound r` factored over `oddBadPrimes r`:
allows any nonnegative per-prime multiplier `w q` replacing the default factor `2` on each
$q \in \mathrm{oddBadPrimes}(r)$. -/
theorem subgroupProdBound_le_oddBadPrimes_weighted {r d : ℕ} {c : ℝ} {w : ℕ → ℝ}
    (hc_pos : 0 ≤ c) (hr : 19 ≤ r) (hd : d ∣ r) (hodd : Odd d) (hinv : (r : ℝ)⁻¹ ≤ c)
    (h2 : ∀ a, 1 ≤ a → d * 2 ^ a ≤ r →
      subgroupBoundS 2 a ≤ c * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4))
    (hw_nn : ∀ q ∈ oddBadPrimes r, 0 ≤ w q)
    (hw : ∀ q ∈ oddBadPrimes r,
      (r : ℝ) * subgroupBoundS q (r.factorization q) ≤
        w q * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4) *
          (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4))) :
    subgroupProdBound r ≤
      c * (∏ q ∈ oddBadPrimes r, w q) *
        (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 +
          ∑ q ∈ oddBadPrimes r, (1 - Real.logb 2 (q : ℝ) / 4)) := by
  have hr_pos : 0 < r := by omega
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  set I := oddBadPrimes r
  have hI_sub_pf : I ⊆ r.primeFactors := oddBadPrimes_subset_primeFactors r
  let S2 := r.primeFactors ∩ {2}
  have hdisj_I_S2 : Disjoint I S2 := by
    rw [Finset.disjoint_left]
    intro q hqI hqS2
    exact (mem_oddBadPrimes_iff.mp hqI).2.1 (Finset.mem_singleton.mp (Finset.mem_inter.mp hqS2).2)
  have hU_sub : I ∪ S2 ⊆ r.primeFactors :=
    Finset.union_subset hI_sub_pf Finset.inter_subset_left
  let Rgood := r.primeFactors \ (I ∪ S2)
  have hprod_split :
      ∏ p ∈ r.primeFactors, ((r : ℝ) * subgroupBoundS p (r.factorization p)) =
        (∏ p ∈ S2, ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ p ∈ I, ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p))) := by
    rw [← Finset.prod_union hdisj_I_S2.symm, Finset.union_comm S2 I,
      ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU_sub]
  have hgood_le : ∀ p ∈ Rgood,
      (r : ℝ) * subgroupBoundS p (r.factorization p) ≤
        (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
    intro p hp
    have hp_pf : p ∈ r.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hp_notU : p ∉ I ∪ S2 := (Finset.mem_sdiff.mp hp).2
    have hp2 : p ≠ 2 := fun h ↦
      hp_notU (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp_pf, Finset.mem_singleton.mpr h⟩))
    have hp_notI : p ∉ I := fun h ↦ hp_notU (Finset.mem_union_left _ h)
    have hnot : ¬ (p : ℝ) ^ ((r.factorization p : ℝ) * Real.logb 2 (r : ℝ) / 4) <
        (r : ℝ) * subgroupBoundS p (r.factorization p) := fun hlt ↦
      hp_notI (mem_oddBadPrimes_iff.mpr ⟨hp_pf, hp2, hlt⟩)
    simpa only [mul_div_assoc] using not_lt.mp hnot
  have hI_prod :
      ∏ q ∈ I, ((r : ℝ) * subgroupBoundS q (r.factorization q)) ≤
        (∏ q ∈ I, w q) * (r : ℝ) ^ (∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4)) *
          ∏ q ∈ I, (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
    calc ∏ q ∈ I, ((r : ℝ) * subgroupBoundS q (r.factorization q))
        ≤ ∏ q ∈ I, (w q * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4) *
            (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4))) := by
          refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) hw
          exact mul_nonneg hr0.le
            (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (hI_sub_pf hq)).two_le _).le
      _ = (∏ q ∈ I, (w q * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4))) *
            ∏ q ∈ I, (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) :=
          Finset.prod_mul_distrib
      _ = (∏ q ∈ I, w q) * (r : ℝ) ^ (∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4)) *
            ∏ q ∈ I, (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
          rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos hr0]
  have hR_prod :
      ∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p)) ≤
        ∏ p ∈ Rgood, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hgood_le
    exact mul_nonneg hr0.le
      (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le _).le
  have hS2_le := two_factor_bound_of_odd_dvd hr_pos hd hodd hinv h2
  have hprod_all_rpow :
      (∏ p ∈ S2, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
        (∏ q ∈ I, (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
        (∏ p ∈ Rgood, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) =
      (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) := by
    rw [← Finset.prod_union hdisj_I_S2.symm, Finset.union_comm S2 I,
      prod_rpow_factorization_sdiff hr_pos hU_sub]
  have hI_nn : 0 ≤ ∏ q ∈ I, ((r : ℝ) * subgroupBoundS q (r.factorization q)) :=
    Finset.prod_nonneg fun q hq ↦
      mul_nonneg hr0.le
        (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (hI_sub_pf hq)).two_le _).le
  have hR_nn : 0 ≤ ∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p)) :=
    Finset.prod_nonneg fun p hp ↦
      mul_nonneg hr0.le
        (subgroupBoundS_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le _).le
  have hW_nn : 0 ≤ ∏ q ∈ I, w q := Finset.prod_nonneg hw_nn
  have hS2_rhs_nn :
      0 ≤ c * ∏ p ∈ S2, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4)) :=
    mul_nonneg hc_pos (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hI_rhs_nn :
      0 ≤ (∏ q ∈ I, w q) * (r : ℝ) ^ (∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4)) *
        ∏ q ∈ I, (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) :=
    mul_nonneg (mul_nonneg hW_nn (Real.rpow_nonneg hr0.le _))
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc subgroupProdBound r
      = ((r : ℝ)⁻¹ * ∏ p ∈ S2, ((r : ℝ) * subgroupBoundS p (r.factorization p))) *
          (∏ q ∈ I, ((r : ℝ) * subgroupBoundS q (r.factorization q))) *
          (∏ p ∈ Rgood, ((r : ℝ) * subgroupBoundS p (r.factorization p))) := by
        rw [subgroupProdBound_def, hprod_split]; ring
    _ ≤ (c * ∏ p ∈ S2, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
          ((∏ q ∈ I, w q) * (r : ℝ) ^ (∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4)) *
            ∏ q ∈ I, (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4))) *
          (∏ p ∈ Rgood, (p : ℝ) ^ ((r.factorization p : ℝ) * (Real.logb 2 (r : ℝ) / 4))) :=
        mul_le_mul (mul_le_mul hS2_le hI_prod hI_nn hS2_rhs_nn) hR_prod hR_nn
          (mul_nonneg hS2_rhs_nn hI_rhs_nn)
    _ = c * (∏ q ∈ I, w q) *
          ((r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) *
            (r : ℝ) ^ (∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4))) := by
        rw [← hprod_all_rpow]; ring
    _ = c * (∏ q ∈ I, w q) *
          (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4)) := by
        rw [Real.rpow_add hr0]

/-- Uniform per-prime factor bound `w q = 2` for every $q \in \mathrm{oddBadPrimes}(r)$. -/
theorem oddBadPrimes_factor_le_two {r q : ℕ} (hr : 19 ≤ r) (h33 : 3 ^ 3 ∣ r → 68 ≤ r)
    (hq : q ∈ oddBadPrimes r) :
    (r : ℝ) * subgroupBoundS q (r.factorization q) ≤
      2 * (r : ℝ) ^ (1 - Real.logb 2 (q : ℝ) / 4) *
        (q : ℝ) ^ ((r.factorization q : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
  obtain ⟨hq_pf, hq2, hgt⟩ := mem_oddBadPrimes_iff.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hb : 1 ≤ r.factorization q :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq_pf)
  have hdvd_q : q ^ r.factorization q ∣ r := Nat.ordProj_dvd r q
  have hcop_q : q.Coprime (r / q ^ r.factorization q) := Nat.coprime_ordCompl hqp (by omega)
  have hres := odd_prime_factor_le_two_mul_rpow hqp hb hr hdvd_q hcop_q hgt hq2 fun hq3 hb3 ↦ by
    apply h33; rwa [hb3, hq3] at hdvd_q
  simpa only [mul_div_assoc] using hres.2

/-- Specialization of `subgroupProdBound_le_oddBadPrimes_weighted` with uniform weight `w ≡ 2`. -/
theorem subgroupProdBound_le_oddBadPrimes {r d : ℕ} {c : ℝ}
    (hc_pos : 0 ≤ c) (hr : 19 ≤ r) (hd : d ∣ r) (hodd : Odd d) (hinv : (r : ℝ)⁻¹ ≤ c)
    (h2 : ∀ a, 1 ≤ a → d * 2 ^ a ≤ r →
      subgroupBoundS 2 a ≤ c * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4))
    (h33 : 3 ^ 3 ∣ r → 68 ≤ r) :
    subgroupProdBound r ≤
      c * (2 : ℝ) ^ (oddBadPrimes r).card *
        (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 +
          ∑ q ∈ oddBadPrimes r, (1 - Real.logb 2 (q : ℝ) / 4)) := by
  simpa only [Finset.prod_const] using
    subgroupProdBound_le_oddBadPrimes_weighted (w := fun _ ↦ 2) hc_pos hr hd hodd hinv h2
      (fun _ _ ↦ by norm_num) (fun q hq ↦ oddBadPrimes_factor_le_two hr h33 hq)

/-! ### Prime-weight sums over `{3, 5, 7, 11, 13, 17, 19, 23}` -/

private lemma sum_weight_le_filter_le_13 {I : Finset ℕ}
    (hI : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) :
    ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤
      ∑ q ∈ I.filter (· ≤ 13), (1 - Real.logb 2 (q : ℝ) / 4) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not I (· ≤ 13)
    (fun q ↦ 1 - Real.logb 2 (q : ℝ) / 4)).symm
  have hnonpos : ∑ q ∈ I.filter (fun q ↦ ¬ q ≤ 13), (1 - Real.logb 2 (q : ℝ) / 4) ≤ 0 := by
    refine Finset.sum_nonpos fun q hq ↦ ?_
    have hq_mem := hI (Finset.mem_filter.mp hq).1
    have hq_gt : 13 < q := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    obtain ⟨-, -, -, -, -, ⟨h17, -⟩, ⟨h19, -⟩, ⟨h23, -⟩⟩ := logb_two_prime_bounds
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | (rw [Nat.cast_ofNat]; linarith)
  linarith

/-- For every subset $I \subseteq \{3, 5, 7, 11, 13, 17, 19, 23\}$,
$\sum_{q \in I} (1 - \log_2(q) / 4) \le 1.5315$. -/
theorem sum_weight_le_15315 {I : Finset ℕ}
    (hI : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) :
    ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ 1.5315 := by
  refine (sum_weight_le_filter_le_13 hI).trans (sum_one_sub_logb_div_four_le ?_)
  intro q hq
  have hq_mem := hI (Finset.mem_filter.mp hq).1
  have hq_le : q ≤ 13 := (Finset.mem_filter.mp hq).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
  omega

/-- For every $3$-free subset $I \subseteq \{3, 5, 7, 11, 13, 17, 19, 23\}$,
$\sum_{q \in I} (1 - \log_2(q) / 4) \le 0.9278$. -/
theorem sum_weight_le_09278 {I : Finset ℕ}
    (hI : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (h3 : 3 ∉ I) :
    ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ 0.9278 := by
  refine (sum_weight_le_filter_le_13 hI).trans (sum_one_sub_logb_div_four_le_09278 ?_)
  intro q hq
  have hq_in : q ∈ I := (Finset.mem_filter.mp hq).1
  have hq_mem := hI hq_in
  have hq_le : q ≤ 13 := (Finset.mem_filter.mp hq).2
  have hq3 : q ≠ 3 := fun h ↦ h3 (h ▸ hq_in)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
  omega

/-- For any $4$-element subset $I \subseteq \{3, 5, 7, 11, 13, 17, 19, 23\}$ containing $19$,
$\sum_{q \in I} (1 - \log_2(q) / 4) \le 1.5315 - 0.27$. -/
theorem sum_weight_le_of_missing_two {I : Finset ℕ}
    (hI : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (h19 : 19 ∈ I) (hcard : I.card = 4) :
    ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ 1.5315 - 0.27 := by
  have hsplit : ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) =
      (1 - Real.logb 2 (19 : ℝ) / 4) +
        ∑ q ∈ I.erase 19, (1 - Real.logb 2 (q : ℝ) / 4) := by
    rw [← Finset.add_sum_erase _ _ h19, Nat.cast_ofNat]
  rw [hsplit]
  have h19_lo : 4.24792 < Real.logb 2 19 := logb_two_prime_bounds.2.2.2.2.2.2.1.1
  have hI'_sub : I.erase 19 ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
    (Finset.erase_subset 19 I).trans hI
  let S := (I.erase 19).filter (· ≤ 13)
  have hS_sub : S ⊆ ({3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq
    have hq_mem := hI'_sub (Finset.mem_filter.mp hq).1
    have hq_le : q ≤ 13 := (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
    omega
  have hS_card : S.card ≤ 3 := by
    calc S.card ≤ (I.erase 19).card := Finset.card_filter_le _ _
      _ = 3 := by rw [Finset.card_erase_of_mem h19, hcard]
  let M := ({3, 5, 7, 11, 13} : Finset ℕ) \ S
  have hM_card : 2 ≤ M.card := by
    have h5 : ({3, 5, 7, 11, 13} : Finset ℕ).card = 5 := by decide
    have hadd : M.card + S.card = ({3, 5, 7, 11, 13} : Finset ℕ).card :=
      Finset.card_sdiff_add_card_eq_card hS_sub
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
  have hM_sum : (0.209 : ℝ) ≤ ∑ q ∈ M, (1 - Real.logb 2 (q : ℝ) / 4) := by
    have hterm_ge : ∀ q ∈ M, q ≠ 13 → (0.135 : ℝ) ≤ 1 - Real.logb 2 (q : ℝ) / 4 := by
      intro q hq hq13
      have hq5 := (Finset.mem_sdiff.mp hq).1
      obtain ⟨⟨-, h3⟩, ⟨-, h5⟩, ⟨-, h7⟩, ⟨-, h11⟩, -⟩ := logb_two_prime_bounds
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq5
      rcases hq5 with rfl | rfl | rfl | rfl | rfl <;>
        first | contradiction | (rw [Nat.cast_ofNat]; linarith)
    have hterm_nn : ∀ q ∈ M, (0.074 : ℝ) ≤ 1 - Real.logb 2 (q : ℝ) / 4 := by
      intro q hq
      by_cases hq13 : q = 13
      · subst hq13
        have h13 := logb_two_prime_bounds.2.2.2.2.1.2
        rw [Nat.cast_ofNat]; linarith
      · linarith [hterm_ge q hq hq13]
    have hab_sub : ({a, b} : Finset ℕ) ⊆ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2sum : (0.209 : ℝ) ≤ ∑ q ∈ ({a, b} : Finset ℕ), (1 - Real.logb 2 (q : ℝ) / 4) := by
      rw [Finset.sum_pair hab]
      by_cases ha13 : a = 13
      · have hb13 : b ≠ 13 := fun h ↦ hab (ha13.trans h.symm)
        linarith [hterm_nn a ha, hterm_ge b hb hb13]
      · linarith [hterm_ge a ha ha13, hterm_nn b hb]
    exact h2sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hab_sub fun q hq _ ↦
      by linarith [hterm_nn q hq])
  have hall_le : ∑ q ∈ ({3, 5, 7, 11, 13} : Finset ℕ), (1 - Real.logb 2 (q : ℝ) / 4) ≤ 1.5315 :=
    sum_one_sub_logb_div_four_le (by decide)
  have hSM_eq : ∑ q ∈ S, (1 - Real.logb 2 (q : ℝ) / 4) +
      ∑ q ∈ M, (1 - Real.logb 2 (q : ℝ) / 4) =
      ∑ q ∈ ({3, 5, 7, 11, 13} : Finset ℕ), (1 - Real.logb 2 (q : ℝ) / 4) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
  have hI'_le := sum_weight_le_filter_le_13 hI'_sub
  linarith

/-- For any $3$-free $4$-element subset $I \subseteq \{3, 5, 7, 11, 13, 17, 19, 23\}$ containing
$19$, $\sum_{q \in I} (1 - \log_2(q) / 4) \le 0.9278 - 0.136$. -/
theorem sum_weight_le_of_missing_one_three_free {I : Finset ℕ}
    (hI : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (h3 : 3 ∉ I)
    (h19 : 19 ∈ I) (hcard : I.card = 4) :
    ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ 0.9278 - 0.136 := by
  have hsplit : ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) =
      (1 - Real.logb 2 (19 : ℝ) / 4) +
        ∑ q ∈ I.erase 19, (1 - Real.logb 2 (q : ℝ) / 4) := by
    rw [← Finset.add_sum_erase _ _ h19, Nat.cast_ofNat]
  rw [hsplit]
  have h19_lo : 4.24792 < Real.logb 2 19 := logb_two_prime_bounds.2.2.2.2.2.2.1.1
  have hI'_sub : I.erase 19 ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
    (Finset.erase_subset 19 I).trans hI
  let S := (I.erase 19).filter (· ≤ 13)
  have hS_sub : S ⊆ ({5, 7, 11, 13} : Finset ℕ) := by
    intro q hq
    have hq_in : q ∈ I := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
    have hq_mem := hI hq_in
    have hq_le : q ≤ 13 := (Finset.mem_filter.mp hq).2
    have hq3 : q ≠ 3 := fun h ↦ h3 (h ▸ hq_in)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
    omega
  have hS_card : S.card ≤ 3 := by
    calc S.card ≤ (I.erase 19).card := Finset.card_filter_le _ _
      _ = 3 := by rw [Finset.card_erase_of_mem h19, hcard]
  let M := ({5, 7, 11, 13} : Finset ℕ) \ S
  have hM_nonempty : M.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard4 : ({5, 7, 11, 13} : Finset ℕ).card = 4 := by decide
    have hadd : M.card + S.card = ({5, 7, 11, 13} : Finset ℕ).card :=
      Finset.card_sdiff_add_card_eq_card hS_sub
    rw [hemp, Finset.card_empty, zero_add] at hadd
    omega
  obtain ⟨a, ha⟩ := hM_nonempty
  have hM_sum : (0.0748 : ℝ) ≤ ∑ q ∈ M, (1 - Real.logb 2 (q : ℝ) / 4) := by
    have hterm_ge : ∀ q ∈ M, (0.0748 : ℝ) ≤ 1 - Real.logb 2 (q : ℝ) / 4 := by
      intro q hq
      have hq4 := (Finset.mem_sdiff.mp hq).1
      obtain ⟨-, ⟨-, h5⟩, ⟨-, h7⟩, ⟨-, h11⟩, ⟨-, h13⟩, -⟩ := logb_two_prime_bounds
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq4
      rcases hq4 with rfl | rfl | rfl | rfl <;> (rw [Nat.cast_ofNat]; linarith)
    calc (0.0748 : ℝ)
        ≤ 1 - Real.logb 2 (a : ℝ) / 4 := hterm_ge a ha
      _ = ∑ q ∈ ({a} : Finset ℕ), (1 - Real.logb 2 (q : ℝ) / 4) := by simp
      _ ≤ ∑ q ∈ M, (1 - Real.logb 2 (q : ℝ) / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr ha)
            fun q hq _ ↦ by linarith [hterm_ge q hq]
  have hall_le : ∑ q ∈ ({5, 7, 11, 13} : Finset ℕ), (1 - Real.logb 2 (q : ℝ) / 4) ≤ 0.9278 :=
    sum_one_sub_logb_div_four_le_09278 (by decide)
  have hSM_eq : ∑ q ∈ S, (1 - Real.logb 2 (q : ℝ) / 4) +
      ∑ q ∈ M, (1 - Real.logb 2 (q : ℝ) / 4) =
      ∑ q ∈ ({5, 7, 11, 13} : Finset ℕ), (1 - Real.logb 2 (q : ℝ) / 4) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
  have hI'_le := sum_weight_le_filter_le_13 hI'_sub
  linarith

end Papers.arxiv_2210_02972
