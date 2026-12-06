module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On a curious integer
   sequence", arXiv:2204.10136v1, https://arxiv.org/abs/2204.10136. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2204_10136.ValuationAndInversion

import Mathlib.NumberTheory.ZetaValues

/-!
# Remarks, Asymptotic Behavior, and Open-Problem Counterexamples

This module formalizes Section 3 (Remarks and open problems) of Bakir Farhi's paper *On a
curious integer sequence* (`arXiv:2204.10136v1`):

1. **Section 3.1, Remark 1**: sign identities $s(n, 1) = (-1)^{n-1}(n-1)!$ ($n \ge 1$),
   $\mathrm{sgn}(G_{2\ell}) = (-1)^\ell$ ($\ell \ge 1$), and
   $\mathrm{sgn}(s(n, k)) = (-1)^{n+k}$ ($1 \le k \le n$), yielding the alternating-sign
   expansion
   $a_n = (n - 1)! + \sum_{1 \le \ell \le n/2} (-1)^{\ell - 1} \lvert G_{2\ell} s(n, 2\ell) \rvert$
   for all $n \ge 1$, together with a disproof at $n = 0$ documenting the missing $n \ge 1$ guard
   in the source equation.
2. **Section 3.1, Remark 2**: asymptotic equivalences
   $\sum_{k=1}^n \frac{2^k}{k} \sim_{+\infty} \frac{2^{n+1}}{n}$ and
   $a_n \sim_{+\infty} 2 \cdot (n - 1)!$.
3. **Section 3.2, Open Problem 2**: counterexample at $n = 2$ showing that
   $\vartheta_p(\sum_{k=1}^n \frac{p^k}{k}) \ge s_p(n)$ fails for every odd prime $p > 2$.

## Main declarations

- `Papers.arxiv_2204_10136.signedStirlingFirst_one_right_of_pos`,
  `Papers.arxiv_2204_10136.neg_one_pow_mul_genocchiNumber_two_mul_pos`,
  `Papers.arxiv_2204_10136.sign_genocchiInt_two_mul`,
  `Papers.arxiv_2204_10136.neg_one_pow_mul_signedStirlingFirst_pos`,
  `Papers.arxiv_2204_10136.sign_signedStirlingFirst_of_pos`: exact sign formulas in Remark 1
- `Papers.arxiv_2204_10136.aSeq_eq_factorial_add_sum_abs_of_pos`,
  `Papers.arxiv_2204_10136.aInt_eq_factorial_add_sum_abs_of_pos`: repaired Remark 1 expansion
  for all $n \ge 1$
- `Papers.arxiv_2204_10136.remark_one_formula_false_at_zero`,
  `Papers.arxiv_2204_10136.not_forall_aSeq_eq_factorial_add_sum_abs`: counterexample showing
  Remark 1's displayed formula fails at $n = 0$
- `Papers.arxiv_2204_10136.tendsto_aSeq_div_two_mul_factorial_sub_one`,
  `Papers.arxiv_2204_10136.isEquivalent_aSeq_two_mul_factorial_sub_one`,
  `Papers.arxiv_2204_10136.isEquivalent_sum_two_pow_div_two_pow_succ_div`: Remark 2 asymptotic
  equivalences $a_n \sim_{+\infty} 2(n - 1)!$ and
  $\sum_{k=1}^n \frac{2^k}{k} \sim_{+\infty} \frac{2^{n+1}}{n}$
- `Papers.arxiv_2204_10136.not_padicValRat_ge_digit_sum_of_odd_prime`,
  `Papers.arxiv_2204_10136.not_forall_padicValRat_ge_digit_sum_of_odd_prime`: Open Problem 2
  refutation (counterexample at $n = 2$) for every prime $p > 2$

## Source correspondence

- `main.tex` (`arXiv:2204.10136v1`):
  - Section 3.1, Remark 1, Eq. (3.1) (`main.tex:290-293`):
    `signedStirlingFirst_one_right_of_pos`, `neg_one_pow_mul_genocchiNumber_two_mul_pos`,
    `sign_genocchiInt_two_mul`, `neg_one_pow_mul_signedStirlingFirst_pos`,
    `sign_signedStirlingFirst_of_pos`, `aSeq_eq_factorial_add_sum_abs_of_pos`,
    `aInt_eq_factorial_add_sum_abs_of_pos`, `remark_one_formula_false_at_zero`,
    `not_forall_aSeq_eq_factorial_add_sum_abs`
  - Section 3.1, Remark 2, Eq. (3.2) (`main.tex:294-297`):
    `tendsto_aSeq_div_two_mul_factorial_sub_one`, `isEquivalent_aSeq_two_mul_factorial_sub_one`,
    `isEquivalent_sum_two_pow_div_two_pow_succ_div`
  - Section 3.2, Open Problem 2 (`main.tex:305-309`):
    `not_padicValRat_ge_digit_sum_of_odd_prime`, `not_forall_padicValRat_ge_digit_sum_of_odd_prime`
-/

public section

namespace Papers.arxiv_2204_10136

open Filter Finset
open scoped Topology

/-! ### Section 3.1, Remark 1: Alternating-sign expansion and $n = 0$ boundary check -/

section RemarkOne

/-- First-column evaluation $s(n, 1) = (-1)^{n - 1} (n - 1)!$ for all $n \ge 1$. -/
theorem signedStirlingFirst_one_right_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.signedStirlingFirst n 1 = (-1 : ℤ) ^ (n - 1) * ((n - 1).factorial : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using Nat.signedStirlingFirst_one_right m

/-- Sign of even-index Bernoulli numbers: $(-1)^{\ell + 1} B_{2\ell} > 0$ for all $\ell \ge 1$. -/
theorem neg_one_pow_mul_bernoulli_two_mul_pos {l : ℕ} (hl : 1 ≤ l) :
    0 < (-1 : ℚ) ^ (l + 1) * bernoulli (2 * l) := by
  have hl0 : l ≠ 0 := by omega
  have hzeta := hasSum_zeta_nat hl0
  have hsum_pos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * l) := by
    refine hzeta.summable.tsum_pos (fun n ↦ by positivity) 1 ?_
    simp
  rw [hzeta.tsum_eq] at hsum_pos
  have hfac_pos : (0 : ℝ) < ((2 * l).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum_pos :
      0 < (-1 : ℝ) ^ (l + 1) * (2 : ℝ) ^ (2 * l - 1) * Real.pi ^ (2 * l) *
        (bernoulli (2 * l) : ℝ) :=
    (div_pos_iff_of_pos_right hfac_pos).mp hsum_pos
  have hcoeff_pos : 0 < (2 : ℝ) ^ (2 * l - 1) * Real.pi ^ (2 * l) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hprod :
      (-1 : ℝ) ^ (l + 1) * (2 : ℝ) ^ (2 * l - 1) * Real.pi ^ (2 * l) * (bernoulli (2 * l) : ℝ) =
        ((2 : ℝ) ^ (2 * l - 1) * Real.pi ^ (2 * l)) *
          ((-1 : ℝ) ^ (l + 1) * (bernoulli (2 * l) : ℝ)) := by ring
  rw [hprod] at hnum_pos
  have hr : 0 < (-1 : ℝ) ^ (l + 1) * (bernoulli (2 * l) : ℝ) :=
    pos_of_mul_pos_right hnum_pos hcoeff_pos.le
  exact_mod_cast hr

/-- Sign of even-index Genocchi numbers (`Remark 1`): $(-1)^\ell G_{2\ell} > 0$ for all
$\ell \ge 1$. -/
theorem neg_one_pow_mul_genocchiNumber_two_mul_pos {l : ℕ} (hl : 1 ≤ l) :
    0 < (-1 : ℚ) ^ l * genocchiNumber (2 * l) := by
  rw [genocchiNumber_eq_mul_bernoulli]
  have hB := neg_one_pow_mul_bernoulli_two_mul_pos hl
  have h2l : (1 : ℚ) < (2 : ℚ) ^ (2 * l) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 0 < 2 * ((2 : ℚ) ^ (2 * l) - 1) := by linarith
  have heq : (-1 : ℚ) ^ l * (2 * (1 - (2 : ℚ) ^ (2 * l)) * bernoulli (2 * l)) =
      (2 * ((2 : ℚ) ^ (2 * l) - 1)) * ((-1 : ℚ) ^ (l + 1) * bernoulli (2 * l)) := by
    rw [pow_succ']
    ring
  rw [heq]
  exact mul_pos hfactor hB

private lemma sign_eq_neg_one_pow_of_pos {x : ℤ} {m : ℕ} (h : 0 < (-1 : ℤ) ^ m * x) :
    x.sign = (-1 : ℤ) ^ m := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, one_mul] at h
    rw [hm.neg_one_pow, Int.sign_eq_one_of_pos h]
  · rw [hm.neg_one_pow, neg_one_mul, neg_pos] at h
    rw [hm.neg_one_pow, Int.sign_eq_neg_one_of_neg h]

/-- Sign identity in **Section 3.1, Remark 1**:
$\mathrm{sgn}(G_{2\ell}) = (-1)^\ell$ for all $\ell \ge 1$. -/
theorem sign_genocchiInt_two_mul {l : ℕ} (hl : 1 ≤ l) :
    (genocchiInt (2 * l)).sign = (-1 : ℤ) ^ l := by
  have hpos : (0 : ℚ) < (-1 : ℚ) ^ l * (genocchiInt (2 * l) : ℚ) := by
    rw [genocchiInt_cast]
    exact neg_one_pow_mul_genocchiNumber_two_mul_pos hl
  exact sign_eq_neg_one_pow_of_pos (by exact_mod_cast hpos)

private lemma stirlingFirst_pos_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne k (n + 1) with rfl | hne
    · rw [Nat.stirlingFirst_self]
      norm_num
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      cases j with
      | zero =>
        rw [Nat.stirlingFirst_one_right]
        exact Nat.factorial_pos _
      | succ j =>
        rw [Nat.stirlingFirst_succ_succ]
        have hpos : 0 < Nat.stirlingFirst n (j + 1) := ih (by omega) (by omega)
        omega

/-- Sign of signed Stirling numbers of the first kind (`Remark 1`):
$(-1)^{n + k} s(n, k) > 0$ whenever $1 \le k \le n$. -/
theorem neg_one_pow_mul_signedStirlingFirst_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < (-1 : ℤ) ^ (n + k) * Nat.signedStirlingFirst n k := by
  rw [Nat.signedStirlingFirst_def, ← mul_assoc, ← pow_add]
  have hexp : n + k + (n - k) = 2 * n := by omega
  rw [hexp, pow_mul, neg_one_sq, one_pow, one_mul]
  exact Nat.cast_pos.mpr (stirlingFirst_pos_of_le hk hkn)

/-- Sign identity in **Section 3.1, Remark 1**:
$\mathrm{sgn}(s(n, k)) = (-1)^{n + k}$ whenever $1 \le k \le n$. -/
theorem sign_signedStirlingFirst_of_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.signedStirlingFirst n k).sign = (-1 : ℤ) ^ (n + k) :=
  sign_eq_neg_one_pow_of_pos (neg_one_pow_mul_signedStirlingFirst_pos hk hkn)

/-- **Section 3.1, Remark 1** (repaired for $n \ge 1$): for every positive integer $n \ge 1$,
$a_n = (n - 1)! + \sum_{1 \le \ell \le n/2} (-1)^{\ell - 1} \lvert G_{2\ell} s(n, 2\ell) \rvert$. -/
theorem aSeq_eq_factorial_add_sum_abs_of_pos {n : ℕ} (hn : 1 ≤ n) :
    aSeq n =
      ((n - 1).factorial : ℚ) +
        ∑ l ∈ Finset.Icc 1 (n / 2),
          (-1 : ℚ) ^ (l - 1) *
            |genocchiNumber (2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)| := by
  rw [aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [genocchiNumber_zero, zero_mul, zero_add]
  have h1_mem : 1 ∈ Finset.Ico 1 n.succ := Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ hn⟩
  rw [← Finset.add_sum_erase _ _ h1_mem, mul_add]
  have hterm1 :
      (-1 : ℚ) ^ (n - 1) * (genocchiNumber 1 * (Nat.signedStirlingFirst n 1 : ℚ)) =
        ((n - 1).factorial : ℚ) := by
    rw [genocchiNumber_one, signedStirlingFirst_one_right_of_pos hn]
    push_cast
    rw [one_mul, ← mul_assoc, ← sq, ← pow_mul, mul_comm (n - 1) 2, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [hterm1]
  congr 1
  rw [Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not ((Finset.Ico 1 n.succ).erase 1) Even]
  have hodd_zero :
      ∑ k ∈ ((Finset.Ico 1 n.succ).erase 1).filter (fun k ↦ ¬ Even k),
        (-1 : ℚ) ^ (n - 1) * (genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico] at hk
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk.2
    have hk1 : 1 < k := by omega
    rw [genocchiNumber_eq_zero_of_odd hk_odd hk1, zero_mul, mul_zero]
  rw [hodd_zero, add_zero]
  symm
  refine Finset.sum_bij (fun l _ ↦ 2 * l) ?_ ?_ ?_ ?_
  · intro l hl
    have hl' := Finset.mem_Icc.mp hl
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega, by omega⟩, even_two_mul l⟩
  · intro l₁ _ l₂ _ h
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico] at hk
    obtain ⟨l, rfl⟩ := hk.2
    exact ⟨l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, two_mul l⟩
  · intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have hG : 0 < (-1 : ℚ) ^ l * genocchiNumber (2 * l) :=
      neg_one_pow_mul_genocchiNumber_two_mul_pos hl'.1
    have hS : (0 : ℚ) < (-1 : ℚ) ^ (n + 2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ) := by
      exact_mod_cast neg_one_pow_mul_signedStirlingFirst_pos (by omega) (by omega)
    have hprod_pos :
        0 < ((-1 : ℚ) ^ l * genocchiNumber (2 * l)) *
          ((-1 : ℚ) ^ (n + 2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)) :=
      mul_pos hG hS
    have habs :
        |genocchiNumber (2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)| =
          ((-1 : ℚ) ^ l * genocchiNumber (2 * l)) *
            ((-1 : ℚ) ^ (n + 2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)) := by
      rw [← abs_of_pos hprod_pos]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs]
    have hsign : (-1 : ℚ) ^ (l - 1) * ((-1 : ℚ) ^ l * (-1 : ℚ) ^ (n + 2 * l)) =
        (-1 : ℚ) ^ (n - 1) := by
      rw [← pow_add, ← pow_add]
      have hl1 : 1 ≤ l := hl'.1
      have hdiff : l - 1 + (l + (n + 2 * l)) = (n - 1) + 2 * (2 * l) := by omega
      rw [hdiff, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    calc
      (-1 : ℚ) ^ (l - 1) *
          (((-1 : ℚ) ^ l * genocchiNumber (2 * l)) *
            ((-1 : ℚ) ^ (n + 2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)))
          = ((-1 : ℚ) ^ (l - 1) * ((-1 : ℚ) ^ l * (-1 : ℚ) ^ (n + 2 * l))) *
              (genocchiNumber (2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)) := by ring
      _ = (-1 : ℚ) ^ (n - 1) *
            (genocchiNumber (2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)) := by rw [hsign]

/-- Integer form of **Section 3.1, Remark 1** for every $n \ge 1$:
$a_n = (n - 1)! + \sum_{1 \le \ell \le n/2} (-1)^{\ell - 1} \lvert G_{2\ell} s(n, 2\ell) \rvert$
in $\mathbb{Z}$. -/
theorem aInt_eq_factorial_add_sum_abs_of_pos {n : ℕ} (hn : 1 ≤ n) :
    aInt n =
      ((n - 1).factorial : ℤ) +
        ∑ l ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ) ^ (l - 1) * |genocchiInt (2 * l) * Nat.signedStirlingFirst n (2 * l)| := by
  have hq := aSeq_eq_factorial_add_sum_abs_of_pos hn
  rw [← aInt_cast] at hq
  have hcast :
      ((n - 1).factorial : ℚ) +
          ∑ l ∈ Finset.Icc 1 (n / 2),
            (-1 : ℚ) ^ (l - 1) *
              |genocchiNumber (2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)| =
        ((((n - 1).factorial : ℤ) +
          ∑ l ∈ Finset.Icc 1 (n / 2),
            (-1 : ℤ) ^ (l - 1) *
              |genocchiInt (2 * l) * Nat.signedStirlingFirst n (2 * l)| : ℤ) : ℚ) := by
    push_cast
    simp only [genocchiInt_cast]
  rw [hcast] at hq
  exact_mod_cast hq

/-- Counterexample documenting the missing $n \ge 1$ condition in Section 3.1, Remark 1
(Eq. (3.1), `main.tex:291-293`): at $n = 0$, $a_0 = 0$ whereas the right-hand side evaluates to
$(0 - 1)! + 0 = 1$. -/
theorem remark_one_formula_false_at_zero :
    aSeq 0 ≠
      (((0 - 1).factorial : ℚ) +
        ∑ l ∈ Finset.Icc 1 (0 / 2),
          (-1 : ℚ) ^ (l - 1) *
            |genocchiNumber (2 * l) * (Nat.signedStirlingFirst 0 (2 * l) : ℚ)|) := by
  simp

/-- Refutation of the universal $\forall n \in \mathbb{N}$ form of Section 3.1, Remark 1
(Eq. (3.1), `main.tex:291-293`), witnessed at $n = 0$. -/
theorem not_forall_aSeq_eq_factorial_add_sum_abs :
    ¬ ∀ n : ℕ,
      aSeq n =
        ((n - 1).factorial : ℚ) +
          ∑ l ∈ Finset.Icc 1 (n / 2),
            (-1 : ℚ) ^ (l - 1) *
              |genocchiNumber (2 * l) * (Nat.signedStirlingFirst n (2 * l) : ℚ)| :=
  fun h ↦ remark_one_formula_false_at_zero (h 0)

end RemarkOne

/-! ### Section 3.1, Remark 2: Asymptotic equivalences -/

section RemarkTwo

private noncomputable def scaledRatio (n : ℕ) : ℝ :=
  (aSeq n : ℝ) / (2 * ((n - 1).factorial : ℝ))

private lemma scaledRatio_one : scaledRatio 1 = 1 / 2 := by
  have h1 : aSeq 1 = 1 := aSeq_values_le_twelve.2.1
  simp [scaledRatio, h1]

private lemma scaledRatio_succ {n : ℕ} (hn : 1 ≤ n) :
    scaledRatio (n + 1) = ((n : ℝ) + 1) / (2 * (n : ℝ)) * scaledRatio n + 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [scaledRatio, Nat.add_sub_cancel, aSeq_succ, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hmf]
  ring

private lemma abs_scaledRatio_sub_one_le_one {n : ℕ} (hn : 1 ≤ n) :
    |scaledRatio n - 1| ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [scaledRatio_one]
    norm_num
  | succ k hk ih =>
    rw [scaledRatio_succ hk]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff :
        ((k : ℝ) + 1) / (2 * (k : ℝ)) * scaledRatio k + 1 / 2 - 1 =
          ((k : ℝ) + 1) / (2 * (k : ℝ)) * (scaledRatio k - 1) + 1 / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    rw [hdiff]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [scaledRatio_one]
      norm_num
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have h1 : |((k : ℝ) + 1) / (2 * (k : ℝ)) * (scaledRatio k - 1) + 1 / (2 * (k : ℝ))| ≤
          ((k : ℝ) + 1) / (2 * (k : ℝ)) * |scaledRatio k - 1| + 1 / (2 * (k : ℝ)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by positivity : 0 < ((k : ℝ) + 1) / (2 * (k : ℝ))),
          abs_of_pos (by positivity : 0 < 1 / (2 * (k : ℝ)))]
      have h2 : ((k : ℝ) + 1) / (2 * (k : ℝ)) * |scaledRatio k - 1| + 1 / (2 * (k : ℝ)) ≤
          ((k : ℝ) + 1) / (2 * (k : ℝ)) * 1 + 1 / (2 * (k : ℝ)) := by
        gcongr
      have h3 : ((k : ℝ) + 1) / (2 * (k : ℝ)) * 1 + 1 / (2 * (k : ℝ)) ≤ 1 := by
        rw [mul_one, ← add_div, div_le_one (by positivity)]
        linarith
      linarith

private lemma abs_scaledRatio_sub_one_step {n : ℕ} (hn : 3 ≤ n) :
    |scaledRatio (n + 1) - 1| ≤ (2 / 3 : ℝ) * |scaledRatio n - 1| + 1 / (2 * (n : ℝ)) := by
  rw [scaledRatio_succ (by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff :
      ((n : ℝ) + 1) / (2 * (n : ℝ)) * scaledRatio n + 1 / 2 - 1 =
        ((n : ℝ) + 1) / (2 * (n : ℝ)) * (scaledRatio n - 1) + 1 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']
    ring
  rw [hdiff]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq : ((n : ℝ) + 1) / (2 * (n : ℝ)) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 : |((n : ℝ) + 1) / (2 * (n : ℝ)) * (scaledRatio n - 1) + 1 / (2 * (n : ℝ))| ≤
      ((n : ℝ) + 1) / (2 * (n : ℝ)) * |scaledRatio n - 1| + 1 / (2 * (n : ℝ)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) / (2 * (n : ℝ))),
      abs_of_pos (by positivity : 0 < 1 / (2 * (n : ℝ)))]
  have h2 : ((n : ℝ) + 1) / (2 * (n : ℝ)) * |scaledRatio n - 1| + 1 / (2 * (n : ℝ)) ≤
      (2 / 3 : ℝ) * |scaledRatio n - 1| + 1 / (2 * (n : ℝ)) := by
    gcongr
  exact h1.trans h2

/-- **Section 3.1, Remark 2**: $\lim_{n \to \infty} \frac{a_n}{2 \cdot (n - 1)!} = 1$. -/
theorem tendsto_aSeq_div_two_mul_factorial_sub_one :
    Tendsto (fun n : ℕ ↦ (aSeq n : ℝ) / (2 * ((n - 1).factorial : ℝ))) atTop (𝓝 1) := by
  change Tendsto scaledRatio atTop (𝓝 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 / ε)
  let N := max 3 N₀
  have hN3 : 3 ≤ N := le_max_left 3 N₀
  have hN_eps : 1 / (2 * (N : ℝ)) ≤ ε / 6 := by
    have hN_gt : 3 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 3 N₀))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h3 : 3 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have h_iter : ∀ m : ℕ, |scaledRatio (N + m) - 1| ≤ ε / 2 + (2 / 3 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero]
      linarith [abs_scaledRatio_sub_one_le_one (show 1 ≤ N by omega)]
    | succ m ih =>
      rw [← Nat.add_assoc]
      have hstep := abs_scaledRatio_sub_one_step (show 3 ≤ N + m by omega)
      have hNm_ge : 1 / (2 * ((N + m : ℕ) : ℝ)) ≤ 1 / (2 * (N : ℝ)) := by
        have hpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        refine one_div_le_one_div_of_le hpos ?_
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [pow_succ']
      linarith
  have h_pow : Tendsto (fun m : ℕ ↦ (2 / 3 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at h_pow
  obtain ⟨M, hM⟩ := h_pow (ε / 2) (by linarith)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, show (N + M) + m = N + (M + m) by omega]
  have hpow_lt : (2 / 3 : ℝ) ^ (M + m) < ε / 2 := by
    have h := hM (M + m) (Nat.le_add_right M m)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  linarith [h_iter (M + m)]

/-- **Section 3.1, Remark 2** (Eq. (3.2), `main.tex:295-297`):
$a_n \sim_{+\infty} 2 \cdot (n - 1)!$. -/
theorem isEquivalent_aSeq_two_mul_factorial_sub_one :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ (aSeq n : ℝ))
      (fun n : ℕ ↦ 2 * ((n - 1).factorial : ℝ)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_aSeq_div_two_mul_factorial_sub_one

/-- **Section 3.1, Remark 2**: $\sum_{k=1}^n \frac{2^k}{k} \sim_{+\infty} \frac{2^{n+1}}{n}$. -/
theorem isEquivalent_sum_two_pow_div_two_pow_succ_div :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ))
      (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / (n : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine tendsto_aSeq_div_two_mul_factorial_sub_one.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have haR := congrArg (Rat.cast (K := ℝ)) (aSeq_eq_factorial_div_two_pow_mul_sum (m + 1))
  push_cast at haR
  dsimp only [Pi.div_apply]
  simp only [Nat.add_sub_cancel, haR, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    pow_succ']
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [hm1, hmf, h2m]

end RemarkTwo

/-! ### Section 3.2, Open Problem 2: Counterexample at $n = 2$ for odd primes $p > 2$ -/

section OpenProblemTwo

/-- **Section 3.2, Open Problem 2**: for every prime $p > 2$, the naive $p$-adic generalization
$\vartheta_p(\sum_{k=1}^n \frac{p^k}{k}) \ge s_p(n)$ fails at $n = 2$, where
$\vartheta_p(\sum_{k=1}^2 \frac{p^k}{k}) = 1 < 2 = s_p(2)$. -/
theorem not_padicValRat_ge_digit_sum_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ (((p.digits 2).sum : ℤ) ≤
      padicValRat p (∑ k ∈ Finset.Icc (1 : ℕ) 2, (p : ℚ) ^ k / (k : ℚ))) := by
  have hfactp : Fact p.Prime := ⟨hp⟩
  have hdigits : (p.digits 2).sum = 2 := by
    rw [Nat.digits_of_two_le_of_pos hp2.le (by norm_num),
      Nat.mod_eq_of_lt hp2, Nat.div_eq_of_lt hp2, Nat.digits_zero]
    simp
  have hsum_eq :
      ∑ k ∈ Finset.Icc (1 : ℕ) 2, (p : ℚ) ^ k / (k : ℚ) =
        ((p : ℚ) * ((p : ℚ) + 2)) / 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    push_cast
    ring
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp2_ne : (p : ℚ) + 2 ≠ 0 := by positivity
  have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
  have hval : padicValRat p (∑ k ∈ Finset.Icc (1 : ℕ) 2, (p : ℚ) ^ k / (k : ℚ)) = 1 := by
    rw [hsum_eq, padicValRat.div (mul_ne_zero hp_ne hp2_ne) h2_ne,
      padicValRat.mul hp_ne hp2_ne]
    have hvp : padicValRat p (p : ℚ) = 1 := by
      rw [padicValRat_def, Rat.num_natCast, Rat.den_natCast]
      simp [padicValInt, Nat.multiplicity_self hp.one_lt]
    have hvp2 : padicValRat p ((p : ℚ) + 2) = 0 := by
      have hcast : (p : ℚ) + 2 = ((p + 2 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, padicValRat_def, Rat.num_natCast, Rat.den_natCast]
      simp only [padicValInt.of_nat, sub_eq_zero, Nat.cast_inj]
      have h1 : multiplicity p 1 = 0 := by simp
      rw [h1]
      refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
      have hdvd2 : p ∣ 2 := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
      exact absurd (Nat.le_of_dvd (by norm_num) hdvd2) (by omega)
    have hv2 : padicValRat p (2 : ℚ) = 0 := by
      have hcast : (2 : ℚ) = ((2 : ℕ) : ℚ) := rfl
      rw [hcast, padicValRat_def, Rat.num_natCast, Rat.den_natCast]
      simp only [padicValInt.of_nat, sub_eq_zero, Nat.cast_inj]
      have h1 : multiplicity p 1 = 0 := by simp
      rw [h1]
      refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
      exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
    rw [hvp, hvp2, hv2]
    ring
  rw [hdigits, hval]
  norm_num

/-- **Section 3.2, Open Problem 2**: for every odd prime $p > 2$, the universal $p$-adic
valuation inequality $\vartheta_p(\sum_{k=1}^n \frac{p^k}{k}) \ge s_p(n)$ ($\forall n \ge 1$)
is false (refuted at $n = 2$). -/
theorem not_forall_padicValRat_ge_digit_sum_of_odd_prime {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ((p.digits n).sum : ℤ) ≤
        padicValRat p (∑ k ∈ Finset.Icc 1 n, (p : ℚ) ^ k / (k : ℚ)) :=
  fun h ↦ not_padicValRat_ge_digit_sum_of_odd_prime hp hp2 (h 2 (by norm_num))

end OpenProblemTwo

end Papers.arxiv_2204_10136
