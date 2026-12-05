module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubham, "The 2-adic valuation of the general degree 2 polynomial in 2 variables",
arXiv:2203.02197 (2022-03-04), https://arxiv.org/abs/2203.02197,
DOI: 10.7546/nntdm.2023.29.4.737-751. Original paper copyright (c) 2022 Shubham, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.Padics.BivariateValuationTree
public import PaperLib.NumberTheory.Padics.StirlingValuation
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.NumberTheory.ArithmeticFunction.MinkowskiNumber.Basic
import Mathlib.Tactic

/-!
# Section 1: Introduction, Univariate Valuation Trees, and Bivariate Trees

Formalization under standard Lean axioms of Section 1 of Shubham, *The $2$-adic valuation of
the general degree $2$ polynomial in $2$ variables* (`arXiv:2203.02197`,
`main.tex`, lines 65--163):

1. Legendre's formula for $v_p(n!)$ and Kummer's $2$-adic valuation of central binomial
   coefficients (`Papers.arxiv_2203_02197.legendre_factorial_valuation_formulas`,
   `Papers.arxiv_2203_02197.centralBinom_two_valuation_properties`).
2. Stirling numbers of the second kind `Nat.stirlingSecond`: explicit alternating-sum formula
   (`Papers.arxiv_2203_02197.stirlingSecond_explicit_formula`), recurrence, exact $2$-adic
   valuations for $1 \le k \le 4$, and unconditional verification of
   `Nat.SatisfiesAmdeberhanMannaMollAt` for $1 \le k \le 4$ alongside
   `Nat.AmdeberhanMannaMollStirlingConjecture`
   (`Papers.arxiv_2203_02197.stirlingSecond_two_valuation_le_four`).
3. Univariate dyadic valuation trees: residue classes
`Papers.arxiv_2203_02197.univariateResidueClass`, terminality
   `Papers.arxiv_2203_02197.IsUnivariateTerminal` via `PadicInt.enatVal`, and recursive tree
   vertices
   `Papers.arxiv_2203_02197.univariateTreeVertices`.
4. Example 1.1 on $X^2 + 5$ (`Papers.arxiv_2203_02197.univariatePolySqAddFive`,
`Papers.arxiv_2203_02197.example1_1_nSqAddFive_tree`).
5. Repaired Theorem 1.1 on $X^2 + 7$ (`Papers.arxiv_2203_02197.univariatePolySqAddSeven`,
   `Papers.arxiv_2203_02197.nSqAddSeven_level_zero_and_one`,
   `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`,
   `Papers.arxiv_2203_02197.exists_nonterminal_univariatePolySqAddSeven`).
6. Definition 1.2 and Example 1.2 on $x^2 + y^2 + xy + x + y + 1$
   (`Papers.arxiv_2203_02197.bivariate_def1_2_structure`,
   `Papers.arxiv_2203_02197.bivariatePolyEx12`, `Papers.arxiv_2203_02197.example1_2_tree`,
   `Papers.arxiv_2203_02197.example1_2_closed_form`).

## Main declarations

- `Papers.arxiv_2203_02197.legendre_factorial_valuation_formulas`,
  `Papers.arxiv_2203_02197.centralBinom_two_valuation_properties`.
- `Papers.arxiv_2203_02197.stirlingSecond_explicit_formula`,
  `Papers.arxiv_2203_02197.stirlingSecond_two_valuation_le_four`.
- `Papers.arxiv_2203_02197.univariateResidueClass`,
  `Papers.arxiv_2203_02197.univariateResidueClass_def`,
  `Papers.arxiv_2203_02197.mem_univariateResidueClass_iff`,
  `Papers.arxiv_2203_02197.IsUnivariateTerminal`,
  `Papers.arxiv_2203_02197.isUnivariateTerminal_def`,
  `Papers.arxiv_2203_02197.isUnivariateTerminal_iff`,
  `Papers.arxiv_2203_02197.isUnivariateTerminal_iff_padicValInt`,
  `Papers.arxiv_2203_02197.univariateTreeVertices`,
  `Papers.arxiv_2203_02197.univariateTreeVertices_zero`,
  `Papers.arxiv_2203_02197.univariateTreeVertices_succ`,
  `Papers.arxiv_2203_02197.lt_of_mem_univariateTreeVertices`.
- `Papers.arxiv_2203_02197.univariatePolySqAddFive`,
  `Papers.arxiv_2203_02197.univariatePolySqAddFive_def`,
  `Papers.arxiv_2203_02197.univariatePolySqAddFive_eval`,
  `Papers.arxiv_2203_02197.example1_1_nSqAddFive_tree`.
- `Papers.arxiv_2203_02197.univariatePolySqAddSeven`,
  `Papers.arxiv_2203_02197.univariatePolySqAddSeven_def`,
  `Papers.arxiv_2203_02197.univariatePolySqAddSeven_eval`,
  `Papers.arxiv_2203_02197.nSqAddSeven_level_zero_and_one`,
  `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`,
  `Papers.arxiv_2203_02197.exists_nonterminal_univariatePolySqAddSeven`.
- `Papers.arxiv_2203_02197.bivariate_def1_2_structure`,
  `Papers.arxiv_2203_02197.bivariatePolyEx12`, `Papers.arxiv_2203_02197.bivariatePolyEx12_def`,
  `Papers.arxiv_2203_02197.bivariatePolyEx12_eval`, `Papers.arxiv_2203_02197.example1_2_tree`,
  `Papers.arxiv_2203_02197.example1_2_closed_form`.

## Source correspondence

- `main.tex` (Section 1, lines 65--163):
  - Legendre and central binomials (lines 66--70):
    `Papers.arxiv_2203_02197.legendre_factorial_valuation_formulas`,
    `Papers.arxiv_2203_02197.centralBinom_two_valuation_properties`.
  - Univariate valuation tree, Definition 1.1 (lines 75--77):
    `Papers.arxiv_2203_02197.univariateResidueClass`,
    `Papers.arxiv_2203_02197.univariateResidueClass_def`,
    `Papers.arxiv_2203_02197.mem_univariateResidueClass_iff`,
    `Papers.arxiv_2203_02197.IsUnivariateTerminal`,
    `Papers.arxiv_2203_02197.isUnivariateTerminal_def`,
    `Papers.arxiv_2203_02197.isUnivariateTerminal_iff`,
    `Papers.arxiv_2203_02197.isUnivariateTerminal_iff_padicValInt`,
    `Papers.arxiv_2203_02197.univariateTreeVertices`,
    `Papers.arxiv_2203_02197.univariateTreeVertices_zero`,
    `Papers.arxiv_2203_02197.univariateTreeVertices_succ`,
    `Papers.arxiv_2203_02197.lt_of_mem_univariateTreeVertices`.
  - Example 1.1 (lines 78--88):
    `Papers.arxiv_2203_02197.univariatePolySqAddFive`,
    `Papers.arxiv_2203_02197.univariatePolySqAddFive_def`,
    `Papers.arxiv_2203_02197.univariatePolySqAddFive_eval`,
    `Papers.arxiv_2203_02197.example1_1_nSqAddFive_tree`.
  - Theorem 1.1, repaired (lines 89--91):
    `Papers.arxiv_2203_02197.univariatePolySqAddSeven`,
    `Papers.arxiv_2203_02197.univariatePolySqAddSeven_def`,
    `Papers.arxiv_2203_02197.univariatePolySqAddSeven_eval`,
    `Papers.arxiv_2203_02197.nSqAddSeven_level_zero_and_one`,
    `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`,
    `Papers.arxiv_2203_02197.exists_nonterminal_univariatePolySqAddSeven`.
  - Stirling numbers and Conjecture 1.1 (lines 92--123):
    `Papers.arxiv_2203_02197.stirlingSecond_explicit_formula`,
    `Papers.arxiv_2203_02197.stirlingSecond_two_valuation_le_four`.
  - Definition 1.2 (lines 128--134):
    `Papers.arxiv_2203_02197.bivariate_def1_2_structure`.
  - Example 1.2 (lines 135--163):
    `Papers.arxiv_2203_02197.bivariatePolyEx12`,
    `Papers.arxiv_2203_02197.bivariatePolyEx12_def`,
    `Papers.arxiv_2203_02197.bivariatePolyEx12_eval`,
    `Papers.arxiv_2203_02197.example1_2_tree`, `Papers.arxiv_2203_02197.example1_2_closed_form`.

## Formalization Notes

- In Section 1 (Theorem 1.1, `main.tex` lines 89--91), the source statement asserts that every
  non-terminating vertex at level $k$ of the valuation tree of $n^2 + 7$ splits into one
  terminating vertex of valuation $k$ and one vertex of valuation at least $k + 1$.
  - At $k = 1$, the non-terminating vertex $C_{1,1}$ splits into $C_{2,1}$ and $C_{2,3}$, both of
    which are non-terminating (`Papers.arxiv_2203_02197.nSqAddSeven_level_zero_and_one`).
  - For every $k \ge 2$, each non-terminating vertex splits into one terminating vertex of exact
    valuation $k + 1$ (not $k$) and one non-terminating vertex of valuation at least $k + 2$ (not
    $k + 1$), proved in `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`.
- For the central binomial claim in line 70 ($C_n = \binom{2n}{n}$ is always even), the case
  $n = 0$ gives $C_0 = 1$, so the hypothesis $0 < n$ is made explicit in
  `Papers.arxiv_2203_02197.centralBinom_two_valuation_properties`.
- Similarly, the closed-form $2$-adic valuations of $S(n, k)$ for $1 \le k \le 4$ hold on the
  natural positive domain $k \le n$
  (`Papers.arxiv_2203_02197.stirlingSecond_two_valuation_le_four`), and the truncated
  inclusion-exclusion upper bound $i \le k - 1$ in
  `Papers.arxiv_2203_02197.stirlingSecond_explicit_formula` holds for $1 \le n$ (since the
  omitted $i = k$ term $(k - k)^n = 0^n$ vanishes when $n \ge 1$).
-/

public section

namespace Papers.arxiv_2203_02197

open Padic

/-! ### 1. Legendre's Formula and Central Binomial 2-adic Valuations -/

/-- Legendre's formulas for the $p$-adic valuation of $n!$: the digit-sum identity
$(p - 1) v_p(n!) = n - s_p(n)$, the quotient form $v_p(n!) = (n - s_p(n)) / (p - 1)$, and the
floor-quotient sum $v_p(n!) = \sum_{k=1}^{\lfloor \log_p n \rfloor + 1} \lfloor n / p^k \rfloor$. -/
theorem legendre_factorial_valuation_formulas {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (p.digits n).sum ∧
    padicValNat p n.factorial = (n - (p.digits n).sum) / (p - 1) ∧
    padicValNat p n.factorial = ∑ k ∈ Finset.Icc 1 (Nat.log p n + 1), n / p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨PaperLib.Nat.sub_one_mul_padicValNat_factorial hp n,
    PaperLib.Nat.padicValNat_factorial_eq_sub_sum_digits_div p n,
    PaperLib.Nat.padicValNat_factorial_eq_sum_div hp n⟩

private lemma succ_mul_choose_eq_choose_succ_mul (k j : ℕ) (hj : j ≤ k) :
    (k + 1) * k.choose j = (k + 1).choose (j + 1) * (j + 1) := by
  have hsymm1 : k.choose (k - j) = k.choose j := Nat.choose_symm hj
  have hsymm2 : (k + 1).choose (k - j) = (k + 1).choose (j + 1) := by
    rw [← Nat.choose_symm (by omega : j + 1 ≤ k + 1)]
    congr 1
    omega
  have h := Nat.choose_mul_succ_eq k (k - j)
  rw [hsymm1, hsymm2, show k + 1 - (k - j) = j + 1 by omega] at h
  linarith

/-- $2$-adic valuation properties of the central binomial coefficients $C_n = \binom{2n}{n}$:
Kummer's identity $v_2(C_n) = s_2(n)$, evenness of $C_n$ for all $n > 0$, and exact valuation
$v_2(C_{2^k}) = 1$ with odd quotient $C_{2^k} / 2$ for powers of $2$. -/
theorem centralBinom_two_valuation_properties :
    (∀ n : ℕ, padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum) ∧
    (∀ n : ℕ, 0 < n → 2 ∣ n.centralBinom) ∧
    (∀ k : ℕ, padicValNat 2 (2 ^ k).centralBinom = 1 ∧ Odd ((2 ^ k).centralBinom / 2)) :=
  ⟨PaperLib.Nat.padicValNat_two_centralBinom,
    fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h := succ_mul_choose_eq_choose_succ_mul (2 * m + 1) m (by omega)
      have h2 : (m + 1) * (m + 1).centralBinom = (m + 1) * (2 * (2 * m + 1).choose m) := by
        unfold Nat.centralBinom
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
        calc
          (m + 1) * (2 * m + 1 + 1).choose (m + 1)
            = (2 * m + 1 + 1).choose (m + 1) * (m + 1) := mul_comm _ _
          _ = (2 * m + 1 + 1) * (2 * m + 1).choose m := h.symm
          _ = (m + 1) * (2 * (2 * m + 1).choose m) := by ring
      exact ⟨(2 * m + 1).choose m, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h2⟩,
    fun k ↦ ⟨PaperLib.Nat.padicValNat_two_centralBinom_two_pow k,
      PaperLib.Nat.odd_centralBinom_two_pow_div_two k⟩⟩

/-! ### 2. Stirling Numbers of the Second Kind and the Amdeberhan--Manna--Moll Conjecture -/

private lemma int_mul_stirlingSecond_eq_alternating_sum :
    ∀ n k : ℕ, (k.factorial : ℤ) * (Nat.stirlingSecond n k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ n
  | 0, 0 => by simp
  | 0, k + 1 => by
    rw [Nat.stirlingSecond_zero_succ, Int.ofNat_zero, mul_zero]
    have hzero : ∀ i ∈ Finset.range (k + 2),
        (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ 0 =
          (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) := fun i _ ↦ by simp
    rw [Finset.sum_congr rfl hzero]
    exact (Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero k)).symm
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := int_mul_stirlingSecond_eq_alternating_sum n (k + 1)
    have ih2 := int_mul_stirlingSecond_eq_alternating_sum n k
    have hlhs :
        ((k + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℤ) =
          (k + 1 : ℤ) * (((k + 1).factorial : ℤ) * (Nat.stirlingSecond n (k + 1) : ℤ)) +
            (k + 1 : ℤ) * ((k.factorial : ℤ) * (Nat.stirlingSecond n k : ℤ)) := by
      rw [Nat.stirlingSecond_succ_succ]
      push_cast [Nat.factorial_succ]
      ring
    have hsum1 :
        ∑ i ∈ Finset.range (k + 1 + 1),
            (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ n =
          ((k + 1 : ℕ) : ℤ) ^ n +
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
                ((k + 1 - (j + 1) : ℕ) : ℤ) ^ n := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsum_rhs :
        ∑ i ∈ Finset.range (k + 1 + 1),
            (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ (n + 1) =
          ((k + 1 : ℕ) : ℤ) ^ (n + 1) +
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
                ((k + 1 - (j + 1) : ℕ) : ℤ) ^ (n + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hcomb :
        (k + 1 : ℤ) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
                ((k + 1 - (j + 1) : ℕ) : ℤ) ^ n +
          (k + 1 : ℤ) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((k - j : ℕ) : ℤ) ^ n =
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
              ((k + 1 - (j + 1) : ℕ) : ℤ) ^ (n + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hch : (k + 1 : ℤ) * (k.choose j : ℤ) =
          ((k + 1).choose (j + 1) : ℤ) * (j + 1 : ℤ) := by
        exact_mod_cast succ_mul_choose_eq_choose_succ_mul k j hj_le
      have hsub_eq : k + 1 - (j + 1) = k - j := by omega
      have hkj : (k + 1 : ℤ) - (j + 1 : ℤ) = ((k - j : ℕ) : ℤ) := by omega
      rw [hsub_eq]
      calc
        (k + 1 : ℤ) * ((-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
            ((k - j : ℕ) : ℤ) ^ n) +
          (k + 1 : ℤ) * ((-1 : ℤ) ^ j * (k.choose j : ℤ) * ((k - j : ℕ) : ℤ) ^ n)
          = (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) * ((k - j : ℕ) : ℤ) ^ n *
              (k + 1 : ℤ) -
            (-1 : ℤ) ^ (j + 1) * ((k + 1 : ℤ) * (k.choose j : ℤ)) * ((k - j : ℕ) : ℤ) ^ n := by
              rw [pow_succ (-1 : ℤ) j]
              ring
        _ = (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) * ((k - j : ℕ) : ℤ) ^ n *
              ((k + 1 : ℤ) - (j + 1 : ℤ)) := by
              rw [hch]
              ring
        _ = (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
              ((k - j : ℕ) : ℤ) ^ (n + 1) := by
              rw [hkj, pow_succ]
              ring
    calc
      ((k + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℤ)
        = (k + 1 : ℤ) * (((k + 1).factorial : ℤ) * (Nat.stirlingSecond n (k + 1) : ℤ)) +
            (k + 1 : ℤ) * ((k.factorial : ℤ) * (Nat.stirlingSecond n k : ℤ)) := hlhs
      _ = (k + 1 : ℤ) * (((k + 1 : ℕ) : ℤ) ^ n +
              ∑ j ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
                  ((k + 1 - (j + 1) : ℕ) : ℤ) ^ n) +
            (k + 1 : ℤ) *
              ∑ j ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((k - j : ℕ) : ℤ) ^ n := by
            rw [ih1, ih2, hsum1]
      _ = ((k + 1 : ℕ) : ℤ) ^ (n + 1) +
            ((k + 1 : ℤ) *
                ∑ j ∈ Finset.range (k + 1),
                  (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
                    ((k + 1 - (j + 1) : ℕ) : ℤ) ^ n +
              (k + 1 : ℤ) *
                ∑ j ∈ Finset.range (k + 1),
                  (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((k - j : ℕ) : ℤ) ^ n) := by
            push_cast [pow_succ']
            ring
      _ = ((k + 1 : ℕ) : ℤ) ^ (n + 1) +
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) *
                ((k + 1 - (j + 1) : ℕ) : ℤ) ^ (n + 1) := by
            rw [hcomb]
      _ = ∑ i ∈ Finset.range (k + 1 + 1),
            (-1 : ℤ) ^ i * ((k + 1).choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ (n + 1) :=
            hsum_rhs.symm

/-- Explicit inclusion-exclusion formula for Stirling numbers of the second kind: for all
$n, k \in \mathbb{N}$, $k!\,S(n, k) = \sum_{i=0}^k (-1)^i \binom{k}{i} (k - i)^n$, and for every
$n \ge 1$ the $i = k$ term vanishes, giving
$S(n, k) = \frac{1}{k!} \sum_{i=0}^{k-1} (-1)^i \binom{k}{i} (k - i)^n$ over $\mathbb{Q}$. -/
theorem stirlingSecond_explicit_formula :
    (∀ n k : ℕ, (k.factorial : ℤ) * (Nat.stirlingSecond n k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ n) ∧
    (∀ n k : ℕ, 1 ≤ n →
      (Nat.stirlingSecond n k : ℚ) =
        (1 / (k.factorial : ℚ)) *
          ∑ i ∈ Finset.range k, (-1 : ℚ) ^ i * (k.choose i : ℚ) * ((k - i : ℕ) : ℚ) ^ n) := by
  refine ⟨int_mul_stirlingSecond_eq_alternating_sum, fun n k hn ↦ ?_⟩
  have hZ := int_mul_stirlingSecond_eq_alternating_sum n k
  have hQ : (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ i * (k.choose i : ℚ) * ((k - i : ℕ) : ℚ) ^ n := by
    exact_mod_cast hZ
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_pow (by omega), mul_zero,
    add_zero] at hQ
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (Nat.stirlingSecond n k : ℚ)
      = (1 / (k.factorial : ℚ)) * ((k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ)) := by
          field_simp
    _ = (1 / (k.factorial : ℚ)) *
          ∑ i ∈ Finset.range k, (-1 : ℚ) ^ i * (k.choose i : ℚ) * ((k - i : ℕ) : ℚ) ^ n := by
          rw [hQ]

section
open PaperLib

/-- Recurrence and $2$-adic valuations of Stirling numbers of the second kind `Nat.stirlingSecond`
for $1 \le k \le 4$: initial conditions and `Nat.stirlingSecond_succ_succ`, closed-form $2$-adic
valuations for $k = 1, 2, 3, 4$ on $k \le n$, unconditional verification of
`Nat.SatisfiesAmdeberhanMannaMollAt` for $1 \le k \le 4$, and implication from
`Nat.AmdeberhanMannaMollStirlingConjecture`. -/
theorem stirlingSecond_two_valuation_le_four :
    (Nat.stirlingSecond 0 0 = 1 ∧
      (∀ n : ℕ, 0 < n → Nat.stirlingSecond n 0 = 0) ∧
      (∀ n k : ℕ, Nat.stirlingSecond (n + 1) (k + 1) =
        (k + 1) * Nat.stirlingSecond n (k + 1) + Nat.stirlingSecond n k)) ∧
    (∀ n : ℕ, 1 ≤ n → padicValNat 2 (Nat.stirlingSecond n 1) = 0) ∧
    (∀ n : ℕ, 2 ≤ n → padicValNat 2 (Nat.stirlingSecond n 2) = 0) ∧
    (∀ n : ℕ, 3 ≤ n → padicValNat 2 (Nat.stirlingSecond n 3) = if Even n then 1 else 0) ∧
    (∀ n : ℕ, 4 ≤ n → padicValNat 2 (Nat.stirlingSecond n 4) = if Odd n then 1 else 0) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → Nat.SatisfiesAmdeberhanMannaMollAt k) ∧
    (Nat.AmdeberhanMannaMollStirlingConjecture →
      ∀ k : ℕ, 1 ≤ k → Nat.SatisfiesAmdeberhanMannaMollAt k) := by
  refine ⟨⟨Nat.stirlingSecond_zero, fun n hn ↦ ?_, Nat.stirlingSecond_succ_succ⟩,
    Nat.padicValNat_two_stirlingSecond_one, Nat.padicValNat_two_stirlingSecond_two,
    Nat.padicValNat_two_stirlingSecond_three, Nat.padicValNat_two_stirlingSecond_four,
    fun _ hk1 hk4 ↦ Nat.satisfiesAmdeberhanMannaMollAt_of_le_four hk1 hk4,
    fun h _ hk ↦ h.at hk⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact Nat.stirlingSecond_succ_zero m

end

/-! ### 3. Univariate Dyadic Valuation Tree -/

/-- The level-$m$ dyadic residue class $C_{m, j} = \{2^m i + j : i \in \mathbb{N}\}$ in
$\mathbb{N}$. -/
def univariateResidueClass (m j : ℕ) : Set ℕ :=
  {n : ℕ | ∃ i : ℕ, n = 2 ^ m * i + j}

/-- Definitional unfolding of `Papers.arxiv_2203_02197.univariateResidueClass`. -/
theorem univariateResidueClass_def (m j : ℕ) :
    univariateResidueClass m j = {n : ℕ | ∃ i : ℕ, n = 2 ^ m * i + j} := by rfl

/-- Membership characterization for `Papers.arxiv_2203_02197.univariateResidueClass`. -/
@[simp, grind =]
theorem mem_univariateResidueClass_iff {m j n : ℕ} :
    n ∈ univariateResidueClass m j ↔ ∃ i : ℕ, n = 2 ^ m * i + j := by rfl

/-- A dyadic residue class $C_{m, j}$ is terminal for `f : Polynomial ℤ` if there is a finite
$2$-adic valuation `v : ℕ` such that
`PadicInt.enatVal ((f.eval ((2 ^ m * i + j : ℕ) : ℤ) : ℤ) : ℤ_[2]) = (v : ℕ∞)` for all `i : ℕ`.
Using `PadicInt.enatVal` ensures that integer roots of `f` register `⊤` rather than `0`. -/
def IsUnivariateTerminal (f : Polynomial ℤ) (m j : ℕ) : Prop :=
  ∃ v : ℕ, ∀ i : ℕ,
    PadicInt.enatVal ((f.eval ((2 ^ m * i + j : ℕ) : ℤ) : ℤ) : ℤ_[2]) = (v : ℕ∞)

/-- Definitional unfolding of `Papers.arxiv_2203_02197.IsUnivariateTerminal`. -/
theorem isUnivariateTerminal_def (f : Polynomial ℤ) (m j : ℕ) :
    IsUnivariateTerminal f m j =
      (∃ v : ℕ, ∀ i : ℕ,
        PadicInt.enatVal ((f.eval ((2 ^ m * i + j : ℕ) : ℤ) : ℤ) : ℤ_[2]) = (v : ℕ∞)) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2203_02197.IsUnivariateTerminal`. -/
@[simp, grind =]
theorem isUnivariateTerminal_iff (f : Polynomial ℤ) (m j : ℕ) :
    IsUnivariateTerminal f m j ↔
      ∃ v : ℕ, ∀ i : ℕ,
        PadicInt.enatVal ((f.eval ((2 ^ m * i + j : ℕ) : ℤ) : ℤ) : ℤ_[2]) = (v : ℕ∞) := by
  rfl

/-- Equivalence between `Papers.arxiv_2203_02197.IsUnivariateTerminal` and constant finite
`padicValInt 2` with
nonvanishing evaluation across the residue class $C_{m, j}$. -/
theorem isUnivariateTerminal_iff_padicValInt (f : Polynomial ℤ) (m j : ℕ) :
    IsUnivariateTerminal f m j ↔
      ∃ v : ℕ, ∀ i : ℕ,
        f.eval ((2 ^ m * i + j : ℕ) : ℤ) ≠ 0 ∧
          padicValInt 2 (f.eval ((2 ^ m * i + j : ℕ) : ℤ)) = v := by
  rw [isUnivariateTerminal_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun i ↦ ?_⟩
    have hvi := hv i
    have hne_top : PadicInt.enatVal ((f.eval ((2 ^ m * i + j : ℕ) : ℤ) : ℤ) : ℤ_[2]) ≠ ⊤ := by
      rw [hvi]
      exact ENat.natCast_ne_top v
    have hne_padic : ((f.eval ((2 ^ m * i + j : ℕ) : ℤ) : ℤ) : ℤ_[2]) ≠ 0 :=
      (PadicInt.enatVal_ne_top_iff _).mp hne_top
    have hne_int : f.eval ((2 ^ m * i + j : ℕ) : ℤ) ≠ 0 := fun h0 ↦
      hne_padic (by rw [h0, Int.cast_zero])
    rw [PadicInt.enatVal_intCast_eq_padicValInt hne_int, Nat.cast_inj] at hvi
    exact ⟨hne_int, hvi⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun i ↦ ?_⟩
    rcases hv i with ⟨hne, hval⟩
    rw [PadicInt.enatVal_intCast_eq_padicValInt hne, hval]

/-- Vertices at level `k` of the univariate dyadic valuation tree of `f : Polynomial ℤ`,
represented by canonical residue representatives modulo `2 ^ k`. Each nonterminal vertex `j` at
level `k` splits into `j` and `j + 2 ^ k` at level `k + 1`. -/
noncomputable def univariateTreeVertices (f : Polynomial ℤ) : ℕ → Set ℕ
  | 0 => {0}
  | k + 1 => {r : ℕ | ∃ j ∈ univariateTreeVertices f k, ¬ IsUnivariateTerminal f k j ∧
      (r = j ∨ r = j + 2 ^ k)}

/-- Root level `0` of `Papers.arxiv_2203_02197.univariateTreeVertices` consists of the singleton
`{0}`. -/
@[simp, grind =]
theorem univariateTreeVertices_zero (f : Polynomial ℤ) :
    univariateTreeVertices f 0 = {0} := by rfl

/-- Recursive step of `Papers.arxiv_2203_02197.univariateTreeVertices` from level `k` to level `k
+ 1`. -/
@[simp, grind =]
theorem univariateTreeVertices_succ (f : Polynomial ℤ) (k : ℕ) :
    univariateTreeVertices f (k + 1) =
      {r : ℕ | ∃ j ∈ univariateTreeVertices f k, ¬ IsUnivariateTerminal f k j ∧
        (r = j ∨ r = j + 2 ^ k)} := by rfl

/-- Every vertex `j` at level `m` of `Papers.arxiv_2203_02197.univariateTreeVertices` satisfies `j
< 2 ^ m`. -/
theorem lt_of_mem_univariateTreeVertices {f : Polynomial ℤ} {m j : ℕ}
    (hj : j ∈ univariateTreeVertices f m) : j < 2 ^ m := by
  induction m generalizing j with
  | zero =>
    simp only [univariateTreeVertices_zero, Set.mem_singleton_iff] at hj
    subst hj
    simp
  | succ m ih =>
    rcases hj with ⟨j₀, hj₀, _, rfl | rfl⟩
    · exact lt_trans (ih hj₀) (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self m))
    · have hlt := ih hj₀
      rw [pow_succ']
      omega

/-! ### 4. Shared Arithmetic Helpers for Univariate Valuation Proofs -/

private lemma padicValInt_two_eq_zero_of_not_dvd {z : ℤ} (h : ¬ (2 : ℤ) ∣ z) :
    padicValInt 2 z = 0 :=
  padicValInt.eq_zero_of_not_dvd (by simpa using h)

private lemma padicValInt_two_eq_of_dvd_of_not_dvd {k : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hdvd : (2 : ℤ) ^ k ∣ z) (hndvd : ¬ (2 : ℤ) ^ (k + 1) ∣ z) :
    padicValInt 2 z = k := by
  have hle : k ≤ padicValInt 2 z :=
    ((padicValInt_dvd_iff k z).mp hdvd).resolve_left hz
  have hlt : padicValInt 2 z < k + 1 := lt_of_not_ge fun hge ↦
    hndvd ((padicValInt_dvd_iff (k + 1) z).mpr (Or.inr hge))
  omega

private lemma le_padicValInt_two_of_dvd {k : ℕ} {z : ℤ} (hz : z ≠ 0) (hdvd : (2 : ℤ) ^ k ∣ z) :
    k ≤ padicValInt 2 z :=
  ((padicValInt_dvd_iff k z).mp hdvd).resolve_left hz

private lemma not_isUnivariateTerminal_of_witness {f : Polynomial ℤ} {m j i₁ i₂ : ℕ}
    (hne : padicValInt 2 (f.eval ((2 ^ m * i₁ + j : ℕ) : ℤ)) ≠
      padicValInt 2 (f.eval ((2 ^ m * i₂ + j : ℕ) : ℤ))) :
    ¬ IsUnivariateTerminal f m j := by
  rw [isUnivariateTerminal_iff_padicValInt]
  rintro ⟨v, hv⟩
  exact hne ((hv i₁).2.trans (hv i₂).2.symm)

/-! ### 5. Example 1.1: The Univariate Valuation Tree of `X ^ 2 + 5` -/

/-- The univariate polynomial $X^2 + 5 \in \mathbb{Z}[X]$. -/
noncomputable def univariatePolySqAddFive : Polynomial ℤ := Polynomial.X ^ 2 + 5

/-- Definitional unfolding of `Papers.arxiv_2203_02197.univariatePolySqAddFive`. -/
theorem univariatePolySqAddFive_def :
    univariatePolySqAddFive = Polynomial.X ^ 2 + 5 := by rfl

/-- Evaluation formula for `Papers.arxiv_2203_02197.univariatePolySqAddFive`. -/
@[simp, grind =]
theorem univariatePolySqAddFive_eval (x : ℤ) :
    univariatePolySqAddFive.eval x = x ^ 2 + 5 := by
  simp [univariatePolySqAddFive_def]

/-- Complete verification of the dyadic valuation tree of $X^2 + 5$: root `0` is nonterminal
with $v_2(0^2 + 5) = 0$, $v_2(1^2 + 5) = 1$, and $v_2(2^2 + 5) = 0$; level `1` is `{0, 1}` where
`C_{1, 0}` is terminal with valuation `0` and `C_{1, 1}` is terminal with valuation `1`; and
level `2` is empty. -/
theorem example1_1_nSqAddFive_tree :
    0 ∈ univariateTreeVertices univariatePolySqAddFive 0 ∧
    ¬ IsUnivariateTerminal univariatePolySqAddFive 0 0 ∧
    padicValInt 2 (univariatePolySqAddFive.eval 0) = 0 ∧
    padicValInt 2 (univariatePolySqAddFive.eval 1) = 1 ∧
    padicValInt 2 (univariatePolySqAddFive.eval 2) = 0 ∧
    univariateTreeVertices univariatePolySqAddFive 1 = {0, 1} ∧
    IsUnivariateTerminal univariatePolySqAddFive 1 0 ∧
    (∀ n ∈ univariateResidueClass 1 0,
      univariatePolySqAddFive.eval (n : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddFive.eval (n : ℤ)) = 0) ∧
    IsUnivariateTerminal univariatePolySqAddFive 1 1 ∧
    (∀ n ∈ univariateResidueClass 1 1,
      univariatePolySqAddFive.eval (n : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddFive.eval (n : ℤ)) = 1) ∧
    univariateTreeVertices univariatePolySqAddFive 2 = ∅ := by
  have hval0 : padicValInt 2 (univariatePolySqAddFive.eval 0) = 0 := by
    rw [univariatePolySqAddFive_eval]
    exact padicValInt_two_eq_zero_of_not_dvd (by decide)
  have hval1 : padicValInt 2 (univariatePolySqAddFive.eval 1) = 1 := by
    rw [univariatePolySqAddFive_eval]
    exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 1) (by decide) (by decide) (by decide)
  have hval2 : padicValInt 2 (univariatePolySqAddFive.eval 2) = 0 := by
    rw [univariatePolySqAddFive_eval]
    exact padicValInt_two_eq_zero_of_not_dvd (by decide)
  have hnt0 : ¬ IsUnivariateTerminal univariatePolySqAddFive 0 0 := by
    apply not_isUnivariateTerminal_of_witness (m := 0) (j := 0) (i₁ := 0) (i₂ := 1)
    simpa [pow_zero, one_mul, add_zero, Nat.cast_zero, Nat.cast_one] using
      show padicValInt 2 (univariatePolySqAddFive.eval 0) ≠
        padicValInt 2 (univariatePolySqAddFive.eval 1) by omega
  have h10_prop : ∀ i : ℕ,
      univariatePolySqAddFive.eval ((2 ^ 1 * i + 0 : ℕ) : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddFive.eval ((2 ^ 1 * i + 0 : ℕ) : ℤ)) = 0 := fun i ↦ by
    rw [univariatePolySqAddFive_eval]
    refine ⟨by positivity, padicValInt_two_eq_zero_of_not_dvd fun ⟨q, hq⟩ ↦ ?_⟩
    have hexp : ((2 ^ 1 * i + 0 : ℕ) : ℤ) ^ 2 + 5 = 2 * (2 * (i : ℤ) ^ 2 + 2) + 1 := by
      push_cast
      ring
    rw [hexp] at hq
    omega
  have h11_prop : ∀ i : ℕ,
      univariatePolySqAddFive.eval ((2 ^ 1 * i + 1 : ℕ) : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddFive.eval ((2 ^ 1 * i + 1 : ℕ) : ℤ)) = 1 := fun i ↦ by
    rw [univariatePolySqAddFive_eval]
    have hne : (((2 ^ 1 * i + 1 : ℕ) : ℤ) ^ 2 + 5) ≠ 0 := by positivity
    have hdvd2 : (2 : ℤ) ^ 1 ∣ ((2 ^ 1 * i + 1 : ℕ) : ℤ) ^ 2 + 5 := by
      refine ⟨2 * (i : ℤ) ^ 2 + 2 * (i : ℤ) + 3, ?_⟩
      push_cast
      ring
    have hndvd4 : ¬ (2 : ℤ) ^ 2 ∣ ((2 ^ 1 * i + 1 : ℕ) : ℤ) ^ 2 + 5 := fun ⟨q, hq⟩ ↦ by
      have hexp : ((2 ^ 1 * i + 1 : ℕ) : ℤ) ^ 2 + 5 = 4 * ((i : ℤ) ^ 2 + (i : ℤ) + 1) + 2 := by
        push_cast
        ring
      rw [hexp] at hq
      omega
    exact ⟨hne, padicValInt_two_eq_of_dvd_of_not_dvd hne hdvd2 hndvd4⟩
  have ht10 : IsUnivariateTerminal univariatePolySqAddFive 1 0 :=
    (isUnivariateTerminal_iff_padicValInt _ _ _).mpr ⟨0, h10_prop⟩
  have ht11 : IsUnivariateTerminal univariatePolySqAddFive 1 1 :=
    (isUnivariateTerminal_iff_padicValInt _ _ _).mpr ⟨1, h11_prop⟩
  have hl1 : univariateTreeVertices univariatePolySqAddFive 1 = {0, 1} := by
    ext r
    simp only [univariateTreeVertices_succ, univariateTreeVertices_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left, pow_zero, zero_add, hnt0, not_false_eq_true, true_and,
      Set.mem_insert_iff]
  have hl2 : univariateTreeVertices univariatePolySqAddFive 2 = ∅ := by
    ext r
    rw [univariateTreeVertices_succ, hl1]
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro j (rfl | rfl) hj_nt
    · exact absurd ht10 hj_nt
    · exact absurd ht11 hj_nt
  refine ⟨by simp, hnt0, hval0, hval1, hval2, hl1, ht10, ?_, ht11, ?_, hl2⟩
  · rintro n hn
    rcases mem_univariateResidueClass_iff.mp hn with ⟨i, rfl⟩
    exact h10_prop i
  · rintro n hn
    rcases mem_univariateResidueClass_iff.mp hn with ⟨i, rfl⟩
    exact h11_prop i

/-! ### 6. Repaired Theorem 1.1: The Univariate Valuation Tree of `X ^ 2 + 7` -/

/-- The univariate polynomial $X^2 + 7 \in \mathbb{Z}[X]$. -/
noncomputable def univariatePolySqAddSeven : Polynomial ℤ := Polynomial.X ^ 2 + 7

/-- Definitional unfolding of `Papers.arxiv_2203_02197.univariatePolySqAddSeven`. -/
theorem univariatePolySqAddSeven_def :
    univariatePolySqAddSeven = Polynomial.X ^ 2 + 7 := by rfl

/-- Evaluation formula for `Papers.arxiv_2203_02197.univariatePolySqAddSeven`. -/
@[simp, grind =]
theorem univariatePolySqAddSeven_eval (x : ℤ) :
    univariatePolySqAddSeven.eval x = x ^ 2 + 7 := by
  simp [univariatePolySqAddSeven_def]

/-- Levels `0`, `1`, and `2` of the valuation tree of $X^2 + 7$: `C_{0, 0}` is nonterminal,
`C_{1, 0}` is terminal with valuation `0`, `C_{1, 1}` is nonterminal, and both level-`2`
children `C_{2, 1}` and `C_{2, 3}` are nonterminal with $8 \mid (2t + 1)^2 + 7$ for all
$t \in \mathbb{Z}$. -/
theorem nSqAddSeven_level_zero_and_one :
    0 ∈ univariateTreeVertices univariatePolySqAddSeven 0 ∧
    ¬ IsUnivariateTerminal univariatePolySqAddSeven 0 0 ∧
    univariateTreeVertices univariatePolySqAddSeven 1 = {0, 1} ∧
    IsUnivariateTerminal univariatePolySqAddSeven 1 0 ∧
    (∀ n ∈ univariateResidueClass 1 0,
      univariatePolySqAddSeven.eval (n : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddSeven.eval (n : ℤ)) = 0) ∧
    ¬ IsUnivariateTerminal univariatePolySqAddSeven 1 1 ∧
    univariateTreeVertices univariatePolySqAddSeven 2 = {1, 3} ∧
    (∀ t : ℤ, (8 : ℤ) ∣ (2 * t + 1) ^ 2 + 7) ∧
    ¬ IsUnivariateTerminal univariatePolySqAddSeven 2 1 ∧
    ¬ IsUnivariateTerminal univariatePolySqAddSeven 2 3 := by
  have hnt0 : ¬ IsUnivariateTerminal univariatePolySqAddSeven 0 0 := by
    have hv0 : padicValInt 2 (univariatePolySqAddSeven.eval 0) = 0 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_zero_of_not_dvd (by decide)
    have hv1 : padicValInt 2 (univariatePolySqAddSeven.eval 1) = 3 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 3) (by decide) (by decide) (by decide)
    apply not_isUnivariateTerminal_of_witness (m := 0) (j := 0) (i₁ := 0) (i₂ := 1)
    simpa [pow_zero, one_mul, add_zero, Nat.cast_zero, Nat.cast_one] using
      show padicValInt 2 (univariatePolySqAddSeven.eval 0) ≠
        padicValInt 2 (univariatePolySqAddSeven.eval 1) by omega
  have hl1 : univariateTreeVertices univariatePolySqAddSeven 1 = {0, 1} := by
    ext r
    simp only [univariateTreeVertices_succ, univariateTreeVertices_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left, pow_zero, zero_add, hnt0, not_false_eq_true, true_and,
      Set.mem_insert_iff]
  have h10_prop : ∀ i : ℕ,
      univariatePolySqAddSeven.eval ((2 ^ 1 * i + 0 : ℕ) : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddSeven.eval ((2 ^ 1 * i + 0 : ℕ) : ℤ)) = 0 := fun i ↦ by
    rw [univariatePolySqAddSeven_eval]
    refine ⟨by positivity, padicValInt_two_eq_zero_of_not_dvd fun ⟨q, hq⟩ ↦ ?_⟩
    have hexp : ((2 ^ 1 * i + 0 : ℕ) : ℤ) ^ 2 + 7 = 2 * (2 * (i : ℤ) ^ 2 + 3) + 1 := by
      push_cast
      ring
    rw [hexp] at hq
    omega
  have ht10 : IsUnivariateTerminal univariatePolySqAddSeven 1 0 :=
    (isUnivariateTerminal_iff_padicValInt _ _ _).mpr ⟨0, h10_prop⟩
  have hnt11 : ¬ IsUnivariateTerminal univariatePolySqAddSeven 1 1 := by
    have hv1 : padicValInt 2 (univariatePolySqAddSeven.eval 1) = 3 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 3) (by decide) (by decide) (by decide)
    have hv3 : padicValInt 2 (univariatePolySqAddSeven.eval 3) = 4 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 4) (by decide) (by decide) (by decide)
    apply not_isUnivariateTerminal_of_witness (m := 1) (j := 1) (i₁ := 0) (i₂ := 1)
    simpa using show padicValInt 2 (univariatePolySqAddSeven.eval 1) ≠
      padicValInt 2 (univariatePolySqAddSeven.eval 3) by omega
  have hl2 : univariateTreeVertices univariatePolySqAddSeven 2 = {1, 3} := by
    ext r
    rw [univariateTreeVertices_succ, hl1]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl | rfl, hj_nt, rfl | rfl⟩
      · exact absurd ht10 hj_nt
      · exact absurd ht10 hj_nt
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inr rfl, hnt11, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl, hnt11, Or.inr rfl⟩
  have h8 : ∀ t : ℤ, (8 : ℤ) ∣ (2 * t + 1) ^ 2 + 7 := fun t ↦ by
    rcases Int.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨2 * u ^ 2 + u + 1, ?_⟩
      ring
    · refine ⟨2 * u ^ 2 + 3 * u + 2, ?_⟩
      ring
  have hnt21 : ¬ IsUnivariateTerminal univariatePolySqAddSeven 2 1 := by
    have hv1 : padicValInt 2 (univariatePolySqAddSeven.eval 1) = 3 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 3) (by decide) (by decide) (by decide)
    have hv5 : padicValInt 2 (univariatePolySqAddSeven.eval 5) = 5 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 5) (by decide) (by decide) (by decide)
    apply not_isUnivariateTerminal_of_witness (m := 2) (j := 1) (i₁ := 0) (i₂ := 1)
    simpa using show padicValInt 2 (univariatePolySqAddSeven.eval 1) ≠
      padicValInt 2 (univariatePolySqAddSeven.eval 5) by omega
  have hnt23 : ¬ IsUnivariateTerminal univariatePolySqAddSeven 2 3 := by
    have hv3 : padicValInt 2 (univariatePolySqAddSeven.eval 3) = 4 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 4) (by decide) (by decide) (by decide)
    have hv7 : padicValInt 2 (univariatePolySqAddSeven.eval 7) = 3 := by
      rw [univariatePolySqAddSeven_eval]
      exact padicValInt_two_eq_of_dvd_of_not_dvd (k := 3) (by decide) (by decide) (by decide)
    apply not_isUnivariateTerminal_of_witness (m := 2) (j := 3) (i₁ := 0) (i₂ := 1)
    simpa using show padicValInt 2 (univariatePolySqAddSeven.eval 3) ≠
      padicValInt 2 (univariatePolySqAddSeven.eval 7) by omega
  refine ⟨by simp, hnt0, hl1, ht10, ?_, hnt11, hl2, h8, hnt21, hnt23⟩
  rintro n hn
  rcases mem_univariateResidueClass_iff.mp hn with ⟨i, rfl⟩
  exact h10_prop i

private lemma sqAddSeven_nonterminal_of_odd_of_dvd {k c : ℕ} (hk : 2 ≤ k) (hodd : Odd c)
    (hdvd : (2 : ℤ) ^ (k + 2) ∣ (c : ℤ) ^ 2 + 7) :
    ¬ IsUnivariateTerminal univariatePolySqAddSeven (k + 1) c ∧
      (∀ i : ℕ, univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ) ≠ 0 ∧
        k + 2 ≤ padicValInt 2
          (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ))) := by
  have hstep : ∀ i : ℕ,
      univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ) ≠ 0 ∧
        (2 : ℤ) ^ (k + 2) ∣
          univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ) := fun i ↦ by
    rw [univariatePolySqAddSeven_eval]
    refine ⟨by positivity, ?_⟩
    push_cast
    have hexp :
        ((2 : ℤ) ^ (k + 1) * (i : ℤ) + (c : ℤ)) ^ 2 + 7 =
          ((c : ℤ) ^ 2 + 7) +
            (2 : ℤ) ^ (k + 2) * ((i : ℤ) * (c : ℤ) + (2 : ℤ) ^ k * (i : ℤ) ^ 2) := by
      rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) k]
      ring
    rw [hexp]
    exact dvd_add hdvd (dvd_mul_right _ _)
  have hge_all : ∀ i : ℕ,
      univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ) ≠ 0 ∧
        k + 2 ≤ padicValInt 2
          (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ)) := fun i ↦
    ⟨(hstep i).1, le_padicValInt_two_of_dvd (hstep i).1 (hstep i).2⟩
  let v := padicValInt 2 (univariatePolySqAddSeven.eval (c : ℤ))
  have hc_ne : univariatePolySqAddSeven.eval (c : ℤ) ≠ 0 := by
    rw [univariatePolySqAddSeven_eval]
    positivity
  have hv_ge : k + 2 ≤ v := le_padicValInt_two_of_dvd hc_ne (by simpa using hdvd)
  let d := v - (k + 2)
  have hv_eq : v = k + 2 + d := by omega
  have hv_sub1 : v - 1 = k + 1 + d := by omega
  have hdvd_v : (2 : ℤ) ^ v ∣ (c : ℤ) ^ 2 + 7 := by
    simpa [v] using ((padicValInt_dvd_iff v _).mpr (Or.inr le_rfl))
  have hndvd_v1 : ¬ (2 : ℤ) ^ (v + 1) ∣ (c : ℤ) ^ 2 + 7 := fun h ↦ by
    have hle := le_padicValInt_two_of_dvd hc_ne (by simpa using h)
    dsimp only [v] at hle
    omega
  rcases hdvd_v with ⟨u, hu⟩
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨q, rfl⟩
    apply hndvd_v1
    refine ⟨q, ?_⟩
    rw [hu, pow_succ]
    ring
  rcases hodd with ⟨m, rfl⟩
  have hc_odd_z : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  have hdvd_shift :
      (2 : ℤ) ^ (v + 1) ∣
        univariatePolySqAddSeven.eval ((2 ^ (k + 1) * 2 ^ d + (2 * m + 1) : ℕ) : ℤ) := by
    rw [univariatePolySqAddSeven_eval]
    push_cast
    have hpow_mul : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ d = (2 : ℤ) ^ (v - 1) := by
      rw [← pow_add, hv_sub1]
    rw [hpow_mul]
    have hexp :
        ((2 : ℤ) ^ (v - 1) + (2 * (m : ℤ) + 1)) ^ 2 + 7 =
          ((2 * (m : ℤ) + 1) ^ 2 + 7) + (2 : ℤ) ^ v * (2 * (m : ℤ) + 1) +
            (2 : ℤ) ^ (2 * (v - 1)) := by
      have hv_pos : 1 ≤ v := by omega
      have hv_split : (2 : ℤ) ^ v = 2 * (2 : ℤ) ^ (v - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hv_pos]
      rw [hv_split, two_mul (v - 1), pow_add]
      ring
    rw [hexp, show (2 * (m : ℤ) + 1) ^ 2 + 7 = ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 7 by push_cast; ring,
      hu]
    rcases hu_odd with ⟨r, rfl⟩
    have hpair :
        (2 : ℤ) ^ v * (2 * r + 1) + (2 : ℤ) ^ v * (2 * (m : ℤ) + 1) =
          (2 : ℤ) ^ (v + 1) * (r + (m : ℤ) + 1) := by
      rw [pow_succ]
      ring
    have hpow_hi : (2 : ℤ) ^ (v + 1) ∣ (2 : ℤ) ^ (2 * (v - 1)) :=
      pow_dvd_pow (2 : ℤ) (by omega)
    rw [hpair]
    exact dvd_add (dvd_mul_right _ _) hpow_hi
  have hshift_ne :
      univariatePolySqAddSeven.eval ((2 ^ (k + 1) * 2 ^ d + (2 * m + 1) : ℕ) : ℤ) ≠ 0 :=
    (hstep (2 ^ d)).1
  have hval_gt :
      v < padicValInt 2
        (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * 2 ^ d + (2 * m + 1) : ℕ) : ℤ)) :=
    lt_of_lt_of_le (Nat.lt_succ_self v) (le_padicValInt_two_of_dvd hshift_ne hdvd_shift)
  have hnt : ¬ IsUnivariateTerminal univariatePolySqAddSeven (k + 1) (2 * m + 1) :=
    not_isUnivariateTerminal_of_witness (m := k + 1) (j := 2 * m + 1) (i₁ := 0) (i₂ := 2 ^ d)
      (by simpa [v] using hval_gt.ne)
  exact ⟨hnt, hge_all⟩

private lemma sqAddSeven_terminal_of_odd_of_not_dvd {k c : ℕ}
    (hdvd : (2 : ℤ) ^ (k + 1) ∣ (c : ℤ) ^ 2 + 7)
    (hndvd : ¬ (2 : ℤ) ^ (k + 2) ∣ (c : ℤ) ^ 2 + 7) :
    IsUnivariateTerminal univariatePolySqAddSeven (k + 1) c ∧
      (∀ n ∈ univariateResidueClass (k + 1) c,
        univariatePolySqAddSeven.eval (n : ℤ) ≠ 0 ∧
          padicValInt 2 (univariatePolySqAddSeven.eval (n : ℤ)) = k + 1) := by
  have hclass : ∀ i : ℕ,
      univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ) ≠ 0 ∧
        padicValInt 2 (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + c : ℕ) : ℤ)) = k + 1 :=
      fun i ↦ by
    rw [univariatePolySqAddSeven_eval]
    have hne : (((2 ^ (k + 1) * i + c : ℕ) : ℤ) ^ 2 + 7) ≠ 0 := by positivity
    have hexp :
        (((2 ^ (k + 1) * i + c : ℕ) : ℤ) ^ 2 + 7) =
          ((c : ℤ) ^ 2 + 7) +
            (2 : ℤ) ^ (k + 2) * ((i : ℤ) * (c : ℤ) + (2 : ℤ) ^ k * (i : ℤ) ^ 2) := by
      push_cast
      rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) k]
      ring
    have hdvd_k1 : (2 : ℤ) ^ (k + 1) ∣ (((2 ^ (k + 1) * i + c : ℕ) : ℤ) ^ 2 + 7) := by
      rw [hexp]
      exact dvd_add hdvd (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (dvd_mul_right _ _))
    have hndvd_k2 : ¬ (2 : ℤ) ^ (k + 2) ∣ (((2 ^ (k + 1) * i + c : ℕ) : ℤ) ^ 2 + 7) := fun h ↦ by
      rw [hexp] at h
      exact hndvd ((dvd_add_left (dvd_mul_right _ _)).mp h)
    exact ⟨hne, padicValInt_two_eq_of_dvd_of_not_dvd hne hdvd_k1 hndvd_k2⟩
  refine ⟨(isUnivariateTerminal_iff_padicValInt _ _ _).mpr ⟨k + 1, hclass⟩, fun n hn ↦ ?_⟩
  rcases mem_univariateResidueClass_iff.mp hn with ⟨i, rfl⟩
  exact hclass i

private lemma sqAddSeven_split_step {k j : ℕ} (hk : 2 ≤ k) (hodd : Odd j)
    (hdvd : (2 : ℤ) ^ (k + 1) ∣ (j : ℤ) ^ 2 + 7) :
    (Odd j ∧ Odd (j + 2 ^ k)) ∧
    (2 : ℤ) ^ (k + 1) ∣ ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 ∧
    ((IsUnivariateTerminal univariatePolySqAddSeven (k + 1) j ∧
      (∀ n ∈ univariateResidueClass (k + 1) j,
        univariatePolySqAddSeven.eval (n : ℤ) ≠ 0 ∧
          padicValInt 2 (univariatePolySqAddSeven.eval (n : ℤ)) = k + 1) ∧
      ¬ IsUnivariateTerminal univariatePolySqAddSeven (k + 1) (j + 2 ^ k) ∧
      (2 : ℤ) ^ (k + 2) ∣ ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 ∧
      (∀ i : ℕ, univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + (j + 2 ^ k) : ℕ) : ℤ) ≠ 0 ∧
        k + 2 ≤ padicValInt 2
          (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + (j + 2 ^ k) : ℕ) : ℤ)))) ∨
    (IsUnivariateTerminal univariatePolySqAddSeven (k + 1) (j + 2 ^ k) ∧
      (∀ n ∈ univariateResidueClass (k + 1) (j + 2 ^ k),
        univariatePolySqAddSeven.eval (n : ℤ) ≠ 0 ∧
          padicValInt 2 (univariatePolySqAddSeven.eval (n : ℤ)) = k + 1) ∧
      ¬ IsUnivariateTerminal univariatePolySqAddSeven (k + 1) j ∧
      (2 : ℤ) ^ (k + 2) ∣ (j : ℤ) ^ 2 + 7 ∧
      (∀ i : ℕ, univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ) ≠ 0 ∧
        k + 2 ≤ padicValInt 2
          (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ))))) := by
  have h2k_even : Even (2 ^ k) := (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  have hodd_right : Odd (j + 2 ^ k) := by
    rw [← Nat.not_even_iff_odd] at hodd ⊢
    intro hev
    exact hodd ((Nat.even_add.mp hev).mpr h2k_even)
  have hdiff :
      ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 =
        ((j : ℤ) ^ 2 + 7) + (2 : ℤ) ^ (k + 1) * (j : ℤ) + (2 : ℤ) ^ (2 * k) := by
    push_cast
    rw [pow_succ' (2 : ℤ) k]
    ring
  have hdvd_2k : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (2 * k) := pow_dvd_pow (2 : ℤ) (by omega)
  have hdvd_right_k1 : (2 : ℤ) ^ (k + 1) ∣ ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 := by
    rw [hdiff]
    exact dvd_add (dvd_add hdvd (dvd_mul_right _ _))
      (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd_2k)
  rcases hodd with ⟨m, hm⟩
  have hj_z : (j : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  have hstep_sum :
      ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 =
        ((j : ℤ) ^ 2 + 7) + (2 : ℤ) ^ (k + 1) +
          (2 : ℤ) ^ (k + 2) * (m : ℤ) + (2 : ℤ) ^ (2 * k) := by
    rw [hdiff, hj_z, pow_succ (2 : ℤ) (k + 1)]
    ring
  refine ⟨⟨⟨m, hm⟩, hodd_right⟩, hdvd_right_k1, ?_⟩
  by_cases hdiv : (2 : ℤ) ^ (k + 2) ∣ (j : ℤ) ^ 2 + 7
  · right
    have hndvd_right : ¬ (2 : ℤ) ^ (k + 2) ∣ ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 := fun h ↦ by
      rw [hstep_sum] at h
      have h1 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + 1) := by
        have h' := (dvd_add_left hdvd_2k).mp h
        have h'' := (dvd_add_left (dvd_mul_right _ _)).mp h'
        exact (dvd_add_right hdiv).mp h''
      have hpow_le := Int.le_of_dvd (by positivity) h1
      have hpow_lt : (2 : ℤ) ^ (k + 1) < (2 : ℤ) ^ (k + 2) :=
        pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self (k + 1))
      omega
    rcases sqAddSeven_terminal_of_odd_of_not_dvd hdvd_right_k1 hndvd_right with ⟨htR, hcR⟩
    rcases sqAddSeven_nonterminal_of_odd_of_dvd hk ⟨m, hm⟩ hdiv with ⟨hntL, hgeL⟩
    exact ⟨htR, hcR, hntL, hdiv, hgeL⟩
  · left
    rcases hdvd with ⟨q, hq⟩
    have hq_odd : Odd q := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨r, rfl⟩
      apply hdiv
      refine ⟨r, ?_⟩
      rw [hq, pow_succ (2 : ℤ) (k + 1)]
      ring
    rcases hq_odd with ⟨r, rfl⟩
    have hdvd_right_k2 : (2 : ℤ) ^ (k + 2) ∣ ((j + 2 ^ k : ℕ) : ℤ) ^ 2 + 7 := by
      rw [hstep_sum, hq]
      have hpair :
          (2 : ℤ) ^ (k + 1) * (2 * r + 1) + (2 : ℤ) ^ (k + 1) =
            (2 : ℤ) ^ (k + 2) * (r + 1) := by
        rw [pow_succ (2 : ℤ) (k + 1)]
        ring
      rw [hpair]
      exact dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd_2k
    rcases sqAddSeven_terminal_of_odd_of_not_dvd ⟨2 * r + 1, hq⟩ hdiv with ⟨htL, hcL⟩
    rcases sqAddSeven_nonterminal_of_odd_of_dvd hk hodd_right hdvd_right_k2 with ⟨hntR, hgeR⟩
    exact ⟨htL, hcL, hntR, hdvd_right_k2, hgeR⟩

private lemma sqAddSeven_level_ge_two_invariant (k : ℕ) (hk : 2 ≤ k) :
    ∀ j ∈ univariateTreeVertices univariatePolySqAddSeven k,
      Odd j ∧ (2 : ℤ) ^ k ∣ (j : ℤ) ^ 2 + 7 ∧
      (¬ IsUnivariateTerminal univariatePolySqAddSeven k j →
        (2 : ℤ) ^ (k + 1) ∣ (j : ℤ) ^ 2 + 7) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction d with
  | zero =>
    intro j hj
    rw [Nat.zero_add] at hj ⊢
    rw [nSqAddSeven_level_zero_and_one.2.2.2.2.2.2.1] at hj
    rcases hj with rfl | rfl
    · refine ⟨by decide, by decide, fun _ ↦ by decide⟩
    · refine ⟨by decide, by decide, fun _ ↦ by decide⟩
  | succ d ih =>
    have hle : 2 ≤ d + 2 := by omega
    have ih' := ih
    intro r hr
    rcases hr with ⟨j, hj, hj_nt, hchild⟩
    rcases ih' j hj with ⟨hodd_j, _, hdvd_j⟩
    have hj_k1 := hdvd_j hj_nt
    rcases hchild with rfl | rfl
    · rcases sqAddSeven_split_step hle hodd_j hj_k1 with
        ⟨⟨hodd_L, _⟩, _, hcases⟩
      refine ⟨hodd_L, hj_k1, fun hnt_r ↦ ?_⟩
      rcases hcases with ⟨htL, _⟩ | ⟨_, _, _, hdvd_L, _⟩
      · exact absurd htL hnt_r
      · exact hdvd_L
    · rcases sqAddSeven_split_step hle hodd_j hj_k1 with
        ⟨⟨_, hodd_R⟩, hdvd_R1, hcases⟩
      refine ⟨hodd_R, hdvd_R1, fun hnt_r ↦ ?_⟩
      rcases hcases with ⟨_, _, _, hdvd_R2, _⟩ | ⟨htR, _⟩
      · exact hdvd_R2
      · exact absurd htR hnt_r

/-- **Repaired Theorem 1.1**: for every level `k ≥ 2` and every nonterminal vertex
`j ∈ univariateTreeVertices univariatePolySqAddSeven k`, `j` splits into two level-`(k + 1)`
children `j` and `j + 2 ^ k`: **exactly one** child is terminal with constant `padicValInt 2`
equal to `k + 1` (not `k`), and the other child is nonterminal with `padicValInt 2 ≥ k + 2`
(not `k + 1`) across its entire residue class. -/
theorem theorem1_1_nSqAddSeven_repaired (k : ℕ) (hk : 2 ≤ k) (j : ℕ)
    (hj : j ∈ univariateTreeVertices univariatePolySqAddSeven k)
    (hnt : ¬ IsUnivariateTerminal univariatePolySqAddSeven k j) :
    j ∈ univariateTreeVertices univariatePolySqAddSeven (k + 1) ∧
    j + 2 ^ k ∈ univariateTreeVertices univariatePolySqAddSeven (k + 1) ∧
    ((IsUnivariateTerminal univariatePolySqAddSeven (k + 1) j ∧
      (∀ n ∈ univariateResidueClass (k + 1) j,
        univariatePolySqAddSeven.eval (n : ℤ) ≠ 0 ∧
          padicValInt 2 (univariatePolySqAddSeven.eval (n : ℤ)) = k + 1) ∧
      ¬ IsUnivariateTerminal univariatePolySqAddSeven (k + 1) (j + 2 ^ k) ∧
      (∀ i : ℕ, univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + (j + 2 ^ k) : ℕ) : ℤ) ≠ 0 ∧
        k + 2 ≤ padicValInt 2
          (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + (j + 2 ^ k) : ℕ) : ℤ)))) ∨
    (IsUnivariateTerminal univariatePolySqAddSeven (k + 1) (j + 2 ^ k) ∧
      (∀ n ∈ univariateResidueClass (k + 1) (j + 2 ^ k),
        univariatePolySqAddSeven.eval (n : ℤ) ≠ 0 ∧
          padicValInt 2 (univariatePolySqAddSeven.eval (n : ℤ)) = k + 1) ∧
      ¬ IsUnivariateTerminal univariatePolySqAddSeven (k + 1) j ∧
      (∀ i : ℕ, univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ) ≠ 0 ∧
        k + 2 ≤ padicValInt 2
          (univariatePolySqAddSeven.eval ((2 ^ (k + 1) * i + j : ℕ) : ℤ))))) := by
  have hmemL : j ∈ univariateTreeVertices univariatePolySqAddSeven (k + 1) :=
    ⟨j, hj, hnt, Or.inl rfl⟩
  have hmemR : j + 2 ^ k ∈ univariateTreeVertices univariatePolySqAddSeven (k + 1) :=
    ⟨j, hj, hnt, Or.inr rfl⟩
  rcases sqAddSeven_level_ge_two_invariant k hk j hj with ⟨hodd_j, _, hdvd_j⟩
  rcases (sqAddSeven_split_step hk hodd_j (hdvd_j hnt)).2.2 with
    ⟨htL, hcL, hntR, _, hgeR⟩ | ⟨htR, hcR, hntL, _, hgeL⟩
  · exact ⟨hmemL, hmemR, Or.inl ⟨htL, hcL, hntR, hgeR⟩⟩
  · exact ⟨hmemL, hmemR, Or.inr ⟨htR, hcR, hntL, hgeL⟩⟩

/-- Non-vacuity witness for `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`: for every
level `k ≥ 1`,
there exists a nonterminal vertex at level `k` in the dyadic valuation tree of $X^2 + 7$. -/
theorem exists_nonterminal_univariatePolySqAddSeven (k : ℕ) (hk : 1 ≤ k) :
    ∃ j ∈ univariateTreeVertices univariatePolySqAddSeven k,
      ¬ IsUnivariateTerminal univariatePolySqAddSeven k j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    refine ⟨1, ?_, nSqAddSeven_level_zero_and_one.2.2.2.2.2.1⟩
    rw [nSqAddSeven_level_zero_and_one.2.2.1]
    simp
  | succ m ih =>
    rcases ih (by omega) with ⟨j, hj, hj_nt⟩
    by_cases hm0 : m = 0
    · subst hm0
      have hj_eq : j = 1 := by
        rw [nSqAddSeven_level_zero_and_one.2.2.1] at hj
        rcases hj with rfl | rfl
        · exact absurd nSqAddSeven_level_zero_and_one.2.2.2.1 hj_nt
        · rfl
      subst hj_eq
      refine ⟨1, ?_, nSqAddSeven_level_zero_and_one.2.2.2.2.2.2.2.2.1⟩
      rw [nSqAddSeven_level_zero_and_one.2.2.2.2.2.2.1]
      simp
    · have hk2 : 2 ≤ m + 1 := by omega
      rcases theorem1_1_nSqAddSeven_repaired (m + 1) hk2 j hj hj_nt with
        ⟨hmemL, hmemR, ⟨_, _, hntR, _⟩ | ⟨_, _, hntL, _⟩⟩
      · exact ⟨j + 2 ^ (m + 1), hmemR, hntR⟩
      · exact ⟨j, hmemL, hntL⟩

/-! ### 7. Definition 1.2 and Example 1.2: Bivariate Tree of `x^2 + y^2 + xy + x + y + 1` -/

/-- Structural properties of the bivariate $p$-adic valuation tree (Definition 1.2) for any prime
$p$ and `f : MvPolynomial (Fin 2) ℤ`: root vertex `{(0, 0)}` at level `0`, `p ^ 2` distinct
children per vertex via `Padic.bivariateChild`, canonical residue bounds `a < p ^ l ∧ b < p ^ l`,
all `p ^ 2` children of a nonterminal vertex lie in the next level, and every terminal vertex at
level `l ≥ 1` has no children at level `l + 1` and induces constant `padicValInt p` equal to
`l - 1` across its residue class modulo `p ^ l`. -/
theorem bivariate_def1_2_structure {p : ℕ} (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ) :
    bivariateTreeVertices f p 0 = {(0, 0)} ∧
    (∀ k a b : ℕ,
      ((Finset.range p ×ˢ Finset.range p).image
        (fun ij : ℕ × ℕ ↦ bivariateChild p k a b ij.1 ij.2)).card = p ^ 2) ∧
    (∀ l a b : ℕ, (a, b) ∈ bivariateTreeVertices f p l → a < p ^ l ∧ b < p ^ l) ∧
    (∀ k a b i j : ℕ, (a, b) ∈ bivariateTreeVertices f p k →
      bivariateLabel f p k a b = .nonterminal → i < p → j < p →
        bivariateChild p k a b i j ∈ bivariateTreeVertices f p (k + 1)) ∧
    (∀ l a b : ℕ, 1 ≤ l → (a, b) ∈ bivariateTreeVertices f p l →
      bivariateLabel f p l a b = .terminal (l - 1) →
        (∀ i j : ℕ, i < p → j < p →
          bivariateChild p l a b i j ∉ bivariateTreeVertices f p (l + 1)) ∧
        ∀ x y : ℤ, x ≡ (a : ℤ) [ZMOD (p : ℤ) ^ l] → y ≡ (b : ℤ) [ZMOD (p : ℤ) ^ l] →
          f.eval ![x, y] ≠ 0 ∧ padicValInt p (f.eval ![x, y]) = l - 1) := by
  refine ⟨bivariateTreeVertices_zero f p,
    fun k a b ↦ card_bivariateChild_image hp.one_lt.le k a b,
    fun l a b hab ↦ lt_of_mem_bivariateTreeVertices hab,
    fun k a b i j hab hlab hi hj ↦ ?_,
    fun l a b hl hab hlab ↦ ⟨fun i j _ _ hchild ↦ ?_, fun x y hx hy ↦ ?_⟩⟩
  · exact mem_bivariateTreeVertices_succ_of_bivariateChild hab
      ((bivariateLabel_eq_nonterminal_iff f p k a b).mp hlab) hi hj
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hndvd : ¬ ((p : ℤ) ^ (m + 1) ∣ f.eval ![(a : ℤ), (b : ℤ)]) :=
      ((bivariateLabel_eq_terminal_iff f p (m + 1) a b m).mp hlab).1
    have hmem' : (a + p ^ (m + 1) * i, b + p ^ (m + 1) * j) ∈
        bivariateTreeVertices f p (m + 2) := by
      simpa [bivariateChild_def] using hchild
    have hdvd_child : (p : ℤ) ^ (m + 1) ∣
        f.eval ![((a + p ^ (m + 1) * i : ℕ) : ℤ), ((b + p ^ (m + 1) * j : ℕ) : ℤ)] :=
      ((mem_bivariateTreeVertices_two_add_iff (f := f) (p := p) (k := m) hp.one_lt.le).mp
        hmem').2.2
    have ha_mod : (a + p ^ (m + 1) * i : ℕ) ≡ a [MOD p ^ (m + 1)] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hb_mod : (b + p ^ (m + 1) * j : ℕ) ≡ b [MOD p ^ (m + 1)] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hev_mod := f.eval_nat_modEq_of_modEq ha_mod hb_mod
    exact hndvd ((Int.ModEq.dvd_iff hev_mod).mp hdvd_child)
  · exact padicValInt_eval_eq_of_bivariateLabel_terminal hp hl hab hlab hx hy

/-- The bivariate polynomial $X_0^2 + X_1^2 + X_0 X_1 + X_0 + X_1 + 1 \in \mathbb{Z}[X_0, X_1]$
from Example 1.2. -/
noncomputable def bivariatePolyEx12 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 + MvPolynomial.X 1 + 1

/-- Definitional unfolding of `Papers.arxiv_2203_02197.bivariatePolyEx12`. -/
theorem bivariatePolyEx12_def :
    bivariatePolyEx12 =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by rfl

/-- Evaluation formula for `Papers.arxiv_2203_02197.bivariatePolyEx12`. -/
@[simp, grind =]
theorem bivariatePolyEx12_eval (x y : ℤ) :
    bivariatePolyEx12.eval ![x, y] = x ^ 2 + y ^ 2 + x * y + x + y + 1 := by
  simp [bivariatePolyEx12_def]

/-- Exact $2$-adic valuation tree of $x^2 + y^2 + xy + x + y + 1$ at levels `1`, `2`, and `3`:
level `1` consists of `(0, 0), (0, 1), (1, 0)` labeled `.terminal 0` and `(1, 1)` labeled
`.nonterminal`; level `2` consists of `(1, 1), (1, 3), (3, 1), (3, 3)` all labeled `.terminal 1`;
and level `3` is empty. -/
theorem example1_2_tree :
    bivariateTreeVertices bivariatePolyEx12 2 1 = {(0, 0), (0, 1), (1, 0), (1, 1)} ∧
    bivariateLabel bivariatePolyEx12 2 1 0 0 = .terminal 0 ∧
    bivariateLabel bivariatePolyEx12 2 1 0 1 = .terminal 0 ∧
    bivariateLabel bivariatePolyEx12 2 1 1 0 = .terminal 0 ∧
    bivariateLabel bivariatePolyEx12 2 1 1 1 = .nonterminal ∧
    bivariateTreeVertices bivariatePolyEx12 2 2 = {(1, 1), (1, 3), (3, 1), (3, 3)} ∧
    bivariateLabel bivariatePolyEx12 2 2 1 1 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx12 2 2 1 3 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx12 2 2 3 1 = .terminal 1 ∧
    bivariateLabel bivariatePolyEx12 2 2 3 3 = .terminal 1 ∧
    bivariateTreeVertices bivariatePolyEx12 2 3 = ∅ := by
  have hl1 : bivariateTreeVertices bivariatePolyEx12 2 1 = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
    ext ⟨a, b⟩
    simp only [bivariateTreeVertices_succ, bivariateTreeVertices_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_insert_iff]
    constructor
    · rintro ⟨a₀, b₀, ⟨rfl, rfl⟩, _, i, hi, j, hj, ha, hb⟩
      interval_cases i <;> interval_cases j <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, 0, ⟨rfl, rfl⟩, by simp, 0, by decide, 0, by decide, by simp, by simp⟩
      · exact ⟨0, 0, ⟨rfl, rfl⟩, by simp, 0, by decide, 1, by decide, by simp, by simp⟩
      · exact ⟨0, 0, ⟨rfl, rfl⟩, by simp, 1, by decide, 0, by decide, by simp, by simp⟩
      · exact ⟨0, 0, ⟨rfl, rfl⟩, by simp, 1, by decide, 1, by decide, by simp, by simp⟩
  have hlab00 : bivariateLabel bivariatePolyEx12 2 1 0 0 = .terminal 0 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hlab01 : bivariateLabel bivariatePolyEx12 2 1 0 1 = .terminal 0 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hlab10 : bivariateLabel bivariatePolyEx12 2 1 1 0 = .terminal 0 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hlab11 : bivariateLabel bivariatePolyEx12 2 1 1 1 = .nonterminal := by
    rw [bivariateLabel_eq_nonterminal_iff]
    simp
  have hl2 : bivariateTreeVertices bivariatePolyEx12 2 2 = {(1, 1), (1, 3), (3, 1), (3, 3)} := by
    ext ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (f := bivariatePolyEx12) (p := 2) (k := 0)
      (by decide)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hdvd⟩
      have ha4 : a < 4 := by simpa using ha
      have hb4 : b < 4 := by simpa using hb
      interval_cases a <;> interval_cases b <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨by decide, by decide, by simp⟩
  have hlab211 : bivariateLabel bivariatePolyEx12 2 2 1 1 = .terminal 1 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hlab213 : bivariateLabel bivariatePolyEx12 2 2 1 3 = .terminal 1 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hlab231 : bivariateLabel bivariatePolyEx12 2 2 3 1 = .terminal 1 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hlab233 : bivariateLabel bivariatePolyEx12 2 2 3 3 = .terminal 1 := by
    rw [bivariateLabel_eq_terminal_iff]
    exact ⟨by simp, rfl⟩
  have hl3 : bivariateTreeVertices bivariatePolyEx12 2 3 = ∅ := by
    ext ⟨a, b⟩
    rw [mem_bivariateTreeVertices_two_add_iff (f := bivariatePolyEx12) (p := 2) (k := 1)
      (by decide)]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ hdvd
    have h4 : (4 : ℤ) ∣ bivariatePolyEx12.eval ![(a : ℤ), (b : ℤ)] := by simpa using hdvd
    have hz4 : ∀ u v : ZMod 4, u ^ 2 + v ^ 2 + u * v + u + v + 1 ≠ 0 := by decide
    have hmod := congrArg (Int.cast : ℤ → ZMod 4)
      (show bivariatePolyEx12.eval ![(a : ℤ), (b : ℤ)] =
        (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + 1 by simp)
    rcases h4 with ⟨q, hq⟩
    rw [hq] at hmod
    push_cast at hmod
    have h0 : (4 : ZMod 4) = 0 := by decide
    rw [h0, zero_mul] at hmod
    exact hz4 (a : ZMod 4) (b : ZMod 4) hmod.symm
  exact ⟨hl1, hlab00, hlab01, hlab10, hlab11, hl2, hlab211, hlab213, hlab231, hlab233, hl3⟩

/-- Closed-form $2$-adic valuation of $x^2 + y^2 + xy + x + y + 1$ (Example 1.2): for all
$x, y \in \mathbb{Z}$, the polynomial never vanishes and $v_2(x^2 + y^2 + xy + x + y + 1) = 1$ if
both $x$ and $y$ are odd, and $0$ otherwise. -/
theorem example1_2_closed_form :
    ∀ x y : ℤ, bivariatePolyEx12.eval ![x, y] ≠ 0 ∧
      padicValInt 2 (bivariatePolyEx12.eval ![x, y]) = if Odd x ∧ Odd y then 1 else 0 := by
  intro x y
  rcases example1_2_tree with
    ⟨hl1, hlab00, hlab01, hlab10, _, hl2, hlab211, hlab213, hlab231, hlab233, _⟩
  by_cases hodd : Odd x ∧ Odd y
  · rw [ite_eq_left hodd]
    have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by
      rcases hodd.1 with ⟨k, rfl⟩
      omega
    have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by
      rcases hodd.2 with ⟨k, rfl⟩
      omega
    have hter : ∀ a b : ℕ, (a, b) ∈ bivariateTreeVertices bivariatePolyEx12 2 2 →
        bivariateLabel bivariatePolyEx12 2 2 a b = .terminal 1 →
        x ≡ (a : ℤ) [ZMOD (2 : ℤ) ^ 2] → y ≡ (b : ℤ) [ZMOD (2 : ℤ) ^ 2] →
        bivariatePolyEx12.eval ![x, y] ≠ 0 ∧
          padicValInt 2 (bivariatePolyEx12.eval ![x, y]) = 1 := fun a b hm hl hx hy ↦
      padicValInt_eval_eq_of_bivariateLabel_terminal Nat.prime_two (by decide : 1 ≤ 2) hm hl hx hy
    rcases hx4 with hx1 | hx3 <;> rcases hy4 with hy1 | hy3
    · exact hter 1 1 (by rw [hl2]; simp) hlab211
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
    · exact hter 1 3 (by rw [hl2]; simp) hlab213
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
    · exact hter 3 1 (by rw [hl2]; simp) hlab231
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
    · exact hter 3 3 (by rw [hl2]; simp) hlab233
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
  · rw [ite_eq_right hodd]
    have hter : ∀ a b : ℕ, (a, b) ∈ bivariateTreeVertices bivariatePolyEx12 2 1 →
        bivariateLabel bivariatePolyEx12 2 1 a b = .terminal 0 →
        x ≡ (a : ℤ) [ZMOD (2 : ℤ) ^ 1] → y ≡ (b : ℤ) [ZMOD (2 : ℤ) ^ 1] →
        bivariatePolyEx12.eval ![x, y] ≠ 0 ∧
          padicValInt 2 (bivariatePolyEx12.eval ![x, y]) = 0 := fun a b hm hl hx hy ↦
      padicValInt_eval_eq_of_bivariateLabel_terminal Nat.prime_two (by decide : 1 ≤ 1) hm hl hx hy
    rcases Int.even_or_odd x with hx_ev | hx_od
    · have hx0 : x % 2 = 0 := by rcases hx_ev with ⟨k, rfl⟩; omega
      rcases Int.even_or_odd y with hy_ev | hy_od
      · have hy0 : y % 2 = 0 := by rcases hy_ev with ⟨k, rfl⟩; omega
        exact hter 0 0 (by rw [hl1]; simp) hlab00
          (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
      · have hy1 : y % 2 = 1 := by rcases hy_od with ⟨k, rfl⟩; omega
        exact hter 0 1 (by rw [hl1]; simp) hlab01
          (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
    · have hy_ev : Even y := by
        rw [← Int.not_odd_iff_even]
        exact fun hy_od ↦ hodd ⟨hx_od, hy_od⟩
      have hx1 : x % 2 = 1 := by rcases hx_od with ⟨k, rfl⟩; omega
      have hy0 : y % 2 = 0 := by rcases hy_ev with ⟨k, rfl⟩; omega
      exact hter 1 0 (by rw [hl1]; simp) hlab10
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)

end Papers.arxiv_2203_02197
