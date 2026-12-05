module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2210_15355.Recurrence

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobsthal Formulas, Generating Functions, and Line-88 Errata

This module formalizes the exact finite-sum formulas of Jacobsthal type, the formal power series
and real analytic generating functions for $\rho_p(n)$ and $\rho_p^*(n)$ from Section 1.1
(`main.tex`, lines 85–90), and formal disproofs of the line-88
errata misattributing the $\rho_p(n)$ sum and generating function to $\rho_p^*(n)$.

## Main declarations

- `Papers.arxiv_2210_15355.jacobsthalTerm`, `Papers.arxiv_2210_15355.jacobsthalSum`:
  summands $((n - i p)!\, i!\, p^i)^{-1}$ and finite sums over $1 \le i \le \lfloor n / p \rfloor$.
- `Papers.arxiv_2210_15355.primeOrderProp_eq_sum_jacobsthal`,
  `Papers.arxiv_2210_15355.divPrimeOrderProp_eq_sum_jacobsthal`:
  exact finite-sum formulas for $\rho_p(n)$ (summing from $i = 1$) and $\rho_p^*(n)$ (summing from
  $i = 0$).
- `Papers.arxiv_2210_15355.powerSeries_divPrimeOrderProp`,
  `Papers.arxiv_2210_15355.powerSeries_primeOrderProp`,
  `Papers.arxiv_2210_15355.hasSum_divPrimeOrderProp_mul_pow`,
  `Papers.arxiv_2210_15355.hasSum_divPrimeOrderProp_succ_mul_pow`,
  `Papers.arxiv_2210_15355.hasSum_primeOrderProp_mul_pow`:
  formal power series and real analytic generating functions $\exp(x)\exp(x^p/p)$ for
  $\rho_p^*(n)$ and $\exp(x)(\exp(x^p/p) - 1)$ for $\rho_p(n)$.
- `Papers.arxiv_2210_15355.jacobsthalSum_lt_divPrimeOrderProp`,
  `Papers.arxiv_2210_15355.divPrimeOrderProp_two_two`,
  `Papers.arxiv_2210_15355.jacobsthalSum_two_two`,
  `Papers.arxiv_2210_15355.not_divPrimeOrderProp_eq_jacobsthalSum`,
  `Papers.arxiv_2210_15355.tsum_divPrimeOrderProp_succ_ne`,
  `Papers.arxiv_2210_15355.not_hasSum_divPrimeOrderProp_succ_eq_exp_sub`:
  strict inequality $\mathrm{jacobsthalSum}(p, n) < \rho_p^*(n)$ and formal disproofs of the
  line-88 misattribution of the $\rho_p(n)$ finite sum and generating function to $\rho_p^*(n)$.

## Source correspondence

All references are to `main.tex` (`arXiv:2210.15355v1`),
Section 1.1 (`\label{sec:review}`, lines 85–90):
- Jacobsthal finite sums (line 88, corrected): `jacobsthalTerm`, `jacobsthalSum`,
  `primeOrderProp_eq_sum_jacobsthal`, `divPrimeOrderProp_eq_sum_jacobsthal`.
- Generating functions (line 88, corrected): `powerSeries_divPrimeOrderProp`,
  `powerSeries_primeOrderProp`, `hasSum_divPrimeOrderProp_mul_pow`,
  `hasSum_divPrimeOrderProp_succ_mul_pow`, `hasSum_primeOrderProp_mul_pow`.
- Line-88 errata disproofs: `jacobsthalSum_lt_divPrimeOrderProp`, `divPrimeOrderProp_two_two`,
  `jacobsthalSum_two_two`, `not_divPrimeOrderProp_eq_jacobsthalSum`,
  `tsum_divPrimeOrderProp_succ_ne`, `not_hasSum_divPrimeOrderProp_succ_eq_exp_sub`.

## Formalization notes

See `Papers/arxiv_2210_15355/README.md` (`## Formalization Notes`) for the Section 1.1
(`main.tex`, line 88) discrepancy attributing $\sum_{i=1}^{\lfloor n/p \rfloor} ((n-ip)!\, i!\,
p^i)^{-1}$ and $\exp(x)(\exp(x^p/p) - 1)$ to $\rho_p^*(n)$ rather than $\rho_p(n)$ (omitting the
$i = 0$ identity term $1/n!$), formally refuted in `not_divPrimeOrderProp_eq_jacobsthalSum`,
`not_hasSum_divPrimeOrderProp_succ_eq_exp_sub`, and
`powerSeries_divPrimeOrderProp_ne_exp_mul_sub_one`.
-/

public section

namespace Papers.arxiv_2210_15355

section JacobsthalSum

/-- The $i$-th Jacobsthal summand $\frac{1}{(n - i p)!\, i!\, p^i}$ in $\mathbb{Q}$. -/
def jacobsthalTerm (p n i : ℕ) : ℚ :=
  (((n - i * p).factorial : ℚ) * (i.factorial : ℚ) * (p : ℚ) ^ i)⁻¹

/-- Definitional expansion of `jacobsthalTerm`. -/
lemma jacobsthalTerm_def (p n i : ℕ) :
    jacobsthalTerm p n i =
      (((n - i * p).factorial : ℚ) * (i.factorial : ℚ) * (p : ℚ) ^ i)⁻¹ := by rfl

/-- At $i = 0$, the Jacobsthal summand equals $1 / n!$. -/
@[simp]
lemma jacobsthalTerm_zero (p n : ℕ) : jacobsthalTerm p n 0 = ((n.factorial : ℚ))⁻¹ := by
  simp [jacobsthalTerm_def]

/-- For $p > 0$, every Jacobsthal summand is strictly positive. -/
lemma jacobsthalTerm_pos {p : ℕ} (hp : 0 < p) (n i : ℕ) : 0 < jacobsthalTerm p n i := by
  rw [jacobsthalTerm_def]
  positivity

/-- The finite Jacobsthal sum
$\sum_{i=1}^{\lfloor n/p \rfloor} \frac{1}{(n - i p)!\, i!\, p^i}$. -/
def jacobsthalSum (p n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 (n / p), jacobsthalTerm p n i

/-- Definitional expansion of `jacobsthalSum`. -/
lemma jacobsthalSum_def (p n : ℕ) :
    jacobsthalSum p n = ∑ i ∈ Finset.Icc 1 (n / p), jacobsthalTerm p n i := by rfl

/-- For $n < p$ with $0 < p$, `jacobsthalSum p n = 0`. -/
@[simp]
lemma jacobsthalSum_eq_zero_of_lt {p n : ℕ} (hnp : n < p) : jacobsthalSum p n = 0 := by
  rw [jacobsthalSum_def, Nat.div_eq_of_lt hnp]
  simp

/-- At $n = p > 0$, `jacobsthalSum p p = 1 / p`. -/
@[simp]
lemma jacobsthalSum_self {p : ℕ} (hp : 0 < p) : jacobsthalSum p p = (p : ℚ)⁻¹ := by
  rw [jacobsthalSum_def, Nat.div_self hp, Finset.Icc_self, Finset.sum_singleton,
    jacobsthalTerm_def, Nat.one_mul, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one,
    pow_one, Nat.cast_one, one_mul, one_mul]

private lemma range_succ_eq_insert_Icc (m : ℕ) :
    Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
  ext j
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma jacobsthalSum_recurrence {p n : ℕ} (hp : 0 < p) (hn : p + 1 ≤ n) :
    (n : ℚ) * jacobsthalSum p n =
      jacobsthalSum p (n - 1) + jacobsthalSum p (n - p) + (((n - p).factorial : ℚ))⁻¹ := by
  have hpn : p ≤ n := Nat.le_of_succ_le hn
  rw [jacobsthalSum_def, Finset.mul_sum]
  have hsplit : ∀ i ∈ Finset.Icc 1 (n / p),
      (n : ℚ) * jacobsthalTerm p n i =
        ((n - i * p : ℕ) : ℚ) * jacobsthalTerm p n i +
          ((i * p : ℕ) : ℚ) * jacobsthalTerm p n i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hip : i * p ≤ n := (Nat.mul_le_mul_right p hi.2).trans (Nat.div_mul_le_self n p)
    have hcast : (n : ℚ) = ((n - i * p : ℕ) : ℚ) + ((i * p : ℕ) : ℚ) := by
      exact_mod_cast (Nat.sub_add_cancel hip).symm
    rw [hcast, add_mul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hfirst : ∑ i ∈ Finset.Icc 1 (n / p), ((n - i * p : ℕ) : ℚ) * jacobsthalTerm p n i =
      jacobsthalSum p (n - 1) := by
    rw [jacobsthalSum_def]
    refine (Finset.sum_subset
      (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (Nat.sub_le n 1))) ?_).symm.trans ?_
    · intro i hi hni
      rw [Finset.mem_Icc] at hi hni
      have hlt_n : i * p ≤ n := (Nat.mul_le_mul_right p hi.2).trans (Nat.div_mul_le_self n p)
      have hnot_le : ¬ i * p ≤ n - 1 := by
        intro hle
        exact hni ⟨hi.1, (Nat.le_div_iff_mul_le hp).mpr hle⟩
      have heq : n - i * p = 0 := by omega
      simp [heq]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hle : i * p ≤ n - 1 := (Nat.le_div_iff_mul_le hp).mp hi.2
      have hsub : n - i * p = (n - 1 - i * p) + 1 := by omega
      have hpos_sub : ((n - i * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [jacobsthalTerm_def, jacobsthalTerm_def]
      have hfac : ((n - i * p).factorial : ℚ) =
          ((n - i * p : ℕ) : ℚ) * ((n - 1 - i * p).factorial : ℚ) := by
        conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]
      rw [hfac]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have h1 : ((n - 1 - i * p).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hpos_sub, h1, h2, hp0]
  have hsecond : ∑ i ∈ Finset.Icc 1 (n / p), ((i * p : ℕ) : ℚ) * jacobsthalTerm p n i =
      jacobsthalSum p (n - p) + (((n - p).factorial : ℚ))⁻¹ := by
    have hdiv_sub : n / p = (n - p) / p + 1 := by
      have h1 : (n - p) + p = n := Nat.sub_add_cancel hpn
      conv_lhs => rw [← h1, Nat.add_div_right _ hp]
    have hbij : ∑ i ∈ Finset.Icc 1 (n / p), ((i * p : ℕ) : ℚ) * jacobsthalTerm p n i =
        ∑ j ∈ Finset.range ((n - p) / p + 1), jacobsthalTerm p (n - p) j := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc, hdiv_sub] at hi
        rw [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ?_, by omega⟩
        rw [hdiv_sub]
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        have hi1 : 1 ≤ i := hi.1
        have hpi_sub : p + (i - 1) * p = i * p := by
          cases i with
          | zero => omega
          | succ k => simp [Nat.succ_mul, Nat.add_comm]
        have hsub_eq : n - i * p = n - p - (i - 1) * p := by
          rw [← hpi_sub]
          omega
        have hifac : (i.factorial : ℚ) = (i : ℚ) * (((i - 1).factorial : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : i ≠ 0)).symm
        have hpi : (p : ℚ) ^ i = (p : ℚ) * (p : ℚ) ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : (((n - p - (i - 1) * p).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (((i - 1).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [jacobsthalTerm_def, jacobsthalTerm_def, hsub_eq, hifac, hpi, Nat.cast_mul]
        field_simp [hp0, hi0, h1, h2]
    rw [hbij, range_succ_eq_insert_Icc, Finset.sum_insert (by simp), jacobsthalTerm_zero,
      jacobsthalSum_def, add_comm]
  rw [hfirst, hsecond, add_assoc]

/-- **Jacobsthal's formula for $\rho_p(n)$** (`main.tex`,
Section 1.1, line 88, corrected from $\rho_p^*$ to $\rho_p$): for any prime $p$ and
$n \in \mathbb{N}$,
$$\rho_p(n) = \sum_{i=1}^{\lfloor n/p \rfloor} \frac{1}{(n - i p)!\, i!\, p^i}.$$ -/
theorem primeOrderProp_eq_sum_jacobsthal {p : ℕ} (hp : p.Prime) (n : ℕ) :
    primeOrderProp p n = ∑ i ∈ Finset.Icc 1 (n / p), jacobsthalTerm p n i := by
  rw [← jacobsthalSum_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n p with hlt | rfl | hgt
    · rw [primeOrderProp_eq_zero_of_lt hp hlt, jacobsthalSum_eq_zero_of_lt hlt]
    · rw [primeOrderProp_self hp, jacobsthalSum_self hp.pos]
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrec1 := primeOrderProp_recurrence hp hgt
      have hrec2 := jacobsthalSum_recurrence hp.pos hgt
      rw [ih (n - 1) (by omega), ih (n - p) (by have := hp.pos; omega)] at hrec1
      rw [← hrec2] at hrec1
      exact mul_left_cancel₀ hn0 hrec1

/-- **Jacobsthal's formula for $\rho_p^*(n)$** (`main.tex`,
Section 1.1, lines 85–88, repaired to include the $i = 0$ identity term $\frac{1}{n!}$): for any
prime $p$ and $n \in \mathbb{N}$,
$$\rho_p^*(n) = \sum_{i=0}^{\lfloor n/p \rfloor} \frac{1}{(n - i p)!\, i!\, p^i}.$$ -/
theorem divPrimeOrderProp_eq_sum_jacobsthal {p : ℕ} (hp : p.Prime) (n : ℕ) :
    divPrimeOrderProp p n = ∑ i ∈ Finset.range (n / p + 1), jacobsthalTerm p n i := by
  rw [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp hp n,
    primeOrderProp_eq_sum_jacobsthal hp n, range_succ_eq_insert_Icc, Finset.sum_insert (by simp),
    jacobsthalTerm_zero]

end JacobsthalSum

section GeneratingFunctions

/-- **Formal power series generating function for $\rho_p^*(n)$**:
$$\sum_{n=0}^{\infty} \rho_p^*(n) X^n = \exp(X) \exp(X^p / p) \quad
\text{in } \mathbb{Q}\llbracket X \rrbracket.$$ -/
theorem powerSeries_divPrimeOrderProp {p : ℕ} (hp : p.Prime) :
    PowerSeries.mk (divPrimeOrderProp p) =
      PowerSeries.exp ℚ *
        PowerSeries.expand p hp.ne_zero (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ)) := by
  ext n
  rw [PowerSeries.coeff_mk, divPrimeOrderProp_eq_sum_jacobsthal hp n, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦
      (PowerSeries.exp ℚ).coeff k *
        (PowerSeries.expand p hp.ne_zero
          (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff l]
  let S := (Finset.range (n + 1)).filter fun k ↦ p ∣ k
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      (PowerSeries.exp ℚ).coeff (n - k) *
        (PowerSeries.expand p hp.ne_zero
          (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff k =
      ∑ k ∈ S,
        (PowerSeries.exp ℚ).coeff (n - k) *
          (PowerSeries.expand p hp.ne_zero
            (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hpk : p ∣ k
    · simp [hpk]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hpk h).elim,
        PowerSeries.coeff_expand_of_not_dvd (p := p) (hp := hp.ne_zero) _ hpk, mul_zero]
  have hflip : ∑ k ∈ Finset.range (n + 1),
      (PowerSeries.exp ℚ).coeff k *
        (PowerSeries.expand p hp.ne_zero
          (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.exp ℚ).coeff (n - k) *
          (PowerSeries.expand p hp.ne_zero
            (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff k := by
    rw [← Finset.sum_range_reflect (fun k ↦
      (PowerSeries.exp ℚ).coeff k *
        (PowerSeries.expand p hp.ne_zero
          (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [Nat.sub_sub_self hk_le]
  rw [hflip, hsplit]
  refine Finset.sum_bij (fun i _ ↦ i * p) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    have h1 : i ≤ n / p := Nat.lt_succ_iff.mp hi
    have h2 := (Nat.mul_le_mul_right p h1).trans (Nat.div_mul_le_self n p)
    exact ⟨by omega, dvd_mul_left p i⟩
  · intro i₁ _ i₂ _ heq
    exact mul_right_cancel₀ hp.ne_zero heq
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨j, hj⟩ := hk.2
    have hj_lt : p * j < n + 1 := hj ▸ hk.1
    refine ⟨j, Finset.mem_range.mpr ?_, by rw [hj, mul_comm]⟩
    have hle : j ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)
    omega
  · intro i _
    have hexp_eq : (PowerSeries.expand p hp.ne_zero
        (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ))).coeff (i * p) =
        ((p : ℚ)⁻¹) ^ i * (1 / (i.factorial : ℚ)) := by
      rw [mul_comm i p, PowerSeries.coeff_expand_mul (p := p) (hp := hp.ne_zero),
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
        RingHom.id_apply]
    rw [hexp_eq, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      jacobsthalTerm_def]
    simp only [one_div, inv_pow]
    ring

/-- **Formal power series generating function for $\rho_p(n)$** (repaired form of `main.tex`
line 88):
$$\sum_{n=0}^{\infty} \rho_p(n) X^n = \exp(X) \bigl(\exp(X^p / p) - 1\bigr) \quad
\text{in } \mathbb{Q}\llbracket X \rrbracket.$$ -/
theorem powerSeries_primeOrderProp {p : ℕ} (hp : p.Prime) :
    PowerSeries.mk (primeOrderProp p) =
      PowerSeries.exp ℚ *
        (PowerSeries.expand p hp.ne_zero (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ)) -
          1) := by
  rw [mul_sub, mul_one, ← powerSeries_divPrimeOrderProp hp]
  ext n
  simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, one_div]
  rw [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp hp n]
  ring

/-- **Real analytic generating function for $\rho_p^*(n)$**: for every prime $p$ and
$x \in \mathbb{R}$,
$$\sum_{n=0}^{\infty} \rho_p^*(n) x^n = \exp(x) \exp(x^p / p).$$ -/
theorem hasSum_divPrimeOrderProp_mul_pow {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (divPrimeOrderProp p n : ℝ) * x ^ n)
      (Real.exp x * Real.exp (x ^ p / p)) := by
  let f : ℕ → ℝ := fun m ↦ x ^ m / (m.factorial : ℝ)
  let g : ℕ → ℝ := fun k ↦
    if p ∣ k then (x ^ p / (p : ℝ)) ^ (k / p) / ((k / p).factorial : ℝ) else 0
  have hf_sum : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hf_norm : Summable fun m ↦ ‖f m‖ := by
    simpa [f] using NormedSpace.norm_expSeries_div_summable x
  have hg_base : HasSum (fun i : ℕ ↦ (x ^ p / (p : ℝ)) ^ i / (i.factorial : ℝ))
      (Real.exp (x ^ p / p)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x ^ p / (p : ℝ))
  have hg_inj : Function.Injective (fun i : ℕ ↦ p * i) := mul_right_injective₀ hp.ne_zero
  have hg_sum : HasSum g (Real.exp (x ^ p / p)) := by
    rw [← hg_inj.hasSum_iff]
    · convert hg_base using 1
      ext i
      simp [g, Nat.mul_div_right i hp.pos]
    · intro k hk
      simp only [Set.mem_range, not_exists] at hk
      have hndvd : ¬ p ∣ k := fun ⟨i, hi⟩ ↦ hk i hi.symm
      simp [g, hndvd]
  have hg_norm_base : Summable fun i : ℕ ↦ ‖(x ^ p / (p : ℝ)) ^ i / (i.factorial : ℝ)‖ :=
    NormedSpace.norm_expSeries_div_summable (x ^ p / (p : ℝ))
  have hg_norm : Summable fun k ↦ ‖g k‖ := by
    rw [← hg_inj.summable_iff]
    · convert hg_norm_base using 1
      ext i
      simp only [Function.comp_apply, g]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_right p i)).elim)]
      simp [Nat.mul_div_right i hp.pos]
    · intro k hk
      simp only [Set.mem_range, not_exists] at hk
      have hndvd : ¬ p ∣ k := fun ⟨i, hi⟩ ↦ hk i hi.symm
      simp [g, hndvd]
  have hprod := hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  rw [hg_sum.tsum_eq, hf_sum.tsum_eq, mul_comm (Real.exp (x ^ p / p))] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [divPrimeOrderProp_eq_sum_jacobsthal hp n]
  push_cast [Finset.sum_mul]
  let S := (Finset.range (n + 1)).filter fun k ↦ p ∣ k
  have hfilter : ∑ k ∈ Finset.range (n + 1), g k * f (n - k) = ∑ k ∈ S, g k * f (n - k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hpk : p ∣ k
    · simp [hpk]
    · simp [g, hpk]
  rw [hfilter]
  refine Finset.sum_bij (fun i _ ↦ p * i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    have h1 : i ≤ n / p := Nat.lt_succ_iff.mp hi
    have h2 := (Nat.mul_le_mul_left p h1).trans (Nat.mul_div_le n p)
    exact ⟨by omega, dvd_mul_right p i⟩
  · intro i₁ _ i₂ _ heq
    exact mul_left_cancel₀ hp.ne_zero heq
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨i, rfl⟩ := hk.2
    refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    have hle : i ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hip : p * i ≤ n :=
      (Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hi)).trans (Nat.mul_div_le n p)
    have hx_pow : x ^ (p * i) * x ^ (n - p * i) = x ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hip]
    simp only [g, f, ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_right p i)).elim),
      Nat.mul_div_right i hp.pos, jacobsthalTerm_def, Rat.cast_inv, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_pow]
    rw [mul_comm i p, div_pow, ← pow_mul]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((n - p * i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc (((n - p * i).factorial : ℝ) * (i.factorial : ℝ) * (p : ℝ) ^ i)⁻¹ * x ^ n
      _ = (x ^ (p * i) * x ^ (n - p * i)) *
            (((n - p * i).factorial : ℝ) * (i.factorial : ℝ) * (p : ℝ) ^ i)⁻¹ := by
        rw [hx_pow, mul_comm]
      _ = ((x ^ (p * i) / (p : ℝ) ^ i) / (i.factorial : ℝ)) *
            (x ^ (n - p * i) / ((n - p * i).factorial : ℝ)) := by
        field_simp [hp0, h1, h2]

/-- **Real analytic generating function for $\rho_p^*(n)$ starting at $n = 1$**:
$$\sum_{n=1}^{\infty} \rho_p^*(n) x^n = \exp(x) \exp(x^p / p) - 1.$$ -/
theorem hasSum_divPrimeOrderProp_succ_mul_pow {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (divPrimeOrderProp p (n + 1) : ℝ) * x ^ (n + 1))
      (Real.exp x * Real.exp (x ^ p / p) - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_divPrimeOrderProp_mul_pow hp x)
  have h0 : (divPrimeOrderProp p 0 : ℝ) * x ^ 0 = 1 := by
    rw [divPrimeOrderProp_eq_sum_jacobsthal hp 0]
    simp
  rw [Finset.sum_range_one, h0] at h
  exact h

/-- **Real analytic generating function for $\rho_p(n)$** (repaired form of `main.tex` line 88):
for every prime $p$ and $x \in \mathbb{R}$,
$$\sum_{n=1}^{\infty} \rho_p(n) x^n = \exp(x) \bigl(\exp(x^p / p) - 1\bigr).$$ -/
theorem hasSum_primeOrderProp_mul_pow {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (primeOrderProp p (n + 1) : ℝ) * x ^ (n + 1))
      (Real.exp x * (Real.exp (x ^ p / p) - 1)) := by
  have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hexp1 : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
  have hsub := (hasSum_divPrimeOrderProp_succ_mul_pow hp x).sub hexp1
  have htarget : (Real.exp x * Real.exp (x ^ p / p) - 1) - (Real.exp x - 1) =
      Real.exp x * (Real.exp (x ^ p / p) - 1) := by ring
  rw [htarget] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  rw [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp hp (n + 1)]
  push_cast
  ring

/-- **Complex analytic generating function for $\rho_p^*(n)$**: for every prime $p$ and
$z \in \mathbb{C}$,
$$\sum_{n=0}^{\infty} \rho_p^*(n) z^n = \exp(z) \exp(z^p / p).$$ -/
theorem hasSum_divPrimeOrderProp_mul_pow_complex {p : ℕ} (hp : p.Prime) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (divPrimeOrderProp p n : ℂ) * z ^ n)
      (Complex.exp z * Complex.exp (z ^ p / p)) := by
  let f : ℕ → ℂ := fun m ↦ z ^ m / (m.factorial : ℂ)
  let g : ℕ → ℂ := fun k ↦
    if p ∣ k then (z ^ p / (p : ℂ)) ^ (k / p) / ((k / p).factorial : ℂ) else 0
  have hf_sum : HasSum f (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hf_norm : Summable fun m ↦ ‖f m‖ := by
    simpa [f] using NormedSpace.norm_expSeries_div_summable z
  have hg_base : HasSum (fun i : ℕ ↦ (z ^ p / (p : ℂ)) ^ i / (i.factorial : ℂ))
      (Complex.exp (z ^ p / p)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z ^ p / (p : ℂ))
  have hg_inj : Function.Injective (fun i : ℕ ↦ p * i) := mul_right_injective₀ hp.ne_zero
  have hg_sum : HasSum g (Complex.exp (z ^ p / p)) := by
    rw [← hg_inj.hasSum_iff]
    · convert hg_base using 1
      ext i
      simp [g, Nat.mul_div_right i hp.pos]
    · intro k hk
      simp only [Set.mem_range, not_exists] at hk
      have hndvd : ¬ p ∣ k := fun ⟨i, hi⟩ ↦ hk i hi.symm
      simp [g, hndvd]
  have hg_norm_base : Summable fun i : ℕ ↦ ‖(z ^ p / (p : ℂ)) ^ i / (i.factorial : ℂ)‖ :=
    NormedSpace.norm_expSeries_div_summable (z ^ p / (p : ℂ))
  have hg_norm : Summable fun k ↦ ‖g k‖ := by
    rw [← hg_inj.summable_iff]
    · convert hg_norm_base using 1
      ext i
      simp only [Function.comp_apply, g]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_right p i)).elim)]
      simp [Nat.mul_div_right i hp.pos]
    · intro k hk
      simp only [Set.mem_range, not_exists] at hk
      have hndvd : ¬ p ∣ k := fun ⟨i, hi⟩ ↦ hk i hi.symm
      simp [g, hndvd]
  have hprod := hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  rw [hg_sum.tsum_eq, hf_sum.tsum_eq, mul_comm (Complex.exp (z ^ p / p))] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [divPrimeOrderProp_eq_sum_jacobsthal hp n]
  push_cast [Finset.sum_mul]
  let S := (Finset.range (n + 1)).filter fun k ↦ p ∣ k
  have hfilter : ∑ k ∈ Finset.range (n + 1), g k * f (n - k) = ∑ k ∈ S, g k * f (n - k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hpk : p ∣ k
    · simp [hpk]
    · simp [g, hpk]
  rw [hfilter]
  refine Finset.sum_bij (fun i _ ↦ p * i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    have h1 : i ≤ n / p := Nat.lt_succ_iff.mp hi
    have h2 := (Nat.mul_le_mul_left p h1).trans (Nat.mul_div_le n p)
    exact ⟨by omega, dvd_mul_right p i⟩
  · intro i₁ _ i₂ _ heq
    exact mul_left_cancel₀ hp.ne_zero heq
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨i, rfl⟩ := hk.2
    refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    have hle : i ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hip : p * i ≤ n :=
      (Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hi)).trans (Nat.mul_div_le n p)
    have hz_pow : z ^ (p * i) * z ^ (n - p * i) = z ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hip]
    simp only [g, f, ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_right p i)).elim),
      Nat.mul_div_right i hp.pos, jacobsthalTerm_def, Rat.cast_inv, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_pow]
    rw [mul_comm i p, div_pow, ← pow_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((n - p * i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc (((n - p * i).factorial : ℂ) * (i.factorial : ℂ) * (p : ℂ) ^ i)⁻¹ * z ^ n
      _ = (z ^ (p * i) * z ^ (n - p * i)) *
            (((n - p * i).factorial : ℂ) * (i.factorial : ℂ) * (p : ℂ) ^ i)⁻¹ := by
        rw [hz_pow, mul_comm]
      _ = ((z ^ (p * i) / (p : ℂ) ^ i) / (i.factorial : ℂ)) *
            (z ^ (n - p * i) / ((n - p * i).factorial : ℂ)) := by
        field_simp [hp0, h1, h2]

end GeneratingFunctions

section Line88Errata

/-- Strict inequality $\sum_{i=1}^{\lfloor n/p \rfloor} \frac{1}{(n - i p)!\, i!\, p^i} <
\rho_p^*(n)$ for every prime $p$ and $n \in \mathbb{N}$: the finite Jacobsthal sum omits the
$i = 0$ identity term $\frac{1}{n!}$. -/
theorem jacobsthalSum_lt_divPrimeOrderProp {p : ℕ} (hp : p.Prime) (n : ℕ) :
    jacobsthalSum p n < divPrimeOrderProp p n := by
  have h1 : primeOrderProp p n = jacobsthalSum p n := by
    rw [primeOrderProp_eq_sum_jacobsthal hp n, ← jacobsthalSum_def]
  rw [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp hp n, h1]
  have hpos : (0 : ℚ) < ((n.factorial : ℚ))⁻¹ := by positivity
  linarith

/-- Concrete value $\rho_2^*(2) = 1$: every element of $S_2$ satisfies $g^2 = 1$. -/
theorem divPrimeOrderProp_two_two : divPrimeOrderProp 2 2 = 1 := by
  rw [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp Nat.prime_two 2,
    primeOrderProp_self Nat.prime_two]
  norm_num [Nat.factorial]

/-- Concrete value of the finite Jacobsthal sum at $p = 2, n = 2$:
$\sum_{i=1}^{\lfloor 2/2 \rfloor} \frac{1}{(2 - 2i)!\, i!\, 2^i} = \frac{1}{2}$. -/
theorem jacobsthalSum_two_two : jacobsthalSum 2 2 = 1 / 2 := by
  rw [jacobsthalSum_self (by decide : 0 < 2)]
  norm_num

/-- Disproof of the finite-sum identity attributed to $\rho_p^*(n)$ in
`main.tex`, line 88: under all standing assumptions ($p$ prime,
$n \ge p$), the witness $(p, n) = (2, 2)$ satisfies $\rho_2^*(2) = 1 \ne 1/2 =
\mathrm{jacobsthalSum}(2, 2)$. -/
theorem not_divPrimeOrderProp_eq_jacobsthalSum :
    ¬ (∀ p n : ℕ, p.Prime → p ≤ n → divPrimeOrderProp p n = jacobsthalSum p n) := by
  intro h
  have heq := h 2 2 Nat.prime_two le_rfl
  rw [divPrimeOrderProp_two_two, jacobsthalSum_two_two] at heq
  norm_num at heq

/-- For every prime $p$ and nonzero $x \in \mathbb{R}$, the generating series
$\sum_{n=1}^{\infty} \rho_p^*(n) x^n$ does not equal $\exp(x)(\exp(x^p/p) - 1)$
(cf. `main.tex`, line 88). -/
theorem tsum_divPrimeOrderProp_succ_ne {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : x ≠ 0) :
    (∑' n : ℕ, (divPrimeOrderProp p (n + 1) : ℝ) * x ^ (n + 1)) ≠
      Real.exp x * (Real.exp (x ^ p / p) - 1) := by
  rw [(hasSum_divPrimeOrderProp_succ_mul_pow hp x).tsum_eq]
  intro heq
  have hexp : Real.exp x = 1 := by linarith
  exact hx ((Real.exp_eq_one_iff x).mp hexp)

/-- Disproof of the generating function identity attributed to $\rho_p^*(n)$ in
`main.tex`, line 88, using the witness $(p, x) = (2, 1)$. -/
theorem not_hasSum_divPrimeOrderProp_succ_eq_exp_sub :
    ¬ (∀ p : ℕ, ∀ x : ℝ, p.Prime →
      HasSum (fun n : ℕ ↦ (divPrimeOrderProp p (n + 1) : ℝ) * x ^ (n + 1))
        (Real.exp x * (Real.exp (x ^ p / p) - 1))) := by
  intro h
  exact tsum_divPrimeOrderProp_succ_ne Nat.prime_two one_ne_zero (h 2 1 Nat.prime_two).tsum_eq

/-- Formal power series refutation of the line-88 generating function attribution to $\rho_p^*(n)$:
$\sum_{n=0}^{\infty} \rho_p^*(n) X^n \neq \exp(X)(\exp(X^p / p) -
  1)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem powerSeries_divPrimeOrderProp_ne_exp_mul_sub_one {p : ℕ} (hp : p.Prime) :
    PowerSeries.mk (divPrimeOrderProp p) ≠
      PowerSeries.exp ℚ *
        (PowerSeries.expand p hp.ne_zero (PowerSeries.rescale (p : ℚ)⁻¹ (PowerSeries.exp ℚ)) -
          1) := by
  rw [← powerSeries_primeOrderProp hp]
  intro h
  have hc0 := congrArg (PowerSeries.coeff 0) h
  simp [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp hp 0,
    primeOrderProp_eq_zero_of_lt hp hp.pos] at hc0

end Line88Errata

end Papers.arxiv_2210_15355
