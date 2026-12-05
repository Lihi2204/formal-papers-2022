module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   r-associated Stirling numbers", arXiv:2206.10194 (v1), https://arxiv.org/abs/2206.10194v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import PaperLib.Combinatorics.Enumerative.RestrictedStirling
public import Papers.arxiv_2206_10194.Prelims
public import Papers.arxiv_2206_10194.Section1Series

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Degenerate $r$-Associated Stirling Numbers of the Second Kind

Formal, algebraic, and real-analytic theory of $S_{2, \lambda}^{(r)}(n, k)$ and
$\phi_{n, \lambda}^{(r)}(x)$ from Section 2 of Taekyun Kim and Dae San Kim, *Degenerate
$r$-associated Stirling numbers* (`arXiv:2206.10194v1`).

## Main declarations

- Eq. (12) & Bell bridge: `degAssocExpTrunc`, `degAssocStirlingSecond`, `degAssocStirlingSecondPow`,
  `degAssocExpTrunc_pow_eq_factorial_smul`, `degAssocStirlingSecond_eq_zero_of_lt_mul`,
  `degAssocStirlingSecond_eq_partialBellPoly`.
- Eq. (14)--(15) & Theorem 1: `degAssocStirlingSecond_eq_sum_piAntidiag`,
  `degAssocStirlingSecond_eq_sum_binomial`, `degAssocBellPoly`, `exp_C_mul_degAssocExpTrunc`,
  `degAssocBellPoly_eq_sum`.
- Real EGFs, Theorem 2 & specializations: `Real.hasSum_degAssocStirlingSecond_div_factorial`,
  `Real.hasSum_degAssocBellPoly`, `degAssocStirlingSecond_succ_succ`,
  `degAssocStirlingSecond_succ`, `degAssocStirlingSecond_one_left`,
  `degAssocStirlingSecond_one_rec`, `degAssocStirlingSecond_zero_left`,
  `tendsto_degAssocStirlingSecond_zero`, `exists_degAssocStirlingSecond_witness`.
-/

public section

namespace Papers.arxiv_2206_10194

open Finset Combinatorics
open scoped Topology PowerSeries

/-! ### Truncated degenerate exponential and eq. (12) -/

section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $r$-truncated degenerate exponential formal power series
$e_\lambda(X) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} X^l \in R\llbracket X \rrbracket$. -/
@[expose] noncomputable def degAssocExpTrunc (lam : R) (r : ℕ) : R⟦X⟧ :=
  PowerSeries.degExp lam 1 - ∑ l ∈ Finset.range r,
    algebraMap ℚ R (1 / (l.factorial : ℚ)) •
      (degenerateDescFactorial lam 1 l • (PowerSeries.X : R⟦X⟧) ^ l)

/-- Definitional unfolding of `degAssocExpTrunc`. -/
theorem degAssocExpTrunc_def (lam : R) (r : ℕ) :
    degAssocExpTrunc lam r = PowerSeries.degExp lam 1 - ∑ l ∈ Finset.range r,
      algebraMap ℚ R (1 / (l.factorial : ℚ)) •
        (degenerateDescFactorial lam 1 l • (PowerSeries.X : R⟦X⟧) ^ l) := rfl

@[simp] theorem coeff_degAssocExpTrunc (lam : R) (r n : ℕ) :
    PowerSeries.coeff n (degAssocExpTrunc lam r) =
      if n < r then 0
      else algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateDescFactorial lam 1 n := by
  rw [degAssocExpTrunc_def, map_sub, PowerSeries.coeff_degExp, Algebra.smul_def, map_sum]
  simp_rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range, one_div]
  split_ifs <;> simp

@[simp] theorem constantCoeff_degAssocExpTrunc_of_pos (lam : R) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff (degAssocExpTrunc lam r) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degAssocExpTrunc]
  simp [show 0 < r from hr]

@[simp] theorem map_degAssocExpTrunc {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r : ℕ) :
    PowerSeries.map f (degAssocExpTrunc lam r) = degAssocExpTrunc (f lam) r := by
  ext n; rw [PowerSeries.coeff_map, coeff_degAssocExpTrunc, coeff_degAssocExpTrunc, apply_ite f,
    map_zero, map_mul, RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial, map_one]

@[simp] theorem degAssocExpTrunc_one (lam : R) :
    degAssocExpTrunc lam 1 = PowerSeries.degExp lam 1 - 1 := by simp [degAssocExpTrunc_def]

/-- Divisibility $(X^r) \mid e_\lambda(X) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} X^l$
in $R\llbracket X \rrbracket$. -/
theorem X_pow_dvd_degAssocExpTrunc (lam : R) (r : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ r ∣ degAssocExpTrunc lam r :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by simp [hn]

/-- The degenerate $r$-associated Stirling number of the second kind
$S_{2, \lambda}^{(r)}(n, k) = \frac{n!}{k!}\, [X^n]\!\left(
e_\lambda(X) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} X^l\right)^k$ in a commutative
$\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def degAssocStirlingSecond (lam : R) (r n k : ℕ) : R :=
  (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
    PowerSeries.coeff n ((degAssocExpTrunc lam r) ^ k)

/-- Definitional unfolding of `degAssocStirlingSecond`. -/
theorem degAssocStirlingSecond_def (lam : R) (r n k : ℕ) :
    degAssocStirlingSecond lam r n k = (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      PowerSeries.coeff n ((degAssocExpTrunc lam r) ^ k) := rfl

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`degAssocStirlingSecond`. -/
theorem RingHom.map_degAssocStirlingSecond {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r n k : ℕ) :
    f (degAssocStirlingSecond lam r n k) = degAssocStirlingSecond (f lam) r n k := by
  rw [degAssocStirlingSecond_def, degAssocStirlingSecond_def, map_mul, map_mul, map_natCast,
    RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map, map_pow, map_degAssocExpTrunc]

@[simp] theorem degAssocStirlingSecond_zero_zero (lam : R) (r : ℕ) :
    degAssocStirlingSecond lam r 0 0 = 1 := by simp [degAssocStirlingSecond_def]

@[simp] theorem degAssocStirlingSecond_zero_succ (lam : R) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    degAssocStirlingSecond lam r 0 (k + 1) = 0 := by
  rw [degAssocStirlingSecond_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_degAssocExpTrunc_of_pos lam hr, zero_pow (Nat.succ_ne_zero k), mul_zero]

@[simp] theorem degAssocStirlingSecond_succ_zero (lam : R) (r n : ℕ) :
    degAssocStirlingSecond lam r (n + 1) 0 = 0 := by simp [degAssocStirlingSecond_def]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$. -/
@[expose] noncomputable def degAssocStirlingSecondPow (lam : R) (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingSecond lam r n k

/-- Definitional unfolding of `degAssocStirlingSecondPow`. -/
theorem degAssocStirlingSecondPow_def (lam : R) (r k : ℕ) :
    degAssocStirlingSecondPow lam r k = PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingSecond lam r n k := rfl

@[simp] theorem coeff_degAssocStirlingSecondPow (lam : R) (r k n : ℕ) :
    PowerSeries.coeff n (degAssocStirlingSecondPow lam r k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingSecond lam r n k :=
  PowerSeries.coeff_mk _ _

private lemma rat_inv_factorial_mul_natCast (m : ℕ) :
    algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]

private lemma inv_factorial_succ_mul (m : ℕ) :
    algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * ((m : R) + 1) =
      algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
  rw [show (m : R) + 1 = algebraMap ℚ R ((m : ℚ) + 1) by simp, ← map_mul]
  congr 1; rw [Nat.factorial_succ]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), show (m : ℚ) + 1 ≠ 0 by positivity]

/-- Formal exponential generating identity (eq. (12)):
$\left(e_\lambda(X) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} X^l\right)^k =
k!\, \sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n, k) \frac{X^n}{n!}$. -/
theorem degAssocExpTrunc_pow_eq_factorial_smul (lam : R) (r k : ℕ) :
    (degAssocExpTrunc lam r) ^ k = (k.factorial : R) • degAssocStirlingSecondPow lam r k := by
  ext n; rw [PowerSeries.coeff_smul, coeff_degAssocStirlingSecondPow, degAssocStirlingSecond_def,
    smul_eq_mul]
  linear_combination -(PowerSeries.coeff n ((degAssocExpTrunc lam r) ^ k)) *
      rat_inv_factorial_mul_natCast (R := R) k - ((k.factorial : R) * (algebraMap ℚ R
        (1 / (k.factorial : ℚ)) * PowerSeries.coeff n ((degAssocExpTrunc lam r) ^ k))) *
      rat_inv_factorial_mul_natCast (R := R) n

/-- Vanishing below the $r$-associated threshold: $S_{2, \lambda}^{(r)}(n, k) = 0$ whenever
$n < k r$. -/
theorem degAssocStirlingSecond_eq_zero_of_lt_mul (lam : R) {r n k : ℕ} (h : n < k * r) :
    degAssocStirlingSecond lam r n k = 0 := by
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (k * r) ∣ (degAssocExpTrunc lam r) ^ k := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (X_pow_dvd_degAssocExpTrunc lam r) k
  rw [degAssocStirlingSecond_def, PowerSeries.X_pow_dvd_iff.mp hdvd n h, mul_zero]

/-- Partial exponential Bell polynomial representation for $r \ge 1$:
$S_{2, \lambda}^{(r)}(n, k) = B_{n, k}\bigl(\mathbf{1}_{l \ge r} (1)_{l, \lambda}\bigr)$. -/
theorem degAssocStirlingSecond_eq_partialBellPoly (lam : R) {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    degAssocStirlingSecond lam r n k =
      partialBellPoly n k (fun l ↦ if r ≤ l then degenerateDescFactorial lam 1 l else 0) := by
  let x : ℕ → R := fun l ↦ if r ≤ l then degenerateDescFactorial lam 1 l else 0
  have hmk : (PowerSeries.mk fun i ↦
        if i = 0 then 0 else algebraMap ℚ R (1 / (i.factorial : ℚ)) * x i) =
      degAssocExpTrunc lam r := by
    ext i; rw [PowerSeries.coeff_mk, coeff_degAssocExpTrunc]
    by_cases hir : i < r
    · simp [x, hir, Nat.not_le_of_gt hir]
    · have hi0 : i ≠ 0 := by omega
      simp [x, hir, Nat.le_of_not_lt hir, hi0]
  have hgen := congrArg (PowerSeries.coeff n)
    (PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly (R := R) k x)
  rw [hmk, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hgen
  rw [degAssocStirlingSecond_def, mul_assoc, hgen, ← mul_assoc, mul_comm (n.factorial : R),
    rat_inv_factorial_mul_natCast, one_mul]

/-! ### Multinomial and alternating binomial-sum formulas (eq. 14) -/

/-- First identity of eq. (14): for all $r, n, k \in \mathbb{N}$,
$S_{2, \lambda}^{(r)}(n, k) = \frac{1}{k!} \sum_{\substack{l_1 + \cdots + l_k = n \\ l_i \ge r}}
\frac{n!}{l_1! \cdots l_k!} \prod_{i=1}^{k} (1)_{l_i, \lambda}$. -/
theorem degAssocStirlingSecond_eq_sum_piAntidiag (lam : R) (r n k : ℕ) :
    degAssocStirlingSecond lam r n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ l ∈ ((Finset.univ : Finset (Fin k)).piAntidiag n).filter (fun l ↦ ∀ i : Fin k, r ≤ l i),
          (n.factorial : R) * algebraMap ℚ R (1 / ∏ i : Fin k, ((l i).factorial : ℚ)) *
            ∏ i : Fin k, degenerateDescFactorial lam 1 (l i) := by
  have hbij : ∑ l ∈ (Finset.univ : Finset (Fin k)).finsuppAntidiag n,
        ∏ i : Fin k, PowerSeries.coeff (l i) (degAssocExpTrunc lam r) =
      ∑ l ∈ (Finset.univ : Finset (Fin k)).piAntidiag n,
        ∏ i : Fin k, PowerSeries.coeff (l i) (degAssocExpTrunc lam r) :=
    (Finset.sum_bij (fun l _ ↦ (Finsupp.equivFunOnFinite.symm l : Fin k →₀ ℕ))
      (fun l hl ↦ mem_finsuppAntidiag.mpr ⟨(mem_piAntidiag.mp hl).1, subset_univ _⟩)
      (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)
      (fun f hf ↦ ⟨f, mem_piAntidiag.mpr ⟨(mem_finsuppAntidiag.mp hf).1, fun _ _ ↦ mem_univ _⟩,
        Finsupp.ext fun _ ↦ rfl⟩) (fun _ _ ↦ rfl)).symm
  have hcoeff : PowerSeries.coeff n ((degAssocExpTrunc lam r) ^ k) =
      ∑ l ∈ ((Finset.univ : Finset (Fin k)).piAntidiag n).filter (fun l ↦ ∀ i : Fin k, r ≤ l i),
        algebraMap ℚ R (1 / ∏ i : Fin k, ((l i).factorial : ℚ)) *
          ∏ i : Fin k, degenerateDescFactorial lam 1 (l i) := by
    rw [show (degAssocExpTrunc lam r) ^ k =
        ∏ _i ∈ (Finset.univ : Finset (Fin k)), degAssocExpTrunc lam r by simp,
      PowerSeries.coeff_prod, hbij, Finset.sum_filter]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hl : ∀ i : Fin k, r ≤ l i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; simp_rw [coeff_degAssocExpTrunc]
      rw [prod_congr rfl (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hl i) (by omega)),
        prod_mul_distrib, ← map_prod (algebraMap ℚ R), prod_div_distrib, prod_const_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      push Not at hl; obtain ⟨i₀, hi₀⟩ := hl
      exact prod_eq_zero (mem_univ i₀) (by simp [coeff_degAssocExpTrunc, hi₀])
  rw [degAssocStirlingSecond_def, hcoeff, mul_sum, mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

private lemma degExp_one_pow (lam : R) (j : ℕ) :
    (PowerSeries.degExp lam 1) ^ j = PowerSeries.degExp lam (j : R) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ]

/-- Second identity of eq. (14): for $k r \le n$,
$S_{2, \lambda}^{(r)}(n, k) = \frac{1}{k!} \sum_{m=0}^{k} \binom{k}{m} (-1)^m
\sum_{l_1, \dots, l_m = 0}^{r - 1} \frac{n!}{l_1! \cdots l_m!\, (n - l_1 - \cdots - l_m)!}
\left(\prod_{j=1}^{m} (1)_{l_j, \lambda}\right) (k - m)_{n - l_1 - \cdots - l_m, \lambda}$. -/
theorem degAssocStirlingSecond_eq_sum_binomial (lam : R) {r n k : ℕ} (hkr : k * r ≤ n) :
    degAssocStirlingSecond lam r n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ m ∈ Finset.range (k + 1), (k.choose m : R) * (-1 : R) ^ m *
          ∑ l ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range r),
            (n.factorial : R) *
              algebraMap ℚ R
                (1 / ((∏ j : Fin m, ((l j).factorial : ℚ)) *
                  ((n - ∑ j : Fin m, l j).factorial : ℚ))) *
              (∏ j : Fin m, degenerateDescFactorial lam 1 (l j)) *
              degenerateDescFactorial lam ((k - m : ℕ) : R) (n - ∑ j : Fin m, l j) := by
  let E : R⟦X⟧ := PowerSeries.degExp lam 1
  let T : R⟦X⟧ := ∑ l ∈ Finset.range r,
    PowerSeries.C (algebraMap ℚ R (1 / (l.factorial : ℚ)) * degenerateDescFactorial lam 1 l) *
      (PowerSeries.X : R⟦X⟧) ^ l
  have htrunc : degAssocExpTrunc lam r = (-T) + E := by
    rw [degAssocExpTrunc_def, sub_eq_neg_add]; congr 2
    exact sum_congr rfl fun l _ ↦ by simp only [PowerSeries.smul_eq_C_mul, map_mul, mul_assoc]
  have hpow : (degAssocExpTrunc lam r) ^ k = ∑ m ∈ Finset.range (k + 1),
      PowerSeries.C ((k.choose m : R) * (-1 : R) ^ m) * (T ^ m * E ^ (k - m)) := by
    rw [htrunc, add_pow]; refine sum_congr rfl fun m _ ↦ ?_
    rw [neg_eq_neg_one_mul]
    simp only [mul_pow, map_mul, map_natCast, map_pow, map_neg, map_one]; ring
  have hT_pow : ∀ m : ℕ, T ^ m = ∑ l ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range r),
      PowerSeries.C (∏ j : Fin m,
        algebraMap ℚ R (1 / ((l j).factorial : ℚ)) * degenerateDescFactorial lam 1 (l j)) *
        (PowerSeries.X : R⟦X⟧) ^ (∑ j : Fin m, l j) := fun m ↦ by
    dsimp only [T]; rw [sum_pow']
    exact sum_congr rfl fun l _ ↦ by
      rw [prod_mul_distrib, ← map_prod PowerSeries.C, prod_pow_eq_pow_sum]
  rw [degAssocStirlingSecond_def, hpow, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [PowerSeries.coeff_C_mul, hT_pow m, sum_mul, map_sum]; simp_rw [mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hsum_le : ∑ j : Fin m, l j ≤ n := le_trans (sum_le_sum fun j _ ↦
      (mem_range.mp (Fintype.mem_piFinset.mp hl j)).le) (by
    simpa using le_trans (Nat.mul_le_mul_right r hmk) hkr)
  have hq : algebraMap ℚ R (1 / ∏ j : Fin m, ((l j).factorial : ℚ)) *
        algebraMap ℚ R (1 / ((n - ∑ j : Fin m, l j).factorial : ℚ)) =
      algebraMap ℚ R (1 / ((∏ j : Fin m, ((l j).factorial : ℚ)) *
        ((n - ∑ j : Fin m, l j).factorial : ℚ))) := by rw [← map_mul, one_div_mul_one_div]
  rw [mul_assoc (PowerSeries.C _), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ absurd hsum_le h), degExp_one_pow, PowerSeries.coeff_degExp,
    Algebra.smul_def, prod_mul_distrib, ← map_prod (algebraMap ℚ R), prod_div_distrib,
    prod_const_one, ← one_div ((n - ∑ j : Fin m, l j).factorial : ℚ)]
  linear_combination (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
    (k.choose m : R) * (-1 : R) ^ m * (∏ j : Fin m, degenerateDescFactorial lam 1 (l j)) *
    degenerateDescFactorial lam ((k - m : ℕ) : R) (n - ∑ j : Fin m, l j) * hq

/-! ### Degenerate $r$-associated Bell polynomials (eq. 15 and Theorem 1) -/

/-- The degenerate $r$-associated Bell polynomial $\phi_{n, \lambda}^{(r)}(x)$, defined from the
exponential generating function (eq. (15)):
$\exp\!\left(x \left(e_\lambda(X) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} X^l\right)\right)
= \sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r)}(x) \frac{X^n}{n!}$. -/
@[expose] noncomputable def degAssocBellPoly (lam x : R) (r n : ℕ) : R :=
  (n.factorial : R) *
    PowerSeries.coeff n ((PowerSeries.exp R).subst (PowerSeries.C x * degAssocExpTrunc lam r))

/-- Definitional unfolding of `degAssocBellPoly`. -/
theorem degAssocBellPoly_def (lam x : R) (r n : ℕ) :
    degAssocBellPoly lam x r n = (n.factorial : R) *
      PowerSeries.coeff n ((PowerSeries.exp R).subst (PowerSeries.C x * degAssocExpTrunc lam r)) :=
  rfl

/-- Formal exponential generating series (eq. (15)):
$\exp\!\left(x \left(e_\lambda(X) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} X^l\right)\right)
= \sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r)}(x) \frac{X^n}{n!}$. -/
theorem exp_C_mul_degAssocExpTrunc (lam x : R) (r : ℕ) :
    (PowerSeries.exp R).subst (PowerSeries.C x * degAssocExpTrunc lam r) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocBellPoly lam x r n := by
  ext n; rw [PowerSeries.coeff_mk, degAssocBellPoly_def, ← mul_assoc, rat_inv_factorial_mul_natCast,
    one_mul]

/-- Theorem 1 (`main.tex:153-158`): for all $r \ge 1$ and $n \in \mathbb{N}$,
$\phi_{n, \lambda}^{(r)}(x) = \sum_{k=0}^{\lfloor n / r \rfloor} x^k S_{2, \lambda}^{(r)}(n, k)$. -/
theorem degAssocBellPoly_eq_sum (lam x : R) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    degAssocBellPoly lam x r n =
      ∑ k ∈ Finset.range (n / r + 1), x ^ k * degAssocStirlingSecond lam r n k := by
  let u : R⟦X⟧ := PowerSeries.C x * degAssocExpTrunc lam r
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero'
    (by simp [u, constantCoeff_degAssocExpTrunc_of_pos lam hr])
  have hpow_coeff : ∀ k : ℕ, PowerSeries.coeff n (u ^ k) = x ^ k * ((k.factorial : R) *
      (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingSecond lam r n k)) := fun k ↦ by
    simp [u, mul_pow, ← map_pow, degAssocExpTrunc_pow_eq_factorial_smul,
      PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul]
  have hfin : (fun d : ℕ ↦
        PowerSeries.coeff d (PowerSeries.exp R) • PowerSeries.coeff n (u ^ d)).support ⊆
      (Finset.range (n / r + 1) : Set ℕ) := fun k hk ↦ by
    rw [Function.mem_support] at hk; rw [mem_coe, mem_range]; by_contra hnk
    have hlt : n < k * r := (Nat.div_lt_iff_lt_mul hr).mp (by omega)
    exact hk (by simp [hpow_coeff k, degAssocStirlingSecond_eq_zero_of_lt_mul lam hlt])
  rw [degAssocBellPoly_def, PowerSeries.coeff_subst' hu, finsum_eq_sum_of_support_subset _ hfin,
    mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_exp, hpow_coeff k]
  linear_combination (x ^ k * degAssocStirlingSecond lam r n k) *
    (rat_inv_factorial_mul_natCast (R := R) k + (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      (k.factorial : R)) * rat_inv_factorial_mul_natCast (R := R) n)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degAssocBellPoly` for
$r \ge 1$. -/
theorem RingHom.map_degAssocBellPoly {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    f (degAssocBellPoly lam x r n) = degAssocBellPoly (f lam) (f x) r n := by
  simp [degAssocBellPoly_eq_sum _ _ hr, RingHom.map_degAssocStirlingSecond]

@[simp] theorem degAssocBellPoly_zero (lam x : R) {r : ℕ} (hr : 1 ≤ r) :
    degAssocBellPoly lam x r 0 = 1 := by simp [degAssocBellPoly_eq_sum lam x hr 0]

@[simp] theorem degAssocBellPoly_zero_right (lam : R) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    degAssocBellPoly lam 0 r n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [hr]
  | succ n => simp [degAssocBellPoly_eq_sum lam 0 hr (n + 1), sum_range_succ']

/-- The degenerate $r$-associated Bell polynomial $\phi_{n, \lambda}^{(r)}(X) \in R[X]$ in a
commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def degAssocBellPolynomial (lam : R) (r n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n / r + 1),
    Polynomial.C (degAssocStirlingSecond lam r n k) * Polynomial.X ^ k

/-- Definitional unfolding of `degAssocBellPolynomial`. -/
theorem degAssocBellPolynomial_def (lam : R) (r n : ℕ) :
    degAssocBellPolynomial lam r n =
      ∑ k ∈ Finset.range (n / r + 1),
        Polynomial.C (degAssocStirlingSecond lam r n k) * Polynomial.X ^ k :=
  rfl

@[simp] theorem coeff_degAssocBellPolynomial (lam : R) (r n k : ℕ) :
    (degAssocBellPolynomial lam r n).coeff k =
      if k ≤ n / r then degAssocStirlingSecond lam r n k else 0 := by
  rw [degAssocBellPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

theorem eval_degAssocBellPolynomial (lam x : R) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (degAssocBellPolynomial lam r n).eval x = degAssocBellPoly lam x r n := by
  rw [degAssocBellPolynomial_def, degAssocBellPoly_eq_sum lam x hr n, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_comm]

end

/-! ### Convergent real generating series on $|\lambda t| < 1$ -/

namespace Real

private lemma abs_degenerateDescFactorial_one_le (lam : ℝ) (n : ℕ) :
    |degenerateDescFactorial lam 1 n| ≤ degenerateDescFactorial (-|lam|) 1 n := by
  rw [degenerateDescFactorial_def, degenerateDescFactorial_def, abs_prod]
  refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ le_trans (abs_sub _ _) ?_
  rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]; exact le_of_eq (by ring)

private lemma degenerateDescFactorial_one_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n : ℕ) :
    0 ≤ degenerateDescFactorial lam 1 n := by
  rw [degenerateDescFactorial_def]
  exact prod_nonneg fun j _ ↦ by have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith

private lemma degAssocStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (r n k : ℕ) :
    0 ≤ degAssocStirlingSecond lam r n k := by
  rw [degAssocStirlingSecond_eq_sum_piAntidiag]
  exact mul_nonneg (by positivity) (sum_nonneg fun l _ ↦ mul_nonneg (by positivity)
    (prod_nonneg fun i _ ↦ degenerateDescFactorial_one_nonneg_of_nonpos hlam (l i)))

private lemma abs_degAssocStirlingSecond_le (lam : ℝ) (r n k : ℕ) :
    |degAssocStirlingSecond lam r n k| ≤ degAssocStirlingSecond (-|lam|) r n k := by
  rw [degAssocStirlingSecond_eq_sum_piAntidiag, degAssocStirlingSecond_eq_sum_piAntidiag]
  simp only [eq_ratCast, one_div]; push_cast; rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _)
    (sum_le_sum fun l _ ↦ ?_)) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity), abs_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun i _ ↦ abs_degenerateDescFactorial_one_le lam (l i)) (by positivity)

private lemma real_exp_hasSum (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z; rwa [← Real.exp_eq_exp_ℝ] at h

/-- Convergent real exponential generating series (eq. (12))
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \left(e_\lambda(t) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} t^l\right)^k$
for all $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degAssocStirlingSecond_div_factorial (lam : ℝ) (r k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degAssocStirlingSecond lam r n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t -
          ∑ l ∈ Finset.range r,
            degenerateDescFactorial lam 1 l * (t ^ l / (l.factorial : ℝ))) ^ k /
        (k.factorial : ℝ)) := by
  let L : ℝ := Real.degenerateExp lam 1 t -
    ∑ l ∈ Finset.range r, degenerateDescFactorial lam 1 l * (t ^ l / (l.factorial : ℝ))
  let b : ℕ → ℕ → ℝ := fun m n ↦ PowerSeries.coeff n ((degAssocExpTrunc lam r) ^ m) * t ^ n
  have hpref : HasSum (fun n : ℕ ↦ if n < r then
        degenerateDescFactorial lam 1 n * (t ^ n / (n.factorial : ℝ)) else 0)
      (∑ l ∈ Finset.range r, degenerateDescFactorial lam 1 l * (t ^ l / (l.factorial : ℝ))) :=
    (hasSum_sum (s := Finset.range r) fun l _ ↦ hasSum_ite_eq l _).congr_fun fun n ↦ by
      simp only [sum_ite_eq, mem_range]
  have hb1 : HasSum (b 1) L := ((Real.hasSum_degenerateExp (lam := lam) (x := 1) ht).sub
    hpref).congr_fun fun n ↦ by
      dsimp only [b]; rw [pow_one, coeff_degAssocExpTrunc]
      split_ifs <;> simp [div_eq_inv_mul]; ring
  have hmu : |(-|lam|) * (|t|)| < 1 := by simpa [abs_mul] using ht
  have hb1_norm : Summable (fun n : ℕ ↦ ‖b 1 n‖) := by
    refine (Real.hasSum_degenerateExp (lam := -|lam|) (x := 1) hmu).summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    dsimp only [b]; rw [Real.norm_eq_abs, pow_one, coeff_degAssocExpTrunc]
    split_ifs
    · simp only [zero_mul, abs_zero]
      exact mul_nonneg (degenerateDescFactorial_one_nonneg_of_nonpos
        (neg_nonpos.mpr (abs_nonneg lam)) n) (by positivity)
    · simp only [eq_ratCast, one_div]; push_cast
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, div_eq_inv_mul,
        mul_right_comm ((n.factorial : ℝ)⁻¹), mul_comm _ (|degenerateDescFactorial lam 1 n|)]
      exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_one_le lam n) (by positivity)
  have hb_ind : ∀ m : ℕ, HasSum (b m) (L ^ m) ∧ Summable (fun n : ℕ ↦ ‖b m n‖) := fun m ↦ by
    induction m with
    | zero =>
      have h0 : HasSum (b 0) (1 : ℝ) :=
        (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ by cases n <;> simp [b]
      exact ⟨h0, (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun n ↦ by cases n <;> simp [b]⟩
    | succ m ih =>
      have hprod : (fun n : ℕ ↦ ∑ kl ∈ antidiagonal n, b m kl.1 * b 1 kl.2) = b (m + 1) :=
        funext fun n ↦ by
          dsimp only [b]; rw [pow_succ _ m, pow_one, PowerSeries.coeff_mul, sum_mul]
          exact sum_congr rfl fun kl hkl ↦ by rw [← mem_antidiagonal.mp hkl, pow_add]; ring
      have ha := summable_norm_sum_mul_antidiagonal_of_summable_norm ih.2 hb1_norm
      refine ⟨?_, by rw [← hprod]; exact ha⟩
      rw [pow_succ, ← hprod, ← ih.1.tsum_eq, ← hb1.tsum_eq]
      convert ha.of_norm.hasSum
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.2 hb1_norm
  refine ((hb_ind k).1.div_const (k.factorial : ℝ)).congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [b]; rw [degAssocStirlingSecond_def, eq_ratCast]; push_cast; field_simp [hn0]

/-- Lower-truncated convergent real exponential generating series (eq. (12))
$\sum_{n = k r}^{\infty} S_{2, \lambda}^{(r)}(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \left(e_\lambda(t) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} t^l\right)^k$
for all $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degAssocStirlingSecond_div_factorial_from_mul (lam : ℝ) (r k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum
      (fun n : ℕ ↦
        if k * r ≤ n then degAssocStirlingSecond lam r n k * (t ^ n / (n.factorial : ℝ)) else 0)
      ((Real.degenerateExp lam 1 t -
          ∑ l ∈ Finset.range r,
            degenerateDescFactorial lam 1 l * (t ^ l / (l.factorial : ℝ))) ^ k /
        (k.factorial : ℝ)) := by
  refine (hasSum_degAssocStirlingSecond_div_factorial lam r k ht).congr_fun fun n ↦ ?_
  split_ifs with hkr
  · rfl
  · rw [degAssocStirlingSecond_eq_zero_of_lt_mul lam (Nat.lt_of_not_ge hkr), zero_mul]

/-- Convergent real exponential generating series (eq. (15))
$\sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r)}(x) \frac{t^n}{n!} =
\exp\!\left(x \left(e_\lambda(t) - \sum_{l=0}^{r-1} \frac{(1)_{l, \lambda}}{l!} t^l\right)\right)$
for $r \ge 1$ and all $\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degAssocBellPoly {lam : ℝ} (x : ℝ) {r : ℕ} (hr : 1 ≤ r) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degAssocBellPoly lam x r n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.degenerateExp lam 1 t -
        ∑ l ∈ Finset.range r,
          degenerateDescFactorial lam 1 l * (t ^ l / (l.factorial : ℝ))))) := by
  let mu : ℝ := -|lam|
  let L : ℝ → ℝ → ℝ := fun u v ↦ Real.degenerateExp u 1 v -
    ∑ l ∈ Finset.range r, degenerateDescFactorial u 1 l * (v ^ l / (l.factorial : ℝ))
  let f : ℕ × ℕ → ℝ := fun p ↦
    x ^ p.1 * (degAssocStirlingSecond lam r p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦
    |x| ^ p.1 * (degAssocStirlingSecond mu r p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hmu : |mu * (|t|)| < 1 := by simpa [mu, abs_mul] using ht
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n))
      (|x| ^ k * (L mu |t| ^ k / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degAssocStirlingSecond_div_factorial mu r k hmu).mul_left (|x| ^ k)
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n)) (Real.exp (|x| * L mu |t|)) :=
    (real_exp_hasSum (|x| * L mu |t|)).congr_fun fun k ↦ by rw [(hg_col k).tsum_eq, mul_pow]; ring
  have hg_sum : Summable g := (summable_prod_of_nonneg fun p ↦ mul_nonneg (pow_nonneg
      (abs_nonneg x) _) (mul_nonneg (degAssocStirlingSecond_nonneg_of_nonpos
        (neg_nonpos.mpr (abs_nonneg lam)) _ _ _) (by positivity))).mpr
    ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.2.factorial)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (abs_degAssocStirlingSecond_le lam r p.2 p.1) (by positivity))
      (pow_nonneg (abs_nonneg x) _)
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n)) (x ^ k * (L lam t ^ k / (k.factorial : ℝ))) :=
    fun k ↦ (hasSum_degAssocStirlingSecond_div_factorial lam r k ht).mul_left (x ^ k)
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n)) (Real.exp (x * L lam t)) :=
    (real_exp_hasSum (x * L lam t)).congr_fun fun k ↦ by rw [(hf_col k).tsum_eq, mul_pow]; ring
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      degAssocBellPoly lam x r n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n / r + 1))]
    · rw [degAssocBellPoly_eq_sum lam x hr n, sum_mul]
      exact sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    · intro k hk; rw [mem_range, not_lt] at hk
      simp [f, degAssocStirlingSecond_eq_zero_of_lt_mul lam
        ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_of_succ_le hk))]
  have hprod := (hf_sum.prod_symm.prod).hasSum; simp only [Prod.swap_prod_mk] at hprod
  rw [hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n), hf_outer.tsum_eq] at hprod
  exact hprod.congr_fun fun n ↦ (hrow n).symm

end Real

/-! ### Formal differential equation, Theorem 2, Remark 3, and limit -/

section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma one_add_X_mul_deriv_degAssocExpTrunc (lam : R) {r : ℕ} (hr : 1 ≤ r) :
    (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (degAssocExpTrunc lam r) =
      degAssocExpTrunc lam r + (1 - lam * ((r - 1 : ℕ) : R)) •
        (algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) •
          (degenerateDescFactorial lam 1 (r - 1) • (PowerSeries.X : R⟦X⟧) ^ (r - 1))) := by
  let c : ℕ → R := fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * degenerateDescFactorial lam 1 m
  have hc_succ : ∀ m : ℕ, ((m : R) + 1) * c (m + 1) = (1 - (m : R) * lam) * c m := fun m ↦ by
    dsimp only [c]; rw [degenerateDescFactorial_succ, ← mul_assoc, mul_comm ((m : R) + 1),
      inv_factorial_succ_mul m]; ring
  have hderiv_coeff : ∀ m : ℕ, PowerSeries.coeff m (d⁄dX (degAssocExpTrunc lam r)) =
      if m + 1 < r then 0 else ((m : R) + 1) * c (m + 1) := fun m ↦ by
    rw [PowerSeries.coeff_derivative, coeff_degAssocExpTrunc]; split_ifs <;> simp [c]; ring
  ext n
  rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, hderiv_coeff 0, coeff_degAssocExpTrunc]
    rcases Nat.eq_or_lt_of_le hr with rfl | hr1
    · simp [c]
    · split_ifs <;> first | omega | simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, hderiv_coeff (m + 1), hderiv_coeff m, coeff_degAssocExpTrunc]
    rcases lt_trichotomy (m + 1) (r - 1) with hlt | heq | hgt
    · simp [(by omega : m + 1 + 1 < r), (by omega : m + 1 < r), hlt.ne]
    · split_ifs <;> try omega
      have hsub := hc_succ (r - 1); rw [show r - 1 + 1 = r by omega] at hsub
      rw [show m + 1 + 1 = r by omega, show ((m + 1 : ℕ) : R) + 1 = ((r - 1 : ℕ) : R) + 1 by
        rw [heq], hsub]; dsimp only [c]; ring
    · split_ifs <;> try omega
      have hsub := hc_succ (m + 1)
      rw [show ((m + 1 : ℕ) : R) = (m : R) + 1 by push_cast; ring] at hsub ⊢
      linear_combination hsub

/-- Theorem 2 (`main.tex:189-196`): for $r \ge 1$ and all $n, k \in \mathbb{N}$,
$S_{2, \lambda}^{(r)}(n + 1, k + 1) = (k + 1 - n \lambda) S_{2, \lambda}^{(r)}(n, k + 1)
+ (1)_{r - 1, \lambda} \binom{n}{r - 1} S_{2, \lambda}^{(r)}(n + 1 - r, k)
- \lambda (r - 1) (1)_{r - 1, \lambda} \binom{n}{r - 1} S_{2, \lambda}^{(r)}(n + 1 - r, k)$. -/
theorem degAssocStirlingSecond_succ_succ (lam : R) {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    degAssocStirlingSecond lam r (n + 1) (k + 1) =
      (((k + 1 : ℕ) : R) - (n : R) * lam) * degAssocStirlingSecond lam r n (k + 1) +
        degenerateDescFactorial lam 1 (r - 1) * (n.choose (r - 1) : R) *
          degAssocStirlingSecond lam r (n + 1 - r) k -
        lam * ((r - 1 : ℕ) : R) * degenerateDescFactorial lam 1 (r - 1) *
          (n.choose (r - 1) : R) * degAssocStirlingSecond lam r (n + 1 - r) k := by
  let E : R⟦X⟧ := degAssocExpTrunc lam r
  let F : ℕ → R⟦X⟧ := degAssocStirlingSecondPow lam r
  let c0 : R := (1 - lam * ((r - 1 : ℕ) : R)) *
    (algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) * degenerateDescFactorial lam 1 (r - 1))
  have hE_ode : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX E =
      E + c0 • (PowerSeries.X : R⟦X⟧) ^ (r - 1) := by
    simpa [E, c0, smul_smul, mul_assoc] using one_add_X_mul_deriv_degAssocExpTrunc lam hr
  have hF_ode : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (F (k + 1)) =
      ((k + 1 : ℕ) : R) • F (k + 1) + c0 • ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * F k) := by
    have hpow : ((k + 1).factorial : R) •
        ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (F (k + 1))) =
        ((k + 1).factorial : R) •
          (((k + 1 : ℕ) : R) • F (k + 1) + c0 • ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * F k)) := by
      rw [← mul_smul_comm, ← Derivation.map_smul, ← degAssocExpTrunc_pow_eq_factorial_smul,
        PowerSeries.derivative_pow, Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul, map_natCast,
        mul_left_comm (1 + PowerSeries.C lam * PowerSeries.X), hE_ode,
        show ((k + 1 : ℕ) : R⟦X⟧) * E ^ k * (E + c0 • (PowerSeries.X : R⟦X⟧) ^ (r - 1)) =
          ((k + 1 : ℕ) : R) • E ^ (k + 1) +
            c0 • (((k + 1 : ℕ) : R) • ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * E ^ k)) by
          simp only [PowerSeries.smul_eq_C_mul, map_natCast, pow_succ]; ring,
        degAssocExpTrunc_pow_eq_factorial_smul lam r (k + 1),
        degAssocExpTrunc_pow_eq_factorial_smul lam r k, Nat.factorial_succ]
      simp only [PowerSeries.smul_eq_C_mul, Nat.cast_mul, map_mul, map_natCast]; ring
    simpa only [smul_smul, rat_inv_factorial_mul_natCast, one_smul] using
      congrArg (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • ·) hpow
  have hcoeff := congrArg (PowerSeries.coeff n) hF_ode
  have hlhs : PowerSeries.coeff n ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (F (k + 1))) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (degAssocStirlingSecond lam r (n + 1) (k + 1) +
        (n : R) * lam * degAssocStirlingSecond lam r n (k + 1)) := by
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative,
        coeff_degAssocStirlingSecondPow]; simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
        coeff_degAssocStirlingSecondPow, coeff_degAssocStirlingSecondPow,
        mul_right_comm _ _ (((m + 1 : ℕ) : R) + 1), inv_factorial_succ_mul (m + 1)]
      push_cast; ring
  have hchoose_term : (n.factorial : R) *
      (c0 * PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * F k)) =
      (1 - lam * ((r - 1 : ℕ) : R)) * degenerateDescFactorial lam 1 (r - 1) *
        (n.choose (r - 1) : R) * degAssocStirlingSecond lam r (n + 1 - r) k := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hnr
    · rw [coeff_degAssocStirlingSecondPow, show n - (r - 1) = n + 1 - r by omega]
      have hchR : (n.choose (r - 1) : R) = (n.factorial : R) *
          algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) *
          algebraMap ℚ R (1 / ((n + 1 - r).factorial : ℚ)) := by
        rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) n.factorial,
          ← map_mul, ← map_mul]
        congr 1; rw [mul_one_div, mul_one_div, div_div, eq_div_iff (by positivity), ← mul_assoc,
          show n + 1 - r = n - (r - 1) by omega]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnr
      dsimp only [c0]
      linear_combination (1 - lam * ((r - 1 : ℕ) : R)) * degenerateDescFactorial lam 1 (r - 1) *
        degAssocStirlingSecond lam r (n + 1 - r) k * hchR.symm
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnr)]; simp
  rw [hlhs, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
    coeff_degAssocStirlingSecondPow] at hcoeff
  linear_combination congrArg ((n.factorial : R) * ·) hcoeff + hchoose_term -
    (degAssocStirlingSecond lam r (n + 1) (k + 1) + (n : R) * lam *
      degAssocStirlingSecond lam r n (k + 1) - ((k + 1 : ℕ) : R) *
      degAssocStirlingSecond lam r n (k + 1)) * rat_inv_factorial_mul_natCast (R := R) n

/-- Guarded successor recurrence for `degAssocStirlingSecond` valid for all $r \ge 1$ and all
$n, k \in \mathbb{N}$. -/
theorem degAssocStirlingSecond_succ (lam : R) {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    degAssocStirlingSecond lam r (n + 1) k =
      if k = 0 then 0
      else ((k : R) - (n : R) * lam) * degAssocStirlingSecond lam r n k +
        degenerateDescFactorial lam 1 (r - 1) * (n.choose (r - 1) : R) *
          degAssocStirlingSecond lam r (n + 1 - r) (k - 1) -
        lam * ((r - 1 : ℕ) : R) * degenerateDescFactorial lam 1 (r - 1) *
          (n.choose (r - 1) : R) * degAssocStirlingSecond lam r (n + 1 - r) (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact degAssocStirlingSecond_succ_succ lam hr n k

/-- At $r = 1$, $S_{2, \lambda}^{(1)}(n, k)$ reduces to the degenerate Stirling number of the
second kind `degenerateStirlingSecond lam n k`. -/
@[simp] theorem degAssocStirlingSecond_one_left (lam : R) (n k : ℕ) :
    degAssocStirlingSecond lam 1 n k = degenerateStirlingSecond lam n k := by
  rw [degAssocStirlingSecond_eq_partialBellPoly lam le_rfl n k,
    partialBellPoly_congr (y := fun l ↦ degenerateDescFactorial lam 1 l)
      fun m hm _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  exact partialBellPoly_degenerateDescFactorial_one lam n k

theorem degAssocBellPolynomial_one_left (lam : R) (n : ℕ) :
    degAssocBellPolynomial lam 1 n = Polynomial.degenerateBell R lam n := by
  simp only [degAssocBellPolynomial_def, Polynomial.degenerateBell_def, Nat.div_one,
    degAssocStirlingSecond_one_left]

/-- Remark 3 (`main.tex:197-203`, eq. (20)): specializing Theorem 2 at $r = 1$ recovers the
triangular recurrence for $S_{2, \lambda}^{(1)}(n, k) = S_{2, \lambda}(n, k)$. -/
theorem degAssocStirlingSecond_one_rec (lam : R) (n k : ℕ) :
    degAssocStirlingSecond lam 1 (n + 1) (k + 1) =
      (((k + 1 : ℕ) : R) - (n : R) * lam) * degAssocStirlingSecond lam 1 n (k + 1) +
        degAssocStirlingSecond lam 1 n k := by
  simpa using degAssocStirlingSecond_succ_succ lam le_rfl n k

/-- Guarded triangular recurrence for $S_{2, \lambda}^{(1)}(n, k)$ valid for all
$n, k \in \mathbb{N}$. -/
theorem degAssocStirlingSecond_one_rec_guarded (lam : R) (n k : ℕ) :
    degAssocStirlingSecond lam 1 (n + 1) k =
      if k = 0 then 0
      else ((k : R) - (n : R) * lam) * degAssocStirlingSecond lam 1 n k +
        degAssocStirlingSecond lam 1 n (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact degAssocStirlingSecond_one_rec lam n k

/-- At $\lambda = 0$ and $r \ge 1$, $S_{2, 0}^{(r)}(n, k)$ reduces to the classical
$r$-associated Stirling number of the second kind `Nat.stirlingSecondAssoc r n k`. -/
@[simp] theorem degAssocStirlingSecond_zero_left {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    degAssocStirlingSecond (0 : R) r n k = (Nat.stirlingSecondAssoc r n k : R) := by
  have htrunc : degAssocExpTrunc (0 : R) r = PowerSeries.exp R - ∑ l ∈ Finset.range r,
      algebraMap ℚ R (1 / (l.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ l := by
    rw [degAssocExpTrunc_def, PowerSeries.degExp_zero_left, PowerSeries.rescale_one,
      RingHom.id_apply]; congr 1; exact sum_congr rfl fun l _ ↦ by simp
  rw [degAssocStirlingSecond_def, htrunc, exp_sub_trunc_pow_eq_factorial_smul hr k,
    PowerSeries.coeff_smul, coeff_stirlingSecondAssocPow, smul_eq_mul,
    div_eq_mul_one_div (Nat.stirlingSecondAssoc r n k : ℚ), map_mul, map_natCast]
  linear_combination (Nat.stirlingSecondAssoc r n k : R) *
    (rat_inv_factorial_mul_natCast (R := R) k + (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      (k.factorial : R)) * rat_inv_factorial_mul_natCast (R := R) n)

/-- For fixed $r, n, k \in \mathbb{N}$, the map $\lambda \mapsto S_{2, \lambda}^{(r)}(n, k)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_degAssocStirlingSecond (r n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degAssocStirlingSecond lam r n k) := by
  simp_rw [degAssocStirlingSecond_eq_sum_piAntidiag, degenerateDescFactorial_def]; fun_prop

/-- Classical limit $\lim_{\lambda \to 0} S_{2, \lambda}^{(r)}(n, k) = S_2^{(r)}(n, k)$ on
$\mathbb{R}$ for all $r \ge 1$ and $n, k \in \mathbb{N}$. -/
theorem tendsto_degAssocStirlingSecond_zero {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degAssocStirlingSecond lam r n k)
      (𝓝 0) (𝓝 (Nat.stirlingSecondAssoc r n k : ℝ)) := by
  simpa [degAssocStirlingSecond_zero_left hr n k] using
    (continuous_degAssocStirlingSecond r n k).tendsto 0

/-- Non-vacuity and separation witness on $\mathbb{Q}$ and $\mathbb{R}$: verifies concrete
evaluations at $r = 2$, $\lambda = 2$ vs. $\lambda = 0$ ($S_{2, 2}^{(2)}(4, 2) = 3$,
$S_{2, 2}^{(2)}(5, 2) = -30 \neq 10 = S_2^{(2)}(5, 2)$), along with Theorem 1 and Theorem 2
evaluations. -/
theorem exists_degAssocStirlingSecond_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degAssocStirlingSecond (2 : ℚ) 2 4 2 = 3 ∧
      degAssocStirlingSecond (2 : ℚ) 2 5 2 = -30 ∧
      degAssocStirlingSecond (0 : ℚ) 2 5 2 = 10 ∧
      degAssocStirlingSecond (2 : ℚ) 2 5 2 ≠ degAssocStirlingSecond (0 : ℚ) 2 5 2 ∧
      degAssocBellPoly (2 : ℚ) 2 2 5 = 90 ∧
      degAssocBellPoly (0 : ℚ) 2 2 5 = 42 ∧
      degAssocExpTrunc (2 : ℚ) 2 ≠ degAssocExpTrunc (0 : ℚ) 2 := by
  have hrec : ∀ n k : ℕ, degAssocStirlingSecond (2 : ℚ) 2 (n + 1) (k + 1) =
      (((k + 1 : ℕ) : ℚ) - (n : ℚ) * 2) * degAssocStirlingSecond (2 : ℚ) 2 n (k + 1) -
        (n : ℚ) * degAssocStirlingSecond (2 : ℚ) 2 (n - 1) k := fun n k ↦ by
    have h := degAssocStirlingSecond_succ_succ (2 : ℚ) (by decide : 1 ≤ 2) n k
    norm_num [degenerateDescFactorial_def, prod_range_one] at h ⊢; linarith
  have h221 : degAssocStirlingSecond (2 : ℚ) 2 2 1 = -1 := by
    rw [hrec 1 0, degAssocStirlingSecond_eq_zero_of_lt_mul (2 : ℚ) (by decide : 1 < 1 * 2)]
    norm_num
  have h231 : degAssocStirlingSecond (2 : ℚ) 2 3 1 = 3 := by rw [hrec 2 0, h221]; norm_num
  have h251 : degAssocStirlingSecond (2 : ℚ) 2 5 1 = 105 := by
    rw [hrec 4 0, hrec 3 0, h231]; norm_num
  have h242 : degAssocStirlingSecond (2 : ℚ) 2 4 2 = 3 := by
    rw [hrec 3 1, degAssocStirlingSecond_eq_zero_of_lt_mul (2 : ℚ) (by decide : 3 < 2 * 2), h221]
    norm_num
  have h252 : degAssocStirlingSecond (2 : ℚ) 2 5 2 = -30 := by rw [hrec 4 1, h242, h231]; norm_num
  have h051 : degAssocStirlingSecond (0 : ℚ) 2 5 1 = 1 := by
    simp [Nat.stirlingSecondAssoc_one_right_of_le (by decide : 1 ≤ 2) (by decide : 2 ≤ 5)]
  have h052 : degAssocStirlingSecond (0 : ℚ) 2 5 2 = 10 := by
    rw [degAssocStirlingSecond_zero_left (by decide : 1 ≤ 2), Nat.stirlingSecondAssoc_two_left]
    decide
  have hb2 : degAssocBellPoly (2 : ℚ) 2 2 5 = 90 := by
    rw [degAssocBellPoly_eq_sum (2 : ℚ) 2 (by decide : 1 ≤ 2) 5]
    simp [sum_range_succ, h251, h252]; norm_num
  have hb0 : degAssocBellPoly (0 : ℚ) 2 2 5 = 42 := by
    rw [degAssocBellPoly_eq_sum (0 : ℚ) 2 (by decide : 1 ≤ 2) 5, sum_range_succ, sum_range_succ,
      sum_range_one, degAssocStirlingSecond_succ_zero, h051, h052]; norm_num
  refine ⟨inferInstance, inferInstance, h242, h252, h052, by norm_num [h252, h052], hb2, hb0, ?_⟩
  intro heq; have hc := congrArg (PowerSeries.coeff 2) heq
  simp only [coeff_degAssocExpTrunc, show ¬ 2 < 2 by omega, ↓reduceIte] at hc
  norm_num [degenerateDescFactorial_def, prod_range_succ] at hc

end

end Papers.arxiv_2206_10194

end
