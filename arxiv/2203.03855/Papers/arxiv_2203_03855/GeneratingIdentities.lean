module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "A new Approach
   to fully degenerate Bernoulli numbers and polynomials", arXiv:2203.03855,
   https://arxiv.org/abs/2203.03855. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03855.DegeneratePolynomials
public import Papers.arxiv_2203_03855.DifferentialOperators

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generating Function Identities and Degenerate Bernoulli and Euler Specializations

Formalization under standard Lean axioms of the shifted generating-series identities, closed-form
column-$0$ evaluations, exponential generating function substitution formulas, and fully degenerate
Bernoulli and degenerate Euler specializations from the second half of Section 2 and Section 3 of
Taekyun Kim and Dae San Kim, *"A new Approach to fully degenerate Bernoulli numbers and
polynomials"* (`arXiv:2203.03855v1`).

Starting from the Chu--Vandermonde and normal-ordered differential operator expansions of
`genFunB` and `genFunAR`, we collapse the triangular binomial-Stirling sums into degenerate
$r$-Stirling numbers of the second kind, extract the constant terms $b_\lambda(n, 0)$ and
$a_\lambda^{(r)}(n, 0)$, prove both the formal power-series composition identity
$e_\lambda^r(X)\, F(1 - e_\lambda(X)) = \sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0) \frac{X^n}{n!}$
and its convergent real-analytic `HasSum` counterpart via Fubini's theorem on $\mathbb{N} \times
\mathbb{N}$, and derive the specializations to $\beta_{n, \lambda}$, $\beta_{n, \lambda}(1)$,
$\beta_{n, \lambda}(r)$, and $\mathcal{E}_{n, \lambda}(r)$.

## Main declarations

- `Papers.arxiv_2203_03855.seqA_inv_succ_zero_right`,
  `Papers.arxiv_2203_03855.seqA_inv_succ_zero_right_real`,
  `Papers.arxiv_2203_03855.degSeq_zero_eq_fullyDegBernoulliNum_of_recA`: specialization of
  $a_\lambda(n, 0)$ at $a_\lambda(0, k) = \frac{1}{k + 1}$ to the fully degenerate Bernoulli
  numbers $\beta_{n, \lambda}$.
- `Papers.arxiv_2203_03855.genFunB_eq_sum_degRStirlingSecond`,
  `Papers.arxiv_2203_03855.seqB_zero_right`,
  `Papers.arxiv_2203_03855.degSeq_zero_of_recB_ring`,
  `Papers.arxiv_2203_03855.degSeq_zero_of_recB`,
  `Papers.arxiv_2203_03855.seqB_inv_succ_zero_right`,
  `Papers.arxiv_2203_03855.seqB_inv_succ_zero_right_real`,
  `Papers.arxiv_2203_03855.degSeq_zero_eq_fullyDegBernoulliPoly_one_of_recB`: normal-ordered
  expansion of $g_n^*(X, \lambda)$, closed-form evaluation of $b_\lambda(n, 0)$, and specialization
  at $b_\lambda(0, m) = \frac{1}{m + 1}$ to $\beta_{n, \lambda}(1)$.
- `Papers.arxiv_2203_03855.genFunAR_eq_sum_degRStirlingSecond`,
  `Papers.arxiv_2203_03855.seqAR_zero_right`,
  `Papers.arxiv_2203_03855.degSeq_zero_of_recAR_ring`,
  `Papers.arxiv_2203_03855.degSeq_zero_of_recAR`,
  `Papers.arxiv_2203_03855.seqAR_inv_succ_zero_right`,
  `Papers.arxiv_2203_03855.seqAR_inv_succ_zero_right_real`,
  `Papers.arxiv_2203_03855.degSeq_zero_eq_fullyDegBernoulliPoly_of_recAR`: normal-ordered
  degenerate $r$-Stirling expansion of $g_n^{(r)}(X, \lambda)$, closed-form evaluation of
  $a_\lambda^{(r)}(n, 0)$, and specialization at $a_\lambda^{(r)}(0, m) = \frac{1}{m + 1}$ to
  $\beta_{n, \lambda}(r)$.
- `Papers.arxiv_2203_03855.hasSubst_one_sub_degExp`,
  `Papers.arxiv_2203_03855.degExp_mul_subst_genFunAR`,
  `Papers.arxiv_2203_03855.degExp_mul_subst_genFunAR_real`,
  `Papers.arxiv_2203_03855.degExp_mul_subst_of_recAR`,
  `Papers.arxiv_2203_03855.abs_one_sub_degenerateExp_le`,
  `Papers.arxiv_2203_03855.summable_mul_one_sub_degenerateExp_pow`,
  `Papers.arxiv_2203_03855.hasSum_seqAR_zero_div_factorial`: formal power-series substitution
  identity $e_\lambda^r(X)\, F(1 - e_\lambda(X)) = \sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0)
  \frac{X^n}{n!}$, real majorant estimate on $|1 - e_\lambda(t)|$, and convergent real `HasSum`
  generating identity.
- `Papers.arxiv_2203_03855.mk_seqAR_half_pow_zero_eq_degEulerSeries`,
  `Papers.arxiv_2203_03855.hasSum_seqAR_half_pow_zero_div_factorial`,
  `Papers.arxiv_2203_03855.eventually_hasSum_seqAR_half_pow_zero_div_factorial`,
  `Papers.arxiv_2203_03855.seqAR_half_pow_zero_right`,
  `Papers.arxiv_2203_03855.seqAR_half_pow_zero_right_real`,
  `Papers.arxiv_2203_03855.degSeq_zero_eq_degEulerPoly_of_recAR`,
  `Papers.arxiv_2203_03855.section3_degenerate_specializations`: specialization at
  $a_\lambda^{(r)}(0, m) = \left(\frac{1}{2}\right)^m$ to degenerate Euler generating series and
  polynomials $\mathcal{E}_{n, \lambda}(r)$, together with the combined summary theorem.
- `Papers.arxiv_2203_03855.exists_generatingIdentities_benchmark`: joint non-vacuity and concrete
  evaluation benchmark at $\lambda = \frac{1}{3}$, $r = 2$, $n = 2$, and $t = \frac{1}{4}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.03855v1`, Section 2 lines
230--359 and Section 3 lines 360--373):
- Equation `(21)` (lines 230--233): `seqA_inv_succ_zero_right`, `seqA_inv_succ_zero_right_real`,
  `degSeq_zero_eq_fullyDegBernoulliNum_of_recA`.
- Equations `(27)`--`(28)`, Theorem 3, and line 289 (lines 267--290):
  `genFunB_eq_sum_degRStirlingSecond`, `seqB_zero_right`, `degSeq_zero_of_recB_ring`,
  `degSeq_zero_of_recB`, `seqB_inv_succ_zero_right`, `seqB_inv_succ_zero_right_real`,
  `degSeq_zero_eq_fullyDegBernoulliPoly_one_of_recB`.
- Equations `(31)`--`(32)`, Theorem 4, and line 325 (lines 300--326):
  `genFunAR_eq_sum_degRStirlingSecond`, `seqAR_zero_right`, `degSeq_zero_of_recAR_ring`,
  `degSeq_zero_of_recAR`, `seqAR_inv_succ_zero_right`, `seqAR_inv_succ_zero_right_real`,
  `degSeq_zero_eq_fullyDegBernoulliPoly_of_recAR`.
- Equations `(33)`--`(34)` and Theorem 5 (lines 327--346): `hasSubst_one_sub_degExp`,
  `degExp_mul_subst_genFunAR`, `degExp_mul_subst_genFunAR_real`, `degExp_mul_subst_of_recAR`,
  `abs_one_sub_degenerateExp_le`, `summable_mul_one_sub_degenerateExp_pow`,
  `hasSum_seqAR_zero_div_factorial`.
- Equation `(35)` and line 356 (lines 347--359): `mk_seqAR_half_pow_zero_eq_degEulerSeries`,
  `hasSum_seqAR_half_pow_zero_div_factorial`,
  `eventually_hasSum_seqAR_half_pow_zero_div_factorial`, `seqAR_half_pow_zero_right`,
  `seqAR_half_pow_zero_right_real`, `degSeq_zero_eq_degEulerPoly_of_recAR`.
- Section 3 conclusion summary (lines 360--373): `section3_degenerate_specializations`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03855

open Finset
open scoped Topology PowerSeries

/-! ### 1. Reciprocal Initial Sequence and Fully Degenerate Bernoulli Numbers -/

section SeqABernoulli

private lemma natCast_factorial_mul_algebraMap_inv_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R (1 / (k + 1 : ℚ)) =
      algebraMap ℚ R ((k.factorial : ℚ) / (k + 1 : ℚ)) := by
  rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, mul_one_div]

/-- Evaluating the column-$0$ sequence `seqA` on the reciprocal initial row
$a_0(k) = \frac{1}{k + 1}$ yields the fully degenerate Bernoulli numbers $\beta_{n, \lambda}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem seqA_inv_succ_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    seqA lam (fun k : ℕ ↦ algebraMap ℚ R (1 / (k + 1 : ℚ))) n 0 =
      fullyDegBernoulliNum lam n := by
  rw [seqA_zero_right, fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← natCast_factorial_mul_algebraMap_inv_succ]
  ring

/-- Real specialization $a_\lambda(n, 0) = \beta_{n, \lambda}$ of `seqA` for the initial sequence
$a_0(k) = \frac{1}{k + 1}$. -/
theorem seqA_inv_succ_zero_right_real (lam : ℝ) (n : ℕ) :
    seqA lam (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) n 0 = fullyDegBernoulliNum lam n := by
  simpa using seqA_inv_succ_zero_right lam n

/-- Relational specialization: any real doubly indexed sequence satisfying the $a_\lambda$
recurrence for $n \ge 1$ with initial row $a(0, k) = \frac{1}{k + 1}$ satisfies
$a(n, 0) = \beta_{n, \lambda}$ for all $n \in \mathbb{N}$. -/
theorem degSeq_zero_eq_fullyDegBernoulliNum_of_recA (lam : ℝ) (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = (m : ℝ) * a (n - 1) m - ((m + 1 : ℕ) : ℝ) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * a (n - 1) m)
    (h0 : ∀ k, a 0 k = (1 : ℝ) / (k + 1)) (n : ℕ) :
    a n 0 = fullyDegBernoulliNum lam n := by
  rw [eq_seqA_of_rec lam a hrec n 0, show a 0 = fun k : ℕ ↦ (1 : ℝ) / (k + 1) from funext h0,
    seqA_inv_succ_zero_right_real]

end SeqABernoulli

/-! ### 2. Shifted Sequence `seqB` and $\beta_{n, \lambda}(1)$ Specialization -/

section SeqBIdentities

private lemma sum_choose_degenerateDescFactorial_smul_eq {R : Type*} [CommRing R]
    (lam : R) (r : ℕ) (f : R⟦X⟧) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) •
        (degenerateDescFactorial lam (r : R) (n - k) •
          ∑ m ∈ Finset.range (k + 1),
            degenerateStirlingSecond lam k m • mulShiftIterDerivOp R m f)) =
      ∑ m ∈ Finset.range (n + 1),
        degRStirlingSecond lam r (n + r) (m + r) • mulShiftIterDerivOp R m f := by
  have hext (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (n.choose k : R) •
          (degenerateDescFactorial lam (r : R) (n - k) •
            ∑ m ∈ Finset.range (k + 1),
              degenerateStirlingSecond lam k m • mulShiftIterDerivOp R m f) =
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose k : R) * degenerateStirlingSecond lam k m *
            degenerateDescFactorial lam (r : R) (n - k)) • mulShiftIterDerivOp R m f := by
    have hsub : (∑ m ∈ Finset.range (k + 1),
          degenerateStirlingSecond lam k m • mulShiftIterDerivOp R m f) =
        ∑ m ∈ Finset.range (n + 1),
          degenerateStirlingSecond lam k m • mulShiftIterDerivOp R m f :=
      Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
        fun m _ hm ↦ by simp [degenerateStirlingSecond_eq_zero_of_lt lam (by simp at hm; omega)]
    rw [hsub, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_smul, ← degRStirlingSecond_add_add_eq_sum_choose]

/-- Normal-ordered degenerate $1$-Stirling operator expansion
$g_n^*(X, \lambda) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{m + 1}_{1, \lambda}
(X - 1)^m \left(\frac{d}{dX}\right)^m g_0^*(X, \lambda)$ in $R\llbracket X \rrbracket$. -/
theorem genFunB_eq_sum_degRStirlingSecond {R : Type*} [CommRing R] (lam : R) (b0 : ℕ → R)
    (n : ℕ) :
    genFunB lam b0 n =
      ∑ m ∈ Finset.range (n + 1),
        degRStirlingSecond lam 1 (n + 1) (m + 1) •
          mulShiftIterDerivOp R m (genFunB lam b0 0) := by
  rw [genFunB_eq_sum_choose_mulShiftIterDerivOp]
  simpa using sum_choose_degenerateDescFactorial_smul_eq lam 1 (genFunB lam b0 0) n

/-- Closed-form expression
$b_\lambda(n, 0) = \sum_{m=0}^{n} (-1)^m \genfrac{\{}{\}}{0pt}{}{n + 1}{m + 1}_{1, \lambda}
m!\, b_\lambda(0, m)$ for the column-$0$ entries of `seqB` over any commutative ring $R$. -/
theorem seqB_zero_right {R : Type*} [CommRing R] (lam : R) (b0 : ℕ → R) (n : ℕ) :
    seqB lam b0 n 0 =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : R) ^ m * degRStirlingSecond lam 1 (n + 1) (m + 1) * (m.factorial : R) * b0 m := by
  have h := congrArg PowerSeries.constantCoeff (genFunB_eq_sum_degRStirlingSecond lam b0 n)
  rw [constantCoeff_genFunB, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [PowerSeries.constantCoeff_smul, smul_eq_mul, constantCoeff_mulShiftIterDerivOp,
    coeff_genFunB, seqB_zero]
  ring

/-- Relational closed-form evaluation of $b(n, 0)$ over any commutative ring $R$ for a doubly
indexed sequence satisfying the $b_\lambda$ recurrence for $n \ge 1$. -/
theorem degSeq_zero_of_recB_ring {R : Type*} [CommRing R] (lam : R) (b : ℕ → ℕ → R)
    (hrec : ∀ n ≥ 1, ∀ m,
      b n m = ((m + 1 : ℕ) : R) * b (n - 1) m - ((m + 1 : ℕ) : R) * b (n - 1) (m + 1) -
        ((n - 1 : ℕ) : R) * lam * b (n - 1) m)
    (n : ℕ) :
    b n 0 =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : R) ^ m * degRStirlingSecond lam 1 (n + 1) (m + 1) * (m.factorial : R) * b 0 m := by
  rw [eq_seqB_of_rec lam b hrec n 0, seqB_zero_right]

/-- Relational closed-form evaluation
$b_\lambda(n, 0) = \sum_{m=0}^{n} (-1)^m \genfrac{\{}{\}}{0pt}{}{n + 1}{m + 1}_{1, \lambda}
m!\, b_\lambda(0, m)$ for any real doubly indexed sequence satisfying the $b_\lambda$ recurrence
for $n \ge 1$. -/
theorem degSeq_zero_of_recB (lam : ℝ) (b : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      b n m = ((m + 1 : ℕ) : ℝ) * b (n - 1) m - ((m + 1 : ℕ) : ℝ) * b (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * b (n - 1) m)
    (n : ℕ) :
    b n 0 =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ m * degRStirlingSecond lam 1 (n + 1) (m + 1) * (m.factorial : ℝ) * b 0 m :=
  degSeq_zero_of_recB_ring lam b hrec n

/-- Evaluating the column-$0$ sequence `seqB` on the reciprocal initial row
$b_0(m) = \frac{1}{m + 1}$ yields $\beta_{n, \lambda}(1)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem seqB_inv_succ_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    seqB lam (fun m : ℕ ↦ algebraMap ℚ R (1 / (m + 1 : ℚ))) n 0 =
      fullyDegBernoulliPoly lam 1 n := by
  have h := fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond lam 1 n
  rw [Nat.cast_one] at h
  rw [seqB_zero_right, h]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← natCast_factorial_mul_algebraMap_inv_succ]
  ring

/-- Real specialization $b_\lambda(n, 0) = \beta_{n, \lambda}(1)$ of `seqB` for the initial
sequence $b_0(m) = \frac{1}{m + 1}$. -/
theorem seqB_inv_succ_zero_right_real (lam : ℝ) (n : ℕ) :
    seqB lam (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) n 0 = fullyDegBernoulliPoly lam 1 n := by
  simpa using seqB_inv_succ_zero_right lam n

/-- Relational specialization: any real doubly indexed sequence satisfying the $b_\lambda$
recurrence for $n \ge 1$ with initial row $b(0, m) = \frac{1}{m + 1}$ satisfies
$b(n, 0) = \beta_{n, \lambda}(1)$ for all $n \in \mathbb{N}$. -/
theorem degSeq_zero_eq_fullyDegBernoulliPoly_one_of_recB (lam : ℝ) (b : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      b n m = ((m + 1 : ℕ) : ℝ) * b (n - 1) m - ((m + 1 : ℕ) : ℝ) * b (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * b (n - 1) m)
    (h0 : ∀ m, b 0 m = (1 : ℝ) / (m + 1)) (n : ℕ) :
    b n 0 = fullyDegBernoulliPoly lam 1 n := by
  rw [eq_seqB_of_rec lam b hrec n 0,
    show b 0 = fun m : ℕ ↦ (1 : ℝ) / (m + 1) from funext h0,
    seqB_inv_succ_zero_right_real]

end SeqBIdentities

/-! ### 3. General $r$-Shifted Sequence `seqAR` and $\beta_{n, \lambda}(r)$ Specialization -/

section SeqARIdentities

/-- Normal-ordered degenerate $r$-Stirling operator expansion
$g_n^{(r)}(X, \lambda) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{m + r}_{r, \lambda}
(X - 1)^m \left(\frac{d}{dX}\right)^m g_0^{(r)}(X, \lambda)$ in $R\llbracket X \rrbracket$. -/
theorem genFunAR_eq_sum_degRStirlingSecond {R : Type*} [CommRing R] (lam : R) (r : ℕ)
    (a0 : ℕ → R) (n : ℕ) :
    genFunAR lam r a0 n =
      ∑ m ∈ Finset.range (n + 1),
        degRStirlingSecond lam r (n + r) (m + r) •
          mulShiftIterDerivOp R m (genFunAR lam r a0 0) := by
  rw [genFunAR_eq_sum_choose_mulShiftIterDerivOp]
  exact sum_choose_degenerateDescFactorial_smul_eq lam r (genFunAR lam r a0 0) n

/-- Closed-form expression
$a_\lambda^{(r)}(n, 0) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{m + r}_{r, \lambda}
(-1)^m m!\, a_\lambda^{(r)}(0, m)$ for the column-$0$ entries of `seqAR` over any commutative
ring $R$. -/
theorem seqAR_zero_right {R : Type*} [CommRing R] (lam : R) (r : ℕ) (a0 : ℕ → R) (n : ℕ) :
    seqAR lam r a0 n 0 =
      ∑ m ∈ Finset.range (n + 1),
        degRStirlingSecond lam r (n + r) (m + r) * (-1 : R) ^ m * (m.factorial : R) * a0 m := by
  have h := congrArg PowerSeries.constantCoeff (genFunAR_eq_sum_degRStirlingSecond lam r a0 n)
  rw [constantCoeff_genFunAR, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [PowerSeries.constantCoeff_smul, smul_eq_mul, constantCoeff_mulShiftIterDerivOp,
    coeff_genFunAR, seqAR_zero]
  ring

/-- Relational closed-form evaluation of $a(n, 0)$ over any commutative ring $R$ for a doubly
indexed sequence satisfying the $a_\lambda^{(r)}$ recurrence for $n \ge 1$. -/
theorem degSeq_zero_of_recAR_ring {R : Type*} [CommRing R] (lam : R) (r : ℕ) (a : ℕ → ℕ → R)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = ((m + r : ℕ) : R) * a (n - 1) m - ((m + 1 : ℕ) : R) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : R) * lam * a (n - 1) m)
    (n : ℕ) :
    a n 0 =
      ∑ m ∈ Finset.range (n + 1),
        degRStirlingSecond lam r (n + r) (m + r) * (-1 : R) ^ m * (m.factorial : R) * a 0 m := by
  rw [eq_seqAR_of_rec lam r a hrec n 0, seqAR_zero_right]

/-- Relational closed-form evaluation
$a_\lambda^{(r)}(n, 0) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{m + r}_{r, \lambda}
(-1)^m m!\, a_\lambda^{(r)}(0, m)$ for any real doubly indexed sequence satisfying the
$a_\lambda^{(r)}$ recurrence for $n \ge 1$. -/
theorem degSeq_zero_of_recAR (lam : ℝ) (r : ℕ) (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = ((m + r : ℕ) : ℝ) * a (n - 1) m - ((m + 1 : ℕ) : ℝ) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * a (n - 1) m)
    (n : ℕ) :
    a n 0 =
      ∑ m ∈ Finset.range (n + 1),
        degRStirlingSecond lam r (n + r) (m + r) * (-1 : ℝ) ^ m * (m.factorial : ℝ) * a 0 m :=
  degSeq_zero_of_recAR_ring lam r a hrec n

/-- Evaluating the column-$0$ sequence `seqAR` on the reciprocal initial row
$a_0(m) = \frac{1}{m + 1}$ yields the fully degenerate Bernoulli polynomial
$\beta_{n, \lambda}(r)$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem seqAR_inv_succ_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r n : ℕ) :
    seqAR lam r (fun m : ℕ ↦ algebraMap ℚ R (1 / (m + 1 : ℚ))) n 0 =
      fullyDegBernoulliPoly lam (r : R) n := by
  rw [seqAR_zero_right, fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← natCast_factorial_mul_algebraMap_inv_succ]
  ring

/-- Real specialization $a_\lambda^{(r)}(n, 0) = \beta_{n, \lambda}(r)$ of `seqAR` for the
initial sequence $a_0(m) = \frac{1}{m + 1}$. -/
theorem seqAR_inv_succ_zero_right_real (lam : ℝ) (r n : ℕ) :
    seqAR lam r (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) n 0 = fullyDegBernoulliPoly lam (r : ℝ) n := by
  simpa using seqAR_inv_succ_zero_right lam r n

/-- Relational specialization: any real doubly indexed sequence satisfying the $a_\lambda^{(r)}$
recurrence for $n \ge 1$ with initial row $a(0, m) = \frac{1}{m + 1}$ satisfies
$a(n, 0) = \beta_{n, \lambda}(r)$ for all $n \in \mathbb{N}$. -/
theorem degSeq_zero_eq_fullyDegBernoulliPoly_of_recAR (lam : ℝ) (r : ℕ) (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = ((m + r : ℕ) : ℝ) * a (n - 1) m - ((m + 1 : ℕ) : ℝ) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * a (n - 1) m)
    (h0 : ∀ m, a 0 m = (1 : ℝ) / (m + 1)) (n : ℕ) :
    a n 0 = fullyDegBernoulliPoly lam (r : ℝ) n := by
  rw [eq_seqAR_of_rec lam r a hrec n 0,
    show a 0 = fun m : ℕ ↦ (1 : ℝ) / (m + 1) from funext h0,
    seqAR_inv_succ_zero_right_real]

end SeqARIdentities

/-! ### 4. Formal and Convergent Exponential Generating Series for $a_\lambda^{(r)}(n, 0)$ -/

section ExponentialGeneratingSeries

/-- The formal power series $1 - e_\lambda(X) \in R\llbracket X \rrbracket$ has zero constant term
and therefore admits formal power-series substitution over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem hasSubst_one_sub_degExp {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.HasSubst (1 - PowerSeries.degExp lam 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_degExp])

/-- Formal exponential generating series identity
$e_\lambda^r(X)\, g_0^{(r)}(1 - e_\lambda(X), \lambda) =
\sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0) \frac{X^n}{n!}$ in $R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_mul_subst_genFunAR {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r : ℕ)
    (a0 : ℕ → R) :
    PowerSeries.degExp lam (r : R) *
        (genFunAR lam r a0 0).subst (1 - PowerSeries.degExp lam 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * seqAR lam r a0 n 0 := by
  let v : R⟦X⟧ := 1 - PowerSeries.degExp lam 1
  let u : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hv : PowerSeries.HasSubst v := hasSubst_one_sub_degExp lam
  have hv_pow (d : ℕ) : v ^ d = PowerSeries.C ((-1 : R) ^ d) * u ^ d := by
    have hvu : v = PowerSeries.C (-1 : R) * u := by simp [v, u]
    rw [hvu, mul_pow, ← map_pow]
  ext n
  let B : R⟦X⟧ := ∑ m ∈ Finset.range (n + 1), PowerSeries.C (a0 m) * v ^ m
  have htrunc (j : ℕ) (hjn : j ≤ n) :
      PowerSeries.coeff j ((genFunAR lam r a0 0).subst v) = PowerSeries.coeff j B := by
    rw [PowerSeries.coeff_subst' hv]
    have hsup : (fun d : ℕ ↦
          PowerSeries.coeff d (genFunAR lam r a0 0) • PowerSeries.coeff j (v ^ d)).support ⊆
        (Finset.range (n + 1) : Set ℕ) := by
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hdn
      have hpow : PowerSeries.coeff j (v ^ d) = 0 := by
        rw [hv_pow d, PowerSeries.coeff_C_mul,
          show u ^ d = (d.factorial : R) • PowerSeries.degStirlingSecondPow R lam d from
            PowerSeries.degExp_one_sub_one_pow lam d]
        simp [degenerateStirlingSecond_eq_zero_of_lt lam (by omega : j < d)]
      exact hd (by simp [hpow])
    rw [finsum_eq_sum_of_support_subset _ hsup, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_genFunAR, seqAR_zero, PowerSeries.coeff_C_mul, smul_eq_mul]
  have hprod : PowerSeries.coeff n (PowerSeries.degExp lam (r : R) *
        (genFunAR lam r a0 0).subst v) =
      PowerSeries.coeff n (PowerSeries.degExp lam (r : R) * B) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [htrunc p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]
  have hexpB : PowerSeries.degExp lam (r : R) * B = ∑ m ∈ Finset.range (n + 1),
      PowerSeries.C (a0 m * (-1 : R) ^ m * (m.factorial : R)) *
        degRStirlingSecondSeries R lam r m := by
    dsimp only [B]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : PowerSeries.degExp lam (r : R) * u ^ m =
        PowerSeries.C (m.factorial : R) * degRStirlingSecondSeries R lam r m := by
      have hfac : PowerSeries.C (m.factorial : R) *
          PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) = 1 := by
        rw [← map_mul, ← map_natCast (algebraMap ℚ R), ← (algebraMap ℚ R).map_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, map_one]
      rw [degRStirlingSecondSeries_eq, PowerSeries.smul_eq_C_mul, ← mul_assoc, hfac, one_mul]
    calc
      PowerSeries.degExp lam (r : R) * (PowerSeries.C (a0 m) * v ^ m)
        = PowerSeries.C (a0 m) * PowerSeries.C ((-1 : R) ^ m) *
            (PowerSeries.degExp lam (r : R) * u ^ m) := by
            rw [hv_pow m]
            ring
      _ = PowerSeries.C (a0 m * (-1 : R) ^ m * (m.factorial : R)) *
            degRStirlingSecondSeries R lam r m := by
            rw [hm, ← mul_assoc, ← map_mul, ← map_mul]
  change PowerSeries.coeff n (PowerSeries.degExp lam (r : R) * (genFunAR lam r a0 0).subst v) = _
  rw [hprod, hexpB, map_sum, PowerSeries.coeff_mk, seqAR_zero_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_degRStirlingSecondSeries]
  ring

/-- Real specialization of `degExp_mul_subst_genFunAR`:
$e_\lambda^r(X)\, g_0^{(r)}(1 - e_\lambda(X), \lambda) =
\sum_{n=0}^{\infty} \frac{a_\lambda^{(r)}(n, 0)}{n!} X^n$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem degExp_mul_subst_genFunAR_real (lam : ℝ) (r : ℕ) (a0 : ℕ → ℝ) :
    PowerSeries.degExp lam (r : ℝ) *
        (genFunAR lam r a0 0).subst (1 - PowerSeries.degExp lam 1) =
      PowerSeries.mk fun n ↦ seqAR lam r a0 n 0 / (n.factorial : ℝ) := by
  rw [degExp_mul_subst_genFunAR]
  ext n
  simp [div_eq_inv_mul]

/-- Relational formal exponential generating series identity over $\mathbb{R}$: for any doubly
indexed sequence satisfying the $a_\lambda^{(r)}$ recurrence for $n \ge 1$ with initial generating
series $F(X) = \sum_{m=0}^{\infty} a(0, m) X^m$,
$e_\lambda^r(X)\, F(1 - e_\lambda(X)) = \sum_{n=0}^{\infty} a(n, 0) \frac{X^n}{n!}$. -/
theorem degExp_mul_subst_of_recAR (lam : ℝ) (r : ℕ) (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = ((m + r : ℕ) : ℝ) * a (n - 1) m - ((m + 1 : ℕ) : ℝ) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * a (n - 1) m) :
    PowerSeries.degExp lam (r : ℝ) *
        (PowerSeries.mk (a 0)).subst (1 - PowerSeries.degExp lam 1) =
      PowerSeries.mk fun n ↦ a n 0 / (n.factorial : ℝ) := by
  have hg0 : PowerSeries.mk (a 0) = genFunAR lam r (a 0) 0 := by
    ext m
    simp
  rw [hg0, degExp_mul_subst_genFunAR_real]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eq_seqAR_of_rec lam r a hrec n 0]

private lemma abs_degenerateDescFactorial_one_le (lam : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam 1 k| ≤ degenerateDescFactorial (-|lam|) 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have hterm : |(1 : ℝ) - (k : ℝ) * lam| ≤ (1 : ℝ) - (k : ℝ) * (-|lam|) := by
      rw [show (1 : ℝ) - (k : ℝ) * lam = (1 : ℝ) + (-(k : ℝ) * lam) by ring]
      refine (abs_add_le _ _).trans ?_
      have hk0 : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      rw [abs_one, abs_mul, abs_neg, hk0]
      linarith
    have hpos : 0 ≤ degenerateDescFactorial (-|lam|) 1 k := by
      rw [degenerateDescFactorial_def]
      exact Finset.prod_nonneg fun l _ ↦ by
        nlinarith [Nat.cast_nonneg (α := ℝ) l, abs_nonneg lam]
    exact mul_le_mul ih hterm (abs_nonneg _) hpos

/-- Triangle-inequality majorant $|1 - e_\lambda(t)| \le e_{-|\lambda|}(|t|) - 1$ for all
$\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem abs_one_sub_degenerateExp_le {lam t : ℝ} (ht : |lam * t| < 1) :
    |1 - Real.degenerateExp lam 1 t| ≤ Real.degenerateExp (-|lam|) 1 |t| - 1 := by
  have hmu : |(-|lam|) * (|t|)| < 1 := by simpa [abs_mul] using ht
  have hs1 : HasSum (fun n : ℕ ↦
      degenerateDescFactorial lam 1 (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.degenerateExp lam 1 t - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_degenerateExp (x := 1) ht)
  have hs2 : HasSum (fun n : ℕ ↦
      degenerateDescFactorial (-|lam|) 1 (n + 1) * (|t| ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.degenerateExp (-|lam|) 1 |t| - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_degenerateExp (x := 1) hmu)
  have hle : ∀ n : ℕ,
      ‖degenerateDescFactorial lam 1 (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ))‖ ≤
        degenerateDescFactorial (-|lam|) 1 (n + 1) *
          (|t| ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun n ↦ by
    have hfac : |((n + 1).factorial : ℝ)| = ((n + 1).factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_one_le lam (n + 1))
      (by positivity)
  have hsum_norm : Summable fun n : ℕ ↦
      ‖degenerateDescFactorial lam 1 (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hs2.summable
  rw [abs_sub_comm, ← Real.norm_eq_abs, ← hs1.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hasSum_le hle hsum_norm.hasSum hs2)

/-- Absolute summability of $\sum_{m=0}^{\infty} a_0(m) (1 - e_\lambda(t))^m$ whenever
$|\lambda t| < 1$ and the nonnegative majorant series
$\sum_{m=0}^{\infty} |a_0(m)| (e_{-|\lambda|}(|t|) - 1)^m$ converges. -/
theorem summable_mul_one_sub_degenerateExp_pow {lam t : ℝ} {a0 : ℕ → ℝ} (ht : |lam * t| < 1)
    (hmaj : Summable fun m : ℕ ↦ |a0 m| * (Real.degenerateExp (-|lam|) 1 |t| - 1) ^ m) :
    Summable fun m : ℕ ↦ a0 m * (1 - Real.degenerateExp lam 1 t) ^ m := by
  refine Summable.of_norm_bounded hmaj fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_degenerateExp_le ht) m)
    (abs_nonneg _)

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0) \frac{t^n}{n!} =
e_\lambda^r(t) \sum_{m=0}^{\infty} a_0(m) (1 - e_\lambda(t))^m$ for $|\lambda t| < 1$ under
majorant summability at $e_{-|\lambda|}(|t|) - 1$. -/
theorem hasSum_seqAR_zero_div_factorial {lam t : ℝ} (r : ℕ) (a0 : ℕ → ℝ) (ht : |lam * t| < 1)
    (hmaj : Summable fun m : ℕ ↦ |a0 m| * (Real.degenerateExp (-|lam|) 1 |t| - 1) ^ m) :
    HasSum (fun n : ℕ ↦ seqAR lam r a0 n 0 * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam (r : ℝ) t *
        ∑' m : ℕ, a0 m * (1 - Real.degenerateExp lam 1 t) ^ m) := by
  let mu : ℝ := -|lam|
  let f : ℕ × ℕ → ℝ := fun p ↦
    ((-1 : ℝ) ^ p.1 * (p.1.factorial : ℝ) * a0 p.1) *
      (degRStirlingSecond lam r (p.2 + r) (p.1 + r) * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦
    ((p.1.factorial : ℝ) * |a0 p.1|) *
      (degRStirlingSecond mu r (p.2 + r) (p.1 + r) * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hmu : |(mu * |t|)| < 1 := by simpa [mu, abs_mul] using ht
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mul_nonneg (degRStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) _ _ _)
        (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)))
  have hg_col : ∀ m : ℕ, HasSum (fun n ↦ g (m, n))
      (Real.degenerateExp mu (r : ℝ) |t| *
        (|a0 m| * (Real.degenerateExp mu 1 |t| - 1) ^ m)) := fun m ↦ by
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hs := (hasSum_degRStirlingSecond_div_factorial r m hmu).mul_left
      ((m.factorial : ℝ) * |a0 m|)
    have heq : ((m.factorial : ℝ) * |a0 m|) *
        ((1 / (m.factorial : ℝ)) * Real.degenerateExp mu (r : ℝ) |t| *
          (Real.degenerateExp mu 1 |t| - 1) ^ m) =
        Real.degenerateExp mu (r : ℝ) |t| *
          (|a0 m| * (Real.degenerateExp mu 1 |t| - 1) ^ m) := by
      field_simp [hm0]
    rw [heq] at hs
    exact hs
  have hg_outer : Summable fun m : ℕ ↦ ∑' n, g (m, n) := by
    refine (hmaj.mul_left (Real.degenerateExp mu (r : ℝ) |t|)).congr fun m ↦ ?_
    exact ((hg_col m).tsum_eq).symm
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun m ↦ (hg_col m).summable, hg_outer⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    have hfac1 : |(p.1.factorial : ℝ)| = (p.1.factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have hfac2 : |(p.2.factorial : ℝ)| = (p.2.factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      hfac1, abs_mul, abs_div, abs_pow, hfac2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_degRStirlingSecond_le lam r (p.2 + r) (p.1 + r))
        (by positivity))
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col : ∀ m : ℕ, HasSum (fun n ↦ f (m, n))
      (Real.degenerateExp lam (r : ℝ) t *
        (a0 m * (1 - Real.degenerateExp lam 1 t) ^ m)) := fun m ↦ by
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hs := (hasSum_degRStirlingSecond_div_factorial r m ht).mul_left
      ((-1 : ℝ) ^ m * (m.factorial : ℝ) * a0 m)
    have hpow : (-1 : ℝ) ^ m * (Real.degenerateExp lam 1 t - 1) ^ m =
        (1 - Real.degenerateExp lam 1 t) ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    have heq : ((-1 : ℝ) ^ m * (m.factorial : ℝ) * a0 m) *
        ((1 / (m.factorial : ℝ)) * Real.degenerateExp lam (r : ℝ) t *
          (Real.degenerateExp lam 1 t - 1) ^ m) =
        Real.degenerateExp lam (r : ℝ) t *
          (a0 m * (1 - Real.degenerateExp lam 1 t) ^ m) := by
      have h1 : (m.factorial : ℝ) * (1 / (m.factorial : ℝ)) = 1 := mul_one_div_cancel hm0
      linear_combination
        ((-1 : ℝ) ^ m * a0 m * Real.degenerateExp lam (r : ℝ) t *
          (Real.degenerateExp lam 1 t - 1) ^ m) * h1 +
        (Real.degenerateExp lam (r : ℝ) t * a0 m) * hpow
    rw [heq] at hs
    exact hs
  have hf_outer : HasSum (fun m : ℕ ↦ ∑' n, f (m, n))
      (Real.degenerateExp lam (r : ℝ) t *
        ∑' m : ℕ, a0 m * (1 - Real.degenerateExp lam 1 t) ^ m) := by
    have hsum_a0 := summable_mul_one_sub_degenerateExp_pow ht hmaj
    exact (hsum_a0.hasSum.mul_left (Real.degenerateExp lam (r : ℝ) t)).congr_fun fun m ↦
      (hf_col m).tsum_eq
  have hrow : ∀ n : ℕ, ∑' m : ℕ, f (m, n) =
      seqAR lam r a0 n 0 * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [seqAR_zero_right, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [f]; ring
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      dsimp only [f]
      rw [degRStirlingSecond_eq_zero_of_lt (by omega : n + r < m + r), zero_mul, mul_zero]
  have hcomm : ∑' n : ℕ, ∑' m : ℕ, f (m, n) = ∑' m : ℕ, ∑' n : ℕ, f (m, n) :=
    hf_sum.tsum_comm' (fun m ↦ (hf_col m).summable) (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have htarget : HasSum (fun n : ℕ ↦ ∑' m : ℕ, f (m, n))
      (Real.degenerateExp lam (r : ℝ) t *
        ∑' m : ℕ, a0 m * (1 - Real.degenerateExp lam 1 t) ^ m) := by
    have hprod := (hf_sum.prod_symm.prod).hasSum
    simp only [Prod.swap_prod_mk] at hprod
    rw [hcomm, hf_outer.tsum_eq] at hprod
    exact hprod
  exact htarget.congr_fun fun n ↦ (hrow n).symm

end ExponentialGeneratingSeries

/-! ### 5. Geometric Initial Sequence, Degenerate Euler Polynomials, and Summary -/

section DegEulerSpecialization

/-- Formal exponential generating series specialization at $a_0(m) = \left(\frac{1}{2}\right)^m$:
$\sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0) \frac{X^n}{n!} = \frac{2}{e_\lambda(X) + 1}
e_\lambda^r(X)$ in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem mk_seqAR_half_pow_zero_eq_degEulerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r : ℕ) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          seqAR lam r (fun m ↦ algebraMap ℚ R ((1 / 2 : ℚ) ^ m)) n 0) =
      degEulerSeries lam (r : R) := by
  let a0 : ℕ → R := fun m ↦ algebraMap ℚ R ((1 / 2 : ℚ) ^ m)
  let G : R⟦X⟧ := genFunAR lam r a0 0
  rw [← degExp_mul_subst_genFunAR lam r a0]
  have hgeom : (PowerSeries.C (2 : R) - PowerSeries.X) * G = PowerSeries.C (2 : R) := by
    have htwo_half : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    ext n
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, sub_zero, coeff_genFunAR, seqAR_zero,
        PowerSeries.coeff_zero_C]
      simp [a0]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_genFunAR, coeff_genFunAR, seqAR_zero, seqAR_zero,
        PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
      dsimp only [a0]
      rw [pow_succ', map_mul, ← mul_assoc, htwo_half, one_mul, sub_self]
  have hv : PowerSeries.HasSubst (1 - PowerSeries.degExp lam 1) := hasSubst_one_sub_degExp lam
  have hc2 : (PowerSeries.substAlgHom hv) (PowerSeries.C (2 : R)) = PowerSeries.C (2 : R) :=
    (PowerSeries.substAlgHom hv).commutes (2 : R)
  have hsub := congrArg (PowerSeries.substAlgHom hv) hgeom
  rw [map_mul, map_sub, hc2, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at hsub
  have hunit_lhs : PowerSeries.C (2 : R) - (1 - PowerSeries.degExp lam 1) =
      PowerSeries.degExp lam 1 + 1 := by
    rw [map_ofNat]
    ring
  rw [hunit_lhs] at hsub
  have hu : IsUnit (PowerSeries.degExp lam 1 + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_degExp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  apply hu.mul_right_injective
  dsimp only
  calc
    (PowerSeries.degExp lam 1 + 1) *
        (PowerSeries.degExp lam (r : R) * G.subst (1 - PowerSeries.degExp lam 1))
      = ((PowerSeries.degExp lam 1 + 1) * G.subst (1 - PowerSeries.degExp lam 1)) *
          PowerSeries.degExp lam (r : R) := by ring
    _ = (2 : R) • PowerSeries.degExp lam (r : R) := by
          rw [hsub, PowerSeries.smul_eq_C_mul]
    _ = (PowerSeries.degExp lam 1 + 1) * degEulerSeries lam (r : R) :=
          (degExp_add_one_mul_degEulerSeries lam (r : R)).symm

/-- Convergent real exponential generating series specialization at
$a_0(m) = \left(\frac{1}{2}\right)^m$: for $|\lambda t| < 1$ and $e_{-|\lambda|}(|t|) < 3$,
$\sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0) \frac{t^n}{n!} =
\frac{2}{e_\lambda(t) + 1} e_\lambda^r(t)$. -/
theorem hasSum_seqAR_half_pow_zero_div_factorial {lam t : ℝ} (r : ℕ) (ht : |lam * t| < 1)
    (hexp : Real.degenerateExp (-|lam|) 1 |t| < 3) :
    HasSum (fun n : ℕ ↦
        seqAR lam r (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) n 0 * (t ^ n / (n.factorial : ℝ)))
      (2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam (r : ℝ) t) := by
  have habs_le := abs_one_sub_degenerateExp_le ht
  have hnonneg : 0 ≤ Real.degenerateExp (-|lam|) 1 |t| - 1 :=
    (abs_nonneg _).trans habs_le
  let q : ℝ := (1 / 2 : ℝ) * (Real.degenerateExp (-|lam|) 1 |t| - 1)
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hmaj : Summable fun m : ℕ ↦
      |(1 / 2 : ℝ) ^ m| * (Real.degenerateExp (-|lam|) 1 |t| - 1) ^ m := by
    refine (summable_geometric_of_lt_one hq0 hq1).congr fun m ↦ ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m), ← mul_pow]
  have hs := hasSum_seqAR_zero_div_factorial r (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) ht hmaj
  let w : ℝ := (1 / 2 : ℝ) * (1 - Real.degenerateExp lam 1 t)
  have hw : |w| < 1 := by
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hgeom : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * (1 - Real.degenerateExp lam 1 t) ^ m) =
      2 / (Real.degenerateExp lam 1 t + 1) := by
    have htsum : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * (1 - Real.degenerateExp lam 1 t) ^ m) =
        ∑' m : ℕ, w ^ m := tsum_congr fun m ↦ (mul_pow _ _ m).symm
    rw [htsum, tsum_geometric_of_abs_lt_one hw]
    have hden : Real.degenerateExp lam 1 t + 1 ≠ 0 := by
      have hsub := (abs_lt.mp hw).2
      dsimp only [w] at hsub
      linarith
    have h1w : 1 - w = (Real.degenerateExp lam 1 t + 1) / 2 := by dsimp only [w]; ring
    rw [h1w]
    field_simp [hden]
  rw [hgeom, mul_comm] at hs
  exact hs

/-- Open-neighborhood convergence around $t = 0$ of the degenerate Euler generating series
produced by `seqAR` at $a_0(m) = \left(\frac{1}{2}\right)^m$ for every $\lambda \in \mathbb{R}$
and $r \in \mathbb{N}$. -/
theorem eventually_hasSum_seqAR_half_pow_zero_div_factorial (lam : ℝ) (r : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦
          seqAR lam r (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) n 0 * (t ^ n / (n.factorial : ℝ)))
        (2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam (r : ℝ) t) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.degenerateExp (-|lam|) 1 |t|) 0 := by
    by_cases hlam : -|lam| = 0
    · have heq : (fun t : ℝ ↦ Real.degenerateExp (-|lam|) 1 |t|) =
          fun t : ℝ ↦ Real.exp (1 * |t|) := by
        ext t
        rw [hlam, Real.degenerateExp_zero_left]
      rw [heq]
      exact (Continuous.continuousAt (by fun_prop))
    · have heq : (fun t : ℝ ↦ Real.degenerateExp (-|lam|) 1 |t|) =
          fun t : ℝ ↦ (1 + (-|lam|) * |t|) ^ ((1 : ℝ) / (-|lam|)) := by
        ext t
        exact Real.degenerateExp_of_ne_zero hlam 1 |t|
      rw [heq]
      have hinner : ContinuousAt (fun t : ℝ ↦ 1 + (-|lam|) * |t|) 0 :=
        Continuous.continuousAt (by fun_prop)
      exact hinner.rpow_const (Or.inl (by norm_num))
  have hev : ∀ᶠ t : ℝ in nhds 0, Real.degenerateExp (-|lam|) 1 |t| < 3 := by
    have h0 : Real.degenerateExp (-|lam|) 1 |(0 : ℝ)| < 3 := by norm_num
    exact hcont.eventually (gt_mem_nhds h0)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min δ₁ (|lam| + 1)⁻¹
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht1 : |t| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t| < (|lam| + 1)⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
  have hlt1 : |lam * t| < 1 := by
    have hpos : 0 < |lam| + 1 := by positivity
    have hmul : (|lam| + 1) * |t| < 1 := calc
      (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
    rw [abs_mul]
    nlinarith [abs_nonneg t]
  have hexp : Real.degenerateExp (-|lam|) 1 |t| < 3 :=
    hball (by simpa [dist_zero_right] using ht1)
  exact hasSum_seqAR_half_pow_zero_div_factorial r hlt1 hexp

/-- Unconditional coefficient identity $a_\lambda^{(r)}(n, 0) = \mathcal{E}_{n, \lambda}(r)$ for
`seqAR` on the geometric initial sequence $a_0(m) = \left(\frac{1}{2}\right)^m$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem seqAR_half_pow_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r n : ℕ) :
    seqAR lam r (fun m ↦ algebraMap ℚ R ((1 / 2 : ℚ) ^ m)) n 0 = degEulerPoly lam (r : R) n := by
  have hc := congrArg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f)
    (mk_seqAR_half_pow_zero_eq_degEulerSeries lam r)
  rw [PowerSeries.coeff_mk, ← mul_assoc, ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    ← degEulerPoly_def] at hc
  exact hc

/-- Real specialization $a_\lambda^{(r)}(n, 0) = \mathcal{E}_{n, \lambda}(r)$ of `seqAR` for the
initial sequence $a_0(m) = \left(\frac{1}{2}\right)^m$. -/
theorem seqAR_half_pow_zero_right_real (lam : ℝ) (r n : ℕ) :
    seqAR lam r (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) n 0 = degEulerPoly lam (r : ℝ) n := by
  simpa using seqAR_half_pow_zero_right lam r n

/-- Relational specialization: any real doubly indexed sequence satisfying the $a_\lambda^{(r)}$
recurrence for $n \ge 1$ with initial row $a(0, m) = \left(\frac{1}{2}\right)^m$ satisfies
$a(n, 0) = \mathcal{E}_{n, \lambda}(r)$ for all $n \in \mathbb{N}$. -/
theorem degSeq_zero_eq_degEulerPoly_of_recAR (lam : ℝ) (r : ℕ) (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n ≥ 1, ∀ m,
      a n m = ((m + r : ℕ) : ℝ) * a (n - 1) m - ((m + 1 : ℕ) : ℝ) * a (n - 1) (m + 1) -
        ((n - 1 : ℕ) : ℝ) * lam * a (n - 1) m)
    (h0 : ∀ m, a 0 m = (1 / 2 : ℝ) ^ m) (n : ℕ) :
    a n 0 = degEulerPoly lam (r : ℝ) n := by
  rw [eq_seqAR_of_rec lam r a hrec n 0,
    show a 0 = fun m : ℕ ↦ (1 / 2 : ℝ) ^ m from funext h0,
    seqAR_half_pow_zero_right_real]

/-- Combined summary of the general degenerate $r$-Stirling column-$0$ closed formula and its two
canonical specializations to fully degenerate Bernoulli polynomials $\beta_{n, \lambda}(r)$ and
degenerate Euler polynomials $\mathcal{E}_{n, \lambda}(r)$. -/
theorem section3_degenerate_specializations (lam : ℝ) (r n : ℕ) :
    (∀ a0 : ℕ → ℝ,
      seqAR lam r a0 n 0 =
        ∑ m ∈ Finset.range (n + 1),
          degRStirlingSecond lam r (n + r) (m + r) * (-1 : ℝ) ^ m * (m.factorial : ℝ) * a0 m) ∧
      seqAR lam r (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) n 0 = fullyDegBernoulliPoly lam (r : ℝ) n ∧
      seqAR lam r (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) n 0 = degEulerPoly lam (r : ℝ) n :=
  ⟨fun a0 ↦ seqAR_zero_right lam r a0 n,
    seqAR_inv_succ_zero_right_real lam r n,
    seqAR_half_pow_zero_right_real lam r n⟩

end DegEulerSpecialization

/-! ### 6. Joint Non-Vacuity and Concrete Evaluation Benchmark -/

section Benchmark

/-- Concrete non-degenerate benchmark at $\lambda = \frac{1}{3}$, $r = 2$, $n = 2$, and
$t = \frac{1}{4}$, simultaneously verifying joint satisfiability of the real convergence domain
guards ($|\lambda t| < 1$ and $e_{-|\lambda|}(|t|) < 3$), the convergent `HasSum` Euler identity,
and explicit rational/real evaluations of `seqAR`, `seqB`, and `seqA`. -/
theorem exists_generatingIdentities_benchmark :
    |(1 / 3 : ℝ) * (1 / 4)| < 1 ∧
      Real.degenerateExp (-|(1 / 3 : ℝ)|) 1 |(1 / 4 : ℝ)| < 3 ∧
      HasSum (fun n : ℕ ↦
          seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) n 0 *
            ((1 / 4 : ℝ) ^ n / (n.factorial : ℝ)))
        (2 / (Real.degenerateExp (1 / 3 : ℝ) 1 (1 / 4) + 1) *
          Real.degenerateExp (1 / 3 : ℝ) 2 (1 / 4)) ∧
      seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 = 5 / 3 ∧
      seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 =
        fullyDegBernoulliPoly (1 / 3 : ℝ) 2 2 ∧
      seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 0 = 3 / 2 ∧
      seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 0 =
        degEulerPoly (1 / 3 : ℝ) 2 2 ∧
      seqB (1 / 3 : ℝ) (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 =
        fullyDegBernoulliPoly (1 / 3 : ℝ) 1 2 ∧
      seqB (1 / 3 : ℝ) (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 = 0 ∧
      seqA (1 / 3 : ℝ) (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) 2 0 = 1 / 3 := by
  have ht : |(1 / 3 : ℝ) * (1 / 4)| < 1 := by norm_num
  have hexp : Real.degenerateExp (-|(1 / 3 : ℝ)|) 1 |(1 / 4 : ℝ)| < 3 := by
    have hne : (-|(1 / 3 : ℝ)|) ≠ 0 := by norm_num
    rw [Real.degenerateExp_of_ne_zero hne]
    have hbase : 1 + -|(1 / 3 : ℝ)| * |(1 / 4 : ℝ)| = (11 / 12 : ℝ) := by norm_num
    have hexpo : (1 : ℝ) / -|(1 / 3 : ℝ)| = -(3 : ℝ) := by norm_num
    rw [hbase, hexpo, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 11 / 12) 3,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hsum := hasSum_seqAR_half_pow_zero_div_factorial (lam := 1 / 3) (t := 1 / 4) 2 ht hexp
  have hbench := exists_degeneratePolynomials_benchmark
  have hbp_eq : seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 =
      fullyDegBernoulliPoly (1 / 3 : ℝ) 2 2 := by
    simpa using seqAR_inv_succ_zero_right_real (1 / 3 : ℝ) 2 2
  have hbp_val : seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 = 5 / 3 := by
    rw [hbp_eq]
    exact hbench.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hep_eq : seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 0 =
      degEulerPoly (1 / 3 : ℝ) 2 2 := by
    simpa using seqAR_half_pow_zero_right_real (1 / 3 : ℝ) 2 2
  have hep_val : seqAR (1 / 3 : ℝ) 2 (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 0 = 3 / 2 := by
    have hm := map_degEulerPoly (algebraMap ℚ ℝ) (1 / 3 : ℚ) 2 2
    rw [hbench.2.2.2.2.2.2.2.2.1] at hm
    rw [hep_eq]
    simpa using hm.symm
  have hb_eq : seqB (1 / 3 : ℝ) (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 =
      fullyDegBernoulliPoly (1 / 3 : ℝ) 1 2 :=
    seqB_inv_succ_zero_right_real (1 / 3 : ℝ) 2
  have hb_val : seqB (1 / 3 : ℝ) (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) 2 0 = 0 := by
    rw [seqB_succ, seqB_succ, seqB_succ, seqB_zero, seqB_zero, seqB_zero]
    norm_num
  have ha_val : seqA (1 / 3 : ℝ) (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) 2 0 = 1 / 3 := by
    rw [seqA_succ, seqA_succ, seqA_succ, seqA_zero, seqA_zero, seqA_zero]
    norm_num
  exact ⟨ht, hexp, by simpa using hsum, hbp_val, hbp_eq, hep_val, hep_eq, hb_eq, hb_val, ha_val⟩

end Benchmark

end Papers.arxiv_2203_03855
