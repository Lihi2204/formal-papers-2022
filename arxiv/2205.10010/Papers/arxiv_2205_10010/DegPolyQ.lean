module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The Polynomials $q_n(\lambda)$ (Lemma 1 and Equations `(14)`--`(18)`)

Formalization of the polynomials $q_n(\lambda) \in \mathbb{Q}[\lambda]$, their product
characterization, exact degree $n - 1$, descending Pochhammer and binomial expressions, signed
Stirling number expansion `(17)`, and Lemma 1 from Section 2 of Taekyun Kim and Dae San Kim,
*Some identities on degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.degPolyQ`, `Papers.arxiv_2205_10010.degPolyQ_def`,
  `Papers.arxiv_2205_10010.one_add_X_mul_degPolyQ`,
  `Papers.arxiv_2205_10010.natDegree_degPolyQ`,
  `Papers.arxiv_2205_10010.degPolyQ_ne_zero`: the polynomials $q_n(\lambda) \in
  \mathbb{Q}[\lambda]$ of degree $n - 1$ ($n, r \ge 1$) satisfying
  $1 + \lambda q_n(\lambda) = \prod_{i=0}^{n-1} (1 - \lambda / (r + i))$.
- `Papers.arxiv_2205_10010.one_add_X_mul_degPolyQ_eq_descPochhammer`,
  `Papers.arxiv_2205_10010.one_add_mul_aeval_degPolyQ`,
  `Papers.arxiv_2205_10010.one_add_mul_aeval_degPolyQ_eq_choose`,
  `Papers.arxiv_2205_10010.aeval_degPolyQ_of_ne_zero`: Equations `(15)` and `(18)` and
  **Lemma 1** over any characteristic-$0$ field $F$ ($\lambda \ne 0$).
- `Papers.arxiv_2205_10010.degPolyQ_eq_sum_signedStirlingFirst`: Equation `(17)` expressing
  $q_n(\lambda)$ in terms of signed Stirling numbers of the first kind.

## Source correspondence

- `main.tex`, Section 2 (Equations `(14)`--`(18)` and Lemma 1).

## Formalization Notes

- Lemma 1 assumes $r, n \ge 1$ under the source convention $\mathbb{N} = \{1, 2, \dots\}$ and
  $\lambda \ne 0$ for the divided expression; both `r ≥ 1` and `lam ≠ 0` are stated explicitly in
  `natDegree_degPolyQ` and `aeval_degPolyQ_of_ne_zero`, while cleared forms hold for all
  $\lambda$ in any commutative $\mathbb{Q}$-algebra.
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset Polynomial

section DegPolyQ

/-- The polynomial $q_n(\lambda) \in \mathbb{Q}[\lambda]$ attached to $r \in \mathbb{N}$
(Equations `(14)`--`(18)` and Lemma 1 of `arXiv:2205.10010`), satisfying
$1 + \lambda q_n(\lambda) = \prod_{i=0}^{n-1} \left(1 - \frac{\lambda}{r + i}\right)$ for $r \ge 1$.
For $n \ge 1$ and $r \ge 1$, $\deg q_n(\lambda) = n - 1$. -/
noncomputable def degPolyQ (r : ℕ) : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 =>
      degPolyQ r n * (1 - Polynomial.C (1 / ((r + n : ℕ) : ℚ)) * Polynomial.X) -
        Polynomial.C (1 / ((r + n : ℕ) : ℚ))

/-- Unfolding identity for `degPolyQ`. -/
theorem degPolyQ_def (r n : ℕ) :
    degPolyQ r n =
      match n with
      | 0 => 0
      | k + 1 =>
          degPolyQ r k * (1 - Polynomial.C (1 / ((r + k : ℕ) : ℚ)) * Polynomial.X) -
            Polynomial.C (1 / ((r + k : ℕ) : ℚ)) := by
  cases n <;> rfl

theorem degPolyQ_zero (r : ℕ) : degPolyQ r 0 = 0 := rfl

theorem degPolyQ_succ (r n : ℕ) :
    degPolyQ r (n + 1) =
      degPolyQ r n * (1 - Polynomial.C (1 / ((r + n : ℕ) : ℚ)) * Polynomial.X) -
        Polynomial.C (1 / ((r + n : ℕ) : ℚ)) := rfl

@[simp, grind =]
theorem degPolyQ_one (r : ℕ) : degPolyQ r 1 = -Polynomial.C (1 / (r : ℚ)) := by
  simp [degPolyQ_succ, degPolyQ_zero]

/-- Defining product identity $1 + \lambda q_n(\lambda) =
\prod_{i=0}^{n-1} \left(1 - \frac{\lambda}{r + i}\right)$ in $\mathbb{Q}[\lambda]$
(Equation `(14)` of `arXiv:2205.10010`). -/
theorem one_add_X_mul_degPolyQ (r n : ℕ) :
    1 + Polynomial.X * degPolyQ r n =
      ∏ i ∈ Finset.range n, (1 - Polynomial.C (1 / ((r + i : ℕ) : ℚ)) * Polynomial.X) := by
  induction n with
  | zero => simp [degPolyQ_zero]
  | succ n ih =>
    rw [degPolyQ_succ, Finset.prod_range_succ, ← ih]
    ring

private lemma degPolyQ_natDegree_and_leadingCoeff {r : ℕ} (hr : 1 ≤ r) :
    ∀ n : ℕ, 1 ≤ n →
      (degPolyQ r n).natDegree = n - 1 ∧
        (degPolyQ r n).leadingCoeff =
          (-1 : ℚ) ^ n / ∏ i ∈ Finset.range n, ((r + i : ℕ) : ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    simp only [zero_add, Nat.sub_self, degPolyQ_one, pow_one, Finset.prod_range_one, add_zero,
      one_div]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    rw [← map_neg, Polynomial.natDegree_C, Polynomial.leadingCoeff_C]
    exact ⟨rfl, by ring⟩
  | succ m ih =>
    rcases ih with ⟨hdeg, hlead⟩
    have hprod_ne : ∏ i ∈ Finset.range (m + 1), ((r + i : ℕ) : ℚ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      positivity
    have hq_ne : degPolyQ r (m + 1) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlead
      have hnum : (-1 : ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact hnum (by rw [eq_comm, div_eq_zero_iff] at hlead; exact hlead.resolve_right hprod_ne)
    have hne : -(1 / ((r + (m + 1) : ℕ) : ℚ)) ≠ 0 := by
      simp only [ne_eq, neg_eq_zero, one_div, inv_eq_zero]; positivity
    have hlin_eq : (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X : ℚ[X]) =
        Polynomial.C (-(1 / ((r + (m + 1) : ℕ) : ℚ))) * Polynomial.X + Polynomial.C 1 := by
      simp; ring
    have hlin_deg :
        (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X).natDegree = 1 := by
      rw [hlin_eq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hne]
    have hlin_lead :
        (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X).leadingCoeff =
          -(1 / ((r + (m + 1) : ℕ) : ℚ)) := by
      have hlt : (Polynomial.C (1 : ℚ)).degree <
          (Polynomial.C (-(1 / ((r + (m + 1) : ℕ) : ℚ))) * Polynomial.X).degree := by
        rw [Polynomial.degree_C one_ne_zero, Polynomial.degree_C_mul_X hne]
        norm_num
      rw [hlin_eq, Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_C_mul_X]
    have hlin_ne :
        (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X : ℚ[X]) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlin_lead
      exact hne hlin_lead.symm
    have hmul_deg :
        (degPolyQ r (m + 1) *
            (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X)).natDegree =
          m + 1 := by
      rw [Polynomial.natDegree_mul hq_ne hlin_ne, hdeg, hlin_deg]
      omega
    have hmul_ne :
        degPolyQ r (m + 1) *
            (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X) ≠ 0 :=
      mul_ne_zero hq_ne hlin_ne
    have hconst_deg :
        (Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ))).natDegree <
          (degPolyQ r (m + 1) *
            (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X)).natDegree := by
      rw [Polynomial.natDegree_C, hmul_deg]; exact Nat.zero_lt_succ m
    have hconst_deg_d :
        (Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ))).degree <
          (degPolyQ r (m + 1) *
            (1 - Polynomial.C (1 / ((r + (m + 1) : ℕ) : ℚ)) * Polynomial.X)).degree := by
      have hpos_c : (1 / ((r + (m + 1) : ℕ) : ℚ)) ≠ 0 := by
        exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [Polynomial.degree_C hpos_c, Polynomial.degree_eq_natDegree hmul_ne, hmul_deg]
      exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ m)
    rw [degPolyQ_succ]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hconst_deg, hmul_deg]
      omega
    · rw [Polynomial.leadingCoeff_sub_of_degree_lt hconst_deg_d,
        Polynomial.leadingCoeff_mul, hlead, hlin_lead]
      have hprod_eq :
          (∏ i ∈ Finset.range (m + 1), ((r + i : ℕ) : ℚ)) * ((r + (m + 1) : ℕ) : ℚ) =
            ∏ i ∈ Finset.range (m + 2), ((r + i : ℕ) : ℚ) := by
        conv_rhs => rw [Finset.prod_range_succ]
      rw [← neg_div, div_mul_div_comm, hprod_eq]
      have hpow : (-1 : ℚ) ^ (m + 1 + 1) = (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) := by
        rw [pow_succ]
      rw [← hpow]

/-- Degree formula $\deg q_n(\lambda) = n - 1$ for $r, n \ge 1$
(Lemma 1 of `arXiv:2205.10010`). -/
theorem natDegree_degPolyQ {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (degPolyQ r n).natDegree = n - 1 :=
  (degPolyQ_natDegree_and_leadingCoeff hr n hn).1

/-- Nonvanishing of `degPolyQ r n` for $r, n \ge 1$. -/
theorem degPolyQ_ne_zero {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) : degPolyQ r n ≠ 0 := by
  intro h0
  have hlead := (degPolyQ_natDegree_and_leadingCoeff hr n hn).2
  rw [h0, Polynomial.leadingCoeff_zero] at hlead
  have hprod_ne : ∏ i ∈ Finset.range n, ((r + i : ℕ) : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hnum : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_comm, div_eq_zero_iff] at hlead
  exact hnum (hlead.resolve_right hprod_ne)

private lemma prod_one_sub_div_eq_choose_mul_descPochhammer (r n : ℕ) (hr : 1 ≤ r) :
    (∏ i ∈ Finset.range n, (1 - Polynomial.C (1 / ((r + i : ℕ) : ℚ)) * Polynomial.X)) =
      Polynomial.C ((-1 : ℚ) ^ n / (((r + n - 1).choose n * n.factorial : ℕ) : ℚ)) *
        (descPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (r : ℚ)) := by
  have hprod_fact :
      (∏ i ∈ Finset.range n, ((r + i : ℕ) : ℚ)) =
        (((r + n - 1).choose n * n.factorial : ℕ) : ℚ) := by
    have hnat : (∏ i ∈ Finset.range n, (r + i)) = (r + n - 1).choose n * n.factorial := by
      have h1 : (r - 1).factorial * ∏ i ∈ Finset.range n, (r + i) = (r + n - 1).factorial := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih,
            show r + (n + 1) - 1 = (r + n - 1) + 1 by omega,
            Nat.factorial_succ, show r + n - 1 + 1 = r + n by omega, mul_comm]
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ r + n - 1)
      rw [show r + n - 1 - n = r - 1 by omega] at h2
      have hpos : 0 < (r - 1).factorial := Nat.factorial_pos _
      nlinarith
    exact_mod_cast hnat
  have hdesc_comp :
      (descPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (r : ℚ)) =
        ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((r + i : ℕ) : ℚ)) := by
    clear hprod_fact
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.mul_comp, ih, Finset.prod_range_succ]
      simp [Polynomial.sub_comp, Polynomial.X_comp, sub_sub]
  have hmain : ∀ m : ℕ,
      (∏ i ∈ Finset.range m, (1 - Polynomial.C (1 / ((r + i : ℕ) : ℚ)) * Polynomial.X)) =
        Polynomial.C ((-1 : ℚ) ^ m / ∏ i ∈ Finset.range m, ((r + i : ℕ) : ℚ)) *
          ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C ((r + i : ℕ) : ℚ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
      have hrn : ((r + m : ℕ) : ℚ) ≠ 0 := by positivity
      have hprod_ne : ∏ i ∈ Finset.range m, ((r + i : ℕ) : ℚ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      have hC : Polynomial.C ((-1 : ℚ) ^ m * (-1 : ℚ) /
          ((∏ i ∈ Finset.range m, ((r + i : ℕ) : ℚ)) * ((r + m : ℕ) : ℚ))) =
          Polynomial.C ((-1 : ℚ) ^ m / ∏ i ∈ Finset.range m, ((r + i : ℕ) : ℚ)) *
            Polynomial.C (-(1 / ((r + m : ℕ) : ℚ))) := by
        rw [← map_mul]; congr 1; field_simp
      rw [hC]
      have hlin : (1 - Polynomial.C (1 / ((r + m : ℕ) : ℚ)) * Polynomial.X : ℚ[X]) =
          Polynomial.C (-(1 / ((r + m : ℕ) : ℚ))) *
            (Polynomial.X - Polynomial.C ((r + m : ℕ) : ℚ)) := by
        rw [mul_sub, ← map_mul]
        have h1 : -(1 / ((r + m : ℕ) : ℚ)) * ((r + m : ℕ) : ℚ) = -1 := by field_simp
        rw [h1]; simp; ring
      conv_lhs => rw [hlin]
      ring
  rw [hdesc_comp, ← hprod_fact]
  exact hmain n

/-- Polynomial identity (Equation `(15)` / `(18)` of `arXiv:2205.10010`):
$1 + X\, q_n(X) = \frac{(-1)^n}{\binom{r + n - 1}{n}\, n!} (X - r)^{\underline{n}}$ in
$\mathbb{Q}[X]$ for all $r \ge 1$ and $n \in \mathbb{N}$. -/
theorem one_add_X_mul_degPolyQ_eq_descPochhammer {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    1 + Polynomial.X * degPolyQ r n =
      Polynomial.C ((-1 : ℚ) ^ n / (((r + n - 1).choose n * n.factorial : ℕ) : ℚ)) *
        (descPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (r : ℚ)) :=
  (one_add_X_mul_degPolyQ r n).trans (prod_one_sub_div_eq_choose_mul_descPochhammer r n hr)

/-- Specialization of `1 + X * degPolyQ r n` in any commutative $\mathbb{Q}$-algebra $A$:
$1 + \lambda\, q_n(\lambda) = \frac{(-1)^n}{\binom{r + n - 1}{n}\, n!}
(\lambda - r)^{\underline{n}}$ (Equation `(15)` of `arXiv:2205.10010`). -/
theorem one_add_mul_aeval_degPolyQ {A : Type*} [CommRing A] [Algebra ℚ A]
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (lam : A) :
    1 + lam * Polynomial.aeval lam (degPolyQ r n) =
      algebraMap ℚ A ((-1 : ℚ) ^ n / (((r + n - 1).choose n * n.factorial : ℕ) : ℚ)) *
        (descPochhammer A n).eval (lam - (r : A)) := by
  have h := congrArg (Polynomial.aeval lam) (one_add_X_mul_degPolyQ_eq_descPochhammer hr n)
  simp only [map_add, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_comp, map_sub, map_natCast] at h
  have hdesc : Polynomial.aeval (lam - (r : A)) (descPochhammer ℚ n) =
      (descPochhammer A n).eval (lam - (r : A)) := by
    clear h
    induction n with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, map_mul, Polynomial.eval_mul, ih,
        map_sub, Polynomial.aeval_X, Polynomial.aeval_natCast, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast]
  rwa [hdesc] at h

/-- Binomial form of `one_add_mul_aeval_degPolyQ` in any binomial ring with `Algebra ℚ A`
(Equations `(15)` and `(18)` of `arXiv:2205.10010`):
$1 + \lambda\, q_n(\lambda) = \frac{(-1)^n}{\binom{r + n - 1}{n}} \binom{\lambda - r}{n}$. -/
theorem one_add_mul_aeval_degPolyQ_eq_choose {A : Type*} [CommRing A] [Algebra ℚ A]
    [BinomialRing A] {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (lam : A) :
    1 + lam * Polynomial.aeval lam (degPolyQ r n) =
      algebraMap ℚ A ((-1 : ℚ) ^ n / ((r + n - 1).choose n : ℚ)) *
        Ring.choose (lam - (r : A)) n := by
  have h := one_add_mul_aeval_degPolyQ hr n lam
  have hdesc : (descPochhammer A n).eval (lam - (r : A)) =
      (n.factorial : A) * Ring.choose (lam - (r : A)) n := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    clear h
    induction n with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
      simp
  rw [h, hdesc, ← mul_assoc]
  congr 1
  rw [← map_natCast (algebraMap ℚ A) n.factorial, ← map_mul]
  congr 1
  have hch : ((r + n - 1).choose n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ r + n - 1)).ne'
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp

/-- Explicit formula for $q_n(\lambda)$ at nonzero $\lambda$ (Lemma 1 of `arXiv:2205.10010`):
$q_n(\lambda) = \frac{1}{\lambda}\left\{\frac{(-1)^n}{\binom{r+n-1}{n}}
\binom{\lambda-r}{n} - 1\right\}$ over any characteristic-$0$ field $F$. -/
theorem aeval_degPolyQ_of_ne_zero {F : Type*} [Field F] [CharZero F]
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {lam : F} (hlam : lam ≠ 0) :
    Polynomial.aeval lam (degPolyQ r n) =
      lam⁻¹ * (((-1 : F) ^ n / ((r + n - 1).choose n : F)) *
        Ring.choose (lam - (r : F)) n - 1) := by
  have h := one_add_mul_aeval_degPolyQ_eq_choose hr n lam
  have h' : lam * Polynomial.aeval lam (degPolyQ r n) =
      algebraMap ℚ F ((-1 : ℚ) ^ n / ((r + n - 1).choose n : ℚ)) *
        Ring.choose (lam - (r : F)) n - 1 := by
    rw [← h]; ring
  rw [eq_inv_mul_iff_mul_eq₀ hlam,
    show ((-1 : F) ^ n / ((r + n - 1).choose n : F)) =
        algebraMap ℚ F ((-1 : ℚ) ^ n / ((r + n - 1).choose n : ℚ)) by
      simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]]
  exact h'

private lemma eval_descPochhammer_neg_natCast {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (descPochhammer ℚ n).eval (-(r : ℚ)) =
      (-1 : ℚ) ^ n * (((r + n - 1).choose n * n.factorial : ℕ) : ℚ) := by
  have h := congrArg (Polynomial.eval (0 : ℚ)) (one_add_X_mul_degPolyQ_eq_descPochhammer hr n)
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, add_zero, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    zero_sub] at h
  have hch : (((r + n - 1).choose n * n.factorial : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < (r + n - 1).choose n * n.factorial :=
      mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos n)
    exact_mod_cast hpos.ne'
  have h' : (((r + n - 1).choose n * n.factorial : ℕ) : ℚ) =
      (-1 : ℚ) ^ n * (descPochhammer ℚ n).eval (-(r : ℚ)) := by
    have h'' := congrArg ((((r + n - 1).choose n * n.factorial : ℕ) : ℚ) * ·) h
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hch] at h''
    exact h''
  have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  calc
    (descPochhammer ℚ n).eval (-(r : ℚ))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * (descPochhammer ℚ n).eval (-(r : ℚ)) := by
            rw [hpow, one_mul]
    _ = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * (descPochhammer ℚ n).eval (-(r : ℚ))) := by ring
    _ = (-1 : ℚ) ^ n * (((r + n - 1).choose n * n.factorial : ℕ) : ℚ) := by rw [← h']

private lemma comp_descPochhammer_sub_natCast (r n : ℕ) :
    (descPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (r : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), Polynomial.X ^ k *
        Polynomial.C (∑ l ∈ Finset.Icc k n,
          (l.choose k : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
            (-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k)) := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst ℚ n, Polynomial.sum_comp]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    sub_eq_add_neg, add_pow, Finset.mul_sum]
  have hswap :
      (∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1),
          Polynomial.C (Nat.signedStirlingFirst n l : ℚ) *
            (Polynomial.X ^ k * (-Polynomial.C (r : ℚ)) ^ (l - k) *
              ((l.choose k : ℕ) : ℚ[X]))) =
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          if k ≤ l then Polynomial.C (Nat.signedStirlingFirst n l : ℚ) *
            (Polynomial.X ^ k * (-Polynomial.C (r : ℚ)) ^ (l - k) *
              ((l.choose k : ℕ) : ℚ[X])) else 0 := by
    have hpad :
        (∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1),
            Polynomial.C (Nat.signedStirlingFirst n l : ℚ) *
              (Polynomial.X ^ k * (-Polynomial.C (r : ℚ)) ^ (l - k) *
                ((l.choose k : ℕ) : ℚ[X]))) =
          ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            if k ≤ l then Polynomial.C (Nat.signedStirlingFirst n l : ℚ) *
              (Polynomial.X ^ k * (-Polynomial.C (r : ℚ)) ^ (l - k) *
                ((l.choose k : ℕ) : ℚ[X])) else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun k _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hpad, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt :
      (∑ l ∈ Finset.range (n + 1),
          if k ≤ l then Polynomial.C (Nat.signedStirlingFirst n l : ℚ) *
            (Polynomial.X ^ k * (-Polynomial.C (r : ℚ)) ^ (l - k) *
              ((l.choose k : ℕ) : ℚ[X])) else 0) =
        ∑ l ∈ Finset.Icc k n,
          Polynomial.C (Nat.signedStirlingFirst n l : ℚ) *
            (Polynomial.X ^ k * (-Polynomial.C (r : ℚ)) ^ (l - k) *
              ((l.choose k : ℕ) : ℚ[X])) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun l _ ↦ rfl
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Polynomial.C_eq_natCast, neg_eq_neg_one_mul (Polynomial.C (r : ℚ)), mul_pow,
    ← map_pow (Polynomial.C : ℚ →+* ℚ[X]) (r : ℚ)]
  have hpow_neg : (-1 : ℚ[X]) ^ (l - k) = Polynomial.C ((-1 : ℚ) ^ (l - k)) := by
    simp only [map_pow, map_neg, map_one]
  rw [hpow_neg, ← map_mul (Polynomial.C : ℚ →+* ℚ[X]) ((-1 : ℚ) ^ (l - k))]
  calc
    Polynomial.C (n.signedStirlingFirst l : ℚ) *
        (Polynomial.X ^ k *
          Polynomial.C ((-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k)) *
          Polynomial.C (l.choose k : ℚ))
        = Polynomial.X ^ k *
            (Polynomial.C (n.signedStirlingFirst l : ℚ) *
              (Polynomial.C ((-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k)) *
                Polynomial.C (l.choose k : ℚ))) := by ring
    _ = Polynomial.X ^ k *
          Polynomial.C ((n.signedStirlingFirst l : ℚ) *
            ((-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k) * (l.choose k : ℚ))) := by
          simp only [← map_mul]
    _ = _ := by congr 2; ring

private lemma sum_range_shift_degPolyQ (r n : ℕ) :
    (∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) *
        Polynomial.C (∑ l ∈ Finset.Icc (k + 1) n,
          (l.choose (k + 1) : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
            (-1 : ℚ) ^ (l - (k + 1)) * (r : ℚ) ^ (l - (k + 1)))) =
      Polynomial.X * ∑ k ∈ Finset.Icc 1 n, Polynomial.X ^ (k - 1) *
        Polynomial.C (∑ l ∈ Finset.Icc k n,
          (l.choose k : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
            (-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k)) := by
  rw [Finset.mul_sum]
  induction n with
  | zero => simp
  | succ m _ =>
    have h_eq : ∀ s : ℕ,
        (∑ k ∈ Finset.range s, Polynomial.X ^ (k + 1) *
            Polynomial.C (∑ l ∈ Finset.Icc (k + 1) (m + 1),
              (l.choose (k + 1) : ℚ) * (Nat.signedStirlingFirst (m + 1) l : ℚ) *
                (-1 : ℚ) ^ (l - (k + 1)) * (r : ℚ) ^ (l - (k + 1)))) =
          ∑ k ∈ Finset.Icc 1 s, Polynomial.X * (Polynomial.X ^ (k - 1) *
            Polynomial.C (∑ l ∈ Finset.Icc k (m + 1),
              (l.choose k : ℚ) * (Nat.signedStirlingFirst (m + 1) l : ℚ) *
                (-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k))) := fun s ↦ by
      induction s with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos t), iht]
        congr 1
        rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ']
    exact h_eq (m + 1)

/-- Stirling number of the first kind expansion of $q_n(\lambda)$
(Equation `(17)` of `arXiv:2205.10010`): for $r \ge 1$ and $n \in \mathbb{N}$,
$q_n(\lambda) = \frac{1}{(-r)_n} \sum_{k=1}^n \lambda^{k-1} \sum_{l=k}^n
\binom{l}{k} S_1(n, l) (-1)^{l-k} r^{l-k}$. -/
theorem degPolyQ_eq_sum_signedStirlingFirst {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    degPolyQ r n =
      Polynomial.C (1 / (descPochhammer ℚ n).eval (-(r : ℚ))) *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.X ^ (k - 1) *
            Polynomial.C (∑ l ∈ Finset.Icc k n,
              (l.choose k : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
                (-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k)) := by
  have hden := eval_descPochhammer_neg_natCast hr n
  have hden_ne : (descPochhammer ℚ n).eval (-(r : ℚ)) ≠ 0 := by
    rw [hden]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    have hpos : 0 < (r + n - 1).choose n * n.factorial :=
      mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos n)
    exact_mod_cast hpos.ne'
  have hstirl := comp_descPochhammer_sub_natCast r n
  have h1 :
      1 + Polynomial.X * degPolyQ r n =
        Polynomial.C (1 / (descPochhammer ℚ n).eval (-(r : ℚ))) *
          ((descPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (r : ℚ))) := by
    rw [one_add_X_mul_degPolyQ_eq_descPochhammer hr n, hden]
    congr 1; congr 1
    have hch : (((r + n - 1).choose n * n.factorial : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < (r + n - 1).choose n * n.factorial :=
        mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos n)
      exact_mod_cast hpos.ne'
    field_simp
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [hstirl, Finset.sum_range_succ' _ n] at h1
  have h0_sum : (∑ l ∈ Finset.Icc 0 n,
      (l.choose 0 : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
        (-1 : ℚ) ^ (l - 0) * (r : ℚ) ^ (l - 0)) =
      (descPochhammer ℚ n).eval (-(r : ℚ)) := by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hstirl
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub] at hev
    rw [hev, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, zero_add]
  have h0_eval :
      Polynomial.C (1 / (descPochhammer ℚ n).eval (-(r : ℚ))) *
          (Polynomial.X ^ 0 *
            Polynomial.C (∑ l ∈ Finset.Icc 0 n,
              (l.choose 0 : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
                (-1 : ℚ) ^ (l - 0) * (r : ℚ) ^ (l - 0))) = 1 := by
    rw [h0_sum, pow_zero, one_mul, ← map_mul, one_div_mul_cancel hden_ne, map_one]
  rw [mul_add, h0_eval, add_comm, sum_range_shift_degPolyQ] at h1
  have h2 : Polynomial.X * degPolyQ r n =
      Polynomial.X * (Polynomial.C (1 / (descPochhammer ℚ n).eval (-(r : ℚ))) *
        ∑ k ∈ Finset.Icc 1 n, Polynomial.X ^ (k - 1) *
          Polynomial.C (∑ l ∈ Finset.Icc k n,
            (l.choose k : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
              (-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k))) := by
    have h1' : 1 + Polynomial.X * degPolyQ r n =
        1 + Polynomial.X * (Polynomial.C (1 / (descPochhammer ℚ n).eval (-(r : ℚ))) *
          ∑ k ∈ Finset.Icc 1 n, Polynomial.X ^ (k - 1) *
            Polynomial.C (∑ l ∈ Finset.Icc k n,
              (l.choose k : ℚ) * (Nat.signedStirlingFirst n l : ℚ) *
                (-1 : ℚ) ^ (l - k) * (r : ℚ) ^ (l - k))) := by
      calc
        1 + Polynomial.X * degPolyQ r n = Polynomial.X * degPolyQ r n + 1 := add_comm _ _
        _ = _ := by rw [h1]; ring
    exact add_left_cancel h1'
  exact mul_left_cancel₀ Polynomial.X_ne_zero h2

end DegPolyQ

end Papers.arxiv_2205_10010
