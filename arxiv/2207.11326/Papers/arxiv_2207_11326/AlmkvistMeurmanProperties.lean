module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On the Almkvist-Meurman
   theorem for Bernoulli polynomials", arXiv:2207.11326, https://arxiv.org/abs/2207.11326.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11326.AlmkvistMeurman
public import Papers.arxiv_2207_11326.AlmkvistMeurmanPositivity
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

/-!
# Algebraic, Divisibility, and Sign Properties of the Almkvist--Meurman Polynomials

This module formalizes the remaining properties of the Almkvist--Meurman numbers and polynomials
$M_n(h, k)$ from Section 1 of `main.tex` (lines 180–325):
* Proposition 2: power-sum identity $M_n(h, 1) = n \sum_{r=0}^{h-1} r^{n-1}$ for $h \in \mathbb{N}$,
  degree-$n$ homogeneity as a bivariate polynomial `almkvistMeurmanPoly n : MvPolynomial (Fin 2) ℚ`,
  reflection $M_n(k - h, k) = (-1)^n M_n(h, k)$ ($n \neq 1$, Eq. `(6)` ), and shift
  $M_n(h + k, k) = M_n(h, k) + n k h^{n-1}$ (Eq. `(7)` );
* explicit closed forms for $M_0, \dots, M_6$ (lines 218–224) and boundary evaluation
  $M_n(h, 0) = h^n$ ($n > 0$);
* Proposition 3: polynomial divisibility of $M_n(h, k)$ in $\mathbb{Q}[h, k]$ by $h$, $k - h$,
  $k - 2h$ (odd $n > 1$), and $h^2 (k - h)^2$ (even $n > 2$), as well as $h k \mid M_n(h, k) - h^n$
  ($n \ge 1$);
* specialization $A_n(k) = M_n(1, k)$, generating identity $\sum_{n=0}^\infty A_n(k) x^n/n! \cdot
  \sum_{r=0}^{k-1} e^{rx} = kx$ (Eq. `(8)` ), identification $A_n(2) = G_n$ and
  $\sum_{n=0}^\infty A_n(2) x^n/n! = 2x/(e^x + 1)$ with Genocchi numbers, and odd vanishing
  $A_n(2) = 0$ ($n > 1$ odd);
* Theorem 6: positivity and nonnegativity of $(-1)^{\lceil n/2 \rceil} M_n(h, k)$
  stated directly on `almkvistMeurman n h k`, plus compiling counterexamples for the typographical
  slips in `main.tex` (line 97 exponent order, line 224 $M_6$ factored sign, and lines 306/322
  missing $n > 0$ guard on even $n$).

## Main declarations

- `almkvistMeurmanPoly`, `eval_almkvistMeurmanPoly`, `almkvistMeurmanPoly_isHomogeneous`,
  `almkvistMeurman_smul`: bivariate polynomial carrier and homogeneity (Proposition 2(b))
- `almkvistMeurman_natCast_one`, `almkvistMeurman_sub_left`, `almkvistMeurman_add_left`:
  power-sum, reflection, and translation identities (Proposition 2(a), (c), Eqs. `(6)`–`(7)`)
- `almkvistMeurman_two`, `almkvistMeurman_three`, `almkvistMeurman_four`, `almkvistMeurman_five`,
  `almkvistMeurman_five_factored`, `almkvistMeurman_six`, `almkvistMeurman_six_factored`,
  `almkvistMeurman_zero_right`: explicit low-degree polynomials $M_2, \dots, M_6$ and $k = 0$
  evaluation
- `X_zero_dvd_almkvistMeurmanPoly`, `X_zero_mul_X_one_dvd_almkvistMeurmanPoly_sub`,
  `X_one_sub_X_zero_dvd_almkvistMeurmanPoly`, `X_one_sub_two_mul_X_zero_dvd_almkvistMeurmanPoly`,
  `sq_mul_sub_sq_dvd_almkvistMeurmanPoly`: bivariate polynomial divisibility (Proposition 3)
- `almkvistMeurmanSeries_one_mul_expGeomPos`, `almkvistMeurman_one_two_eq_genocchiNumber`,
  `almkvistMeurmanSeries_one_two_eq_genocchi`, `almkvistMeurman_one_two_eq_zero_of_odd`:
  specializations for $A_n(k) = M_n(1, k)$, Eq. `(8)`, and Genocchi numbers
- `almkvistMeurman_odd_pos`, `almkvistMeurman_even_pos`, `almkvistMeurman_four_dvd_nonneg`,
  `almkvistMeurman_one_pos_of_one_lt`, `almkvistMeurman_one_pos_of_even`: sign theorems for
  $M_n(h, k)$ and $A_n(k)$ (Theorem 6)
- `erratum_line97_exponent_swap`, `erratum_line224_six_factored_sign`,
  `erratum_line306_322_zero_index`: counterexamples for source typographical slips

## Source correspondence

- `main.tex`, Section 1, Proposition 2 and Eqs. `(6)`–`(7)`
  (, , lines 180–214): `almkvistMeurman_natCast_one`,
  `almkvistMeurmanPoly`, `almkvistMeurmanPoly_isHomogeneous`, `almkvistMeurman_smul`,
  `almkvistMeurman_sub_left`, `almkvistMeurman_add_left`
- `main.tex`, Section 1 (lines 216–247) and Proposition 3
  (lines 228–237): `almkvistMeurman_two`, `almkvistMeurman_three`, `almkvistMeurman_four`,
  `almkvistMeurman_five`, `almkvistMeurman_five_factored`, `almkvistMeurman_six`,
  `almkvistMeurman_six_factored`, `almkvistMeurman_zero_right`,
  `X_zero_dvd_almkvistMeurmanPoly` .. `sq_mul_sub_sq_dvd_almkvistMeurmanPoly`
- `main.tex`, Section 1, Eq. `(8)` (, lines 250–276)
  and Theorem 6 (, lines 316–325): `almkvistMeurmanSeries_one_mul_expGeomPos`,
  `almkvistMeurman_one_two_eq_genocchiNumber`, `almkvistMeurmanSeries_one_two_eq_genocchi`,
  `almkvistMeurman_one_two_eq_zero_of_odd`, `almkvistMeurman_odd_pos`,
  `almkvistMeurman_even_pos`, `almkvistMeurman_four_dvd_nonneg`,
  `almkvistMeurman_one_pos_of_one_lt`, `almkvistMeurman_one_pos_of_even`

## Formalization Notes

1. In `main.tex` line 97 (`\eqref{e-Mdef}`), the polynomial sum
   is printed with swapped exponents $\sum_{i=0}^{n-1}\binom{n}{i} B_i h^i k^{n-i}$ instead of
   $\sum_{i=0}^{n-1}\binom{n}{i} B_i h^{n-i} k^i$ (`erratum_line97_exponent_swap`).
2. In `main.tex` line 224, the factored form of $M_6(h, k)$ is
   printed as $\frac{1}{2} h^2 (k - h)^2 (k^2 + 2hk - 2h^2)$ without the leading minus sign; the
   true identity is $M_6(h, k) = -\frac{1}{2} h^2 (k - h)^2 (k^2 + 2hk - 2h^2)$
   (`almkvistMeurman_six_factored`, `erratum_line224_six_factored_sign`).
3. In `main.tex` line 306 (Lemma 5,  part (b)) and
   line 322 (Theorem 6,  part (b)), the positivity condition $n > 0$ on even $n$ is
   omitted; for $n = 0$, $\tilde{B}_0(u) = 0$ and $M_0(h, k) = 0$
   (`erratum_line306_322_zero_index`).
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

open Finset
open scoped Polynomial

/-! ### Bivariate polynomial carrier and Proposition 2 -/

/-- The $n$-th Almkvist--Meurman polynomial $M_n(X_0, X_1) \in \mathbb{Q}[X_0, X_1]$ as a formal
bivariate polynomial in $h = X_0$ and $k = X_1$. -/
noncomputable def almkvistMeurmanPoly (n : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range n,
    MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
      MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i

/-- Definitional expansion of `almkvistMeurmanPoly`. -/
theorem almkvistMeurmanPoly_def (n : ℕ) :
    almkvistMeurmanPoly n =
      ∑ i ∈ Finset.range n,
        MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
          MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i :=
  rfl

/-- Evaluating `almkvistMeurmanPoly n` at $(h, k) \in \mathbb{Q}^2$ yields
`almkvistMeurman n h k`. -/
@[simp]
theorem eval_almkvistMeurmanPoly (n : ℕ) (h k : ℚ) :
    MvPolynomial.eval ![h, k] (almkvistMeurmanPoly n) = almkvistMeurman n h k := by
  simp [almkvistMeurmanPoly, almkvistMeurman_def]

/-- Proposition 2(b): as a polynomial in $h$ and $k$, $M_n(h, k)$ is homogeneous of degree $n$. -/
theorem almkvistMeurmanPoly_isHomogeneous (n : ℕ) :
    MvPolynomial.IsHomogeneous (almkvistMeurmanPoly n) n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
  have hdeg : (n - i) + i = n := Nat.sub_add_cancel hin
  conv_rhs => rw [← hdeg]
  have h1 : MvPolynomial.IsHomogeneous
      ((MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) : MvPolynomial (Fin 2) ℚ) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (n - i)) (0 + (n - i)) :=
    MvPolynomial.IsHomogeneous.mul
      (MvPolynomial.isHomogeneous_C (Fin 2) ((n.choose i : ℚ) * bernoulli i))
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (n - i))
  rw [zero_add] at h1
  exact MvPolynomial.IsHomogeneous.mul h1 (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) i)

/-- Scaling homogeneity: $M_n(c h, c k) = c^n M_n(h, k)$ for all $c, h, k \in \mathbb{Q}$. -/
theorem almkvistMeurman_smul (n : ℕ) (c h k : ℚ) :
    almkvistMeurman n (c * h) (c * k) = c ^ n * almkvistMeurman n h k := by
  simp only [almkvistMeurman_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
  have hpow : c ^ n = c ^ (n - i) * c ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  rw [mul_pow, mul_pow, hpow]
  ring

/-- Proposition 2(a): for every $h \in \mathbb{N}$ (in particular $h > 0$),
$M_n(h, 1) = n \sum_{r=0}^{h-1} r^{n-1}$. -/
theorem almkvistMeurman_natCast_one (n h : ℕ) :
    almkvistMeurman n (h : ℚ) 1 = (n : ℚ) * ∑ r ∈ Finset.range h, (r : ℚ) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [almkvistMeurman_eq_mul_bernoulli_sub (m + 1) one_ne_zero, one_pow, one_mul, div_one,
      Nat.add_sub_cancel]
    have hsum := Polynomial.sum_range_pow_eq_bernoulli_sub h m
    push_cast at hsum ⊢
    linarith

/-- Proposition 2(c), Eq. `(6)`, reflection identity: for every $n \neq 1$,
$M_n(k - h, k) = (-1)^n M_n(h, k)$. -/
theorem almkvistMeurman_sub_left {n : ℕ} (hn : n ≠ 1) (h k : ℚ) :
    almkvistMeurman n (k - h) k = (-1 : ℚ) ^ n * almkvistMeurman n h k := by
  by_cases hk : k = 0
  · subst hk
    simp only [zero_sub, almkvistMeurman_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.sub_zero, pow_zero, mul_one]
      rw [← neg_one_mul, mul_pow]
      ring
    · simp [zero_pow hi0]
  · rw [almkvistMeurman_eq_mul_bernoulli_sub n hk, almkvistMeurman_eq_mul_bernoulli_sub n hk]
    have hdiv : (k - h) / k = 1 - h / k := by
      rw [sub_div, div_self hk]
    rw [hdiv, Polynomial.bernoulli_eval_one_sub]
    have hodd_zero : (-1 : ℚ) ^ n * bernoulli n = bernoulli n := by
      rcases Nat.even_or_odd n with heven | hodd
      · rw [heven.neg_one_pow, one_mul]
      · rcases hodd with ⟨m, rfl⟩
        rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega : 1 < 2 * m + 1), mul_zero]
    have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n)]
    calc k ^ n * ((-1 : ℚ) ^ n * (Polynomial.bernoulli n).eval (h / k) - bernoulli n)
        = (-1 : ℚ) ^ n * (k ^ n * (Polynomial.bernoulli n).eval (h / k)) -
            1 * (k ^ n * bernoulli n) := by ring
      _ = (-1 : ℚ) ^ n * (k ^ n * (Polynomial.bernoulli n).eval (h / k)) -
            ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * (k ^ n * bernoulli n) := by rw [hsq]
      _ = (-1 : ℚ) ^ n * (k ^ n * ((Polynomial.bernoulli n).eval (h / k) -
            (-1 : ℚ) ^ n * bernoulli n)) := by ring
      _ = (-1 : ℚ) ^ n * (k ^ n * ((Polynomial.bernoulli n).eval (h / k) - bernoulli n)) := by
          rw [hodd_zero]

/-- Degree-$1$ reflection value: $M_1(k - h, k) = k - M_1(h, k)$. -/
theorem almkvistMeurman_one_sub_left (h k : ℚ) :
    almkvistMeurman 1 (k - h) k = k - almkvistMeurman 1 h k := by
  simp

/-- Proposition 2(c), Eq. `(7)`, translation identity: for all $n \in \mathbb{N}$
and $h, k \in \mathbb{Q}$, $M_n(h + k, k) = M_n(h, k) + n k h^{n-1}$. -/
theorem almkvistMeurman_add_left (n : ℕ) (h k : ℚ) :
    almkvistMeurman n (h + k) k = almkvistMeurman n h k + (n : ℚ) * k * h ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hk : k = 0
    · subst hk
      simp only [add_zero, mul_zero, zero_mul]
    · rw [almkvistMeurman_eq_mul_bernoulli_sub (m + 1) hk,
        almkvistMeurman_eq_mul_bernoulli_sub (m + 1) hk]
      have hdiv : (h + k) / k = 1 + h / k := by
        rw [add_div, div_self hk, add_comm]
      rw [hdiv, Polynomial.bernoulli_eval_one_add, Nat.add_sub_cancel, div_pow]
      have hpow : k ^ (m + 1) = k * k ^ m := pow_succ' k m
      have hkm : k ^ m ≠ 0 := pow_ne_zero m hk
      rw [hpow]
      field_simp [hkm]
      ring

/-! ### Explicit low-degree formulas and boundary evaluation at $k = 0$ -/

/-- Boundary evaluation at $k = 0$: for every $n > 0$, $M_n(h, 0) = h^n$. -/
theorem almkvistMeurman_zero_right {n : ℕ} (hn : 0 < n) (h : ℚ) :
    almkvistMeurman n h 0 = h ^ n := by
  rw [almkvistMeurman_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    rw [zero_pow hi0, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hn))

/-- Explicit value $M_2(h, k) = h^2 - hk = -h(k - h)$. -/
theorem almkvistMeurman_two (h k : ℚ) : almkvistMeurman 2 h k = h ^ 2 - h * k := by
  simp only [almkvistMeurman_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [bernoulli_zero, bernoulli_one]
  ring

/-- Explicit value $M_3(h, k) = \frac{1}{2} h (k - h) (k - 2h)$. -/
theorem almkvistMeurman_three (h k : ℚ) :
    almkvistMeurman 3 h k = (1 / 2 : ℚ) * h * (k - h) * (k - 2 * h) := by
  simp only [almkvistMeurman_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

private lemma bernoulli_three_eq_zero : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_four]

/-- Explicit value $M_4(h, k) = h^2 (k - h)^2$. -/
theorem almkvistMeurman_four (h k : ℚ) :
    almkvistMeurman 4 h k = h ^ 2 * (k - h) ^ 2 := by
  simp only [almkvistMeurman_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [show ((Nat.choose 4 2 : ℕ) : ℚ) = 6 by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero]
  ring

/-- Explicit expanded value (`main.tex` line 223):
$M_5(h, k) = h^5 - \frac{5}{2} h^4 k + \frac{5}{3} h^3 k^2 - \frac{1}{6} h k^4$. -/
theorem almkvistMeurman_five (h k : ℚ) :
    almkvistMeurman 5 h k =
      h ^ 5 - (5 / 2 : ℚ) * h ^ 4 * k + (5 / 3 : ℚ) * h ^ 3 * k ^ 2 - (1 / 6 : ℚ) * h * k ^ 4 := by
  simp only [almkvistMeurman_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [show ((Nat.choose 5 2 : ℕ) : ℚ) = 10 by decide,
    show ((Nat.choose 5 3 : ℕ) : ℚ) = 10 by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero,
    bernoulli_four_eq]
  ring

/-- Explicit factored value (`main.tex` line 223):
$M_5(h, k) = -\frac{1}{6} h (k - h) (k - 2h) (k^2 + 3hk - 3h^2)$. -/
theorem almkvistMeurman_five_factored (h k : ℚ) :
    almkvistMeurman 5 h k =
      -(1 / 6 : ℚ) * h * (k - h) * (k - 2 * h) * (k ^ 2 + 3 * h * k - 3 * h ^ 2) := by
  rw [almkvistMeurman_five]; ring

/-- Explicit expanded value (`main.tex` line 224):
$M_6(h, k) = h^6 - 3 h^5 k + \frac{5}{2} h^4 k^2 - \frac{1}{2} h^2 k^4$. -/
theorem almkvistMeurman_six (h k : ℚ) :
    almkvistMeurman 6 h k =
      h ^ 6 - 3 * h ^ 5 * k + (5 / 2 : ℚ) * h ^ 4 * k ^ 2 - (1 / 2 : ℚ) * h ^ 2 * k ^ 4 := by
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  simp only [almkvistMeurman_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [show ((Nat.choose 6 2 : ℕ) : ℚ) = 15 by decide,
    show ((Nat.choose 6 3 : ℕ) : ℚ) = 20 by decide,
    show ((Nat.choose 6 4 : ℕ) : ℚ) = 15 by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero,
    bernoulli_four_eq, hb5]
  ring

/-- Explicit factored value (`main.tex` line 224, correcting the omitted leading minus sign):
$M_6(h, k) = -\frac{1}{2} h^2 (k - h)^2 (k^2 + 2hk - 2h^2)$. -/
theorem almkvistMeurman_six_factored (h k : ℚ) :
    almkvistMeurman 6 h k =
      -(1 / 2 : ℚ) * h ^ 2 * (k - h) ^ 2 * (k ^ 2 + 2 * h * k - 2 * h ^ 2) := by
  rw [almkvistMeurman_six]; ring

/-! ### Polynomial divisibility (Proposition 3) -/

private lemma bernoulli_sum_choose_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i = 0 := by
  have h1 := Polynomial.bernoulli_eval_one n
  rw [bernoulli'_eq_bernoulli n, Polynomial.bernoulli,
    Polynomial.eval_finsetSum, Finset.sum_range_succ] at h1
  simp only [Polynomial.eval_monomial, one_pow, mul_one, Nat.choose_self, Nat.cast_one] at h1
  simp_rw [mul_comm (bernoulli _) _] at h1
  have hodd_zero : (-1 : ℚ) ^ n * bernoulli n = bernoulli n := by
    rcases Nat.even_or_odd n with heven | hodd
    · rw [heven.neg_one_pow, one_mul]
    · rw [bernoulli_eq_zero_of_odd hodd hn, mul_zero]
  linarith

private lemma bernoulli_sum_choose_two_pow_eq_zero {n : ℕ} (hodd : Odd n) (hn : 1 < n) :
    ∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i * (2 : ℚ) ^ i = 0 := by
  have h := almkvistMeurman_eq_mul_bernoulli_sub n (h := 1) (k := 2) (by norm_num)
  have hb0 : bernoulli n = 0 := bernoulli_eq_zero_of_odd hodd hn
  have hbh : (Polynomial.bernoulli n).eval (1 / 2 : ℚ) = 0 := by
    have hrefl := Polynomial.bernoulli_eval_one_sub n (1 / 2 : ℚ)
    rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, hodd.neg_one_pow] at hrefl
    linarith
  rw [almkvistMeurman_def, hb0, hbh, sub_zero, mul_zero] at h
  simpa using h

/-- Proposition 3(a): $h$ divides $M_n(h, k)$ in $\mathbb{Q}[h, k]$ for all $n \in \mathbb{N}$. -/
theorem X_zero_dvd_almkvistMeurmanPoly (n : ℕ) :
    MvPolynomial.X 0 ∣ almkvistMeurmanPoly n := by
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hin : 1 ≤ n - i := by
    have := Finset.mem_range.mp hi
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hin
  rw [hd, pow_add, pow_one]
  exact ⟨MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
    MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ i, by ring⟩

/-- Proposition 3(b): $h k$ divides $M_n(h, k) - h^n$ in $\mathbb{Q}[h, k]$ for all $n \ge 1$. -/
theorem X_zero_mul_X_one_dvd_almkvistMeurmanPoly_sub {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.X 0 * MvPolynomial.X 1 ∣ almkvistMeurmanPoly n - MvPolynomial.X 0 ^ n := by
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  conv_rhs => rw [almkvistMeurmanPoly_def, ← hsub, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, mul_one, map_one,
    Nat.sub_zero, pow_zero, one_mul, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hin : i + 1 < n := by
    have := Finset.mem_range.mp hi
    omega
  have h1 : 1 ≤ n - 1 + 1 - (i + 1) := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  rw [hd, pow_add, pow_one, pow_succ, hsub]
  exact ⟨MvPolynomial.C ((n.choose (i + 1) : ℚ) * bernoulli (i + 1)) *
    MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ i, by ring⟩

/-- Proposition 3(c): $k - h$ divides $M_n(h, k)$ in $\mathbb{Q}[h, k]$ for all $n > 1$. -/
theorem X_one_sub_X_zero_dvd_almkvistMeurmanPoly {n : ℕ} (hn : 1 < n) :
    MvPolynomial.X 1 - MvPolynomial.X 0 ∣ almkvistMeurmanPoly n := by
  have hzero :
      (∑ i ∈ Finset.range n,
        MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ n) = 0 := by
    rw [← Finset.sum_mul, ← map_sum, bernoulli_sum_choose_eq_zero hn, map_zero, zero_mul]
  have hdiff : almkvistMeurmanPoly n =
      ∑ i ∈ Finset.range n,
        MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
          MvPolynomial.X 0 ^ (n - i) * (MvPolynomial.X 1 ^ i - MvPolynomial.X 0 ^ i) := by
    calc almkvistMeurmanPoly n = almkvistMeurmanPoly n - 0 := (sub_zero _).symm
      _ = almkvistMeurmanPoly n -
            ∑ i ∈ Finset.range n,
              MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) * MvPolynomial.X 0 ^ n :=
            congr_arg (almkvistMeurmanPoly n - ·) hzero.symm
      _ = ∑ i ∈ Finset.range n,
            MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
              MvPolynomial.X 0 ^ (n - i) * (MvPolynomial.X 1 ^ i - MvPolynomial.X 0 ^ i) := by
            rw [almkvistMeurmanPoly_def, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
            have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ n =
                MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 0 ^ i := by
              rw [← pow_add, Nat.sub_add_cancel hin]
            rw [hpow]
            ring
  rw [hdiff]
  refine Finset.dvd_sum fun i _ ↦ ?_
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ i) _

/-- Proposition 3(d): $k - 2h$ divides $M_n(h, k)$ in $\mathbb{Q}[h, k]$ for all odd $n > 1$. -/
theorem X_one_sub_two_mul_X_zero_dvd_almkvistMeurmanPoly {n : ℕ} (hodd : Odd n) (hn : 1 < n) :
    MvPolynomial.X 1 - 2 * MvPolynomial.X 0 ∣ almkvistMeurmanPoly n := by
  have hzero :
      (∑ i ∈ Finset.range n,
        MvPolynomial.C ((n.choose i : ℚ) * bernoulli i * (2 : ℚ) ^ i) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ n) = 0 := by
    rw [← Finset.sum_mul, ← map_sum, bernoulli_sum_choose_two_pow_eq_zero hodd hn,
      map_zero, zero_mul]
  have hdiff : almkvistMeurmanPoly n =
      ∑ i ∈ Finset.range n,
        MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
          MvPolynomial.X 0 ^ (n - i) *
          (MvPolynomial.X 1 ^ i - (2 * MvPolynomial.X 0) ^ i) := by
    calc almkvistMeurmanPoly n = almkvistMeurmanPoly n - 0 := (sub_zero _).symm
      _ = almkvistMeurmanPoly n -
            ∑ i ∈ Finset.range n,
              MvPolynomial.C ((n.choose i : ℚ) * bernoulli i * (2 : ℚ) ^ i) *
                MvPolynomial.X 0 ^ n :=
            congr_arg (almkvistMeurmanPoly n - ·) hzero.symm
      _ = ∑ i ∈ Finset.range n,
            MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
              MvPolynomial.X 0 ^ (n - i) *
              (MvPolynomial.X 1 ^ i - (2 * MvPolynomial.X 0) ^ i) := by
            rw [almkvistMeurmanPoly_def, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
            have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ n =
                MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 0 ^ i := by
              rw [← pow_add, Nat.sub_add_cancel hin]
            have h2 : MvPolynomial.C ((2 : ℚ) ^ i) = (2 : MvPolynomial (Fin 2) ℚ) ^ i := by
              rw [map_pow, map_ofNat]
            rw [hpow, map_mul, mul_pow, ← h2]
            simp only [map_mul]
            ring
  rw [hdiff]
  refine Finset.dvd_sum fun i _ ↦ ?_
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ i) _

private lemma X_zero_sq_dvd_almkvistMeurmanPoly_of_even {n : ℕ} (heven : Even n) (hn : 2 < n) :
    MvPolynomial.X 0 ^ 2 ∣ almkvistMeurmanPoly n := by
  rw [almkvistMeurmanPoly_def]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  by_cases hi_last : i = n - 1
  · subst hi_last
    have hodd : Odd (n - 1) := by
      rcases heven with ⟨m, rfl⟩
      exact ⟨m - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd (by omega : 1 < n - 1), mul_zero, map_zero, zero_mul,
      zero_mul]
    exact dvd_zero _
  · have h2 : 2 ≤ n - i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    rw [hd, pow_add]
    exact ⟨MvPolynomial.C ((n.choose i : ℚ) * bernoulli i) *
      MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ i, by ring⟩

private noncomputable def homogBivar (n : ℕ) : ℚ[X] →ₗ[ℚ] MvPolynomial (Fin 2) ℚ where
  toFun p := ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C (p.coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - k)
  map_add' p q := by
    simp only [Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, RingHom.id_apply,
      Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma homogBivar_C_mul_X_pow (n m : ℕ) (hm : m ≤ n) (c : ℚ) :
    homogBivar n (Polynomial.C c * Polynomial.X ^ m) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ (n - m) := by
  dsimp only [homogBivar, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single m]
  · simp [Polynomial.coeff_C_mul]
  · intro k _ hkm
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkm]
  · intro hm_not
    exact False.elim (hm_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

private lemma homogBivar_C_mul_one_sub_X_pow (n m : ℕ) (hm : m ≤ n) (c : ℚ) :
    homogBivar n (Polynomial.C c * (1 - Polynomial.X) ^ m) =
      MvPolynomial.C c * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ m *
        MvPolynomial.X 1 ^ (n - m) := by
  have hbinL : (1 - Polynomial.X : ℚ[X]) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (-Polynomial.X) ^ k * (1 : ℚ[X]) ^ (m - k) * (m.choose k : ℚ[X]) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  have hbinR : (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (-MvPolynomial.X 0) ^ k * MvPolynomial.X 1 ^ (m - k) *
          (m.choose k : MvPolynomial (Fin 2) ℚ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [hbinL, hbinR, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn : k ≤ n := hkm.trans hm
  have hnegX : (-Polynomial.X : ℚ[X]) ^ k = (-1 : ℚ[X]) ^ k * Polynomial.X ^ k := by
    rw [← neg_one_mul, mul_pow]
  have hrew : Polynomial.C c * ((-Polynomial.X) ^ k * (1 : ℚ[X]) ^ (m - k) * (m.choose k : ℚ[X])) =
      Polynomial.C (c * (-1 : ℚ) ^ k * (m.choose k : ℚ)) * Polynomial.X ^ k := by
    rw [hnegX, one_pow, mul_one]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hrew, homogBivar_C_mul_X_pow n k hkn]
  have hpowX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n - k) =
      MvPolynomial.X 1 ^ (m - k) * MvPolynomial.X 1 ^ (n - m) := by
    rw [← pow_add, show (m - k) + (n - m) = n - k by omega]
  have hcmul : MvPolynomial.C (c * (-1 : ℚ) ^ k * (m.choose k : ℚ)) =
      MvPolynomial.C c * (-1 : MvPolynomial (Fin 2) ℚ) ^ k *
        (m.choose k : MvPolynomial (Fin 2) ℚ) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  have hnegX0 : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ k =
      (-1 : MvPolynomial (Fin 2) ℚ) ^ k * MvPolynomial.X 0 ^ k := by
    rw [← neg_one_mul, mul_pow]
  rw [hcmul, hpowX1, hnegX0]
  ring

private lemma refl_almkvistMeurmanPoly_of_even {n : ℕ} (heven : Even n) :
    MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.X 0, MvPolynomial.X 1]
      (almkvistMeurmanPoly n) = almkvistMeurmanPoly n := by
  have huniv :
      ∑ i ∈ Finset.range n,
        Polynomial.C ((n.choose i : ℚ) * bernoulli i) * (1 - Polynomial.X) ^ (n - i) =
      ∑ i ∈ Finset.range n,
        Polynomial.C ((n.choose i : ℚ) * bernoulli i) * Polynomial.X ^ (n - i) := by
    have hrefl := Polynomial.bernoulli_comp_one_sub_X n
    rw [heven.neg_one_pow, one_mul] at hrefl
    have hsub : (Polynomial.bernoulli n).comp (1 - Polynomial.X) - Polynomial.C (bernoulli n) =
        Polynomial.bernoulli n - Polynomial.C (bernoulli n) := by
      rw [hrefl]
    have hR : Polynomial.bernoulli n - Polynomial.C (bernoulli n) =
        ∑ i ∈ Finset.range n,
          Polynomial.C ((n.choose i : ℚ) * bernoulli i) * Polynomial.X ^ (n - i) := by
      rw [Polynomial.bernoulli, Finset.sum_range_succ]
      simp only [Nat.sub_self, mul_one, Nat.choose_self, Nat.cast_one,
        Polynomial.monomial_zero_left, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    have hL : (Polynomial.bernoulli n).comp (1 - Polynomial.X) - Polynomial.C (bernoulli n) =
        ∑ i ∈ Finset.range n,
          Polynomial.C ((n.choose i : ℚ) * bernoulli i) * (1 - Polynomial.X) ^ (n - i) := by
      have h1 := congr_arg (fun p : ℚ[X] ↦ p.comp (1 - Polynomial.X)) hR
      simpa [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_pow_comp]
        using h1
    rw [← hL, ← hR, hsub]
  have hhom := congr_arg (homogBivar n) huniv
  rw [map_sum, map_sum] at hhom
  have hLHS :
      ∑ i ∈ Finset.range n,
        homogBivar n
          (Polynomial.C ((n.choose i : ℚ) * bernoulli i) * (1 - Polynomial.X) ^ (n - i)) =
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.X 0, MvPolynomial.X 1]
        (almkvistMeurmanPoly n) := by
    simp only [almkvistMeurmanPoly_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [← map_mul, homogBivar_C_mul_one_sub_X_pow n (n - i) (Nat.sub_le n i), Nat.sub_sub_self hin,
      map_mul]
  have hRHS :
      ∑ i ∈ Finset.range n,
        homogBivar n (Polynomial.C ((n.choose i : ℚ) * bernoulli i) * Polynomial.X ^ (n - i)) =
      almkvistMeurmanPoly n := by
    rw [almkvistMeurmanPoly_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [homogBivar_C_mul_X_pow n (n - i) (Nat.sub_le n i), Nat.sub_sub_self hin]
  rw [← hLHS, ← hRHS, hhom]

private lemma X_zero_sq_dvd_iff_coeff_eq_zero (P : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.X 0 ^ 2 ∣ P ↔ ∀ d : Fin 2 →₀ ℕ, d 0 < 2 → P.coeff d = 0 := by
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
    rw [hX0, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨T, rfl⟩ d hd
    rw [hmon, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬ (Finsupp.single (0 : Fin 2) 2 ≤ d) := by
      intro hle
      have h0 := hle 0
      simp at h0
      omega
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  · intro hcoeff
    rw [MvPolynomial.as_sum P]
    refine Finset.dvd_sum fun d hd ↦ ?_
    have hne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hd0 : 2 ≤ d 0 := by
      by_contra hlt
      push Not at hlt
      exact hne (hcoeff d hlt)
    have hle : Finsupp.single (0 : Fin 2) 2 ≤ d := by
      intro i
      fin_cases i
      · simpa using hd0
      · simp
    have hsplit : Finsupp.single (0 : Fin 2) 2 + (d - Finsupp.single (0 : Fin 2) 2) = d :=
      add_tsub_cancel_of_le hle
    refine ⟨MvPolynomial.monomial (d - Finsupp.single 0 2) (P.coeff d), ?_⟩
    rw [hmon, MvPolynomial.monomial_mul_monomial, one_mul, hsplit]

/-- Proposition 3(e): $h^2 (k - h)^2$ divides $M_n(h, k)$ in $\mathbb{Q}[h, k]$ for all even
$n > 2$. -/
theorem sq_mul_sub_sq_dvd_almkvistMeurmanPoly {n : ℕ} (heven : Even n) (hn : 2 < n) :
    MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 ∣
      almkvistMeurmanPoly n := by
  obtain ⟨Q, hQ⟩ := X_zero_sq_dvd_almkvistMeurmanPoly_of_even heven hn
  let δ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
  let δInv : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.X 0, MvPolynomial.X 0]
  have hδ_inv : ∀ P : MvPolynomial (Fin 2) ℚ, δInv (δ P) = P := by
    have hcomp : δInv.comp δ = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> simp [δ, δInv]
    intro P
    exact DFunLike.congr_fun hcomp P
  have hsub_dvd : (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 ∣ MvPolynomial.X 0 ^ 2 * Q := by
    rw [← hQ, ← refl_almkvistMeurmanPoly_of_even heven, hQ, map_mul, map_pow]
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]
    exact dvd_mul_right _ _
  have hX0_dvd : MvPolynomial.X 0 ^ 2 ∣ δ Q := by
    have h1 : MvPolynomial.X 0 ^ 2 ∣ MvPolynomial.X 1 ^ 2 * δ Q := by
      have hmap := map_dvd δ hsub_dvd
      simp only [δ, map_mul, map_pow, map_sub, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right] at hmap
      exact hmap
    refine (X_zero_sq_dvd_iff_coeff_eq_zero _).mpr fun d hd ↦ ?_
    have hcoeff0 :
        (MvPolynomial.X 1 ^ 2 * δ Q).coeff (d + Finsupp.single 1 2) = 0 := by
      rw [X_zero_sq_dvd_iff_coeff_eq_zero] at h1
      apply h1
      simpa using hd
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
    have hmon1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 =
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
      rw [hX1, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hshift :
        (MvPolynomial.X 1 ^ 2 * δ Q).coeff (d + Finsupp.single 1 2) =
          (δ Q).coeff d := by
      rw [hmon1, add_comm d _, MvPolynomial.coeff_monomial_mul, one_mul]
    rw [← hshift]
    exact hcoeff0
  obtain ⟨S, hS⟩ := hX0_dvd
  have hQ_eq : Q = (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 * δInv S := by
    calc Q = δInv (δ Q) := (hδ_inv Q).symm
      _ = δInv (MvPolynomial.X 0 ^ 2 * S) := by rw [hS]
      _ = (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 * δInv S := by simp [δInv]
  refine ⟨δInv S, ?_⟩
  rw [hQ, hQ_eq]
  ring

/-! ### Specializations for $A_n(k) = M_n(1, k)$, Genocchi numbers, and Theorem 6 -/

/-- Generating function identity Eq. `(8)` for $A_n(k) = M_n(1, k)$ with
$k \in \mathbb{N}$:
$\left(\sum_{n=0}^\infty A_n(k) \frac{X^n}{n!}\right) \left(\sum_{r=0}^{k-1} e^{r X}\right) =
k X$. -/
theorem almkvistMeurmanSeries_one_mul_expGeomPos (k : ℕ) :
    almkvistMeurmanSeries 1 k * expGeomPos k = (k : ℚ) • PowerSeries.X := by
  have h1 := almkvistMeurmanSeries_mul_exp_sub_one 1 (k : ℚ)
  rw [PowerSeries.rescale_one, RingHom.id_apply, ← expGeomPos_mul_exp_sub_one k,
    ← mul_assoc] at h1
  by_cases hk : k = 0
  · subst hk
    rw [expGeomPos_def]
    simp
  · have hne : PowerSeries.exp ℚ - 1 ≠ 0 := by
      intro h0
      have hc := congr_arg (PowerSeries.coeff 1) h0
      simp at hc
    exact mul_right_cancel₀ hne h1

/-- Connection to Genocchi numbers: $A_n(2) = M_n(1, 2) = G_n$ for every $n \in \mathbb{N}$. -/
theorem almkvistMeurman_one_two_eq_genocchiNumber (n : ℕ) :
    almkvistMeurman n 1 2 = genocchiNumber n := by
  rw [genocchiNumber_eq_mul_bernoulli, almkvistMeurman_eq_mul_bernoulli_sub n (by norm_num)]
  have h1 := Polynomial.bernoulli_eval_one_sub n (1 / 2 : ℚ)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num] at h1
  rcases Nat.even_or_odd n with heven | hodd
  · rw [heven.neg_one_pow] at h1
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hdup := Polynomial.bernoulli_eval_raabe n 2 (by decide) (0 : ℚ)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
        zero_div, zero_add, Nat.cast_one, mul_zero, Polynomial.bernoulli_eval_zero,
        Nat.cast_ofNat] at hdup
      have hpow : (2 : ℚ) ^ n * (2 : ℚ) ^ (1 - (n : ℤ)) = 2 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
          show (n : ℤ) + (1 - (n : ℤ)) = 1 by ring, zpow_one]
      have hval : (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
          (2 ^ (1 - (n : ℤ)) - 1) * bernoulli n := by linarith
      rw [hval]
      calc (2 : ℚ) ^ n * ((2 ^ (1 - (n : ℤ)) - 1) * bernoulli n - bernoulli n)
          = ((2 : ℚ) ^ n * (2 : ℚ) ^ (1 - (n : ℤ)) - 2 * (2 : ℚ) ^ n) * bernoulli n := by ring
        _ = 2 * (1 - (2 : ℚ) ^ n) * bernoulli n := by rw [hpow]; ring
  · rw [hodd.neg_one_pow] at h1
    have hbh : (Polynomial.bernoulli n).eval (1 / 2 : ℚ) = 0 := by linarith
    rw [hbh, zero_sub, mul_neg]
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num [bernoulli_one]
    · rcases hodd with ⟨m, rfl⟩
      rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega : 1 < 2 * m + 1)]
      ring

/-- Exponential generating function of $A_n(2) = M_n(1, 2)$ (`main.tex` line 272):
$\sum_{n=0}^\infty A_n(2) \frac{X^n}{n!} =
  \frac{2X}{e^X + 1}$, matching `PowerSeries.genocchi ℚ`. -/
theorem almkvistMeurmanSeries_one_two_eq_genocchi :
    almkvistMeurmanSeries 1 2 = PowerSeries.genocchi ℚ := by
  ext n
  rw [coeff_almkvistMeurmanSeries, PowerSeries.coeff_genocchi, Algebra.algebraMap_self,
    RingHom.id_apply, almkvistMeurman_one_two_eq_genocchiNumber]

/-- Vanishing of odd-indexed Genocchi values: $A_n(2) = M_n(1, 2) = 0$ for odd $n > 1$. -/
theorem almkvistMeurman_one_two_eq_zero_of_odd {n : ℕ} (hodd : Odd n) (hn : 1 < n) :
    almkvistMeurman n 1 2 = 0 := by
  rw [almkvistMeurman_one_two_eq_genocchiNumber]
  exact genocchiNumber_eq_zero_of_odd hodd hn

/-- Theorem 6(a): for integers $h, k$ with $k > 0$ and odd $n > 1$ with
$0 < h < k / 2$, $(-1)^{\lceil n/2 \rceil} M_n(h, k) > 0$. -/
theorem almkvistMeurman_odd_pos {n : ℕ} {h k : ℤ} (hk : 0 < k) (hodd : Odd n) (hn : 1 < n)
    (hh0 : 0 < h) (hhk : (h : ℚ) < (k : ℚ) / 2) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * almkvistMeurman n h k := by
  rw [almkvistMeurman_int_div n (ne_of_gt hk)]
  exact almkvistMeurman_bernoulli_odd_pos hk hodd hn hh0 hhk

/-- Theorem 6(b) (, repaired with $n > 0$): for integers $h, k$ with $k > 0$ and
even $n > 0$ with $0 < h < k$, $(-1)^{\lceil n/2 \rceil} M_n(h, k) > 0$. -/
theorem almkvistMeurman_even_pos {n : ℕ} {h k : ℤ} (hk : 0 < k) (heven : Even n) (hn : 0 < n)
    (hh0 : 0 < h) (hhk : h < k) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * almkvistMeurman n h k := by
  rw [almkvistMeurman_int_div n (ne_of_gt hk)]
  exact almkvistMeurman_bernoulli_even_pos hk heven hn hh0 hhk

/-- Theorem 6(c): for every integer $k > 0$, every $h \in \mathbb{Z}$, and
every $n \in \mathbb{N}$ divisible by $4$, $M_n(h, k) \ge 0$. -/
theorem almkvistMeurman_four_dvd_nonneg {n : ℕ} {h k : ℤ} (hk : 0 < k) (hn : 4 ∣ n) :
    0 ≤ almkvistMeurman n h k := by
  rw [almkvistMeurman_int_div n (ne_of_gt hk)]
  exact almkvistMeurman_bernoulli_four_dvd_nonneg hk hn

/-- Positivity of $(-1)^{\lceil n/2 \rceil} A_n(k)$ for all $k \ge 2$ and even $n > 0$. -/
theorem almkvistMeurman_one_pos_of_even {n : ℕ} {k : ℤ} (hk : 2 ≤ k) (heven : Even n)
    (hn : 0 < n) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * almkvistMeurman n 1 k :=
  almkvistMeurman_even_pos (by omega) heven hn (by decide : (0 : ℤ) < 1) (by omega : (1 : ℤ) < k)

/-- Positivity of $(-1)^{\lceil n/2 \rceil} A_n(k)$ for $k \ge 3$ and $n > 1$. -/
theorem almkvistMeurman_one_pos_of_one_lt {n : ℕ} {k : ℤ} (hk : 3 ≤ k) (hn : 1 < n) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * almkvistMeurman n 1 k := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact almkvistMeurman_one_pos_of_even (by omega) heven (by omega)
  · have hhk : ((1 : ℤ) : ℚ) < (k : ℚ) / 2 := by
      have hk' : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    exact almkvistMeurman_odd_pos (by omega) hodd hn (by decide : (0 : ℤ) < 1) hhk

/-! ### Counterexamples for source typographical slips (`README.md#formalization-notes`) -/

/-- Counterexample to the literal printed sum $\sum_{i=0}^{n-1} \binom{n}{i} B_i h^i k^{n-i}$ in
`main.tex` line 97 (`\eqref{e-Mdef}`): at $n = 2, h = 1, k = 2$,
$k^2 (B_2(h/k) - B_2) = -1$ whereas the swapped-exponent sum evaluates to $2 \neq -1$. -/
theorem erratum_line97_exponent_swap :
    let h : ℚ := 1
    let k : ℚ := 2
    let n : ℕ := 2
    k ^ n * ((Polynomial.bernoulli n).eval (h / k) - bernoulli n) ≠
      ∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i * h ^ i * k ^ (n - i) := by
  dsimp only
  have h1 : almkvistMeurman 2 1 2 =
      (2 : ℚ) ^ 2 * ((Polynomial.bernoulli 2).eval (1 / 2) - bernoulli 2) :=
    almkvistMeurman_eq_mul_bernoulli_sub 2 (by norm_num)
  rw [← h1, almkvistMeurman_two]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [bernoulli_zero, bernoulli_one]

/-- Counterexample to the sign of the factored form of $M_6(h, k)$ printed in
`main.tex` line 224: at $h = 1, k = 2$ ($k \ne 0$),
$M_6(1, 2) = -3$, whereas $\frac{1}{2} h^2 (k - h)^2 (k^2 + 2hk - 2h^2)$ evaluates to
$3 \neq -3$. -/
theorem erratum_line224_six_factored_sign :
    let h : ℚ := 1
    let k : ℚ := 2
    almkvistMeurman 6 h k ≠
      (1 / 2 : ℚ) * h ^ 2 * (k - h) ^ 2 * (k ^ 2 + 2 * h * k - 2 * h ^ 2) := by
  dsimp only; rw [almkvistMeurman_six]; norm_num

/-- Counterexample to the unguarded $n = 0$ case of `main.tex` line 306 (Lemma 5,
part (b)) and line 322 (Theorem 6,  part (b)): $n = 0$ is even, yet
$\tilde{B}_0(1/2) = 0$ and $M_0(1, 2) = 0$ are not strictly positive. -/
theorem erratum_line306_322_zero_index :
    Even (0 : ℕ) ∧
      ¬ (0 < (-1 : ℝ) ^ Nat.ceil (((0 : ℕ) : ℚ) / 2) * shiftedBernoulliFun 0 (1 / 2)) ∧
      ¬ (0 < (-1 : ℚ) ^ Nat.ceil (((0 : ℕ) : ℚ) / 2) * almkvistMeurman 0 1 2) :=
  ⟨Even.zero, by simp, by simp⟩

end Papers.arxiv_2207_11326
