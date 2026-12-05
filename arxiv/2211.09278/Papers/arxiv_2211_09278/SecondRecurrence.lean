module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Pita-Ruiz, "On bi-variate
   poly-Bernoulli polynomials", arXiv:2211.09278, https://arxiv.org/abs/2211.09278, DOI:
   https://doi.org/10.46298/cm.10327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Papers.arxiv_2211_09278.Recurrences

import Mathlib.Algebra.Polynomial.Taylor

/-!
# Second Generalized Recurrence and Index-Shift Identities

This module formalizes the second part of Section 4 of Claudio Pita-Ruiz, *On bi-variate
poly-Bernoulli polynomials* (`arXiv:2211.09278v1`), over arbitrary commutative $\mathbb{Q}$-algebras
$R$: the second generalized recurrence via iterated derivatives of $\prod_{i=0}^{q-1}(x + i)$, its
specializations at $(0, 1)$ and $(1, 0)$ via unsigned Stirling numbers of the first kind and
Carlitz's identity, the adjacent index-difference relation, and the binomial index-shift identities
with their univariate and constant-power corollaries, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_09278.prop4_1_fst`, `Papers.arxiv_2211_09278.prop4_1_snd`,
  `Papers.arxiv_2211_09278.prop4_1`, `Papers.arxiv_2211_09278.prop4_1_hasseDeriv`: the second
  generalized recurrence stated via iterated derivatives of $\prod_{i=0}^{q-1}(x + i)$ and via
  `Polynomial.hasseDeriv` of `ascPochhammer`.
- `Papers.arxiv_2211_09278.prop4_1_zero_one`,
  `Papers.arxiv_2211_09278.prop4_1_zero_one_explicit`,
  `Papers.arxiv_2211_09278.prop4_1_zero_one_order_one`,
  `Papers.arxiv_2211_09278.prop4_1_zero_one_order_one_explicit`: $(0, 1)$ and $(1, 0)$
  specializations and explicit Stirling/Bernoulli expansions.
- `Papers.arxiv_2211_09278.polyBernoulliBivar_succ_snd_sub_succ_fst`,
  `Papers.arxiv_2211_09278.sum_choose_neg_one_pow_polyBernoulliBivar`,
  `Papers.arxiv_2211_09278.sum_choose_sub_pow_polyBernoulliBivar`,
  `Papers.arxiv_2211_09278.prop_index_shift_bivar`,
  `Papers.arxiv_2211_09278.sum_choose_sub_pow_polyBernoulliBivar_zero_fst`,
  `Papers.arxiv_2211_09278.sum_choose_sub_pow_polyBernoulliUni_via_index_shift`,
  `Papers.arxiv_2211_09278.sum_choose_neg_one_pow_polyBernoulliBivar_zero_zero`: adjacent
  index-difference identity, binomial index-shift proposition, and corollaries.

## Source correspondence

Source file: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v1`):
- Section 4, `Proposition \ref{Prop4.1}` (`\eqref{4.1}`–`\eqref{4.2}`, L765–814): `prop4_1_fst`,
  `prop4_1_snd`, `prop4_1`, `prop4_1_hasseDeriv`.
- Section 4, `\eqref{4.21}`–`\eqref{4.24}` (L816–848): `prop4_1_zero_one`,
  `prop4_1_zero_one_explicit`, `prop4_1_zero_one_order_one`, `prop4_1_zero_one_order_one_explicit`.
- Section 4, `\eqref{4.7}`–`\eqref{4.11}` and L926–929 (L849–936):
  `polyBernoulliBivar_succ_snd_sub_succ_fst`, `sum_choose_neg_one_pow_polyBernoulliBivar`,
  `sum_choose_sub_pow_polyBernoulliBivar`, `prop_index_shift_bivar`,
  `sum_choose_sub_pow_polyBernoulliBivar_zero_fst`,
  `sum_choose_sub_pow_polyBernoulliUni_via_index_shift`,
  `sum_choose_neg_one_pow_polyBernoulliBivar_zero_zero`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

section AlgebraicIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Rising-Factorial Hasse Derivative Helpers -/

omit [Algebra ℚ R] in
private lemma ascPochhammer_eq_prod_range (q : ℕ) :
    ascPochhammer R q = ∏ i ∈ Finset.range q, ((X : R[X]) + C (i : R)) := by
  induction q with
  | zero => simp
  | succ q ih => rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, map_natCast]

private lemma inv_factorial_mul_eval_iterate_derivative (l : ℕ) (P : R[X]) (x : R) :
    algebraMap ℚ R (1 / (l.factorial : ℚ)) * (Polynomial.derivative^[l] P).eval x =
      (Polynomial.hasseDeriv l P).eval x := by
  have hiter : Polynomial.derivative^[l] P = l.factorial • Polynomial.hasseDeriv l P := by
    rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply]
  have hinv : algebraMap ℚ R (1 / (l.factorial : ℚ)) * (l.factorial : R) = 1 := by
    have hne : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [← map_natCast (algebraMap ℚ R) l.factorial, ← map_mul, one_div_mul_cancel hne, map_one]
  rw [hiter, Polynomial.eval_smul, nsmul_eq_mul, ← mul_assoc, hinv, one_mul]

omit [Algebra ℚ R] in
private lemma hasseDeriv_X_add_C_mul (c : R) (P : R[X]) (l : ℕ) :
    Polynomial.hasseDeriv l (((X : R[X]) + C c) * P) =
      ((X : R[X]) + C c) * Polynomial.hasseDeriv l P +
        if l = 0 then 0 else Polynomial.hasseDeriv (l - 1) P := by
  cases l with
  | zero => simp
  | succ m =>
    rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Polynomial.hasseDeriv_zero', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    rw [Finset.sum_eq_single (0, m)]
    · simp
    · intro p hp hne
      have hp1 : p.1 ≠ 0 := fun hp0 ↦ hne (Prod.ext hp0 (by
        have := Finset.mem_antidiagonal.mp hp; omega))
      rw [map_add, Polynomial.hasseDeriv_X (p.1 + 1) (by omega),
        Polynomial.hasseDeriv_C (p.1 + 1) c (by omega), add_zero, zero_mul]
    · simp

omit [Algebra ℚ R] in
private lemma hasseDeriv_ascPochhammer_eq_zero_of_lt {q l : ℕ} (hql : q < l) :
    Polynomial.hasseDeriv l (ascPochhammer R q) = 0 := by
  ext m
  rw [Polynomial.hasseDeriv_coeff, coeff_ascPochhammer, coeff_zero,
    Nat.stirlingFirst_eq_zero_of_lt (by omega : q < m + l), Nat.cast_zero, mul_zero]

omit [Algebra ℚ R] in
private lemma eval_zero_hasseDeriv_ascPochhammer (q l : ℕ) :
    (Polynomial.hasseDeriv l (ascPochhammer R q)).eval (0 : R) = (Nat.stirlingFirst q l : R) := by
  rw [← Polynomial.taylor_coeff, Polynomial.taylor_zero, coeff_ascPochhammer]

omit [Algebra ℚ R] in
private lemma eval_one_hasseDeriv_ascPochhammer (q l : ℕ) :
    (Polynomial.hasseDeriv l (ascPochhammer R q)).eval (1 : R) =
      (Nat.stirlingFirst (q + 1) (l + 1) : R) := by
  rw [← Polynomial.taylor_coeff, Polynomial.taylor_apply, C_1, ← Polynomial.coeff_X_mul,
    ← ascPochhammer_succ_left, coeff_ascPochhammer]

omit [Algebra ℚ R] in
private lemma sum_range_succ_choose_mul (q : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.range (q + 2), ((q + 1).choose j : R) * f j =
      (∑ j ∈ Finset.range (q + 1), (q.choose j : R) * f j) +
        ∑ j ∈ Finset.range (q + 1), (q.choose j : R) * f (j + 1) := by
  rw [show q + 2 = q + 1 + 1 by rfl, Finset.sum_range_succ' _ (q + 1), Finset.sum_range_succ _ q,
    Finset.sum_range_succ' (fun j ↦ (q.choose j : R) * f j) q,
    Finset.sum_range_succ (fun j ↦ (q.choose j : R) * f (j + 1)) q]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
  have hmid : ∑ j ∈ Finset.range q, ((q + 1).choose (j + 1) : R) * f (j + 1) =
      (∑ j ∈ Finset.range q, (q.choose (j + 1) : R) * f (j + 1)) +
        ∑ j ∈ Finset.range q, (q.choose j : R) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  rw [hmid]; ring

/-! ### Second Generalized Recurrence -/

private lemma prop4_1_hasseDeriv_fst (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
          (Polynomial.hasseDeriv l (ascPochhammer R q)).eval x₁ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (x₁ + (q : R)) 1 (x₂ + (q : R)) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k)) := by
  induction q generalizing p₁ with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero,
      ascPochhammer_zero, Polynomial.hasseDeriv_zero', Polynomial.eval_one, mul_one, Nat.cast_zero,
      polyBernoulliBivar_def]
    exact Finset.sum_congr rfl fun l _ ↦ by push_cast; rfl
  | succ q ih =>
    let d : ℕ → R := fun l ↦ (Polynomial.hasseDeriv l (ascPochhammer R q)).eval x₁
    have hpoch : ascPochhammer R (q + 1) = ((X : R[X]) + C (q : R)) * ascPochhammer R q := by
      rw [ascPochhammer_succ_right, map_natCast, mul_comm]
    have hstep : ∀ l ∈ Finset.range (q + 2),
        (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
            (Polynomial.hasseDeriv l (ascPochhammer R (q + 1))).eval x₁ =
          (x₁ + (q : R)) * ((-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ * d l) +
            (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
              (if l = 0 then 0 else d (l - 1)) := fun l _ ↦ by
      rw [hpoch, hasseDeriv_X_add_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      split_ifs
      · simp [d]; ring
      · dsimp only [d]; ring
    have hd_top : d (q + 1) = 0 := by
      simp [d, hasseDeriv_ascPochhammer_eq_zero_of_lt (Nat.lt_succ_self q)]
    have hpart1 : ∑ l ∈ Finset.range (q + 2),
          (x₁ + (q : R)) * ((-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ * d l) =
        (x₁ + (q : R)) * ∑ l ∈ Finset.range (q + 1),
          (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ * d l := by
      rw [show q + 2 = (q + 1) + 1 by rfl, Finset.sum_range_succ, hd_top, mul_zero, mul_zero,
        add_zero, ← Finset.mul_sum]
    have hpart2 : ∑ l ∈ Finset.range (q + 2),
          (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
            (if l = 0 then 0 else d (l - 1)) =
        -∑ l ∈ Finset.range (q + 1),
          (-1 : R) ^ l * polyBernoulliBivar k (p₁ + 1 + l) p₂ x₁ x₂ * d l := by
      rw [show q + 2 = (q + 1) + 1 by rfl, Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [pow_succ, show p₁ + (l + 1) = p₁ + 1 + l by omega]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hpart1, hpart2, ← sub_eq_add_neg]
    dsimp only [d]
    rw [ih p₁, ih (p₁ + 1)]
    let x₁' : R := x₁ + (q : R)
    let x₂' : R := x₂ + (q : R)
    let D : ℕ := p₁ + p₂
    let S : ℕ → ℕ → R := genStirlingSecond (1 : R) x₁' 1 x₂' p₂
    let w : ℕ → R := fun l ↦
      (-1 : R) ^ l * ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k))
    have hmul : ∀ m l : ℕ,
        genStirlingSecond (1 : R) (x₁ + (q : R)) 1 (x₂ + (q : R)) p₂ m l * (-1 : R) ^ l *
            ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k)) =
          S m l * w l := fun _ _ ↦ by dsimp only [S, w, x₁', x₂']; ring
    simp_rw [hmul]
    have hD1 : x₁' * (∑ l ∈ Finset.range (D + 1), S p₁ l * w l) =
        x₁' * S p₁ 0 * w 0 + ∑ l ∈ Finset.range (D + 1), x₁' * S p₁ (l + 1) * w (l + 1) := by
      have hz : S p₁ (D + 1) = 0 := genStirlingSecond_eq_zero_of_lt (by omega : p₁ + p₂ < D + 1)
      rw [Finset.mul_sum, ← add_zero (∑ l ∈ Finset.range (D + 1), _),
        ← (by simp [hz] : x₁' * (S p₁ (D + 1) * w (D + 1)) = 0),
        ← Finset.sum_range_succ (fun l ↦ x₁' * (S p₁ l * w l)) (D + 1), Finset.sum_range_succ']
      simp only [mul_assoc, add_comm]
    have hD2 : ∑ l ∈ Finset.range (p₁ + 1 + p₂ + 1), S (p₁ + 1) l * w l =
        x₁' * S p₁ 0 * w 0 + ∑ l ∈ Finset.range (D + 1),
          (S p₁ l + (((l + 1 : ℕ) : R) + x₁') * S p₁ (l + 1)) * w (l + 1) := by
      rw [show p₁ + 1 + p₂ + 1 = (D + 1) + 1 by omega, Finset.sum_range_succ', add_comm]
      dsimp only [S]
      rw [genStirlingSecond_succ_right_zero]
      exact congrArg (x₁' * _ * w 0 + ·) (Finset.sum_congr rfl fun l _ ↦ by
        rw [genStirlingSecond_succ_right])
    rw [show p₁ + p₂ + 1 = D + 1 by rfl, hD1, hD2, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hshift := genStirlingSecond_add_one x₁' x₂' p₂ p₁ l
    have hx₁ : x₁' + 1 = x₁ + ((q + 1 : ℕ) : R) := by simp [x₁', add_assoc]
    have hx₂ : x₂' + 1 = x₂ + ((q + 1 : ℕ) : R) := by simp [x₂', add_assoc]
    rw [hx₁, hx₂] at hshift
    dsimp only [S, w]
    rw [hshift, pow_succ, show l + 1 + q = l + (q + 1) by omega]; ring

/-- First half of the second generalized recurrence for bi-variate poly-Bernoulli polynomials,
expressing the rising-factorial differential sum in $x_1$ via shifted generalized Stirling numbers
of the second kind. -/
theorem prop4_1_fst (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
            (Polynomial.derivative^[l] (∏ i ∈ Finset.range q, ((X : R[X]) + C (i : R)))).eval x₁) =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (x₁ + (q : R)) 1 (x₂ + (q : R)) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k)) := by
  simp_rw [← ascPochhammer_eq_prod_range, inv_factorial_mul_eval_iterate_derivative]
  exact prop4_1_hasseDeriv_fst k p₁ p₂ q x₁ x₂

/-- Second half of the second generalized recurrence for bi-variate poly-Bernoulli polynomials,
expressing the rising-factorial differential sum in $x_2$ via shifted generalized Stirling numbers
of the second kind. -/
theorem prop4_1_snd (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
            (Polynomial.derivative^[l] (∏ i ∈ Finset.range q, ((X : R[X]) + C (i : R)))).eval x₂) =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (x₁ + (q : R)) 1 (x₂ + (q : R)) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k)) := by
  rw [Finset.sum_congr rfl (fun l _ ↦ by rw [polyBernoulliBivar_swap k p₁ (p₂ + l) x₁ x₂]),
    prop4_1_fst k p₂ p₁ q x₂ x₁, Nat.add_comm p₂ p₁]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [genStirlingSecond_swap]

/-- Second generalized recurrence for bi-variate poly-Bernoulli polynomials, equating the scaled
iterated-derivative sums of $\prod_{i=0}^{q-1} (x + i)$ in $x_1$ and in $x_2$ to the shifted
generalized Stirling sum. -/
theorem prop4_1 (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
            (Polynomial.derivative^[l] (∏ i ∈ Finset.range q, ((X : R[X]) + C (i : R)))).eval x₁) =
      ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
            (Polynomial.derivative^[l]
              (∏ i ∈ Finset.range q, ((X : R[X]) + C (i : R)))).eval x₂)) ∧
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
            (Polynomial.derivative^[l] (∏ i ∈ Finset.range q, ((X : R[X]) + C (i : R)))).eval x₂) =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (x₁ + (q : R)) 1 (x₂ + (q : R)) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k))) :=
  ⟨(prop4_1_fst k p₁ p₂ q x₁ x₂).trans (prop4_1_snd k p₁ p₂ q x₁ x₂).symm,
    prop4_1_snd k p₁ p₂ q x₁ x₂⟩

/-- Hasse-derivative formulation of the second generalized recurrence in terms of
`Polynomial.hasseDeriv` applied to `ascPochhammer`. -/
theorem prop4_1_hasseDeriv (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ *
          (Polynomial.hasseDeriv l (ascPochhammer R q)).eval x₁ =
      ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ *
          (Polynomial.hasseDeriv l (ascPochhammer R q)).eval x₂) ∧
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ *
          (Polynomial.hasseDeriv l (ascPochhammer R q)).eval x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (x₁ + (q : R)) 1 (x₂ + (q : R)) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k))) := by
  have h := prop4_1 k p₁ p₂ q x₁ x₂
  simp_rw [← ascPochhammer_eq_prod_range, inv_factorial_mul_eval_iterate_derivative] at h
  exact h

/-! ### Specializations at `(0, 1)` and `(1, 0)` -/

/-- Specialization of the second generalized recurrence at $(x_1, x_2) = (0, 1)$, expressed via
unsigned Stirling numbers of the first kind `Nat.stirlingFirst`. -/
theorem prop4_1_zero_one (k : ℤ) (p₁ p₂ q : ℕ) :
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * (Nat.stirlingFirst q l : R) * polyBernoulliBivar k (p₁ + l) p₂ 0 1 =
      ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          polyBernoulliBivar k p₁ (p₂ + l) 0 1) ∧
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          polyBernoulliBivar k p₁ (p₂ + l) 0 1 =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (q : R) 1 ((q : R) + 1) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k))) := by
  have h := prop4_1_hasseDeriv (R := R) k p₁ p₂ q 0 1
  simp only [eval_zero_hasseDeriv_ascPochhammer, eval_one_hasseDeriv_ascPochhammer, zero_add,
    add_comm (1 : R) (q : R)] at h
  have hcomm (f g : ℕ → R) : ∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * f l * g l =
      ∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * g l * f l :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨(hcomm _ _).trans (h.1.trans (hcomm _ _)), (hcomm _ _).trans h.2⟩

/-- Explicit expansion of the $(x_1, x_2) = (0, 1)$ second generalized recurrence in terms of
poly-Bernoulli numbers, unsigned Stirling numbers of the first kind, and Stirling numbers of the
second kind. -/
theorem prop4_1_zero_one_explicit (k : ℤ) (p₁ p₂ q : ℕ) :
    (∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * (Nat.stirlingFirst q l : R) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * algebraMap ℚ R (polyBernoulliNum k (p₁ + l + j₂)) =
      ∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            ((p₂ + l).choose j₂ : R) * algebraMap ℚ R (polyBernoulliNum k (p₁ + j₂))) ∧
    (∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            ((p₂ + l).choose j₂ : R) * algebraMap ℚ R (polyBernoulliNum k (p₁ + j₂)) =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1), ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (q : R) ^ (p₁ - j₁) *
            ((q : R) + 1) ^ (p₂ - j₂) * (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l *
            ((l + q).factorial : R) * algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k))) := by
  have h := prop4_1_zero_one (R := R) k p₁ p₂ q
  simp only [polyBernoulliBivar_zero_fst, one_pow, mul_one] at h
  refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun l _ ↦ ?_)⟩
  rw [genStirlingSecond_eq_sum_stirlingSecond]
  simp_rw [Finset.sum_mul]

/-- Order-$1$ specialization of the $(0, 1)$ second generalized recurrence, enriched via Carlitz's
identity relating $B_{p_1, p_2}^{(1)}(0, 1)$ and $B_{p_1, p_2}^{(1)}(1, 0)$. -/
theorem prop4_1_zero_one_order_one (p₁ p₂ q : ℕ) :
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * (Nat.stirlingFirst q l : R) * polyBernoulliBivar 1 (p₁ + l) p₂ 0 1 =
      (-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1),
        (Nat.stirlingFirst q l : R) * polyBernoulliBivar 1 (p₁ + l) p₂ 1 0) ∧
    ((-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1),
        (Nat.stirlingFirst q l : R) * polyBernoulliBivar 1 (p₁ + l) p₂ 1 0 =
      ∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          polyBernoulliBivar 1 p₁ (p₂ + l) 0 1) ∧
    (∑ l ∈ Finset.range (q + 1),
        (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          polyBernoulliBivar 1 p₁ (p₂ + l) 0 1 =
      (-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1),
        (Nat.stirlingFirst (q + 1) (l + 1) : R) * polyBernoulliBivar 1 p₁ (p₂ + l) 1 0) ∧
    ((-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1),
        (Nat.stirlingFirst (q + 1) (l + 1) : R) * polyBernoulliBivar 1 p₁ (p₂ + l) 1 0 =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) (q : R) 1 ((q : R) + 1) p₂ p₁ l * (-1 : R) ^ l *
          ((l + q).factorial : R) * algebraMap ℚ R (1 / ((l + q + 1 : ℕ) : ℚ))) := by
  have h := prop4_1_zero_one (R := R) 1 p₁ p₂ q
  simp only [zpow_one] at h
  have hcarlitz : ∀ (c : ℕ → R) (a b : ℕ → ℕ), (∀ l, a l + b l = p₁ + p₂ + l) →
      ∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * c l * polyBernoulliBivar 1 (a l) (b l) 0 1 =
        (-1 : R) ^ (p₁ + p₂) *
          ∑ l ∈ Finset.range (q + 1), c l * polyBernoulliBivar 1 (a l) (b l) 1 0 := by
    intro c a b hab
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [polyBernoulliBivar_one_zero_eq, hab l]
    have hpow : (-1 : R) ^ (p₁ + p₂) * (-1 : R) ^ (p₁ + p₂ + l) = (-1 : R) ^ l := by
      rw [← pow_add, show p₁ + p₂ + (p₁ + p₂ + l) = 2 * (p₁ + p₂) + l by omega, pow_add, pow_mul]
      norm_num
    rw [← hpow]; ring
  have h12 := hcarlitz (fun l ↦ (Nat.stirlingFirst q l : R)) (fun l ↦ p₁ + l) (fun _ ↦ p₂)
    (fun _ ↦ by omega)
  have h34 := hcarlitz (fun l ↦ (Nat.stirlingFirst (q + 1) (l + 1) : R)) (fun _ ↦ p₁)
    (fun l ↦ p₂ + l) (fun _ ↦ by omega)
  exact ⟨h12, h12.symm.trans h.1, h34, h34.symm.trans h.2⟩

/-- Explicit classical Bernoulli-number expansion of the order-$1$ specialization of the second
generalized recurrence at $(0, 1)$ and $(1, 0)$. -/
theorem prop4_1_zero_one_order_one_explicit (p₁ p₂ q : ℕ) :
    (∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * (Nat.stirlingFirst q l : R) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + l + j₂)) =
      (-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1), (Nat.stirlingFirst q l : R) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂))) ∧
    ((-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1), (Nat.stirlingFirst q l : R) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂)) =
      ∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            ((p₂ + l).choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂))) ∧
    (∑ l ∈ Finset.range (q + 1), (-1 : R) ^ l * (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            ((p₂ + l).choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂)) =
      (-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1), (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          ∑ j₁ ∈ Finset.range (p₁ + 1),
            (p₁.choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂ + l))) ∧
    ((-1 : R) ^ (p₁ + p₂) * ∑ l ∈ Finset.range (q + 1), (Nat.stirlingFirst (q + 1) (l + 1) : R) *
          ∑ j₁ ∈ Finset.range (p₁ + 1),
            (p₁.choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂ + l)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1), ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (q : R) ^ (p₁ - j₁) *
            ((q : R) + 1) ^ (p₂ - j₂) * (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l *
            ((l + q).factorial : R) * algebraMap ℚ R (1 / ((l + q + 1 : ℕ) : ℚ))) := by
  have h := prop4_1_zero_one_order_one (R := R) p₁ p₂ q
  have hexp := (prop4_1_zero_one_explicit (R := R) 1 p₁ p₂ q).2
  simp only [polyBernoulliBivar_zero_fst, polyBernoulliBivar_zero_snd, one_pow, mul_one,
    polyBernoulliNum_one_left, zpow_one] at h hexp
  have hadd : ∀ l j₁ : ℕ, j₁ + (p₂ + l) = j₁ + p₂ + l := fun _ _ ↦ by omega
  simp_rw [hadd] at h
  refine ⟨h.1, h.2.1, h.2.2.1, (h.2.2.1.symm.trans hexp).trans ?_⟩
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hj₁p : j₁ ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
  have hj₂p : j₂ ≤ p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
  have hlt : j₁ + j₂ < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero]; ring

/-! ### Difference Identity and Binomial Index-Shift Identities -/

/-- Adjacent index-difference relation for bi-variate poly-Bernoulli polynomials:
$B_{p_1, p_2 + 1}^{(k)}(x_1, x_2) - B_{p_1 + 1, p_2}^{(k)}(x_1, x_2) =
(x_2 - x_1)\, B_{p_1, p_2}^{(k)}(x_1, x_2)$, obtained as the $q = 1$ specialization of the second
generalized recurrence. -/
theorem polyBernoulliBivar_succ_snd_sub_succ_fst (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂ - polyBernoulliBivar k (p₁ + 1) p₂ x₁ x₂ =
      (x₂ - x₁) * polyBernoulliBivar k p₁ p₂ x₁ x₂ := by
  have h := (prop4_1_hasseDeriv k p₁ p₂ 1 x₁ x₂).1
  rw [show 1 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [ascPochhammer_one, Polynomial.hasseDeriv_zero', Polynomial.hasseDeriv_one',
    Polynomial.derivative_X, Polynomial.eval_X, Polynomial.eval_one, pow_zero, pow_one, one_mul,
    mul_one, add_zero] at h
  linear_combination h

/-- Alternating binomial index-shift identity for bi-variate poly-Bernoulli polynomials:
$\sum_{j=0}^q \binom{q}{j} (-1)^j B_{p_1 + j, p_2 + q - j}^{(k)}(x_1, x_2) =
(x_2 - x_1)^q B_{p_1, p_2}^{(k)}(x_1, x_2)$. -/
theorem sum_choose_neg_one_pow_polyBernoulliBivar (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (-1 : R) ^ j * polyBernoulliBivar k (p₁ + j) (p₂ + q - j) x₁ x₂ =
      (x₂ - x₁) ^ q * polyBernoulliBivar k p₁ p₂ x₁ x₂ := by
  induction q generalizing p₁ p₂ with
  | zero => simp
  | succ q ih =>
    have hpas := sum_range_succ_choose_mul (R := R) q
      (fun j ↦ (-1 : R) ^ j * polyBernoulliBivar k (p₁ + j) (p₂ + (q + 1) - j) x₁ x₂)
    simp_rw [← mul_assoc] at hpas
    rw [hpas, pow_succ, mul_assoc, ← polyBernoulliBivar_succ_snd_sub_succ_fst, mul_sub,
      sub_eq_add_neg, ← ih p₁ (p₂ + 1), ← ih (p₁ + 1) p₂, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show p₂ + (q + 1) - j = p₂ + 1 + q - j by omega]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_succ, show p₁ + (j + 1) = p₁ + 1 + j by omega,
          show p₂ + (q + 1) - (j + 1) = p₂ + q - j by omega]; ring

/-- Binomial difference-power index-shift identity for bi-variate poly-Bernoulli polynomials:
$\sum_{j=0}^q \binom{q}{j} (x_2 - x_1)^j B_{p_1 + q - j, p_2}^{(k)}(x_1, x_2) =
B_{p_1, p_2 + q}^{(k)}(x_1, x_2)$. -/
theorem sum_choose_sub_pow_polyBernoulliBivar (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (x₂ - x₁) ^ j * polyBernoulliBivar k (p₁ + q - j) p₂ x₁ x₂ =
      polyBernoulliBivar k p₁ (p₂ + q) x₁ x₂ := by
  induction q generalizing p₁ with
  | zero => simp
  | succ q ih =>
    have hpas := sum_range_succ_choose_mul (R := R) q
      (fun j ↦ (x₂ - x₁) ^ j * polyBernoulliBivar k (p₁ + (q + 1) - j) p₂ x₁ x₂)
    simp_rw [← mul_assoc] at hpas
    have hsub : polyBernoulliBivar k p₁ (p₂ + (q + 1)) x₁ x₂ =
        polyBernoulliBivar k (p₁ + 1) (p₂ + q) x₁ x₂ +
          (x₂ - x₁) * polyBernoulliBivar k p₁ (p₂ + q) x₁ x₂ := by
      rw [show p₂ + (q + 1) = p₂ + q + 1 by omega]
      linear_combination polyBernoulliBivar_succ_snd_sub_succ_fst k p₁ (p₂ + q) x₁ x₂
    rw [hpas, hsub, ← ih (p₁ + 1), ← ih p₁, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show p₁ + (q + 1) - j = p₁ + 1 + q - j by omega]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_succ, show p₁ + (q + 1) - (j + 1) = p₁ + q - j by omega]; ring

/-- Combined binomial index-shift proposition pairing the alternating sum identity and the
difference-power sum identity for bi-variate poly-Bernoulli polynomials. -/
theorem prop_index_shift_bivar (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (-1 : R) ^ j * polyBernoulliBivar k (p₁ + j) (p₂ + q - j) x₁ x₂ =
      (x₂ - x₁) ^ q * polyBernoulliBivar k p₁ p₂ x₁ x₂) ∧
    (∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (x₂ - x₁) ^ j * polyBernoulliBivar k (p₁ + q - j) p₂ x₁ x₂ =
      polyBernoulliBivar k p₁ (p₂ + q) x₁ x₂) :=
  ⟨sum_choose_neg_one_pow_polyBernoulliBivar k p₁ p₂ q x₁ x₂,
    sum_choose_sub_pow_polyBernoulliBivar k p₁ p₂ q x₁ x₂⟩

/-- Reduction of the difference-power index-shift identity at $p_1 = 0$ to univariate
poly-Bernoulli polynomials:
$\sum_{j=0}^q \binom{q}{j} (x_2 - x_1)^j B_{q - j, p_2}^{(k)}(x_1, x_2) = B_{p_2 + q}^{(k)}(x_2)$.
-/
theorem sum_choose_sub_pow_polyBernoulliBivar_zero_fst (k : ℤ) (p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (x₂ - x₁) ^ j * polyBernoulliBivar k (q - j) p₂ x₁ x₂ =
      polyBernoulliUni k (p₂ + q) x₂ := by
  simpa [polyBernoulliBivar_zero_left_idx] using
    sum_choose_sub_pow_polyBernoulliBivar k 0 p₂ q x₁ x₂

/-- Addition formula for univariate poly-Bernoulli polynomials recovered from the $p_1 = p_2 = 0$
specialization of the binomial index-shift identity:
$\sum_{j=0}^q \binom{q}{j} (x_2 - x_1)^{q - j} B_j^{(k)}(x_1) = B_q^{(k)}(x_2)$. -/
theorem sum_choose_sub_pow_polyBernoulliUni_via_index_shift (k : ℤ) (q : ℕ) (x₁ x₂ : R) :
    ∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (x₂ - x₁) ^ (q - j) * polyBernoulliUni k j x₁ =
      polyBernoulliUni k q x₂ := by
  have h := sum_choose_sub_pow_polyBernoulliBivar_zero_fst k 0 q x₁ x₂
  simp only [polyBernoulliBivar_zero_right, zero_add] at h
  rw [← h, ← Finset.sum_range_reflect
    (fun j ↦ (q.choose j : R) * (x₂ - x₁) ^ j * polyBernoulliUni k (q - j) x₁) (q + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show q + 1 - 1 - j = q - j by omega, show q - (q - j) = j by omega, Nat.choose_symm hjq]

/-- Constant-power reduction of the alternating binomial index-shift identity at $p_1 = p_2 = 0$:
$\sum_{j=0}^q \binom{q}{j} (-1)^j B_{j, q - j}^{(k)}(x_1, x_2) = (x_2 - x_1)^q$. -/
theorem sum_choose_neg_one_pow_polyBernoulliBivar_zero_zero (k : ℤ) (q : ℕ) (x₁ x₂ : R) :
    ∑ j ∈ Finset.range (q + 1),
        (q.choose j : R) * (-1 : R) ^ j * polyBernoulliBivar k j (q - j) x₁ x₂ =
      (x₂ - x₁) ^ q := by
  simpa [polyBernoulliBivar_zero_zero] using
    sum_choose_neg_one_pow_polyBernoulliBivar k 0 0 q x₁ x₂

end AlgebraicIdentities

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rational evaluations confirming `prop4_1`, `prop4_1_zero_one`,
`prop4_1_zero_one_order_one`, `polyBernoulliBivar_succ_snd_sub_succ_fst`,
`sum_choose_neg_one_pow_polyBernoulliBivar`, and `sum_choose_sub_pow_polyBernoulliBivar` on
non-degenerate parameters. -/
theorem exists_secondRecurrence_nonvacuous_witness :
    (∑ l ∈ Finset.range 3,
        (-1 : ℚ) ^ l * (Nat.stirlingFirst 2 l : ℚ) * polyBernoulliBivar 1 (1 + l) 1 0 1 = -1 / 5) ∧
    (∑ l ∈ Finset.range 3,
        (-1 : ℚ) ^ l * (Nat.stirlingFirst 3 (l + 1) : ℚ) * polyBernoulliBivar 1 1 (1 + l) 0 1 =
      -1 / 5) ∧
    ((-1 : ℚ) ^ (1 + 1) *
        ∑ l ∈ Finset.range 3, (Nat.stirlingFirst 2 l : ℚ) * polyBernoulliBivar 1 (1 + l) 1 1 0 =
      -1 / 5) ∧
    (∑ l ∈ Finset.range 2,
        (-1 : ℚ) ^ l * polyBernoulliBivar 1 (1 + l) 1 1 3 *
          (algebraMap ℚ ℚ (1 / (l.factorial : ℚ)) *
            (Polynomial.derivative^[l] (∏ i ∈ Finset.range 1, ((X : ℚ[X]) + C (i : ℚ)))).eval 1) =
      5 / 6) ∧
    polyBernoulliBivar 1 1 2 (1 : ℚ) 3 - polyBernoulliBivar 1 2 1 1 3 = 7 / 3 ∧
    (∑ j ∈ Finset.range 3,
        ((2 : ℕ).choose j : ℚ) * (-1 : ℚ) ^ j * polyBernoulliBivar 1 (1 + j) (1 + 2 - j) 1 3 =
      14 / 3) ∧
    (∑ j ∈ Finset.range 2,
        ((1 : ℕ).choose j : ℚ) * (3 - 1 : ℚ) ^ j * polyBernoulliBivar 1 (1 + 1 - j) 1 1 3 =
      8 / 3) := by
  have hz1 := prop4_1_zero_one (R := ℚ) 1 1 1 2
  have ho1 := prop4_1_zero_one_order_one (R := ℚ) 1 1 2
  have hgsn : ∑ l ∈ Finset.range (1 + 1 + 1),
        genStirlingSecond (1 : ℚ) (2 : ℕ) 1 ((2 : ℕ) + 1) 1 1 l * (-1 : ℚ) ^ l *
          ((l + 2).factorial : ℚ) * algebraMap ℚ ℚ (1 / (((l + 2 + 1 : ℕ) : ℚ) ^ (1 : ℤ))) =
      -1 / 5 := by
    rw [show 1 + 1 + 1 = 3 by rfl, show ((2 : ℕ) : ℚ) = 2 by norm_num,
      show (2 : ℚ) + 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hs0 : genStirlingSecond (1 : ℚ) 2 1 3 1 1 0 = 6 := by simp; norm_num
    have hs1 : genStirlingSecond (1 : ℚ) 2 1 3 1 1 1 = 6 := by
      rw [genStirlingSecond_one_one_right]; norm_num
    have hs2 : genStirlingSecond (1 : ℚ) 2 1 3 1 1 2 = 1 := genStirlingSecond_one_add 2 3 1 1
    rw [hs0, hs1, hs2]; norm_num [Nat.factorial]
  have hb11 : polyBernoulliBivar 1 1 1 (1 : ℚ) 3 = 7 / 6 := by
    rw [polyBernoulliBivar_one_one]; norm_num
  have hb12 : polyBernoulliBivar 1 1 2 (1 : ℚ) 3 = 8 / 3 := by
    rw [polyBernoulliBivar_one_two]; norm_num
  have hp1 := (prop4_1 (R := ℚ) 1 1 1 1 1 3).1
  have hdiff := polyBernoulliBivar_succ_snd_sub_succ_fst (R := ℚ) 1 1 1 1 3
  have hs_alt := sum_choose_neg_one_pow_polyBernoulliBivar (R := ℚ) 1 1 1 2 1 3
  have hs_sub := sum_choose_sub_pow_polyBernoulliBivar (R := ℚ) 1 1 1 1 1 3
  refine ⟨hz1.1.trans (hz1.2.trans hgsn), hz1.2.trans hgsn,
    ho1.1.symm.trans (hz1.1.trans (hz1.2.trans hgsn)), ?_, ?_, ?_, ?_⟩
  · rw [hp1, Finset.sum_range_succ, Finset.sum_range_one, Finset.prod_range_one]
    simp only [Nat.cast_zero, map_zero, add_zero, Function.iterate_zero, id_eq,
      Function.iterate_one, Polynomial.derivative_X, Polynomial.eval_X, Polynomial.eval_one,
      hb11, hb12]
    norm_num
  · rw [hdiff, hb11]; norm_num
  · rw [hs_alt, hb11]; norm_num
  · rw [hs_sub, hb12]

end Witnesses

end Papers.arxiv_2211_09278
