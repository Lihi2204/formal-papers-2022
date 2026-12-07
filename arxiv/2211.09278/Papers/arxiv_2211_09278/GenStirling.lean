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

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin

import PaperLib.Algebra.Polynomial.FiniteDifference
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Generalized Stirling Numbers of the Second Kind

This module formalizes the bivariate, univariate, and $n$-variable generalized Stirling numbers of
the second kind (GSN) over arbitrary commutative $\mathbb{Q}$-algebras $R$, following Section 1 and
the multivariate definition in Section 4 of Claudio Pita-Ruiz,
*On bi-variate poly-Bernoulli polynomials* (`arXiv:2211.09278v2`).

## Main declarations

- `Papers.arxiv_2211_09278.genStirlingSecond`,
  `Papers.arxiv_2211_09278.intGenStirlingSecond`: bivariate GSN
  $S_{a_1, b_1}^{a_2, b_2, p_2}(p_1, k)$ over any commutative $\mathbb{Q}$-algebra $R$, with
  `ℕ`-indexed and `ℤ`-indexed interfaces, boundary vanishing for `k < 0` and `p₁ + p₂ < k`, and
  argument-swap symmetry.
- `Papers.arxiv_2211_09278.pow_mul_pow_eq_sum_genStirlingSecond`,
  `Papers.arxiv_2211_09278.genStirlingSecond_unique`: the defining binomial expansion
  $(a_1 n + b_1)^{p_1}(a_2 n + b_2)^{p_2} =
  \sum_{k=0}^{p_1 + p_2} k!\, S_{a_1,b_1}^{a_2,b_2,p_2}(p_1, k) \binom{n}{k}$,
  its falling-Pochhammer polynomial lift, and uniqueness.
- `Papers.arxiv_2211_09278.uniGenStirlingSecond`,
  `Papers.arxiv_2211_09278.uniGenStirlingSecond_one_zero`,
  `Papers.arxiv_2211_09278.uniGenStirlingSecond_one_one`,
  `Papers.arxiv_2211_09278.uniGenStirlingSecond_one_two`: univariate GSN $S_{a, b}(p, k)$ and
  identifications with standard Stirling numbers $S(p, k)$.
- `Papers.arxiv_2211_09278.genStirlingSecond_shift`,
  `Papers.arxiv_2211_09278.factorial_mul_genStirlingSecond_eq_sum_stirlingSecond`,
  `Papers.arxiv_2211_09278.genStirlingSecond_eq_sum_stirlingFirst_stirlingSecond`,
  `Papers.arxiv_2211_09278.genStirlingSecond_add_one`,
  `Papers.arxiv_2211_09278.genStirlingSecond_succ_right`,
  `Papers.arxiv_2211_09278.intGenStirlingSecond_succ_right`: shift formulas, expansions via
  Stirling numbers of the first and second kinds, unit-shift identity, and triangular recurrence.
- `Papers.arxiv_2211_09278.multiGenStirlingSecond`,
  `Papers.arxiv_2211_09278.prod_add_pow_eq_sum_multiGenStirlingSecond`,
  `Papers.arxiv_2211_09278.multiGenStirlingSecond_eq_sum_stirlingSecond`,
  `Papers.arxiv_2211_09278.multiGenStirlingSecond_fin_two`: $n$-variable GSN
  $S_{1, x_1}^{(1, x_2, p_2), \dots, (1, x_n, p_n)}(p_1, k)$, expansion of
  $\prod_{i} (m + x_i)^{p_i}$, standard Stirling expansion, and $n = 2$ specialization.

## Source correspondence

Source file: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v2`):

- Section 1, `\eqref{1.031}`–`\eqref{1.032}`: `genStirlingSecond`, `intGenStirlingSecond`,
  `genStirlingSecond_eq_zero_of_lt`, `pow_mul_pow_eq_sum_genStirlingSecond`,
  `genStirlingSecond_unique`.
- Section 1, `\eqref{1.033}` and `S_{a,b}^{a,b,p_2}`: `uniGenStirlingSecond`,
  `uniGenStirlingSecond_eq_sum`, `genStirlingSecond_self_params`,
  `uniGenStirlingSecond_one_zero`.
- Section 1, `\eqref{1.2}` and `\eqref{1.201}`: `uniGenStirlingSecond_one_one`,
  `uniGenStirlingSecond_one_two`.
- Section 1, `\eqref{1.3}` and boundary values: `genStirlingSecond_zero`,
  `genStirlingSecond_one_zero_right`, `genStirlingSecond_one`, `genStirlingSecond_one_one_right`,
  `genStirlingSecond_add`, `genStirlingSecond_one_add`.
- Section 1, `\eqref{1.4}`: `genStirlingSecond_shift_general`, `genStirlingSecond_shift`.
- Section 1, `\eqref{1.5}`: `factorial_mul_genStirlingSecond_eq_sum_stirlingSecond`,
  `genStirlingSecond_eq_sum_stirlingSecond`.
- Section 1, `\eqref{1.6}`: `genStirlingSecond_eq_sum_stirlingFirst_stirlingSecond`.
- Section 1, `\eqref{1.7}`: `genStirlingSecond_add_one_general`, `genStirlingSecond_add_one`.
- Section 1, `\eqref{1.8}`: `genStirlingSecond_succ_right_general`,
  `genStirlingSecond_succ_right`, `intGenStirlingSecond_succ_right`.
- Section 4, L937–943: `multiGenStirlingSecond`, `multiGenStirlingSecond_eq_zero_of_lt`,
  `prod_add_pow_eq_sum_multiGenStirlingSecond`, `multiGenStirlingSecond_eq_sum_stirlingSecond`,
  `multiGenStirlingSecond_fin_two`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

section CommRingHelpers

variable {R : Type*} [CommRing R]

private lemma alternating_sum_choose_mul_choose_ring (n r : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k - r) * (n.choose k : R) * (k.choose r : R) =
      if r = n then 1 else 0 := by
  rcases le_or_gt r n with hrn | hnr
  · rw [(by omega : n + 1 = r + (n - r + 1)), Finset.sum_range_add]
    have hlow :
        ∑ k ∈ Finset.range r, (-1 : R) ^ (k - r) * (n.choose k : R) * (k.choose r : R) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
    rw [hlow, zero_add]
    have hrewrite :
        ∑ i ∈ Finset.range (n - r + 1),
            (-1 : R) ^ (r + i - r) * (n.choose (r + i) : R) * ((r + i).choose r : R) =
          (n.choose r : R) * ∑ i ∈ Finset.range (n - r + 1),
            (-1 : R) ^ i * (1 : R) ^ (n - r - i) * ((n - r).choose i : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcm : n.choose (r + i) * (r + i).choose r = n.choose r * (n - r).choose i := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right r i) (n := n)
      rw [Nat.add_sub_cancel_left, mul_assoc, ← Nat.cast_mul, hcm, Nat.cast_mul, one_pow, mul_one]
      ring
    rw [hrewrite, ← add_pow (-1 : R) (1 : R) (n - r)]
    rcases eq_or_ne r n with rfl | hrne
    · simp
    · simp [hrne, zero_pow (by omega : n - r ≠ 0)]
  · rw [ite_eq_right (fun h ↦ absurd h hnr.ne')]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnr
    rw [Nat.choose_eq_zero_of_lt hkr, Nat.cast_zero, mul_zero]

private lemma binomial_inversion (f : ℕ → R) (n : ℕ) :
    f n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) *
          ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (k - j) := by
  have href : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (k - j)) =
        ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ (k - i) * (k.choose i : R) * f i := by
    intro k
    rw [← Finset.sum_range_reflect (fun i ↦ (-1 : R) ^ (k - i) * (k.choose i : R) * f i) (k + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - 1 - j = k - j := by omega
    rw [hsub, Nat.sub_sub_self hjk, Nat.choose_symm hjk]
  have hext : ∀ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (k + 1), (-1 : R) ^ (k - i) * (k.choose i : R) * f i) =
        ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (k - i) * (k.choose i : R) * f i := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    have hki : k < i := by simp only [Finset.mem_range, not_lt] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hki, Nat.cast_zero, mul_zero, zero_mul]
  symm
  calc
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) *
          ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (k - j)
        = ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) *
              ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (k - i) * (k.choose i : R) * f i := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [href k, hext k hk]
    _ = ∑ i ∈ Finset.range (n + 1), f i *
          ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k - i) * (n.choose k : R) * (k.choose i : R) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    _ = ∑ i ∈ Finset.range (n + 1), f i * (if i = n then (1 : R) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [alternating_sum_choose_mul_choose_ring]
    _ = f n := by simp [Finset.sum_ite_eq']

private lemma poly_alternating_sum_eq_backwardDiff (P : R[X]) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) =
      (backwardDiff (1 : R))^[k] P.eval (k : R) := by
  rw [backwardDiff_iter_eq_sum_range_ring]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mul_one, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma poly_alternating_sum_eq_zero_of_natDegree_lt {P : R[X]} {k : ℕ}
    (hP : P.natDegree < k) :
    (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) =
      0 := by
  rw [poly_alternating_sum_eq_backwardDiff]
  exact Polynomial.backwardDiff_iter_eval_eq_zero_of_natDegree_lt hP (k : R)

private lemma poly_eval_eq_sum_alternating (P : R[X]) {D : ℕ} (hD : P.natDegree ≤ D) (m : ℕ) :
    P.eval (m : R) =
      ∑ k ∈ Finset.range (D + 1),
        (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
          (m.choose k : R) := by
  have hinv := binomial_inversion (fun j ↦ P.eval (j : R)) m
  have h1 :
      ∑ k ∈ Finset.range (m + 1),
          (m.choose k : R) *
            ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R) =
        ∑ k ∈ Finset.range (max m D + 1),
          (∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
            (m.choose k : R) := by
    rw [Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero]
  have h2 :
      ∑ k ∈ Finset.range (D + 1),
          (∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
            (m.choose k : R) =
        ∑ k ∈ Finset.range (max m D + 1),
          (∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
            (m.choose k : R) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    have hDk : D < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [poly_alternating_sum_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD hDk), zero_mul]
  exact hinv.trans (h1.trans h2.symm)

private lemma descPochhammer_eval_natCast (k m : ℕ) :
    (descPochhammer R k).eval (m : R) = (k.factorial : R) * (m.choose k : R) := by
  have heq : (descPochhammer R k).eval (m : R) = (m.descFactorial k : R) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, ih]
      rcases le_or_gt (k + 1) m with hkm | hmk
      · have hle : k ≤ m := by omega
        rw [← Nat.cast_sub hle, ← Nat.cast_mul, mul_comm, Nat.descFactorial_succ]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk, Nat.cast_zero]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmk) with rfl | hlt
        · simp
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
  rw [heq, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma backwardDiff_iter_comp_add_one (f : R → R) (k : ℕ) (m : R) :
    (backwardDiff (1 : R))^[k] (fun r ↦ f (r + 1)) m =
      (backwardDiff (1 : R))^[k] f (m + 1) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have hstep : backwardDiff (1 : R) (fun r ↦ f (r + 1)) =
        fun r ↦ backwardDiff (1 : R) f (r + 1) := by
      ext r
      simp [backwardDiff_apply]
    rw [Function.iterate_succ_apply, hstep, ih, ← Function.iterate_succ_apply]

private lemma coeff_mul_add_of_natDegree_le {P Q : R[X]} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext h (by omega))) with him | hmi
    · have hnj : n < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hnj), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hmi), zero_mul]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr rfl)

end CommRingHelpers

section AlgebraHelpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma factorial_mul_inv_algebraMap (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

private lemma inv_algebraMap_mul_factorial (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
  rw [mul_comm, factorial_mul_inv_algebraMap]

private lemma eq_of_factorial_mul_eq (k : ℕ) {x y : R}
    (h : (k.factorial : R) * x = (k.factorial : R) * y) : x = y := by
  have h' := congrArg (algebraMap ℚ R (1 / (k.factorial : ℚ)) * ·) h
  rwa [← mul_assoc, ← mul_assoc, inv_algebraMap_mul_factorial, one_mul, one_mul] at h'

private lemma poly_eq_zero_of_eval_nat_eq_zero {F : R[X]} (hF : ∀ m : ℕ, F.eval (m : R) = 0) :
    F = 0 := by
  by_contra hne
  have hlead : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hdiff : (F.natDegree.factorial : R) * F.leadingCoeff =
      (backwardDiff (1 : R))^[F.natDegree] F.eval (F.natDegree : R) :=
    (Polynomial.backwardDiff_iter_natDegree_eval F (F.natDegree : R)).symm
  have hzero : (backwardDiff (1 : R))^[F.natDegree] F.eval (F.natDegree : R) = 0 := by
    rw [← poly_alternating_sum_eq_backwardDiff]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hF (F.natDegree - j), mul_zero]
  rw [hzero] at hdiff
  exact hlead (eq_of_factorial_mul_eq F.natDegree (by simpa using hdiff))

private lemma poly_eq_sum_descPochhammer (P : R[X]) {D : ℕ} (hD : P.natDegree ≤ D) :
    P =
      ∑ k ∈ Finset.range (D + 1),
        C (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
          descPochhammer R k := by
  symm
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_eval_nat_eq_zero fun m ↦ ?_
  rw [eval_sub, eval_finsetSum, poly_eval_eq_sum_alternating P hD m]
  have heval :
      (∑ k ∈ Finset.range (D + 1),
          (C (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              ∑ j ∈ Finset.range (k + 1),
                (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
            descPochhammer R k).eval (m : R)) =
        ∑ k ∈ Finset.range (D + 1),
          (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)) *
            (m.choose k : R) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let s := ∑ j ∈ Finset.range (k + 1),
      (-1 : R) ^ j * (k.choose j : R) * P.eval ((k - j : ℕ) : R)
    rw [eval_mul, eval_C, descPochhammer_eval_natCast]
    calc
      algebraMap ℚ R (1 / (k.factorial : ℚ)) * s * ((k.factorial : R) * (m.choose k : R))
          = (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) * s *
              (m.choose k : R) := by ring
      _ = s * (m.choose k : R) := by rw [inv_algebraMap_mul_factorial, one_mul]
  rw [heval, sub_self]

private lemma coeff_unique_of_eval_eq_sum (f c : ℕ → R) (D : ℕ)
    (hf : ∀ m : ℕ,
      f m = ∑ k ∈ Finset.range (D + 1), (k.factorial : R) * c k * (m.choose k : R))
    (k : ℕ) (hk : k ≤ D) :
    c k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (k - j) := by
  have href : ∀ r : ℕ,
      (∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) * ((k - j).choose r : R)) =
        if r = k then 1 else 0 := fun r ↦ by
    rcases le_or_gt r k with hrk | hkr
    · rw [(by omega : k + 1 = (k - r + 1) + r), Finset.sum_range_add]
      have hhi :
          ∑ x ∈ Finset.range r,
              (-1 : R) ^ (k - r + 1 + x) * (k.choose (k - r + 1 + x) : R) *
                ((k - (k - r + 1 + x)).choose r : R) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxr : x < r := Finset.mem_range.mp hx
          rw [Nat.choose_eq_zero_of_lt (by omega : k - (k - r + 1 + x) < r),
            Nat.cast_zero, mul_zero]
      rw [hhi, add_zero]
      have hre :
          ∑ j ∈ Finset.range (k - r + 1),
              (-1 : R) ^ j * (k.choose j : R) * ((k - j).choose r : R) =
            (k.choose r : R) *
              ∑ j ∈ Finset.range (k - r + 1),
                (-1 : R) ^ j * (1 : R) ^ (k - r - j) * ((k - r).choose j : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjkr : j ≤ k - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcm : k.choose j * (k - j).choose r = k.choose r * (k - r).choose j := by
          rw [← Nat.choose_symm (by omega : j ≤ k), ← Nat.choose_symm hjkr, Nat.sub_right_comm]
          exact Nat.choose_mul (by omega : r ≤ k - j)
        rw [mul_assoc, ← Nat.cast_mul, hcm, Nat.cast_mul, one_pow, mul_one]
        ring
      rw [hre, ← add_pow (-1 : R) (1 : R) (k - r)]
      rcases eq_or_ne r k with rfl | hrne
      · simp
      · simp [hrne, zero_pow (by omega : k - r ≠ 0)]
    · rw [ite_eq_right (fun h ↦ absurd h hkr.ne')]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Nat.choose_eq_zero_of_lt (by omega : k - j < r), Nat.cast_zero, mul_zero]
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (k - j) =
        (k.factorial : R) * c k := by
    calc
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (k - j)
          = ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) *
              ∑ r ∈ Finset.range (D + 1), (r.factorial : R) * c r * ((k - j).choose r : R) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hf (k - j)]
      _ = ∑ r ∈ Finset.range (D + 1), (r.factorial : R) * c r *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) * ((k - j).choose r : R) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = ∑ r ∈ Finset.range (D + 1), (r.factorial : R) * c r * (if r = k then (1 : R) else 0) := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [href r]
      _ = (k.factorial : R) * c k := by
        simp [Finset.sum_ite_eq', Nat.lt_succ_of_le hk]
  rw [hsum, ← mul_assoc, inv_algebraMap_mul_factorial, one_mul]

end AlgebraHelpers

/-! ### Bivariate Generalized Stirling Numbers of the Second Kind -/

section Bivariate

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generalized Stirling number of the second kind
$S_{a_1, b_1}^{a_2, b_2, p_2}(p_1, k)$ over a commutative $\mathbb{Q}$-algebra $R$, defined by the
explicit finite alternating sum formula. -/
def genStirlingSecond (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) : R :=
  algebraMap ℚ R (1 / (k.factorial : ℚ)) *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : R) ^ j * (k.choose j : R) *
        (a₁ * ((k - j : ℕ) : R) + b₁) ^ p₁ * (a₂ * ((k - j : ℕ) : R) + b₂) ^ p₂

/-- Definitional unfolding of `genStirlingSecond`. -/
theorem genStirlingSecond_def (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) *
            (a₁ * ((k - j : ℕ) : R) + b₁) ^ p₁ * (a₂ * ((k - j : ℕ) : R) + b₂) ^ p₂ := by
  rfl

/-- Reflected-index finite-sum formula for `genStirlingSecond`. -/
theorem genStirlingSecond_eq_sum_reflect (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - j) * (k.choose j : R) *
            (a₁ * (j : R) + b₁) ^ p₁ * (a₂ * (j : R) + b₂) ^ p₂ := by
  rw [genStirlingSecond_def]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun j ↦ (-1 : R) ^ (k - j) * (k.choose j : R) *
      (a₁ * (j : R) + b₁) ^ p₁ * (a₂ * (j : R) + b₂) ^ p₂) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - 1 - j = k - j := by omega
  rw [hsub, Nat.sub_sub_self hjk, Nat.choose_symm hjk]

/-- Symmetry in the parameter pairs `(a₁, b₁, p₁)` and `(a₂, b₂, p₂)`. -/
theorem genStirlingSecond_swap (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      genStirlingSecond a₂ b₂ a₁ b₁ p₁ p₂ k := by
  simp only [genStirlingSecond_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private noncomputable def bivarGSNPoly (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) : R[X] :=
  (C a₁ * X + C b₁) ^ p₁ * (C a₂ * X + C b₂) ^ p₂

omit [Algebra ℚ R] in
private lemma natDegree_linear_le (a b : R) : (C a * (X : R[X]) + C b).natDegree ≤ 1 := by
  have h1 := natDegree_add_le (C a * (X : R[X])) (C b)
  have h2 := (natDegree_C_mul_le a (X : R[X])).trans natDegree_X_le
  have h3 : (C b : R[X]).natDegree = 0 := natDegree_C b
  omega

omit [Algebra ℚ R] in
private lemma natDegree_bivarGSNPoly_le (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) :
    (bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁).natDegree ≤ p₁ + p₂ := by
  have h1 : ((C a₁ * (X : R[X]) + C b₁) ^ p₁).natDegree ≤ p₁ :=
    (natDegree_pow_le).trans (by have := natDegree_linear_le a₁ b₁; nlinarith)
  have h2 : ((C a₂ * (X : R[X]) + C b₂) ^ p₂).natDegree ≤ p₂ :=
    (natDegree_pow_le).trans (by have := natDegree_linear_le a₂ b₂; nlinarith)
  exact (natDegree_mul_le).trans (Nat.add_le_add h1 h2)

omit [Algebra ℚ R] in
private lemma eval_bivarGSNPoly (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) (z : R) :
    (bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁).eval z = (a₁ * z + b₁) ^ p₁ * (a₂ * z + b₂) ^ p₂ := by
  simp [bivarGSNPoly]

private lemma factorial_mul_genStirlingSecond_eq_alternating_poly
    (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    (k.factorial : R) * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * (k.choose j : R) *
          (bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁).eval ((k - j : ℕ) : R) := by
  rw [genStirlingSecond_def, ← mul_assoc, factorial_mul_inv_algebraMap, one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_bivarGSNPoly]
  ring

/-- Vanishing of `genStirlingSecond` when `p₁ + p₂ < k`. -/
theorem genStirlingSecond_eq_zero_of_lt {a₁ b₁ a₂ b₂ : R} {p₂ p₁ k : ℕ} (hk : p₁ + p₂ < k) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k = 0 := by
  apply eq_of_factorial_mul_eq k
  rw [mul_zero, factorial_mul_genStirlingSecond_eq_alternating_poly]
  exact poly_alternating_sum_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_bivarGSNPoly_le a₁ b₁ a₂ b₂ p₂ p₁) hk)

/-- Defining binomial expansion for `genStirlingSecond`:
$(a_1 n + b_1)^{p_1} (a_2 n + b_2)^{p_2} =
\sum_{k=0}^{p_1 + p_2} k!\, S_{a_1, b_1}^{a_2, b_2, p_2}(p_1, k) \binom{n}{k}$
for all $n \in \mathbb{N}$. -/
theorem pow_mul_pow_eq_sum_genStirlingSecond (a₁ b₁ a₂ b₂ : R) (p₂ p₁ n : ℕ) :
    (a₁ * (n : R) + b₁) ^ p₁ * (a₂ * (n : R) + b₂) ^ p₂ =
      ∑ k ∈ Finset.range (p₁ + p₂ + 1),
        (k.factorial : R) * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k * (n.choose k : R) := by
  rw [← eval_bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁ (n : R),
    poly_eval_eq_sum_alternating _ (natDegree_bivarGSNPoly_le a₁ b₁ a₂ b₂ p₂ p₁) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [factorial_mul_genStirlingSecond_eq_alternating_poly]

/-- Polynomial falling-Pochhammer expansion for `genStirlingSecond` in $R[X]$. -/
theorem bivar_poly_eq_sum_genStirlingSecond (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) :
    (C a₁ * (X : R[X]) + C b₁) ^ p₁ * (C a₂ * X + C b₂) ^ p₂ =
      ∑ k ∈ Finset.range (p₁ + p₂ + 1),
        C (genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k) * descPochhammer R k := by
  change bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁ = _
  rw [poly_eq_sum_descPochhammer (bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁)
    (natDegree_bivarGSNPoly_le a₁ b₁ a₂ b₂ p₂ p₁)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [genStirlingSecond_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_bivarGSNPoly]
  ring

/-- Arbitrary-argument falling-Pochhammer evaluation identity for `genStirlingSecond`. -/
theorem pow_mul_pow_eq_sum_genStirlingSecond_eval (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) (t : R) :
    (a₁ * t + b₁) ^ p₁ * (a₂ * t + b₂) ^ p₂ =
      ∑ k ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k * (descPochhammer R k).eval t := by
  have h := congrArg (Polynomial.eval t) (bivar_poly_eq_sum_genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁)
  simpa [eval_finsetSum] using h

/-- Uniqueness of the binomial expansion characterizing `genStirlingSecond`. -/
theorem genStirlingSecond_unique (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) (c : ℕ → R)
    (hc : ∀ n : ℕ, (a₁ * (n : R) + b₁) ^ p₁ * (a₂ * (n : R) + b₂) ^ p₂ =
      ∑ k ∈ Finset.range (p₁ + p₂ + 1), (k.factorial : R) * c k * (n.choose k : R))
    {k : ℕ} (hk : k ≤ p₁ + p₂) :
    c k = genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k := by
  rw [coeff_unique_of_eval_eq_sum
    (fun n ↦ (a₁ * (n : R) + b₁) ^ p₁ * (a₂ * (n : R) + b₂) ^ p₂) c (p₁ + p₂) hc k hk,
    genStirlingSecond_def]
  simp only [mul_assoc]

/-- Integer-indexed wrapper for `genStirlingSecond`, returning `0` when `k < 0`. -/
def intGenStirlingSecond (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) (k : ℤ) : R :=
  if 0 ≤ k then genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k.toNat else 0

/-- Definitional unfolding of `intGenStirlingSecond`. -/
theorem intGenStirlingSecond_def (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) (k : ℤ) :
    intGenStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      if 0 ≤ k then genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k.toNat else 0 := by
  rfl

/-- Evaluation of `intGenStirlingSecond` on a natural number index. -/
@[simp]
theorem intGenStirlingSecond_ofNat (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    intGenStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ (k : ℤ) =
      genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k := by
  simp [intGenStirlingSecond_def]

/-- Vanishing of `intGenStirlingSecond` on negative integer constructors. -/
theorem intGenStirlingSecond_negSucc (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    intGenStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ (Int.negSucc k) = 0 := by
  simp [intGenStirlingSecond_def]

/-- Vanishing of `intGenStirlingSecond` for `k < 0`. -/
@[simp]
theorem intGenStirlingSecond_of_lt_zero (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) {k : ℤ} (hk : k < 0) :
    intGenStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k = 0 := by
  rw [intGenStirlingSecond_def, ite_eq_right (fun h ↦ absurd h (not_le.mpr hk))]

/-- Vanishing of `intGenStirlingSecond` for `p₁ + p₂ < k`. -/
@[simp]
theorem intGenStirlingSecond_of_gt (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) {k : ℤ}
    (hk : (p₁ : ℤ) + (p₂ : ℤ) < k) :
    intGenStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k = 0 := by
  have hk0 : 0 ≤ k := by omega
  simp only [intGenStirlingSecond_def, hk0, ↓reduceIte]
  exact genStirlingSecond_eq_zero_of_lt (by omega)

/-- Symmetry of `intGenStirlingSecond` in the parameter pairs `(a₁, b₁, p₁)` and
`(a₂, b₂, p₂)`. -/
theorem intGenStirlingSecond_swap (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) (k : ℤ) :
    intGenStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      intGenStirlingSecond a₂ b₂ a₁ b₁ p₁ p₂ k := by
  simp only [intGenStirlingSecond_def]
  split_ifs
  · exact genStirlingSecond_swap a₁ b₁ a₂ b₂ p₂ p₁ k.toNat
  · rfl

end Bivariate

/-! ### Univariate Generalized Stirling Numbers and Standard Stirling Specializations -/

section Univariate

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The univariate generalized Stirling number of the second kind $S_{a, b}(p, k)$, obtained as
the `p₂ = 0` specialization of `genStirlingSecond`. -/
def uniGenStirlingSecond (a b : R) (p k : ℕ) : R :=
  genStirlingSecond a b 1 0 0 p k

/-- Definitional unfolding of `uniGenStirlingSecond`. -/
theorem uniGenStirlingSecond_def (a b : R) (p k : ℕ) :
    uniGenStirlingSecond a b p k = genStirlingSecond a b 1 0 0 p k := by
  rfl

/-- Explicit alternating finite-sum formula for `uniGenStirlingSecond`. -/
theorem uniGenStirlingSecond_eq_sum (a b : R) (p k : ℕ) :
    uniGenStirlingSecond a b p k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) * (a * ((k - j : ℕ) : R) + b) ^ p := by
  simp [uniGenStirlingSecond_def, genStirlingSecond_def]

/-- Evaluation of `uniGenStirlingSecond` at `k = 0`. -/
@[simp]
theorem uniGenStirlingSecond_zero (a b : R) (p : ℕ) :
    uniGenStirlingSecond a b p 0 = b ^ p := by
  simp [uniGenStirlingSecond_eq_sum]

/-- Any `genStirlingSecond` with `p₂ = 0` equals `uniGenStirlingSecond`. -/
@[simp]
theorem genStirlingSecond_zero_left (a₁ b₁ a₂ b₂ : R) (p₁ k : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ 0 p₁ k = uniGenStirlingSecond a₁ b₁ p₁ k := by
  simp [genStirlingSecond_def, uniGenStirlingSecond_eq_sum]

/-- Vanishing of `uniGenStirlingSecond` when `p < k`. -/
theorem uniGenStirlingSecond_eq_zero_of_lt {a b : R} {p k : ℕ} (hk : p < k) :
    uniGenStirlingSecond a b p k = 0 :=
  genStirlingSecond_eq_zero_of_lt (by simpa using hk)

/-- Defining binomial expansion for `uniGenStirlingSecond`. -/
theorem pow_eq_sum_uniGenStirlingSecond (a b : R) (p n : ℕ) :
    (a * (n : R) + b) ^ p =
      ∑ k ∈ Finset.range (p + 1),
        (k.factorial : R) * uniGenStirlingSecond a b p k * (n.choose k : R) := by
  have h := pow_mul_pow_eq_sum_genStirlingSecond a b (1 : R) 0 0 p n
  simpa only [pow_zero, mul_one, add_zero, genStirlingSecond_zero_left] using h

/-- When both parameter pairs coincide, `genStirlingSecond` reduces to `uniGenStirlingSecond` at
exponent `p₁ + p₂`. -/
theorem genStirlingSecond_self_params (a b : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a b a b p₂ p₁ k = uniGenStirlingSecond a b (p₁ + p₂) k := by
  rw [genStirlingSecond_def, uniGenStirlingSecond_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← pow_add]

/-- Specialization $S_{1, 0}(p, k) = S(p, k)$ to standard Stirling numbers of the second kind. -/
theorem uniGenStirlingSecond_one_zero (p k : ℕ) :
    uniGenStirlingSecond (1 : R) 0 p k = (Nat.stirlingSecond p k : R) := by
  apply eq_of_factorial_mul_eq k
  rw [uniGenStirlingSecond_def, genStirlingSecond_eq_sum_reflect, ← mul_assoc,
    factorial_mul_inv_algebraMap, one_mul]
  have hst := congrArg (Int.castRingHom R) (Nat.factorial_mul_stirlingSecond_eq_alternating_sum p k)
  simp only [eq_intCast, Int.cast_natCast, Int.cast_mul, Int.cast_sum, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Nat.cast_mul] at hst
  rw [hst]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_mul, add_zero, pow_zero, mul_one]

end Univariate

/-! ### Special Values, Shift Identities, Recurrences, and Stirling Expansions -/

section Identities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Evaluation of `genStirlingSecond` at `k = 0`. -/
@[simp]
theorem genStirlingSecond_zero (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ 0 = b₁ ^ p₁ * b₂ ^ p₂ := by
  simp [genStirlingSecond_def]

/-- Evaluation of `genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ 0`. -/
theorem genStirlingSecond_one_zero_right (x₁ x₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ 0 = x₁ ^ p₁ * x₂ ^ p₂ :=
  genStirlingSecond_zero 1 x₁ 1 x₂ p₂ p₁

/-- Evaluation of `genStirlingSecond` at `k = 1`. -/
theorem genStirlingSecond_one (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ 1 =
      (a₁ + b₁) ^ p₁ * (a₂ + b₂) ^ p₂ - b₁ ^ p₁ * b₂ ^ p₂ := by
  simp [genStirlingSecond_def, Finset.sum_range_succ, sub_eq_add_neg]

/-- Evaluation of `genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ 1`. -/
theorem genStirlingSecond_one_one_right (x₁ x₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ 1 =
      (x₁ + 1) ^ p₁ * (x₂ + 1) ^ p₂ - x₁ ^ p₁ * x₂ ^ p₂ := by
  simp [genStirlingSecond_one, add_comm]

/-- Top-diagonal evaluation of `genStirlingSecond` at `k = p₁ + p₂`. -/
theorem genStirlingSecond_add (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ (p₁ + p₂) = a₁ ^ p₁ * a₂ ^ p₂ := by
  apply eq_of_factorial_mul_eq (p₁ + p₂)
  rw [factorial_mul_genStirlingSecond_eq_alternating_poly, poly_alternating_sum_eq_backwardDiff,
    Polynomial.backwardDiff_iter_eval_eq_factorial_mul_coeff
      (natDegree_bivarGSNPoly_le a₁ b₁ a₂ b₂ p₂ p₁)]
  congr 1
  have hc_pow : ∀ (a b : R) (p : ℕ), ((C a * (X : R[X]) + C b) ^ p).coeff p = a ^ p := by
    intro a b p
    induction p with
    | zero => simp
    | succ n ih =>
      have hpn : ((C a * (X : R[X]) + C b) ^ n).natDegree ≤ n :=
        (natDegree_pow_le).trans (by have := natDegree_linear_le a b; nlinarith)
      rw [pow_succ, coeff_mul_add_of_natDegree_le hpn (natDegree_linear_le a b), ih]
      simp [← pow_succ]
  have hp1 : ((C a₁ * (X : R[X]) + C b₁) ^ p₁).natDegree ≤ p₁ :=
    (natDegree_pow_le).trans (by have := natDegree_linear_le a₁ b₁; nlinarith)
  have hp2 : ((C a₂ * (X : R[X]) + C b₂) ^ p₂).natDegree ≤ p₂ :=
    (natDegree_pow_le).trans (by have := natDegree_linear_le a₂ b₂; nlinarith)
  exact (coeff_mul_add_of_natDegree_le hp1 hp2).trans (by rw [hc_pow, hc_pow])

/-- Top-diagonal evaluation `genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ (p₁ + p₂) = 1`. -/
theorem genStirlingSecond_one_add (x₁ x₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ (p₁ + p₂) = 1 := by
  rw [genStirlingSecond_add, one_pow, one_pow, mul_one]

/-- Unit-shift identity for general parameters `genStirlingSecond`. -/
theorem genStirlingSecond_add_one_general (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a₁ (b₁ + a₁) a₂ (b₂ + a₂) p₂ p₁ k =
      genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k +
        ((k + 1 : ℕ) : R) * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ (k + 1) := by
  apply eq_of_factorial_mul_eq k
  let f : R → R := fun z ↦ (a₁ * z + b₁) ^ p₁ * (a₂ * z + b₂) ^ p₂
  have hf_shift : ∀ z : R,
      (a₁ * z + (b₁ + a₁)) ^ p₁ * (a₂ * z + (b₂ + a₂)) ^ p₂ = f (z + 1) := fun z ↦ by
    simp only [f]
    ring
  have hf_eq : (fun z ↦ (bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁).eval z) = f :=
    funext (eval_bivarGSNPoly a₁ b₁ a₂ b₂ p₂ p₁)
  have hval : ∀ m : ℕ,
      (m.factorial : R) * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ m =
        (backwardDiff (1 : R))^[m] f (m : R) := fun m ↦ by
    rw [factorial_mul_genStirlingSecond_eq_alternating_poly,
      poly_alternating_sum_eq_backwardDiff, hf_eq]
  have hlhs :
      (k.factorial : R) * genStirlingSecond a₁ (b₁ + a₁) a₂ (b₂ + a₂) p₂ p₁ k =
        (backwardDiff (1 : R))^[k] f ((k : R) + 1) := by
    rw [genStirlingSecond_def, ← mul_assoc, factorial_mul_inv_algebraMap, one_mul,
      ← backwardDiff_iter_comp_add_one, backwardDiff_iter_eq_sum_range_ring]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_one, ← Nat.cast_sub hjk, mul_assoc, hf_shift]
  have hrhs :
      (k.factorial : R) *
          (genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k +
            ((k + 1 : ℕ) : R) * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ (k + 1)) =
        (backwardDiff (1 : R))^[k] f ((k : R) + 1) := by
    have hfac : (k.factorial : R) * ((k + 1 : ℕ) : R) = ((k + 1).factorial : R) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    rw [mul_add, ← mul_assoc, hfac, hval k, hval (k + 1), Function.iterate_succ_apply',
      backwardDiff_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_sub_cancel]
  exact hlhs.trans hrhs.symm

/-- Unit-shift identity $S_{1, x_1 + 1}^{1, x_2 + 1, p_2}(p_1, k) =
S_{1, x_1}^{1, x_2, p_2}(p_1, k) + (k + 1)\, S_{1, x_1}^{1, x_2, p_2}(p_1, k + 1)$. -/
theorem genStirlingSecond_add_one (x₁ x₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond 1 (x₁ + 1) 1 (x₂ + 1) p₂ p₁ k =
      genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k +
        ((k + 1 : ℕ) : R) * genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ (k + 1) :=
  genStirlingSecond_add_one_general 1 x₁ 1 x₂ p₂ p₁ k

/-- Identification $S_{1, 1}(p, k) = S(p + 1, k + 1)$. -/
theorem uniGenStirlingSecond_one_one (p k : ℕ) :
    uniGenStirlingSecond (1 : R) 1 p k = (Nat.stirlingSecond (p + 1) (k + 1) : R) := by
  have h := genStirlingSecond_add_one (0 : R) (0 : R) 0 p k
  simp only [zero_add, genStirlingSecond_zero_left] at h
  rw [h, uniGenStirlingSecond_one_zero, uniGenStirlingSecond_one_zero,
    Nat.stirlingSecond_succ_succ]
  push_cast
  ring

/-- Identification $S_{1, 2}(p, k) = S(p + 2, k + 2) - S(p + 1, k + 2)$. -/
theorem uniGenStirlingSecond_one_two (p k : ℕ) :
    uniGenStirlingSecond (1 : R) 2 p k =
      (Nat.stirlingSecond (p + 2) (k + 2) : R) - (Nat.stirlingSecond (p + 1) (k + 2) : R) := by
  have h := genStirlingSecond_add_one (1 : R) (1 : R) 0 p k
  have h2 : (1 : R) + 1 = 2 := by norm_num
  simp only [h2, genStirlingSecond_zero_left] at h
  rw [h, uniGenStirlingSecond_one_one, uniGenStirlingSecond_one_one]
  have hrec := congrArg (Nat.cast (R := R)) (Nat.stirlingSecond_succ_succ (p + 1) (k + 1))
  have hp : p + 1 + 1 = p + 2 := rfl
  have hk : k + 1 + 1 = k + 2 := rfl
  rw [hp, hk] at hrec
  push_cast at hrec ⊢
  rw [hrec]
  ring

/-- General parameter-shift formula for `genStirlingSecond`. -/
theorem genStirlingSecond_shift_general (a₁ b₁ c₁ a₂ b₂ c₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (b₁ - c₁) ^ (p₁ - j₁) * (b₂ - c₂) ^ (p₂ - j₂) *
          genStirlingSecond a₁ c₁ a₂ c₂ j₂ j₁ k := by
  have hexpand : ∀ j : ℕ,
      (a₁ * ((k - j : ℕ) : R) + b₁) ^ p₁ * (a₂ * ((k - j : ℕ) : R) + b₂) ^ p₂ =
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (b₁ - c₁) ^ (p₁ - j₁) * (b₂ - c₂) ^ (p₂ - j₂) *
            ((a₁ * ((k - j : ℕ) : R) + c₁) ^ j₁ * (a₂ * ((k - j : ℕ) : R) + c₂) ^ j₂) := by
    intro j
    have hp1 :
        (a₁ * ((k - j : ℕ) : R) + b₁) ^ p₁ =
          ∑ j₁ ∈ Finset.range (p₁ + 1),
            (a₁ * ((k - j : ℕ) : R) + c₁) ^ j₁ * (b₁ - c₁) ^ (p₁ - j₁) * (p₁.choose j₁ : R) := by
      have hsub : a₁ * ((k - j : ℕ) : R) + b₁ = (a₁ * ((k - j : ℕ) : R) + c₁) + (b₁ - c₁) := by
        ring
      rw [hsub, add_pow]
    have hp2 :
        (a₂ * ((k - j : ℕ) : R) + b₂) ^ p₂ =
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (a₂ * ((k - j : ℕ) : R) + c₂) ^ j₂ * (b₂ - c₂) ^ (p₂ - j₂) * (p₂.choose j₂ : R) := by
      have hsub : a₂ * ((k - j : ℕ) : R) + b₂ = (a₂ * ((k - j : ℕ) : R) + c₂) + (b₂ - c₂) := by
        ring
      rw [hsub, add_pow]
    rw [hp1, hp2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    ring
  simp only [genStirlingSecond_def]
  calc
    algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) *
            (a₁ * ((k - j : ℕ) : R) + b₁) ^ p₁ * (a₂ * ((k - j : ℕ) : R) + b₂) ^ p₂
        = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) *
                ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
                  (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
                    (b₁ - c₁) ^ (p₁ - j₁) * (b₂ - c₂) ^ (p₂ - j₂) *
                    ((a₁ * ((k - j : ℕ) : R) + c₁) ^ j₁ *
                      (a₂ * ((k - j : ℕ) : R) + c₂) ^ j₂) := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, hexpand j]
    _ = ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (b₁ - c₁) ^ (p₁ - j₁) * (b₂ - c₂) ^ (p₂ - j₂) *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              ∑ j ∈ Finset.range (k + 1),
                (-1 : R) ^ j * (k.choose j : R) *
                  (a₁ * ((k - j : ℕ) : R) + c₁) ^ j₁ * (a₂ * ((k - j : ℕ) : R) + c₂) ^ j₂) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- Shift identity expressing $S_{1, x_1}^{1, x_2, p_2}(p_1, k)$ in terms of
$S_{1, y_1}^{1, y_2, j_2}(j_1, k)$. -/
theorem genStirlingSecond_shift (x₁ x₂ y₁ y₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - y₁) ^ (p₁ - j₁) * (x₂ - y₂) ^ (p₂ - j₂) *
          genStirlingSecond 1 y₁ 1 y₂ j₂ j₁ k :=
  genStirlingSecond_shift_general 1 x₁ y₁ 1 x₂ y₂ p₂ p₁ k

private lemma factorial_mul_uniGenStirlingSecond_one_natCast (m d k : ℕ) :
    (k.factorial : R) * uniGenStirlingSecond (1 : R) (m : R) d k =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : R) * ((k + i).factorial : R) * (Nat.stirlingSecond d (k + i) : R) := by
  induction m generalizing k with
  | zero =>
    simp [uniGenStirlingSecond_one_zero]
  | succ m ih =>
    have hstep := genStirlingSecond_add_one (m : R) (m : R) 0 d k
    simp only [genStirlingSecond_zero_left] at hstep
    have hfac : (k.factorial : R) * ((k + 1 : ℕ) : R) = ((k + 1).factorial : R) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    rw [Nat.cast_add, Nat.cast_one, hstep, mul_add, ← mul_assoc, hfac, ih k, ih (k + 1)]
    let F : ℕ → R := fun r ↦ (r.factorial : R) * (Nat.stirlingSecond d r : R)
    have hsplit1 :
        ∑ i ∈ Finset.range (m + 1), (m.choose i : R) * F (k + i) =
          F k + ∑ i ∈ Finset.range m, (m.choose (i + 1) : R) * F (k + (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsplit2 :
        ∑ i ∈ Finset.range (m + 1), (m.choose i : R) * F (k + 1 + i) =
          (∑ i ∈ Finset.range m, (m.choose i : R) * F (k + (i + 1))) + F (k + (m + 1)) := by
      rw [Finset.sum_range_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]
    have hcomb :
        (∑ i ∈ Finset.range (m + 1), (m.choose i : R) * F (k + i)) +
            (∑ i ∈ Finset.range (m + 1), (m.choose i : R) * F (k + 1 + i)) =
          ∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : R) * F (k + i) := by
      rw [hsplit1, hsplit2]
      have hmid :
          (∑ i ∈ Finset.range m, (m.choose (i + 1) : R) * F (k + (i + 1))) +
              (∑ i ∈ Finset.range m, (m.choose i : R) * F (k + (i + 1))) =
            ∑ i ∈ Finset.range m, ((m + 1).choose (i + 1) : R) * F (k + (i + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_mul, ← Nat.cast_add, add_comm (m.choose (i + 1)), ← Nat.choose_succ_succ]
      calc
        F k + ∑ i ∈ Finset.range m, (m.choose (i + 1) : R) * F (k + (i + 1)) +
            ((∑ i ∈ Finset.range m, (m.choose i : R) * F (k + (i + 1))) + F (k + (m + 1)))
            = F k +
                ((∑ i ∈ Finset.range m, (m.choose (i + 1) : R) * F (k + (i + 1))) +
                  ∑ i ∈ Finset.range m, (m.choose i : R) * F (k + (i + 1))) +
                F (k + (m + 1)) := by ring
        _ = F k + (∑ i ∈ Finset.range m, ((m + 1).choose (i + 1) : R) * F (k + (i + 1))) +
              F (k + (m + 1)) := by rw [hmid]
        _ = ∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : R) * F (k + i) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero,
            add_assoc]
          ring
    simpa [F, mul_assoc] using hcomb

/-- Expansion of $k!\, S_{1, x_1}^{1, x_2, p_2}(p_1, k)$ in terms of standard Stirling numbers of
the second kind for any $m \in \mathbb{N}$. -/
theorem factorial_mul_genStirlingSecond_eq_sum_stirlingSecond (x₁ x₂ : R) (p₂ p₁ k m : ℕ) :
    (k.factorial : R) * genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : R) * ((k + i).factorial : R) *
              (Nat.stirlingSecond (j₁ + j₂) (k + i) : R) := by
  rw [genStirlingSecond_shift x₁ x₂ (m : R) (m : R) p₂ p₁ k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [genStirlingSecond_self_params (1 : R) (m : R) j₂ j₁ k]
  calc
    (k.factorial : R) *
        ((p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
          uniGenStirlingSecond (1 : R) (m : R) (j₁ + j₂) k)
        = (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
            ((k.factorial : R) * uniGenStirlingSecond (1 : R) (m : R) (j₁ + j₂) k) := by ring
    _ = _ := by rw [factorial_mul_uniGenStirlingSecond_one_natCast]

/-- Expansion of $S_{1, x_1}^{1, x_2, p_2}(p_1, k)$ in terms of standard Stirling numbers of the
second kind (`m = 0` specialization). -/
theorem genStirlingSecond_eq_sum_stirlingSecond (x₁ x₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
          (Nat.stirlingSecond (j₁ + j₂) k : R) := by
  rw [genStirlingSecond_shift x₁ x₂ 0 0 p₂ p₁ k]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [sub_zero, sub_zero, genStirlingSecond_self_params (1 : R) 0 j₂ j₁ k,
    uniGenStirlingSecond_one_zero]

omit [Algebra ℚ R] in
private lemma descFactorial_add_right (a b c : ℕ) :
    a.descFactorial (b + c) = a.descFactorial b * (a - b).descFactorial c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_add_eq]
    ring

private lemma uniGenStirlingSecond_one_natCast_of_pos (d k : ℕ) {n : ℕ} (hn : 0 < n) :
    uniGenStirlingSecond (1 : R) (n : R) d k =
      ∑ i ∈ Finset.range n,
        (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
          (Nat.stirlingSecond (d + n - i) (k + n) : R) := by
  let c : ℕ → ℤ := fun L ↦
    ∑ i ∈ Finset.range n,
      (-1 : ℤ) ^ i * (Nat.stirlingFirst n (n - i) : ℤ) *
        (Nat.stirlingSecond (d + n - i) L : ℤ)
  have hdesc :
      descPochhammer ℤ n =
        ∑ i ∈ Finset.range n,
          ((-1 : ℤ) ^ i * (Nat.stirlingFirst n (n - i) : ℤ)) • (X : ℤ[X]) ^ (n - i) := by
    rw [descPochhammer_eq_sum_signedStirlingFirst ℤ n]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ']
    simp only [Nat.signedStirlingFirst_succ_zero, zero_smul, add_zero]
    rw [← Finset.sum_range_reflect
      (fun i ↦ ((-1 : ℤ) ^ i * (Nat.stirlingFirst (m + 1) (m + 1 - i) : ℤ)) •
        (X : ℤ[X]) ^ (m + 1 - i)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [(by omega : m + 1 - 1 - i = m - i), (by omega : m + 1 - (m - i) = i + 1),
      Nat.signedStirlingFirst_def, (by omega : m + 1 - (i + 1) = m - i)]
  have hmul :
      (X : ℤ[X]) ^ d * descPochhammer ℤ n =
        ∑ L ∈ Finset.range (d + n + 1), c L • descPochhammer ℤ L := by
    rw [hdesc, Finset.mul_sum]
    have hstep : ∀ i ∈ Finset.range n,
        (X : ℤ[X]) ^ d *
            (((-1 : ℤ) ^ i * (Nat.stirlingFirst n (n - i) : ℤ)) • (X : ℤ[X]) ^ (n - i)) =
          ((-1 : ℤ) ^ i * (Nat.stirlingFirst n (n - i) : ℤ)) •
            ∑ L ∈ Finset.range (d + n + 1),
              (Nat.stirlingSecond (d + n - i) L : ℤ) • descPochhammer ℤ L := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      rw [mul_smul_comm, ← pow_add, (by omega : d + (n - i) = d + n - i)]
      congr 1
      rw [X_pow_eq_sum_stirlingSecond_descPochhammer ℤ (d + n - i)]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun L _ hL ↦ ?_
      have hlt : d + n - i < L := by simp only [Finset.mem_range, not_lt] at hL; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    simp only [c, Finset.sum_smul]
  have hc_lt : ∀ L : ℕ, L < n → c L = 0 := by
    intro L hLn
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      have hev := congrArg (Polynomial.eval (L : ℤ)) hmul
      have hlhs : ((X : ℤ[X]) ^ d * descPochhammer ℤ n).eval (L : ℤ) = 0 := by
        have hz : (L.descFactorial n : ℤ) = 0 := by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hLn, Nat.cast_zero]
        rw [eval_mul, descPochhammer_eval_natCast, ← Nat.cast_mul,
          ← Nat.descFactorial_eq_factorial_mul_choose, hz, mul_zero]
      have hmid :
          (∑ M ∈ Finset.range (d + n + 1), c M • descPochhammer ℤ M).eval (L : ℤ) =
            c L * (L.factorial : ℤ) := by
        rw [eval_finsetSum]
        have hsplit :
            (∑ M ∈ Finset.range (d + n + 1), (c M • descPochhammer ℤ M).eval (L : ℤ)) =
              ∑ M ∈ Finset.range (d + n + 1),
                if M = L then c L * (L.factorial : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [zsmul_eq_mul, eval_mul, eval_intCast, descPochhammer_eval_natCast, ← Nat.cast_mul,
            ← Nat.descFactorial_eq_factorial_mul_choose]
          rcases lt_trichotomy M L with hML | rfl | hLM
          · simp [hML.ne, ih M hML (hML.trans hLn)]
          · simp [Nat.descFactorial_self]
          · simp [hLM.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hLM]
        rw [hsplit, Finset.sum_ite_eq']
        simp only [Finset.mem_range, ite_eq_left_iff]
        intro h
        omega
      rw [hlhs, hmid] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_right (by positivity)
  have hmul_shift :
      (X : ℤ[X]) ^ d * descPochhammer ℤ n =
        ∑ k ∈ Finset.range (d + 1), c (n + k) • descPochhammer ℤ (n + k) := by
    rw [hmul, (by omega : d + n + 1 = n + (d + 1)), Finset.sum_range_add]
    have hzero : ∑ L ∈ Finset.range n, c L • descPochhammer ℤ L = 0 :=
      Finset.sum_eq_zero fun L hL ↦ by rw [hc_lt L (Finset.mem_range.mp hL), zero_smul]
    rw [hzero, zero_add]
  have heval_nat : ∀ m : ℕ,
      ((m + n : ℕ) : ℤ) ^ d =
        ∑ r ∈ Finset.range (d + 1), (r.factorial : ℤ) * c (n + r) * (m.choose r : ℤ) := by
    intro m
    have hev := congrArg (Polynomial.eval ((m + n : ℕ) : ℤ)) hmul_shift
    have hlhs :
        ((X : ℤ[X]) ^ d * descPochhammer ℤ n).eval ((m + n : ℕ) : ℤ) =
          ((m + n : ℕ) : ℤ) ^ d * ((m + n).descFactorial n : ℤ) := by
      rw [eval_mul, eval_pow, eval_X, descPochhammer_eval_natCast, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose]
    have hrhs :
        (∑ r ∈ Finset.range (d + 1), c (n + r) • descPochhammer ℤ (n + r)).eval
            ((m + n : ℕ) : ℤ) =
          (∑ r ∈ Finset.range (d + 1), (r.factorial : ℤ) * c (n + r) * (m.choose r : ℤ)) *
            ((m + n).descFactorial n : ℤ) := by
      rw [eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [zsmul_eq_mul, eval_mul, eval_intCast, descPochhammer_eval_natCast, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_add_right,
        Nat.add_sub_cancel_right, Nat.descFactorial_eq_factorial_mul_choose m r]
      push_cast
      ring
    rw [hlhs, hrhs] at hev
    have hpos : ((m + n).descFactorial n : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega : n ≤ m + n)))
    exact mul_right_cancel₀ hpos hev
  have heval_R : ∀ m : ℕ,
      (1 * (m : R) + (n : R)) ^ d =
        ∑ r ∈ Finset.range (d + 1), (r.factorial : R) * (c (n + r) : R) * (m.choose r : R) := by
    intro m
    have hcast := congrArg (Int.castRingHom R) (heval_nat m)
    simpa [one_mul, add_comm] using hcast
  rcases le_or_gt k d with hkd | hdk
  · have huniq := genStirlingSecond_unique (1 : R) (n : R) 1 0 0 d (fun r ↦ (c (n + r) : R))
      (fun m ↦ by simpa using heval_R m) (by simpa using hkd)
    rw [uniGenStirlingSecond_def, ← huniq]
    simp only [c, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, add_comm n k]
  · rw [uniGenStirlingSecond_eq_zero_of_lt hdk]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : d + n - i < k + n), Nat.cast_zero, mul_zero]

/-- Expansion of $S_{1, x_1}^{1, x_2, p_2}(p_1, k)$ in terms of unsigned Stirling numbers of the
first kind and Stirling numbers of the second kind, for any positive integer $n$. -/
theorem genStirlingSecond_eq_sum_stirlingFirst_stirlingSecond (x₁ x₂ : R) (p₂ p₁ k : ℕ)
    {n : ℕ} (hn : 0 < n) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - (n : R)) ^ (p₁ - j₁) * (x₂ - (n : R)) ^ (p₂ - j₂) *
          ∑ i ∈ Finset.range n,
            (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
              (Nat.stirlingSecond (j₁ + j₂ + n - i) (k + n) : R) := by
  rw [genStirlingSecond_shift x₁ x₂ (n : R) (n : R) p₂ p₁ k]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [genStirlingSecond_self_params (1 : R) (n : R) j₂ j₁ k,
    uniGenStirlingSecond_one_natCast_of_pos (j₁ + j₂) k hn]

/-- Triangular recurrence in `p₁` for general parameters `genStirlingSecond` at `k = 0`. -/
theorem genStirlingSecond_succ_right_zero_general (a₁ b₁ a₂ b₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ (p₁ + 1) 0 =
      b₁ * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ 0 := by
  rw [genStirlingSecond_zero, genStirlingSecond_zero, pow_succ']
  ring

/-- Triangular recurrence in `p₁` for general parameters `genStirlingSecond` at `k + 1`. -/
theorem genStirlingSecond_succ_right_general (a₁ b₁ a₂ b₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond a₁ b₁ a₂ b₂ p₂ (p₁ + 1) (k + 1) =
      a₁ * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ k +
        (a₁ * ((k + 1 : ℕ) : R) + b₁) * genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ (k + 1) := by
  let S : ℕ → R := fun r ↦ genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ r
  let c : ℕ → R := fun r ↦
    match r with
    | 0 => b₁ * S 0
    | r + 1 => a₁ * S r + (a₁ * ((r + 1 : ℕ) : R) + b₁) * S (r + 1)
  have hchoose_mul : ∀ m r : ℕ,
      ((r + 1 : ℕ) : R) * (m.choose (r + 1) : R) = ((m : R) - (r : R)) * (m.choose r : R) := by
    intro m r
    rcases le_or_gt (r + 1) m with hrm | hmr
    · have hid : (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by
        have h := Nat.choose_succ_right_eq m r
        linarith
      have hcast := congrArg (Nat.cast (R := R)) hid
      simpa [Nat.cast_sub (by omega : r ≤ m)] using hcast
    · rw [Nat.choose_eq_zero_of_lt hmr, Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmr) with rfl | hlt
      · simp
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  have hc_sum : ∀ m : ℕ,
      (a₁ * (m : R) + b₁) ^ (p₁ + 1) * (a₂ * (m : R) + b₂) ^ p₂ =
        ∑ r ∈ Finset.range (p₁ + 1 + p₂ + 1), (r.factorial : R) * c r * (m.choose r : R) := by
    intro m
    let D := p₁ + p₂
    let T : ℕ → R := fun r ↦ (r.factorial : R) * S r * (m.choose r : R)
    have hT0 : T (D + 1) = 0 := by
      simp [T, S, genStirlingSecond_eq_zero_of_lt (by omega : p₁ + p₂ < D + 1)]
    have hb_part :
        b₁ * T 0 + ∑ r ∈ Finset.range (D + 1), b₁ * T (r + 1) =
          b₁ * ∑ r ∈ Finset.range (D + 1), T r := by
      rw [← Finset.mul_sum, ← mul_add, add_comm (T 0), ← Finset.sum_range_succ' T (D + 1),
        Finset.sum_range_succ, hT0, add_zero]
    have ha_part1 :
        ∑ r ∈ Finset.range (D + 1),
            a₁ * ((r + 1).factorial : R) * S r * (m.choose (r + 1) : R) =
          ∑ r ∈ Finset.range (D + 1), a₁ * ((m : R) - (r : R)) * T r :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Nat.factorial_succ, Nat.cast_mul]
        calc
          a₁ * (((r + 1 : ℕ) : R) * (r.factorial : R)) * S r * (m.choose (r + 1) : R)
              = a₁ * (r.factorial : R) * S r * (((r + 1 : ℕ) : R) * (m.choose (r + 1) : R)) := by
            ring
          _ = a₁ * (r.factorial : R) * S r * (((m : R) - (r : R)) * (m.choose r : R)) := by
            rw [hchoose_mul]
          _ = a₁ * ((m : R) - (r : R)) * T r := by simp only [T]; ring
    have ha_part2 :
        ∑ r ∈ Finset.range (D + 1),
            a₁ * ((r + 1 : ℕ) : R) * ((r + 1).factorial : R) * S (r + 1) *
              (m.choose (r + 1) : R) =
          ∑ r ∈ Finset.range (D + 1), a₁ * (r : R) * T r := by
      rw [← add_zero (∑ r ∈ Finset.range (D + 1), a₁ * (r : R) * T r),
        ← (by simp [hT0] : a₁ * ((D + 1 : ℕ) : R) * T (D + 1) = 0),
        ← Finset.sum_range_succ (fun r ↦ a₁ * (r : R) * T r) (D + 1),
        Finset.sum_range_succ' (fun r ↦ a₁ * (r : R) * T r) (D + 1)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [T]; ring
    rw [(by omega : p₁ + 1 + p₂ + 1 = D + 1 + 1), Finset.sum_range_succ']
    have hsplit :
        (∑ r ∈ Finset.range (D + 1), ((r + 1).factorial : R) * c (r + 1) * (m.choose (r + 1) : R)) +
            (Nat.factorial 0 : R) * c 0 * (m.choose 0 : R) =
          (∑ r ∈ Finset.range (D + 1), a₁ * ((m : R) - (r : R)) * T r +
            ∑ r ∈ Finset.range (D + 1), a₁ * (r : R) * T r) +
          (b₁ * T 0 + ∑ r ∈ Finset.range (D + 1), b₁ * T (r + 1)) := by
      rw [← ha_part1, ← ha_part2,
        (by simp [c, T] : (Nat.factorial 0 : R) * c 0 * (m.choose 0 : R) = b₁ * T 0)]
      have h3 :
          ∑ r ∈ Finset.range (D + 1), ((r + 1).factorial : R) * c (r + 1) * (m.choose (r + 1) : R) =
            (∑ r ∈ Finset.range (D + 1),
                a₁ * ((r + 1).factorial : R) * S r * (m.choose (r + 1) : R)) +
              (∑ r ∈ Finset.range (D + 1),
                a₁ * ((r + 1 : ℕ) : R) * ((r + 1).factorial : R) * S (r + 1) *
                  (m.choose (r + 1) : R)) +
              ∑ r ∈ Finset.range (D + 1), b₁ * T (r + 1) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by simp only [c, T]; ring
      rw [h3]; ring
    rw [hsplit, hb_part, ← Finset.sum_add_distrib, (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring :
      ∑ r ∈ Finset.range (D + 1), (a₁ * ((m : R) - (r : R)) * T r + a₁ * (r : R) * T r) =
        a₁ * (m : R) * ∑ r ∈ Finset.range (D + 1), T r)]
    simp only [T, S, D]
    rw [← add_mul, ← pow_mul_pow_eq_sum_genStirlingSecond a₁ b₁ a₂ b₂ p₂ p₁ m, pow_succ', mul_assoc]
  rcases le_or_gt (k + 1) (p₁ + 1 + p₂) with hk | hk
  · exact (genStirlingSecond_unique a₁ b₁ a₂ b₂ p₂ (p₁ + 1) c hc_sum hk).symm
  · rw [genStirlingSecond_eq_zero_of_lt hk,
      genStirlingSecond_eq_zero_of_lt (by omega : p₁ + p₂ < k),
      genStirlingSecond_eq_zero_of_lt (by omega : p₁ + p₂ < k + 1)]
    simp

/-- Triangular recurrence in `p₁` for $S_{1, x_1}^{1, x_2, p_2}(p_1 + 1, 0)$. -/
theorem genStirlingSecond_succ_right_zero (x₁ x₂ : R) (p₂ p₁ : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ (p₁ + 1) 0 =
      x₁ * genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ 0 :=
  genStirlingSecond_succ_right_zero_general 1 x₁ 1 x₂ p₂ p₁

/-- Triangular recurrence in `p₁` for $S_{1, x_1}^{1, x_2, p_2}(p_1 + 1, k + 1)$. -/
theorem genStirlingSecond_succ_right (x₁ x₂ : R) (p₂ p₁ k : ℕ) :
    genStirlingSecond 1 x₁ 1 x₂ p₂ (p₁ + 1) (k + 1) =
      genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k +
        (((k + 1 : ℕ) : R) + x₁) * genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ (k + 1) := by
  simpa using genStirlingSecond_succ_right_general 1 x₁ 1 x₂ p₂ p₁ k

/-- Integer-indexed triangular recurrence in `p₁` for `intGenStirlingSecond`. -/
theorem intGenStirlingSecond_succ_right (x₁ x₂ : R) (p₂ p₁ : ℕ) (k : ℤ) :
    intGenStirlingSecond 1 x₁ 1 x₂ p₂ (p₁ + 1) k =
      intGenStirlingSecond 1 x₁ 1 x₂ p₂ p₁ (k - 1) +
        ((k : R) + x₁) * intGenStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k := by
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    cases n with
    | zero =>
      simp only [Nat.cast_zero]
      rw [intGenStirlingSecond_of_lt_zero _ _ _ _ _ _ (by omega : (0 : ℤ) - 1 < 0), zero_add,
        Int.cast_zero, zero_add]
      simp only [intGenStirlingSecond_def, le_refl, ↓reduceIte, Int.toNat_zero]
      exact genStirlingSecond_succ_right_zero x₁ x₂ p₂ p₁
    | succ m =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [Int.cast_natCast, intGenStirlingSecond_ofNat, hsub, intGenStirlingSecond_ofNat,
        intGenStirlingSecond_ofNat, Nat.cast_add, Nat.cast_one, ← Nat.cast_add_one,
        genStirlingSecond_succ_right]
  · rw [intGenStirlingSecond_of_lt_zero _ _ _ _ _ _ hk0,
      intGenStirlingSecond_of_lt_zero _ _ _ _ _ _ (by omega : k - 1 < 0),
      intGenStirlingSecond_of_lt_zero _ _ _ _ _ _ hk0]
    simp

end Identities

/-! ### Multivariate Generalized Stirling Numbers (n Variables) -/

section Multivariate

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-variable generalized Stirling number of the second kind
$S_{1, x_1}^{(1, x_2, p_2), \dots, (1, x_n, p_n)}(p_1, k)$ over a commutative $\mathbb{Q}$-algebra
$R$. -/
def multiGenStirlingSecond {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) (k : ℕ) : R :=
  algebraMap ℚ R (1 / (k.factorial : ℚ)) *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : R) ^ j * (k.choose j : R) * ∏ i : Fin n, (((k - j : ℕ) : R) + x i) ^ p i

/-- Definitional unfolding of `multiGenStirlingSecond`. -/
theorem multiGenStirlingSecond_def {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) (k : ℕ) :
    multiGenStirlingSecond x p k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) * ∏ i : Fin n, (((k - j : ℕ) : R) + x i) ^ p i := by
  rfl

private noncomputable def multiGSNPoly {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) : R[X] :=
  ∏ i : Fin n, ((X : R[X]) + C (x i)) ^ p i

omit [Algebra ℚ R] in
private lemma natDegree_multiGSNPoly_le {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) :
    (multiGSNPoly x p).natDegree ≤ ∑ i : Fin n, p i := by
  refine (natDegree_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (natDegree_pow_le).trans ?_
  have hlin : ((X : R[X]) + C (x i)).natDegree ≤ 1 := by
    have h1 := natDegree_add_le (X : R[X]) (C (x i))
    have h2 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    have h3 : (C (x i) : R[X]).natDegree = 0 := natDegree_C _
    omega
  nlinarith

omit [Algebra ℚ R] in
private lemma eval_multiGSNPoly {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) (z : R) :
    (multiGSNPoly x p).eval z = ∏ i : Fin n, (z + x i) ^ p i := by
  simp [multiGSNPoly, eval_prod]

private lemma factorial_mul_multiGenStirlingSecond_eq_alternating_poly
    {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) (k : ℕ) :
    (k.factorial : R) * multiGenStirlingSecond x p k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * (k.choose j : R) * (multiGSNPoly x p).eval ((k - j : ℕ) : R) := by
  rw [multiGenStirlingSecond_def, ← mul_assoc, factorial_mul_inv_algebraMap, one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_multiGSNPoly]

/-- Vanishing of `multiGenStirlingSecond` when `∑ i, p i < k`. -/
theorem multiGenStirlingSecond_eq_zero_of_lt {n : ℕ} {x : Fin n → R} {p : Fin n → ℕ} {k : ℕ}
    (hk : ∑ i : Fin n, p i < k) :
    multiGenStirlingSecond x p k = 0 := by
  apply eq_of_factorial_mul_eq k
  rw [mul_zero, factorial_mul_multiGenStirlingSecond_eq_alternating_poly]
  exact poly_alternating_sum_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_multiGSNPoly_le x p) hk)

/-- Multivariate defining expansion
$\prod_{i=0}^{n-1} (m + x_i)^{p_i} =
\sum_{l=0}^{\sum_i p_i} l!\, S_{1, x_1}^{(1, x_2, p_2), \dots, (1, x_n, p_n)}(p_1, l) \binom{m}{l}$
for all $m \in \mathbb{N}$. -/
theorem prod_add_pow_eq_sum_multiGenStirlingSecond {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ)
    (m : ℕ) :
    ∏ i : Fin n, ((m : R) + x i) ^ p i =
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
        (l.factorial : R) * multiGenStirlingSecond x p l * (m.choose l : R) := by
  rw [← eval_multiGSNPoly x p (m : R),
    poly_eval_eq_sum_alternating _ (natDegree_multiGSNPoly_le x p) m]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [factorial_mul_multiGenStirlingSecond_eq_alternating_poly]

/-- Polynomial falling-Pochhammer expansion for `multiGenStirlingSecond` in $R[X]$. -/
theorem multi_poly_eq_sum_multiGenStirlingSecond {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) :
    ∏ i : Fin n, ((X : R[X]) + C (x i)) ^ p i =
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
        C (multiGenStirlingSecond x p l) * descPochhammer R l := by
  change multiGSNPoly x p = _
  rw [poly_eq_sum_descPochhammer (multiGSNPoly x p) (natDegree_multiGSNPoly_le x p)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  rw [multiGenStirlingSecond_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_multiGSNPoly]

/-- Arbitrary-argument falling-Pochhammer evaluation identity for `multiGenStirlingSecond`. -/
theorem prod_add_pow_eq_sum_multiGenStirlingSecond_eval {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ)
    (t : R) :
    ∏ i : Fin n, (t + x i) ^ p i =
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
        multiGenStirlingSecond x p l * (descPochhammer R l).eval t := by
  have h := congrArg (Polynomial.eval t) (multi_poly_eq_sum_multiGenStirlingSecond x p)
  simpa [eval_prod, eval_finsetSum] using h

/-- Uniqueness of the binomial expansion characterizing `multiGenStirlingSecond`. -/
theorem multiGenStirlingSecond_unique {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) (c : ℕ → R)
    (hc : ∀ m : ℕ, ∏ i : Fin n, ((m : R) + x i) ^ p i =
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1), (l.factorial : R) * c l * (m.choose l : R))
    {k : ℕ} (hk : k ≤ ∑ i : Fin n, p i) :
    c k = multiGenStirlingSecond x p k := by
  rw [coeff_unique_of_eval_eq_sum (fun m ↦ ∏ i : Fin n, ((m : R) + x i) ^ p i) c
    (∑ i : Fin n, p i) hc k hk, multiGenStirlingSecond_def]

/-- Evaluation of `multiGenStirlingSecond` at `k = 0`. -/
@[simp]
theorem multiGenStirlingSecond_zero {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) :
    multiGenStirlingSecond x p 0 = ∏ i : Fin n, x i ^ p i := by
  simp [multiGenStirlingSecond_def]

/-- Top-diagonal evaluation of `multiGenStirlingSecond` at `k = ∑ i, p i`. -/
theorem multiGenStirlingSecond_sum {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ) :
    multiGenStirlingSecond x p (∑ i : Fin n, p i) = 1 := by
  by_cases hnt : Nontrivial R
  · apply eq_of_factorial_mul_eq (∑ i : Fin n, p i)
    have hprod_monic : ∀ s : Finset (Fin n),
        (∏ i ∈ s, ((X : R[X]) + C (x i)) ^ p i).Monic ∧
          (∏ i ∈ s, ((X : R[X]) + C (x i)) ^ p i).natDegree = ∑ i ∈ s, p i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have hlin : ((X : R[X]) + C (x i)).Monic := Polynomial.monic_X_add_C (x i)
        have hPi : (((X : R[X]) + C (x i)) ^ p i).Monic := hlin.pow (p i)
        have hPi_deg : (((X : R[X]) + C (x i)) ^ p i).natDegree = p i := by
          rw [hlin.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        refine ⟨hPi.mul ih.1, ?_⟩
        rw [Polynomial.natDegree_mul'
            (by rw [hPi.leadingCoeff, ih.1.leadingCoeff, one_mul]; exact one_ne_zero),
          hPi_deg, ih.2]
    have hmonic : (multiGSNPoly x p).Monic := (hprod_monic Finset.univ).1
    have hdeg : (multiGSNPoly x p).natDegree = ∑ i : Fin n, p i := (hprod_monic Finset.univ).2
    have hcoeff : (multiGSNPoly x p).coeff (∑ i : Fin n, p i) = 1 :=
      hdeg ▸ hmonic.coeff_natDegree
    rw [factorial_mul_multiGenStirlingSecond_eq_alternating_poly,
      poly_alternating_sum_eq_backwardDiff,
      Polynomial.backwardDiff_iter_eval_eq_factorial_mul_coeff (natDegree_multiGSNPoly_le x p),
      hcoeff, mul_one]
  · exact @Subsingleton.elim _ (not_nontrivial_iff_subsingleton.mp hnt) _ _

/-- Specialization of `multiGenStirlingSecond` to `n = 0`. -/
@[simp]
theorem multiGenStirlingSecond_fin_zero (x : Fin 0 → R) (p : Fin 0 → ℕ) (k : ℕ) :
    multiGenStirlingSecond x p k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (fun h ↦ absurd h k.succ_ne_zero)]
    exact multiGenStirlingSecond_eq_zero_of_lt (by simp)

/-- Specialization of `multiGenStirlingSecond` to `n = 1`. -/
theorem multiGenStirlingSecond_fin_one (x : Fin 1 → R) (p : Fin 1 → ℕ) (k : ℕ) :
    multiGenStirlingSecond x p k = uniGenStirlingSecond 1 (x 0) (p 0) k := by
  simp [multiGenStirlingSecond_def, uniGenStirlingSecond_eq_sum]

/-- Bridge from `multiGenStirlingSecond` at `n = 2` to `genStirlingSecond`. -/
theorem multiGenStirlingSecond_fin_two (x : Fin 2 → R) (p : Fin 2 → ℕ) (k : ℕ) :
    multiGenStirlingSecond x p k = genStirlingSecond 1 (x 0) 1 (x 1) (p 1) (p 0) k := by
  simp [multiGenStirlingSecond_def, genStirlingSecond_def, Fin.prod_univ_two, mul_assoc]

/-- Explicit expansion of `multiGenStirlingSecond` in terms of standard Stirling numbers of the
second kind. -/
theorem multiGenStirlingSecond_eq_sum_stirlingSecond {n : ℕ} (x : Fin n → R) (p : Fin n → ℕ)
    (k : ℕ) :
    multiGenStirlingSecond x p k =
      ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
        (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
          (Nat.stirlingSecond (∑ i : Fin n, q i) k : R) := by
  have hprod : ∀ j : ℕ,
      ∏ i : Fin n, (((k - j : ℕ) : R) + x i) ^ p i =
        ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
          (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
            ((k - j : ℕ) : R) ^ (∑ i : Fin n, q i) := by
    intro j
    have hfac : ∀ i : Fin n,
        (((k - j : ℕ) : R) + x i) ^ p i =
          ∑ r ∈ Finset.range (p i + 1),
            ((p i).choose r : R) * x i ^ (p i - r) * ((k - j : ℕ) : R) ^ r := fun i ↦ by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hfac, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [multiGenStirlingSecond_def]
  calc
    algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * (k.choose j : R) * ∏ i : Fin n, (((k - j : ℕ) : R) + x i) ^ p i
        = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : R) ^ j * (k.choose j : R) *
                ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
                  (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
                    ((k - j : ℕ) : R) ^ (∑ i : Fin n, q i) := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hprod j]
    _ = ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
          (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
            uniGenStirlingSecond (1 : R) 0 (∑ i : Fin n, q i) k := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [uniGenStirlingSecond_eq_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_mul, add_zero]
      ring
    _ = ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
          (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
            (Nat.stirlingSecond (∑ i : Fin n, q i) k : R) := by
      refine Finset.sum_congr rfl fun q _ ↦ by rw [uniGenStirlingSecond_one_zero]

end Multivariate

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rational sanity checks on `genStirlingSecond`, `intGenStirlingSecond`,
`uniGenStirlingSecond`, and `multiGenStirlingSecond`. -/
theorem exists_genStirlingSecond_nonvacuous_witness :
    genStirlingSecond (1 : ℚ) 2 1 3 1 1 1 = 6 ∧
      genStirlingSecond (1 : ℚ) 2 1 3 1 1 2 = 1 ∧
      genStirlingSecond (1 : ℚ) 2 1 3 1 1 3 = 0 ∧
      intGenStirlingSecond (1 : ℚ) 2 1 3 1 1 (-1) = 0 ∧
      uniGenStirlingSecond (1 : ℚ) 2 2 1 = 5 ∧
      multiGenStirlingSecond ![((2 : ℚ)), 3] ![1, 1] 1 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [genStirlingSecond_one_one_right]
  · exact genStirlingSecond_one_add 2 3 1 1
  · exact genStirlingSecond_eq_zero_of_lt (by omega)
  · simp
  · norm_num [uniGenStirlingSecond_one_two, Nat.stirlingSecond]
  · rw [multiGenStirlingSecond_fin_two]
    norm_num [genStirlingSecond_one_one_right]

end Witnesses

end Papers.arxiv_2211_09278
