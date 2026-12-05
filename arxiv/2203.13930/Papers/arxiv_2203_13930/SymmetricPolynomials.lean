module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An elementary proof of the
   rationality of $\zeta(2n)/\pi^{2n}$", arXiv:2203.13930 (v1),
   https://arxiv.org/abs/2203.13930v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Symmetric Polynomial Identities for Power Sums and Shifted Variables

This module establishes the algebraic symmetric-polynomial identities used in Tom Moshaiov's
elementary proof of Euler's formula for $\zeta(2k)$ (`arXiv:2203.13930v1`):

* Vieta's coefficient extraction for the $r$-th elementary symmetric polynomial
  $e_r(t_1, \dots, t_n)$ from the univariate product $\prod_{i=1}^n (X + t_i)$;
* The binomial shift formula
  $$e_k(t_1 + 1, \dots, t_n + 1) =
    \sum_{\ell=0}^k \binom{n - \ell}{k - \ell} e_\ell(t_1, \dots, t_n);$$
* The Newton–Girard recurrence expressing the $k$-th power sum $f_k$ in terms of $e_1, \dots, e_k$
  and $f_1, \dots, f_{k-1}$.

## Main declarations

* `Papers.arxiv_2203_13930.esymmEval`: $r$-th elementary symmetric polynomial evaluated at a
  finite tuple $t : \mathrm{Fin}\, n \to R$.
* `Papers.arxiv_2203_13930.psumEval`: $r$-th power sum evaluated at $t : \mathrm{Fin}\, n \to R$.
* `Papers.arxiv_2203_13930.esymmEval_eq_prod_X_add_C_coeff`: Vieta coefficient extraction.
* `Papers.arxiv_2203_13930.esymmEval_add_one`: shift identity for $e_k(t_1 + 1, \dots, t_n + 1)$.
* `Papers.arxiv_2203_13930.psumEval_eq_newtonGirard`: Newton–Girard recurrence for $f_k$.

## Source correspondence

* Definition of $f_r$ and $e_r$ (`main.tex`, lines 46–47).
* Newton–Girard formula (`main.tex`, line 50).
* Binomial shift formula for $e_k(t_1 + 1, \dots, t_n + 1)$
  (`main.tex`, line 64).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13930

open Finset Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `r`-th elementary symmetric polynomial evaluated at `t : Fin n → R`. -/
noncomputable def esymmEval {n : ℕ} (t : Fin n → R) (r : ℕ) : R :=
  MvPolynomial.aeval t (MvPolynomial.esymm (Fin n) R r)

/-- The `r`-th power sum `∑ i, (t i) ^ r` evaluated at `t : Fin n → R`. -/
noncomputable def psumEval {n : ℕ} (t : Fin n → R) (r : ℕ) : R :=
  MvPolynomial.aeval t (MvPolynomial.psum (Fin n) R r)

/-- Unfolding formula for `esymmEval` as a sum over `r`-element subsets of `Fin n`. -/
lemma esymmEval_def {n : ℕ} (t : Fin n → R) (r : ℕ) :
    esymmEval t r = ∑ s ∈ (univ : Finset (Fin n)).powersetCard r, ∏ i ∈ s, t i := by
  simp [esymmEval, MvPolynomial.esymm, map_sum, map_prod]

/-- Unfolding formula for `psumEval` as `∑ i : Fin n, (t i) ^ r`. -/
lemma psumEval_def {n : ℕ} (t : Fin n → R) (r : ℕ) :
    psumEval t r = ∑ i : Fin n, t i ^ r := by
  simp [psumEval, MvPolynomial.psum, map_sum]

@[simp]
lemma esymmEval_zero {n : ℕ} (t : Fin n → R) : esymmEval t 0 = 1 := by
  simp [esymmEval]

lemma esymmEval_of_gt {n r : ℕ} (t : Fin n → R) (hr : n < r) : esymmEval t r = 0 := by
  rw [esymmEval_def, powersetCard_eq_empty.mpr (by simp [hr]), sum_empty]

/-- Vieta's formula: for `r ≤ n`, `esymmEval t r` is the coefficient of `X ^ (n - r)` in
`∏ i : Fin n, (X + C (t i))`. -/
theorem esymmEval_eq_prod_X_add_C_coeff {n r : ℕ} (t : Fin n → R) (hr : r ≤ n) :
    esymmEval t r = (∏ i : Fin n, (X + C (t i))).coeff (n - r) := by
  rw [Finset.prod_X_add_C_coeff _ _ (by simp [Nat.sub_le n r]), esymmEval_def]
  simp only [card_univ, Fintype.card_fin, Nat.sub_sub_self hr]

/-- The polynomial `∏ i : Fin n, (X + C (t i))` expands as
`∑ l ∈ range (n + 1), C (esymmEval t l) * X ^ (n - l)`. -/
theorem prod_X_add_C_eq_sum_esymmEval {n : ℕ} (t : Fin n → R) :
    (∏ i : Fin n, (X + C (t i))) =
      ∑ l ∈ range (n + 1), C (esymmEval t l) * X ^ (n - l) := by
  let s : Multiset R := (univ : Finset (Fin n)).val.map t
  have hcard : Multiset.card s = n := by simp [s]
  have hesymm (l : ℕ) : s.esymm l = esymmEval t l := by
    rw [esymmEval_def, ← Finset.esymm_map_val]
  calc
    (∏ i : Fin n, (X + C (t i))) =
        ((univ : Finset (Fin n)).val.map fun i => X + C (t i)).prod :=
      Finset.prod_eq_multiset_prod univ (fun i => X + C (t i))
    _ = (s.map fun r => X + C r).prod := by
      simp [s, Function.comp_def]
    _ = ∑ l ∈ range (Multiset.card s + 1), C (s.esymm l) * X ^ (Multiset.card s - l) :=
      Multiset.prod_X_add_C_eq_sum_esymm s
    _ = ∑ l ∈ range (n + 1), C (esymmEval t l) * X ^ (n - l) := by
      simp only [hcard, hesymm]

/-- Binomial shift identity for elementary symmetric polynomials:
`e_k(t_1 + 1, ..., t_n + 1) = ∑ l = 0..k, (n - l).choose (k - l) * e_l(t_1, ..., t_n)`. -/
theorem esymmEval_add_one {n : ℕ} (t : Fin n → R) (k : ℕ) :
    esymmEval (fun i => t i + 1) k =
      ∑ l ∈ range (k + 1), ((n - l).choose (k - l) : R) * esymmEval t l := by
  by_cases hk : k ≤ n
  · have hpoly :
        (∏ i : Fin n, (X + C (t i + 1))) =
          ∑ l ∈ range (n + 1), C (esymmEval t l) * (X + 1) ^ (n - l) := by
      have hfactor :
          (∏ i : Fin n, (X + C (t i + 1))) = (∏ i : Fin n, (X + C (t i))).comp (X + 1) := by
        rw [Polynomial.prod_comp]
        refine prod_congr rfl fun i _ => ?_
        simp [add_assoc, add_comm, add_left_comm]
      rw [hfactor, prod_X_add_C_eq_sum_esymmEval t, Polynomial.sum_comp]
      refine sum_congr rfl fun l _ => ?_
      simp [mul_comp, C_comp, pow_comp]
    have hcoeff := congrArg (fun p : R[X] => p.coeff (n - k)) hpoly
    rw [← esymmEval_eq_prod_X_add_C_coeff (fun i => t i + 1) hk] at hcoeff
    rw [hcoeff, finsetSum_coeff]
    have hsub : range (k + 1) ⊆ range (n + 1) := range_mono (Nat.succ_le_succ hk)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun l hl => ?_
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
      rw [coeff_C_mul, add_pow]
      simp only [one_pow, mul_one, finsetSum_coeff, ← C_eq_natCast]
      rw [sum_eq_single (n - k)]
      · rw [mul_comm (X ^ (n - k)), coeff_C_mul_X_pow]
        simp only [↓reduceIte]
        have hchoose : (n - l).choose (n - k) = (n - l).choose (k - l) := by
          rw [← Nat.choose_symm (Nat.sub_le_sub_left hlk n),
            show n - l - (n - k) = k - l by omega]
        rw [hchoose, mul_comm (esymmEval t l)]
      · intro j _ hj
        rw [mul_comm (X ^ j), coeff_C_mul_X_pow]
        simp [Ne.symm hj]
      · intro hmem
        exfalso
        apply hmem
        rw [mem_range]
        exact Nat.lt_succ_of_le (Nat.sub_le_sub_left hlk n)
    · intro l hl hnotmem
      have hkl : k < l :=
        Nat.lt_of_not_ge (fun h => hnotmem (mem_range.mpr (Nat.lt_succ_of_le h)))
      have hdeg1 : (X + 1 : R[X]).natDegree ≤ 1 :=
        (natDegree_add_le X 1).trans (by simp [natDegree_X_le])
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt]
      · simp
      · calc
          ((X + 1 : R[X]) ^ (n - l)).natDegree ≤ (n - l) * (X + 1 : R[X]).natDegree :=
            natDegree_pow_le
          _ ≤ (n - l) * 1 := Nat.mul_le_mul_left _ hdeg1
          _ = n - l := mul_one _
          _ < n - k :=
            Nat.sub_lt_sub_left (hkl.trans_le (Nat.lt_succ_iff.mp (mem_range.mp hl))) hkl
  · push Not at hk
    rw [esymmEval_of_gt _ hk]
    symm
    refine sum_eq_zero fun l hl => ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    by_cases hln : l ≤ n
    · have hchoose : (n - l).choose (k - l) = 0 :=
        Nat.choose_eq_zero_of_lt (Nat.sub_lt_sub_right hln hk)
      simp [hchoose]
    · push Not at hln
      simp [esymmEval_of_gt _ hln]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The **Newton–Girard formula**: for `1 ≤ k`,
`f_k = (-1) ^ (k - 1) * (k * e_k + ∑ l ∈ Ico 1 k, (-1) ^ l * f_l * e_{k - l})`. -/
theorem psumEval_eq_newtonGirard {n k : ℕ} (t : Fin n → R) (hk : 1 ≤ k) :
    psumEval t k =
      (-1 : R) ^ (k - 1) *
        ((k : R) * esymmEval t k +
          ∑ l ∈ Ico 1 k, (-1 : R) ^ l * psumEval t l * esymmEval t (k - l)) := by
  have hng :=
    congrArg (MvPolynomial.aeval t) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R k hk)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at hng
  change psumEval t k =
    (-1 : R) ^ (k + 1) * (k : R) * esymmEval t k -
      ∑ a ∈ filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k) (antidiagonal k),
        (-1 : R) ^ a.1 * esymmEval t a.1 * psumEval t a.2 at hng
  have hpow_k : (-1 : R) ^ (k + 1) = (-1 : R) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [pow_add]
  have hsum :
      (∑ a ∈ filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k) (antidiagonal k),
        (-1 : R) ^ a.1 * esymmEval t a.1 * psumEval t a.2) =
        -((-1 : R) ^ (k - 1) *
          ∑ l ∈ Ico 1 k, (-1 : R) ^ l * psumEval t l * esymmEval t (k - l)) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_nbij' (fun a => a.2) (fun l => (k - l, l)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_filter, mem_antidiagonal, Set.mem_Ioo] at ha
      rw [mem_Ico]
      exact ⟨by omega, by omega⟩
    · intro l hl
      rw [mem_Ico] at hl
      rw [mem_filter, mem_antidiagonal, Set.mem_Ioo]
      exact ⟨by omega, ⟨by omega, by omega⟩⟩
    · intro a ha
      rw [mem_filter, mem_antidiagonal] at ha
      ext
      · simp; omega
      · simp
    · intro l _
      simp
    · intro a ha
      rw [mem_filter, mem_antidiagonal, Set.mem_Ioo] at ha
      have ha1 : a.1 = k - a.2 := by omega
      rw [ha1]
      have hsign : (-1 : R) ^ (k - a.2) = -((-1 : R) ^ (k - 1) * (-1 : R) ^ a.2) := by
        have h1 : (-1 : R) ^ (k - 1) * (-1 : R) ^ a.2 = (-1 : R) ^ (k - 1 + a.2) :=
          (pow_add (-1 : R) (k - 1) a.2).symm
        have h2 : (-1 : R) ^ (k - 1 + a.2) * (-1 : R) ^ (k - a.2) = -1 := by
          rw [← pow_add, show k - 1 + a.2 + (k - a.2) = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]
          norm_num
        have h3 : (-1 : R) ^ (k - a.2) * (-1 : R) ^ (k - a.2) = 1 := by
          rw [← pow_add, show k - a.2 + (k - a.2) = 2 * (k - a.2) by omega, pow_mul]
          norm_num
        calc
          (-1 : R) ^ (k - a.2) =
              -((-1 : R) ^ (k - 1 + a.2) * (-1 : R) ^ (k - a.2)) * (-1 : R) ^ (k - a.2) := by
            rw [h2]; ring
          _ = -((-1 : R) ^ (k - 1 + a.2) * ((-1 : R) ^ (k - a.2) * (-1 : R) ^ (k - a.2))) := by
            ring
          _ = -((-1 : R) ^ (k - 1) * (-1 : R) ^ a.2) := by
            rw [h3, mul_one, h1]
      rw [hsign]
      ring
  rw [hng, hpow_k, hsum]
  ring

end CommRing

end Papers.arxiv_2203_13930
