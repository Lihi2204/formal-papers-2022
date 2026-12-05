module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim,
"Some identities and properties on degenerate Stirling numbers", arXiv:2201.07431 (v1),
https://arxiv.org/abs/2201.07431v1. Original paper copyright (c) 2022 Taekyun Kim and
Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_2201_07431.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Generating Series and Second-Kind Identities for Degenerate Stirling Numbers

Algebraic basis expansions, binomial convolutions, formal exponential generating series over
commutative $\mathbb{Q}$-algebras, and convergent real power-series expansions for Lah numbers,
degenerate Stirling numbers of both kinds, degenerate $r$-Stirling numbers of the second kind,
and degenerate Bell polynomials and numbers.

## Main declarations

- `Polynomial.degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond`,
  `Ring.degenerateDescFactorial_add_natCast_eq_sum_kimDegRStirlingSecond`,
  `Ring.kimDegRStirlingSecond_eq_sum_choose_mul_degenerateDescFactorial`,
  `Ring.kimDegRStirlingSecond_eq_sum_choose_mul_descPochhammer`: shifted falling-factorial basis
  expansion and explicit binomial formulas for degenerate $r$-Stirling numbers of the second kind.
- `Ring.sum_choose_mul_kimDegStirlingSecond_eq_succ_mul_add`,
  `Ring.sum_choose_mul_kimDegStirlingSecond_mul_degenerateDescFactorial_one`: binomial convolution
  identities for degenerate Stirling numbers of the second kind.
- `Ring.pow_mul_sum_choose_mul_kimDegStirlingSecond_mul_kimDegBellPoly`,
  `Ring.sum_choose_mul_kimDegStirlingSecond_mul_kimDegBell`,
  `Ring.sum_Icc_mul_kimDegStirlingSecond_eq_sum_kimDegBell`: binomial convolution identities
  relating degenerate Stirling numbers of the second kind to degenerate Bell polynomials and
  numbers.
- `PowerSeries.lahSeries`, `PowerSeries.X_mul_invOfUnit_one_sub_X_pow`,
  `Real.hasSum_lahNumber_div_factorial`: formal and convergent real exponential generating series
  for unsigned Lah numbers.
- `PowerSeries.kimDegLogOneAdd`, `PowerSeries.C_mul_kimDegLogOneAdd_eq_binomialSeries_sub_one`,
  `PowerSeries.coeff_kimDegLogOneAdd_of_ne_zero`,
  `PowerSeries.subst_kimDegLogOneAdd_degExp_sub_one`,
  `PowerSeries.subst_degExp_sub_one_kimDegLogOneAdd`: formal degenerate logarithm series
  $\log_\lambda(1 + X)$ and mutual compositional inversion with $e_\lambda(X) - 1$.
- `PowerSeries.kimDegStirlingSecondSeries`, `PowerSeries.degExp_one_sub_one_pow_eq_factorial_smul`,
  `Real.hasSum_kimDegStirlingSecond_div_factorial`: formal and real exponential generating series
  for degenerate Stirling numbers of the second kind.
- `PowerSeries.kimDegStirlingFirstSeries`, `PowerSeries.kimDegLogOneAdd_pow_eq_factorial_smul`,
  `PowerSeries.coeff_degExp_one_mul_kimDegLogOneAdd_pow`,
  `Real.hasSum_kimDegStirlingFirst_div_factorial`: formal and real exponential generating series
  for degenerate Stirling numbers of the first kind.
- `PowerSeries.kimDegRStirlingSecondSeries`, `PowerSeries.degExp_mul_degExp_one_sub_one_pow`,
  `Real.hasSum_kimDegRStirlingSecond_div_factorial`: formal and real exponential generating series
  for degenerate $r$-Stirling numbers of the second kind.
- `PowerSeries.kimDegBellSeries`, `PowerSeries.subst_C_mul_degExp_sub_one_exp`,
  `Real.hasSum_kimDegBellPoly_div_factorial`: formal and real exponential generating series for
  degenerate Bell polynomials.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.07431v1`):

- Eq. (4) (`\label{4}`): `PowerSeries.lahSeries`, `PowerSeries.lahSeries_def`,
  `PowerSeries.X_mul_invOfUnit_one_sub_X_pow`, `Real.hasSum_lahNumber_div_factorial`.
- Eq. (8) (`\label{9}`): `PowerSeries.kimDegLogOneAdd`, `PowerSeries.kimDegLogOneAdd_def`,
  `PowerSeries.C_mul_kimDegLogOneAdd_eq_binomialSeries_sub_one`,
  `PowerSeries.coeff_kimDegLogOneAdd_of_ne_zero`,
  `PowerSeries.subst_kimDegLogOneAdd_degExp_sub_one`,
  `PowerSeries.subst_degExp_sub_one_kimDegLogOneAdd`.
- Eq. (11) (`\label{12}`): `PowerSeries.kimDegStirlingSecondSeries`,
  `PowerSeries.kimDegStirlingSecondSeries_def`,
  `PowerSeries.degExp_one_sub_one_pow_eq_factorial_smul`,
  `Real.hasSum_kimDegStirlingSecond_div_factorial`.
- Eq. (12) (`\label{13}`), lines 398--399: `PowerSeries.kimDegStirlingFirstSeries`,
  `PowerSeries.kimDegStirlingFirstSeries_def`,
  `PowerSeries.kimDegLogOneAdd_pow_eq_factorial_smul`,
  `PowerSeries.coeff_degExp_one_mul_kimDegLogOneAdd_pow`,
  `Real.hasSum_kimDegStirlingFirst_div_factorial`.
- Eq. (15) (`\label{16}`), Theorem 1 (lines 157, 177--182):
  `Ring.sum_choose_mul_kimDegStirlingSecond_eq_succ_mul_add`,
  `Ring.sum_choose_mul_kimDegStirlingSecond_mul_degenerateDescFactorial_one`.
- Eq. (19) (`\label{20}`), Eq. (21) (`\label{22}`), Eq. (23) (`\label{23-1}`), Theorem 2
  (lines 185, 195, 207, 216--222):
  `Polynomial.degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond`,
  `Ring.degenerateDescFactorial_add_natCast_eq_sum_kimDegRStirlingSecond`,
  `Ring.kimDegRStirlingSecond_eq_sum_choose_mul_degenerateDescFactorial`,
  `Ring.kimDegRStirlingSecond_eq_sum_choose_mul_descPochhammer`,
  `PowerSeries.kimDegRStirlingSecondSeries`, `PowerSeries.kimDegRStirlingSecondSeries_def`,
  `PowerSeries.degExp_mul_degExp_one_sub_one_pow`,
  `Real.hasSum_kimDegRStirlingSecond_div_factorial`.
- Eq. (44) (`\label{43}`), Theorem 10 (lines 390, 413--427):
  `Ring.pow_mul_sum_choose_mul_kimDegStirlingSecond_mul_kimDegBellPoly`,
  `Ring.sum_choose_mul_kimDegStirlingSecond_mul_kimDegBell`,
  `Ring.sum_Icc_mul_kimDegStirlingSecond_eq_sum_kimDegBell`, `PowerSeries.kimDegBellSeries`,
  `PowerSeries.kimDegBellSeries_def`, `PowerSeries.subst_C_mul_degExp_sub_one_exp`,
  `Real.hasSum_kimDegBellPoly_div_factorial`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07431

open scoped Topology _root_.PowerSeries

/-! ### Degenerate second-kind, $r$-Stirling, and Bell combinatorial identities -/

section CombinatorialIdentities

open Finset _root_.Polynomial

private lemma monic_descPochhammer_ring {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer R k).Monic :=
  degenerateDescPochhammer_one_left R k ▸ monic_degenerateDescPochhammer (1 : R) k

private lemma natDegree_descPochhammer_ring {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    (descPochhammer R k).natDegree = k := by
  rw [← degenerateDescPochhammer_one_left, natDegree_degenerateDescPochhammer]

private lemma sum_Icc_eq_sum_range_of_lt_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k n : ℕ)
    (h0 : ∀ j < k, f j = 0) :
    ∑ j ∈ Finset.Icc k n, f j = ∑ j ∈ Finset.range (n + 1), f j := by
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) fun j hj hnot ↦
      h0 j ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega

private lemma sum_C_mul_triangular_swap {R : Type*} [CommRing R] (P : ℕ → R[X]) (u : ℕ → R)
    (v : ℕ → ℕ → R) (hv : ∀ {l j}, l < j → v l j = 0) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1),
        C (u l) * ∑ j ∈ Finset.range (l + 1), C (v l j) * P j =
      ∑ j ∈ Finset.range (n + 1),
        C (∑ l ∈ Finset.range (n + 1), v l j * u l) * P j := by
  calc
    ∑ l ∈ Finset.range (n + 1), C (u l) * ∑ j ∈ Finset.range (l + 1), C (v l j) * P j
        = ∑ l ∈ Finset.range (n + 1), C (u l) * ∑ j ∈ Finset.range (n + 1), C (v l j) * P j := by
      refine Finset.sum_congr rfl fun l hl ↦ congrArg (C (u l) * ·) ?_
      refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hl; omega))
        fun j _ hj ↦ ?_
      have hlj : l < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      simp [hv hlj]
    _ = ∑ j ∈ Finset.range (n + 1), C (∑ l ∈ Finset.range (n + 1), v l j * u l) * P j := by
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

private lemma degenerateDescPochhammer_comp_X_add_C {R : Type*} [CommRing R] (lam y : R)
    (n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (X + C y) =
      ∑ l ∈ Finset.range (n + 1),
        C ((n.choose l : R) * degenerateDescFactorial lam y (n - l)) *
          degenerateDescPochhammer R lam l := by
  rw [Polynomial.comp_eq_aeval, aeval_degenerateDescPochhammer, Polynomial.algebraMap_eq,
    degenerateDescFactorial_add (C lam) X (C y) n]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hX : degenerateDescFactorial (C lam) (X : R[X]) l = degenerateDescPochhammer R lam l := by
    simpa [Polynomial.algebraMap_eq] using
      (aeval_degenerateDescPochhammer (B := R[X]) lam (X : R[X]) l).symm
  have hC : degenerateDescFactorial (C lam) (C y) (n - l) =
      C (degenerateDescFactorial lam y (n - l)) :=
    (RingHom.map_degenerateDescFactorial (C : R →+* R[X]) lam y (n - l)).symm
  rw [hX, hC, map_mul, map_natCast]; ring

namespace Polynomial

/-- Shifted falling-Pochhammer basis expansion
$(X + r)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}^{(r)}(n + r, k + r) (X)_k$ in $R[X]$ over
any commutative ring $R$. -/
theorem degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond
    (R : Type*) [CommRing R] (lam : R) (r n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (X + C (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        C (Ring.kimDegRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomp :
        (degenerateDescPochhammer R lam (n + 1)).comp (X + C (r : R)) =
          (degenerateDescPochhammer R lam n).comp (X + C (r : R)) *
            (X + C ((r : R) - (n : R) * lam)) := by
      rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp, map_sub]; ring
    have hstep : ∀ k : ℕ, descPochhammer R k * (X + C ((r : R) - (n : R) * lam)) =
        descPochhammer R (k + 1) + C (((k + r : ℕ) : R) - (n : R) * lam) * descPochhammer R k :=
      fun k ↦ by
        rw [descPochhammer_succ_right, ← C_eq_natCast, Nat.cast_add, map_sub, map_sub, map_add]
        ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            C ((((k + r : ℕ) : R) - (n : R) * lam) *
              Ring.kimDegRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R k =
          C (Ring.kimDegRStirlingSecond lam r (n + 1 + r) r) * descPochhammer R 0 +
            ∑ k ∈ Finset.range (n + 1),
              C ((((k + 1 + r : ℕ) : R) - (n : R) * lam) *
                Ring.kimDegRStirlingSecond lam r (n + r) (k + 1 + r)) *
                  descPochhammer R (k + 1) := by
      have htop :
          C ((((n + 1 + r : ℕ) : R) - (n : R) * lam) *
            Ring.kimDegRStirlingSecond lam r (n + r) (n + 1 + r)) *
              descPochhammer R (n + 1) = 0 := by
        simp [Ring.kimDegRStirlingSecond_eq_zero_of_lt lam r (by omega : n + r < n + 1 + r)]
      have hbot :
          (((0 + r : ℕ) : R) - (n : R) * lam) *
            Ring.kimDegRStirlingSecond lam r (n + r) (0 + r) =
          Ring.kimDegRStirlingSecond lam r (n + 1 + r) r := by
        rw [zero_add, Ring.kimDegRStirlingSecond_add_zero, Ring.kimDegRStirlingSecond_add_zero,
          degenerateDescFactorial_succ, mul_comm]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ', hbot, add_comm]
    rw [hcomp, ih, Finset.sum_mul]
    have hexp :
        ∑ k ∈ Finset.range (n + 1),
            C (Ring.kimDegRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R k *
              (X + C ((r : R) - (n : R) * lam)) =
          (∑ k ∈ Finset.range (n + 1),
              C (Ring.kimDegRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R (k + 1)) +
            ∑ k ∈ Finset.range (n + 1),
              C ((((k + r : ℕ) : R) - (n : R) * lam) *
                Ring.kimDegRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, hstep k, map_mul]; ring
    rw [hexp, hshift, ← add_assoc, add_comm _ (C _ * descPochhammer R 0), add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1), zero_add, add_comm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Ring.kimDegRStirlingSecond_succ_add_succ_add, map_add, add_mul]

end Polynomial

namespace Ring

/-- Pointwise shifted falling-factorial expansion
$(x + r)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}^{(r)}(n + r, k + r) (x)_k$ over any
commutative ring $R$. -/
theorem degenerateDescFactorial_add_natCast_eq_sum_kimDegRStirlingSecond
    {R : Type*} [CommRing R] (lam x : R) (r n : ℕ) :
    degenerateDescFactorial lam (x + (r : R)) n =
      ∑ k ∈ Finset.range (n + 1),
        Ring.kimDegRStirlingSecond lam r (n + r) (k + r) * (descPochhammer R k).eval x := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond R lam r n)
  simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using h

/-- Explicit binomial expansion
$S_{2, \lambda}^{(r)}(n + r, k + r) = \sum_{l=k}^{n} \binom{n}{l} S_{2, \lambda}(l, k)
(r)_{n - l, \lambda}$ of the degenerate $r$-Stirling numbers of the second kind for $k \le n$
over any commutative ring $R$. -/
theorem kimDegRStirlingSecond_eq_sum_choose_mul_degenerateDescFactorial
    {R : Type*} [CommRing R] (lam : R) (r : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    Ring.kimDegRStirlingSecond lam r (n + r) (k + r) =
      ∑ l ∈ Finset.Icc k n,
        (n.choose l : R) * Ring.kimDegStirlingSecond lam l k *
          degenerateDescFactorial lam (r : R) (n - l) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hpoly :
        ∑ j ∈ Finset.range (n + 1),
            C (Ring.kimDegRStirlingSecond lam r (n + r) (j + r)) * descPochhammer R j =
          ∑ j ∈ Finset.range (n + 1),
            C (∑ l ∈ Finset.range (n + 1),
              Ring.kimDegStirlingSecond lam l j *
                ((n.choose l : R) * degenerateDescFactorial lam (r : R) (n - l))) *
              descPochhammer R j := by
      rw [← Polynomial.degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond,
        degenerateDescPochhammer_comp_X_add_C]
      simp_rw [Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond]
      exact sum_C_mul_triangular_swap (descPochhammer R) _ _
        (Ring.kimDegStirlingSecond_eq_zero_of_lt lam) n
    have hcoeff := Polynomial.eq_of_sum_C_mul_monic_eq monic_descPochhammer_ring
      natDegree_descPochhammer_ring (n + 1) hpoly (Nat.lt_succ_of_le hkn)
    rw [hcoeff, sum_Icc_eq_sum_range_of_lt_zero _ k n
      (fun l hlk ↦ by simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam hlk])]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dual binomial expansion
$S_{2, \lambda}^{(r)}(n + r, k + r) = \sum_{l=k}^{n} \binom{l}{k} S_{2, \lambda}(n, l)
(r)_{l - k}$ of the degenerate $r$-Stirling numbers of the second kind in terms of classical
falling factorials for $k \le n$ over any commutative ring $R$. -/
theorem kimDegRStirlingSecond_eq_sum_choose_mul_descPochhammer
    {R : Type*} [CommRing R] (lam : R) (r : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    Ring.kimDegRStirlingSecond lam r (n + r) (k + r) =
      ∑ l ∈ Finset.Icc k n,
        (l.choose k : R) * Ring.kimDegStirlingSecond lam n l *
          (descPochhammer R (l - k)).eval (r : R) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hdesc_comp : ∀ l : ℕ,
        (descPochhammer R l).comp (X + C (r : R)) =
          ∑ j ∈ Finset.range (l + 1),
            C ((l.choose j : R) * (descPochhammer R (l - j)).eval (r : R)) *
              descPochhammer R j := fun l ↦ by
      simpa only [degenerateDescPochhammer_one_left, degenerateDescFactorial_one_left] using
        degenerateDescPochhammer_comp_X_add_C (1 : R) (r : R) l
    have hpoly :
        ∑ j ∈ Finset.range (n + 1),
            C (Ring.kimDegRStirlingSecond lam r (n + r) (j + r)) * descPochhammer R j =
          ∑ j ∈ Finset.range (n + 1),
            C (∑ l ∈ Finset.range (n + 1),
              ((l.choose j : R) * (descPochhammer R (l - j)).eval (r : R)) *
                Ring.kimDegStirlingSecond lam n l) * descPochhammer R j := by
      rw [← Polynomial.degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond,
        Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R lam n,
        Polynomial.sum_comp]
      simp_rw [mul_comp, C_comp, hdesc_comp]
      exact sum_C_mul_triangular_swap (descPochhammer R) _ _
        (fun hlj ↦ by simp [Nat.choose_eq_zero_of_lt hlj]) n
    have hcoeff := Polynomial.eq_of_sum_C_mul_monic_eq monic_descPochhammer_ring
      natDegree_descPochhammer_ring (n + 1) hpoly (Nat.lt_succ_of_le hkn)
    rw [hcoeff, sum_Icc_eq_sum_range_of_lt_zero _ k n
      (fun l hlk ↦ by simp [Nat.choose_eq_zero_of_lt hlk])]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma descPochhammer_eval_one_eq {R : Type*} [CommRing R] :
    ∀ m : ℕ, (descPochhammer R m).eval 1 = if m ≤ 1 then 1 else 0
  | 0 | 1 => by simp
  | m + 2 => by
    rw [ite_eq_right (by omega)]
    induction m with
    | zero => rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval]; simp
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, descPochhammer_succ_eval, ih, zero_mul]

/-- Binomial convolution identity
$\sum_{j=k}^{n} \binom{n}{j} S_{2, \lambda}(j, k) (1)_{n - j, \lambda} =
(k + 1) S_{2, \lambda}(n, k + 1) + S_{2, \lambda}(n, k)$ for $k \le n$ over any commutative
ring $R$. -/
theorem sum_choose_mul_kimDegStirlingSecond_eq_succ_mul_add
    {R : Type*} [CommRing R] (lam : R) {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n,
        (n.choose j : R) * Ring.kimDegStirlingSecond lam j k *
          degenerateDescFactorial lam 1 (n - j) =
      ((k + 1 : ℕ) : R) * Ring.kimDegStirlingSecond lam n (k + 1) +
        Ring.kimDegStirlingSecond lam n k := by
  have h1 := kimDegRStirlingSecond_eq_sum_choose_mul_degenerateDescFactorial lam 1 hkn
  have h2 := kimDegRStirlingSecond_eq_sum_choose_mul_descPochhammer lam 1 hkn
  simp only [Nat.cast_one] at h1 h2
  rw [← h1, h2]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam k.lt_succ_self]
  · have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.Icc k n := fun l hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rw [Finset.mem_Icc]; rcases hl with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega)]
      simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, descPochhammer_zero,
        Polynomial.eval_one, mul_one, Nat.add_sub_cancel_left, Nat.choose_succ_self_right,
        descPochhammer_one, Polynomial.eval_X, add_comm]
    · intro l hl hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := (Finset.mem_Icc.mp hl).1
      rw [descPochhammer_eval_one_eq, ite_eq_right (by omega), mul_zero]

/-- Shifted-row binomial convolution identity
$\sum_{j=k}^{n} \binom{n}{j} S_{2, \lambda}(j, k) (1)_{n - j, \lambda} =
S_{2, \lambda}(n + 1, k + 1) + n\lambda S_{2, \lambda}(n, k + 1)$ for $k \le n$ over any
commutative ring $R$. -/
theorem sum_choose_mul_kimDegStirlingSecond_mul_degenerateDescFactorial_one
    {R : Type*} [CommRing R] (lam : R) {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n,
        (n.choose j : R) * Ring.kimDegStirlingSecond lam j k *
          degenerateDescFactorial lam 1 (n - j) =
      Ring.kimDegStirlingSecond lam (n + 1) (k + 1) +
        (n : R) * lam * Ring.kimDegStirlingSecond lam n (k + 1) := by
  rw [sum_choose_mul_kimDegStirlingSecond_eq_succ_mul_add lam hkn, add_comm,
    ← Ring.kimDegStirlingSecond_succ_succ_add_mul]

private lemma sum_choose_mul_kimDegStirlingSecond_mul {R : Type*} [CommRing R] (lam : R) :
    ∀ n p j : ℕ,
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * Ring.kimDegStirlingSecond lam k p *
          Ring.kimDegStirlingSecond lam (n - k) j =
        ((p + j).choose p : R) * Ring.kimDegStirlingSecond lam n (p + j)
  | 0, 0, 0 | 0, 0, _ + 1 => by simp
  | 0, p + 1, j => by simp [show p + 1 + j = (p + j) + 1 by omega]
  | _ + 1, 0, 0 | _ + 1, 0, _ + 1 => by rw [Finset.sum_range_succ']; simp
  | n + 1, p + 1, 0 => by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun x hx ↦ by
      rw [show n + 1 - x = (n - x) + 1 by have := Finset.mem_range.mp hx; omega,
        Ring.kimDegStirlingSecond_succ_zero, mul_zero]]; simp
  | n + 1, p + 1, j + 1 => by
    let A : ℕ → R := fun k ↦
      Ring.kimDegStirlingSecond lam k (p + 1) * Ring.kimDegStirlingSecond lam (n + 1 - k) (j + 1)
    have hA0 : A 0 = 0 := by simp [A]
    have hAtop : A (n + 1) = 0 := by simp [A]
    have hlhs : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * A k =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : R) * (A (m + 1) + A m) := by
      rw [Finset.sum_range_succ' _ (n + 1), hA0, mul_zero, add_zero]
      have hpas : ∑ m ∈ Finset.range (n + 1), ((n + 1).choose (m + 1) : R) * A (m + 1) =
          (∑ m ∈ Finset.range (n + 1), (n.choose m : R) * A (m + 1)) +
            ∑ m ∈ Finset.range (n + 1), (n.choose (m + 1) : R) * A (m + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      have hboth : ∑ k ∈ Finset.range (n + 2), (n.choose k : R) * A k =
          ∑ m ∈ Finset.range (n + 1), (n.choose m : R) * A m := by
        rw [Finset.sum_range_succ, hAtop, mul_zero, add_zero]
      rw [Finset.sum_range_succ' _ (n + 1), hA0, mul_zero, add_zero] at hboth
      rw [hpas, hboth, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (mul_add _ _ _).symm
    have hterm : ∀ m ∈ Finset.range (n + 1), (n.choose m : R) * (A (m + 1) + A m) =
        (n.choose m : R) * Ring.kimDegStirlingSecond lam m p *
            Ring.kimDegStirlingSecond lam (n - m) (j + 1) +
          (n.choose m : R) * Ring.kimDegStirlingSecond lam m (p + 1) *
            Ring.kimDegStirlingSecond lam (n - m) j +
          (((p + 1 + j + 1 : ℕ) : R) - (n : R) * lam) *
            ((n.choose m : R) * Ring.kimDegStirlingSecond lam m (p + 1) *
              Ring.kimDegStirlingSecond lam (n - m) (j + 1)) := fun m hm ↦ by
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [A]
      rw [Nat.succ_sub_succ_eq_sub, show n + 1 - m = (n - m) + 1 by omega,
        Ring.kimDegStirlingSecond_succ_succ lam m p,
        Ring.kimDegStirlingSecond_succ_succ lam (n - m) j, Nat.cast_sub hmn]; push_cast; ring
    simp_rw [mul_assoc ((n + 1).choose _ : R)]
    change ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * A k = _
    rw [hlhs, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_choose_mul_kimDegStirlingSecond_mul lam n p (j + 1),
      sum_choose_mul_kimDegStirlingSecond_mul lam n (p + 1) j,
      sum_choose_mul_kimDegStirlingSecond_mul lam n (p + 1) (j + 1),
      show p + (j + 1) = p + j + 1 by omega, show p + 1 + j = p + j + 1 by omega,
      show p + 1 + (j + 1) = (p + j + 1) + 1 by omega, ← add_mul, ← Nat.cast_add,
      ← Nat.choose_succ_succ (p + j + 1) p, Ring.kimDegStirlingSecond_succ_succ lam n (p + j + 1)]
    push_cast; ring

/-- Binomial convolution identity
$x^p \sum_{k=p}^{n} \binom{n}{k} S_{2, \lambda}(k, p) \phi_{n - k, \lambda}(x) =
\sum_{k=p}^{n} \binom{k}{p} S_{2, \lambda}(n, k) x^k$ relating degenerate Stirling numbers of the
second kind and degenerate Bell polynomials for $p \le n$ over any commutative ring $R$. -/
theorem pow_mul_sum_choose_mul_kimDegStirlingSecond_mul_kimDegBellPoly
    {R : Type*} [CommRing R] (lam x : R) {n p : ℕ} (hpn : p ≤ n) :
    x ^ p *
        ∑ k ∈ Finset.Icc p n,
          (n.choose k : R) * Ring.kimDegStirlingSecond lam k p *
            Ring.kimDegBellPoly lam x (n - k) =
      ∑ k ∈ Finset.Icc p n,
        (k.choose p : R) * Ring.kimDegStirlingSecond lam n k * x ^ k := by
  have hrhs :
      ∑ k ∈ Finset.Icc p n, (k.choose p : R) * Ring.kimDegStirlingSecond lam n k * x ^ k =
        ∑ j ∈ Finset.range (n - p + 1),
          ((p + j).choose p : R) * Ring.kimDegStirlingSecond lam n (p + j) * x ^ (p + j) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ p + j) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_ fun _ _ ↦ rfl
    · intro j hj
      have hle : j ≤ n - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_right p j,
        (Nat.add_le_add_left hle p).trans_eq (Nat.add_sub_of_le hpn)⟩
    · intro k hk
      obtain ⟨hpk, hkn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - p, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right hkn p)),
        Nat.add_sub_of_le hpk⟩
  rw [hrhs]
  simp_rw [← sum_choose_mul_kimDegStirlingSecond_mul lam n p, pow_add, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum,
    sum_Icc_eq_sum_range_of_lt_zero _ p n
      (fun k hkp ↦ by simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam hkp])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hpk : p ≤ k
  · rw [Ring.kimDegBellPoly_eq_sum]
    have hbell :
        ∑ j ∈ Finset.range (n - k + 1), Ring.kimDegStirlingSecond lam (n - k) j * x ^ j =
          ∑ j ∈ Finset.range (n - p + 1), Ring.kimDegStirlingSecond lam (n - k) j * x ^ j :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ by
        have hgt : n - k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam hgt]
    rw [hbell, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_not_ge hpk)]

/-- Binomial convolution identity
$\sum_{k=p}^{n} \binom{n}{k} S_{2, \lambda}(k, p) \phi_{n - k, \lambda} =
\sum_{k=p}^{n} \binom{k}{p} S_{2, \lambda}(n, k)$ relating degenerate Stirling numbers of the
second kind and degenerate Bell numbers for $p \le n$ over any commutative ring $R$. -/
theorem sum_choose_mul_kimDegStirlingSecond_mul_kimDegBell
    {R : Type*} [CommRing R] (lam : R) {n p : ℕ} (hpn : p ≤ n) :
    ∑ k ∈ Finset.Icc p n,
        (n.choose k : R) * Ring.kimDegStirlingSecond lam k p *
          Ring.kimDegBell lam (n - k) =
      ∑ k ∈ Finset.Icc p n,
        (k.choose p : R) * Ring.kimDegStirlingSecond lam n k := by
  simpa [Ring.kimDegBell_def] using
    pow_mul_sum_choose_mul_kimDegStirlingSecond_mul_kimDegBellPoly lam (1 : R) hpn

private lemma kimDegStirlingSecond_succ_one_eq_degenerateDescFactorial
    {R : Type*} [CommRing R] (lam : R) :
    ∀ m : ℕ, Ring.kimDegStirlingSecond lam (m + 1) 1 = degenerateDescFactorial lam 1 (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Ring.kimDegStirlingSecond_succ_succ, Ring.kimDegStirlingSecond_succ_zero, zero_add,
      kimDegStirlingSecond_succ_one_eq_degenerateDescFactorial lam m,
      degenerateDescFactorial_succ lam 1 (m + 1)]; push_cast; ring

/-- Weighted row-sum identity
$\sum_{k=1}^{n} k S_{2, \lambda}(n, k) = \sum_{k=0}^{n-1} \binom{n}{k} \phi_{k, \lambda}
(1)_{n - k, \lambda}$ for $n \ge 1$ over any commutative ring $R$. -/
theorem sum_Icc_mul_kimDegStirlingSecond_eq_sum_kimDegBell
    {R : Type*} [CommRing R] (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : R) * Ring.kimDegStirlingSecond lam n k =
      ∑ k ∈ Finset.range n,
        (n.choose k : R) * Ring.kimDegBell lam k * degenerateDescFactorial lam 1 (n - k) := by
  have h1 := (sum_choose_mul_kimDegStirlingSecond_mul_kimDegBell lam hn).symm
  simp only [Nat.choose_one_right] at h1; rw [h1]
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ _
    have := (Finset.mem_Icc.mp hj₁).2; have := (Finset.mem_Icc.mp hj₂).2; omega
  · intro k hk; have := Finset.mem_range.mp hk
    exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n k⟩, by omega⟩
  · intro j hj; obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [kimDegStirlingSecond_succ_one_eq_degenerateDescFactorial, Nat.choose_symm hjn,
      Nat.sub_sub_self hjn]; ring

end Ring

end CombinatorialIdentities

/-! ### Formal power series generating functions -/

namespace PowerSeries

open _root_.PowerSeries

private lemma inv_factorial_mul_inv_factorial_choose {n j : ℕ} (hjn : j ≤ n) :
    (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hj0, hnj0, hn0]; linarith

section CommRingHelpers

variable {R : Type*} [CommRing R]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {b : R⟦X⟧} (hb0 : constantCoeff b = 0) :
    ∀ {d n : ℕ}, n < d → coeff n (b ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, n, h => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rcases eq_or_ne ij.2 0 with hj0 | hjne
    · rw [hj0, coeff_zero_eq_constantCoeff_apply, hb0, mul_zero]
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero hb0 (by omega : ij.1 < d), zero_mul]

private lemma coeff_subst_eq_sum_range {b : R⟦X⟧} (hb0 : constantCoeff b = 0) (f : R⟦X⟧)
    (n : ℕ) :
    coeff n (PowerSeries.subst b f) =
      ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (b ^ d) := by
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero hb0
  rw [coeff_subst' hb, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    rw [Finset.coe_range, Set.mem_Iio]; by_contra hnot
    exact hd (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hb0 (by omega : n < d), mul_zero])

end CommRingHelpers

section QAlgebraHelpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_succ_mul (n : ℕ) :
    algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * ((n : R) + 1) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
  have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [hn1, ← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs0 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hn0, hs0]

private lemma coeff_degExp_mul_mk_inv_factorial (lam x : R) (b : ℕ → R) (n : ℕ) :
    coeff n (degExp lam x *
        PowerSeries.mk (fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * b m)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * b j * degenerateDescFactorial lam x (n - j) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_mk, coeff_degExp, Algebra.smul_def]
  have hq : algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * algebraMap ℚ R (((n - j).factorial : ℚ)⁻¹) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose j : R) := by
    rw [← map_mul, inv_factorial_mul_inv_factorial_choose hjn, map_mul, map_natCast]
  linear_combination degenerateDescFactorial lam x (n - j) * b j * hq

end QAlgebraHelpers

section LahSeries

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n \in R\llbracket X \rrbracket$ of the unsigned Lah
numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def lahSeries (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ))

section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Unfolding identity for `PowerSeries.lahSeries`. -/
theorem lahSeries_def (k : ℕ) :
    lahSeries R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) := rfl

@[simp, grind =] theorem coeff_lahSeries (k n : ℕ) :
    coeff n (lahSeries R k) = algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_lahSeries (k : ℕ) :
    constantCoeff (lahSeries R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lahSeries]; cases k <;> simp

@[simp] theorem map_lahSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (lahSeries R k) = lahSeries S k := by ext n; simp [RingHom.map_rat_algebraMap]

end

private lemma invOfUnit_one_sub_X_eq_mk_one (R : Type*) [CommRing R] :
    PowerSeries.invOfUnit (1 - X : R⟦X⟧) 1 = PowerSeries.mk 1 := by
  have h1 : (1 - X : R⟦X⟧) * PowerSeries.invOfUnit (1 - X) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 - X) 1 (by simp)
  have h2 : (PowerSeries.mk 1 : R⟦X⟧) * (1 - X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one R
  calc
    PowerSeries.invOfUnit (1 - X : R⟦X⟧) 1
        = ((PowerSeries.mk 1 : R⟦X⟧) * (1 - X)) * PowerSeries.invOfUnit (1 - X) 1 := by
          rw [h2, one_mul]
    _ = PowerSeries.mk 1 * ((1 - X) * PowerSeries.invOfUnit (1 - X) 1) := mul_assoc _ _ _
    _ = PowerSeries.mk 1 := by rw [h1, mul_one]

/-- Formal exponential generating identity
$\left(\frac{X}{1 - X}\right)^k = k! \sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n$ for unsigned Lah
numbers in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem X_mul_invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (X * PowerSeries.invOfUnit (1 - X) 1) ^ k = (k.factorial : R) • PowerSeries.lahSeries R k := by
  rw [invOfUnit_one_sub_X_eq_mk_one]
  cases k with
  | zero => ext n; cases n <;> simp
  | succ d =>
    rw [mul_pow, PowerSeries.mk_one_pow_eq_mk_choose_add]
    ext n
    rw [coeff_X_pow_mul', coeff_smul, coeff_lahSeries, smul_eq_mul]
    split_ifs with hdn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have h1 : ((m.choose d : ℕ) : R) = algebraMap ℚ R (m.choose d : ℚ) := by simp
      have h2 : ((d + 1).factorial : R) = algebraMap ℚ R ((d + 1).factorial : ℚ) := by simp
      rw [coeff_mk, show d + (m + 1 - (d + 1)) = m by omega, h1, h2, ← map_mul]
      congr 1
      have hfac : ((d + 1).factorial : ℚ) * (Nat.lahNumber (m + 1) (d + 1) : ℚ) =
          ((m + 1).factorial : ℚ) * (m.choose d : ℚ) := by
        exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ m d
      have hm0 : ((m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      rw [← mul_div_assoc, hfac, mul_div_cancel_left₀ _ hm0]
    · simp [Nat.lahNumber_eq_zero_of_lt (Nat.lt_of_not_ge hdn)]

end LahSeries

/-! ### Formal degenerate logarithm series -/

section KimDegLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal degenerate logarithm series
$\log_\lambda(1 + X) = \sum_{m=0}^{\infty} \frac{(\lambda - 1)_m}{(m + 1)!} X^{m + 1} \in
R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def kimDegLogOneAdd (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ match n with
    | 0 => 0
    | m + 1 => algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * (descPochhammer R m).eval (lam - 1)

/-- Unfolding identity for `PowerSeries.kimDegLogOneAdd`. -/
theorem kimDegLogOneAdd_def (lam : R) :
    kimDegLogOneAdd lam = PowerSeries.mk fun n ↦ match n with
      | 0 => 0
      | m + 1 =>
        algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * (descPochhammer R m).eval (lam - 1) := rfl

@[simp, grind =] theorem coeff_kimDegLogOneAdd_zero (lam : R) :
    coeff 0 (kimDegLogOneAdd lam) = 0 := coeff_mk 0 _

@[simp, grind =] theorem coeff_kimDegLogOneAdd_succ (lam : R) (m : ℕ) :
    coeff (m + 1) (kimDegLogOneAdd lam) =
      algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * (descPochhammer R m).eval (lam - 1) :=
  coeff_mk (m + 1) _

@[simp] theorem constantCoeff_kimDegLogOneAdd (lam : R) :
    constantCoeff (kimDegLogOneAdd lam) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_kimDegLogOneAdd_zero]

@[simp] theorem kimDegLogOneAdd_zero : kimDegLogOneAdd (0 : R) = PowerSeries.log R := by
  have heval (k : ℕ) :
      (descPochhammer R k).eval ((0 : R) - 1) = (-1 : R) ^ k * (k.factorial : R) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
  ext (_ | m)
  · simp
  · rw [coeff_kimDegLogOneAdd_succ, heval m, coeff_log, ite_eq_right (Nat.succ_ne_zero m)]
    have hpow : (-1 : ℚ) ^ (m + 1 + 1) = (-1 : ℚ) ^ m := by rw [add_assoc, pow_add]; norm_num
    have hfac : ((-1 : R) ^ m * (m.factorial : R)) =
        algebraMap ℚ R ((-1 : ℚ) ^ m * (m.factorial : ℚ)) := by simp
    rw [hpow, hfac, ← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

@[simp] theorem kimDegLogOneAdd_one : kimDegLogOneAdd (1 : R) = X := by
  ext (_ | _ | m) <;> simp [sub_self, descPochhammer_ne_zero_eval_zero, coeff_X]

@[simp] theorem map_kimDegLogOneAdd {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) :
    map f (kimDegLogOneAdd lam) = kimDegLogOneAdd (f lam) := by
  ext n; cases n with
  | zero => simp
  | succ m =>
    simp only [coeff_map, coeff_kimDegLogOneAdd_succ, map_mul, RingHom.map_rat_algebraMap,
      ← degenerateDescFactorial_one_left, RingHom.map_degenerateDescFactorial, map_sub, map_one]

/-- Formal binomial relation $\lambda \log_\lambda(1 + X) = (1 + X)^\lambda - 1$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem C_mul_kimDegLogOneAdd_eq_binomialSeries_sub_one [BinomialRing R] (lam : R) :
    C lam * kimDegLogOneAdd lam = binomialSeries R lam - 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_C_mul, coeff_kimDegLogOneAdd_zero, mul_zero, map_sub,
      coeff_zero_eq_constantCoeff, binomialSeries_constantCoeff, map_one, sub_self]
  | succ m =>
    rw [coeff_C_mul, coeff_kimDegLogOneAdd_succ, map_sub, coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero,
      PowerSeries.coeff_binomialSeries_eq_descPochhammer, descPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, one_div]
    ring

/-- Over a characteristic-zero field $K$, when $\lambda \neq 0$, the $n$-th coefficient of
$\log_\lambda(1 + X)$ equals $\frac{\lambda^{n - 1} (1)_{n, 1 / \lambda}}{n!}$ for $n \ge 1$ (and
$0$ at $n = 0$). -/
theorem coeff_kimDegLogOneAdd_of_ne_zero {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ 0) (n : ℕ) :
    coeff n (kimDegLogOneAdd lam) =
      if n = 0 then 0
      else lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / (n.factorial : K) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, coeff_kimDegLogOneAdd_succ,
      eq_ratCast]
    have hpoch : (descPochhammer K m).eval (lam - 1) =
        lam ^ m * degenerateDescFactorial (1 / lam) 1 (m + 1) := by
      apply mul_left_cancel₀ hlam
      calc
        lam * (descPochhammer K m).eval (lam - 1)
            = (descPochhammer K (m + 1)).eval lam := by
              rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp,
                Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
        _ = degenerateDescFactorial 1 lam (m + 1) := (degenerateDescFactorial_one_left lam _).symm
        _ = lam ^ (m + 1) * degenerateDescFactorial (1 / lam) 1 (m + 1) := by
              rw [pow_mul_degenerateDescFactorial, mul_one_div_cancel hlam, mul_one]
        _ = lam * (lam ^ m * degenerateDescFactorial (1 / lam) 1 (m + 1)) := by rw [pow_succ']; ring
    rw [hpoch]; push_cast; ring

end KimDegLog

/-! ### Formal EGF for degenerate Stirling numbers of the second kind -/

section KimDegStirlingSecondSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
degenerate Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def kimDegStirlingSecondSeries (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegStirlingSecond lam n k

/-- Unfolding identity for `PowerSeries.kimDegStirlingSecondSeries`. -/
theorem kimDegStirlingSecondSeries_def (lam : R) (k : ℕ) :
    kimDegStirlingSecondSeries lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegStirlingSecond lam n k := rfl

@[simp, grind =] theorem coeff_kimDegStirlingSecondSeries (lam : R) (k n : ℕ) :
    coeff n (kimDegStirlingSecondSeries lam k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegStirlingSecond lam n k :=
  coeff_mk _ _

@[simp] theorem constantCoeff_kimDegStirlingSecondSeries (lam : R) (k : ℕ) :
    constantCoeff (kimDegStirlingSecondSeries lam k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_kimDegStirlingSecondSeries]; cases k <;> simp

@[simp] theorem map_kimDegStirlingSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    map f (kimDegStirlingSecondSeries lam k) = kimDegStirlingSecondSeries (f lam) k := by
  ext n; simp [RingHom.map_rat_algebraMap, RingHom.map_kimDegStirlingSecond]

/-- Formal exponential generating identity
$(e_\lambda(X) - 1)^k = k! \sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!}$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_one_sub_one_pow_eq_factorial_smul (lam : R) (k : ℕ) :
    (PowerSeries.degExp lam 1 - 1) ^ k =
      (k.factorial : R) • PowerSeries.kimDegStirlingSecondSeries lam k := by
  induction k with
  | zero => ext n; cases n <;> simp
  | succ k ih =>
    have hsplit :
        (degExp lam 1 - 1) ^ (k + 1) =
          (k.factorial : R) •
            (degExp lam 1 * kimDegStirlingSecondSeries lam k -
              kimDegStirlingSecondSeries lam k) := by
      rw [pow_succ', ih, sub_one_mul, mul_smul_comm, ← smul_sub]
    rw [hsplit]
    ext n
    rw [coeff_smul, coeff_smul, map_sub, kimDegStirlingSecondSeries_def,
      coeff_degExp_mul_mk_inv_factorial, ← kimDegStirlingSecondSeries_def,
      coeff_kimDegStirlingSecondSeries, coeff_kimDegStirlingSecondSeries, smul_eq_mul, smul_eq_mul]
    by_cases hkn : k ≤ n
    · rw [← sum_Icc_eq_sum_range_of_lt_zero _ k n
        (fun j hjk ↦ by simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam hjk]),
        Ring.sum_choose_mul_kimDegStirlingSecond_eq_succ_mul_add lam hkn, Nat.factorial_succ]
      push_cast; ring
    · have hnk : n < k := Nat.lt_of_not_ge hkn
      have hzero :
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * Ring.kimDegStirlingSecond lam j k *
              degenerateDescFactorial lam 1 (n - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnk)]
      rw [hzero, Ring.kimDegStirlingSecond_eq_zero_of_lt lam hnk,
        Ring.kimDegStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_of_lt hnk)]
      simp

end KimDegStirlingSecondSeries

/-! ### Compositional inversion and formal EGF for degenerate Stirling numbers of the first kind -/

section KimDegStirlingFirstSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
degenerate Stirling numbers of the first kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def kimDegStirlingFirstSeries (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegStirlingFirst lam n k

/-- Unfolding identity for `PowerSeries.kimDegStirlingFirstSeries`. -/
theorem kimDegStirlingFirstSeries_def (lam : R) (k : ℕ) :
    kimDegStirlingFirstSeries lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegStirlingFirst lam n k := rfl

@[simp, grind =] theorem coeff_kimDegStirlingFirstSeries (lam : R) (k n : ℕ) :
    coeff n (kimDegStirlingFirstSeries lam k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegStirlingFirst lam n k :=
  coeff_mk _ _

@[simp] theorem constantCoeff_kimDegStirlingFirstSeries (lam : R) (k : ℕ) :
    constantCoeff (kimDegStirlingFirstSeries lam k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_kimDegStirlingFirstSeries]; cases k <;> simp

@[simp] theorem map_kimDegStirlingFirstSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    map f (kimDegStirlingFirstSeries lam k) = kimDegStirlingFirstSeries (f lam) k := by
  ext n; simp [RingHom.map_rat_algebraMap, RingHom.map_kimDegStirlingFirst]

private lemma degExp_self (lam : R) : degExp lam lam = 1 + C lam * X := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp
  · have hzero : degenerateDescFactorial lam lam (m + 2) = 0 := by
      induction m with
      | zero => rw [degenerateDescFactorial_two, sub_self, mul_zero]
      | succ m ih =>
        rw [show m + 1 + 2 = (m + 2) + 1 from rfl, degenerateDescFactorial_succ, ih, zero_mul]
    simp [hzero]

private lemma one_add_C_mul_X_mul_derivative_degExp (lam x : R) :
    (1 + C lam * X) * d⁄dX (degExp lam x) = C x * degExp lam x := by
  have hderiv : d⁄dX (degExp lam x) = C x * degExp lam (x - lam) := by
    have hshift : ∀ n : ℕ,
        degenerateDescFactorial lam x (n + 1) = x * degenerateDescFactorial lam (x - lam) n :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [degenerateDescFactorial_succ lam x (n + 1), ih,
            degenerateDescFactorial_succ lam (x - lam) n]; push_cast; ring
    ext n; rw [coeff_derivative, coeff_C_mul, coeff_degExp, coeff_degExp, hshift n,
      Algebra.smul_def, Algebra.smul_def]
    linear_combination
      x * degenerateDescFactorial lam (x - lam) n * inv_factorial_succ_mul (R := R) n
  rw [hderiv, show degExp lam x = (1 + C lam * X) * degExp lam (x - lam) by
    rw [← degExp_self lam, ← degExp_add, add_sub_cancel]]; ring

private lemma one_add_X_mul_derivative_kimDegLogOneAdd (lam : R) :
    (1 + X) * d⁄dX (kimDegLogOneAdd lam) = 1 + C lam * kimDegLogOneAdd lam := by
  ext n; cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative,
      coeff_kimDegLogOneAdd_succ, map_add, coeff_one, ite_eq_left rfl, coeff_C_mul,
      coeff_kimDegLogOneAdd_zero]; simp
  | succ m =>
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      coeff_kimDegLogOneAdd_succ, coeff_kimDegLogOneAdd_succ, map_add, coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), zero_add, coeff_C_mul, coeff_kimDegLogOneAdd_succ]
    have hpoch : (descPochhammer R (m + 1)).eval (lam - 1) +
        ((m : R) + 1) * (descPochhammer R m).eval (lam - 1) =
        lam * (descPochhammer R m).eval (lam - 1) := by rw [descPochhammer_succ_eval]; ring
    linear_combination (descPochhammer R (m + 1)).eval (lam - 1) *
        inv_factorial_succ_mul (R := R) (m + 1) +
      algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * hpoch

private lemma hasSubst_kimDegLogOneAdd (lam : R) : HasSubst (kimDegLogOneAdd lam) :=
  HasSubst.of_constantCoeff_zero (constantCoeff_kimDegLogOneAdd lam)

/-- Right compositional inverse identity
$(e_\lambda(X) - 1) \circ \log_\lambda(1 + X) = X$ in $R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_kimDegLogOneAdd_degExp_sub_one (lam : R) :
    PowerSeries.subst (PowerSeries.kimDegLogOneAdd lam) (PowerSeries.degExp lam 1 - 1) = X := by
  have : HasUniqueDiv R := .of_module_rat R
  let L : R⟦X⟧ := kimDegLogOneAdd lam
  let hL : HasSubst L := hasSubst_kimDegLogOneAdd lam
  let f : R⟦X⟧ := PowerSeries.subst L (degExp lam 1)
  have hf_deriv : d⁄dX f * (1 + X) = f := by
    have hmul_subst :
        PowerSeries.subst L (d⁄dX (degExp lam 1)) * (1 + C lam * L) = f := by
      have h := congrArg (PowerSeries.subst L) (one_add_C_mul_X_mul_derivative_degExp lam 1)
      rw [map_one, one_mul, ← coe_substAlgHom hL, map_mul, map_add, map_one, map_mul,
        coe_substAlgHom, subst_C, subst_X hL] at h
      exact (mul_comm _ _).trans h
    dsimp only [f]
    rw [derivative_subst hL, mul_assoc, mul_comm (d⁄dX L) (1 + X),
      one_add_X_mul_derivative_kimDegLogOneAdd]
    exact hmul_subst
  have hf0 : constantCoeff f = 1 := by
    have h0 : MvPowerSeries.constantCoeff L = 0 := by
      rw [← constantCoeff_eq]; exact constantCoeff_kimDegLogOneAdd lam
    dsimp only [f]
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_degExp,
      map_one]
  have hf_eq : f = 1 + X := by
    have h := eq_of_derivative_mul_one_add_X_eq_self hf_deriv
    rwa [hf0, one_smul] at h
  rw [← coe_substAlgHom hL, map_sub, map_one, coe_substAlgHom]
  change f - 1 = X; rw [hf_eq, add_sub_cancel_left]

/-- Left compositional inverse identity
$\log_\lambda(1 + (e_\lambda(X) - 1)) = X$ in $R\llbracket X \rrbracket$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem subst_degExp_sub_one_kimDegLogOneAdd (lam : R) :
    PowerSeries.subst (PowerSeries.degExp lam 1 - 1) (PowerSeries.kimDegLogOneAdd lam) = X :=
  subst_eq_X_of_subst_eq_X (P := degExp lam 1 - 1) (by simp) (by simp)
    (hasSubst_kimDegLogOneAdd lam) (subst_kimDegLogOneAdd_degExp_sub_one lam)

/-- Formal exponential generating identity
$(\log_\lambda(1 + X))^k = k! \sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{X^n}{n!}$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem kimDegLogOneAdd_pow_eq_factorial_smul (lam : R) (k : ℕ) :
    (PowerSeries.kimDegLogOneAdd lam) ^ k =
      (k.factorial : R) • PowerSeries.kimDegStirlingFirstSeries lam k := by
  let E : R⟦X⟧ := degExp lam 1 - 1
  let L : R⟦X⟧ := kimDegLogOneAdd lam
  have hE0 : constantCoeff E = 0 := by simp [E]
  have hE : HasSubst E := HasSubst.of_constantCoeff_zero hE0
  have hL : HasSubst L := hasSubst_kimDegLogOneAdd lam
  set F : R⟦X⟧ := L ^ k
  set G : R⟦X⟧ := (k.factorial : R) • kimDegStirlingFirstSeries lam k
  have hFE : PowerSeries.subst E F = X ^ k := by
    dsimp only [F]
    rw [← coe_substAlgHom hE, map_pow, coe_substAlgHom, subst_degExp_sub_one_kimDegLogOneAdd]
  have hGE : PowerSeries.subst E G = X ^ k := by
    ext n
    rw [coeff_subst_eq_sum_range hE0, coeff_X_pow]
    have hsum :
        ∑ d ∈ Finset.range (n + 1), coeff d G * coeff n (E ^ d) =
          (k.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            ∑ d ∈ Finset.range (n + 1),
              Ring.kimDegStirlingSecond lam n d * Ring.kimDegStirlingFirst lam d k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [G, E]
      rw [degExp_one_sub_one_pow_eq_factorial_smul, coeff_smul, coeff_smul,
        coeff_kimDegStirlingFirstSeries, coeff_kimDegStirlingSecondSeries, smul_eq_mul,
        smul_eq_mul]
      have hd_cancel : algebraMap ℚ R ((d.factorial : ℚ)⁻¹) * (d.factorial : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), map_one]
      linear_combination (k.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        Ring.kimDegStirlingFirst lam d k * Ring.kimDegStirlingSecond lam n d * hd_cancel
    rw [hsum, Ring.sum_kimDegStirlingSecond_mul_kimDegStirlingFirst]
    split_ifs with hnk
    · subst hnk
      rw [mul_one, ← map_natCast (algebraMap ℚ R), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
    · rw [mul_zero]
  have hcomp : ∀ P : R⟦X⟧, PowerSeries.subst L (PowerSeries.subst E P) = P := fun P ↦ by
    rw [PowerSeries.subst_comp_subst_apply hE hL, subst_kimDegLogOneAdd_degExp_sub_one,
      PowerSeries.X_subst]
  rw [← hcomp F, ← hcomp G, hFE, hGE]

/-- Coefficient formula
$[X^n]\!\left(e_\lambda(X) (\log_\lambda(1 + X))^p\right) = \frac{p!}{n!} \sum_{k=p}^{n}
\binom{n}{k} S_{1, \lambda}(k, p) (1)_{n - k, \lambda}$ over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem coeff_degExp_one_mul_kimDegLogOneAdd_pow (lam : R) (p n : ℕ) :
    coeff n (degExp lam 1 * (kimDegLogOneAdd lam) ^ p) =
      (p.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ k ∈ Finset.Icc p n,
          (n.choose k : R) * Ring.kimDegStirlingFirst lam k p *
            degenerateDescFactorial lam 1 (n - k) := by
  rw [kimDegLogOneAdd_pow_eq_factorial_smul, mul_smul_comm, coeff_smul, smul_eq_mul,
    kimDegStirlingFirstSeries_def, coeff_degExp_mul_mk_inv_factorial, mul_assoc]
  congr 2
  exact (sum_Icc_eq_sum_range_of_lt_zero _ p n
    (fun k hkp ↦ by simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hkp])).symm

end KimDegStirlingFirstSeries

/-! ### Formal EGFs for degenerate $r$-Stirling numbers and degenerate Bell polynomials -/

section KimDegRStirlingAndBellSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n + r, k + r) \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the degenerate $r$-Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra
$R$. -/
def kimDegRStirlingSecondSeries (lam : R) (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegRStirlingSecond lam r (n + r) (k + r)

/-- Unfolding identity for `PowerSeries.kimDegRStirlingSecondSeries`. -/
theorem kimDegRStirlingSecondSeries_def (lam : R) (r k : ℕ) :
    kimDegRStirlingSecondSeries lam r k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          Ring.kimDegRStirlingSecond lam r (n + r) (k + r) := rfl

@[simp, grind =] theorem coeff_kimDegRStirlingSecondSeries (lam : R) (r k n : ℕ) :
    coeff n (kimDegRStirlingSecondSeries lam r k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        Ring.kimDegRStirlingSecond lam r (n + r) (k + r) := coeff_mk _ _

@[simp] theorem constantCoeff_kimDegRStirlingSecondSeries (lam : R) (r k : ℕ) :
    constantCoeff (kimDegRStirlingSecondSeries lam r k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_kimDegRStirlingSecondSeries, zero_add]
  cases k <;> simp

@[simp] theorem map_kimDegRStirlingSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r k : ℕ) :
    map f (kimDegRStirlingSecondSeries lam r k) = kimDegRStirlingSecondSeries (f lam) r k := by
  ext n; simp [RingHom.map_rat_algebraMap, RingHom.map_kimDegRStirlingSecond]

/-- Formal exponential generating identity
$e_\lambda^r(X) (e_\lambda(X) - 1)^k = k! \sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n + r, k + r)
\frac{X^n}{n!}$ in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_mul_degExp_one_sub_one_pow (lam : R) (r k : ℕ) :
    PowerSeries.degExp lam (r : R) * (PowerSeries.degExp lam 1 - 1) ^ k =
      (k.factorial : R) • PowerSeries.kimDegRStirlingSecondSeries lam r k := by
  rw [degExp_one_sub_one_pow_eq_factorial_smul, mul_smul_comm]
  congr 1; ext n
  rw [kimDegStirlingSecondSeries_def, coeff_degExp_mul_mk_inv_factorial,
    coeff_kimDegRStirlingSecondSeries]
  congr 1
  by_cases hkn : k ≤ n
  · rw [Ring.kimDegRStirlingSecond_eq_sum_choose_mul_degenerateDescFactorial lam r hkn,
      sum_Icc_eq_sum_range_of_lt_zero _ k n
        (fun l hlk ↦ by simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam hlk])]
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [Ring.kimDegRStirlingSecond_eq_zero_of_lt lam r (by omega : n + r < k + r)]
    exact Finset.sum_eq_zero fun l hl ↦ by
      simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hnk)]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \phi_{n, \lambda}(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
degenerate Bell polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def kimDegBellSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegBellPoly lam x n

/-- Unfolding identity for `PowerSeries.kimDegBellSeries`. -/
theorem kimDegBellSeries_def (lam x : R) :
    kimDegBellSeries lam x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegBellPoly lam x n := rfl

@[simp, grind =] theorem coeff_kimDegBellSeries (lam x : R) (n : ℕ) :
    coeff n (kimDegBellSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Ring.kimDegBellPoly lam x n := coeff_mk _ _

@[simp] theorem constantCoeff_kimDegBellSeries (lam x : R) :
    constantCoeff (kimDegBellSeries lam x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_kimDegBellSeries]; simp

@[simp] theorem map_kimDegBellSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) :
    map f (kimDegBellSeries lam x) = kimDegBellSeries (f lam) (f x) := by
  ext n; simp [RingHom.map_rat_algebraMap, RingHom.map_kimDegBellPoly]

/-- Formal exponential generating identity
$\exp\!\left(x (e_\lambda(X) - 1)\right) = \sum_{n=0}^{\infty} \phi_{n, \lambda}(x) \frac{X^n}{n!}$
in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_C_mul_degExp_sub_one_exp (lam x : R) :
    PowerSeries.subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) (PowerSeries.exp R) =
      PowerSeries.kimDegBellSeries lam x := by
  have hb0 : constantCoeff (C x * (degExp lam 1 - 1)) = 0 := by simp
  ext n
  rw [coeff_subst_eq_sum_range hb0, coeff_kimDegBellSeries, Ring.kimDegBellPoly_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← map_pow, coeff_C_mul, degExp_one_sub_one_pow_eq_factorial_smul, coeff_smul,
    coeff_kimDegStirlingSecondSeries, coeff_exp, smul_eq_mul, one_div]
  have hk_cancel : algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  linear_combination x ^ k * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
    Ring.kimDegStirlingSecond lam n k * hk_cancel

end KimDegRStirlingAndBellSeries

end PowerSeries

/-! ### Convergent real exponential generating series -/

section RealSeries

private lemma taylorSeries_deriv_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    TauCeti.taylorSeries (deriv f) 0 = d⁄dX (TauCeti.taylorSeries f 0) := by
  ext n
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast; field_simp [hn0]

private lemma eq_zero_of_derivative_eq_mul_complex {D U : ℂ⟦X⟧}
    (hd : d⁄dX D = D * U) (hc : PowerSeries.constantCoeff D = 0) : D = 0 := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n D = 0 := fun n ↦ by
    refine Nat.strongRecOn n fun n ih ↦ ?_
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
    | succ m =>
      have hstep := congrArg (PowerSeries.coeff m) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.sum_eq_zero fun p hp ↦ by
        have := Finset.mem_antidiagonal.mp hp; rw [ih p.1 (by omega), zero_mul]] at hstep
      exact (mul_eq_zero.mp hstep).resolve_right (by norm_cast)
  ext n; simp [hcoeff n]

private lemma taylorSeries_cexp_comp_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    TauCeti.taylorSeries (fun w ↦ Complex.exp (g w)) 0 =
      PowerSeries.subst (TauCeti.taylorSeries g 0) (PowerSeries.exp ℂ) := by
  let F : ℂ → ℂ := fun w ↦ Complex.exp (g w)
  have hF : AnalyticAt ℂ F 0 := analyticAt_cexp.comp hg
  let G : ℂ⟦X⟧ := TauCeti.taylorSeries g 0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hg.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]; simp [hg0]
  have hdF_ev : deriv F =ᶠ[𝓝 0] F * deriv g := by
    filter_upwards [hg.eventually_analyticAt] with w hw
    exact (hw.differentiableAt.hasDerivAt.cexp).deriv
  have hd1 : d⁄dX (TauCeti.taylorSeries F 0) = TauCeti.taylorSeries F 0 * d⁄dX G := by
    rw [← taylorSeries_deriv_zero hF, TauCeti.taylorSeries_congr hdF_ev,
      TauCeti.taylorSeries_mul hF hg.deriv, taylorSeries_deriv_zero hg]
  have hd2 : d⁄dX (PowerSeries.subst G (PowerSeries.exp ℂ)) =
      PowerSeries.subst G (PowerSeries.exp ℂ) * d⁄dX G := by
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG0),
      PowerSeries.derivative_exp]
  have hdiff_deriv : d⁄dX (TauCeti.taylorSeries F 0 - PowerSeries.subst G (PowerSeries.exp ℂ)) =
      (TauCeti.taylorSeries F 0 - PowerSeries.subst G (PowerSeries.exp ℂ)) * d⁄dX G := by
    rw [map_sub, hd1, hd2, sub_mul]
  have hdiff_const : PowerSeries.constantCoeff
      (TauCeti.taylorSeries F 0 - PowerSeries.subst G (PowerSeries.exp ℂ)) = 0 := by
    have hF0 : PowerSeries.constantCoeff (TauCeti.taylorSeries F 0) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hF.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
      simp [F, hg0]
    have hm0 : MvPowerSeries.constantCoeff G = 0 := by rwa [← PowerSeries.constantCoeff_eq]
    rw [map_sub, hF0, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hm0, PowerSeries.constantCoeff_exp,
      map_one, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_derivative_eq_mul_complex hdiff_deriv hdiff_const)

private lemma hasSum_div_factorial_of_analytic {f : ℂ → ℂ} {a : ℕ → ℝ} {t R S : ℝ} (k : ℕ)
    (htR : |t| < R) (han : ∀ {w : ℂ}, w ∈ Metric.ball 0 R → AnalyticAt ℂ f w)
    (hts : TauCeti.taylorSeries f 0 =
      (k.factorial : ℂ) • PowerSeries.map Complex.ofRealHom
        (PowerSeries.mk fun n ↦ algebraMap ℚ ℝ ((n.factorial : ℚ)⁻¹) * a n))
    (hval : f (t : ℂ) = Complex.ofReal S) :
    HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (S / (k.factorial : ℝ)) := by
  have ha : AnalyticAt ℂ f 0 := han (Metric.mem_ball_self ((abs_nonneg t).trans_lt htR))
  have hd : DifferentiableOn ℂ f (Metric.ball 0 R) := fun w hw ↦
    (han hw).differentiableAt.differentiableWithinAt
  have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using htR
  have hC' : HasSum (fun n : ℕ ↦
      Complex.ofReal ((k.factorial : ℝ) * (a n * (t ^ n / (n.factorial : ℝ)))))
      (Complex.ofReal S) := by
    rw [← hval]
    refine (Complex.hasSum_taylorSeries_on_ball hd hz).congr_fun fun n ↦ ?_
    have hcoeff : PowerSeries.coeff n (TauCeti.taylorSeries f 0) =
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
      rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    have hrhs : (n.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ n • iteratedDeriv n f 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries f 0) * (t : ℂ) ^ n := by
      rw [sub_zero, smul_eq_mul, smul_eq_mul, hcoeff]; ring
    rw [hrhs, hts, PowerSeries.coeff_smul, PowerSeries.coeff_map, PowerSeries.coeff_mk, smul_eq_mul,
      map_mul, RingHom.map_rat_algebraMap, eq_ratCast]
    simp only [Complex.ofRealHom_eq_coe]; push_cast; ring
  have hreal : HasSum (fun n : ℕ ↦ (k.factorial : ℝ) * (a n * (t ^ n / (n.factorial : ℝ)))) S := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hC'
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (hreal.div_const (k.factorial : ℝ)).congr_fun fun n ↦ by field_simp [hk0]

private noncomputable def cDegExp (lam x : ℝ) (w : ℂ) : ℂ :=
  if lam = 0 then Complex.exp ((x : ℂ) * w) else (1 + (lam : ℂ) * w) ^ ((x / lam : ℝ) : ℂ)

private lemma analyticAt_cDegExp {lam x R : ℝ} (hR : |lam| * R ≤ 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) R) :
    AnalyticAt ℂ (cDegExp lam x) w := by
  unfold cDegExp
  split_ifs with hlam
  · exact ((analyticAt_const (v := (x : ℂ))).mul analyticAt_id).cexp
  · have hnorm : ‖(lam : ℂ) * w‖ < 1 := by
      have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_left hwR (abs_pos.mpr hlam)).trans_le hR
    exact ((analyticAt_const.add ((analyticAt_const (v := (lam : ℂ))).mul analyticAt_id)).cpow
      analyticAt_const (Complex.mem_slitPlane_of_norm_lt_one hnorm))

private lemma smeval_descPochhammer_real (y : ℝ) :
    ∀ n : ℕ, (descPochhammer ℤ n).smeval y = (descPochhammer ℝ n).eval y
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, smeval_descPochhammer_real y m, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]; simp

private lemma taylorSeries_cDegExp_zero (lam x : ℝ) :
    TauCeti.taylorSeries (cDegExp lam x) 0 = PowerSeries.degExp (lam : ℂ) (x : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : cDegExp 0 x = fun w : ℂ ↦ Complex.exp ((x : ℂ) * w) := by ext w; simp [cDegExp]
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ (x : ℂ) * w) 0 := analyticAt_const.mul analyticAt_id
    have hg_ts : TauCeti.taylorSeries (fun w : ℂ ↦ (x : ℂ) * w) 0 =
        PowerSeries.C (x : ℂ) * PowerSeries.X := by
      have hm : (fun w : ℂ ↦ (x : ℂ) * w) = (fun _ ↦ (x : ℂ)) * (fun w ↦ w - 0) := by ext w; simp
      rw [hm, TauCeti.taylorSeries_mul analyticAt_const (by fun_prop), TauCeti.taylorSeries_const,
        TauCeti.taylorSeries_sub_const]
    rw [heq, taylorSeries_cexp_comp_zero hg (by simp), hg_ts, Complex.ofReal_zero,
      PowerSeries.degExp_zero_left, PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  · let u : ℂ →L[ℂ] ℂ := (lam : ℂ) • ContinuousLinearMap.id ℂ ℂ
    have hfp : HasFPowerSeriesAt (cDegExp lam x)
        ((_root_.binomialSeries ℂ ((x / lam : ℝ) : ℂ)).compContinuousLinearMap u) 0 := by
      have hbase := Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := ((x / lam : ℝ) : ℂ))
      rw [← map_zero u] at hbase
      exact hbase.compContinuousLinearMap.congr
        (Filter.Eventually.of_forall fun w ↦ by simp [cDegExp, hlam, u])
    rw [show PowerSeries.degExp (lam : ℂ) (x : ℂ) =
      PowerSeries.map Complex.ofRealHom (PowerSeries.degExp lam x) from
        (PowerSeries.map_degExp Complex.ofRealHom lam x).symm]; ext n
    rw [hfp.coeff_taylorSeries, PowerSeries.coeff_map, PowerSeries.coeff_degExp]
    change ((_root_.binomialSeries ℂ ((x / lam : ℝ) : ℂ)).compContinuousLinearMap u n)
      (fun _ ↦ 1) = Complex.ofReal _
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply, _root_.binomialSeries_apply,
      show (⇑u ∘ fun _ : Fin n ↦ (1 : ℂ)) = fun _ ↦ (lam : ℂ) by ext; simp [u],
      List.ofFn_const, List.prod_replicate, smul_eq_mul, ← Complex.ofReal_choose]
    have hch : (n.factorial : ℝ) * Ring.choose (x / lam) n =
        (descPochhammer ℝ n).eval (x / lam) := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
        smeval_descPochhammer_real]
    have hscale : lam ^ n * (descPochhammer ℝ n).eval (x / lam) =
        degenerateDescFactorial lam x n := by
      rw [← degenerateDescFactorial_one_left, pow_mul_degenerateDescFactorial, mul_one,
        mul_div_cancel₀ x hlam]
    have hreal : Ring.choose (x / lam) n * lam ^ n =
        (n.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x n := by
      rw [Algebra.smul_def, eq_ratCast, ← hscale, ← hch]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    simpa using congrArg Complex.ofReal hreal

private lemma cDegExp_ofReal {lam x t : ℝ} (ht : |lam * t| < 1) :
    cDegExp lam x (t : ℂ) = (Real.degenerateExp lam x t : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [cDegExp, Real.degenerateExp_zero_left, Complex.ofReal_exp]
  · rw [cDegExp, ite_eq_right hlam, Real.degenerateExp_of_ne_zero hlam, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_cpow (by linarith [(abs_lt.mp ht).1])]

private lemma exists_ball_of_abs_mul_lt_one {lam t : ℝ} (ht : |lam * t| < 1) :
    ∃ R : ℝ, |t| < R ∧ |lam| * R ≤ 1 := by
  refine ⟨|t| + (1 - |lam * t|) / (|lam| + 1),
    by linarith [div_pos (sub_pos.mpr ht) (by positivity : (0 : ℝ) < |lam| + 1)], ?_⟩
  have hden : (0 : ℝ) < |lam| + 1 := by positivity
  rw [mul_add, abs_mul] at *
  have h1 : |lam| * ((1 - |lam| * |t|) / (|lam| + 1)) ≤ 1 - |lam| * |t| := by
    rw [← mul_div_assoc, div_le_iff₀ hden]; nlinarith [abs_nonneg lam, abs_nonneg t]
  linarith

private noncomputable def cKimDegLogOneAdd (lam : ℝ) (w : ℂ) : ℂ :=
  if lam = 0 then Complex.log (1 + w) else ((1 + w) ^ (lam : ℂ) - 1) / (lam : ℂ)

private lemma analyticAt_cKimDegLogOneAdd (lam : ℝ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (cKimDegLogOneAdd lam) w := by
  have hw_slit : 1 + w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have ha1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 + z) w := analyticAt_const.add analyticAt_id
  unfold cKimDegLogOneAdd; split_ifs with hlam
  · exact ha1.clog hw_slit
  · exact ((ha1.cpow analyticAt_const hw_slit).sub analyticAt_const).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr hlam)

private lemma taylorSeries_cKimDegLogOneAdd_zero (lam : ℝ) :
    TauCeti.taylorSeries (cKimDegLogOneAdd lam) 0 = PowerSeries.kimDegLogOneAdd (lam : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [show cKimDegLogOneAdd 0 = fun w : ℂ ↦ Complex.log (1 + w) by ext w; simp [cKimDegLogOneAdd],
      Complex.ofReal_zero, PowerSeries.kimDegLogOneAdd_zero]; ext (_ | m) <;>
      rw [hasFPowerSeriesAt_clog_one_add.coeff_taylorSeries,
        FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_log] <;>
      simp [eq_ratCast, pow_add]
  · have haL : AnalyticAt ℂ (cKimDegLogOneAdd lam) 0 :=
      analyticAt_cKimDegLogOneAdd lam (Metric.mem_ball_self zero_lt_one)
    have hmul_fn : (fun _ : ℂ ↦ (lam : ℂ)) * cKimDegLogOneAdd lam =
        (fun w : ℂ ↦ (1 + w) ^ (lam : ℂ)) + fun _ ↦ (-1 : ℂ) := by
      ext w; simp [cKimDegLogOneAdd, hlam, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlam),
        sub_eq_add_neg]
    have ha_bin : AnalyticAt ℂ (fun w : ℂ ↦ (1 + w) ^ (lam : ℂ)) 0 :=
      Complex.one_add_cpow_hasFPowerSeriesAt_zero.analyticAt
    have hts_bin : TauCeti.taylorSeries (fun w : ℂ ↦ (1 + w) ^ (lam : ℂ)) 0 =
        PowerSeries.binomialSeries ℂ (lam : ℂ) := by
      ext n; rw [Complex.one_add_cpow_hasFPowerSeriesAt_zero.coeff_taylorSeries]
      simp [_root_.binomialSeries]
    have hts_eq : PowerSeries.C (lam : ℂ) * TauCeti.taylorSeries (cKimDegLogOneAdd lam) 0 =
        PowerSeries.C (lam : ℂ) * PowerSeries.kimDegLogOneAdd (lam : ℂ) := by
      calc
        PowerSeries.C (lam : ℂ) * TauCeti.taylorSeries (cKimDegLogOneAdd lam) 0
            = TauCeti.taylorSeries ((fun _ : ℂ ↦ (lam : ℂ)) * cKimDegLogOneAdd lam) 0 := by
              rw [TauCeti.taylorSeries_mul analyticAt_const haL, TauCeti.taylorSeries_const]
        _ = PowerSeries.binomialSeries ℂ (lam : ℂ) - 1 := by
              rw [hmul_fn, TauCeti.taylorSeries_add ha_bin analyticAt_const, hts_bin,
                TauCeti.taylorSeries_const, map_neg, map_one, ← sub_eq_add_neg]
        _ = PowerSeries.C (lam : ℂ) * PowerSeries.kimDegLogOneAdd (lam : ℂ) :=
              (PowerSeries.C_mul_kimDegLogOneAdd_eq_binomialSeries_sub_one (lam : ℂ)).symm
    ext n; have hn := congrArg (PowerSeries.coeff n) hts_eq
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hlam) hn

private lemma cKimDegLogOneAdd_ofReal {lam t : ℝ} (ht : |t| < 1) :
    cKimDegLogOneAdd lam (t : ℂ) = (Real.kimDegLog lam (1 + t) : ℂ) := by
  have hpos : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht).1]
  by_cases hlam : lam = 0
  · subst hlam; simp [cKimDegLogOneAdd, Real.kimDegLog_zero_left, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.ofReal_log hpos]
  · rw [cKimDegLogOneAdd, ite_eq_right hlam, Real.kimDegLog_of_ne_zero hlam, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_cpow hpos]; push_cast; rfl

namespace Real

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{t^n}{n!} = \frac{1}{k!} \left(\frac{t}{1 - t}\right)^k$ for
unsigned Lah numbers on $|t| < 1$. -/
theorem hasSum_lahNumber_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.lahNumber n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((t / (1 - t)) ^ k / (k.factorial : ℝ)) := by
  let g : ℂ → ℂ := fun w ↦ w * (1 / (1 - w))
  have hg_an : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → AnalyticAt ℂ g w := fun {w} hw ↦ by
    have hne : 1 - w ≠ 0 := fun h0 ↦ by
      have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
      have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      simp [hw1] at hlt
    exact analyticAt_id.mul (analyticAt_const.div (analyticAt_const.sub analyticAt_id) hne)
  have hg_ts : TauCeti.taylorSeries g 0 =
      PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
    have hinv_ts : TauCeti.taylorSeries (fun w : ℂ ↦ 1 / (1 - w)) 0 = PowerSeries.mk 1 := by
      ext n
      rw [Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero.hasFPowerSeriesAt.coeff_taylorSeries,
        FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk, Pi.one_apply]
    have hg_eq : g = (fun w : ℂ ↦ w - 0) * fun w ↦ 1 / (1 - w) := by ext w; simp [g]
    have ha_sub : AnalyticAt ℂ (fun w : ℂ ↦ w - 0) 0 := by fun_prop
    rw [hg_eq, TauCeti.taylorSeries_mul ha_sub
        Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero.hasFPowerSeriesAt.analyticAt,
      TauCeti.taylorSeries_sub_const, hinv_ts, PowerSeries.invOfUnit_one_sub_X_eq_mk_one]
  refine hasSum_div_factorial_of_analytic k ht (fun {w} hw ↦ (hg_an hw).pow k) ?_ ?_
  · rw [TauCeti.taylorSeries_pow (hg_an (Metric.mem_ball_self zero_lt_one)) k, hg_ts,
      PowerSeries.X_mul_invOfUnit_one_sub_X_pow, ← PowerSeries.map_lahSeries Complex.ofRealHom]
    congr 2; ext n; simp [div_eq_inv_mul]
  · simp [g, div_eq_mul_inv]

private lemma taylorSeries_cDegExp_sub_one_zero {lam R : ℝ} (hR0 : 0 < R) (hlamR : |lam| * R ≤ 1) :
    TauCeti.taylorSeries (cDegExp lam 1 + fun _ ↦ (-1 : ℂ)) 0 =
      PowerSeries.degExp (lam : ℂ) 1 - 1 := by
  rw [TauCeti.taylorSeries_add (analyticAt_cDegExp hlamR (Metric.mem_ball_self hR0))
    analyticAt_const, taylorSeries_cDegExp_zero, TauCeti.taylorSeries_const]
  simp [sub_eq_add_neg]

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n + r, k + r) \frac{t^n}{n!} =
e_\lambda^r(t) \frac{(e_\lambda(t) - 1)^k}{k!}$ for degenerate $r$-Stirling numbers of the second
kind on $|\lambda t| < 1$. -/
theorem hasSum_kimDegRStirlingSecond_div_factorial {lam t : ℝ} (r k : ℕ) (ht : |lam * t| < 1) :
    HasSum
      (fun n : ℕ ↦
        Ring.kimDegRStirlingSecond lam r (n + r) (k + r) * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam (r : ℝ) t *
        ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ))) := by
  obtain ⟨R, htR, hlamR⟩ := exists_ball_of_abs_mul_lt_one ht
  have hR0 : 0 < R := (abs_nonneg t).trans_lt htR
  let g : ℂ → ℂ := cDegExp lam 1 + fun _ ↦ (-1 : ℂ)
  have hg_an : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) R → AnalyticAt ℂ g w := fun {w} hw ↦
    (analyticAt_cDegExp hlamR hw).add analyticAt_const
  rw [← mul_div_assoc]
  refine hasSum_div_factorial_of_analytic (f := cDegExp lam (r : ℝ) * g ^ k) k htR
    (fun {w} hw ↦ (analyticAt_cDegExp hlamR hw).mul ((hg_an hw).pow k)) ?_ ?_
  · rw [TauCeti.taylorSeries_mul (analyticAt_cDegExp hlamR (Metric.mem_ball_self hR0))
      ((hg_an (Metric.mem_ball_self hR0)).pow k),
      taylorSeries_cDegExp_zero, TauCeti.taylorSeries_pow (hg_an (Metric.mem_ball_self hR0)) k,
      taylorSeries_cDegExp_sub_one_zero hR0 hlamR, Complex.ofReal_natCast,
      PowerSeries.degExp_mul_degExp_one_sub_one_pow, ← PowerSeries.kimDegRStirlingSecondSeries_def,
      PowerSeries.map_kimDegRStirlingSecondSeries]; rfl
  · simp [g, cDegExp_ofReal ht, sub_eq_add_neg]

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{t^n}{n!} = \frac{(e_\lambda(t) - 1)^k}{k!}$ for
degenerate Stirling numbers of the second kind on $|\lambda t| < 1$. -/
theorem hasSum_kimDegStirlingSecond_div_factorial {lam t : ℝ} (k : ℕ) (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.kimDegStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  simpa using hasSum_kimDegRStirlingSecond_div_factorial 0 k ht

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{t^n}{n!} = \frac{(\log_\lambda(1 + t))^k}{k!}$ for
degenerate Stirling numbers of the first kind on $|t| < 1$. -/
theorem hasSum_kimDegStirlingFirst_div_factorial {lam t : ℝ} (k : ℕ) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.kimDegStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.kimDegLog lam (1 + t)) ^ k / (k.factorial : ℝ)) := by
  refine hasSum_div_factorial_of_analytic (f := (cKimDegLogOneAdd lam) ^ k) k ht
    (fun {w} hw ↦ (analyticAt_cKimDegLogOneAdd lam hw).pow k) ?_ ?_
  · rw [TauCeti.taylorSeries_pow
      (analyticAt_cKimDegLogOneAdd lam (Metric.mem_ball_self zero_lt_one)) k,
      taylorSeries_cKimDegLogOneAdd_zero, PowerSeries.kimDegLogOneAdd_pow_eq_factorial_smul,
      ← PowerSeries.kimDegStirlingFirstSeries_def, PowerSeries.map_kimDegStirlingFirstSeries]; rfl
  · simp [cKimDegLogOneAdd_ofReal ht]

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \phi_{n, \lambda}(x) \frac{t^n}{n!} = \exp\!\left(x (e_\lambda(t) - 1)\right)$
for degenerate Bell polynomials on $|\lambda t| < 1$. -/
theorem hasSum_kimDegBellPoly_div_factorial {lam x t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.kimDegBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.degenerateExp lam 1 t - 1))) := by
  obtain ⟨R, htR, hlamR⟩ := exists_ball_of_abs_mul_lt_one ht
  have hR0 : 0 < R := (abs_nonneg t).trans_lt htR
  let g : ℂ → ℂ := (fun _ ↦ (x : ℂ)) * (cDegExp lam 1 + fun _ ↦ (-1 : ℂ))
  have hg_an : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) R → AnalyticAt ℂ g w := fun {w} hw ↦
    analyticAt_const.mul ((analyticAt_cDegExp hlamR hw).add analyticAt_const)
  have hg0 : g 0 = 0 := by
    have h0 : cDegExp lam 1 0 = 1 := by by_cases hlam : lam = 0 <;> simp [cDegExp, hlam]
    simp [g, h0]
  rw [← div_one (Real.exp _), ← Nat.cast_one, ← Nat.factorial_zero]
  refine hasSum_div_factorial_of_analytic (f := fun w ↦ Complex.exp (g w)) 0 htR
    (fun {w} hw ↦ analyticAt_cexp.comp (hg_an hw)) ?_ ?_
  · rw [taylorSeries_cexp_comp_zero (hg_an (Metric.mem_ball_self hR0)) hg0,
      TauCeti.taylorSeries_mul analyticAt_const
        ((analyticAt_cDegExp hlamR (Metric.mem_ball_self hR0)).add analyticAt_const),
      TauCeti.taylorSeries_const, taylorSeries_cDegExp_sub_one_zero hR0 hlamR,
      PowerSeries.subst_C_mul_degExp_sub_one_exp, ← PowerSeries.kimDegBellSeries_def,
      PowerSeries.map_kimDegBellSeries, Nat.factorial_zero, Nat.cast_one, one_smul]; rfl
  · simp [g, cDegExp_ofReal ht, Complex.ofReal_exp, sub_eq_add_neg]

end Real

end RealSeries

end Papers.arxiv_2201_07431
