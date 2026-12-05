module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some results on
   degenerate Fubini and degenerate Bell polynomials", arXiv:2203.00217 (v1),
   https://arxiv.org/abs/2203.00217. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Preliminaries on Degenerate Stirling Numbers, Degenerate Logarithms, and Degenerate Polylogarithms

This module formalizes the Section 1 preliminary identities and the Section 2 degenerate
polylogarithm Cauchy-product identity of Taekyun Kim and Dae San Kim, *Some results on degenerate
Fubini and degenerate Bell polynomials* (`arXiv:2203.00217v1`), under standard Lean axioms,
building on `PaperLib.Combinatorics.Enumerative.FubiniPolynomial`. Here $S_{1, \lambda}(n, k)$
denotes the inverse change-of-basis coefficients of $S_{2, \lambda}(n, k)$ via
$(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$, and $\log_\lambda(u) =
\frac{u^\lambda - 1}{\lambda}$ ($\lambda \neq 0$, extended by $\log u$ at $\lambda = 0$ on $u > 0$)
is the compositional inverse of $e_\lambda(t) = (1 + \lambda t)^{1 / \lambda}$.

## Main declarations

In `namespace Papers.arxiv_2203_00217`:
- `ordinaryBellPoly`, `ordinaryBell`, `exp_C_mul_exp_sub_one`, `hasSum_ordinaryBellPoly`,
  `tendsto_degenerateBellPoly_zero`: ordinary Bell polynomials $\phi_n(x)$, EGFs, $\lambda \to 0$.
- `kimDegenerateStirlingFirst`, `descPochhammer_eq_sum_kimDegenerateStirlingFirst`,
  `sum_kimDegenerateStirlingFirst_mul_degenerateStirlingSecond`,
  `sum_degenerateStirlingSecond_mul_kimDegenerateStirlingFirst`,
  `tendsto_kimDegenerateStirlingFirst_zero`: Kim--Kim $S_{1, \lambda}$, inversion, $\lambda \to 0$.
- `degenerateLog`, `degenerateLog_degenerateExp`, `degenerateExp_degenerateLog`,
  `hasSum_degenerateLog_one_add`, `formalDegenerateLog_pow_eq_kimDegenerateStirlingFirst`,
  `hasSum_kimDegenerateStirlingFirst_div_factorial`: inverse $\log_\lambda$, Taylor series, EGFs.
- `degeneratePolylog`, `hasSum_degeneratePolylog`, `degeneratePolylog_one`,
  `tendsto_degeneratePolylog_zero`, `hasSum_inv_one_sub_mul_degeneratePolylog`: degenerate
  polylogarithm $\mathrm{Li}_{k, \lambda}(t)$, $k = 1$ case, $\lambda \to 0$, Cauchy product.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.00217v1`):
- Section 1, Eqs. (1)--(3), (6), (10)--(13) (lines 83--100, 114--117, 133--148): provided by
  `degenerateDescFactorial`, `PowerSeries.degExp`, `Real.degenerateExp`, `degenerateBellPoly`,
  `degenerateStirlingSecond`, and `degenerateFubiniPoly` from `PaperLib`.
- Section 1, line 99 and Eq. (4) (lines 98--104): `ordinaryBellPoly`, `ordinaryBellPoly_def`,
  `ordinaryBell`, `ordinaryBell_def`, `eval_ordinaryBell`, `coeff_ordinaryBell`,
  `ordinaryBellPoly_zero`, `ordinaryBellPoly_one`, `degenerateBellPoly_zero_param`,
  `map_ordinaryBellPoly`, `exp_C_mul_exp_sub_one`, `hasSum_ordinaryBellPoly`,
  `tsum_ordinaryBellPoly`, `tendsto_degenerateBellPoly_zero`.
- Section 1, Eq. (5) and lines 105--115: `kimDegenerateStirlingFirst`,
  `kimDegenerateStirlingFirst_def`, `kimDegenerateStirlingFirst_eq_zero_of_lt`,
  `kimDegenerateStirlingFirst_zero_succ`, `kimDegenerateStirlingFirst_succ_zero`,
  `kimDegenerateStirlingFirst_self`, `kimDegenerateStirlingFirst_zero_zero`,
  `kimDegenerateStirlingFirst_zero_left`, `kimDegenerateStirlingFirst_one_left`,
  `map_kimDegenerateStirlingFirst`, `descPochhammer_eq_sum_kimDegenerateStirlingFirst`,
  `descFactorial_eq_sum_kimDegenerateStirlingFirst`,
  `sum_kimDegenerateStirlingFirst_mul_degenerateStirlingSecond`,
  `sum_degenerateStirlingSecond_mul_kimDegenerateStirlingFirst`,
  `tendsto_kimDegenerateStirlingFirst_zero`.
- Section 1, Eq. (7) and Eq. (9) (lines 118--122, 128--131): `degenerateLog`, `degenerateLog_def`,
  `degenerateLog_one`, `degenerateLog_zero_left`, `degenerateLog_of_ne_zero`,
  `degenerateLog_degenerateExp`, `degenerateExp_degenerateLog`,
  `tendsto_degenerateLog_one_add_zero`, `hasSum_degenerateLog_one_add`,
  `tsum_degenerateLog_one_add`, `prod_Ico_sub_eq_units_pow_mul_degenerateDescFactorial`,
  `prod_Ico_sub_eq_pow_mul_degenerateDescFactorial`, `formalDegenerateLog`,
  `formalDegenerateLog_def`, `coeff_formalDegenerateLog_zero`, `coeff_formalDegenerateLog_succ`,
  `constantCoeff_formalDegenerateLog`, `formalDegenerateLog_pow_eq_kimDegenerateStirlingFirst`,
  `hasSum_kimDegenerateStirlingFirst_div_factorial`,
  `tsum_kimDegenerateStirlingFirst_div_factorial`.
- Section 1, Eq. (8) (lines 123--127) and Section 2, Eq. (39) (lines 339--343): `degeneratePolylog`,
  `degeneratePolylog_def`, `degeneratePolylog_zero_right`, `hasSum_degeneratePolylog`,
  `degeneratePolylog_eq_tsum`, `degeneratePolylog_zero_param`, `tendsto_degeneratePolylog_zero`,
  `degeneratePolylog_one`, `hasSum_inv_one_sub_mul_degeneratePolylog`,
  `tsum_inv_one_sub_mul_degeneratePolylog`, `exists_preliminaries_witness`.
-/

public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2203_00217

/-! ### 1. Ordinary Bell polynomials and classical limit as $\lambda \to 0$ -/

section OrdinaryBell

variable {A : Type*} [CommRing A]

/-- Ordinary Bell polynomial $\phi_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
def ordinaryBellPoly (x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * x ^ k
/-- Unfolding identity for `ordinaryBellPoly`. -/
theorem ordinaryBellPoly_def (x : A) (n : ℕ) :
    ordinaryBellPoly x n = ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * x ^ k := by rfl

variable (A) in
/-- Ordinary Bell polynomial $\phi_n(X) \in A[X]$ over a commutative ring $A$. -/
noncomputable def ordinaryBell (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (n.stirlingSecond k : A) * Polynomial.X ^ k
variable (A) in
/-- Unfolding identity for `ordinaryBell`. -/
theorem ordinaryBell_def (n : ℕ) : ordinaryBell A n =
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (n.stirlingSecond k : A) * Polynomial.X ^ k := by rfl

@[simp, grind =] theorem eval_ordinaryBell (x : A) (n : ℕ) :
    (ordinaryBell A n).eval x = ordinaryBellPoly x n := by
  simp [ordinaryBell_def, ordinaryBellPoly_def, Polynomial.eval_finsetSum]
@[simp, grind =] theorem coeff_ordinaryBell (n k : ℕ) :
    (ordinaryBell A n).coeff k = (n.stirlingSecond k : A) := by
  rw [ordinaryBell_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]
@[simp, grind =] theorem ordinaryBellPoly_zero (x : A) : ordinaryBellPoly x 0 = 1 := by
  simp [ordinaryBellPoly_def]
@[simp, grind =] theorem ordinaryBellPoly_one (x : A) : ordinaryBellPoly x 1 = x := by
  simp [ordinaryBellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond_self]
@[simp 1100, grind =] theorem degenerateBellPoly_zero_param (x : A) (n : ℕ) :
    degenerateBellPoly (0 : A) x n = ordinaryBellPoly x n := by
  rw [degenerateBellPoly_zero_left, ordinaryBellPoly_def]

/-- Ring homomorphisms preserve `ordinaryBellPoly`. -/
theorem map_ordinaryBellPoly {B : Type*} [CommRing B] (f : A →+* B) (x : A) (n : ℕ) :
    f (ordinaryBellPoly x n) = ordinaryBellPoly (f x) n := by simp [ordinaryBellPoly_def]

/-- Formal EGF $\exp(x (e^X - 1)) = \sum_{n=0}^{\infty} \phi_n(x) \frac{X^n}{n!}$. -/
theorem exp_C_mul_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * ordinaryBellPoly x n := by
  simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
    PowerSeries.exp_C_mul_degExp_sub_one (0 : R) x

/-- Convergent real EGF $\sum_{n=0}^{\infty} \phi_n(x) \frac{t^n}{n!} = \exp(x (e^t - 1))$. -/
theorem hasSum_ordinaryBellPoly (x t : ℝ) :
    HasSum (fun n : ℕ ↦ ordinaryBellPoly x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.exp t - 1))) := by
  simpa [Real.degenerateExp_zero_left] using
    Real.hasSum_degenerateBellPoly x (by simp : |(0 : ℝ) * t| < 1)
/-- `tsum` form $\exp(x (e^t - 1)) = \sum_{n=0}^{\infty} \phi_n(x) \frac{t^n}{n!}$. -/
theorem tsum_ordinaryBellPoly (x t : ℝ) :
    Real.exp (x * (Real.exp t - 1)) =
      ∑' n : ℕ, ordinaryBellPoly x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_ordinaryBellPoly x t).tsum_eq.symm

/-- Classical limit $\lim_{\lambda \to 0} \phi_{n, \lambda}(x) = \phi_n(x)$ on $\mathbb{R}$. -/
theorem tendsto_degenerateBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateBellPoly lam x n) (𝓝 0)
      (𝓝 (ordinaryBellPoly x n)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateBellPoly lam x n) := by
    simp_rw [degenerateBellPoly_def, degenerateStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa using hcont.tendsto 0

end OrdinaryBell

/-! ### 2. Kim--Kim degenerate Stirling numbers of the first kind -/

section KimDegenerateStirlingFirst

variable {A : Type*} [CommRing A]

/-- Kim--Kim degenerate Stirling number of the first kind
$S_{1, \lambda}(n, k) = \sum_{m=0}^{n} s(n, m) \genfrac{\{}{\}}{0pt}{}{m}{k} \lambda^{m - k}$,
giving the coefficients of $(x)_n$ in the basis $\{(x)_{k, \lambda}\}_{k \ge 0}$. -/
def kimDegenerateStirlingFirst (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1),
    (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k)
/-- Unfolding identity for `kimDegenerateStirlingFirst`. -/
theorem kimDegenerateStirlingFirst_def (lam : A) (n k : ℕ) :
    kimDegenerateStirlingFirst lam n k =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k) := by rfl

/-- Vanishing above the main diagonal ($n < k$). -/
theorem kimDegenerateStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    kimDegenerateStirlingFirst lam n k = 0 := by
  rw [kimDegenerateStirlingFirst_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) h)]

@[simp, grind =] theorem kimDegenerateStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    kimDegenerateStirlingFirst lam 0 (k + 1) = 0 := by simp [kimDegenerateStirlingFirst_def]
@[simp, grind =] theorem kimDegenerateStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    kimDegenerateStirlingFirst lam (n + 1) 0 = 0 := by
  rw [kimDegenerateStirlingFirst_def]; exact Finset.sum_eq_zero fun m _ ↦ by cases m <;> simp
@[simp, grind =] theorem kimDegenerateStirlingFirst_self (lam : A) (n : ℕ) :
    kimDegenerateStirlingFirst lam n n = 1 := by
  rw [kimDegenerateStirlingFirst_def, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n,
      (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond n : A) * lam ^ (m - n) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  simp [hlow, Nat.stirlingSecond_self]
@[simp 1100, grind =] theorem kimDegenerateStirlingFirst_zero_zero (lam : A) :
    kimDegenerateStirlingFirst lam 0 0 = 1 := kimDegenerateStirlingFirst_self lam 0
@[simp, grind =] theorem kimDegenerateStirlingFirst_zero_left (n k : ℕ) :
    kimDegenerateStirlingFirst (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  by_cases hnk : n < k
  · rw [kimDegenerateStirlingFirst_eq_zero_of_lt 0 hnk, Nat.signedStirlingFirst_eq_zero_of_lt hnk,
      Int.cast_zero]
  · rw [kimDegenerateStirlingFirst_def, Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro m _ hmk; rcases lt_trichotomy m k with hlt | rfl | hgt
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      · exact absurd rfl hmk
      · simp [zero_pow (by omega : m - k ≠ 0)]
    · exact fun hk ↦ absurd (Finset.mem_range.mpr (by omega)) hk
@[simp, grind =] theorem kimDegenerateStirlingFirst_one_left (n k : ℕ) :
    kimDegenerateStirlingFirst (1 : A) n k = if n = k then 1 else 0 := by
  rw [kimDegenerateStirlingFirst_def]
  simpa [Int.cast_sum] using
    congrArg (Int.cast (R := A)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)

/-- Ring homomorphisms preserve `kimDegenerateStirlingFirst`. -/
theorem map_kimDegenerateStirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (kimDegenerateStirlingFirst lam n k) = kimDegenerateStirlingFirst (f lam) n k := by
  simp [kimDegenerateStirlingFirst_def]

private lemma sum_kimDegenerateStirlingFirst_mul_degenerateStirlingFirst (lam : A) (n l : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        kimDegenerateStirlingFirst lam n k * degenerateStirlingFirst lam k l =
      (Nat.signedStirlingFirst n l : A) := by
  simp_rw [kimDegenerateStirlingFirst_def, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k) *
            degenerateStirlingFirst lam k l =
        if m = l then (Nat.signedStirlingFirst n l : A) else 0 := fun m hm ↦ by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : A) * (m.stirlingSecond k : A) * lam ^ (m - k) *
            degenerateStirlingFirst lam k l =
          (Nat.signedStirlingFirst n m : A) * lam ^ (m - l) *
            ((m.stirlingSecond k : A) * (Nat.signedStirlingFirst k l : A)) := fun k _ ↦ by
      rw [degenerateStirlingFirst_def]
      by_cases hmk : m < k
      · simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
      · by_cases hkl : k < l
        · simp [Nat.signedStirlingFirst_eq_zero_of_lt hkl]
        · have hpow : lam ^ (m - k) * lam ^ (k - l) = lam ^ (m - l) := by
            rw [← pow_add, show m - k + (k - l) = m - l by omega]
          linear_combination (Nat.signedStirlingFirst n m : A) *
            ((m.stirlingSecond k : A) * (Nat.signedStirlingFirst k l : A)) * hpow
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_subset
      (Finset.range_mono (by omega : m + 1 ≤ n + 1)) fun k _ hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < k)]]
    have horth := congrArg (Int.cast (R := A)) (Nat.sum_stirlingSecond_mul_signedStirlingFirst m l)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
      Int.cast_zero] at horth
    rw [horth]; split_ifs with hml <;> simp [hml]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  split_ifs with hln
  · rfl
  · rw [Finset.mem_range, not_lt] at hln
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < l)]

/-- Basis expansion $X^{\underline{n}} = \sum_{k=0}^{n} S_{1, \lambda}(n, k)\, (X)_{k, \lambda}$. -/
theorem descPochhammer_eq_sum_kimDegenerateStirlingFirst (lam : A) (n : ℕ) :
    descPochhammer A n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (kimDegenerateStirlingFirst lam n k) * degenerateDescPochhammer A lam k := by
  ext l; rw [coeff_descPochhammer, finsetSum_coeff]
  simpa [coeff_C_mul] using
    (sum_kimDegenerateStirlingFirst_mul_degenerateStirlingFirst lam n l).symm
/-- Falling factorial expansion $(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k)\, (x)_{k, \lambda}$. -/
theorem descFactorial_eq_sum_kimDegenerateStirlingFirst (lam x : A) (n : ℕ) :
    (descPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        kimDegenerateStirlingFirst lam n k * degenerateDescFactorial lam x k := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_kimDegenerateStirlingFirst lam n)

/-- First matrix inversion $\sum_{k=0}^{n} S_{1, \lambda}(n, k)\, S_{2, \lambda}(k, j) =
\delta_{n, j}$. -/
theorem sum_kimDegenerateStirlingFirst_mul_degenerateStirlingSecond (lam : A) (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        kimDegenerateStirlingFirst lam n k * degenerateStirlingSecond lam k j =
      if n = j then 1 else 0 := by
  calc ∑ k ∈ Finset.range (n + 1),
        kimDegenerateStirlingFirst lam n k * degenerateStirlingSecond lam k j
      = ∑ k ∈ Finset.range (n + 1), kimDegenerateStirlingFirst lam n k *
          ∑ l ∈ Finset.range (n + 1), degenerateStirlingFirst lam k l * (l.stirlingSecond j : A) :=
        Finset.sum_congr rfl fun k hk ↦ congrArg (kimDegenerateStirlingFirst lam n k * ·) <| by
          rw [degenerateStirlingSecond_def]
          refine Finset.sum_subset (Finset.range_mono (by
            have := Finset.mem_range.mp hk; omega)) fun l _ hl ↦ ?_
          rw [Finset.mem_range, not_lt] at hl
          simp [degenerateStirlingFirst_eq_zero_of_lt lam (by omega : k < l)]
    _ = ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond j : A) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [← Finset.sum_mul, sum_kimDegenerateStirlingFirst_mul_degenerateStirlingFirst]
    _ = if n = j then 1 else 0 := by
        simpa [Int.cast_sum] using
          congrArg (Int.cast (R := A)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n j)

/-- Second matrix inversion $\sum_{k=0}^{n} S_{2, \lambda}(n, k)\, S_{1, \lambda}(k, j) =
\delta_{n, j}$. -/
theorem sum_degenerateStirlingSecond_mul_kimDegenerateStirlingFirst (lam : A) (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * kimDegenerateStirlingFirst lam k j =
      if n = j then 1 else 0 := by
  have hexp : ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * kimDegenerateStirlingFirst lam k j =
      ∑ m ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.range (n + 1),
          degenerateStirlingSecond lam n k * (Nat.signedStirlingFirst k m : A)) *
          (m.stirlingSecond j : A) * lam ^ (m - j) := by
    calc ∑ k ∈ Finset.range (n + 1),
          degenerateStirlingSecond lam n k * kimDegenerateStirlingFirst lam k j
        = ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k *
            ∑ m ∈ Finset.range (n + 1),
              (Nat.signedStirlingFirst k m : A) * (m.stirlingSecond j : A) * lam ^ (m - j) :=
          Finset.sum_congr rfl fun k hk ↦ congrArg (degenerateStirlingSecond lam n k * ·) <| by
            rw [kimDegenerateStirlingFirst_def]
            refine Finset.sum_subset (Finset.range_mono (by
              have := Finset.mem_range.mp hk; omega)) fun m _ hm ↦ ?_
            rw [Finset.mem_range, not_lt] at hm
            simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : k < m)]
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  simp_rw [sum_degenerateStirlingSecond_mul_signedStirlingFirst, degenerateStirlingFirst_def]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (Nat.signedStirlingFirst n m : A) * lam ^ (n - m) * (m.stirlingSecond j : A) * lam ^ (m - j) =
        lam ^ (n - j) * ((Nat.signedStirlingFirst n m : A) * (m.stirlingSecond j : A)) := by
    intro m hm; have := Finset.mem_range.mp hm
    by_cases hmj : m < j
    · simp [Nat.stirlingSecond_eq_zero_of_lt hmj]
    · have hpow : lam ^ (n - m) * lam ^ (m - j) = lam ^ (n - j) := by
        rw [← pow_add, show n - m + (m - j) = n - j by omega]
      linear_combination ((Nat.signedStirlingFirst n m : A) * (m.stirlingSecond j : A)) * hpow
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have horth := congrArg (Int.cast (R := A)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n j)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
    Int.cast_zero] at horth
  rw [horth]; split_ifs with hnj <;> simp [hnj]

/-- Classical limit $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = s(n, k)$ on $\mathbb{R}$. -/
theorem tendsto_kimDegenerateStirlingFirst_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ kimDegenerateStirlingFirst lam n k) (𝓝 0)
      (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ kimDegenerateStirlingFirst lam n k) := by
    simp_rw [kimDegenerateStirlingFirst_def]; fun_prop
  simpa using hcont.tendsto 0

end KimDegenerateStirlingFirst

/-! ### 3. Compositional-inverse degenerate logarithm and Stirling EGFs -/

section DegenerateLog

/-- Compositional-inverse real degenerate logarithm
$\log_\lambda(u) = \frac{u^\lambda - 1}{\lambda}$ for $\lambda \neq 0$, extended continuously at
$\lambda = 0$ by $\log u$ on $u > 0$. -/
noncomputable def degenerateLog (lam u : ℝ) : ℝ :=
  if lam = 0 then Real.log u else (u ^ lam - 1) / lam
/-- Unfolding identity for `degenerateLog` (intended analytic domain $u > 0$). -/
theorem degenerateLog_def (lam u : ℝ) :
    degenerateLog lam u = if lam = 0 then Real.log u else (u ^ lam - 1) / lam := by rfl
@[simp, grind =] theorem degenerateLog_one (lam : ℝ) : degenerateLog lam 1 = 0 := by
  by_cases h : lam = 0 <;> simp [degenerateLog_def, h]
/-- At $\lambda = 0$, `degenerateLog 0 u` coincides with `Real.log u`. -/
@[simp, grind =] theorem degenerateLog_zero_left (u : ℝ) : degenerateLog 0 u = Real.log u := by
  simp [degenerateLog_def]
/-- Evaluation formula $\log_\lambda(u) = \frac{u^\lambda - 1}{\lambda}$ for $\lambda \neq 0$. -/
theorem degenerateLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    degenerateLog lam u = (u ^ lam - 1) / lam := by simp [degenerateLog_def, hlam]

/-- Left compositional inversion $\log_\lambda(e_\lambda(t)) = t$ whenever $1 + \lambda t > 0$. -/
theorem degenerateLog_degenerateExp {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    degenerateLog lam (Real.degenerateExp lam 1 t) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp [degenerateLog_def]
  · rw [Real.degenerateExp_of_ne_zero hlam, degenerateLog_of_ne_zero hlam,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hlam, Real.rpow_one, add_sub_cancel_left,
      mul_div_cancel_left₀ t hlam]

/-- Right compositional inversion $e_\lambda(\log_\lambda(u)) = u$ for $u > 0$. -/
theorem degenerateExp_degenerateLog (lam : ℝ) {u : ℝ} (hu : 0 < u) :
    Real.degenerateExp lam 1 (degenerateLog lam u) = u := by
  by_cases hlam : lam = 0
  · subst hlam; simp [degenerateLog_def, Real.exp_log hu]
  · rw [degenerateLog_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      mul_div_cancel₀ _ hlam, add_sub_cancel, ← Real.rpow_mul hu.le, mul_one_div_cancel hlam,
      Real.rpow_one]

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$ for $t > -1$. -/
theorem tendsto_degenerateLog_one_add_zero {t : ℝ} (ht : -1 < t) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateLog lam (1 + t)) (𝓝 0) (𝓝 (Real.log (1 + t))) := by
  have hu : 0 < 1 + t := by linarith
  have hderiv : HasDerivAt (fun lam : ℝ ↦ (1 + t) ^ lam) (Real.log (1 + t)) 0 := by
    have hexp : HasDerivAt (fun lam : ℝ ↦ Real.exp (Real.log (1 + t) * lam))
        (Real.log (1 + t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (1 + t))).exp
    exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦
      Real.rpow_def_of_pos hu lam)
  have hwithin : Filter.Tendsto (fun lam : ℝ ↦ degenerateLog lam (1 + t)) (𝓝[≠] 0)
      (𝓝 (Real.log (1 + t))) :=
    hderiv.tendsto_slope_zero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with lam hne
      rw [degenerateLog_of_ne_zero hne]; simp [div_eq_inv_mul])
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  refine hwithin.sup ?_
  simpa [degenerateLog_zero_left] using
    tendsto_pure_nhds (fun lam : ℝ ↦ degenerateLog lam (1 + t)) 0

private lemma factorial_mul_ringChoose_real (a : ℝ) (k : ℕ) :
    (k.factorial : ℝ) * Ring.choose a k = (descPochhammer ℝ k).eval a := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]; simp

/-- Convergent Taylor expansion for $\log_\lambda(1 + t)$ when $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_degenerateLog_one_add {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) / ((n + 1).factorial : ℝ) *
          t ^ (n + 1))
      (degenerateLog lam (1 + t)) := by
  have hshift : HasSum (fun n : ℕ ↦ Ring.choose lam (n + 1) * t ^ (n + 1))
      ((1 + t) ^ lam - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_choose_mul_pow lam ht)
  rw [degenerateLog_of_ne_zero hlam]
  refine (hshift.div_const lam).congr_fun fun n ↦ ?_
  have hfac : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hscale : lam * (lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1)) =
      ((n + 1).factorial : ℝ) * Ring.choose lam (n + 1) := by
    rw [← mul_assoc, ← pow_succ', pow_mul_degenerateDescFactorial, mul_one_div_cancel hlam,
      mul_one, degenerateDescFactorial_one_left, factorial_mul_ringChoose_real]
  calc lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) / ((n + 1).factorial : ℝ) *
        t ^ (n + 1)
      = (lam * (lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1))) /
          (((n + 1).factorial : ℝ) * lam) * t ^ (n + 1) := by field_simp [hlam, hfac]
    _ = Ring.choose lam (n + 1) * t ^ (n + 1) / lam := by rw [hscale]; field_simp [hlam, hfac]
/-- `tsum` form of `hasSum_degenerateLog_one_add` for $\lambda \neq 0$ and $|t| < 1$. -/
theorem tsum_degenerateLog_one_add {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    degenerateLog lam (1 + t) =
      ∑' n : ℕ,
        lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) / ((n + 1).factorial : ℝ) *
          t ^ (n + 1) :=
  (hasSum_degenerateLog_one_add hlam ht).tsum_eq.symm

/-- For $u \in A^\times$, $\prod_{j=1}^{n} (u - j) = u^n\, (1)_{n + 1, u^{-1}}$. -/
theorem prod_Ico_sub_eq_units_pow_mul_degenerateDescFactorial {A : Type*} [CommRing A]
    (u : Aˣ) (n : ℕ) :
    ∏ j ∈ Finset.Ico 1 (n + 1), ((u : A) - (j : A)) =
      (u : A) ^ n * degenerateDescFactorial (↑u⁻¹ : A) 1 (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ih, pow_succ,
      degenerateDescFactorial_succ (↑u⁻¹ : A) 1 (n + 1)]
    have hstep : (u : A) * (1 - ((n + 1 : ℕ) : A) * (↑u⁻¹ : A)) =
        (u : A) - ((n + 1 : ℕ) : A) := by
      linear_combination -((n + 1 : ℕ) : A) * Units.mul_inv u
    rw [← hstep]; ring
/-- Over a field $K$, $\prod_{j=1}^{n} (\lambda - j) = \lambda^n\, (1)_{n + 1, \lambda^{-1}}$ for
$\lambda \neq 0$. -/
theorem prod_Ico_sub_eq_pow_mul_degenerateDescFactorial {K : Type*} [Field K] {lam : K}
    (hlam : lam ≠ 0) (n : ℕ) :
    ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : K)) =
      lam ^ n * degenerateDescFactorial lam⁻¹ 1 (n + 1) := by
  simpa using prod_Ico_sub_eq_units_pow_mul_degenerateDescFactorial (Units.mk0 lam hlam) n

section FormalDegenerateLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal degenerate logarithm series
$\sum_{n=1}^{\infty} \frac{1}{n!} \bigl(\prod_{j=1}^{n - 1} (\lambda - j)\bigr) X^n$. -/
def formalDegenerateLog (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) * ∏ j ∈ Finset.Ico 1 n, (lam - (j : R))
/-- Unfolding identity for `formalDegenerateLog`. -/
theorem formalDegenerateLog_def (lam : R) : formalDegenerateLog lam = PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) * ∏ j ∈ Finset.Ico 1 n, (lam - (j : R)) := by rfl

@[simp, grind =] theorem coeff_formalDegenerateLog_zero (lam : R) :
    PowerSeries.coeff 0 (formalDegenerateLog lam) = 0 := by simp [formalDegenerateLog_def]
@[simp, grind =] theorem coeff_formalDegenerateLog_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (formalDegenerateLog lam) =
      algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R)) := by simp [formalDegenerateLog_def]
@[simp] theorem constantCoeff_formalDegenerateLog (lam : R) :
    PowerSeries.constantCoeff (formalDegenerateLog lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalDegenerateLog_zero]

private lemma prod_Ico_sub_eq_sum_signedStirlingFirst {A : Type*} [CommRing A]
    (lam : A) (n : ℕ) :
    ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : A)) =
      ∑ m ∈ Finset.range (n + 1), (Nat.signedStirlingFirst (n + 1) (m + 1) : A) * lam ^ m := by
  have hpoly : (X : A[X]) * ∏ j ∈ Finset.Ico 1 (n + 1), (X - C (j : A)) =
      descPochhammer A (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ih,
        descPochhammer_succ_right A (n + 1), map_natCast]
  have heq : ∏ j ∈ Finset.Ico 1 (n + 1), (X - C (j : A)) =
      ∑ m ∈ Finset.range (n + 1),
        C (Nat.signedStirlingFirst (n + 1) (m + 1) : A) * (X : A[X]) ^ m := by
    ext k
    have hsum : descPochhammer A (n + 1) = (X : A[X]) * ∑ m ∈ Finset.range (n + 1),
        C (Nat.signedStirlingFirst (n + 1) (m + 1) : A) * (X : A[X]) ^ m := by
      rw [descPochhammer_eq_sum_C_signedStirlingFirst A (n + 1), Finset.sum_range_succ',
        Nat.signedStirlingFirst_succ_zero, Int.cast_zero, map_zero, zero_mul, add_zero,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']; ring
    simpa [Polynomial.coeff_X_mul] using
      congrArg (fun p : A[X] ↦ p.coeff (k + 1)) (hpoly.trans hsum)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using congrArg (Polynomial.eval lam) heq

private def scaledStirlingSecondPow (lam : R) (k : ℕ) : R⟦X⟧ := PowerSeries.mk fun m ↦
  algebraMap ℚ R (1 / (m.factorial : ℚ)) * ((m.stirlingSecond k : R) * lam ^ (m - k))
private lemma scaledStirlingSecondPow_subst_log (lam : R) (k : ℕ) :
    (scaledStirlingSecondPow lam k).subst (PowerSeries.log R) = PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * kimDegenerateStirlingFirst lam n k := by
  ext n; rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.log, PowerSeries.coeff_mk]
  have hlog : ∀ m : ℕ, PowerSeries.coeff n ((PowerSeries.log R) ^ m) = (m.factorial : R) *
      (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Nat.signedStirlingFirst n m : R)) := fun m ↦ by
    rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, div_eq_mul_inv, ← one_div, map_mul,
      map_intCast, mul_comm (Nat.signedStirlingFirst n m : R)]
  have hfin : (fun m : ℕ ↦ PowerSeries.coeff m (scaledStirlingSecondPow lam k) •
      PowerSeries.coeff n ((PowerSeries.log R) ^ m)).support ⊆
        (Finset.range (n + 1) : Set ℕ) := fun m hm ↦ by
    rw [Function.mem_support] at hm; rw [Finset.mem_coe, Finset.mem_range]; by_contra hmn
    exact hm (by simp [hlog m, Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < m)])
  rw [finsum_eq_sum_of_support_subset _ hfin, kimDegenerateStirlingFirst_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, scaledStirlingSecondPow, PowerSeries.coeff_mk, hlog m]
  have hfac : algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  linear_combination (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
    ((Nat.signedStirlingFirst n m : R) * (m.stirlingSecond k : R) * lam ^ (m - k))) * hfac
private lemma scaledStirlingSecondPow_one_subst_log (lam : R) :
    (scaledStirlingSecondPow lam 1).subst (PowerSeries.log R) = formalDegenerateLog lam := by
  rw [scaledStirlingSecondPow_subst_log]; ext n; cases n with
  | zero => simp [kimDegenerateStirlingFirst_def]
  | succ n =>
    rw [PowerSeries.coeff_mk, coeff_formalDegenerateLog_succ,
      prod_Ico_sub_eq_sum_signedStirlingFirst, kimDegenerateStirlingFirst_def,
      Finset.sum_range_succ']
    simp [Nat.stirlingSecond_one_right]
private lemma inv_factorial_smul_scaledStirlingSecondPow_one_pow (lam : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (scaledStirlingSecondPow lam 1) ^ k =
      scaledStirlingSecondPow lam k := by
  let h : R⟦X⟧ := PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / ((j + 1).factorial : ℚ))
  have hXh : (PowerSeries.X : R⟦X⟧) * h = PowerSeries.exp R - 1 := by ext m; cases m <;> simp [h]
  have hh_pow : ∀ j : ℕ,
      PowerSeries.coeff j (algebraMap ℚ R (1 / (k.factorial : ℚ)) • h ^ k) =
        algebraMap ℚ R (1 / ((j + k).factorial : ℚ)) * ((j + k).stirlingSecond k : R) := fun j ↦ by
    have hmul : (PowerSeries.X : R⟦X⟧) ^ k *
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • h ^ k) = PowerSeries.stirlingSecondPow R k := by
      rw [Algebra.mul_smul_comm, ← mul_pow, hXh,
        PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow]
    have hc := congrArg (PowerSeries.coeff (j + k)) hmul
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_stirlingSecondPow] at hc
    rw [hc, show (((j + k).stirlingSecond k : ℚ) / ((j + k).factorial : ℚ)) =
        (1 / ((j + k).factorial : ℚ)) * ((j + k).stirlingSecond k : ℚ) by ring,
      map_mul, map_natCast]
  have hq1 : scaledStirlingSecondPow lam 1 = PowerSeries.X * PowerSeries.rescale lam h := by
    ext m; cases m with
    | zero => simp [scaledStirlingSecondPow, h]
    | succ m =>
      simp only [scaledStirlingSecondPow, PowerSeries.coeff_mk, Nat.stirlingSecond_one_right,
        Nat.cast_one, one_mul, Nat.add_sub_cancel, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, h]; ring
  rw [hq1, mul_pow, ← Algebra.mul_smul_comm, ← map_pow (PowerSeries.rescale lam) h k]
  ext m; rw [PowerSeries.coeff_X_pow_mul', scaledStirlingSecondPow, PowerSeries.coeff_mk]
  split_ifs with hkm
  · simp only [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, smul_eq_mul]
    have hj := hh_pow (m - k)
    rw [PowerSeries.coeff_smul, smul_eq_mul, Nat.sub_add_cancel hkm] at hj
    linear_combination lam ^ (m - k) * hj
  · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < k)]

/-- Formal EGF $\frac{1}{k!} (\log_\lambda(1 + X))^k = \sum_{n=0}^{\infty}
S_{1, \lambda}(n, k) \frac{X^n}{n!}$. -/
theorem formalDegenerateLog_pow_eq_kimDegenerateStirlingFirst (lam : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (formalDegenerateLog lam) ^ k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * kimDegenerateStirlingFirst lam n k := by
  rw [← scaledStirlingSecondPow_one_subst_log lam,
    ← PowerSeries.subst_pow PowerSeries.HasSubst.log,
    ← PowerSeries.subst_smul PowerSeries.HasSubst.log,
    inv_factorial_smul_scaledStirlingSecondPow_one_pow, scaledStirlingSecondPow_subst_log]

end FormalDegenerateLog

private lemma hasSum_stirlingSecond_scaled_pow {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (z : ℝ) :
    HasSum (fun m : ℕ ↦ ((m.stirlingSecond k : ℝ) * lam ^ (m - k)) * (z ^ m / (m.factorial : ℝ)))
      ((lam ^ k)⁻¹ * ((Real.exp (lam * z) - 1) ^ k / (k.factorial : ℝ))) := by
  refine ((Real.hasSum_stirlingSecond_div_factorial k (lam * z)).mul_left
    (lam ^ k)⁻¹).congr_fun fun m ↦ ?_
  by_cases hmk : m < k
  · simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
  · have hpow : (lam ^ k)⁻¹ * (lam * z) ^ m = lam ^ (m - k) * z ^ m := by
      rw [mul_pow, show lam ^ m = lam ^ k * lam ^ (m - k) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hmk)],
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hlam), one_mul]
    linear_combination ((m.stirlingSecond k : ℝ) / (m.factorial : ℝ)) * hpow.symm

/-- Convergent real EGF $\sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{t^n}{n!} =
\frac{1}{k!} (\log_\lambda(1 + t))^k$ on $|t| < 1$. -/
theorem hasSum_kimDegenerateStirlingFirst_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ kimDegenerateStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ)))
      ((degenerateLog lam (1 + t)) ^ k / (k.factorial : ℝ)) := by
  by_cases hlam : lam = 0
  · subst hlam; rw [degenerateLog_zero_left]
    exact (Real.hasSum_signedStirlingFirst_div_factorial k ht).congr_fun fun n ↦ by
      rw [kimDegenerateStirlingFirst_zero_left, mul_div_assoc]
  · have hu : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
    have ht_neg : |(-|t|)| < 1 := by simpa using ht
    let L : ℝ := -Real.log (1 - |t|)
    let f : ℕ × ℕ → ℝ := fun p ↦ ((p.1.stirlingSecond k : ℝ) * lam ^ (p.1 - k)) *
      ((Nat.signedStirlingFirst p.2 p.1 : ℝ) * (t ^ p.2 / (p.2.factorial : ℝ)))
    let g : ℕ × ℕ → ℝ := fun p ↦ ((p.1.stirlingSecond k : ℝ) * |lam| ^ (p.1 - k)) *
      ((Nat.stirlingFirst p.2 p.1 : ℝ) * (|t| ^ p.2 / (p.2.factorial : ℝ)))
    have hg_col_base : ∀ m : ℕ,
        HasSum (fun n : ℕ ↦ (Nat.stirlingFirst n m : ℝ) * (|t| ^ n / (n.factorial : ℝ)))
          (L ^ m / (m.factorial : ℝ)) := fun m ↦ by
      have hm := (Real.hasSum_signedStirlingFirst_div_factorial m ht_neg).mul_left ((-1 : ℝ) ^ m)
      refine (hm.congr_fun fun n ↦ ?_).trans_eq ?_
      · by_cases hnm : n < m
        · simp [Nat.signedStirlingFirst_eq_zero_of_lt hnm, Nat.stirlingFirst_eq_zero_of_lt hnm]
        · rw [Nat.signedStirlingFirst_def]; push_cast
          have hsign : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (n - m) * (-|t|) ^ n) = |t| ^ n := by
            rw [← mul_assoc, ← pow_add, show m + (n - m) = n by omega, ← mul_pow, neg_one_mul,
              neg_neg]
          linear_combination ((n.stirlingFirst m : ℝ) / (n.factorial : ℝ)) * hsign.symm
      · dsimp only [L]
        rw [show (1 : ℝ) + -|t| = 1 - |t| by ring, ← mul_div_assoc, ← mul_pow, neg_one_mul]
    have hg_col : ∀ m : ℕ, HasSum (fun n ↦ g (m, n))
        (((m.stirlingSecond k : ℝ) * |lam| ^ (m - k)) * (L ^ m / (m.factorial : ℝ))) :=
      fun m ↦ (hg_col_base m).mul_left _
    have hg_outer := (hasSum_stirlingSecond_scaled_pow (abs_ne_zero.mpr hlam) k L).congr_fun
      fun m ↦ (hg_col m).tsum_eq
    have hg_sum : Summable g := (summable_prod_of_nonneg fun p ↦ by dsimp only [g]; positivity).mpr
      ⟨fun m ↦ (hg_col m).summable, hg_outer.summable⟩
    have hf_sum : Summable f := Summable.of_norm_bounded hg_sum fun p ↦ by
      dsimp only [f, g]
      have h1 : |(Nat.signedStirlingFirst p.2 p.1 : ℝ)| = (Nat.stirlingFirst p.2 p.1 : ℝ) := by
        rw [Nat.signedStirlingFirst_def]; push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
      have h2 : |(p.1.stirlingSecond k : ℝ)| = (p.1.stirlingSecond k : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have h3 : |(p.2.factorial : ℝ)| = (p.2.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, h1, h2, h3]
    have hf_col : ∀ m : ℕ, HasSum (fun n ↦ f (m, n))
        (((m.stirlingSecond k : ℝ) * lam ^ (m - k)) *
          (Real.log (1 + t) ^ m / (m.factorial : ℝ))) := fun m ↦
      ((Real.hasSum_signedStirlingFirst_div_factorial m ht).mul_left _).congr_fun fun n ↦ by
        dsimp only [f]; ring
    have hf_outer : HasSum (fun m : ℕ ↦ ∑' n, f (m, n))
        ((degenerateLog lam (1 + t)) ^ k / (k.factorial : ℝ)) := by
      have hh := (hasSum_stirlingSecond_scaled_pow hlam k (Real.log (1 + t))).congr_fun
        fun m ↦ (hf_col m).tsum_eq
      refine hh.trans_eq ?_
      rw [degenerateLog_of_ne_zero hlam, mul_comm lam, ← Real.rpow_def_of_pos hu, div_pow]
      field_simp [pow_ne_zero k hlam]
    have hrow : ∀ n : ℕ, ∑' m : ℕ, f (m, n) =
        kimDegenerateStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · rw [kimDegenerateStirlingFirst_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [f]; ring
      · intro m hm; rw [Finset.mem_range, not_lt] at hm; dsimp only [f]
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Nat.lt_of_succ_le hm), Int.cast_zero, zero_mul,
          mul_zero]
    have hcomm : ∑' n : ℕ, ∑' m : ℕ, f (m, n) = ∑' m : ℕ, ∑' n : ℕ, f (m, n) :=
      hf_sum.tsum_comm' (fun m ↦ (hf_col m).summable) (fun n ↦ hf_sum.prod_symm.prod_factor n)
    have hprod := hf_sum.prod_symm.prod.hasSum
    simp only [Prod.swap_prod_mk] at hprod
    rw [hcomm, hf_outer.tsum_eq] at hprod
    exact hprod.congr_fun fun n ↦ (hrow n).symm
/-- `tsum` form of `hasSum_kimDegenerateStirlingFirst_div_factorial` on $|t| < 1$. -/
theorem tsum_kimDegenerateStirlingFirst_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    (degenerateLog lam (1 + t)) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, kimDegenerateStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_kimDegenerateStirlingFirst_div_factorial lam k ht).tsum_eq.symm

end DegenerateLog

/-! ### 4. Degenerate polylogarithm and Cauchy product with $(1 - x)^{-1}$ -/

section DegeneratePolylog

/-- Degenerate polylogarithm $\mathrm{Li}_{k, \lambda}(t) =
\sum_{n=0}^{\infty} \frac{\prod_{j=1}^{n} (j - \lambda)}{n!\, (n + 1)^k} t^{n + 1}$. -/
noncomputable def degeneratePolylog (k : ℤ) (lam t : ℝ) : ℝ :=
  ∑' n : ℕ,
    (∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)) /
      ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1)
/-- Unfolding identity for `degeneratePolylog`. -/
theorem degeneratePolylog_def (k : ℤ) (lam t : ℝ) : degeneratePolylog k lam t = ∑' n : ℕ,
    (∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)) /
      ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1) := by rfl
@[simp, grind =] theorem degeneratePolylog_zero_right (k : ℤ) (lam : ℝ) :
    degeneratePolylog k lam 0 = 0 := by simp [degeneratePolylog_def]

private lemma factorial_mul_prod_Ico_add (M n : ℕ) :
    M.factorial * ∏ j ∈ Finset.Ico 1 (n + 1), (j + M) = (n + M).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ih,
      show n + 1 + M = (n + M) + 1 by omega, Nat.factorial_succ (n + M)]; ring
private lemma prod_Ico_add_le_factorial_mul_pow (n M : ℕ) :
    ∏ j ∈ Finset.Ico 1 (n + 1), (j + M) ≤ n.factorial * (n + 1) ^ M := by
  have hbound : ∏ r ∈ Finset.Ico 1 (M + 1), (r + n) ≤ (n + 1) ^ M * M.factorial := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ M + 1), pow_succ, Nat.factorial_succ]
      exact (Nat.mul_le_mul ih (show M + 1 + n ≤ (n + 1) * (M + 1) by nlinarith)).trans_eq (by ring)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos M)
  calc M.factorial * ∏ j ∈ Finset.Ico 1 (n + 1), (j + M)
      = n.factorial * ∏ r ∈ Finset.Ico 1 (M + 1), (r + n) := by
        rw [factorial_mul_prod_Ico_add M n, factorial_mul_prod_Ico_add n M, add_comm]
    _ ≤ n.factorial * ((n + 1) ^ M * M.factorial) := Nat.mul_le_mul_left _ hbound
    _ = M.factorial * (n.factorial * (n + 1) ^ M) := by ring
private lemma inv_zpow_nat_succ_le_pow_natAbs (n : ℕ) (k : ℤ) :
    (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ ((n + 1 : ℕ) : ℝ) ^ k.natAbs := by
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ h1)).trans (one_le_pow₀ h1)
  | negSucc m => simp [zpow_negSucc]
private lemma norm_degeneratePolylog_term_le (k : ℤ) {lam : ℝ} (M : ℕ) (hlam : |lam| ≤ (M : ℝ))
    (t : ℝ) (n : ℕ) :
    ‖(∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)) /
        ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1)‖ ≤
      ((n + 1 : ℕ) : ℝ) ^ (M + k.natAbs) * |t| ^ (n + 1) := by
  have hprod : |∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)| ≤
      (n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ M := by
    rw [Finset.abs_prod]
    have hle : ∏ j ∈ Finset.Ico 1 (n + 1), |(j : ℝ) - lam| ≤
        ∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) + (M : ℝ)) := by
      gcongr with j _
      calc |(j : ℝ) - lam| ≤ |(j : ℝ)| + |-lam| := abs_add_le _ _
        _ = (j : ℝ) + |lam| := by rw [abs_of_nonneg (Nat.cast_nonneg j), abs_neg]
        _ ≤ (j : ℝ) + (M : ℝ) := by linarith
    exact hle.trans (by exact_mod_cast prod_Ico_add_le_factorial_mul_pow n M)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ k := zpow_pos (by positivity) k
  have hdiv : |∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)| * (n.factorial : ℝ)⁻¹ ≤
      ((n + 1 : ℕ) : ℝ) ^ M := by rwa [← div_eq_mul_inv, div_le_iff₀ hfac_pos, mul_comm]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_pos hpow_pos,
    abs_pow, div_eq_mul_inv, mul_inv, ← mul_assoc]
  calc (|∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)| * (n.factorial : ℝ)⁻¹) *
        (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ * |t| ^ (n + 1)
      ≤ ((n + 1 : ℕ) : ℝ) ^ M * ((n + 1 : ℕ) : ℝ) ^ k.natAbs * |t| ^ (n + 1) := by
        gcongr; exact inv_zpow_nat_succ_le_pow_natAbs n k
    _ = ((n + 1 : ℕ) : ℝ) ^ (M + k.natAbs) * |t| ^ (n + 1) := by rw [← pow_add]
private lemma summable_pow_succ_mul_abs_pow (D : ℕ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ D * |t| ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ D * |t| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one D
      (by simpa [Real.norm_eq_abs, abs_of_nonneg] using ht)
  exact (summable_nat_add_iff 1).mpr hgeom
private lemma summable_norm_degeneratePolylog_term (k : ℤ) (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun n : ℕ ↦
      ‖(∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)) /
        ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_degeneratePolylog_term_le k (Nat.ceil |lam|) (Nat.le_ceil |lam|) t)
    (summable_pow_succ_mul_abs_pow (Nat.ceil |lam| + k.natAbs) ht)
private lemma prod_Ico_nat_sub_eq_neg_pow_mul_degenerateDescFactorial {lam : ℝ} (hlam : lam ≠ 0)
    (n : ℕ) : ∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam) =
      (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) := by
  have h1 : ∀ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam) = (-1 : ℝ) * (lam - (j : ℝ)) :=
    fun _ _ ↦ by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    Nat.add_sub_cancel, prod_Ico_sub_eq_pow_mul_degenerateDescFactorial hlam, ← one_div,
    ← mul_assoc, ← mul_pow, neg_one_mul]

/-- Convergent series for $\mathrm{Li}_{k, \lambda}(t)$ when $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_degeneratePolylog (k : ℤ) {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1)) (degeneratePolylog k lam t) := by
  have hsum := (summable_norm_degeneratePolylog_term k lam ht).of_norm.hasSum
  rw [← degeneratePolylog_def] at hsum
  exact hsum.congr_fun fun n ↦ by
    rw [prod_Ico_nat_sub_eq_neg_pow_mul_degenerateDescFactorial hlam]
/-- `tsum` form of `hasSum_degeneratePolylog` for $\lambda \neq 0$ and $|t| < 1$. -/
theorem degeneratePolylog_eq_tsum (k : ℤ) {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    degeneratePolylog k lam t = ∑' n : ℕ, (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
      ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1) :=
  (hasSum_degeneratePolylog k hlam ht).tsum_eq.symm

/-- Classical polylogarithm specialization $\mathrm{Li}_{k, 0}(t) =
\sum_{n=0}^{\infty} t^{n + 1} / (n + 1)^k$. -/
theorem degeneratePolylog_zero_param (k : ℤ) (t : ℝ) :
    degeneratePolylog k 0 t = ∑' n : ℕ, t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ k := by
  have hprod : ∀ n : ℕ, ∏ j ∈ Finset.Ico 1 (n + 1), (j : ℝ) = (n.factorial : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]; push_cast; ring
  rw [degeneratePolylog_def]; refine tsum_congr fun n ↦ ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [sub_zero, hprod]; field_simp [hfac]

/-- Classical limit $\lim_{\lambda \to 0} \mathrm{Li}_{k, \lambda}(t) = \mathrm{Li}_{k, 0}(t)$ on
$|t| < 1$. -/
theorem tendsto_degeneratePolylog_zero (k : ℤ) {t : ℝ} (ht : |t| < 1) :
    Filter.Tendsto (fun lam : ℝ ↦ degeneratePolylog k lam t) (𝓝 0)
      (𝓝 (degeneratePolylog k 0 t)) := by
  simp_rw [degeneratePolylog_def]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 + k.natAbs) * |t| ^ (n + 1))
    (summable_pow_succ_mul_abs_pow (1 + k.natAbs) ht) (fun n ↦ ?_) ?_
  · have hcont : Continuous (fun lam : ℝ ↦ (∏ j ∈ Finset.Ico 1 (n + 1), ((j : ℝ) - lam)) /
        ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * t ^ (n + 1)) := by fun_prop
    exact hcont.tendsto 0
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with lam hlam n
    rw [Metric.mem_closedBall, dist_zero_right] at hlam
    exact norm_degeneratePolylog_term_le k 1 (by exact_mod_cast hlam) t n

/-- Specialization $\mathrm{Li}_{1, \lambda}(t) = -\log_\lambda(1 - t)$ for $|t| < 1$. -/
theorem degeneratePolylog_one (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    degeneratePolylog 1 lam t = -degenerateLog lam (1 - t) := by
  have ht_neg : |-t| < 1 := by simpa using ht
  have hne : ∀ {mu : ℝ}, mu ≠ 0 → degeneratePolylog 1 mu t = -degenerateLog mu (1 - t) := by
    intro mu hmu
    refine (hasSum_degeneratePolylog 1 hmu ht).tsum_eq.symm.trans
      ((((hasSum_degenerateLog_one_add hmu ht_neg).neg).congr_fun fun n ↦ ?_).tsum_eq.trans
        (by rw [show (1 : ℝ) + -t = 1 - t by ring]))
    rw [Nat.factorial_succ, zpow_one]; push_cast
    have hsign : -(mu ^ n * (-t) ^ (n + 1)) = (-mu) ^ n * t ^ (n + 1) := by
      have h1 : (-t) ^ (n + 1) = -((-1 : ℝ) ^ n * t ^ (n + 1)) := by
        rw [neg_eq_neg_one_mul t, mul_pow, pow_succ (-1 : ℝ) n]; ring
      rw [h1, neg_eq_neg_one_mul mu, mul_pow]; ring
    linear_combination -degenerateDescFactorial (1 / mu) 1 (n + 1) /
      ((n.factorial : ℝ) * ((n : ℝ) + 1)) * hsign
  by_cases hlam : lam = 0
  · subst hlam
    have h1 : Filter.Tendsto (fun mu : ℝ ↦ degeneratePolylog 1 mu t) (𝓝[≠] 0)
        (𝓝 (degeneratePolylog 1 0 t)) :=
      (tendsto_degeneratePolylog_zero 1 ht).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun mu : ℝ ↦ -degenerateLog mu (1 - t)) (𝓝[≠] 0)
        (𝓝 (-degenerateLog 0 (1 - t))) := by
      rw [degenerateLog_zero_left, show (1 - t : ℝ) = 1 + -t by ring]
      exact (tendsto_degenerateLog_one_add_zero
        (by linarith [(abs_lt.mp ht).2] : -1 < -t)).neg.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with mu hmu using (hne hmu).symm))
  · exact hne hlam

/-- Cauchy-product series for $\frac{1}{1 - x} \mathrm{Li}_{p, \lambda}(x)$ on $\lambda \neq 0$,
$|x| < 1$. -/
theorem hasSum_inv_one_sub_mul_degeneratePolylog (p : ℤ) {lam x : ℝ}
    (hlam : lam ≠ 0) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 (n + 1), (-lam) ^ (k - 1) *
        degenerateDescFactorial (1 / lam) 1 k / (((k - 1).factorial : ℝ) * (k : ℝ) ^ p)) *
      x ^ (n + 1)) (1 / (1 - x) * degeneratePolylog p lam x) := by
  let f : ℕ → ℝ := fun j ↦ (-lam) ^ j * degenerateDescFactorial (1 / lam) 1 (j + 1) /
    ((j.factorial : ℝ) * ((j + 1 : ℕ) : ℝ) ^ p) * x ^ (j + 1)
  let g : ℕ → ℝ := fun l ↦ x ^ l
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    (summable_norm_degeneratePolylog_term p lam hx).congr fun j ↦ by
      dsimp only [f]; rw [prod_Ico_nat_sub_eq_neg_pow_mul_degenerateDescFactorial hlam]
  have hg_norm : Summable (fun l ↦ ‖g l‖) :=
    (hasSum_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|x|)| < 1)).summable.congr fun l ↦ by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_pow]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [(hasSum_degeneratePolylog p hlam hx).tsum_eq, (hasSum_geometric_of_abs_lt_one hx).tsum_eq,
    mul_comm, ← one_div] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
      by omega⟩)
    fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; dsimp only [f, g]
  have hexp : x ^ k * x ^ (n - (k - 1)) = x ^ (n + 1) := by
    rw [← pow_add, show k + (n - (k - 1)) = n + 1 by omega]
  rw [show k - 1 + 1 = k by omega, ← hexp]; ring
/-- `tsum` form of `hasSum_inv_one_sub_mul_degeneratePolylog`. -/
theorem tsum_inv_one_sub_mul_degeneratePolylog (p : ℤ) {lam x : ℝ}
    (hlam : lam ≠ 0) (hx : |x| < 1) :
    1 / (1 - x) * degeneratePolylog p lam x = ∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1),
      (-lam) ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k /
        (((k - 1).factorial : ℝ) * (k : ℝ) ^ p)) * x ^ (n + 1) :=
  (hasSum_inv_one_sub_mul_degeneratePolylog p hlam hx).tsum_eq.symm

end DegeneratePolylog

/-! ### 5. Non-vacuity and convention-separation witnesses -/

/-- Non-vacuity witness on $\mathbb{Q}$ and $\mathbb{R}$: verifies nontrivial evaluations of
`ordinaryBellPoly`, `kimDegenerateStirlingFirst`, and `degenerateLog`, and shows that Kim--Kim's
`kimDegenerateStirlingFirst` differs strictly from Carlitz's `degenerateStirlingFirst`. -/
theorem exists_preliminaries_witness :
    ordinaryBellPoly (2 : ℚ) 3 = 22 ∧ kimDegenerateStirlingFirst (2 : ℚ) 3 2 = 3 ∧
      degenerateStirlingFirst (2 : ℚ) 3 2 = -6 ∧
      kimDegenerateStirlingFirst (2 : ℚ) 3 2 ≠ degenerateStirlingFirst (2 : ℚ) 3 2 ∧
      degenerateLog 2 3 = 4 := by
  have hkim : kimDegenerateStirlingFirst (2 : ℚ) 3 2 = 3 := by
    simp [kimDegenerateStirlingFirst_def, Finset.sum_range_succ, Nat.signedStirlingFirst_def,
      Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hcarlitz : degenerateStirlingFirst (2 : ℚ) 3 2 = -6 := by
    simp [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def, Nat.stirlingFirst]; norm_num
  refine ⟨by simp [ordinaryBellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond]; norm_num,
    hkim, hcarlitz, by rw [hkim, hcarlitz]; norm_num, ?_⟩
  rw [degenerateLog_of_ne_zero (by norm_num)]; norm_num

end Papers.arxiv_2203_00217
