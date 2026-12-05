module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Liptaj, "Approximation by Power
   Series of Functions", arXiv:2211.13256 (v1), https://arxiv.org/abs/2211.13256. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13256.Defs
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Combinatorics.Enumerative.AssociatedStirling
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Stirling Formulas, Faà di Bruno, and Derivative-Matching Expansions

This module formalizes Section 1 of Andrej Liptaj, *Approximation by Power Series of Functions*
(`arXiv:2211.13256v1`) under standard Lean axioms:

- shift invariance of derivative matching;
- the alternating-sum formula for Stirling numbers of the second kind and Schlömilch's formula for
  signed Stirling numbers of the first kind;
- local two-sided and set-restricted Faà di Bruno formulas in incomplete Bell polynomial form;
- equivalence of Taylor and Bell coefficients and partial sums;
- local invertibility of a smooth kernel `g` with `g(0) = 0` and `g'(0) ≠ 0`;
- derivative-matching theorems for truncated (`gSeriesPartialSum`) and convergent infinite
  (`gSeriesInfinite`) expansions, plus a concrete non-vacuity witness.
-/

namespace Papers.arxiv_2211_13256

open scoped Topology
open Polynomial

public section

/-! ### 1. Shift invariance of derivative matching -/

/-- Derivative matching to all orders at `x₀` is equivalent to derivative matching at `0` after
shifting the arguments by `x₀`. -/
theorem matchesDerivsAt_shift_iff (f h : ℝ → ℝ) (x₀ : ℝ) :
    MatchesDerivsAt f h x₀ ↔
      MatchesDerivsAt (fun x ↦ f (x + x₀)) (fun x ↦ h (x + x₀)) 0 := by
  simp only [matchesDerivsAt_iff, iteratedDeriv_comp_add_const, zero_add]

/-- Derivative matching up to order `N` at `x₀` is equivalent to derivative matching up to order
`N` at `0` after shifting the arguments by `x₀`. -/
theorem matchesDerivsUpTo_shift_iff (N : ℕ) (f h : ℝ → ℝ) (x₀ : ℝ) :
    MatchesDerivsUpTo N f h x₀ ↔
      MatchesDerivsUpTo N (fun x ↦ f (x + x₀)) (fun x ↦ h (x + x₀)) 0 := by
  simp only [matchesDerivsUpTo_iff, iteratedDeriv_comp_add_const, zero_add]

/-! ### 2. Alternating-sum formula for Stirling numbers of the second kind -/

/-- Explicit alternating-sum formula for Stirling numbers of the second kind. -/
theorem stirlingSecond_eq_alternating_sum (n m : ℕ) :
    (Nat.stirlingSecond n m : ℝ) =
      ((m.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) ^ n := by
  have hR : ((m.factorial : ℝ) * (Nat.stirlingSecond n m : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ n := by
    have h := congrArg (Int.cast (R := ℝ)) (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n m)
    push_cast at h
    exact h
  have hrefl :
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) ^ n =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ n := by
    rw [← Finset.sum_range_reflect
      (fun j ↦ (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ n) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm, Nat.choose_symm hkm]
  rw [hrefl, ← hR, inv_mul_cancel_left₀ (by positivity)]

/-! ### 3. Schlömilch's formula for signed Stirling numbers of the first kind -/

/-- The Stirling polynomial `P_p(X) ∈ ℚ[X]` interpolating `k ↦ S(k + p, k)` on `ℕ`. -/
private noncomputable def stirlingPoly (p : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range (p + 1),
    C ((Nat.stirlingSecondAssoc2 (p + r) r : ℚ) / ((p + r).factorial : ℚ)) *
      (descPochhammer ℚ (p + r)).comp (X + C (p : ℚ))

private lemma natDegree_stirlingPoly_le (p : ℕ) : (stirlingPoly p).natDegree ≤ 2 * p := by
  unfold stirlingPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  calc
    (C ((Nat.stirlingSecondAssoc2 (p + r) r : ℚ) / ((p + r).factorial : ℚ)) *
        (descPochhammer ℚ (p + r)).comp (X + C (p : ℚ))).natDegree
      ≤ (C ((Nat.stirlingSecondAssoc2 (p + r) r : ℚ) / ((p + r).factorial : ℚ))).natDegree +
          ((descPochhammer ℚ (p + r)).comp (X + C (p : ℚ))).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (descPochhammer ℚ (p + r)).natDegree * (X + C (p : ℚ)).natDegree := by
        gcongr
        · simp
        · exact Polynomial.natDegree_comp_le
    _ ≤ (p + r) * 1 := by
        rw [zero_add]
        gcongr
        · exact (descPochhammer_natDegree ℚ (p + r)).le
        · exact (Polynomial.natDegree_X_add_C (p : ℚ)).le
    _ ≤ 2 * p := by omega

private lemma stirlingPoly_eval_nat (p k : ℕ) :
    (stirlingPoly p).eval (k : ℚ) = (Nat.stirlingSecond (k + p) k : ℚ) := by
  unfold stirlingPoly
  change Polynomial.evalRingHom (k : ℚ) _ = _
  rw [map_sum]
  have hsum := Nat.stirlingSecond_sub_eq_sum (n := k + p) (d := p) (Nat.le_add_left p k)
  rw [Nat.add_sub_cancel] at hsum
  rw [hsum]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  rw [show (k : ℚ) + (p : ℚ) = ((k + p : ℕ) : ℚ) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : ((p + r).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hfac]

private lemma stirlingPoly_eval_int_neg (p : ℕ) {i : ℤ} (hlo : -(p : ℤ) ≤ i) (hhi : i < 0) :
    (stirlingPoly p).eval (i : ℚ) = 0 := by
  unfold stirlingPoly
  change Polynomial.evalRingHom (i : ℚ) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  set t : ℕ := (i + (p : ℤ)).toNat
  have ht_cast : (i : ℚ) + (p : ℚ) = (t : ℚ) := by
    have : (t : ℤ) = i + (p : ℤ) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  rw [ht_cast, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : t < p + r)]
  simp

private lemma stirlingPoly_zero : stirlingPoly 0 = 1 := by
  unfold stirlingPoly
  simp [Nat.stirlingSecondAssoc2_zero_zero]

private lemma stirlingPoly_succ_diff (q : ℕ) :
    (stirlingPoly (q + 1)).comp (X + 1) - stirlingPoly (q + 1) =
      (X + 1) * (stirlingPoly q).comp (X + 1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem Nat.cast_injective fun k : ℕ ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [show (k : ℚ) + 1 = ((k + 1 : ℕ) : ℚ) by push_cast; ring,
    stirlingPoly_eval_nat, stirlingPoly_eval_nat, stirlingPoly_eval_nat]
  have hrec := Nat.stirlingSecond_succ_succ (k + q + 1) k
  rw [show k + 1 + (q + 1) = k + q + 1 + 1 by omega, show k + 1 + q = k + q + 1 by omega,
    show k + (q + 1) = k + q + 1 by omega, hrec]
  push_cast
  ring

private lemma stirlingPoly_eval_neg_eq_signedStirlingFirst (p m : ℕ) :
    (-1 : ℚ) ^ p * (stirlingPoly p).eval (-((m + p : ℕ) : ℚ)) =
      (Nat.signedStirlingFirst (m + p) m : ℚ) := by
  induction p generalizing m with
  | zero => simp [stirlingPoly_zero, Nat.signedStirlingFirst_self]
  | succ q ih =>
    induction m with
    | zero =>
      have hroot : (stirlingPoly (q + 1)).eval (-((0 + (q + 1) : ℕ) : ℚ)) = 0 := by
        simpa using stirlingPoly_eval_int_neg (q + 1) (i := -((q + 1 : ℕ) : ℤ))
          (by omega) (by omega)
      rw [hroot, mul_zero, zero_add, Nat.signedStirlingFirst_succ_zero]
      simp
    | succ m ihm =>
      have hdiff := congrArg (fun P ↦ P.eval (-((m + q + 2 : ℕ) : ℚ)))
        (stirlingPoly_succ_diff q)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hdiff
      rw [show -((m + q + 2 : ℕ) : ℚ) + 1 = -((m + q + 1 : ℕ) : ℚ) by push_cast; ring] at hdiff
      have hih := ih (m + 1)
      rw [show m + 1 + (q + 1) = m + q + 2 by omega]
      rw [show m + (q + 1) = m + q + 1 by omega] at ihm
      rw [show m + 1 + q = m + q + 1 by omega] at hih
      have hkey : (-1 : ℚ) ^ (q + 1) * (stirlingPoly (q + 1)).eval (-((m + q + 2 : ℕ) : ℚ)) =
          (-1 : ℚ) ^ (q + 1) * (stirlingPoly (q + 1)).eval (-((m + q + 1 : ℕ) : ℚ)) -
            ((m + q + 1 : ℕ) : ℚ) *
              ((-1 : ℚ) ^ q * (stirlingPoly q).eval (-((m + q + 1 : ℕ) : ℚ))) := by
        have hpow : (-1 : ℚ) ^ (q + 1) = -((-1 : ℚ) ^ q) := by ring
        linear_combination -((-1 : ℚ) ^ (q + 1)) * hdiff +
          (stirlingPoly q).eval (-((m + q + 1 : ℕ) : ℚ)) * ((m + q + 1 : ℕ) : ℚ) * hpow
      rw [hkey, ihm, hih]
      conv_rhs =>
        rw [show m + q + 2 = (m + q + 1) + 1 by omega, Nat.signedStirlingFirst_succ_succ]
      push_cast
      ring

private lemma prod_Icc_nat_mul_factorial {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∏ u ∈ Finset.Icc a b, (u : ℚ)) * ((a - 1).factorial : ℚ) = (b.factorial : ℚ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    have hsucc : (a - 1) + 1 = a := by omega
    conv_rhs => rw [← hsucc, Nat.factorial_succ]
    push_cast
    rw [show ((a - 1 : ℕ) : ℚ) + 1 = (a : ℚ) by exact_mod_cast hsucc]
  | succ b hab ih =>
    rw [Finset.prod_Icc_succ_top (by omega : a ≤ b + 1), mul_right_comm, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_Icc_one_eq_factorial (k : ℕ) :
    ∏ u ∈ Finset.Icc 1 k, (u : ℚ) = (k.factorial : ℚ) := by
  cases k with
  | zero => simp
  | succ k =>
    simpa using prod_Icc_nat_mul_factorial (a := 1) (b := k + 1) le_rfl (Nat.succ_pos k)

private lemma prod_int_Icc_erase_neg_sub (n p j : ℕ) (hm : 1 ≤ n - p) (hjp : j ≤ p) :
    ∏ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).erase (j : ℤ), (-(n : ℚ) - (t : ℚ)) =
      ((n + p).factorial : ℚ) / (((n - p - 1).factorial : ℚ) * ((n + j : ℕ) : ℚ)) := by
  have hS : (j : ℤ) ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmul := Finset.mul_prod_erase (Finset.Icc (-(p : ℤ)) (p : ℤ))
    (fun t : ℤ ↦ -(n : ℚ) - (t : ℚ)) hS
  have hprod_all : ∏ t ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (-(n : ℚ) - (t : ℚ)) =
      -(((n + p).factorial : ℚ) / ((n - p - 1).factorial : ℚ)) := by
    have hcard : (Finset.Icc (-(p : ℤ)) (p : ℤ)).card = 2 * p + 1 := by
      rw [Int.card_Icc]; omega
    have hsign : ∏ t ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (-(n : ℚ) - (t : ℚ)) =
        (-1 : ℚ) ^ (2 * p + 1) * ∏ t ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), ((n : ℚ) + (t : ℚ)) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ ↦ by ring
    rw [hsign, show (-1 : ℚ) ^ (2 * p + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, neg_one_mul]
    congr 1
    have hbij : ∏ t ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), ((n : ℚ) + (t : ℚ)) =
        ∏ u ∈ Finset.Icc (n - p) (n + p), (u : ℚ) := by
      refine Finset.prod_bij (fun t _ ↦ ((n : ℤ) + t).toNat) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro u hu; rw [Finset.mem_Icc] at hu
        exact ⟨(u : ℤ) - (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Icc] at ht
        have : (((n : ℤ) + t).toNat : ℤ) = (n : ℤ) + t := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this.symm
    rw [hbij]
    exact eq_div_of_mul_eq (by positivity) (prod_Icc_nat_mul_factorial hm (by omega))
  simp only [Int.cast_natCast] at hmul
  rw [hprod_all, show -(n : ℚ) - (j : ℚ) = -((n + j : ℕ) : ℚ) by push_cast; ring] at hmul
  have hne_fac : ((n - p - 1).factorial : ℚ) ≠ 0 := by positivity
  have hne_nj : ((n + j : ℕ) : ℚ) ≠ 0 := by
    have : 0 < n + j := by omega
    positivity
  have hcancel : ((n + j : ℕ) : ℚ) *
      ∏ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).erase (j : ℤ), (-(n : ℚ) - (t : ℚ)) =
      ((n + p).factorial : ℚ) / ((n - p - 1).factorial : ℚ) := by
    linarith
  field_simp [hne_fac, hne_nj]
  linarith [mul_comm (((n - p - 1).factorial : ℚ)) (((n + j : ℕ) : ℚ)),
    (mul_div_cancel₀ (((n + p).factorial : ℚ)) hne_fac).symm,
    congrArg (· * ((n - p - 1).factorial : ℚ)) hcancel]

private lemma prod_int_Icc_erase_sub (p j : ℕ) (hjp : j ≤ p) :
    ∏ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).erase (j : ℤ), ((j : ℚ) - (t : ℚ)) =
      (-1 : ℚ) ^ (p - j) * ((p + j).factorial : ℚ) * ((p - j).factorial : ℚ) := by
  have hsplit : (Finset.Icc (-(p : ℤ)) (p : ℤ)).erase (j : ℤ) =
      Finset.Ico (-(p : ℤ)) (j : ℤ) ∪ Finset.Ioc (j : ℤ) (p : ℤ) := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico (-(p : ℤ)) (j : ℤ)) (Finset.Ioc (j : ℤ) (p : ℤ)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_Ico] at ht1; rw [Finset.mem_Ioc] at ht2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ t ∈ Finset.Ico (-(p : ℤ)) (j : ℤ), ((j : ℚ) - (t : ℚ)) =
      ((p + j).factorial : ℚ) := by
    rw [← prod_Icc_one_eq_factorial (p + j)]
    refine Finset.prod_bij (fun t _ ↦ ((j : ℤ) - t).toNat) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_Icc]; omega
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro u hu; rw [Finset.mem_Icc] at hu
      exact ⟨(j : ℤ) - (u : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht
      have : (((j : ℤ) - t).toNat : ℤ) = (j : ℤ) - t := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this.symm
  have hright : ∏ t ∈ Finset.Ioc (j : ℤ) (p : ℤ), ((j : ℚ) - (t : ℚ)) =
      (-1 : ℚ) ^ (p - j) * ((p - j).factorial : ℚ) := by
    have hcard : (Finset.Ioc (j : ℤ) (p : ℤ)).card = p - j := by rw [Int.card_Ioc]; omega
    have hsign : ∏ t ∈ Finset.Ioc (j : ℤ) (p : ℤ), ((j : ℚ) - (t : ℚ)) =
        (-1 : ℚ) ^ (p - j) * ∏ t ∈ Finset.Ioc (j : ℤ) (p : ℤ), ((t : ℚ) - (j : ℚ)) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ ↦ by ring
    rw [hsign, ← prod_Icc_one_eq_factorial (p - j)]
    congr 1
    refine Finset.prod_bij (fun t _ ↦ (t - (j : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ioc] at ht; rw [Finset.mem_Icc]; omega
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Ioc] at ht₁ ht₂; omega
    · intro u hu; rw [Finset.mem_Icc] at hu
      exact ⟨(u : ℤ) + (j : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ioc] at ht
      have : ((t - (j : ℤ)).toNat : ℤ) = t - (j : ℤ) := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this.symm
  rw [hleft, hright]
  ring

/-- Schlömilch's explicit formula expressing signed Stirling numbers of the first kind in terms
of Stirling numbers of the second kind. -/
theorem signedStirlingFirst_eq_schlomilch {n m : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) :
    (Nat.signedStirlingFirst n m : ℤ) =
      ∑ j ∈ Finset.range (n - m + 1),
        (-1 : ℤ) ^ j * (((n - 1 + j).choose (n - m + j) : ℕ) : ℤ) *
          (((2 * n - m).choose (n - m - j) : ℕ) : ℤ) *
          (Nat.stirlingSecond (n - m + j) j : ℤ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hn' : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn', Nat.signedStirlingFirst_succ_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.sub_zero, add_zero, hn', Nat.stirlingSecond_succ_zero]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 + j < n - 0 + j)]
      simp
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set p : ℕ := n - m
  have hn_eq : m + p = n := Nat.add_sub_of_le hmn
  suffices hQ : (Nat.signedStirlingFirst n m : ℚ) =
      ∑ j ∈ Finset.range (p + 1),
        (-1 : ℚ) ^ j * (((n - 1 + j).choose (p + j) : ℕ) : ℚ) *
          (((2 * n - m).choose (p - j) : ℕ) : ℚ) *
          (Nat.stirlingSecond (p + j) j : ℚ) by
    exact_mod_cast hQ
  rw [← hn_eq, ← stirlingPoly_eval_neg_eq_signedStirlingFirst p m, hn_eq]
  set S : Finset ℤ := Finset.Icc (-(p : ℤ)) (p : ℤ)
  have hcardS : S.card = 2 * p + 1 := by simp only [S, Int.card_Icc]; omega
  have hdeg : (stirlingPoly p).degree < (S.card : WithBot ℕ) :=
    calc
      (stirlingPoly p).degree ≤ (stirlingPoly p).natDegree := Polynomial.degree_le_natDegree
      _ ≤ (2 * p : ℕ) := Nat.cast_le.mpr (natDegree_stirlingPoly_le p)
      _ < (S.card : WithBot ℕ) := by rw [hcardS]; exact_mod_cast Nat.lt_succ_self (2 * p)
  have hinj : Set.InjOn (fun i : ℤ ↦ (i : ℚ)) S := fun _ _ _ _ h ↦ Int.cast_injective h
  rw [Lagrange.eq_interpolate (v := fun i : ℤ ↦ (i : ℚ)) hinj hdeg, Lagrange.interpolate_eq_sum]
  change (-1 : ℚ) ^ p * Polynomial.evalRingHom (-(n : ℚ)) _ = _
  rw [map_sum, Finset.mul_sum]
  have hsplit : S = Finset.Ico (-(p : ℤ)) 0 ∪ Finset.Icc 0 (p : ℤ) := by
    ext t; simp only [S, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico (-(p : ℤ)) 0) (Finset.Icc 0 (p : ℤ)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega
  conv_lhs => arg 1; rw [hsplit]
  rw [Finset.sum_union hdisj]
  have hneg_zero : ∑ i ∈ Finset.Ico (-(p : ℤ)) 0,
      (-1 : ℚ) ^ p * Polynomial.evalRingHom (-(n : ℚ))
        (C ((stirlingPoly p).eval (i : ℚ) /
            ∏ t ∈ S.erase i, ((i : ℚ) - (t : ℚ))) *
          ∏ t ∈ S.erase i, (X - C (t : ℚ))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [stirlingPoly_eval_int_neg p hi.1 hi.2]
    simp
  rw [hneg_zero, zero_add]
  refine Finset.sum_bij (fun i _ ↦ i.toNat) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    set j : ℕ := i.toNat
    have hij : (j : ℤ) = i := Int.toNat_of_nonneg hi.1
    have hjp : j ≤ p := by omega
    rw [← hij]
    simp only [Int.cast_natCast, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [stirlingPoly_eval_nat p j, prod_int_Icc_erase_neg_sub n p j (by omega) hjp,
      prod_int_Icc_erase_sub p j hjp]
    have hchoose1 : ((n - 1 + j).choose (p + j) : ℚ) * ((p + j).factorial : ℚ) *
        ((m - 1).factorial : ℚ) = ((n - 1 + j).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : p + j ≤ n - 1 + j)
      rw [show n - 1 + j - (p + j) = m - 1 by omega] at h
      exact_mod_cast h
    have hchoose2 : ((2 * n - m).choose (p - j) : ℚ) * ((p - j).factorial : ℚ) *
        ((n + j).factorial : ℚ) = ((2 * n - m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : p - j ≤ 2 * n - m)
      rw [show 2 * n - m - (p - j) = n + j by omega] at h
      exact_mod_cast h
    have hfac_nj : ((n + j).factorial : ℚ) = ((n + j : ℕ) : ℚ) * ((n - 1 + j).factorial : ℚ) := by
      have hsucc : (n - 1 + j) + 1 = n + j := by omega
      have hnat : (n + j).factorial = (n + j) * (n - 1 + j).factorial := by
        conv_lhs => rw [← hsucc, Nat.factorial_succ, hsucc]
      exact_mod_cast hnat
    rw [show n - p - 1 = m - 1 by omega, show j + p = p + j by omega]
    have hsign : (-1 : ℚ) ^ p = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (p - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjp]
    have hne1 : (-1 : ℚ) ^ (p - j) ≠ 0 := by positivity
    have hne2 : ((p + j).factorial : ℚ) ≠ 0 := by positivity
    have hne3 : ((p - j).factorial : ℚ) ≠ 0 := by positivity
    have hne4 : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
    have hne5 : ((n + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne6 : ((n - 1 + j).factorial : ℚ) ≠ 0 := by positivity
    have hcomb : ((n + p).factorial : ℚ) =
        (((n - 1 + j).choose (p + j) : ℕ) : ℚ) * (((2 * n - m).choose (p - j) : ℕ) : ℚ) *
          ((p + j).factorial : ℚ) * ((p - j).factorial : ℚ) *
          ((m - 1).factorial : ℚ) * ((n + j : ℕ) : ℚ) := by
      rw [show n + p = 2 * n - m by omega]
      apply mul_right_cancel₀ hne6
      calc
        ((2 * n - m).factorial : ℚ) * ((n - 1 + j).factorial : ℚ)
          = (((2 * n - m).choose (p - j) : ℚ) * ((p - j).factorial : ℚ) *
              ((n + j).factorial : ℚ)) * ((n - 1 + j).factorial : ℚ) := by rw [hchoose2]
        _ = (((2 * n - m).choose (p - j) : ℚ) * ((p - j).factorial : ℚ) *
              (((n + j : ℕ) : ℚ) * ((n - 1 + j).factorial : ℚ))) *
              (((n - 1 + j).choose (p + j) : ℚ) * ((p + j).factorial : ℚ) *
                ((m - 1).factorial : ℚ)) := by rw [hfac_nj, ← hchoose1]
        _ = _ := by ring
    rw [hsign, hcomb]
    field_simp [hne1, hne2, hne3, hne4, hne5]

/-! ### 4. Local Faà di Bruno formula in Bell polynomial form -/

/-- Set-restricted local Faà di Bruno formula in incomplete Bell polynomial form. -/
theorem iteratedDerivWithin_comp_eq_sum_incompleteBellPoly {n : ℕ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {f h : ℝ → ℝ} {x : ℝ} (hxs : x ∈ s)
    (hf : ContDiffAt ℝ n f (h x)) (hh : ContDiffWithinAt ℝ n h s x) :
    iteratedDerivWithin n (f ∘ h) s x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f (h x) *
          Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDerivWithin j h s x) := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [iteratedDerivWithin_succ']
      have hf_ev : ∀ᶠ y in 𝓝 (h x), DifferentiableAt ℝ f y := by
        have h1 : ContDiffAt ℝ (1 : ℕ) f (h x) := hf.of_le (by exact_mod_cast Nat.succ_pos n)
        filter_upwards [h1.eventually (by simp)] with y hy
        exact hy.differentiableAt (by simp)
      have hh_ev : ∀ᶠ y in 𝓝[s] x, DifferentiableWithinAt ℝ h s y := by
        have h1 : ContDiffWithinAt ℝ (1 : ℕ) h s x := hh.of_le (by exact_mod_cast Nat.succ_pos n)
        have hev := h1.eventually (by simp)
        rw [Set.insert_eq_of_mem hxs] at hev
        filter_upwards [hev] with y hy
        exact hy.differentiableWithinAt (by simp)
      have hderiv_ev : derivWithin (f ∘ h) s =ᶠ[𝓝[s] x]
          fun y ↦ derivWithin h s y * (deriv f ∘ h) y := by
        filter_upwards [hh.continuousWithinAt.tendsto.eventually hf_ev, hh_ev,
          self_mem_nhdsWithin] with y hfy hhy hys
        rw [derivWithin_comp y (hfy.differentiableWithinAt (s := Set.univ)) hhy
          (Set.mapsTo_univ h s), derivWithin_univ, Function.comp_apply, mul_comm]
      rw [hderiv_ev.iteratedDerivWithin_eq (hderiv_ev.self_of_nhdsWithin hxs)]
      have hdh : ContDiffWithinAt ℝ n (derivWithin h s) s x :=
        hh.derivWithin hs (by exact_mod_cast le_rfl) hxs
      have hdf : ContDiffAt ℝ n (deriv f) (h x) := hf.derivWithin (by exact_mod_cast le_rfl)
      have hdfh : ContDiffWithinAt ℝ n (deriv f ∘ h) s x :=
        hdf.comp_contDiffWithinAt x (hh.of_le (by exact_mod_cast Nat.le_succ n))
      change iteratedDerivWithin n (derivWithin h s * (deriv f ∘ h)) s x = _
      rw [iteratedDerivWithin_mul hxs hs hdh hdfh]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDerivWithin j (derivWithin h s) s x *
              iteratedDerivWithin (n - j) (deriv f ∘ h) s x =
            ∑ k ∈ Finset.range (n + 1),
              iteratedDeriv (k + 1) f (h x) *
                ((n.choose j : ℝ) * iteratedDerivWithin (j + 1) h s x *
                  Combinatorics.incompleteBellPoly (n - j) k
                    (fun m ↦ iteratedDerivWithin m h s x)) := by
        intro j hj
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← iteratedDerivWithin_succ',
          ih (n - j) (by omega) (hdf.of_le (by exact_mod_cast Nat.sub_le n j))
            (hh.of_le (by exact_mod_cast (Nat.sub_le n j).trans (Nat.le_succ n)))]
        have hext :
            ∑ k ∈ Finset.range (n - j + 1),
              iteratedDeriv k (deriv f) (h x) *
                Combinatorics.incompleteBellPoly (n - j) k (fun m ↦ iteratedDerivWithin m h s x) =
            ∑ k ∈ Finset.range (n + 1),
              iteratedDeriv (k + 1) f (h x) *
                Combinatorics.incompleteBellPoly (n - j) k
                  (fun m ↦ iteratedDerivWithin m h s x) := by
          have hstep :
              ∑ k ∈ Finset.range (n - j + 1),
                iteratedDeriv k (deriv f) (h x) *
                  Combinatorics.incompleteBellPoly (n - j) k
                    (fun m ↦ iteratedDerivWithin m h s x) =
              ∑ k ∈ Finset.range (n - j + 1),
                iteratedDeriv (k + 1) f (h x) *
                  Combinatorics.incompleteBellPoly (n - j) k
                    (fun m ↦ iteratedDerivWithin m h s x) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [← iteratedDeriv_succ']
          rw [hstep]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
          have hlt : n - j < k := by rw [Finset.mem_range] at hk; omega
          rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hlt, mul_zero]
        rw [hext, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_range_succ' _ (n + 1),
        Combinatorics.incompleteBellPoly_succ_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, Combinatorics.incompleteBellPoly_succ_succ]

/-- Local two-sided Faà di Bruno formula in incomplete Bell polynomial form. -/
theorem iteratedDeriv_comp_eq_sum_incompleteBellPoly {n : ℕ} {f h : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f (h x)) (hh : ContDiffAt ℝ n h x) :
    iteratedDeriv n (f ∘ h) x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f (h x) *
          Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDeriv j h x) := by
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_comp_eq_sum_incompleteBellPoly uniqueDiffOn_univ (Set.mem_univ x)
      hf hh.contDiffWithinAt

/-! ### 5. Coefficient and partial-sum equivalences -/

/-- The Taylor coefficient of `f ∘ gInv` at `0` coincides with the incomplete Bell polynomial
coefficient whenever `f` and `gInv` are `C^n` at `0` with `gInv 0 = 0`. -/
theorem gSeriesCoeff_eq_bellCoeff {n : ℕ} {f gInv : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f 0) (hgInv : ContDiffAt ℝ n gInv 0) (h0 : gInv 0 = 0) :
    gSeriesCoeff f gInv n = bellCoeff f gInv n := by
  rw [gSeriesCoeff_def, bellCoeff_def]
  congr 1
  simpa [h0] using iteratedDeriv_comp_eq_sum_incompleteBellPoly (h0.symm ▸ hf) hgInv

/-- Rewriting the isolated-constant partial sum `gSeriesPartialSum` as a uniform sum over
`Finset.range (N + 1)` using `bellCoeff`. -/
theorem gSeriesPartialSum_eq_sum_bellCoeff (f g gInv : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g gInv N x =
      ∑ n ∈ Finset.range (N + 1), bellCoeff f gInv n * (g x) ^ n := by
  rw [gSeriesPartialSum_def, Finset.sum_range_succ']
  conv_rhs => rw [add_comm]
  congr 1
  · simp [bellCoeff_def]
  · symm
    refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _
      rw [bellCoeff_def]
      congr 2
      rw [Finset.sum_range_succ', Combinatorics.incompleteBellPoly_succ_zero, mul_zero, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl

/-- Rewriting `gSeriesPartialSum` as a uniform sum using the Taylor coefficients `gSeriesCoeff`. -/
theorem gSeriesPartialSum_eq_sum_gSeriesCoeff {N : ℕ} {f g gInv : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hgInv : ContDiffAt ℝ N gInv 0) (h0 : gInv 0 = 0) (x : ℝ) :
    gSeriesPartialSum f g gInv N x =
      ∑ n ∈ Finset.range (N + 1), gSeriesCoeff f gInv n * (g x) ^ n := by
  rw [gSeriesPartialSum_eq_sum_bellCoeff]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [gSeriesCoeff_eq_bellCoeff (hf.of_le (by exact_mod_cast hnN))
    (hgInv.of_le (by exact_mod_cast hnN)) h0]

/-! ### 6. Local invertibility of a kernel with nonzero derivative at `0` -/

/-- A `C^N` function `g` with `N ≥ 1`, `g(0) = 0`, and `g'(0) ≠ 0` admits a `C^N` local inverse
fixing `0`. -/
theorem exists_local_inverse_of_deriv_ne_zero {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ N g 0) (hg0 : g 0 = 0) (hg' : deriv g 0 ≠ 0) :
    ∃ gInv : ℝ → ℝ, ContDiffAt ℝ N gInv 0 ∧ gInv 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, gInv (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (gInv y) = y) := by
  have hN0_nat : N ≠ 0 := by omega
  have hdiff : DifferentiableAt ℝ g 0 := hg.differentiableAt (by exact_mod_cast hN0_nat)
  let u : ℝˣ := Units.mk0 (deriv g 0) hg'
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ u
  have hf' : HasFDerivAt g (f' : ℝ →L[ℝ] ℝ) 0 := by
    convert hdiff.hasDerivAt.hasFDerivAt using 1
    ext
    simp [f', u]
  have hN0 : ((N : ℕ) : WithTop ℕ∞) ≠ 0 := by
    intro h
    exact hN0_nat (by exact_mod_cast h)
  refine ⟨hg.localInverse hf' hN0, ?_, ?_, ?_, ?_⟩
  · simpa [hg0] using hg.to_localInverse hf' hN0
  · simpa [hg0] using hg.localInverse_apply_image hf' hN0
  · exact (hg.hasStrictFDerivAt hf' hN0).eventually_left_inverse
  · have h := (hg.hasStrictFDerivAt hf' hN0).eventually_right_inverse
    rw [hg0] at h
    exact h

/-! ### 7. Main derivative-matching theorems -/

/-- General composition transfer: if `P` agrees with `f ∘ gInv` up to `n`-th derivative at `0`,
and `gInv ∘ g = id` near `0` within `s`, then `P ∘ g` matches `f` up to `n`-th derivative within
`s` at `0`. -/
private lemma iteratedDerivWithin_eq_of_comp_matching {n : ℕ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (h0s : (0 : ℝ) ∈ s) {f g gInv P : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffWithinAt ℝ n g s 0)
    (hgInv : ContDiffAt ℝ n gInv 0) (hP : ContDiffAt ℝ n P 0)
    (hg0 : g 0 = 0) (hgInv0 : gInv 0 = 0)
    (hcomp : ∀ᶠ x in 𝓝[s] 0, gInv (g x) = x)
    (hmatch : ∀ k ≤ n, iteratedDeriv k P 0 = iteratedDeriv k (f ∘ gInv) 0) :
    iteratedDerivWithin n f s 0 = iteratedDerivWithin n (P ∘ g) s 0 := by
  have hev : f =ᶠ[𝓝[s] 0] (f ∘ gInv) ∘ g := by
    filter_upwards [hcomp] with x hx
    simp [Function.comp_apply, hx]
  rw [hev.iteratedDerivWithin_eq (by simp [hg0, hgInv0])]
  have hfgInv : ContDiffAt ℝ n (f ∘ gInv) 0 := (hgInv0.symm ▸ hf).comp 0 hgInv
  rw [iteratedDerivWithin_comp_eq_sum_incompleteBellPoly hs h0s (hg0.symm ▸ hfgInv) hg,
    iteratedDerivWithin_comp_eq_sum_incompleteBellPoly hs h0s (hg0.symm ▸ hP) hg]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hg0, hmatch k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- One-sided / set-restricted derivative matching up to order `N` for the truncated `N`-term
expansion `gSeriesPartialSum`. -/
theorem matchesDerivsWithinUpTo_gSeriesPartialSum {N : ℕ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (h0s : (0 : ℝ) ∈ s) {f g gInv : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffWithinAt ℝ N g s 0)
    (hgInv : ContDiffAt ℝ N gInv 0) (hg0 : g 0 = 0) (hgInv0 : gInv 0 = 0)
    (hcomp : ∀ᶠ x in 𝓝[s] 0, gInv (g x) = x) :
    MatchesDerivsWithinUpTo N s f (gSeriesPartialSum f g gInv N) 0 := by
  rw [matchesDerivsWithinUpTo_iff]
  let Q : ℝ[X] := ∑ k ∈ Finset.range (N + 1), C (gSeriesCoeff f gInv k) * X ^ k
  have hQeval : ∀ y : ℝ, Q.eval y = ∑ k ∈ Finset.range (N + 1), gSeriesCoeff f gInv k * y ^ k := by
    intro y
    change Polynomial.evalRingHom y Q = _
    simp [Q, map_sum]
  have hQcont : ContDiff ℝ ⊤ (fun y : ℝ ↦ Q.eval y) := by
    simp_rw [hQeval]
    exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)
  have hEq : gSeriesPartialSum f g gInv N = (fun y ↦ Q.eval y) ∘ g := by
    ext x
    rw [gSeriesPartialSum_eq_sum_gSeriesCoeff hf hgInv hgInv0 x, Function.comp_apply, hQeval]
  rw [hEq]
  intro n hnN
  refine iteratedDerivWithin_eq_of_comp_matching hs h0s
    (hf.of_le (by exact_mod_cast hnN)) (hg.of_le (by exact_mod_cast hnN))
    (hgInv.of_le (by exact_mod_cast hnN)) (hQcont.contDiffAt.of_le le_top)
    hg0 hgInv0 hcomp ?_
  intro k hkn
  have hkN : k ≤ N := hkn.trans hnN
  rw [Polynomial.iteratedDeriv_eval_zero]
  have hcoeff : Q.coeff k = gSeriesCoeff f gInv k := by
    change Polynomial.lcoeff ℝ k Q = _
    simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) k]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)]
  rw [hcoeff, gSeriesCoeff_def, mul_inv_cancel_left₀ (by positivity)]

/-- Two-sided derivative matching up to order `N` for the truncated `N`-term expansion
`gSeriesPartialSum`. -/
theorem matchesDerivsUpTo_gSeriesPartialSum {N : ℕ} {f g gInv : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0) (hgInv : ContDiffAt ℝ N gInv 0)
    (hg0 : g 0 = 0) (hgInv0 : gInv 0 = 0) (hcomp : ∀ᶠ x in 𝓝 0, gInv (g x) = x) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g gInv N) 0 := by
  have h := matchesDerivsWithinUpTo_gSeriesPartialSum uniqueDiffOn_univ (Set.mem_univ (0 : ℝ))
    hf hg.contDiffWithinAt hgInv hg0 hgInv0 (by simpa [nhdsWithin_univ] using hcomp)
  simpa only [matchesDerivsUpTo_iff, matchesDerivsWithinUpTo_iff, iteratedDerivWithin_univ] using h

/-- All-orders derivative matching at `0` for the convergent infinite `g`-power series
`gSeriesInfinite`. -/
theorem matchesDerivsAt_gSeriesInfinite {f g gInv : ℝ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f 0) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g 0)
    (hgInv : ContDiffAt ℝ (⊤ : ℕ∞) gInv 0) (hg0 : g 0 = 0) (hgInv0 : gInv 0 = 0)
    (hcomp : ∀ᶠ x in 𝓝 0, gInv (g x) = x) {r : ℝ} (hr : 0 < r)
    (hsumm : Summable (fun n : ℕ ↦ ‖gSeriesCoeff f gInv n‖ * r ^ n)) :
    MatchesDerivsAt f (gSeriesInfinite f g gInv) 0 := by
  rw [matchesDerivsAt_iff]
  set c : ℕ → ℝ := gSeriesCoeff f gInv
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : 0 < p.radius := by
    let rNN : NNReal := ⟨r, hr.le⟩
    have hbound : ∀ n : ℕ, ‖p n‖ * (rNN : ℝ) ^ n ≤ ∑' k : ℕ, ‖c k‖ * r ^ k := by
      intro n
      rw [show ‖p n‖ = ‖c n‖ from FormalMultilinearSeries.ofScalars_norm ℝ c n]
      exact hsumm.le_tsum n fun k _ ↦ by positivity
    have hle : (rNN : ENNReal) ≤ p.radius :=
      FormalMultilinearSeries.le_radius_of_bound p (∑' k : ℕ, ‖c k‖ * r ^ k) hbound
    exact (ENNReal.coe_pos.mpr hr).trans_le hle
  have hEq : gSeriesInfinite f g gInv = (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) ∘ g := by
    ext x
    rw [gSeriesInfinite_def, Function.comp_apply, FormalMultilinearSeries.ofScalars_sum_eq]
    simp [c]
  have hAnal : AnalyticAt ℝ (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) 0 :=
    (p.hasFPowerSeriesOnBall hrad).hasFPowerSeriesAt.analyticAt
  rw [hEq]
  intro n
  have h := iteratedDerivWithin_eq_of_comp_matching (n := n) uniqueDiffOn_univ
    (Set.mem_univ (0 : ℝ)) (hf.of_le (by simp)) (hg.of_le (by simp)).contDiffWithinAt
    (hgInv.of_le (by simp)) hAnal.contDiffAt hg0 hgInv0 (by simpa [nhdsWithin_univ] using hcomp)
    (fun k _ ↦ by
      rw [FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad k]
      simp only [c, gSeriesCoeff_def]
      rw [mul_inv_cancel_left₀ (by positivity)])
  simpa only [iteratedDerivWithin_univ] using h

/-! ### 8. Non-vacuity witness -/

/-- Concrete non-vacuity witness instantiating the truncated, one-sided, and infinite
derivative-matching theorems on `g1(x) = log(x + 1)` and `g1Inv(x) = exp(x) - 1`. -/
theorem exists_gSeries_matchesDerivs_witness :
    MatchesDerivsUpTo 3 Real.exp (gSeriesPartialSum Real.exp g1 g1Inv 3) 0 ∧
      MatchesDerivsWithinUpTo 3 (Set.Ici 0) Real.exp (gSeriesPartialSum Real.exp g1 g1Inv 3) 0 ∧
      MatchesDerivsAt (fun x ↦ x + 1) (gSeriesInfinite (fun x ↦ x + 1) g1 g1Inv) 0 := by
  have hg1_eq : g1 = fun x ↦ Real.log (x + 1) := funext g1_apply
  have hg1Inv_eq : g1Inv = fun x ↦ Real.exp x - 1 := funext g1Inv_apply
  have hg1 : ContDiffAt ℝ (⊤ : ℕ∞) g1 0 := by
    rw [hg1_eq]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x + 1) 0 := contDiffAt_id.add contDiffAt_const
    exact (Real.contDiffAt_log.mpr (by norm_num : (0 : ℝ) + 1 ≠ 0)).comp 0 h1
  have hg1Inv : ContDiffAt ℝ (⊤ : ℕ∞) g1Inv 0 := by
    rw [hg1Inv_eq]
    exact (Real.contDiff_exp.contDiffAt.of_le le_top).sub contDiffAt_const
  have hg0 : g1 0 = 0 := by simp
  have hgInv0 : g1Inv 0 = 0 := by simp
  have hcomp : ∀ᶠ x in 𝓝 (0 : ℝ), g1Inv (g1 x) = x := by
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < x + 1 :=
      (continuousAt_id.add continuousAt_const).eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hpos] with x hx
    simp [Real.exp_log hx]
  refine ⟨?_, ?_, ?_⟩
  · exact matchesDerivsUpTo_gSeriesPartialSum (Real.contDiff_exp.contDiffAt.of_le le_top)
      (hg1.of_le (by simp)) (hg1Inv.of_le (by simp)) hg0 hgInv0 hcomp
  · exact matchesDerivsWithinUpTo_gSeriesPartialSum (uniqueDiffOn_Ici 0)
      (by simp : (0 : ℝ) ∈ Set.Ici 0) (Real.contDiff_exp.contDiffAt.of_le le_top)
      (hg1.of_le (by simp)).contDiffWithinAt (hg1Inv.of_le (by simp)) hg0 hgInv0
      (nhdsWithin_le_nhds hcomp)
  · have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x + 1) 0 := contDiffAt_id.add contDiffAt_const
    have hexp_deriv : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    have hsumm : Summable (fun n : ℕ ↦ ‖gSeriesCoeff (fun x ↦ x + 1) g1Inv n‖ * (1 : ℝ) ^ n) := by
      have hcoeff : ∀ n : ℕ, gSeriesCoeff (fun x ↦ x + 1) g1Inv n = ((n.factorial : ℝ)⁻¹) := by
        intro n
        rw [gSeriesCoeff_def]
        have hfeq : ((fun x : ℝ ↦ x + 1) ∘ g1Inv) = Real.exp := by
          ext y; simp [Function.comp_apply]
        rw [hfeq, hexp_deriv]
        simp
      have hfun : (fun n : ℕ ↦ ‖gSeriesCoeff (fun x ↦ x + 1) g1Inv n‖ * (1 : ℝ) ^ n) =
          fun n : ℕ ↦ (1 : ℝ) ^ n / (n.factorial : ℝ) := by
        ext n
        rw [hcoeff, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_pow, mul_one, one_div]
      rw [hfun]
      exact Real.summable_pow_div_factorial (1 : ℝ)
    exact matchesDerivsAt_gSeriesInfinite hlin hg1 hg1Inv hg0 hgInv0 hcomp one_pos hsumm

end

end Papers.arxiv_2211_13256
