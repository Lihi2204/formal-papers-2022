module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Statistics
   on bargraphs of inversion sequences of permutations", arXiv:2203.07532,
   https://arxiv.org/abs/2203.07532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2203_07532.LevelDescentAscent

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel-Method Ordinary Generating Function for Levels, Descents, and Ascents (Section 3)

This module formalizes Theorem 3.10 (`\label{Bneqn}`, `\label{Bxveq}`, `\label{ogf}`) from
Section 3 of Mansour and Shattuck (`arXiv:2203.07532`, lines 439--469):

1. **Shifted univariate polynomials (`\label{Bneqn}`)**: `ldaShiftedPoly`
   $B_n(v) = \sum_{i=1}^n b_{n,i}(p, q, r) v^{i-1}$, boundary recurrence `ldaShiftedPoly_succ_zero`,
   and shifted three-term recurrence `ldaShiftedPoly_succ_eq`.
2. **Formal bivariate OGF and kernel functional equation (`\label{Bxveq}`)**:
   `ldaOgfSeries`, `ldaOgfSubst`, `ldaOgfSubst_functional_eq`, `ldaOgfSeries_functional_eq`,
   and boundary equation `ldaOgfSeries_zero_eq`.
3. **Kernel method iteration and coefficient-wise series expansion (`\label{ogf}`)**:
   rational kernel `kernelRhoSeries`, iterated argument `kernelIterArg`, iterated factor
   `kernelIterSeries`, single-step kernel identity `ldaOgfSeries_one_kernel_eq`, finite $N$-step
   iteration `ldaOgfSeries_one_iter_eq`, and coefficient-wise convergence
   `hasSum_coeff_ldaOgfSeries_one` for $|r| < |q|$.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset Filter Topology

section KernelOrdinaryGF

/-- Shifted polynomial $B_n(v) = \sum_{i=1}^n b_{n,i}(p, q, r) v^{i-1}$ (Section 3, line 439). -/
def ldaShiftedPoly (R : Type*) [CommRing R] (n : ℕ) (v p q r : R) : R :=
  ∑ i ∈ Finset.Icc 1 n, ldaRefinedPoly R n i p q r * v ^ (i - 1)

@[simp, grind =]
theorem ldaShiftedPoly_zero (R : Type*) [CommRing R] (v p q r : R) :
    ldaShiftedPoly R 0 v p q r = 0 := by simp [ldaShiftedPoly]

@[simp, grind =]
theorem ldaShiftedPoly_one (R : Type*) [CommRing R] (v p q r : R) :
    ldaShiftedPoly R 1 v p q r = 1 := by simp [ldaShiftedPoly]

/-- Relation $v B_n(v) = b_n(v)$ over any commutative ring `R`. -/
theorem mul_ldaShiftedPoly_eq_ldaPoly (R : Type*) [CommRing R] (n : ℕ) (v p q r : R) :
    v * ldaShiftedPoly R n v p q r = ldaPoly R n v p q r := by
  rw [ldaShiftedPoly, ldaPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hexp : i = (i - 1) + 1 := by omega
  calc v * (ldaRefinedPoly R n i p q r * v ^ (i - 1))
      = ldaRefinedPoly R n i p q r * (v ^ (i - 1) * v) := by ring
    _ = ldaRefinedPoly R n i p q r * v ^ i := by rw [← pow_succ, ← hexp]

@[simp, grind =]
theorem ldaShiftedPoly_eval_one (R : Type*) [CommRing R] (n : ℕ) (p q r : R) :
    ldaShiftedPoly R n 1 p q r = ldaPoly R n 1 p q r := by
  simpa using mul_ldaShiftedPoly_eq_ldaPoly R n 1 p q r

@[simp, grind =]
theorem ldaShiftedPoly_eval_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (p q r : R) :
    ldaShiftedPoly R n 0 p q r = ldaRefinedPoly R n 1 p q r := by
  rw [ldaShiftedPoly]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hrest : ∑ j ∈ Finset.Icc 2 n, ldaRefinedPoly R n j p q r * (0 : R) ^ (j - 1) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]
  rw [hrest, add_zero, Nat.sub_self, pow_zero, mul_one]

/-- Boundary recurrence $B_n(0) = (p - q) B_{n-1}(0) + q B_{n-1}(1)$ for `2 ≤ n` (line 454). -/
theorem ldaShiftedPoly_succ_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (p q r : R) :
    ldaShiftedPoly R n 0 p q r =
      (p - q) * ldaShiftedPoly R (n - 1) 0 p q r + q * ldaShiftedPoly R (n - 1) 1 p q r := by
  rw [ldaShiftedPoly_eval_zero R (by omega), ldaShiftedPoly_eval_zero R (by omega),
    ldaShiftedPoly_eval_one, ldaRefinedPoly_succ_one R hn p q r]

/-- **Equation (`\label{Bneqn}`, line 452)** for `2 ≤ n` over any commutative ring `R`:
$$(1 - v) B_n(v) = B_n(0) - (p - q) B_{n-1}(0) - r v^n B_{n-1}(1) +
  (p - q + (r - p) v) B_{n-1}(v).$$ -/
theorem ldaShiftedPoly_succ_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (v p q r : R) :
    (1 - v) * ldaShiftedPoly R n v p q r =
      ldaShiftedPoly R n 0 p q r - (p - q) * ldaShiftedPoly R (n - 1) 0 p q r -
        r * v ^ n * ldaShiftedPoly R (n - 1) 1 p q r +
        (p - q + (r - p) * v) * ldaShiftedPoly R (n - 1) v p q r := by
  have hpoly :
      Polynomial.X * ((1 - Polynomial.X) * ldaShiftedPoly (Polynomial R) n Polynomial.X
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r)) =
      Polynomial.X * (ldaShiftedPoly (Polynomial R) n 0
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) -
        (Polynomial.C p - Polynomial.C q) * ldaShiftedPoly (Polynomial R) (n - 1) 0
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) -
        Polynomial.C r * Polynomial.X ^ n * ldaShiftedPoly (Polynomial R) (n - 1) 1
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) +
        (Polynomial.C p - Polynomial.C q + (Polynomial.C r - Polynomial.C p) * Polynomial.X) *
          ldaShiftedPoly (Polynomial R) (n - 1) Polynomial.X
            (Polynomial.C p) (Polynomial.C q) (Polynomial.C r)) := by
    have hrec := one_sub_mul_ldaPoly_succ (Polynomial R) hn Polynomial.X
      (Polynomial.C p) (Polynomial.C q) (Polynomial.C r)
    rw [← mul_ldaShiftedPoly_eq_ldaPoly, ← mul_ldaShiftedPoly_eq_ldaPoly,
      ← ldaShiftedPoly_eval_one] at hrec
    have hb0 := ldaShiftedPoly_succ_zero (Polynomial R) hn
      (Polynomial.C p) (Polynomial.C q) (Polynomial.C r)
    calc Polynomial.X * ((1 - Polynomial.X) * ldaShiftedPoly (Polynomial R) n Polynomial.X
            (Polynomial.C p) (Polynomial.C q) (Polynomial.C r))
        = (1 - Polynomial.X) * (Polynomial.X * ldaShiftedPoly (Polynomial R) n Polynomial.X
            (Polynomial.C p) (Polynomial.C q) (Polynomial.C r)) := by ring
      _ = _ := by linear_combination hrec - Polynomial.X * hb0
  have hcancel :
      (1 - Polynomial.X) * ldaShiftedPoly (Polynomial R) n Polynomial.X
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) =
      ldaShiftedPoly (Polynomial R) n 0
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) -
        (Polynomial.C p - Polynomial.C q) * ldaShiftedPoly (Polynomial R) (n - 1) 0
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) -
        Polynomial.C r * Polynomial.X ^ n * ldaShiftedPoly (Polynomial R) (n - 1) 1
          (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) +
        (Polynomial.C p - Polynomial.C q + (Polynomial.C r - Polynomial.C p) * Polynomial.X) *
          ldaShiftedPoly (Polynomial R) (n - 1) Polynomial.X
            (Polynomial.C p) (Polynomial.C q) (Polynomial.C r) := by
    exact (Polynomial.monic_X (R := R)).isRegular.left hpoly
  have heval := congrArg (Polynomial.eval v) hcancel
  have hmap : ∀ (m : ℕ) (w : Polynomial R),
      Polynomial.eval v (ldaShiftedPoly (Polynomial R) m w
        (Polynomial.C p) (Polynomial.C q) (Polynomial.C r)) =
      ldaShiftedPoly R m (Polynomial.eval v w) p q r := by
    intro m w; rw [ldaShiftedPoly, ldaShiftedPoly, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, ldaRefinedPoly_def, ldaRefinedPoly_def,
      Polynomial.eval_finsetSum]
    congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ by simp
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_zero, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, hmap] at heval
  exact heval

/-- Formal ordinary generating power series
$B(x, v) = \sum_{n \ge 1} B_n(v; p, q, r) x^n$ in `PowerSeries R`. -/
def ldaOgfSeries (R : Type*) [CommRing R] (v p q r : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ldaShiftedPoly R n v p q r

@[simp, grind =]
theorem coeff_ldaOgfSeries_zero (R : Type*) [CommRing R] (v p q r : R) :
    PowerSeries.coeff 0 (ldaOgfSeries R v p q r) = 0 := by simp [ldaOgfSeries]

@[simp, grind =]
theorem coeff_ldaOgfSeries_succ (R : Type*) [CommRing R] (v p q r : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (ldaOgfSeries R v p q r) =
      ldaShiftedPoly R (n + 1) v p q r := by simp [ldaOgfSeries]

/-- Formal specialization $B(x, U(x)) = \sum_{n \ge 1} B_n(U(x); p, q, r) x^n$ in
`PowerSeries R` for any power series $U \in R\llbracket X \rrbracket$. -/
noncomputable def ldaOgfSubst (R : Type*) [CommRing R] (U : PowerSeries R) (p q r : R) :
    PowerSeries R :=
  PowerSeries.mk fun m ↦ ∑ n ∈ Finset.Icc 1 m, PowerSeries.coeff (m - n)
    (ldaShiftedPoly (PowerSeries R) n U (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r))

theorem coeff_ldaOgfSubst (R : Type*) [CommRing R] (U : PowerSeries R) (p q r : R) (m : ℕ) :
    PowerSeries.coeff m (ldaOgfSubst R U p q r) = ∑ n ∈ Finset.Icc 1 m,
      PowerSeries.coeff (m - n) (ldaShiftedPoly (PowerSeries R) n U
        (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := by
  simp [ldaOgfSubst]

private lemma ldaShiftedPoly_map_C (R : Type*) [CommRing R] (n : ℕ) (v p q r : R) :
    ldaShiftedPoly (PowerSeries R) n (PowerSeries.C v)
        (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r) =
      PowerSeries.C (ldaShiftedPoly R n v p q r) := by
  rw [ldaShiftedPoly, ldaShiftedPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, ldaRefinedPoly_def, ldaRefinedPoly_def, map_sum]
  congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ by simp

/-- Constant substitution `ldaOgfSubst R (C v) p q r = ldaOgfSeries R v p q r`. -/
theorem ldaOgfSubst_C (R : Type*) [CommRing R] (v p q r : R) :
    ldaOgfSubst R (PowerSeries.C v) p q r = ldaOgfSeries R v p q r := by
  ext m; rw [coeff_ldaOgfSubst]
  cases m with
  | zero => simp
  | succ k =>
    rw [coeff_ldaOgfSeries_succ]
    have hsum :
        (∑ n ∈ Finset.Icc 1 (k + 1), PowerSeries.coeff (k + 1 - n)
          (ldaShiftedPoly (PowerSeries R) n (PowerSeries.C v)
            (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r))) =
        ∑ n ∈ Finset.Icc 1 (k + 1),
          if n = k + 1 then ldaShiftedPoly R (k + 1) v p q r else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : n ≤ k + 1 := (Finset.mem_Icc.mp hn).2
      rw [ldaShiftedPoly_map_C, PowerSeries.coeff_C]
      by_cases hnk : n = k + 1
      · subst hnk; simp
      · simp [hnk, show k + 1 - n ≠ 0 by omega]
    rw [hsum, Finset.sum_ite_eq']; simp

private lemma coeff_X_mul_zero (R : Type*) [CommRing R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by simp

private lemma coeff_X_mul_succ (R : Type*) [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]

private lemma coeff_mvC_mul (R : Type*) [CommRing R] (n : ℕ) (a : R) (φ : PowerSeries R) :
    PowerSeries.coeff n (MvPowerSeries.C a * φ) = a * PowerSeries.coeff n φ := by
  change PowerSeries.coeff n (PowerSeries.C a * φ) = a * PowerSeries.coeff n φ
  rw [PowerSeries.coeff_C_mul]

private lemma subst_finset_sum {R : Type*} [CommRing R] {w : PowerSeries R}
    (hw : PowerSeries.HasSubst w) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R) :
    (∑ i ∈ s, f i).subst w = ∑ i ∈ s, (f i).subst w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (PowerSeries.C : R →+* PowerSeries R),
      PowerSeries.subst_C]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PowerSeries.subst_add hw, ih, Finset.sum_insert ha]

private lemma powerSeries_trunc_at (R : Type*) [CommRing R] (f : PowerSeries R)
    (hf0 : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    ∃ g : PowerSeries R,
      f = (∑ n ∈ Finset.Icc 1 k, PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n) +
        PowerSeries.X ^ (k + 1) * g := by
  refine ⟨PowerSeries.mk fun m ↦ PowerSeries.coeff (m + (k + 1)) f, ?_⟩
  ext m; by_cases hm : m ≤ k
  · rw [map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, map_sum]
    cases m with
    | zero =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff] at hf0
      rw [hf0]; exact (Finset.sum_eq_zero fun b hb ↦ by
        have := (Finset.mem_Icc.mp hb).1
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (by omega), mul_zero]).symm
    | succ j =>
      rw [Finset.sum_eq_single (j + 1)
        (fun b _ hb ↦ by
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hb.symm), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hm⟩) hnot),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left_iff.mpr (by omega), mul_one]
  · rw [map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ absurd h (by omega), map_sum]
    have hP0 : (∑ n ∈ Finset.Icc 1 k,
        PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have := (Finset.mem_Icc.mp hb).2
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (by omega), mul_zero]
    rw [hP0, zero_add]; simp [show m - (k + 1) + (k + 1) = m by omega]

private lemma coeff_subst_X_mul_succ (R : Type*) [CommRing R] (f U : PowerSeries R)
    (hf0 : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * U * f.subst (PowerSeries.X * U)) =
      ∑ j ∈ Finset.range k,
        PowerSeries.coeff (j + 1) f * PowerSeries.coeff (k - (j + 1)) (U ^ (j + 2)) := by
  have hsubst : PowerSeries.HasSubst (PowerSeries.X * U) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  obtain ⟨g, hg⟩ := powerSeries_trunc_at R f hf0 k
  conv_lhs => rw [hg]
  rw [PowerSeries.subst_add hsubst, PowerSeries.subst_mul hsubst, PowerSeries.subst_pow hsubst,
    PowerSeries.subst_X hsubst]
  have hrem : PowerSeries.coeff (k + 1)
      (PowerSeries.X * U * ((PowerSeries.X * U) ^ (k + 1) * g.subst (PowerSeries.X * U))) = 0 := by
    have heq : PowerSeries.X * U * ((PowerSeries.X * U) ^ (k + 1) * g.subst (PowerSeries.X * U)) =
        PowerSeries.X ^ (k + 2) * (U ^ (k + 2) * g.subst (PowerSeries.X * U)) := by
      rw [mul_pow, pow_succ PowerSeries.X (k + 1), pow_succ U (k + 1)]; ring
    rw [heq, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  rw [mul_add, map_add, hrem, add_zero, subst_finset_sum hsubst, Finset.mul_sum, map_sum]
  refine Finset.sum_bij (fun n _ ↦ n - 1)
    (fun n hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
    (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
      Nat.add_sub_cancel j 1⟩)
    (fun n hn ↦ ?_)
  simp only [Finset.mem_Icc] at hn
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn.1
  have hn2 : n - 1 + 2 = n + 1 := by omega
  rw [PowerSeries.subst_mul hsubst, PowerSeries.subst_pow hsubst, PowerSeries.subst_X hsubst,
    PowerSeries.subst_C]
  have heq : PowerSeries.X * U *
      (MvPowerSeries.C (PowerSeries.coeff n f) * (PowerSeries.X * U) ^ n) =
      MvPowerSeries.C (PowerSeries.coeff n f) * (PowerSeries.X ^ (n + 1) * U ^ (n + 1)) := by
    rw [mul_pow, pow_succ' PowerSeries.X n, pow_succ' U n]; ring
  rw [heq, coeff_mvC_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun h ↦ absurd h (by omega), hn1, hn2, Nat.add_sub_add_right]

private lemma coeff_mul_ldaOgfSubst (R : Type*) [CommRing R] (A U : PowerSeries R)
    (p q r : R) (k : ℕ) :
    PowerSeries.coeff (k + 2) (A * ldaOgfSubst R U p q r) =
      ∑ i ∈ Finset.range (k + 2), PowerSeries.coeff (k + 1 - i)
        (A * ldaShiftedPoly (PowerSeries R) (i + 1) U
          (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hdrop : ∑ x ∈ Finset.range (k + 3),
      PowerSeries.coeff x A * PowerSeries.coeff (k + 2 - x) (ldaOgfSubst R U p q r) =
      ∑ j ∈ Finset.range (k + 2),
        PowerSeries.coeff (k + 1 - j) A * PowerSeries.coeff (j + 1) (ldaOgfSubst R U p q r) := by
    have hlast : PowerSeries.coeff (k + 2) A *
        PowerSeries.coeff (k + 2 - (k + 2)) (ldaOgfSubst R U p q r) = 0 := by
      simp [coeff_ldaOgfSubst]
    rw [Finset.sum_range_succ, hlast, add_zero]
    refine Finset.sum_bij (fun x _ ↦ k + 1 - x)
      (fun x hx ↦ by rw [Finset.mem_range] at hx ⊢; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
      (fun j hj ↦ ⟨k + 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun x hx ↦ by
        rw [Finset.mem_range] at hx
        rw [show k + 2 - x = (k + 1 - x) + 1 by omega, show k + 1 - (k + 1 - x) = x by omega])
  rw [hdrop]; simp_rw [coeff_ldaOgfSubst, Finset.mul_sum]
  have hswap :
      (∑ j ∈ Finset.range (k + 2), ∑ n ∈ Finset.Icc 1 (j + 1),
        PowerSeries.coeff (k + 1 - j) A * PowerSeries.coeff (j + 1 - n)
          (ldaShiftedPoly (PowerSeries R) n U
            (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r))) =
      ∑ i ∈ Finset.range (k + 2), ∑ s ∈ Finset.range (k + 2 - i),
        PowerSeries.coeff (k + 1 - i - s) A * PowerSeries.coeff s
          (ldaShiftedPoly (PowerSeries R) (i + 1) U
            (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ ↦ (⟨q.2 - 1, q.1 + 1 - q.2⟩ : Σ _ : ℕ, ℕ))
      (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢; omega)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at ha hb
        have h1 := congrArg Sigma.fst hab; have h2 := congrArg Sigma.snd hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; dsimp at h1 h2 ha hb
        have ha1 : a1 = b1 := by omega
        have ha2 : a2 = b2 := by omega
        subst ha1; subst ha2; rfl)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        rcases q with ⟨q1, q2⟩; dsimp at hq
        refine ⟨⟨q1 + q2, q1 + 1⟩,
          by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega, ?_⟩
        congr 1; dsimp; omega)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
        rw [Nat.sub_add_cancel hq.2.1,
          show k + 1 - (q.2 - 1) - (q.1 + 1 - q.2) = k + 1 - q.1 by omega])
  rw [hswap]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
  refine Finset.sum_bij (fun s _ ↦ k + 1 - i - s)
    (fun s hs ↦ by rw [Finset.mem_range] at hs ⊢; omega)
    (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
    (fun j hj ↦ ⟨k + 1 - i - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    (fun s hs ↦ by rw [Finset.mem_range] at hs; rw [show k + 1 - i - (k + 1 - i - s) = s by omega])

/-- Specialized bivariate OGF functional equation (`\label{Bxveq}`) for any
$U \in R\llbracket X \rrbracket$:
$$(1 - U) B(x, U) = -x U + (1 - (p - q)x) B(x, 0) - x r U B(x U, 1) +
  x(p - q + (r - p)U) B(x, U).$$ -/
theorem ldaOgfSubst_functional_eq (R : Type*) [CommRing R] (U : PowerSeries R) (p q r : R) :
    (1 - U) * ldaOgfSubst R U p q r =
      -PowerSeries.X * U +
        (1 - PowerSeries.C (p - q) * PowerSeries.X) * ldaOgfSeries R 0 p q r -
        PowerSeries.X * PowerSeries.C r * U *
          (ldaOgfSeries R 1 p q r).subst (PowerSeries.X * U) +
        PowerSeries.X * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * U) *
          ldaOgfSubst R U p q r := by
  ext m; cases m with
  | zero =>
    have hb0 : PowerSeries.constantCoeff (ldaOgfSeries R 0 p q r) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_ldaOgfSeries_zero R 0 p q r
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_ldaOgfSubst]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hb0]
  | succ m =>
    cases m with
    | zero =>
      have hsub0 : PowerSeries.constantCoeff
          ((ldaOgfSeries R 1 p q r).subst (PowerSeries.X * U)) = 0 := by
        have hf0 : PowerSeries.constantCoeff (ldaOgfSeries R 1 p q r) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_ldaOgfSeries_zero R 1 p q r
        have hsubst' : PowerSeries.HasSubst (PowerSeries.X * U) :=
          PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
        obtain ⟨g, hg⟩ := powerSeries_trunc_at R (ldaOgfSeries R 1 p q r) hf0 0
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        conv_lhs => rw [hg]
        rw [PowerSeries.subst_add hsubst', PowerSeries.subst_mul hsubst',
          PowerSeries.subst_pow hsubst', PowerSeries.subst_X hsubst',
          Finset.sum_eq_zero (fun n hn ↦ by simp at hn),
          ← map_zero PowerSeries.C, PowerSeries.subst_C]
        simp
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, coeff_ldaOgfSubst, hsub0]; ring
    | succ k =>
      rw [coeff_mul_ldaOgfSubst, Finset.sum_range_succ']
      have h0 : PowerSeries.coeff (k + 1 - 0) ((1 - U) * ldaShiftedPoly (PowerSeries R) 1 U
          (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) =
          -PowerSeries.coeff (k + 1) U := by simp
      have hX_lhs : PowerSeries.coeff (k + 2) (-PowerSeries.X * U) =
          -PowerSeries.coeff (k + 1) U := by
        have : -PowerSeries.X * U = -(PowerSeries.X * U) := by ring
        rw [this, map_neg, coeff_X_mul_succ]
      have hB0 : PowerSeries.coeff (k + 2)
          ((1 - PowerSeries.C (p - q) * PowerSeries.X) * ldaOgfSeries R 0 p q r) =
          ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (k - j)
            (ldaShiftedPoly (PowerSeries R) (j + 2) 0
              (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r) -
            (PowerSeries.C p - PowerSeries.C q) * ldaShiftedPoly (PowerSeries R) (j + 1) 0
              (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := by
        have h1 : (1 - PowerSeries.C (p - q) * PowerSeries.X) * ldaOgfSeries R 0 p q r =
            ldaOgfSeries R 0 p q r -
              PowerSeries.X * (PowerSeries.C (p - q) * ldaOgfSeries R 0 p q r) := by ring
        rw [h1, map_sub, coeff_X_mul_succ, PowerSeries.coeff_C_mul, coeff_ldaOgfSeries_succ,
          coeff_ldaOgfSeries_succ, Finset.sum_range_succ]
        have hzero_rest : ∑ j ∈ Finset.range k, PowerSeries.coeff (k - j)
            (ldaShiftedPoly (PowerSeries R) (j + 2) 0
              (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r) -
            (PowerSeries.C p - PowerSeries.C q) * ldaShiftedPoly (PowerSeries R) (j + 1) 0
              (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            rw [map_sub, ← map_sub PowerSeries.C, PowerSeries.coeff_C_mul,
              ← map_zero PowerSeries.C,
              ldaShiftedPoly_map_C, ldaShiftedPoly_map_C, PowerSeries.coeff_C, PowerSeries.coeff_C,
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero, sub_zero]
        rw [hzero_rest, zero_add, Nat.sub_self, map_sub, ← map_sub PowerSeries.C,
          PowerSeries.coeff_C_mul,
          ← map_zero PowerSeries.C, ldaShiftedPoly_map_C, ldaShiftedPoly_map_C,
          PowerSeries.coeff_C, PowerSeries.coeff_C]; simp
      have hBr : PowerSeries.coeff (k + 2)
          (PowerSeries.X * PowerSeries.C r * U *
            (ldaOgfSeries R 1 p q r).subst (PowerSeries.X * U)) =
          ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (k - j)
            (PowerSeries.C r * U ^ (j + 2) * ldaShiftedPoly (PowerSeries R) (j + 1) 1
              (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := by
        have heq : PowerSeries.X * PowerSeries.C r * U *
            (ldaOgfSeries R 1 p q r).subst (PowerSeries.X * U) =
            PowerSeries.C r * (PowerSeries.X * U *
              (ldaOgfSeries R 1 p q r).subst (PowerSeries.X * U)) := by ring
        have hf0 : PowerSeries.constantCoeff (ldaOgfSeries R 1 p q r) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_ldaOgfSeries_zero R 1 p q r
        rw [heq, PowerSeries.coeff_C_mul,
          coeff_subst_X_mul_succ R (ldaOgfSeries R 1 p q r) U hf0 (k + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [coeff_ldaOgfSeries_succ, ← map_one PowerSeries.C, ldaShiftedPoly_map_C,
          show k + 1 - (j + 1) = k - j by omega]
        calc r * (ldaShiftedPoly R (j + 1) 1 p q r * PowerSeries.coeff (k - j) (U ^ (j + 2)))
            = PowerSeries.coeff (k - j) (PowerSeries.C (r * ldaShiftedPoly R (j + 1) 1 p q r) *
                U ^ (j + 2)) := by rw [← mul_assoc, PowerSeries.coeff_C_mul]
          _ = PowerSeries.coeff (k - j) (PowerSeries.C r * U ^ (j + 2) *
                PowerSeries.C (ldaShiftedPoly R (j + 1) 1 p q r)) := by
              rw [map_mul (PowerSeries.C : R →+* PowerSeries R)]; ring_nf
      have hBu : PowerSeries.coeff (k + 2)
          (PowerSeries.X * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * U) *
            ldaOgfSubst R U p q r) =
          ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (k - j)
            ((PowerSeries.C (p - q) + PowerSeries.C (r - p) * U) *
              ldaShiftedPoly (PowerSeries R) (j + 1) U
                (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := by
        have heq : PowerSeries.X * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * U) *
            ldaOgfSubst R U p q r =
            PowerSeries.X * ((PowerSeries.C (p - q) + PowerSeries.C (r - p) * U) *
              ldaOgfSubst R U p q r) := by ring
        rw [heq, coeff_X_mul_succ]
        cases k with
        | zero =>
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ, Finset.sum_range_one, coeff_ldaOgfSubst, coeff_ldaOgfSubst]
          simp
        | succ k' =>
          exact coeff_mul_ldaOgfSubst R
            (PowerSeries.C (p - q) + PowerSeries.C (r - p) * U) U p q r k'
      rw [h0, map_add, map_sub, map_add, hX_lhs, hB0, hBr, hBu, add_sub_assoc,
        add_assoc (-PowerSeries.coeff (k + 1) U),
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hswap_lhs : (∑ k_1 ∈ Finset.range (k + 1),
          PowerSeries.coeff (k + 1 - (k_1 + 1))
            ((1 - U) * ldaShiftedPoly (PowerSeries R) (k_1 + 1 + 1) U
              (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r))) +
          -PowerSeries.coeff (k + 1) U =
          -PowerSeries.coeff (k + 1) U +
          ∑ k_1 ∈ Finset.range (k + 1),
            PowerSeries.coeff (k + 1 - (k_1 + 1))
              ((1 - U) * ldaShiftedPoly (PowerSeries R) (k_1 + 1 + 1) U
                (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)) := add_comm _ _
      rw [hswap_lhs]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hrec := ldaShiftedPoly_succ_eq (PowerSeries R) (by omega : 2 ≤ j + 2) U
        (PowerSeries.C p) (PowerSeries.C q) (PowerSeries.C r)
      have hsub : j + 2 - 1 = j + 1 := rfl; rw [hsub] at hrec
      rw [hrec, map_add, map_sub, show k + 1 - (j + 1) = k - j by omega]
      simp only [map_sub]

/-- **Theorem 3.10, Equation (`\label{Bxveq}`, line 458)**: bivariate OGF functional equation
$$(1 - v) B(x, v) = -x v + (1 - (p - q)x) B(x, 0) - x r v B(x v, 1) +
  x(p - q + (r - p)v) B(x, v).$$ -/
theorem ldaOgfSeries_functional_eq (R : Type*) [CommRing R] (v p q r : R) :
    (1 - PowerSeries.C v) * ldaOgfSeries R v p q r =
      -PowerSeries.X * PowerSeries.C v +
        (1 - PowerSeries.C (p - q) * PowerSeries.X) * ldaOgfSeries R 0 p q r -
        PowerSeries.X * PowerSeries.C (r * v) * (ldaOgfSeries R 1 p q r).rescale v +
        PowerSeries.X * PowerSeries.C (p - q + (r - p) * v) * ldaOgfSeries R v p q r := by
  have h := ldaOgfSubst_functional_eq R (PowerSeries.C v) p q r
  rw [ldaOgfSubst_C] at h
  have hresc : (ldaOgfSeries R 1 p q r).subst (PowerSeries.X * PowerSeries.C v) =
      (ldaOgfSeries R 1 p q r).rescale v := by
    ext n
    have hcx : PowerSeries.X * PowerSeries.C v = PowerSeries.C v * PowerSeries.X := by ring
    have hf0 : PowerSeries.constantCoeff (ldaOgfSeries R 1 p q r) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_ldaOgfSeries_zero R 1 p q r
    have hsubst' : PowerSeries.HasSubst (PowerSeries.C v * PowerSeries.X) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    cases n with
    | zero =>
      rw [PowerSeries.coeff_rescale, pow_zero, one_mul, coeff_ldaOgfSeries_zero]
      obtain ⟨g, hg⟩ := powerSeries_trunc_at R (ldaOgfSeries R 1 p q r) hf0 0
      rw [hcx]; conv_lhs => rw [hg]
      rw [PowerSeries.subst_add hsubst', PowerSeries.subst_mul hsubst',
        PowerSeries.subst_pow hsubst', PowerSeries.subst_X hsubst',
        Finset.sum_eq_zero (fun n hn ↦ by simp at hn),
        ← map_zero PowerSeries.C, PowerSeries.subst_C]
      simp
    | succ k =>
      rw [PowerSeries.coeff_rescale, hcx]
      obtain ⟨g, hg⟩ := powerSeries_trunc_at R (ldaOgfSeries R 1 p q r) hf0 (k + 1)
      conv_lhs => rw [hg]
      rw [PowerSeries.subst_add hsubst', PowerSeries.subst_mul hsubst',
        PowerSeries.subst_pow hsubst', PowerSeries.subst_X hsubst']
      have hrem : PowerSeries.coeff (k + 1) ((PowerSeries.C v * PowerSeries.X) ^ (k + 2) *
          g.subst (PowerSeries.C v * PowerSeries.X)) = 0 := by
        have : (PowerSeries.C v * PowerSeries.X) ^ (k + 2) *
            g.subst (PowerSeries.C v * PowerSeries.X) =
            PowerSeries.X ^ (k + 2) * (PowerSeries.C (v ^ (k + 2)) *
              g.subst (PowerSeries.C v * PowerSeries.X)) := by
          rw [mul_pow, map_pow]; ring
        rw [this, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      rw [map_add, hrem, add_zero, subst_finset_sum hsubst', map_sum]
      rw [Finset.sum_eq_single (k + 1)]
      · rw [PowerSeries.subst_mul hsubst',
          PowerSeries.subst_pow hsubst', PowerSeries.subst_X hsubst', PowerSeries.subst_C]
        have hterm : MvPowerSeries.C (PowerSeries.coeff (k + 1) (ldaOgfSeries R 1 p q r)) *
            (PowerSeries.C v * PowerSeries.X) ^ (k + 1) =
            MvPowerSeries.C (PowerSeries.coeff (k + 1) (ldaOgfSeries R 1 p q r) * v ^ (k + 1)) *
              PowerSeries.X ^ (k + 1) := by
          dsimp only [PowerSeries.C]; rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
        rw [hterm, coeff_mvC_mul, PowerSeries.coeff_X_pow,
          ite_eq_left_iff.mpr (by omega), mul_one, coeff_ldaOgfSeries_succ]
        ring
      · intro b _ hb
        rw [PowerSeries.subst_mul hsubst',
          PowerSeries.subst_pow hsubst', PowerSeries.subst_X hsubst', PowerSeries.subst_C]
        have hterm : MvPowerSeries.C (PowerSeries.coeff b (ldaOgfSeries R 1 p q r)) *
            (PowerSeries.C v * PowerSeries.X) ^ b =
            MvPowerSeries.C (PowerSeries.coeff b (ldaOgfSeries R 1 p q r) * v ^ b) *
              PowerSeries.X ^ b := by
          dsimp only [PowerSeries.C]; rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
        rw [hterm, coeff_mvC_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb.symm, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [hresc] at h
  rw [h]; simp only [map_add, map_sub, map_mul]; ring

/-- Boundary equation $B(x, 0) = x + (p - q) x B(x, 0) + x q B(x, 1)$ (line 460). -/
theorem ldaOgfSeries_zero_eq (R : Type*) [CommRing R] (p q r : R) :
    ldaOgfSeries R 0 p q r =
      PowerSeries.X + PowerSeries.C (p - q) * PowerSeries.X * ldaOgfSeries R 0 p q r +
        PowerSeries.C q * PowerSeries.X * ldaOgfSeries R 1 p q r := by
  ext n; cases n with
  | zero =>
    have h1 : PowerSeries.C (p - q) * PowerSeries.X * ldaOgfSeries R 0 p q r =
        PowerSeries.X * (PowerSeries.C (p - q) * ldaOgfSeries R 0 p q r) := by ring
    have h2 : PowerSeries.C q * PowerSeries.X * ldaOgfSeries R 1 p q r =
        PowerSeries.X * (PowerSeries.C q * ldaOgfSeries R 1 p q r) := by ring
    rw [h1, h2, coeff_ldaOgfSeries_zero, map_add, map_add, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr (by omega), zero_add, coeff_X_mul_zero, zero_add, coeff_X_mul_zero]
  | succ m =>
    have h1 : PowerSeries.C (p - q) * PowerSeries.X * ldaOgfSeries R 0 p q r =
        PowerSeries.X * (PowerSeries.C (p - q) * ldaOgfSeries R 0 p q r) := by ring
    have h2 : PowerSeries.C q * PowerSeries.X * ldaOgfSeries R 1 p q r =
        PowerSeries.X * (PowerSeries.C q * ldaOgfSeries R 1 p q r) := by ring
    cases m with
    | zero =>
      rw [h1, h2, coeff_ldaOgfSeries_succ, map_add, map_add, PowerSeries.coeff_X,
        ite_eq_left_iff.mpr (by omega), coeff_X_mul_succ, PowerSeries.coeff_C_mul,
        coeff_ldaOgfSeries_zero, mul_zero, add_zero, coeff_X_mul_succ, PowerSeries.coeff_C_mul,
        coeff_ldaOgfSeries_zero, mul_zero, add_zero]
      simp
    | succ k =>
      rw [h1, h2, map_add, map_add, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
        coeff_X_mul_succ, coeff_X_mul_succ, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        coeff_ldaOgfSeries_succ, coeff_ldaOgfSeries_succ, coeff_ldaOgfSeries_succ,
        ldaShiftedPoly_succ_zero R (by omega : 2 ≤ k + 2) p q r]; rfl

/-- Kernel rational power series $\rho(t) = \frac{1 - (p - q)t}{1 - (p - r)t}$
in `PowerSeries K`. -/
noncomputable def kernelRhoSeries (K : Type*) [Field K] (p q r : K) (t : PowerSeries K) :
    PowerSeries K :=
  (1 - PowerSeries.C (p - q) * t) * (1 - PowerSeries.C (p - r) * t)⁻¹

/-- Iterated substitution argument $w_0(x) = x$, $w_{j+1}(x) = w_j(x) \rho(w_j(x))$. -/
noncomputable def kernelIterArg (K : Type*) [Field K] (p q r : K) : ℕ → PowerSeries K
  | 0 => PowerSeries.X
  | j + 1 => kernelIterArg K p q r j * kernelRhoSeries K p q r (kernelIterArg K p q r j)

/-- Iterated kernel factor $v_j(x) = \rho(w_j(x))$. -/
noncomputable def kernelIterSeries (K : Type*) [Field K] (p q r : K) (j : ℕ) : PowerSeries K :=
  kernelRhoSeries K p q r (kernelIterArg K p q r j)

@[simp]
theorem constantCoeff_kernelIterArg (K : Type*) [Field K] (p q r : K) (j : ℕ) :
    PowerSeries.constantCoeff (kernelIterArg K p q r j) = 0 := by
  induction j with | zero => simp [kernelIterArg] | succ j ih => simp [kernelIterArg, ih]

@[simp]
theorem constantCoeff_kernelIterSeries (K : Type*) [Field K] (p q r : K) (j : ℕ) :
    PowerSeries.constantCoeff (kernelIterSeries K p q r j) = 1 := by
  simp [kernelIterSeries, kernelRhoSeries, constantCoeff_kernelIterArg]

private lemma kernelRhoSeries_annihilates (K : Type*) [Field K] (p q r : K) (t : PowerSeries K)
    (ht0 : PowerSeries.constantCoeff t = 0) :
    1 - kernelRhoSeries K p q r t -
      t * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * kernelRhoSeries K p q r t) = 0 := by
  have hinv := PowerSeries.mul_inv_cancel (1 - PowerSeries.C (p - r) * t) (by simp [ht0])
  calc 1 - kernelRhoSeries K p q r t -
        t * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * kernelRhoSeries K p q r t)
      = 1 - PowerSeries.C (p - q) * t -
          ((1 - PowerSeries.C (p - r) * t) * (1 - PowerSeries.C (p - r) * t)⁻¹) *
            (1 - PowerSeries.C (p - q) * t) := by unfold kernelRhoSeries; simp only [map_sub]; ring
    _ = 0 := by rw [hinv]; ring

/-- **Kernel-method identity (line 461)**: for `q ≠ 0` in `PowerSeries K`,
$$B(x, 1) = \frac{\rho(x) - 1}{q} + \frac{r \rho(x)}{q} B(x \rho(x), 1).$$ -/
theorem ldaOgfSeries_one_kernel_eq (K : Type*) [Field K] (p : K) {q : K} (hq : q ≠ 0) (r : K) :
    ldaOgfSeries K 1 p q r =
      PowerSeries.C q⁻¹ * (kernelIterSeries K p q r 0 - 1) +
        PowerSeries.C (r / q) * kernelIterSeries K p q r 0 *
          (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r 1) := by
  set ρ₀ := kernelIterSeries K p q r 0
  have hsub := ldaOgfSubst_functional_eq K ρ₀ p q r
  have hb0 : (1 - PowerSeries.C (p - q) * PowerSeries.X) * ldaOgfSeries K 0 p q r =
      PowerSeries.X + PowerSeries.C q * PowerSeries.X * ldaOgfSeries K 1 p q r := by
    linear_combination ldaOgfSeries_zero_eq K p q r
  rw [hb0] at hsub
  have hker : (1 - ρ₀) * ldaOgfSubst K ρ₀ p q r =
      PowerSeries.X * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * ρ₀) *
        ldaOgfSubst K ρ₀ p q r := by
    have hann := kernelRhoSeries_annihilates K p q r PowerSeries.X (by simp)
    change 1 - ρ₀ - PowerSeries.X * (PowerSeries.C (p - q) + PowerSeries.C (r - p) * ρ₀) = 0 at hann
    linear_combination hann * ldaOgfSubst K ρ₀ p q r
  have hX_eq : PowerSeries.X * (PowerSeries.C q * ldaOgfSeries K 1 p q r) =
      PowerSeries.X * ((ρ₀ - 1) + PowerSeries.C r * ρ₀ *
        (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r 1)) := by
    have harg1 : kernelIterArg K p q r 1 = PowerSeries.X * ρ₀ := rfl
    rw [harg1]; linear_combination -hsub + hker
  have hcancel : PowerSeries.C q * ldaOgfSeries K 1 p q r =
      (ρ₀ - 1) + PowerSeries.C r * ρ₀ *
        (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r 1) := by
    ext n
    have h1 := congrArg (PowerSeries.coeff (n + 1)) hX_eq
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (by omega), PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (by omega)] at h1
    simpa using h1
  calc ldaOgfSeries K 1 p q r
      = PowerSeries.C q⁻¹ * (PowerSeries.C q * ldaOgfSeries K 1 p q r) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
    _ = PowerSeries.C q⁻¹ * ((ρ₀ - 1) + PowerSeries.C r * ρ₀ *
          (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r 1)) := by rw [hcancel]
    _ = _ := by rw [mul_add, div_eq_inv_mul, map_mul]; ring

/-- Finite `N`-step kernel iteration of line 461 in `PowerSeries K` (`q ≠ 0`). -/
theorem ldaOgfSeries_one_iter_eq (K : Type*) [Field K] (p : K) {q : K} (hq : q ≠ 0) (r : K)
    (N : ℕ) :
    ldaOgfSeries K 1 p q r =
      (∑ j ∈ Finset.range N,
        PowerSeries.C (r ^ j / q ^ (j + 1)) * (kernelIterSeries K p q r j - 1) *
          ∏ i ∈ Finset.range j, kernelIterSeries K p q r i) +
      PowerSeries.C ((r / q) ^ N) * (∏ i ∈ Finset.range N, kernelIterSeries K p q r i) *
        (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r N) := by
  induction N with
  | zero => simp [kernelIterArg]
  | succ N ih =>
    have hw_subst : PowerSeries.HasSubst (kernelIterArg K p q r N) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_kernelIterArg K p q r N)
    have hw1_subst : PowerSeries.HasSubst (kernelIterArg K p q r 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_kernelIterArg K p q r 1)
    have subst_one : ∀ {w : PowerSeries K}, PowerSeries.HasSubst w →
        (1 : PowerSeries K).subst w = 1 := fun {w} _ ↦ by
      rw [← map_one (PowerSeries.C : K →+* PowerSeries K), PowerSeries.subst_C]; rfl
    have hstep := congrArg (PowerSeries.subst (kernelIterArg K p q r N))
      (ldaOgfSeries_one_kernel_eq K p hq r)
    rw [PowerSeries.subst_add hw_subst, PowerSeries.subst_mul hw_subst,
      PowerSeries.subst_mul hw_subst, PowerSeries.subst_mul hw_subst,
      PowerSeries.subst_sub hw_subst, subst_one hw_subst,
      PowerSeries.subst_comp_subst_apply hw1_subst hw_subst] at hstep
    simp only [PowerSeries.subst_C] at hstep
    have hrho_subst : (kernelIterSeries K p q r 0).subst (kernelIterArg K p q r N) =
        kernelIterSeries K p q r N := by
      unfold kernelIterSeries kernelRhoSeries
      have harg0 : kernelIterArg K p q r 0 = PowerSeries.X := rfl
      rw [harg0]
      have hinv := PowerSeries.mul_inv_cancel (1 - PowerSeries.C (p - r) * PowerSeries.X) (by simp)
      have hinv_subst := congrArg (PowerSeries.subst (kernelIterArg K p q r N)) hinv
      rw [PowerSeries.subst_mul hw_subst, PowerSeries.subst_sub hw_subst,
        subst_one hw_subst, PowerSeries.subst_mul hw_subst,
        PowerSeries.subst_X hw_subst] at hinv_subst
      simp only [PowerSeries.subst_C] at hinv_subst
      have hinvN := PowerSeries.mul_inv_cancel
        (1 - PowerSeries.C (p - r) * kernelIterArg K p q r N)
        (by simp [constantCoeff_kernelIterArg])
      have hinv_eq : ((1 - PowerSeries.C (p - r) * PowerSeries.X)⁻¹).subst
          (kernelIterArg K p q r N) =
          (1 - PowerSeries.C (p - r) * kernelIterArg K p q r N)⁻¹ := by
        set A := ((1 - PowerSeries.C (p - r) * PowerSeries.X)⁻¹).subst (kernelIterArg K p q r N)
        calc A = A * ((1 - PowerSeries.C (p - r) * kernelIterArg K p q r N) *
                (1 - PowerSeries.C (p - r) * kernelIterArg K p q r N)⁻¹) := by
              rw [hinvN, mul_one]
          _ = (((1 - MvPowerSeries.C (p - r) * kernelIterArg K p q r N) * A)) *
                (1 - PowerSeries.C (p - r) * kernelIterArg K p q r N)⁻¹ := by
              dsimp only [PowerSeries.C]; ring
          _ = (1 - PowerSeries.C (p - r) * kernelIterArg K p q r N)⁻¹ := by
              rw [hinv_subst, one_mul]
      rw [PowerSeries.subst_mul hw_subst, PowerSeries.subst_sub hw_subst,
        subst_one hw_subst, PowerSeries.subst_mul hw_subst,
        PowerSeries.subst_X hw_subst, hinv_eq]
      simp only [PowerSeries.subst_C]; rfl
    have harg_subst : (kernelIterArg K p q r 1).subst (kernelIterArg K p q r N) =
        kernelIterArg K p q r (N + 1) := by
      have h1 : kernelIterArg K p q r 1 = PowerSeries.X * kernelIterSeries K p q r 0 := rfl
      rw [h1, PowerSeries.subst_mul hw_subst, PowerSeries.subst_X hw_subst, hrho_subst]; rfl
    rw [hrho_subst, harg_subst] at hstep
    conv_lhs => rw [ih, hstep]
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hc1 : PowerSeries.C ((r / q) ^ N) * PowerSeries.C q⁻¹ =
        PowerSeries.C (r ^ N / q ^ (N + 1)) := by
      rw [← map_mul]; congr 1; rw [div_pow, pow_succ]; field_simp [hq]
    have hc2 : PowerSeries.C ((r / q) ^ N) * PowerSeries.C (r / q) =
        PowerSeries.C ((r / q) ^ (N + 1)) := by rw [← map_mul, ← pow_succ]
    change (∑ j ∈ Finset.range N, PowerSeries.C (r ^ j / q ^ (j + 1)) *
          (kernelIterSeries K p q r j - 1) * ∏ i ∈ Finset.range j, kernelIterSeries K p q r i) +
        PowerSeries.C ((r / q) ^ N) * (∏ i ∈ Finset.range N, kernelIterSeries K p q r i) *
          (PowerSeries.C q⁻¹ * (kernelIterSeries K p q r N - 1) +
            PowerSeries.C (r / q) * kernelIterSeries K p q r N *
              (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r (N + 1))) = _
    calc (∑ j ∈ Finset.range N, PowerSeries.C (r ^ j / q ^ (j + 1)) *
            (kernelIterSeries K p q r j - 1) * ∏ i ∈ Finset.range j, kernelIterSeries K p q r i) +
          PowerSeries.C ((r / q) ^ N) * (∏ i ∈ Finset.range N, kernelIterSeries K p q r i) *
            (PowerSeries.C q⁻¹ * (kernelIterSeries K p q r N - 1) +
              PowerSeries.C (r / q) * kernelIterSeries K p q r N *
                (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r (N + 1)))
        = (∑ j ∈ Finset.range N, PowerSeries.C (r ^ j / q ^ (j + 1)) *
            (kernelIterSeries K p q r j - 1) * ∏ i ∈ Finset.range j, kernelIterSeries K p q r i) +
          (PowerSeries.C ((r / q) ^ N) * PowerSeries.C q⁻¹) * (kernelIterSeries K p q r N - 1) *
            (∏ i ∈ Finset.range N, kernelIterSeries K p q r i) +
          (PowerSeries.C ((r / q) ^ N) * PowerSeries.C (r / q)) *
            ((∏ i ∈ Finset.range N, kernelIterSeries K p q r i) * kernelIterSeries K p q r N) *
            (ldaOgfSeries K 1 p q r).subst (kernelIterArg K p q r (N + 1)) := by ring
      _ = _ := by rw [hc1, hc2, add_assoc]

private noncomputable def coeffSum (f : PowerSeries ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), |PowerSeries.coeff k f|

private lemma coeffSum_nonneg (f : PowerSeries ℝ) (M : ℕ) : 0 ≤ coeffSum f M :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_coeff_le_coeffSum {f : PowerSeries ℝ} {m M : ℕ} (hm : m ≤ M) :
    |PowerSeries.coeff m f| ≤ coeffSum f M :=
  Finset.single_le_sum (f := fun k ↦ |PowerSeries.coeff k f|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

private lemma coeffSum_mul_le (f g : PowerSeries ℝ) (M : ℕ) :
    coeffSum (f * g) M ≤ coeffSum f M * coeffSum g M := by
  unfold coeffSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  calc ∑ k ∈ Finset.range (M + 1), |PowerSeries.coeff k (f * g)|
      ≤ ∑ k ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal k,
          |PowerSeries.coeff p.1 f| * |PowerSeries.coeff p.2 g| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [PowerSeries.coeff_mul]
        calc |∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|
            ≤ ∑ p ∈ Finset.antidiagonal k,
                |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ Finset.antidiagonal k,
                |PowerSeries.coeff p.1 f| * |PowerSeries.coeff p.2 g| :=
              Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
    _ ≤ ∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          |PowerSeries.coeff q.1 f| * |PowerSeries.coeff q.2 g| := by
        rw [Finset.sum_sigma']
        refine Finset.sum_le_sum_of_injOn
          (fun s : Σ _ : ℕ, ℕ × ℕ ↦ (s.2.1, s.2.2))
          (fun a ha b hb hab ↦ by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
              Finset.mem_antidiagonal] at ha hb
            have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
            rcases a with ⟨ak, ⟨a1, a2⟩⟩; rcases b with ⟨bk, ⟨b1, b2⟩⟩; dsimp at h1 h2 ha hb
            have hak : ak = bk := by omega
            subst hak; subst h1; subst h2; rfl)
          (Finset.image_subset_iff.mpr fun s hs ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
            simp only [Finset.mem_product, Finset.mem_range]
            omega)
          (fun _ _ ↦ le_rfl)
          (fun _ _ _ ↦ by positivity)

private lemma coeffSum_X_mul (f : PowerSeries ℝ) (M : ℕ) :
    coeffSum (PowerSeries.X * f) (M + 1) = coeffSum f M := by
  unfold coeffSum; rw [Finset.sum_range_succ']; simp [coeff_X_mul_zero]

private lemma coeffSum_pow_le (f : PowerSeries ℝ) (k M : ℕ) :
    coeffSum (f ^ k) M ≤ (coeffSum f M) ^ k := by
  induction k with
  | zero => unfold coeffSum; rw [Finset.sum_range_succ']; simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (coeffSum_mul_le f (f ^ k) M).trans
      (mul_le_mul_of_nonneg_left ih (coeffSum_nonneg f M))

private lemma coeffSum_inv_le (a : ℝ) (t : PowerSeries ℝ) (ht0 : PowerSeries.constantCoeff t = 0)
    (M : ℕ) :
    coeffSum ((1 - PowerSeries.C a * t)⁻¹) M ≤ (1 + |a| * coeffSum t M) ^ M := by
  set ψ := (1 - PowerSeries.C a * t)⁻¹
  have hinv := PowerSeries.mul_inv_cancel (1 - PowerSeries.C a * t) (by simp [ht0])
  have hψ_eq : ψ = 1 + PowerSeries.C a * t * ψ := by
    change (1 - PowerSeries.C a * t) * ψ = 1 at hinv; linear_combination hinv
  induction M with
  | zero =>
    unfold coeffSum
    have h0 := congrArg (PowerSeries.coeff 0) hψ_eq
    simp [ht0] at h0; simp [h0]
  | succ M ih =>
    have hstep : coeffSum ψ (M + 1) ≤ 1 + |a| * coeffSum t (M + 1) * coeffSum ψ M := by
      unfold coeffSum; rw [Finset.sum_range_succ']
      have h0 : |PowerSeries.coeff 0 ψ| = 1 := by
        have := congrArg (PowerSeries.coeff 0) hψ_eq; simp [ht0] at this; simp [this]
      rw [h0, add_comm]; refine add_le_add_right ?_ 1
      have hsum_le : ∑ k ∈ Finset.range (M + 1), |PowerSeries.coeff (k + 1) ψ| ≤
          |a| * (∑ k ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal (k + 1),
            |PowerSeries.coeff p.1 t| * |PowerSeries.coeff p.2 ψ|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        conv_lhs => rw [hψ_eq]
        rw [map_add, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), zero_add,
          mul_assoc, PowerSeries.coeff_C_mul, abs_mul, PowerSeries.coeff_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
        calc |∑ p ∈ Finset.antidiagonal (k + 1),
                PowerSeries.coeff p.1 t * PowerSeries.coeff p.2 ψ|
            ≤ ∑ p ∈ Finset.antidiagonal (k + 1),
                |PowerSeries.coeff p.1 t * PowerSeries.coeff p.2 ψ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ Finset.antidiagonal (k + 1),
                |PowerSeries.coeff p.1 t| * |PowerSeries.coeff p.2 ψ| :=
              Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
      refine hsum_le.trans ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)).trans_eq
        (mul_assoc _ _ _).symm)
      rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
      set S := (Finset.range (M + 1)).sigma fun k ↦ Finset.antidiagonal (k + 1)
      have hfilt : ∑ s ∈ S, |PowerSeries.coeff s.2.1 t| * |PowerSeries.coeff s.2.2 ψ| =
          ∑ s ∈ S.filter (fun s ↦ s.2.1 ≠ 0),
            |PowerSeries.coeff s.2.1 t| * |PowerSeries.coeff s.2.2 ψ| := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hsS hs ↦ ?_).symm
        have h0' : s.2.1 = 0 := by
          by_contra hne; exact hs (Finset.mem_filter.mpr ⟨hsS, hne⟩)
        rw [h0', PowerSeries.coeff_zero_eq_constantCoeff, ht0, abs_zero, zero_mul]
      rw [hfilt]
      refine Finset.sum_le_sum_of_injOn
        (fun s : Σ _ : ℕ, ℕ × ℕ ↦ (s.2.1, s.2.2))
        (fun x hx y hy hxy ↦ by
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
            Finset.mem_antidiagonal] at hx hy
          have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
          rcases x with ⟨xk, ⟨x1, x2⟩⟩; rcases y with ⟨yk, ⟨y1, y2⟩⟩; dsimp at h1 h2 hx hy
          have hxk : xk = yk := by omega
          subst hxk; subst h1; subst h2; rfl)
        (Finset.image_subset_iff.mpr fun s hs ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
            Finset.mem_antidiagonal] at hs
          simp only [Finset.mem_product, Finset.mem_range]
          omega)
        (fun _ _ ↦ le_rfl)
        (fun _ _ _ ↦ by positivity)
    have ht_nn : 0 ≤ |a| * coeffSum t (M + 1) :=
      mul_nonneg (abs_nonneg a) (coeffSum_nonneg t (M + 1))
    have htM_nn : 0 ≤ 1 + |a| * coeffSum t M := by
      linarith [mul_nonneg (abs_nonneg a) (coeffSum_nonneg t M)]
    have hbase : 1 ≤ 1 + |a| * coeffSum t (M + 1) := by linarith
    have hmono_t : coeffSum t M ≤ coeffSum t (M + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        (fun _ _ _ ↦ abs_nonneg _)
    have h1pow : (1 : ℝ) ≤ (1 + |a| * coeffSum t (M + 1)) ^ M := one_le_pow₀ hbase
    calc coeffSum ψ (M + 1)
        ≤ 1 + |a| * coeffSum t (M + 1) * coeffSum ψ M := hstep
      _ ≤ 1 + |a| * coeffSum t (M + 1) * (1 + |a| * coeffSum t M) ^ M :=
          add_le_add_right (mul_le_mul_of_nonneg_left ih ht_nn) 1
      _ ≤ 1 + |a| * coeffSum t (M + 1) * (1 + |a| * coeffSum t (M + 1)) ^ M :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ htM_nn
              (by linarith [mul_le_mul_of_nonneg_left hmono_t (abs_nonneg a)]) M) ht_nn) 1
      _ ≤ (1 + |a| * coeffSum t (M + 1)) * (1 + |a| * coeffSum t (M + 1)) ^ M := by nlinarith
      _ = (1 + |a| * coeffSum t (M + 1)) ^ (M + 1) := (pow_succ' _ M).symm

private lemma kernelIterArg_eq_X_mul (K : Type*) [Field K] (p q r : K) (j : ℕ) :
    kernelIterArg K p q r j = PowerSeries.X * ∏ i ∈ Finset.range j, kernelIterSeries K p q r i := by
  induction j with
  | zero => simp [kernelIterArg]
  | succ j ih => rw [kernelIterArg, Finset.prod_range_succ, ← mul_assoc, ← ih]; rfl

private lemma poly_bound_prod_kernelIter (p q r : ℝ) (M : ℕ) :
    ∃ C ≥ 0, ∃ D : ℕ, ∀ j : ℕ,
      coeffSum (∏ i ∈ Finset.range j, kernelIterSeries ℝ p q r i) M ≤ C * ((j : ℝ) + 1) ^ D := by
  set u := kernelIterSeries ℝ p q r
  set w := kernelIterArg ℝ p q r
  set P : ℕ → PowerSeries ℝ := fun j ↦ ∏ i ∈ Finset.range j, u i
  induction M with
  | zero =>
    refine ⟨1, zero_le_one, 0, fun j ↦ ?_⟩
    unfold coeffSum
    have h0 : PowerSeries.coeff 0 (P j) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
      exact Finset.prod_eq_one fun i _ ↦ constantCoeff_kernelIterSeries ℝ p q r i
    rw [Finset.sum_range_one, h0, abs_one, pow_zero, mul_one]
  | succ M ih =>
    obtain ⟨C₀, hC₀, D₀, hP_M⟩ := ih
    have hPM' : ∀ i : ℕ, coeffSum (P i) M ≤ C₀ * ((i : ℝ) + 1) ^ D₀ := hP_M
    have hw_M : ∀ i : ℕ, coeffSum (w i) M ≤ C₀ * ((i : ℝ) + 1) ^ D₀ := fun i ↦ by
      have hle : coeffSum (w i) M ≤ coeffSum (w i) (M + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
          (fun _ _ _ ↦ abs_nonneg _)
      have hX : coeffSum (w i) (M + 1) = coeffSum (P i) M := by
        dsimp [w, P]; rw [kernelIterArg_eq_X_mul, coeffSum_X_mul]
      exact hle.trans (hX.trans_le (hP_M i))
    set C₁ := |q - r| * C₀ * (1 + |p - r| * C₀) ^ M
    set D₁ := D₀ + D₀ * M
    have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (abs_nonneg _) hC₀)
      (pow_nonneg (by linarith [mul_nonneg (abs_nonneg (p - r)) hC₀]) M)
    have hstep : ∀ i : ℕ, coeffSum (P (i + 1)) (M + 1) ≤
        coeffSum (P i) (M + 1) + (C₀ * C₁) * ((i : ℝ) + 1) ^ (D₀ + D₁) := by
      intro i
      set ψ := (1 - PowerSeries.C (p - r) * w i)⁻¹
      set g := PowerSeries.C (q - r) * P i * ψ
      have hu_sub : u i - 1 = PowerSeries.X * g := by
        have hinv := PowerSeries.mul_inv_cancel (1 - PowerSeries.C (p - r) * w i)
          (by dsimp [w]; simp)
        have hw_eq : w i = PowerSeries.X * P i := kernelIterArg_eq_X_mul ℝ p q r i
        calc u i - 1
            = (1 - PowerSeries.C (p - q) * w i) * ψ -
                ((1 - PowerSeries.C (p - r) * w i) * ψ) := by rw [hinv]; rfl
          _ = PowerSeries.C (q - r) * w i * ψ := by simp only [map_sub]; ring
          _ = PowerSeries.X * g := by rw [hw_eq]; dsimp [g]; ring
      have hP_succ : P (i + 1) = P i + PowerSeries.X * (P i * g) := by
        have h1 : P (i + 1) = P i * u i := Finset.prod_range_succ u i
        calc P (i + 1) = P i + P i * (u i - 1) := by rw [h1]; ring
          _ = P i + PowerSeries.X * (P i * g) := by rw [hu_sub]; ring
      have htri : coeffSum (P (i + 1)) (M + 1) ≤
          coeffSum (P i) (M + 1) + coeffSum (P i * g) M := by
        rw [hP_succ, ← coeffSum_X_mul (P i * g) M]
        unfold coeffSum
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq Finset.sum_add_distrib
        rw [map_add]; exact abs_add_le _ _
      have hg_bound : coeffSum g M ≤ C₁ * ((i : ℝ) + 1) ^ D₁ := by
        have hC_qr : coeffSum (PowerSeries.C (q - r)) M = |q - r| := by
          unfold coeffSum; rw [Finset.sum_range_succ']; simp
        have hi_nn : 0 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
        have hψ_bound : coeffSum ψ M ≤ (1 + |p - r| * C₀) ^ M * ((i : ℝ) + 1) ^ (D₀ * M) := by
          have h1 : 1 ≤ ((i : ℝ) + 1) ^ D₀ := one_le_pow₀ (by linarith)
          have h2 : 1 + |p - r| * coeffSum (w i) M ≤ (1 + |p - r| * C₀) * ((i : ℝ) + 1) ^ D₀ := by
            have := hw_M i; nlinarith [abs_nonneg (p - r)]
          have hw_nn : 0 ≤ 1 + |p - r| * coeffSum (w i) M := by
            linarith [mul_nonneg (abs_nonneg (p - r)) (coeffSum_nonneg (w i) M)]
          calc coeffSum ψ M ≤ (1 + |p - r| * coeffSum (w i) M) ^ M :=
                coeffSum_inv_le (p - r) (w i) (constantCoeff_kernelIterArg ℝ p q r i) M
            _ ≤ ((1 + |p - r| * C₀) * ((i : ℝ) + 1) ^ D₀) ^ M :=
                pow_le_pow_left₀ hw_nn h2 M
            _ = (1 + |p - r| * C₀) ^ M * ((i : ℝ) + 1) ^ (D₀ * M) := by rw [mul_pow, ← pow_mul]
        calc coeffSum g M
            ≤ coeffSum (PowerSeries.C (q - r) * P i) M * coeffSum ψ M := coeffSum_mul_le _ _ M
          _ ≤ (coeffSum (PowerSeries.C (q - r)) M * coeffSum (P i) M) * coeffSum ψ M :=
              mul_le_mul_of_nonneg_right (coeffSum_mul_le _ _ M) (coeffSum_nonneg ψ M)
          _ ≤ (|q - r| * (C₀ * ((i : ℝ) + 1) ^ D₀)) *
                ((1 + |p - r| * C₀) ^ M * ((i : ℝ) + 1) ^ (D₀ * M)) := by
              rw [hC_qr]; exact mul_le_mul
                (mul_le_mul_of_nonneg_left (hPM' i) (abs_nonneg _)) hψ_bound
                (coeffSum_nonneg ψ M)
                (mul_nonneg (abs_nonneg _) (mul_nonneg hC₀ (pow_nonneg hi_nn D₀)))
          _ = C₁ * ((i : ℝ) + 1) ^ D₁ := by dsimp [C₁, D₁]; rw [pow_add]; ring
      have hi_nn : 0 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
      calc coeffSum (P (i + 1)) (M + 1)
          ≤ coeffSum (P i) (M + 1) + coeffSum (P i * g) M := htri
        _ ≤ coeffSum (P i) (M + 1) + coeffSum (P i) M * coeffSum g M :=
            add_le_add_right (coeffSum_mul_le (P i) g M) _
        _ ≤ coeffSum (P i) (M + 1) + (C₀ * ((i : ℝ) + 1) ^ D₀) * (C₁ * ((i : ℝ) + 1) ^ D₁) :=
            add_le_add_right (mul_le_mul (hPM' i) hg_bound (coeffSum_nonneg g M)
              (mul_nonneg hC₀ (pow_nonneg hi_nn D₀))) _
        _ = coeffSum (P i) (M + 1) + (C₀ * C₁) * ((i : ℝ) + 1) ^ (D₀ + D₁) := by
            rw [pow_add]; ring
    have hCC : 0 ≤ C₀ * C₁ := mul_nonneg hC₀ hC₁
    have hC_nn : 0 ≤ 1 + C₀ * C₁ := add_nonneg zero_le_one hCC
    refine ⟨1 + C₀ * C₁, hC_nn, D₀ + D₁ + 1, fun j ↦ ?_⟩
    induction j with
    | zero =>
      unfold coeffSum; rw [Finset.sum_range_succ']
      have h0 : PowerSeries.coeff 0 (P 0) = 1 := by simp [P]
      have htail : ∑ k ∈ Finset.range (M + 1), |PowerSeries.coeff (k + 1) (P 0)| = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [P]
      rw [h0, htail]; simp; linarith
    | succ j ihj =>
      change coeffSum (P j) (M + 1) ≤ (1 + C₀ * C₁) * ((j : ℝ) + 1) ^ (D₀ + D₁ + 1) at ihj
      have hj1 : ((j : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hpow_mono : ((j : ℝ) + 1) ^ (D₀ + D₁) ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) :=
        pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hj1 _
      have hpow_nn : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) :=
        pow_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]) _
      have hterm1 : (1 + C₀ * C₁) * ((j : ℝ) + 1) ^ (D₀ + D₁) * ((j : ℝ) + 1) ≤
          (1 + C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) * ((j : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_mono hC_nn)
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hC1_le : C₀ * C₁ ≤ (1 + C₀ * C₁) * 1 := by linarith
      have hterm2 : (C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) ≤
          (1 + C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) * 1 := by
        calc (C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁)
            ≤ ((1 + C₀ * C₁) * 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) :=
              mul_le_mul_of_nonneg_right hC1_le hpow_nn
          _ = (1 + C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) * 1 := by ring
      calc coeffSum (P (j + 1)) (M + 1)
          ≤ coeffSum (P j) (M + 1) + (C₀ * C₁) * ((j : ℝ) + 1) ^ (D₀ + D₁) := hstep j
        _ ≤ (1 + C₀ * C₁) * ((j : ℝ) + 1) ^ (D₀ + D₁ + 1) +
              (C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) :=
            add_le_add ihj (mul_le_mul_of_nonneg_left hpow_mono hCC)
        _ = (1 + C₀ * C₁) * ((j : ℝ) + 1) ^ (D₀ + D₁) * ((j : ℝ) + 1) +
              (C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) := by rw [pow_succ]; ring
        _ ≤ (1 + C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) * ((j : ℝ) + 1) +
              (1 + C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁) * 1 := add_le_add hterm1 hterm2
        _ = (1 + C₀ * C₁) * (((j + 1 : ℕ) : ℝ) + 1) ^ (D₀ + D₁ + 1) := by
            rw [pow_succ]; push_cast; ring

private lemma coeffSum_subst_le (f P : PowerSeries ℝ) (hf0 : PowerSeries.constantCoeff f = 0)
    (n : ℕ) :
    coeffSum (f.subst (PowerSeries.X * P)) n ≤ coeffSum f n * (1 + coeffSum P n) ^ n := by
  set w := PowerSeries.X * P
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hsubst : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
  obtain ⟨g, hg⟩ := powerSeries_trunc_at ℝ f hf0 n
  have hcoeff_eq : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (f.subst w) =
        ∑ k ∈ Finset.Icc 1 n, PowerSeries.coeff k f * PowerSeries.coeff m (w ^ k) := by
    intro m hm
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    conv_lhs => rw [hg]
    rw [PowerSeries.subst_add hsubst, PowerSeries.subst_mul hsubst, PowerSeries.subst_pow hsubst,
      PowerSeries.subst_X hsubst]
    have hrem : PowerSeries.coeff m (w ^ (n + 1) * g.subst w) = 0 := by
      have : w ^ (n + 1) * g.subst w =
          PowerSeries.X ^ (n + 1) * (P ^ (n + 1) * g.subst w) := by
        dsimp [w]; rw [mul_pow]; ring
      rw [this, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [map_add, hrem, add_zero, subst_finset_sum hsubst, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.subst_mul hsubst, PowerSeries.subst_pow hsubst, PowerSeries.subst_X hsubst,
      PowerSeries.subst_C]
    change PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff k f) * w ^ k) =
      PowerSeries.coeff k f * PowerSeries.coeff m (w ^ k)
    rw [PowerSeries.coeff_C_mul]
  have hw_le : coeffSum w n ≤ coeffSum P n := by
    have h1 : coeffSum w n ≤ coeffSum w (n + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        (fun _ _ _ ↦ abs_nonneg _)
    rwa [coeffSum_X_mul] at h1
  unfold coeffSum
  calc ∑ m ∈ Finset.range (n + 1), |PowerSeries.coeff m (f.subst w)|
      ≤ ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 n,
          |PowerSeries.coeff k f| * |PowerSeries.coeff m (w ^ k)| := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [hcoeff_eq m hm]
        calc |∑ k ∈ Finset.Icc 1 n, PowerSeries.coeff k f * PowerSeries.coeff m (w ^ k)|
            ≤ ∑ k ∈ Finset.Icc 1 n,
                |PowerSeries.coeff k f * PowerSeries.coeff m (w ^ k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.Icc 1 n,
                |PowerSeries.coeff k f| * |PowerSeries.coeff m (w ^ k)| :=
              Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ = ∑ k ∈ Finset.Icc 1 n, |PowerSeries.coeff k f| *
          ∑ m ∈ Finset.range (n + 1), |PowerSeries.coeff m (w ^ k)| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 n, |PowerSeries.coeff k f| * (1 + coeffSum P n) ^ n := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
        calc ∑ m ∈ Finset.range (n + 1), |PowerSeries.coeff m (w ^ k)|
            = coeffSum (w ^ k) n := rfl
          _ ≤ (coeffSum w n) ^ k := coeffSum_pow_le w k n
          _ ≤ (1 + coeffSum P n) ^ k :=
              pow_le_pow_left₀ (coeffSum_nonneg w n) (by linarith) k
          _ ≤ (1 + coeffSum P n) ^ n :=
              pow_le_pow_right₀ (by linarith [coeffSum_nonneg P n]) hk_le
    _ = (∑ k ∈ Finset.Icc 1 n, |PowerSeries.coeff k f|) * (1 + coeffSum P n) ^ n := by
        rw [Finset.sum_mul]
    _ ≤ (∑ k ∈ Finset.range (n + 1), |PowerSeries.coeff k f|) * (1 + coeffSum P n) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [coeffSum_nonneg P n]) n)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun _ _ _ ↦ abs_nonneg _)

/-- **Theorem 3.10, Equation (`\label{ogf}`, line 466)**: for `p q r : ℝ` with `|r| < |q|`
and `1 ≤ n`, the coefficient of $x^n$ in the iterated kernel product-series equals
$b_n(1; p, q, r)$:
$$b_n(1; p, q, r) = \sum_{j \ge 0} [x^n]\left(\frac{r^j (v_j(x) - 1)}{q^{j+1}}
  v_0(x) v_1(x) \cdots v_{j-1}(x)\right).$$ -/
theorem hasSum_coeff_ldaOgfSeries_one {p q r : ℝ} (hrq : |r| < |q|) {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun j : ℕ ↦ PowerSeries.coeff n
        (PowerSeries.C (r ^ j / q ^ (j + 1)) * (kernelIterSeries ℝ p q r j - 1) *
          ∏ i ∈ Finset.range j, kernelIterSeries ℝ p q r i))
      (ldaPoly ℝ n 1 p q r) := by
  have hq : q ≠ 0 := by
    intro h0; subst h0; simp only [abs_zero] at hrq; linarith [abs_nonneg r]
  set f := ldaOgfSeries ℝ 1 p q r
  set P : ℕ → PowerSeries ℝ := fun N ↦ ∏ i ∈ Finset.range N, kernelIterSeries ℝ p q r i
  obtain ⟨C, hC, D, hP⟩ := poly_bound_prod_kernelIter p q r n
  set B_rem := coeffSum f n
  have hB_nn : 0 ≤ B_rem := coeffSum_nonneg f n
  have h1C_nn : 0 ≤ (1 + C) ^ n := pow_nonneg (add_nonneg zero_le_one hC) n
  have hrem_bound : ∀ N : ℕ,
      |PowerSeries.coeff n (P N * f.subst (kernelIterArg ℝ p q r N))| ≤
        (C * B_rem * (1 + C) ^ n) * (((N + 1 : ℕ) : ℝ) ^ (D * (n + 1))) := by
    intro N
    have hN_nn : 0 ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h1 : 1 ≤ ((N : ℝ) + 1) ^ D := one_le_pow₀ (by linarith)
    have h1P : 1 + coeffSum (P N) n ≤ (1 + C) * ((N : ℝ) + 1) ^ D := by
      have := hP N; nlinarith
    have hsubst_le : coeffSum (f.subst (kernelIterArg ℝ p q r N)) n ≤
        B_rem * ((1 + C) ^ n * ((N : ℝ) + 1) ^ (D * n)) := by
      rw [kernelIterArg_eq_X_mul]
      have hf0 : PowerSeries.constantCoeff f = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_ldaOgfSeries_zero ℝ 1 p q r
      calc coeffSum (f.subst (PowerSeries.X * P N)) n
          ≤ B_rem * (1 + coeffSum (P N) n) ^ n := coeffSum_subst_le f (P N) hf0 n
        _ ≤ B_rem * ((1 + C) * ((N : ℝ) + 1) ^ D) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith [coeffSum_nonneg (P N) n]) h1P n) hB_nn
        _ = B_rem * ((1 + C) ^ n * ((N : ℝ) + 1) ^ (D * n)) := by rw [mul_pow, ← pow_mul]
    calc |PowerSeries.coeff n (P N * f.subst (kernelIterArg ℝ p q r N))|
        ≤ coeffSum (P N * f.subst (kernelIterArg ℝ p q r N)) n := abs_coeff_le_coeffSum le_rfl
      _ ≤ coeffSum (P N) n * coeffSum (f.subst (kernelIterArg ℝ p q r N)) n :=
          coeffSum_mul_le _ _ n
      _ ≤ (C * ((N : ℝ) + 1) ^ D) * (B_rem * ((1 + C) ^ n * ((N : ℝ) + 1) ^ (D * n))) :=
          mul_le_mul (hP N) hsubst_le (coeffSum_nonneg _ n) (mul_nonneg hC (pow_nonneg hN_nn D))
      _ = (C * B_rem * (1 + C) ^ n) * (((N + 1 : ℕ) : ℝ) ^ (D * (n + 1))) := by
          push_cast; rw [mul_add D n 1, mul_one, pow_add]; ring
  set α := |r / q|
  have hα0 : 0 ≤ α := abs_nonneg _
  have hα1 : α < 1 := by
    dsimp [α]; rw [abs_div]; exact (div_lt_one (abs_pos.mpr hq)).mpr hrq
  have hlim0 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (D * (n + 1)) * α ^ N) atTop (nhds 0) := by
    have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one (D * (n + 1)) hα0 hα1).comp
      (tendsto_add_atTop_nat 1)
    by_cases hαz : α = 0
    · simp only [hαz, zero_pow_eq]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with N hN; simp [Nat.ne_of_gt hN])
    · convert h0.div_const α using 1
      · ext N; dsimp only [Function.comp_apply]
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hαz]
      · simp
  have hrem_tendsto : Tendsto (fun N : ℕ ↦
      (r / q) ^ N * PowerSeries.coeff n (P N * f.subst (kernelIterArg ℝ p q r N)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hlim0.const_mul (C * B_rem * (1 + C) ^ n))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc α ^ N * |PowerSeries.coeff n (P N * f.subst (kernelIterArg ℝ p q r N))|
        ≤ α ^ N * ((C * B_rem * (1 + C) ^ n) * (((N + 1 : ℕ) : ℝ) ^ (D * (n + 1)))) :=
          mul_le_mul_of_nonneg_left (hrem_bound N) (pow_nonneg hα0 N)
      _ = (C * B_rem * (1 + C) ^ n) * (((N : ℝ) + 1) ^ (D * (n + 1)) * α ^ N) := by
          push_cast; ring
  have hs_norm : Summable fun j : ℕ ↦
      ‖PowerSeries.coeff n
        (PowerSeries.C (r ^ j / q ^ (j + 1)) * (kernelIterSeries ℝ p q r j - 1) * P j)‖ := by
    have hgeom : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (D * (n + 2)) * α ^ j := by
      have hbase : Summable fun j : ℕ ↦ (j : ℝ) ^ (D * (n + 2)) * α ^ j :=
        summable_pow_mul_geometric_of_norm_lt_one (D * (n + 2))
          (by simpa [Real.norm_eq_abs, abs_of_nonneg hα0] using hα1)
      have hshift : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (D * (n + 2)) * α ^ (j + 1) :=
        (summable_nat_add_iff 1).mpr hbase
      by_cases hαz : α = 0
      · simp only [hαz, zero_pow_eq]
        refine (summable_nat_add_iff 1).mp ?_
        exact summable_zero.congr fun j ↦ by simp
      · have hdiv := hshift.div_const α
        refine hdiv.congr fun j ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hαz]
    set K_const := |q|⁻¹ * (1 + (1 + |p - q| * C) * (1 + |p - r| * C) ^ n) * C
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hgeom.mul_left K_const)
    rw [Real.norm_eq_abs, mul_assoc, PowerSeries.coeff_C_mul, abs_mul]
    have hcoeff_rq : |r ^ j / q ^ (j + 1)| = |q|⁻¹ * α ^ j := by
      dsimp [α]; rw [abs_div, abs_pow, abs_pow, abs_div, div_pow, pow_succ]
      field_simp [abs_ne_zero.mpr hq]
    have hj_nn : 0 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1j : 1 ≤ ((j : ℝ) + 1) ^ D := one_le_pow₀ (by linarith)
    have hw_bound : coeffSum (kernelIterArg ℝ p q r j) n ≤ C * ((j : ℝ) + 1) ^ D := by
      have hle : coeffSum (kernelIterArg ℝ p q r j) n ≤
          coeffSum (kernelIterArg ℝ p q r j) (n + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
          (fun _ _ _ ↦ abs_nonneg _)
      have hX : coeffSum (kernelIterArg ℝ p q r j) (n + 1) = coeffSum (P j) n := by
        dsimp [P]; rw [kernelIterArg_eq_X_mul, coeffSum_X_mul]
      exact hle.trans (hX.trans_le (hP j))
    have hu_bound : coeffSum (kernelIterSeries ℝ p q r j) n ≤
        (1 + |p - q| * C) * (1 + |p - r| * C) ^ n * ((j : ℝ) + 1) ^ (D * (n + 1)) := by
      have hnum : coeffSum (1 - PowerSeries.C (p - q) * kernelIterArg ℝ p q r j) n ≤
          (1 + |p - q| * C) * ((j : ℝ) + 1) ^ D := by
        have h1 : coeffSum (1 - PowerSeries.C (p - q) * kernelIterArg ℝ p q r j) n ≤
            1 + |p - q| * coeffSum (kernelIterArg ℝ p q r j) n := by
          unfold coeffSum; rw [Finset.sum_range_succ']
          have h0 :
              |PowerSeries.coeff 0 (1 - PowerSeries.C (p - q) * kernelIterArg ℝ p q r j)| = 1 := by
            simp
          rw [h0, add_comm, Finset.mul_sum]
          have htail :
              ∑ k ∈ Finset.range n,
                |PowerSeries.coeff (k + 1) (1 - PowerSeries.C (p - q) * kernelIterArg ℝ p q r j)| ≤
              ∑ i ∈ Finset.range (n + 1),
                |p - q| * |PowerSeries.coeff i (kernelIterArg ℝ p q r j)| := by
            rw [Finset.sum_range_succ']
            have hstep_le :
                ∑ k ∈ Finset.range n,
                  |PowerSeries.coeff (k + 1)
                    (1 - PowerSeries.C (p - q) * kernelIterArg ℝ p q r j)| ≤
                ∑ k ∈ Finset.range n,
                  |p - q| * |PowerSeries.coeff (k + 1) (kernelIterArg ℝ p q r j)| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [map_sub, PowerSeries.coeff_one,
                ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), zero_sub, abs_neg,
                PowerSeries.coeff_C_mul, abs_mul]
            linarith [mul_nonneg (abs_nonneg (p - q))
              (abs_nonneg (PowerSeries.coeff 0 (kernelIterArg ℝ p q r j)))]
          exact add_le_add_right htail 1
        nlinarith [abs_nonneg (p - q)]
      have hden : coeffSum ((1 - PowerSeries.C (p - r) * kernelIterArg ℝ p q r j)⁻¹) n ≤
          (1 + |p - r| * C) ^ n * ((j : ℝ) + 1) ^ (D * n) := by
        have h2 : 1 + |p - r| * coeffSum (kernelIterArg ℝ p q r j) n ≤
            (1 + |p - r| * C) * ((j : ℝ) + 1) ^ D := by
          nlinarith [abs_nonneg (p - r)]
        have hw0_nn : 0 ≤ 1 + |p - r| * coeffSum (kernelIterArg ℝ p q r j) n := by
          linarith [mul_nonneg (abs_nonneg (p - r)) (coeffSum_nonneg (kernelIterArg ℝ p q r j) n)]
        calc coeffSum ((1 - PowerSeries.C (p - r) * kernelIterArg ℝ p q r j)⁻¹) n
            ≤ (1 + |p - r| * coeffSum (kernelIterArg ℝ p q r j) n) ^ n :=
              coeffSum_inv_le (p - r) (kernelIterArg ℝ p q r j)
                (constantCoeff_kernelIterArg ℝ p q r j) n
          _ ≤ ((1 + |p - r| * C) * ((j : ℝ) + 1) ^ D) ^ n := pow_le_pow_left₀ hw0_nn h2 n
          _ = (1 + |p - r| * C) ^ n * ((j : ℝ) + 1) ^ (D * n) := by rw [mul_pow, ← pow_mul]
      calc coeffSum (kernelIterSeries ℝ p q r j) n
          ≤ coeffSum (1 - PowerSeries.C (p - q) * kernelIterArg ℝ p q r j) n *
              coeffSum ((1 - PowerSeries.C (p - r) * kernelIterArg ℝ p q r j)⁻¹) n :=
            coeffSum_mul_le _ _ n
        _ ≤ ((1 + |p - q| * C) * ((j : ℝ) + 1) ^ D) *
              ((1 + |p - r| * C) ^ n * ((j : ℝ) + 1) ^ (D * n)) :=
            mul_le_mul hnum hden (coeffSum_nonneg _ n)
              (mul_nonneg (by linarith [mul_nonneg (abs_nonneg (p - q)) hC]) (pow_nonneg hj_nn D))
        _ = (1 + |p - q| * C) * (1 + |p - r| * C) ^ n * ((j : ℝ) + 1) ^ (D * (n + 1)) := by
            rw [mul_add D n 1, mul_one, pow_add]; ring
    have hu1_bound : coeffSum (kernelIterSeries ℝ p q r j - 1) n ≤
        (1 + (1 + |p - q| * C) * (1 + |p - r| * C) ^ n) * ((j : ℝ) + 1) ^ (D * (n + 1)) := by
      have htri : coeffSum (kernelIterSeries ℝ p q r j - 1) n ≤
          coeffSum (kernelIterSeries ℝ p q r j) n + 1 := by
        unfold coeffSum; rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have h0 : |PowerSeries.coeff 0 (kernelIterSeries ℝ p q r j - 1)| ≤
            |PowerSeries.coeff 0 (kernelIterSeries ℝ p q r j)| + 1 := by
          rw [map_sub, PowerSeries.coeff_one, ite_eq_left_iff.mpr (by omega)]
          simp
        have htail :
            ∑ k ∈ Finset.range n, |PowerSeries.coeff (k + 1) (kernelIterSeries ℝ p q r j - 1)| =
            ∑ k ∈ Finset.range n, |PowerSeries.coeff (k + 1) (kernelIterSeries ℝ p q r j)| :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [map_sub, PowerSeries.coeff_one,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), sub_zero]
        linarith
      have h1pow : 1 ≤ ((j : ℝ) + 1) ^ (D * (n + 1)) := one_le_pow₀ (by linarith)
      linarith
    have hinner_nn : 0 ≤ (1 + |p - q| * C) * (1 + |p - r| * C) ^ n :=
      mul_nonneg (by linarith [mul_nonneg (abs_nonneg (p - q)) hC])
        (pow_nonneg (by linarith [mul_nonneg (abs_nonneg (p - r)) hC]) n)
    have hprod_bound : |PowerSeries.coeff n ((kernelIterSeries ℝ p q r j - 1) * P j)| ≤
        ((1 + (1 + |p - q| * C) * (1 + |p - r| * C) ^ n) * C) *
          (((j + 1 : ℕ) : ℝ) ^ (D * (n + 2))) := by
      calc |PowerSeries.coeff n ((kernelIterSeries ℝ p q r j - 1) * P j)|
          ≤ coeffSum ((kernelIterSeries ℝ p q r j - 1) * P j) n := abs_coeff_le_coeffSum le_rfl
        _ ≤ coeffSum (kernelIterSeries ℝ p q r j - 1) n * coeffSum (P j) n :=
            coeffSum_mul_le _ _ n
        _ ≤ ((1 + (1 + |p - q| * C) * (1 + |p - r| * C) ^ n) * ((j : ℝ) + 1) ^ (D * (n + 1))) *
              (C * ((j : ℝ) + 1) ^ D) :=
            mul_le_mul hu1_bound (hP j) (coeffSum_nonneg _ n)
              (mul_nonneg (by linarith) (pow_nonneg hj_nn (D * (n + 1))))
        _ = ((1 + (1 + |p - q| * C) * (1 + |p - r| * C) ^ n) * C) *
              (((j + 1 : ℕ) : ℝ) ^ (D * (n + 2))) := by
            push_cast; have hexp : D * (n + 1) + D = D * (n + 2) := by ring
            rw [← hexp, pow_add]; ring
    rw [hcoeff_rq]
    calc |q|⁻¹ * α ^ j * |PowerSeries.coeff n ((kernelIterSeries ℝ p q r j - 1) * P j)|
        ≤ (|q|⁻¹ * α ^ j) * (((1 + (1 + |p - q| * C) * (1 + |p - r| * C) ^ n) * C) *
            (((j + 1 : ℕ) : ℝ) ^ (D * (n + 2)))) :=
          mul_le_mul_of_nonneg_left hprod_bound
            (mul_nonneg (inv_nonneg.mpr (abs_nonneg q)) (pow_nonneg hα0 j))
      _ = K_const * (((j + 1 : ℕ) : ℝ) ^ (D * (n + 2)) * α ^ j) := by dsimp [K_const]; ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs_norm]
  have heq_partial : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, PowerSeries.coeff n
        (PowerSeries.C (r ^ j / q ^ (j + 1)) * (kernelIterSeries ℝ p q r j - 1) * P j)) =
      ldaPoly ℝ n 1 p q r -
        (r / q) ^ N * PowerSeries.coeff n (P N * f.subst (kernelIterArg ℝ p q r N)) := by
    intro N
    have hiter := congrArg (PowerSeries.coeff n) (ldaOgfSeries_one_iter_eq ℝ p hq r N)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [coeff_ldaOgfSeries_succ, ldaShiftedPoly_eval_one, map_add, map_sum,
      mul_assoc (PowerSeries.C ((r / q) ^ N)), PowerSeries.coeff_C_mul] at hiter
    linear_combination -hiter
  simp_rw [heq_partial]
  simpa using tendsto_const_nhds.sub hrem_tendsto

private lemma coeff_kernelRhoSeries_zero_one_half {t : PowerSeries ℚ}
    (ht0 : PowerSeries.constantCoeff t = 0) :
    PowerSeries.coeff 0 (kernelRhoSeries ℚ 0 1 (1 / 2) t) = 1 ∧
      PowerSeries.coeff 1 (kernelRhoSeries ℚ 0 1 (1 / 2) t) =
        (1 / 2 : ℚ) * PowerSeries.coeff 1 t ∧
      PowerSeries.coeff 2 (kernelRhoSeries ℚ 0 1 (1 / 2) t) =
        (1 / 2 : ℚ) * PowerSeries.coeff 2 t - (1 / 4 : ℚ) * (PowerSeries.coeff 1 t) ^ 2 := by
  set den : PowerSeries ℚ := 1 - PowerSeries.C (0 - (1 / 2 : ℚ)) * t
  have hden0 : PowerSeries.coeff 0 den = 1 := by
    simp [den, PowerSeries.coeff_zero_eq_constantCoeff, ht0]
  have hden1 : PowerSeries.coeff 1 den = (1 / 2 : ℚ) * PowerSeries.coeff 1 t := by
    simp [den]
  have hden2 : PowerSeries.coeff 2 den = (1 / 2 : ℚ) * PowerSeries.coeff 2 t := by
    simp [den]
  have hinv : den * den⁻¹ = 1 := PowerSeries.mul_inv_cancel den (by simp [den, ht0])
  have hc0 : PowerSeries.coeff 0 den⁻¹ = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hinv
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hden0, one_mul, PowerSeries.coeff_one, ite_eq_left_iff.mpr (by omega)] at h0
    exact h0
  have hc1 : PowerSeries.coeff 1 den⁻¹ = -(1 / 2 : ℚ) * PowerSeries.coeff 1 t := by
    have h1 := congrArg (PowerSeries.coeff 1) hinv
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    dsimp only at h1
    rw [Nat.sub_zero, Nat.sub_self, hden0, hden1, hc0, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega)] at h1
    linarith
  have hc2 : PowerSeries.coeff 2 den⁻¹ =
      (1 / 4 : ℚ) * (PowerSeries.coeff 1 t) ^ 2 - (1 / 2 : ℚ) * PowerSeries.coeff 2 t := by
    have h2 := congrArg (PowerSeries.coeff 2) hinv
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    dsimp only at h2
    rw [Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self,
      hden0, hden1, hden2, hc0, hc1, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega)] at h2
    linarith
  have hrho : kernelRhoSeries ℚ 0 1 (1 / 2) t = (1 - PowerSeries.C (0 - (1 : ℚ)) * t) * den⁻¹ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hrho, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, ht0, hc0]
  · rw [hrho, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, ht0, hc0, hc1]; ring
  · rw [hrho, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, ht0, hc0, hc1, hc2]; ring

/-- **Erratum counterexample for `arXiv:2203.07532v1` (Section 3, Theorem 3.10, line 468)**:
Iterating the kernel-method identity `ldaOgfSeries_one_kernel_eq` substitutes
`x ↦ x v_0(x) \cdots v_{j-1}(x)`, giving `v_j(x) = kernelIterSeries ℚ p q r j =
\rho(x v_0(x) \cdots v_{j-1}(x))`. At `p = 0, q = 1, r = 1/2` (which satisfy `q ≠ 0` and
`|r| < |q|`), the `[x^2]` coefficient of the true second factor `v_2(x)` is `1/4`, whereas the
printed single-factor recursion `\rho(x v_1(x))` has `[x^2]` coefficient `0` (and the true
polynomial value is `b_2(1; 0, 1, 1/2) = 1/2`). -/
theorem kernelIterSeries_line468_counterexample :
    PowerSeries.coeff 2 (kernelIterSeries ℚ 0 1 (1 / 2) 2) = 1 / 4 ∧
      PowerSeries.coeff 2
        (kernelRhoSeries ℚ 0 1 (1 / 2) (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 1)) = 0 ∧
      ldaPoly ℚ 2 1 0 1 (1 / 2) = 1 / 2 := by
  have hv0_0 : PowerSeries.coeff 0 (kernelIterSeries ℚ 0 1 (1 / 2) 0) = 1 :=
    (coeff_kernelRhoSeries_zero_one_half (t := PowerSeries.X) (by simp)).1
  have hv0_1 : PowerSeries.coeff 1 (kernelIterSeries ℚ 0 1 (1 / 2) 0) = 1 / 2 := by
    simpa [kernelIterSeries, kernelIterArg] using
      (coeff_kernelRhoSeries_zero_one_half (t := PowerSeries.X) (by simp)).2.1
  have hw1_0 : PowerSeries.constantCoeff (kernelIterArg ℚ 0 1 (1 / 2) 1) = 0 :=
    constantCoeff_kernelIterArg ℚ 0 1 (1 / 2) 1
  have hw1_1 : PowerSeries.coeff 1 (kernelIterArg ℚ 0 1 (1 / 2) 1) = 1 := by
    change PowerSeries.coeff 1 (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 0) = 1
    rw [coeff_X_mul_succ, hv0_0]
  have hw1_2 : PowerSeries.coeff 2 (kernelIterArg ℚ 0 1 (1 / 2) 1) = 1 / 2 := by
    change PowerSeries.coeff 2 (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 0) = 1 / 2
    rw [coeff_X_mul_succ, hv0_1]
  have hv1_0 : PowerSeries.coeff 0 (kernelIterSeries ℚ 0 1 (1 / 2) 1) = 1 :=
    (coeff_kernelRhoSeries_zero_one_half hw1_0).1
  have hv1_1 : PowerSeries.coeff 1 (kernelIterSeries ℚ 0 1 (1 / 2) 1) = 1 / 2 := by
    change PowerSeries.coeff 1 (kernelRhoSeries ℚ 0 1 (1 / 2) (kernelIterArg ℚ 0 1 (1 / 2) 1)) =
      1 / 2
    rw [(coeff_kernelRhoSeries_zero_one_half hw1_0).2.1, hw1_1]; ring
  have hw2_0 : PowerSeries.constantCoeff (kernelIterArg ℚ 0 1 (1 / 2) 2) = 0 :=
    constantCoeff_kernelIterArg ℚ 0 1 (1 / 2) 2
  have hw1_0' : PowerSeries.coeff 0 (kernelIterArg ℚ 0 1 (1 / 2) 1) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hw1_0
  have hw2_1 : PowerSeries.coeff 1 (kernelIterArg ℚ 0 1 (1 / 2) 2) = 1 := by
    change PowerSeries.coeff 1
      (kernelIterArg ℚ 0 1 (1 / 2) 1 * kernelIterSeries ℚ 0 1 (1 / 2) 1) = 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_self, hw1_0', hw1_1, hv1_0]
    ring
  have hw2_2 : PowerSeries.coeff 2 (kernelIterArg ℚ 0 1 (1 / 2) 2) = 1 := by
    change PowerSeries.coeff 2
      (kernelIterArg ℚ 0 1 (1 / 2) 1 * kernelIterSeries ℚ 0 1 (1 / 2) 1) = 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only
    rw [Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self,
      hw1_0', hw1_1, hw1_2, hv1_0, hv1_1]
    ring
  have hv2_2 : PowerSeries.coeff 2 (kernelIterSeries ℚ 0 1 (1 / 2) 2) = 1 / 4 := by
    change PowerSeries.coeff 2 (kernelRhoSeries ℚ 0 1 (1 / 2) (kernelIterArg ℚ 0 1 (1 / 2) 2)) =
      1 / 4
    rw [(coeff_kernelRhoSeries_zero_one_half hw2_0).2.2, hw2_1, hw2_2]; ring
  have hbad_0 : PowerSeries.constantCoeff
      (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 1) = 0 := by simp
  have hbad_1 : PowerSeries.coeff 1 (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 1) = 1 := by
    rw [coeff_X_mul_succ, hv1_0]
  have hbad_2 : PowerSeries.coeff 2
      (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 1) = 1 / 2 := by
    rw [coeff_X_mul_succ, hv1_1]
  have hbad2 : PowerSeries.coeff 2
      (kernelRhoSeries ℚ 0 1 (1 / 2) (PowerSeries.X * kernelIterSeries ℚ 0 1 (1 / 2) 1)) = 0 := by
    rw [(coeff_kernelRhoSeries_zero_one_half hbad_0).2.2, hbad_1, hbad_2]; ring
  have hb2 : ldaPoly ℚ 2 1 0 1 (1 / 2) = 1 / 2 := by
    rw [ldaPoly_def, show (Finset.Icc 1 2 : Finset ℕ) = insert 1 {2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ldaRefinedPoly_succ ℚ (by omega : 2 ≤ 2) (i := 1) (by omega) (by omega),
      ldaRefinedPoly_succ_self_eq_mul_ldaPoly ℚ (by omega : 2 ≤ 2)]
    simp [ldaPoly_def, ldaRefinedPoly_one_one]
  exact ⟨hv2_2, hbad2, hb2⟩

end KernelOrdinaryGF

end Papers.arxiv_2203_07532
