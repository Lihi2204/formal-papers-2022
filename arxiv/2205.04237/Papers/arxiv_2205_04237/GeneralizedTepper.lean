module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mortaza Bayat, Hossein Teimoori Faal, "A
   Generalization of Tepper's Identity", arXiv:2205.04237 (v1),
   https://arxiv.org/abs/2205.04237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_04237.TepperAndWilson

/-!
# Polynomial Generalizations of Tepper's Identity

This module formalizes Section 4 of Mortaza Bayat and Hossein Teimoori Faal,
*A Generalization of Tepper's Identity* (`arXiv:2205.04237v1`).

## Main declarations

- `Papers.arxiv_2205_04237.alternating_choose_mul_sub_pow_eq_zero`: Lemma 4.1 (displaying
  Eq. (10)), vanishing of `∑_{k=0}^n (-1)^k * C(n, k) * (x - k)^m` for `m < n`.
- `Papers.arxiv_2205_04237.alternating_choose_mul_poly_eval_eq_zero`: Remark 4.2, vanishing of
  `∑_{k=0}^n (-1)^k * C(n, k) * P(x - k)` when `P.natDegree < n`.
- `Papers.arxiv_2205_04237.generalized_tepper_identity_of_natDegree_le` and
  `Papers.arxiv_2205_04237.generalized_tepper_identity`: Theorem 4.3 (The Generalized Tepper's
  Identity), showing `∑_{k=0}^n (-1)^k * C(n, k) * P(x - k) = P.coeff n * n!`.
- `Papers.arxiv_2205_04237.printed_thm4_3_proof_display_counterexample`: counterexample to the
  printed intermediate summation display in the proof of Theorem 4.3.
- `Papers.arxiv_2205_04237.scaled_generalized_tepper_identity_of_natDegree_le`,
  `Papers.arxiv_2205_04237.scaled_generalized_tepper_identity`, and
  `Papers.arxiv_2205_04237.scaled_generalized_tepper_identity_real_pos`: unconditional proof of
  the scaled generalization conjectured as Conjecture 4.5 (`main.tex`, lines 416–425).
- `Papers.arxiv_2205_04237.tepper_quadratic_sanity_check`: concrete degree-2 real-polynomial
  evaluation verifying non-vacuity on the intended domain.

## Source correspondence

- Lemma 4.1 (`main.tex`, lines 330–346, displaying Eq. (10)):
  `alternating_choose_mul_sub_pow_eq_zero`.
- Remark 4.2 (`main.tex`, lines 348–356, displaying Eq. (11)):
  `alternating_choose_mul_poly_eval_eq_zero`.
- Theorem 4.3 (`main.tex`, lines 358–400, displaying Eq. (12)):
  `generalized_tepper_identity_of_natDegree_le`, `generalized_tepper_identity`.
- Conjecture 4.5 (`main.tex`, lines 416–425, displaying Eq. (13)):
  `scaled_generalized_tepper_identity_of_natDegree_le`, `scaled_generalized_tepper_identity`,
  `scaled_generalized_tepper_identity_real_pos`.
-/

public section

namespace Papers.arxiv_2205_04237

open Finset Polynomial

/-- Lemma 4.1 (`main.tex`, lines 330–346, displaying Eq. (10)): for any `m < n` and any element `x`
of a commutative ring `R`, `∑_{k=0}^n (-1)^k * C(n, k) * (x - k)^m = 0`. -/
theorem alternating_choose_mul_sub_pow_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    (hmn : m < n) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ m = 0 := by
  have hexp :
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ m =
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : R) * x ^ j *
              ((-1 : R) ^ k * (n.choose k : R) * (-(k : R)) ^ (m - j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_eq_add_neg, add_pow x (-(k : R)) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m - j = n - (n - m + j) := by omega
  rw [hsub, ← Finset.mul_sum, alternating_choose_mul_neg_pow_eq_zero (by omega) (by omega),
    mul_zero]

/-- Remark 4.2 (`main.tex`, lines 348–356): for any polynomial `P` over a commutative ring `R`
with `P.natDegree < n`, `∑_{k=0}^n (-1)^k * C(n, k) * P(x - k) = 0`. -/
theorem alternating_choose_mul_poly_eval_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {P : R[X]} (hPn : P.natDegree < n) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (x - (k : R)) = 0 := by
  have hexp :
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (x - (k : R)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range n,
            P.coeff i * ((-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ i) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range' hPn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [← Finset.mul_sum, alternating_choose_mul_sub_pow_eq_zero hin x, mul_zero]

/-- Theorem 4.3 (`main.tex`, lines 358–400, bound form `P.natDegree ≤ n`): for any polynomial `P`
of degree at most `n` over a commutative ring `R`,
`∑_{k=0}^n (-1)^k * C(n, k) * P(x - k) = P.coeff n * n!`. -/
theorem generalized_tepper_identity_of_natDegree_le {R : Type*} [CommRing R] {n : ℕ}
    {P : R[X]} (hPn : P.natDegree ≤ n) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (x - (k : R)) =
      P.coeff n * (n.factorial : R) := by
  have hexp :
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (x - (k : R)) =
        ∑ i ∈ Finset.range (n + 1),
          P.coeff i *
            ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ i := by
    have h1 :
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (x - (k : R)) =
          ∑ k ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n + 1),
              P.coeff i * ((-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPn), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp, Finset.sum_range_succ]
  have hlower :
      ∑ i ∈ Finset.range n,
          P.coeff i *
            ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ i =
        0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [alternating_choose_mul_sub_pow_eq_zero (Finset.mem_range.mp hi) x, mul_zero]
  rw [hlower, zero_add, tepper_identity n x]

/-- Theorem 4.3 (`main.tex`, lines 358–400, The Generalized Tepper's Identity): for any polynomial
`P` of degree `n` over a commutative ring `R`,
`∑_{k=0}^n (-1)^k * C(n, k) * P(x - k) = P.coeff n * n!`. -/
theorem generalized_tepper_identity {R : Type*} [CommRing R] {n : ℕ}
    {P : R[X]} (hPn : P.natDegree = n) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (x - (k : R)) =
      P.coeff n * (n.factorial : R) :=
  generalized_tepper_identity_of_natDegree_le (le_of_eq hPn) x

/-- Counterexample showing that the printed first intermediate equality in the proof of
Theorem 4.3 (`main.tex`, lines 387–390) fails at `n = 1`, `P(x) = 2x + 3`, `x = 0` because the
coefficients `a_i` were omitted inside the sum. -/
theorem printed_thm4_3_proof_display_counterexample :
    let P : ℝ[X] := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
    (∑ k ∈ Finset.range (1 + 1),
        (-1 : ℝ) ^ k * ((1 : ℕ).choose k : ℝ) * P.eval ((0 : ℝ) - (k : ℝ))) ≠
      ∑ i ∈ Finset.range (1 + 1),
        ∑ k ∈ Finset.range (1 + 1),
          (-1 : ℝ) ^ k * ((1 : ℕ).choose k : ℝ) * ((0 : ℝ) - (k : ℝ)) ^ i := by
  dsimp only
  norm_num [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

private theorem shift_scale_linear_pow_natDegree_le {R : Type*} [CommRing R] (x l : R) (i : ℕ) :
    ((Polynomial.C x + Polynomial.C l * Polynomial.X) ^ i).natDegree ≤ i := by
  calc
    ((Polynomial.C x + Polynomial.C l * Polynomial.X) ^ i).natDegree
        ≤ i * (Polynomial.C x + Polynomial.C l * Polynomial.X).natDegree :=
          Polynomial.natDegree_pow_le
    _ ≤ i * 1 := by
          apply Nat.mul_le_mul_left
          calc
            (Polynomial.C x + Polynomial.C l * Polynomial.X).natDegree
                ≤ max (Polynomial.C x).natDegree (Polynomial.C l * Polynomial.X).natDegree :=
                  Polynomial.natDegree_add_le _ _
            _ ≤ max 0 (0 + 1) := by
                  apply max_le_max
                  · simp
                  · exact (Polynomial.natDegree_mul_le).trans
                      (Nat.add_le_add (by simp) Polynomial.natDegree_X_le)
            _ = 1 := rfl
    _ = i := mul_one i

private theorem shift_scale_linear_pow_coeff_self {R : Type*} [CommRing R] (x l : R) (n : ℕ) :
    ((Polynomial.C x + Polynomial.C l * Polynomial.X) ^ n).coeff n = l ^ n := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    let f : R[X] := (Polynomial.C x + Polynomial.C l * Polynomial.X) ^ m
    have hfdeg : f.natDegree < m + 1 :=
      Nat.lt_succ_of_le (shift_scale_linear_pow_natDegree_le x l m)
    have hsplit :
        (Polynomial.C x + Polynomial.C l * Polynomial.X) ^ (m + 1) =
          f * Polynomial.C x + Polynomial.C l * (f * Polynomial.X) := by
      calc
        (Polynomial.C x + Polynomial.C l * Polynomial.X) ^ (m + 1)
            = f * (Polynomial.C x + Polynomial.C l * Polynomial.X) := pow_succ _ m
        _ = f * Polynomial.C x + Polynomial.C l * (f * Polynomial.X) := by ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_eq_zero_of_natDegree_lt hfdeg, zero_mul, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih, pow_succ']

private theorem sum_range_poly_coeff {R : Type*} [Semiring R] (N : ℕ) (f : ℕ → R[X]) (m : ℕ) :
    (∑ i ∈ Finset.range N, f i).coeff m = ∑ i ∈ Finset.range N, (f i).coeff m := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Finset.sum_range_succ]

/-- Unconditional proof of the scaled generalization of Tepper's identity (`main.tex`,
lines 416–425) for any polynomial `P` of degree at most `n` and any step `l` in a commutative
ring `R`: `∑_{k=0}^n (-1)^k * C(n, k) * P(x - l * k) = P.coeff n * l^n * n!`. -/
theorem scaled_generalized_tepper_identity_of_natDegree_le {R : Type*} [CommRing R] {n : ℕ}
    {P : R[X]} (hPn : P.natDegree ≤ n) (x l : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * (n.choose k : R) * P.eval (x - l * (k : R)) =
      P.coeff n * l ^ n * (n.factorial : R) := by
  let L : R[X] := Polynomial.C x + Polynomial.C l * Polynomial.X
  let Q : R[X] := P.comp L
  have hcomp :
      Q = ∑ i ∈ Finset.range (n + 1), Polynomial.C (P.coeff i) * L ^ i := by
    dsimp only [Q]
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' Polynomial.C (Nat.lt_succ_of_le hPn)]
  have hQdeg : Q.natDegree ≤ n := by
    rw [hcomp]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      (Polynomial.C (P.coeff i) * L ^ i).natDegree
          ≤ (Polynomial.C (P.coeff i)).natDegree + (L ^ i).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + i := Nat.add_le_add (by simp) (shift_scale_linear_pow_natDegree_le x l i)
      _ ≤ n := by omega
  have hQcoeff : Q.coeff n = P.coeff n * l ^ n := by
    rw [hcomp, sum_range_poly_coeff, Finset.sum_range_succ]
    have hlower :
        ∑ i ∈ Finset.range n, (Polynomial.C (P.coeff i) * L ^ i).coeff n = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((shift_scale_linear_pow_natDegree_le x l i).trans_lt (Finset.mem_range.mp hi)),
        mul_zero]
    rw [hlower, zero_add, Polynomial.coeff_C_mul, shift_scale_linear_pow_coeff_self]
  have htep := generalized_tepper_identity_of_natDegree_le hQdeg 0
  have heval :
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * Q.eval (0 - (k : R)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * (n.choose k : R) * P.eval (x - l * (k : R)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Q, L]
    rw [Polynomial.eval_comp]
    simp [sub_eq_add_neg, mul_neg]
  rw [heval, hQcoeff] at htep
  exact htep

/-- Unconditional proof of the scaled generalization of Tepper's identity (`main.tex`,
lines 416–425) for any polynomial `P` of degree `n` and any step `l` in a commutative ring `R`. -/
theorem scaled_generalized_tepper_identity {R : Type*} [CommRing R] {n : ℕ}
    {P : R[X]} (hPn : P.natDegree = n) (x l : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * (n.choose k : R) * P.eval (x - l * (k : R)) =
      P.coeff n * l ^ n * (n.factorial : R) :=
  scaled_generalized_tepper_identity_of_natDegree_le (le_of_eq hPn) x l

/-- Unconditional proof of the Section 4 conjecture (`main.tex`, lines 416–425) for a real
polynomial `P` of degree `n` and a positive integer step `l : ℕ+`. -/
theorem scaled_generalized_tepper_identity_real_pos {n : ℕ} (l : ℕ+)
    {P : ℝ[X]} (hPn : P.natDegree = n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * P.eval (x - ((l : ℕ) : ℝ) * (k : ℝ)) =
      P.coeff n * ((l : ℕ) : ℝ) ^ n * (n.factorial : ℝ) :=
  scaled_generalized_tepper_identity hPn x ((l : ℕ) : ℝ)

/-- Concrete degree-2 real-polynomial sanity check verifying joint satisfiability on the intended
domain (`P(x) = 5x^2 - 3x + 7`, `n = 2`, `l = 3`, `x = 4`). -/
theorem tepper_quadratic_sanity_check :
    let P : ℝ[X] :=
      Polynomial.C 7 - Polynomial.C 3 * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2
    P.natDegree = 2 ∧
      (∑ k ∈ Finset.range (2 + 1),
          (-1 : ℝ) ^ k * ((2 : ℕ).choose k : ℝ) * P.eval ((4 : ℝ) - (3 : ℝ) * (k : ℝ))) =
        P.coeff 2 * (3 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) := by
  dsimp only
  let P : ℝ[X] :=
    Polynomial.C 7 - Polynomial.C 3 * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2
  have hle : P.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_pow_le).trans (by rw [Polynomial.natDegree_X])
  have hge : 2 ≤ P.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    dsimp only [P]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X]
  refine ⟨le_antisymm hle hge, ?_⟩
  norm_num [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    Polynomial.coeff_X]

end Papers.arxiv_2205_04237

end
