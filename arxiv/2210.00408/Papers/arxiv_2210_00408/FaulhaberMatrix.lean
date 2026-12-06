module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luchen Shi, Will McCance, Hongjie Zeng,
   "Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$",
   arXiv:2210.00408, https://arxiv.org/abs/2210.00408v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Faulhaber Matrix Representation of Random Walk Positions

This file formalizes the Faulhaber-based polynomial and matrix recurrence for the number of
reachable positions after an $n$-step nearest-neighbor random walk in $\mathbb{Z}^d$,
following Sections 4 and 5 of Shi, McCance, and Zeng.

## Main declarations

* `powerVec`: the descending monomial power vector $(n^d, n^{d-1}, \dots, n, 1)$.
* `faulhaberStepMatrix`: the $(d+2) \times (d+1)$ transition matrix $M_d^{d+1}$ built from
  Bernoulli numbers and binomial coefficients.
* `walkCoeffVec`, `walkMatrixPoly`: the recursively defined coefficient vector $\mathbf{c}_d$
  and its corresponding degree-$d$ rational polynomial.
* `sum_range_succ_pow_faulhaber`: Faulhaber's formula for $\sum_{k=0}^n k^m$ ($m \ge 1$).
* `faulhaberStepMatrix_mulVec_eval`: the matrix step identity corresponding to the lattice
  walk recurrence.
* `seq_eq_dotProduct_walkCoeffVec`: general recurrence theorem showing any sequence satisfying
  the initial condition $a(1, n) = n + 1$ and the walk recurrence equals
  $\mathbf{c}_d \cdot \mathbf{n}_d(n)$.
* `walkCoeffVec_zero_idx`, `walkCoeffVec_one_idx`, `walkCoeffVec_two_idx`,
  `walkCoeffVec_three_idx`, `walkCoeffVec_four_idx`: closed-form coefficient formulas for
  $c(d, d - j)$ ($j = 0, 1, 2, 3, 4$) derived from `faulhaberStepMatrix`.

## Source correspondence

* Section 4: `powerVec`, `faulhaberStepMatrix`, `walkCoeffVec`, `walkMatrixPoly`,
  `sum_range_succ_pow_faulhaber`, `faulhaberStepMatrix_mulVec_eval`,
  `seq_eq_dotProduct_walkCoeffVec`, and concrete verifications for $d = 1, 2, 3, 4$.
* Section 5 (matrix side): `walkCoeffVec_zero_idx` ($c(d, d)$),
  `walkCoeffVec_one_idx` ($c(d, d-1)$), `walkCoeffVec_two_idx` ($c(d, d-2)$),
  `walkCoeffVec_three_idx` ($c(d, d-3)$), and `walkCoeffVec_four_idx` ($c(d, d-4)$).

## Formalization Notes

* In Section 5.4, the stated closed form for $c(d, d-3)$ omits a factor of $1/6$ (giving
  $2^{d-2} d / (d - 3)!$, which evaluates to $6$ rather than $1$ at $d = 3$). The repaired
  matrix-derived formula is proved in `walkCoeffVec_three_idx`:
  $c(d, d-3) = 2^{d-3} d / (3 (d - 3)!)$ for all $d \ge 3$.
-/

public section

namespace Papers.arxiv_2210_00408

open scoped Nat

/-! ### Power Vectors, Transition Matrices, and Polynomials -/

/-- The descending power vector $\mathbf{n}_d(n) = (n^d, n^{d-1}, \dots, n, 1)$ over
$\mathbb{Q}$. -/
def powerVec (d n : ℕ) (r : Fin (d + 1)) : ℚ :=
  (n : ℚ) ^ (d - r.val)

/-- Definitional unfolding of `powerVec`. -/
theorem powerVec_def (d n : ℕ) (r : Fin (d + 1)) :
    powerVec d n r = (n : ℚ) ^ (d - r.val) :=
  (rfl)

/-- Entry formula for `powerVec`. -/
@[simp, grind =]
theorem powerVec_apply (d n : ℕ) (r : Fin (d + 1)) :
    powerVec d n r = (n : ℚ) ^ (d - r.val) :=
  (rfl)

/-- The $(d+2) \times (d+1)$ Faulhaber transition matrix $M_d^{d+1}$ mapping the degree-$d$
coefficient vector $\mathbf{c}_d$ to $\mathbf{c}_{d+1}$ for $d \ge 1$. -/
def faulhaberStepMatrix (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 1)) ℚ :=
  Matrix.of fun r s =>
    let q := d - s.val
    if s.val = d then
      if r.val = d then 2 else if r.val = d + 1 then 1 else 0
    else if r.val = s.val then
      2 / ((q + 1 : ℕ) : ℚ)
    else if s.val + 2 ≤ r.val ∧ r.val ≤ d then
      2 * bernoulli (r.val - s.val) / ((q + 1 : ℕ) : ℚ) *
        ((q + 1).choose (r.val - s.val) : ℚ)
    else
      0

/-- Definitional unfolding of `faulhaberStepMatrix`. -/
theorem faulhaberStepMatrix_def (d : ℕ) (r : Fin (d + 2)) (s : Fin (d + 1)) :
    faulhaberStepMatrix d r s =
      let q := d - s.val
      if s.val = d then
        if r.val = d then 2 else if r.val = d + 1 then 1 else 0
      else if r.val = s.val then
        2 / ((q + 1 : ℕ) : ℚ)
      else if s.val + 2 ≤ r.val ∧ r.val ≤ d then
        2 * bernoulli (r.val - s.val) / ((q + 1 : ℕ) : ℚ) *
          ((q + 1).choose (r.val - s.val) : ℚ)
      else
        0 :=
  (rfl)

/-- Entry formula for `faulhaberStepMatrix`. -/
@[simp, grind =]
theorem faulhaberStepMatrix_apply (d : ℕ) (r : Fin (d + 2)) (s : Fin (d + 1)) :
    faulhaberStepMatrix d r s =
      let q := d - s.val
      if s.val = d then
        if r.val = d then 2 else if r.val = d + 1 then 1 else 0
      else if r.val = s.val then
        2 / ((q + 1 : ℕ) : ℚ)
      else if s.val + 2 ≤ r.val ∧ r.val ≤ d then
        2 * bernoulli (r.val - s.val) / ((q + 1 : ℕ) : ℚ) *
          ((q + 1).choose (r.val - s.val) : ℚ)
      else
        0 :=
  (rfl)

/-- The coefficient vector $\mathbf{c}_d = (c(d, d), c(d, d-1), \dots, c(d, 0))$ defined
recursively via $\mathbf{c}_1 = (1, 1)$ and $\mathbf{c}_{d+1} = M_d^{d+1}\mathbf{c}_d$
for $d \ge 1$ (with $\mathbf{c}_0 = (1)$). -/
def walkCoeffVec : (d : ℕ) → (Fin (d + 1) → ℚ)
  | 0 => ![1]
  | 1 => ![1, 1]
  | d + 2 => (faulhaberStepMatrix (d + 1)).mulVec (walkCoeffVec (d + 1))

/-- Base value of `walkCoeffVec` at dimension `0`. -/
@[simp]
theorem walkCoeffVec_zero : walkCoeffVec 0 = ![1] :=
  (rfl)

/-- Base value of `walkCoeffVec` at dimension `1`. -/
@[simp]
theorem walkCoeffVec_one : walkCoeffVec 1 = ![1, 1] :=
  (rfl)

/-- Recursive step of `walkCoeffVec` at `d + 2`. -/
theorem walkCoeffVec_succ_succ (d : ℕ) :
    walkCoeffVec (d + 2) = (faulhaberStepMatrix (d + 1)).mulVec (walkCoeffVec (d + 1)) :=
  (rfl)

/-- Recursive step of `walkCoeffVec` for all `d ≥ 1`. -/
theorem walkCoeffVec_succ {d : ℕ} (hd : 1 ≤ d) :
    walkCoeffVec (d + 1) = (faulhaberStepMatrix d).mulVec (walkCoeffVec d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

/-- The rational polynomial $\sum_{r=0}^d c(d, d-r) X^{d-r}$ whose evaluation at $n$ gives
$\mathbf{c}_d \cdot \mathbf{n}_d(n)$. -/
noncomputable def walkMatrixPoly (d : ℕ) : Polynomial ℚ :=
  ∑ r : Fin (d + 1), Polynomial.C (walkCoeffVec d r) * Polynomial.X ^ (d - r.val)

/-- Definitional unfolding of `walkMatrixPoly`. -/
theorem walkMatrixPoly_def (d : ℕ) :
    walkMatrixPoly d =
      ∑ r : Fin (d + 1), Polynomial.C (walkCoeffVec d r) * Polynomial.X ^ (d - r.val) :=
  (rfl)

/-- Evaluating `walkMatrixPoly d` at `n : ℕ` yields the dot product
`dotProduct (walkCoeffVec d) (powerVec d n)`. -/
theorem walkMatrixPoly_eval (d n : ℕ) :
    (walkMatrixPoly d).eval (n : ℚ) = dotProduct (walkCoeffVec d) (powerVec d n) := by
  simp [walkMatrixPoly, dotProduct, powerVec, Polynomial.eval_finsetSum]

/-! ### Faulhaber's Formula and the Matrix Recurrence -/

/-- Faulhaber's power-sum formula for `m ≥ 1`:
$$\sum_{k=0}^n k^m = \frac{n^{m+1}}{m+1} + \frac{n^m}{2}
  + \frac{1}{m+1} \sum_{k=2}^m B_k \binom{m+1}{k} n^{m+1-k}.$$ -/
theorem sum_range_succ_pow_faulhaber {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ m) =
      (n : ℚ) ^ (m + 1) / (m + 1 : ℚ) + (n : ℚ) ^ m / 2 +
        (1 / (m + 1 : ℚ)) *
          ∑ k ∈ Finset.Icc 2 m,
            bernoulli k * ((m + 1).choose k : ℚ) * (n : ℚ) ^ (m + 1 - k) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hrange :
      (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (p + 1)) =
        ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ) ^ (p + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp [zero_pow (Nat.succ_ne_zero p)]
  rw [hrange, sum_Ico_pow n (p + 1)]
  let f : ℕ → ℚ := fun i =>
    bernoulli' i * ((p + 1 + 1).choose i : ℚ) * (n : ℚ) ^ (p + 1 + 1 - i) / ((p + 1 : ℕ) + 1 : ℚ)
  change (∑ i ∈ Finset.range (p + 1 + 1), f i) = _
  rw [show p + 1 + 1 = p + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  have hne : (p + 2 : ℚ) ≠ 0 := by positivity
  have hf0 : f 0 = (n : ℚ) ^ (p + 1 + 1) / ((p + 1 : ℕ) + 1 : ℚ) := by
    simp only [f, bernoulli'_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hf1 : f 1 = (n : ℚ) ^ (p + 1) / 2 := by
    simp only [f, bernoulli'_one, Nat.choose_one_right, show p + 1 + 1 - 1 = p + 1 by omega]
    push_cast
    field_simp
  have hIcc : Finset.Icc 2 (p + 1) = Finset.Ico 2 (p + 2) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have htail :
      (∑ i ∈ Finset.range p, f (i + 2)) =
        (1 / ((p + 1 : ℕ) + 1 : ℚ)) *
          ∑ k ∈ Finset.Icc 2 (p + 1),
            bernoulli k * ((p + 1 + 1).choose k : ℚ) * (n : ℚ) ^ (p + 1 + 1 - k) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show p + 2 - 2 = p by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, add_comm 2 i, bernoulli_eq_bernoulli'_of_ne_one (by omega : i + 2 ≠ 1)]
    push_cast
    ring
  rw [hf0, hf1, htail]
  push_cast
  ring

private lemma faulhaberStepMatrix_col_dot (d : ℕ) (s : Fin (d + 1)) (n : ℕ) :
    (∑ r : Fin (d + 2), faulhaberStepMatrix d r s * powerVec (d + 1) n r) =
      2 * (∑ k ∈ Finset.range (n + 1), powerVec d k s) - powerVec d n s := by
  by_cases hs : s.val = d
  · have hrhs :
        2 * (∑ k ∈ Finset.range (n + 1), powerVec d k s) - powerVec d n s =
          2 * (n : ℚ) + 1 := by
      simp [powerVec, hs, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hrhs]
    let f : Fin (d + 2) → ℚ := fun r => faulhaberStepMatrix d r s * powerVec (d + 1) n r
    change (∑ r : Fin (d + 2), f r) = 2 * (n : ℚ) + 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hzero : (∑ r : Fin d, f r.castSucc.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr : (r : ℕ) < d := r.isLt
      simp [f, faulhaberStepMatrix, hs, hr.ne, (Nat.lt_succ_of_lt hr).ne]
    have hmid : f (Fin.last d).castSucc = 2 * (n : ℚ) := by
      simp [f, faulhaberStepMatrix, powerVec, hs]
    have hlast : f (Fin.last (d + 1)) = 1 := by
      simp [f, faulhaberStepMatrix, powerVec, hs]
    rw [hzero, hmid, hlast, zero_add]
  · have hs_lt : s.val < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) hs
    set m := d - s.val
    have hm : 1 ≤ m := by omega
    have hrhs :
        2 * (∑ k ∈ Finset.range (n + 1), powerVec d k s) - powerVec d n s =
          2 / ((m + 1 : ℕ) : ℚ) * (n : ℚ) ^ (m + 1) +
            ∑ j ∈ Finset.Icc 2 m,
              (2 * bernoulli j / ((m + 1 : ℕ) : ℚ) * ((m + 1).choose j : ℚ)) *
                (n : ℚ) ^ (m + 1 - j) := by
      have hpow : ∀ k, powerVec d k s = (k : ℚ) ^ m := fun k => rfl
      simp_rw [hpow, sum_range_succ_pow_faulhaber hm n]
      calc
        2 * ((n : ℚ) ^ (m + 1) / (m + 1 : ℚ) + (n : ℚ) ^ m / 2 +
            (1 / (m + 1 : ℚ)) * ∑ j ∈ Finset.Icc 2 m,
              bernoulli j * ((m + 1).choose j : ℚ) * (n : ℚ) ^ (m + 1 - j)) -
            (n : ℚ) ^ m
          = 2 * ((n : ℚ) ^ (m + 1) / (m + 1 : ℚ)) +
              (2 * (1 / (m + 1 : ℚ))) * ∑ j ∈ Finset.Icc 2 m,
                bernoulli j * ((m + 1).choose j : ℚ) * (n : ℚ) ^ (m + 1 - j) := by ring
        _ = 2 / ((m + 1 : ℕ) : ℚ) * (n : ℚ) ^ (m + 1) +
              ∑ j ∈ Finset.Icc 2 m,
                (2 * bernoulli j / ((m + 1 : ℕ) : ℚ) * ((m + 1).choose j : ℚ)) *
                  (n : ℚ) ^ (m + 1 - j) := by
            rw [Finset.mul_sum]
            congr 1
            · push_cast
              ring
            · refine Finset.sum_congr rfl fun j _ => ?_
              push_cast
              ring
    rw [hrhs]
    let g : ℕ → ℚ := fun r =>
      (if r = s.val then 2 / ((m + 1 : ℕ) : ℚ) * (n : ℚ) ^ (m + 1) else 0) +
        (if r ∈ Finset.Icc (s.val + 2) d then
          (2 * bernoulli (r - s.val) / ((m + 1 : ℕ) : ℚ) *
            ((m + 1).choose (r - s.val) : ℚ)) * (n : ℚ) ^ (d + 1 - r)
         else 0)
    have hmatch :
        ∀ r : Fin (d + 2),
          faulhaberStepMatrix d r s * powerVec (d + 1) n r = g r.val := by
      intro r
      simp only [faulhaberStepMatrix_apply, hs, ↓reduceIte, powerVec_apply, g, Finset.mem_Icc, m]
      by_cases h1 : r.val = s.val
      · simp [h1, show ¬ (s.val + 2 ≤ s.val) by omega, show d + 1 - s.val = d - s.val + 1 by omega]
      · by_cases h2 : s.val + 2 ≤ r.val ∧ r.val ≤ d
        · simp [h1, h2]
        · simp [h1, h2]
    calc
      (∑ r : Fin (d + 2), faulhaberStepMatrix d r s * powerVec (d + 1) n r)
        = ∑ r : Fin (d + 2), g r.val := Finset.sum_congr rfl fun r _ => hmatch r
      _ = ∑ r ∈ Finset.range (d + 2), g r := Fin.sum_univ_eq_sum_range g (d + 2)
      _ = (∑ r ∈ Finset.range (d + 2),
            if r = s.val then 2 / ((m + 1 : ℕ) : ℚ) * (n : ℚ) ^ (m + 1) else 0) +
            ∑ r ∈ Finset.range (d + 2),
              if r ∈ Finset.Icc (s.val + 2) d then
                (2 * bernoulli (r - s.val) / ((m + 1 : ℕ) : ℚ) *
                  ((m + 1).choose (r - s.val) : ℚ)) * (n : ℚ) ^ (d + 1 - r)
              else 0 := Finset.sum_add_distrib
      _ = 2 / ((m + 1 : ℕ) : ℚ) * (n : ℚ) ^ (m + 1) +
            ∑ j ∈ Finset.Icc 2 m,
              (2 * bernoulli j / ((m + 1 : ℕ) : ℚ) * ((m + 1).choose j : ℚ)) *
                (n : ℚ) ^ (m + 1 - j) := by
          congr 1
          · rw [Finset.sum_ite_eq']
            simp [show s.val < d + 2 by omega]
          · rw [← Finset.sum_filter]
            have hfilt :
                (Finset.range (d + 2)).filter (· ∈ Finset.Icc (s.val + 2) d) =
                  Finset.Icc (s.val + 2) d := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
              omega
            have hIco1 : Finset.Icc (s.val + 2) d = Finset.Ico (s.val + 2) (d + 1) := by
              ext r
              simp only [Finset.mem_Icc, Finset.mem_Ico]
              omega
            have hIco2 : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by
              ext j
              simp only [Finset.mem_Icc, Finset.mem_Ico]
              omega
            rw [hfilt, hIco1, hIco2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
              show d + 1 - (s.val + 2) = m + 1 - 2 by omega]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show s.val + 2 + j - s.val = 2 + j by omega,
              show d + 1 - (s.val + 2 + j) = m + 1 - (2 + j) by omega]

/-- Matrix recurrence identity: for any dimension `d` and coefficient vector `c : Fin (d + 1) → ℚ`,
evaluating `(faulhaberStepMatrix d).mulVec c` against `powerVec (d + 1) n` agrees with
applying the recurrence $2 \sum_{k=0}^n f(k) - f(n)$ to `f(k) = dotProduct c (powerVec d k)`. -/
theorem faulhaberStepMatrix_mulVec_eval {d : ℕ}
    (c : Fin (d + 1) → ℚ) (n : ℕ) :
    dotProduct ((faulhaberStepMatrix d).mulVec c) (powerVec (d + 1) n) =
      2 * (∑ k ∈ Finset.range (n + 1), dotProduct c (powerVec d k)) -
        dotProduct c (powerVec d n) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ s : Fin (d + 1), ∑ r : Fin (d + 2), faulhaberStepMatrix d r s * c s * powerVec (d + 1) n r
      = ∑ s : Fin (d + 1),
          c s * ∑ r : Fin (d + 2), faulhaberStepMatrix d r s * powerVec (d + 1) n r := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ s : Fin (d + 1),
          c s * (2 * (∑ k ∈ Finset.range (n + 1), powerVec d k s) - powerVec d n s) := by
        refine Finset.sum_congr rfl fun s _ => by rw [faulhaberStepMatrix_col_dot]
    _ = (∑ s : Fin (d + 1), ∑ k ∈ Finset.range (n + 1), 2 * (c s * powerVec d k s)) -
          ∑ s : Fin (d + 1), c s * powerVec d n s := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k ∈ Finset.range (n + 1), ∑ s : Fin (d + 1), 2 * (c s * powerVec d k s)) -
          ∑ s : Fin (d + 1), c s * powerVec d n s := by
        rw [Finset.sum_comm]

/-- Any sequence `a : ℕ → ℕ → ℕ` satisfying `a 1 n = n + 1` and the walk recurrence
`a (d + 1) n = 2 * ∑ k ∈ Finset.range (n + 1), a d k - a d n` for `d ≥ 1` is given for all
`d ≥ 1` by the dot product `dotProduct (walkCoeffVec d) (powerVec d n)`. -/
theorem seq_eq_dotProduct_walkCoeffVec (a : ℕ → ℕ → ℕ)
    (h1 : ∀ n, a 1 n = n + 1)
    (hrec : ∀ d ≥ 1, ∀ n, a (d + 1) n = 2 * ∑ k ∈ Finset.range (n + 1), a d k - a d n)
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (a d n : ℚ) = dotProduct (walkCoeffVec d) (powerVec d n) := by
  induction d, hd using Nat.le_induction generalizing n with
  | base =>
    simp [h1 n, dotProduct, walkCoeffVec, powerVec, Fin.sum_univ_two]
  | succ d hd ih =>
    have hle : a d n ≤ 2 * ∑ k ∈ Finset.range (n + 1), a d k := by
      have hmem : a d n ≤ ∑ k ∈ Finset.range (n + 1), a d k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
      omega
    rw [hrec d hd n, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    simp_rw [ih]
    rw [← faulhaberStepMatrix_mulVec_eval (walkCoeffVec d) n, walkCoeffVec_succ hd]

/-- Polynomial evaluation form of `seq_eq_dotProduct_walkCoeffVec`. -/
theorem seq_eq_walkMatrixPoly_eval (a : ℕ → ℕ → ℕ)
    (h1 : ∀ n, a 1 n = n + 1)
    (hrec : ∀ d ≥ 1, ∀ n, a (d + 1) n = 2 * ∑ k ∈ Finset.range (n + 1), a d k - a d n)
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (a d n : ℚ) = (walkMatrixPoly d).eval (n : ℚ) := by
  rw [walkMatrixPoly_eval, seq_eq_dotProduct_walkCoeffVec a h1 hrec hd n]

/-! ### Concrete Verifications for Small Dimensions -/

private lemma bernoulli_three : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

/-- Explicit coefficient vector in dimension `2`: `c_2 = (1, 2, 1)`. -/
theorem walkCoeffVec_two : walkCoeffVec 2 = ![1, 2, 1] := by
  rw [walkCoeffVec_succ_succ, walkCoeffVec_one]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Explicit coefficient vector in dimension `3`: `c_3 = (2/3, 2, 7/3, 1)`. -/
theorem walkCoeffVec_three : walkCoeffVec 3 = ![2 / 3, 2, 7 / 3, 1] := by
  rw [walkCoeffVec_succ_succ, walkCoeffVec_two]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Explicit coefficient vector in dimension `4`: `c_4 = (1/3, 4/3, 8/3, 8/3, 1)`. -/
theorem walkCoeffVec_four : walkCoeffVec 4 = ![1 / 3, 4 / 3, 8 / 3, 8 / 3, 1] := by
  rw [walkCoeffVec_succ_succ, walkCoeffVec_three]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, bernoulli_three,
      show Nat.choose 4 2 = 6 by decide] <;>
    norm_num

/-- Polynomial formula at dimension `1`: $n + 1$. -/
theorem walkMatrixPoly_eval_one (n : ℕ) :
    dotProduct (walkCoeffVec 1) (powerVec 1 n) = (n : ℚ) + 1 := by
  simp [dotProduct, powerVec, Fin.sum_univ_two]

/-- Polynomial formula at dimension `2`: $n^2 + 2n + 1$. -/
theorem walkMatrixPoly_eval_two (n : ℕ) :
    dotProduct (walkCoeffVec 2) (powerVec 2 n) = (n : ℚ) ^ 2 + 2 * (n : ℚ) + 1 := by
  simp [walkCoeffVec_two, dotProduct, powerVec, Fin.sum_univ_three]

/-- Polynomial formula at dimension `3`: $\frac{2}{3}n^3 + 2n^2 + \frac{7}{3}n + 1$. -/
theorem walkMatrixPoly_eval_three (n : ℕ) :
    dotProduct (walkCoeffVec 3) (powerVec 3 n) =
      2 / 3 * (n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 + 7 / 3 * (n : ℚ) + 1 := by
  simp [walkCoeffVec_three, dotProduct, powerVec, Fin.sum_univ_four]

/-- Polynomial formula at dimension `4`:
$\frac{1}{3}n^4 + \frac{4}{3}n^3 + \frac{8}{3}n^2 + \frac{8}{3}n + 1$. -/
theorem walkMatrixPoly_eval_four (n : ℕ) :
    dotProduct (walkCoeffVec 4) (powerVec 4 n) =
      1 / 3 * (n : ℚ) ^ 4 + 4 / 3 * (n : ℚ) ^ 3 + 8 / 3 * (n : ℚ) ^ 2 + 8 / 3 * (n : ℚ) + 1 := by
  simp [walkCoeffVec_four, dotProduct, powerVec, Fin.sum_univ_five]

/-! ### Closed-Form Coefficient Formulas from the Transition Matrix -/

private lemma faulhaberStepMatrix_entry_of_le {d k : ℕ} (hk : k ≤ d) (s : Fin (d + 1)) :
    faulhaberStepMatrix d ⟨k, by omega⟩ s =
      if s.val = k then 2 / ((d - k + 1 : ℕ) : ℚ)
      else if s.val + 2 ≤ k then
        2 * bernoulli (k - s.val) / ((d - s.val + 1 : ℕ) : ℚ) *
          ((d - s.val + 1).choose (k - s.val) : ℚ)
      else 0 := by
  simp only [faulhaberStepMatrix_apply]
  by_cases hsd : s.val = d
  · simp only [hsd, ↓reduceIte]
    by_cases hk_eq : k = d
    · simp [hk_eq]
    · have hk_lt : k < d := lt_of_le_of_ne hk hk_eq
      simp [hk_eq, (Nat.lt_succ_of_lt hk_lt).ne, show d ≠ k by omega,
        show ¬ (d + 2 ≤ k) by omega]
  · simp only [hsd, ↓reduceIte]
    by_cases hk_eq : k = s.val
    · simp [hk_eq]
    · by_cases hk_ge : s.val + 2 ≤ k
      · simp [hk_eq, hk_ge, hk, show s.val ≠ k by omega]
      · simp [hk_eq, hk_ge, show s.val ≠ k by omega]

private lemma choose_two_rat (n : ℕ) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ m =>
    have h := Nat.choose_succ_right_eq (m + 1) 1
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
    have hq : ((m + 1).choose 2 : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    linarith

private lemma choose_four_rat (n : ℕ) :
    (n.choose 4 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  rcases le_or_gt 4 n with hn | hn
  · have h2 := Nat.choose_succ_right_eq n 1
    simp only [Nat.choose_one_right] at h2
    have h3 := Nat.choose_succ_right_eq n 2
    have h4 := Nat.choose_succ_right_eq n 3
    have hnat : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      calc
        24 * n.choose 4 = (n.choose 4 * 4) * 3 * 2 := by ring
        _ = (n.choose 3 * 3) * (n - 3) * 2 := by rw [h4]; ring
        _ = (n.choose 2 * 2) * (n - 2) * (n - 3) := by rw [h3]; ring
        _ = n * (n - 1) * (n - 2) * (n - 3) := by rw [h2]
    have hq : (24 : ℚ) * (n.choose 4 : ℚ) =
        (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) := by
      have : ((24 * n.choose 4 : ℕ) : ℚ) =
          ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℚ) := congrArg Nat.cast hnat
      simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n)] using this
    linarith
  · interval_cases n <;> simp [Nat.choose_eq_zero_of_lt]

private lemma factorial_rat_succ_sub {d k : ℕ} (hk : k + 1 ≤ d) :
    ((d - k)! : ℚ) = ((d : ℚ) - k) * ((d - (k + 1))! : ℚ) := by
  have hne : d - k ≠ 0 := by omega
  have hnat : (d - k)! = (d - k) * (d - (k + 1))! := by
    rw [show d - (k + 1) = (d - k) - 1 by omega]
    exact (Nat.mul_factorial_pred hne).symm
  have hcast : (((d - k)! : ℕ) : ℚ) = (((d - k) * (d - (k + 1))! : ℕ) : ℚ) :=
    congrArg Nat.cast hnat
  simpa [Nat.cast_sub (by omega : k ≤ d)] using hcast

/-- Constant term coefficient: $c(d, 0) = 1$ for all $d \ge 0$. -/
theorem walkCoeffVec_last_idx (d : ℕ) :
    walkCoeffVec d ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [walkCoeffVec_succ (by omega : 1 ≤ d + 1), Matrix.mulVec, dotProduct]
      have hterm :
          ∀ s : Fin (d + 2),
            faulhaberStepMatrix (d + 1) ⟨d + 2, Nat.lt_succ_self (d + 2)⟩ s *
              walkCoeffVec (d + 1) s =
            if s = Fin.last (d + 1) then walkCoeffVec (d + 1) (Fin.last (d + 1)) else 0 := by
        intro s
        by_cases h : s.val = d + 1
        · have hs : s = Fin.last (d + 1) := Fin.ext h
          subst hs
          simp [faulhaberStepMatrix_apply]
        · have hs : s ≠ Fin.last (d + 1) := fun h' => h (congrArg Fin.val h')
          simp [faulhaberStepMatrix_apply, h, hs, show d + 2 ≠ s.val by omega,
            show ¬ (d + 2 ≤ d + 1) by omega]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simpa [Fin.last] using ih

/-- Leading coefficient $c(d, d) = \frac{2^{d-1}}{d!}$ for all $d \ge 1$. -/
theorem walkCoeffVec_zero_idx {d : ℕ} (hd : 1 ≤ d) :
    walkCoeffVec d ⟨0, Nat.succ_pos d⟩ = (2 : ℚ) ^ (d - 1) / (d ! : ℚ) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [walkCoeffVec_succ hd, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ s : Fin (d + 1),
          faulhaberStepMatrix d ⟨0, Nat.succ_pos (d + 1)⟩ s * walkCoeffVec d s) =
          (2 / ((d + 1 : ℕ) : ℚ)) * walkCoeffVec d ⟨0, Nat.succ_pos d⟩ := by
      have hterm :
          ∀ s : Fin (d + 1),
            faulhaberStepMatrix d ⟨0, Nat.succ_pos (d + 1)⟩ s * walkCoeffVec d s =
              if s = ⟨0, Nat.succ_pos d⟩ then
                (2 / ((d + 1 : ℕ) : ℚ)) * walkCoeffVec d ⟨0, Nat.succ_pos d⟩
              else 0 := by
        intro s
        rw [faulhaberStepMatrix_entry_of_le (Nat.zero_le d) s]
        by_cases h1 : s.val = 0
        · have hs : s = ⟨0, Nat.succ_pos d⟩ := Fin.ext h1
          simp [hs]
        · have hs : s ≠ ⟨0, Nat.succ_pos d⟩ := fun h => h1 (congrArg Fin.val h)
          simp only [h1, ↓reduceIte, show ¬ (s.val + 2 ≤ 0) by omega, zero_mul]
          symm
          rw [ite_eq_right_iff]
          intro h
          exact absurd h hs
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum, ih, Nat.add_sub_cancel, Nat.factorial_succ,
      show d = (d - 1) + 1 by omega, pow_succ]
    push_cast
    have hd0 : ((d - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have hf0 : (((d - 1 + 1)! : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (d - 1 + 1)
    field_simp

/-- Subleading coefficient $c(d, d - 1) = \frac{2^{d-1}}{(d - 1)!}$ for all $d \ge 1$. -/
theorem walkCoeffVec_one_idx {d : ℕ} (hd : 1 ≤ d) :
    walkCoeffVec d ⟨1, by omega⟩ = (2 : ℚ) ^ (d - 1) / ((d - 1)! : ℚ) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [walkCoeffVec_succ hd, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ s : Fin (d + 1),
          faulhaberStepMatrix d ⟨1, by omega⟩ s * walkCoeffVec d s) =
          (2 / (d : ℚ)) * walkCoeffVec d ⟨1, by omega⟩ := by
      have hterm :
          ∀ s : Fin (d + 1),
            faulhaberStepMatrix d ⟨1, by omega⟩ s * walkCoeffVec d s =
              if s = ⟨1, by omega⟩ then (2 / (d : ℚ)) * walkCoeffVec d ⟨1, by omega⟩ else 0 := by
        intro s
        rw [faulhaberStepMatrix_entry_of_le hd s]
        by_cases h1 : s.val = 1
        · have hs : s = ⟨1, by omega⟩ := Fin.ext h1
          simp [hs, Nat.cast_sub hd]
        · have hs : s ≠ ⟨1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
          simp only [h1, ↓reduceIte, show ¬ (s.val + 2 ≤ 1) by omega, zero_mul]
          symm
          rw [ite_eq_right_iff]
          intro h
          exact absurd h hs
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum, ih, Nat.add_sub_cancel, show d = (d - 1) + 1 by omega, pow_succ,
      Nat.factorial_succ]
    push_cast
    have h1 : ((d - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have hf0 : ((d - 1)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 1)
    field_simp

private lemma sum_eq_sub_zero_of_not_mem {α : Type*} [Fintype α]
    (S : Finset α) (g : α → ℚ) (hzero : ∀ x ∉ S, g x = 0) :
    (∑ x : α, g x) = ∑ x ∈ S, g x := by
  refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  intro x _ hx
  exact hzero x hx

/-- Next-lower coefficient $c(d, d - 2) = \frac{2^{d-2}(d + 4)}{6 (d - 2)!}$ for all $d \ge 2$. -/
theorem walkCoeffVec_two_idx {d : ℕ} (hd : 2 ≤ d) :
    walkCoeffVec d ⟨2, by omega⟩ =
      (2 : ℚ) ^ (d - 2) * ((d : ℚ) + 4) / (6 * ((d - 2)! : ℚ)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp [walkCoeffVec_two]
    norm_num
  | succ d hd ih =>
    rw [walkCoeffVec_succ (by omega : 1 ≤ d), Matrix.mulVec, dotProduct]
    let g : Fin (d + 1) → ℚ := fun s =>
      faulhaberStepMatrix d ⟨2, by omega⟩ s * walkCoeffVec d s
    have hsum : (∑ s : Fin (d + 1), g s) = g ⟨0, by omega⟩ + g ⟨2, by omega⟩ := by
      rw [← Finset.sum_pair (by simp [Fin.ext_iff])]
      refine sum_eq_sub_zero_of_not_mem _ g fun s hs => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hs
      simp only [g, faulhaberStepMatrix_entry_of_le hd s]
      split_ifs with h1 h2
      · exact absurd h1 hs.2
      · exact absurd (by omega : s.val = 0) hs.1
      · ring
    have hg0 : g ⟨0, by omega⟩ =
        (2 * bernoulli 2 / ((d + 1 : ℕ) : ℚ) * ((d + 1).choose 2 : ℚ)) *
          walkCoeffVec d ⟨0, Nat.succ_pos d⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨0, by omega⟩]
      simp
    have hg2 : g ⟨2, by omega⟩ =
        (2 / ((d - 1 : ℕ) : ℚ)) * walkCoeffVec d ⟨2, by omega⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨2, by omega⟩]
      simp [show d - 2 + 1 = d - 1 by omega]
    change (∑ s : Fin (d + 1), g s) = _
    rw [hsum, hg0, hg2, walkCoeffVec_zero_idx (by omega : 1 ≤ d), ih,
      bernoulli_two, choose_two_rat]
    have hpow : (2 : ℚ) ^ (d - 1) = 2 * (2 : ℚ) ^ (d - 2) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
    have hfac1 : (d ! : ℚ) = (d : ℚ) * ((d : ℚ) - 1) * ((d - 2)! : ℚ) := by
      have f0 := factorial_rat_succ_sub (d := d) (k := 0) (by omega)
      have f1 := factorial_rat_succ_sub (d := d) (k := 1) (by omega)
      simp only [Nat.sub_zero, Nat.zero_add, Nat.cast_zero, sub_zero, Nat.cast_one] at f0 f1
      rw [f0, f1, mul_assoc]
    have hfac2 : ((d - 1)! : ℚ) = ((d : ℚ) - 1) * ((d - 2)! : ℚ) := by
      have f1 := factorial_rat_succ_sub (d := d) (k := 1) (by omega)
      simpa using f1
    have hfac3 : ((d + 1 - 2)! : ℚ) = ((d : ℚ) - 1) * ((d - 2)! : ℚ) := by
      rw [show d + 1 - 2 = d - 1 by omega, hfac2]
    have hsub1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := Nat.cast_sub (by omega : 1 ≤ d)
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    have hd1 : (d : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ d := by exact_mod_cast hd
      linarith
    have hdp1 : (d : ℚ) + 1 ≠ 0 := by positivity
    have hf0 : ((d - 2)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 2)
    rw [hfac3, show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ', hpow, hfac1, hsub1]
    push_cast
    field_simp
    ring

/-- Repaired matrix-derived coefficient formula for $c(d, d - 3)$:
$$c(d, d - 3) = \frac{2^{d-3} d}{3 (d - 3)!}$$
for all $d \ge 3$. -/
theorem walkCoeffVec_three_idx {d : ℕ} (hd : 3 ≤ d) :
    walkCoeffVec d ⟨3, by omega⟩ =
      (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp [walkCoeffVec_three]
  | succ d hd ih =>
    rw [walkCoeffVec_succ (by omega : 1 ≤ d), Matrix.mulVec, dotProduct]
    let g : Fin (d + 1) → ℚ := fun s =>
      faulhaberStepMatrix d ⟨3, by omega⟩ s * walkCoeffVec d s
    have hsum : (∑ s : Fin (d + 1), g s) = g ⟨1, by omega⟩ + g ⟨3, by omega⟩ := by
      rw [← Finset.sum_pair (by simp [Fin.ext_iff])]
      refine sum_eq_sub_zero_of_not_mem _ g fun s hs => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hs
      simp only [g, faulhaberStepMatrix_entry_of_le hd s]
      split_ifs with h1 h2
      · exact absurd h1 hs.2
      · have hs0 : s.val = 0 := by omega
        simp [hs0, bernoulli_three]
      · ring
    have hg1 : g ⟨1, by omega⟩ =
        (2 * bernoulli 2 / (d : ℚ) * (d.choose 2 : ℚ)) * walkCoeffVec d ⟨1, by omega⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨1, by omega⟩]
      simp [show d - 1 + 1 = d by omega]
    have hg3 : g ⟨3, by omega⟩ =
        (2 / ((d - 2 : ℕ) : ℚ)) * walkCoeffVec d ⟨3, by omega⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨3, by omega⟩]
      simp [show d - 3 + 1 = d - 2 by omega]
    change (∑ s : Fin (d + 1), g s) = _
    rw [hsum, hg1, hg3, walkCoeffVec_one_idx (by omega : 1 ≤ d), ih,
      bernoulli_two, choose_two_rat]
    have hpow1 : (2 : ℚ) ^ (d - 1) = 4 * (2 : ℚ) ^ (d - 3) := by
      rw [show d - 1 = (d - 3) + 2 by omega, pow_add]
      ring
    have hfac1 : ((d - 1)! : ℚ) = ((d : ℚ) - 1) * ((d : ℚ) - 2) * ((d - 3)! : ℚ) := by
      have f1 := factorial_rat_succ_sub (d := d) (k := 1) (by omega)
      have f2 := factorial_rat_succ_sub (d := d) (k := 2) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at f1 f2
      rw [f1, f2, mul_assoc]
    have hfac2 : ((d - 2)! : ℚ) = ((d : ℚ) - 2) * ((d - 3)! : ℚ) := by
      have f2 := factorial_rat_succ_sub (d := d) (k := 2) (by omega)
      simpa [Nat.cast_ofNat] using f2
    have hfac3 : ((d + 1 - 3)! : ℚ) = ((d : ℚ) - 2) * ((d - 3)! : ℚ) := by
      rw [show d + 1 - 3 = d - 2 by omega, hfac2]
    have hsub2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := Nat.cast_sub (by omega : 2 ≤ d)
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    have hd1 : (d : ℚ) - 1 ≠ 0 := by
      have : (3 : ℚ) ≤ d := by exact_mod_cast hd
      linarith
    have hd2 : (d : ℚ) - 2 ≠ 0 := by
      have : (3 : ℚ) ≤ d := by exact_mod_cast hd
      linarith
    have hf0 : ((d - 3)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 3)
    rw [hfac3, show d + 1 - 3 = (d - 3) + 1 by omega, pow_succ', hpow1, hfac1, hsub2]
    push_cast
    field_simp
    ring

/-- Matrix-derived coefficient formula for $c(d, d - 4)$:
$$c(d, d - 4) = \frac{2^{d-6}(5d^2 + 33d - 32)}{45 (d - 4)!}$$
for all $d \ge 4$. -/
theorem walkCoeffVec_four_idx {d : ℕ} (hd : 4 ≤ d) :
    walkCoeffVec d ⟨4, by omega⟩ =
      (2 : ℚ) ^ ((d : ℤ) - 6) * (5 * (d : ℚ) ^ 2 + 33 * (d : ℚ) - 32) /
        (45 * ((d - 4)! : ℚ)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp [walkCoeffVec_four]
    norm_num
  | succ d hd ih =>
    rw [walkCoeffVec_succ (by omega : 1 ≤ d), Matrix.mulVec, dotProduct]
    let g : Fin (d + 1) → ℚ := fun s =>
      faulhaberStepMatrix d ⟨4, by omega⟩ s * walkCoeffVec d s
    have hsum :
        (∑ s : Fin (d + 1), g s) =
          g ⟨0, by omega⟩ + (g ⟨2, by omega⟩ + g ⟨4, by omega⟩) := by
      have hpair : ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin (d + 1))).sum g =
          g ⟨0, by omega⟩ + (g ⟨2, by omega⟩ + g ⟨4, by omega⟩) := by
        rw [Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
      rw [← hpair]
      refine sum_eq_sub_zero_of_not_mem _ g fun s hs => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hs
      simp only [g, faulhaberStepMatrix_entry_of_le hd s]
      split_ifs with h1 h2
      · exact absurd h1 hs.2.2
      · have hs1 : s.val = 1 := by omega
        simp [hs1, bernoulli_three]
      · ring
    have hg0 : g ⟨0, by omega⟩ =
        (2 * bernoulli 4 / ((d + 1 : ℕ) : ℚ) * ((d + 1).choose 4 : ℚ)) *
          walkCoeffVec d ⟨0, Nat.succ_pos d⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨0, by omega⟩]
      simp
    have hg2 : g ⟨2, by omega⟩ =
        (2 * bernoulli 2 / ((d - 1 : ℕ) : ℚ) * ((d - 1).choose 2 : ℚ)) *
          walkCoeffVec d ⟨2, by omega⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨2, by omega⟩]
      simp [show d - 2 + 1 = d - 1 by omega]
    have hg4 : g ⟨4, by omega⟩ =
        (2 / ((d - 3 : ℕ) : ℚ)) * walkCoeffVec d ⟨4, by omega⟩ := by
      simp only [g, faulhaberStepMatrix_entry_of_le hd ⟨4, by omega⟩]
      simp [show d - 4 + 1 = d - 3 by omega]
    change (∑ s : Fin (d + 1), g s) = _
    rw [hsum, hg0, hg2, hg4, walkCoeffVec_zero_idx (by omega : 1 ≤ d),
      walkCoeffVec_two_idx (by omega : 2 ≤ d), ih, bernoulli_four, bernoulli_two,
      choose_four_rat, choose_two_rat]
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    have hpow1 : (2 : ℚ) ^ (d - 1) = 16 * (2 : ℚ) ^ ((d : ℤ) - 5) := by
      rw [← zpow_natCast (2 : ℚ) (d - 1),
        show ((d - 1 : ℕ) : ℤ) = ((d : ℤ) - 5) + 4 by omega,
        zpow_add₀ h2ne]
      norm_num
      ring
    have hpow2 : (2 : ℚ) ^ (d - 2) = 8 * (2 : ℚ) ^ ((d : ℤ) - 5) := by
      rw [← zpow_natCast (2 : ℚ) (d - 2),
        show ((d - 2 : ℕ) : ℤ) = ((d : ℤ) - 5) + 3 by omega,
        zpow_add₀ h2ne]
      norm_num
      ring
    have hpow3 : (2 : ℚ) ^ ((d : ℤ) - 6) = (1 / 2) * (2 : ℚ) ^ ((d : ℤ) - 5) := by
      rw [show ((d : ℤ) - 6) = ((d : ℤ) - 5) + (-1) by omega, zpow_add₀ h2ne]
      norm_num
      ring
    have hpow4 : (2 : ℚ) ^ (((d + 1 : ℕ) : ℤ) - 6) = (2 : ℚ) ^ ((d : ℤ) - 5) := by
      congr 1
      omega
    have hfac0 : (d ! : ℚ) =
        (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) - 2) * ((d : ℚ) - 3) * ((d - 4)! : ℚ) := by
      have f0 := factorial_rat_succ_sub (d := d) (k := 0) (by omega)
      have f1 := factorial_rat_succ_sub (d := d) (k := 1) (by omega)
      have f2 := factorial_rat_succ_sub (d := d) (k := 2) (by omega)
      have f3 := factorial_rat_succ_sub (d := d) (k := 3) (by omega)
      simp only [Nat.sub_zero, Nat.zero_add, Nat.cast_zero, sub_zero, Nat.cast_one,
        Nat.cast_ofNat] at f0 f1 f2 f3
      rw [f0, f1, f2, f3]
      ring
    have hfac2 : ((d - 2)! : ℚ) = ((d : ℚ) - 2) * ((d : ℚ) - 3) * ((d - 4)! : ℚ) := by
      have f2 := factorial_rat_succ_sub (d := d) (k := 2) (by omega)
      have f3 := factorial_rat_succ_sub (d := d) (k := 3) (by omega)
      simp only [Nat.cast_ofNat] at f2 f3
      rw [f2, f3]
      ring
    have hfac3 : ((d - 3)! : ℚ) = ((d : ℚ) - 3) * ((d - 4)! : ℚ) := by
      have f3 := factorial_rat_succ_sub (d := d) (k := 3) (by omega)
      simpa [Nat.cast_ofNat] using f3
    have hsub1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := Nat.cast_sub (by omega : 1 ≤ d)
    have hsub3 : ((d - 3 : ℕ) : ℚ) = (d : ℚ) - 3 := Nat.cast_sub (by omega : 3 ≤ d)
    have hd_ge : (4 : ℚ) ≤ d := by exact_mod_cast hd
    have hdp1 : (d : ℚ) + 1 ≠ 0 := by linarith
    have hd0 : (d : ℚ) ≠ 0 := by linarith
    have hd1 : (d : ℚ) - 1 ≠ 0 := by linarith
    have hd2 : (d : ℚ) - 2 ≠ 0 := by linarith
    have hd3 : (d : ℚ) - 3 ≠ 0 := by linarith
    have hf0 : ((d - 4)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 4)
    rw [show d + 1 - 4 = d - 3 by omega, hpow1, hpow2, hpow3, hpow4, hfac0, hfac2, hfac3,
      hsub1, hsub3]
    push_cast
    field_simp
    ring

end Papers.arxiv_2210_00408
