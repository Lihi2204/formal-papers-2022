module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Gosper's algorithm
   and Bell numbers", arXiv:2210.13520 (v1), https://arxiv.org/abs/2210.13520v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13520.ExponentialGenerating
public import Papers.arxiv_2210_13520.GosperSummability

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Summation Formulas and Gould Numbers

This module formalizes Section 3 ("Explicit Formulas and Gould Numbers") of Robert
Dougherty-Bliss, "Gosper's algorithm and Bell numbers" (`arXiv:2210.13520v1`):

1. **Gosper basis polynomials** $p_d(X) = X^{d+1} - (X + 1)^d$ (`bellBasisPoly`): evaluation API,
   forward-difference antidifference and finite telescoping sum for $p_d(k) / k!$, and binomial
   expansion in terms of the shifted monomials $X^j - b(j)$ (`bellBasisPoly_eq_sum_pow_sub_bell`).
2. **Change-of-basis and inverse Gould matrices** (`bellChangeMatrix`, `gouldMatrix`,
   `oeisA121207`): the unit-lower-triangular change-of-basis matrix
   $A_{d, j} = [d = j] - \binom{d-1}{j}[j < d] = [d = j] - \binom{d-1}{j}[d \neq j]$
   (`bellChangeMatrix_eq_ite_sub`), the inverse Gould matrix $B_{d, j}$ (OEIS A121207 / A040027),
   its 0-indexed OEIS A121207 shift correspondence (`gouldMatrix_eq_oeisA121207`), left- and
   right-inverse matrix identities (`sum_bellChangeMatrix_mul_gouldMatrix`,
   `sum_gouldMatrix_mul_bellChangeMatrix`), the polynomial inversion formula
   `pow_sub_bell_eq_sum_gouldMatrix_mul_bellBasisPoly`, and concrete evaluations
   (`gouldMatrix_1_1`, `gouldMatrix_2_1`, `gouldMatrix_3_1`, `gouldMatrix_4_1`, `gouldMatrix_5_1`,
   `gouldMatrix_5_2`, `gouldMatrix_5_3`).
3. **Closed-form partial sums and Bell number ratio formula**: finite partial sum
   (`sum_pow_sub_bell_div_factorial`), indefinite forward-difference antidifference
   (`antidiff_pow_sub_bell_div_factorial`), positivity of the falling-factorial denominator
   (`sum_descFactorial_pos`), and the closed-form Bell number ratio formula
   `bell_eq_ratio_descFactorial` valid for all $n \ge 1$ and $d \ge 0$.

## Main declarations

- `bellBasisPoly`, `bellBasisPoly_def`, `bellBasisPoly_eval`,
  `antidiff_bellBasisPoly_div_factorial`, `sum_bellBasisPoly_div_factorial`,
  `bellBasisPoly_eq_sum_pow_sub_bell`, `bellBasisPoly_eq_sum_bellChangeMatrix`
- `bellChangeMatrix`, `bellChangeMatrix_def`, `bellChangeMatrix_self`, `bellChangeMatrix_of_lt`,
  `bellChangeMatrix_eq_zero_of_lt`, `bellChangeMatrix_eq_ite_sub`
- `gouldMatrix`, `gouldMatrix_def`, `gouldMatrix_zero`, `gouldMatrix_succ`,
  `gouldMatrix_col_zero`, `gouldMatrix_self`, `gouldMatrix_eq_zero_of_lt`,
  `gouldMatrix_succ_eq_sum_range`, `gouldMatrix_succ_eq_sum_Icc`
- `oeisA121207`, `oeisA121207_zero`, `oeisA121207_succ`, `oeisA121207_self`,
  `oeisA121207_eq_zero_of_lt`, `gouldMatrix_eq_oeisA121207`
- `sum_bellChangeMatrix_mul_gouldMatrix`, `sum_gouldMatrix_mul_bellChangeMatrix`,
  `pow_sub_bell_eq_sum_gouldMatrix_mul_bellBasisPoly`
- `gouldMatrix_1_1`, `gouldMatrix_2_1`, `gouldMatrix_3_1`, `gouldMatrix_4_1`, `gouldMatrix_5_1`,
  `gouldMatrix_5_2`, `gouldMatrix_5_3`
- `sum_pow_sub_bell_div_factorial`, `antidiff_pow_sub_bell_div_factorial`,
  `sum_descFactorial_pos`, `bell_eq_ratio_descFactorial`

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2210.13520v1`):
- Gosper basis polynomials $p_d(k) = k^{d+1} - (k+1)^d$: `bellBasisPoly`,
  `sum_bellBasisPoly_div_factorial`, `bellBasisPoly_eq_sum_pow_sub_bell`.
- Matrix equation `\eqref{matrix}` and change-of-basis matrix
  $A_{dj} = [d = j] - \binom{d-1}{j}[d \neq j]$: `bellChangeMatrix`,
  `bellChangeMatrix_eq_ite_sub`, `bellBasisPoly_eq_sum_bellChangeMatrix`.
- Inverse Gould matrix $B$ and its 0-indexed OEIS A121207 shift correspondence
  ($B_{dj}$ as the $d$th element of the $(j-1)$th diagonal of A121207, shifted so that $j$ begins
  at $1$ rather than $0$): `gouldMatrix`, `oeisA121207`, `gouldMatrix_eq_oeisA121207`,
  `sum_bellChangeMatrix_mul_gouldMatrix`, `sum_gouldMatrix_mul_bellChangeMatrix`,
  `pow_sub_bell_eq_sum_gouldMatrix_mul_bellBasisPoly`.
- Proposition 4 and finite partial sum: `sum_pow_sub_bell_div_factorial`,
  `antidiff_pow_sub_bell_div_factorial`.
- Closed-form Bell number ratio formula: `sum_descFactorial_pos`, `bell_eq_ratio_descFactorial`.

## Formalization notes

- On `main.tex:362`, the introductory prose display for OEIS A121207 writes
  $T_{(d+1)j} = \sum_{i=0}^{d-j-1} \binom{r}{i} T_{(d-i)j}$, whereas Proposition 4 (`main.tex:376`)
  and the inverse derivation (`main.tex:402–407`) state the exact recurrence $B_{jj} = 1$,
  $B_{(d+1)j} = \sum_{k=0}^{d-j} \binom{d}{k} B_{(d-k)j}$ ($d \ge j$), formalized in
  `gouldMatrix` and `oeisA121207` (`gouldMatrix_eq_oeisA121207`).
-/

@[expose] public section

namespace Papers.arxiv_2210_13520

open scoped Nat Polynomial

/-! ### 1. Gosper basis polynomials $p_d(X) = X^{d+1} - (X + 1)^d$ -/

section GosperBasis

/-- Gosper basis polynomial $p_d(X) = X^{d+1} - (X + 1)^d$ over a commutative ring `K`. -/
noncomputable def bellBasisPoly (K : Type*) [CommRing K] (d : ℕ) : K[X] :=
  Polynomial.X ^ (d + 1) - (Polynomial.X + 1) ^ d

/-- Definitional formula for `bellBasisPoly`. -/
theorem bellBasisPoly_def (K : Type*) [CommRing K] (d : ℕ) :
    bellBasisPoly K d = Polynomial.X ^ (d + 1) - (Polynomial.X + 1) ^ d := rfl

/-- Evaluation formula for `bellBasisPoly`. -/
@[simp]
theorem bellBasisPoly_eval (K : Type*) [CommRing K] (d : ℕ) (x : K) :
    (bellBasisPoly K d).eval x = x ^ (d + 1) - (x + 1) ^ d := by
  simp [bellBasisPoly_def]

/-- Forward-difference antidifference for `(bellBasisPoly K d).eval k / k!` over a
characteristic-zero field `K`. -/
theorem antidiff_bellBasisPoly_div_factorial {K : Type*} [Field K] [CharZero K] (d k : ℕ) :
    (-(k + 1 : K) ^ (d + 1) / ((k + 1).factorial : K)) -
      (-(k : K) ^ (d + 1) / (k.factorial : K)) =
      (bellBasisPoly K d).eval (k : K) / (k.factorial : K) := by
  have hk_fac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [bellBasisPoly_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ' ((k : K) + 1) d]
  field_simp [hk_fac, hk1]
  ring

/-- Finite telescoping sum of `(bellBasisPoly K d).eval k / k!` over `k ∈ Finset.range n`. -/
theorem sum_bellBasisPoly_div_factorial {K : Type*} [Field K] [CharZero K] (d n : ℕ) :
    ∑ k ∈ Finset.range n, (bellBasisPoly K d).eval (k : K) / (k.factorial : K) =
      -(n : K) ^ (d + 1) / (n.factorial : K) := by
  let f : ℕ → K := fun k ↦ -(k : K) ^ (d + 1) / (k.factorial : K)
  have hstep : ∀ k ∈ Finset.range n,
      (bellBasisPoly K d).eval (k : K) / (k.factorial : K) = f (k + 1) - f k := by
    intro k _
    have h := (antidiff_bellBasisPoly_div_factorial (K := K) d k).symm
    simpa [f, Nat.cast_add, Nat.cast_one] using h
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub f n]
  simp [f]

private lemma ico_one_succ_eq_Icc (d : ℕ) : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := by
  ext m
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 d, f j := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d), ico_one_succ_eq_Icc]

/-- Binomial expansion expressing `bellBasisPoly K d` as a linear combination of the shifted
monomials $X^j - b(j)$ for $1 \le j \le d + 1$. -/
theorem bellBasisPoly_eq_sum_pow_sub_bell {K : Type*} [CommRing K] (d : ℕ) :
    bellBasisPoly K d =
      (Polynomial.X ^ (d + 1) - Polynomial.C (Nat.bell (d + 1) : K)) -
        ∑ j ∈ Finset.Icc 1 d,
          Polynomial.C (d.choose j : K) * (Polynomial.X ^ j - Polynomial.C (Nat.bell j : K)) := by
  have hpow : (Polynomial.X + 1 : K[X]) ^ d =
      1 + ∑ j ∈ Finset.Icc 1 d, Polynomial.C (d.choose j : K) * Polynomial.X ^ j := by
    rw [add_pow, sum_range_succ_eq_zero_add_Icc]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_comm, ← Polynomial.C_eq_natCast]
  have hbell : Polynomial.C (Nat.bell (d + 1) : K) =
      1 + ∑ j ∈ Finset.Icc 1 d,
        Polynomial.C (d.choose j : K) * Polynomial.C (Nat.bell j : K) := by
    have hnat := bell_succ_eq_sum_choose d
    rw [sum_range_succ_eq_zero_add_Icc, Nat.choose_zero_right, Nat.bell_zero, one_mul] at hnat
    have hcast : (Nat.bell (d + 1) : K) =
        ((1 + ∑ j ∈ Finset.Icc 1 d, d.choose j * Nat.bell j : ℕ) : K) := by
      rw [hnat]
    push_cast at hcast
    rw [hcast, map_add, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
  rw [bellBasisPoly_def, hpow, hbell]
  have hsplit : ∑ j ∈ Finset.Icc 1 d,
      Polynomial.C (d.choose j : K) * (Polynomial.X ^ j - Polynomial.C (Nat.bell j : K)) =
      (∑ j ∈ Finset.Icc 1 d, Polynomial.C (d.choose j : K) * Polynomial.X ^ j) -
        ∑ j ∈ Finset.Icc 1 d, Polynomial.C (d.choose j : K) * Polynomial.C (Nat.bell j : K) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub]
  rw [hsplit]
  ring

end GosperBasis

/-! ### 2. Change-of-basis matrix $A$ and inverse Gould matrix $B$ -/

section GouldMatrix

/-- Unit-lower-triangular change-of-basis matrix $A_{d, j} = [d = j] - \binom{d-1}{j}[j < d]$
relating $p_{d-1}(X)$ to $X^j - b(j)$. -/
def bellChangeMatrix (d j : ℕ) : ℤ :=
  if d = j then 1 else if j < d then -((d - 1).choose j : ℤ) else 0

/-- Definitional formula for `bellChangeMatrix`. -/
theorem bellChangeMatrix_def (d j : ℕ) :
    bellChangeMatrix d j =
      if d = j then 1 else if j < d then -((d - 1).choose j : ℤ) else 0 := rfl

/-- Diagonal entries of `bellChangeMatrix` equal `1`. -/
@[simp]
theorem bellChangeMatrix_self (d : ℕ) : bellChangeMatrix d d = 1 := by
  simp [bellChangeMatrix_def]

/-- Subdiagonal entries of `bellChangeMatrix` for `j < d`. -/
theorem bellChangeMatrix_of_lt {d j : ℕ} (hjd : j < d) :
    bellChangeMatrix d j = -((d - 1).choose j : ℤ) := by
  have hne : d ≠ j := by omega
  simp [bellChangeMatrix_def, hne, hjd]

/-- Superdiagonal entries of `bellChangeMatrix` vanish for `d < j`. -/
theorem bellChangeMatrix_eq_zero_of_lt {d j : ℕ} (hdj : d < j) :
    bellChangeMatrix d j = 0 := by
  have hne : d ≠ j := by omega
  have hnot : ¬ j < d := by omega
  simp [bellChangeMatrix_def, hne, hnot]

/-- Explicit indicator-subtraction form of `bellChangeMatrix`:
`A_{d, j} = [d = j] - \binom{d - 1}{j} [d \neq j]` for `1 ≤ d`. -/
theorem bellChangeMatrix_eq_ite_sub {d j : ℕ} (hd : 1 ≤ d) :
    bellChangeMatrix d j =
      (if d = j then 1 else 0) - (if d = j then 0 else ((d - 1).choose j : ℤ)) := by
  rcases lt_trichotomy j d with hjd | rfl | hdj
  · have hne : d ≠ j := by omega
    rw [bellChangeMatrix_of_lt hjd]
    simp [hne]
  · simp
  · have hne : d ≠ j := by omega
    have hlt : d - 1 < j := by omega
    rw [bellChangeMatrix_eq_zero_of_lt hdj, Nat.choose_eq_zero_of_lt hlt]
    simp [hne]

/-- The inverse Gould matrix $B_{d, j}$ (OEIS A121207 / A040027, 1-indexed), defined by
$B_{0, j} = 0$, $B_{d, d} = 1$ for $d \ge 1$, and
$B_{d+1, j} = \sum_{k=0}^{d-j} \binom{d}{k} B_{d-k, j}$ for $1 \le j \le d$. -/
def gouldMatrix : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, j =>
    if j = 0 ∨ d + 1 < j then 0
    else if d + 1 = j then 1
    else ∑ k ∈ Finset.range (d - j + 1), d.choose k * gouldMatrix (d - k) j
termination_by d _ => d
decreasing_by omega

/-- Zeroth-row evaluation of `gouldMatrix`. -/
@[simp]
theorem gouldMatrix_zero (j : ℕ) : gouldMatrix 0 j = 0 := by
  rw [gouldMatrix]

/-- Successor-row recurrence evaluation of `gouldMatrix`. -/
theorem gouldMatrix_succ (d j : ℕ) :
    gouldMatrix (d + 1) j =
      if j = 0 ∨ d + 1 < j then 0
      else if d + 1 = j then 1
      else ∑ k ∈ Finset.range (d - j + 1), d.choose k * gouldMatrix (d - k) j := by
  rw [gouldMatrix]

/-- Definitional pattern-match formula for `gouldMatrix`. -/
theorem gouldMatrix_def (d j : ℕ) :
    gouldMatrix d j =
      match d with
      | 0 => 0
      | d' + 1 =>
        if j = 0 ∨ d' + 1 < j then 0
        else if d' + 1 = j then 1
        else ∑ k ∈ Finset.range (d' - j + 1), d'.choose k * gouldMatrix (d' - k) j := by
  cases d with
  | zero => exact gouldMatrix_zero j
  | succ d' => exact gouldMatrix_succ d' j

/-- Zeroth-column evaluation of `gouldMatrix`. -/
@[simp]
theorem gouldMatrix_col_zero (d : ℕ) : gouldMatrix d 0 = 0 := by
  cases d with
  | zero => exact gouldMatrix_zero 0
  | succ d' => simp [gouldMatrix_succ]

/-- Diagonal entries of `gouldMatrix` equal `1` for `1 ≤ d`. -/
@[simp]
theorem gouldMatrix_self {d : ℕ} (hd : 1 ≤ d) : gouldMatrix d d = 1 := by
  cases d with
  | zero => omega
  | succ d' => simp [gouldMatrix_succ]

/-- Superdiagonal entries of `gouldMatrix` vanish for `d < j`. -/
theorem gouldMatrix_eq_zero_of_lt {d j : ℕ} (hdj : d < j) : gouldMatrix d j = 0 := by
  cases d with
  | zero => exact gouldMatrix_zero j
  | succ d' => simp [gouldMatrix_succ, hdj]

/-- Range-sum recurrence for `gouldMatrix (d + 1) j` when `1 ≤ j ≤ d`. -/
theorem gouldMatrix_succ_eq_sum_range {d j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) :
    gouldMatrix (d + 1) j =
      ∑ k ∈ Finset.range (d - j + 1), d.choose k * gouldMatrix (d - k) j := by
  have hj0 : j ≠ 0 := by omega
  have hnot1 : ¬ d + 1 < j := by omega
  have hnot2 : d + 1 ≠ j := by omega
  simp [gouldMatrix_succ, hj0, hnot1, hnot2]

/-- Interval-sum recurrence
`gouldMatrix (d + 1) j = ∑ k ∈ Finset.Icc j d, d.choose k * gouldMatrix k j`
when `1 ≤ j ≤ d`. -/
theorem gouldMatrix_succ_eq_sum_Icc {d j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) :
    gouldMatrix (d + 1) j = ∑ k ∈ Finset.Icc j d, d.choose k * gouldMatrix k j := by
  rw [gouldMatrix_succ_eq_sum_range hj hjd, ← Finset.sum_range_reflect]
  have hIcc : Finset.Icc j d = (Finset.range (d - j + 1)).image (fun k ↦ j + k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hjm, hmd⟩
      exact ⟨m - j, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : d - j + 1 - 1 - k = d - (j + k) := by omega
  have hsub2 : d - (d - (j + k)) = j + k := by omega
  rw [hsub1, hsub2, ← Nat.choose_symm (by omega : j + k ≤ d)]

/-- 0-indexed OEIS A121207 triangle `T(n, m)`:
`T(0, 0) = 1`, `T(0, m) = 0` for `m > 0`, `T(n, n) = 1`, `T(n, m) = 0` for `n < m`, and
`T(n + 1, m) = ∑_{k=0}^{n-m} \binom{n+1}{k} T(n - k, m)` for `m ≤ n`. -/
def oeisA121207 : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m =>
    if n + 1 < m then 0
    else if n + 1 = m then 1
    else ∑ k ∈ Finset.range (n - m + 1), (n + 1).choose k * oeisA121207 (n - k) m
termination_by n _ => n
decreasing_by omega

/-- Zeroth-row evaluation of `oeisA121207`. -/
@[simp]
theorem oeisA121207_zero (m : ℕ) : oeisA121207 0 m = if m = 0 then 1 else 0 := by
  rw [oeisA121207]

/-- Successor-row recurrence evaluation of `oeisA121207`. -/
theorem oeisA121207_succ (n m : ℕ) :
    oeisA121207 (n + 1) m =
      if n + 1 < m then 0
      else if n + 1 = m then 1
      else ∑ k ∈ Finset.range (n - m + 1), (n + 1).choose k * oeisA121207 (n - k) m := by
  rw [oeisA121207]

/-- Diagonal entries of `oeisA121207` equal `1`. -/
@[simp]
theorem oeisA121207_self (n : ℕ) : oeisA121207 n n = 1 := by
  cases n with
  | zero => simp
  | succ n' => simp [oeisA121207_succ]

/-- Superdiagonal entries of `oeisA121207` vanish for `n < m`. -/
theorem oeisA121207_eq_zero_of_lt {n m : ℕ} (hnm : n < m) : oeisA121207 n m = 0 := by
  cases n with
  | zero =>
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  | succ n' => simp [oeisA121207_succ, hnm]

/-- Shift correspondence between the 1-indexed inverse Gould matrix `gouldMatrix` and the
0-indexed OEIS A121207 triangle `oeisA121207`:
for `1 ≤ d` and `1 ≤ j`, `gouldMatrix d j = oeisA121207 (d - 1) (j - 1)`. -/
theorem gouldMatrix_eq_oeisA121207 {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    gouldMatrix d j = oeisA121207 (d - 1) (j - 1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_trichotomy d j with hdj | rfl | hjd
    · have hsub : d - 1 < j - 1 := by omega
      rw [gouldMatrix_eq_zero_of_lt hdj, oeisA121207_eq_zero_of_lt hsub]
    · rw [gouldMatrix_self hd, oeisA121207_self]
    · obtain ⟨n', rfl⟩ : ∃ n', d = (n' + 1) + 1 := ⟨d - 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hsub_le : m + 1 ≤ n' + 1 := by omega
      rw [gouldMatrix_succ_eq_sum_range hj hsub_le]
      have hnot_lt : ¬ n' + 1 < m := by omega
      have hne : n' + 1 ≠ m := by omega
      have hsub_eq : n' + 1 - (m + 1) + 1 = n' - m + 1 := by omega
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, oeisA121207_succ]
      simp only [hnot_lt, ↓reduceIte, hne, hsub_eq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n' - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hstep1 : n' + 1 - k < (n' + 1) + 1 := by omega
      have hstep2 : 1 ≤ n' + 1 - k := by omega
      have hrec := ih (n' + 1 - k) hstep1 hstep2
      have hidx : n' + 1 - k - 1 = n' - k := by omega
      rw [hrec, hidx, Nat.add_sub_cancel]

/-- Left-inverse matrix identity: for all `1 ≤ d` and `1 ≤ j`,
`∑ k ∈ Finset.Icc 1 d, bellChangeMatrix d k * gouldMatrix k j = if d = j then 1 else 0`. -/
theorem sum_bellChangeMatrix_mul_gouldMatrix {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 d, bellChangeMatrix d k * (gouldMatrix k j : ℤ) =
      if d = j then 1 else 0 := by
  rcases lt_trichotomy d j with hlt | rfl | hgt
  · have hne : d ≠ j := by omega
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    rw [gouldMatrix_eq_zero_of_lt (by omega : k < j), Nat.cast_zero, mul_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Nat.succ_eq_add_one]
    simp only [↓reduceIte]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hzero : ∑ k ∈ Finset.Icc 1 m,
        bellChangeMatrix (m + 1) k * (gouldMatrix k (m + 1) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
      rw [gouldMatrix_eq_zero_of_lt hkm, Nat.cast_zero, mul_zero]
    rw [hzero, zero_add, bellChangeMatrix_self, gouldMatrix_self hd, Nat.cast_one, mul_one]
  · have hne : d ≠ j := by omega
    simp only [hne, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Nat.succ_eq_add_one]
    have hjm : j ≤ m := by omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have htop : bellChangeMatrix (m + 1) (m + 1) * (gouldMatrix (m + 1) j : ℤ) =
        ∑ k ∈ Finset.Icc j m, (m.choose k : ℤ) * (gouldMatrix k j : ℤ) := by
      rw [bellChangeMatrix_self, one_mul, gouldMatrix_succ_eq_sum_Icc hj hjm, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_mul]
    have hsub : ∑ k ∈ Finset.Icc 1 m,
        bellChangeMatrix (m + 1) k * (gouldMatrix k j : ℤ) =
        -∑ k ∈ Finset.Icc j m, (m.choose k : ℤ) * (gouldMatrix k j : ℤ) := by
      have hcongr : ∑ k ∈ Finset.Icc 1 m,
          bellChangeMatrix (m + 1) k * (gouldMatrix k j : ℤ) =
          -∑ k ∈ Finset.Icc 1 m, (m.choose k : ℤ) * (gouldMatrix k j : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
        rw [bellChangeMatrix_of_lt hkm, Nat.add_sub_cancel, neg_mul]
      rw [hcongr, neg_inj]
      have hsub_set : Finset.Icc j m ⊆ Finset.Icc 1 m := by
        intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      symm
      refine Finset.sum_subset hsub_set fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      have hkj : k < j := by omega
      rw [gouldMatrix_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]
    rw [hsub, htop, neg_add_cancel]

private lemma sum_fin_add_one_eq_sum_Icc {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (N : ℕ) :
    ∑ k : Fin N, f (k.1 + 1) = ∑ m ∈ Finset.Icc 1 N, f m := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (k + 1))]
  have hIcc : Finset.Icc 1 N = (Finset.range N).image (fun k ↦ k + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hm1, hmN⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]

/-- Right-inverse matrix identity: for all `1 ≤ d` and `1 ≤ j`,
`∑ k ∈ Finset.Icc j d, gouldMatrix d k * bellChangeMatrix k j = if d = j then 1 else 0`. -/
theorem sum_gouldMatrix_mul_bellChangeMatrix {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc j d, (gouldMatrix d k : ℤ) * bellChangeMatrix k j =
      if d = j then 1 else 0 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]
  let N : ℕ := max (d' + 1) (j' + 1)
  let A : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun r c ↦ bellChangeMatrix (r.1 + 1) (c.1 + 1)
  let B : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun r c ↦ (gouldMatrix (r.1 + 1) (c.1 + 1) : ℤ)
  have hAB : A * B = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ k : Fin N, bellChangeMatrix (r.1 + 1) (k.1 + 1) *
        (gouldMatrix (k.1 + 1) (c.1 + 1) : ℤ)) =
        ∑ m ∈ Finset.Icc 1 (r.1 + 1),
          bellChangeMatrix (r.1 + 1) m * (gouldMatrix m (c.1 + 1) : ℤ) := by
      rw [sum_fin_add_one_eq_sum_Icc
        (fun m ↦ bellChangeMatrix (r.1 + 1) m * (gouldMatrix m (c.1 + 1) : ℤ))]
      symm
      refine Finset.sum_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) ?_
      intro m hm hnot
      rw [Finset.mem_Icc] at hm hnot
      have hrm : r.1 + 1 < m := by omega
      rw [bellChangeMatrix_eq_zero_of_lt hrm, zero_mul]
    rw [hsum, sum_bellChangeMatrix_mul_gouldMatrix (Nat.succ_pos r.1) (Nat.succ_pos c.1)]
    simp [Fin.ext_iff]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hdN : d' < N := by omega
  have hjN : j' < N := by omega
  have hEntry := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ ↦ M ⟨d', hdN⟩ ⟨j', hjN⟩) hBA
  rw [Matrix.mul_apply] at hEntry
  simp only [A, B, Matrix.of_apply, Matrix.one_apply] at hEntry
  have hsum : (∑ k : Fin N,
      (gouldMatrix (d' + 1) (k.1 + 1) : ℤ) * bellChangeMatrix (k.1 + 1) (j' + 1)) =
      ∑ m ∈ Finset.Icc (j' + 1) (d' + 1),
        (gouldMatrix (d' + 1) m : ℤ) * bellChangeMatrix m (j' + 1) := by
    rw [sum_fin_add_one_eq_sum_Icc
      (fun m ↦ (gouldMatrix (d' + 1) m : ℤ) * bellChangeMatrix m (j' + 1))]
    symm
    refine Finset.sum_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) ?_
    intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    by_cases hmj : m < j' + 1
    · rw [bellChangeMatrix_eq_zero_of_lt hmj, mul_zero]
    · have hdm : d' + 1 < m := by omega
      rw [gouldMatrix_eq_zero_of_lt hdm, Nat.cast_zero, zero_mul]
  rw [hsum] at hEntry
  have hfin_eq : (⟨d', hdN⟩ : Fin N) = ⟨j', hjN⟩ ↔ d' + 1 = j' + 1 := by
    simp only [Fin.ext_iff]
    omega
  simpa [hfin_eq] using hEntry

/-- Change-of-basis matrix identity `\eqref{matrix}`: for any `1 ≤ j ≤ d`,
`p_{j-1}(X) = ∑ k ∈ Icc 1 d, A_{j, k} * (X^k - b(k))`. -/
theorem bellBasisPoly_eq_sum_bellChangeMatrix {K : Type*} [CommRing K] {d j : ℕ}
    (hj : 1 ≤ j) (hjd : j ≤ d) :
    bellBasisPoly K (j - 1) =
      ∑ k ∈ Finset.Icc 1 d,
        Polynomial.C (bellChangeMatrix j k : K) * (Polynomial.X ^ k -
          Polynomial.C (Nat.bell k : K)) := by
  let Q : ℕ → K[X] := fun m ↦ Polynomial.X ^ m - Polynomial.C (Nat.bell m : K)
  have hrec := bellBasisPoly_eq_sum_pow_sub_bell (K := K) (j - 1)
  rw [Nat.sub_add_cancel hj] at hrec
  change bellBasisPoly K (j - 1) =
    Q j - ∑ k ∈ Finset.Icc 1 (j - 1), Polynomial.C ((j - 1).choose k : K) * Q k at hrec
  have hIcc_j : ∑ k ∈ Finset.Icc 1 j, Polynomial.C (bellChangeMatrix j k : K) * Q k =
      Q j - ∑ k ∈ Finset.Icc 1 (j - 1), Polynomial.C ((j - 1).choose k : K) * Q k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_eq_add_one, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
    have htop : Polynomial.C (bellChangeMatrix (m + 1) (m + 1) : K) * Q (m + 1) = Q (m + 1) := by
      simp
    have hlow : ∑ k ∈ Finset.Icc 1 m, Polynomial.C (bellChangeMatrix (m + 1) k : K) * Q k =
        -∑ k ∈ Finset.Icc 1 m, Polynomial.C (m.choose k : K) * Q k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
      rw [bellChangeMatrix_of_lt hkm, Nat.add_sub_cancel, Int.cast_neg, Int.cast_natCast,
        map_neg, neg_mul]
    rw [hlow, htop]
    ring
  rw [hrec, ← hIcc_j]
  refine Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) ?_
  intro k hk hnot
  rw [Finset.mem_Icc] at hk hnot
  have hjk : j < k := by omega
  rw [bellChangeMatrix_eq_zero_of_lt hjk, Int.cast_zero, map_zero, zero_mul]

/-- Polynomial basis inversion identity: for any $d \ge 1$,
$X^d - b(d) = \sum_{j=1}^d B_{d, j} p_{j-1}(X)$. -/
theorem pow_sub_bell_eq_sum_gouldMatrix_mul_bellBasisPoly
    {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.X ^ d - Polynomial.C (Nat.bell d : K) =
      ∑ j ∈ Finset.Icc 1 d, Polynomial.C (gouldMatrix d j : K) * bellBasisPoly K (j - 1) := by
  let Q : ℕ → K[X] := fun m ↦ Polynomial.X ^ m - Polynomial.C (Nat.bell m : K)
  have hbasis : ∀ j ∈ Finset.Icc 1 d,
      bellBasisPoly K (j - 1) =
        ∑ k ∈ Finset.Icc 1 d, Polynomial.C (bellChangeMatrix j k : K) * Q k :=
    fun j hj ↦ bellBasisPoly_eq_sum_bellChangeMatrix (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2
  calc
    Polynomial.X ^ d - Polynomial.C (Nat.bell d : K)
      = Q d := rfl
    _ = ∑ k ∈ Finset.Icc 1 d,
          Polynomial.C ((if d = k then (1 : ℤ) else 0) : K) * Q k := by
        have hsingle : ∑ k ∈ Finset.Icc 1 d,
            Polynomial.C ((if d = k then (1 : ℤ) else 0) : K) * Q k =
            Polynomial.C ((if d = d then (1 : ℤ) else 0) : K) * Q d := by
          refine Finset.sum_eq_single d (fun k _ hkd ↦ ?_) (fun hnot ↦ ?_)
          · have hdk : d ≠ k := hkd.symm
            simp [hdk]
          · exact absurd (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩) hnot
        rw [hsingle]
        simp
    _ = ∑ k ∈ Finset.Icc 1 d,
          Polynomial.C ((∑ j ∈ Finset.Icc 1 d,
            (gouldMatrix d j : ℤ) * bellChangeMatrix j k : ℤ) : K) * Q k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hinner : ∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : ℤ) * bellChangeMatrix j k =
            ∑ j ∈ Finset.Icc k d, (gouldMatrix d j : ℤ) * bellChangeMatrix j k := by
          symm
          refine Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) ?_
          intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hjk : j < k := by omega
          rw [bellChangeMatrix_eq_zero_of_lt hjk, mul_zero]
        rw [hinner, sum_gouldMatrix_mul_bellChangeMatrix hd hk1]
        simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
    _ = ∑ k ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d,
          Polynomial.C (gouldMatrix d j : K) * (Polynomial.C (bellChangeMatrix j k : K) * Q k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Int.cast_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Int.cast_mul, Int.cast_natCast, map_mul, mul_assoc]
    _ = ∑ j ∈ Finset.Icc 1 d, Polynomial.C (gouldMatrix d j : K) *
          ∑ k ∈ Finset.Icc 1 d, Polynomial.C (bellChangeMatrix j k : K) * Q k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ Finset.Icc 1 d, Polynomial.C (gouldMatrix d j : K) * bellBasisPoly K (j - 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hbasis j hj]

/-! ### 3. Concrete Gould matrix and Gould number evaluations -/

/-- Gould number `B_{1, 1} = 1`. -/
theorem gouldMatrix_1_1 : gouldMatrix 1 1 = 1 :=
  gouldMatrix_self le_rfl

/-- Gould number `B_{2, 1} = 1`. -/
theorem gouldMatrix_2_1 : gouldMatrix 2 1 = 1 := by
  rw [gouldMatrix_succ_eq_sum_Icc le_rfl le_rfl]
  simp

/-- Gould number `B_{3, 1} = 3`. -/
theorem gouldMatrix_3_1 : gouldMatrix 3 1 = 3 := by
  rw [gouldMatrix_succ_eq_sum_Icc le_rfl (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp [gouldMatrix_2_1]

/-- Gould number `B_{4, 1} = 9`. -/
theorem gouldMatrix_4_1 : gouldMatrix 4 1 = 9 := by
  rw [gouldMatrix_succ_eq_sum_Icc le_rfl (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]
  simp [gouldMatrix_2_1, gouldMatrix_3_1]

/-- Gould number `B_{5, 1} = 31`. -/
theorem gouldMatrix_5_1 : gouldMatrix 5 1 = 31 := by
  rw [gouldMatrix_succ_eq_sum_Icc le_rfl (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_one_right, le_refl,
    gouldMatrix_self, mul_one, Nat.reduceAdd, Nat.choose_succ_self_right, Nat.choose_self,
    one_mul, gouldMatrix_2_1, gouldMatrix_3_1, gouldMatrix_4_1]
  decide

private lemma gouldMatrix_3_2 : gouldMatrix 3 2 = 1 := by
  rw [gouldMatrix_succ_eq_sum_Icc (by omega) le_rfl]
  simp

private lemma gouldMatrix_4_2 : gouldMatrix 4 2 = 4 := by
  rw [gouldMatrix_succ_eq_sum_Icc (by omega) (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp [gouldMatrix_3_2]

/-- Inverse Gould matrix entry `B_{5, 2} = 14`. -/
theorem gouldMatrix_5_2 : gouldMatrix 5 2 = 14 := by
  rw [gouldMatrix_succ_eq_sum_Icc (by omega) (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.one_le_ofNat, gouldMatrix_self, mul_one,
    Nat.reduceAdd, Nat.choose_succ_self_right, Nat.choose_self, one_mul, gouldMatrix_3_2,
    gouldMatrix_4_2]
  decide

private lemma gouldMatrix_4_3 : gouldMatrix 4 3 = 1 := by
  rw [gouldMatrix_succ_eq_sum_Icc (by omega) le_rfl]
  simp

/-- Inverse Gould matrix entry `B_{5, 3} = 5`. -/
theorem gouldMatrix_5_3 : gouldMatrix 5 3 = 5 := by
  rw [gouldMatrix_succ_eq_sum_Icc (by omega) (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp [gouldMatrix_4_3]

end GouldMatrix

/-! ### 4. Proposition 4 and the closed-form Bell number ratio formula -/

section Proposition4AndRatio

/-- Finite partial sum formula for `(k^d - b(d)) / k!` over `k ∈ Finset.range n` for `d ≥ 1`:
`∑ k ∈ Finset.range n, (k^d - b(d)) / k! = -(∑ j ∈ Finset.Icc 1 d, B_{d, j} * n^j) / n!`. -/
theorem sum_pow_sub_bell_div_factorial {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : K) ^ d - (Nat.bell d : K)) / (k.factorial : K) =
      -(∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * (n : K) ^ j) / (n.factorial : K) := by
  have hev : ∀ k : ℕ, ((k : K) ^ d - (Nat.bell d : K)) / (k.factorial : K) =
      ∑ j ∈ Finset.Icc 1 d,
        (gouldMatrix d j : K) * ((bellBasisPoly K (j - 1)).eval (k : K) / (k.factorial : K)) := by
    intro k
    have hpoly := congrArg (Polynomial.eval (k : K))
      (pow_sub_bell_eq_sum_gouldMatrix_mul_bellBasisPoly (K := K) hd)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul] at hpoly
    rw [hpoly, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun k _ ↦ hev k, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc 1 d,
      ∑ k ∈ Finset.range n,
        (gouldMatrix d j : K) * ((bellBasisPoly K (j - 1)).eval (k : K) / (k.factorial : K)) =
        -((gouldMatrix d j : K) * (n : K) ^ j) / (n.factorial : K) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← Finset.mul_sum, sum_bellBasisPoly_div_factorial (K := K) (j - 1) n,
      Nat.sub_add_cancel hj1]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, neg_mul]

/-- Indefinite forward-difference antidifference for `(k^d - b(d)) / k!` when `d ≥ 1`. -/
theorem antidiff_pow_sub_bell_div_factorial {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (-(∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * ((k : K) + 1) ^ j) /
        ((k + 1).factorial : K)) -
      (-(∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * (k : K) ^ j) / (k.factorial : K)) =
      ((k : K) ^ d - (Nat.bell d : K)) / (k.factorial : K) := by
  have h1 := sum_pow_sub_bell_div_factorial (K := K) hd (k + 1)
  have h0 := sum_pow_sub_bell_div_factorial (K := K) hd k
  rw [Nat.cast_add, Nat.cast_one] at h1
  rw [← h1, ← h0, Finset.sum_range_succ, add_sub_cancel_left]

/-- Positivity of the falling-factorial denominator `∑ k ∈ Finset.range n, n^{\underline{n - k}}`
for all `n ≥ 1`. -/
theorem sum_descFactorial_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ k ∈ Finset.range n, n.descFactorial (n - k) := by
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hle : n.descFactorial (n - 0) ≤ ∑ k ∈ Finset.range n, n.descFactorial (n - k) :=
    Finset.single_le_sum (f := fun k ↦ n.descFactorial (n - k)) (fun _ _ ↦ Nat.zero_le _) h0
  rw [Nat.sub_zero, Nat.descFactorial_self] at hle
  exact lt_of_lt_of_le (Nat.factorial_pos n) hle

private lemma descFactorial_sub_cast_eq_div {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hkn : k ≤ n) :
    (n.descFactorial (n - k) : K) = (n.factorial : K) / (k.factorial : K) := by
  have hnat : n.descFactorial (n - k) * k.factorial = n.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hkn]
    have hch := Nat.choose_mul_factorial_mul_factorial hkn
    linarith
  have hk_fac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcast : (n.descFactorial (n - k) : K) * (k.factorial : K) = (n.factorial : K) := by
    exact_mod_cast hnat
  exact eq_div_of_mul_eq hk_fac hcast

/-- Closed-form Bell number ratio formula valid for all `n ≥ 1` and `d ≥ 0`:
`b(d) = (∑ k ∈ Finset.range n, k^d * n^{\underline{n-k}} + ∑ j ∈ Finset.Icc 1 d, B_{d, j} * n^j) /`
`∑ k ∈ Finset.range n, n^{\underline{n-k}}`. -/
theorem bell_eq_ratio_descFactorial {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (Nat.bell d : K) =
      (∑ k ∈ Finset.range n, (k : K) ^ d * (n.descFactorial (n - k) : K) +
        ∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * (n : K) ^ j) /
        ∑ k ∈ Finset.range n, (n.descFactorial (n - k) : K) := by
  have hden_ne : (∑ k ∈ Finset.range n, (n.descFactorial (n - k) : K)) ≠ 0 := by
    have hpos : 0 < ∑ k ∈ Finset.range n, n.descFactorial (n - k) := sum_descFactorial_pos hn
    have hcast : (∑ k ∈ Finset.range n, (n.descFactorial (n - k) : K)) =
        ((∑ k ∈ Finset.range n, n.descFactorial (n - k) : ℕ) : K) := by
      push_cast
      rfl
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [div_self hden_ne]
  · have hprop4 := sum_pow_sub_bell_div_factorial (K := K) hd n
    have hmul := congrArg (fun x : K ↦ (n.factorial : K) * x) hprop4
    have hn_fac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hR : (n.factorial : K) *
        (-(∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * (n : K) ^ j) / (n.factorial : K)) =
        -∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * (n : K) ^ j := by
      field_simp [hn_fac]
    have hL : (n.factorial : K) *
        ∑ k ∈ Finset.range n, ((k : K) ^ d - (Nat.bell d : K)) / (k.factorial : K) =
        (∑ k ∈ Finset.range n, (k : K) ^ d * (n.descFactorial (n - k) : K)) -
          (Nat.bell d : K) * ∑ k ∈ Finset.range n, (n.descFactorial (n - k) : K) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range n,
          (n.factorial : K) * (((k : K) ^ d - (Nat.bell d : K)) / (k.factorial : K)) =
            (k : K) ^ d * (n.descFactorial (n - k) : K) -
              (Nat.bell d : K) * (n.descFactorial (n - k) : K) := by
        intro k hk
        have hkn : k ≤ n := le_of_lt (Finset.mem_range.mp hk)
        rw [descFactorial_sub_cast_eq_div (K := K) hkn]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hL, hR] at hmul
    have hcleared : (Nat.bell d : K) * ∑ k ∈ Finset.range n, (n.descFactorial (n - k) : K) =
        ∑ k ∈ Finset.range n, (k : K) ^ d * (n.descFactorial (n - k) : K) +
          ∑ j ∈ Finset.Icc 1 d, (gouldMatrix d j : K) * (n : K) ^ j := by
      linear_combination -hmul
    exact eq_div_of_mul_eq hden_ne hcleared

end Proposition4AndRatio

end Papers.arxiv_2210_13520
