module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v2), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balancing, Cobalancing, Lucas-Balancing, and Pell Sequences

This module defines the balancing sequence $B_n$, the Behera--Panda balancer relation, and the
companion cobalancing, Lucas-balancing, Lucas-cobalancing, and Pell sequences together with their
Binet formulas and Pell-type quadratic identities, all strictly inside
`namespace Papers.arxiv_2212_06372` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06372.balancingNumber`, `Papers.arxiv_2212_06372.balancingNumber_strictMono`,
  `Papers.arxiv_2212_06372.balancingNumber_binet`: the balancing sequence $B_0 = 0, B_1 = 1,
  B_{n+2} = 6 B_{n+1} - B_n$, strict monotonicity, and Binet's formula.
* `Papers.arxiv_2212_06372.IsBalancingWith`, `Papers.arxiv_2212_06372.cobalancingNumber`,
  `Papers.arxiv_2212_06372.isBalancingWith_balancingNumber_cobalancingNumber`: the Behera--Panda
  balancer relation and cobalancing sequence $c_n$.
* `Papers.arxiv_2212_06372.lucasBalancingNumber`,
  `Papers.arxiv_2212_06372.lucasBalancingNumber_binet`,
  `Papers.arxiv_2212_06372.eight_mul_balancingNumber_sq_add_one`: Lucas-balancing sequence $C_n$
  and identity $8 B_n^2 + 1 = C_n^2$.
* `Papers.arxiv_2212_06372.lucasCobalancingNumber`,
  `Papers.arxiv_2212_06372.lucasCobalancingNumber_binet`,
  `Papers.arxiv_2212_06372.eight_mul_cobalancingNumber_sq_add`: Lucas-cobalancing sequence
  $\tilde{C}_n$ and identity $8 c_n^2 + 8 c_n + 1 = \tilde{C}_n^2$.
* `Papers.arxiv_2212_06372.pellNumber`, `Papers.arxiv_2212_06372.pellNumber_binet`,
  `Papers.arxiv_2212_06372.odd_pellNumber_two_mul_add_one`: Pell sequence $P_n$, Binet formula,
  and oddness at odd indices.
-/

public section

namespace Papers.arxiv_2212_06372

/-! ### Balancing numbers -/

/-- The $n$-th balancing number $B_n$, defined by $B_0 = 0$, $B_1 = 1$, and
$B_{n+2} = 6 B_{n+1} - B_n$. -/
@[expose] def balancingNumber : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * balancingNumber (n + 1) - balancingNumber n

/-- Definitional base case $B_0 = 0$. -/
@[scoped simp] theorem balancingNumber_zero : balancingNumber 0 = 0 := rfl

/-- Definitional base case $B_1 = 1$. -/
@[scoped simp] theorem balancingNumber_one : balancingNumber 1 = 1 := rfl

/-- Definitional value $B_2 = 6$. -/
@[scoped simp] theorem balancingNumber_two : balancingNumber 2 = 6 := rfl

/-- Recurrence $B_{n+2} = 6 B_{n+1} - B_n$ for all $n \in \mathbb{N}$. -/
theorem balancingNumber_add_two (n : ℕ) :
    balancingNumber (n + 2) = 6 * balancingNumber (n + 1) - balancingNumber n :=
  rfl

private theorem balancingNumber_lt_succ (n : ℕ) :
    balancingNumber n < balancingNumber (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [balancingNumber_add_two]
    omega

/-- The balancing sequence is strictly increasing. -/
theorem balancingNumber_strictMono : StrictMono balancingNumber :=
  strictMono_nat_of_lt_succ balancingNumber_lt_succ

/-- Additive recurrence $B_{n+2} + B_n = 6 B_{n+1}$ without truncated subtraction. -/
theorem balancingNumber_add_two_add (n : ℕ) :
    balancingNumber (n + 2) + balancingNumber n = 6 * balancingNumber (n + 1) := by
  have hlt := balancingNumber_lt_succ n
  rw [balancingNumber_add_two]
  omega

private theorem one_add_sqrt_two_sq : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination hsq

private theorem one_sub_sqrt_two_sq : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination hsq

private theorem one_add_sqrt_two_pow_four :
    (1 + Real.sqrt 2) ^ 4 = 6 * (1 + Real.sqrt 2) ^ 2 - 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  calc
    (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [one_add_sqrt_two_sq]
    _ = 6 * (3 + 2 * Real.sqrt 2) - 1 := by linear_combination 4 * hsq
    _ = 6 * (1 + Real.sqrt 2) ^ 2 - 1 := by rw [one_add_sqrt_two_sq]

private theorem one_sub_sqrt_two_pow_four :
    (1 - Real.sqrt 2) ^ 4 = 6 * (1 - Real.sqrt 2) ^ 2 - 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  calc
    (1 - Real.sqrt 2) ^ 4 = ((1 - Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = (3 - 2 * Real.sqrt 2) ^ 2 := by rw [one_sub_sqrt_two_sq]
    _ = 6 * (3 - 2 * Real.sqrt 2) - 1 := by linear_combination 4 * hsq
    _ = 6 * (1 - Real.sqrt 2) ^ 2 - 1 := by rw [one_sub_sqrt_two_sq]

/-- Binet formula for balancing numbers in terms of the Pell unit $1 \pm \sqrt{2}$:
$B_n = \frac{(1+\sqrt{2})^{2n} - (1-\sqrt{2})^{2n}}{4\sqrt{2}}$. -/
theorem balancingNumber_binet (n : ℕ) :
    (balancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n) - (1 - Real.sqrt 2) ^ (2 * n)) / (4 * Real.sqrt 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hden : (4 * Real.sqrt 2) ≠ 0 := by positivity
    rw [balancingNumber_one, Nat.cast_one, mul_one, one_add_sqrt_two_sq, one_sub_sqrt_two_sq]
    field_simp [hden]
    ring
  | more m ih0 ih1 =>
    have hadd : (balancingNumber (m + 2) : ℝ) =
        6 * (balancingNumber (m + 1) : ℝ) - (balancingNumber m : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (balancingNumber_add_two_add m)
      push_cast at h
      linarith
    rw [hadd, ih1, ih0,
      show 2 * (m + 2) = 2 * m + 4 by ring,
      show 2 * (m + 1) = 2 * m + 2 by ring,
      pow_add, pow_add, pow_add, pow_add,
      one_add_sqrt_two_pow_four, one_sub_sqrt_two_pow_four]
    ring

/-! ### Behera--Panda balancer relation and cobalancing numbers -/

/-- The Behera--Panda balancer relation: $r$ is a balancer for $n$ when
$\sum_{i=1}^{n-1} i = \sum_{j=1}^r (n + j)$. -/
@[expose] def IsBalancingWith (n r : ℕ) : Prop :=
  ∑ i ∈ Finset.Ico 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j)

/-- Definitional unfolding of `IsBalancingWith`. -/
theorem isBalancingWith_iff (n r : ℕ) :
    IsBalancingWith n r ↔ ∑ i ∈ Finset.Ico 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j) :=
  Iff.rfl

/-- The $n$-th cobalancing number (balancer of $B_n$), defined by $c_0 = 0$, $c_1 = 0$, and
$c_{n+2} = 6 c_{n+1} - c_n + 2$. -/
@[expose] def cobalancingNumber : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 6 * cobalancingNumber (n + 1) - cobalancingNumber n + 2

/-- Recurrence $c_{n+2} = 6 c_{n+1} - c_n + 2$ for all $n \in \mathbb{N}$. -/
theorem cobalancingNumber_add_two (n : ℕ) :
    cobalancingNumber (n + 2) = 6 * cobalancingNumber (n + 1) - cobalancingNumber n + 2 :=
  rfl

private theorem cobalancingNumber_le_succ (n : ℕ) :
    cobalancingNumber n ≤ cobalancingNumber (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [cobalancingNumber_add_two]
    omega

private theorem cobalancingNumber_add_two_add (n : ℕ) :
    cobalancingNumber (n + 2) + cobalancingNumber n = 6 * cobalancingNumber (n + 1) + 2 := by
  have hle := cobalancingNumber_le_succ n
  rw [cobalancingNumber_add_two]
  omega

/-! ### Lucas-balancing numbers -/

/-- The $n$-th Lucas-balancing number $C_n$, defined by $C_0 = 1$, $C_1 = 3$, and
$C_{n+2} = 6 C_{n+1} - C_n$. -/
@[expose] def lucasBalancingNumber : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => 6 * lucasBalancingNumber (n + 1) - lucasBalancingNumber n

private theorem lucasBalancingNumber_lt_succ (n : ℕ) :
    lucasBalancingNumber n < lucasBalancingNumber (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    change lucasBalancingNumber (m + 1) <
      6 * lucasBalancingNumber (m + 1) - lucasBalancingNumber m
    omega

private theorem lucasBalancingNumber_add_two_add (n : ℕ) :
    lucasBalancingNumber (n + 2) + lucasBalancingNumber n = 6 * lucasBalancingNumber (n + 1) := by
  have hlt := lucasBalancingNumber_lt_succ n
  change (6 * lucasBalancingNumber (n + 1) - lucasBalancingNumber n) + lucasBalancingNumber n = _
  omega

/-- Binet formula for Lucas-balancing numbers:
$C_n = \frac{(1+\sqrt{2})^{2n} + (1-\sqrt{2})^{2n}}{2}$. -/
theorem lucasBalancingNumber_binet (n : ℕ) :
    (lucasBalancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n) + (1 - Real.sqrt 2) ^ (2 * n)) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasBalancingNumber]
  | one =>
    rw [show lucasBalancingNumber 1 = 3 from rfl, Nat.cast_ofNat, mul_one,
      one_add_sqrt_two_sq, one_sub_sqrt_two_sq]
    ring
  | more m ih0 ih1 =>
    have hadd : (lucasBalancingNumber (m + 2) : ℝ) =
        6 * (lucasBalancingNumber (m + 1) : ℝ) - (lucasBalancingNumber m : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (lucasBalancingNumber_add_two_add m)
      push_cast at h
      linarith
    rw [hadd, ih1, ih0,
      show 2 * (m + 2) = 2 * m + 4 by ring,
      show 2 * (m + 1) = 2 * m + 2 by ring,
      pow_add, pow_add, pow_add, pow_add,
      one_add_sqrt_two_pow_four, one_sub_sqrt_two_pow_four]
    ring

/-- Quadratic Pell identity $8 B_n^2 + 1 = C_n^2$. -/
theorem eight_mul_balancingNumber_sq_add_one (n : ℕ) :
    8 * balancingNumber n ^ 2 + 1 = lucasBalancingNumber n ^ 2 := by
  suffices ((8 * balancingNumber n ^ 2 + 1 : ℕ) : ℝ) =
      ((lucasBalancingNumber n ^ 2 : ℕ) : ℝ) from
    Nat.cast_injective this
  push_cast
  rw [balancingNumber_binet n, lucasBalancingNumber_binet n]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hprod : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := by
    linear_combination -hsq
  have hprod_pow : ((1 + Real.sqrt 2) * (1 - Real.sqrt 2)) ^ (2 * n) = 1 := by
    rw [hprod, pow_mul]
    norm_num
  have hden : (4 * Real.sqrt 2) ^ 2 = 32 := by
    linear_combination 16 * hsq
  rw [div_pow, hden, div_pow]
  have hmul : (1 + Real.sqrt 2) ^ (2 * n) * (1 - Real.sqrt 2) ^ (2 * n) = 1 := by
    rw [← mul_pow, hprod_pow]
  linear_combination -hmul

private theorem two_mul_balancing_add_cobalancing_add_one (n : ℕ) :
    2 * balancingNumber n + 2 * cobalancingNumber n + 1 = lucasBalancingNumber n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih0 ih1 =>
    have hb := balancingNumber_add_two_add m
    have hc := cobalancingNumber_add_two_add m
    have hl := lucasBalancingNumber_add_two_add m
    omega

private theorem two_mul_sum_Ico_one (n : ℕ) :
    2 * ∑ i ∈ Finset.Ico 1 n, i = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private theorem two_mul_sum_Icc_one_add (n r : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 r, (n + j) = 2 * r * n + r * (r + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- The cobalancing number $c_m$ is a balancer for the balancing number $B_m$. -/
theorem isBalancingWith_balancingNumber_cobalancingNumber (m : ℕ) :
    IsBalancingWith (balancingNumber m) (cobalancingNumber m) := by
  rw [isBalancingWith_iff]
  have hmul : 2 * ∑ i ∈ Finset.Ico 1 (balancingNumber m), i =
      2 * ∑ j ∈ Finset.Icc 1 (cobalancingNumber m), (balancingNumber m + j) := by
    rw [two_mul_sum_Ico_one, two_mul_sum_Icc_one_add]
    have hsq := eight_mul_balancingNumber_sq_add_one m
    have hlin := two_mul_balancing_add_cobalancing_add_one m
    rw [← hlin] at hsq
    generalize balancingNumber m = b at hsq ⊢
    generalize cobalancingNumber m = c at hsq ⊢
    cases b with
    | zero =>
      have hc0 : c = 0 := by nlinarith
      simp [hc0]
    | succ b' =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

/-! ### Lucas-cobalancing numbers -/

/-- The $n$-th Lucas-cobalancing number $\tilde{C}_n$, defined by $\tilde{C}_0 = 1$,
$\tilde{C}_1 = 1$, $\tilde{C}_2 = 7$, and $\tilde{C}_{n+3} = 6 \tilde{C}_{n+2} - \tilde{C}_{n+1}$.
-/
@[expose] def lucasCobalancingNumber : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 7
  | n + 3 => 6 * lucasCobalancingNumber (n + 2) - lucasCobalancingNumber (n + 1)

private theorem lucasCobalancingNumber_lt_succ (n : ℕ) :
    lucasCobalancingNumber (n + 1) < lucasCobalancingNumber (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    change lucasCobalancingNumber (m + 2) <
      6 * lucasCobalancingNumber (m + 2) - lucasCobalancingNumber (m + 1)
    omega

private theorem lucasCobalancingNumber_add_three_add (n : ℕ) :
    lucasCobalancingNumber (n + 3) + lucasCobalancingNumber (n + 1) =
      6 * lucasCobalancingNumber (n + 2) := by
  have hlt := lucasCobalancingNumber_lt_succ n
  change (6 * lucasCobalancingNumber (n + 2) - lucasCobalancingNumber (n + 1)) +
      lucasCobalancingNumber (n + 1) = _
  omega

/-- Binet formula for Lucas-cobalancing numbers for $n \ge 1$:
$\tilde{C}_n = \frac{(1+\sqrt{2})^{2n-1} + (1-\sqrt{2})^{2n-1}}{2}$. -/
theorem lucasCobalancingNumber_binet {n : ℕ} (hn : 1 ≤ n) :
    (lucasCobalancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n - 1) + (1 - Real.sqrt 2) ^ (2 * n - 1)) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    change ((1 : ℕ) : ℝ) = ((1 + Real.sqrt 2) ^ 1 + (1 - Real.sqrt 2) ^ 1) / 2
    ring
  | one =>
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    change ((7 : ℕ) : ℝ) = ((1 + Real.sqrt 2) ^ 3 + (1 - Real.sqrt 2) ^ 3) / 2
    linear_combination -3 * hsq
  | more k ih0 ih1 =>
    have hadd : (lucasCobalancingNumber (k + 3) : ℝ) =
        6 * (lucasCobalancingNumber (k + 2) : ℝ) - (lucasCobalancingNumber (k + 1) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (lucasCobalancingNumber_add_three_add k)
      push_cast at h
      linarith
    rw [show k + 2 + 1 = k + 3 by omega, hadd,
      show k + 1 + 1 = k + 2 by omega, ih1, ih0,
      show 2 * (k + 3) - 1 = (2 * (k + 1) - 1) + 4 by omega,
      show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 by omega,
      pow_add, pow_add, pow_add, pow_add,
      one_add_sqrt_two_pow_four, one_sub_sqrt_two_pow_four]
    ring

private theorem two_mul_cobalancing_add_one_binet {n : ℕ} (hn : 1 ≤ n) :
    (2 * (cobalancingNumber n : ℝ) + 1) =
      ((1 + Real.sqrt 2) ^ (2 * n - 1) - (1 - Real.sqrt 2) ^ (2 * n - 1)) /
        (2 * Real.sqrt 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    have hden : (2 * Real.sqrt 2) ≠ 0 := by positivity
    change 2 * ((0 : ℕ) : ℝ) + 1 =
      ((1 + Real.sqrt 2) ^ 1 - (1 - Real.sqrt 2) ^ 1) / (2 * Real.sqrt 2)
    field_simp [hden]
    ring
  | one =>
    have hden : (2 * Real.sqrt 2) ≠ 0 := by positivity
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    change 2 * ((2 : ℕ) : ℝ) + 1 =
      ((1 + Real.sqrt 2) ^ 3 - (1 - Real.sqrt 2) ^ 3) / (2 * Real.sqrt 2)
    field_simp [hden]
    linear_combination -2 * Real.sqrt 2 * hsq
  | more k ih0 ih1 =>
    have hadd : 2 * (cobalancingNumber (k + 3) : ℝ) + 1 =
        6 * (2 * (cobalancingNumber (k + 2) : ℝ) + 1) -
          (2 * (cobalancingNumber (k + 1) : ℝ) + 1) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (cobalancingNumber_add_two_add (k + 1))
      push_cast at h
      linarith
    rw [show k + 2 + 1 = k + 3 by omega, hadd,
      show k + 1 + 1 = k + 2 by omega, ih1, ih0,
      show 2 * (k + 3) - 1 = (2 * (k + 1) - 1) + 4 by omega,
      show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 by omega,
      pow_add, pow_add, pow_add, pow_add,
      one_add_sqrt_two_pow_four, one_sub_sqrt_two_pow_four]
    ring

/-- Quadratic Pell identity $8 c_n^2 + 8 c_n + 1 = \tilde{C}_n^2$. -/
theorem eight_mul_cobalancingNumber_sq_add (n : ℕ) :
    8 * cobalancingNumber n ^ 2 + 8 * cobalancingNumber n + 1 =
      lucasCobalancingNumber n ^ 2 := by
  cases n with
  | zero => decide
  | succ m =>
    suffices ((8 * cobalancingNumber (m + 1) ^ 2 + 8 * cobalancingNumber (m + 1) + 1 : ℕ) : ℝ) =
        ((lucasCobalancingNumber (m + 1) ^ 2 : ℕ) : ℝ) from
      Nat.cast_injective this
    push_cast
    have hc := two_mul_cobalancing_add_one_binet (show 1 ≤ m + 1 by omega)
    have hl := lucasCobalancingNumber_binet (show 1 ≤ m + 1 by omega)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hprod : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := by
      linear_combination -hsq
    have hprod_pow : ((1 + Real.sqrt 2) * (1 - Real.sqrt 2)) ^ (2 * (m + 1) - 1) = -1 := by
      rw [hprod, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hmul :
        (1 + Real.sqrt 2) ^ (2 * (m + 1) - 1) * (1 - Real.sqrt 2) ^ (2 * (m + 1) - 1) = -1 := by
      rw [← mul_pow, hprod_pow]
    have hden : (2 * Real.sqrt 2) ^ 2 = 8 := by
      linear_combination 4 * hsq
    have hlhs : 8 * (cobalancingNumber (m + 1) : ℝ) ^ 2 + 8 * (cobalancingNumber (m + 1) : ℝ) + 1 =
        2 * (2 * (cobalancingNumber (m + 1) : ℝ) + 1) ^ 2 - 1 := by ring
    rw [hlhs, hc, hl, div_pow, hden, div_pow]
    linear_combination -hmul

/-! ### Pell numbers -/

/-- The $n$-th Pell number $P_n$, defined by $P_0 = 0$, $P_1 = 1$, and
$P_{n+2} = 2 P_{n+1} + P_n$. -/
@[expose] def pellNumber : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellNumber (n + 1) + pellNumber n

/-- Binet formula for Pell numbers: $P_n = \frac{(1+\sqrt{2})^n - (1-\sqrt{2})^n}{2\sqrt{2}}$. -/
theorem pellNumber_binet (n : ℕ) :
    (pellNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n) / (2 * Real.sqrt 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pellNumber]
  | one =>
    have hden : (2 * Real.sqrt 2) ≠ 0 := by positivity
    change ((1 : ℕ) : ℝ) = ((1 + Real.sqrt 2) ^ 1 - (1 - Real.sqrt 2) ^ 1) / (2 * Real.sqrt 2)
    field_simp [hden]
    ring
  | more m ih0 ih1 =>
    have hadd : (pellNumber (m + 2) : ℝ) =
        2 * (pellNumber (m + 1) : ℝ) + (pellNumber m : ℝ) := by
      change ((2 * pellNumber (m + 1) + pellNumber m : ℕ) : ℝ) = _
      push_cast
      rfl
    have hp1 : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 := by
      rw [one_add_sqrt_two_sq]; ring
    have hp2 : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by
      rw [one_sub_sqrt_two_sq]; ring
    rw [hadd, ih1, ih0, pow_add _ m 2, pow_add _ m 2, pow_succ, pow_succ, hp1, hp2]
    ring

/-- Every odd-indexed Pell number $P_{2k+1}$ is odd. -/
theorem odd_pellNumber_two_mul_add_one (k : ℕ) : Odd (pellNumber (2 * k + 1)) := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
    change Odd (2 * pellNumber (2 * m + 2) + pellNumber (2 * m + 1))
    rcases ih with ⟨t, ht⟩
    exact ⟨pellNumber (2 * m + 2) + t, by omega⟩

end Papers.arxiv_2212_06372
