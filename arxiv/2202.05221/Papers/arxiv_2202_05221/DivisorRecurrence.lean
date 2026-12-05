module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filip Gawron and Maciej Ulas,
"Signs behaviour of sums of weighted numbers of partitions", arXiv:2202.05221 (v1),
https://arxiv.org/abs/2202.05221v1. Original paper copyright (c) 2022 Filip Gawron and Maciej Ulas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05221.Defs
public import Papers.arxiv_2202_05221.EulerDeriv

import Mathlib.Tactic.Ring

/-!
# Divisor Polynomials and Double Recurrence for Weighted Partition Sums

This module formalizes the $A$-divisor polynomials $p_{A,n}(t)$ and $q_{A,n}(t)$, their generating
function convolution and differential relations with the $A$-partition polynomials $f_{A,n}(t)$,
their specializations at $t = 1$ to restricted divisor-count and divisor-sum functions, and the
resulting double recurrence relation for the alternating moment sums
$S_{A,k}(n) = \sum_{i=0}^n (-1)^i i^k c_A(i, n)$ from *"Signs behaviour of sums of weighted
numbers of partitions"* by Filip Gawron and Maciej Ulas (`arXiv:2202.05221v1`).

## Main declarations

- **Euler-derivation evaluation identity for $S_{A,k}(n)$**:
  - `Papers.arxiv_2202_05221.partSignedMoment_eq_eval_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.intCast_partSignedMoment_eq_eval_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.cast_partSignedMoment_eq_eval_iterate_eulerDeriv`:
    $S_{A,k}(n) = \delta^{(k)}(f_{A,n}(t))\big|_{t=-1}$ over $\mathbb{Z}$, arbitrary commutative
    rings, and $\mathbb{R}$.
- **Restricted divisor sets $A(n)$ and divisor polynomials $p_{A,n}(t)$, $q_{A,n}(t)$**:
  - `Papers.arxiv_2202_05221.divisorsIn`, `Papers.arxiv_2202_05221.divisorsIn_def`,
    `Papers.arxiv_2202_05221.mem_divisorsIn`, `Papers.arxiv_2202_05221.mem_divisorsIn_of_pos`,
    `Papers.arxiv_2202_05221.divisorsIn_zero`, `Papers.arxiv_2202_05221.divisorsIn_empty`,
    `Papers.arxiv_2202_05221.divisorsIn_singleton`, `Papers.arxiv_2202_05221.divisorsIn_univ`,
    `Papers.arxiv_2202_05221.divisorsIn_pos_univ`, `Papers.arxiv_2202_05221.divisorsIn_congr`,
    `Papers.arxiv_2202_05221.divisorsIn_congr_Icc`:
    the finite subset $A(n) = \{d \in A : d \mid n\}$ of positive divisors of $n$ lying in $A$.
  - `Papers.arxiv_2202_05221.partDivisorPoly`, `Papers.arxiv_2202_05221.partDivisorPoly_def`,
    `Papers.arxiv_2202_05221.partDivisorPoly_zero`, `Papers.arxiv_2202_05221.partDivisorPoly_empty`,
    `Papers.arxiv_2202_05221.partDivisorPoly_singleton`,
    `Papers.arxiv_2202_05221.map_partDivisorPoly`, `Papers.arxiv_2202_05221.partDivisorPoly_congr`,
    `Papers.arxiv_2202_05221.partDivisorPoly_inter_Icc`:
    $p_{A,n}(t) = \sum_{a \in A(n)} t^{n/a} \in R[t]$.
  - `Papers.arxiv_2202_05221.partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly_def`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly_zero`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly_empty`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly_singleton`,
    `Papers.arxiv_2202_05221.map_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly_congr`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly_inter_Icc`:
    $q_{A,n}(t) = \sum_{a \in A(n)} a\,t^{n/a} \in R[t]$.
- **Convolution and differential identities for $p_{A,n}$, $q_{A,n}$, and $f_{A,n}$**:
  - `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly`,
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv`,
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly_real`,
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv_real`:
    $\sum_{i=1}^n p_{A,i}(t) f_{A,n-i}(t) = t f'_{A,n}(t) = \delta(f_{A,n}(t))$.
  - `Papers.arxiv_2202_05221.sum_partWeightedDivisorPoly_mul_partPoly`,
    `Papers.arxiv_2202_05221.sum_partWeightedDivisorPoly_mul_partPoly_eq_nsmul`,
    `Papers.arxiv_2202_05221.sum_partWeightedDivisorPoly_mul_partPoly_real`:
    $\sum_{i=1}^n q_{A,i}(t) f_{A,n-i}(t) = n f_{A,n}(t)$.
  - `Papers.arxiv_2202_05221.X_mul_derivative_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.eulerDeriv_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.X_mul_derivative_partWeightedDivisorPoly_real`,
    `Papers.arxiv_2202_05221.eulerDeriv_partWeightedDivisorPoly_real`:
    $t q'_{A,n}(t) = n p_{A,n}(t)$.
- **Specializations at $t = 1$ ($\tau_A(n)$ and $\sigma_A(n)$)**:
  - `Papers.arxiv_2202_05221.eval_one_partDivisorPoly`,
    `Papers.arxiv_2202_05221.eval_one_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.sum_divisorsIn_eq_weightedDivisorSum`.
- **Iterated Euler derivatives of $p_{A,n}(t)$ and double recurrence for $S_{A,k}(n)$**:
  - `Papers.arxiv_2202_05221.iterate_eulerDeriv_partDivisorPoly`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_partDivisorPoly_real`,
    `Papers.arxiv_2202_05221.eval_iterate_eulerDeriv_partDivisorPoly`,
    `Papers.arxiv_2202_05221.eval_neg_one_iterate_eulerDeriv_partDivisorPoly`,
    `Papers.arxiv_2202_05221.eval_neg_one_iterate_eulerDeriv_partDivisorPoly_real`:
    $\delta^{(k)}(p_{A,n}(t)) = \sum_{a \in A(n)} (n/a)^k t^{n/a}$ and its evaluation at $t = -1$.
  - `Papers.arxiv_2202_05221.partSignedMoment_succ`,
    `Papers.arxiv_2202_05221.cast_partSignedMoment_succ`:
    $S_{A,k+1}(n) = \sum_{i=1}^n \sum_{j=0}^k \binom{k}{j}
    \delta^{(j)}(p_{A,i}(t))\big|_{t=-1} S_{A,k-j}(n-i)$.

## Source correspondence

- `arXiv:2202.05221v1`, Section 2 (`\label{sec2}`):
  - Evaluation formula $S_{A,k}(n) = \delta^{(k)}(f_{A,n}(t))\big|_{t=-1}$ (`main.tex` line 144):
    `Papers.arxiv_2202_05221.partSignedMoment_eq_eval_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.intCast_partSignedMoment_eq_eval_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.cast_partSignedMoment_eq_eval_iterate_eulerDeriv`.
  - Restricted divisor set $A(n) = \{d \in A : d \mid n\}$ and divisor polynomials $p_{A,n}(t)$,
    $q_{A,n}(t)$ (`main.tex` lines 150--154 and 166--172):
    `Papers.arxiv_2202_05221.divisorsIn`, `Papers.arxiv_2202_05221.mem_divisorsIn`,
    `Papers.arxiv_2202_05221.mem_divisorsIn_of_pos`, `Papers.arxiv_2202_05221.partDivisorPoly`,
    `Papers.arxiv_2202_05221.partWeightedDivisorPoly`.
  - Lemma 2.2 (`\label{pqrelations}`, `main.tex` lines 158--197):
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly`,
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv`,
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly_real`,
    `Papers.arxiv_2202_05221.sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv_real`,
    `Papers.arxiv_2202_05221.sum_partWeightedDivisorPoly_mul_partPoly`,
    `Papers.arxiv_2202_05221.sum_partWeightedDivisorPoly_mul_partPoly_eq_nsmul`,
    `Papers.arxiv_2202_05221.sum_partWeightedDivisorPoly_mul_partPoly_real`,
    `Papers.arxiv_2202_05221.X_mul_derivative_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.eulerDeriv_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.X_mul_derivative_partWeightedDivisorPoly_real`,
    `Papers.arxiv_2202_05221.eulerDeriv_partWeightedDivisorPoly_real`.
  - Remark 2.3 (`main.tex` lines 199--201):
    `Papers.arxiv_2202_05221.eval_one_partDivisorPoly`,
    `Papers.arxiv_2202_05221.eval_one_partWeightedDivisorPoly`,
    `Papers.arxiv_2202_05221.sum_divisorsIn_eq_weightedDivisorSum`.
  - Corollary 2.4 (`\label{relationS}`, `main.tex` lines 205--229):
    `Papers.arxiv_2202_05221.partSignedMoment_succ`,
    `Papers.arxiv_2202_05221.cast_partSignedMoment_succ`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_partDivisorPoly`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_partDivisorPoly_real`,
    `Papers.arxiv_2202_05221.eval_neg_one_iterate_eulerDeriv_partDivisorPoly`,
    `Papers.arxiv_2202_05221.eval_neg_one_iterate_eulerDeriv_partDivisorPoly_real`.
-/

@[expose] public section

open scoped Finset BigOperators PowerSeries

namespace Papers.arxiv_2202_05221

/-! ### 1. Evaluation identity for $S_{A,k}(n)$ via the Euler derivation -/

/-- Over any commutative ring `R`, casting the alternating moment sum $S_{A,k}(n)$ equals evaluating
the $k$-th iterate of `Polynomial.eulerDeriv R` on `partPoly R A n` at `-1`. -/
theorem intCast_partSignedMoment_eq_eval_iterate_eulerDeriv (R : Type*) [CommRing R]
    (A : Set ℕ) (k n : ℕ) :
    (partSignedMoment A k n : R) =
      ((eulerDeriv R)^[k] (partPoly R A n)).eval (-1) := by
  rw [partSignedMoment_def, Int.cast_sum,
    eval_iterate_eulerDeriv_of_natDegree_le k (natDegree_partPoly_le R A n) (-1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_partPoly]
  push_cast
  ring

/-- **Euler-derivation evaluation formula for $S_{A,k}(n)$**: for every $A \subseteq \mathbb{N}$
and $k, n \in \mathbb{N}$, $S_{A,k}(n) = \delta^{(k)}(f_{A,n}(t))\big|_{t=-1}$ in $\mathbb{Z}$. -/
theorem partSignedMoment_eq_eval_iterate_eulerDeriv (A : Set ℕ) (k n : ℕ) :
    partSignedMoment A k n =
      ((eulerDeriv ℤ)^[k] (partPoly ℤ A n)).eval (-1) := by
  simpa using intCast_partSignedMoment_eq_eval_iterate_eulerDeriv ℤ A k n

/-- Real-valued evaluation formula $(S_{A,k}(n) : \mathbb{R}) =
\delta^{(k)}(f_{A,n}(t))\big|_{t=-1}$ in $\mathbb{R}$. -/
theorem cast_partSignedMoment_eq_eval_iterate_eulerDeriv (A : Set ℕ) (k n : ℕ) :
    (partSignedMoment A k n : ℝ) =
      ((eulerDeriv ℝ)^[k] (partPoly ℝ A n)).eval (-1) :=
  intCast_partSignedMoment_eq_eval_iterate_eulerDeriv ℝ A k n

/-! ### 2. Restricted divisor subsets $A(n)$ and divisor polynomials $p_{A,n}(t), q_{A,n}(t)$ -/

/-- The finite set $A(n)$ of divisors of $n$ (when $n \neq 0$) that belong to $A$, defined
classically without requiring a `DecidablePred` instance on `A`. -/
noncomputable def divisorsIn (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical exact n.divisors.filter (· ∈ A)

/-- Explicit unfolding of `Nat.Partition.divisorsIn` as a classical `Finset.filter` on
`n.divisors`. -/
theorem divisorsIn_def (A : Set ℕ) (n : ℕ) :
    divisorsIn A n =
      @Finset.filter ℕ (· ∈ A) (Classical.decPred (· ∈ A)) n.divisors := by
  ext a
  simp [divisorsIn]

/-- Membership in `divisorsIn A n` holds if and only if `a ∣ n`, `n ≠ 0`, and `a ∈ A`. -/
@[simp, grind =]
theorem mem_divisorsIn {A : Set ℕ} {n a : ℕ} :
    a ∈ divisorsIn A n ↔ a ∣ n ∧ n ≠ 0 ∧ a ∈ A := by
  simp [divisorsIn_def, Nat.mem_divisors, and_assoc]

/-- For positive `n`, `a ∈ divisorsIn A n` holds if and only if `a ∈ A` and `a ∣ n`. -/
theorem mem_divisorsIn_of_pos {A : Set ℕ} {n a : ℕ} (hn : 0 < n) :
    a ∈ divisorsIn A n ↔ a ∈ A ∧ a ∣ n := by
  rw [mem_divisorsIn]
  exact ⟨fun ⟨hd, _, ha⟩ ↦ ⟨ha, hd⟩, fun ⟨ha, hd⟩ ↦ ⟨hd, hn.ne', ha⟩⟩

/-- At `n = 0`, `divisorsIn A 0` is empty. -/
@[simp]
theorem divisorsIn_zero (A : Set ℕ) :
    divisorsIn A 0 = ∅ := by
  ext a
  simp

/-- For the empty set `∅`, `divisorsIn ∅ n` is empty for every `n`. -/
@[simp]
theorem divisorsIn_empty (n : ℕ) :
    divisorsIn ∅ n = ∅ := by
  ext a
  simp

/-- For a singleton `{a}`, `divisorsIn {a} n` equals `{a}` when `a ∣ n` and `n ≠ 0`, and `∅`
otherwise. -/
theorem divisorsIn_singleton (a n : ℕ) :
    divisorsIn {a} n = if a ∣ n ∧ n ≠ 0 then {a} else ∅ := by
  ext b
  split_ifs with h
  · simp only [mem_divisorsIn, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, hba⟩ ↦ hba, fun hba ↦ ⟨hba ▸ h.1, h.2, hba⟩⟩
  · simp only [mem_divisorsIn, Set.mem_singleton_iff, Finset.notMem_empty, iff_false]
    exact fun ⟨hbn, hn0, hba⟩ ↦ h ⟨hba ▸ hbn, hn0⟩

/-- For `Set.univ`, `divisorsIn Set.univ n` equals `n.divisors`. -/
@[simp]
theorem divisorsIn_univ (n : ℕ) :
    divisorsIn Set.univ n = n.divisors := by
  ext a
  simp [Nat.mem_divisors]

/-- Since every divisor of a nonzero natural number is positive, `divisorsIn {a : ℕ | 0 < a} n`
agrees with `n.divisors` for all `n`. -/
theorem divisorsIn_pos_univ (n : ℕ) :
    divisorsIn {a : ℕ | 0 < a} n = n.divisors := by
  ext a
  simp only [mem_divisorsIn, Set.mem_ofPred_eq, Nat.mem_divisors]
  exact ⟨fun ⟨hd, hn0, _⟩ ↦ ⟨hd, hn0⟩,
    fun ⟨hd, hn0⟩ ↦ ⟨hd, hn0, Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)⟩⟩

/-- Congruence of `divisorsIn A n` when `A` and `B` agree on `[1, n]`. -/
theorem divisorsIn_congr {A B : Set ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    divisorsIn A n = divisorsIn B n := by
  ext a
  simp only [mem_divisorsIn]
  refine and_congr_right fun hd ↦ and_congr_right fun hn0 ↦ ?_
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  exact h a (Nat.pos_of_dvd_of_pos hd hn) (Nat.le_of_dvd hn hd)

/-- Finite-cutoff invariance of `divisorsIn`: for `n ≤ N`, intersecting `A` with `[1, N]` leaves
`divisorsIn A n` unchanged. -/
theorem divisorsIn_congr_Icc {A : Set ℕ} {n N : ℕ} (hn : n ≤ N) :
    divisorsIn (A ∩ Set.Icc 1 N) n = divisorsIn A n :=
  divisorsIn_congr fun _ hm1 hmn ↦
    ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, hm1, hmn.trans hn⟩⟩

/-- The $A$-divisor polynomial $p_{A,n}(t) = \sum_{a \in A(n)} t^{n/a} \in R[t]$. -/
noncomputable def partDivisorPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) : Polynomial R :=
  ∑ a ∈ divisorsIn A n, Polynomial.X ^ (n / a)

/-- Definitional unfolding of `Nat.Partition.partDivisorPoly`. -/
theorem partDivisorPoly_def (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    partDivisorPoly R A n = ∑ a ∈ divisorsIn A n, Polynomial.X ^ (n / a) :=
  rfl

/-- At `n = 0`, $p_{A,0}(t) = 0$. -/
@[simp]
theorem partDivisorPoly_zero (R : Type*) [Semiring R] (A : Set ℕ) :
    partDivisorPoly R A 0 = 0 := by
  rw [partDivisorPoly_def, divisorsIn_zero, Finset.sum_empty]

/-- For the empty set `∅`, $p_{\emptyset,n}(t) = 0$. -/
@[simp]
theorem partDivisorPoly_empty (R : Type*) [Semiring R] (n : ℕ) :
    partDivisorPoly R ∅ n = 0 := by
  rw [partDivisorPoly_def, divisorsIn_empty, Finset.sum_empty]

/-- For a singleton `{a}`, $p_{\{a\},n}(t)$ equals $t^{n/a}$ when `a ∣ n` and `n ≠ 0`, and `0`
otherwise. -/
theorem partDivisorPoly_singleton (R : Type*) [Semiring R] (a n : ℕ) :
    partDivisorPoly R {a} n = if a ∣ n ∧ n ≠ 0 then Polynomial.X ^ (n / a) else 0 := by
  rw [partDivisorPoly_def, divisorsIn_singleton]
  split_ifs <;> simp

/-- Base change of `partDivisorPoly` along any semiring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_partDivisorPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (A : Set ℕ) (n : ℕ) :
    (partDivisorPoly R A n).map f = partDivisorPoly S A n := by
  rw [partDivisorPoly_def, partDivisorPoly_def, Polynomial.map_sum]
  simp

/-- Congruence of `partDivisorPoly R A n` when `A` and `B` agree on `[1, n]`. -/
theorem partDivisorPoly_congr {R : Type*} [Semiring R] {A B : Set ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    partDivisorPoly R A n = partDivisorPoly R B n := by
  rw [partDivisorPoly_def, partDivisorPoly_def, divisorsIn_congr h]

/-- Finite-cutoff identity $p_{A \cap [1, N], n}(t) = p_{A, n}(t)$ for all $n \le N$. -/
theorem partDivisorPoly_inter_Icc {R : Type*} [Semiring R] {A : Set ℕ} {n N : ℕ} (hn : n ≤ N) :
    partDivisorPoly R (A ∩ Set.Icc 1 N) n = partDivisorPoly R A n := by
  rw [partDivisorPoly_def, partDivisorPoly_def, divisorsIn_congr_Icc hn]

/-- The weighted $A$-divisor polynomial $q_{A,n}(t) = \sum_{a \in A(n)} a\,t^{n/a} \in R[t]$. -/
noncomputable def partWeightedDivisorPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    Polynomial R :=
  ∑ a ∈ divisorsIn A n, Polynomial.C (a : R) * Polynomial.X ^ (n / a)

/-- Definitional unfolding of `Nat.Partition.partWeightedDivisorPoly`. -/
theorem partWeightedDivisorPoly_def (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    partWeightedDivisorPoly R A n =
      ∑ a ∈ divisorsIn A n, Polynomial.C (a : R) * Polynomial.X ^ (n / a) :=
  rfl

/-- At `n = 0`, $q_{A,0}(t) = 0$. -/
@[simp]
theorem partWeightedDivisorPoly_zero (R : Type*) [Semiring R] (A : Set ℕ) :
    partWeightedDivisorPoly R A 0 = 0 := by
  rw [partWeightedDivisorPoly_def, divisorsIn_zero, Finset.sum_empty]

/-- For the empty set `∅`, $q_{\emptyset,n}(t) = 0$. -/
@[simp]
theorem partWeightedDivisorPoly_empty (R : Type*) [Semiring R] (n : ℕ) :
    partWeightedDivisorPoly R ∅ n = 0 := by
  rw [partWeightedDivisorPoly_def, divisorsIn_empty, Finset.sum_empty]

/-- For a singleton `{a}`, $q_{\{a\},n}(t)$ equals $a\,t^{n/a}$ when `a ∣ n` and `n ≠ 0`, and `0`
otherwise. -/
theorem partWeightedDivisorPoly_singleton (R : Type*) [Semiring R] (a n : ℕ) :
    partWeightedDivisorPoly R {a} n =
      if a ∣ n ∧ n ≠ 0 then Polynomial.C (a : R) * Polynomial.X ^ (n / a) else 0 := by
  rw [partWeightedDivisorPoly_def, divisorsIn_singleton]
  split_ifs <;> simp

/-- Base change of `partWeightedDivisorPoly` along any semiring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_partWeightedDivisorPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (A : Set ℕ) (n : ℕ) :
    (partWeightedDivisorPoly R A n).map f = partWeightedDivisorPoly S A n := by
  rw [partWeightedDivisorPoly_def, partWeightedDivisorPoly_def, Polynomial.map_sum]
  simp

/-- Congruence of `partWeightedDivisorPoly R A n` when `A` and `B` agree on `[1, n]`. -/
theorem partWeightedDivisorPoly_congr {R : Type*} [Semiring R] {A B : Set ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    partWeightedDivisorPoly R A n = partWeightedDivisorPoly R B n := by
  rw [partWeightedDivisorPoly_def, partWeightedDivisorPoly_def, divisorsIn_congr h]

/-- Finite-cutoff identity $q_{A \cap [1, N], n}(t) = q_{A, n}(t)$ for all $n \le N$. -/
theorem partWeightedDivisorPoly_inter_Icc {R : Type*} [Semiring R] {A : Set ℕ} {n N : ℕ}
    (hn : n ≤ N) :
    partWeightedDivisorPoly R (A ∩ Set.Icc 1 N) n = partWeightedDivisorPoly R A n := by
  rw [partWeightedDivisorPoly_def, partWeightedDivisorPoly_def, divisorsIn_congr_Icc hn]

/-! ### 3. Convolution and differential identities for $p_{A,n}$, $q_{A,n}$, and $f_{A,n}$ -/

private lemma addMonoidHom_finset_prod {α ι : Type*} [CommRing α] [DecidableEq ι] (D : α →+ α)
    (hD1 : D 1 = 0) (hDmul : ∀ x y : α, D (x * y) = D x * y + x * D y)
    (S : Finset ι) (b : ι → α) :
    D (∏ a ∈ S, b a) = ∑ a ∈ S, D (b a) * ∏ c ∈ S.erase a, b c := by
  induction S using Finset.induction with
  | empty => simp [hD1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hDmul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hac : a ≠ c := fun h ↦ ha (h ▸ hc)
    have ha_er : a ∉ s.erase c := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hac, Finset.prod_insert ha_er]
    ring

private lemma deriv_eq_sum_neg_mul_of_mul_prod_eq_one {α ι : Type*} [CommRing α] (D : α →+ α)
    (hD1 : D 1 = 0) (hDmul : ∀ x y : α, D (x * y) = D x * y + x * D y)
    {S : Finset ι} {F : α} {b g : ι → α}
    (hF : F * ∏ x ∈ S, b x = 1) (hbg : ∀ a ∈ S, b a * g a = 1) :
    D F = (∑ a ∈ S, (-D (b a)) * g a) * F := by
  classical
  have herase : ∀ a ∈ S, F * ∏ c ∈ S.erase a, b c = g a := fun a ha ↦ by
    calc F * ∏ c ∈ S.erase a, b c
        = (F * ∏ c ∈ S.erase a, b c) * (b a * g a) := by rw [hbg a ha, mul_one]
      _ = (F * (b a * ∏ c ∈ S.erase a, b c)) * g a := by ring
      _ = (F * ∏ c ∈ S, b c) * g a := by rw [Finset.mul_prod_erase S b ha]
      _ = g a := by rw [hF, one_mul]
  have h0 : D F * (∏ x ∈ S, b x) + F * D (∏ x ∈ S, b x) = 0 := by
    rw [← hDmul, hF, hD1]
  have hprod : F * D (∏ x ∈ S, b x) = ∑ a ∈ S, D (b a) * g a := by
    rw [addMonoidHom_finset_prod D hD1 hDmul S b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    calc F * (D (b a) * ∏ c ∈ S.erase a, b c)
        = D (b a) * (F * ∏ c ∈ S.erase a, b c) := by ring
      _ = D (b a) * g a := by rw [herase a ha]
  have hDF : D F + (∑ a ∈ S, D (b a) * g a) * F = 0 := by
    calc D F + (∑ a ∈ S, D (b a) * g a) * F
        = D F * (F * ∏ x ∈ S, b x) + (F * D (∏ x ∈ S, b x)) * F := by
            rw [hF, mul_one, hprod]
      _ = (D F * (∏ x ∈ S, b x) + F * D (∏ x ∈ S, b x)) * F := by ring
      _ = 0 := by rw [h0, zero_mul]
  calc D F = -((∑ a ∈ S, D (b a) * g a) * F) := eq_neg_of_add_eq_zero_left hDF
    _ = (∑ a ∈ S, (-D (b a)) * g a) * F := by
        simp_rw [neg_mul, Finset.sum_neg_distrib, neg_mul]

private noncomputable def divisorGeomSeries (R : Type*) [CommRing R] (a : ℕ) :
    (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun m ↦ if a ∣ m then (Polynomial.X : Polynomial R) ^ (m / a) else 0

private lemma one_sub_TXPow_mul_divisorGeomSeries {R : Type*} [CommRing R]
    {a : ℕ} (ha : a ≠ 0) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a) *
      divisorGeomSeries R a = 1 := by
  have hdiv : divisorGeomSeries R a =
      (((oneSubTXPowUnit R a ha)⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) :=
    PowerSeries.ext fun m ↦ by
      rw [divisorGeomSeries, PowerSeries.coeff_mk, val_inv_oneSubTXPowUnit,
        PowerSeries.coeff_expand]
      split_ifs <;> simp
  rw [hdiv, ← val_oneSubTXPowUnit a ha, Units.mul_inv]

private lemma TXPow_mul_divisorGeomSeries {R : Type*} [CommRing R] {a : ℕ} (ha : a ≠ 0) :
    (PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a) *
      divisorGeomSeries R a = divisorGeomSeries R a - 1 := by
  have h := one_sub_TXPow_mul_divisorGeomSeries (R := R) ha
  calc (PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a) * divisorGeomSeries R a
      = divisorGeomSeries R a -
          (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a) *
            divisorGeomSeries R a := by ring
    _ = divisorGeomSeries R a - 1 := by rw [h]

private lemma coeff_divisorGeomSeries_sub_one {R : Type*} [CommRing R] (a m : ℕ) :
    PowerSeries.coeff m (divisorGeomSeries R a - 1) =
      if m = 0 then 0 else if a ∣ m then (Polynomial.X : Polynomial R) ^ (m / a) else 0 := by
  rw [map_sub, divisorGeomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

private lemma coeff_mul_of_coeff_zero_eq_zero {S : Type*} [CommSemiring S] {H F : S⟦X⟧}
    (hH0 : PowerSeries.coeff 0 H = 0) (n : ℕ) :
    PowerSeries.coeff n (H * F) =
      ∑ i ∈ Finset.Icc 1 n, PowerSeries.coeff i H * PowerSeries.coeff (n - i) F := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hrange, Finset.sum_insert h0not, hH0, zero_mul, zero_add]

private lemma filter_cutoff_dvd_eq_divisorsIn (A : Set ℕ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (@Finset.filter ℕ (· ∈ A) (Classical.decPred (· ∈ A)) (Finset.Icc 1 n)).filter (· ∣ i) =
      divisorsIn A i := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_divisorsIn_of_pos hi1]
  refine ⟨fun ⟨⟨_, haA⟩, hd⟩ ↦ ⟨haA, hd⟩, fun ⟨haA, hd⟩ ↦ ?_⟩
  exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hi1, (Nat.le_of_dvd hi1 hd).trans hin⟩, haA⟩, hd⟩

/-- **First divisor-partition convolution identity (`eulerDeriv` form)**: over any commutative ring
`R`, $\sum_{i=1}^n p_{A,i}(t) f_{A,n-i}(t) = \delta(f_{A,n}(t))$. -/
theorem sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv (R : Type*) [CommRing R]
    (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partDivisorPoly R A i * partPoly R A (n - i) =
      eulerDeriv R (partPoly R A n) := by
  let S : Finset ℕ := @Finset.filter ℕ (· ∈ A) (Classical.decPred (· ∈ A)) (Finset.Icc 1 n)
  have hSpos : ∀ a ∈ S, 0 < a := fun a ha ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at ha
    exact ha.1.1
  have hScoe : (↑S : Set ℕ) = A ∩ Set.Icc 1 n := by
    ext a
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hA⟩ ↦ ⟨hA, h1, h2⟩, fun ⟨hA, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hA⟩⟩
  let Dt : (Polynomial R)⟦X⟧ →+ (Polynomial R)⟦X⟧ :=
    { toFun := fun P ↦ PowerSeries.mk fun m ↦ eulerDeriv R (PowerSeries.coeff m P)
      map_zero' := PowerSeries.ext fun m ↦ by simp [eulerDeriv_zero]
      map_add' := fun P Q ↦ PowerSeries.ext fun m ↦ by simp }
  have hDt1 : Dt 1 = 0 := PowerSeries.ext fun m ↦ by
    simp only [Dt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, map_zero,
      PowerSeries.coeff_one]
    split_ifs
    · exact eulerDeriv_one
    · exact eulerDeriv_zero
  have hDtmul : ∀ P Q : (Polynomial R)⟦X⟧, Dt (P * Q) = Dt P * Q + P * Dt Q := fun P Q ↦
    PowerSeries.ext fun m ↦ by
      simp only [Dt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mul, map_add, map_sum, eulerDeriv_mul, Finset.sum_add_distrib]
  let u : ℕ → (Polynomial R)⟦X⟧ := fun a ↦
    PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a
  let b : ℕ → (Polynomial R)⟦X⟧ := fun a ↦ 1 - u a
  have hF : partBivariateSeries R (↑S : Set ℕ) * ∏ a ∈ S, b a = 1 :=
    partBivariateSeries_mul_prod_eq_one hSpos
  have hbg : ∀ a ∈ S, b a * divisorGeomSeries R a = 1 := fun a ha ↦
    one_sub_TXPow_mul_divisorGeomSeries (hSpos a ha).ne'
  have hmain := deriv_eq_sum_neg_mul_of_mul_prod_eq_one Dt hDt1 hDtmul hF hbg
  have hDtu : ∀ a : ℕ, -Dt (b a) = u a := fun a ↦ by
    have hu : Dt (u a) = u a := PowerSeries.ext fun m ↦ by
      simp only [Dt, u, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs
      · exact eulerDeriv_X
      · exact eulerDeriv_zero
    rw [show b a = 1 - u a from rfl, map_sub, hDt1, zero_sub, neg_neg, hu]
  have hterm : (∑ a ∈ S, (-Dt (b a)) * divisorGeomSeries R a) =
      ∑ a ∈ S, (divisorGeomSeries R a - 1) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hDtu a]
    exact TXPow_mul_divisorGeomSeries (hSpos a ha).ne'
  rw [hterm] at hmain
  have hH0 : PowerSeries.coeff 0 (∑ a ∈ S, (divisorGeomSeries R a - 1)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [coeff_divisorGeomSeries_sub_one, ite_eq_left rfl]
  have hcoeff := congrArg (PowerSeries.coeff n) hmain
  rw [coeff_mul_of_coeff_zero_eq_zero hH0 n] at hcoeff
  have hlhs : PowerSeries.coeff n (Dt (partBivariateSeries R (↑S : Set ℕ))) =
      eulerDeriv R (partPoly R A n) := by
    simp only [Dt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
      coeff_partBivariateSeries, hScoe, partPoly_inter_Icc le_rfl]
  rw [hlhs] at hcoeff
  symm
  refine hcoeff.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  have hi0 : i ≠ 0 := by omega
  have hci : PowerSeries.coeff i (∑ a ∈ S, (divisorGeomSeries R a - 1)) =
      partDivisorPoly R A i := by
    rw [map_sum]
    have hsum : (∑ a ∈ S, PowerSeries.coeff i (divisorGeomSeries R a - 1)) =
        ∑ a ∈ S, if a ∣ i then (Polynomial.X : Polynomial R) ^ (i / a) else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [coeff_divisorGeomSeries_sub_one, ite_eq_right hi0]
    rw [hsum, ← Finset.sum_filter, filter_cutoff_dvd_eq_divisorsIn A hi.1 hi.2,
      ← partDivisorPoly_def]
  have hcf : PowerSeries.coeff (n - i) (partBivariateSeries R (↑S : Set ℕ)) =
      partPoly R A (n - i) := by
    rw [coeff_partBivariateSeries, hScoe, partPoly_inter_Icc (Nat.sub_le n i)]
  rw [hci, hcf]

/-- **First divisor-partition convolution identity (`derivative` form)**: over any commutative ring
`R`, $\sum_{i=1}^n p_{A,i}(t) f_{A,n-i}(t) = t f'_{A,n}(t)$. -/
theorem sum_partDivisorPoly_mul_partPoly (R : Type*) [CommRing R] (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partDivisorPoly R A i * partPoly R A (n - i) =
      Polynomial.X * (partPoly R A n).derivative := by
  rw [sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv, eulerDeriv_apply]

/-- Real polynomial specialization of the first divisor-partition convolution identity
(`derivative` form): $\sum_{i=1}^n p_{A,i}(t) f_{A,n-i}(t) = t f'_{A,n}(t)$ in $\mathbb{R}[t]$. -/
theorem sum_partDivisorPoly_mul_partPoly_real (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partDivisorPoly ℝ A i * partPoly ℝ A (n - i) =
      Polynomial.X * (partPoly ℝ A n).derivative :=
  sum_partDivisorPoly_mul_partPoly ℝ A n

/-- Real polynomial specialization of the first divisor-partition convolution identity
(`eulerDeriv` form): $\sum_{i=1}^n p_{A,i}(t) f_{A,n-i}(t) = \delta(f_{A,n}(t))$ in
$\mathbb{R}[t]$. -/
theorem sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv_real (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partDivisorPoly ℝ A i * partPoly ℝ A (n - i) =
      eulerDeriv ℝ (partPoly ℝ A n) :=
  sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv ℝ A n

/-- **Second divisor-partition convolution identity**: over any commutative ring `R`,
$\sum_{i=1}^n q_{A,i}(t) f_{A,n-i}(t) = n f_{A,n}(t)$. -/
theorem sum_partWeightedDivisorPoly_mul_partPoly (R : Type*) [CommRing R] (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partWeightedDivisorPoly R A i * partPoly R A (n - i) =
      (n : Polynomial R) * partPoly R A n := by
  let S : Finset ℕ := @Finset.filter ℕ (· ∈ A) (Classical.decPred (· ∈ A)) (Finset.Icc 1 n)
  have hSpos : ∀ a ∈ S, 0 < a := fun a ha ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at ha
    exact ha.1.1
  have hScoe : (↑S : Set ℕ) = A ∩ Set.Icc 1 n := by
    ext a
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hA⟩ ↦ ⟨hA, h1, h2⟩, fun ⟨hA, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hA⟩⟩
  let Dx : (Polynomial R)⟦X⟧ →+ (Polynomial R)⟦X⟧ :=
    { toFun := fun P ↦ PowerSeries.mk fun m ↦ (m : Polynomial R) * PowerSeries.coeff m P
      map_zero' := PowerSeries.ext fun m ↦ by simp
      map_add' := fun P Q ↦ PowerSeries.ext fun m ↦ by simp [mul_add] }
  have hDx1 : Dx 1 = 0 := PowerSeries.ext fun m ↦ by
    simp only [Dx, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, map_zero,
      PowerSeries.coeff_one]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hm]
  have hDxmul : ∀ P Q : (Polynomial R)⟦X⟧, Dx (P * Q) = Dx P * Q + P * Dx Q := fun P Q ↦
    PowerSeries.ext fun m ↦ by
      simp only [Dx, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      rw [← huv, Nat.cast_add]
      ring
  let u : ℕ → (Polynomial R)⟦X⟧ := fun a ↦
    PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a
  let b : ℕ → (Polynomial R)⟦X⟧ := fun a ↦ 1 - u a
  have hF : partBivariateSeries R (↑S : Set ℕ) * ∏ a ∈ S, b a = 1 :=
    partBivariateSeries_mul_prod_eq_one hSpos
  have hbg : ∀ a ∈ S, b a * divisorGeomSeries R a = 1 := fun a ha ↦
    one_sub_TXPow_mul_divisorGeomSeries (hSpos a ha).ne'
  have hmain := deriv_eq_sum_neg_mul_of_mul_prod_eq_one Dx hDx1 hDxmul hF hbg
  have hDxu : ∀ a : ℕ, -Dx (b a) = PowerSeries.C (Polynomial.C (a : R)) * u a := fun a ↦ by
    have hu : Dx (u a) = PowerSeries.C (Polynomial.C (a : R)) * u a := PowerSeries.ext fun m ↦ by
      simp only [Dx, u, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs with hma
      · subst hma
        rw [Polynomial.C_eq_natCast]
      · rfl
    rw [show b a = 1 - u a from rfl, map_sub, hDx1, zero_sub, neg_neg, hu]
  have hterm : (∑ a ∈ S, (-Dx (b a)) * divisorGeomSeries R a) =
      ∑ a ∈ S, PowerSeries.C (Polynomial.C (a : R)) * (divisorGeomSeries R a - 1) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hDxu a, mul_assoc, TXPow_mul_divisorGeomSeries (hSpos a ha).ne']
  rw [hterm] at hmain
  have hH0 : PowerSeries.coeff 0
      (∑ a ∈ S, PowerSeries.C (Polynomial.C (a : R)) * (divisorGeomSeries R a - 1)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_divisorGeomSeries_sub_one, ite_eq_left rfl, mul_zero]
  have hcoeff := congrArg (PowerSeries.coeff n) hmain
  rw [coeff_mul_of_coeff_zero_eq_zero hH0 n] at hcoeff
  have hlhs : PowerSeries.coeff n (Dx (partBivariateSeries R (↑S : Set ℕ))) =
      (n : Polynomial R) * partPoly R A n := by
    simp only [Dx, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
      coeff_partBivariateSeries, hScoe, partPoly_inter_Icc le_rfl]
  rw [hlhs] at hcoeff
  symm
  refine hcoeff.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  have hi0 : i ≠ 0 := by omega
  have hci : PowerSeries.coeff i
      (∑ a ∈ S, PowerSeries.C (Polynomial.C (a : R)) * (divisorGeomSeries R a - 1)) =
      partWeightedDivisorPoly R A i := by
    rw [map_sum]
    have hsum : (∑ a ∈ S,
          PowerSeries.coeff i
            (PowerSeries.C (Polynomial.C (a : R)) * (divisorGeomSeries R a - 1))) =
        ∑ a ∈ S,
          if a ∣ i then Polynomial.C (a : R) * (Polynomial.X : Polynomial R) ^ (i / a) else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [PowerSeries.coeff_C_mul, coeff_divisorGeomSeries_sub_one, ite_eq_right hi0, mul_ite,
          mul_zero]
    rw [hsum, ← Finset.sum_filter, filter_cutoff_dvd_eq_divisorsIn A hi.1 hi.2,
      ← partWeightedDivisorPoly_def]
  have hcf : PowerSeries.coeff (n - i) (partBivariateSeries R (↑S : Set ℕ)) =
      partPoly R A (n - i) := by
    rw [coeff_partBivariateSeries, hScoe, partPoly_inter_Icc (Nat.sub_le n i)]
  rw [hci, hcf]

/-- `ℕ`-scalar (`•`) form of the second divisor-partition convolution identity:
$\sum_{i=1}^n q_{A,i}(t) f_{A,n-i}(t) = n \cdot f_{A,n}(t)$. -/
theorem sum_partWeightedDivisorPoly_mul_partPoly_eq_nsmul (R : Type*) [CommRing R]
    (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partWeightedDivisorPoly R A i * partPoly R A (n - i) =
      n • partPoly R A n := by
  rw [sum_partWeightedDivisorPoly_mul_partPoly, nsmul_eq_mul]

/-- Real polynomial specialization of the second divisor-partition convolution identity:
$\sum_{i=1}^n q_{A,i}(t) f_{A,n-i}(t) = n f_{A,n}(t)$ in $\mathbb{R}[t]$. -/
theorem sum_partWeightedDivisorPoly_mul_partPoly_real (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, partWeightedDivisorPoly ℝ A i * partPoly ℝ A (n - i) =
      (n : Polynomial ℝ) * partPoly ℝ A n :=
  sum_partWeightedDivisorPoly_mul_partPoly ℝ A n

/-- **Euler-derivative relation between $q_{A,n}(t)$ and $p_{A,n}(t)$**: over any commutative
semiring `R`, $\delta(q_{A,n}(t)) = n p_{A,n}(t)$. -/
theorem eulerDeriv_partWeightedDivisorPoly (R : Type*) [CommSemiring R] (A : Set ℕ) (n : ℕ) :
    eulerDeriv R (partWeightedDivisorPoly R A n) =
      (n : Polynomial R) * partDivisorPoly R A n := by
  rw [partWeightedDivisorPoly_def, partDivisorPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [mem_divisorsIn] at ha
  have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha.1
  calc eulerDeriv R (Polynomial.C (a : R) * Polynomial.X ^ (n / a))
      = (eulerDeriv R)^[1] (Polynomial.C (a : R) * Polynomial.X ^ (n / a)) := rfl
    _ = Polynomial.C (a : R) * (eulerDeriv R)^[1] (Polynomial.X ^ (n / a)) :=
        iterate_eulerDeriv_C_mul 1 (a : R) _
    _ = Polynomial.C (a : R) * (Polynomial.C (((n / a : ℕ) : R) ^ 1) * Polynomial.X ^ (n / a)) := by
        rw [iterate_eulerDeriv_X_pow]
    _ = Polynomial.C (((a * (n / a) : ℕ) : R)) * Polynomial.X ^ (n / a) := by
        rw [pow_one, ← mul_assoc, ← Polynomial.C_mul, Nat.cast_mul]
    _ = (n : Polynomial R) * Polynomial.X ^ (n / a) := by
        rw [hmul, Polynomial.C_eq_natCast]

/-- **Differential relation between $q_{A,n}(t)$ and $p_{A,n}(t)$**: over any commutative semiring
`R`, $t q'_{A,n}(t) = n p_{A,n}(t)$. -/
theorem X_mul_derivative_partWeightedDivisorPoly (R : Type*) [CommSemiring R]
    (A : Set ℕ) (n : ℕ) :
    Polynomial.X * (partWeightedDivisorPoly R A n).derivative =
      (n : Polynomial R) * partDivisorPoly R A n := by
  rw [← eulerDeriv_apply, eulerDeriv_partWeightedDivisorPoly]

/-- Real polynomial specialization of $t q'_{A,n}(t) = n p_{A,n}(t)$ in $\mathbb{R}[t]$. -/
theorem X_mul_derivative_partWeightedDivisorPoly_real (A : Set ℕ) (n : ℕ) :
    Polynomial.X * (partWeightedDivisorPoly ℝ A n).derivative =
      (n : Polynomial ℝ) * partDivisorPoly ℝ A n :=
  X_mul_derivative_partWeightedDivisorPoly ℝ A n

/-- Real polynomial specialization of $\delta(q_{A,n}(t)) = n p_{A,n}(t)$ in $\mathbb{R}[t]$. -/
theorem eulerDeriv_partWeightedDivisorPoly_real (A : Set ℕ) (n : ℕ) :
    eulerDeriv ℝ (partWeightedDivisorPoly ℝ A n) =
      (n : Polynomial ℝ) * partDivisorPoly ℝ A n :=
  eulerDeriv_partWeightedDivisorPoly ℝ A n

/-! ### 4. Evaluations at $t = 1$: restricted divisor count $\tau_A(n)$ and sum $\sigma_A(n)$ -/

/-- Evaluating $p_{A,n}(t)$ at $t = 1$ recovers the number $\tau_A(n) = \# A(n)$ of $A$-divisors of
$n$. -/
@[simp]
theorem eval_one_partDivisorPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (partDivisorPoly R A n).eval 1 = (#(divisorsIn A n) : R) := by
  rw [partDivisorPoly_def, Polynomial.eval_finsetSum,
    Finset.sum_congr rfl (g := fun _ ↦ (1 : R)) (fun _ _ ↦ by rw [Polynomial.eval_X_pow, one_pow]),
    Finset.sum_const, nsmul_one]

/-- Evaluating $q_{A,n}(t)$ at $t = 1$ recovers the sum $\sigma_A(n) = \sum_{d \in A(n)} d$ of
$A$-divisors of $n$. -/
@[simp]
theorem eval_one_partWeightedDivisorPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (partWeightedDivisorPoly R A n).eval 1 = ((∑ d ∈ divisorsIn A n, d : ℕ) : R) := by
  rw [partWeightedDivisorPoly_def, Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

/-- Bridge between the $A$-divisor sum $\sigma_A(n) = \sum_{d \in A(n)} d$ and
`Combinatorics.weightedDivisorSum` with the indicator weight `A.indicator (fun _ ↦ 1)`. -/
theorem sum_divisorsIn_eq_weightedDivisorSum (A : Set ℕ) (n : ℕ) :
    (∑ d ∈ divisorsIn A n, d) = Combinatorics.weightedDivisorSum (A.indicator fun _ ↦ 1) n := by
  rw [divisorsIn_def, Finset.sum_filter, Combinatorics.weightedDivisorSum_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : d ∈ A
  · rw [ite_eq_left hd, Set.indicator_of_mem hd, mul_one]
  · rw [ite_eq_right hd, Set.indicator_of_notMem hd, mul_zero]

/-! ### 5. Iterated Euler derivatives of $p_{A,n}(t)$ and double recurrence for $S_{A,k}(n)$ -/

/-- **Iterated Euler derivative of $p_{A,n}(t)$**: over any commutative semiring `R`,
$\delta^{(k)}(p_{A,n}(t)) = \sum_{a \in A(n)} (n / a)^k t^{n / a}$. -/
theorem iterate_eulerDeriv_partDivisorPoly (R : Type*) [CommSemiring R]
    (A : Set ℕ) (k n : ℕ) :
    (eulerDeriv R)^[k] (partDivisorPoly R A n) =
      ∑ a ∈ divisorsIn A n, Polynomial.C (((n / a : ℕ) : R) ^ k) * Polynomial.X ^ (n / a) := by
  rw [partDivisorPoly_def, iterate_eulerDeriv_sum]
  simp_rw [iterate_eulerDeriv_X_pow]

/-- Real polynomial specialization of
$\delta^{(k)}(p_{A,n}(t)) = \sum_{a \in A(n)} (n / a)^k t^{n / a}$ in $\mathbb{R}[t]$. -/
theorem iterate_eulerDeriv_partDivisorPoly_real (A : Set ℕ) (k n : ℕ) :
    (eulerDeriv ℝ)^[k] (partDivisorPoly ℝ A n) =
      ∑ a ∈ divisorsIn A n, Polynomial.C (((n / a : ℕ) : ℝ) ^ k) * Polynomial.X ^ (n / a) :=
  iterate_eulerDeriv_partDivisorPoly ℝ A k n

/-- Point evaluation of $\delta^{(k)}(p_{A,n}(t))$ at any $x \in R$ over a commutative semiring
`R`. -/
theorem eval_iterate_eulerDeriv_partDivisorPoly (R : Type*) [CommSemiring R]
    (A : Set ℕ) (k n : ℕ) (x : R) :
    ((eulerDeriv R)^[k] (partDivisorPoly R A n)).eval x =
      ∑ a ∈ divisorsIn A n, ((n / a : ℕ) : R) ^ k * x ^ (n / a) := by
  rw [iterate_eulerDeriv_partDivisorPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-- Evaluation of $\delta^{(k)}(p_{A,n}(t))$ at $t = -1$ over $\mathbb{Z}$:
$\delta^{(k)}(p_{A,n}(t))\big|_{t=-1} = \sum_{a \in A(n)} (n / a)^k (-1)^{n / a}$. -/
theorem eval_neg_one_iterate_eulerDeriv_partDivisorPoly (A : Set ℕ) (k n : ℕ) :
    ((eulerDeriv ℤ)^[k] (partDivisorPoly ℤ A n)).eval (-1) =
      ∑ a ∈ divisorsIn A n, ((n / a : ℕ) : ℤ) ^ k * (-1 : ℤ) ^ (n / a) :=
  eval_iterate_eulerDeriv_partDivisorPoly ℤ A k n (-1)

/-- Evaluation of $\delta^{(k)}(p_{A,n}(t))$ at $t = -1$ over $\mathbb{R}$:
$\delta^{(k)}(p_{A,n}(t))\big|_{t=-1} = \sum_{a \in A(n)} (n / a)^k (-1)^{n / a}$. -/
theorem eval_neg_one_iterate_eulerDeriv_partDivisorPoly_real (A : Set ℕ) (k n : ℕ) :
    ((eulerDeriv ℝ)^[k] (partDivisorPoly ℝ A n)).eval (-1) =
      ∑ a ∈ divisorsIn A n, ((n / a : ℕ) : ℝ) ^ k * (-1 : ℝ) ^ (n / a) :=
  eval_iterate_eulerDeriv_partDivisorPoly ℝ A k n (-1)

/-- **Double recurrence relation for $S_{A,k+1}(n)$** over $\mathbb{Z}$:
$S_{A,k+1}(n) = \sum_{i=1}^n \sum_{j=0}^k \binom{k}{j}
\delta^{(j)}(p_{A,i}(t))\big|_{t=-1} S_{A,k-j}(n-i)$. -/
theorem partSignedMoment_succ (A : Set ℕ) (k n : ℕ) :
    partSignedMoment A (k + 1) n =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℤ) *
          (((eulerDeriv ℤ)^[j] (partDivisorPoly ℤ A i)).eval (-1)) *
          partSignedMoment A (k - j) (n - i) := by
  rw [partSignedMoment_eq_eval_iterate_eulerDeriv, Function.iterate_succ_apply,
    ← sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv ℤ A n, iterate_eulerDeriv_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_eulerDeriv_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    ← partSignedMoment_eq_eval_iterate_eulerDeriv, mul_assoc]

/-- Real-valued double recurrence relation for $(S_{A,k+1}(n) : \mathbb{R})$:
$(S_{A,k+1}(n) : \mathbb{R}) = \sum_{i=1}^n \sum_{j=0}^k \binom{k}{j}
\delta^{(j)}(p_{A,i}(t))\big|_{t=-1} S_{A,k-j}(n-i)$. -/
theorem cast_partSignedMoment_succ (A : Set ℕ) (k n : ℕ) :
    (partSignedMoment A (k + 1) n : ℝ) =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) *
          (((eulerDeriv ℝ)^[j] (partDivisorPoly ℝ A i)).eval (-1)) *
          (partSignedMoment A (k - j) (n - i) : ℝ) := by
  rw [cast_partSignedMoment_eq_eval_iterate_eulerDeriv, Function.iterate_succ_apply,
    ← sum_partDivisorPoly_mul_partPoly_eq_eulerDeriv ℝ A n, iterate_eulerDeriv_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_eulerDeriv_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    ← cast_partSignedMoment_eq_eval_iterate_eulerDeriv, mul_assoc]

end Papers.arxiv_2202_05221
