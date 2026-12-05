module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Jianu, Leonard Daus, Vlad-Florin
   Dragoi, Valeriu Beiu, "Consecutive k-out-of-n:F Systems Have Unbounded Roots",
   arXiv:2208.14173 (v1), https://arxiv.org/abs/2208.14173. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Leonardo
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Papers.arxiv_2208_14173.SystemModel

/-!
# Consecutive-$2$-out-of-$n$:$F$ Systems: Binomial, Binet, and Fibonacci Identities

This module formalizes the first half of Section 3 of Marilena Jianu, Leonard Dăuș, Vlad-Florin
Drăgoi, and Valeriu Beiu, *Consecutive $k$-out-of-$n$:$F$ Systems Have Unbounded Roots*
(`arXiv:2208.14173v1`), covering the second-order recurrences, explicit binomial expansions, Binet
representations, value at the repeated-root point $z = -1/4$, and Jacobsthal and Fibonacci
polynomial identities for linear consecutive-$2$-out-of-$n$:$F$ systems.

## Main declarations

* `Papers.«arxiv-2208.14173».auxPoly_two_zero`, `auxPoly_two_one`, `auxPoly_two_add_two`,
  `coeff_auxPoly_two`, `auxPoly_two_eq_sum_choose`, `relPoly_two_eq_sum_choose`,
  `natDegree_auxPoly_two`: second-order recurrence and binomial sum expansions for $P_n(z)$ and
  $\mathrm{Rel}(2, n; p)$ when $k = 2$.
* `Papers.«arxiv-2208.14173».counterexample_eq3_unshifted`, `auxPoly_two_unshifted_sum_eq`:
  counterexample and identity showing that the unshifted binomial sum
  $\sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n-j}{j} z^j$ equals $P_{n-1}(z)$ for $n \ge 1$.
* `Papers.«arxiv-2208.14173».auxPoly_two_binet_coeff_init`, `auxPoly_two_eval_eq_binet_coeffs`,
  `auxPoly_two_eval_eq_binet`, `auxPoly_two_eval_neg_quarter`, `relPoly_two_eval_eq_binet`:
  Binet-type closed forms for $P_n(z)$ and $\mathrm{Rel}(2, n; p)$, and the value
  $P_n(-1/4) = (n + 2)/2^{n+1}$.
* `Papers.«arxiv-2208.14173».jacobsthalPoly`, `jacobsthalPoly_add_two`,
  `counterexample_eq23_exponent_n`, `fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval`,
  `fibonacciPolyRoot`, `fibonacciPolyRoot_def`, `isRoot_fibonacciPoly_fibonacciPolyRoot`:
  Jacobsthal polynomials $J_n(z)$, reciprocal relation $F_n(z) = z^{n-1} J_n(1/z^2)$ with
  Fibonacci polynomials, and roots of $F_n(z)$.

## Source correspondence

* Section 3, equations `(12)`–`(16)` (`\label{eq1}`–`\label{eq5}`): `auxPoly_two_zero`,
  `auxPoly_two_one`, `auxPoly_two_add_two`, `coeff_auxPoly_two`, `auxPoly_two_eq_sum_choose`,
  `relPoly_two_eq_sum_choose`, `natDegree_auxPoly_two`, `counterexample_eq3_unshifted`.
* Section 3, equations `(17)`–`(21)` (`\label{eq10}`, `\label{eq11}`, `\label{eq110}`,
  `\label{eq12}`, `\label{eq012}`): `charPolyAux_two`, `isRoot_charPolyAux_two_of_sq_eq`,
  `auxPoly_two_binet_coeff_init`, `auxPoly_two_eval_eq_binet_coeffs`,
  `auxPoly_two_eval_eq_binet`, `auxPoly_two_eval_neg_quarter`, `relPoly_two_eval_eq_binet`.
* Section 3, equations `(26)`–`(28)` & Table 1 (`\label{eq20}`, `\label{eq23}`, `\label{eq24}`,
  `\label{Table1}`): `jacobsthalPoly`, `jacobsthalPoly_add_two`, `jacobsthalPoly_one`–`seven`,
  `fibonacciPoly_five`–`seven`, `counterexample_eq23_exponent_n`,
  `fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval`, `fibonacciPolyRoot`,
  `fibonacciPolyRoot_def`, `isRoot_fibonacciPoly_fibonacciPolyRoot`.

## Formalization notes

* Equation `(14)` (`\label{eq3}`, line 258) prints $\binom{n-j}{j}$ in place of $\binom{n-j+1}{j}$
  from equation `(12)` (`\label{eq1}`, line 249); for $n \ge 1$ the unshifted sum equals
  $P_{n-1}(z)$ rather than $P_n(z)$ (`counterexample_eq3_unshifted`,
  `auxPoly_two_unshifted_sum_eq`), while the shifted sum with $\binom{n-j+1}{j}$ equals $P_n(z)$
  for all $n \ge 0$ (`auxPoly_two_eq_sum_choose`).
* Equation `(27)` (`\label{eq23}`, line 337) prints $F_n(z) = z^n J_n(1/z^2)$ in place of
  $F_n(z) = z^{n-1} J_n(1/z^2)$ (or $z F_n(z) = z^n J_n(1/z^2)$), since $\deg F_n = n - 1$ for
  $n \ge 1$ (`counterexample_eq23_exponent_n`, `fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval`).
-/

public section

namespace Papers.arxiv_2208_14173

open Polynomial

/-! ## 1. Second-Order Recurrences and Binomial Expansions for $k = 2$ -/

/-- Initial condition $P_0(z) = 1$ for $k = 2$. -/
theorem auxPoly_two_zero (R : Type*) [CommRing R] : auxPoly R 2 0 = 1 :=
  auxPoly_zero R 2

/-- Initial condition $P_1(z) = 1 + z$ for $k = 2$. -/
theorem auxPoly_two_one (R : Type*) [CommRing R] :
    auxPoly R 2 1 = 1 + Polynomial.X := by
  rw [auxPoly_of_lt R (by omega : 1 < 2), pow_one]

/-- Second-order recurrence relation $P_{n+2}(z) = P_{n+1}(z) + z P_n(z)$ for $k = 2$. -/
theorem auxPoly_two_add_two (R : Type*) [CommRing R] (n : ℕ) :
    auxPoly R 2 (n + 2) = auxPoly R 2 (n + 1) + Polynomial.X * auxPoly R 2 n := by
  rw [auxPoly_of_le R (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : n + 2 - 1 - 0 = n + 1 := by omega
  have h1 : n + 2 - 1 - 1 = n := by omega
  rw [h0, h1, pow_zero, one_mul, pow_one]

/-- Initial condition $\mathrm{Rel}(2, 0; p) = 1$. -/
theorem relPoly_two_zero (R : Type*) [CommRing R] : relPoly R 2 0 = 1 :=
  relPoly_zero R 2

/-- Initial condition $\mathrm{Rel}(2, 1; p) = 1$. -/
theorem relPoly_two_one (R : Type*) [CommRing R] : relPoly R 2 1 = 1 :=
  relPoly_of_lt R (by omega : 1 < 2)

/-- Second-order recurrence relation
$\mathrm{Rel}(2, n + 2; p) = p\,\mathrm{Rel}(2, n + 1; p) + p(1 - p)\,\mathrm{Rel}(2, n; p)$. -/
theorem relPoly_two_add_two (R : Type*) [CommRing R] (n : ℕ) :
    relPoly R 2 (n + 2) = Polynomial.X * relPoly R 2 (n + 1) +
      Polynomial.X * (1 - Polynomial.X) * relPoly R 2 n := by
  rw [relPoly_of_le R (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : n + 2 - 1 - 0 = n + 1 := by omega
  have h1 : n + 2 - 1 - 1 = n := by omega
  rw [h0, h1, pow_zero, mul_one, pow_one]

/-- Explicit coefficient formula for $P_n(z)$ when $k = 2$: for all $n, j \in \mathbb{N}$,
$[z^j] P_n(z) = \binom{n + 1 - j}{j}$. -/
theorem coeff_auxPoly_two (R : Type*) [CommRing R] (n j : ℕ) :
    (auxPoly R 2 n).coeff j = ((n + 1 - j).choose j : R) := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [auxPoly_two_zero]
    rcases j with _ | j
    · simp
    · rw [show 0 + 1 - (j + 1) = 0 by omega, Polynomial.coeff_one]; simp
  | one =>
    rw [auxPoly_two_one, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    rcases j with _ | _ | j
    · simp
    · simp
    · rw [show 1 + 1 - (j + 2) = 0 by omega]; simp
  | more n ih0 ih1 =>
    rw [auxPoly_two_add_two, Polynomial.coeff_add]
    rcases j with _ | j
    · simp [ih0 0]
    · rw [Polynomial.coeff_X_mul, ih1 (j + 1), ih0 j]
      by_cases hj : j ≤ n + 1
      · rw [show n + 1 + 1 - (j + 1) = n + 1 - j by omega,
          show n + 2 + 1 - (j + 1) = (n + 1 - j) + 1 by omega,
          ← Nat.cast_add, add_comm, Nat.choose_succ_succ]
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        rw [show n + 1 + 1 - (m + 1 + 1) = 0 by omega, show n + 1 - (m + 1) = 0 by omega,
          show n + 2 + 1 - (m + 1 + 1) = 0 by omega,
          Nat.choose_zero_succ, Nat.choose_zero_succ, Nat.cast_zero, add_zero]

/-- For $j \le n$, the coefficient $[z^j] P_n(z)$ is $\binom{n - j + 1}{j}$. -/
theorem coeff_auxPoly_two_of_le (R : Type*) [CommRing R] {n j : ℕ} (hj : j ≤ n) :
    (auxPoly R 2 n).coeff j = ((n - j + 1).choose j : R) := by
  rw [coeff_auxPoly_two]; congr 2; omega

/-- Every coefficient $[z^j] P_n(z)$ vanishes for $j > (n + 1) / 2$. -/
theorem coeff_auxPoly_two_eq_zero_of_lt (R : Type*) [CommRing R] {n j : ℕ}
    (hj : (n + 1) / 2 < j) : (auxPoly R 2 n).coeff j = 0 := by
  rw [coeff_auxPoly_two, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Explicit binomial sum expansion of $P_n(z)$ for $k = 2$:
$P_n(z) = \sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j + 1}{j} z^j$. -/
theorem auxPoly_two_eq_sum_choose (R : Type*) [CommRing R] (n : ℕ) :
    auxPoly R 2 n = ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
      Polynomial.C ((n - j + 1).choose j : R) * Polynomial.X ^ j := by
  ext j
  rw [coeff_auxPoly_two, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ (n + 1) / 2
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; congr 2; omega
    · intro i _ hij; split_ifs <;> first | exact False.elim (hij.symm ‹_›) | rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Finset.sum_eq_zero]
    intro i hi; rw [Finset.mem_range] at hi; split_ifs <;> first | omega | rfl

/-- For $n \ge 1$, the unshifted binomial sum
$\sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j}{j} z^j$ equals $P_{n-1}(z)$. -/
theorem auxPoly_two_unshifted_sum_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
      Polynomial.C ((n - j).choose j : R) * Polynomial.X ^ j) = auxPoly R 2 (n - 1) := by
  ext j
  rw [coeff_auxPoly_two, Polynomial.finsetSum_coeff, show n - 1 + 1 - j = n - j by omega]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ (n + 1) / 2
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; split_ifs <;> first | exact False.elim (hij.symm ‹_›) | rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Finset.sum_eq_zero]
    intro i hi; rw [Finset.mem_range] at hi; split_ifs <;> first | omega | rfl

/-- Counterexample showing that the unshifted binomial sum with $\binom{n-j}{j}$ fails to equal
$P_n(z)$: at $n = 1$, $\sum_{j=0}^{\lfloor (1+1)/2 \rfloor} \binom{1-j}{j} z^j = 1 \ne 1 + z =
P_1(z)$. -/
theorem counterexample_eq3_unshifted :
    (∑ j ∈ Finset.range ((1 + 1) / 2 + 1),
      Polynomial.C ((1 - j).choose j : ℤ) * Polynomial.X ^ j) = 1 ∧
    (∑ j ∈ Finset.range ((1 + 1) / 2 + 1),
      Polynomial.C ((1 - j).choose j : ℤ) * Polynomial.X ^ j) ≠ auxPoly ℤ 2 1 := by
  have hsum : (∑ j ∈ Finset.range ((1 + 1) / 2 + 1),
      Polynomial.C ((1 - j).choose j : ℤ) * Polynomial.X ^ j) = 1 := by
    rw [auxPoly_two_unshifted_sum_eq ℤ (by omega : 1 ≤ 1), Nat.sub_self, auxPoly_two_zero]
  refine ⟨hsum, ?_⟩
  rw [hsum, auxPoly_two_one]
  intro h; have h1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h; simp at h1

/-- Degree upper bound $\deg P_n(z) \le \lfloor (n + 1)/2 \rfloor$ over any commutative ring. -/
theorem natDegree_auxPoly_two_le (R : Type*) [CommRing R] (n : ℕ) :
    (auxPoly R 2 n).natDegree ≤ (n + 1) / 2 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_auxPoly_two_eq_zero_of_lt R hj

/-- Over any characteristic-zero commutative ring $R$, the degree of $P_n(z)$ for $k = 2$ is
$\lfloor (n + 1)/2 \rfloor$. -/
@[simp] theorem natDegree_auxPoly_two (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (auxPoly R 2 n).natDegree = (n + 1) / 2 := by
  refine le_antisymm (natDegree_auxPoly_two_le R n) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_auxPoly_two]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))

private noncomputable def relBinomTerm (R : Type*) [CommRing R] (n j : ℕ) : R[X] :=
  Polynomial.C ((n + 1 - j).choose j : R) * Polynomial.X ^ (n - j) * (1 - Polynomial.X) ^ j

private theorem relBinomTerm_eq_zero_of_lt (R : Type*) [CommRing R] {n j : ℕ}
    (hj : (n + 1) / 2 < j) : relBinomTerm R n j = 0 := by
  unfold relBinomTerm
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Polynomial.C_0, zero_mul, zero_mul]

private theorem sum_relBinomTerm_range_eq (R : Type*) [CommRing R] (n m : ℕ)
    (hm : (n + 1) / 2 + 1 ≤ m) :
    ∑ j ∈ Finset.range m, relBinomTerm R n j =
      ∑ j ∈ Finset.range ((n + 1) / 2 + 1), relBinomTerm R n j :=
  (Finset.sum_subset (Finset.range_mono hm) fun _ _ hnot ↦
    relBinomTerm_eq_zero_of_lt R (by rw [Finset.mem_range] at hnot; omega)).symm

/-- Explicit binomial expansion of the reliability polynomial $\mathrm{Rel}(2, n; p)$:
$\mathrm{Rel}(2, n; p) = \sum_{j=0}^{\lfloor (n+1)/2 \rfloor} \binom{n - j + 1}{j} p^{n-j}
(1 - p)^j$. -/
theorem relPoly_two_eq_sum_choose (R : Type*) [CommRing R] (n : ℕ) :
    relPoly R 2 n = ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
      Polynomial.C ((n - j + 1).choose j : R) * Polynomial.X ^ (n - j) *
        (1 - Polynomial.X) ^ j := by
  suffices hrel : relPoly R 2 n = ∑ j ∈ Finset.range ((n + 1) / 2 + 1), relBinomTerm R n j by
    rw [hrel]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    unfold relBinomTerm; rw [show n - j + 1 = n + 1 - j by omega]
  induction n using Nat.twoStepInduction with
  | zero => simp [relBinomTerm]
  | one => rw [relPoly_two_one, Finset.sum_range_succ, Finset.sum_range_one]; simp [relBinomTerm]
  | more n ih0 ih1 =>
    rw [relPoly_two_add_two, ih1, ih0,
      ← sum_relBinomTerm_range_eq R (n + 2) (n + 2) (by omega),
      ← sum_relBinomTerm_range_eq R (n + 1) (n + 2) (by omega),
      ← sum_relBinomTerm_range_eq R n (n + 1) (by omega),
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      mul_add, Finset.mul_sum, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; unfold relBinomTerm
      have h1 : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
      have h2 : n + 2 + 1 - (j + 1) = (n + 1 - j) + 1 := by omega
      have h4 : n + 1 - (j + 1) = n - j := by omega
      have h5 : (n - j) + 1 = n + 1 - j := by omega
      rw [h2, h1, h4, Nat.choose_succ_succ, Nat.cast_add, Polynomial.C_add]
      calc
        Polynomial.X * (Polynomial.C ((n + 1 - j).choose (j + 1) : R) *
            Polynomial.X ^ (n - j) * (1 - Polynomial.X) ^ (j + 1)) +
          Polynomial.X * (1 - Polynomial.X) * (Polynomial.C ((n + 1 - j).choose j : R) *
            Polynomial.X ^ (n - j) * (1 - Polynomial.X) ^ j)
          = (Polynomial.C ((n + 1 - j).choose j : R) +
              Polynomial.C ((n + 1 - j).choose (j + 1) : R)) *
              (Polynomial.X ^ (n - j) * Polynomial.X) * (1 - Polynomial.X) ^ (j + 1) := by
            rw [pow_succ (1 - Polynomial.X) j]; ring
        _ = (Polynomial.C ((n + 1 - j).choose j : R) +
              Polynomial.C ((n + 1 - j).choose (j + 1) : R)) *
              Polynomial.X ^ (n + 1 - j) * (1 - Polynomial.X) ^ (j + 1) := by
            rw [← pow_succ, h5]
    · simp [relBinomTerm, pow_succ']

/-! ## 2. Characteristic Equation, Binet Formulas, and Value at $z = -1/4$ -/

/-- For $k = 2$, the characteristic polynomial `charPolyAux 2 z` is $\lambda^2 - \lambda - z$. -/
theorem charPolyAux_two (z : ℂ) :
    charPolyAux 2 z = Polynomial.X ^ 2 - Polynomial.X - Polynomial.C z := by
  rw [charPolyAux_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Polynomial.C_1, Nat.reduceSub, pow_one, one_mul, mul_one]; ring

/-- Whenever $s^2 = 1 + 4z$, both $\lambda_1 = (1 + s)/2$ and $\lambda_2 = (1 - s)/2$ satisfy the
characteristic equation $\lambda^2 - \lambda - z = 0$. -/
theorem charEq_two_of_sq_eq {F : Type*} [Field F] [CharZero F] {z s : F}
    (hs : s ^ 2 = 1 + 4 * z) :
    ((1 + s) / 2) ^ 2 - (1 + s) / 2 - z = 0 ∧ ((1 - s) / 2) ^ 2 - (1 - s) / 2 - z = 0 :=
  ⟨by linear_combination (1 / 4 : F) * hs, by linear_combination (1 / 4 : F) * hs⟩

/-- Whenever $s^2 = 1 + 4z$ in $\mathbb{C}$, both $(1 + s)/2$ and $(1 - s)/2$ are roots of
`charPolyAux 2 z`. -/
theorem isRoot_charPolyAux_two_of_sq_eq {z s : ℂ} (hs : s ^ 2 = 1 + 4 * z) :
    (charPolyAux 2 z).IsRoot ((1 + s) / 2) ∧ (charPolyAux 2 z).IsRoot ((1 - s) / 2) := by
  rw [charPolyAux_two, Polynomial.IsRoot.def, Polynomial.IsRoot.def]
  simpa using charEq_two_of_sq_eq hs

/-- Binet-type formula for $P_n(z)$ when $k = 2$: over any characteristic-zero field $F$, whenever
$s^2 = 1 + 4z$ and $s \ne 0$,
$P_n(z) = \frac{1}{s}\left[\left(\frac{1 + s}{2}\right)^{n+2} -
\left(\frac{1 - s}{2}\right)^{n+2}\right]$. -/
theorem auxPoly_two_eval_eq_binet {F : Type*} [Field F] [CharZero F] {z s : F}
    (hs : s ^ 2 = 1 + 4 * z) (hs0 : s ≠ 0) (n : ℕ) :
    (auxPoly F 2 n).eval z = (((1 + s) / 2) ^ (n + 2) - ((1 - s) / 2) ^ (n + 2)) / s := by
  rcases charEq_two_of_sq_eq hs with ⟨h1, h2⟩
  have hsq1 : ((1 + s) / 2) ^ 2 = (1 + s) / 2 + z := by linear_combination h1
  have hsq2 : ((1 - s) / 2) ^ 2 = (1 - s) / 2 + z := by linear_combination h2
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [auxPoly_two_zero, Polynomial.eval_one, zero_add, hsq1, hsq2]
    rw [show (1 + s) / 2 + z - ((1 - s) / 2 + z) = s by ring, div_self hs0]
  | one =>
    simp only [auxPoly_two_one, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    have hcube : ((1 + s) / 2) ^ 3 - ((1 - s) / 2) ^ 3 = (1 + z) * s := by
      linear_combination (s / 4) * hs
    rw [show 1 + 2 = 3 from rfl, hcube, mul_div_cancel_right₀ _ hs0]
  | more n ih0 ih1 =>
    rw [auxPoly_two_add_two, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0]
    have hp1 : ((1 + s) / 2) ^ (n + 2 + 2) =
        ((1 + s) / 2) ^ (n + 1 + 2) + z * ((1 + s) / 2) ^ (n + 2) := by
      rw [pow_add _ (n + 2) 2, hsq1, show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]; ring
    have hp2 : ((1 - s) / 2) ^ (n + 2 + 2) =
        ((1 - s) / 2) ^ (n + 1 + 2) + z * ((1 - s) / 2) ^ (n + 2) := by
      rw [pow_add _ (n + 2) 2, hsq2, show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]; ring
    rw [hp1, hp2]; ring

/-- For $s^2 = 1 + 4z$ with $s \ne 0$, the explicit Binet coefficients
$\alpha_1(z) = \lambda_1(z)^2 / (\lambda_1(z) - \lambda_2(z))$ and
$\alpha_2(z) = -\lambda_2(z)^2 / (\lambda_1(z) - \lambda_2(z))$ for
$\lambda_{1,2}(z) = (1 \pm s)/2$ satisfy the initial conditions $P_0(z) = 1$ and
$P_1(z) = 1 + z$. -/
theorem auxPoly_two_binet_coeff_init {F : Type*} [Field F] [CharZero F] {z s : F}
    (hs : s ^ 2 = 1 + 4 * z) (hs0 : s ≠ 0) :
    let lam₁ : F := (1 + s) / 2
    let lam₂ : F := (1 - s) / 2
    let α₁ : F := lam₁ ^ 2 / (lam₁ - lam₂)
    let α₂ : F := -(lam₂ ^ 2 / (lam₁ - lam₂))
    α₁ + α₂ = 1 ∧ α₁ * lam₁ + α₂ * lam₂ = 1 + z := by
  intro lam₁ lam₂ α₁ α₂
  have hdiff : lam₁ - lam₂ = s := by dsimp [lam₁, lam₂]; ring
  have h1 : α₁ + α₂ = 1 := by
    dsimp [α₁, α₂]; rw [hdiff]; field_simp [hs0]; dsimp [lam₁, lam₂]; ring
  have h2 : α₁ * lam₁ + α₂ * lam₂ = 1 + z := by
    dsimp [α₁, α₂]; rw [hdiff]
    have hcube : lam₁ ^ 3 - lam₂ ^ 3 = (1 + z) * s := by
      dsimp [lam₁, lam₂]; linear_combination (s / 4) * hs
    field_simp [hs0]; linear_combination hcube
  exact ⟨h1, h2⟩

/-- Binet expansion for $P_n(z)$ when $k = 2$:
$P_n(z) = \alpha_1(z) \lambda_1(z)^n + \alpha_2(z) \lambda_2(z)^n$ with
$\alpha_1(z) = \lambda_1(z)^2 / (\lambda_1(z) - \lambda_2(z))$ and
$\alpha_2(z) = -\lambda_2(z)^2 / (\lambda_1(z) - \lambda_2(z))$. -/
theorem auxPoly_two_eval_eq_binet_coeffs {F : Type*} [Field F] [CharZero F] {z s : F}
    (hs : s ^ 2 = 1 + 4 * z) (hs0 : s ≠ 0) (n : ℕ) :
    let lam₁ : F := (1 + s) / 2
    let lam₂ : F := (1 - s) / 2
    let α₁ : F := lam₁ ^ 2 / (lam₁ - lam₂)
    let α₂ : F := -(lam₂ ^ 2 / (lam₁ - lam₂))
    (auxPoly F 2 n).eval z = α₁ * lam₁ ^ n + α₂ * lam₂ ^ n := by
  intro lam₁ lam₂ α₁ α₂
  have hdiff : lam₁ - lam₂ = s := by dsimp [lam₁, lam₂]; ring
  rw [auxPoly_two_eval_eq_binet hs hs0 n]
  dsimp [α₁, α₂]; rw [hdiff]
  change (lam₁ ^ (n + 2) - lam₂ ^ (n + 2)) / s =
    lam₁ ^ 2 / s * lam₁ ^ n + -(lam₂ ^ 2 / s) * lam₂ ^ n
  simp only [pow_add, pow_two]; ring

/-- Value of $P_n(z)$ at the repeated-characteristic-root point $z = -1/4$:
$P_n(-1/4) = (n + 2)/2^{n+1}$. -/
theorem auxPoly_two_eval_neg_quarter {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    (auxPoly F 2 n).eval (-1 / 4) = ((n : F) + 2) / 2 ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; norm_num
  | more n ih0 ih1 =>
    rw [auxPoly_two_add_two, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0]
    push_cast
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add _ (n + 1) 2, pow_add _ (n + 1) 1]
    have hpow : (2 : F) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
    field_simp [hpow]; ring

/-- At $z = -1/4$, $P_n(-1/4) > 0$ over $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
theorem auxPoly_two_eval_neg_quarter_pos (n : ℕ) :
    0 < (auxPoly ℝ 2 n).eval (-1 / 4) := by
  rw [auxPoly_two_eval_neg_quarter]; positivity

/-- The point $z = -1/4$ is never a root of $P_n(z)$ over any characteristic-zero field. -/
theorem not_isRoot_auxPoly_two_neg_quarter {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ¬ (auxPoly F 2 n).IsRoot (-1 / 4) := by
  rw [Polynomial.IsRoot.def, auxPoly_two_eval_neg_quarter]
  exact div_ne_zero (by exact_mod_cast (by omega : n + 2 ≠ 0)) (pow_ne_zero (n + 1) two_ne_zero)

/-- Binet-type formula for the reliability polynomial $\mathrm{Rel}(2, n; p)$: over any
characteristic-zero field $F$, for $p \ne 0$ and $s \ne 0$ satisfying $s^2 = (4 - 3p)/p$,
$\mathrm{Rel}(2, n; p) = \frac{p^n}{2^{n+2} s} \left[(1 + s)^{n+2} - (1 - s)^{n+2}\right]$. -/
theorem relPoly_two_eval_eq_binet {F : Type*} [Field F] [CharZero F] {p s : F}
    (hp : p ≠ 0) (hs : s ^ 2 = (4 - 3 * p) / p) (hs0 : s ≠ 0) (n : ℕ) :
    (relPoly F 2 n).eval p =
      p ^ n / (2 ^ (n + 2) * s) * ((1 + s) ^ (n + 2) - (1 - s) ^ (n + 2)) := by
  rw [relPoly_eval_eq_pow_mul_auxPoly_eval (by omega : 1 ≤ 2) n hp]
  have hs' : s ^ 2 = 1 + 4 * ((1 - p) / p) := by rw [hs]; field_simp [hp]; ring
  rw [auxPoly_two_eval_eq_binet hs' hs0 n, div_pow, div_pow]
  have hpow : (2 : F) ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) two_ne_zero
  field_simp [hpow, hs0]

/-! ## 3. Jacobsthal and Fibonacci Polynomials -/

/-- The sequence of Jacobsthal polynomials $J_n(z) \in R[X]$ defined by $J_0(z) = 0$,
$J_1(z) = 1$, and $J_{n+2}(z) = P_n(z)$ for $n \ge 0$. -/
noncomputable def jacobsthalPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => auxPoly R 2 n

/-- The zeroth Jacobsthal polynomial is $J_0(z) = 0$. -/
@[simp] theorem jacobsthalPoly_zero (R : Type*) [CommRing R] : jacobsthalPoly R 0 = 0 := by
  unfold jacobsthalPoly; rfl

/-- The first Jacobsthal polynomial is $J_1(z) = 1$. -/
@[simp] theorem jacobsthalPoly_one (R : Type*) [CommRing R] : jacobsthalPoly R 1 = 1 := by
  unfold jacobsthalPoly; rfl

/-- For $n \ge 0$, $J_{n+2}(z) = P_n(z)$. -/
@[simp] theorem jacobsthalPoly_add_two_eq_auxPoly (R : Type*) [CommRing R] (n : ℕ) :
    jacobsthalPoly R (n + 2) = auxPoly R 2 n := by
  unfold jacobsthalPoly; rfl

/-- The second Jacobsthal polynomial is $J_2(z) = P_0(z) = 1$. -/
theorem jacobsthalPoly_two (R : Type*) [CommRing R] : jacobsthalPoly R 2 = 1 :=
  auxPoly_two_zero R

/-- The third Jacobsthal polynomial is $J_3(z) = P_1(z) = 1 + z$. -/
theorem jacobsthalPoly_three (R : Type*) [CommRing R] :
    jacobsthalPoly R 3 = 1 + Polynomial.X :=
  auxPoly_two_one R

/-- Second-order recurrence relation $J_{n+2}(z) = J_{n+1}(z) + z J_n(z)$ for $n \ge 1$. -/
theorem jacobsthalPoly_add_two (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    jacobsthalPoly R (n + 2) = jacobsthalPoly R (n + 1) + Polynomial.X * jacobsthalPoly R n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · simp
  · exact auxPoly_two_add_two R m

/-- Explicit evaluation of $J_4(z)$: $J_4(z) = P_2(z) = 1 + 2z$. -/
theorem jacobsthalPoly_four (R : Type*) [CommRing R] :
    jacobsthalPoly R 4 = 1 + 2 * Polynomial.X := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, jacobsthalPoly_add_two R (by omega),
    jacobsthalPoly_three, jacobsthalPoly_two]; ring

/-- Explicit evaluation of $J_5(z)$: $J_5(z) = P_3(z) = 1 + 3z + z^2$. -/
theorem jacobsthalPoly_five (R : Type*) [CommRing R] :
    jacobsthalPoly R 5 = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, jacobsthalPoly_add_two R (by omega),
    jacobsthalPoly_four, jacobsthalPoly_three]; ring

/-- Explicit evaluation of $J_6(z)$: $J_6(z) = P_4(z) = 1 + 4z + 3z^2$. -/
theorem jacobsthalPoly_six (R : Type*) [CommRing R] :
    jacobsthalPoly R 6 = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, jacobsthalPoly_add_two R (by omega),
    jacobsthalPoly_five, jacobsthalPoly_four]; ring

/-- Explicit evaluation of $J_7(z)$: $J_7(z) = P_5(z) = 1 + 5z + 6z^2 + z^3$. -/
theorem jacobsthalPoly_seven (R : Type*) [CommRing R] :
    jacobsthalPoly R 7 = 1 + 5 * Polynomial.X + 6 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, jacobsthalPoly_add_two R (by omega),
    jacobsthalPoly_six, jacobsthalPoly_five]; ring

/-- Explicit evaluation of the Fibonacci polynomial $F_5(z)$: $F_5(z) = z^4 + 3z^2 + 1$. -/
theorem fibonacciPoly_five (R : Type*) [CommRing R] :
    Polynomial.fibonacciPoly R 5 = Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 + 1 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, Polynomial.fibonacciPoly_add_two,
    Polynomial.fibonacciPoly_four, Polynomial.fibonacciPoly_three]; ring

/-- Explicit evaluation of the Fibonacci polynomial $F_6(z)$: $F_6(z) = z^5 + 4z^3 + 3z$. -/
theorem fibonacciPoly_six (R : Type*) [CommRing R] :
    Polynomial.fibonacciPoly R 6 = Polynomial.X ^ 5 + 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, Polynomial.fibonacciPoly_add_two,
    fibonacciPoly_five, Polynomial.fibonacciPoly_four]; ring

/-- Explicit evaluation of the Fibonacci polynomial $F_7(z)$:
$F_7(z) = z^6 + 5z^4 + 6z^2 + 1$. -/
theorem fibonacciPoly_seven (R : Type*) [CommRing R] :
    Polynomial.fibonacciPoly R 7 =
      Polynomial.X ^ 6 + 5 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 1 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, Polynomial.fibonacciPoly_add_two,
    fibonacciPoly_six, fibonacciPoly_five]; ring

/-- Counterexample showing that the unshifted exponent relation $F_n(z) = z^n J_n(1/z^2)$ fails:
at $n = 1$ and $z = 2$, $F_1(2) = 1 \ne 2 = 2^1 J_1(1/2^2)$. -/
theorem counterexample_eq23_exponent_n :
    (Polynomial.fibonacciPoly ℝ 1).eval 2 = 1 ∧
      (2 : ℝ) ^ 1 * (jacobsthalPoly ℝ 1).eval (1 / (2 : ℝ) ^ 2) = 2 ∧
      (Polynomial.fibonacciPoly ℝ 1).eval 2 ≠
        (2 : ℝ) ^ 1 * (jacobsthalPoly ℝ 1).eval (1 / (2 : ℝ) ^ 2) := by
  simp

/-- Reciprocal polynomial relation between Fibonacci and Jacobsthal polynomials in index $n + 1$:
for any field $F$ and $z \in F$ with $z \ne 0$,
$F_{n+1}(z) = z^n J_{n+1}(1/z^2)$. -/
theorem fibonacciPoly_succ_eval_eq_pow_mul_jacobsthalPoly_eval {F : Type*} [Field F] (n : ℕ)
    {z : F} (hz : z ≠ 0) :
    (Polynomial.fibonacciPoly F (n + 1)).eval z =
      z ^ n * (jacobsthalPoly F (n + 1)).eval (1 / z ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, Polynomial.fibonacciPoly_add_two,
      jacobsthalPoly_add_two F (by omega : 1 ≤ n + 1)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0]
    have hpow : z ^ (n + 1 + 1) * (1 / z ^ 2) = z ^ n := by
      rw [pow_succ, pow_succ]; field_simp [hz]
    calc
      z * (z ^ (n + 1) * (jacobsthalPoly F (n + 1 + 1)).eval (1 / z ^ 2)) +
          z ^ n * (jacobsthalPoly F (n + 1)).eval (1 / z ^ 2)
        = z ^ (n + 1 + 1) * (jacobsthalPoly F (n + 1 + 1)).eval (1 / z ^ 2) +
          (z ^ (n + 1 + 1) * (1 / z ^ 2)) * (jacobsthalPoly F (n + 1)).eval (1 / z ^ 2) := by
          rw [hpow, pow_succ' z (n + 1), mul_assoc]
      _ = z ^ (n + 2) * ((jacobsthalPoly F (n + 1 + 1)).eval (1 / z ^ 2) +
            1 / z ^ 2 * (jacobsthalPoly F (n + 1)).eval (1 / z ^ 2)) := by ring

/-- Repaired reciprocal relation between Fibonacci and Jacobsthal polynomials: over any field $F$,
for $n \ge 1$ and $z \ne 0$, $F_n(z) = z^{n-1} J_n(1/z^2)$. -/
theorem fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval {F : Type*} [Field F] {n : ℕ}
    (hn : 1 ≤ n) {z : F} (hz : z ≠ 0) :
    (Polynomial.fibonacciPoly F n).eval z =
      z ^ (n - 1) * (jacobsthalPoly F n).eval (1 / z ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using fibonacciPoly_succ_eval_eq_pow_mul_jacobsthalPoly_eval m hz

/-- Equivalent cleared-power form $z F_n(z) = z^n J_n(1/z^2)$ for $n \ge 1$ and $z \ne 0$. -/
theorem mul_fibonacciPoly_eval_eq_pow_mul_jacobsthalPoly_eval {F : Type*} [Field F] {n : ℕ}
    (hn : 1 ≤ n) {z : F} (hz : z ≠ 0) :
    z * (Polynomial.fibonacciPoly F n).eval z =
      z ^ n * (jacobsthalPoly F n).eval (1 / z ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [fibonacciPoly_succ_eval_eq_pow_mul_jacobsthalPoly_eval m hz, ← mul_assoc, ← pow_succ']

/-- Direct relation between $F_{n+2}(z)$ and $P_n(z)$: for any field $F$ and $z \ne 0$,
$F_{n+2}(z) = z^{n+1} P_n(1/z^2)$. -/
theorem fibonacciPoly_add_two_eval_eq_pow_mul_auxPoly_two_eval {F : Type*} [Field F] (n : ℕ)
    {z : F} (hz : z ≠ 0) :
    (Polynomial.fibonacciPoly F (n + 2)).eval z =
      z ^ (n + 1) * (auxPoly F 2 n).eval (1 / z ^ 2) :=
  fibonacciPoly_succ_eval_eq_pow_mul_jacobsthalPoly_eval (n + 1) hz

/-- The $j$-th root $w_{n,j} = 2i \cos(j\pi/n)$ of the Fibonacci polynomial $F_n(z)$. -/
noncomputable def fibonacciPolyRoot (n j : ℕ) : ℂ :=
  2 * Complex.I * Complex.cos ((j : ℝ) * Real.pi / (n : ℝ))

/-- Definitional expansion of `fibonacciPolyRoot`. -/
theorem fibonacciPolyRoot_def (n j : ℕ) :
    fibonacciPolyRoot n j = 2 * Complex.I * Complex.cos ((j : ℝ) * Real.pi / (n : ℝ)) := by
  unfold fibonacciPolyRoot; rfl

/-- For $1 \le j < n$, $w_{n,j} = 2i \cos(j\pi/n)$ is a root of $F_n(z)$. -/
theorem isRoot_fibonacciPoly_fibonacciPolyRoot {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (Polynomial.fibonacciPoly ℂ n).IsRoot (fibonacciPolyRoot n j) := by
  rw [Polynomial.IsRoot.def]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let θ : ℝ := (j : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
    have hjlt : (j : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hjn
    nlinarith [Real.pi_pos]
  have hsin : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt))
  have harg : (fibonacciPolyRoot (m + 1) j) = 2 * Complex.I * Complex.cos (θ : ℂ) := by
    unfold fibonacciPolyRoot; congr 2; dsimp [θ]; push_cast; ring
  rw [harg, Polynomial.fibonacciPoly_succ_eval_two_mul_I_mul_cos m hsin]
  have hmul : ((m + 1 : ℕ) : ℂ) * (θ : ℂ) = ((j : ℕ) : ℂ) * (Real.pi : ℂ) := by
    dsimp [θ]
    have hm1 : (((m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast; field_simp [hm1]
  rw [hmul, Complex.sin_nat_mul_pi, mul_zero, zero_div]

/-- Complete root characterization of the Fibonacci polynomial $F_n(z)$ (Eq. `(28)`): for any
$n \ge 1$ and $z \in \mathbb{C}$, $F_n(z) = 0$ if and only if $z = 2i\cos(j\pi/n)$ for some
$1 \le j < n$. -/
theorem isRoot_fibonacciPoly_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Polynomial.fibonacciPoly ℂ n).IsRoot z ↔
      ∃ j ∈ Finset.Ico 1 n, z = fibonacciPolyRoot n j := by
  constructor
  · intro hz
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hne : Polynomial.fibonacciPoly ℂ (m + 1) ≠ 0 :=
      Polynomial.fibonacciPoly_ne_zero ℂ (by omega : 1 ≤ m + 1)
    let S : Finset ℂ := (Finset.Ico 1 (m + 1)).image (fibonacciPolyRoot (m + 1))
    have hinj : Set.InjOn (fibonacciPolyRoot (m + 1)) (Finset.Ico 1 (m + 1) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      rw [fibonacciPolyRoot_def, fibonacciPolyRoot_def] at heq
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hcosC := mul_left_cancel₀ h2i heq
      have hcosR : Real.cos ((j₁ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) =
          Real.cos ((j₂ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) := by
        have h1 : Complex.cos (((j₁ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
            Complex.cos (((j₂ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
          simpa using hcosC
        simp only [← Complex.ofReal_cos, Complex.ofReal_inj] at h1
        exact h1
      have hmem : ∀ j, 1 ≤ j → j < m + 1 →
          (j : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
        intro j _ hjm
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hjr : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hjm.le
        nlinarith [Real.pi_pos]
      have hang := Real.injOn_cos (hmem j₁ hj₁.1 hj₁.2) (hmem j₂ hj₂.1 hj₂.2) hcosR
      have hm_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hjr : (j₁ : ℝ) = (j₂ : ℝ) := by
        have hmul := congrArg (· * ((m + 1 : ℕ) : ℝ)) hang
        field_simp [hm_ne] at hmul
        exact hmul
      exact Nat.cast_injective hjr
    have hsub : S ⊆ (Polynomial.fibonacciPoly ℂ (m + 1)).roots.toFinset := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_Ico] at hj
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
        (isRoot_fibonacciPoly_fibonacciPolyRoot hj.1 hj.2))
    have hcard : (Polynomial.fibonacciPoly ℂ (m + 1)).roots.toFinset.card ≤ S.card := by
      have hS_card : S.card = m := by
        rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
      calc (Polynomial.fibonacciPoly ℂ (m + 1)).roots.toFinset.card
          ≤ (Polynomial.fibonacciPoly ℂ (m + 1)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.fibonacciPoly ℂ (m + 1)).natDegree := Polynomial.card_roots' _
        _ = m := Polynomial.natDegree_fibonacciPoly ℂ m
        _ = S.card := hS_card.symm
    have hmemS : z ∈ S := (Finset.eq_of_subset_of_card_le hsub hcard) ▸
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmemS
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    exact isRoot_fibonacciPoly_fibonacciPolyRoot hj.1 hj.2

end Papers.arxiv_2208_14173
