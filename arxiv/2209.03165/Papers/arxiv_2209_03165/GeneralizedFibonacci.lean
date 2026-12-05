module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Alexis B. Gemino, Alexander J.
   Balsomo, Geneveve M. Parreño-Lachica, Dave Ryll B. Libre, Marc Raniel A. Nuñeza, "Formula for
   the $n$th $k$-Generalized Fibonacci-like Number", arXiv:2209.03165 (v1),
   https://arxiv.org/abs/2209.03165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03165.Recurrence
public import Papers.arxiv_2209_03165.RootsAndLagrange
public import PaperLib.Algebra.LinearRecurrence.BinetOperator
import Mathlib.Analysis.Real.Sqrt

/-!
# Closed-Form Formulas for $k$-Generalized Fibonacci Numbers

This module formalizes the closed-form Binet–Lagrange formula, characteristic root product
identity, Dresden simplification, companion eigenvector expansion, low-order specializations
(Fibonacci, tribonacci, and tetrabonacci), complex nondegenerate root existence witnesses, and
counterexamples to printed typographical discrepancies from Gemino, Balsomo, Parreño-Lachica, Libre,
and Nuñeza, *Formula for the $n$th $k$-Generalized Fibonacci-like Number* (`arXiv:2209.03165v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.03165».kGenFib_formula_of_injective`,
  `Papers.«arxiv-2209.03165».kGenFib_formula`,
  `Papers.«arxiv-2209.03165».kGenFib_formula_complex`, and
  `Papers.«arxiv-2209.03165».kGenFib_eq_nBonacciBinetCoeff_sum`: closed-form Binet–Lagrange formula
  for $F_n^{(k)}$ over arbitrary fields with distinct roots, over characteristic-zero fields, for
  integer $k$-generalized Fibonacci numbers over `ℂ`, and in terms of
  `LinearRecurrence.nBonacciBinetCoeff`.
* `Papers.«arxiv-2209.03165».kGenFib_product_identity` and
  `Papers.«arxiv-2209.03165».kGenFib_eq_dresden_formula`: root product identity and Dresden's
  simplified formula for $F_{n+k-2}^{(k)}$.
* `Papers.«arxiv-2209.03165».kGenFibInit_eq_sum_eigenvec`,
  `Papers.«arxiv-2209.03165».kGenFibWindow_eq_sum_eigenvec`,
  `Papers.«arxiv-2209.03165».kGenFibTuple_eq_sum_eigenvec`, and
  `Papers.«arxiv-2209.03165».fibonacci_shiftOp_pow_eq_sum_eigenvec_real`: companion eigenvector
  expansions of initial tuples, iterated shift windows, consecutive $k$-tuples, and the real
  Fibonacci shift operator.
* `Papers.«arxiv-2209.03165».fibonacci_formula`,
  `Papers.«arxiv-2209.03165».fibonacci_binet_real`,
  `Papers.«arxiv-2209.03165».fibonacci_binet_printed_counterexample`,
  `Papers.«arxiv-2209.03165».tribonacci_formula`, and
  `Papers.«arxiv-2209.03165».tetrabonacci_formula`: explicit formulas for $k = 2, 3, 4$,
  Binet's classical formula for `Nat.fib`, and counterexample to the printed `+` sign typo.
* `Papers.«arxiv-2209.03165».tetrabonacci_printed_eq6_false_for_all_roots`,
  `Papers.«arxiv-2209.03165».tetrabonacci_printed_eq6_counterexample`, and
  `Papers.«arxiv-2209.03165».exists_nondegenerate_kGenFib_complex`: refutation and explicit complex
  root counterexample for the printed tetrabonacci denominator typography, and standing-hypothesis
  non-vacuity witness over `ℂ`.

## Source correspondence

* Introduction (`arXiv:2209.03165v1`, p. 2): `fibonacci_binet_real`,
  `fibonacci_binet_printed_counterexample`.
* Methods, Equations (1)–(3) (`arXiv:2209.03165v1`, p. 4): `kGenFibInit_eq_sum_eigenvec`,
  `kGenFibWindow_eq_sum_eigenvec`, `kGenFibTuple_eq_sum_eigenvec`,
  `fibonacci_shiftOp_pow_eq_sum_eigenvec_real`.
* Results and Discussion (`arXiv:2209.03165v1`, pp. 4–6): `kGenFib_formula`,
  `kGenFib_formula_complex`, `kGenFib_eq_nBonacciBinetCoeff_sum`, `kGenFib_product_identity`,
  `kGenFib_eq_dresden_formula`, `fibonacci_formula`, `tribonacci_formula`, `tetrabonacci_formula`,
  `exists_nondegenerate_kGenFib_complex`.
* Results and Discussion, Equation (6) (`arXiv:2209.03165v1`, p. 5):
  `tetrabonacci_printed_eq6_false_for_all_roots`, `tetrabonacci_printed_eq6_counterexample`.

## Source notes

* See `Papers/arxiv-2209.03165/README.md` under `## Formalization Notes` for details on source
  discrepancies.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03165

open Finset Polynomial

/-! ### General $k$-generalized Fibonacci formulas -/

/-- Closed-form Binet–Lagrange formula for the $n$-th $k$-generalized Fibonacci number over a
field `K` (`1 ≤ k`) given `k` distinct roots `lam : Fin k → K` of `kGenFibCharPoly K k`. -/
theorem kGenFib_formula_of_injective {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {lam : Fin k → K} (hinj : Function.Injective lam)
    (hroots : ∀ m : Fin k, (kGenFibCharPoly K k).IsRoot (lam m)) (n : ℕ) :
    kGenFib K k n = ∑ m : Fin k, lam m ^ n / ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
  let A : Fin k → K := fun m ↦ (∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹
  let u : ℕ → K := LinearRecurrence.binetSeq A lam
  have hu_sol : (kGenFibRecurrence K k).IsSolution u := by
    refine LinearRecurrence.isSolution_binetSeq fun m ↦ ?_
    simpa only [charPoly_kGenFibRecurrence] using hroots m
  have hu_init : ∀ i : Fin k, u i = kGenFibInit K k i := by
    intro i
    have hu_eq : u i = ∑ m : Fin k, lam m ^ (i : ℕ) /
        ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
      simp only [u, LinearRecurrence.binetSeq_apply, A, inv_mul_eq_div]
    rw [hu_eq]
    by_cases hi : (i : ℕ) + 1 < k
    · rw [kGenFibInit_eq_zero_of_lt hi, sum_pow_div_prod_sub_eq_zero_of_lt hinj hi]
    · have hik : (i : ℕ) = k - 1 := by omega
      rw [kGenFibInit_apply]
      split_ifs with h
      · rw [hik, sum_pow_div_prod_sub_eq_one hk hinj]
      · omega
  have hun : u n = kGenFib K k n := by
    rw [kGenFib_eq_kGenFibLike]
    exact eq_kGenFibLike_of_isSolution hu_sol hu_init n
  rw [← hun]
  simp only [u, LinearRecurrence.binetSeq_apply, A, inv_mul_eq_div]

/-- Closed-form Binet–Lagrange formula for the $n$-th $k$-generalized Fibonacci number over a
characteristic-zero field `K` (`2 ≤ k`) whenever `kGenFibCharPoly K k` factors into linear
factors. -/
theorem kGenFib_formula {K : Type*} [Field K] [CharZero K] (k : ℕ) (hk : 2 ≤ k)
    (lam : Fin k → K)
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) (n : ℕ) :
    kGenFib K k n = ∑ m : Fin k, lam m ^ n / ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff lam).mp hlam
  exact kGenFib_formula_of_injective (by omega) hinj hroots n

/-- Closed-form formula for the integer $n$-th $k$-generalized Fibonacci number (`2 ≤ k`)
expressed in terms of the complex roots of `kGenFibCharPoly ℂ k`. -/
theorem kGenFib_formula_complex (k : ℕ) (hk : 2 ≤ k) (lam : Fin k → ℂ)
    (hlam : kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) (n : ℕ) :
    (kGenFib ℕ k n : ℂ) = ∑ m : Fin k, lam m ^ n / ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
  rw [kGenFib_cast ℂ k n, kGenFib_formula k hk lam hlam n]

/-- Closed-form Binet formula for `kGenFib K k n` (`2 ≤ k`) expressed in terms of
`LinearRecurrence.nBonacciBinetCoeff`. -/
theorem kGenFib_eq_nBonacciBinetCoeff_sum {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) (n : ℕ) :
    kGenFib K k n =
      ∑ m : Fin k, LinearRecurrence.nBonacciBinetCoeff k (lam m) * lam m ^ ((n : ℤ) - k + 1) := by
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff lam).mp hlam
  rw [kGenFib_apply]
  exact LinearRecurrence.nBonacci_eq_sum_binet_of_injective hk hinj
    (fun m ↦ by simpa only [kGenFibCharPoly_def] using hroots m) n

/-- Product identity expressing `∏ j ≠ m, (lam m - lam j)` in closed rational form in `lam m`
for roots `lam : Fin k → K` of `kGenFibCharPoly K k` (`2 ≤ k`) in characteristic zero. -/
theorem kGenFib_product_identity {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)))
    (m : Fin k) :
    (((k + 1 : K) * lam m - (2 * k : K)) * lam m ^ (k - 1)) / (lam m - 1) =
      ∏ j ∈ Finset.univ.erase m, (lam m - lam j) :=
  kGenFibCharPoly_product_identity hk hlam m

/-- Dresden's simplified closed-form expression for the `(n + k - 2)`-nd $k$-generalized
Fibonacci number (`2 ≤ k`, `1 ≤ n`) in terms of the roots of `kGenFibCharPoly K k`. -/
theorem kGenFib_eq_dresden_formula {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ m : Fin k, ((lam m - 1) / (2 + (k + 1 : K) * (lam m - 2))) * lam m ^ (n - 1) =
      kGenFib K k (n + k - 2) := by
  rw [kGenFib_formula k hk lam hlam (n + k - 2)]
  have hroots := ((kGenFibCharPoly_eq_prod_iff lam).mp hlam).2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h0 : lam m ≠ 0 := kGenFibCharPoly_root_ne_zero (by omega) (hroots m)
  have hdres : (lam m - 1) / (2 + (k + 1 : K) * (lam m - 2)) =
      LinearRecurrence.nBonacciBinetCoeff k (lam m) := by
    rw [LinearRecurrence.nBonacciBinetCoeff_def]
    congr 1
    ring
  have hexp : n + k - 2 = (n - 1) + (k - 1) := by omega
  rw [hdres, div_eq_mul_inv, inv_prod_sub_eq_nBonacciBinetCoeff hk hlam m, hexp, pow_add,
    mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h0), mul_comm]

/-- Spectral decomposition of the `n`-th shifted $k$-generalized Fibonacci window into a linear
combination of the companion eigenvectors `kGenFibEigenvec lam m`. -/
theorem kGenFibWindow_eq_sum_eigenvec {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) (n : ℕ) :
    (kGenFibShiftOp K k ^ n) (kGenFibInit K k) =
      ∑ m : Fin k, ((∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹ * lam m ^ n) •
        kGenFibEigenvec lam m := by
  ext i
  rw [kGenFibShiftOp_pow_init, kGenFib_formula k hk lam hlam (n + i), Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, kGenFibEigenvec_apply, pow_add, div_eq_inv_mul]
  ring

/-- Expansion of the standard initial vector `kGenFibInit K k` (`2 ≤ k`) as a linear combination of
the companion eigenvectors `kGenFibEigenvec lam m`. -/
theorem kGenFibInit_eq_sum_eigenvec {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) :
    kGenFibInit K k =
      ∑ m : Fin k, (∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹ • kGenFibEigenvec lam m := by
  simpa using kGenFibWindow_eq_sum_eigenvec hk hlam 0

/-- Vector tuple expansion for `kGenFib K k` (`2 ≤ k`) expressing
`fun i : Fin k ↦ kGenFib K k (n + i)` as a linear combination of `kGenFibEigenvec lam m`. -/
theorem kGenFibTuple_eq_sum_eigenvec {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) (n : ℕ) :
    (fun i : Fin k ↦ kGenFib K k (n + i)) =
      ∑ m : Fin k, ((∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹ * lam m ^ n) •
        kGenFibEigenvec lam m := by
  rw [← kGenFibShiftOp_pow_init_eq]
  exact kGenFibWindow_eq_sum_eigenvec hk hlam n

/-! ### Specializations for $k = 2, 3, 4$ and tetrabonacci denominator counterexample -/

/-- Closed-form formula for the $n$-th $2$-generalized Fibonacci number in terms of the two
roots of `X ^ 2 - X - 1`. -/
theorem fibonacci_formula {K : Type*} [Field K] [CharZero K] (lam1 lam2 : K)
    (hlam : Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2)) (n : ℕ) :
    kGenFib K 2 n = lam1 ^ n / (lam1 - lam2) + lam2 ^ n / (lam2 - lam1) := by
  let lam : Fin 2 → K := ![lam1, lam2]
  have hlam' : kGenFibCharPoly K 2 = ∏ m : Fin 2, (Polynomial.X - Polynomial.C (lam m)) := by
    rw [kGenFibCharPoly_two, Fin.prod_univ_two]
    simpa [lam] using hlam
  rw [kGenFib_formula 2 (by norm_num) lam hlam' n, Fin.sum_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  simp [lam]

private lemma real_fib_charPoly_eq_prod :
    Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C ((1 + Real.sqrt 5) / 2)) *
        (Polynomial.X - Polynomial.C ((1 - Real.sqrt 5) / 2)) := by
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  let psi : ℝ := (1 - Real.sqrt 5) / 2
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : phi + psi = 1 := by ring
  have hprod : phi * psi = -1 := by
    calc
      phi * psi = (1 - Real.sqrt 5 ^ 2) / 4 := by ring
      _ = -1 := by rw [hsq]; norm_num
  have hexp : (Polynomial.X - Polynomial.C phi) * (Polynomial.X - Polynomial.C psi) =
      Polynomial.X ^ 2 - Polynomial.C (phi + psi) * Polynomial.X +
        Polynomial.C (phi * psi) := by
    rw [map_add, map_mul]
    ring
  change Polynomial.X ^ 2 - Polynomial.X - 1 =
    (Polynomial.X - Polynomial.C phi) * (Polynomial.X - Polynomial.C psi)
  rw [hexp, hsum, hprod, map_one, map_neg, map_one]
  ring

/-- Classical Binet formula expressing the $n$-th Fibonacci number `Nat.fib n` over `ℝ` in terms
of the golden ratio and its conjugate. -/
theorem fibonacci_binet_real (n : ℕ) :
    (Nat.fib n : ℝ) =
      (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 := by
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  let psi : ℝ := (1 - Real.sqrt 5) / 2
  have hfib : (Nat.fib n : ℝ) = kGenFib ℝ 2 n := by
    rw [← kGenFib_two_eq_nat_fib n, kGenFib_cast ℝ 2 n]
  rw [hfib, fibonacci_formula phi psi real_fib_charPoly_eq_prod n]
  have hdiff1 : phi - psi = Real.sqrt 5 := by ring
  have hdiff2 : psi - phi = -Real.sqrt 5 := by ring
  change phi ^ n / (phi - psi) + psi ^ n / (psi - phi) = (phi ^ n - psi ^ n) / Real.sqrt 5
  rw [hdiff1, hdiff2, div_neg, ← sub_eq_add_neg, div_sub_div_same]

/-- Expressing `(kGenFibShiftOp ℝ 2 ^ n) ![0, 1]` over `ℝ` as a linear combination of the two
companion eigenvectors with eigenvalues `(1 + Real.sqrt 5) / 2` and `(1 - Real.sqrt 5) / 2`. -/
theorem fibonacci_shiftOp_pow_eq_sum_eigenvec_real (n : ℕ) :
    (kGenFibShiftOp ℝ 2 ^ n) ![0, 1] =
      (((1 + Real.sqrt 5) / 2) ^ n / Real.sqrt 5) •
          kGenFibEigenvec ![(1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2] 0 +
        (-(((1 - Real.sqrt 5) / 2) ^ n / Real.sqrt 5)) •
          kGenFibEigenvec ![(1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2] 1 := by
  let lam : Fin 2 → ℝ := ![(1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2]
  have hlam : kGenFibCharPoly ℝ 2 = ∏ m : Fin 2, (Polynomial.X - Polynomial.C (lam m)) := by
    rw [kGenFibCharPoly_two, Fin.prod_univ_two]
    exact real_fib_charPoly_eq_prod
  have hinit : kGenFibInit ℝ 2 = ![0, 1] := by
    ext i
    fin_cases i <;> simp
  have hwin := kGenFibWindow_eq_sum_eigenvec (by norm_num : 2 ≤ 2) hlam n
  rw [hinit, Fin.sum_univ_two] at hwin
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton] at hwin
  have hd0 : lam 0 - lam 1 = Real.sqrt 5 := by
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd1 : lam 1 - lam 0 = -Real.sqrt 5 := by
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hd0, hd1, inv_neg, neg_mul] at hwin
  simpa only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_eq_div] using hwin

/-- Counterexample at `n = 0` to the unnumbered display of Binet's formula in the Introduction
(`arXiv:2209.03165v1`, p. 2), where `+` is printed in place of `-` between the two `n`-th
powers. -/
theorem fibonacci_binet_printed_counterexample :
    (Nat.fib 0 : ℝ) ≠
      (((1 + Real.sqrt 5) / 2) ^ 0 + ((1 - Real.sqrt 5) / 2) ^ 0) / Real.sqrt 5 := by
  simp only [Nat.fib_zero, CharP.cast_eq_zero, pow_zero]
  positivity

/-- Closed-form formula for the $n$-th tribonacci number (`3`-generalized Fibonacci number) in
terms of the three roots of `X ^ 3 - X ^ 2 - X - 1`. -/
theorem tribonacci_formula {K : Type*} [Field K] [CharZero K] (lam1 lam2 lam3 : K)
    (hlam : Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
        (Polynomial.X - Polynomial.C lam3)) (n : ℕ) :
    kGenFib K 3 n =
      lam1 ^ n / ((lam1 - lam2) * (lam1 - lam3)) +
        lam2 ^ n / ((lam2 - lam1) * (lam2 - lam3)) +
        lam3 ^ n / ((lam3 - lam1) * (lam3 - lam2)) := by
  let lam : Fin 3 → K := ![lam1, lam2, lam3]
  have hlam' : kGenFibCharPoly K 3 = ∏ m : Fin 3, (Polynomial.X - Polynomial.C (lam m)) := by
    rw [kGenFibCharPoly_three, Fin.prod_univ_three]
    simpa [lam, mul_assoc] using hlam
  rw [kGenFib_formula 3 (by norm_num) lam hlam' n, Fin.sum_univ_three]
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [he0, he1, he2]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp [lam, add_assoc]

/-- Closed-form formula for the $n$-th tetrabonacci number (`4`-generalized Fibonacci number) in
terms of the four roots of `X ^ 4 - X ^ 3 - X ^ 2 - X - 1`. -/
theorem tetrabonacci_formula {K : Type*} [Field K] [CharZero K] (lam1 lam2 lam3 lam4 : K)
    (hlam : Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
        (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam4)) (n : ℕ) :
    kGenFib K 4 n =
      lam1 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam4)) +
        lam2 ^ n / ((lam2 - lam1) * (lam2 - lam3) * (lam2 - lam4)) +
        lam3 ^ n / ((lam3 - lam1) * (lam3 - lam2) * (lam3 - lam4)) +
        lam4 ^ n / ((lam4 - lam1) * (lam4 - lam2) * (lam4 - lam3)) := by
  let lam : Fin 4 → K := ![lam1, lam2, lam3, lam4]
  have hlam' : kGenFibCharPoly K 4 = ∏ m : Fin 4, (Polynomial.X - Polynomial.C (lam m)) := by
    rw [kGenFibCharPoly_four, Fin.prod_univ_four]
    simpa [lam, mul_assoc] using hlam
  rw [kGenFib_formula 4 (by norm_num) lam hlam' n, Fin.sum_univ_four]
  have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [he0, he1, he2, he3]
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  simp [lam, ← mul_assoc, add_assoc]

private lemma kGenFibCharPoly_four_derivative_eval {K : Type*} [CommRing K] (x : K) :
    (kGenFibCharPoly K 4).derivative.eval x = 4 * x ^ 3 - 3 * x ^ 2 - 2 * x - 1 := by
  rw [kGenFibCharPoly_four]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X_pow, Polynomial.eval_one, Polynomial.eval_zero]
  ring

/-- The printed tetrabonacci formula with repeated `(lam1 - lam3)` factors in the third and
fourth denominators fails for all `n ≥ 4` for every tuple of roots `(lam1, lam2, lam3, lam4)` of
`X ^ 4 - X ^ 3 - X ^ 2 - X - 1` over `ℂ`. -/
theorem tetrabonacci_printed_eq6_false_for_all_roots (lam1 lam2 lam3 lam4 : ℂ)
    (hlam : Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
        (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam4)) :
    ¬ ∀ n : ℕ, 4 ≤ n →
      kGenFib ℂ 4 n =
        lam1 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam4)) +
          lam2 ^ n / ((lam2 - lam1) * (lam2 - lam3) * (lam2 - lam4)) +
          lam3 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam3)) +
          lam4 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam3)) := by
  intro hforall
  let lam : Fin 4 → ℂ := ![lam1, lam2, lam3, lam4]
  have hlam' : kGenFibCharPoly ℂ 4 = ∏ m : Fin 4, (Polynomial.X - Polynomial.C (lam m)) := by
    rw [kGenFibCharPoly_four, Fin.prod_univ_four]
    simpa [lam, mul_assoc] using hlam
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff lam).mp hlam'
  have hroot3 : (kGenFibCharPoly ℂ 4).IsRoot lam3 := by simpa [lam] using hroots 2
  have hroot4 : (kGenFibCharPoly ℂ 4).IsRoot lam4 := by simpa [lam] using hroots 3
  have h3_ne0 : lam3 ≠ 0 := kGenFibCharPoly_root_ne_zero (by norm_num) hroot3
  have h4_ne0 : lam4 ≠ 0 := kGenFibCharPoly_root_ne_zero (by norm_num) hroot4
  have h3_ne4 : lam3 ≠ lam4 := by simpa [lam] using hinj.ne (by decide : (2 : Fin 4) ≠ 3)
  let bad : ℂ := (lam1 - lam2) * (lam1 - lam3) * (lam1 - lam3)
  let d3 : ℂ := (lam3 - lam1) * (lam3 - lam2) * (lam3 - lam4)
  let d4 : ℂ := (lam4 - lam1) * (lam4 - lam2) * (lam4 - lam3)
  have h4_eq : (1 / bad - 1 / d3) * lam3 ^ 4 + (1 / bad - 1 / d4) * lam4 ^ 4 = 0 := by
    have ht := tetrabonacci_formula lam1 lam2 lam3 lam4 hlam 4
    have hp := hforall 4 (by norm_num)
    have hdiff := ht.symm.trans hp
    change _ + _ + lam3 ^ 4 / d3 + lam4 ^ 4 / d4 =
      _ + _ + lam3 ^ 4 / bad + lam4 ^ 4 / bad at hdiff
    simp only [div_eq_inv_mul] at hdiff ⊢
    linear_combination -hdiff
  have h5_eq : (1 / bad - 1 / d3) * lam3 ^ 5 + (1 / bad - 1 / d4) * lam4 ^ 5 = 0 := by
    have ht := tetrabonacci_formula lam1 lam2 lam3 lam4 hlam 5
    have hp := hforall 5 (by norm_num)
    have hdiff := ht.symm.trans hp
    change _ + _ + lam3 ^ 5 / d3 + lam4 ^ 5 / d4 =
      _ + _ + lam3 ^ 5 / bad + lam4 ^ 5 / bad at hdiff
    simp only [div_eq_inv_mul] at hdiff ⊢
    linear_combination -hdiff
  have hc3 : 1 / bad - 1 / d3 = 0 := by
    have hmul : (1 / bad - 1 / d3) * lam3 ^ 4 * (lam3 - lam4) = 0 := by
      linear_combination h5_eq - lam4 * h4_eq
    rcases mul_eq_zero.mp hmul with hmul1 | hdiff34
    · rcases mul_eq_zero.mp hmul1 with hc | hpow
      · exact hc
      · exact absurd (eq_zero_of_pow_eq_zero hpow) h3_ne0
    · exact absurd (sub_eq_zero.mp hdiff34) h3_ne4
  have hc4 : 1 / bad - 1 / d4 = 0 := by
    have hmul : (1 / bad - 1 / d4) * lam4 ^ 4 * (lam4 - lam3) = 0 := by
      linear_combination h5_eq - lam3 * h4_eq
    rcases mul_eq_zero.mp hmul with hmul1 | hdiff43
    · rcases mul_eq_zero.mp hmul1 with hc | hpow
      · exact hc
      · exact absurd (eq_zero_of_pow_eq_zero hpow) h4_ne0
    · exact absurd (sub_eq_zero.mp hdiff43) h3_ne4.symm
  have hd3_eq_d4 : d3 = d4 := by
    have hbad3 : bad = d3 := inv_inj.mp (by simpa [one_div, sub_eq_zero] using hc3)
    have hbad4 : bad = d4 := inv_inj.mp (by simpa [one_div, sub_eq_zero] using hc4)
    exact hbad3.symm.trans hbad4
  have hd3_prod : (kGenFibCharPoly ℂ 4).derivative.eval lam3 = d3 := by
    have hps := prod_sub_eq_derivative_eval hlam' 2
    have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    rw [he2, Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at hps
    simpa [lam, d3, mul_assoc] using hps
  have hd4_prod : (kGenFibCharPoly ℂ 4).derivative.eval lam4 = d4 := by
    have hps := prod_sub_eq_derivative_eval hlam' 3
    have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [he3, Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at hps
    simpa [lam, d4, mul_assoc] using hps
  have hderiv_eq :
      4 * lam3 ^ 3 - 3 * lam3 ^ 2 - 2 * lam3 - 1 =
        4 * lam4 ^ 3 - 3 * lam4 ^ 2 - 2 * lam4 - 1 := by
    rw [← kGenFibCharPoly_four_derivative_eval lam3,
      ← kGenFibCharPoly_four_derivative_eval lam4, hd3_prod, hd4_prod, hd3_eq_d4]
  have hquart3 : lam3 ^ 4 - lam3 ^ 3 - lam3 ^ 2 - lam3 - 1 = 0 := by
    have hr := hroot3.eq_zero
    rw [kGenFibCharPoly_four] at hr
    simpa using hr
  have hquart4 : lam4 ^ 4 - lam4 ^ 3 - lam4 ^ 2 - lam4 - 1 = 0 := by
    have hr := hroot4.eq_zero
    rw [kGenFibCharPoly_four] at hr
    simpa using hr
  exact h3_ne4 (quartic_root_eq_of_deriv_eq hquart3 hquart4 hderiv_eq)

/-- Explicit existence of complex roots of `X ^ 4 - X ^ 3 - X ^ 2 - X - 1` witnessing the failure
of the printed tetrabonacci denominator formula for all `n ≥ 4`. -/
theorem tetrabonacci_printed_eq6_counterexample :
    ∃ lam1 lam2 lam3 lam4 : ℂ,
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
          (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam4) ∧
      ¬ ∀ n : ℕ, 4 ≤ n →
        kGenFib ℂ 4 n =
          lam1 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam4)) +
            lam2 ^ n / ((lam2 - lam1) * (lam2 - lam3) * (lam2 - lam4)) +
            lam3 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam3)) +
            lam4 ^ n / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam3)) := by
  obtain ⟨lam, hlam⟩ := exists_roots_kGenFibCharPoly_complex 4
  have hlam' : Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) *
        (Polynomial.X - Polynomial.C (lam 2)) * (Polynomial.X - Polynomial.C (lam 3)) := by
    rw [← kGenFibCharPoly_four ℂ, hlam, Fin.prod_univ_four]
  exact ⟨lam 0, lam 1, lam 2, lam 3, hlam',
    tetrabonacci_printed_eq6_false_for_all_roots (lam 0) (lam 1) (lam 2) (lam 3) hlam'⟩

/-- Standing-hypothesis non-vacuity witness over `ℂ` for `kGenFib_formula` and
`kGenFib_eq_dresden_formula`: for every `k ≥ 2`, there exists a tuple `lam : Fin k → ℂ` of
pairwise distinct roots factoring `kGenFibCharPoly ℂ k` and instantiating both formulas. -/
theorem exists_nondegenerate_kGenFib_complex (k : ℕ) (hk : 2 ≤ k) :
    ∃ lam : Fin k → ℂ,
      Function.Injective lam ∧
      (∀ m : Fin k, (kGenFibCharPoly ℂ k).IsRoot (lam m)) ∧
      kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)) ∧
      (∀ n : ℕ, kGenFib ℂ k n =
        ∑ m : Fin k, lam m ^ n / ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∑ m : Fin k, ((lam m - 1) / (2 + (k + 1 : ℂ) * (lam m - 2))) * lam m ^ (n - 1) =
          kGenFib ℂ k (n + k - 2)) := by
  obtain ⟨lam, hinj, hroots⟩ := exists_injective_roots_kGenFibCharPoly_complex k
  have hlam : kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)) :=
    (kGenFibCharPoly_eq_prod_iff lam).mpr ⟨hinj, hroots⟩
  exact ⟨lam, hinj, hroots, hlam, kGenFib_formula k hk lam hlam,
    fun _ hn ↦ kGenFib_eq_dresden_formula hk hlam hn⟩

end Papers.arxiv_2209_03165
