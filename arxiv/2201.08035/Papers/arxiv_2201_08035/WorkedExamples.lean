module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
   $C$-finite, holonomic, and $C^2$-finite sequences", arXiv:2201.08035 (v1),
   https://arxiv.org/abs/2201.08035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Papers.arxiv_2201_08035.Holonomic
public import Papers.arxiv_2201_08035.PolynomialCFinite

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Worked Holonomic Examples and Applications

This module formalizes the worked holonomic sequence examples, generating-function ODE examples,
explicit closure recurrences (`C_n + H_n` and `C_n * H_n`), and the exact floor-quarter-square
solution family from Krityakierne and Thanatipanonda (`arXiv:2201.08035v1`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2201_08035.catalanSeq`, `Papers.arxiv_2201_08035.catalanSeq_holonomic`:
  Catalan numbers satisfy `(4n + 2) C_n - (n + 2) C_{n+1} = 0` (`r = 1`, `k = 1`).
* `Papers.arxiv_2201_08035.harmonicSeq`, `Papers.arxiv_2201_08035.harmonicSeq_holonomic`:
  harmonic numbers satisfy `(n + 1) H_n - (2n + 3) H_{n+1} + (n + 2) H_{n+2} = 0` (`r = 2`,
  `k = 1`).
* `Papers.arxiv_2201_08035.floorQuarterSq_holonomic`,
  `Papers.arxiv_2201_08035.isHolonomicOfOrderDeg_floorQuarterSq`,
  `Papers.arxiv_2201_08035.eq_floorQuarterSq_of_holonomic`: order-`2`, degree-`1`
  holonomic recurrence `(n + 2) a_n + 2 a_{n+1} - n a_{n+2} = 0` for `floorQuarterSq` and exact
  closed-form characterization `⌊n^2 / 4⌋ = n^2 / 4 - 1 / 8 + (-1)^n / 8`.
* `Papers.arxiv_2201_08035.abstractHoloSeq`,
  `Papers.arxiv_2201_08035.abstractHoloSeq_holonomic`,
  `Papers.arxiv_2201_08035.abstractHoloSeq_values`: order-`2`, degree-`1` recurrence
  `a(n + 2) = (n + 3) a(n + 1) + (n + 2) a(n)` with `a 0 = 1, a 1 = 1` and its first `11` terms.
* `Papers.arxiv_2201_08035.sqMonomialSeq`, `Papers.arxiv_2201_08035.factorialSeq`,
  `Papers.arxiv_2201_08035.catalanSeries_odes`,
  `Papers.arxiv_2201_08035.floorQuarterSqSeries_odes`: root-threshold sharpness witness
  (`a(n) = n^2` vanishes at `n = 0`), factorial inhomogeneous and homogeneous ODEs, Catalan ODEs
  and closed quadratic equation, and floor-quarter-square ODEs.
* `Papers.arxiv_2201_08035.catalanAddHarmonicSeq_holonomic`,
  `Papers.arxiv_2201_08035.catalanMulHarmonicSeq_holonomic`: explicit order-`3`, degree-`5`
  recurrence for `C_n + H_n` and explicit order-`2`, degree-`3` recurrence for `C_n * H_n`.

## Source correspondence

* `ansatz.tex`, Subsection 2.3 (`\subsection{Holonomic}`,
  lines 825–1620):
  * Item 2 (lines 838–857) & Item 6 Example 2 (lines 1615–1619): `catalanSeq`, `harmonicSeq`,
    `floorQuarterSq_holonomic`, `eq_floorQuarterSq_of_holonomic`.
  * Item 3 (lines 858–915): `abstractHoloSeq`, `abstractHoloSeq_values`.
  * Item 4 Examples (lines 937–1105): `sqMonomialSeq`, `factorialSeq`, `catalanSeries_odes`,
    `floorQuarterSqSeries_odes`.
  * Item 5 Examples 1–2 (lines 1143–1236): `catalanAddHarmonicSeq_holonomic`,
    `catalanMulHarmonicSeq_holonomic`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### 1. Catalan, harmonic, and floor-quarter-square sequences -/

/-- The Catalan sequence `C_n = catalan n` over any commutative semiring `K`. -/
def catalanSeq {K : Type*} [CommSemiring K] (n : ℕ) : K :=
  (catalan n : K)

/-- Unfolding lemma for `catalanSeq`. -/
@[simp, grind =]
theorem catalanSeq_apply {K : Type*} [CommSemiring K] (n : ℕ) :
    catalanSeq (K := K) n = (catalan n : K) := rfl

/-- The Catalan numbers satisfy the first-order holonomic recurrence
`(4n + 2) C_n - (n + 2) C_{n + 1} = 0` (`r = 1`, `k = 1`), strictly valid for all `n : ℕ`. -/
theorem catalanSeq_holonomic {K : Type*} [CommRing K] [CharZero K] :
    IsStrictHolonomicRecurrence 1 1
      ![4 * Polynomial.X + 2, -(Polynomial.X + 2)] (catalanSeq (K := K)) := by
  refine ⟨fun n ↦ ?_, fun i ↦ ?_, fun n ↦ ?_⟩
  · change (-(Polynomial.X + 2 : K[X])).eval (n : K) ≠ 0
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      neg_ne_zero]
    exact_mod_cast (by omega : n + 2 ≠ 0)
  · fin_cases i
    · change (4 * Polynomial.X + 2 : K[X]).natDegree ≤ 1
      compute_degree!
    · change (-(Polynomial.X + 2 : K[X])).natDegree ≤ 1
      compute_degree!
  · rw [Fin.sum_univ_two]
    change (4 * Polynomial.X + 2 : K[X]).eval (n : K) * catalanSeq n +
        (-(Polynomial.X + 2 : K[X])).eval (n : K) * catalanSeq (n + 1) = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_neg, catalanSeq_apply]
    have hnat : (4 * n + 2) * catalan n = (n + 2) * catalan (n + 1) := by
      have h1 := Nat.succ_mul_centralBinom_succ n
      rw [← succ_mul_catalan_eq_centralBinom n, ← succ_mul_catalan_eq_centralBinom (n + 1)] at h1
      nlinarith
    have hcast : ((4 * (n : K) + 2) * (catalan n : K)) =
        ((n : K) + 2) * (catalan (n + 1) : K) := by
      exact_mod_cast hnat
    linear_combination hcast

/-- Catalan numbers are holonomic of order `1` and degree `1`. -/
theorem isHolonomicOfOrderDeg_catalanSeq {K : Type*} [CommRing K] [CharZero K] :
    IsHolonomicOfOrderDeg 1 1 (catalanSeq (K := K)) :=
  ⟨1, le_rfl, _, catalanSeq_holonomic.isHolonomicRecurrence⟩

/-- The harmonic sequence `H_n = ∑_{i=1}^n 1/i` over a field `K` (`H_0 = 0`). -/
def harmonicSeq {K : Type*} [Field K] (n : ℕ) : K :=
  ∑ i ∈ Finset.Icc 1 n, (i : K)⁻¹

/-- Unfolding lemma for `harmonicSeq`. -/
@[simp, grind =]
theorem harmonicSeq_apply {K : Type*} [Field K] (n : ℕ) :
    harmonicSeq (K := K) n = ∑ i ∈ Finset.Icc 1 n, (i : K)⁻¹ := rfl

/-- At `n = 0`, the empty harmonic sum vanishes. -/
theorem harmonicSeq_zero {K : Type*} [Field K] : harmonicSeq (K := K) 0 = 0 := by
  simp [harmonicSeq]

/-- Step relation `H_{n+1} = H_n + (n + 1)⁻¹` for the harmonic sequence. -/
theorem harmonicSeq_succ {K : Type*} [Field K] (n : ℕ) :
    harmonicSeq (K := K) (n + 1) = harmonicSeq n + ((n + 1 : ℕ) : K)⁻¹ := by
  simp only [harmonicSeq, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- The harmonic numbers satisfy the second-order holonomic recurrence
`(n + 1) H_n - (2n + 3) H_{n+1} + (n + 2) H_{n+2} = 0` (`r = 2`, `k = 1`). -/
theorem harmonicSeq_holonomic {K : Type*} [Field K] [CharZero K] :
    IsStrictHolonomicRecurrence 2 1
      ![Polynomial.X + 1, -(2 * Polynomial.X + 3), Polynomial.X + 2] (harmonicSeq (K := K)) := by
  refine ⟨fun n ↦ ?_, fun i ↦ ?_, fun n ↦ ?_⟩
  · change (Polynomial.X + 2 : K[X]).eval (n : K) ≠ 0
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact_mod_cast (by omega : n + 2 ≠ 0)
  · fin_cases i
    · change (Polynomial.X + 1 : K[X]).natDegree ≤ 1
      compute_degree!
    · change (-(2 * Polynomial.X + 3 : K[X])).natDegree ≤ 1
      compute_degree!
    · change (Polynomial.X + 2 : K[X]).natDegree ≤ 1
      compute_degree!
  · rw [Fin.sum_univ_three]
    change (Polynomial.X + 1 : K[X]).eval (n : K) * harmonicSeq n +
        (-(2 * Polynomial.X + 3 : K[X])).eval (n : K) * harmonicSeq (n + 1) +
        (Polynomial.X + 2 : K[X]).eval (n : K) * harmonicSeq (n + 2) = 0
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_ofNat]
    rw [harmonicSeq_succ (n + 1), harmonicSeq_succ n]
    have h1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have h2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have hn1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
    have hn2 : ((n + 1 + 1 : ℕ) : K) = (n : K) + 2 := by push_cast; ring
    rw [hn1, hn2]
    field_simp [h1, h2]
    ring

/-- Harmonic numbers are holonomic of order `2` and degree `1`. -/
theorem isHolonomicOfOrderDeg_harmonicSeq {K : Type*} [Field K] [CharZero K] :
    IsHolonomicOfOrderDeg 2 1 (harmonicSeq (K := K)) :=
  ⟨2, le_rfl, _, harmonicSeq_holonomic.isHolonomicRecurrence⟩

private theorem floorQuarterSq_nat_rec (n : ℕ) :
    (n + 2) * (n ^ 2 / 4) + 2 * ((n + 1) ^ 2 / 4) = n * ((n + 2) ^ 2 / 4) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h0 : (2 * k) ^ 2 / 4 = k ^ 2 := by
      rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_div_right _ (by norm_num)]
    have h1 : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
    have h2 : (2 * k + 2) ^ 2 / 4 = (k + 1) ^ 2 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, mul_pow, show (2 : ℕ) ^ 2 = 4 by norm_num,
        Nat.mul_div_right _ (by norm_num)]
    rw [h0, h1, h2]
    ring
  · have h0 : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
    have h1 : (2 * k + 1 + 1) ^ 2 / 4 = (k + 1) ^ 2 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, mul_pow, show (2 : ℕ) ^ 2 = 4 by norm_num,
        Nat.mul_div_right _ (by norm_num)]
    have h2 : (2 * k + 1 + 2) ^ 2 / 4 = (k + 1) ^ 2 + (k + 1) := by
      have : (2 * k + 1 + 2) ^ 2 = 4 * ((k + 1) ^ 2 + (k + 1)) + 1 := by ring
      omega
    rw [h0, h1, h2]
    ring

/-- The floor-quarter-square sequence `⌊n^2 / 4⌋` satisfies the order-`2`, degree-`1` holonomic
recurrence `(n + 2) a_n + 2 a_{n+1} - n a_{n+2} = 0`. -/
theorem floorQuarterSq_holonomic {K : Type*} [CommRing K] [CharZero K] :
    IsHolonomicRecurrence 2 1 ![Polynomial.X + 2, 2, -Polynomial.X] (floorQuarterSq K) := by
  refine ⟨by simp, fun i ↦ ?_, fun n ↦ ?_⟩
  · fin_cases i
    · change (Polynomial.X + 2 : K[X]).natDegree ≤ 1
      compute_degree!
    · change (2 : K[X]).natDegree ≤ 1
      compute_degree!
    · change (-Polynomial.X : K[X]).natDegree ≤ 1
      compute_degree!
  · rw [Fin.sum_univ_three]
    change (Polynomial.X + 2 : K[X]).eval (n : K) * floorQuarterSq K n +
        (2 : K[X]).eval (n : K) * floorQuarterSq K (n + 1) +
        (-Polynomial.X : K[X]).eval (n : K) * floorQuarterSq K (n + 2) = 0
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_neg,
      floorQuarterSq_def]
    have hnat := congrArg (Nat.cast (R := K)) (floorQuarterSq_nat_rec n)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnat
    linear_combination hnat

/-- Order-`2`, degree-`1` holonomicity of `⌊n^2 / 4⌋`. -/
theorem isHolonomicOfOrderDeg_floorQuarterSq {K : Type*} [CommRing K] [CharZero K] :
    IsHolonomicOfOrderDeg 2 1 (floorQuarterSq K) :=
  ⟨2, le_rfl, _, floorQuarterSq_holonomic⟩

/-- Exact closed-form solution family for the floor-quarter-square recurrence over any field `K`
of characteristic zero: any sequence satisfying `(n + 2) y_n + 2 y_{n+1} - n y_{n+2} = 0` for all
`n` with initial values `y 0 = 0, y 1 = 0, y 2 = 1` agrees with `n^2 / 4 - 1/8 + (-1)^n / 8`
everywhere. -/
theorem eq_floorQuarterSq_of_holonomic {K : Type*} [Field K] [CharZero K] {y : ℕ → K}
    (hrec : ∀ n : ℕ, ((n : K) + 2) * y n + 2 * y (n + 1) - (n : K) * y (n + 2) = 0)
    (hy0 : y 0 = 0) (hy1 : y 1 = 0) (hy2 : y 2 = 1) :
    ∀ n : ℕ, y n = floorQuarterSq K n ∧
      y n = ((n : K) ^ 2 / 4 - 1 / 8 + (-1 : K) ^ n / 8) := by
  have hy_eq : y = floorQuarterSq K := by
    ext m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | _ | k
      · simp [hy0]
      · simp [hy1]
      · simp [hy2]
      · have hk := hrec (k + 1)
        have hfl := congrArg (Nat.cast (R := K)) (floorQuarterSq_nat_rec (k + 1))
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hk hfl
        rw [ih (k + 1) (by omega), ih (k + 2) (by omega)] at hk
        have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
        apply mul_left_cancel₀ hne
        simp only [floorQuarterSq_def] at hk ⊢
        rw [show k + 1 + 1 + 1 = k + 3 by omega,
          show k + 1 + 2 = k + 3 by omega] at hk
        rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hfl
        linear_combination -hk + hfl
  intro n
  rw [hy_eq]
  exact ⟨rfl, floorQuarterSq_closedForm n⟩

/-! ### 2. Abstract holonomic sequence and guessing example -/

/-- Second-order holonomic sequence defined by `a 0 = 1`, `a 1 = 1`, and
`a (n + 2) = (n + 3) * a (n + 1) + (n + 2) * a n`. -/
def abstractHoloSeq {K : Type*} [CommRing K] : ℕ → K
  | 0 => 1
  | 1 => 1
  | n + 2 => ((n + 3 : ℕ) : K) * abstractHoloSeq (n + 1) +
      ((n + 2 : ℕ) : K) * abstractHoloSeq n

/-- Initial value `abstractHoloSeq 0 = 1`. -/
@[simp]
theorem abstractHoloSeq_zero {K : Type*} [CommRing K] : abstractHoloSeq (K := K) 0 = 1 := rfl

/-- Initial value `abstractHoloSeq 1 = 1`. -/
@[simp]
theorem abstractHoloSeq_one {K : Type*} [CommRing K] : abstractHoloSeq (K := K) 1 = 1 := rfl

/-- Two-step recurrence `a (n + 2) = (n + 3) * a (n + 1) + (n + 2) * a n` for `abstractHoloSeq`. -/
theorem abstractHoloSeq_succ_succ {K : Type*} [CommRing K] (n : ℕ) :
    abstractHoloSeq (K := K) (n + 2) =
      ((n + 3 : ℕ) : K) * abstractHoloSeq (n + 1) + ((n + 2 : ℕ) : K) * abstractHoloSeq n :=
  rfl

/-- `abstractHoloSeq` satisfies the strict order-`2`, degree-`1` holonomic recurrence
`(n + 2) a_n + (n + 3) a_{n+1} - a_{n+2} = 0`. -/
theorem abstractHoloSeq_holonomic {K : Type*} [CommRing K] [Nontrivial K] :
    IsStrictHolonomicRecurrence 2 1 ![Polynomial.X + 2, Polynomial.X + 3, -1]
      (abstractHoloSeq (K := K)) := by
  refine ⟨fun n ↦ ?_, fun i ↦ ?_, fun n ↦ ?_⟩
  · change (-1 : K[X]).eval (n : K) ≠ 0
    simp
  · fin_cases i
    · change (Polynomial.X + 2 : K[X]).natDegree ≤ 1
      compute_degree!
    · change (Polynomial.X + 3 : K[X]).natDegree ≤ 1
      compute_degree!
    · change (-1 : K[X]).natDegree ≤ 1
      compute_degree!
  · rw [Fin.sum_univ_three]
    change (Polynomial.X + 2 : K[X]).eval (n : K) * abstractHoloSeq n +
        (Polynomial.X + 3 : K[X]).eval (n : K) * abstractHoloSeq (n + 1) +
        (-1 : K[X]).eval (n : K) * abstractHoloSeq (n + 2) = 0
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_neg,
      Polynomial.eval_one, abstractHoloSeq_succ_succ]
    push_cast; ring

/-- The first `11` terms of `abstractHoloSeq` over `ℤ`:
`[1, 1, 5, 23, 135, 925, 7285, 64755, 641075, 6993545, 83339745]`. -/
theorem abstractHoloSeq_values :
    List.map (abstractHoloSeq (K := ℤ)) (List.range 11) =
      [1, 1, 5, 23, 135, 925, 7285, 64755, 641075, 6993545, 83339745] := by
  decide

/-! ### 3. Generating-function ODE examples and root-threshold sharpness -/

/-- Root-threshold sharpness witness `a(n) = n^2` (`sqMonomialSeq`). -/
def sqMonomialSeq {K : Type*} [CommSemiring K] (n : ℕ) : K :=
  ((n ^ 2 : ℕ) : K)

/-- `sqMonomialSeq` satisfies the non-strict order-`1`, degree-`2` recurrence
`-(n + 1)^2 a_n + n^2 a_{n + 1} = 0` (`p_1(n) = n^2` vanishes at `n = 0`), whose initial value
`a_0 = 0` leaves `a_1` undetermined by the `n = 0` equation (`b_n = 2 n^2` is a distinct solution
with `b_0 = 0`). -/
theorem sqMonomialSeq_root_threshold_sharp {K : Type*} [CommRing K] [IsDomain K] [CharZero K] :
    IsHolonomicRecurrence 1 2
      ![-(Polynomial.X + 1) ^ 2, Polynomial.X ^ 2] (sqMonomialSeq (K := K)) ∧
      (Polynomial.X ^ 2 : K[X]).eval (0 : K) = 0 ∧
      (∀ n : ℕ, 1 ≤ n → (Polynomial.X ^ 2 : K[X]).eval (n : K) ≠ 0) ∧
      ∃ b : ℕ → K, b ≠ sqMonomialSeq ∧ b 0 = 0 ∧
        (∀ n : ℕ, ∑ i : Fin 2,
          (![-(Polynomial.X + 1) ^ 2, Polynomial.X ^ 2] i).eval (n : K) * b (n + i) = 0) := by
  refine ⟨⟨by simp, fun i ↦ ?_, fun n ↦ ?_⟩, by simp, fun n hn ↦ ?_,
      fun n ↦ if n = 0 then 0 else ((2 * n ^ 2 : ℕ) : K), ?_, rfl, fun n ↦ ?_⟩
  · fin_cases i
    · change (-(Polynomial.X + 1 : K[X]) ^ 2).natDegree ≤ 2
      compute_degree!
    · change ((Polynomial.X : K[X]) ^ 2).natDegree ≤ 2
      compute_degree!
  · rw [Fin.sum_univ_two]
    change (-(Polynomial.X + 1 : K[X]) ^ 2).eval (n : K) * sqMonomialSeq n +
        (Polynomial.X ^ 2 : K[X]).eval (n : K) * sqMonomialSeq (n + 1) = 0
    simp only [Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, sqMonomialSeq]
    push_cast; ring
  · simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  · intro h
    have h1 := congrFun h 1
    simp only [sqMonomialSeq, Nat.cast_one, one_pow, Nat.one_ne_zero, ↓reduceIte,
      Nat.mul_one] at h1
    have : (2 : K) = 1 := by exact_mod_cast h1
    have h10 : (1 : K) = 0 := by linear_combination this
    exact one_ne_zero h10
  · rw [Fin.sum_univ_two]
    change (-(Polynomial.X + 1 : K[X]) ^ 2).eval (n : K) *
          (if n = 0 then 0 else ((2 * n ^ 2 : ℕ) : K)) +
        (Polynomial.X ^ 2 : K[X]).eval (n : K) *
          (if n + 1 = 0 then 0 else ((2 * (n + 1) ^ 2 : ℕ) : K)) = 0
    simp only [Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      push_cast; ring

/-- Factorial sequence `n ↦ n!`. -/
def factorialSeq {K : Type*} [CommSemiring K] (n : ℕ) : K :=
  (n.factorial : K)

/-- Unfolding lemma for `factorialSeq`. -/
@[simp, grind =]
theorem factorialSeq_apply {K : Type*} [CommSemiring K] (n : ℕ) :
    factorialSeq (K := K) n = (n.factorial : K) := rfl

/-- The factorial sequence satisfies the strict order-`1`, degree-`1` recurrence
`-(n + 1) a_n + a_{n + 1} = 0`. -/
theorem factorialSeq_holonomic {K : Type*} [CommRing K] [Nontrivial K] :
    IsStrictHolonomicRecurrence 1 1 ![-(Polynomial.X + 1), 1] (factorialSeq (K := K)) := by
  refine ⟨fun n ↦ ?_, fun i ↦ ?_, fun n ↦ ?_⟩
  · change (1 : K[X]).eval (n : K) ≠ 0
    simp
  · fin_cases i
    · change (-(Polynomial.X + 1 : K[X])).natDegree ≤ 1
      compute_degree!
    · change (1 : K[X]).natDegree ≤ 1
      compute_degree!
  · rw [Fin.sum_univ_two]
    change (-(Polynomial.X + 1 : K[X])).eval (n : K) * factorialSeq n +
        (1 : K[X]).eval (n : K) * factorialSeq (n + 1) = 0
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      factorialSeq_apply, Nat.factorial_succ]
    push_cast; ring

private theorem coeff_X_mul_succ {K : Type*} [CommSemiring K] (g : K⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * g) = PowerSeries.coeff m g :=
  by rw [show m + 1 = m + 1 from rfl, ← pow_one (PowerSeries.X : K⟦X⟧)]; exact
    PowerSeries.coeff_X_pow_mul g 1 m

private theorem coeff_X_pow_mul_eq {K : Type*} [CommSemiring K] (g : K⟦X⟧) (n d : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ d * g) =
      if d ≤ n then PowerSeries.coeff (n - d) g else 0 :=
  PowerSeries.coeff_X_pow_mul' g d n

private theorem polynomial_X_sq_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K] :
    (Polynomial.X ^ 2 : K[X]) ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : K[X] ↦ P.coeff 2) h0
  simp at hc

/-- The factorial generating series `f = ∑ n! X^n` satisfies both the inhomogeneous first-order
ODE `(1 - X) f - X^2 f' = 1` and the homogeneous second-order ODE
`X^2 f'' + (3X - 1) f' + f = 0`. -/
theorem factorialSeq_odes {K : Type*} [CommRing K] [Nontrivial K] :
    let f : K⟦X⟧ := PowerSeries.mk (factorialSeq (K := K))
    IsDFiniteInhomogEq 1 2 ![1 - Polynomial.X, -Polynomial.X ^ 2] 1 f ∧
      IsDFiniteHomogEq 2 2 ![1, 3 * Polynomial.X - 1, Polynomial.X ^ 2] f := by
  intro f
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (-Polynomial.X ^ 2 : K[X]) ≠ 0
    exact neg_ne_zero.mpr polynomial_X_sq_ne_zero
  · intro t
    fin_cases t
    · change (1 - Polynomial.X : K[X]).natDegree ≤ 2
      compute_degree!
    · change (-Polynomial.X ^ 2 : K[X]).natDegree ≤ 2
      compute_degree!
  · rw [Fin.sum_univ_two]
    change (1 - Polynomial.X : K[X]) • f +
        (-Polynomial.X ^ 2 : K[X]) • PowerSeries.derivative (R := K) f =
      ((1 : K[X]) : K⟦X⟧)
    ext n
    simp only [sub_smul, one_smul, neg_smul, PowerSeries.polynomial_X_smul,
      PowerSeries.polynomial_X_pow_smul, map_add, map_sub, map_neg, Polynomial.coe_one,
      PowerSeries.coeff_one]
    rcases n with _ | n
    · simp [f]
    · rw [coeff_X_mul_succ f n, coeff_X_pow_mul_eq]
      rcases n with _ | n
      · simp [f]
      · simp only [show 2 ≤ n + 1 + 1 by omega, ↓reduceIte, show n + 1 + 1 - 2 = n by omega,
          PowerSeries.coeff_derivative, f, PowerSeries.coeff_mk, factorialSeq_apply,
          Nat.succ_ne_zero]
        rw [Nat.factorial_succ (n + 1)]
        push_cast; ring
  · change (Polynomial.X ^ 2 : K[X]) ≠ 0
    exact polynomial_X_sq_ne_zero
  · intro t
    fin_cases t
    · change (1 : K[X]).natDegree ≤ 2
      compute_degree!
    · change (3 * Polynomial.X - 1 : K[X]).natDegree ≤ 2
      compute_degree!
    · change (Polynomial.X ^ 2 : K[X]).natDegree ≤ 2
      compute_degree!
  · rw [Fin.sum_univ_three]
    change (1 : K[X]) • f +
        (3 * Polynomial.X - 1 : K[X]) • PowerSeries.derivative (R := K) f +
        (Polynomial.X ^ 2 : K[X]) •
          PowerSeries.derivative (R := K) (PowerSeries.derivative (R := K) f) = 0
    ext n
    simp only [one_smul, sub_smul, mul_smul, PowerSeries.polynomial_X_smul,
      PowerSeries.polynomial_X_pow_smul, map_add, map_sub, map_zero,
      coeff_X_pow_mul_eq]
    rw [show (3 : K[X]) = Polynomial.C 3 from rfl, PowerSeries.polynomial_C_smul]
    simp only [PowerSeries.coeff_smul, smul_eq_mul]
    rcases n with _ | n
    · simp [f, PowerSeries.coeff_derivative]
    · rw [coeff_X_mul_succ (PowerSeries.derivative (R := K) f) n]
      rcases n with _ | n
      · simp [f, PowerSeries.coeff_derivative, Nat.factorial_succ]
        ring
      · simp only [show 2 ≤ n + 1 + 1 by omega, ↓reduceIte, show n + 1 + 1 - 2 = n by omega,
          PowerSeries.coeff_derivative, f, PowerSeries.coeff_mk, factorialSeq_apply,
          Nat.factorial_succ]
        push_cast; ring

/-- The Catalan generating series `C(X) = ∑ C_n X^n` satisfies the quadratic equation
`X C^2 - C + 1 = 0`, the inhomogeneous ODE `(1 - 2X) C + (X - 4X^2) C' = 1`, and the homogeneous
ODE `X(4X - 1) C'' + 2(5X - 1) C' + 2 C = 0`. -/
theorem catalanSeries_odes {K : Type*} [CommRing K] [Nontrivial K] :
    let f : K⟦X⟧ := PowerSeries.mk (catalanSeq (K := K))
    PowerSeries.X * f ^ 2 - f + 1 = 0 ∧
      IsDFiniteInhomogEq 1 2 ![1 - 2 * Polynomial.X, Polynomial.X - 4 * Polynomial.X ^ 2] 1 f ∧
      IsDFiniteHomogEq 2 2
        ![2, 2 * (5 * Polynomial.X - 1), Polynomial.X * (4 * Polynomial.X - 1)] f := by
  intro f
  have hfmap : f = PowerSeries.catalanSeries.map (Nat.castRingHom K) := by
    ext n; simp [f]
  have hquad : PowerSeries.X * f ^ 2 - f + 1 = 0 := by
    have h1 := congrArg (PowerSeries.map (Nat.castRingHom K))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h1
    rw [← hfmap] at h1
    calc PowerSeries.X * f ^ 2 - f + 1
        = (f ^ 2 * PowerSeries.X + 1) - f := by ring
      _ = f - f := by rw [h1]
      _ = 0 := sub_self f
  have hinhomog :
      (1 - 2 * Polynomial.X : K[X]) • f +
        (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X]) • PowerSeries.derivative (R := K) f = 1 := by
    ext n
    rw [show (2 : K[X]) = Polynomial.C 2 from rfl, show (4 : K[X]) = Polynomial.C 4 from rfl]
    simp only [sub_smul, one_smul, mul_smul, PowerSeries.polynomial_C_smul,
      PowerSeries.polynomial_X_smul, PowerSeries.polynomial_X_pow_smul, map_add, map_sub,
      PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_one, coeff_X_pow_mul_eq]
    have hnat : ∀ m : ℕ, (4 * m + 2) * catalan m = (m + 2) * catalan (m + 1) := fun m ↦ by
      have h1 := Nat.succ_mul_centralBinom_succ m
      rw [← succ_mul_catalan_eq_centralBinom m, ← succ_mul_catalan_eq_centralBinom (m + 1)] at h1
      nlinarith
    rcases n with _ | n
    · simp [f]
    · rw [coeff_X_mul_succ f n, coeff_X_mul_succ (PowerSeries.derivative (R := K) f) n]
      simp only [PowerSeries.coeff_derivative, f, PowerSeries.coeff_mk, catalanSeq_apply,
        Nat.succ_ne_zero, ↓reduceIte]
      rcases n with _ | n
      · simp
        ring
      · simp only [show 2 ≤ n + 1 + 1 by omega, ↓reduceIte, show n + 1 + 1 - 2 = n by omega]
        have hrec := congrArg (Nat.cast (R := K)) (hnat (n + 1))
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hrec
        rw [show n + 1 + 1 = n + 2 by omega] at hrec ⊢
        push_cast
        linear_combination -hrec
  refine ⟨hquad, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X]) ≠ 0
    intro h0
    have hc := congrArg (fun P : K[X] ↦ P.coeff 1) h0
    simp at hc
  · intro t
    fin_cases t
    · change (1 - 2 * Polynomial.X : K[X]).natDegree ≤ 2
      compute_degree!
    · change (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X]).natDegree ≤ 2
      compute_degree!
  · rw [Fin.sum_univ_two]
    change (1 - 2 * Polynomial.X : K[X]) • f +
        (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X]) • PowerSeries.derivative (R := K) f =
      ((1 : K[X]) : K⟦X⟧)
    simpa [Polynomial.coe_one] using hinhomog
  · change (Polynomial.X * (4 * Polynomial.X - 1) : K[X]) ≠ 0
    intro h0
    have hcoeff := congrArg (fun P : K[X] ↦ P.coeff 1) h0
    simp [mul_sub] at hcoeff
  · intro t
    fin_cases t
    · change (2 : K[X]).natDegree ≤ 2
      compute_degree!
    · change (2 * (5 * Polynomial.X - 1) : K[X]).natDegree ≤ 2
      compute_degree!
    · change (Polynomial.X * (4 * Polynomial.X - 1) : K[X]).natDegree ≤ 2
      compute_degree!
  · rw [Fin.sum_univ_three]
    change (2 : K[X]) • f +
        (2 * (5 * Polynomial.X - 1) : K[X]) • PowerSeries.derivative (R := K) f +
        (Polynomial.X * (4 * Polynomial.X - 1) : K[X]) •
          PowerSeries.derivative (R := K) (PowerSeries.derivative (R := K) f) = 0
    have hd := congrArg (PowerSeries.derivative (R := K)) hinhomog
    rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_polynomial_smul,
      PowerSeries.derivative_polynomial_smul] at hd
    have hpoly0 : Polynomial.derivative (1 - 2 * Polynomial.X : K[X]) = -2 := by simp
    have hpoly1 : (1 - 2 * Polynomial.X : K[X]) +
        Polynomial.derivative (Polynomial.X - 4 * Polynomial.X ^ 2) =
        -2 * (5 * Polynomial.X - 1) := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow,
        Nat.cast_ofNat, map_ofNat]
      ring
    have hpoly2 : (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X]) =
        -(Polynomial.X * (4 * Polynomial.X - 1)) := by ring
    have hgroup : (Polynomial.derivative (1 - 2 * Polynomial.X : K[X])) • f +
          (1 - 2 * Polynomial.X : K[X]) • PowerSeries.derivative (R := K) f +
          ((Polynomial.derivative (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X])) •
            PowerSeries.derivative (R := K) f +
          (Polynomial.X - 4 * Polynomial.X ^ 2 : K[X]) •
            PowerSeries.derivative (R := K) (PowerSeries.derivative (R := K) f)) =
        (-2 : K[X]) • f +
          (-2 * (5 * Polynomial.X - 1) : K[X]) • PowerSeries.derivative (R := K) f +
          (-(Polynomial.X * (4 * Polynomial.X - 1)) : K[X]) •
            PowerSeries.derivative (R := K) (PowerSeries.derivative (R := K) f) := by
      rw [hpoly0, ← hpoly1, hpoly2, add_smul]
      abel
    rw [hgroup] at hd
    have hneg := congrArg (- ·) hd
    simp only [neg_add, neg_smul, neg_neg, neg_zero] at hneg
    simpa [neg_mul] using hneg

/-- The floor-quarter-square generating series `f = ∑ ⌊n^2 / 4⌋ X^n` satisfies both the first-order
homogeneous ODE `2(1 + X + X^2) f + (-X + X^3) f' = 0` and the zero-order rational relation
`(1 + X)(1 - X)^3 f = X^2`. -/
theorem floorQuarterSqSeries_odes {K : Type*} [CommRing K] [Nontrivial K] :
    let f : K⟦X⟧ := PowerSeries.mk (floorQuarterSq K)
    IsDFiniteHomogEq 1 3 ![2 * (1 + Polynomial.X + Polynomial.X ^ 2),
        -Polynomial.X + Polynomial.X ^ 3] f ∧
      ((1 + Polynomial.X) * (1 - Polynomial.X) ^ 3 : K[X]) • f = (Polynomial.X ^ 2 : K[X]) := by
  intro f
  have hzero : ((1 + Polynomial.X) * (1 - Polynomial.X) ^ 3 : K[X]) • f =
      (Polynomial.X ^ 2 : K[X]) := by
    have hpoly : (1 + Polynomial.X : K[X]) * (1 - Polynomial.X) ^ 3 =
        1 - 2 * Polynomial.X + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4 := by ring
    rw [hpoly]
    ext n
    rw [show (2 : K[X]) = Polynomial.C 2 from rfl]
    simp only [sub_smul, add_smul, one_smul, mul_smul, PowerSeries.polynomial_C_smul,
      PowerSeries.polynomial_X_smul, PowerSeries.polynomial_X_pow_smul, map_sub, map_add,
      PowerSeries.coeff_smul, smul_eq_mul, Polynomial.coeff_coe, Polynomial.coeff_X_pow,
      coeff_X_pow_mul_eq]
    rcases n with _ | _ | _ | _ | k
    · simp [f]
    · simp [f]
    · simp [f]
    · simp [f]
    · rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega, coeff_X_mul_succ f (k + 3)]
      simp only [show 3 ≤ k + 4 by omega, ↓reduceIte, show k + 4 - 3 = k + 1 by omega,
        show 4 ≤ k + 4 by omega, show k + 4 - 4 = k by omega, f, PowerSeries.coeff_mk,
        floorQuarterSq_def]
      have hnat2 : (k + 4) ^ 2 / 4 + 2 * ((k + 1) ^ 2 / 4) =
          2 * ((k + 3) ^ 2 / 4) + k ^ 2 / 4 := by
        have h2 : ∀ m : ℕ, (m + 2) ^ 2 / 4 = m ^ 2 / 4 + m + 1 := fun m ↦ by
          have : (m + 2) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
          omega
        have ha := h2 (k + 2)
        have hb := h2 k
        have hc := h2 (k + 1)
        rw [show k + 2 + 2 = k + 4 by omega] at ha
        rw [show k + 1 + 2 = k + 3 by omega] at hc
        linarith
      have hcast := congrArg (Nat.cast (R := K)) hnat2
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
      have hne : k + 4 ≠ 2 := by omega
      simp only [hne, ↓reduceIte]
      linear_combination hcast
  refine ⟨⟨?_, ?_, ?_⟩, hzero⟩
  · change (-Polynomial.X + Polynomial.X ^ 3 : K[X]) ≠ 0
    intro h0
    have hc := congrArg (fun P : K[X] ↦ P.coeff 3) h0
    simp [Polynomial.coeff_X] at hc
  · intro t
    fin_cases t
    · change (2 * (1 + Polynomial.X + Polynomial.X ^ 2) : K[X]).natDegree ≤ 3
      compute_degree!
    · change (-Polynomial.X + Polynomial.X ^ 3 : K[X]).natDegree ≤ 3
      compute_degree!
  · rw [Fin.sum_univ_two]
    change (2 * (1 + Polynomial.X + Polynomial.X ^ 2) : K[X]) • f +
        (-Polynomial.X + Polynomial.X ^ 3 : K[X]) • PowerSeries.derivative (R := K) f = 0
    ext n
    rw [show (2 : K[X]) = Polynomial.C 2 from rfl]
    simp only [mul_smul, add_smul, one_smul, neg_smul, PowerSeries.polynomial_C_smul,
      PowerSeries.polynomial_X_smul, PowerSeries.polynomial_X_pow_smul, map_add, map_neg,
      map_zero, PowerSeries.coeff_smul, smul_eq_mul, coeff_X_pow_mul_eq]
    rcases n with _ | _ | k
    · simp [f]
    · simp [f, PowerSeries.coeff_derivative]
    · rw [show k + 1 + 1 = k + 2 by omega, coeff_X_mul_succ f (k + 1),
        coeff_X_mul_succ (PowerSeries.derivative (R := K) f) (k + 1)]
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 - 2 = k by omega, f,
        PowerSeries.coeff_mk, floorQuarterSq_def, PowerSeries.coeff_derivative]
      have hX3d : (if 3 ≤ k + 2 then
          (((k + 2 - 3 + 1) ^ 2 / 4 : ℕ) : K) * (((k + 2 - 3 : ℕ) : K) + 1) else 0) =
          (((k ^ 2 / 4 : ℕ) : K)) * (k : K) := by
        rcases k with _ | k'
        · simp
        · simp only [show 3 ≤ k' + 1 + 2 by omega, ↓reduceIte,
            show k' + 1 + 2 - 3 = k' by omega]
          push_cast; ring
      rw [hX3d]
      have hnat := congrArg (Nat.cast (R := K)) (floorQuarterSq_nat_rec k)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnat
      rw [show k + 1 + 1 = k + 2 by omega]
      push_cast
      linear_combination hnat

/-! ### 4. Explicit closure recurrences for `C_n + H_n` and `C_n * H_n` -/

/-- Explicit order-`3`, degree-`5` holonomic recurrence satisfied by `C_n + H_n`:
`-2(n+1)(3n+7)(1+2n)(2+n)^2 c_n + (5+3n)(2+n)(9n^3+43n^2+58n+20) c_{n+1}`
`-(216n+241n^2+111n^3+64+18n^4)(3+n) c_{n+2} + (3+n)(4+n)(3n+4)(n+1)^2 c_{n+3} = 0`. -/
theorem catalanAddHarmonicSeq_holonomic {K : Type*} [Field K] [CharZero K] :
    let c : ℕ → K := fun n ↦ catalanSeq n + harmonicSeq n
    let p0 : K[X] := -2 * (Polynomial.X + 1) * (3 * Polynomial.X + 7) *
      (1 + 2 * Polynomial.X) * (2 + Polynomial.X) ^ 2
    let p1 : K[X] := (5 + 3 * Polynomial.X) * (2 + Polynomial.X) *
      (9 * Polynomial.X ^ 3 + 43 * Polynomial.X ^ 2 + 58 * Polynomial.X + 20)
    let p2 : K[X] := -(216 * Polynomial.X + 241 * Polynomial.X ^ 2 + 111 * Polynomial.X ^ 3 +
      64 + 18 * Polynomial.X ^ 4) * (3 + Polynomial.X)
    let p3 : K[X] := (3 + Polynomial.X) * (4 + Polynomial.X) *
      (3 * Polynomial.X + 4) * (Polynomial.X + 1) ^ 2
    IsStrictHolonomicRecurrence 3 5 ![p0, p1, p2, p3] c := by
  intro c p0 p1 p2 p3
  refine ⟨fun n ↦ ?_, fun i ↦ ?_, fun n ↦ ?_⟩
  · change p3.eval (n : K) ≠ 0
    simp only [p3, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 ?_)
    · exact_mod_cast (by omega : 3 + n ≠ 0)
    · exact_mod_cast (by omega : 4 + n ≠ 0)
    · exact_mod_cast (by omega : 3 * n + 4 ≠ 0)
    · exact_mod_cast (by omega : n + 1 ≠ 0)
  · fin_cases i
    · change p0.natDegree ≤ 5
      dsimp only [p0]; compute_degree!
    · change p1.natDegree ≤ 5
      dsimp only [p1]; compute_degree!
    · change p2.natDegree ≤ 5
      dsimp only [p2]; compute_degree!
    · change p3.natDegree ≤ 5
      dsimp only [p3]; compute_degree!
  · have hcat : ∀ m : ℕ,
        (4 * (m : K) + 2) * catalanSeq m = ((m : K) + 2) * catalanSeq (m + 1) := by
      intro m
      have h1 := Nat.succ_mul_centralBinom_succ m
      rw [← succ_mul_catalan_eq_centralBinom m, ← succ_mul_catalan_eq_centralBinom (m + 1)] at h1
      have hcast : (4 * m + 2) * catalan m = (m + 2) * catalan (m + 1) := by nlinarith
      have h2 := congrArg (Nat.cast (R := K)) hcast
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, catalanSeq_apply] at h2 ⊢
      exact h2
    have hc1 := hcat n
    have hc2 := hcat (n + 1)
    have hc3 := hcat (n + 2)
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have hn3 : ((n : K) + 3) ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
    have hn4 : ((n : K) + 4) ≠ 0 := by exact_mod_cast (by omega : n + 4 ≠ 0)
    have hh1 : harmonicSeq (K := K) (n + 1) = harmonicSeq n + ((n : K) + 1)⁻¹ := by
      rw [harmonicSeq_succ]; push_cast; rfl
    have hh2 : harmonicSeq (K := K) (n + 2) = harmonicSeq (n + 1) + ((n : K) + 2)⁻¹ := by
      rw [harmonicSeq_succ (n + 1)]; congr 1; push_cast; ring
    have hh3 : harmonicSeq (K := K) (n + 3) = harmonicSeq (n + 2) + ((n : K) + 3)⁻¹ := by
      rw [harmonicSeq_succ (n + 2)]; congr 1; push_cast; ring
    have hC1 : catalanSeq (K := K) (n + 1) = (4 * (n : K) + 2) * catalanSeq n / ((n : K) + 2) :=
      (eq_div_iff hn2).mpr (by linear_combination hc1.symm)
    have hC2 : catalanSeq (K := K) (n + 2) =
        (4 * (n : K) + 6) * catalanSeq (n + 1) / ((n : K) + 3) :=
      (eq_div_iff hn3).mpr (by push_cast at hc2 ⊢; linear_combination hc2.symm)
    have hC3 : catalanSeq (K := K) (n + 3) =
        (4 * (n : K) + 10) * catalanSeq (n + 2) / ((n : K) + 4) :=
      (eq_div_iff hn4).mpr (by push_cast at hc3 ⊢; linear_combination hc3.symm)
    rw [Fin.sum_univ_four]
    change p0.eval (n : K) * c n + p1.eval (n : K) * c (n + 1) +
        p2.eval (n : K) * c (n + 2) + p3.eval (n : K) * c (n + 3) = 0
    simp only [c, p0, p1, p2, p3, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow]
    rw [hC3, hC2, hC1, hh3, hh2, hh1]
    field_simp [hn1, hn2, hn3, hn4]
    ring

/-- Explicit order-`2`, degree-`3` holonomic recurrence satisfied by `C_n * H_n`:
`4(3+2n)(1+2n)(n+1) d_n - 2(3+2n)^2(2+n) d_{n+1} + (2+n)^2(3+n) d_{n+2} = 0`. -/
theorem catalanMulHarmonicSeq_holonomic {K : Type*} [Field K] [CharZero K] :
    let d : ℕ → K := fun n ↦ catalanSeq n * harmonicSeq n
    let q0 : K[X] := 4 * (3 + 2 * Polynomial.X) * (1 + 2 * Polynomial.X) * (Polynomial.X + 1)
    let q1 : K[X] := -2 * (3 + 2 * Polynomial.X) ^ 2 * (2 + Polynomial.X)
    let q2 : K[X] := (2 + Polynomial.X) ^ 2 * (3 + Polynomial.X)
    IsStrictHolonomicRecurrence 2 3 ![q0, q1, q2] d := by
  intro d q0 q1 q2
  refine ⟨fun n ↦ ?_, fun i ↦ ?_, fun n ↦ ?_⟩
  · change q2.eval (n : K) ≠ 0
    simp only [q2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    refine mul_ne_zero (pow_ne_zero 2 ?_) ?_
    · exact_mod_cast (by omega : 2 + n ≠ 0)
    · exact_mod_cast (by omega : 3 + n ≠ 0)
  · fin_cases i
    · change q0.natDegree ≤ 3
      dsimp only [q0]; compute_degree!
    · change q1.natDegree ≤ 3
      dsimp only [q1]; compute_degree!
    · change q2.natDegree ≤ 3
      dsimp only [q2]; compute_degree!
  · have hcat : ∀ m : ℕ,
        (4 * (m : K) + 2) * catalanSeq m = ((m : K) + 2) * catalanSeq (m + 1) := by
      intro m
      have h1 := Nat.succ_mul_centralBinom_succ m
      rw [← succ_mul_catalan_eq_centralBinom m, ← succ_mul_catalan_eq_centralBinom (m + 1)] at h1
      have hcast : (4 * m + 2) * catalan m = (m + 2) * catalan (m + 1) := by nlinarith
      have h2 := congrArg (Nat.cast (R := K)) hcast
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, catalanSeq_apply] at h2 ⊢
      exact h2
    have hc1 := hcat n
    have hc2 := hcat (n + 1)
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have hn3 : ((n : K) + 3) ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
    have hh1 : harmonicSeq (K := K) (n + 1) = harmonicSeq n + ((n : K) + 1)⁻¹ := by
      rw [harmonicSeq_succ]; push_cast; rfl
    have hh2 : harmonicSeq (K := K) (n + 2) = harmonicSeq (n + 1) + ((n : K) + 2)⁻¹ := by
      rw [harmonicSeq_succ (n + 1)]; congr 1; push_cast; ring
    have hC1 : catalanSeq (K := K) (n + 1) = (4 * (n : K) + 2) * catalanSeq n / ((n : K) + 2) :=
      (eq_div_iff hn2).mpr (by linear_combination hc1.symm)
    have hC2 : catalanSeq (K := K) (n + 2) =
        (4 * (n : K) + 6) * catalanSeq (n + 1) / ((n : K) + 3) :=
      (eq_div_iff hn3).mpr (by push_cast at hc2 ⊢; linear_combination hc2.symm)
    rw [Fin.sum_univ_three]
    change q0.eval (n : K) * d n + q1.eval (n : K) * d (n + 1) + q2.eval (n : K) * d (n + 2) = 0
    simp only [d, q0, q1, q2, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    rw [hC2, hC1, hh2, hh1]
    field_simp [hn1, hn2, hn3]
    ring

end Papers.arxiv_2201_08035
