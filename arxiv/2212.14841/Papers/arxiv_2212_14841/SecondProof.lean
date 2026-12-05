module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horst Alzer, Semyon Yakubovich, "Identities
   for combinatorial sums involving trigonometric functions", arXiv:2212.14841,
   https://arxiv.org/abs/2212.14841. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Nat.ModEq
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2212_14841.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Combinatorial Trigonometric Sums: Second Proof and Integral Corollary

Formalizes the Chebyshev polynomial identities, trigonometric and finite arithmetic-progression
summation formulas, the Chebyshev polynomial proof of the main theorem for `A m n a` and `B m n a`,
the unified main theorem, the integral corollary for `C m n`, and concrete benchmark witnesses from
`arXiv:2212.14841`.

## Main declarations

* `Papers.arxiv_2212_14841.T_two_mul_add_one_real_sin`,
  `Papers.arxiv_2212_14841.cos_mul_U_two_mul_add_one_real_sin`:
  Chebyshev polynomial identities evaluated at `sin θ`.
* `Papers.arxiv_2212_14841.cos_odd_mul_arcsin_cos`,
  `Papers.arxiv_2212_14841.sin_two_mul_arcsin_cos`:
  trigonometric identities for multiple angles of `arcsin (cos θ)`.
* `Papers.arxiv_2212_14841.sum_sin_arithmetic`: finite sine sum along an arithmetic progression.
* `Papers.arxiv_2212_14841.sum_choose_even_pow_eq_S`,
  `Papers.arxiv_2212_14841.sum_choose_odd_pow_eq_S`,
  `Papers.arxiv_2212_14841.sum_choose_even_pow_eq_cos_arcsin_div`,
  `Papers.arxiv_2212_14841.sum_choose_odd_pow_eq_sin_arcsin_div`:
  polynomial and real trigonometric forms of the Prudnikov binomial identities.
* `Papers.arxiv_2212_14841.A_eq_sum_T_sin`,
  `Papers.arxiv_2212_14841.A_eq_neg_one_pow_mul_sum_sin`,
  `Papers.arxiv_2212_14841.B_eq_half_sum_cos_mul_U_sin`,
  `Papers.arxiv_2212_14841.B_eq_half_neg_one_pow_mul_sum_sin`:
  Chebyshev and trigonometric reductions of `A m n a` and `B m n a`.
* `Papers.arxiv_2212_14841.theorem_part_i_secondProof` through
  `Papers.arxiv_2212_14841.theorem_part_iv_secondProof`, and
  `Papers.arxiv_2212_14841.main_theorem_i` through `Papers.arxiv_2212_14841.main_theorem_iv`:
  the four parts of the main theorem via the Chebyshev polynomial method.
* `Papers.arxiv_2212_14841.integral_A_eq_C`, `Papers.arxiv_2212_14841.C_eq_of_modEq`,
  `Papers.arxiv_2212_14841.C_eq_zero_of_not_modEq`, `Papers.arxiv_2212_14841.C_eq_ite`:
  the integral relation between `A m n` and `C m n` and closed-form evaluation of `C m n`.
* `Papers.arxiv_2212_14841.A_one_three_eq`, `Papers.arxiv_2212_14841.A_one_two_eq`,
  `Papers.arxiv_2212_14841.B_zero_two_eq`, `Papers.arxiv_2212_14841.B_zero_three_eq`,
  `Papers.arxiv_2212_14841.C_one_three_eq`, `Papers.arxiv_2212_14841.C_one_two_eq`:
  concrete non-trivial instantiations covering all branches.

## Source correspondence

* `main.tex` (`arXiv:2212.14841`):
  - Section 3, equations `(3.1)`–`(3.10)` and the second proof of the main theorem.
  - Section 1, unified main theorem `(i)`–`(iv)` and integral corollary for $C_{m,n}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14841

open Finset Polynomial

/-! ### Chebyshev identities at sine -/

/-- The odd-index Chebyshev polynomial of the first kind evaluated at `Real.sin θ` satisfies
$T_{2n+1}(\sin \theta) = (-1)^n \sin((2n+1)\theta)$. -/
theorem T_two_mul_add_one_real_sin (n : ℕ) (θ : ℝ) :
    (Chebyshev.T ℝ (2 * n + 1 : ℕ)).eval (Real.sin θ) =
      (-1 : ℝ) ^ n * Real.sin ((2 * n + 1 : ℕ) * θ) := by
  rw [← Real.cos_pi_div_two_sub θ, Chebyshev.T_real_cos]
  have h : (((2 * n + 1 : ℕ) : ℤ) : ℝ) * (Real.pi / 2 - θ) =
      (Real.pi / 2 - ((2 * n + 1 : ℕ) : ℝ) * θ) + (n : ℝ) * Real.pi := by
    push_cast
    ring
  rw [h, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub]

/-- The odd-index Chebyshev polynomial of the second kind evaluated at `Real.sin θ` satisfies
$\cos \theta \cdot U_{2n+1}(\sin \theta) = (-1)^n \sin(2(n+1)\theta)$. -/
theorem cos_mul_U_two_mul_add_one_real_sin (n : ℕ) (θ : ℝ) :
    Real.cos θ * (Chebyshev.U ℝ (2 * n + 1 : ℕ)).eval (Real.sin θ) =
      (-1 : ℝ) ^ n * Real.sin (2 * (n + 1 : ℕ) * θ) := by
  rw [← Real.sin_pi_div_two_sub θ, ← Real.cos_pi_div_two_sub θ, mul_comm, Chebyshev.U_real_cos]
  have h : ((((2 * n + 1 : ℕ) : ℤ) : ℝ) + 1) * (Real.pi / 2 - θ) =
      ((n + 1 : ℕ) : ℝ) * Real.pi - 2 * ((n + 1 : ℕ) : ℝ) * θ := by
    push_cast
    ring
  rw [h, Real.sin_nat_mul_pi_sub]
  simp only [pow_succ, mul_neg, neg_mul, neg_neg]
  push_cast
  ring

/-! ### Trigonometric identities for `arcsin (cos θ)` and finite sine sums -/

private lemma sin_nat_mul_toReal (m : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * (θ : Real.Angle).toReal) = Real.sin ((m : ℝ) * θ) := by
  rw [← Real.Angle.sin_coe, Real.Angle.natCast_mul_eq_nsmul, Real.Angle.coe_toReal,
    ← Real.Angle.natCast_mul_eq_nsmul, Real.Angle.sin_coe]

/-- Odd multiple-angle cosine of `Real.arcsin (Real.cos θ)`:
$\cos((2n+1)\arcsin(\cos \theta)) = (-1)^n \mathrm{sign}(\sin \theta) \sin((2n+1)\theta)$. -/
theorem cos_odd_mul_arcsin_cos (n : ℕ) (θ : ℝ) :
    Real.cos ((2 * n + 1 : ℕ) * Real.arcsin (Real.cos θ)) =
      (-1 : ℝ) ^ n * Real.sign (Real.sin θ) * Real.sin ((2 * n + 1 : ℕ) * θ) := by
  by_cases hsin : Real.sin θ = 0
  · simp only [hsin, Real.sign_zero, mul_zero, zero_mul]
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with hc | hc
    · rw [hc, Real.arcsin_one]
      have h : ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (n : ℝ) * Real.pi := by
        push_cast; ring
      rw [h, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    · rw [hc, Real.arcsin_neg_one, mul_neg, Real.cos_neg]
      have h : ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (n : ℝ) * Real.pi := by
        push_cast; ring
      rw [h, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  · set φ := (θ : Real.Angle).toReal
    have hmem : φ ∈ Set.Ioc (-Real.pi) Real.pi := Real.Angle.toReal_mem_Ioc _
    have hsinφ : Real.sin φ = Real.sin θ := Real.Angle.sin_toReal (θ : Real.Angle)
    have hcosφ : Real.cos φ = Real.cos θ := Real.Angle.cos_toReal (θ : Real.Angle)
    have hφ_ne_pi : φ ≠ Real.pi := fun h ↦ by
      apply hsin
      rw [← hsinφ, h, Real.sin_pi]
    rcases lt_trichotomy φ 0 with hneg | hzero | hpos
    · have hsgn : Real.sign (Real.sin θ) = -1 :=
        Real.sign_of_neg (hsinφ ▸ Real.sin_neg_of_neg_of_neg_pi_lt hneg hmem.1)
      have harc : Real.arcsin (Real.cos θ) = Real.pi / 2 + φ := by
        rw [← hcosφ, ← Real.cos_neg φ, ← Real.sin_pi_div_two_sub (-φ), sub_neg_eq_add]
        exact Real.arcsin_sin (by linarith [hmem.1]) (by linarith)
      have harg : ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2 + φ) =
          (((2 * n + 1 : ℕ) : ℝ) * φ + Real.pi / 2) + (n : ℝ) * Real.pi := by
        push_cast; ring
      rw [harc, harg, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two,
        sin_nat_mul_toReal, hsgn]
      ring
    · exfalso
      apply hsin
      rw [← hsinφ, hzero, Real.sin_zero]
    · have hlt : φ < Real.pi := lt_of_le_of_ne hmem.2 hφ_ne_pi
      have hsgn : Real.sign (Real.sin θ) = 1 :=
        Real.sign_of_pos (hsinφ ▸ Real.sin_pos_of_pos_of_lt_pi hpos hlt)
      have harc : Real.arcsin (Real.cos θ) = Real.pi / 2 - φ := by
        rw [← hcosφ, ← Real.sin_pi_div_two_sub φ]
        exact Real.arcsin_sin (by linarith) (by linarith)
      have harg : ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2 - φ) =
          (Real.pi / 2 - ((2 * n + 1 : ℕ) : ℝ) * φ) + (n : ℝ) * Real.pi := by
        push_cast; ring
      rw [harc, harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub,
        sin_nat_mul_toReal, hsgn]
      ring

/-- Even multiple-angle sine of `Real.arcsin (Real.cos θ)`:
$\sin(2n \arcsin(\cos \theta)) = (-1)^{n+1} \mathrm{sign}(\sin \theta) \sin(2n\theta)$. -/
theorem sin_two_mul_arcsin_cos (n : ℕ) (θ : ℝ) :
    Real.sin ((2 * n : ℕ) * Real.arcsin (Real.cos θ)) =
      (-1 : ℝ) ^ (n + 1) * Real.sign (Real.sin θ) * Real.sin ((2 * n : ℕ) * θ) := by
  by_cases hsin : Real.sin θ = 0
  · simp only [hsin, Real.sign_zero, mul_zero, zero_mul]
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with hc | hc
    · rw [hc, Real.arcsin_one]
      have h : ((2 * n : ℕ) : ℝ) * (Real.pi / 2) = (n : ℝ) * Real.pi := by push_cast; ring
      rw [h, Real.sin_nat_mul_pi]
    · rw [hc, Real.arcsin_neg_one, mul_neg, Real.sin_neg]
      have h : ((2 * n : ℕ) : ℝ) * (Real.pi / 2) = (n : ℝ) * Real.pi := by push_cast; ring
      rw [h, Real.sin_nat_mul_pi, neg_zero]
  · set φ := (θ : Real.Angle).toReal
    have hmem : φ ∈ Set.Ioc (-Real.pi) Real.pi := Real.Angle.toReal_mem_Ioc _
    have hsinφ : Real.sin φ = Real.sin θ := Real.Angle.sin_toReal (θ : Real.Angle)
    have hcosφ : Real.cos φ = Real.cos θ := Real.Angle.cos_toReal (θ : Real.Angle)
    have hφ_ne_pi : φ ≠ Real.pi := fun h ↦ by
      apply hsin
      rw [← hsinφ, h, Real.sin_pi]
    rcases lt_trichotomy φ 0 with hneg | hzero | hpos
    · have hsgn : Real.sign (Real.sin θ) = -1 :=
        Real.sign_of_neg (hsinφ ▸ Real.sin_neg_of_neg_of_neg_pi_lt hneg hmem.1)
      have harc : Real.arcsin (Real.cos θ) = Real.pi / 2 + φ := by
        rw [← hcosφ, ← Real.cos_neg φ, ← Real.sin_pi_div_two_sub (-φ), sub_neg_eq_add]
        exact Real.arcsin_sin (by linarith [hmem.1]) (by linarith)
      have harg : ((2 * n : ℕ) : ℝ) * (Real.pi / 2 + φ) =
          ((2 * n : ℕ) : ℝ) * φ + (n : ℝ) * Real.pi := by
        push_cast; ring
      rw [harc, harg, Real.sin_add_nat_mul_pi, sin_nat_mul_toReal, hsgn, pow_succ]
      ring
    · exfalso
      apply hsin
      rw [← hsinφ, hzero, Real.sin_zero]
    · have hlt : φ < Real.pi := lt_of_le_of_ne hmem.2 hφ_ne_pi
      have hsgn : Real.sign (Real.sin θ) = 1 :=
        Real.sign_of_pos (hsinφ ▸ Real.sin_pos_of_pos_of_lt_pi hpos hlt)
      have harc : Real.arcsin (Real.cos θ) = Real.pi / 2 - φ := by
        rw [← hcosφ, ← Real.sin_pi_div_two_sub φ]
        exact Real.arcsin_sin (by linarith) (by linarith)
      have harg : ((2 * n : ℕ) : ℝ) * (Real.pi / 2 - φ) =
          (n : ℝ) * Real.pi - ((2 * n : ℕ) : ℝ) * φ := by
        push_cast; ring
      rw [harc, harg, Real.sin_nat_mul_pi_sub, sin_nat_mul_toReal, hsgn, pow_succ]
      ring

/-- Finite summation formula for sine along an arithmetic progression: for `Real.sin (z / 2) ≠ 0`,
$\sum_{k=0}^N \sin(y + k z) = \frac{\sin(y + N z / 2) \sin((N+1) z / 2)}{\sin(z / 2)}$. -/
theorem sum_sin_arithmetic (N : ℕ) (y z : ℝ) (hz : Real.sin (z / 2) ≠ 0) :
    ∑ k ∈ range (N + 1), Real.sin (y + k * z) =
      Real.sin (y + N * z / 2) * Real.sin ((N + 1) * z / 2) / Real.sin (z / 2) := by
  have h := Real.sin_mul_sum_sin (N + 1) z y
  have hsum : ∑ k ∈ range (N + 1), Real.sin (y + k * z) =
      ∑ k ∈ range (N + 1), Real.sin (z * k + y) := by
    refine sum_congr rfl fun k _ ↦ ?_
    ring_nf
  rw [hsum]
  apply (eq_div_iff hz).mpr
  rw [mul_comm _ (Real.sin (z / 2)), h]
  have ha : ((N + 1 : ℕ) : ℝ) * z / 2 = (N + 1) * z / 2 := by push_cast; rfl
  have hb : (((N + 1 : ℕ) : ℝ) - 1) * z / 2 + y = y + N * z / 2 := by push_cast; ring
  rw [ha, hb, mul_comm]

/-! ### Prudnikov binomial identities via Chebyshev polynomials -/

private noncomputable def chebyshevEvenSum (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ j ∈ range (m + 1),
    (-1 : R[X]) ^ j * ((m + j).choose (2 * j) : R[X]) * X ^ (2 * j)

private noncomputable def chebyshevOddSum (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ j ∈ range (m + 1),
    (-1 : R[X]) ^ j * ((m + j + 1).choose (2 * j + 1) : R[X]) * X ^ (2 * j + 1)

private theorem chebyshevOddSum_succ (R : Type*) [CommRing R] (k : ℕ) :
    chebyshevOddSum R (k + 1) = X * chebyshevEvenSum R (k + 1) + chebyshevOddSum R k := by
  rw [chebyshevOddSum, chebyshevEvenSum, chebyshevOddSum]
  have hzero : (k + (k + 1) + 1).choose (2 * (k + 1) + 1) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  have hext : ∑ j ∈ range (k + 1),
      (-1 : R[X]) ^ j * ((k + j + 1).choose (2 * j + 1) : R[X]) * X ^ (2 * j + 1) =
      ∑ j ∈ range (k + 2),
        (-1 : R[X]) ^ j * ((k + j + 1).choose (2 * j + 1) : R[X]) * X ^ (2 * j + 1) := by
    symm
    rw [sum_range_succ, hzero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [hext, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hc : (k + 1 + j + 1).choose (2 * j + 1) =
      (k + j + 1).choose (2 * j) + (k + j + 1).choose (2 * j + 1) := by
    rw [show k + 1 + j + 1 = (k + j + 1) + 1 by omega,
      show 2 * j + 1 = (2 * j).succ by rfl, Nat.choose_succ_succ]
  rw [hc]
  push_cast
  have hpow : X * ((-1 : R[X]) ^ j * ((k + 1 + j).choose (2 * j) : R[X]) * X ^ (2 * j)) =
      (-1 : R[X]) ^ j * ((k + j + 1).choose (2 * j) : R[X]) * X ^ (2 * j + 1) := by
    rw [show k + 1 + j = k + j + 1 by omega, pow_succ]
    ring
  rw [hpow]
  ring

private theorem chebyshevEvenSum_succ (R : Type*) [CommRing R] (k : ℕ) :
    chebyshevEvenSum R (k + 1) = chebyshevEvenSum R k - X * chebyshevOddSum R k := by
  apply eq_sub_of_add_eq
  have hL : chebyshevEvenSum R (k + 1) =
      1 + ∑ i ∈ range (k + 1), (-1 : R[X]) ^ (i + 1) *
        ((k + 1 + (i + 1)).choose (2 * (i + 1)) : R[X]) * X ^ (2 * (i + 1)) := by
    rw [chebyshevEvenSum, sum_range_succ']
    simp [add_comm]
  have hR : chebyshevEvenSum R k =
      1 + ∑ i ∈ range (k + 1), (-1 : R[X]) ^ (i + 1) *
        ((k + (i + 1)).choose (2 * (i + 1)) : R[X]) * X ^ (2 * (i + 1)) := by
    have hzero : (k + (k + 1)).choose (2 * (k + 1)) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have hext : chebyshevEvenSum R k = ∑ j ∈ range (k + 2),
        (-1 : R[X]) ^ j * ((k + j).choose (2 * j) : R[X]) * X ^ (2 * j) := by
      symm
      rw [sum_range_succ, hzero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rfl
    rw [hext, sum_range_succ']
    simp [add_comm]
  rw [hL, hR, chebyshevOddSum, mul_sum, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hc : (k + 1 + (i + 1)).choose (2 * (i + 1)) =
      (k + (i + 1)).choose (2 * (i + 1)) + (k + (i + 1)).choose (2 * i + 1) := by
    rw [show k + 1 + (i + 1) = (k + (i + 1)) + 1 by omega,
      show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
  rw [hc]
  push_cast
  rw [show k + i + 1 = k + (i + 1) by omega]
  have hpow : (X : R[X]) ^ (2 * (i + 1)) = X * X ^ (2 * i + 1) := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, pow_succ']
  rw [hpow, pow_succ]
  ring

private theorem chebyshev_even_odd_sum_eq_S (R : Type*) [CommRing R] (m : ℕ) :
    chebyshevEvenSum R m = (-1 : R[X]) ^ m * Chebyshev.S R (2 * m) ∧
      chebyshevOddSum R m = (-1 : R[X]) ^ m * Chebyshev.S R (2 * m + 1) := by
  induction m with
  | zero =>
    simp [chebyshevEvenSum, chebyshevOddSum]
  | succ k ih =>
    have heven : chebyshevEvenSum R (k + 1) =
        (-1 : R[X]) ^ (k + 1) * Chebyshev.S R (2 * (k + 1)) := by
      rw [chebyshevEvenSum_succ, ih.1, ih.2]
      have hS := Chebyshev.S_add_two R (2 * k)
      rw [show (2 * ((k : ℤ) + 1) : ℤ) = 2 * (k : ℤ) + 2 by ring, hS, pow_succ]
      ring
    refine ⟨heven, ?_⟩
    rw [chebyshevOddSum_succ, heven, ih.2]
    have hS := Chebyshev.S_add_two R (2 * k + 1)
    rw [show (2 * ((k + 1 : ℕ) : ℤ) + 1 : ℤ) = (2 * (k : ℤ) + 1) + 2 by push_cast; ring,
      show (2 * ((k : ℤ) + 1) : ℤ) = (2 * (k : ℤ) + 1) + 1 by ring, hS, pow_succ]
    ring

/-- Polynomial identity expressing the alternating binomial sum of even powers in terms of the
rescaled Chebyshev polynomial `Chebyshev.S R (2 * m)`. -/
theorem sum_choose_even_pow_eq_S (R : Type*) [CommRing R] (m : ℕ) :
    ∑ j ∈ range (m + 1),
      (-1 : R[X]) ^ j * ((m + j).choose (2 * j) : R[X]) * X ^ (2 * j) =
        (-1 : R[X]) ^ m * Chebyshev.S R (2 * m) :=
  (chebyshev_even_odd_sum_eq_S R m).1

/-- Polynomial identity expressing the alternating binomial sum of odd powers in terms of the
rescaled Chebyshev polynomial `Chebyshev.S R (2 * m + 1)`. -/
theorem sum_choose_odd_pow_eq_S (R : Type*) [CommRing R] (m : ℕ) :
    ∑ j ∈ range (m + 1),
      (-1 : R[X]) ^ j * ((m + j + 1).choose (2 * j + 1) : R[X]) * X ^ (2 * j + 1) =
        (-1 : R[X]) ^ m * Chebyshev.S R (2 * m + 1) :=
  (chebyshev_even_odd_sum_eq_S R m).2

/-- Real trigonometric evaluation of the alternating binomial sum of even powers on `(-2, 2)`:
$\sum_{j=0}^m (-1)^j \binom{m+j}{2j} x^{2j} =
\frac{\cos((2m+1)\arcsin(x/2))}{\cos(\arcsin(x/2))}$. -/
theorem sum_choose_even_pow_eq_cos_arcsin_div {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) (m : ℕ) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) * x ^ (2 * j) =
      Real.cos ((2 * m + 1 : ℕ) * Real.arcsin (x / 2)) / Real.cos (Real.arcsin (x / 2)) := by
  set α := Real.arcsin (x / 2)
  have hα_mem : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr (by linarith [hx.1]),
      Real.arcsin_lt_pi_div_two.mpr (by linarith [hx.2])⟩
  have hcosα_ne : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo hα_mem).ne'
  have hx_eq : x = 2 * Real.cos (Real.pi / 2 - α) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  have heval := congrArg (eval x) (sum_choose_even_pow_eq_S ℝ m)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X,
    ← C_eq_natCast] at heval
  apply (eq_div_iff hcosα_ne).mpr
  rw [heval, hx_eq, ← Real.sin_pi_div_two_sub α, mul_assoc, Chebyshev.S_two_mul_real_cos]
  have harg : (((2 * (m : ℤ) : ℤ) : ℝ) + 1) * (Real.pi / 2 - α) =
      (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * α) + (m : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, ← mul_assoc, ← sq,
    ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Real trigonometric evaluation of the alternating binomial sum of odd powers on `(-2, 2)`:
$\sum_{j=0}^m (-1)^j \binom{m+j+1}{2j+1} x^{2j+1} =
\frac{\sin(2(m+1)\arcsin(x/2))}{\cos(\arcsin(x/2))}$. -/
theorem sum_choose_odd_pow_eq_sin_arcsin_div {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) (m : ℕ) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) * x ^ (2 * j + 1) =
      Real.sin (2 * (m + 1 : ℕ) * Real.arcsin (x / 2)) / Real.cos (Real.arcsin (x / 2)) := by
  set α := Real.arcsin (x / 2)
  have hα_mem : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr (by linarith [hx.1]),
      Real.arcsin_lt_pi_div_two.mpr (by linarith [hx.2])⟩
  have hcosα_ne : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo hα_mem).ne'
  have hx_eq : x = 2 * Real.cos (Real.pi / 2 - α) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  have heval := congrArg (eval x) (sum_choose_odd_pow_eq_S ℝ m)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X,
    ← C_eq_natCast] at heval
  apply (eq_div_iff hcosα_ne).mpr
  rw [heval, hx_eq, ← Real.sin_pi_div_two_sub α, mul_assoc, Chebyshev.S_two_mul_real_cos]
  have harg : (((2 * (m : ℤ) + 1 : ℤ) : ℝ) + 1) * (Real.pi / 2 - α) =
      ((m + 1 : ℕ) : ℝ) * Real.pi - 2 * ((m + 1 : ℕ) : ℝ) * α := by
    push_cast; ring
  rw [harg, Real.sin_nat_mul_pi_sub, pow_succ]
  calc
    (-1 : ℝ) ^ m * -((-1 : ℝ) ^ m * (-1) * Real.sin (2 * (m + 1 : ℕ) * α))
      = ((-1 : ℝ) ^ m) ^ 2 * Real.sin (2 * (m + 1 : ℕ) * α) := by ring
    _ = Real.sin (2 * (m + 1 : ℕ) * α) := by
      rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Reductions of `A` and `B` and the second proof of the main theorem -/

/-- Trigonometric quotient reduction for odd Chebyshev polynomials of the first kind when
$\sin \theta \neq 0$. -/
theorem cos_odd_arcsin_cos_div_eq_T_div_sin (m : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Real.cos ((2 * m + 1 : ℕ) * Real.arcsin (Real.cos θ)) /
        Real.cos (Real.arcsin (Real.cos θ)) =
      (Chebyshev.T ℝ (2 * m + 1 : ℕ)).eval (Real.sin θ) / Real.sin θ := by
  have hnum := cos_odd_mul_arcsin_cos m θ
  have hden := cos_odd_mul_arcsin_cos 0 θ
  simp only [mul_zero, zero_add, Nat.cast_one, one_mul, pow_zero] at hden
  have hsgn_ne : Real.sign (Real.sin θ) ≠ 0 := mt Real.sign_eq_zero_iff.mp hθ
  rw [hnum, hden, T_two_mul_add_one_real_sin]
  field_simp [hθ, hsgn_ne]

private lemma sum_choose_even_sin_cos_eq (m : ℕ) (θ : ℝ) :
    ∑ j ∈ range (m + 1), (-4 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) *
        (Real.sin θ * Real.cos θ ^ (2 * j)) =
      (-1 : ℝ) ^ m * Real.sin ((2 * m + 1 : ℕ) * θ) := by
  have heval := congrArg (eval (2 * Real.cos θ)) (sum_choose_even_pow_eq_S ℝ m)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X,
    ← C_eq_natCast] at heval
  have hlhs : ∑ j ∈ range (m + 1), (-4 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) *
      (Real.sin θ * Real.cos θ ^ (2 * j)) =
      Real.sin θ * ∑ j ∈ range (m + 1),
        (-1 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) * (2 * Real.cos θ) ^ (2 * j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (-4 : ℝ) ^ j = (-1 : ℝ) ^ j * (4 : ℝ) ^ j by rw [← mul_pow]; norm_num]
    ring
  rw [hlhs, heval]
  calc
    Real.sin θ * ((-1 : ℝ) ^ m * (Chebyshev.S ℝ (2 * m)).eval (2 * Real.cos θ))
      = (-1 : ℝ) ^ m * ((Chebyshev.S ℝ (2 * m)).eval (2 * Real.cos θ) * Real.sin θ) := by ring
    _ = (-1 : ℝ) ^ m * Real.sin ((2 * m + 1 : ℕ) * θ) := by
      rw [Chebyshev.S_two_mul_real_cos]
      push_cast
      rfl

/-- Reduction of `A m n a` to a sum of odd Chebyshev polynomials of the first kind:
$A_{m,n}(a) = \sum_{k=0}^{n-1} T_{2m+1}(\sin(a + 2k\pi/n))$. -/
theorem A_eq_sum_T_sin (m n : ℕ) (a : ℝ) :
    A m n a =
      ∑ k ∈ range n,
        (Chebyshev.T ℝ (2 * m + 1 : ℕ)).eval (Real.sin (a + 2 * (k : ℝ) * Real.pi / n)) := by
  rw [A_def]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_choose_even_sin_cos_eq, T_two_mul_add_one_real_sin]

/-- Trigonometric reduction of `A m n a`:
$A_{m,n}(a) = (-1)^m \sum_{k=0}^{n-1} \sin((2m+1)(a + 2k\pi/n))$. -/
theorem A_eq_neg_one_pow_mul_sum_sin (m n : ℕ) (a : ℝ) :
    A m n a =
      (-1 : ℝ) ^ m *
        ∑ k ∈ range n, Real.sin ((2 * m + 1 : ℕ) * (a + 2 * (k : ℝ) * Real.pi / n)) := by
  rw [A_eq_sum_T_sin, mul_sum]
  refine sum_congr rfl fun k _ ↦ T_two_mul_add_one_real_sin m _

/-- Trigonometric quotient reduction for odd Chebyshev polynomials of the second kind when
$\sin \theta \neq 0$. -/
theorem sin_even_arcsin_cos_div_eq_cos_mul_U_div_sin (m : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Real.sin (2 * (m + 1 : ℕ) * Real.arcsin (Real.cos θ)) /
        Real.cos (Real.arcsin (Real.cos θ)) =
      Real.cos θ * (Chebyshev.U ℝ (2 * m + 1 : ℕ)).eval (Real.sin θ) / Real.sin θ := by
  have hnum := sin_two_mul_arcsin_cos (m + 1) θ
  have hden := cos_odd_mul_arcsin_cos 0 θ
  simp only [mul_zero, zero_add, Nat.cast_one, one_mul, pow_zero] at hden
  have hsgn_ne : Real.sign (Real.sin θ) ≠ 0 := mt Real.sign_eq_zero_iff.mp hθ
  rw [cos_mul_U_two_mul_add_one_real_sin]
  push_cast at hnum ⊢
  rw [hnum, hden]
  have hneg : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by
    rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  rw [hneg]
  field_simp [hθ, hsgn_ne]

private lemma sum_choose_odd_sin_cos_eq (m : ℕ) (θ : ℝ) :
    ∑ j ∈ range (m + 1), (-4 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) *
        (Real.sin θ * Real.cos θ ^ (2 * j + 1)) =
      (-1 : ℝ) ^ m / 2 * Real.sin (2 * (m + 1 : ℕ) * θ) := by
  have heval := congrArg (eval (2 * Real.cos θ)) (sum_choose_odd_pow_eq_S ℝ m)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X,
    ← C_eq_natCast] at heval
  have hlhs : ∑ j ∈ range (m + 1), (-4 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) *
      (Real.sin θ * Real.cos θ ^ (2 * j + 1)) =
      (1 / 2 : ℝ) * Real.sin θ * ∑ j ∈ range (m + 1),
        (-1 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) *
          (2 * Real.cos θ) ^ (2 * j + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, pow_succ (2 : ℝ), pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (-4 : ℝ) ^ j = (-1 : ℝ) ^ j * (4 : ℝ) ^ j by rw [← mul_pow]; norm_num]
    ring
  rw [hlhs, heval]
  calc
    (1 / 2 : ℝ) * Real.sin θ *
        ((-1 : ℝ) ^ m * (Chebyshev.S ℝ (2 * m + 1)).eval (2 * Real.cos θ))
      = (-1 : ℝ) ^ m / 2 *
          ((Chebyshev.S ℝ (2 * m + 1)).eval (2 * Real.cos θ) * Real.sin θ) := by ring
    _ = (-1 : ℝ) ^ m / 2 * Real.sin (2 * (m + 1 : ℕ) * θ) := by
      rw [Chebyshev.S_two_mul_real_cos]
      push_cast
      ring_nf

/-- Reduction of `B m n a` to a sum involving odd Chebyshev polynomials of the second kind:
$B_{m,n}(a) = \frac{1}{2} \sum_{k=0}^{n-1} \cos(a + 2k\pi/n) U_{2m+1}(\sin(a + 2k\pi/n))$. -/
theorem B_eq_half_sum_cos_mul_U_sin (m n : ℕ) (a : ℝ) :
    B m n a =
      (1 / 2 : ℝ) *
        ∑ k ∈ range n,
          Real.cos (a + 2 * (k : ℝ) * Real.pi / n) *
            (Chebyshev.U ℝ (2 * m + 1 : ℕ)).eval
              (Real.sin (a + 2 * (k : ℝ) * Real.pi / n)) := by
  rw [B_def]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_choose_odd_sin_cos_eq, cos_mul_U_two_mul_add_one_real_sin]
  ring

/-- Trigonometric reduction of `B m n a`:
$B_{m,n}(a) = \frac{(-1)^m}{2} \sum_{k=0}^{n-1} \sin(2(m+1)(a + 2k\pi/n))$. -/
theorem B_eq_half_neg_one_pow_mul_sum_sin (m n : ℕ) (a : ℝ) :
    B m n a =
      (-1 : ℝ) ^ m / 2 *
        ∑ k ∈ range n, Real.sin (2 * (m + 1 : ℕ) * (a + 2 * (k : ℝ) * Real.pi / n)) := by
  rw [B_eq_half_sum_cos_mul_U_sin, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cos_mul_U_two_mul_add_one_real_sin]
  ring

private lemma sum_sin_shift_of_modEq {p n : ℕ} (hn : 1 ≤ n) (a : ℝ) (h : p ≡ 0 [MOD n]) :
    ∑ k ∈ range n, Real.sin ((p : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n)) =
      (n : ℝ) * Real.sin ((p : ℝ) * a) := by
  obtain ⟨r, hr⟩ := Nat.modEq_zero_iff_dvd.mp h
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k ∈ range n,
      Real.sin ((p : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n)) = Real.sin ((p : ℝ) * a) := by
    intro k _
    have hp : (p : ℝ) = (n : ℝ) * (r : ℝ) := by exact_mod_cast hr
    have harg : (p : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n) =
        (p : ℝ) * a + ((r * k : ℕ) : ℝ) * (2 * Real.pi) := by
      calc
        (p : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n)
          = (p : ℝ) * a + ((n : ℝ) * (r : ℝ)) * (2 * (k : ℝ) * Real.pi / n) := by
            rw [mul_add, hp]
        _ = (p : ℝ) * a + ((r * k : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast; field_simp [hn_ne]
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]

private lemma sum_sin_shift_of_not_modEq {p n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (h : ¬ (p ≡ 0 [MOD n])) :
    ∑ k ∈ range n, Real.sin ((p : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n)) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set y : ℝ := (p : ℝ) * a
  set z : ℝ := (p : ℝ) * (2 * Real.pi / n)
  have hz : Real.sin (z / 2) ≠ 0 := by
    intro hsin
    obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq_real : (q : ℝ) * (n : ℝ) = (p : ℝ) := by
      have hdiv : (q : ℝ) * Real.pi = (p : ℝ) * Real.pi / n := by
        simpa [z, mul_div_assoc] using hq
      have hmul : (q : ℝ) * (n : ℝ) * Real.pi = (p : ℝ) * Real.pi := by
        calc
          (q : ℝ) * (n : ℝ) * Real.pi = ((q : ℝ) * Real.pi) * n := by ring
          _ = ((p : ℝ) * Real.pi / n) * n := by rw [hdiv]
          _ = (p : ℝ) * Real.pi := div_mul_cancel₀ _ hn_ne
      exact mul_right_cancel₀ hpi hmul
    have hq_int : q * (n : ℤ) = (p : ℤ) := by exact_mod_cast hq_real
    have hdvd_int : (n : ℤ) ∣ (p : ℤ) := ⟨q, by linarith⟩
    exact h (Nat.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mp hdvd_int))
  have hrange : range n = range ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
  have hsum : ∑ k ∈ range ((n - 1) + 1), Real.sin ((p : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n)) =
      ∑ k ∈ range ((n - 1) + 1), Real.sin (y + k * z) := by
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [y, z]
    ring_nf
  rw [hrange, hsum, sum_sin_arithmetic (n - 1) y z hz]
  have htop : (((n - 1 : ℕ) + 1 : ℝ) * z / 2) = (p : ℝ) * Real.pi := by
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [hn1]
    dsimp only [z]
    field_simp [hn_ne]
  rw [htop, Real.sin_nat_mul_pi, mul_zero, zero_div]

/-- Chebyshev polynomial proof of the closed-form evaluation of `A m n a`: if `1 ≤ n` and
`2 * m + 1 ≡ 0 [MOD n]`, then $A_{m,n}(a) = (-1)^m n \sin((2m+1)a)$. -/
theorem theorem_part_i_secondProof (m n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (h : 2 * m + 1 ≡ 0 [MOD n]) :
    A m n a = (-1 : ℝ) ^ m * n * Real.sin ((2 * m + 1 : ℕ) * a) := by
  rw [A_eq_neg_one_pow_mul_sum_sin, sum_sin_shift_of_modEq hn a h, mul_assoc]

/-- Chebyshev polynomial proof of the vanishing of `A m n a`: if `1 ≤ n` and
`¬ (2 * m + 1 ≡ 0 [MOD n])`, then $A_{m,n}(a) = 0$. -/
theorem theorem_part_ii_secondProof (m n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (h : ¬ (2 * m + 1 ≡ 0 [MOD n])) :
    A m n a = 0 := by
  rw [A_eq_neg_one_pow_mul_sum_sin, sum_sin_shift_of_not_modEq hn a h, mul_zero]

/-- Chebyshev polynomial proof of the closed-form evaluation of `B m n a`: if `1 ≤ n` and
`2 * (m + 1) ≡ 0 [MOD n]`, then $B_{m,n}(a) = (-1)^m \frac{n}{2} \sin(2(m+1)a)$. -/
theorem theorem_part_iii_secondProof (m n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (h : 2 * (m + 1) ≡ 0 [MOD n]) :
    B m n a = (-1 : ℝ) ^ m * (n / 2) * Real.sin (2 * (m + 1 : ℕ) * a) := by
  rw [B_eq_half_neg_one_pow_mul_sum_sin]
  have hsum := sum_sin_shift_of_modEq hn a h
  push_cast at hsum ⊢
  rw [hsum]
  ring

/-- Chebyshev polynomial proof of the vanishing of `B m n a`: if `1 ≤ n` and
`¬ (2 * (m + 1) ≡ 0 [MOD n])`, then $B_{m,n}(a) = 0$. -/
theorem theorem_part_iv_secondProof (m n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (h : ¬ (2 * (m + 1) ≡ 0 [MOD n])) :
    B m n a = 0 := by
  rw [B_eq_half_neg_one_pow_mul_sum_sin]
  have hsum := sum_sin_shift_of_not_modEq hn a h
  push_cast at hsum ⊢
  rw [hsum, mul_zero]

/-! ### Unified main theorem -/

/-- Closed-form evaluation of `A m n a` when `1 ≤ n` and $2m + 1 \equiv 0 \pmod{n}$:
$A_{m,n}(a) = (-1)^m n \sin((2m+1)a)$. -/
theorem main_theorem_i (m n : ℕ) (hn : 1 ≤ n) (a : ℝ) (h : 2 * m + 1 ≡ 0 [MOD n]) :
    A m n a = (-1 : ℝ) ^ m * n * Real.sin ((2 * m + 1 : ℕ) * a) :=
  theorem_part_i_secondProof m n hn a h

/-- Vanishing of `A m n a` when `1 ≤ n` and $2m + 1 \not\equiv 0 \pmod{n}$. -/
theorem main_theorem_ii (m n : ℕ) (hn : 1 ≤ n) (a : ℝ) (h : ¬ (2 * m + 1 ≡ 0 [MOD n])) :
    A m n a = 0 :=
  theorem_part_ii_secondProof m n hn a h

/-- Closed-form evaluation of `B m n a` when `1 ≤ n` and $2(m + 1) \equiv 0 \pmod{n}$:
$B_{m,n}(a) = (-1)^m \frac{n}{2} \sin(2(m+1)a)$. -/
theorem main_theorem_iii (m n : ℕ) (hn : 1 ≤ n) (a : ℝ) (h : 2 * (m + 1) ≡ 0 [MOD n]) :
    B m n a = (-1 : ℝ) ^ m * (n / 2) * Real.sin (2 * (m + 1 : ℕ) * a) :=
  theorem_part_iii_secondProof m n hn a h

/-- Vanishing of `B m n a` when `1 ≤ n` and $2(m + 1) \not\equiv 0 \pmod{n}$. -/
theorem main_theorem_iv (m n : ℕ) (hn : 1 ≤ n) (a : ℝ) (h : ¬ (2 * (m + 1) ≡ 0 [MOD n])) :
    B m n a = 0 :=
  theorem_part_iv_secondProof m n hn a h

/-! ### Integral corollary for `C_{m,n}` -/

private lemma integral_sin_mul_cos_pow (j : ℕ) (θ : ℝ) :
    ∫ a in (0 : ℝ)..(Real.pi / 2), Real.sin (a + θ) * Real.cos (a + θ) ^ (2 * j) =
      (Real.sin θ ^ (2 * j + 1) + Real.cos θ ^ (2 * j + 1)) / (2 * (j : ℝ) + 1) := by
  have hden : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ -(Real.cos (x + θ) ^ (2 * j + 1)) / (2 * (j : ℝ) + 1))
        (Real.sin (a + θ) * Real.cos (a + θ) ^ (2 * j)) a := by
    intro a _
    have h1 : HasDerivAt (fun x : ℝ ↦ x + θ) 1 a := (hasDerivAt_id a).add_const θ
    have h2 := h1.cos
    have h3 := h2.fun_pow (2 * j + 1)
    convert (h3.neg).div_const (2 * (j : ℝ) + 1) using 1
    simp only [add_tsub_cancel_right, mul_one]
    push_cast
    field_simp [hden]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin (x + θ) * Real.cos (x + θ) ^ (2 * j))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_add,
    add_comm (Real.pi / 2) θ, Real.cos_add_pi_div_two]
  have hodd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  rw [hodd.neg_pow]
  ring

/-- Integral representation of `C m n`:
$\int_0^{\pi/2} A_{m,n}(a) \, da = C_{m,n}$. -/
theorem integral_A_eq_C (m n : ℕ) :
    ∫ a in (0 : ℝ)..(Real.pi / 2), A m n a = C m n := by
  simp_rw [A_def]
  have hcont_outer : ∀ j ∈ range (m + 1),
      IntervalIntegrable
        (fun a : ℝ ↦ (-4 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) *
          ∑ k ∈ range n, Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j))
        MeasureTheory.volume 0 (Real.pi / 2) := by
    intro j _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hcont_outer, C_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hcont_inner : ∀ k ∈ range n,
      IntervalIntegrable
        (fun a : ℝ ↦ Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
          Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j))
        MeasureTheory.volume 0 (Real.pi / 2) := by
    intro k _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hcont_inner]
  simp_rw [integral_sin_mul_cos_pow, ← sum_div]
  ring

/-- Evaluation of `C m n` when `1 ≤ n` and $2m + 1 \equiv 0 \pmod{n}$:
$C_{m,n} = \frac{(-1)^m n}{2m+1}$. -/
theorem C_eq_of_modEq (m n : ℕ) (hn : 1 ≤ n) (h : 2 * m + 1 ≡ 0 [MOD n]) :
    C m n = (-1 : ℝ) ^ m * n / (2 * m + 1) := by
  rw [← integral_A_eq_C]
  have hfun : ∀ a : ℝ, A m n a = (-1 : ℝ) ^ m * n * Real.sin ((2 * m + 1 : ℕ) * a) :=
    fun a ↦ main_theorem_i m n hn a h
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ -Real.cos (((2 * m + 1 : ℕ) : ℝ) * x) / (2 * (m : ℝ) + 1))
        (Real.sin (((2 * m + 1 : ℕ) : ℝ) * a)) a := by
    intro a _
    have h1 : HasDerivAt (fun x : ℝ ↦ ((2 * m + 1 : ℕ) : ℝ) * x) ((2 * m + 1 : ℕ) : ℝ) a := by
      simpa using (hasDerivAt_id a).const_mul ((2 * m + 1 : ℕ) : ℝ)
    have h2 := h1.cos
    convert (h2.neg).div_const (2 * (m : ℝ) + 1) using 1
    push_cast
    field_simp [hden]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin (((2 * m + 1 : ℕ) : ℝ) * x))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have htop : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (m : ℝ) * Real.pi := by
    push_cast; ring
  rw [htop, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, neg_zero, zero_div,
    mul_zero, Real.cos_zero, zero_sub]
  ring

/-- Vanishing of `C m n` when `1 ≤ n` and $2m + 1 \not\equiv 0 \pmod{n}$. -/
theorem C_eq_zero_of_not_modEq (m n : ℕ) (hn : 1 ≤ n) (h : ¬ (2 * m + 1 ≡ 0 [MOD n])) :
    C m n = 0 := by
  rw [← integral_A_eq_C]
  simp_rw [main_theorem_ii m n hn _ h, intervalIntegral.integral_zero]

/-- Piecewise closed-form evaluation of `C m n` for `1 ≤ n`:
$C_{m,n} = (-1)^m n / (2m+1)$ if $2m + 1 \equiv 0 \pmod{n}$, and $0$ otherwise. -/
theorem C_eq_ite (m n : ℕ) (hn : 1 ≤ n) :
    C m n = if 2 * m + 1 ≡ 0 [MOD n] then (-1 : ℝ) ^ m * n / (2 * m + 1) else 0 := by
  split_ifs with h
  · exact C_eq_of_modEq m n hn h
  · exact C_eq_zero_of_not_modEq m n hn h

/-! ### Concrete benchmark witnesses -/

/-- Concrete evaluation at $m = 1, n = 3$: $A_{1,3}(a) = -3 \sin(3a)$. -/
theorem A_one_three_eq (a : ℝ) : A 1 3 a = -3 * Real.sin (3 * a) := by
  have h := main_theorem_i 1 3 (by decide) a (by decide)
  norm_num at h ⊢
  exact h

/-- Concrete vanishing witness at $m = 1, n = 2$: $A_{1,2}(a) = 0$. -/
theorem A_one_two_eq (a : ℝ) : A 1 2 a = 0 :=
  main_theorem_ii 1 2 (by decide) a (by decide)

/-- Concrete evaluation at $m = 0, n = 2$: $B_{0,2}(a) = \sin(2a)$. -/
theorem B_zero_two_eq (a : ℝ) : B 0 2 a = Real.sin (2 * a) := by
  have h := main_theorem_iii 0 2 (by decide) a (by decide)
  norm_num at h ⊢
  exact h

/-- Concrete vanishing witness at $m = 0, n = 3$: $B_{0,3}(a) = 0$. -/
theorem B_zero_three_eq (a : ℝ) : B 0 3 a = 0 :=
  main_theorem_iv 0 3 (by decide) a (by decide)

/-- Concrete evaluation of the integral sum at $m = 1, n = 3$: $C_{1,3} = -1$. -/
theorem C_one_three_eq : C 1 3 = -1 := by
  have h := C_eq_of_modEq 1 3 (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete vanishing witness of the integral sum at $m = 1, n = 2$: $C_{1,2} = 0$. -/
theorem C_one_two_eq : C 1 2 = 0 :=
  C_eq_zero_of_not_modEq 1 2 (by decide) (by decide)

end Papers.arxiv_2212_14841
