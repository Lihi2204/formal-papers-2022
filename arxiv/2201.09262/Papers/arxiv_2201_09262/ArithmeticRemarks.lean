module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue
public import Papers.arxiv_2201_09262.CotangentIntegrals
public import Papers.arxiv_2201_09262.ZagierFormula

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Arithmetic Remarks and Common Denominator Bound

Formalization of Section 5 ("Comments and remarks",
`main.tex` lines 660–671) of Li Lai, Cezar Lupu, and Derek Orr,
*Elementary proofs of Zagier's formula for multiple zeta values and its odd variant*
(`arXiv:2201.09262`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2201_09262`.

## Main declarations

- **Elementary cotangent bounds on $(0, 1]$**: `two_div_pi_lt_one`, `mul_cot_pi_div_two_nonneg`,
  `mul_cot_pi_div_two_pos`, `mul_cot_pi_div_two_lt_two_div_pi`, `mul_cot_pi_div_two_le`,
  `mul_cot_pi_div_two_lt_one`.
- **Diagonal cotangent integral link to $H(a, a) = \hat{H}(a, a)$ and bounds**:
  `diagonal_unit_cot_integral_eq_hoffmanZeta`, `diagonal_unit_cot_integral_pos`,
  `diagonal_unit_cot_integral_le_two_div_pi`, `diagonal_unit_cot_integral_lt_one`,
  `diagonal_unit_cot_integral_mul_pos`, `diagonal_unit_cot_integral_mul_lt`.
- **Integer linear combination identity**: `arithmeticOrrCoeff`, `arithmeticOrrCoeff_def`,
  `arithmeticOrrCoeff_zero_one`, `arithmetic_orr_eq`, `hoffmanZeta_diag_eq_arithmetic_orr_sum`,
  `exists_int_combo_arithmetic_orr`.
- **Common denominator lower bounds**: `arithmetic_orr_eq_int_mul_factorial`,
  `common_denominator_gt_factorial`, `common_denominator_ge_factorial`,
  `common_denominator_gt_factorial_of_rat`, `common_denominator_ge_factorial_of_rat`,
  `lcm_den_gt_factorial`, `lcm_den_ge_factorial`.

## Source correspondence

`main.tex` (Section 5, lines 660–671):
- Elementary inequality $x \cot(\pi x / 2) \le 2 / \pi < 1$ on $(0, 1]$ (line 670):
  `two_div_pi_lt_one`, `mul_cot_pi_div_two_lt_two_div_pi`, `mul_cot_pi_div_two_le`,
  `mul_cot_pi_div_two_lt_one`.
- Equation `\label{Arithmetic_Orr}` from `\label{Lemma_Orr}` on
  $P(x) = x^{2a + 2} (1 - x)^{2a + 1}$ and the special case $H(a, a) = \hat{H}(a, a)$
  (lines 664–670): `diagonal_unit_cot_integral_eq_hoffmanZeta`, `arithmeticOrrCoeff`,
  `arithmetic_orr_eq`, `hoffmanZeta_diag_eq_arithmetic_orr_sum`,
  `exists_int_combo_arithmetic_orr`.
- Positivity, upper bound $< q_a$, divisibility by $(2a + 2)!$, and common-denominator bound
  $q_a \ge (2a + 2)!$ (line 670): `diagonal_unit_cot_integral_pos`,
  `diagonal_unit_cot_integral_le_two_div_pi`, `diagonal_unit_cot_integral_lt_one`,
  `diagonal_unit_cot_integral_mul_pos`, `diagonal_unit_cot_integral_mul_lt`,
  `arithmetic_orr_eq_int_mul_factorial`, `common_denominator_gt_factorial`,
  `common_denominator_ge_factorial`, `common_denominator_gt_factorial_of_rat`,
  `common_denominator_ge_factorial_of_rat`, `lcm_den_gt_factorial`, `lcm_den_ge_factorial`.

-/

public section

namespace Papers.arxiv_2201_09262

open Finset MeasureTheory MultipleZeta Set

/-! ### 1. Elementary Cotangent Inequality on $(0, 1]$ -/

section CotangentBounds

/-- Elementary strict bound $2 / \pi < 1$. -/
theorem two_div_pi_lt_one : (2 : ℝ) / Real.pi < 1 :=
  (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])

/-- Nonnegativity of $x \cot(\pi x / 2)$ on $(0, 1]$. -/
theorem mul_cot_pi_div_two_nonneg {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ x * Real.cot (Real.pi * x / 2) := by
  have hx_pos : 0 < x := hx.1
  have ht_pos : 0 < Real.pi * x / 2 := by positivity
  have ht_le : Real.pi * x / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hx.2]
  have hcos := Real.cos_nonneg_of_mem_Icc (x := Real.pi * x / 2) ⟨by linarith [Real.pi_pos], ht_le⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin]; positivity

/-- Strict positivity of $x \cot(\pi x / 2)$ on $(0, 1)$. -/
theorem mul_cot_pi_div_two_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < x * Real.cot (Real.pi * x / 2) := by
  have hx0 : 0 < x := hx.1
  have ht_pos : 0 < Real.pi * x / 2 := by positivity
  have ht_lt : Real.pi * x / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos, hx.2]
  have hcos := Real.cos_pos_of_mem_Ioo (x := Real.pi * x / 2) ⟨by linarith [Real.pi_pos], ht_lt⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin]; positivity

/-- Sharp strict upper bound $x \cot(\pi x / 2) < 2 / \pi$ for all $x \in (0, 1]$. -/
theorem mul_cot_pi_div_two_lt_two_div_pi {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x * Real.cot (Real.pi * x / 2) < 2 / Real.pi := by
  have hx_pos : 0 < x := hx.1
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [mul_one, one_mul, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]; positivity
  · set t : ℝ := Real.pi * x / 2
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_lt : t < Real.pi / 2 := by dsimp only [t]; nlinarith [Real.pi_pos]
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have htan : t * Real.cos t < Real.sin t := by
      have h := Real.lt_tan ht_pos ht_lt
      rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at h
    rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_lt_div_iff₀ hsin Real.pi_pos]
    have ht_eq : x * Real.cos t * Real.pi = 2 * (t * Real.cos t) := by dsimp only [t]; ring
    linarith

/-- Elementary upper bound $x \cot(\pi x / 2) \le 2 / \pi$ for all $x \in (0, 1]$. -/
theorem mul_cot_pi_div_two_le {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x * Real.cot (Real.pi * x / 2) ≤ 2 / Real.pi :=
  (mul_cot_pi_div_two_lt_two_div_pi hx).le

/-- Strict bound $x \cot(\pi x / 2) < 1$ for all $x \in (0, 1]$. -/
theorem mul_cot_pi_div_two_lt_one {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x * Real.cot (Real.pi * x / 2) < 1 :=
  (mul_cot_pi_div_two_le hx).trans_lt two_div_pi_lt_one

end CotangentBounds

/-! ### 2. Diagonal Cotangent Integral Link to $H(a, a)$ and Integral Bounds -/

section DiagonalIntegralBounds

/-- Connection between the diagonal unit-interval cotangent integral and Hoffman's diagonal
multiple zeta value $H(a, a) = \hat{H}(a, a)$. -/
theorem diagonal_unit_cot_integral_eq_hoffmanZeta (a : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) =
      ((2 * a + 2).factorial : ℝ) * ((2 * a + 1).factorial : ℝ) /
        Real.pi ^ (4 * a + 3) * hoffmanZeta a a := by
  rw [integral_unit_cot_eq_hoffmanZetaRHS a a, ← hoffmanZeta_eq_hoffmanZetaRHS a a,
    show 2 * a + 2 * a + 3 = 4 * a + 3 by omega]

/-- Strict positivity of $2^{4a + 2} \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx$. -/
theorem diagonal_unit_cot_integral_pos (a : ℕ) :
    0 < (2 : ℝ) ^ (4 * a + 2) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) := by
  rw [diagonal_unit_cot_integral_eq_hoffmanZeta a]
  have hpos : 0 < hoffmanZeta a a := hoffmanZeta_pos a a
  positivity

/-- Upper bound $2^{4a + 2} \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx \le 2 / \pi$
for all $a \in \mathbb{N}$. -/
theorem diagonal_unit_cot_integral_le_two_div_pi (a : ℕ) :
    (2 : ℝ) ^ (4 * a + 2) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) ≤
      2 / Real.pi := by
  rw [← intervalIntegral.integral_const_mul]
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ (2 : ℝ) ^ (4 * a + 2) *
        (x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2)))
      (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_unit_cot_even a a).const_mul ((2 : ℝ) ^ (4 * a + 2)))
  have hint_rhs : IntegrableOn (fun _ : ℝ ↦ 2 / Real.pi) (Set.Ioc (0 : ℝ) 1)
      MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  have hconst : (∫ _ in Set.Ioc (0 : ℝ) 1, (2 / Real.pi : ℝ)) = 2 / Real.pi := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const, sub_zero,
      one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← hconst]
  refine MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun x hx ↦ ?_
  have hpow : (4 * x * (1 - x)) ^ (2 * a + 1) ≤ 1 :=
    pow_le_one₀ (by nlinarith [hx.1, hx.2]) (by nlinarith [sq_nonneg (2 * x - 1)])
  have h2pow : (2 : ℝ) ^ (4 * a + 2) = (4 : ℝ) ^ (2 * a + 1) := by
    rw [show 4 * a + 2 = 2 * (2 * a + 1) by omega, pow_mul]; norm_num
  have hrew : (2 : ℝ) ^ (4 * a + 2) *
      (x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2)) =
      (4 * x * (1 - x)) ^ (2 * a + 1) * (x * Real.cot (Real.pi * x / 2)) := by
    rw [h2pow, show x ^ (2 * a + 2) = x ^ (2 * a + 1) * x by rw [pow_succ], mul_pow, mul_pow]
    ring
  rw [hrew]
  exact (mul_le_mul hpow (mul_cot_pi_div_two_le hx)
    (mul_cot_pi_div_two_nonneg hx) zero_le_one).trans_eq (one_mul _)

/-- Strict upper bound
$2^{4a + 2} \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx < 1$. -/
theorem diagonal_unit_cot_integral_lt_one (a : ℕ) :
    (2 : ℝ) ^ (4 * a + 2) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) <
      1 :=
  (diagonal_unit_cot_integral_le_two_div_pi a).trans_lt two_div_pi_lt_one

/-- Scaled positivity $0 < 2^{4a + 2} q \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx$
for $q > 0$. -/
theorem diagonal_unit_cot_integral_mul_pos (a : ℕ) {q : ℕ} (hq : 0 < q) :
    0 < (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) := by
  have hI := diagonal_unit_cot_integral_pos a
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  nlinarith

/-- Scaled upper bound $2^{4a + 2} q \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx < q$
for $q > 0$. -/
theorem diagonal_unit_cot_integral_mul_lt (a : ℕ) {q : ℕ} (hq : 0 < q) :
    (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) <
      (q : ℝ) := by
  have hI := diagonal_unit_cot_integral_lt_one a
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  nlinarith

end DiagonalIntegralBounds

/-! ### 3. Explicit Integer Linear Combination Identity -/

section ArithmeticOrrIdentity

/-- Explicit integer coefficient of $(2k)!\,q\,\zeta(2k + 1) / \pi^{2k + 1}$ for
$a + 1 \le k \le 2a + 1$ in the scaled diagonal Orr cotangent identity. -/
def arithmeticOrrCoeff (a k : ℕ) : ℤ :=
  2 * (-1 : ℤ) ^ k *
    ((2 : ℤ) ^ (4 * a + 2) * ((2 * a + 1).choose (2 * k - 2 * a - 2) : ℤ) -
      ((2 : ℤ) ^ (4 * a + 2) - (2 : ℤ) ^ (4 * a + 2 - 2 * k)) *
        ((2 * a + 2).choose (2 * k - 2 * a - 1) : ℤ))

/-- Explicit formula for `arithmeticOrrCoeff`. -/
theorem arithmeticOrrCoeff_def (a k : ℕ) :
    arithmeticOrrCoeff a k =
      2 * (-1 : ℤ) ^ k *
        ((2 : ℤ) ^ (4 * a + 2) * ((2 * a + 1).choose (2 * k - 2 * a - 2) : ℤ) -
          ((2 : ℤ) ^ (4 * a + 2) - (2 : ℤ) ^ (4 * a + 2 - 2 * k)) *
            ((2 * a + 2).choose (2 * k - 2 * a - 1) : ℤ)) := by
  rfl

/-- Base evaluation of `arithmeticOrrCoeff` at $a = 0, k = 1$. -/
@[simp, grind =]
theorem arithmeticOrrCoeff_zero_one : arithmeticOrrCoeff 0 1 = 4 := by decide

private lemma hoffmanZetaCoeff_diag_eq_zero_of_le {a k : ℕ} (hk : k ≤ a) :
    hoffmanZetaCoeff a a k = 0 := by
  rw [hoffmanZetaCoeff_def, Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * a + 2),
    Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * a + 1)]; simp

private lemma factorial_mul_factorial_mul_choose_id {r s m : ℕ} (hrm : r ≤ m) (hms : m ≤ r + s) :
    (r.factorial : ℝ) * (s.factorial : ℝ) * (m.choose r : ℝ) =
      (m.factorial : ℝ) * (s.choose (m - r) : ℝ) * ((r + s - m).factorial : ℝ) := by
  have hsub_ne : ((m - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (m.choose r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
  have h2 : (s.choose (m - r) : ℝ) * ((m - r).factorial : ℝ) * ((r + s - m).factorial : ℝ) =
      (s.factorial : ℝ) := by
    rw [show r + s - m = s - (m - r) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m - r ≤ s)
  apply mul_right_cancel₀ hsub_ne
  linear_combination (s.factorial : ℝ) * h1 - (m.factorial : ℝ) * h2

/-- Explicit integer-coefficient identity for the scaled diagonal cotangent integral:
$2^{4a + 2} q \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx$ is an explicit
$\mathbb{Z}$-linear combination of $(2k)!\,q\,\zeta(2k + 1) / \pi^{2k + 1}$ for
$a + 1 \le k \le 2a + 1$. -/
theorem arithmetic_orr_eq (a q : ℕ) :
    (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) =
      ∑ k ∈ Finset.Icc (a + 1) (2 * a + 1),
        (arithmeticOrrCoeff a k : ℝ) * ((2 * k).factorial : ℝ) * (q : ℝ) *
          ((riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1)) := by
  rw [integral_unit_cot_eq_hoffmanZetaRHS a a, hoffmanZetaRHS_eq_sum_riemannZeta_re]
  have hsub : Finset.Icc (a + 1) (2 * a + 1) ⊆ Finset.Icc 1 (a + a + 1) := fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hvanish : ∀ k ∈ Finset.Icc 1 (a + a + 1), k ∉ Finset.Icc (a + 1) (2 * a + 1) →
      (-1 : ℝ) ^ k * hoffmanZetaCoeff a a k * (riemannZeta (2 * k + 1 : ℕ)).re *
        (Real.pi ^ (2 * (a + a + 1 - k)) / (2 * (a + a + 1 - k) + 1).factorial) = 0 := by
    intro k hk hnk
    have hkub := (Finset.mem_Icc.mp hk).2
    have hka : k ≤ a := by by_contra hgt; exact hnk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hoffmanZetaCoeff_diag_eq_zero_of_le hka]; ring
  rw [← Finset.sum_subset hsub hvanish, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hcoeff_cast : (arithmeticOrrCoeff a k : ℝ) =
      2 * (-1 : ℝ) ^ k *
        ((2 : ℝ) ^ (4 * a + 2) * ((2 * a + 1).choose (2 * k - 2 * a - 2) : ℝ) -
          ((2 : ℝ) ^ (4 * a + 2) - (2 : ℝ) ^ (4 * a + 2 - 2 * k)) *
            ((2 * a + 2).choose (2 * k - 2 * a - 1) : ℝ)) := by
    rw [arithmeticOrrCoeff_def]; push_cast; rfl
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac_ne : ((2 * (a + a + 1 - k) + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hpi_split : Real.pi ^ (2 * a + 2 * a + 3) =
      Real.pi ^ (2 * k + 1) * Real.pi ^ (2 * (a + a + 1 - k)) := by
    rw [← pow_add, show 2 * k + 1 + 2 * (a + a + 1 - k) = 2 * a + 2 * a + 3 by omega]
  have h2_sub : (2 : ℝ) ^ (4 * a + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k)) =
      (2 : ℝ) ^ (4 * a + 2) - (2 : ℝ) ^ (4 * a + 2 - 2 * k) := by
    rw [show (2 : ℝ) ^ (4 * a + 2) = (2 : ℝ) ^ (4 * a + 2 - 2 * k) * (2 : ℝ) ^ (2 * k) by
      rw [← pow_add, show 4 * a + 2 - 2 * k + 2 * k = 4 * a + 2 by omega]]
    field_simp [h2k_ne]
  have heven : ((2 * a + 2).factorial : ℝ) * ((2 * a + 1).factorial : ℝ) *
      ((2 * k).choose (2 * a + 2) : ℝ) = ((2 * k).factorial : ℝ) *
        ((2 * a + 1).choose (2 * k - 2 * a - 2) : ℝ) *
          ((2 * (a + a + 1 - k) + 1).factorial : ℝ) := by
    simpa only [show 2 * k - (2 * a + 2) = 2 * k - 2 * a - 2 by omega,
      show 2 * a + 2 + (2 * a + 1) - 2 * k = 2 * (a + a + 1 - k) + 1 by omega] using
      factorial_mul_factorial_mul_choose_id (r := 2 * a + 2) (s := 2 * a + 1) (m := 2 * k)
        (by omega) (by omega)
  have hodd : ((2 * a + 2).factorial : ℝ) * ((2 * a + 1).factorial : ℝ) *
      ((2 * k).choose (2 * a + 1) : ℝ) = ((2 * k).factorial : ℝ) *
        ((2 * a + 2).choose (2 * k - 2 * a - 1) : ℝ) *
          ((2 * (a + a + 1 - k) + 1).factorial : ℝ) := by
    rw [mul_comm ((2 * a + 2).factorial : ℝ) ((2 * a + 1).factorial : ℝ)]
    simpa only [show 2 * k - (2 * a + 1) = 2 * k - 2 * a - 1 by omega,
      show 2 * a + 1 + (2 * a + 2) - 2 * k = 2 * (a + a + 1 - k) + 1 by omega] using
      factorial_mul_factorial_mul_choose_id (r := 2 * a + 1) (s := 2 * a + 2) (m := 2 * k)
        (by omega) (by omega)
  have hterm : (2 : ℝ) ^ (4 * a + 2) *
      (((2 * a + 2).factorial : ℝ) * ((2 * a + 1).factorial : ℝ) * hoffmanZetaCoeff a a k) =
      ((2 : ℝ) ^ (4 * a + 2) * ((2 * a + 1).choose (2 * k - 2 * a - 2) : ℝ) -
        ((2 : ℝ) ^ (4 * a + 2) - (2 : ℝ) ^ (4 * a + 2 - 2 * k)) *
          ((2 * a + 2).choose (2 * k - 2 * a - 1) : ℝ)) *
        ((2 * k).factorial : ℝ) * ((2 * (a + a + 1 - k) + 1).factorial : ℝ) := by
    rw [hoffmanZetaCoeff_def]
    linear_combination
      (2 : ℝ) ^ (4 * a + 2) * heven -
        (2 : ℝ) ^ (4 * a + 2) * (1 - 1 / (2 : ℝ) ^ (2 * k)) * hodd -
        ((2 * a + 2).choose (2 * k - 2 * a - 1) : ℝ) * ((2 * k).factorial : ℝ) *
          ((2 * (a + a + 1 - k) + 1).factorial : ℝ) * h2_sub
  rw [hcoeff_cast, hpi_split]; field_simp [hpi_ne, hfac_ne]
  linear_combination (q : ℝ) * (riemannZeta (2 * k + 1 : ℕ)).re * hterm

/-- Equivalent formulation via the diagonal special case $H(a, a) = \hat{H}(a, a)$ of Zagier's
formula. -/
theorem hoffmanZeta_diag_eq_arithmetic_orr_sum (a q : ℕ) :
    (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
        (((2 * a + 2).factorial : ℝ) * ((2 * a + 1).factorial : ℝ) /
          Real.pi ^ (4 * a + 3) * hoffmanZeta a a) =
      ∑ k ∈ Finset.Icc (a + 1) (2 * a + 1),
        (arithmeticOrrCoeff a k : ℝ) * ((2 * k).factorial : ℝ) * (q : ℝ) *
          ((riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1)) := by
  rw [← diagonal_unit_cot_integral_eq_hoffmanZeta a, arithmetic_orr_eq a q]

/-- Integer-linear-combination membership form of the scaled diagonal Orr cotangent identity:
there exist integers $c_k \in \mathbb{Z}$ expressing
$2^{4a + 2} q \int_0^1 x^{2a + 2} (1 - x)^{2a + 1} \cot(\pi x / 2)\,dx$ as
$\sum_{k = a + 1}^{2a + 1} c_k (2k)!\,q\,\zeta(2k + 1) / \pi^{2k + 1}$. -/
theorem exists_int_combo_arithmetic_orr (a q : ℕ) :
    ∃ c : ℕ → ℤ,
      (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) =
        ∑ k ∈ Finset.Icc (a + 1) (2 * a + 1),
          (c k : ℝ) * ((2 * k).factorial : ℝ) * (q : ℝ) *
            ((riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1)) :=
  ⟨arithmeticOrrCoeff a, arithmetic_orr_eq a q⟩

end ArithmeticOrrIdentity

/-! ### 4. Common Denominator Lower Bounds for Odd Zeta Ratios -/

section CommonDenominatorBound

/-- Under a common denominator $q > 0$ for $\zeta(2k + 1) / \pi^{2k + 1}$ across
$a + 1 \le k \le 2a + 1$, the scaled diagonal cotangent integral is a positive integer multiple
of $(2a + 2)!$. -/
theorem arithmetic_orr_eq_int_mul_factorial (a : ℕ) {q : ℕ} (hq : 0 < q)
    (hdenom : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      ∃ p : ℤ, (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1) = (p : ℝ) / (q : ℝ)) :
    ∃ m : ℤ, 0 < m ∧
      (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) =
        (m : ℝ) * ((2 * a + 2).factorial : ℝ) := by
  choose p hp using hdenom
  let d : ℕ → ℕ := fun k ↦ (2 * k).factorial / (2 * a + 2).factorial
  let m : ℤ := ∑ x ∈ (Finset.Icc (a + 1) (2 * a + 1)).attach,
    arithmeticOrrCoeff a x.1 * (d x.1 : ℤ) * p x.1 x.2
  have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hm_cast : (m : ℝ) * ((2 * a + 2).factorial : ℝ) =
      ∑ x ∈ (Finset.Icc (a + 1) (2 * a + 1)).attach,
        (arithmeticOrrCoeff a x.1 : ℝ) * (d x.1 : ℝ) * (p x.1 x.2 : ℝ) *
          ((2 * a + 2).factorial : ℝ) := by
    dsimp only [m]; push_cast; rw [Finset.sum_mul]
  have hm_eq : (2 : ℝ) ^ (4 * a + 2) * (q : ℝ) *
      ∫ x in (0 : ℝ)..1, x ^ (2 * a + 2) * (1 - x) ^ (2 * a + 1) * Real.cot (Real.pi * x / 2) =
      (m : ℝ) * ((2 * a + 2).factorial : ℝ) := by
    rw [arithmetic_orr_eq a q, ← Finset.sum_attach, hm_cast]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk1 : a + 1 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
    have hfac : ((2 * x.1).factorial : ℝ) = (d x.1 : ℝ) * ((2 * a + 2).factorial : ℝ) := by
      dsimp only [d]
      exact_mod_cast (Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))).symm
    rw [hp x.1 x.2, hfac]; field_simp [hqR_ne]
  have hpos_lhs := diagonal_unit_cot_integral_mul_pos a hq
  rw [hm_eq] at hpos_lhs
  have hfac_pos : (0 : ℝ) < ((2 * a + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact ⟨m, Int.cast_pos.mp ((mul_pos_iff_of_pos_right hfac_pos).mp hpos_lhs), hm_eq⟩

/-- Strict factorial lower bound $(2a + 2)! < q$ for any positive common denominator $q$ of
$\zeta(2a + 3) / \pi^{2a + 3}, \dots, \zeta(4a + 3) / \pi^{4a + 3}$. -/
theorem common_denominator_gt_factorial (a : ℕ) {q : ℕ} (hq : 0 < q)
    (hdenom : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      ∃ p : ℤ, (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1) = (p : ℝ) / (q : ℝ)) :
    (2 * a + 2).factorial < q := by
  obtain ⟨m, hm_pos, hm_eq⟩ := arithmetic_orr_eq_int_mul_factorial a hq hdenom
  have hlt : (m : ℝ) * ((2 * a + 2).factorial : ℝ) < (q : ℝ) :=
    hm_eq ▸ diagonal_unit_cot_integral_mul_lt a hq
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm_pos
  have hfac_nn : (0 : ℝ) ≤ ((2 * a + 2).factorial : ℝ) := by positivity
  exact_mod_cast (by nlinarith : ((2 * a + 2).factorial : ℝ) < (q : ℝ))

/-- Factorial lower bound $(2a + 2)! \le q$ for any positive common denominator $q$ of
$\zeta(2a + 3) / \pi^{2a + 3}, \dots, \zeta(4a + 3) / \pi^{4a + 3}$. -/
theorem common_denominator_ge_factorial (a : ℕ) {q : ℕ} (hq : 0 < q)
    (hdenom : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      ∃ p : ℤ, (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1) = (p : ℝ) / (q : ℝ)) :
    (2 * a + 2).factorial ≤ q :=
  (common_denominator_gt_factorial a hq hdenom).le

/-- Strict factorial lower bound $(2a + 2)! < q$ in rational-denominator form: if each
$\zeta(2k + 1) / \pi^{2k + 1}$ ($a + 1 \le k \le 2a + 1$) equals a rational $r \in \mathbb{Q}$
whose reduced denominator divides $q > 0$, then $(2a + 2)! < q$. -/
theorem common_denominator_gt_factorial_of_rat (a : ℕ) {q : ℕ} (hq : 0 < q)
    (hrat : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      ∃ r : ℚ, (r : ℝ) = (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1) ∧ r.den ∣ q) :
    (2 * a + 2).factorial < q := by
  refine common_denominator_gt_factorial a hq fun k hk ↦ ?_
  obtain ⟨r, hr_eq, c, hc⟩ := hrat k hk
  refine ⟨r.num * (c : ℤ), ?_⟩
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun hc0 ↦ by simp [hc0] at hc; omega
  rw [← hr_eq, Rat.cast_def, hc]; push_cast; field_simp [hden_ne, hc_ne]

/-- Factorial lower bound $(2a + 2)! \le q$ in rational-denominator form. -/
theorem common_denominator_ge_factorial_of_rat (a : ℕ) {q : ℕ} (hq : 0 < q)
    (hrat : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      ∃ r : ℚ, (r : ℝ) = (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1) ∧ r.den ∣ q) :
    (2 * a + 2).factorial ≤ q :=
  (common_denominator_gt_factorial_of_rat a hq hrat).le

/-- Strict factorial lower bound for the least common denominator
$\mathrm{lcm}_{a + 1 \le k \le 2a + 1} \mathrm{den}(r_k)$ of any rational assignment
$r_k = \zeta(2k + 1) / \pi^{2k + 1}$. -/
theorem lcm_den_gt_factorial (a : ℕ) (r : ℕ → ℚ)
    (hr : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      (r k : ℝ) = (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1)) :
    (2 * a + 2).factorial < (Finset.Icc (a + 1) (2 * a + 1)).lcm (fun k ↦ (r k).den) := by
  set q : ℕ := (Finset.Icc (a + 1) (2 * a + 1)).lcm (fun k ↦ (r k).den)
  have hq_ne : q ≠ 0 := by
    dsimp only [q]; rw [Finset.lcm_ne_zero_iff]; exact fun k _ ↦ (r k).den_nz
  exact common_denominator_gt_factorial_of_rat a (Nat.pos_of_ne_zero hq_ne) fun k hk ↦
    ⟨r k, hr k hk, Finset.dvd_lcm hk⟩

/-- Factorial lower bound $(2a + 2)! \le \mathrm{lcm}_{a + 1 \le k \le 2a + 1} \mathrm{den}(r_k)$
for the least common denominator of any rational assignment
$r_k = \zeta(2k + 1) / \pi^{2k + 1}$. -/
theorem lcm_den_ge_factorial (a : ℕ) (r : ℕ → ℚ)
    (hr : ∀ k ∈ Finset.Icc (a + 1) (2 * a + 1),
      (r k : ℝ) = (riemannZeta (2 * k + 1 : ℕ)).re / Real.pi ^ (2 * k + 1)) :
    (2 * a + 2).factorial ≤ (Finset.Icc (a + 1) (2 * a + 1)).lcm (fun k ↦ (r k).den) :=
  (lcm_den_gt_factorial a r hr).le

end CommonDenominatorBound

end Papers.arxiv_2201_09262
