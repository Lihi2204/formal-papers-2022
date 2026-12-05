module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Kalika Prasad, "Balancing
   polynomials, Fibonacci numbers and some new series for $\pi$", arXiv:2207.09451,
   https://arxiv.org/abs/2207.09451. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09451.Balancing
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic.LinearCombination

/-!
# Section 3: Quartic Root Analyses for Squared Series and Castellanos' Root

Skew-palindromic quartic polynomial reduction and root bounds used in Section 3 (squared
balancing, Lucas-balancing, even-indexed Lucas, and even-indexed Fibonacci series for `\pi`),
together with the parameter and root verification for Castellanos' squared odd-Fibonacci series.

## Main declarations

* `quartic_skew_eq_zero_iff`, `sub_inv_eq_two_mul_iff_real`, `sub_inv_eq_two_mul_iff_complex`,
  `sub_inv_strictMonoOn_Ioi`: generic skew-palindromic quartic reduction over a field, quadratic
  inversion in `ℝ` and `ℂ`, and strict monotonicity of `z ↦ z - z⁻¹` on `(0, ∞)`.
* `quartic_balancingSq_one_roots_iff`, `quartic_balancingSq_one_root_lt_lambda1_sq`: complete
  real-root characterization and convergence-threshold failure (`z < λ₁(1) ^ 2`) for the first
  `x = 1` quartic (`B_{2n + 1} ^ 2`).
* `quartic_lucasBalancingSq_one_roots_iff`, `lucasBalancingSq_one_root_props`: complete real-root
  characterization, convergence-threshold verification (`λ₁(1) ^ 2 < z*`), arctangent argument
  evaluation, and uniqueness for the second `x = 1` quartic (`C_{2n + 1} ^ 2`).
* `lucasEvenQuarticParam`, `lucasEvenQuarticParam_def`, `lucasEvenQuarticTilde`,
  `lucasEvenQuarticTilde_def`, `lucasEvenQuarticTilde_eq_neg_div`,
  `lucasEvenQuarticParam_eq_neg_div`, `sqrt_lucasEvenQuarticTilde_sq_add_one`,
  `sqrt_lucasEvenQuarticParam_sq_add_one`, `quartic_lucasEven_roots_iff`,
  `quartic_lucasEven_roots_explicit_iff`, `lucasEven_root_props`, `lucasEvenQuarticParam_zero`,
  `lucasEvenQuarticParam_one`: even-indexed Lucas quartic parameters, radical conversions, both
  root characterizations, golden-ratio threshold and uniqueness properties, and `m = 0, 1`
  evaluations.
* `fibEvenQuarticParam`, `fibEvenQuarticParam_def`, `fibEvenQuarticTilde`,
  `fibEvenQuarticTilde_def`, `fibEvenQuarticTilde_eq_neg_div`, `fibEvenQuarticParam_eq_neg_div`,
  `sqrt_fibEvenQuarticTilde_sq_add_one`, `sqrt_fibEvenQuarticParam_sq_add_one`,
  `quartic_fibEven_zero_complex`, `quartic_fibEven_one_complex`, `quartic_fibEven_roots_iff`,
  `quartic_fibEven_roots_explicit_iff`, `quartic_fibEven_root_lt_goldenRatio`: complex root
  analysis for `m = 0, 1` and real-root characterization, radical conversions, and upper bound
  (`z < φ ^ (4m)`) for `2 ≤ m` of the even-indexed Fibonacci quartic.
* `castellanosSqParam`, `castellanosSqParam_def`, `castellanosSq_root_props`,
  `castellanosSqParam_zero`: parameter, golden-ratio bound (`φ ^ (4m + 2) < z`), arctangent
  argument verification, and `m = 0` evaluation (`3 + √10`) for Castellanos' squared odd-Fibonacci
  series.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{cas2}`, lines 88--99) — `castellanosSqParam`,
    `castellanosSq_root_props`, and `castellanosSqParam_zero`.
  * Section 3 (`\label{deg4eqn1}` for `B_{2n+1}^2`, lines 405--414) —
    `quartic_balancingSq_one_roots_iff` and `quartic_balancingSq_one_root_lt_lambda1_sq`.
  * Section 3 (`\label{deg4eqn1}` for `C_{2n+1}^2`, lines 415--435) —
    `quartic_lucasBalancingSq_one_roots_iff` and `lucasBalancingSq_one_root_props`.
  * Section 3 (`\label{deg4eqn2}`, lines 448--493) — `lucasEvenQuarticParam`,
    `lucasEvenQuarticTilde`, `quartic_lucasEven_roots_iff`, `quartic_lucasEven_roots_explicit_iff`,
    `lucasEven_root_props`, `lucasEvenQuarticParam_zero`, and `lucasEvenQuarticParam_one`.
  * Section 3 (`\label{deg4eqn3}`, lines 453, 499--518) — `fibEvenQuarticParam`,
    `fibEvenQuarticTilde`, `quartic_fibEven_zero_complex`, `quartic_fibEven_one_complex`,
    `quartic_fibEven_roots_iff`, `quartic_fibEven_roots_explicit_iff`, and
    `quartic_fibEven_root_lt_goldenRatio`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

/-! ### Generic skew-palindromic quartic solver -/

section GenericQuartic

/-- Reduction of a skew-palindromic quartic `z ^ 4 + A z ^ 3 + B z ^ 2 - A z + 1 = 0` over any
field `K` via the substitution `z - z⁻¹`. -/
theorem quartic_skew_eq_zero_iff {K : Type*} [Field K] (A B z : K) :
    z ^ 4 + A * z ^ 3 + B * z ^ 2 - A * z + 1 = 0 ↔
      z ≠ 0 ∧ (z - z⁻¹) ^ 2 + A * (z - z⁻¹) + (B + 2) = 0 := by
  constructor
  · intro hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hz
      simp at hz
    refine ⟨hz0, ?_⟩
    have hmul :
        z ^ 2 * ((z - z⁻¹) ^ 2 + A * (z - z⁻¹) + (B + 2)) =
          z ^ 4 + A * z ^ 3 + B * z ^ 2 - A * z + 1 := by
      field_simp
      ring
    rw [hz] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hz0)
  · rintro ⟨hz0, hu⟩
    have hmul :
        z ^ 4 + A * z ^ 3 + B * z ^ 2 - A * z + 1 =
          z ^ 2 * ((z - z⁻¹) ^ 2 + A * (z - z⁻¹) + (B + 2)) := by
      field_simp
      ring
    rw [hmul, hu, mul_zero]

/-- Solving `z - z⁻¹ = 2 * t` over `ℝ`. -/
theorem sub_inv_eq_two_mul_iff_real (t z : ℝ) :
    z ≠ 0 ∧ z - z⁻¹ = 2 * t ↔ z = t - √(t ^ 2 + 1) ∨ z = t + √(t ^ 2 + 1) := by
  have hsq : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨hz0, hsub⟩
    have hquad : (z - t) ^ 2 = √(t ^ 2 + 1) ^ 2 := by
      have hmul : z * (z - z⁻¹ - 2 * t) = 0 := by rw [hsub, sub_self, mul_zero]
      have hid : z * (z - z⁻¹ - 2 * t) = z ^ 2 - 2 * t * z - 1 := by
        field_simp
        ring
      rw [hid] at hmul
      linear_combination hmul - hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · have hprod : (t - √(t ^ 2 + 1)) * (t + √(t ^ 2 + 1)) = -1 := by
        linear_combination -hsq
      have hz0 : t - √(t ^ 2 + 1) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hprod
        norm_num at hprod
      refine ⟨hz0, ?_⟩
      field_simp
      linear_combination hsq
    · have hprod : (t + √(t ^ 2 + 1)) * (t - √(t ^ 2 + 1)) = -1 := by
        linear_combination -hsq
      have hz0 : t + √(t ^ 2 + 1) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hprod
        norm_num at hprod
      refine ⟨hz0, ?_⟩
      field_simp
      linear_combination hsq

/-- Quadratic reformulation of `z - z⁻¹ = 2 * t` over `ℂ`. -/
theorem sub_inv_eq_two_mul_iff_complex (t z : ℂ) :
    z ≠ 0 ∧ z - z⁻¹ = 2 * t ↔ z ^ 2 - 2 * t * z - 1 = 0 := by
  constructor
  · rintro ⟨hz0, hsub⟩
    have hmul : z * (z - z⁻¹ - 2 * t) = 0 := by rw [hsub, sub_self, mul_zero]
    have hid : z * (z - z⁻¹ - 2 * t) = z ^ 2 - 2 * t * z - 1 := by
      field_simp
      ring
    rwa [hid] at hmul
  · intro hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hz
      norm_num at hz
    refine ⟨hz0, ?_⟩
    have hid : z * (z - z⁻¹ - 2 * t) = z ^ 2 - 2 * t * z - 1 := by
      field_simp
      ring
    have hmul : z * (z - z⁻¹ - 2 * t) = 0 := by rwa [hid]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hz0)

/-- The map `z ↦ z - z⁻¹` is strictly increasing on `(0, ∞)`. -/
theorem sub_inv_strictMonoOn_Ioi : StrictMonoOn (fun z : ℝ ↦ z - z⁻¹) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hdiff : (y - y⁻¹) - (x - x⁻¹) = (y - x) * (1 + (x * y)⁻¹) := by
    field_simp
    ring
  rw [← sub_pos, hdiff]
  positivity

private lemma quartic_skew_real_roots_iff {A B t₁ t₂ z : ℝ}
    (hquad : ∀ t : ℝ, 4 * t ^ 2 + 2 * A * t + (B + 2) = 0 ↔ t = t₁ ∨ t = t₂) :
    z ^ 4 + A * z ^ 3 + B * z ^ 2 - A * z + 1 = 0 ↔
      z = t₁ - √(t₁ ^ 2 + 1) ∨ z = t₁ + √(t₁ ^ 2 + 1) ∨
        z = t₂ - √(t₂ ^ 2 + 1) ∨ z = t₂ + √(t₂ ^ 2 + 1) := by
  rw [quartic_skew_eq_zero_iff]
  constructor
  · rintro ⟨hz0, hu⟩
    have ht : 4 * ((z - z⁻¹) / 2) ^ 2 + 2 * A * ((z - z⁻¹) / 2) + (B + 2) = 0 := by
      linear_combination hu
    rcases (hquad ((z - z⁻¹) / 2)).mp ht with h1 | h2
    · have hsub : z - z⁻¹ = 2 * t₁ := by linarith
      rcases (sub_inv_eq_two_mul_iff_real t₁ z).mp ⟨hz0, hsub⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hsub : z - z⁻¹ = 2 * t₂ := by linarith
      rcases (sub_inv_eq_two_mul_iff_real t₂ z).mp ⟨hz0, hsub⟩ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hz
    have hsplit : (z = t₁ - √(t₁ ^ 2 + 1) ∨ z = t₁ + √(t₁ ^ 2 + 1)) ∨
        (z = t₂ - √(t₂ ^ 2 + 1) ∨ z = t₂ + √(t₂ ^ 2 + 1)) := by
      rcases hz with rfl | rfl | rfl | rfl <;> tauto
    rcases hsplit with h1 | h2
    · obtain ⟨hz0, hsub⟩ := (sub_inv_eq_two_mul_iff_real t₁ z).mpr h1
      have ht := (hquad t₁).mpr (Or.inl rfl)
      exact ⟨hz0, by rw [hsub]; linear_combination ht⟩
    · obtain ⟨hz0, hsub⟩ := (sub_inv_eq_two_mul_iff_real t₂ z).mpr h2
      have ht := (hquad t₂).mpr (Or.inr rfl)
      exact ⟨hz0, by rw [hsub]; linear_combination ht⟩

private lemma sub_sqrt_sq_add_one_lt_zero (t : ℝ) : t - √(t ^ 2 + 1) < 0 := by
  have h : t < √(t ^ 2 + 1) := by
    calc
      t ≤ |t| := le_abs_self t
      _ = √(t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ < √(t ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  linarith

private lemma zero_lt_add_sqrt_sq_add_one (t : ℝ) : 0 < t + √(t ^ 2 + 1) := by
  have h : -t < √(t ^ 2 + 1) := by
    calc
      -t ≤ |t| := neg_le_abs t
      _ = √(t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ < √(t ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  linarith

private lemma add_sqrt_sq_add_one_lt_of_pos {t R : ℝ} (hR : 0 < R) (hcmp : 2 * t < R - R⁻¹) :
    t + √(t ^ 2 + 1) < R := by
  set z := t + √(t ^ 2 + 1)
  have hz_pos : 0 < z := zero_lt_add_sqrt_sq_add_one t
  have hsub : z - z⁻¹ = 2 * t := ((sub_inv_eq_two_mul_iff_real t z).mpr (Or.inr rfl)).2
  exact (sub_inv_strictMonoOn_Ioi.lt_iff_lt hz_pos hR).mp (by linarith)

private lemma lt_add_sqrt_sq_add_one_of_pos {t R : ℝ} (hR : 0 < R) (hcmp : R - R⁻¹ < 2 * t) :
    R < t + √(t ^ 2 + 1) := by
  set z := t + √(t ^ 2 + 1)
  have hz_pos : 0 < z := zero_lt_add_sqrt_sq_add_one t
  have hsub : z - z⁻¹ = 2 * t := ((sub_inv_eq_two_mul_iff_real t z).mpr (Or.inr rfl)).2
  exact (sub_inv_strictMonoOn_Ioi.lt_iff_lt hR hz_pos).mp (by linarith)

private lemma lambda1_one_sq_sub_inv :
    lambda1 1 ^ 2 - (lambda1 1 ^ 2)⁻¹ = 24 * √2 := by
  have h1 : lambda1 1 = 3 + 2 * √2 := by
    rw [lambda1_def]
    have h8 : √(9 * (1 : ℝ) ^ 2 - 1) = 2 * √2 := by
      rw [show 9 * (1 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  have hinv : (lambda1 1 ^ 2)⁻¹ = lambda2 1 ^ 2 := by
    rw [← inv_pow, lambda1_inv (by norm_num)]
  have h2 : lambda2 1 = 3 - 2 * √2 := by
    rw [lambda2_def]
    have h8 : √(9 * (1 : ℝ) ^ 2 - 1) = 2 * √2 := by
      rw [show 9 * (1 : ℝ) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  rw [hinv, h1, h2]
  ring

end GenericQuartic

/-! ### First `x = 1` quartic (`B_{2n + 1} ^ 2`) -/

section FirstXOneQuartic

/-- Complete real-root characterization of `z ^ 4 - 32 * z ^ 3 + 66 * z ^ 2 + 32 * z + 1 = 0`. -/
theorem quartic_balancingSq_one_roots_iff (z : ℝ) :
    z ^ 4 - 32 * z ^ 3 + 66 * z ^ 2 + 32 * z + 1 = 0 ↔
      z = 8 - √47 - 4 * √(7 - √47) ∨ z = 8 - √47 + 4 * √(7 - √47) ∨
        z = 8 + √47 - 4 * √(7 + √47) ∨ z = 8 + √47 + 4 * √(7 + √47) := by
  have hs47 : √47 ^ 2 = 47 := Real.sq_sqrt (by norm_num)
  have h7_pos : 0 < 7 - √47 := by
    have hlt : √47 < 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hrad1 : √((8 - √47) ^ 2 + 1) = 4 * √(7 - √47) := by
    have hid : (8 - √47) ^ 2 + 1 = (7 - √47) * 16 := by linear_combination hs47
    rw [hid, Real.sqrt_mul h7_pos.le, show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hrad2 : √((8 + √47) ^ 2 + 1) = 4 * √(7 + √47) := by
    have hid : (8 + √47) ^ 2 + 1 = 16 * (7 + √47) := by linear_combination hs47
    rw [hid, Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hquad : ∀ t : ℝ, 4 * t ^ 2 + 2 * (-32) * t + (66 + 2) = 0 ↔
      t = 8 - √47 ∨ t = 8 + √47 := by
    intro t
    constructor
    · intro ht
      have hsq : (t - 8) ^ 2 = √47 ^ 2 := by linear_combination ht / 4 - hs47
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl) <;> linear_combination 4 * hs47
  have hmain := quartic_skew_real_roots_iff (A := -32) (B := 66) (z := z) hquad
  have hlhs : z ^ 4 - 32 * z ^ 3 + 66 * z ^ 2 + 32 * z + 1 =
      z ^ 4 + (-32) * z ^ 3 + 66 * z ^ 2 - (-32) * z + 1 := by ring
  rw [hlhs, hmain, hrad1, hrad2]

/-- Every real root of `z ^ 4 - 32 * z ^ 3 + 66 * z ^ 2 + 32 * z + 1 = 0` lies strictly below
`λ₁(1) ^ 2`, so no root satisfies the convergence condition `λ₁(1) ^ 2 < z`. -/
theorem quartic_balancingSq_one_root_lt_lambda1_sq {z : ℝ}
    (hz : z ^ 4 - 32 * z ^ 3 + 66 * z ^ 2 + 32 * z + 1 = 0) :
    z < lambda1 1 ^ 2 := by
  have hlam_pos : 0 < lambda1 1 ^ 2 := pow_pos (lambda1_pos (by norm_num)) 2
  have h47 : √47 < 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h15 : 15 < 12 * √2 := by
    have hsq : (15 : ℝ) ^ 2 < (12 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hs47 : √47 ^ 2 = 47 := Real.sq_sqrt (by norm_num)
  have hrad1 : 4 * √(7 - √47) = √((8 - √47) ^ 2 + 1) := by
    have hid : (8 - √47) ^ 2 + 1 = 16 * (7 - √47) := by linear_combination hs47
    rw [hid, Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrad2 : 4 * √(7 + √47) = √((8 + √47) ^ 2 + 1) := by
    have hid : (8 + √47) ^ 2 + 1 = 16 * (7 + √47) := by linear_combination hs47
    rw [hid, Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rcases (quartic_balancingSq_one_roots_iff z).mp hz with rfl | rfl | rfl | rfl
  · rw [hrad1]
    exact (sub_sqrt_sq_add_one_lt_zero (8 - √47)).trans hlam_pos
  · rw [hrad1]
    refine add_sqrt_sq_add_one_lt_of_pos hlam_pos ?_
    rw [lambda1_one_sq_sub_inv]
    have hsqrt_pos : 0 ≤ √47 := Real.sqrt_nonneg 47
    linarith
  · rw [hrad2]
    exact (sub_sqrt_sq_add_one_lt_zero (8 + √47)).trans hlam_pos
  · rw [hrad2]
    refine add_sqrt_sq_add_one_lt_of_pos hlam_pos ?_
    rw [lambda1_one_sq_sub_inv]
    linarith

end FirstXOneQuartic

/-! ### Second `x = 1` quartic (`C_{2n + 1} ^ 2`) -/

section SecondXOneQuartic

/-- Complete real-root characterization of `z ^ 4 - 36 * z ^ 3 - 70 * z ^ 2 + 36 * z + 1 = 0`. -/
theorem quartic_lucasBalancingSq_one_roots_iff (z : ℝ) :
    z ^ 4 - 36 * z ^ 3 - 70 * z ^ 2 + 36 * z + 1 = 0 ↔
      z = 9 - 7 * √2 - 3 * √(20 - 14 * √2) ∨ z = 9 - 7 * √2 + 3 * √(20 - 14 * √2) ∨
        z = 9 + 7 * √2 - 3 * √(20 + 14 * √2) ∨ z = 9 + 7 * √2 + 3 * √(20 + 14 * √2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad1 : √((9 - 7 * √2) ^ 2 + 1) = 3 * √(20 - 14 * √2) := by
    have hid : (9 - 7 * √2) ^ 2 + 1 = 9 * (20 - 14 * √2) := by linear_combination 49 * hs2
    rw [hid, Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrad2 : √((9 + 7 * √2) ^ 2 + 1) = 3 * √(20 + 14 * √2) := by
    have hid : (9 + 7 * √2) ^ 2 + 1 = 9 * (20 + 14 * √2) := by linear_combination 49 * hs2
    rw [hid, Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hquad : ∀ t : ℝ, 4 * t ^ 2 + 2 * (-36) * t + (-70 + 2) = 0 ↔
      t = 9 - 7 * √2 ∨ t = 9 + 7 * √2 := by
    intro t
    constructor
    · intro ht
      have hsq : (t - 9) ^ 2 = (7 * √2) ^ 2 := by linear_combination ht / 4 - 49 * hs2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl) <;> linear_combination 196 * hs2
  have hmain := quartic_skew_real_roots_iff (A := -36) (B := -70) (z := z) hquad
  have hlhs : z ^ 4 - 36 * z ^ 3 - 70 * z ^ 2 + 36 * z + 1 =
      z ^ 4 + (-36) * z ^ 3 + (-70) * z ^ 2 - (-36) * z + 1 := by ring
  rw [hlhs, hmain, hrad1, hrad2]

/-- Properties of the largest root `z* = 9 + 7 * √2 + 3 * √(20 + 14 * √2)` of the second
`x = 1` quartic: it satisfies the quartic, exceeds `λ₁(1) ^ 2`, yields a positive denominator and
arctangent argument `1`, and is the unique root strictly exceeding `λ₁(1) ^ 2`. -/
theorem lucasBalancingSq_one_root_props :
    let zStar := 9 + 7 * √2 + 3 * √(20 + 14 * √2)
    zStar ^ 4 - 36 * zStar ^ 3 - 70 * zStar ^ 2 + 36 * zStar + 1 = 0 ∧
      lambda1 1 ^ 2 < zStar ∧
      0 < zStar ^ 4 - 70 * zStar ^ 2 + 1 ∧
      36 * zStar * (zStar ^ 2 - 1) / (zStar ^ 4 - 70 * zStar ^ 2 + 1) = 1 ∧
      ∀ z : ℝ, z ^ 4 - 36 * z ^ 3 - 70 * z ^ 2 + 36 * z + 1 = 0 →
        lambda1 1 ^ 2 < z → z = zStar := by
  intro zStar
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlam_pos : 0 < lambda1 1 ^ 2 := pow_pos (lambda1_pos (by norm_num)) 2
  have h1_lt_lam : 1 < lambda1 1 ^ 2 := one_lt_pow₀ (one_lt_lambda1 (by norm_num)) (by norm_num)
  have hrad1 : 3 * √(20 - 14 * √2) = √((9 - 7 * √2) ^ 2 + 1) := by
    have hid : (9 - 7 * √2) ^ 2 + 1 = 9 * (20 - 14 * √2) := by linear_combination 49 * hs2
    rw [hid, Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrad2 : 3 * √(20 + 14 * √2) = √((9 + 7 * √2) ^ 2 + 1) := by
    have hid : (9 + 7 * √2) ^ 2 + 1 = 9 * (20 + 14 * √2) := by linear_combination 49 * hs2
    rw [hid, Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hroot : zStar ^ 4 - 36 * zStar ^ 3 - 70 * zStar ^ 2 + 36 * zStar + 1 = 0 :=
    (quartic_lucasBalancingSq_one_roots_iff zStar).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hgt_lam : lambda1 1 ^ 2 < zStar := by
    have h5sqrt2 : 5 * √2 < 9 := by
      have hsq : (5 * √2) ^ 2 < 9 ^ 2 := by
        rw [mul_pow, hs2]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    change lambda1 1 ^ 2 < 9 + 7 * √2 + 3 * √(20 + 14 * √2)
    rw [hrad2]
    refine lt_add_sqrt_sq_add_one_of_pos hlam_pos ?_
    rw [lambda1_one_sq_sub_inv]
    linarith
  have hden_eq : zStar ^ 4 - 70 * zStar ^ 2 + 1 = 36 * zStar * (zStar ^ 2 - 1) := by
    linear_combination hroot
  have hden_pos : 0 < zStar ^ 4 - 70 * zStar ^ 2 + 1 := by
    rw [hden_eq]
    have hz1 : 1 < zStar := h1_lt_lam.trans hgt_lam
    nlinarith
  have harg : 36 * zStar * (zStar ^ 2 - 1) / (zStar ^ 4 - 70 * zStar ^ 2 + 1) = 1 := by
    rw [← hden_eq, div_self hden_pos.ne']
  refine ⟨hroot, hgt_lam, hden_pos, harg, ?_⟩
  intro z hz hz_gt
  rcases (quartic_lucasBalancingSq_one_roots_iff z).mp hz with rfl | rfl | rfl | rfl
  · rw [hrad1] at hz_gt
    linarith [sub_sqrt_sq_add_one_lt_zero (9 - 7 * √2)]
  · exfalso
    have hlt : 9 - 7 * √2 + 3 * √(20 - 14 * √2) < lambda1 1 ^ 2 := by
      rw [hrad1]
      refine add_sqrt_sq_add_one_lt_of_pos hlam_pos ?_
      rw [lambda1_one_sq_sub_inv]
      have h9 : 9 < 7 * √2 := by
        have hsq : (9 : ℝ) ^ 2 < (7 * √2) ^ 2 := by
          rw [mul_pow, hs2]
          norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have h2pos : 0 ≤ √2 := Real.sqrt_nonneg 2
      linarith
    linarith
  · rw [hrad2] at hz_gt
    linarith [sub_sqrt_sq_add_one_lt_zero (9 + 7 * √2)]
  · rfl

end SecondXOneQuartic

/-! ### Even Lucas quartic (`L_{2m(2n + 1)} ^ 2`) -/

section EvenLucasQuartic

/-- Parameter `t(m)` for the largest root `t(m) + √(t(m) ^ 2 + 1)` of the even-indexed Lucas
quartic. -/
noncomputable def lucasEvenQuarticParam (m : ℕ) : ℝ :=
  ((Nat.lucas (2 * m) : ℝ) ^ 2 +
    √((Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16)) / 4

/-- Explicit definition of `lucasEvenQuarticParam`. -/
theorem lucasEvenQuarticParam_def (m : ℕ) :
    lucasEvenQuarticParam m =
      ((Nat.lucas (2 * m) : ℝ) ^ 2 +
        √((Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16)) / 4 :=
  rfl

/-- Companion parameter `t̃(m)` for the smaller pair of roots of the even-indexed Lucas
quartic. -/
noncomputable def lucasEvenQuarticTilde (m : ℕ) : ℝ :=
  ((Nat.lucas (2 * m) : ℝ) ^ 2 -
    √((Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16)) / 4

/-- Explicit definition of `lucasEvenQuarticTilde`. -/
theorem lucasEvenQuarticTilde_def (m : ℕ) :
    lucasEvenQuarticTilde m =
      ((Nat.lucas (2 * m) : ℝ) ^ 2 -
        √((Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16)) / 4 :=
  rfl

private lemma two_le_coe_lucas_even (m : ℕ) : (2 : ℝ) ≤ (Nat.lucas (2 * m) : ℝ) := by
  rw [coe_lucas_eq_goldenRatio_even, inv_pow]
  set x : ℝ := Real.goldenRatio ^ (2 * m)
  have hx : 0 < x := pow_pos Real.goldenRatio_pos _
  have hdiff : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have hnonneg : 0 ≤ x + x⁻¹ - 2 := by
    rw [hdiff]
    positivity
  linarith

private lemma lucas_even_disc_pos (m : ℕ) :
    0 < (Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16 := by
  have hL : (2 : ℝ) ≤ (Nat.lucas (2 * m) : ℝ) := two_le_coe_lucas_even m
  nlinarith [sq_nonneg ((Nat.lucas (2 * m) : ℝ) ^ 2 - 4)]

/-- Relation between `lucasEvenQuarticTilde m` and `-(a + √(a^2 - 8a - 16)) / 4` for
`a = -L_{2m}^2`. -/
theorem lucasEvenQuarticTilde_eq_neg_div (m : ℕ) :
    let a : ℝ := -(Nat.lucas (2 * m) : ℝ) ^ 2
    lucasEvenQuarticTilde m = -a / 4 - 1 / 4 * √(a ^ 2 - 8 * a - 16) := by
  intro a
  rw [lucasEvenQuarticTilde_def]
  have ha1 : -a = (Nat.lucas (2 * m) : ℝ) ^ 2 := by dsimp [a]; ring
  have ha2 : a ^ 2 - 8 * a - 16 =
      (Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16 := by
    dsimp [a]
    ring
  rw [ha2]
  linarith

/-- Relation between `lucasEvenQuarticParam m` and `-(a - √(a^2 - 8a - 16)) / 4` for
`a = -L_{2m}^2`. -/
theorem lucasEvenQuarticParam_eq_neg_div (m : ℕ) :
    let a : ℝ := -(Nat.lucas (2 * m) : ℝ) ^ 2
    lucasEvenQuarticParam m = -a / 4 + 1 / 4 * √(a ^ 2 - 8 * a - 16) := by
  intro a
  rw [lucasEvenQuarticParam_def]
  have ha2 : a ^ 2 - 8 * a - 16 =
      (Nat.lucas (2 * m) : ℝ) ^ 4 + 8 * (Nat.lucas (2 * m) : ℝ) ^ 2 - 16 := by
    dsimp [a]
    ring
  rw [ha2]
  dsimp [a]
  ring

/-- Radical simplification `√(t̃^2 + 1) = (1 / 2) * √((a^2 - 4a + a√(a^2 - 8a - 16)) / 2)` for
`a = -L_{2m}^2`. -/
theorem sqrt_lucasEvenQuarticTilde_sq_add_one (m : ℕ) :
    let a : ℝ := -(Nat.lucas (2 * m) : ℝ) ^ 2
    √(lucasEvenQuarticTilde m ^ 2 + 1) =
      1 / 2 * √((a ^ 2 - 4 * a + a * √(a ^ 2 - 8 * a - 16)) / 2) := by
  intro a
  set L : ℝ := (Nat.lucas (2 * m) : ℝ)
  have hdisc : 0 ≤ L ^ 4 + 8 * L ^ 2 - 16 := (lucas_even_disc_pos m).le
  have hsq : √(L ^ 4 + 8 * L ^ 2 - 16) ^ 2 = L ^ 4 + 8 * L ^ 2 - 16 := Real.sq_sqrt hdisc
  have ha2 : a ^ 2 - 8 * a - 16 = L ^ 4 + 8 * L ^ 2 - 16 := by dsimp [a]; ring
  have hid : lucasEvenQuarticTilde m ^ 2 + 1 =
      (1 / 4 : ℝ) * ((a ^ 2 - 4 * a + a * √(a ^ 2 - 8 * a - 16)) / 2) := by
    rw [lucasEvenQuarticTilde_def, ha2]
    dsimp [a, L]
    linear_combination hsq / 16
  rw [hid, Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Radical simplification `√(t^2 + 1) = (1 / 2) * √((a^2 - 4a - a√(a^2 - 8a - 16)) / 2)` for
`a = -L_{2m}^2`. -/
theorem sqrt_lucasEvenQuarticParam_sq_add_one (m : ℕ) :
    let a : ℝ := -(Nat.lucas (2 * m) : ℝ) ^ 2
    √(lucasEvenQuarticParam m ^ 2 + 1) =
      1 / 2 * √((a ^ 2 - 4 * a - a * √(a ^ 2 - 8 * a - 16)) / 2) := by
  intro a
  set L : ℝ := (Nat.lucas (2 * m) : ℝ)
  have hdisc : 0 ≤ L ^ 4 + 8 * L ^ 2 - 16 := (lucas_even_disc_pos m).le
  have hsq : √(L ^ 4 + 8 * L ^ 2 - 16) ^ 2 = L ^ 4 + 8 * L ^ 2 - 16 := Real.sq_sqrt hdisc
  have ha2 : a ^ 2 - 8 * a - 16 = L ^ 4 + 8 * L ^ 2 - 16 := by dsimp [a]; ring
  have hid : lucasEvenQuarticParam m ^ 2 + 1 =
      (1 / 4 : ℝ) * ((a ^ 2 - 4 * a - a * √(a ^ 2 - 8 * a - 16)) / 2) := by
    rw [lucasEvenQuarticParam_def, ha2]
    dsimp [a, L]
    linear_combination hsq / 16
  rw [hid, Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Complete real-root characterization of the even-indexed Lucas quartic in terms of
`lucasEvenQuarticTilde m` and `lucasEvenQuarticParam m`. -/
theorem quartic_lucasEven_roots_iff (m : ℕ) (z : ℝ) :
    z ^ 4 - (Nat.lucas (2 * m) : ℝ) ^ 2 * z ^ 3 -
        2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 +
        (Nat.lucas (2 * m) : ℝ) ^ 2 * z + 1 = 0 ↔
      z = lucasEvenQuarticTilde m - √(lucasEvenQuarticTilde m ^ 2 + 1) ∨
        z = lucasEvenQuarticTilde m + √(lucasEvenQuarticTilde m ^ 2 + 1) ∨
        z = lucasEvenQuarticParam m - √(lucasEvenQuarticParam m ^ 2 + 1) ∨
        z = lucasEvenQuarticParam m + √(lucasEvenQuarticParam m ^ 2 + 1) := by
  set L : ℝ := (Nat.lucas (2 * m) : ℝ)
  set D : ℝ := L ^ 4 + 8 * L ^ 2 - 16
  have hdisc : 0 ≤ D := (lucas_even_disc_pos m).le
  have hsq : √D ^ 2 = D := Real.sq_sqrt hdisc
  have hquad : ∀ t : ℝ, 4 * t ^ 2 + 2 * (-L ^ 2) * t + (-2 * (L ^ 2 - 1) + 2) = 0 ↔
      t = lucasEvenQuarticTilde m ∨ t = lucasEvenQuarticParam m := by
    intro t
    constructor
    · intro ht
      have hsqt : (4 * t - L ^ 2) ^ 2 = √D ^ 2 := by
        linear_combination 4 * ht - hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqt with h | h
      · exact Or.inr (by rw [lucasEvenQuarticParam_def]; dsimp [L, D] at h ⊢; linarith)
      · exact Or.inl (by rw [lucasEvenQuarticTilde_def]; dsimp [L, D] at h ⊢; linarith)
    · rintro (rfl | rfl)
      · rw [lucasEvenQuarticTilde_def]
        dsimp [L, D]
        linear_combination hsq / 4
      · rw [lucasEvenQuarticParam_def]
        dsimp [L, D]
        linear_combination hsq / 4
  have hmain :=
    quartic_skew_real_roots_iff (A := -L ^ 2) (B := -2 * (L ^ 2 - 1)) (z := z) hquad
  have hlhs : z ^ 4 - L ^ 2 * z ^ 3 - 2 * (L ^ 2 - 1) * z ^ 2 + L ^ 2 * z + 1 =
      z ^ 4 + (-L ^ 2) * z ^ 3 + (-2 * (L ^ 2 - 1)) * z ^ 2 - (-L ^ 2) * z + 1 := by ring
  rw [hlhs, hmain]

/-- Explicit radical form of `quartic_lucasEven_roots_iff` with `a = -L_{2m} ^ 2`. -/
theorem quartic_lucasEven_roots_explicit_iff (m : ℕ) (z : ℝ) :
    let a : ℝ := -(Nat.lucas (2 * m) : ℝ) ^ 2
    z ^ 4 + a * z ^ 3 + 2 * (a + 1) * z ^ 2 - a * z + 1 = 0 ↔
      z = -a / 4 - 1 / 4 * √(a ^ 2 - 8 * a - 16) -
          1 / 2 * √((a ^ 2 - 4 * a + a * √(a ^ 2 - 8 * a - 16)) / 2) ∨
        z = -a / 4 - 1 / 4 * √(a ^ 2 - 8 * a - 16) +
          1 / 2 * √((a ^ 2 - 4 * a + a * √(a ^ 2 - 8 * a - 16)) / 2) ∨
        z = -a / 4 + 1 / 4 * √(a ^ 2 - 8 * a - 16) -
          1 / 2 * √((a ^ 2 - 4 * a - a * √(a ^ 2 - 8 * a - 16)) / 2) ∨
        z = -a / 4 + 1 / 4 * √(a ^ 2 - 8 * a - 16) +
          1 / 2 * √((a ^ 2 - 4 * a - a * √(a ^ 2 - 8 * a - 16)) / 2) := by
  intro a
  have hlhs : z ^ 4 + a * z ^ 3 + 2 * (a + 1) * z ^ 2 - a * z + 1 =
      z ^ 4 - (Nat.lucas (2 * m) : ℝ) ^ 2 * z ^ 3 -
        2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 +
        (Nat.lucas (2 * m) : ℝ) ^ 2 * z + 1 := by
    dsimp [a]
    ring
  rw [hlhs, quartic_lucasEven_roots_iff, ← lucasEvenQuarticTilde_eq_neg_div m,
    ← lucasEvenQuarticParam_eq_neg_div m, ← sqrt_lucasEvenQuarticTilde_sq_add_one m,
    ← sqrt_lucasEvenQuarticParam_sq_add_one m]

/-- Specialization `m = 0` of `lucasEvenQuarticParam` and its largest quartic root. -/
theorem lucasEvenQuarticParam_zero :
    lucasEvenQuarticParam 0 = 1 + √2 ∧
      lucasEvenQuarticParam 0 + √(lucasEvenQuarticParam 0 ^ 2 + 1) = 1 + √2 + √(4 + 2 * √2) := by
  have ht : lucasEvenQuarticParam 0 = 1 + √2 := by
    rw [lucasEvenQuarticParam_def]
    simp only [Nat.mul_zero, Nat.lucas_zero, Nat.cast_ofNat]
    have h32 : √((2 : ℝ) ^ 4 + 8 * 2 ^ 2 - 16) = 4 * √2 := by
      rw [show (2 : ℝ) ^ 4 + 8 * 2 ^ 2 - 16 = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h32]
    ring
  refine ⟨ht, ?_⟩
  rw [ht]
  have hid : (1 + √2) ^ 2 + 1 = 4 + 2 * √2 := by
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hid]

/-- Specialization `m = 1` of `lucasEvenQuarticParam` and its largest quartic root. -/
theorem lucasEvenQuarticParam_one :
    lucasEvenQuarticParam 1 = (9 + √137) / 4 ∧
      lucasEvenQuarticParam 1 + √(lucasEvenQuarticParam 1 ^ 2 + 1) =
        (9 + √137 + 3 * √(26 + 2 * √137)) / 4 := by
  have ht : lucasEvenQuarticParam 1 = (9 + √137) / 4 := by
    rw [lucasEvenQuarticParam_def]
    simp only [Nat.mul_one, Nat.lucas_two, Nat.cast_ofNat]
    norm_num
  refine ⟨ht, ?_⟩
  rw [ht]
  have hid : ((9 + √137) / 4) ^ 2 + 1 = (9 / 16 : ℝ) * (26 + 2 * √137) := by
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 137) / 16
  rw [hid, Real.sqrt_mul (by norm_num), show √(9 / 16 : ℝ) = 3 / 4 by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Convergence, algebraic, and uniqueness properties of the largest root
`t(m) + √(t(m) ^ 2 + 1)` of the even-indexed Lucas quartic for all `m : ℕ`. -/
theorem lucasEven_root_props (m : ℕ) :
    let t := lucasEvenQuarticParam m
    let z := t + √(t ^ 2 + 1)
    Real.goldenRatio ^ (4 * m) < z ∧
      (m = 0 → 1 + √2 < z) ∧
      (m = 0 → 2 * z / (z ^ 2 - 1) = 1 / (1 + √2)) ∧
      z ^ 4 - (Nat.lucas (2 * m) : ℝ) ^ 2 * z ^ 3 -
          2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 +
          (Nat.lucas (2 * m) : ℝ) ^ 2 * z + 1 = 0 ∧
      0 < z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1 ∧
      (Nat.lucas (2 * m) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * z ^ 2 + 1) = 1 ∧
      ∀ w : ℝ,
        w ^ 4 - (Nat.lucas (2 * m) : ℝ) ^ 2 * w ^ 3 -
            2 * ((Nat.lucas (2 * m) : ℝ) ^ 2 - 1) * w ^ 2 +
            (Nat.lucas (2 * m) : ℝ) ^ 2 * w + 1 = 0 →
          Real.goldenRatio ^ (4 * m) < w → w = z := by
  intro t z
  set L : ℝ := (Nat.lucas (2 * m) : ℝ)
  have hL2 : 2 ≤ L := two_le_coe_lucas_even m
  have hphi_pos : 0 < Real.goldenRatio ^ (4 * m) := pow_pos Real.goldenRatio_pos _
  have hphi_ge1 : 1 ≤ Real.goldenRatio ^ (4 * m) := one_le_pow₀ Real.one_lt_goldenRatio.le
  have hphi_sub : Real.goldenRatio ^ (4 * m) - (Real.goldenRatio ^ (4 * m))⁻¹ < 2 * t := by
    set x : ℝ := Real.goldenRatio ^ (2 * m)
    have hx_pos : 0 < x := pow_pos Real.goldenRatio_pos _
    have hx_sq : x ^ 2 = Real.goldenRatio ^ (4 * m) := by
      dsimp [x]
      rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
    have hL_eq : L = x + x⁻¹ := by
      dsimp [L, x]
      rw [coe_lucas_eq_goldenRatio_even, inv_pow]
    have hL_sq : L ^ 2 - 2 = x ^ 2 + (x ^ 2)⁻¹ := by
      rw [hL_eq]
      field_simp
      ring
    have hlt_L : x ^ 2 - (x ^ 2)⁻¹ < L ^ 2 - 2 := by
      rw [hL_sq]
      have hinv_pos : 0 < (x ^ 2)⁻¹ := inv_pos.mpr (pow_pos hx_pos 2)
      linarith
    have hdisc : 0 ≤ L ^ 4 + 8 * L ^ 2 - 16 := (lucas_even_disc_pos m).le
    have hlt_rad : L ^ 2 - 4 < √(L ^ 4 + 8 * L ^ 2 - 16) := by
      have hsq : (L ^ 2 - 4) ^ 2 < L ^ 4 + 8 * L ^ 2 - 16 := by nlinarith
      exact Real.lt_sqrt_of_sq_lt hsq
    have h2t : 2 * t = (L ^ 2 + √(L ^ 4 + 8 * L ^ 2 - 16)) / 2 := by
      dsimp [t]
      rw [lucasEvenQuarticParam_def]
      ring
    rw [← hx_sq]
    linarith
  have hgt_phi : Real.goldenRatio ^ (4 * m) < z :=
    lt_add_sqrt_sq_add_one_of_pos hphi_pos hphi_sub
  have hm0_gt : m = 0 → 1 + √2 < z := by
    rintro rfl
    have h0 := lucasEvenQuarticParam_zero.2
    have hpos : 0 < √(4 + 2 * √2) := Real.sqrt_pos.mpr (by positivity)
    change 1 + √2 < lucasEvenQuarticParam 0 + √(lucasEvenQuarticParam 0 ^ 2 + 1)
    linarith
  have hm0_arg : m = 0 → 2 * z / (z ^ 2 - 1) = 1 / (1 + √2) := by
    rintro rfl
    have hz_pos : 0 < z := zero_lt_add_sqrt_sq_add_one t
    have hz1 : 1 < z := by simpa using hgt_phi
    have hz2m1 : z ^ 2 - 1 ≠ 0 := by nlinarith
    have hsub : z - z⁻¹ = 2 * (1 + √2) := by
      have h := ((sub_inv_eq_two_mul_iff_real t z).mpr (Or.inr rfl)).2
      have ht0 : t = 1 + √2 := lucasEvenQuarticParam_zero.1
      rwa [ht0] at h
    have hz_eq : z ^ 2 - 1 = 2 * (1 + √2) * z := by
      have hid : z * (z - z⁻¹) = z ^ 2 - 1 := by
        field_simp
      rw [← hid, hsub]
      ring
    have h12 : 1 + √2 ≠ 0 := by positivity
    rw [hz_eq]
    field_simp
  have hroot : z ^ 4 - L ^ 2 * z ^ 3 - 2 * (L ^ 2 - 1) * z ^ 2 + L ^ 2 * z + 1 = 0 :=
    (quartic_lucasEven_roots_iff m z).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hden_eq : z ^ 4 - 2 * (L ^ 2 - 1) * z ^ 2 + 1 = L ^ 2 * z * (z ^ 2 - 1) := by
    linear_combination hroot
  have hz1 : 1 < z := hphi_ge1.trans_lt hgt_phi
  have hden_pos : 0 < z ^ 4 - 2 * (L ^ 2 - 1) * z ^ 2 + 1 := by
    rw [hden_eq]
    have hL2pos : 0 < L ^ 2 := by positivity
    have hzm1 : 0 < z ^ 2 - 1 := by nlinarith
    positivity
  have harg : L ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (L ^ 2 - 1) * z ^ 2 + 1) = 1 := by
    rw [← hden_eq, div_self hden_pos.ne']
  refine ⟨hgt_phi, hm0_gt, hm0_arg, hroot, hden_pos, harg, ?_⟩
  intro w hw hw_gt
  rcases (quartic_lucasEven_roots_iff m w).mp hw with rfl | rfl | rfl | rfl
  · linarith [sub_sqrt_sq_add_one_lt_zero (lucasEvenQuarticTilde m)]
  · exfalso
    have htilde_neg : lucasEvenQuarticTilde m < 0 := by
      rw [lucasEvenQuarticTilde_def]
      have hL_lt_rad : L ^ 2 < √(L ^ 4 + 8 * L ^ 2 - 16) := by
        have hsq : (L ^ 2) ^ 2 < L ^ 4 + 8 * L ^ 2 - 16 := by nlinarith
        exact Real.lt_sqrt_of_sq_lt hsq
      linarith
    have hphi_sub_nonneg : 0 ≤ Real.goldenRatio ^ (4 * m) - (Real.goldenRatio ^ (4 * m))⁻¹ := by
      have hinv_le : (Real.goldenRatio ^ (4 * m))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
      linarith
    have hlt_phi : lucasEvenQuarticTilde m + √(lucasEvenQuarticTilde m ^ 2 + 1) <
        Real.goldenRatio ^ (4 * m) :=
      add_sqrt_sq_add_one_lt_of_pos hphi_pos (by linarith)
    linarith
  · linarith [sub_sqrt_sq_add_one_lt_zero t]
  · rfl

end EvenLucasQuartic

/-! ### Even Fibonacci quartic (`F_{2m(2n + 1)} ^ 2`) -/

section EvenFibQuartic

/-- Parameter `s(m)` for the even-indexed Fibonacci quartic (`2 ≤ m`). -/
noncomputable def fibEvenQuarticParam (m : ℕ) : ℝ :=
  (5 * (Nat.fib (2 * m) : ℝ) ^ 2 +
    √(25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16)) / 4

/-- Explicit definition of `fibEvenQuarticParam`. -/
theorem fibEvenQuarticParam_def (m : ℕ) :
    fibEvenQuarticParam m =
      (5 * (Nat.fib (2 * m) : ℝ) ^ 2 +
        √(25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16)) / 4 :=
  rfl

/-- Companion parameter `s̃(m)` for the even-indexed Fibonacci quartic (`2 ≤ m`). -/
noncomputable def fibEvenQuarticTilde (m : ℕ) : ℝ :=
  (5 * (Nat.fib (2 * m) : ℝ) ^ 2 -
    √(25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16)) / 4

/-- Explicit definition of `fibEvenQuarticTilde`. -/
theorem fibEvenQuarticTilde_def (m : ℕ) :
    fibEvenQuarticTilde m =
      (5 * (Nat.fib (2 * m) : ℝ) ^ 2 -
        √(25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16)) / 4 :=
  rfl

/-- For `m = 0`, the even-indexed Fibonacci quartic reduces to `(z ^ 2 + 1) ^ 2 = 0`, has no real
roots, and has only the complex roots `±i` of modulus `1 ≤ φ ^ 0`. -/
theorem quartic_fibEven_zero_complex :
    (∀ z : ℝ, z ^ 4 + 2 * z ^ 2 + 1 ≠ 0) ∧
      (∀ z : ℂ, z ^ 4 + 2 * z ^ 2 + 1 = (z ^ 2 + 1) ^ 2) ∧
      (∀ z : ℂ, z ^ 4 + 2 * z ^ 2 + 1 = 0 ↔ z = Complex.I ∨ z = -Complex.I) ∧
      ∀ z : ℂ, z ^ 4 + 2 * z ^ 2 + 1 = 0 → ‖z‖ = 1 ∧ ‖z‖ ≤ Real.goldenRatio ^ 0 := by
  have hreal : ∀ z : ℝ, z ^ 4 + 2 * z ^ 2 + 1 ≠ 0 := fun z hz ↦ by nlinarith [sq_nonneg (z ^ 2 + 1)]
  have hfac : ∀ z : ℂ, z ^ 4 + 2 * z ^ 2 + 1 = (z ^ 2 + 1) ^ 2 := fun z ↦ by ring
  have hiff : ∀ z : ℂ, z ^ 4 + 2 * z ^ 2 + 1 = 0 ↔ z = Complex.I ∨ z = -Complex.I := by
    intro z
    rw [hfac, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
    have hid : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by
      rw [show (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 by ring, Complex.I_sq]
      ring
    rw [hid, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  refine ⟨hreal, hfac, hiff, ?_⟩
  intro z hz
  rcases (hiff z).mp hz with rfl | rfl
  · simp
  · simp

/-- For `m = 1`, `z ^ 4 - 5 * z ^ 3 + 12 * z ^ 2 + 5 * z + 1 = 0` has no real roots, and every
complex root satisfies `z - z⁻¹ = (5 ± √31 * i) / 2` and `‖z‖ < φ ^ 4`. -/
theorem quartic_fibEven_one_complex :
    (∀ z : ℝ, z ^ 4 - 5 * z ^ 3 + 12 * z ^ 2 + 5 * z + 1 ≠ 0) ∧
      ∀ z : ℂ, z ^ 4 - 5 * z ^ 3 + 12 * z ^ 2 + 5 * z + 1 = 0 →
        (z - z⁻¹ = (5 - √31 * Complex.I) / 2 ∨ z - z⁻¹ = (5 + √31 * Complex.I) / 2) ∧
          ‖z‖ < Real.goldenRatio ^ 4 := by
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨_, hu⟩ := (quartic_skew_eq_zero_iff (-5 : ℝ) 12 z).mp (by linear_combination hz)
    nlinarith [sq_nonneg (z - z⁻¹ - 5 / 2)]
  · intro z hz
    have hz_sk : z ^ 4 + (-5 : ℂ) * z ^ 3 + 12 * z ^ 2 - (-5 : ℂ) * z + 1 = 0 := by
      linear_combination hz
    obtain ⟨hz0, hu⟩ := (quartic_skew_eq_zero_iff (-5 : ℂ) 12 z).mp hz_sk
    have hs31 : ((√31 : ℝ) : ℂ) ^ 2 = 31 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
    have hsq : ((z - z⁻¹) - 5 / 2) ^ 2 = (√31 * Complex.I / 2) ^ 2 := by
      rw [sub_sq]
      conv_rhs => rw [div_pow, mul_pow, hs31, Complex.I_sq]
      linear_combination hu
    have hbranch : z - z⁻¹ = (5 - √31 * Complex.I) / 2 ∨
        z - z⁻¹ = (5 + √31 * Complex.I) / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inr (by linear_combination h)
      · exact Or.inl (by linear_combination h)
    refine ⟨hbranch, ?_⟩
    set u : ℂ := z - z⁻¹
    have hquad : z ^ 2 = u * z + 1 := by
      have h := (sub_inv_eq_two_mul_iff_complex (u / 2) z).mp ⟨hz0, by ring⟩
      linear_combination h
    have hu_norm : ‖u‖ < 4 := by
      have hnorm_sq : ‖u‖ ^ 2 = 14 := by
        have h2sq : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
        rcases hbranch with h | h <;> rw [h]
        · have hu_eq : (5 - √31 * Complex.I) / 2 = ((5 : ℝ) + (-√31 : ℝ) * Complex.I) / 2 := by
            push_cast
            ring
          rw [hu_eq, Complex.sq_norm, Complex.normSq_div, Complex.normSq_add_mul_I, h2sq]
          linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31) / 4
        · have hu_eq : (5 + √31 * Complex.I) / 2 = ((5 : ℝ) + (√31 : ℝ) * Complex.I) / 2 := by
            push_cast
            ring
          rw [hu_eq, Complex.sq_norm, Complex.normSq_div, Complex.normSq_add_mul_I, h2sq]
          linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31) / 4
      nlinarith [norm_nonneg u]
    have hz_ineq : ‖z‖ ^ 2 ≤ 4 * ‖z‖ + 1 := by
      calc
        ‖z‖ ^ 2 = ‖z ^ 2‖ := (Complex.norm_pow z 2).symm
        _ = ‖u * z + 1‖ := by rw [hquad]
        _ ≤ ‖u * z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖u‖ * ‖z‖ + 1 := by
          rw [Complex.norm_mul, show ‖(1 : ℂ)‖ = 1 by simp]
        _ ≤ 4 * ‖z‖ + 1 := by nlinarith [norm_nonneg z]
    have hz_lt_five : ‖z‖ < 5 := by nlinarith [norm_nonneg z]
    have hfive_lt_phi4 : (5 : ℝ) < Real.goldenRatio ^ 4 := by
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
        linear_combination (Real.goldenRatio ^ 2 + Real.goldenRatio + 2) * hsq
      have hs5 : 1 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
      rw [h4, Real.goldenRatio]
      linarith
    exact hz_lt_five.trans hfive_lt_phi4

private lemma three_le_coe_fib_even {m : ℕ} (hm : 2 ≤ m) : (3 : ℝ) ≤ (Nat.fib (2 * m) : ℝ) := by
  have hfib : 3 ≤ Nat.fib (2 * m) := by
    calc
      3 = Nat.fib 4 := by decide
      _ ≤ Nat.fib (2 * m) := Nat.fib_mono (by omega)
  exact_mod_cast hfib

private lemma fib_even_disc_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < 25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16 := by
  have hF : (3 : ℝ) ≤ (Nat.fib (2 * m) : ℝ) := three_le_coe_fib_even hm
  nlinarith [sq_nonneg ((Nat.fib (2 * m) : ℝ) ^ 2 - 9)]

/-- Relation between `fibEvenQuarticTilde m` and `-(b + √(b^2 + 8b - 16)) / 4` for
`b = -5 * F_{2m}^2`. -/
theorem fibEvenQuarticTilde_eq_neg_div (m : ℕ) :
    let b : ℝ := -5 * (Nat.fib (2 * m) : ℝ) ^ 2
    fibEvenQuarticTilde m = -b / 4 - 1 / 4 * √(b ^ 2 + 8 * b - 16) := by
  intro b
  rw [fibEvenQuarticTilde_def]
  have hb2 : b ^ 2 + 8 * b - 16 =
      25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16 := by
    dsimp [b]
    ring
  rw [hb2]
  dsimp [b]
  ring

/-- Relation between `fibEvenQuarticParam m` and `-(b - √(b^2 + 8b - 16)) / 4` for
`b = -5 * F_{2m}^2`. -/
theorem fibEvenQuarticParam_eq_neg_div (m : ℕ) :
    let b : ℝ := -5 * (Nat.fib (2 * m) : ℝ) ^ 2
    fibEvenQuarticParam m = -b / 4 + 1 / 4 * √(b ^ 2 + 8 * b - 16) := by
  intro b
  rw [fibEvenQuarticParam_def]
  have hb2 : b ^ 2 + 8 * b - 16 =
      25 * (Nat.fib (2 * m) : ℝ) ^ 4 - 40 * (Nat.fib (2 * m) : ℝ) ^ 2 - 16 := by
    dsimp [b]
    ring
  rw [hb2]
  dsimp [b]
  ring

/-- Radical simplification `√(s̃^2 + 1) = (1 / 2) * √((b^2 + 4b + b√(b^2 + 8b - 16)) / 2)` for
`2 ≤ m` and `b = -5 * F_{2m}^2`. -/
theorem sqrt_fibEvenQuarticTilde_sq_add_one {m : ℕ} (hm : 2 ≤ m) :
    let b : ℝ := -5 * (Nat.fib (2 * m) : ℝ) ^ 2
    √(fibEvenQuarticTilde m ^ 2 + 1) =
      1 / 2 * √((b ^ 2 + 4 * b + b * √(b ^ 2 + 8 * b - 16)) / 2) := by
  intro b
  set F : ℝ := (Nat.fib (2 * m) : ℝ)
  have hdisc : 0 ≤ 25 * F ^ 4 - 40 * F ^ 2 - 16 := (fib_even_disc_pos hm).le
  have hsq : √(25 * F ^ 4 - 40 * F ^ 2 - 16) ^ 2 = 25 * F ^ 4 - 40 * F ^ 2 - 16 :=
    Real.sq_sqrt hdisc
  have hb2 : b ^ 2 + 8 * b - 16 = 25 * F ^ 4 - 40 * F ^ 2 - 16 := by dsimp [b]; ring
  have hid : fibEvenQuarticTilde m ^ 2 + 1 =
      (1 / 4 : ℝ) * ((b ^ 2 + 4 * b + b * √(b ^ 2 + 8 * b - 16)) / 2) := by
    rw [fibEvenQuarticTilde_def, hb2]
    dsimp [b, F]
    linear_combination hsq / 16
  rw [hid, Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Radical simplification `√(s^2 + 1) = (1 / 2) * √((b^2 + 4b - b√(b^2 + 8b - 16)) / 2)` for
`2 ≤ m` and `b = -5 * F_{2m}^2`. -/
theorem sqrt_fibEvenQuarticParam_sq_add_one {m : ℕ} (hm : 2 ≤ m) :
    let b : ℝ := -5 * (Nat.fib (2 * m) : ℝ) ^ 2
    √(fibEvenQuarticParam m ^ 2 + 1) =
      1 / 2 * √((b ^ 2 + 4 * b - b * √(b ^ 2 + 8 * b - 16)) / 2) := by
  intro b
  set F : ℝ := (Nat.fib (2 * m) : ℝ)
  have hdisc : 0 ≤ 25 * F ^ 4 - 40 * F ^ 2 - 16 := (fib_even_disc_pos hm).le
  have hsq : √(25 * F ^ 4 - 40 * F ^ 2 - 16) ^ 2 = 25 * F ^ 4 - 40 * F ^ 2 - 16 :=
    Real.sq_sqrt hdisc
  have hb2 : b ^ 2 + 8 * b - 16 = 25 * F ^ 4 - 40 * F ^ 2 - 16 := by dsimp [b]; ring
  have hid : fibEvenQuarticParam m ^ 2 + 1 =
      (1 / 4 : ℝ) * ((b ^ 2 + 4 * b - b * √(b ^ 2 + 8 * b - 16)) / 2) := by
    rw [fibEvenQuarticParam_def, hb2]
    dsimp [b, F]
    linear_combination hsq / 16
  rw [hid, Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Complete real-root characterization of the even-indexed Fibonacci quartic for `2 ≤ m` in
terms of `fibEvenQuarticTilde m` and `fibEvenQuarticParam m`. -/
theorem quartic_fibEven_roots_iff {m : ℕ} (hm : 2 ≤ m) (z : ℝ) :
    z ^ 4 - 5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z ^ 3 +
        2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 +
        5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z + 1 = 0 ↔
      z = fibEvenQuarticTilde m - √(fibEvenQuarticTilde m ^ 2 + 1) ∨
        z = fibEvenQuarticTilde m + √(fibEvenQuarticTilde m ^ 2 + 1) ∨
        z = fibEvenQuarticParam m - √(fibEvenQuarticParam m ^ 2 + 1) ∨
        z = fibEvenQuarticParam m + √(fibEvenQuarticParam m ^ 2 + 1) := by
  set F : ℝ := (Nat.fib (2 * m) : ℝ)
  set D : ℝ := 25 * F ^ 4 - 40 * F ^ 2 - 16
  have hdisc : 0 ≤ D := (fib_even_disc_pos hm).le
  have hsq : √D ^ 2 = D := Real.sq_sqrt hdisc
  have hquad : ∀ t : ℝ,
      4 * t ^ 2 + 2 * (-5 * F ^ 2) * t + (2 * (5 * F ^ 2 + 1) + 2) = 0 ↔
        t = fibEvenQuarticTilde m ∨ t = fibEvenQuarticParam m := by
    intro t
    constructor
    · intro ht
      have hsqt : (4 * t - 5 * F ^ 2) ^ 2 = √D ^ 2 := by
        linear_combination 4 * ht - hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqt with h | h
      · exact Or.inr (by rw [fibEvenQuarticParam_def]; dsimp [F, D] at h ⊢; linarith)
      · exact Or.inl (by rw [fibEvenQuarticTilde_def]; dsimp [F, D] at h ⊢; linarith)
    · rintro (rfl | rfl)
      · rw [fibEvenQuarticTilde_def]
        dsimp [F, D]
        linear_combination hsq / 4
      · rw [fibEvenQuarticParam_def]
        dsimp [F, D]
        linear_combination hsq / 4
  have hmain :=
    quartic_skew_real_roots_iff (A := -5 * F ^ 2) (B := 2 * (5 * F ^ 2 + 1)) (z := z) hquad
  have hlhs : z ^ 4 - 5 * F ^ 2 * z ^ 3 + 2 * (5 * F ^ 2 + 1) * z ^ 2 + 5 * F ^ 2 * z + 1 =
      z ^ 4 + (-5 * F ^ 2) * z ^ 3 + 2 * (5 * F ^ 2 + 1) * z ^ 2 - (-5 * F ^ 2) * z + 1 := by
    ring
  rw [hlhs, hmain]

/-- Explicit radical form of `quartic_fibEven_roots_iff` for `2 ≤ m` with `b = -5 * F_{2m} ^ 2`. -/
theorem quartic_fibEven_roots_explicit_iff {m : ℕ} (hm : 2 ≤ m) (z : ℝ) :
    let b : ℝ := -5 * (Nat.fib (2 * m) : ℝ) ^ 2
    z ^ 4 + b * z ^ 3 + 2 * (1 - b) * z ^ 2 - b * z + 1 = 0 ↔
      z = -b / 4 - 1 / 4 * √(b ^ 2 + 8 * b - 16) -
          1 / 2 * √((b ^ 2 + 4 * b + b * √(b ^ 2 + 8 * b - 16)) / 2) ∨
        z = -b / 4 - 1 / 4 * √(b ^ 2 + 8 * b - 16) +
          1 / 2 * √((b ^ 2 + 4 * b + b * √(b ^ 2 + 8 * b - 16)) / 2) ∨
        z = -b / 4 + 1 / 4 * √(b ^ 2 + 8 * b - 16) -
          1 / 2 * √((b ^ 2 + 4 * b - b * √(b ^ 2 + 8 * b - 16)) / 2) ∨
        z = -b / 4 + 1 / 4 * √(b ^ 2 + 8 * b - 16) +
          1 / 2 * √((b ^ 2 + 4 * b - b * √(b ^ 2 + 8 * b - 16)) / 2) := by
  intro b
  have hlhs : z ^ 4 + b * z ^ 3 + 2 * (1 - b) * z ^ 2 - b * z + 1 =
      z ^ 4 - 5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z ^ 3 +
        2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 +
        5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z + 1 := by
    dsimp [b]
    ring
  rw [hlhs, quartic_fibEven_roots_iff hm, ← fibEvenQuarticTilde_eq_neg_div m,
    ← fibEvenQuarticParam_eq_neg_div m, ← sqrt_fibEvenQuarticTilde_sq_add_one hm,
    ← sqrt_fibEvenQuarticParam_sq_add_one hm]

/-- For `2 ≤ m`, every real root of the even-indexed Fibonacci quartic satisfies
`z < φ ^ (4m)`, so no root exceeds the convergence threshold. -/
theorem quartic_fibEven_root_lt_goldenRatio {m : ℕ} (hm : 2 ≤ m) {z : ℝ}
    (hz : z ^ 4 - 5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z ^ 3 +
        2 * (5 * (Nat.fib (2 * m) : ℝ) ^ 2 + 1) * z ^ 2 +
        5 * (Nat.fib (2 * m) : ℝ) ^ 2 * z + 1 = 0) :
    z < Real.goldenRatio ^ (4 * m) := by
  set F : ℝ := (Nat.fib (2 * m) : ℝ)
  have hphi_pos : 0 < Real.goldenRatio ^ (4 * m) := pow_pos Real.goldenRatio_pos _
  have hF3 : 3 ≤ F := three_le_coe_fib_even hm
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfive_F2 : 5 * F ^ 2 = Real.goldenRatio ^ (4 * m) - 2 + (Real.goldenRatio ^ (4 * m))⁻¹ := by
    have hbin : √5 * F = Real.goldenRatio ^ (2 * m) - Real.goldenRatio⁻¹ ^ (2 * m) := by
      have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
      have heven : (-Real.goldenRatio⁻¹) ^ (2 * m) = Real.goldenRatio⁻¹ ^ (2 * m) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      dsimp [F]
      rw [Real.coe_fib_eq, hpsi, heven]
      have hs5_ne : √5 ≠ 0 := by positivity
      field_simp
    have hpow4 : (Real.goldenRatio ^ (2 * m)) ^ 2 = Real.goldenRatio ^ (4 * m) := by
      rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
    have hinv4 : (Real.goldenRatio⁻¹ ^ (2 * m)) ^ 2 = (Real.goldenRatio ^ (4 * m))⁻¹ := by
      rw [← pow_mul, inv_pow, show 2 * m * 2 = 4 * m by ring]
    have hprod : Real.goldenRatio ^ (2 * m) * Real.goldenRatio⁻¹ ^ (2 * m) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_pos.ne', one_pow]
    have hsqF : (√5 * F) ^ 2 = (Real.goldenRatio ^ (2 * m) - Real.goldenRatio⁻¹ ^ (2 * m)) ^ 2 :=
      congrArg (· ^ 2) hbin
    rw [mul_pow, hs5, sub_sq, hpow4, hinv4, mul_assoc 2, hprod, mul_one] at hsqF
    linarith
  have hinv_lt : (Real.goldenRatio ^ (4 * m))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ Real.one_lt_goldenRatio (by omega))
  have hF_lt_phi : 5 * F ^ 2 < Real.goldenRatio ^ (4 * m) - (Real.goldenRatio ^ (4 * m))⁻¹ := by
    linarith
  have hdisc_lt : √(25 * F ^ 4 - 40 * F ^ 2 - 16) < 5 * F ^ 2 := by
    have hlt : 25 * F ^ 4 - 40 * F ^ 2 - 16 < (5 * F ^ 2) ^ 2 := by nlinarith
    exact Real.sqrt_lt' (by positivity) |>.mpr hlt
  have hdisc_nonneg : 0 ≤ √(25 * F ^ 4 - 40 * F ^ 2 - 16) := Real.sqrt_nonneg _
  have h2s : 2 * fibEvenQuarticParam m <
      Real.goldenRatio ^ (4 * m) - (Real.goldenRatio ^ (4 * m))⁻¹ := by
    rw [fibEvenQuarticParam_def]
    change 2 * ((5 * F ^ 2 + √(25 * F ^ 4 - 40 * F ^ 2 - 16)) / 4) <
      Real.goldenRatio ^ (4 * m) - (Real.goldenRatio ^ (4 * m))⁻¹
    linarith
  have h2st : 2 * fibEvenQuarticTilde m ≤ 2 * fibEvenQuarticParam m := by
    rw [fibEvenQuarticTilde_def, fibEvenQuarticParam_def]
    linarith
  rcases (quartic_fibEven_roots_iff hm z).mp hz with rfl | rfl | rfl | rfl
  · exact (sub_sqrt_sq_add_one_lt_zero (fibEvenQuarticTilde m)).trans hphi_pos
  · exact add_sqrt_sq_add_one_lt_of_pos hphi_pos (lt_of_le_of_lt h2st h2s)
  · exact (sub_sqrt_sq_add_one_lt_zero (fibEvenQuarticParam m)).trans hphi_pos
  · exact add_sqrt_sq_add_one_lt_of_pos hphi_pos h2s

end EvenFibQuartic

/-! ### Castellanos' odd-Fibonacci squared root -/

section CastellanosSqRoot

/-- Parameter `t(m)` for Castellanos' squared odd-Fibonacci series for `π / 20`. -/
noncomputable def castellanosSqParam (m : ℕ) : ℝ :=
  5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 / 4 *
    (1 + √(1 + (16 / 25 * (5 / 2 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) /
      (Nat.fib (2 * m + 1) : ℝ) ^ 4)))

/-- Explicit definition of `castellanosSqParam`. -/
theorem castellanosSqParam_def (m : ℕ) :
    castellanosSqParam m =
      5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 / 4 *
        (1 + √(1 + (16 / 25 * (5 / 2 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) /
          (Nat.fib (2 * m + 1) : ℝ) ^ 4))) :=
  rfl

private lemma one_le_coe_fib_odd (m : ℕ) : (1 : ℝ) ≤ (Nat.fib (2 * m + 1) : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.fib_pos.mpr (by omega))

private lemma castellanosSqParam_eq (m : ℕ) :
    castellanosSqParam m =
      (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 +
        √(25 * (Nat.fib (2 * m + 1) : ℝ) ^ 4 + 40 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 16)) / 4 := by
  set F : ℝ := (Nat.fib (2 * m + 1) : ℝ)
  have hF1 : 1 ≤ F := one_le_coe_fib_odd m
  have hF_ne : F ≠ 0 := by linarith
  have hinside :
      1 + 16 / 25 * (5 / 2 * F ^ 2 - 1) / F ^ 4 =
        (25 * F ^ 4 + 40 * F ^ 2 - 16) / (5 * F ^ 2) ^ 2 := by
    field_simp
    ring
  have hsqrt :
      √((25 * F ^ 4 + 40 * F ^ 2 - 16) / (5 * F ^ 2) ^ 2) =
        √(25 * F ^ 4 + 40 * F ^ 2 - 16) / (5 * F ^ 2) := by
    rw [Real.sqrt_div (by nlinarith), Real.sqrt_sq (by positivity)]
  rw [castellanosSqParam_def]
  change 5 * F ^ 2 / 4 * (1 + √(1 + 16 / 25 * (5 / 2 * F ^ 2 - 1) / F ^ 4)) =
    (5 * F ^ 2 + √(25 * F ^ 4 + 40 * F ^ 2 - 16)) / 4
  rw [hinside, hsqrt]
  field_simp

/-- Specialization `m = 0` of Castellanos' parameter and root: `t(0) = 3` and
`t(0) + √(t(0) ^ 2 + 1) = 3 + √10`. -/
theorem castellanosSqParam_zero :
    castellanosSqParam 0 = 3 ∧
      castellanosSqParam 0 + √(castellanosSqParam 0 ^ 2 + 1) = 3 + √10 := by
  have ht : castellanosSqParam 0 = 3 := by
    rw [castellanosSqParam_eq]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.fib_one, Nat.cast_one]
    rw [show (25 : ℝ) * 1 ^ 4 + 40 * 1 ^ 2 - 16 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨ht, ?_⟩
  rw [ht]
  norm_num

/-- Golden-ratio convergence threshold, positive denominator, and arctangent argument
verification for Castellanos' squared odd-Fibonacci root `t(m) + √(t(m) ^ 2 + 1)`. -/
theorem castellanosSq_root_props (m : ℕ) :
    let t := castellanosSqParam m
    let z := t + √(t ^ 2 + 1)
    Real.goldenRatio ^ (4 * m + 2) < z ∧
      0 < z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1 ∧
      5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 * z * (z ^ 2 - 1) /
          (z ^ 4 - 2 * (5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 1) * z ^ 2 + 1) = 1 := by
  intro t z
  set F : ℝ := (Nat.fib (2 * m + 1) : ℝ)
  have hF1 : 1 ≤ F := one_le_coe_fib_odd m
  have hphi_pos : 0 < Real.goldenRatio ^ (4 * m + 2) := pow_pos Real.goldenRatio_pos _
  have hphi_gt1 : 1 < Real.goldenRatio ^ (4 * m + 2) :=
    one_lt_pow₀ Real.one_lt_goldenRatio (by omega)
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfive_F2 :
      5 * F ^ 2 = Real.goldenRatio ^ (4 * m + 2) + 2 + (Real.goldenRatio ^ (4 * m + 2))⁻¹ := by
    have hbin : √5 * F = Real.goldenRatio ^ (2 * m + 1) + Real.goldenRatio⁻¹ ^ (2 * m + 1) := by
      have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
      have hodd : (-Real.goldenRatio⁻¹) ^ (2 * m + 1) = -(Real.goldenRatio⁻¹ ^ (2 * m + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
      dsimp [F]
      rw [Real.coe_fib_eq, hpsi, hodd, sub_neg_eq_add]
      have hs5_ne : √5 ≠ 0 := by positivity
      field_simp
    have hpow4 : (Real.goldenRatio ^ (2 * m + 1)) ^ 2 = Real.goldenRatio ^ (4 * m + 2) := by
      rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring]
    have hinv4 : (Real.goldenRatio⁻¹ ^ (2 * m + 1)) ^ 2 = (Real.goldenRatio ^ (4 * m + 2))⁻¹ := by
      rw [← pow_mul, inv_pow, show (2 * m + 1) * 2 = 4 * m + 2 by ring]
    have hprod : Real.goldenRatio ^ (2 * m + 1) * Real.goldenRatio⁻¹ ^ (2 * m + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_pos.ne', one_pow]
    have hsqF : (√5 * F) ^ 2 =
        (Real.goldenRatio ^ (2 * m + 1) + Real.goldenRatio⁻¹ ^ (2 * m + 1)) ^ 2 :=
      congrArg (· ^ 2) hbin
    rw [mul_pow, hs5, add_sq, hpow4, hinv4, mul_assoc 2, hprod, mul_one] at hsqF
    linarith
  have hinv_pos : 0 < (Real.goldenRatio ^ (4 * m + 2))⁻¹ := inv_pos.mpr hphi_pos
  have hlt_rad : 5 * F ^ 2 < √(25 * F ^ 4 + 40 * F ^ 2 - 16) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  have ht_eq : t = (5 * F ^ 2 + √(25 * F ^ 4 + 40 * F ^ 2 - 16)) / 4 :=
    castellanosSqParam_eq m
  have hcmp : Real.goldenRatio ^ (4 * m + 2) - (Real.goldenRatio ^ (4 * m + 2))⁻¹ < 2 * t := by
    linarith
  have hgt_phi : Real.goldenRatio ^ (4 * m + 2) < z :=
    lt_add_sqrt_sq_add_one_of_pos hphi_pos hcmp
  have hdisc : 0 ≤ 25 * F ^ 4 + 40 * F ^ 2 - 16 := by nlinarith
  have hsq : √(25 * F ^ 4 + 40 * F ^ 2 - 16) ^ 2 = 25 * F ^ 4 + 40 * F ^ 2 - 16 :=
    Real.sq_sqrt hdisc
  have hquad : 4 * t ^ 2 + 2 * (-5 * F ^ 2) * t + (-2 * (5 * F ^ 2 - 1) + 2) = 0 := by
    rw [ht_eq]
    linear_combination hsq / 4
  have hz_pos : 0 < z := zero_lt_add_sqrt_sq_add_one t
  have hsub : z - z⁻¹ = 2 * t := ((sub_inv_eq_two_mul_iff_real t z).mpr (Or.inr rfl)).2
  have hquart : z ^ 4 - 5 * F ^ 2 * z ^ 3 - 2 * (5 * F ^ 2 - 1) * z ^ 2 + 5 * F ^ 2 * z + 1 =
      0 := by
    have hsk := (quartic_skew_eq_zero_iff (-5 * F ^ 2) (-2 * (5 * F ^ 2 - 1)) z).mpr
      ⟨hz_pos.ne', by rw [hsub]; linear_combination hquad⟩
    linear_combination hsk
  have hden_eq : z ^ 4 - 2 * (5 * F ^ 2 - 1) * z ^ 2 + 1 = 5 * F ^ 2 * z * (z ^ 2 - 1) := by
    linear_combination hquart
  have hz1 : 1 < z := hphi_gt1.trans hgt_phi
  have hden_pos : 0 < z ^ 4 - 2 * (5 * F ^ 2 - 1) * z ^ 2 + 1 := by
    rw [hden_eq]
    have hz2m1 : 0 < z ^ 2 - 1 := by nlinarith
    positivity
  have harg : 5 * F ^ 2 * z * (z ^ 2 - 1) / (z ^ 4 - 2 * (5 * F ^ 2 - 1) * z ^ 2 + 1) = 1 := by
    rw [← hden_eq, div_self hden_pos.ne']
  exact ⟨hgt_phi, hden_pos, harg⟩

end CastellanosSqRoot

end Papers.arxiv_2207_09451
