module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Taylor

/-!
# Quantitative Finite-Difference Taylor Truncation Bounds and Mixed Partial Commutativity

This module establishes the symmetric quantitative Taylor remainder estimates on closed intervals
and uses them to bound the temporal forward difference (`forwardTimeTaylor_bound`,
`forwardTimeTaylor4_bound`), centered spatial second and first differences at second and fourth
order (`centeredSecondDiff_order2_bound`, `centeredSecondDiff_order4_bound`,
`centeredFirstDiff_order2_bound`, `centeredFirstDiff_order4_bound`), and the five-point
fourth-order one-sided Neumann boundary difference formulas (`oneSidedForwardFourthOrder_bound`,
`oneSidedBackwardFourthOrder_bound`), together with Schwarz mixed-partial symmetry within
`MemSmooth2D` and `MemSmooth3D`.

## Main declarations

* `Papers.arxiv_2205_05864.taylor_eval_shift_bound`
* `Papers.arxiv_2205_05864.forwardTimeTaylor_bound`,
  `Papers.arxiv_2205_05864.forwardTimeTaylor4_bound`
* `Papers.arxiv_2205_05864.centeredSecondDiff_order2_bound`,
  `Papers.arxiv_2205_05864.centeredSecondDiff_order4_bound`
* `Papers.arxiv_2205_05864.centeredFirstDiff_order2_bound`,
  `Papers.arxiv_2205_05864.centeredFirstDiff_order4_bound`
* `Papers.arxiv_2205_05864.oneSidedForwardFourthOrder_bound`,
  `Papers.arxiv_2205_05864.oneSidedBackwardFourthOrder_bound`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 2 (lines 204--215), Section 4
  (lines 440--479), Section 5 (lines 541--555), and Section 6 (lines 615--624),
  `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set
open scoped Pointwise

private lemma iteratedDerivWithin_Icc_eq_of_subset {f : ℝ → ℝ} {c d a b : ℝ}
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) {n : ℕ} (hf : ContDiffOn ℝ n f (Icc a b))
    (k : ℕ) (hk : k ≤ n) (x : ℝ) (hx : x ∈ Icc c d) :
    iteratedDerivWithin k f (Icc c d) x = iteratedDerivWithin k f (Icc a b) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hEq : Set.EqOn (iteratedDerivWithin k f (Icc c d))
        (iteratedDerivWithin k f (Icc a b)) (Icc c d) :=
      fun y hy ↦ ih (by omega) y hy
    rw [derivWithin_congr hEq (ih (by omega) x hx)]
    have hab : a < b := lt_of_le_of_lt (hsub (left_mem_Icc.2 hcd.le)).1
      (lt_of_lt_of_le hcd (hsub (right_mem_Icc.2 hcd.le)).2)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b) :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : k < n))
        (uniqueDiffOn_Icc hab)
    exact derivWithin_subset hsub ((uniqueDiffOn_Icc hcd) x hx) (hdiff x (hsub hx))

/-- Symmetric `n`-th order Taylor expansion bound on `[a, b]` using `taylor_mean_remainder_bound`
in both forward and backward directions (`x₀, x ∈ [a, b]`). -/
theorem taylor_eval_shift_bound {f : ℝ → ℝ} {a b x₀ : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) {C : ℝ}
    (hbound : ∀ y ∈ Icc a b, |iteratedDerivWithin (n + 1) f (Icc a b) y| ≤ C)
    {x : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x₀) * (x - x₀) ^ k|
      ≤ C * |x - x₀| ^ (n + 1) / (n.factorial : ℝ) := by
  rcases eq_or_ne x x₀ with rfl | hne
  · have hsum : ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x) * (x - x) ^ k = f x := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        rw [sub_self, zero_pow hk0, mul_zero]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    rw [hsum, sub_self, abs_zero, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero n), mul_zero,
      zero_div]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let g : ℝ → ℝ := fun y ↦ f (-y)
    have hsub : Icc (-x₀) (-x) ⊆ Icc (-b) (-a) := by
      intro y hy
      exact ⟨by linarith [hy.1, hx₀.2], by linarith [hy.2, hx.1]⟩
    have hcd : -x₀ < -x := by linarith
    have hg : ContDiffOn ℝ (n + 1) g (Icc (-b) (-a)) := by
      refine hf.comp (contDiff_neg.contDiffOn) ?_
      intro y hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have ht := taylor_mean_remainder_bound (a := -x₀) (b := -x) (C := C) (x := -x)
      (hg.mono hsub) (right_mem_Icc.2 hcd.le) ?_
    · have hpoly : taylorWithinEval g n (Icc (-x₀) (-x)) (-x₀) (-x) =
          ∑ k ∈ Finset.range (n + 1),
            ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x₀) * (x - x₀) ^ k := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
        have hcomp : iteratedDerivWithin k g (Icc (-x₀) (-x)) (-x₀) =
            (-1 : ℝ) ^ k * iteratedDerivWithin k f (Icc x x₀) x₀ := by
          have hset : -(Icc (-x₀) (-x)) = Icc x x₀ := by
            ext y; simp only [mem_neg, mem_Icc]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [show g = (fun y ↦ f (-y)) from rfl, iteratedDerivWithin_comp_neg, smul_eq_mul,
            neg_neg, hset]
        rw [hcomp, iteratedDerivWithin_Icc_eq_of_subset hlt (Icc_subset_Icc hx.1 hx₀.2) hf
          k hk_le x₀ (right_mem_Icc.2 hlt.le), smul_eq_mul]
        have hp : (-x - -x₀) ^ k = (-1 : ℝ) ^ k * (x - x₀) ^ k := by
          rw [show -x - -x₀ = (-1 : ℝ) * (x - x₀) by ring, mul_pow]
        have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
          rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
        calc ((k.factorial : ℝ)⁻¹ * ((-x - -x₀) ^ k)) *
              ((-1 : ℝ) ^ k * iteratedDerivWithin k f (Icc a b) x₀)
            = ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x₀) *
                (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (x - x₀) ^ k) := by rw [hp]; ring
          _ = ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x₀) * (x - x₀) ^ k := by
                rw [hsq, one_mul]
      rw [hpoly] at ht
      change |f (- -x) - _| ≤ _ at ht
      rw [neg_neg] at ht
      refine ht.trans_eq ?_
      rw [abs_of_neg (sub_neg.mpr hlt), show (-x - -x₀) = x₀ - x by ring]
      congr 2
      rw [show -(x - x₀) = x₀ - x by ring]
    · intro y hy
      rw [Real.norm_eq_abs, iteratedDerivWithin_Icc_eq_of_subset hcd hsub hg (n + 1) le_rfl y hy]
      have hset : -(Icc (-b) (-a)) = Icc a b := by
        ext z; simp only [mem_neg, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [show g = (fun y ↦ f (-y)) from rfl, iteratedDerivWithin_comp_neg, smul_eq_mul, hset,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hbound (-y) ⟨by linarith [hy.2, (hsub hy).2], by linarith [hy.1, (hsub hy).1]⟩
  · have hsub : Icc x₀ x ⊆ Icc a b := Icc_subset_Icc hx₀.1 hx.2
    have ht := taylor_mean_remainder_bound (a := x₀) (b := x) (C := C) (x := x)
      (hf.mono hsub) (right_mem_Icc.2 hgt.le) ?_
    · have hpoly : taylorWithinEval f n (Icc x₀ x) x₀ x =
          ∑ k ∈ Finset.range (n + 1),
            ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x₀) * (x - x₀) ^ k := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
        rw [iteratedDerivWithin_Icc_eq_of_subset hgt hsub hf k hk_le x₀ (left_mem_Icc.2 hgt.le),
          smul_eq_mul]
        ring
      rw [hpoly] at ht
      simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt)] using ht
    · intro y hy
      rw [Real.norm_eq_abs, iteratedDerivWithin_Icc_eq_of_subset hgt hsub hf (n + 1) le_rfl y hy]
      exact hbound y (hsub hy)

private lemma symm_taylor_shift_pair {f : ℝ → ℝ} {a b x h M : ℝ} {n : ℕ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin (n + 1) f (Icc a b) s| ≤ M) :
    |f (x + h) - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x) * h ^ k|
        ≤ M * h ^ (n + 1) / (n.factorial : ℝ) ∧
      |f (x - h) - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) x) * (-h) ^ k|
        ≤ M * h ^ (n + 1) / (n.factorial : ℝ) := by
  have hp := taylor_eval_shift_bound (n := n) hf hbound hx hxp
  have hm := taylor_eval_shift_bound (n := n) hf hbound hx hxm
  simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hh] at hp hm
  exact ⟨hp, hm⟩

/-- Forward temporal Taylor bound:
`|(f (t + τ) - f t) / τ - (f' t + (τ / 2) * f'' t)| ≤ (M₃ / 2) * τ^2`. -/
theorem forwardTimeTaylor_bound {f : ℝ → ℝ} {a b t τ M₃ : ℝ}
    (hτ : 0 < τ) (ht : t ∈ Icc a b) (htτ : t + τ ∈ Icc a b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) s| ≤ M₃) :
    |(f (t + τ) - f t) / τ -
      (iteratedDerivWithin 1 f (Icc a b) t +
        (τ / 2) * iteratedDerivWithin 2 f (Icc a b) t)| ≤ (M₃ / 2) * τ ^ 2 := by
  have htay := taylor_eval_shift_bound (n := 2) hf hbound ht htτ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, add_sub_cancel_left, iteratedDerivWithin_zero, one_mul,
    mul_one] at htay
  rw [abs_of_pos hτ] at htay
  have hdiff : (f (t + τ) - f t) / τ -
      (iteratedDerivWithin 1 f (Icc a b) t + (τ / 2) * iteratedDerivWithin 2 f (Icc a b) t) =
      (f (t + τ) - (f t + iteratedDerivWithin 1 f (Icc a b) t * τ +
        (2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc a b) t * τ ^ 2)) / τ := by
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  calc |f (t + τ) - (f t + iteratedDerivWithin 1 f (Icc a b) t * τ +
          (2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc a b) t * τ ^ 2)|
      ≤ M₃ * τ ^ 3 / 2 := htay
    _ = M₃ / 2 * τ ^ 2 * τ := by ring

/-- Forward temporal Taylor bound of order 2 with third-derivative term retained:
`|(f (t + τ) - f t) / τ - (f' t + (τ / 2) * f'' t + (τ^2 / 6) * f''' t)| ≤ (M₄ / 6) * τ^3`. -/
theorem forwardTimeTaylor4_bound {f : ℝ → ℝ} {a b t τ M₄ : ℝ}
    (hτ : 0 < τ) (ht : t ∈ Icc a b) (htτ : t + τ ∈ Icc a b)
    (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) s| ≤ M₄) :
    |(f (t + τ) - f t) / τ -
      (iteratedDerivWithin 1 f (Icc a b) t +
        (τ / 2) * iteratedDerivWithin 2 f (Icc a b) t +
        (τ ^ 2 / 6) * iteratedDerivWithin 3 f (Icc a b) t)| ≤ (M₄ / 6) * τ ^ 3 := by
  have htay := taylor_eval_shift_bound (n := 3) hf hbound ht htτ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    add_sub_cancel_left, iteratedDerivWithin_zero, iteratedDerivWithin_one, pow_zero, pow_one,
    mul_one] at htay
  norm_num [Nat.factorial] at htay
  rw [abs_of_pos hτ] at htay
  have hdiff : (f (t + τ) - f t) / τ -
      (iteratedDerivWithin 1 f (Icc a b) t + (τ / 2) * iteratedDerivWithin 2 f (Icc a b) t +
        (τ ^ 2 / 6) * iteratedDerivWithin 3 f (Icc a b) t) =
      (f (t + τ) - (f t + derivWithin f (Icc a b) t * τ +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) t * τ ^ 2 +
        (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) t * τ ^ 3)) / τ := by
    rw [iteratedDerivWithin_one]
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  calc |f (t + τ) - (f t + derivWithin f (Icc a b) t * τ +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) t * τ ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) t * τ ^ 3)|
      ≤ M₄ * τ ^ 4 / 6 := htay
    _ = M₄ / 6 * τ ^ 3 * τ := by ring

/-- Centered second difference remainder bound using 4th-order smoothness (`O(h^2)` accuracy):
`|(f (x + h) - 2 f x + f (x - h)) / h^2 - f'' x| ≤ (M₄ / 3) * h^2`. -/
theorem centeredSecondDiff_order2_bound {f : ℝ → ℝ} {a b x h M₄ : ℝ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) s| ≤ M₄) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDerivWithin 2 f (Icc a b) x|
      ≤ (M₄ / 3) * h ^ 2 := by
  obtain ⟨hp, hm⟩ := symm_taylor_shift_pair (n := 3) hh hxm hx hxp hf hbound
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDerivWithin_zero, iteratedDerivWithin_one, pow_zero, pow_one, mul_one] at hp hm
  norm_num [Nat.factorial] at hp hm
  have hcomb : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDerivWithin 2 f (Icc a b) x =
      ((f (x + h) - (f x + derivWithin f (Icc a b) x * h +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x * h ^ 3)) +
       (f (x - h) - (f x + -(derivWithin f (Icc a b) x * h) +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x * (-h) ^ 3))) / h ^ 2 := by
    field_simp
    ring
  rw [hcomb, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  calc |f (x + h) - _ + (f (x - h) - _)|
      ≤ |f (x + h) - _| + |f (x - h) - _| := abs_add_le _ _
    _ ≤ M₄ * h ^ 4 / 6 + M₄ * h ^ 4 / 6 := add_le_add hp hm
    _ = M₄ / 3 * h ^ 2 * h ^ 2 := by ring

/-- Centered second difference fourth-order remainder bound (`C^6` smoothness):
`|(f (x + h) - 2 f x + f (x - h)) / h^2 - (f'' x + (h^2 / 12) * f'''' x)| ≤ (M₆ / 60) * h^4`. -/
theorem centeredSecondDiff_order4_bound {f : ℝ → ℝ} {a b x h M₆ : ℝ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ 6 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 6 f (Icc a b) s| ≤ M₆) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 -
      (iteratedDerivWithin 2 f (Icc a b) x +
        (h ^ 2 / 12) * iteratedDerivWithin 4 f (Icc a b) x)| ≤ (M₆ / 60) * h ^ 4 := by
  obtain ⟨hp, hm⟩ := symm_taylor_shift_pair (n := 5) hh hxm hx hxp hf hbound
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDerivWithin_zero, iteratedDerivWithin_one, pow_zero, pow_one, mul_one] at hp hm
  norm_num [Nat.factorial] at hp hm
  have hcomb : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 -
      (iteratedDerivWithin 2 f (Icc a b) x +
        (h ^ 2 / 12) * iteratedDerivWithin 4 f (Icc a b) x) =
      ((f (x + h) - (f x + derivWithin f (Icc a b) x * h +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x * h ^ 3 +
          (1 / 24 : ℝ) * iteratedDerivWithin 4 f (Icc a b) x * h ^ 4 +
          (1 / 120 : ℝ) * iteratedDerivWithin 5 f (Icc a b) x * h ^ 5)) +
       (f (x - h) - (f x + -(derivWithin f (Icc a b) x * h) +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x * (-h) ^ 3 +
          (1 / 24 : ℝ) * iteratedDerivWithin 4 f (Icc a b) x * (-h) ^ 4 +
          (1 / 120 : ℝ) * iteratedDerivWithin 5 f (Icc a b) x * (-h) ^ 5))) / h ^ 2 := by
    field_simp
    ring
  rw [hcomb, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  calc |f (x + h) - _ + (f (x - h) - _)|
      ≤ |f (x + h) - _| + |f (x - h) - _| := abs_add_le _ _
    _ ≤ M₆ * h ^ 6 / 120 + M₆ * h ^ 6 / 120 := add_le_add hp hm
    _ = M₆ / 60 * h ^ 4 * h ^ 2 := by ring

/-- Centered first difference second-order remainder bound (`C^3` smoothness):
`|(f (x + h) - f (x - h)) / (2 h) - f' x| ≤ (M₃ / 2) * h^2`. -/
theorem centeredFirstDiff_order2_bound {f : ℝ → ℝ} {a b x h M₃ : ℝ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) s| ≤ M₃) :
    |(f (x + h) - f (x - h)) / (2 * h) - iteratedDerivWithin 1 f (Icc a b) x|
      ≤ (M₃ / 2) * h ^ 2 := by
  obtain ⟨hp, hm⟩ := symm_taylor_shift_pair (n := 2) hh hxm hx hxp hf hbound
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, iteratedDerivWithin_zero, iteratedDerivWithin_one, one_mul,
    mul_one] at hp hm
  have hcomb : (f (x + h) - f (x - h)) / (2 * h) - iteratedDerivWithin 1 f (Icc a b) x =
      ((f (x + h) - (f x + derivWithin f (Icc a b) x * h +
          (2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2)) -
       (f (x - h) - (f x + derivWithin f (Icc a b) x * (-h) +
          (2 : ℝ)⁻¹ * iteratedDerivWithin 2 f (Icc a b) x * (-h) ^ 2))) / (2 * h) := by
    rw [iteratedDerivWithin_one]
    field_simp
    ring
  rw [hcomb, abs_div, abs_of_pos (by linarith : 0 < 2 * h),
    div_le_iff₀ (by linarith : 0 < 2 * h)]
  calc |f (x + h) - _ - (f (x - h) - _)|
      ≤ |f (x + h) - _| + |f (x - h) - _| := abs_sub _ _
    _ ≤ M₃ * h ^ 3 / 2 + M₃ * h ^ 3 / 2 := add_le_add hp hm
    _ = M₃ / 2 * h ^ 2 * (2 * h) := by ring

/-- Centered first difference fourth-order remainder bound (`C^5` smoothness):
`|(f (x + h) - f (x - h)) / (2 h) - (f' x + (h^2 / 6) * f''' x)| ≤ (M₅ / 24) * h^4`. -/
theorem centeredFirstDiff_order4_bound {f : ℝ → ℝ} {a b x h M₅ : ℝ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ 5 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 5 f (Icc a b) s| ≤ M₅) :
    |(f (x + h) - f (x - h)) / (2 * h) -
      (iteratedDerivWithin 1 f (Icc a b) x +
        (h ^ 2 / 6) * iteratedDerivWithin 3 f (Icc a b) x)| ≤ (M₅ / 24) * h ^ 4 := by
  obtain ⟨hp, hm⟩ := symm_taylor_shift_pair (n := 4) hh hxm hx hxp hf hbound
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDerivWithin_zero, iteratedDerivWithin_one, pow_zero, pow_one, mul_one] at hp hm
  norm_num [Nat.factorial] at hp hm
  have hcomb : (f (x + h) - f (x - h)) / (2 * h) -
      (iteratedDerivWithin 1 f (Icc a b) x +
        (h ^ 2 / 6) * iteratedDerivWithin 3 f (Icc a b) x) =
      ((f (x + h) - (f x + derivWithin f (Icc a b) x * h +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x * h ^ 3 +
          (1 / 24 : ℝ) * iteratedDerivWithin 4 f (Icc a b) x * h ^ 4)) -
       (f (x - h) - (f x + -(derivWithin f (Icc a b) x * h) +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x * (-h) ^ 3 +
          (1 / 24 : ℝ) * iteratedDerivWithin 4 f (Icc a b) x * (-h) ^ 4))) / (2 * h) := by
    rw [iteratedDerivWithin_one]
    field_simp
    ring
  rw [hcomb, abs_div, abs_of_pos (by linarith : 0 < 2 * h),
    div_le_iff₀ (by linarith : 0 < 2 * h)]
  calc |f (x + h) - _ - (f (x - h) - _)|
      ≤ |f (x + h) - _| + |f (x - h) - _| := abs_sub _ _
    _ ≤ M₅ * h ^ 5 / 24 + M₅ * h ^ 5 / 24 := add_le_add hp hm
    _ = M₅ / 24 * h ^ 4 * (2 * h) := by ring

/-- Fourth-order five-point forward boundary difference formula (`\eqref{eqn6.2a}`,
`\eqref{eqn6.4a}`):
`|(-25/12 * f x₀ + 4 f(x₀+h) - 3 f(x₀+2h) + 4/3 f(x₀+3h) - 1/4 f(x₀+4h))/h - f'(x₀)|
≤ (85/3) * M₅ * h^4`. -/
theorem oneSidedForwardFourthOrder_bound {f : ℝ → ℝ} {a b x₀ h M₅ : ℝ}
    (hh : 0 < h) (hx₀ : x₀ ∈ Icc a b) (hx₁ : x₀ + h ∈ Icc a b) (hx₂ : x₀ + 2 * h ∈ Icc a b)
    (hx₃ : x₀ + 3 * h ∈ Icc a b) (hx₄ : x₀ + 4 * h ∈ Icc a b)
    (hf : ContDiffOn ℝ 5 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 5 f (Icc a b) s| ≤ M₅) :
    |((-25 / 12 : ℝ) * f x₀ + 4 * f (x₀ + h) - 3 * f (x₀ + 2 * h) +
        (4 / 3 : ℝ) * f (x₀ + 3 * h) - (1 / 4 : ℝ) * f (x₀ + 4 * h)) / h -
      iteratedDerivWithin 1 f (Icc a b) x₀| ≤ (85 / 3 : ℝ) * M₅ * h ^ 4 := by
  have h1 := taylor_eval_shift_bound (n := 4) hf hbound hx₀ hx₁
  have h2 := taylor_eval_shift_bound (n := 4) hf hbound hx₀ hx₂
  have h3 := taylor_eval_shift_bound (n := 4) hf hbound hx₀ hx₃
  have h4 := taylor_eval_shift_bound (n := 4) hf hbound hx₀ hx₄
  have hp1 : |x₀ + h - x₀| = h := by rw [add_sub_cancel_left, abs_of_pos hh]
  have hp2 : |x₀ + 2 * h - x₀| = 2 * h := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  have hp3 : |x₀ + 3 * h - x₀| = 3 * h := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  have hp4 : |x₀ + 4 * h - x₀| = 4 * h := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  rw [hp1] at h1
  rw [hp2] at h2
  rw [hp3] at h3
  rw [hp4] at h4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    add_sub_cancel_left, iteratedDerivWithin_zero, iteratedDerivWithin_one, pow_zero, pow_one,
    mul_one] at h1 h2 h3 h4
  norm_num [Nat.factorial] at h1 h2 h3 h4
  set P : ℝ → ℝ := fun s ↦
    f x₀ + derivWithin f (Icc a b) x₀ * s +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Icc a b) x₀ * s ^ 2 +
      (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Icc a b) x₀ * s ^ 3 +
      (1 / 24 : ℝ) * iteratedDerivWithin 4 f (Icc a b) x₀ * s ^ 4
  have hpol : (-25 / 12 : ℝ) * f x₀ + 4 * P h - 3 * P (2 * h) + (4 / 3 : ℝ) * P (3 * h) -
      (1 / 4 : ℝ) * P (4 * h) = h * derivWithin f (Icc a b) x₀ := by
    simp only [P]
    ring
  have hnum : (-25 / 12 : ℝ) * f x₀ + 4 * f (x₀ + h) - 3 * f (x₀ + 2 * h) +
      (4 / 3 : ℝ) * f (x₀ + 3 * h) - (1 / 4 : ℝ) * f (x₀ + 4 * h) -
      h * iteratedDerivWithin 1 f (Icc a b) x₀ =
      4 * (f (x₀ + h) - P h) - 3 * (f (x₀ + 2 * h) - P (2 * h)) +
        (4 / 3 : ℝ) * (f (x₀ + 3 * h) - P (3 * h)) -
        (1 / 4 : ℝ) * (f (x₀ + 4 * h) - P (4 * h)) := by
    rw [iteratedDerivWithin_one]
    linear_combination -hpol
  have hdiv : ((-25 / 12 : ℝ) * f x₀ + 4 * f (x₀ + h) - 3 * f (x₀ + 2 * h) +
      (4 / 3 : ℝ) * f (x₀ + 3 * h) - (1 / 4 : ℝ) * f (x₀ + 4 * h)) / h -
      iteratedDerivWithin 1 f (Icc a b) x₀ =
      (4 * (f (x₀ + h) - P h) - 3 * (f (x₀ + 2 * h) - P (2 * h)) +
        (4 / 3 : ℝ) * (f (x₀ + 3 * h) - P (3 * h)) -
        (1 / 4 : ℝ) * (f (x₀ + 4 * h) - P (4 * h))) / h := by
    rw [← hnum]
    field_simp
  rw [hdiv, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  calc |4 * (f (x₀ + h) - P h) - 3 * (f (x₀ + 2 * h) - P (2 * h)) +
          (4 / 3 : ℝ) * (f (x₀ + 3 * h) - P (3 * h)) -
          (1 / 4 : ℝ) * (f (x₀ + 4 * h) - P (4 * h))|
      ≤ |4 * (f (x₀ + h) - P h) - 3 * (f (x₀ + 2 * h) - P (2 * h)) +
          (4 / 3 : ℝ) * (f (x₀ + 3 * h) - P (3 * h))| +
          |(1 / 4 : ℝ) * (f (x₀ + 4 * h) - P (4 * h))| := abs_sub _ _
    _ ≤ (|4 * (f (x₀ + h) - P h) - 3 * (f (x₀ + 2 * h) - P (2 * h))| +
          |(4 / 3 : ℝ) * (f (x₀ + 3 * h) - P (3 * h))|) +
          |(1 / 4 : ℝ) * (f (x₀ + 4 * h) - P (4 * h))| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|4 * (f (x₀ + h) - P h)| + |3 * (f (x₀ + 2 * h) - P (2 * h))|) +
          |(4 / 3 : ℝ) * (f (x₀ + 3 * h) - P (3 * h))|) +
          |(1 / 4 : ℝ) * (f (x₀ + 4 * h) - P (4 * h))| := by gcongr; exact abs_sub _ _
    _ = 4 * |f (x₀ + h) - P h| + 3 * |f (x₀ + 2 * h) - P (2 * h)| +
          (4 / 3 : ℝ) * |f (x₀ + 3 * h) - P (3 * h)| +
          (1 / 4 : ℝ) * |f (x₀ + 4 * h) - P (4 * h)| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    _ ≤ 4 * (M₅ * h ^ 5 / 24) + 3 * (M₅ * (2 * h) ^ 5 / 24) +
          (4 / 3 : ℝ) * (M₅ * (3 * h) ^ 5 / 24) + (1 / 4 : ℝ) * (M₅ * (4 * h) ^ 5 / 24) := by
        gcongr
    _ = (85 / 3 : ℝ) * M₅ * h ^ 4 * h := by ring

/-- Fourth-order five-point backward boundary difference formula (`\eqref{eqn6.3a}`,
`\eqref{eqn6.5a}`):
`|(1/4 * f(x₀-4h) - 4/3 f(x₀-3h) + 3 f(x₀-2h) - 4 f(x₀-h) + 25/12 f x₀)/h - f'(x₀)|
≤ (85/3) * M₅ * h^4`. -/
theorem oneSidedBackwardFourthOrder_bound {f : ℝ → ℝ} {a b x₀ h M₅ : ℝ}
    (hh : 0 < h) (hx₀ : x₀ ∈ Icc a b) (hx₁ : x₀ - h ∈ Icc a b) (hx₂ : x₀ - 2 * h ∈ Icc a b)
    (hx₃ : x₀ - 3 * h ∈ Icc a b) (hx₄ : x₀ - 4 * h ∈ Icc a b)
    (hf : ContDiffOn ℝ 5 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 5 f (Icc a b) s| ≤ M₅) :
    |((1 / 4 : ℝ) * f (x₀ - 4 * h) - (4 / 3 : ℝ) * f (x₀ - 3 * h) + 3 * f (x₀ - 2 * h) -
        4 * f (x₀ - h) + (25 / 12 : ℝ) * f x₀) / h -
      iteratedDerivWithin 1 f (Icc a b) x₀| ≤ (85 / 3 : ℝ) * M₅ * h ^ 4 := by
  let g : ℝ → ℝ := fun y ↦ f (-y)
  have hg : ContDiffOn ℝ 5 g (Icc (-b) (-a)) := by
    refine hf.comp (contDiff_neg.contDiffOn) ?_
    intro y hy
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hmem : ∀ {s : ℝ}, s ∈ Icc a b → -s ∈ Icc (-b) (-a) := fun hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hbound_g : ∀ s ∈ Icc (-b) (-a), |iteratedDerivWithin 5 g (Icc (-b) (-a)) s| ≤ M₅ := by
    intro s hs
    have hset : -(Icc (-b) (-a)) = Icc a b := by
      ext z; simp only [mem_neg, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [show g = (fun y ↦ f (-y)) from rfl, iteratedDerivWithin_comp_neg, smul_eq_mul, hset,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbound (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hfwd := oneSidedForwardFourthOrder_bound hh (hmem hx₀)
    (by convert hmem hx₁ using 1; ring)
    (by convert hmem hx₂ using 1; ring)
    (by convert hmem hx₃ using 1; ring)
    (by convert hmem hx₄ using 1; ring)
    hg hbound_g
  have hderiv : iteratedDerivWithin 1 g (Icc (-b) (-a)) (-x₀) =
      -iteratedDerivWithin 1 f (Icc a b) x₀ := by
    have hset : -(Icc (-b) (-a)) = Icc a b := by
      ext z; simp only [mem_neg, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [show g = (fun y ↦ f (-y)) from rfl, iteratedDerivWithin_comp_neg, smul_eq_mul, hset,
      neg_neg, pow_one]
    ring
  rw [hderiv] at hfwd
  have heq : ((1 / 4 : ℝ) * f (x₀ - 4 * h) - (4 / 3 : ℝ) * f (x₀ - 3 * h) + 3 * f (x₀ - 2 * h) -
      4 * f (x₀ - h) + (25 / 12 : ℝ) * f x₀) / h - iteratedDerivWithin 1 f (Icc a b) x₀ =
      -(((-25 / 12 : ℝ) * g (-x₀) + 4 * g (-x₀ + h) - 3 * g (-x₀ + 2 * h) +
          (4 / 3 : ℝ) * g (-x₀ + 3 * h) - (1 / 4 : ℝ) * g (-x₀ + 4 * h)) / h -
        (-iteratedDerivWithin 1 f (Icc a b) x₀)) := by
    simp only [g, neg_neg, show -(-x₀ + h) = x₀ - h by ring,
      show -(-x₀ + 2 * h) = x₀ - 2 * h by ring,
      show -(-x₀ + 3 * h) = x₀ - 3 * h by ring, show -(-x₀ + 4 * h) = x₀ - 4 * h by ring]
    ring
  rw [heq, abs_neg]
  exact hfwd

end Papers.arxiv_2205_05864
