module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Kai Cao, Jinde
   Cao, "Some useful inequalities for nabla tempered fractional calculus", arXiv:2212.04104,
   https://arxiv.org/abs/2212.04104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04104.OrderZeroOneKernel

/-!
# Comparison Principles for Nabla Tempered Fractional Calculus

This module formalizes the order-`(0, 1)` tempered comparison principles (`Theorem 3.1`--`Theorem
3.5` in Section 3 of `arXiv:2212.04104v1`), together with the accompanying remarks on reversed
weight ratios, general order intervals `(n - 1, n)`, relaxed initial conditions, and
Riemann--Liouville comparison.

## Main declarations

* `Papers.arxiv_2212_04104.temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla`,
  `Papers.arxiv_2212_04104.temperedRLNabla_le_temperedRLNabla_sub_one_le_temperedCaputoNabla`,
  `Papers.arxiv_2212_04104.temperedRLNabla_le_sub_one_le_temperedCaputoNabla_of_neg`:
  ordering between `temperedCaputoNabla a α w`, `temperedRLNabla (a - 1) α w`, and
  `temperedRLNabla a α w` for `0 < α < 1`.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg`,
  `Papers.arxiv_2212_04104.temperedRLNabla_nonneg_of_temperedNablaDiff_nonneg`,
  `Papers.arxiv_2212_04104.temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg_of_mem_Ioo`:
  positivity transfer from `∇^{1, w} x ≥ 0` (and `∇^{n, w} x ≥ 0`) to Caputo and
  Riemann--Liouville tempered fractional differences.
* `Papers.arxiv_2212_04104.le_of_temperedCaputoNabla_le`,
  `Papers.arxiv_2212_04104.le_of_temperedCaputoNabla_le_of_ge`,
  `Papers.arxiv_2212_04104.le_of_temperedRLNabla_le`:
  direct Caputo and Riemann--Liouville tempered comparison principles.
* `Papers.arxiv_2212_04104.le_of_temperedCaputoNabla_sub_mul_ge`:
  linear inhomogeneous tempered comparison principle with `μ < 0` proved directly via
  positive-kernel step induction and weight sign-normalization.
* `Papers.arxiv_2212_04104.le_of_temperedCaputoNabla_ge_neg_classK`:
  nonlinear tempered comparison principle with a strictly increasing function `γ` (covering locally
  Lipschitz class-`K` functions).

## Source correspondence

* `tran-l-template.tex` (`arXiv:2212.04104v1`):
  - `\label{Theorem3.18}`, `\label{Eq3.115}`:
    `temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla`,
    `temperedRLNabla_le_temperedRLNabla_sub_one_le_temperedCaputoNabla`,
    `temperedRLNabla_le_sub_one_le_temperedCaputoNabla_of_neg`.
  - `\label{Theorem3.19}`, `\label{Eq3.120}`:
    `temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg`,
    `temperedRLNabla_nonneg_of_temperedNablaDiff_nonneg`,
    `temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg_of_mem_Ioo`.
  - `\label{Theorem3.20}`, `\label{Eq3.122}`:
    `le_of_temperedCaputoNabla_le_of_ge`, `le_of_temperedCaputoNabla_le`,
    `le_of_temperedRLNabla_le`.
  - `\label{Theorem3.21}`, `\label{Eq3.123}`--`\label{Eq3.125}`:
    `le_of_temperedCaputoNabla_sub_mul_ge`.
  - `\label{Theorem3.22}`, `\label{Eq3.126}`--`\label{Eq3.132}`:
    `le_of_temperedCaputoNabla_ge_neg_classK`.
-/

public section

open Finset

namespace Papers.arxiv_2212_04104

section OrderAndPositivity

/-! ### Ordering Between Caputo and Shifted Riemann--Liouville Tempered Differences -/

/-- **Order comparison (`x a ≥ 0`)**: for `0 < α < 1`, `w : ℝ → ℝ` nonvanishing on `discreteRay a`
with `w a / w k > 0` for `k ∈ discreteRay (a + 1)`, and `0 ≤ x a`,
`${}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} x(k) ≤ {}_{a-1}^{\mathrm{R}}\nabla_k^{\alpha, w} x(k) ≤
{}_{a}^{\mathrm{R}}\nabla_k^{\alpha, w} x(k)$`. -/
theorem temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla {a α k : ℝ}
    {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ} (hxa : 0 ≤ x a) :
    temperedCaputoNabla a α w x k ≤ temperedRLNabla (a - 1) α w x k ∧
      temperedRLNabla (a - 1) α w x k ≤ temperedRLNabla a α w x k := by
  have hwa : 0 < w a / w k := hwpos k hk
  have hwk : w k ≠ 0 := hwne k (DiscreteFractional.discreteRay_add_one_subset a hk)
  have hshift := temperedRLNabla_sub_one_eq_add (E := ℝ) h0 h1 hk (w := w) x
  have hrel := temperedRLNabla_eq_temperedCaputoNabla_add (E := ℝ) h0 h1 hk (w := w) x
  have hneg := risingPow_neg_succ_div_Gamma_neg h0 h1 hk
  have hadd := risingPow_neg_succ_add_risingPow_neg_pos h0 h1 hk
  simp only [smul_eq_mul] at hshift hrel
  constructor
  · have hdiff : temperedRLNabla (a - 1) α w x k - temperedCaputoNabla a α w x k =
        (Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) +
          Real.risingPow (k - a) (-α) / Real.Gamma (1 - α)) * (w a / w k) * x a := by
      rw [hshift, hrel]; ring
    have hnn : 0 ≤ (Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) +
        Real.risingPow (k - a) (-α) / Real.Gamma (1 - α)) * (w a / w k) * x a :=
      mul_nonneg (mul_nonneg hadd.le hwa.le) hxa
    linarith
  · have hnonpos : Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) * (w a / w k) * x a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le hwa.le) hxa
    rw [hshift]
    linarith [hwk]

/-- **Order comparison (`x a ≤ 0`)**: for `0 < α < 1`, `w` nonvanishing on `discreteRay a` with
`w a / w k > 0`, and `x a ≤ 0`, the chain reverses:
`${}_{a}^{\mathrm{R}}\nabla_k^{\alpha, w} x(k) ≤ {}_{a-1}^{\mathrm{R}}\nabla_k^{\alpha, w} x(k) ≤
{}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} x(k)$`. -/
theorem temperedRLNabla_le_temperedRLNabla_sub_one_le_temperedCaputoNabla {a α k : ℝ}
    {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ} (hxa : x a ≤ 0) :
    temperedRLNabla a α w x k ≤ temperedRLNabla (a - 1) α w x k ∧
      temperedRLNabla (a - 1) α w x k ≤ temperedCaputoNabla a α w x k := by
  have h := temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla h0 h1 hk hwne hwpos
    (x := fun j ↦ -x j) (neg_nonneg.mpr hxa)
  simp only [temperedCaputoNabla_neg, temperedRLNabla_neg, neg_le_neg_iff] at h
  exact ⟨h.2, h.1⟩

/-- When `w a / w k < 0` and `x a ≥ 0`, the ordering between `temperedCaputoNabla`,
`temperedRLNabla (a - 1)`, and `temperedRLNabla a` reverses. -/
theorem temperedRLNabla_le_sub_one_le_temperedCaputoNabla_of_neg {a α k : ℝ}
    {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (hwneg : w a / w k < 0)
    {x : ℝ → ℝ} (hxa : 0 ≤ x a) :
    temperedRLNabla a α w x k ≤ temperedRLNabla (a - 1) α w x k ∧
      temperedRLNabla (a - 1) α w x k ≤ temperedCaputoNabla a α w x k := by
  have hshift := temperedRLNabla_sub_one_eq_add (E := ℝ) h0 h1 hk (w := w) x
  have hrel := temperedRLNabla_eq_temperedCaputoNabla_add (E := ℝ) h0 h1 hk (w := w) x
  have hneg := risingPow_neg_succ_div_Gamma_neg h0 h1 hk
  have hadd := risingPow_neg_succ_add_risingPow_neg_pos h0 h1 hk
  simp only [smul_eq_mul] at hshift hrel
  constructor
  · have hnn : 0 ≤ Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) * (w a / w k) * x a :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hneg.le hwneg.le) hxa
    linarith
  · have hdiff : temperedRLNabla (a - 1) α w x k - temperedCaputoNabla a α w x k =
        (Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) +
          Real.risingPow (k - a) (-α) / Real.Gamma (1 - α)) * (w a / w k) * x a := by
      linarith
    have hnonpos : (Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) +
        Real.risingPow (k - a) (-α) / Real.Gamma (1 - α)) * (w a / w k) * x a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hadd.le hwneg.le) hxa
    linarith

/-- Nonnegativity of `temperedGLNabla a (-ν) w c k` when `0 < ν` and `c ≥ 0` on
`discreteRay (a + 1) ∩ (-∞, k]`. -/
private lemma temperedGLNabla_neg_nonneg {a ν k : ℝ} {w : ℝ → ℝ} (h0 : 0 < ν)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {c : ℝ → ℝ} (hc : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ c j) :
    0 ≤ temperedGLNabla a (-ν) w c k := by
  have hG : Real.Gamma (-(-ν)) ≠ 0 := by rw [neg_neg]; exact (Real.Gamma_pos_of_pos h0).ne'
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hmem_m : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  rw [temperedGLNabla_def, glNabla_eq_raySum_risingPow hG hmem_m, neg_neg,
    DiscreteFractional.raySum_add_natCast, Finset.smul_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hmem_r : a + 1 + (r : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r
  have hle_r : a + 1 + (r : ℝ) ≤ a + 1 + (m : ℝ) := by
    have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith
  have harg : 0 < a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1 := by
    have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith
  have harg_pow : 0 < a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1 + (ν - 1) := by linarith
  have hker : 0 ≤ Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1) (ν - 1) /
      Real.Gamma ν := by
    rw [Real.risingPow_def]
    exact div_nonneg (div_nonneg (Real.Gamma_pos_of_pos harg_pow).le
      (Real.Gamma_pos_of_pos harg).le) (Real.Gamma_pos_of_pos h0).le
  have hwdiv := div_pos_of_sameSignOn_discreteRay hwne hwpos
    (DiscreteFractional.discreteRay_add_one_subset a hmem_r)
    (DiscreteFractional.discreteRay_add_one_subset a hmem_m)
  have heq : (w (a + 1 + (m : ℝ)))⁻¹ * ((Real.Gamma ν)⁻¹ *
      (Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1) (ν - 1) *
        (w (a + 1 + (r : ℝ)) * c (a + 1 + (r : ℝ))))) =
      (Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1) (ν - 1) / Real.Gamma ν) *
        (w (a + 1 + (r : ℝ)) / w (a + 1 + (m : ℝ))) * c (a + 1 + (r : ℝ)) := by
    ring
  simp only [smul_eq_mul]
  rw [heq]
  exact mul_nonneg (mul_nonneg hker hwdiv.le) (hc _ hmem_r hle_r)

/-- Positivity transfer for Caputo tempered fractional difference of order `0 < α < 1`:
nonnegativity of `∇^{1, w} x` on `discreteRay (a + 1) ∩ (-∞, k]` implies
`0 ≤ temperedCaputoNabla a α w x k`. -/
theorem temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ}
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      0 ≤ temperedNablaDiff 1 w x j) :
    0 ≤ temperedCaputoNabla a α w x k := by
  have hw_ray : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w j ≠ 0 :=
    fun j hj _ ↦ hwne j (DiscreteFractional.discreteRay_add_one_subset a hj)
  rw [temperedCaputoNabla_eq_temperedGLNabla_temperedNablaDiff (n := 1) le_rfl
      (by norm_num; exact h0) (by simpa using h1) hk hw_ray,
    Nat.cast_one, show α - 1 = -(1 - α) by ring]
  exact temperedGLNabla_neg_nonneg (by linarith) hk hwne hwpos hx

/-- Positivity transfer for Riemann--Liouville tempered fractional difference of order `0 < α < 1`:
if `∇^{1, w} x ≥ 0` on `discreteRay (a + 1) ∩ (-∞, k]` and `x a ≥ 0`, then
`0 ≤ temperedRLNabla a α w x k`. -/
theorem temperedRLNabla_nonneg_of_temperedNablaDiff_nonneg {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ}
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      0 ≤ temperedNablaDiff 1 w x j)
    (hxa : 0 ≤ x a) :
    0 ≤ temperedRLNabla a α w x k := by
  have hcap := temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg h0 h1 hk hwne hwpos hx
  have hle := temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla h0 h1 hk hwne hwpos
    hxa
  exact hcap.trans (hle.1.trans hle.2)

/-- Higher-order extension of positivity transfer (`1 ≤ n` and `n - 1 < α < n`): if
`0 ≤ temperedNablaDiff n w x j` on `discreteRay (a + 1) ∩ (-∞, k]`, then
`0 ≤ temperedCaputoNabla a α w x k`. -/
theorem temperedCaputoNabla_nonneg_of_temperedNablaDiff_nonneg_of_mem_Ioo {n : ℕ} {a α k : ℝ}
    {w : ℝ → ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ}
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      0 ≤ temperedNablaDiff n w x j) :
    0 ≤ temperedCaputoNabla a α w x k := by
  have hw_ray : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w j ≠ 0 :=
    fun j hj _ ↦ hwne j (DiscreteFractional.discreteRay_add_one_subset a hj)
  rw [temperedCaputoNabla_eq_temperedGLNabla_temperedNablaDiff hn hlo hhi hk hw_ray,
    show α - (n : ℝ) = -((n : ℝ) - α) by ring]
  exact temperedGLNabla_neg_nonneg (by linarith) hk hwne hwpos hx

end OrderAndPositivity

section DirectComparison

/-! ### Direct Caputo and Riemann--Liouville Comparison Principles -/

/-- **Caputo tempered comparison (`y a ≤ x a`)**: for `0 < α < 1`, `w` nonvanishing on
`discreteRay a` with `w a / w j > 0`, if `y a ≤ x a` and
`temperedCaputoNabla a α w y j ≤ temperedCaputoNabla a α w x j` on `discreteRay (a + 1) ∩ (-∞, k]`,
then `y k ≤ x k`. -/
theorem le_of_temperedCaputoNabla_le_of_ge {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x y : ℝ → ℝ} (hxy_a : y a ≤ x a)
    (hxy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedCaputoNabla a α w y j ≤ temperedCaputoNabla a α w x j) :
    y k ≤ x k := by
  let c : ℝ → ℝ := fun j ↦ temperedCaputoNabla a α w x j - temperedCaputoNabla a α w y j
  have hcdiff : ∀ j, temperedCaputoNabla a α w (fun s ↦ x s - y s) j = c j :=
    fun j ↦ temperedCaputoNabla_sub a α w x y j
  have hw_ray : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w j ≠ 0 :=
    fun j hj _ ↦ hwne j (DiscreteFractional.discreteRay_add_one_subset a hj)
  have hftc := temperedGLNabla_neg_temperedCaputoNabla (E := ℝ) h0 h1 hk hw_ray (fun s ↦ x s - y s)
  have hc_congr : temperedGLNabla a (-α) w (temperedCaputoNabla a α w (fun s ↦ x s - y s)) k =
      temperedGLNabla a (-α) w c k :=
    temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j _ _ ↦ hcdiff j
  rw [hc_congr, smul_eq_mul] at hftc
  have hc_nonneg : 0 ≤ temperedGLNabla a (-α) w c k :=
    temperedGLNabla_neg_nonneg h0 hk hwne hwpos fun j hj hjle ↦ sub_nonneg.mpr (hxy j hj hjle)
  have hwa : 0 ≤ (w a / w k) * (x a - y a) := mul_nonneg (hwpos k hk).le (sub_nonneg.mpr hxy_a)
  linarith

/-- **Caputo tempered comparison (`x a = y a`)**: for `0 < α < 1` and `w` nonvanishing on
`discreteRay a` with `w a / w j > 0` on `discreteRay (a + 1)`, if `x a = y a` and
`temperedCaputoNabla a α w y j ≤ temperedCaputoNabla a α w x j` on `discreteRay (a + 1) ∩ (-∞, k]`,
then `y k ≤ x k`. -/
theorem le_of_temperedCaputoNabla_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x y : ℝ → ℝ} (hxy_a : x a = y a)
    (hxy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedCaputoNabla a α w y j ≤ temperedCaputoNabla a α w x j) :
    y k ≤ x k :=
  le_of_temperedCaputoNabla_le_of_ge h0 h1 hk hwne hwpos hxy_a.symm.le hxy

/-- **Riemann--Liouville tempered comparison**: for `0 < α < 1` and `w` nonvanishing on
`discreteRay a` with `w a / w j > 0` on `discreteRay (a + 1)`, if
`temperedRLNabla a α w y j ≤ temperedRLNabla a α w x j` on `discreteRay (a + 1) ∩ (-∞, k]`, then
`y k ≤ x k`. -/
theorem le_of_temperedRLNabla_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x y : ℝ → ℝ}
    (hxy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedRLNabla a α w y j ≤ temperedRLNabla a α w x j) :
    y k ≤ x k := by
  have hc : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      0 ≤ temperedRLNabla a α w (fun s ↦ x s - y s) j := fun j hj hjle ↦ by
    rw [temperedRLNabla_sub]; exact sub_nonneg.mpr (hxy j hj hjle)
  have hgl : 0 ≤ temperedGLNabla a (-α) w (temperedRLNabla a α w (fun s ↦ x s - y s)) k :=
    temperedGLNabla_neg_nonneg h0 hk hwne hwpos hc
  have hcongr : temperedGLNabla a (-α) w (temperedRLNabla a α w (fun s ↦ x s - y s)) k =
      (w k)⁻¹ * glNabla a (-α) (rlNabla a α (fun j ↦ w j • (x j - y j))) k := by
    rw [temperedGLNabla_def, smul_eq_mul]
    congr 1
    refine glNabla_congr hk fun j hj _ ↦ ?_
    rw [temperedRLNabla_def, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ (hwne j (DiscreteFractional.discreteRay_add_one_subset a hj))]
  have hwk : w k ≠ 0 := hwne k (DiscreteFractional.discreteRay_add_one_subset a hk)
  have h_eq : temperedGLNabla a (-α) w (temperedRLNabla a α w (fun s ↦ x s - y s)) k =
      x k - y k := by
    rw [hcongr, glNabla_neg_rlNabla_eq_self (n := 1) le_rfl (by norm_num; exact h0)
      (by simpa using h1) hk, smul_eq_mul, inv_mul_cancel_left₀ hwk]
  linarith

end DirectComparison

section LinearComparison

/-! ### Linear Inhomogeneous Tempered Comparison -/

private lemma linearCaputo_step_ind {a α k μ γ : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hμ : μ < 0) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hw_pos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {x y : ℝ → ℝ} (hxy_a : x a = y a)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      μ * x j + γ ≤ temperedCaputoNabla a α w x j)
    (hy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedCaputoNabla a α w y j ≤ μ * y j + γ) :
    y k ≤ x k := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hdiff : ∀ n ≤ m, 0 ≤ x (a + 1 + (n : ℝ)) - y (a + 1 + (n : ℝ)) := by
    intro n hnm
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hmem_n : a + 1 + (n : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
        DiscreteFractional.add_natCast_mem_discreteRay (a + 1) n
      have hle_n : a + 1 + (n : ℝ) ≤ a + 1 + (m : ℝ) := by
        have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm; linarith
      have hw_n : 0 < w (a + 1 + (n : ℝ)) :=
        hw_pos _ (DiscreteFractional.discreteRay_add_one_subset a hmem_n)
      have hineq : μ * (x (a + 1 + (n : ℝ)) - y (a + 1 + (n : ℝ))) ≤
          temperedCaputoNabla a α w (fun s ↦ x s - y s) (a + 1 + (n : ℝ)) := by
        rw [temperedCaputoNabla_sub]
        linarith [hx _ hmem_n hle_n, hy _ hmem_n hle_n]
      have hmul : w (a + 1 + (n : ℝ)) * (μ * (x (a + 1 + (n : ℝ)) - y (a + 1 + (n : ℝ)))) ≤
          caputoNabla a α (fun s ↦ w s * (x s - y s)) (a + 1 + (n : ℝ)) := by
        have hsc := mul_le_mul_of_nonneg_left hineq hw_n.le
        have hcongr : w (a + 1 + (n : ℝ)) *
            temperedCaputoNabla a α w (fun s ↦ x s - y s) (a + 1 + (n : ℝ)) =
            caputoNabla a α (fun s ↦ w s * (x s - y s)) (a + 1 + (n : ℝ)) := by
          rw [temperedCaputoNabla_def, smul_eq_mul, mul_inv_cancel_left₀ hw_n.ne']
          rfl
        linarith
      have hsbp := caputoNabla_add_natCast_eq_self_sub_add_sum (E := ℝ) (a := a) h0 h1
        (fun s ↦ w s * (x s - y s)) n
      simp only [smul_eq_mul] at hsbp
      rw [hxy_a, sub_self, mul_zero, mul_zero, sub_zero] at hsbp
      have hsum : ∑ r ∈ Finset.range n,
          (Real.risingPow ((n - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α)) *
            (w (a + 1 + (r : ℝ)) * (x (a + 1 + (r : ℝ)) - y (a + 1 + (r : ℝ)))) ≤ 0 := by
        refine Finset.sum_nonpos fun r hr ↦ ?_
        have hrlt : r < n := Finset.mem_range.mp hr
        have hmem_d : ((n - r : ℕ) : ℝ) ∈ DiscreteFractional.discreteRay (0 + 1) := by
          rw [DiscreteFractional.mem_discreteRay_iff]
          refine ⟨n - r - 1, ?_⟩
          rw [Nat.cast_sub (by omega)]
          ring
        have hker := risingPow_neg_succ_div_Gamma_neg (a := 0) h0 h1 hmem_d
        rw [sub_zero] at hker
        have hw_r : 0 < w (a + 1 + (r : ℝ)) := hw_pos _ ⟨r + 1, by push_cast; ring⟩
        have ih_r := ih r hrlt (hrlt.le.trans hnm)
        exact mul_nonpos_of_nonpos_of_nonneg hker.le (mul_nonneg hw_r.le ih_r)
      have hprod : 0 ≤ (1 - μ) * (w (a + 1 + (n : ℝ)) *
          (x (a + 1 + (n : ℝ)) - y (a + 1 + (n : ℝ)))) := by
        linarith
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hprod (by linarith)) hw_n
  linarith [hdiff m le_rfl]

/-- **Linear inhomogeneous tempered comparison**: for `0 < α < 1`, `μ < 0`, `γ ∈ ℝ`, and `w`
nonvanishing on `discreteRay a` with `w a / w j > 0` on `discreteRay (a + 1)`, if `x a = y a`,
`μ * x j + γ ≤ temperedCaputoNabla a α w x j`, and
`temperedCaputoNabla a α w y j ≤ μ * y j + γ` for all `j ∈ discreteRay (a + 1)` with `j ≤ k`, then
`y k ≤ x k`. -/
theorem le_of_temperedCaputoNabla_sub_mul_ge {a α k μ γ : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hμ : μ < 0) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x y : ℝ → ℝ} (hxy_a : x a = y a)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      μ * x j + γ ≤ temperedCaputoNabla a α w x j)
    (hy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedCaputoNabla a α w y j ≤ μ * y j + γ) :
    y k ≤ x k := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hw_pos | hw_neg
  · exact linearCaputo_step_ind h0 h1 hμ hk hw_pos hxy_a hx hy
  · refine linearCaputo_step_ind h0 h1 hμ hk (γ := γ) (w := fun s ↦ -w s)
      (fun j hj ↦ neg_pos.mpr (hw_neg j hj)) hxy_a ?_ ?_
    · intro j hj hjle
      have hsc := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w x j
      simp only [neg_one_mul] at hsc
      linarith [hx j hj hjle]
    · intro j hj hjle
      have hsc := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w y j
      simp only [neg_one_mul] at hsc
      linarith [hy j hj hjle]

end LinearComparison

section NonlinearComparison

/-! ### Nonlinear Tempered Comparison -/

private lemma le_of_temperedCaputoNabla_ge_neg_classK_pos {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hw_pos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {γ x y h : ℝ → ℝ}
    (hγ_mono : StrictMonoOn γ (Set.Ici 0))
    (hx_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ x j)
    (hy_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ y j)
    (hxy_a : x a = y a)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      -γ (x j) + h j ≤ temperedCaputoNabla a α w x j)
    (hy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedCaputoNabla a α w y j ≤ -γ (y j) + h j) :
    y k ≤ x k := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hstep : ∀ n ≤ m, y (a + 1 + (n : ℝ)) ≤ x (a + 1 + (n : ℝ)) := by
    intro n hnm
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_contra hlt
      push Not at hlt
      have hmem_n : a + 1 + (n : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
        DiscreteFractional.add_natCast_mem_discreteRay (a + 1) n
      have hle_n : a + 1 + (n : ℝ) ≤ a + 1 + (m : ℝ) := by
        have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm; linarith
      have hw_n : 0 < w (a + 1 + (n : ℝ)) :=
        hw_pos _ (DiscreteFractional.discreteRay_add_one_subset a hmem_n)
      have hx_n : 0 ≤ x (a + 1 + (n : ℝ)) := hx_nn _ hmem_n hle_n
      have hy_n : 0 ≤ y (a + 1 + (n : ℝ)) := hy_nn _ hmem_n hle_n
      have hγ_lt : γ (x (a + 1 + (n : ℝ))) < γ (y (a + 1 + (n : ℝ))) :=
        hγ_mono hx_n hy_n hlt
      have hcap_neg : caputoNabla a α (fun s ↦ w s * (y s - x s)) (a + 1 + (n : ℝ)) < 0 := by
        have hineq : temperedCaputoNabla a α w (fun s ↦ y s - x s) (a + 1 + (n : ℝ)) ≤
            -(γ (y (a + 1 + (n : ℝ))) - γ (x (a + 1 + (n : ℝ)))) := by
          rw [temperedCaputoNabla_sub]
          linarith [hx _ hmem_n hle_n, hy _ hmem_n hle_n]
        have hlt_rhs : -(γ (y (a + 1 + (n : ℝ))) - γ (x (a + 1 + (n : ℝ)))) < 0 := by linarith
        have hmul : w (a + 1 + (n : ℝ)) *
            temperedCaputoNabla a α w (fun s ↦ y s - x s) (a + 1 + (n : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg hw_n (hineq.trans_lt hlt_rhs)
        have hcongr : w (a + 1 + (n : ℝ)) *
            temperedCaputoNabla a α w (fun s ↦ y s - x s) (a + 1 + (n : ℝ)) =
            caputoNabla a α (fun s ↦ w s * (y s - x s)) (a + 1 + (n : ℝ)) := by
          rw [temperedCaputoNabla_def, smul_eq_mul, mul_inv_cancel_left₀ hw_n.ne']
          rfl
        linarith
      have hsbp := caputoNabla_add_natCast_eq_self_sub_add_sum (E := ℝ) (a := a) h0 h1
        (fun s ↦ w s * (y s - x s)) n
      simp only [smul_eq_mul] at hsbp
      rw [hxy_a, sub_self, mul_zero, mul_zero, sub_zero] at hsbp
      have hdiag : 0 < w (a + 1 + (n : ℝ)) * (y (a + 1 + (n : ℝ)) - x (a + 1 + (n : ℝ))) :=
        mul_pos hw_n (sub_pos.mpr hlt)
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range n,
          (Real.risingPow ((n - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α)) *
            (w (a + 1 + (r : ℝ)) * (y (a + 1 + (r : ℝ)) - x (a + 1 + (r : ℝ)))) := by
        refine Finset.sum_nonneg fun r hr ↦ ?_
        have hrlt : r < n := Finset.mem_range.mp hr
        have hmem_d : ((n - r : ℕ) : ℝ) ∈ DiscreteFractional.discreteRay (0 + 1) := by
          rw [DiscreteFractional.mem_discreteRay_iff]
          refine ⟨n - r - 1, ?_⟩
          rw [Nat.cast_sub (by omega)]
          ring
        have hker := risingPow_neg_succ_div_Gamma_neg (a := 0) h0 h1 hmem_d
        rw [sub_zero] at hker
        have hw_r : 0 < w (a + 1 + (r : ℝ)) := hw_pos _ ⟨r + 1, by push_cast; ring⟩
        have hdiff_r : y (a + 1 + (r : ℝ)) - x (a + 1 + (r : ℝ)) ≤ 0 :=
          sub_nonpos.mpr (ih r hrlt (hrlt.le.trans hnm))
        exact mul_nonneg_of_nonpos_of_nonpos hker.le
          (mul_nonpos_of_nonneg_of_nonpos hw_r.le hdiff_r)
      linarith
  exact hstep m le_rfl

/-- **Nonlinear tempered comparison**: for `0 < α < 1`, `w` nonvanishing on `discreteRay a` with
`w a / w j > 0` on `discreteRay (a + 1)`, `γ : ℝ → ℝ` strictly monotone on `[0, ∞)`
(`StrictMonoOn γ (Set.Ici 0)`, satisfied in particular by every class-`K` function), `x, y ≥ 0` on
`discreteRay (a + 1) ∩ (-∞, k]`, and `x a = y a`, if
`-γ (x j) + h j ≤ temperedCaputoNabla a α w x j` and
`temperedCaputoNabla a α w y j ≤ -γ (y j) + h j` on `discreteRay (a + 1) ∩ (-∞, k]`, then
`y k ≤ x k`. -/
theorem le_of_temperedCaputoNabla_ge_neg_classK {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {γ x y h : ℝ → ℝ}
    (hγ_mono : StrictMonoOn γ (Set.Ici 0))
    (hx_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ x j)
    (hy_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ y j)
    (hxy_a : x a = y a)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      -γ (x j) + h j ≤ temperedCaputoNabla a α w x j)
    (hy : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
      temperedCaputoNabla a α w y j ≤ -γ (y j) + h j) :
    y k ≤ x k := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hw_pos | hw_neg
  · exact le_of_temperedCaputoNabla_ge_neg_classK_pos h0 h1 hk hw_pos hγ_mono hx_nn hy_nn hxy_a hx
      hy
  · refine le_of_temperedCaputoNabla_ge_neg_classK_pos h0 h1 hk (w := fun s ↦ -w s)
      (fun j hj ↦ neg_pos.mpr (hw_neg j hj)) (h := h) hγ_mono hx_nn hy_nn hxy_a ?_ ?_
    · intro j hj hjle
      have hsc := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w x j
      simp only [neg_one_mul] at hsc
      linarith [hx j hj hjle]
    · intro j hj hjle
      have hsc := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w y j
      simp only [neg_one_mul] at hsc
      linarith [hy j hj hjle]

end NonlinearComparison

end Papers.arxiv_2212_04104
