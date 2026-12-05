/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Slobodan Filipovski,
   Dragan Stevanović, "Spectral properties of balanced trees and dendrimers", arXiv:2210.08337
   (v1), https://arxiv.org/abs/2210.08337, DOI: https://doi.org/10.1016/j.laa.2022.10.020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Analytic Trigonometric Sums, Bounds, and Asymptotic Sequences for Dendrimers

Formalizes the finite trigonometric sum identities, tangent-cosine estimates, monotonicity and
convergence of the auxiliary sequences `dendrimerSeqA` and `dendrimerSeqB`, and summability and
positivity of the asymptotic energy series `dendrimerAsympConst` used in the spectral energy
analysis of dendrimers.

## Main declarations

- **Trigonometric bounds & finite cosine sums (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.tan_pi_div_add_two_mul_cos_lt`,
  `Papers.arxiv_2210_08337.sum_abs_cos_pi_div`,
  `Papers.arxiv_2210_08337.sum_cos_geronimus_upper`,
  `Papers.arxiv_2210_08337.sum_cos_geronimus_lower`.
- **Auxiliary sequences & asymptotic constant (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.dendrimerSeqA`, `Papers.arxiv_2210_08337.dendrimerSeqB`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff`,
  `Papers.arxiv_2210_08337.dendrimerAsympConst`, `_def`, `@[simp]` parity/sequence lemmas
  (`Papers.arxiv_2210_08337.dendrimerEnergyCoeff_of_even`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_of_odd`,
  `Papers.arxiv_2210_08337.dendrimerSeqA_zero`, `Papers.arxiv_2210_08337.dendrimerSeqB_one`,
  `Papers.arxiv_2210_08337.dendrimerSeqA_two`, `Papers.arxiv_2210_08337.dendrimerSeqB_three`),
  explicit small-index evaluations (`Papers.arxiv_2210_08337.dendrimerEnergyCoeff_zero`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_one`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_two`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_three`), monotonicity and limits
  (`Papers.arxiv_2210_08337.strictMono_dendrimerSeqA`,
  `Papers.arxiv_2210_08337.strictAnti_dendrimerSeqB`,
  `Papers.arxiv_2210_08337.tendsto_dendrimerSeqA`,
  `Papers.arxiv_2210_08337.tendsto_dendrimerSeqB`), and bounds/summability
  (`Papers.arxiv_2210_08337.dendrimerSeqA_pos`, `Papers.arxiv_2210_08337.dendrimerSeqA_lt`,
  `Papers.arxiv_2210_08337.gt_dendrimerSeqB`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_pos`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_le_one`,
  `Papers.arxiv_2210_08337.dendrimerEnergyCoeff_le_three`,
  `Papers.arxiv_2210_08337.summable_dendrimerAsympConst`,
  `Papers.arxiv_2210_08337.dendrimerAsympConst_pos`).

## Source correspondence

Corresponds to the analytic lemmas and auxiliary series in
`main.tex`:
- Section 5, Lemma 12: `Papers.arxiv_2210_08337.sum_abs_cos_pi_div`.
- Section 5, Lemma 13: `Papers.arxiv_2210_08337.tan_pi_div_add_two_mul_cos_lt`,
  `Papers.arxiv_2210_08337.sum_cos_geronimus_upper`,
  `Papers.arxiv_2210_08337.sum_cos_geronimus_lower`.
- Section 5, Lemma 14: `Papers.arxiv_2210_08337.dendrimerSeqA`,
  `Papers.arxiv_2210_08337.dendrimerSeqB`,
  `Papers.arxiv_2210_08337.strictMono_dendrimerSeqA`,
  `Papers.arxiv_2210_08337.strictAnti_dendrimerSeqB`,
  `Papers.arxiv_2210_08337.tendsto_dendrimerSeqA`,
  `Papers.arxiv_2210_08337.tendsto_dendrimerSeqB`.
- Section 5, Theorem 1 (restated): `Papers.arxiv_2210_08337.dendrimerEnergyCoeff*`,
  `Papers.arxiv_2210_08337.dendrimerAsympConst*`,
  `Papers.arxiv_2210_08337.summable_dendrimerAsympConst`,
  `Papers.arxiv_2210_08337.dendrimerAsympConst_pos`.
-/

public section

namespace Papers.arxiv_2210_08337

open Filter Finset Real
open scoped Topology

/-! ### 1. Exact Trigonometric Values and Tangent-Cosine Bound -/

private lemma cot_eq_inv_tan (x : ℝ) : cot x = (tan x)⁻¹ := by
  rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, inv_div]

private lemma tan_pi_div_twelve : tan (π / 12) = 2 - √3 := by
  have hpos : 0 < tan (π / 12) :=
    tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
  have hlt1 : tan (π / 12) < 1 := by
    calc tan (π / 12) < tan (π / 4) :=
          tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
            (by linarith [pi_pos])
      _ = 1 := tan_pi_div_four
  have hden : 1 - tan (π / 12) ^ 2 ≠ 0 := by nlinarith
  have hhalf : tan (π / 6) = 2 * tan (π / 12) / (1 - tan (π / 12) ^ 2) := by
    simpa [show (π / 6) / 2 = π / 12 by ring] using
      tan_eq_one_sub_tan_half_sq_div_one_add_tan_half_sq (π / 6)
  rw [tan_pi_div_six, eq_div_iff hden, div_mul_eq_mul_div, one_mul,
    div_eq_iff (by positivity)] at hhalf
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hsq : (tan (π / 12) + √3) ^ 2 = 2 ^ 2 := by nlinarith
  have hlin : tan (π / 12) + √3 = 2 := by
    nlinarith [sq_nonneg (tan (π / 12) + √3 - 2), Real.sqrt_nonneg 3]
  linarith

private lemma tan_pi_div_eight : tan (π / 8) = √2 - 1 := by
  have hpos : 0 < tan (π / 8) :=
    tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
  have hlt1 : tan (π / 8) < 1 := by
    calc tan (π / 8) < tan (π / 4) :=
          tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
            (by linarith [pi_pos])
      _ = 1 := tan_pi_div_four
  have hden : 1 - tan (π / 8) ^ 2 ≠ 0 := by nlinarith
  have hhalf : tan (π / 4) = 2 * tan (π / 8) / (1 - tan (π / 8) ^ 2) := by
    simpa [show (π / 4) / 2 = π / 8 by ring] using
      tan_eq_one_sub_tan_half_sq_div_one_add_tan_half_sq (π / 4)
  rw [tan_pi_div_four, eq_div_iff hden, one_mul] at hhalf
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq : (tan (π / 8) + 1) ^ 2 = √2 ^ 2 := by nlinarith
  have hlin : tan (π / 8) + 1 = √2 := by
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma cot_pi_div_eight : cot (π / 8) = √2 + 1 := by
  rw [cot_eq_inv_tan, tan_pi_div_eight]
  apply inv_eq_of_mul_eq_one_right
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  nlinarith

private lemma cot_pi_div_twelve : cot (π / 12) = 2 + √3 := by
  rw [cot_eq_inv_tan, tan_pi_div_twelve]
  apply inv_eq_of_mul_eq_one_right
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  nlinarith

private lemma sin_pi_div_ten : sin (π / 10) = (√5 - 1) / 4 := by
  have h1 : π / 10 = π / 2 - 2 * (π / 5) := by ring
  rw [h1, sin_pi_div_two_sub, cos_two_mul, cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  nlinarith

private lemma tan_pi_div_sixteen_lt : tan (π / 16) < 1 / 5 := by
  by_contra! hge
  have hlt1 : tan (π / 16) < 1 := by
    calc tan (π / 16) < tan (π / 4) :=
          tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
            (by linarith [pi_pos])
      _ = 1 := tan_pi_div_four
  have hden : 0 < 1 - tan (π / 16) ^ 2 := by nlinarith
  have hhalf : tan (π / 8) = 2 * tan (π / 16) / (1 - tan (π / 16) ^ 2) := by
    simpa [show (π / 8) / 2 = π / 16 by ring] using
      tan_eq_one_sub_tan_half_sq_div_one_add_tan_half_sq (π / 8)
  have hlow : (5 : ℝ) / 12 ≤ 2 * tan (π / 16) / (1 - tan (π / 16) ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith
  rw [← hhalf, tan_pi_div_eight] at hlow
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  nlinarith

/-- For every `l ≥ 1`, `tan (π / (4 * l + 8)) + 2 * cos (π / (2 * l + 4)) < 2.2`. -/
theorem tan_pi_div_add_two_mul_cos_lt (l : ℕ) (hl : 1 ≤ l) :
    tan (π / (4 * (l : ℝ) + 8)) + 2 * cos (π / (2 * (l : ℝ) + 4)) < 2.2 := by
  obtain rfl | hl2 : l = 1 ∨ 2 ≤ l := by omega
  · have h4 : 4 * ((1 : ℕ) : ℝ) + 8 = 12 := by norm_num
    have h2 : 2 * ((1 : ℕ) : ℝ) + 4 = 6 := by norm_num
    rw [h4, h2, tan_pi_div_twelve, cos_pi_div_six]
    ring_nf
    norm_num
  · have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    have htan_le : tan (π / (4 * (l : ℝ) + 8)) ≤ tan (π / 16) := by
      rcases eq_or_lt_of_le hlR with hlEq | hlGt
      · rw [← hlEq]
        norm_num
      · refine (tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
          (by linarith [pi_pos]) ?_).le
        exact div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
    have hcos_lt : cos (π / (2 * (l : ℝ) + 4)) < 1 := by
      have hlt : π / (2 * (l : ℝ) + 4) ≤ π / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [pi_pos]
      have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := π / (2 * (l : ℝ) + 4))
        le_rfl hlt (div_pos pi_pos (by positivity))
      rwa [cos_zero] at h
    linarith [tan_pi_div_sixteen_lt]

/-! ### 2. Finite Cosine Sums -/

private lemma sum_Icc_one (n : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ Icc 1 n, f h = ∑ i ∈ range n, f (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range]
  simpa using (Finset.sum_Ico_add' f 0 n 1).symm

private lemma two_sin_mul_sum_Icc_cos (n : ℕ) (a b : ℝ) :
    2 * sin (a / 2) * ∑ h ∈ Icc 1 n, cos ((h : ℝ) * a + b) =
      sin (((n : ℝ) + 1 / 2) * a + b) - sin (a / 2 + b) := by
  rw [sum_Icc_one]
  have hsum : ∑ i ∈ range n, cos (((i + 1 : ℕ) : ℝ) * a + b) =
      ∑ i ∈ range n, cos (a * (i : ℝ) + (a + b)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  rw [hsum, mul_assoc, sin_mul_sum_cos]
  have hprod : 2 * (sin ((n : ℝ) * a / 2) * cos (((n : ℝ) - 1) * a / 2 + (a + b))) =
      sin ((n : ℝ) * a / 2 + (((n : ℝ) - 1) * a / 2 + (a + b))) +
        sin ((n : ℝ) * a / 2 - (((n : ℝ) - 1) * a / 2 + (a + b))) := by
    rw [sin_add, sin_sub]
    ring
  rw [hprod]
  have h1 : (n : ℝ) * a / 2 + (((n : ℝ) - 1) * a / 2 + (a + b)) = ((n : ℝ) + 1 / 2) * a + b := by
    ring
  have h2 : (n : ℝ) * a / 2 - (((n : ℝ) - 1) * a / 2 + (a + b)) = -(a / 2 + b) := by
    ring
  rw [h1, h2, sin_neg, ← sub_eq_add_neg]

private lemma sum_Ico_mirror_abs_cos (m j k : ℕ) (hk : k + m = j + 1) :
    ∑ h ∈ Ico k (j + 1), |cos ((h : ℝ) * π / ((j : ℝ) + 1))| =
      ∑ h ∈ Ico 1 (m + 1), |cos ((h : ℝ) * π / ((j : ℝ) + 1))| := by
  refine Finset.sum_nbij' (fun h ↦ j + 1 - h) (fun h ↦ j + 1 - h)
    (fun h hh ↦ ?_) (fun h hh ↦ ?_) (fun h hh ↦ ?_) (fun h hh ↦ ?_) (fun h hh ↦ ?_)
  · simp only [mem_Ico] at hh ⊢; omega
  · simp only [mem_Ico] at hh ⊢; omega
  · simp only [mem_Ico] at hh; omega
  · simp only [mem_Ico] at hh; omega
  · simp only [mem_Ico] at hh
    have hle : h ≤ j + 1 := by omega
    have hcast : ((j + 1 - h : ℕ) : ℝ) = (j : ℝ) + 1 - h := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have harg : ((j + 1 - h : ℕ) : ℝ) * π / ((j : ℝ) + 1) =
        π - (h : ℝ) * π / ((j : ℝ) + 1) := by
      rw [hcast]
      have hpos : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [harg, cos_pi_sub, abs_neg]

private lemma sum_abs_cos_pi_div_fold (j : ℕ) :
    ∑ h ∈ Icc 1 j, |cos ((h : ℝ) * π / ((j : ℝ) + 1))| =
      2 * ∑ h ∈ Icc 1 (j / 2), cos ((h : ℝ) * π / ((j : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun h ↦ |cos ((h : ℝ) * π / ((j : ℝ) + 1))|
  have hfirst (m : ℕ) (hm : 2 * m ≤ j) :
      ∑ h ∈ Ico 1 (m + 1), f h = ∑ h ∈ Icc 1 m, cos ((h : ℝ) * π / ((j : ℝ) + 1)) := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [mem_Icc] at hh
    have hnonneg : 0 ≤ (h : ℝ) * π / ((j : ℝ) + 1) := by positivity
    have hle : (h : ℝ) * π / ((j : ℝ) + 1) ≤ π / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (h : ℝ) ≤ m := by exact_mod_cast hh.2
      have h2 : 2 * (m : ℝ) ≤ j := by exact_mod_cast hm
      nlinarith [pi_pos]
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩)
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm_div : (m + m) / 2 = m := by omega
    rw [hm_div, ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ m + 1)
      (by omega : m + 1 ≤ m + m + 1)]
    have hmir := sum_Ico_mirror_abs_cos m (m + m) (m + 1) (by omega)
    have h1 := hfirst m (by omega)
    change ∑ h ∈ Ico 1 (m + 1), f h + ∑ h ∈ Ico (m + 1) (m + m + 1), f h = _
    change ∑ h ∈ Ico (m + 1) (m + m + 1), f h = ∑ h ∈ Ico 1 (m + 1), f h at hmir
    rw [hmir, h1]
    ring
  · have hm_div : (2 * m + 1) / 2 = m := by omega
    rw [hm_div, ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ m + 1)
      (by omega : m + 1 ≤ 2 * m + 1 + 1)]
    rw [← Finset.sum_Ico_consecutive f (by omega : m + 1 ≤ m + 2)
      (by omega : m + 2 ≤ 2 * m + 1 + 1)]
    have hmid : ∑ h ∈ Ico (m + 1) (m + 2), f h = 0 := by
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      simp only [f]
      have harg : ((m + 1 : ℕ) : ℝ) * π / (((2 * m + 1 : ℕ) : ℝ) + 1) = π / 2 := by
        push_cast
        have hpos : 2 * (m : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [harg, cos_pi_div_two, abs_zero]
    have hmir := sum_Ico_mirror_abs_cos m (2 * m + 1) (m + 2) (by omega)
    have h1 := hfirst m (by omega)
    change ∑ h ∈ Ico 1 (m + 1), f h +
      (∑ h ∈ Ico (m + 1) (m + 2), f h + ∑ h ∈ Ico (m + 2) (2 * m + 1 + 1), f h) = _
    change ∑ h ∈ Ico (m + 2) (2 * m + 1 + 1), f h = ∑ h ∈ Ico 1 (m + 1), f h at hmir
    rw [hmid, zero_add, hmir, h1]
    ring

/-- Exact closed form for the sum of `|cos (h * π / (j + 1))|` over `1 ≤ h ≤ j`, scaled by `2`. -/
theorem sum_abs_cos_pi_div (j : ℕ) :
    2 * ∑ h ∈ Finset.Icc 1 j, |cos ((h : ℝ) * π / ((j : ℝ) + 1))| =
      if Even j then 2 * ((sin (π / (2 * (j : ℝ) + 2)))⁻¹ - 1)
      else 2 * (cot (π / (2 * (j : ℝ) + 2)) - 1) := by
  rw [sum_abs_cos_pi_div_fold]
  set α : ℝ := π / ((j : ℝ) + 1)
  have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  have hα_half : α / 2 = π / (2 * (j : ℝ) + 2) := by simp only [α]; field_simp
  have hsin_pos : 0 < sin (α / 2) := by
    rw [hα_half]
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ (by positivity)]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [pi_pos])
  have hkey := two_sin_mul_sum_Icc_cos (j / 2) α 0
  simp_rw [show ∀ h : ℕ, (h : ℝ) * α + 0 = (h : ℝ) * π / ((j : ℝ) + 1) from
    fun h ↦ by simp only [α, add_zero]; ring] at hkey
  let S : ℝ := ∑ h ∈ Icc 1 (j / 2), cos ((h : ℝ) * π / ((j : ℝ) + 1))
  have hsum_eq : 4 * S = 2 * (sin (((j / 2 : ℕ) : ℝ) * α + α / 2) / sin (α / 2) - 1) := by
    change 2 * sin (α / 2) * S = sin ((((j / 2 : ℕ) : ℝ) + 1 / 2) * α + 0) - sin (α / 2 + 0)
      at hkey
    rw [show (((j / 2 : ℕ) : ℝ) + 1 / 2) * α + 0 = ((j / 2 : ℕ) : ℝ) * α + α / 2 by ring,
      add_zero] at hkey
    rw [show 4 * S = 2 * (2 * sin (α / 2) * S) / sin (α / 2) by field_simp [hsin_pos.ne']; ring,
      hkey]
    field_simp [hsin_pos.ne']
  change 2 * (2 * S) = _
  rw [show 2 * (2 * S) = 4 * S by ring, hsum_eq]
  split_ifs with hj
  · obtain ⟨m, rfl⟩ := hj
    have hdiv : (m + m) / 2 = m := by omega
    have harg_pi : ((m : ℝ) * α + α / 2) = π / 2 := by
      have hpos : (m : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [α]; push_cast; field_simp; ring
    rw [hdiv, harg_pi, sin_pi_div_two, one_div, hα_half]
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hj
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have harg_pi : ((m : ℝ) * α + α / 2) = π / 2 - α / 2 := by
      have hpos : 2 * (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      simp only [α]; push_cast; field_simp; ring
    rw [hdiv, harg_pi, sin_pi_div_two_sub, cot_eq_cos_div_sin, hα_half]

private lemma pi_div_two_mul_add_four_lt_pi_div_two (l : ℕ) :
    π / (2 * (l : ℝ) + 4) < π / 2 := by
  rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith [pi_pos]

/-- Upper bound for the Geronimus root cosine sum over `1 ≤ h ≤ ⌊(l + 1) / 2⌋`. -/
theorem sum_cos_geronimus_upper (l : ℕ) :
    4 * ∑ h ∈ Finset.Icc 1 ((l + 1) / 2), cos (((h : ℝ) - 1 / 2) * π / ((l : ℝ) + 2)) <
      if Even l then 2 * cot (π / (2 * (l : ℝ) + 4))
      else 2 * (sin (π / (2 * (l : ℝ) + 4)))⁻¹ := by
  set α : ℝ := π / ((l : ℝ) + 2)
  have hl_ne : (l : ℝ) + 2 ≠ 0 := by positivity
  have hα_half : α / 2 = π / (2 * (l : ℝ) + 4) := by simp only [α]; field_simp; ring
  have hα_half_pos : 0 < α / 2 := by rw [hα_half]; positivity
  have hα_half_lt : α / 2 < π / 2 := hα_half ▸ pi_div_two_mul_add_four_lt_pi_div_two l
  have hsin_pos : 0 < sin (α / 2) :=
    sin_pos_of_pos_of_lt_pi hα_half_pos (hα_half_lt.trans (by linarith [pi_pos]))
  have hkey := two_sin_mul_sum_Icc_cos ((l + 1) / 2) α (-(α / 2))
  simp_rw [show ∀ h : ℕ, (h : ℝ) * α + -(α / 2) = ((h : ℝ) - 1 / 2) * π / ((l : ℝ) + 2) from
    fun h ↦ by simp only [α]; ring] at hkey
  let S : ℝ := ∑ h ∈ Icc 1 ((l + 1) / 2), cos (((h : ℝ) - 1 / 2) * π / ((l : ℝ) + 2))
  have hsum_eq : 4 * S = 2 * sin ((((l + 1) / 2 : ℕ) : ℝ) * α) / sin (α / 2) := by
    change 2 * sin (α / 2) * S = _ at hkey
    rw [show ((((l + 1) / 2 : ℕ) : ℝ) + 1 / 2) * α + -(α / 2) =
      (((l + 1) / 2 : ℕ) : ℝ) * α by ring, show α / 2 + -(α / 2) = 0 by ring,
      sin_zero, sub_zero] at hkey
    rw [show 4 * S = 2 * (2 * sin (α / 2) * S) / sin (α / 2) by field_simp [hsin_pos.ne']; ring,
      hkey]
  change 4 * S < _
  rw [hsum_eq]
  split_ifs with hl
  · obtain ⟨m, rfl⟩ := hl
    have hdiv : (m + m + 1) / 2 = m := by omega
    have harg_pi : (m : ℝ) * α = π / 2 - α := by
      have hpos : (m : ℝ) + (m : ℝ) + 2 ≠ 0 := by positivity
      simp only [α]; push_cast; field_simp; ring
    rw [hdiv, harg_pi, sin_pi_div_two_sub, cot_eq_cos_div_sin, ← hα_half]
    have hα_lt : α ≤ π / 2 := by
      simp only [α]
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [pi_pos]
    have hcos_lt : cos α < cos (α / 2) :=
      cos_lt_cos_of_nonneg_of_le_pi_div_two hα_half_pos.le hα_lt (half_lt_self (by linarith))
    rw [mul_div_assoc]
    gcongr
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hl
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have harg_pi : ((m + 1 : ℕ) : ℝ) * α = π / 2 - α / 2 := by
      have hpos : 2 * (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      simp only [α]; push_cast; field_simp; ring
    rw [hdiv, harg_pi, sin_pi_div_two_sub, ← hα_half]
    have hcos_lt : cos (α / 2) < 1 := by
      have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := α / 2) le_rfl
        hα_half_lt.le hα_half_pos
      rwa [cos_zero] at h
    rw [show 2 * (sin (α / 2))⁻¹ = 2 * 1 / sin (α / 2) by ring]
    gcongr

private lemma inv_sin_sub_tan_half (θ : ℝ) (hsin_half : sin (θ / 2) ≠ 0) (hcos : cos (θ / 2) ≠ 0) :
    (sin θ)⁻¹ - tan (θ / 2) = cot θ := by
  have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, cos_sq'] at this
    linarith
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using sin_two_mul (θ / 2)
  rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, h1, h2]
  field_simp [hcos, hsin_half]

/-- Lower bound for the Geronimus root cosine sum over `1 ≤ h ≤ ⌊(l + 1) / 2⌋`. -/
theorem sum_cos_geronimus_lower (l : ℕ) :
    (if Even l then 2 * (cot (π / (2 * (l : ℝ) + 4)) - 2.2)
    else 2 * ((sin (π / (2 * (l : ℝ) + 4)))⁻¹ - 2.2)) <
      4 * ∑ h ∈ Finset.Icc 1 ((l + 1) / 2), cos (((h : ℝ) + 1 / 2) * π / ((l : ℝ) + 2)) := by
  set α : ℝ := π / ((l : ℝ) + 2)
  have hl_ne : (l : ℝ) + 2 ≠ 0 := by positivity
  have hα_half : α / 2 = π / (2 * (l : ℝ) + 4) := by simp only [α]; field_simp; ring
  have hα_half_pos : 0 < α / 2 := by rw [hα_half]; positivity
  have hα_half_lt : α / 2 < π / 2 := hα_half ▸ pi_div_two_mul_add_four_lt_pi_div_two l
  have hsin_pos : 0 < sin (α / 2) :=
    sin_pos_of_pos_of_lt_pi hα_half_pos (hα_half_lt.trans (by linarith [pi_pos]))
  have hkey := two_sin_mul_sum_Icc_cos ((l + 1) / 2) α (α / 2)
  simp_rw [show ∀ h : ℕ, (h : ℝ) * α + α / 2 = ((h : ℝ) + 1 / 2) * π / ((l : ℝ) + 2) from
    fun h ↦ by simp only [α]; ring] at hkey
  have hsin_α : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    simpa [show 2 * (α / 2) = α by ring] using sin_two_mul (α / 2)
  let S : ℝ := ∑ h ∈ Icc 1 ((l + 1) / 2), cos (((h : ℝ) + 1 / 2) * π / ((l : ℝ) + 2))
  have hsum_eq : 4 * S =
      2 * (sin ((((l + 1) / 2 + 1 : ℕ) : ℝ) * α) / sin (α / 2) - 2 * cos (α / 2)) := by
    change 2 * sin (α / 2) * S = _ at hkey
    rw [show ((((l + 1) / 2 : ℕ) : ℝ) + 1 / 2) * α + α / 2 =
      ((((l + 1) / 2 + 1 : ℕ) : ℝ) * α) by push_cast; ring,
      show α / 2 + α / 2 = α by ring, hsin_α] at hkey
    rw [show 4 * S = 2 * (2 * sin (α / 2) * S) / sin (α / 2) by field_simp [hsin_pos.ne']; ring,
      hkey]
    field_simp [hsin_pos.ne']
  change _ < 4 * S
  rw [hsum_eq]
  split_ifs with hl
  · obtain ⟨m, rfl⟩ := hl
    have hdiv : (m + m + 1) / 2 + 1 = m + 1 := by omega
    have harg_pi : ((m + 1 : ℕ) : ℝ) * α = π / 2 := by
      have hpos : (m : ℝ) + (m : ℝ) + 2 ≠ 0 := by positivity
      simp only [α]; push_cast; field_simp; ring
    rw [hdiv, harg_pi, sin_pi_div_two, one_div, ← hα_half]
    have hcos_lt : cos (α / 2) < 1 := by
      have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := α / 2) le_rfl
        hα_half_lt.le hα_half_pos
      rwa [cos_zero] at h
    have hcot_lt : cot (α / 2) < (sin (α / 2))⁻¹ := by
      rw [cot_eq_cos_div_sin, inv_eq_one_div]
      exact div_lt_div_of_pos_right hcos_lt hsin_pos
    linarith
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hl
    have hl1 : 1 ≤ 2 * m + 1 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 + 1 = m + 2 := by omega
    have harg_pi : ((m + 2 : ℕ) : ℝ) * α = π / 2 + α / 2 := by
      have hpos : 2 * (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      simp only [α]; push_cast; field_simp; ring
    rw [hdiv, harg_pi, add_comm (π / 2), sin_add_pi_div_two, ← cot_eq_cos_div_sin, ← hα_half]
    have hsin4_pos : sin ((α / 2) / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
    have hcos4_pos : cos ((α / 2) / 2) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hinv := inv_sin_sub_tan_half (α / 2) hsin4_pos hcos4_pos
    have htan_cos : tan ((α / 2) / 2) + 2 * cos (α / 2) < 2.2 := by
      rw [hα_half, div_div, show (2 * ((2 * m + 1 : ℕ) : ℝ) + 4) * 2 =
        4 * ((2 * m + 1 : ℕ) : ℝ) + 8 by ring]
      exact tan_pi_div_add_two_mul_cos_lt (2 * m + 1) hl1
    linarith

/-! ### 3. Dendrimer Energy Sequences and Asymptotic Constant -/

/-- Auxiliary sequence `a_j = 2 csc (π / (2j + 6)) - 2 csc (π / (2j + 2))` for even-index
energy differences. -/
@[expose] noncomputable def dendrimerSeqA (j : ℕ) : ℝ :=
  2 * (sin (π / (2 * (j : ℝ) + 6)))⁻¹ - 2 * (sin (π / (2 * (j : ℝ) + 2)))⁻¹

/-- Definitional expansion of `Papers.arxiv_2210_08337.dendrimerSeqA`. -/
theorem dendrimerSeqA_def (j : ℕ) :
    dendrimerSeqA j =
      2 * (sin (π / (2 * (j : ℝ) + 6)))⁻¹ - 2 * (sin (π / (2 * (j : ℝ) + 2)))⁻¹ := rfl

/-- Auxiliary sequence `b_j = 2 cot (π / (2j + 6)) - 2 cot (π / (2j + 2))` for odd-index
energy differences. -/
@[expose] noncomputable def dendrimerSeqB (j : ℕ) : ℝ :=
  2 * cot (π / (2 * (j : ℝ) + 6)) - 2 * cot (π / (2 * (j : ℝ) + 2))

/-- Definitional expansion of `Papers.arxiv_2210_08337.dendrimerSeqB`. -/
theorem dendrimerSeqB_def (j : ℕ) :
    dendrimerSeqB j = 2 * cot (π / (2 * (j : ℝ) + 6)) - 2 * cot (π / (2 * (j : ℝ) + 2)) := rfl

/-- Sequence `f_j` of asymptotic expansion coefficients for dendrimer graph energy, taking
`dendrimerSeqA j` for even `j` and `dendrimerSeqB j` for odd `j`. -/
@[expose] noncomputable def dendrimerEnergyCoeff (j : ℕ) : ℝ :=
  if Even j then dendrimerSeqA j else dendrimerSeqB j

/-- Definitional expansion of `Papers.arxiv_2210_08337.dendrimerEnergyCoeff`. -/
theorem dendrimerEnergyCoeff_def (j : ℕ) :
    dendrimerEnergyCoeff j = if Even j then dendrimerSeqA j else dendrimerSeqB j := rfl

/-- Asymptotic dendrimer energy constant `μ_k = ∑' j, f_j * ((k - 1) ^ j)⁻¹`. -/
@[expose] noncomputable def dendrimerAsympConst (k : ℕ) : ℝ :=
  ∑' j : ℕ, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹

/-- Definitional expansion of `Papers.arxiv_2210_08337.dendrimerAsympConst`. -/
theorem dendrimerAsympConst_def (k : ℕ) :
    dendrimerAsympConst k = ∑' j : ℕ, dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹ := rfl

@[simp]
theorem dendrimerEnergyCoeff_of_even {j : ℕ} (hj : Even j) :
    dendrimerEnergyCoeff j = dendrimerSeqA j := by
  simp [dendrimerEnergyCoeff, hj]

@[simp]
theorem dendrimerEnergyCoeff_of_odd {j : ℕ} (hj : Odd j) :
    dendrimerEnergyCoeff j = dendrimerSeqB j := by
  simp [dendrimerEnergyCoeff, Nat.not_even_iff_odd.mpr hj]

@[simp]
theorem dendrimerSeqA_zero : dendrimerSeqA 0 = 2 := by
  rw [dendrimerSeqA]
  norm_num [sin_pi_div_six, sin_pi_div_two]

@[simp]
theorem dendrimerSeqB_one : dendrimerSeqB 1 = 2 * √2 := by
  rw [dendrimerSeqB]
  have h1 : 2 * ((1 : ℕ) : ℝ) + 6 = 8 := by norm_num
  have h2 : 2 * ((1 : ℕ) : ℝ) + 2 = 4 := by norm_num
  rw [h1, h2, cot_pi_div_eight, cot_eq_inv_tan, tan_pi_div_four]
  ring

@[simp]
theorem dendrimerSeqA_two : dendrimerSeqA 2 = 2 * √5 - 2 := by
  rw [dendrimerSeqA]
  have h1 : 2 * ((2 : ℕ) : ℝ) + 6 = 10 := by norm_num
  have h2 : 2 * ((2 : ℕ) : ℝ) + 2 = 6 := by norm_num
  rw [h1, h2, sin_pi_div_ten, sin_pi_div_six]
  have hinv : ((√5 - 1) / 4)⁻¹ = √5 + 1 := by
    apply inv_eq_of_mul_eq_one_right
    have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    nlinarith
  rw [hinv]
  ring

@[simp]
theorem dendrimerSeqB_three : dendrimerSeqB 3 = 2 - 2 * √2 + 2 * √3 := by
  rw [dendrimerSeqB]
  have h1 : 2 * ((3 : ℕ) : ℝ) + 6 = 12 := by norm_num
  have h2 : 2 * ((3 : ℕ) : ℝ) + 2 = 8 := by norm_num
  rw [h1, h2, cot_pi_div_twelve, cot_pi_div_eight]
  ring

theorem dendrimerEnergyCoeff_zero : dendrimerEnergyCoeff 0 = 2 := by
  rw [dendrimerEnergyCoeff_of_even (j := 0) ⟨0, rfl⟩, dendrimerSeqA_zero]

theorem dendrimerEnergyCoeff_one : dendrimerEnergyCoeff 1 = 2 * √2 := by
  rw [dendrimerEnergyCoeff_of_odd (j := 1) ⟨0, rfl⟩, dendrimerSeqB_one]

theorem dendrimerEnergyCoeff_two : dendrimerEnergyCoeff 2 = 2 * √5 - 2 := by
  rw [dendrimerEnergyCoeff_of_even (j := 2) ⟨1, rfl⟩, dendrimerSeqA_two]

@[simp]
theorem dendrimerEnergyCoeff_three : dendrimerEnergyCoeff 3 = 2 - 2 * √2 + 2 * √3 := by
  rw [dendrimerEnergyCoeff_of_odd (j := 3) ⟨1, rfl⟩, dendrimerSeqB_three]

/-! ### 4. Monotonicity and Limits of `dendrimerSeqA` and `dendrimerSeqB` -/

private noncomputable def cscInvPi (x : ℝ) : ℝ := (sin (π / x))⁻¹

private noncomputable def cscInvPiDeriv (x : ℝ) : ℝ :=
  π * cos (π / x) / (x ^ 2 * sin (π / x) ^ 2)

private noncomputable def cscInvPiDeriv₂ (x : ℝ) : ℝ :=
  π * (π * (cos (π / x) ^ 2 + 1) - 2 * x * sin (π / x) * cos (π / x)) /
    (x ^ 4 * sin (π / x) ^ 3)

private lemma hasDerivAt_pi_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ π / t) (-π / x ^ 2) x := by
  simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hx).const_mul π

private lemma sin_pi_div_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < sin (π / x) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hx)

private lemma hasDerivAt_cscInvPi {x : ℝ} (hx : 1 < x) :
    HasDerivAt cscInvPi (cscInvPiDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hsin : sin (π / x) ≠ 0 := (sin_pi_div_pos_of_one_lt hx).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ sin (π / t)) (cos (π / x) * (-π / x ^ 2)) x :=
    (hasDerivAt_sin (π / x)).comp x (hasDerivAt_pi_div hx0)
  change HasDerivAt (fun t : ℝ ↦ (sin (π / t))⁻¹) (cscInvPiDeriv x) x
  convert hd.inv hsin using 1
  simp only [cscInvPiDeriv]
  ring

private lemma hasDerivAt_sq_mul_sin_sq_pi_div {x : ℝ} (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * sin (π / t) ^ 2)
      (2 * x * sin (π / x) ^ 2 - 2 * π * sin (π / x) * cos (π / x)) x := by
  have hsin2 : HasDerivAt (fun t : ℝ ↦ sin (π / t) ^ 2)
      (2 * sin (π / x) ^ 1 * (cos (π / x) * (-π / x ^ 2))) x :=
    HasDerivAt.fun_pow ((hasDerivAt_sin (π / x)).comp x (hasDerivAt_pi_div hx0)) 2
  convert (hasDerivAt_pow 2 x).fun_mul hsin2 using 1
  field_simp
  ring

private lemma hasDerivAt_cscInvPiDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt cscInvPiDeriv (cscInvPiDeriv₂ x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hsin : sin (π / x) ≠ 0 := (sin_pi_div_pos_of_one_lt hx).ne'
  have hpi : HasDerivAt (fun t : ℝ ↦ π * cos (π / t))
      (π * (-sin (π / x) * (-π / x ^ 2))) x :=
    ((hasDerivAt_cos (π / x)).comp x (hasDerivAt_pi_div hx0)).const_mul π
  have hden := hasDerivAt_sq_mul_sin_sq_pi_div hx0
  have hden0 : x ^ 2 * sin (π / x) ^ 2 ≠ 0 := by positivity
  change HasDerivAt (fun t : ℝ ↦ π * cos (π / t) / (t ^ 2 * sin (π / t) ^ 2))
    (cscInvPiDeriv₂ x) x
  convert hpi.div hden hden0 using 1
  simp only [cscInvPiDeriv₂]
  have htrig : sin (π / x) ^ 2 + cos (π / x) ^ 2 = 1 := sin_sq_add_cos_sq (π / x)
  have hpi_trig : π * (sin (π / x) ^ 2 + cos (π / x) ^ 2) = π := by rw [htrig, mul_one]
  field_simp
  linarith

private lemma cscInvPiDeriv₂_pos {x : ℝ} (hx : 2 < x) : 0 < cscInvPiDeriv₂ x := by
  have hx1 : 1 < x := by linarith
  have hsin : 0 < sin (π / x) := sin_pi_div_pos_of_one_lt hx1
  have hθ_pos : 0 < π / x := by positivity
  have hθ_lt : π / x < π / 2 := div_lt_div_of_pos_left pi_pos zero_lt_two hx
  have hcos_pos : 0 < cos (π / x) := cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt : cos (π / x) < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := π / x) le_rfl hθ_lt.le hθ_pos
    rwa [cos_zero] at h
  have hsin_lt : sin (π / x) < π / x := sin_lt hθ_pos
  have hmul : π * (π * (cos (π / x) ^ 2 + 1) - 2 * x * sin (π / x) * cos (π / x)) > 0 := by
    have hid : x * (π / x * (cos (π / x) ^ 2 + 1) - 2 * sin (π / x) * cos (π / x)) =
        π * (cos (π / x) ^ 2 + 1) - 2 * x * sin (π / x) * cos (π / x) := by
      field_simp
    have hcore : 0 < π / x * (cos (π / x) - 1) ^ 2 +
        2 * cos (π / x) * (π / x - sin (π / x)) := by
      have ha : 0 < π / x * (cos (π / x) - 1) ^ 2 :=
        mul_pos hθ_pos (sq_pos_of_ne_zero (by linarith))
      have hb : 0 < 2 * cos (π / x) * (π / x - sin (π / x)) :=
        mul_pos (by positivity) (sub_pos.mpr hsin_lt)
      linarith
    have hdiff : 0 < π / x * (cos (π / x) ^ 2 + 1) - 2 * sin (π / x) * cos (π / x) := by
      linarith [show π / x * (cos (π / x) ^ 2 + 1) - 2 * sin (π / x) * cos (π / x) =
        π / x * (cos (π / x) - 1) ^ 2 + 2 * cos (π / x) * (π / x - sin (π / x)) by ring]
    have hinner : 0 < π * (cos (π / x) ^ 2 + 1) - 2 * x * sin (π / x) * cos (π / x) := by
      rw [← hid]
      exact mul_pos (by linarith) hdiff
    exact mul_pos pi_pos hinner
  exact div_pos hmul (by positivity)

/-- The sequence `dendrimerSeqA` is strictly increasing. -/
theorem strictMono_dendrimerSeqA : StrictMono dendrimerSeqA := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc1 : ContinuousOn cscInvPi (Set.Icc (2 * (j : ℝ) + 6) (2 * (j : ℝ) + 8)) := fun x hx ↦
    (hasDerivAt_cscInvPi (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn cscInvPi (Set.Icc (2 * (j : ℝ) + 2) (2 * (j : ℝ) + 4)) := fun x hx ↦
    (hasDerivAt_cscInvPi (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_hasDerivAt_eq_slope cscInvPi cscInvPiDeriv
    (by linarith : 2 * (j : ℝ) + 6 < 2 * (j : ℝ) + 8) hc1
    (fun x hx ↦ hasDerivAt_cscInvPi (by linarith [hx.1]))
  obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_hasDerivAt_eq_slope cscInvPi cscInvPiDeriv
    (by linarith : 2 * (j : ℝ) + 2 < 2 * (j : ℝ) + 4) hc2
    (fun x hx ↦ hasDerivAt_cscInvPi (by linarith [hx.1]))
  have hmono : StrictMonoOn cscInvPiDeriv (Set.Ioi 2) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := cscInvPiDeriv₂) (convex_Ioi 2) ?_ ?_
      fun x hx ↦ ?_
    · intro x hx
      simp only [Set.mem_Ioi] at hx
      exact (hasDerivAt_cscInvPiDeriv (by linarith)).continuousAt.continuousWithinAt
    · intro x hx
      simp only [interior_Ioi, Set.mem_Ioi] at hx
      exact (hasDerivAt_cscInvPiDeriv (by linarith)).hasDerivWithinAt
    · simp only [interior_Ioi, Set.mem_Ioi] at hx
      exact cscInvPiDeriv₂_pos hx
  simp only [Set.mem_Ioo] at hξ₁ hξ₂
  have hder_lt : cscInvPiDeriv ξ₂ < cscInvPiDeriv ξ₁ :=
    hmono (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hdiff : dendrimerSeqA (j + 1) - dendrimerSeqA j =
      4 * (cscInvPiDeriv ξ₁ - cscInvPiDeriv ξ₂) := by
    have h1 : cscInvPi (2 * (j : ℝ) + 8) - cscInvPi (2 * (j : ℝ) + 6) = 2 * cscInvPiDeriv ξ₁ := by
      rw [hmv₁]
      ring
    have h2 : cscInvPi (2 * (j : ℝ) + 4) - cscInvPi (2 * (j : ℝ) + 2) = 2 * cscInvPiDeriv ξ₂ := by
      rw [hmv₂]
      ring
    simp only [dendrimerSeqA, cscInvPi] at h1 h2 ⊢
    push_cast
    rw [show 2 * ((j : ℝ) + 1) + 6 = 2 * (j : ℝ) + 8 by ring,
      show 2 * ((j : ℝ) + 1) + 2 = 2 * (j : ℝ) + 4 by ring]
    linarith
  linarith

private noncomputable def cotPi (x : ℝ) : ℝ := cot (π / x)

private noncomputable def cotPiDeriv (x : ℝ) : ℝ := π / (x ^ 2 * sin (π / x) ^ 2)

private noncomputable def cotPiDeriv₂ (x : ℝ) : ℝ :=
  2 * π * (π * cos (π / x) - x * sin (π / x)) / (x ^ 4 * sin (π / x) ^ 3)

private lemma hasDerivAt_cotPi {x : ℝ} (hx : 1 < x) :
    HasDerivAt cotPi (cotPiDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hsin : sin (π / x) ≠ 0 := (sin_pi_div_pos_of_one_lt hx).ne'
  have hcos : HasDerivAt (fun t : ℝ ↦ cos (π / t)) (-sin (π / x) * (-π / x ^ 2)) x :=
    (hasDerivAt_cos (π / x)).comp x (hasDerivAt_pi_div hx0)
  have hsin' : HasDerivAt (fun t : ℝ ↦ sin (π / t)) (cos (π / x) * (-π / x ^ 2)) x :=
    (hasDerivAt_sin (π / x)).comp x (hasDerivAt_pi_div hx0)
  have hcot : cotPi = fun t : ℝ ↦ cos (π / t) / sin (π / t) := by
    ext t; exact cot_eq_cos_div_sin (π / t)
  rw [hcot]
  convert hcos.div hsin' hsin using 1
  simp only [cotPiDeriv]
  have htrig : sin (π / x) ^ 2 + cos (π / x) ^ 2 = 1 := sin_sq_add_cos_sq (π / x)
  field_simp
  nlinarith [htrig]

private lemma hasDerivAt_cotPiDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt cotPiDeriv (cotPiDeriv₂ x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hsin : sin (π / x) ≠ 0 := (sin_pi_div_pos_of_one_lt hx).ne'
  have hden := hasDerivAt_sq_mul_sin_sq_pi_div hx0
  have hden0 : x ^ 2 * sin (π / x) ^ 2 ≠ 0 := by positivity
  change HasDerivAt (fun t : ℝ ↦ π / (t ^ 2 * sin (π / t) ^ 2)) (cotPiDeriv₂ x) x
  convert (hasDerivAt_const x π).div hden hden0 using 1
  simp only [cotPiDeriv₂]
  field_simp
  ring

private lemma cotPiDeriv₂_neg {x : ℝ} (hx : 2 < x) : cotPiDeriv₂ x < 0 := by
  have hx1 : 1 < x := by linarith
  have hsin : 0 < sin (π / x) := sin_pi_div_pos_of_one_lt hx1
  have hθ_pos : 0 < π / x := by positivity
  have hθ_lt : π / x < π / 2 := div_lt_div_of_pos_left pi_pos zero_lt_two hx
  have hcos_pos : 0 < cos (π / x) := cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have htan_gt : π / x < tan (π / x) := lt_tan hθ_pos hθ_lt
  have hmul : π * cos (π / x) - x * sin (π / x) < 0 := by
    have h1 : π / x * cos (π / x) < sin (π / x) := by
      rwa [tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan_gt
    have h2 : x * (π / x * cos (π / x) - sin (π / x)) = π * cos (π / x) - x * sin (π / x) := by
      field_simp
    rw [← h2]
    exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr h1)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hmul) (by positivity)

/-- The sequence `dendrimerSeqB` is strictly decreasing. -/
theorem strictAnti_dendrimerSeqB : StrictAnti dendrimerSeqB := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc1 : ContinuousOn cotPi (Set.Icc (2 * (j : ℝ) + 6) (2 * (j : ℝ) + 8)) := fun x hx ↦
    (hasDerivAt_cotPi (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn cotPi (Set.Icc (2 * (j : ℝ) + 2) (2 * (j : ℝ) + 4)) := fun x hx ↦
    (hasDerivAt_cotPi (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_hasDerivAt_eq_slope cotPi cotPiDeriv
    (by linarith : 2 * (j : ℝ) + 6 < 2 * (j : ℝ) + 8) hc1
    (fun x hx ↦ hasDerivAt_cotPi (by linarith [hx.1]))
  obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_hasDerivAt_eq_slope cotPi cotPiDeriv
    (by linarith : 2 * (j : ℝ) + 2 < 2 * (j : ℝ) + 4) hc2
    (fun x hx ↦ hasDerivAt_cotPi (by linarith [hx.1]))
  have hanti : StrictAntiOn cotPiDeriv (Set.Ioi 2) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := cotPiDeriv₂) (convex_Ioi 2) ?_ ?_
      fun x hx ↦ ?_
    · intro x hx
      simp only [Set.mem_Ioi] at hx
      exact (hasDerivAt_cotPiDeriv (by linarith)).continuousAt.continuousWithinAt
    · intro x hx
      simp only [interior_Ioi, Set.mem_Ioi] at hx
      exact (hasDerivAt_cotPiDeriv (by linarith)).hasDerivWithinAt
    · simp only [interior_Ioi, Set.mem_Ioi] at hx
      exact cotPiDeriv₂_neg hx
  simp only [Set.mem_Ioo] at hξ₁ hξ₂
  have hder_lt : cotPiDeriv ξ₁ < cotPiDeriv ξ₂ :=
    hanti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hdiff : dendrimerSeqB (j + 1) - dendrimerSeqB j =
      4 * (cotPiDeriv ξ₁ - cotPiDeriv ξ₂) := by
    have h1 : cotPi (2 * (j : ℝ) + 8) - cotPi (2 * (j : ℝ) + 6) = 2 * cotPiDeriv ξ₁ := by
      rw [hmv₁]
      ring
    have h2 : cotPi (2 * (j : ℝ) + 4) - cotPi (2 * (j : ℝ) + 2) = 2 * cotPiDeriv ξ₂ := by
      rw [hmv₂]
      ring
    simp only [dendrimerSeqB, cotPi] at h1 h2 ⊢
    push_cast
    rw [show 2 * ((j : ℝ) + 1) + 6 = 2 * (j : ℝ) + 8 by ring,
      show 2 * ((j : ℝ) + 1) + 2 = 2 * (j : ℝ) + 4 by ring]
    linarith
  linarith

private lemma tendsto_pi_div_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun j : ℕ ↦ π / (a * (j : ℝ) + b)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  exact tendsto_atTop_add_const_right atTop b
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

private lemma tendsto_pi_div_quad :
    Tendsto (fun j : ℕ ↦ π / (((j : ℝ) + 1) * ((j : ℝ) + 3))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_inv_sinc_of_tendsto_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hne : ∀ j : ℕ, g j ≠ 0) :
    Tendsto (fun j : ℕ ↦ g j / sin (g j)) atTop (𝓝 1) := by
  have hsinc : Tendsto (fun j : ℕ ↦ (sinc (g j))⁻¹) atTop (𝓝 (sinc 0)⁻¹) :=
    ((continuous_sinc.continuousAt.tendsto.comp hg).inv₀ (by simp))
  rw [sinc_zero, inv_one] at hsinc
  refine hsinc.congr fun j ↦ ?_
  rw [sinc_of_ne_zero (hne j), inv_div]

private lemma tendsto_sinc_of_tendsto_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hne : ∀ j : ℕ, g j ≠ 0) :
    Tendsto (fun j : ℕ ↦ sin (g j) / g j) atTop (𝓝 1) := by
  have hsinc : Tendsto (fun j : ℕ ↦ sinc (g j)) atTop (𝓝 (sinc 0)) :=
    continuous_sinc.continuousAt.tendsto.comp hg
  rw [sinc_zero] at hsinc
  exact hsinc.congr fun j ↦ sinc_of_ne_zero (hne j)

private lemma sin_pi_div_two_mul_add_ne_zero (j : ℕ) {c : ℝ} (hc : 1 < c) :
    sin (π / (2 * (j : ℝ) + c)) ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; positivity) (by
    rw [div_lt_iff₀ (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; positivity)]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [pi_pos])).ne'

/-- `dendrimerSeqA j` converges to `8 / π` as `j → ∞`. -/
theorem tendsto_dendrimerSeqA : Tendsto dendrimerSeqA atTop (𝓝 (8 / π)) := by
  let u : ℕ → ℝ := fun j ↦ π / (2 * (j : ℝ) + 2)
  let v : ℕ → ℝ := fun j ↦ π / (2 * (j : ℝ) + 6)
  let w : ℕ → ℝ := fun j ↦ π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3)))
  let z : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2) * π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3)))
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_pi_div_lin 2 2 zero_lt_two
  have hv0 : Tendsto v atTop (𝓝 0) := tendsto_pi_div_lin 2 6 zero_lt_two
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h : w = fun j : ℕ ↦ (π / (((j : ℝ) + 1) * ((j : ℝ) + 3))) / 2 := by
      ext j
      simp only [w]
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
      field_simp
    rw [h]
    simpa using tendsto_pi_div_quad.div_const 2
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have hz_eq : z = fun j : ℕ ↦
        (1 / 2 : ℝ) * (π / ((j : ℝ) + 1)) -
          (1 / 2 : ℝ) * (π / (((j : ℝ) + 1) * ((j : ℝ) + 3))) := by
      ext j
      simp only [z]
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      ring
    rw [hz_eq]
    have hlim := ((tendsto_pi_div_lin 1 1 zero_lt_one).const_mul (1 / 2)).sub
      (tendsto_pi_div_quad.const_mul (1 / 2))
    simpa using hlim
  have hrew : dendrimerSeqA = fun j : ℕ ↦
      (8 / π) * (u j / sin (u j)) * (v j / sin (v j)) * (sin (w j) / w j) * cos (z j) := by
    ext j
    simp only [dendrimerSeqA, u, v, w, z]
    have hsu := sin_pi_div_two_mul_add_ne_zero j (c := 2) (by norm_num)
    have hsv := sin_pi_div_two_mul_add_ne_zero j (c := 6) (by norm_num)
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
    have harg1 : (π / (2 * (j : ℝ) + 2) - π / (2 * (j : ℝ) + 6)) / 2 =
        π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3))) := by field_simp; ring
    have harg2 : (π / (2 * (j : ℝ) + 2) + π / (2 * (j : ℝ) + 6)) / 2 =
        ((j : ℝ) + 2) * π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3))) := by field_simp; ring
    have hdiff_sin : sin (π / (2 * (j : ℝ) + 2)) - sin (π / (2 * (j : ℝ) + 6)) =
        2 * sin (π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3)))) *
          cos (((j : ℝ) + 2) * π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3)))) := by
      rw [sin_sub_sin, harg1, harg2]
    have hw_ne : π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3))) ≠ 0 := by positivity
    rw [inv_eq_one_div, inv_eq_one_div]
    calc 2 * (1 / sin (π / (2 * (j : ℝ) + 6))) - 2 * (1 / sin (π / (2 * (j : ℝ) + 2)))
        = 2 * (sin (π / (2 * (j : ℝ) + 2)) - sin (π / (2 * (j : ℝ) + 6))) /
            (sin (π / (2 * (j : ℝ) + 2)) * sin (π / (2 * (j : ℝ) + 6))) := by
          rw [mul_one_div, mul_one_div, div_sub_div _ _ hsv hsu]
          ring
      _ = (8 / π) * (π / (2 * (j : ℝ) + 2) / sin (π / (2 * (j : ℝ) + 2))) *
            (π / (2 * (j : ℝ) + 6) / sin (π / (2 * (j : ℝ) + 6))) *
            (sin (π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3)))) /
              (π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3))))) *
            cos (((j : ℝ) + 2) * π / (2 * (((j : ℝ) + 1) * ((j : ℝ) + 3)))) := by
          rw [hdiff_sin]
          field_simp [hsu, hsv, hw_ne, pi_ne_zero]
          ring
  rw [hrew]
  have hlim := ((((tendsto_const_nhds (x := 8 / π)).mul
      (tendsto_inv_sinc_of_tendsto_zero hu0 fun j ↦ by positivity)).mul
      (tendsto_inv_sinc_of_tendsto_zero hv0 fun j ↦ by positivity)).mul
      (tendsto_sinc_of_tendsto_zero hw0 fun j ↦ by positivity)).mul
      (continuous_cos.continuousAt.tendsto.comp hz0)
  simpa [cos_zero] using hlim

/-- `dendrimerSeqB j` converges to `8 / π` as `j → ∞`. -/
theorem tendsto_dendrimerSeqB : Tendsto dendrimerSeqB atTop (𝓝 (8 / π)) := by
  let u : ℕ → ℝ := fun j ↦ π / (2 * (j : ℝ) + 2)
  let v : ℕ → ℝ := fun j ↦ π / (2 * (j : ℝ) + 6)
  let w : ℕ → ℝ := fun j ↦ π / (((j : ℝ) + 1) * ((j : ℝ) + 3))
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_pi_div_lin 2 2 zero_lt_two
  have hv0 : Tendsto v atTop (𝓝 0) := tendsto_pi_div_lin 2 6 zero_lt_two
  have hw0 : Tendsto w atTop (𝓝 0) := tendsto_pi_div_quad
  have hrew : dendrimerSeqB = fun j : ℕ ↦
      (8 / π) * (u j / sin (u j)) * (v j / sin (v j)) * (sin (w j) / w j) := by
    ext j
    simp only [dendrimerSeqB, u, v, w]
    have hsu := sin_pi_div_two_mul_add_ne_zero j (c := 2) (by norm_num)
    have hsv := sin_pi_div_two_mul_add_ne_zero j (c := 6) (by norm_num)
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
    have harg : π / (2 * (j : ℝ) + 2) - π / (2 * (j : ℝ) + 6) =
        π / (((j : ℝ) + 1) * ((j : ℝ) + 3)) := by field_simp; ring
    have hcot_diff : cot (π / (2 * (j : ℝ) + 6)) - cot (π / (2 * (j : ℝ) + 2)) =
        sin (π / (((j : ℝ) + 1) * ((j : ℝ) + 3))) /
          (sin (π / (2 * (j : ℝ) + 2)) * sin (π / (2 * (j : ℝ) + 6))) := by
      rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_sub_div _ _ hsv hsu,
        show cos (π / (2 * (j : ℝ) + 6)) * sin (π / (2 * (j : ℝ) + 2)) -
            sin (π / (2 * (j : ℝ) + 6)) * cos (π / (2 * (j : ℝ) + 2)) =
          sin (π / (2 * (j : ℝ) + 2) - π / (2 * (j : ℝ) + 6)) by
          rw [sin_sub]; ring,
        harg]
      ring
    rw [← mul_sub, hcot_diff]
    have hw_ne : π / (((j : ℝ) + 1) * ((j : ℝ) + 3)) ≠ 0 := by positivity
    field_simp [hsu, hsv, hw_ne, pi_ne_zero]
    ring
  rw [hrew]
  have hlim := (((tendsto_const_nhds (x := 8 / π)).mul
      (tendsto_inv_sinc_of_tendsto_zero hu0 fun j ↦ by positivity)).mul
      (tendsto_inv_sinc_of_tendsto_zero hv0 fun j ↦ by positivity)).mul
      (tendsto_sinc_of_tendsto_zero hw0 fun j ↦ by positivity)
  simpa using hlim

/-! ### 5. Bounds, Positivity, and Summability of `dendrimerAsympConst` -/

/-- Every term of `dendrimerSeqA` is strictly positive. -/
theorem dendrimerSeqA_pos (j : ℕ) : 0 < dendrimerSeqA j := by
  calc (0 : ℝ) < 2 := zero_lt_two
    _ = dendrimerSeqA 0 := dendrimerSeqA_zero.symm
    _ ≤ dendrimerSeqA j := strictMono_dendrimerSeqA.monotone (Nat.zero_le j)

/-- Every term of `dendrimerSeqA` is strictly less than `8 / π`. -/
theorem dendrimerSeqA_lt (j : ℕ) : dendrimerSeqA j < 8 / π := by
  have hle : dendrimerSeqA (j + 1) ≤ 8 / π :=
    ge_of_tendsto tendsto_dendrimerSeqA
      (eventually_atTop.2 ⟨j + 1, fun m hm ↦ strictMono_dendrimerSeqA.monotone hm⟩)
  exact (strictMono_dendrimerSeqA (Nat.lt_succ_self j)).trans_le hle

/-- Every term of `dendrimerSeqB` is strictly greater than `8 / π`. -/
theorem gt_dendrimerSeqB (j : ℕ) : 8 / π < dendrimerSeqB j := by
  have hle : 8 / π ≤ dendrimerSeqB (j + 1) :=
    le_of_tendsto tendsto_dendrimerSeqB
      (eventually_atTop.2 ⟨j + 1, fun m hm ↦ strictAnti_dendrimerSeqB.antitone hm⟩)
  exact hle.trans_lt (strictAnti_dendrimerSeqB (Nat.lt_succ_self j))

/-- Every coefficient `dendrimerEnergyCoeff j` is strictly positive. -/
theorem dendrimerEnergyCoeff_pos (j : ℕ) : 0 < dendrimerEnergyCoeff j := by
  rcases Nat.even_or_odd j with hj | hj
  · rw [dendrimerEnergyCoeff_of_even hj]
    exact dendrimerSeqA_pos j
  · rw [dendrimerEnergyCoeff_of_odd hj]
    exact (div_pos (by norm_num) pi_pos).trans (gt_dendrimerSeqB j)

/-- Every coefficient `dendrimerEnergyCoeff j` is bounded above by `dendrimerEnergyCoeff 1`. -/
theorem dendrimerEnergyCoeff_le_one (j : ℕ) :
    dendrimerEnergyCoeff j ≤ dendrimerEnergyCoeff 1 := by
  rw [dendrimerEnergyCoeff_of_odd (j := 1) ⟨0, rfl⟩]
  rcases Nat.even_or_odd j with hj | hj
  · rw [dendrimerEnergyCoeff_of_even hj]
    exact ((dendrimerSeqA_lt j).trans (gt_dendrimerSeqB 1)).le
  · rw [dendrimerEnergyCoeff_of_odd hj]
    exact strictAnti_dendrimerSeqB.antitone (Nat.succ_le_of_lt hj.pos)

/-- For `j ≥ 3`, `dendrimerEnergyCoeff j` is bounded above by `dendrimerEnergyCoeff 3`. -/
theorem dendrimerEnergyCoeff_le_three {j : ℕ} (hj : 3 ≤ j) :
    dendrimerEnergyCoeff j ≤ dendrimerEnergyCoeff 3 := by
  rw [dendrimerEnergyCoeff_of_odd (j := 3) ⟨1, rfl⟩]
  rcases Nat.even_or_odd j with he | ho
  · rw [dendrimerEnergyCoeff_of_even he]
    exact ((dendrimerSeqA_lt j).trans (gt_dendrimerSeqB 3)).le
  · rw [dendrimerEnergyCoeff_of_odd ho]
    exact strictAnti_dendrimerSeqB.antitone hj

/-- For `k ≥ 3`, the defining series for `dendrimerAsympConst k` is summable. -/
theorem summable_dendrimerAsympConst {k : ℕ} (hk : 3 ≤ k) :
    Summable fun j : ℕ ↦ dendrimerEnergyCoeff j * (((k : ℝ) - 1) ^ j)⁻¹ := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hgeom : Summable fun j : ℕ ↦ dendrimerEnergyCoeff 1 * (((k : ℝ) - 1)⁻¹) ^ j := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    rw [inv_lt_one_iff₀]
    right
    linarith
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hgeom
  · exact mul_nonneg (dendrimerEnergyCoeff_pos j).le (by positivity)
  · rw [inv_pow]
    exact mul_le_mul_of_nonneg_right (dendrimerEnergyCoeff_le_one j) (by positivity)

/-- For `k ≥ 3`, `dendrimerAsympConst k` is strictly positive. -/
theorem dendrimerAsympConst_pos {k : ℕ} (hk : 3 ≤ k) : 0 < dendrimerAsympConst k := by
  rw [dendrimerAsympConst_def]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine (summable_dendrimerAsympConst hk).tsum_pos (fun j ↦ ?_) 0 ?_
  · exact mul_nonneg (dendrimerEnergyCoeff_pos j).le (by positivity)
  · simp

end Papers.arxiv_2210_08337
