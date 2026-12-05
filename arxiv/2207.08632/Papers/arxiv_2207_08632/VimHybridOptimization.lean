module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08632.ErrorAsymptotics
public import Papers.arxiv_2207_08632.VimOptimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# VIM Hybrid Picard--Krasnoselskii Global Optimization and $n = 3$ Scheme Comparison

This module formalizes the $n = 3$ Hybrid Picard--Krasnoselskii VIM parameter optimization at
$T = 1, a = 2$ from Section 4.1 (`\label{subsec:other_procedures_ramos}`,
`\eqref{eq:ramos_VIM_errors}`, Fig. 1) of Jonas Berx,
*Convergence acceleration for the BLUES function method* (`arXiv:2207.08632`), together with the
global minimizer over $\mathbb{R}$, refutation of the reported value $\lambda = 0.85590$ as a
global minimizer, updated $n = 3$ scheme comparisons, and long-time divergence of the $n = 3$
VIM schemes.

## Main declarations

* **Objectives and derivatives**: `vimHybridOptLam3`, `vimHybridGlobLam3`, `vimHybrid3Obj`,
  `vimHybrid3Deriv`, `residualSquareError_vimHybrid_n3_eq`, and
  `hasDerivAt_residualSquareError_vimHybrid_n3`.
* **Local and global optimization**: `exists_vimHybrid_n3_stationary_opt`,
  `exists_vimHybrid_n3_local_min`, `exists_vimHybrid_n3_global_stationary_opt`, and
  `exists_vimHybrid_n3_global_min`.
* **Refutation of $\lambda = 0.85590$ as global minimizer**:
  `vimHybrid_n3_strict_lt_reported`, `vimHybrid_n3_stationary_strict_lt_reported`, and
  `not_global_min_vimHybrid_reported`.
* **$n = 3$ scheme comparisons and long-time divergence**: `vim_n3_residualSquareError_comparison`,
  `vim_n3_pointwiseError_x1_comparison`, `vim_n3_logTenError_x1_comparison`,
  `tendsto_pointwiseError_vimMann_opt3_atTop`, `tendsto_pointwiseError_vimIshikawa_opt3_atTop`,
  and `tendsto_pointwiseError_vimHybrid_opt3_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set

/-! ### 1. Hybrid VIM ($n = 3$) Objective, Derivatives, and Polynomial Coefficients -/

/-- Reported third-order optimal Hybrid VIM parameter $\lambda = 0.85590$ at $T = 1, a = 2$. -/
@[expose] def vimHybridOptLam3 : ℝ := 85590 / 100000

/-- Global optimal Hybrid VIM parameter $\lambda_{\mathrm{glob}} = 0.918019$ at
$T = 1, a = 2$. -/
@[expose] def vimHybridGlobLam3 : ℝ := 918019 / 1000000

/-- Exact degree-6 polynomial objective $\mathcal{E}_{\mathrm{temp}}(\lambda)$ for
`vimHybridSeq 2 lam 3` at $T = 1$. -/
@[expose] def vimHybrid3Obj (lam : ℝ) : ℝ :=
  1 / 252 - 13 / 448 * lam + 667 / 7560 * lam ^ 2 - 1599 / 11200 * lam ^ 3 +
    143791 / 1108800 * lam ^ 4 - 166841 / 2661120 * lam ^ 5 +
    1635143 / 129729600 * lam ^ 6

/-- Derivative of `vimHybrid3Obj` with respect to $\lambda$. -/
@[expose] def vimHybrid3Deriv (lam : ℝ) : ℝ :=
  -13 / 448 + 667 / 3780 * lam - 4797 / 11200 * lam ^ 2 +
    143791 / 277200 * lam ^ 3 - 166841 / 532224 * lam ^ 4 +
    1635143 / 21621600 * lam ^ 5

private def vimHybrid3SecondDeriv (lam : ℝ) : ℝ :=
  667 / 3780 - 4797 / 5600 * lam + 143791 / 92400 * lam ^ 2 -
    166841 / 133056 * lam ^ 3 + 1635143 / 4324320 * lam ^ 4

private lemma vimHybridStep_coeff_zero (lam : ℝ) (P : Polynomial ℝ) :
    ((1 - lam) • vimPolyStep 2 P + lam • vimPolyStep 2 (vimPolyStep 2 P)).coeff 0 = 1 := by
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    vimPolyStep_coeff_zero]; ring

private lemma vimHybridStep_coeff_one (lam : ℝ) {P : Polynomial ℝ} (h0 : P.coeff 0 = 1) :
    ((1 - lam) • vimPolyStep 2 P + lam • vimPolyStep 2 (vimPolyStep 2 P)).coeff 1 = -1 := by
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    vimPolyStep_coeff_succ, vimPolyStep_coeff_zero, h0]; ring

private lemma vimHybridStep_coeff_add_two (lam : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    ((1 - lam) • vimPolyStep 2 P + lam • vimPolyStep 2 (vimPolyStep 2 P)).coeff (k + 2) =
      -(1 - lam) * P.coeff (k + 1) / ((k : ℝ) + 2) +
        lam * (P.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    vimPolyStep_coeff_succ]
  push_cast; field_simp; ring

private lemma vimHybridPoly_one_coeff (lam : ℝ) :
    (vimHybridPoly 2 lam 1).coeff 0 = 1 ∧ (vimHybridPoly 2 lam 1).coeff 1 = -1 ∧
      (vimHybridPoly 2 lam 1).coeff 2 = lam / 2 ∧
      ∀ k ≥ 3, (vimHybridPoly 2 lam 1).coeff k = 0 := by
  rw [vimHybridPoly_succ, vimHybridPoly_zero]
  refine ⟨vimHybridStep_coeff_zero lam 1, vimHybridStep_coeff_one lam (by simp), ?_, fun k hk ↦ ?_⟩
  · rw [vimHybridStep_coeff_add_two]; simp [Polynomial.coeff_one]; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 3 = (m + 1) + 2 by omega, vimHybridStep_coeff_add_two]
    simp [Polynomial.coeff_one]

private lemma vimHybridPoly_two_coeff (lam : ℝ) :
    (vimHybridPoly 2 lam 2).coeff 0 = 1 ∧ (vimHybridPoly 2 lam 2).coeff 1 = -1 ∧
      (vimHybridPoly 2 lam 2).coeff 2 = 1 / 2 ∧
      (vimHybridPoly 2 lam 2).coeff 3 = -1 / 3 * lam + 1 / 6 * lam ^ 2 ∧
      (vimHybridPoly 2 lam 2).coeff 4 = 1 / 24 * lam ^ 2 ∧
      ∀ k ≥ 5, (vimHybridPoly 2 lam 2).coeff k = 0 := by
  obtain ⟨h0, h1, h2, hge⟩ := vimHybridPoly_one_coeff lam
  rw [vimHybridPoly_succ]
  refine ⟨vimHybridStep_coeff_zero lam _, vimHybridStep_coeff_one lam h0, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [vimHybridStep_coeff_add_two, h0, h1]; norm_num; ring
  · rw [vimHybridStep_coeff_add_two, h1, h2]; norm_num; ring
  · rw [vimHybridStep_coeff_add_two, h2, hge 3 (by omega)]; norm_num; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 5 = (m + 3) + 2 by omega, vimHybridStep_coeff_add_two,
      hge (m + 4) (by omega), hge (m + 3) (by omega)]; ring

private lemma vimHybridPoly_three_coeff (lam : ℝ) :
    (vimHybridPoly 2 lam 3).coeff 0 = 1 ∧ (vimHybridPoly 2 lam 3).coeff 1 = -1 ∧
      (vimHybridPoly 2 lam 3).coeff 2 = 1 / 2 ∧ (vimHybridPoly 2 lam 3).coeff 3 = -1 / 6 ∧
      (vimHybridPoly 2 lam 3).coeff 4 = 1 / 8 * lam - 1 / 8 * lam ^ 2 + 1 / 24 * lam ^ 3 ∧
      (vimHybridPoly 2 lam 3).coeff 5 = -1 / 40 * lam ^ 2 + 1 / 60 * lam ^ 3 ∧
      (vimHybridPoly 2 lam 3).coeff 6 = 1 / 720 * lam ^ 3 ∧
      ∀ k ≥ 7, (vimHybridPoly 2 lam 3).coeff k = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, hge⟩ := vimHybridPoly_two_coeff lam
  rw [vimHybridPoly_succ]
  refine ⟨vimHybridStep_coeff_zero lam _, vimHybridStep_coeff_one lam h0, ?_, ?_, ?_, ?_, ?_,
      fun k hk ↦ ?_⟩
  · rw [vimHybridStep_coeff_add_two, h0, h1]; norm_num; ring
  · rw [vimHybridStep_coeff_add_two, h1, h2]; norm_num; ring
  · rw [vimHybridStep_coeff_add_two, h2, h3]; norm_num; ring
  · rw [vimHybridStep_coeff_add_two, h3, h4]; norm_num; ring
  · rw [vimHybridStep_coeff_add_two, h4, hge 5 (by omega)]; norm_num; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 7 = (m + 5) + 2 by omega, vimHybridStep_coeff_add_two,
      hge (m + 6) (by omega), hge (m + 5) (by omega)]; ring

private lemma vimResPoly_vimHybridPoly_three_coeff (lam : ℝ) :
    (vimResPoly (vimHybridPoly 2 lam 3)).coeff 0 = 0 ∧
      (vimResPoly (vimHybridPoly 2 lam 3)).coeff 1 = 0 ∧
      (vimResPoly (vimHybridPoly 2 lam 3)).coeff 2 = 0 ∧
      (vimResPoly (vimHybridPoly 2 lam 3)).coeff 3 =
        1 / 2 * lam - 1 / 2 * lam ^ 2 + 1 / 6 * lam ^ 3 - 1 / 6 ∧
      (vimResPoly (vimHybridPoly 2 lam 3)).coeff 4 =
        1 / 8 * lam - 1 / 4 * lam ^ 2 + 1 / 8 * lam ^ 3 ∧
      (vimResPoly (vimHybridPoly 2 lam 3)).coeff 5 = -1 / 40 * lam ^ 2 + 1 / 40 * lam ^ 3 ∧
      (vimResPoly (vimHybridPoly 2 lam 3)).coeff 6 = 1 / 720 * lam ^ 3 ∧
      ∀ k ≥ 7, (vimResPoly (vimHybridPoly 2 lam 3)).coeff k = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hge⟩ := vimHybridPoly_three_coeff lam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [vimResPoly_coeff, h1, h0]; norm_num
  · rw [vimResPoly_coeff, h2, h1]; norm_num
  · rw [vimResPoly_coeff, h3, h2]; norm_num
  · rw [vimResPoly_coeff, h4, h3]; norm_num; ring
  · rw [vimResPoly_coeff, h5, h4]; norm_num; ring
  · rw [vimResPoly_coeff, h6, h5]; norm_num; ring
  · rw [vimResPoly_coeff, hge 7 (by omega), h6]; norm_num
  · rw [vimResPoly_coeff, hge (k + 1) (by omega), hge k hk]; ring

/-- Exact polynomial objective identity for `vimHybridSeq 2 lam 3` at $T = 1$. -/
theorem residualSquareError_vimHybrid_n3_eq (lam x : ℝ) :
    residualSquareError 2 (vimHybridSeq 2 lam 3) x 1 =
      Real.exp (-2 * x) * vimHybrid3Obj lam := by
  rw [residualSquareError_vimHybridSeq_one,
    vimResInner_eq_sum_of_natDegree_le (natDegree_vimHybridPoly_le 2 lam 3)
      (natDegree_vimHybridPoly_le 2 lam 3)]
  congr 1
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, rge⟩ := vimResPoly_vimHybridPoly_three_coeff lam
  have hr7 := rge 7 (by omega); have hr8 := rge 8 (by omega); have hr9 := rge 9 (by omega)
  have hr10 := rge 10 (by omega); have hr11 := rge 11 (by omega); have hr12 := rge 12 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, r0, r1, r2, r3, r4, r5, r6,
    hr7, hr8, hr9, hr10, hr11, hr12, vimHybrid3Obj]
  norm_num; ring

private lemma hasDerivAt_vimHybrid3Obj (lam : ℝ) :
    HasDerivAt vimHybrid3Obj (vimHybrid3Deriv lam) lam := by
  have hp := fun k : ℕ ↦ hasDerivAt_pow k lam
  exact ((((((((hasDerivAt_const lam (1 / 252 : ℝ)).fun_sub
    ((hasDerivAt_id lam).const_mul (13 / 448))).fun_add
    ((hp 2).const_mul (667 / 7560))).fun_sub
    ((hp 3).const_mul (1599 / 11200))).fun_add
    ((hp 4).const_mul (143791 / 1108800))).fun_sub
    ((hp 5).const_mul (166841 / 2661120))).fun_add
    ((hp 6).const_mul (1635143 / 129729600)))).congr_deriv
    (by simp only [vimHybrid3Deriv]; ring)

private lemma hasDerivAt_vimHybrid3Deriv (lam : ℝ) :
    HasDerivAt vimHybrid3Deriv (vimHybrid3SecondDeriv lam) lam := by
  have hp := fun k : ℕ ↦ hasDerivAt_pow k lam
  exact (((((((hasDerivAt_const lam (-13 / 448 : ℝ)).fun_add
    ((hasDerivAt_id lam).const_mul (667 / 3780))).fun_sub
    ((hp 2).const_mul (4797 / 11200))).fun_add
    ((hp 3).const_mul (143791 / 277200))).fun_sub
    ((hp 4).const_mul (166841 / 532224))).fun_add
    ((hp 5).const_mul (1635143 / 21621600)))).congr_deriv
    (by simp only [vimHybrid3SecondDeriv]; ring)

/-- Derivative of the $n = 3$ Hybrid VIM residual square error with respect to $\lambda$. -/
theorem hasDerivAt_residualSquareError_vimHybrid_n3 (lam x : ℝ) :
    HasDerivAt (fun r ↦ residualSquareError 2 (vimHybridSeq 2 r 3) x 1)
      (Real.exp (-2 * x) * vimHybrid3Deriv lam) lam := by
  rw [show (fun r ↦ residualSquareError 2 (vimHybridSeq 2 r 3) x 1) =
      fun r ↦ Real.exp (-2 * x) * vimHybrid3Obj r from
      funext fun r ↦ residualSquareError_vimHybrid_n3_eq r x]
  exact (hasDerivAt_vimHybrid3Obj lam).const_mul (Real.exp (-2 * x))

/-! ### 2. Convexity Helpers, Local Minimizer ($[0.85, 0.86]$), and Global Minimizer -/

private lemma neg_abs_mul_le_of_abs_le {c x b : ℝ} (hx : |x| ≤ b) : -(|c| * b) ≤ c * x := by
  have ha := neg_abs_le (c * x); rw [abs_mul] at ha; nlinarith [abs_nonneg c]

private lemma vimHybrid3SecondDeriv_pos_center (m h : ℝ) {r : ℝ} (hr : |r - m| ≤ h)
    (hbd : 0 < (667 / 3780 - 4797 / 5600 * m + 143791 / 92400 * m ^ 2 -
        166841 / 133056 * m ^ 3 + 1635143 / 4324320 * m ^ 4) -
      (|-4797 / 5600 + 2 * (143791 / 92400) * m - 3 * (166841 / 133056) * m ^ 2 +
          4 * (1635143 / 4324320) * m ^ 3| * h +
        |143791 / 92400 - 3 * (166841 / 133056) * m +
          6 * (1635143 / 4324320) * m ^ 2| * h ^ 2 +
        |-166841 / 133056 + 4 * (1635143 / 4324320) * m| * h ^ 3 +
        |(1635143 / 4324320 : ℝ)| * h ^ 4)) :
    0 < vimHybrid3SecondDeriv r := by
  set u := r - m
  have hcenter : vimHybrid3SecondDeriv r =
      (667 / 3780 - 4797 / 5600 * m + 143791 / 92400 * m ^ 2 -
        166841 / 133056 * m ^ 3 + 1635143 / 4324320 * m ^ 4) +
      (-4797 / 5600 + 2 * (143791 / 92400) * m - 3 * (166841 / 133056) * m ^ 2 +
        4 * (1635143 / 4324320) * m ^ 3) * u +
      (143791 / 92400 - 3 * (166841 / 133056) * m +
        6 * (1635143 / 4324320) * m ^ 2) * u ^ 2 +
      (-166841 / 133056 + 4 * (1635143 / 4324320) * m) * u ^ 3 +
      (1635143 / 4324320) * u ^ 4 := by
    dsimp [vimHybrid3SecondDeriv, u]; ring
  have hpow : ∀ k : ℕ, |u ^ k| ≤ h ^ k := fun k ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg u) hr k
  have hb1 := neg_abs_mul_le_of_abs_le
    (c := -4797 / 5600 + 2 * (143791 / 92400) * m - 3 * (166841 / 133056) * m ^ 2 +
      4 * (1635143 / 4324320) * m ^ 3) (by simpa using hpow 1)
  have hb2 := neg_abs_mul_le_of_abs_le
    (c := 143791 / 92400 - 3 * (166841 / 133056) * m + 6 * (1635143 / 4324320) * m ^ 2) (hpow 2)
  have hb3 := neg_abs_mul_le_of_abs_le (c := -166841 / 133056 + 4 * (1635143 / 4324320) * m)
    (hpow 3)
  have hb4 := neg_abs_mul_le_of_abs_le (c := (1635143 / 4324320 : ℝ)) (hpow 4)
  rw [hcenter]; linarith

private lemma vimHybrid3Deriv_strictMono_loc :
    StrictMonoOn vimHybrid3Deriv (Set.Icc (85 / 100 : ℝ) (86 / 100)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r _ ↦ (hasDerivAt_vimHybrid3Deriv r).continuousAt.continuousWithinAt)
    fun r hr ↦ by
      rw [interior_Icc] at hr; rw [(hasDerivAt_vimHybrid3Deriv r).deriv]
      exact vimHybrid3SecondDeriv_pos_center (855 / 1000) (5 / 1000)
        (abs_sub_le_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩) (by norm_num)

private lemma vimHybrid3Deriv_strictMono_basin :
    StrictMonoOn vimHybrid3Deriv (Set.Icc (912 / 1000 : ℝ) (920 / 1000)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r _ ↦ (hasDerivAt_vimHybrid3Deriv r).continuousAt.continuousWithinAt)
    fun r hr ↦ by
      rw [interior_Icc] at hr; rw [(hasDerivAt_vimHybrid3Deriv r).deriv]
      exact vimHybrid3SecondDeriv_pos_center (916 / 1000) (4 / 1000)
        (abs_sub_le_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩) (by norm_num)

private lemma exists_vimHybrid3_root {a b : ℝ} (hab : a ≤ b)
    (ha : vimHybrid3Deriv a ≤ 0) (hb : 0 ≤ vimHybrid3Deriv b) :
    ∃ r ∈ Set.Icc a b, vimHybrid3Deriv r = 0 :=
  intermediate_value_Icc hab
    (fun r _ ↦ (hasDerivAt_vimHybrid3Deriv r).continuousAt.continuousWithinAt) ⟨ha, hb⟩

private lemma min_of_deriv_zero_convex {S : Set ℝ} (hS : Convex ℝ S)
    (hf'_mono : StrictMonoOn vimHybrid3Deriv S) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (hf'x₀ : vimHybrid3Deriv x₀ = 0) {y : ℝ} (hy : y ∈ S) :
    vimHybrid3Obj x₀ ≤ vimHybrid3Obj y := by
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope vimHybrid3Obj vimHybrid3Deriv hlt
      (fun r _ ↦ (hasDerivAt_vimHybrid3Obj r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hasDerivAt_vimHybrid3Obj r)
    have hc_neg := (hf'_mono (hS.ordConnected.out hy hx₀ ⟨hc.1.le, hc.2.le⟩) hx₀ hc.2).trans_eq
      hf'x₀
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    linarith [mul_nonpos_of_nonpos_of_nonneg hc_neg.le (sub_nonneg.mpr hlt.le)]
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope vimHybrid3Obj vimHybrid3Deriv hgt
      (fun r _ ↦ (hasDerivAt_vimHybrid3Obj r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hasDerivAt_vimHybrid3Obj r)
    have hc_pos := hf'x₀ ▸ hf'_mono hx₀ (hS.ordConnected.out hx₀ hy ⟨hc.1.le, hc.2.le⟩) hc.1
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
    linarith [mul_nonneg hc_pos.le (sub_nonneg.mpr hgt.le)]

private lemma max_on_Icc_of_convex {S : Set ℝ} (hS : Convex ℝ S)
    (hf'_mono : StrictMonoOn vimHybrid3Deriv S) {a b r : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (har : a ≤ r) (hrb : r ≤ b) :
    vimHybrid3Obj r ≤ max (vimHybrid3Obj a) (vimHybrid3Obj b) := by
  by_contra! hgt
  have hfa : vimHybrid3Obj a < vimHybrid3Obj r := (le_max_left _ _).trans_lt hgt
  have hfb : vimHybrid3Obj b < vimHybrid3Obj r := (le_max_right _ _).trans_lt hgt
  have har' : a < r := lt_of_le_of_ne har (fun h ↦ by subst h; exact hfa.ne rfl)
  have hrb' : r < b := lt_of_le_of_ne hrb (fun h ↦ by subst h; exact hfb.ne rfl)
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope vimHybrid3Obj vimHybrid3Deriv har'
    (fun t _ ↦ (hasDerivAt_vimHybrid3Obj t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_vimHybrid3Obj t)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope vimHybrid3Obj vimHybrid3Deriv hrb'
    (fun t _ ↦ (hasDerivAt_vimHybrid3Obj t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_vimHybrid3Obj t)
  have hc₁p : 0 < vimHybrid3Deriv c₁ := hs₁ ▸ div_pos (sub_pos.mpr hfa) (sub_pos.mpr har')
  have hc₂n : vimHybrid3Deriv c₂ < 0 :=
    hs₂ ▸ div_neg_of_neg_of_pos (sub_neg.mpr hfb) (sub_pos.mpr hrb')
  have hlt := hf'_mono (hS.ordConnected.out ha hb ⟨hc₁.1.le, hc₁.2.le.trans hrb⟩)
    (hS.ordConnected.out ha hb ⟨har.trans hc₂.1.le, hc₂.2.le⟩) (hc₁.2.trans hc₂.1)
  linarith

/-- Existence of a local stationary point $\lambda_{\mathrm{loc}} \in [0.855901, 0.855902]$ of
the $n = 3$ Hybrid VIM residual square error within $10^{-5}$ of the reported $\lambda =
0.85590$. -/
theorem exists_vimHybrid_n3_stationary_opt (x : ℝ) :
    ∃ lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000),
      HasDerivAt (fun r ↦ residualSquareError 2 (vimHybridSeq 2 r 3) x 1) 0 lamLoc ∧
        |lamLoc - vimHybridOptLam3| ≤ 1e-5 := by
  obtain ⟨lamLoc, hmem, hroot⟩ := exists_vimHybrid3_root (a := 855901 / 1000000)
    (b := 855902 / 1000000) (by norm_num) (by simp only [vimHybrid3Deriv]; norm_num)
    (by simp only [vimHybrid3Deriv]; norm_num)
  have hd := hasDerivAt_residualSquareError_vimHybrid_n3 lamLoc x
  rw [hroot, mul_zero] at hd
  refine ⟨lamLoc, hmem, hd, ?_⟩
  rw [vimHybridOptLam3]
  exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Existence of a local minimizer $\lambda_{\mathrm{loc}} \in [0.855901, 0.855902]$ of the
$n = 3$ Hybrid VIM residual square error over $[0.85, 0.86]$. -/
theorem exists_vimHybrid_n3_local_min (x : ℝ) :
    ∃ lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000),
      HasDerivAt (fun r ↦ residualSquareError 2 (vimHybridSeq 2 r 3) x 1) 0 lamLoc ∧
        ∀ lam ∈ Set.Icc (85 / 100 : ℝ) (86 / 100),
          residualSquareError 2 (vimHybridSeq 2 lamLoc 3) x 1 ≤
            residualSquareError 2 (vimHybridSeq 2 lam 3) x 1 := by
  obtain ⟨lamLoc, hmem, hroot⟩ := exists_vimHybrid3_root (a := 855901 / 1000000)
    (b := 855902 / 1000000) (by norm_num) (by simp only [vimHybrid3Deriv]; norm_num)
    (by simp only [vimHybrid3Deriv]; norm_num)
  have hstar : lamLoc ∈ Set.Icc (85 / 100 : ℝ) (86 / 100) :=
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hd := hasDerivAt_residualSquareError_vimHybrid_n3 lamLoc x
  rw [hroot, mul_zero] at hd
  refine ⟨lamLoc, hmem, hd, fun lam hlam ↦ ?_⟩
  rw [residualSquareError_vimHybrid_n3_eq, residualSquareError_vimHybrid_n3_eq]
  exact mul_le_mul_of_nonneg_left
    (min_of_deriv_zero_convex (convex_Icc _ _) vimHybrid3Deriv_strictMono_loc hstar hroot hlam)
    (Real.exp_pos _).le

/-- Existence of the global stationary point $\lambda_{\mathrm{glob}} \in [0.918019, 0.918020]$
of the $n = 3$ Hybrid VIM residual square error within $10^{-6}$ of `vimHybridGlobLam3`. -/
theorem exists_vimHybrid_n3_global_stationary_opt (x : ℝ) :
    ∃ lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000),
      HasDerivAt (fun r ↦ residualSquareError 2 (vimHybridSeq 2 r 3) x 1) 0 lamGlob ∧
        |lamGlob - vimHybridGlobLam3| ≤ 1e-6 := by
  obtain ⟨lamGlob, hmem, hroot⟩ := exists_vimHybrid3_root (a := 918019 / 1000000)
    (b := 918020 / 1000000) (by norm_num) (by simp only [vimHybrid3Deriv]; norm_num)
    (by simp only [vimHybrid3Deriv]; norm_num)
  have hd := hasDerivAt_residualSquareError_vimHybrid_n3 lamGlob x
  rw [hroot, mul_zero] at hd
  refine ⟨lamGlob, hmem, hd, ?_⟩
  rw [vimHybridGlobLam3]
  exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

private def hybC0 : ℤ := 2059200
private def hybC1 : ℤ := -15057900
private def hybC2 : ℤ := 45782880
private def hybC3 : ℤ := -74084868
private def hybC4 : ℤ := 67294188
private def hybC5 : ℤ := -32533995
private def hybC6 : ℤ := 6540572
private def hybD : ℤ := 518918400

private def hybShiftB0 (m : ℤ) : ℤ :=
  hybC0 * 1000 ^ 6 + hybC1 * m * 1000 ^ 5 + hybC2 * m ^ 2 * 1000 ^ 4 +
    hybC3 * m ^ 3 * 1000 ^ 3 + hybC4 * m ^ 4 * 1000 ^ 2 +
    hybC5 * m ^ 5 * 1000 + hybC6 * m ^ 6

private def hybShiftB1 (m : ℤ) : ℤ :=
  hybC1 * 1000 ^ 5 + 2 * hybC2 * m * 1000 ^ 4 + 3 * hybC3 * m ^ 2 * 1000 ^ 3 +
    4 * hybC4 * m ^ 3 * 1000 ^ 2 + 5 * hybC5 * m ^ 4 * 1000 + 6 * hybC6 * m ^ 5

private def hybShiftB2 (m : ℤ) : ℤ :=
  hybC2 * 1000 ^ 4 + 3 * hybC3 * m * 1000 ^ 3 + 6 * hybC4 * m ^ 2 * 1000 ^ 2 +
    10 * hybC5 * m ^ 3 * 1000 + 15 * hybC6 * m ^ 4

private def hybShiftB3 (m : ℤ) : ℤ :=
  hybC3 * 1000 ^ 3 + 4 * hybC4 * m * 1000 ^ 2 + 10 * hybC5 * m ^ 2 * 1000 +
    20 * hybC6 * m ^ 3

private def hybShiftB4 (m : ℤ) : ℤ :=
  hybC4 * 1000 ^ 2 + 5 * hybC5 * m * 1000 + 15 * hybC6 * m ^ 2

private def hybShiftB5 (m : ℤ) : ℤ :=
  hybC5 * 1000 + 6 * hybC6 * m

private def hybBoxOkZ (m h : ℤ) : Bool :=
  decide (6 * hybD * 10 ^ 7 <
    hybShiftB0 m -
      (|hybShiftB1 m| * h + |hybShiftB2 m| * h ^ 2 + |hybShiftB3 m| * h ^ 3 +
        |hybShiftB4 m| * h ^ 4 + |hybShiftB5 m| * h ^ 5 + |hybC6| * h ^ 6))

private def hyb6Boxes : List (ℤ × ℤ) :=
  [(762, 42), (819, 15), (841, 7), (857, 9), (883, 17), (906, 6)]

private lemma hyb6Boxes_check : hyb6Boxes.all (fun p ↦ hybBoxOkZ p.1 p.2) = true := by
  decide

private lemma vimHybrid3Obj_scale_eq (m : ℤ) (r : ℝ) :
    ((hybD : ℝ) * (1000 : ℝ) ^ 6) * vimHybrid3Obj r =
      (hybShiftB0 m : ℝ) + (hybShiftB1 m : ℝ) * (1000 * r - (m : ℝ)) +
        (hybShiftB2 m : ℝ) * (1000 * r - (m : ℝ)) ^ 2 +
        (hybShiftB3 m : ℝ) * (1000 * r - (m : ℝ)) ^ 3 +
        (hybShiftB4 m : ℝ) * (1000 * r - (m : ℝ)) ^ 4 +
        (hybShiftB5 m : ℝ) * (1000 * r - (m : ℝ)) ^ 5 +
        (hybC6 : ℝ) * (1000 * r - (m : ℝ)) ^ 6 := by
  dsimp [vimHybrid3Obj, hybD, hybShiftB0, hybShiftB1, hybShiftB2, hybShiftB3, hybShiftB4,
    hybShiftB5, hybC0, hybC1, hybC2, hybC3, hybC4, hybC5, hybC6]
  push_cast
  ring

private lemma hyb6Boxes_sound {m h : ℤ} (hok : hybBoxOkZ m h = true) {r : ℝ}
    (hr : |r - (m : ℝ) / 1000| ≤ (h : ℝ) / 1000) :
    (6 / 10 ^ 11 : ℝ) < vimHybrid3Obj r := by
  set v : ℝ := 1000 * r - (m : ℝ)
  have hDpos : (0 : ℝ) < (hybD : ℝ) * (1000 : ℝ) ^ 6 := by norm_num [hybD]
  have hv : |v| ≤ (h : ℝ) := by
    rw [show v = 1000 * (r - (m : ℝ) / 1000) by simp [v]; ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]
    linarith
  have hpow : ∀ k : ℕ, |v ^ k| ≤ (h : ℝ) ^ k := fun k ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg v) hv k
  have hb1 := neg_abs_mul_le_of_abs_le (c := (hybShiftB1 m : ℝ)) (by simpa using hpow 1)
  have hb2 := neg_abs_mul_le_of_abs_le (c := (hybShiftB2 m : ℝ)) (hpow 2)
  have hb3 := neg_abs_mul_le_of_abs_le (c := (hybShiftB3 m : ℝ)) (hpow 3)
  have hb4 := neg_abs_mul_le_of_abs_le (c := (hybShiftB4 m : ℝ)) (hpow 4)
  have hb5 := neg_abs_mul_le_of_abs_le (c := (hybShiftB5 m : ℝ)) (hpow 5)
  have hb6 := neg_abs_mul_le_of_abs_le (c := (hybC6 : ℝ)) (hpow 6)
  have hR : ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) <
      (hybShiftB0 m : ℝ) -
        (|(hybShiftB1 m : ℝ)| * (h : ℝ) + |(hybShiftB2 m : ℝ)| * (h : ℝ) ^ 2 +
          |(hybShiftB3 m : ℝ)| * (h : ℝ) ^ 3 + |(hybShiftB4 m : ℝ)| * (h : ℝ) ^ 4 +
          |(hybShiftB5 m : ℝ)| * (h : ℝ) ^ 5 + |(hybC6 : ℝ)| * (h : ℝ) ^ 6) := by
    have hZ := Int.cast_lt (R := ℝ).mpr (of_decide_eq_true hok)
    push_cast at hZ
    simpa [Int.cast_abs] using hZ
  have hscaled : ((hybD : ℝ) * 1000 ^ 6) * (6 / 10 ^ 11 : ℝ) <
      ((hybD : ℝ) * 1000 ^ 6) * vimHybrid3Obj r := by
    rw [show ((hybD : ℝ) * 1000 ^ 6) * (6 / 10 ^ 11 : ℝ) =
        ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) by push_cast [hybD]; ring, vimHybrid3Obj_scale_eq m r]
    change _ < (hybShiftB0 m : ℝ) + (hybShiftB1 m : ℝ) * v + (hybShiftB2 m : ℝ) * v ^ 2 +
      (hybShiftB3 m : ℝ) * v ^ 3 + (hybShiftB4 m : ℝ) * v ^ 4 + (hybShiftB5 m : ℝ) * v ^ 5 +
      (hybC6 : ℝ) * v ^ 6
    linarith
  exact lt_of_mul_lt_mul_left hscaled hDpos.le

private lemma vimHybrid3Obj_gt_left {r : ℝ} (hr : r ≤ 72 / 100) :
    (6 / 10 ^ 11 : ℝ) < vimHybrid3Obj r := by
  set w : ℝ := 720 - 1000 * r
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hDpos : (0 : ℝ) < (hybD : ℝ) * (1000 : ℝ) ^ 6 := by norm_num [hybD]
  have hc : 6 * hybD * 10 ^ 7 < hybShiftB0 720 ∧ hybShiftB1 720 < 0 ∧
      0 < hybShiftB2 720 ∧ hybShiftB3 720 < 0 ∧ 0 < hybShiftB4 720 ∧
      hybShiftB5 720 < 0 ∧ 0 < hybC6 := by decide
  have h0 : ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) < (hybShiftB0 720 : ℝ) := Int.cast_lt.mpr hc.1
  have h1 : (0 : ℝ) < -(hybShiftB1 720 : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hc.2.1)
  have h2 : (0 : ℝ) < (hybShiftB2 720 : ℝ) := Int.cast_pos.mpr hc.2.2.1
  have h3 : (0 : ℝ) < -(hybShiftB3 720 : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hc.2.2.2.1)
  have h4 : (0 : ℝ) < (hybShiftB4 720 : ℝ) := Int.cast_pos.mpr hc.2.2.2.2.1
  have h5 : (0 : ℝ) < -(hybShiftB5 720 : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hc.2.2.2.2.2.1)
  have h6 : (0 : ℝ) < (hybC6 : ℝ) := Int.cast_pos.mpr hc.2.2.2.2.2.2
  have hscaled : ((hybD : ℝ) * 1000 ^ 6) * (6 / 10 ^ 11 : ℝ) <
      ((hybD : ℝ) * 1000 ^ 6) * vimHybrid3Obj r := by
    rw [show ((hybD : ℝ) * 1000 ^ 6) * (6 / 10 ^ 11 : ℝ) =
        ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) by push_cast [hybD]; ring, vimHybrid3Obj_scale_eq 720 r,
      show 1000 * r - ((720 : ℤ) : ℝ) = -w by dsimp [w]; push_cast; ring]
    have hpoly : ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) < (hybShiftB0 720 : ℝ) +
        (-(hybShiftB1 720 : ℝ) * w + (hybShiftB2 720 : ℝ) * w ^ 2 +
          -(hybShiftB3 720 : ℝ) * w ^ 3 + (hybShiftB4 720 : ℝ) * w ^ 4 +
          -(hybShiftB5 720 : ℝ) * w ^ 5 + (hybC6 : ℝ) * w ^ 6) := by
      linarith [show 0 ≤ -(hybShiftB1 720 : ℝ) * w + (hybShiftB2 720 : ℝ) * w ^ 2 +
          -(hybShiftB3 720 : ℝ) * w ^ 3 + (hybShiftB4 720 : ℝ) * w ^ 4 +
          -(hybShiftB5 720 : ℝ) * w ^ 5 + (hybC6 : ℝ) * w ^ 6 by positivity]
    convert hpoly using 1; ring
  exact lt_of_mul_lt_mul_left hscaled hDpos.le

private lemma vimHybrid3Obj_gt_right {r : ℝ} (hr : 920 / 1000 ≤ r) :
    (6 / 10 ^ 11 : ℝ) < vimHybrid3Obj r := by
  set v : ℝ := 1000 * r - 920
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hDpos : (0 : ℝ) < (hybD : ℝ) * (1000 : ℝ) ^ 6 := by norm_num [hybD]
  have hc : 6 * hybD * 10 ^ 7 < hybShiftB0 920 ∧ 0 < hybShiftB1 920 ∧
      0 < hybShiftB2 920 ∧ 0 < hybShiftB3 920 ∧ 0 < hybShiftB4 920 ∧
      0 < hybShiftB5 920 ∧ 0 < hybC6 := by decide
  have h0 : ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) < (hybShiftB0 920 : ℝ) := Int.cast_lt.mpr hc.1
  have h1 : (0 : ℝ) < (hybShiftB1 920 : ℝ) := Int.cast_pos.mpr hc.2.1
  have h2 : (0 : ℝ) < (hybShiftB2 920 : ℝ) := Int.cast_pos.mpr hc.2.2.1
  have h3 : (0 : ℝ) < (hybShiftB3 920 : ℝ) := Int.cast_pos.mpr hc.2.2.2.1
  have h4 : (0 : ℝ) < (hybShiftB4 920 : ℝ) := Int.cast_pos.mpr hc.2.2.2.2.1
  have h5 : (0 : ℝ) < (hybShiftB5 920 : ℝ) := Int.cast_pos.mpr hc.2.2.2.2.2.1
  have h6 : (0 : ℝ) < (hybC6 : ℝ) := Int.cast_pos.mpr hc.2.2.2.2.2.2
  have hscaled : ((hybD : ℝ) * 1000 ^ 6) * (6 / 10 ^ 11 : ℝ) <
      ((hybD : ℝ) * 1000 ^ 6) * vimHybrid3Obj r := by
    rw [show ((hybD : ℝ) * 1000 ^ 6) * (6 / 10 ^ 11 : ℝ) =
        ((6 * hybD * 10 ^ 7 : ℤ) : ℝ) by push_cast [hybD]; ring, vimHybrid3Obj_scale_eq 920 r]
    change _ < (hybShiftB0 920 : ℝ) + (hybShiftB1 920 : ℝ) * v + (hybShiftB2 920 : ℝ) * v ^ 2 +
      (hybShiftB3 920 : ℝ) * v ^ 3 + (hybShiftB4 920 : ℝ) * v ^ 4 +
      (hybShiftB5 920 : ℝ) * v ^ 5 + (hybC6 : ℝ) * v ^ 6
    linarith [show 0 ≤ (hybShiftB1 920 : ℝ) * v + (hybShiftB2 920 : ℝ) * v ^ 2 +
        (hybShiftB3 920 : ℝ) * v ^ 3 + (hybShiftB4 920 : ℝ) * v ^ 4 +
        (hybShiftB5 920 : ℝ) * v ^ 5 + (hybC6 : ℝ) * v ^ 6 by positivity]
  exact lt_of_mul_lt_mul_left hscaled hDpos.le

private lemma hyb6Boxes_gt {r : ℝ} (h1 : 720 / 1000 < r) (h2 : r < 912 / 1000) :
    (6 / 10 ^ 11 : ℝ) < vimHybrid3Obj r := by
  have hall := List.all_eq_true.mp hyb6Boxes_check
  have mk : ∀ (m h : ℤ), (m, h) ∈ hyb6Boxes → |r - (m : ℝ) / 1000| ≤ (h : ℝ) / 1000 →
      (6 / 10 ^ 11 : ℝ) < vimHybrid3Obj r := fun m h hm hb ↦
    hyb6Boxes_sound (by simpa using hall (m, h) hm) hb
  by_cases c1 : r ≤ 804 / 1000
  · exact mk 762 42 (by simp [hyb6Boxes]) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  by_cases c2 : r ≤ 834 / 1000
  · exact mk 819 15 (by simp [hyb6Boxes]) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  by_cases c3 : r ≤ 848 / 1000
  · exact mk 841 7 (by simp [hyb6Boxes]) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  by_cases c4 : r ≤ 866 / 1000
  · exact mk 857 9 (by simp [hyb6Boxes]) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  by_cases c5 : r ≤ 900 / 1000
  · exact mk 883 17 (by simp [hyb6Boxes]) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  exact mk 906 6 (by simp [hyb6Boxes]) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- Existence of the global minimizer $\lambda_{\mathrm{glob}} \in [0.918019, 0.918020]$ of the
$n = 3$ Hybrid VIM residual square error over all $\lambda \in \mathbb{R}$. -/
theorem exists_vimHybrid_n3_global_min (x : ℝ) :
    ∃ lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000),
      ∀ lam : ℝ, residualSquareError 2 (vimHybridSeq 2 lamGlob 3) x 1 ≤
        residualSquareError 2 (vimHybridSeq 2 lam 3) x 1 := by
  obtain ⟨lamGlob, hmem, hroot⟩ := exists_vimHybrid3_root (a := 918019 / 1000000)
    (b := 918020 / 1000000) (by norm_num) (by simp only [vimHybrid3Deriv]; norm_num)
    (by simp only [vimHybrid3Deriv]; norm_num)
  have hbas : lamGlob ∈ Set.Icc (912 / 1000 : ℝ) (920 / 1000) :=
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hglob_lt : vimHybrid3Obj lamGlob < (6 / 10 ^ 11 : ℝ) :=
    (min_of_deriv_zero_convex (convex_Icc _ _) vimHybrid3Deriv_strictMono_basin hbas hroot
      (y := 918019 / 1000000) (by norm_num)).trans_lt (by dsimp [vimHybrid3Obj]; norm_num)
  refine ⟨lamGlob, hmem, fun lam ↦ ?_⟩
  rw [residualSquareError_vimHybrid_n3_eq, residualSquareError_vimHybrid_n3_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases le_or_gt lam (72 / 100) with hleft | hmid1
  · exact hglob_lt.le.trans (vimHybrid3Obj_gt_left hleft).le
  · rcases lt_or_ge lam (912 / 1000) with hbox | hmid2
    · exact hglob_lt.le.trans (hyb6Boxes_gt (by linarith) hbox).le
    · rcases le_or_gt lam (920 / 1000) with hbasin | hright
      · exact min_of_deriv_zero_convex (convex_Icc _ _) vimHybrid3Deriv_strictMono_basin hbas
          hroot ⟨hmid2, hbasin⟩
      · exact hglob_lt.le.trans (vimHybrid3Obj_gt_right hright.le).le

/-! ### 3. Strict Improvement and Refutation of Reported $\lambda = 0.85590$ -/

private lemma vimHybrid3Obj_diff_le {S : Set ℝ} {a b r : ℝ} (hS : Set.Icc a b ⊆ S)
    (hmono : StrictMonoOn vimHybrid3Deriv S) (hr : r ∈ Set.Icc a b)
    (hva : -(1e-11 : ℝ) ≤ vimHybrid3Deriv a) (hvb : vimHybrid3Deriv b ≤ (1e-11 : ℝ)) :
    |vimHybrid3Obj r - vimHybrid3Obj a| ≤ (1e-11 : ℝ) * (b - a) := by
  rcases eq_or_lt_of_le hr.1 with heq | hlt
  · rw [← heq, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hr.1.trans hr.2))
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope vimHybrid3Obj vimHybrid3Deriv hlt
      (fun t _ ↦ (hasDerivAt_vimHybrid3Obj t).continuousAt.continuousWithinAt)
      fun t _ ↦ hasDerivAt_vimHybrid3Obj t
    have hc1 : |vimHybrid3Deriv c| ≤ (1e-11 : ℝ) := abs_le.mpr
      ⟨hva.trans ((hmono.le_iff_le (hS ⟨le_rfl, hr.1.trans hr.2⟩)
        (hS ⟨hc.1.le, hc.2.le.trans hr.2⟩)).mpr hc.1.le),
       ((hmono.le_iff_le (hS ⟨hc.1.le, hc.2.le.trans hr.2⟩)
         (hS ⟨hr.1.trans hr.2, le_rfl⟩)).mpr (hc.2.le.trans hr.2)).trans hvb⟩
    have hpos : 0 < r - a := sub_pos.mpr hlt
    rw [show vimHybrid3Obj r - vimHybrid3Obj a = vimHybrid3Deriv c * (r - a) by
        rw [hslope, div_mul_cancel₀ _ hpos.ne'], abs_mul, abs_of_pos hpos]
    exact mul_le_mul hc1 (by linarith [hr.2]) hpos.le (by positivity)

private lemma vimHybrid3Obj_glob_bounds {lamGlob : ℝ}
    (hg : lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000)) :
    (5.6e-11 : ℝ) < vimHybrid3Obj lamGlob ∧ vimHybrid3Obj lamGlob < (5.7e-11 : ℝ) := by
  have hd := vimHybrid3Obj_diff_le (S := Set.Icc (912 / 1000 : ℝ) (920 / 1000))
    (fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩) vimHybrid3Deriv_strictMono_basin hg
    (by simp only [vimHybrid3Deriv]; norm_num) (by simp only [vimHybrid3Deriv]; norm_num)
  have hb_lo : (5.69e-11 : ℝ) < vimHybrid3Obj (918019 / 1000000) := by
    dsimp [vimHybrid3Obj]; norm_num
  have hb_hi : vimHybrid3Obj (918019 / 1000000) < (5.697e-11 : ℝ) := by
    dsimp [vimHybrid3Obj]; norm_num
  rcases abs_le.mp hd with ⟨hd1, hd2⟩; exact ⟨by linarith, by linarith⟩

private lemma vimHybrid3Obj_loc_bounds {lamLoc : ℝ}
    (hl : lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000)) :
    (1.695e-10 : ℝ) < vimHybrid3Obj lamLoc ∧
      vimHybrid3Obj lamLoc < vimHybrid3Obj vimHybridOptLam3 := by
  have hd := vimHybrid3Obj_diff_le (S := Set.Icc (85 / 100 : ℝ) (86 / 100))
    (fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩) vimHybrid3Deriv_strictMono_loc hl
    (by simp only [vimHybrid3Deriv]; norm_num) (by simp only [vimHybrid3Deriv]; norm_num)
  have hb_lo : (1.6954e-10 : ℝ) < vimHybrid3Obj (855901 / 1000000) := by
    dsimp [vimHybrid3Obj]; norm_num
  have hmax := max_on_Icc_of_convex (convex_Icc _ _) vimHybrid3Deriv_strictMono_loc
    (a := 855901 / 1000000) (b := 855902 / 1000000) (by norm_num) (by norm_num) hl.1 hl.2
  have hlt : max (vimHybrid3Obj (855901 / 1000000)) (vimHybrid3Obj (855902 / 1000000)) <
      vimHybrid3Obj vimHybridOptLam3 :=
    max_lt (by dsimp [vimHybrid3Obj, vimHybridOptLam3]; norm_num)
      (by dsimp [vimHybrid3Obj, vimHybridOptLam3]; norm_num)
  rcases abs_le.mp hd with ⟨hd1, _⟩; exact ⟨by linarith, hmax.trans_lt hlt⟩

/-- Strict improvement of `vimHybridGlobLam3 = 0.918019` over the reported parameter
`vimHybridOptLam3 = 0.85590` (`\eqref{eq:ramos_VIM_PicKras}`). -/
theorem vimHybrid_n3_strict_lt_reported (x : ℝ) :
    residualSquareError 2 (vimHybridSeq 2 vimHybridGlobLam3 3) x 1 <
      residualSquareError 2 (vimHybridSeq 2 vimHybridOptLam3 3) x 1 := by
  rw [residualSquareError_vimHybrid_n3_eq, residualSquareError_vimHybrid_n3_eq]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  simp only [vimHybrid3Obj, vimHybridGlobLam3, vimHybridOptLam3]; norm_num

/-- Strict improvement of any global-basin stationary point
$\lambda_{\mathrm{glob}} \in [0.918019, 0.918020]$ over any local stationary point
$\lambda_{\mathrm{loc}} \in [0.855901, 0.855902]$, and of $\lambda_{\mathrm{loc}}$ over the
reported value `vimHybridOptLam3 = 0.85590`. -/
theorem vimHybrid_n3_stationary_strict_lt_reported (x : ℝ) {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000))
    (hl : lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000)) :
    residualSquareError 2 (vimHybridSeq 2 lamGlob 3) x 1 <
        residualSquareError 2 (vimHybridSeq 2 lamLoc 3) x 1 ∧
      residualSquareError 2 (vimHybridSeq 2 lamLoc 3) x 1 <
        residualSquareError 2 (vimHybridSeq 2 vimHybridOptLam3 3) x 1 := by
  rw [residualSquareError_vimHybrid_n3_eq, residualSquareError_vimHybrid_n3_eq,
    residualSquareError_vimHybrid_n3_eq]
  have hgb := vimHybrid3Obj_glob_bounds hg
  have hlb := vimHybrid3Obj_loc_bounds hl
  exact ⟨mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _),
    mul_lt_mul_of_pos_left hlb.2 (Real.exp_pos _)⟩

/-- Refutation of the reported parameter `vimHybridOptLam3 = 0.85590` as a global minimizer of the
$n = 3$ Hybrid VIM residual square error over $\lambda \in \mathbb{R}$. -/
theorem not_global_min_vimHybrid_reported (x : ℝ) :
    ¬ (∀ lam : ℝ, residualSquareError 2 (vimHybridSeq 2 vimHybridOptLam3 3) x 1 ≤
        residualSquareError 2 (vimHybridSeq 2 lam 3) x 1) := by
  intro hmin
  exact (vimHybrid_n3_strict_lt_reported x).not_ge (hmin vimHybridGlobLam3)

/-! ### 4. Updated $n = 3$ VIM Scheme Comparisons and Long-Time Divergence -/

private lemma residualSquareError_vimPicard_n3 (x : ℝ) :
    residualSquareError 2 (vimPicardApprox 2 3) x 1 = Real.exp (-2 * x) * (1 / 252 : ℝ) := by
  have hp : vimPicardPoly 2 3 = 1 - Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 -
      (1 / 6 : ℝ) • Polynomial.X ^ 3 := by
    rw [vimPicardPoly_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Polynomial.smul_eq_C_mul]
    ext i
    rcases i with _ | _ | _ | _ | i <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X] <;> norm_num
  have hdeg : (vimPicardPoly 2 3).natDegree ≤ 3 := by
    rw [hp, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases n with _ | _ | _ | _ | n <;> simp_all [Polynomial.coeff_one, Polynomial.coeff_X]
  rw [residualSquareError_vimPicardApprox_one, vimResInner_eq_sum_of_natDegree_le hdeg hdeg]
  have hc : ∀ k : ℕ, (vimResPoly (vimPicardPoly 2 3)).coeff k =
      if k = 3 then (-1 / 6 : ℝ) else 0 := fun k ↦ by
    rw [vimResPoly_coeff, hp]
    rcases k with _ | _ | _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X] <;> norm_num
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc]
  norm_num

/-- Strict ordering of the time-averaged residual square error $\mathcal{E}(n = 3, x, 1)$ at
$a = 2, T = 1$: $\mathrm{Ishikawa} < \mathrm{Hybrid}(\lambda_{\mathrm{glob}}) <
\mathrm{Hybrid}(\lambda_{\mathrm{loc}}) < \mathrm{Hybrid}(0.85590) < \mathrm{Mann} <
\mathrm{Picard}$. -/
theorem vim_n3_residualSquareError_comparison (x : ℝ) {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000))
    (hl : lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000)) :
    residualSquareError 2 (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3)
        x 1 <
      residualSquareError 2 (vimHybridSeq 2 lamGlob 3) x 1 ∧
    residualSquareError 2 (vimHybridSeq 2 lamGlob 3) x 1 <
      residualSquareError 2 (vimHybridSeq 2 lamLoc 3) x 1 ∧
    residualSquareError 2 (vimHybridSeq 2 lamLoc 3) x 1 <
      residualSquareError 2 (vimHybridSeq 2 vimHybridOptLam3 3) x 1 ∧
    residualSquareError 2 (vimHybridSeq 2 vimHybridOptLam3 3) x 1 <
      residualSquareError 2 (vimMannSeq 2 vimMannOptParam 3) x 1 ∧
    residualSquareError 2 (vimMannSeq 2 vimMannOptParam 3) x 1 <
      residualSquareError 2 (vimPicardApprox 2 3) x 1 := by
  have hstat := vimHybrid_n3_stationary_strict_lt_reported x hg hl
  have hgb := vimHybrid3Obj_glob_bounds hg
  have hexp : 0 < Real.exp (-2 * x) := Real.exp_pos _
  refine ⟨(vimIshikawa_opt3_res_lt x).trans ?_, hstat.1, hstat.2, ?_, ?_⟩
  · rw [residualSquareError_vimHybrid_n3_eq]
    exact mul_lt_mul_of_pos_left (by linarith [hgb.1]) hexp
  · rw [residualSquareError_vimHybrid_n3_eq, residualSquareError_vimMann_opt3]
    exact mul_lt_mul_of_pos_left
      (by simp only [vimHybrid3Obj, vimHybridOptLam3]; norm_num) hexp
  · rw [residualSquareError_vimMann_opt3, residualSquareError_vimPicard_n3]
    exact mul_lt_mul_of_pos_left (by norm_num) hexp

private lemma vimHybrid_opt3_eval_one (lam : ℝ) :
    (vimHybridPoly 2 lam 3).eval 1 =
      1 / 3 + 1 / 8 * lam - 3 / 20 * lam ^ 2 + 43 / 720 * lam ^ 3 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, _⟩ := vimHybridPoly_three_coeff lam
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_vimHybridPoly_le 2 lam 3))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow, mul_one,
    c0, c1, c2, c3, c4, c5, c6]; ring

private lemma vimHybrid_opt3_err_chain {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000))
    (hl : lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000)) :
    let eIsh := |Real.exp (-1) -
      (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).eval 1|
    let eGlob := |Real.exp (-1) - (vimHybridPoly 2 lamGlob 3).eval 1|
    let eLoc := |Real.exp (-1) - (vimHybridPoly 2 lamLoc 3).eval 1|
    let eRep := |Real.exp (-1) - (vimHybridPoly 2 vimHybridOptLam3 3).eval 1|
    let eMann := |Real.exp (-1) - (vimMannPoly 2 vimMannOptParam 3).eval 1|
    let ePic := |Real.exp (-1) - (vimPicardPoly 2 3).eval 1|
    0 < eIsh ∧ eIsh < eGlob ∧ eGlob < eLoc ∧ eLoc < eRep ∧ eRep < eMann ∧ eMann < ePic := by
  obtain ⟨he_lo, he_hi⟩ := exp_neg_one_bounds
  obtain ⟨hish_pos, hish_hi⟩ := vimIshikawa_opt3_err_bounds
  obtain ⟨hmann_lo, hmann_hi⟩ := vimMann_opt3_err_bounds
  set q : ℝ → ℝ := fun r ↦ 1 / 3 + 1 / 8 * r - 3 / 20 * r ^ 2 + 43 / 720 * r ^ 3
  have hq_lip : ∀ r c : ℝ, 0.855 ≤ c → c ≤ r → r ≤ 0.920 →
      |q r - q c| ≤ (r - c) * (1 / 25) := by
    intro r c hc hcr hr
    have hdiff : q r - q c = (r - c) * (1 / 8 - 3 / 20 * (r + c) +
        43 / 720 * (r ^ 2 + r * c + c ^ 2)) := by dsimp [q]; ring
    have hbd : -(1 / 25 : ℝ) ≤ 1 / 8 - 3 / 20 * (r + c) +
        43 / 720 * (r ^ 2 + r * c + c ^ 2) ∧
        1 / 8 - 3 / 20 * (r + c) + 43 / 720 * (r ^ 2 + r * c + c ^ 2) ≤ 1 / 25 := by
      constructor <;> nlinarith
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hcr)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hbd) (sub_nonneg.mpr hcr)
  have hg_ev : (0.36787704 : ℝ) < (vimHybridPoly 2 lamGlob 3).eval 1 ∧
      (vimHybridPoly 2 lamGlob 3).eval 1 < (0.36787713 : ℝ) := by
    rw [vimHybrid_opt3_eval_one]
    have hb := abs_le.mp (hq_lip lamGlob (918019 / 1000000) (by norm_num) hg.1
      (hg.2.trans (by norm_num)))
    have hval : (0.36787708 : ℝ) < q (918019 / 1000000) ∧
        q (918019 / 1000000) < (0.36787709 : ℝ) := by dsimp [q]; norm_num
    change _ < q lamGlob ∧ q lamGlob < _; exact ⟨by linarith [hg.2], by linarith [hg.2]⟩
  have hl_ev : (0.36788203 : ℝ) < (vimHybridPoly 2 lamLoc 3).eval 1 ∧
      (vimHybridPoly 2 lamLoc 3).eval 1 < (0.36788212 : ℝ) := by
    rw [vimHybrid_opt3_eval_one]
    have hb := abs_le.mp (hq_lip lamLoc (855901 / 1000000) (by norm_num) hl.1
      (hl.2.trans (by norm_num)))
    have hval : (0.36788207 : ℝ) < q (855901 / 1000000) ∧
        q (855901 / 1000000) < (0.36788208 : ℝ) := by dsimp [q]; norm_num
    change _ < q lamLoc ∧ q lamLoc < _; exact ⟨by linarith [hl.2], by linarith [hl.2]⟩
  have hloc_lt_rep : (vimHybridPoly 2 lamLoc 3).eval 1 <
      (vimHybridPoly 2 vimHybridOptLam3 3).eval 1 := by
    rw [vimHybrid_opt3_eval_one, vimHybrid_opt3_eval_one]
    set u : ℝ := vimHybridOptLam3
    have hu1 : u < lamLoc := by dsimp [u, vimHybridOptLam3]; linarith [hl.1]
    have hdiff : q lamLoc - q u = (lamLoc - u) * (1 / 8 - 3 / 20 * (lamLoc + u) +
        43 / 720 * (lamLoc ^ 2 + lamLoc * u + u ^ 2)) := by dsimp [q]; ring
    have h2l : lamLoc ^ 2 ≤ (0.856 : ℝ) ^ 2 := by nlinarith [hl.1, hl.2]
    have hlu : lamLoc * u ≤ (0.856 : ℝ) * u := by
      dsimp [u, vimHybridOptLam3]; nlinarith [hl.1, hl.2]
    have hfac : 1 / 8 - 3 / 20 * (lamLoc + u) +
        43 / 720 * (lamLoc ^ 2 + lamLoc * u + u ^ 2) < 0 := by
      dsimp [u, vimHybridOptLam3] at hlu ⊢; linarith [hl.1]
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hu1) hfac
    dsimp [q] at hdiff; linarith
  have hpic_ev : (vimPicardPoly 2 3).eval 1 = 1 / 3 := by
    rw [vimPicardPoly_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]; norm_num
  have hglob_pos : 0 < Real.exp (-1) - (vimHybridPoly 2 lamGlob 3).eval 1 := by linarith [hg_ev.2]
  have hloc_pos : 0 < (vimHybridPoly 2 lamLoc 3).eval 1 - Real.exp (-1) := by linarith [hl_ev.1]
  have hrep_pos : 0 < (vimHybridPoly 2 vimHybridOptLam3 3).eval 1 - Real.exp (-1) := by linarith
  have hrep_hi : (vimHybridPoly 2 vimHybridOptLam3 3).eval 1 < (0.367883 : ℝ) := by
    rw [vimHybrid_opt3_eval_one, vimHybridOptLam3]; norm_num
  have hpic_pos : 0 < Real.exp (-1) - (1 / 3 : ℝ) := by linarith
  dsimp only
  rw [abs_of_pos hglob_pos, abs_sub_comm _ ((vimHybridPoly 2 lamLoc 3).eval 1), abs_of_pos hloc_pos,
    abs_sub_comm _ ((vimHybridPoly 2 vimHybridOptLam3 3).eval 1), abs_of_pos hrep_pos, hpic_ev,
    abs_of_pos hpic_pos]
  exact ⟨hish_pos, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma pointwiseError_vim_at_one {u : ℝ → ℝ → ℝ} {P : Polynomial ℝ}
    (hu : ∀ y s, u y s = Real.exp (-y) * P.eval s) :
    pointwiseError 2 u 1 1 = Real.exp (-1) * |Real.exp (-1) - P.eval 1| := by
  rw [show u = fun y s ↦ Real.exp (-y) * P.eval s from funext fun y ↦ funext (hu y),
    pointwiseError_separable_vim]; norm_num

/-- Strict ordering of the pointwise approximation error at $(x = 1, t = 1)$ for $n = 3, a = 2$
(Fig. 1(b)): $\mathrm{Ishikawa} < \mathrm{Hybrid}(\lambda_{\mathrm{glob}}) <
\mathrm{Hybrid}(\lambda_{\mathrm{loc}}) < \mathrm{Hybrid}(0.85590) < \mathrm{Mann} <
\mathrm{Picard}$. -/
theorem vim_n3_pointwiseError_x1_comparison {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000))
    (hl : lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000)) :
    pointwiseError 2 (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3) 1 1 <
      pointwiseError 2 (vimHybridSeq 2 lamGlob 3) 1 1 ∧
    pointwiseError 2 (vimHybridSeq 2 lamGlob 3) 1 1 <
      pointwiseError 2 (vimHybridSeq 2 lamLoc 3) 1 1 ∧
    pointwiseError 2 (vimHybridSeq 2 lamLoc 3) 1 1 <
      pointwiseError 2 (vimHybridSeq 2 vimHybridOptLam3 3) 1 1 ∧
    pointwiseError 2 (vimHybridSeq 2 vimHybridOptLam3 3) 1 1 <
      pointwiseError 2 (vimMannSeq 2 vimMannOptParam 3) 1 1 ∧
    pointwiseError 2 (vimMannSeq 2 vimMannOptParam 3) 1 1 <
      pointwiseError 2 (vimPicardApprox 2 3) 1 1 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := vimHybrid_opt3_err_chain hg hl
  have hexp : 0 < Real.exp (-1) := Real.exp_pos _
  rw [pointwiseError_vim_at_one (vimIshikawaSeq_eq_poly 2 _ _ 3),
    pointwiseError_vim_at_one (vimHybridSeq_eq_poly 2 lamGlob 3),
    pointwiseError_vim_at_one (vimHybridSeq_eq_poly 2 lamLoc 3),
    pointwiseError_vim_at_one (vimHybridSeq_eq_poly 2 vimHybridOptLam3 3),
    pointwiseError_vim_at_one (vimMannSeq_eq_poly 2 vimMannOptParam 3),
    pointwiseError_vim_at_one (fun y s ↦ by
      rw [← picardIter_vimOp_eq_vimPicardApprox, picardIter_vimOp_eq_poly])]
  exact ⟨mul_lt_mul_of_pos_left h1 hexp, mul_lt_mul_of_pos_left h2 hexp,
    mul_lt_mul_of_pos_left h3 hexp, mul_lt_mul_of_pos_left h4 hexp,
    mul_lt_mul_of_pos_left h5 hexp⟩

/-- Strict ordering of the base-10 logarithmic error $E^{(3)}(x = 1, t = 1)$ at $a = 2$
(Fig. 1(b)): $\mathrm{Ishikawa} < \mathrm{Hybrid}(\lambda_{\mathrm{glob}}) <
\mathrm{Hybrid}(\lambda_{\mathrm{loc}}) < \mathrm{Hybrid}(0.85590) < \mathrm{Mann} <
\mathrm{Picard}$. -/
theorem vim_n3_logTenError_x1_comparison {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (918019 / 1000000 : ℝ) (918020 / 1000000))
    (hl : lamLoc ∈ Set.Icc (855901 / 1000000 : ℝ) (855902 / 1000000)) :
    logTenError 2 (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3) 1 1 <
      logTenError 2 (vimHybridSeq 2 lamGlob 3) 1 1 ∧
    logTenError 2 (vimHybridSeq 2 lamGlob 3) 1 1 <
      logTenError 2 (vimHybridSeq 2 lamLoc 3) 1 1 ∧
    logTenError 2 (vimHybridSeq 2 lamLoc 3) 1 1 <
      logTenError 2 (vimHybridSeq 2 vimHybridOptLam3 3) 1 1 ∧
    logTenError 2 (vimHybridSeq 2 vimHybridOptLam3 3) 1 1 <
      logTenError 2 (vimMannSeq 2 vimMannOptParam 3) 1 1 ∧
    logTenError 2 (vimMannSeq 2 vimMannOptParam 3) 1 1 <
      logTenError 2 (vimPicardApprox 2 3) 1 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := vim_n3_pointwiseError_x1_comparison hg hl
  have hish_pos : 0 < pointwiseError 2
      (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3) 1 1 := by
    rw [pointwiseError_vim_at_one (vimIshikawaSeq_eq_poly 2 _ _ 3)]
    exact mul_pos (Real.exp_pos _) vimIshikawa_opt3_err_bounds.1
  have hp_glob := hish_pos.trans h1; have hp_loc := hp_glob.trans h2
  have hp_rep := hp_loc.trans h3; have hp_mann := hp_rep.trans h4
  have hne : ∀ {u : ℝ → ℝ → ℝ}, 0 < pointwiseError 2 u 1 1 → u 1 1 ≠ exactSol 2 1 1 :=
    fun hu ↦ mt (pointwiseError_eq_zero_iff 2 _ 1 1).mpr hu.ne'
  exact ⟨(logTenError_lt_logTenError_iff 2 (hne hish_pos) (hne hp_glob)).mpr h1,
    (logTenError_lt_logTenError_iff 2 (hne hp_glob) (hne hp_loc)).mpr h2,
    (logTenError_lt_logTenError_iff 2 (hne hp_loc) (hne hp_rep)).mpr h3,
    (logTenError_lt_logTenError_iff 2 (hne hp_rep) (hne hp_mann)).mpr h4,
    (logTenError_lt_logTenError_iff 2 (hne hp_mann) (hne (hp_mann.trans h5))).mpr h5⟩

/-- Long-time divergence ($t \to +\infty$) of the $n = 3$ optimal Mann VIM approximant at
$a = 2$. -/
theorem tendsto_pointwiseError_vimMann_opt3_atTop (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 2 (vimMannSeq 2 vimMannOptParam 3) x t)
      atTop atTop := by
  simpa only [show vimMannSeq 2 vimMannOptParam 3 =
      fun y s ↦ Real.exp (-y) * (vimMannPoly 2 vimMannOptParam 3).eval s from
      funext fun y ↦ funext fun s ↦ vimMannSeq_eq_poly _ _ _ y s] using
    tendsto_pointwiseError_vim_poly_atTop (a := 2) (by norm_num) vimMannPoly_opt3_natDegree_pos x

/-- Long-time divergence ($t \to +\infty$) of the $n = 3$ optimal Ishikawa VIM approximant at
$a = 2$. -/
theorem tendsto_pointwiseError_vimIshikawa_opt3_atTop (x : ℝ) :
    Tendsto (fun t : ℝ ↦
        pointwiseError 2 (vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3) x t)
      atTop atTop := by
  simpa only [show vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3 =
      fun y s ↦ Real.exp (-y) *
        (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).eval s from
      funext fun y ↦ funext fun s ↦ vimIshikawaSeq_eq_poly _ _ _ _ y s] using
    tendsto_pointwiseError_vim_poly_atTop (a := 2) (by norm_num)
      vimIshikawaPoly_opt3_natDegree_pos x

/-- Long-time divergence ($t \to +\infty$) of the $n = 3$ Hybrid Picard--Krasnoselskii VIM
approximant at $a = 2$ for every $\lambda \in \mathbb{R}$. -/
theorem tendsto_pointwiseError_vimHybrid_opt3_atTop (lam x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 2 (vimHybridSeq 2 lam 3) x t) atTop atTop := by
  have hdeg : 0 < (vimHybridPoly 2 lam 3).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hc : (vimHybridPoly 2 lam 3).coeff 1 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [(vimHybridPoly_three_coeff lam).2.1] at hc
    norm_num at hc
  simpa only [show vimHybridSeq 2 lam 3 =
      fun y s ↦ Real.exp (-y) * (vimHybridPoly 2 lam 3).eval s from
      funext fun y ↦ funext fun s ↦ vimHybridSeq_eq_poly _ _ _ y s] using
    tendsto_pointwiseError_vim_poly_atTop (a := 2) (by norm_num) hdeg x

end Papers.arxiv_2207_08632
