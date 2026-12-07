module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi, "On the degree of
   approximation of continuous functions by a linear transformation of their Fourier series",
   arXiv:2202.00148, https://arxiv.org/abs/2202.00148, DOI: https://doi.org/10.46298/cm.9273.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi,
"On the degree of approximation of continuous functions by a linear transformation of their Fourier
series", arXiv:2202.00148 (v2), https://arxiv.org/abs/2202.00148 (Communications in Mathematics 30
(2022), no. 1, 37-53, DOI: 10.46298/cm.9273). Original paper copyright (c) 2022 Xhevat Z. Krasniqi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2202_00148.MainResults

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nörlund and Riesz Mean Corollaries and Periodic Lipschitz Rates

This module formalizes Section 4 (Corollaries 4.1–4.3 and Remarks 4.3, 4.5) of Xhevat Z. Krasniqi,
*On the degree of approximation of continuous functions by a linear transformation of their Fourier
series* (`arXiv:2202.00148v2`), specializing Theorems 13 and 10 to Nörlund means `N_n(f)`, Riesz
means `R_n(f)`, and periodic Lipschitz-Hölder classes `Lip(α)` (`0 < α ≤ 1`).

## Main declarations

* `Papers.arxiv_2202_00148.norm_norlundMean_sub_le_on_one`,
  `Papers.arxiv_2202_00148.norm_norlundMean_sub_le`,
  `Papers.arxiv_2202_00148.norm_norlundMean_sub_le_of_isRowRBVMatrix`: **Corollary 4.1** and its
  `β = 0` specialization — `‖N_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))` for weighted
  rest-bounded-variation Nörlund matrices.
* `Papers.arxiv_2202_00148.norm_rieszMean_sub_le_on_one`,
  `Papers.arxiv_2202_00148.norm_rieszMean_sub_le`,
  `Papers.arxiv_2202_00148.norm_rieszMean_sub_le_of_isRowHBVMatrix`: **Corollary 4.2** and its
  `β = 0` specialization — `‖R_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))` for weighted
  head-bounded-variation Riesz matrices.
* `Papers.arxiv_2202_00148.isMediateUpperBound_lipschitzMediateFun`,
  `Papers.arxiv_2202_00148.isMediateIntegralBoundOn_one_lipschitzMediateFun`: verification of the
  mediate-function hypotheses for `H(u) = u^{α - 1}` (`0 < α < 1`) and `H(u) = log(π / u)`
  (`α = 1`) when `f ∈ Lip(α)`.
* `Papers.arxiv_2202_00148.norm_rieszMean_sub_le_of_isPeriodicLipschitz`,
  `Papers.arxiv_2202_00148.norm_rieszMean_sub_le_of_isPeriodicLipschitz_lt_one`,
  `Papers.arxiv_2202_00148.norm_rieszMean_sub_le_of_isPeriodicLipschitz_one`,
  `Papers.arxiv_2202_00148.norm_rieszMean_sub_le_of_isPeriodicLipschitz_of_isRowHBVMatrix`:
  **Corollary 4.3** and its `β = 0` specialization — `‖R_n(f) - f‖ = O((p_n / P_n)^α)` for
  `0 < α < 1` and `‖R_n(f) - f‖ = O((p_n / P_n) log(π P_n / p_n))` for `α = 1`.

## Source correspondence

* `648-Krasniqi-1.tex` (Section 4, lines 455–535):
  * Corollary 4.1 (, lines 457–478) and Remark 4.3 (`β = 0`, lines 502–504) —
    `norm_norlundMean_sub_le_on_one`, `norm_norlundMean_sub_le`,
    `norm_norlundMean_sub_le_of_isRowRBVMatrix`.
  * Corollary 4.2 (, lines 480–500) and Remark 4.3 (`β = 0`, lines 502–504) —
    `norm_rieszMean_sub_le_on_one`, `norm_rieszMean_sub_le`,
    `norm_rieszMean_sub_le_of_isRowHBVMatrix`.
  * Mediate function for `Lip(α)` (lines 506–516) —
    `isMediateUpperBound_lipschitzMediateFun`, `isMediateIntegralBoundOn_one_lipschitzMediateFun`.
  * Corollary 4.3 (, lines 518–530) and Remark 4.5 (`β = 0`, lines 532–534) —
    `norm_rieszMean_sub_le_of_isPeriodicLipschitz`,
    `norm_rieszMean_sub_le_of_isPeriodicLipschitz_lt_one`,
    `norm_rieszMean_sub_le_of_isPeriodicLipschitz_one`,
    `norm_rieszMean_sub_le_of_isPeriodicLipschitz_of_isRowHBVMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_00148

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. Corollary 4.1: Nörlund Means `N_n(f)` -/

/-- **Corollary 4.1** (, local `(0, 1]` mediate version):
for `β ≥ 0` and nonnegative weights `p` with `P_n = ∑_{k=0}^n p_k ≠ 0` whose Nörlund matrix
satisfies `IsWeightedRowRBV β (norlundMatrix p)`,
`‖N_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))`. -/
theorem norm_norlundMean_sub_le_on_one {β : ℝ} (hβ : 0 ≤ β) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hrbv : IsWeightedRowRBV β (norlundMatrix p)) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBoundOn f H 1) (hint : IsMediateIntegralBoundOn H 1) :
    ∃ C > 0, ∀ n : ℕ,
      ‖norlundMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * H (p n / weightPartialSum p n)) := by
  simpa only [norlundMean_def, norlundMatrix_zero_right] using
    norm_matrixTransform_sub_le_of_isWeightedRowRBV_on_one hβ
      (isLowerTriangular_norlundMatrix p) (isNonnegMatrix_norlundMatrix hp)
      (isNormalizedMatrix_norlundMatrix hP) hrbv hup hint

/-- **Corollary 4.1** (, global `(0, π]` mediate version):
for `β ≥ 0` and nonnegative weights `p` with `P_n ≠ 0` whose Nörlund matrix satisfies
`IsWeightedRowRBV β (norlundMatrix p)`, `‖N_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))`. -/
theorem norm_norlundMean_sub_le {β : ℝ} (hβ : 0 ≤ β) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hrbv : IsWeightedRowRBV β (norlundMatrix p)) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ,
      ‖norlundMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * H (p n / weightPartialSum p n)) := by
  simpa only [norlundMean_def, norlundMatrix_zero_right] using
    norm_matrixTransform_sub_le_of_isWeightedRowRBV hβ
      (isLowerTriangular_norlundMatrix p) (isNonnegMatrix_norlundMatrix hp)
      (isNormalizedMatrix_norlundMatrix hP) hrbv hup hint

/-- **Remark 4.3 (Nörlund `β = 0` specialization)**:
when the Nörlund matrix of nonnegative weights `p` (`P_n ≠ 0`) satisfies Leindler's
`IsRowRBVMatrix` condition, `‖N_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))`. -/
theorem norm_norlundMean_sub_le_of_isRowRBVMatrix {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hrbv : IsRowRBVMatrix (norlundMatrix p)) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ,
      ‖norlundMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * H (p n / weightPartialSum p n)) :=
  norm_norlundMean_sub_le le_rfl hp hP
    ((isWeightedRowRBV_zero_iff (norlundMatrix p)).mpr hrbv) hup hint

/-! ### 2. Corollary 4.2: Riesz Means `R_n(f)` -/

/-- **Corollary 4.2** (, local `(0, 1]` mediate version):
for `β ≥ 0` and nonnegative weights `p` with `P_n = ∑_{k=0}^n p_k ≠ 0` whose Riesz matrix
satisfies `IsWeightedRowHBV β (rieszMatrix p)`,
`‖R_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))`. -/
theorem norm_rieszMean_sub_le_on_one {β : ℝ} (hβ : 0 ≤ β) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsWeightedRowHBV β (rieszMatrix p)) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBoundOn f H 1) (hint : IsMediateIntegralBoundOn H 1) :
    ∃ C > 0, ∀ n : ℕ,
      ‖rieszMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * H (p n / weightPartialSum p n)) := by
  simpa only [rieszMean_def, rieszMatrix_diag] using
    norm_matrixTransform_sub_le_of_isWeightedRowHBV_on_one hβ
      (isNonnegMatrix_rieszMatrix hp) (isNormalizedMatrix_rieszMatrix hP) hhbv hup hint

/-- **Corollary 4.2** (, global `(0, π]` mediate version):
for `β ≥ 0` and nonnegative weights `p` with `P_n ≠ 0` whose Riesz matrix satisfies
`IsWeightedRowHBV β (rieszMatrix p)`, `‖R_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))`. -/
theorem norm_rieszMean_sub_le {β : ℝ} (hβ : 0 ≤ β) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsWeightedRowHBV β (rieszMatrix p)) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ,
      ‖rieszMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * H (p n / weightPartialSum p n)) := by
  simpa only [rieszMean_def, rieszMatrix_diag] using
    norm_matrixTransform_sub_le_of_isWeightedRowHBV hβ
      (isNonnegMatrix_rieszMatrix hp) (isNormalizedMatrix_rieszMatrix hP) hhbv hup hint

/-- **Remark 4.3 (Riesz `β = 0` specialization)**:
when the Riesz matrix of nonnegative weights `p` (`P_n ≠ 0`) satisfies Leindler's
`IsRowHBVMatrix` condition, `‖R_n(f) - f‖ = O((p_n / P_n) H(p_n / P_n))`. -/
theorem norm_rieszMean_sub_le_of_isRowHBVMatrix {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsRowHBVMatrix (rieszMatrix p)) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ,
      ‖rieszMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * H (p n / weightPartialSum p n)) :=
  norm_rieszMean_sub_le le_rfl hp hP
    ((isWeightedRowHBV_zero_iff (rieszMatrix p)).mpr hhbv) hup hint

/-! ### 3. Corollary 4.3: Riesz Means on Periodic Lipschitz Classes `Lip(α)` -/

/-- If `f ∈ Lip(α)` with `0 < α ≤ 1`, then `lipschitzMediateFun α` satisfies the global mediate
tail-integral upper bound `∫_u^π t^{-2} ω(t, f) dt ≤ C₃ H(u)` on `(0, π]`. -/
theorem isMediateUpperBound_lipschitzMediateFun {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : C(Circle2Pi, ℝ)} (hf : IsPeriodicLipschitz α f) :
    IsMediateUpperBound f (lipschitzMediateFun α) := by
  obtain ⟨C, hC, hmod⟩ := (isPeriodicLipschitz_def α f).mp hf
  rw [isMediateUpperBound_def, isMediateUpperBoundOn_def]
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
  · refine ⟨C, hC, fun u hu ↦ ?_⟩
    rw [lipschitzMediateFun_one]
    have hle : ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2 ≤
        ∫ t in u..Real.pi, C * t⁻¹ := by
      refine intervalIntegral.integral_mono_on hu.2
        (intervalIntegrable_modulusOfContinuity_div_sq f hu.1 Real.pi_pos)
        (((continuousOn_id.inv₀ fun t ht ↦ by
          rw [Set.uIcc_of_le hu.2] at ht
          exact (lt_of_lt_of_le hu.1 ht.1).ne').intervalIntegrable).const_mul C)
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hu.1 ht.1
      have hω : modulusOfContinuity f t ≤ C * t := by
        simpa only [Real.rpow_one] using hmod t ht_pos.le
      calc
        modulusOfContinuity f t / t ^ 2 ≤ (C * t) / t ^ 2 :=
          div_le_div_of_nonneg_right hω (sq_nonneg t)
        _ = C * t⁻¹ := by field_simp [ht_pos.ne']
    calc
      ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2
          ≤ ∫ t in u..Real.pi, C * t⁻¹ := hle
      _ = C * ∫ t in u..Real.pi, t⁻¹ := intervalIntegral.integral_const_mul C _
      _ = C * Real.log (Real.pi / u) := by rw [integral_inv_of_pos hu.1 Real.pi_pos]
  · have hα_ne : α ≠ 1 := hα_lt.ne
    have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
    refine ⟨C / (1 - α), by positivity, fun u hu ↦ ?_⟩
    rw [lipschitzMediateFun_of_ne_one hα_ne]
    have h0_not_mem : (0 : ℝ) ∉ Set.uIcc u Real.pi := by
      rw [Set.uIcc_of_le hu.2]
      exact fun h0 ↦ not_lt_of_ge h0.1 hu.1
    have hr_ne : α - 2 ≠ -1 := by linarith
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 2)) MeasureTheory.volume u Real.pi :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr h0_not_mem)
    have hle : ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2 ≤
        ∫ t in u..Real.pi, C * t ^ (α - 2) := by
      refine intervalIntegral.integral_mono_on hu.2
        (intervalIntegrable_modulusOfContinuity_div_sq f hu.1 Real.pi_pos)
        (hint_rpow.const_mul C) fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hu.1 ht.1
      calc
        modulusOfContinuity f t / t ^ 2 ≤ (C * t ^ α) / t ^ 2 :=
          div_le_div_of_nonneg_right (hmod t ht_pos.le) (sq_nonneg t)
        _ = C * (t ^ α / t ^ (2 : ℝ)) := by norm_num; ring
        _ = C * t ^ (α - 2) := by rw [← Real.rpow_sub ht_pos]
    have hcalc : ∫ t in u..Real.pi, t ^ (α - 2) =
        (u ^ (α - 1) - Real.pi ^ (α - 1)) / (1 - α) := by
      rw [integral_rpow (Or.inr ⟨hr_ne, h0_not_mem⟩)]
      have hexp : α - 2 + 1 = α - 1 := by ring
      rw [hexp]
      have hdenom : α - 1 = -(1 - α) := by ring
      rw [hdenom, div_neg]
      ring
    have hpi_nn : 0 ≤ Real.pi ^ (α - 1) := Real.rpow_nonneg Real.pi_pos.le _
    calc
      ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2
          ≤ ∫ t in u..Real.pi, C * t ^ (α - 2) := hle
      _ = C * ∫ t in u..Real.pi, t ^ (α - 2) := intervalIntegral.integral_const_mul C _
      _ = C * ((u ^ (α - 1) - Real.pi ^ (α - 1)) / (1 - α)) := by rw [hcalc]
      _ ≤ C * (u ^ (α - 1) / (1 - α)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) h1α.le) hC.le
      _ = (C / (1 - α)) * u ^ (α - 1) := by ring

/-- For `0 < α ≤ 1`, `lipschitzMediateFun α` satisfies the local mediate prefix-integral condition
`IsMediateIntegralBoundOn (lipschitzMediateFun α) 1` on `(0, 1]`. -/
theorem isMediateIntegralBoundOn_one_lipschitzMediateFun {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsMediateIntegralBoundOn (lipschitzMediateFun α) 1 := by
  rw [isMediateIntegralBoundOn_def]
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
  · have hfun : lipschitzMediateFun 1 = fun u ↦ Real.log (Real.pi / u) :=
      funext lipschitzMediateFun_one
    rw [hfun]
    have hnonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ Real.log (Real.pi / u) := fun u hu ↦
      Real.log_nonneg ((one_le_div hu.1).mpr (hu.2.trans (by linarith [Real.pi_gt_three])))
    have hint : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.pi / u)) MeasureTheory.volume 0 t := by
      intro t ht
      have hdiff : IntervalIntegrable (fun u : ℝ ↦ Real.log Real.pi - Real.log u)
          MeasureTheory.volume 0 t :=
        intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le] at hdiff ⊢
      refine hdiff.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      exact (Real.log_div Real.pi_ne_zero hu.1.ne').symm
    refine ⟨hnonneg, hint, 2, zero_lt_two, fun t ht ↦ ?_⟩
    have hcongr : ∫ u in (0 : ℝ)..t, Real.log (Real.pi / u) =
        ∫ u in (0 : ℝ)..t, (Real.log Real.pi - Real.log u) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [MeasureTheory.ae_iff]
      have hsub : {u : ℝ | ¬(u ∈ Set.uIoc 0 t →
          Real.log (Real.pi / u) = Real.log Real.pi - Real.log u)} ⊆ {(0 : ℝ)} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, Set.uIoc_of_le ht.1.le, Set.mem_Ioc,
          Set.mem_singleton_iff] at hu ⊢
        by_contra hu0
        exact hu fun _ ↦ Real.log_div Real.pi_ne_zero hu0
      exact measure_mono_null hsub (measure_singleton 0)
    have hval : ∫ u in (0 : ℝ)..t, Real.log (Real.pi / u) = t * Real.log (Real.pi / t) + t := by
      rw [hcongr,
        intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, smul_eq_mul, integral_log,
        Real.log_div Real.pi_ne_zero ht.1.ne']
      simp only [sub_zero, zero_mul, add_zero]
      ring
    have hexp_le : Real.exp 1 ≤ Real.pi / t := by
      have hpi_le : Real.pi ≤ Real.pi / t :=
        (le_div_iff₀ ht.1).mpr (mul_le_of_le_one_right Real.pi_pos.le ht.2)
      linarith [Real.exp_one_lt_three, Real.pi_gt_three]
    have hlog_ge_one : 1 ≤ Real.log (Real.pi / t) :=
      (Real.le_log_iff_exp_le (div_pos Real.pi_pos ht.1)).mpr hexp_le
    nlinarith [ht.1]
  · have hα_ne : α ≠ 1 := hα_lt.ne
    have hfun : lipschitzMediateFun α = fun u ↦ u ^ (α - 1) :=
      funext (lipschitzMediateFun_of_ne_one hα_ne)
    rw [hfun]
    refine ⟨fun u hu ↦ Real.rpow_nonneg hu.1.le _,
      fun _ _ ↦ intervalIntegral.intervalIntegrable_rpow' (by linarith),
      α⁻¹, inv_pos.mpr hα₀, fun t ht ↦ ?_⟩
    have hexp : α - 1 + 1 = α := by ring
    have hval : ∫ u in (0 : ℝ)..t, u ^ (α - 1) = α⁻¹ * (t * t ^ (α - 1)) := by
      rw [integral_rpow (Or.inl (by linarith)), hexp, Real.zero_rpow hα₀.ne', sub_zero]
      have hprod : t * t ^ (α - 1) = t ^ α := by
        calc
          t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (α - 1)) := by rw [← Real.rpow_add ht.1]
          _ = t ^ α := by ring_nf
      rw [hprod, inv_mul_eq_div, div_eq_mul_inv, mul_comm]
    exact hval.le

private lemma rieszRatio_pos_of_isWeightedRowHBV {β : ℝ} {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsWeightedRowHBV β (rieszMatrix p)) (n : ℕ) :
    0 < p n / weightPartialSum p n := by
  have hnorm_row := (isNormalizedMatrix_def (rieszMatrix p)).mp (isNormalizedMatrix_rieszMatrix hP)
  obtain ⟨K, -, hhbv_bound⟩ := (isWeightedRowHBV_def β (rieszMatrix p)).mp hhbv
  by_contra hle
  push Not at hle
  have hdiag0 : rieszMatrix p n n = 0 := by
    rw [rieszMatrix_diag]
    exact le_antisymm hle (div_nonneg (hp n) (weightPartialSum_nonneg hp n))
  have hsum0 : ∑ k ∈ Finset.range n, weightedTerm β (rieszMatrix p) n k = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun k _ ↦ weightedTerm_nonneg β _ n k)
    have hb := hhbv_bound n n le_rfl
    rwa [hdiag0, mul_zero] at hb
  have hwt0 : ∀ k < n, weightedTerm β (rieszMatrix p) n k = 0 := fun k hk ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ weightedTerm_nonneg β _ n j)).mp hsum0
      k (Finset.mem_range.mpr hk)
  have hrow0 : ∀ d ≤ n, rieszMatrix p n (n - d) = 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using hdiag0
    | succ d ih =>
      intro hd
      have hlt : n - (d + 1) < n := by omega
      have hsucc : n - (d + 1) + 1 = n - d := by omega
      have hw := hwt0 (n - (d + 1)) hlt
      rw [weightedTerm_def, hsucc] at hw
      have hpos1 : (0 : ℝ) < (((n - (d + 1) : ℕ) : ℝ) + 1) ^ β :=
        Real.rpow_pos_of_pos (by positivity) β
      have habs0 : |rieszMatrix p n (n - (d + 1)) / (((n - (d + 1) : ℕ) : ℝ) + 1) ^ β -
          rieszMatrix p n (n - d) / (((n - (d + 1) : ℕ) : ℝ) + 2) ^ β| = 0 :=
        (mul_eq_zero.mp hw).resolve_left hpos1.ne'
      rw [ih (Nat.le_of_succ_le hd), zero_div, sub_zero, abs_eq_zero, div_eq_zero_iff] at habs0
      exact habs0.resolve_right hpos1.ne'
  have hall0 : ∑ k ∈ Finset.range (n + 1), rieszMatrix p n k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
    rw [← hsub]
    exact hrow0 (n - k) (Nat.sub_le n k)
  linarith [hnorm_row n]

/-- **Corollary 4.3** (, unified `0 < α ≤ 1` form):
for `β ≥ 0`, `0 < α ≤ 1`, `f ∈ Lip(α)`, and nonnegative weights `p` (`P_n ≠ 0`) whose Riesz matrix
satisfies `IsWeightedRowHBV β (rieszMatrix p)`, `‖R_n(f) - f‖ = O((p_n / P_n)^α)` when `0 < α < 1`
and `‖R_n(f) - f‖ = O((p_n / P_n) log(π P_n / p_n))` when `α = 1`. -/
theorem norm_rieszMean_sub_le_of_isPeriodicLipschitz {β α : ℝ} (hβ : 0 ≤ β)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsWeightedRowHBV β (rieszMatrix p))
    {f : C(Circle2Pi, ℝ)} (hf : IsPeriodicLipschitz α f) :
    ∃ C > 0, ∀ n : ℕ,
      ‖rieszMean p n f - f‖ ≤
        C * (if α < 1 then (p n / weightPartialSum p n) ^ α
             else (p n / weightPartialSum p n) *
               Real.log (Real.pi * weightPartialSum p n / p n)) := by
  have hup : IsMediateUpperBoundOn f (lipschitzMediateFun α) 1 :=
    IsMediateUpperBoundOn.mono
      ((isMediateUpperBound_def _ _).mp (isMediateUpperBound_lipschitzMediateFun hα₀ hα₁ hf))
      (by linarith [Real.pi_gt_three])
  obtain ⟨C, hC, hbound⟩ := norm_rieszMean_sub_le_on_one hβ hp hP hhbv hup
    (isMediateIntegralBoundOn_one_lipschitzMediateFun hα₀ hα₁)
  refine ⟨C, hC, fun n ↦ (hbound n).trans_eq ?_⟩
  congr 1
  set q : ℝ := p n / weightPartialSum p n
  have hq_pos : 0 < q := rieszRatio_pos_of_isWeightedRowHBV hp hP hhbv n
  split_ifs with hα
  · rw [lipschitzMediateFun_of_ne_one hα.ne]
    calc
      q * q ^ (α - 1) = q ^ (1 : ℝ) * q ^ (α - 1) := by rw [Real.rpow_one]
      _ = q ^ (1 + (α - 1)) := by rw [← Real.rpow_add hq_pos]
      _ = q ^ α := by ring_nf
  · have hα_eq : α = 1 := le_antisymm hα₁ (not_lt.mp hα)
    rw [hα_eq, lipschitzMediateFun_one]
    dsimp only [q]
    rw [div_div_eq_mul_div]

/-- **Corollary 4.3 (`0 < α < 1` case, )**:
for `β ≥ 0`, `0 < α < 1`, `f ∈ Lip(α)`, and nonnegative weights `p` (`P_n ≠ 0`) with
`IsWeightedRowHBV β (rieszMatrix p)`, `‖R_n(f) - f‖ = O((p_n / P_n)^α)`. -/
theorem norm_rieszMean_sub_le_of_isPeriodicLipschitz_lt_one {β α : ℝ} (hβ : 0 ≤ β)
    (hα₀ : 0 < α) (hα₁ : α < 1) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsWeightedRowHBV β (rieszMatrix p))
    {f : C(Circle2Pi, ℝ)} (hf : IsPeriodicLipschitz α f) :
    ∃ C > 0, ∀ n : ℕ, ‖rieszMean p n f - f‖ ≤ C * (p n / weightPartialSum p n) ^ α := by
  simpa only [hα₁, ↓reduceIte] using
    norm_rieszMean_sub_le_of_isPeriodicLipschitz hβ hα₀ hα₁.le hp hP hhbv hf

/-- **Corollary 4.3 (`α = 1` case, )**:
for `β ≥ 0`, `f ∈ Lip(1)`, and nonnegative weights `p` (`P_n ≠ 0`) with
`IsWeightedRowHBV β (rieszMatrix p)`, `‖R_n(f) - f‖ = O((p_n / P_n) log(π P_n / p_n))`. -/
theorem norm_rieszMean_sub_le_of_isPeriodicLipschitz_one {β : ℝ} (hβ : 0 ≤ β) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsWeightedRowHBV β (rieszMatrix p))
    {f : C(Circle2Pi, ℝ)} (hf : IsPeriodicLipschitz 1 f) :
    ∃ C > 0, ∀ n : ℕ,
      ‖rieszMean p n f - f‖ ≤
        C * ((p n / weightPartialSum p n) * Real.log (Real.pi * weightPartialSum p n / p n)) := by
  simpa only [lt_irrefl (1 : ℝ), ↓reduceIte] using
    norm_rieszMean_sub_le_of_isPeriodicLipschitz hβ zero_lt_one le_rfl hp hP hhbv hf

/-- **Remark 4.5 (Chandra's `β = 0` specialization of Corollary 4.3)**:
for `0 < α ≤ 1`, `f ∈ Lip(α)`, and nonnegative weights `p` (`P_n ≠ 0`) whose Riesz matrix
satisfies `IsRowHBVMatrix (rieszMatrix p)`, `‖R_n(f) - f‖ = O((p_n / P_n)^α)` when `0 < α < 1`
and `‖R_n(f) - f‖ = O((p_n / P_n) log(π P_n / p_n))` when `α = 1`. -/
theorem norm_rieszMean_sub_le_of_isPeriodicLipschitz_of_isRowHBVMatrix {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 ≤ p k) (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0)
    (hhbv : IsRowHBVMatrix (rieszMatrix p))
    {f : C(Circle2Pi, ℝ)} (hf : IsPeriodicLipschitz α f) :
    ∃ C > 0, ∀ n : ℕ,
      ‖rieszMean p n f - f‖ ≤
        C * (if α < 1 then (p n / weightPartialSum p n) ^ α
             else (p n / weightPartialSum p n) *
               Real.log (Real.pi * weightPartialSum p n / p n)) :=
  norm_rieszMean_sub_le_of_isPeriodicLipschitz le_rfl hα₀ hα₁ hp hP
    ((isWeightedRowHBV_zero_iff (rieszMatrix p)).mpr hhbv) hf

end Papers.arxiv_2202_00148
