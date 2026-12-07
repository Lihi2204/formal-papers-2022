module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05455.DeltaAnalysis.LambertAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# $\Delta$-Domain Singular Expansion of the Deepest-Node Generating Function

This module bounds the Lambert difference `lambert_sum_diff_isBigO`, establishes the
prefactor-logarithm cancellation `prefactor_div_log_sq_cancellation`, and proves the
$\Delta$-domain singular expansion `DComplex_delta_expansion` of `DComplex` at `z = 1 / 5`
(`arXiv:2202.05455v2`, Section 4).

## Main declarations

* `Papers.arxiv_2202_05455.v_sq_div_q_cube_sub_one`,
  `Papers.arxiv_2202_05455.lambert_sum_diff_isBigO`,
  `Papers.arxiv_2202_05455.prefactor_div_log_sq_cancellation`.
* `Papers.arxiv_2202_05455.DComplex_delta_expansion`.

## Source correspondence

Section 4 (`\section{Asymptotics}`) of Helmut Prodinger, "Deepest nodes in marked ordered trees",
`arXiv:2202.05455v2`.

## Formalization Notes

See `Papers.arxiv_2202_05455.DeltaAnalysis.Section4Limit` and `README.md#formalization-notes`
for the nonzero constant term `a₀_deepest = π^2 / 6 - 209 / 180` arising from the $s = 2$ pole of
the Mellin transform; the singular `(1 - 5z)^(1/2)` coefficient `-√5 / 3` is unaffected.
-/

public section

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory Metric Real
open scoped Topology Asymptotics

namespace Papers.arxiv_2202_05455

/-- Exact rational identity for `v^2 / q^3 - 1` in terms of `u = 1 - v`. -/
theorem v_sq_div_q_cube_sub_one {v : ℂ} (hv0 : v ≠ 0) (hv2 : v + 2 ≠ 0) (h2v1 : 2 * v + 1 ≠ 0) :
    let q := v * (v + 2) / (2 * v + 1)
    let u := 1 - v
    v ^ 2 / q ^ 3 - 1 = u ^ 3 * (2 - u) / ((1 - u) * (3 - u) ^ 3) := by
  intro q u
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 (div_ne_zero (mul_ne_zero hv0 hv2) h2v1)
  have hden : (1 - u) * (3 - u) ^ 3 ≠ 0 := by
    rw [show 1 - u = v by dsimp only [u]; ring, show 3 - u = v + 2 by dsimp only [u]; ring]
    exact mul_ne_zero hv0 (pow_ne_zero 3 hv2)
  have hq3 : q ^ 3 * (2 * v + 1) ^ 3 = v ^ 3 * (v + 2) ^ 3 := by
    rw [← mul_pow]
    dsimp only [q]
    rw [div_mul_cancel₀ _ h2v1, mul_pow]
  rw [div_sub_one hq3_ne, div_eq_div_iff hq3_ne hden]
  apply mul_right_cancel₀ (pow_ne_zero 3 h2v1)
  calc (v ^ 2 - q ^ 3) * ((1 - u) * (3 - u) ^ 3) * (2 * v + 1) ^ 3
      = v ^ 2 * ((1 - u) * (3 - u) ^ 3) * (2 * v + 1) ^ 3 -
          (q ^ 3 * (2 * v + 1) ^ 3) * ((1 - u) * (3 - u) ^ 3) := by ring
    _ = v ^ 2 * ((1 - u) * (3 - u) ^ 3) * (2 * v + 1) ^ 3 -
          (v ^ 3 * (v + 2) ^ 3) * ((1 - u) * (3 - u) ^ 3) := by rw [hq3]
    _ = u ^ 3 * (2 - u) * (v ^ 3 * (v + 2) ^ 3) := by dsimp only [u]; ring
    _ = u ^ 3 * (2 - u) * (q ^ 3 * (2 * v + 1) ^ 3) := by rw [hq3]
    _ = u ^ 3 * (2 - u) * q ^ 3 * (2 * v + 1) ^ 3 := by ring

private lemma one_sub_pow_norm_ge {q : ℂ} (hq : ‖q‖ ≤ 1) (m : ℕ) :
    (1 - ‖q‖) * m * ‖q‖ ^ (m - 1) ≤ ‖1 - q ^ m‖ := by
  have h1 : (1 - ‖q‖) * m * ‖q‖ ^ (m - 1) ≤ 1 - ‖q‖ ^ m := by
    have hgeom : (1 - ‖q‖) * ∑ j ∈ Finset.range m, ‖q‖ ^ j = 1 - ‖q‖ ^ m := by
      have h := geom_sum_mul ‖q‖ m
      linear_combination -h
    have hsum : (m : ℝ) * ‖q‖ ^ (m - 1) ≤ ∑ j ∈ Finset.range m, ‖q‖ ^ j := by
      calc (m : ℝ) * ‖q‖ ^ (m - 1)
          = ∑ _j ∈ Finset.range m, ‖q‖ ^ (m - 1) := by simp
        _ ≤ ∑ j ∈ Finset.range m, ‖q‖ ^ j := Finset.sum_le_sum fun j hj ↦
            pow_le_pow_of_le_one (norm_nonneg _) hq (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    calc (1 - ‖q‖) * m * ‖q‖ ^ (m - 1)
        = (1 - ‖q‖) * ((m : ℝ) * ‖q‖ ^ (m - 1)) := by ring
      _ ≤ (1 - ‖q‖) * ∑ j ∈ Finset.range m, ‖q‖ ^ j :=
          mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq)
      _ = 1 - ‖q‖ ^ m := hgeom
  have h2 : 1 - ‖q‖ ^ m ≤ ‖1 - q ^ m‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (q ^ m)
    rwa [norm_one, norm_pow] at h
  exact h1.trans h2

private lemma pow_sub_one_norm_le (α : ℂ) (m : ℕ) :
    ‖α ^ m - 1‖ ≤ ‖α - 1‖ * m * (1 + ‖α - 1‖) ^ (m - 1) := by
  have hgeom : α ^ m - 1 = (α - 1) * ∑ j ∈ Finset.range m, α ^ j := by
    rw [mul_comm, geom_sum_mul]
  have hα : ‖α‖ ≤ 1 + ‖α - 1‖ := by
    have h := norm_add_le (1 : ℂ) (α - 1)
    rwa [norm_one, add_sub_cancel] at h
  have hsum : ‖∑ j ∈ Finset.range m, α ^ j‖ ≤ (m : ℝ) * (1 + ‖α - 1‖) ^ (m - 1) := by
    calc ‖∑ j ∈ Finset.range m, α ^ j‖
        ≤ ∑ j ∈ Finset.range m, ‖α ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, (1 + ‖α - 1‖) ^ j :=
          Finset.sum_le_sum fun j _ ↦ (norm_pow α j).symm ▸
            pow_le_pow_left₀ (norm_nonneg _) hα j
      _ ≤ ∑ _j ∈ Finset.range m, (1 + ‖α - 1‖) ^ (m - 1) :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_right₀ (by linarith [norm_nonneg (α - 1)])
            (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
      _ = (m : ℝ) * (1 + ‖α - 1‖) ^ (m - 1) := by simp
  rw [hgeom, norm_mul]
  calc ‖α - 1‖ * ‖∑ j ∈ Finset.range m, α ^ j‖
      ≤ ‖α - 1‖ * ((m : ℝ) * (1 + ‖α - 1‖) ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖α - 1‖ * m * (1 + ‖α - 1‖) ^ (m - 1) := by ring

/-- Geometric-derivative series `∑_{k ≥ 0} (k + 1) r^(k + 1) = r / (1 - r)^2`. -/
theorem hasSum_succ_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 : ℝ) * r ^ (k + 1)) (r / (1 - r) ^ 2) := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one (r := r)
    (by rwa [Real.norm_of_nonneg hr0])
  convert (hasSum_nat_add_iff' 1).mpr hs using 1
  · ext k
    push_cast
    ring
  · simp

/-- Bounded difference between the `v^(2(k+1)) q^(k+1)` and `q^(4(k+1))` Lambert series
on `Δ_opt` near `z = 1 / 5`. -/
theorem lambert_sum_diff_isBigO :
    (fun z : ℂ ↦
      (∑' k : ℕ, (k + 1 : ℂ) * vComplex z ^ (2 * (k + 1)) * qComplex z ^ (k + 1) /
        (1 - qComplex z ^ (k + 1))) -
      (∑' k : ℕ, (k + 1 : ℂ) * qComplex z ^ (4 * (k + 1)) /
        (1 - qComplex z ^ (k + 1)))) =O[𝓝[Δ_opt] (1 / 5 : ℂ)] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, c_re, hc_re, hlocal⟩ := local_delta_norm_bounds R_delta_mem_Ioo
  have hopen : IsOpen Δ_opt :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  have hq_cont : ContinuousAt qComplex (1 / 5 : ℂ) := by
    have h2v : (2 * vComplex (1 / 5 : ℂ) + 1 : ℂ) ≠ 0 := by rw [vComplex_one_fifth]; norm_num
    exact (continuousAt_vComplex_one_fifth.mul
      (continuousAt_vComplex_one_fifth.add continuousAt_const)).div
      ((continuousAt_const.mul continuousAt_vComplex_one_fifth).add continuousAt_const) h2v
  have hq_val : qComplex (1 / 5 : ℂ) = 1 := by
    rw [qComplex_def, vComplex_one_fifth]
    norm_num
  obtain ⟨δv, hδv, hv_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_vComplex_one_fifth (1 / 2) (by norm_num)
  obtain ⟨δq, hδq, hq_ball⟩ :=
    Metric.continuousAt_iff.mp hq_cont (1 / 2) (by norm_num)
  obtain ⟨δhv, hδhv, hhv_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hvFactor 1 zero_lt_one
  obtain ⟨δhq, hδhq, hhq_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hqFactor 1 zero_lt_one
  let Cu : ℝ := Real.sqrt 5 + 1
  have hCu : 0 < Cu := by positivity
  let Cq : ℝ := 2 * Real.sqrt 5 / 3 + 1
  have hCq : 0 < Cq := by positivity
  let C₃ : ℝ := 16 * Cu ^ 3
  let c₁ : ℝ := c_re / 2
  have hc₁ : 0 < c₁ := by positivity
  let s_max : ℝ := min 1 (min (c_re / Cq ^ 2) (Real.sqrt (c₁ / (2 * C₃))))
  have hs_max : 0 < s_max := by positivity
  let δs : ℝ := s_max ^ 2 / 5
  have hδs : 0 < δs := by positivity
  let δ : ℝ := min δ₀ (min δv (min δq (min δhv (min δhq δs))))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδv (lt_min hδq (lt_min hδhv (lt_min hδhq hδs))))
  let C_bd : ℝ := 4 * C₃ / c₁ ^ 3
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_bd, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (1 / 5 : ℂ) hδ] with z hz_ball hz_delta
  rw [norm_one, mul_one]
  have hz_d0 : dist z (1 / 5 : ℂ) < δ₀ := (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
  have hz_dv : dist z (1 / 5 : ℂ) < δv :=
    (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_dq : dist z (1 / 5 : ℂ) < δq :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_dhv : dist z (1 / 5 : ℂ) < δhv :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
  have hz_dhq : dist z (1 / 5 : ℂ) < δhq :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hz_ds : dist z (1 / 5 : ℂ) < δs :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
  have hloc := hlocal z ⟨hz_delta, hz_d0⟩
  set v : ℂ := vComplex z
  set q : ℂ := qComplex z
  set u : ℂ := 1 - v
  set s : ℝ := ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)
  have h15_ne : 1 - 5 * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_five_mul_mem_slitPlane hz_delta)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (norm_pos_iff.mpr h15_ne) _
  have hs_lt : s < s_max := by
    have h5z : ‖1 - 5 * z‖ = 5 * dist z (1 / 5 : ℂ) := by
      rw [dist_eq_norm, show (1 - 5 * z : ℂ) = (-5 : ℂ) * (z - 1 / 5) by ring, norm_mul]
      simp
    have h5δ : 5 * δs = s_max ^ 2 := by dsimp only [δs]; ring
    have hlt_sq : ‖1 - 5 * z‖ < s_max ^ 2 := by linarith
    have hsqrt : s = Real.sqrt ‖1 - 5 * z‖ := (Real.sqrt_eq_rpow _).symm
    rw [hsqrt]
    exact (Real.sqrt_lt' hs_max).mpr hlt_sq
  have hs_le1 : s ≤ 1 := hs_lt.le.trans (min_le_left _ _)
  have hv_norm_ge : 1 / 2 ≤ ‖v‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) v
    have h2 := hv_ball hz_dv
    rw [norm_one] at h1
    rw [vComplex_one_fifth, dist_eq_norm, norm_sub_rev] at h2
    change 1 - ‖v‖ ≤ ‖1 - v‖ at h1
    change ‖1 - v‖ < 1 / 2 at h2
    linarith
  have hv_ne : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv2_ne : v + 2 ≠ 0 := vComplex_add_two_ne_zero R_delta_mem_Ioo hz_delta
  have h2v1_ne : 2 * v + 1 ≠ 0 := two_mul_vComplex_add_one_ne_zero R_delta_mem_Ioo hz_delta
  have hq_norm_ge : 1 / 2 ≤ ‖q‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) q
    have h2 := hq_ball hz_dq
    rw [norm_one] at h1
    rw [hq_val, dist_eq_norm, norm_sub_rev] at h2
    change 1 - ‖q‖ ≤ ‖1 - q‖ at h1
    change ‖1 - q‖ < 1 / 2 at h2
    linarith
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hq_lt1 : ‖q‖ < 1 := hloc.2.2.1
  have hu_le : ‖u‖ ≤ Cu * s := by
    have h1 := norm_sub_norm_le (hvFactor z) (Real.sqrt 5 : ℂ)
    have h2 := hhv_ball hz_dhv
    rw [hvFactor_one_fifth, dist_eq_norm] at h2
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)] at h1
    have hhv_le : ‖hvFactor z‖ ≤ Cu := by linarith
    dsimp only [u, v, s]
    rw [one_sub_vComplex_eq, norm_mul, norm_cpow_half]
    exact mul_le_mul_of_nonneg_right hhv_le hs_pos.le
  have h1mq_le : ‖1 - q‖ ≤ Cq * s := by
    have h1 := norm_sub_norm_le (hqFactor z) (2 * Real.sqrt 5 / 3 : ℂ)
    have h2 := hhq_ball hz_dhq
    rw [hqFactor_one_fifth, dist_eq_norm] at h2
    have hcq_n : ‖(2 * Real.sqrt 5 / 3 : ℂ)‖ = 2 * Real.sqrt 5 / 3 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 5)]
    rw [hcq_n] at h1
    have hhq_le : ‖hqFactor z‖ ≤ Cq := by
      dsimp only [Cq]
      linarith
    dsimp only [q, s]
    rw [one_sub_qComplex_eq h2v1_ne, norm_mul, norm_cpow_half]
    exact mul_le_mul_of_nonneg_right hhq_le hs_pos.le
  have h1mr_ge : c₁ * s ≤ 1 - ‖q‖ := by
    have hsq_eq : ‖q‖ ^ 2 = 1 - 2 * (1 - q).re + ‖1 - q‖ ^ 2 := by
      have hq1 : q = 1 - (1 - q) := by ring
      conv_lhs => rw [hq1]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      ring
    have h1mq_sq : ‖1 - q‖ ^ 2 ≤ Cq ^ 2 * s ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) h1mq_le 2
      rwa [mul_pow] at hp
    have hs_cq : Cq ^ 2 * s ≤ c_re := by
      have hle := hs_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hCq_ne : Cq ≠ 0 := hCq.ne'
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg Cq)).trans_eq (by
        field_simp [hCq_ne])
    have h1mq_cs : ‖1 - q‖ ^ 2 ≤ c_re * s := by
      calc ‖1 - q‖ ^ 2 ≤ Cq ^ 2 * s ^ 2 := h1mq_sq
        _ = (Cq ^ 2 * s) * s := by ring
        _ ≤ c_re * s := mul_le_mul_of_nonneg_right hs_cq hs_pos.le
    have hsq_le : ‖q‖ ^ 2 ≤ 1 - c_re * s := by linarith [hloc.1]
    have hfac : (1 - ‖q‖) * (1 + ‖q‖) = 1 - ‖q‖ ^ 2 := by ring
    have h1pq : 1 + ‖q‖ ≤ 2 := by linarith
    have h1 : 1 - ‖q‖ ^ 2 ≤ 2 * (1 - ‖q‖) := by
      calc 1 - ‖q‖ ^ 2 = (1 - ‖q‖) * (1 + ‖q‖) := hfac.symm
        _ ≤ (1 - ‖q‖) * 2 := mul_le_mul_of_nonneg_left h1pq (sub_nonneg.mpr hq_lt1.le)
        _ = 2 * (1 - ‖q‖) := by ring
    have hc1s : c_re * s = 2 * (c₁ * s) := by
      dsimp only [c₁]
      ring
    linarith
  set η : ℂ := v ^ 2 / q ^ 3 - 1
  have hη_le : ‖η‖ ≤ C₃ * s ^ 3 := by
    have hid := v_sq_div_q_cube_sub_one hv_ne hv2_ne h2v1_ne
    change η = u ^ 3 * (2 - u) / ((1 - u) * (3 - u) ^ 3) at hid
    have hu_lt1 : ‖u‖ < 1 := by
      have h2 := hv_ball hz_dv
      rw [vComplex_one_fifth, dist_eq_norm, norm_sub_rev] at h2
      change ‖u‖ < 1 / 2 at h2
      linarith
    have h2mu : ‖2 - u‖ ≤ 3 := by
      refine (norm_sub_le (2 : ℂ) u).trans ?_
      rw [Complex.norm_ofNat]
      linarith
    have h1mu : 1 / 2 ≤ ‖1 - u‖ := by
      have heq : 1 - u = v := by dsimp only [u]; ring
      rwa [heq]
    have h3mu : 2 ≤ ‖3 - u‖ := by
      have h1 := norm_sub_norm_le (3 : ℂ) u
      rw [Complex.norm_ofNat] at h1
      linarith
    rw [hid, norm_div, norm_mul, norm_pow, norm_mul, norm_pow]
    have hu3 : ‖u‖ ^ 3 ≤ (Cu * s) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hu_le 3
    have hnum : ‖u‖ ^ 3 * ‖2 - u‖ ≤ (Cu * s) ^ 3 * 3 :=
      mul_le_mul hu3 h2mu (norm_nonneg _) (by positivity)
    have hden : (4 : ℝ) ≤ ‖1 - u‖ * ‖3 - u‖ ^ 3 := by
      have h3pow : (8 : ℝ) ≤ ‖3 - u‖ ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ ‖3 - u‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h3mu 3
      calc (4 : ℝ) = (1 / 2 : ℝ) * 8 := by norm_num
        _ ≤ ‖1 - u‖ * ‖3 - u‖ ^ 3 := mul_le_mul h1mu h3pow (by norm_num) (by positivity)
    calc ‖u‖ ^ 3 * ‖2 - u‖ / (‖1 - u‖ * ‖3 - u‖ ^ 3)
        ≤ ((Cu * s) ^ 3 * 3) / 4 := div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = (3 / 4 : ℝ) * (Cu ^ 3 * s ^ 3) := by ring
      _ ≤ 16 * (Cu ^ 3 * s ^ 3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 16 * Cu ^ 3 * s ^ 3 := by ring
  have hη_le_half : ‖η‖ ≤ (c₁ / 2) * s := by
    have hle := hs_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : s ^ 2 ≤ c₁ / (2 * C₃) := by
      calc s ^ 2 ≤ (Real.sqrt (c₁ / (2 * C₃))) ^ 2 :=
            pow_le_pow_left₀ hs_pos.le hle 2
        _ = c₁ / (2 * C₃) := Real.sq_sqrt (by positivity)
    calc ‖η‖ ≤ C₃ * s ^ 3 := hη_le
      _ = (C₃ * s ^ 2) * s := by ring
      _ ≤ (C₃ * (c₁ / (2 * C₃))) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hs_pos.le
      _ = (c₁ / 2) * s := by
          have hC₃ : C₃ ≠ 0 := by positivity
          field_simp [hC₃]
  let ρ : ℝ := ‖q‖ ^ 3 * (1 + ‖η‖)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_ub : ρ ≤ 1 - (c₁ / 2) * s := by
    have hq3 : ‖q‖ ^ 3 ≤ 1 - c₁ * s := by
      have h1 : ‖q‖ ^ 3 ≤ ‖q‖ := pow_le_of_le_one hq_pos.le hq_lt1.le (by norm_num)
      linarith
    calc ρ = ‖q‖ ^ 3 * (1 + ‖η‖) := rfl
      _ ≤ (1 - c₁ * s) * (1 + (c₁ / 2) * s) :=
          mul_le_mul hq3 (by linarith) (by positivity) (by linarith)
      _ = 1 - (c₁ / 2) * s - (c₁ ^ 2 / 2) * s ^ 2 := by ring
      _ ≤ 1 - (c₁ / 2) * s := by linarith [sq_nonneg (c₁ * s)]
  have h1mρ_ge : (c₁ / 2) * s ≤ 1 - ρ := by linarith
  have hcs_pos : 0 < (c₁ / 2) * s := by positivity
  have hρ_lt1 : ρ < 1 := by linarith
  let f₁ : ℕ → ℂ := fun k ↦
    (k + 1 : ℂ) * v ^ (2 * (k + 1)) * q ^ (k + 1) / (1 - q ^ (k + 1))
  let f₂ : ℕ → ℂ := fun k ↦
    (k + 1 : ℂ) * q ^ (4 * (k + 1)) / (1 - q ^ (k + 1))
  have hf_diff : ∀ k : ℕ, f₁ k - f₂ k =
      (k + 1 : ℂ) * q ^ (4 * (k + 1)) * ((v ^ 2 / q ^ 3) ^ (k + 1) - 1) /
        (1 - q ^ (k + 1)) := by
    intro k
    dsimp only [f₁, f₂]
    have hqpow : q ^ (4 * (k + 1)) * ((v ^ 2 / q ^ 3) ^ (k + 1) - 1) =
        v ^ (2 * (k + 1)) * q ^ (k + 1) - q ^ (4 * (k + 1)) := by
      rw [div_pow, ← pow_mul, ← pow_mul]
      field_simp [hq_ne]
      ring
    rw [← sub_div, mul_assoc (k + 1 : ℂ), mul_assoc (k + 1 : ℂ), ← mul_sub, ← hqpow]
  have hterm_bd : ∀ k : ℕ, ‖f₁ k - f₂ k‖ ≤
      (‖η‖ / (1 - ‖q‖)) * ((k + 1 : ℝ) * ρ ^ (k + 1)) := by
    intro k
    rw [hf_diff k, norm_div, norm_mul, norm_mul]
    have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      have hk_eq : ((k + 1 : ℝ) : ℂ) = (k + 1 : ℂ) := by push_cast; ring
      rw [← hk_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum_le : ‖(k + 1 : ℂ)‖ * ‖q ^ (4 * (k + 1))‖ * ‖(v ^ 2 / q ^ 3) ^ (k + 1) - 1‖ ≤
        (k + 1 : ℝ) * ‖q‖ ^ (4 * (k + 1)) *
          (‖η‖ * (k + 1 : ℝ) * (1 + ‖η‖) ^ k) := by
      rw [hk_norm, norm_pow]
      have hp : ‖(v ^ 2 / q ^ 3) ^ (k + 1) - 1‖ ≤
          ‖η‖ * ((k + 1 : ℕ) : ℝ) * (1 + ‖η‖) ^ k :=
        pow_sub_one_norm_le (v ^ 2 / q ^ 3) (k + 1)
      push_cast at hp
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    have hden_ge : (1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k ≤ ‖1 - q ^ (k + 1)‖ := by
      simpa using one_sub_pow_norm_ge hq_lt1.le (k + 1)
    have hden_pos : 0 < (1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k := by
      refine mul_pos (mul_pos (by linarith) (by positivity)) (pow_pos hq_pos k)
    calc ‖(k + 1 : ℂ)‖ * ‖q ^ (4 * (k + 1))‖ * ‖(v ^ 2 / q ^ 3) ^ (k + 1) - 1‖ /
          ‖1 - q ^ (k + 1)‖
        ≤ ((k + 1 : ℝ) * ‖q‖ ^ (4 * (k + 1)) * (‖η‖ * (k + 1 : ℝ) * (1 + ‖η‖) ^ k)) /
            ((1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = (‖η‖ / (1 - ‖q‖)) * ((k + 1 : ℝ) * (‖q‖ ^ (3 * (k + 1)) * ‖q‖ * (1 + ‖η‖) ^ k)) := by
          have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
          have hqk0 : ‖q‖ ^ k ≠ 0 := pow_ne_zero k hq_pos.ne'
          field_simp [hk0, hqk0]
          ring
      _ ≤ (‖η‖ / (1 - ‖q‖)) * ((k + 1 : ℝ) * ρ ^ (k + 1)) := by
          have hq_le1 : ‖q‖ ^ (3 * (k + 1)) * ‖q‖ * (1 + ‖η‖) ^ k ≤
              ‖q‖ ^ (3 * (k + 1)) * 1 * (1 + ‖η‖) ^ (k + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hq_lt1.le (by positivity))
              (pow_le_pow_right₀ (by linarith [norm_nonneg η]) (Nat.le_succ k))
              (by positivity) (by positivity)
          have hρ_pow : ‖q‖ ^ (3 * (k + 1)) * 1 * (1 + ‖η‖) ^ (k + 1) = ρ ^ (k + 1) := by
            dsimp only [ρ]
            rw [mul_one, mul_pow, ← pow_mul]
          rw [hρ_pow] at hq_le1
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le1 (by positivity))
            (div_nonneg (norm_nonneg _) (by linarith))
  have hmaj_hasSum : HasSum
      (fun k : ℕ ↦ (‖η‖ / (1 - ‖q‖)) * ((k + 1 : ℝ) * ρ ^ (k + 1)))
      ((‖η‖ / (1 - ‖q‖)) * (ρ / (1 - ρ) ^ 2)) :=
    (hasSum_succ_mul_geometric hρ_nn hρ_lt1).mul_left (‖η‖ / (1 - ‖q‖))
  have hdiff_sum : Summable (fun k : ℕ ↦ f₁ k - f₂ k) :=
    hmaj_hasSum.summable.of_norm_bounded hterm_bd
  have hf₂_sum : Summable f₂ := by
    have hbd2 : ∀ k : ℕ, ‖f₂ k‖ ≤ (1 / (1 - ‖q‖)) * ((k + 1 : ℝ) * ‖q‖ ^ (3 * (k + 1) + 1)) := by
      intro k
      dsimp only [f₂]
      rw [norm_div, norm_mul, norm_pow]
      have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
        have hk_eq : ((k + 1 : ℝ) : ℂ) = (k + 1 : ℂ) := by push_cast; ring
        rw [← hk_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hk_norm]
      have hden_ge : (1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k ≤ ‖1 - q ^ (k + 1)‖ := by
        simpa using one_sub_pow_norm_ge hq_lt1.le (k + 1)
      have hden_pos : 0 < (1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k :=
        mul_pos (mul_pos (by linarith) (by positivity)) (pow_pos hq_pos k)
      calc (k + 1 : ℝ) * ‖q‖ ^ (4 * (k + 1)) / ‖1 - q ^ (k + 1)‖
          ≤ ((k + 1 : ℝ) * ‖q‖ ^ (4 * (k + 1))) / ((1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
        _ = ‖q‖ ^ (3 * (k + 1) + 1) / (1 - ‖q‖) := by
            have hq_exp : ‖q‖ ^ (4 * (k + 1)) = ‖q‖ ^ k * ‖q‖ ^ (3 * (k + 1) + 1) := by
              rw [← pow_add]
              congr 1
              ring
            have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
            have hqk0 : ‖q‖ ^ k ≠ 0 := pow_ne_zero k hq_pos.ne'
            have h1 : (k + 1 : ℝ) * ‖q‖ ^ (4 * (k + 1)) =
                ((k + 1 : ℝ) * ‖q‖ ^ k) * ‖q‖ ^ (3 * (k + 1) + 1) := by rw [hq_exp, mul_assoc]
            have h2 : (1 - ‖q‖) * (k + 1 : ℝ) * ‖q‖ ^ k =
                ((k + 1 : ℝ) * ‖q‖ ^ k) * (1 - ‖q‖) := by ring
            rw [h1, h2, mul_div_mul_left _ _ (mul_ne_zero hk0 hqk0)]
        _ ≤ (1 / (1 - ‖q‖)) * ((k + 1 : ℝ) * ‖q‖ ^ (3 * (k + 1) + 1)) := by
            have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right
              (le_mul_of_one_le_left (by positivity) hk1) (by linarith)
    have hq3_lt1 : ‖q‖ ^ 3 < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by norm_num)
    have hs := (hasSum_succ_mul_geometric (pow_nonneg hq_pos.le 3) hq3_lt1).summable
    have hs1 := hs.mul_left (‖q‖ / (1 - ‖q‖))
    refine hs1.of_norm_bounded fun k ↦ (hbd2 k).trans_eq ?_
    rw [← pow_mul]
    ring
  have hf₁_sum : Summable f₁ := by
    have heq : f₁ = fun k ↦ (f₁ k - f₂ k) + f₂ k := by ext k; ring
    rw [heq]
    exact hdiff_sum.add hf₂_sum
  change ‖(∑' k : ℕ, f₁ k) - (∑' k : ℕ, f₂ k)‖ ≤ C_bd
  rw [← hf₁_sum.tsum_sub hf₂_sum]
  have hnorm_le : ‖∑' k : ℕ, (f₁ k - f₂ k)‖ ≤ (‖η‖ / (1 - ‖q‖)) * (ρ / (1 - ρ) ^ 2) := by
    calc ‖∑' k : ℕ, (f₁ k - f₂ k)‖
        ≤ ∑' k : ℕ, ‖f₁ k - f₂ k‖ := norm_tsum_le_tsum_norm hdiff_sum.norm
      _ ≤ ∑' k : ℕ, (‖η‖ / (1 - ‖q‖)) * ((k + 1 : ℝ) * ρ ^ (k + 1)) :=
          hdiff_sum.norm.tsum_le_tsum hterm_bd hmaj_hasSum.summable
      _ = (‖η‖ / (1 - ‖q‖)) * (ρ / (1 - ρ) ^ 2) := hmaj_hasSum.tsum_eq
  calc ‖∑' k : ℕ, (f₁ k - f₂ k)‖
      ≤ (‖η‖ / (1 - ‖q‖)) * (ρ / (1 - ρ) ^ 2) := hnorm_le
    _ ≤ ((C₃ * s ^ 3) / (c₁ * s)) * (1 / ((c₁ / 2) * s) ^ 2) := by
        refine mul_le_mul (div_le_div₀ (by positivity) hη_le (by positivity) h1mr_ge)
          (div_le_div₀ (by positivity) hρ_lt1.le (by positivity)
            (pow_le_pow_left₀ (by positivity) h1mρ_ge 2))
          (by positivity) (by positivity)
    _ = C_bd := by
        have hs0 : s ≠ 0 := hs_pos.ne'
        have hc0 : c₁ ≠ 0 := hc₁.ne'
        dsimp only [C_bd]
        field_simp [hs0, hc0]
        ring

private lemma prefactor_sub_quad_eq {v : ℂ} (hv0 : v ≠ 0) (hv2 : v + 2 ≠ 0) (h2v1 : 2 * v + 1 ≠ 0) :
    let u := 1 - v
    (1 - v ^ 2) ^ 2 / ((v + 2) * v * (2 * v + 1)) - (4 / 9 : ℂ) * u ^ 2 * (1 + u) =
      u ^ 4 * (37 - 36 * u + 8 * u ^ 2) / (9 * (3 - u) * (1 - u) * (3 - 2 * u)) := by
  intro u
  have hden1 : (v + 2) * v * (2 * v + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hv2 hv0) h2v1
  have h1 : 1 - u = v := by dsimp only [u]; ring
  have h2 : 3 - u = v + 2 := by dsimp only [u]; ring
  have h3 : 3 - 2 * u = 2 * v + 1 := by dsimp only [u]; ring
  have hden2 : 9 * (3 - u) * (1 - u) * (3 - 2 * u) ≠ 0 := by
    rw [h1, h2, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv2) hv0) h2v1
  rw [eq_div_iff hden2, sub_mul]
  have hfac : 9 * (3 - u) * (1 - u) * (3 - 2 * u) = ((v + 2) * v * (2 * v + 1)) * 9 := by
    rw [h1, h2, h3]
    ring
  rw [hfac, ← mul_assoc, div_mul_cancel₀ _ hden1]
  dsimp only [u]
  ring

private lemma one_sub_qComplex_sub_quad_eq {v : ℂ} (h2v1 : 2 * v + 1 ≠ 0) :
    let q := v * (v + 2) / (2 * v + 1)
    let u := 1 - v
    (1 - q) - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2) =
      2 * u ^ 3 / (9 * (3 - 2 * u)) := by
  intro q u
  have h3 : 3 - 2 * u = 2 * v + 1 := by dsimp only [u]; ring
  have hden : 9 * (3 - 2 * u) ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (by norm_num) h2v1
  rw [eq_div_iff hden, sub_mul, one_sub_mul]
  have hfac : 9 * (3 - 2 * u) = (2 * v + 1) * 9 := by
    rw [h3]
    ring
  dsimp only [q]
  rw [hfac, ← mul_assoc, div_mul_cancel₀ _ h2v1]
  dsimp only [u]
  ring

private lemma neg_log_one_sub_taylor_bound {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - ξ) - (ξ + ξ ^ 2 / 2)‖ ≤ 2 * ‖ξ‖ ^ 3 := by
  have hlt1 : ‖ξ‖ < 1 := hξ.trans_lt (by norm_num)
  have hsum := Complex.hasSum_taylorSeries_neg_log' hlt1
  let f : ℕ → ℂ := fun n ↦ ξ ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  have hs0 : Summable f := by
    dsimp only [f]
    push_cast
    exact hsum.summable
  have hs1 : Summable (fun n : ℕ ↦ f (n + 1)) := (summable_nat_add_iff 1).mpr hs0
  have hs2 : Summable (fun n : ℕ ↦ f (n + 2)) := (summable_nat_add_iff 1).mpr hs1
  have hsum' : ∑' n : ℕ, f n = -Complex.log (1 - ξ) := by
    dsimp only [f]
    push_cast
    exact hsum.tsum_eq
  have hsplit : -Complex.log (1 - ξ) = f 0 + f 1 + ∑' n : ℕ, f (n + 2) := by
    rw [← hsum', hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    ring
  have hf01 : f 0 + f 1 = ξ + ξ ^ 2 / 2 := by
    dsimp only [f]
    norm_num
  have hrem : -Complex.log (1 - ξ) - (ξ + ξ ^ 2 / 2) = ∑' n : ℕ, f (n + 2) := by
    rw [hsplit, hf01]
    ring
  have hmaj : HasSum (fun n : ℕ ↦ ‖ξ‖ ^ 3 * (1 / 2 : ℝ) ^ n) (2 * ‖ξ‖ ^ 3) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (‖ξ‖ ^ 3)
    convert h using 1
    ring
  have hterm : ∀ n : ℕ, ‖f (n + 2)‖ ≤ ‖ξ‖ ^ 3 * (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp only [f]
    have hn_ge : (1 : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (n + 2)
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hpow : ‖ξ‖ ^ (n + 2 + 1) = ‖ξ‖ ^ 3 * ‖ξ‖ ^ n := by ring
    calc ‖ξ‖ ^ (n + 2 + 1) / ((n + 2 + 1 : ℕ) : ℝ)
        ≤ ‖ξ‖ ^ (n + 2 + 1) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hn_ge
      _ = ‖ξ‖ ^ 3 * ‖ξ‖ ^ n := by rw [div_one, hpow]
      _ ≤ ‖ξ‖ ^ 3 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ n) (by positivity)
  rw [hrem]
  calc ‖∑' n : ℕ, f (n + 2)‖
      ≤ ∑' n : ℕ, ‖f (n + 2)‖ := norm_tsum_le_tsum_norm hs2.norm
    _ ≤ ∑' n : ℕ, ‖ξ‖ ^ 3 * (1 / 2 : ℝ) ^ n :=
        hs2.norm.tsum_le_tsum hterm hmaj.summable
    _ = 2 * ‖ξ‖ ^ 3 := hmaj.tsum_eq

private lemma prefactor_log_bounds_on_deltaOpt :
    ∃ δ > 0, ∃ C_w C_P C_r : ℝ, 0 < C_w ∧ 0 ≤ C_P ∧ 0 ≤ C_r ∧
      ∀ z ∈ Δ_opt ∩ Metric.ball (1 / 5 : ℂ) δ,
        let u := 1 - vComplex z
        let w := -Complex.log (qComplex z)
        let P := (1 - vComplex z ^ 2) ^ 2 /
          ((vComplex z + 2) * vComplex z * (2 * vComplex z + 1))
        vComplex z ≠ 0 ∧
        w ≠ 0 ∧
        (1 / 4 : ℝ) * ‖w‖ ≤ w.re ∧
        C_w * ‖u‖ ≤ ‖w‖ ∧
        ‖w - (2 / 3 : ℂ) * u‖ ≤ C_r * ‖u‖ ^ 2 ∧
        ‖P - w ^ 2‖ ≤ C_P * ‖u‖ ^ 4 ∧
        ‖P‖ ≤ C_P * ‖u‖ ^ 2 ∧
        0 < ‖u‖ := by
  obtain ⟨δ₀, hδ₀, c_re, hc_re, hlocal⟩ := local_delta_norm_bounds R_delta_mem_Ioo
  have hq_cont : ContinuousAt qComplex (1 / 5 : ℂ) := by
    have h2v : (2 * vComplex (1 / 5 : ℂ) + 1 : ℂ) ≠ 0 := by rw [vComplex_one_fifth]; norm_num
    exact (continuousAt_vComplex_one_fifth.mul
      (continuousAt_vComplex_one_fifth.add continuousAt_const)).div
      ((continuousAt_const.mul continuousAt_vComplex_one_fifth).add continuousAt_const) h2v
  have hq_val : qComplex (1 / 5 : ℂ) = 1 := by
    rw [qComplex_def, vComplex_one_fifth]
    norm_num
  obtain ⟨δv, hδv, hv_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_vComplex_one_fifth (1 / 2) (by norm_num)
  obtain ⟨δq, hδq, hq_ball⟩ :=
    Metric.continuousAt_iff.mp hq_cont (1 / 2) (by norm_num)
  obtain ⟨δhv, hδhv, hhv_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hvFactor 1 zero_lt_one
  obtain ⟨δhq, hδhq, hhq_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hqFactor 1 zero_lt_one
  obtain ⟨Cu, hCu_def⟩ : ∃ x : ℝ, x = Real.sqrt 5 + 1 := ⟨_, rfl⟩
  have hCu_pos : 0 < Cu := by rw [hCu_def]; positivity
  obtain ⟨Cq, hCq_def⟩ : ∃ x : ℝ, x = 2 * Real.sqrt 5 / 3 + 1 := ⟨_, rfl⟩
  have hCq : 0 < Cq := by rw [hCq_def]; positivity
  have h_s5 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨δhv_lb, hδhv_lb, hhv_lb_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hvFactor ((Real.sqrt 5 - 1) / 2) (by positivity)
  obtain ⟨c_u_lb, hc_u_lb_def⟩ : ∃ x : ℝ, x = (Real.sqrt 5 - 1) / 2 := ⟨_, rfl⟩
  have hc_u_lb : 0 < c_u_lb := by rw [hc_u_lb_def]; positivity
  obtain ⟨C_log3, hC_log3_def⟩ :
      ∃ x : ℝ, x = 1 / 9 + 2 * Cq ^ 3 / c_u_lb ^ 3 + (1 / 9 : ℝ) * (Cq / c_u_lb + 2 / 3) :=
    ⟨_, rfl⟩
  have hC_log3 : 0 < C_log3 := by rw [hC_log3_def]; positivity
  obtain ⟨C_r, hC_r_def⟩ : ∃ x : ℝ, x = 1 / 3 + C_log3 := ⟨_, rfl⟩
  have hC_r : 0 < C_r := by rw [hC_r_def]; positivity
  obtain ⟨C_wsq4, hC_wsq4_def⟩ : ∃ x : ℝ, x = C_log3 * (5 / 3 + C_r) + 1 / 9 := ⟨_, rfl⟩
  obtain ⟨C_P, hC_P_def⟩ : ∃ x : ℝ, x = 9 + C_wsq4 + (2 / 3 + C_r) ^ 2 := ⟨_, rfl⟩
  have hC_P : 0 < C_P := by rw [hC_P_def, hC_wsq4_def]; positivity
  obtain ⟨δhv16, hδhv16, hhv16_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hvFactor (1 / 6) (by norm_num)
  let u_max : ℝ := min (1 / 2) (1 / (6 * C_r))
  have hu_max : 0 < u_max := by positivity
  let s_max : ℝ := min (u_max / Cu) (1 / (6 * C_r * Cu ^ 2))
  have hs_max : 0 < s_max := by positivity
  let δs : ℝ := s_max ^ 2 / 5
  have hδs : 0 < δs := by positivity
  let δ : ℝ := min δ₀ (min δv (min δq (min δhv (min δhq (min δhv_lb (min δhv16 δs))))))
  have hδ : 0 < δ :=
    lt_min hδ₀ (lt_min hδv (lt_min hδq (lt_min hδhv
      (lt_min hδhq (lt_min hδhv_lb (lt_min hδhv16 hδs))))))
  refine ⟨δ, hδ, 1 / 2, C_P, C_r, by norm_num, hC_P.le, hC_r.le, fun z hz ↦ ?_⟩
  have hz_delta : z ∈ Δ_opt := hz.1
  have hz_ball : z ∈ Metric.ball (1 / 5 : ℂ) δ := hz.2
  have hz_d0 : dist z (1 / 5 : ℂ) < δ₀ := (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
  have hz_dv : dist z (1 / 5 : ℂ) < δv :=
    (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_dq : dist z (1 / 5 : ℂ) < δq :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_dhv : dist z (1 / 5 : ℂ) < δhv :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
  have hz_dhq : dist z (1 / 5 : ℂ) < δhq :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hz_dhvlb : dist z (1 / 5 : ℂ) < δhv_lb :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hz_dhv16 : dist z (1 / 5 : ℂ) < δhv16 :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))))))
  have hz_ds : dist z (1 / 5 : ℂ) < δs :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))))))
  have hloc := hlocal z ⟨hz_delta, hz_d0⟩
  set v : ℂ := vComplex z
  set q : ℂ := qComplex z
  set u : ℂ := 1 - v
  set ξ : ℂ := 1 - q
  set w : ℂ := -Complex.log q
  set P : ℂ := (1 - v ^ 2) ^ 2 / ((v + 2) * v * (2 * v + 1))
  set s : ℝ := ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)
  have h15_ne : 1 - 5 * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_five_mul_mem_slitPlane hz_delta)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (norm_pos_iff.mpr h15_ne) _
  have hs_lt : s < s_max := by
    have h5z : ‖1 - 5 * z‖ = 5 * dist z (1 / 5 : ℂ) := by
      rw [dist_eq_norm, show (1 - 5 * z : ℂ) = (-5 : ℂ) * (z - 1 / 5) by ring, norm_mul]
      simp
    have h5δ : 5 * δs = s_max ^ 2 := by dsimp only [δs]; ring
    have hlt_sq : ‖1 - 5 * z‖ < s_max ^ 2 := by linarith
    have hsqrt : s = Real.sqrt ‖1 - 5 * z‖ := (Real.sqrt_eq_rpow _).symm
    rw [hsqrt]
    exact (Real.sqrt_lt' hs_max).mpr hlt_sq
  have hv_norm_ge : 1 / 2 ≤ ‖v‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) v
    have h2 := hv_ball hz_dv
    rw [norm_one] at h1
    rw [vComplex_one_fifth, dist_eq_norm, norm_sub_rev] at h2
    change 1 - ‖v‖ ≤ ‖1 - v‖ at h1
    change ‖1 - v‖ < 1 / 2 at h2
    linarith
  have hv_ne : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv2_ne : v + 2 ≠ 0 := vComplex_add_two_ne_zero R_delta_mem_Ioo hz_delta
  have h2v1_ne : 2 * v + 1 ≠ 0 := two_mul_vComplex_add_one_ne_zero R_delta_mem_Ioo hz_delta
  have hu_le : ‖u‖ ≤ Cu * s := by
    have h2 := hhv_ball hz_dhv
    rw [hvFactor_one_fifth, dist_eq_norm] at h2
    have h1 := norm_sub_norm_le (hvFactor z) (Real.sqrt 5 : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)] at h1
    dsimp only [u, v, s]
    rw [one_sub_vComplex_eq, norm_mul, norm_cpow_half, hCu_def]
    exact mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
  have hu_ge : c_u_lb * s ≤ ‖u‖ := by
    have h2 := hhv_lb_ball hz_dhvlb
    rw [hvFactor_one_fifth, dist_eq_norm, norm_sub_rev] at h2
    have h1 := norm_sub_norm_le (Real.sqrt 5 : ℂ) (hvFactor z)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)] at h1
    dsimp only [u, v, s]
    rw [one_sub_vComplex_eq, norm_mul, norm_cpow_half, hc_u_lb_def]
    exact mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (mul_pos hc_u_lb hs_pos) hu_ge
  have hu_lt_max : ‖u‖ < u_max := by
    have hs_u : s < u_max / Cu := hs_lt.trans_le (min_le_left _ _)
    calc ‖u‖ ≤ Cu * s := hu_le
      _ < Cu * (u_max / Cu) := mul_lt_mul_of_pos_left hs_u hCu_pos
      _ = u_max := by field_simp [hCu_pos.ne']
  have hu_le_half : ‖u‖ ≤ 1 / 2 := hu_lt_max.le.trans (min_le_left _ _)
  have hu_le1 : ‖u‖ ≤ 1 := hu_le_half.trans (by norm_num)
  have hξ_le : ‖ξ‖ ≤ Cq * s := by
    have h2 := hhq_ball hz_dhq
    rw [hqFactor_one_fifth, dist_eq_norm] at h2
    have h1 := norm_sub_norm_le (hqFactor z) (2 * Real.sqrt 5 / 3 : ℂ)
    have hcq_n : ‖(2 * Real.sqrt 5 / 3 : ℂ)‖ = 2 * Real.sqrt 5 / 3 := by
      rw [show (2 * Real.sqrt 5 / 3 : ℂ) = ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcq_n] at h1
    dsimp only [ξ, q, s]
    rw [one_sub_qComplex_eq h2v1_ne, norm_mul, norm_cpow_half, hCq_def]
    exact mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
  have hξ_le_half : ‖ξ‖ ≤ 1 / 2 := by
    have h2 := hq_ball hz_dq
    rw [hq_val, dist_eq_norm, norm_sub_rev] at h2
    exact h2.le
  have hs_le_u : s ≤ ‖u‖ / c_u_lb := (le_div_iff₀ hc_u_lb).mpr (by linarith)
  have hξ_le_u : ‖ξ‖ ≤ (Cq / c_u_lb) * ‖u‖ := by
    calc ‖ξ‖ ≤ Cq * s := hξ_le
      _ ≤ Cq * (‖u‖ / c_u_lb) := mul_le_mul_of_nonneg_left hs_le_u hCq.le
      _ = (Cq / c_u_lb) * ‖u‖ := by ring
  have h3m2u : 2 ≤ ‖3 - 2 * u‖ := by
    have h1 := norm_sub_norm_le (3 : ℂ) (2 * u)
    rw [Complex.norm_ofNat, norm_mul, Complex.norm_ofNat] at h1
    linarith
  have h3mu : 2 ≤ ‖3 - u‖ := by
    have h1 := norm_sub_norm_le (3 : ℂ) u
    rw [Complex.norm_ofNat] at h1
    linarith
  have h1mu : 1 / 2 ≤ ‖1 - u‖ := by
    have heq : 1 - u = v := by dsimp only [u]; ring
    rwa [heq]
  have hξ_sub_quad : ‖ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2)‖ ≤ (1 / 9 : ℝ) * ‖u‖ ^ 3 := by
    have hid := one_sub_qComplex_sub_quad_eq h2v1_ne
    change ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2) = 2 * u ^ 3 / (9 * (3 - 2 * u)) at hid
    rw [hid, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, Complex.norm_ofNat]
    have hden : 18 ≤ 9 * ‖3 - 2 * u‖ := by linarith
    calc 2 * ‖u‖ ^ 3 / (9 * ‖3 - 2 * u‖)
        ≤ (2 * ‖u‖ ^ 3) / 18 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (1 / 9 : ℝ) * ‖u‖ ^ 3 := by ring
  have hξ_sub_lin : ‖ξ - (2 / 3 : ℂ) * u‖ ≤ (2 / 9 : ℝ) * ‖u‖ ^ 2 := by
    have htri : ‖ξ - (2 / 3 : ℂ) * u‖ ≤
        ‖ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2)‖ + ‖(1 / 9 : ℂ) * u ^ 2‖ := by
      have heq : ξ - (2 / 3 : ℂ) * u =
          (ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2)) + (1 / 9 : ℂ) * u ^ 2 := by ring
      rw [heq]
      exact norm_add_le _ _
    have h9 : ‖(1 / 9 : ℂ) * u ^ 2‖ = (1 / 9 : ℝ) * ‖u‖ ^ 2 := by
      rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
    have hu3 : ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 := by
      calc ‖u‖ ^ 3 = ‖u‖ ^ 2 * ‖u‖ := by ring
        _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu_le1 (sq_nonneg _)
        _ = ‖u‖ ^ 2 := mul_one _
    linarith
  have hw_taylor : ‖w - (ξ + ξ ^ 2 / 2)‖ ≤ 2 * ‖ξ‖ ^ 3 := by
    have hq1 : q = 1 - ξ := by dsimp only [ξ]; ring
    dsimp only [w]
    rw [hq1]
    exact neg_log_one_sub_taylor_bound hξ_le_half
  have hw_sub_quad : ‖w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2)‖ ≤ C_log3 * ‖u‖ ^ 3 := by
    have hid : w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2) =
        (w - (ξ + ξ ^ 2 / 2)) + (ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2)) +
          (1 / 2 : ℂ) * (ξ - (2 / 3 : ℂ) * u) * (ξ + (2 / 3 : ℂ) * u) := by
      ring
    have htri : ‖w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2)‖ ≤
        ‖w - (ξ + ξ ^ 2 / 2)‖ + ‖ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2)‖ +
          ‖(1 / 2 : ℂ) * (ξ - (2 / 3 : ℂ) * u) * (ξ + (2 / 3 : ℂ) * u)‖ := by
      have h12 : ‖(w - (ξ + ξ ^ 2 / 2)) + (ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2))‖ ≤
          ‖w - (ξ + ξ ^ 2 / 2)‖ + ‖ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2)‖ :=
        norm_add_le _ _
      have h123 : ‖((w - (ξ + ξ ^ 2 / 2)) + (ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2))) +
          (1 / 2 : ℂ) * (ξ - (2 / 3 : ℂ) * u) * (ξ + (2 / 3 : ℂ) * u)‖ ≤
          ‖(w - (ξ + ξ ^ 2 / 2)) + (ξ - ((2 / 3 : ℂ) * u + (1 / 9 : ℂ) * u ^ 2))‖ +
            ‖(1 / 2 : ℂ) * (ξ - (2 / 3 : ℂ) * u) * (ξ + (2 / 3 : ℂ) * u)‖ :=
        norm_add_le _ _
      rw [hid]
      linarith
    have hξ_cube : 2 * ‖ξ‖ ^ 3 ≤ (2 * Cq ^ 3 / c_u_lb ^ 3) * ‖u‖ ^ 3 := by
      calc 2 * ‖ξ‖ ^ 3 ≤ 2 * ((Cq / c_u_lb) * ‖u‖) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_le_u 3) zero_le_two
        _ = (2 * Cq ^ 3 / c_u_lb ^ 3) * ‖u‖ ^ 3 := by ring
    have hsum_lin : ‖ξ + (2 / 3 : ℂ) * u‖ ≤ (Cq / c_u_lb + 2 / 3) * ‖u‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
      linarith
    have hprod3 : ‖(1 / 2 : ℂ) * (ξ - (2 / 3 : ℂ) * u) * (ξ + (2 / 3 : ℂ) * u)‖ ≤
        (1 / 9 : ℝ) * (Cq / c_u_lb + 2 / 3) * ‖u‖ ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      calc (1 / 2 : ℝ) * ‖ξ - (2 / 3 : ℂ) * u‖ * ‖ξ + (2 / 3 : ℂ) * u‖
          ≤ (1 / 2 : ℝ) * ((2 / 9 : ℝ) * ‖u‖ ^ 2) * ((Cq / c_u_lb + 2 / 3) * ‖u‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ_sub_lin (by positivity))
              hsum_lin (norm_nonneg _) (by positivity)
        _ = (1 / 9 : ℝ) * (Cq / c_u_lb + 2 / 3) * ‖u‖ ^ 3 := by ring
    calc ‖w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2)‖
        ≤ 2 * ‖ξ‖ ^ 3 + (1 / 9 : ℝ) * ‖u‖ ^ 3 +
            (1 / 9 : ℝ) * (Cq / c_u_lb + 2 / 3) * ‖u‖ ^ 3 := by linarith
      _ ≤ (2 * Cq ^ 3 / c_u_lb ^ 3) * ‖u‖ ^ 3 + (1 / 9 : ℝ) * ‖u‖ ^ 3 +
            (1 / 9 : ℝ) * (Cq / c_u_lb + 2 / 3) * ‖u‖ ^ 3 := by gcongr
      _ = C_log3 * ‖u‖ ^ 3 := by rw [hC_log3_def]; ring
  have hw_sub_lin : ‖w - (2 / 3 : ℂ) * u‖ ≤ C_r * ‖u‖ ^ 2 := by
    have htri : ‖w - (2 / 3 : ℂ) * u‖ ≤
        ‖w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2)‖ + ‖(1 / 3 : ℂ) * u ^ 2‖ := by
      have heq : w - (2 / 3 : ℂ) * u =
          (w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2)) + (1 / 3 : ℂ) * u ^ 2 := by ring
      rw [heq]
      exact norm_add_le _ _
    have h3 : ‖(1 / 3 : ℂ) * u ^ 2‖ = (1 / 3 : ℝ) * ‖u‖ ^ 2 := by
      rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
    have hu3 : ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 := by
      calc ‖u‖ ^ 3 = ‖u‖ ^ 2 * ‖u‖ := by ring
        _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu_le1 (sq_nonneg _)
        _ = ‖u‖ ^ 2 := mul_one _
    have hlog3_le : C_log3 * ‖u‖ ^ 3 ≤ C_log3 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hu3 hC_log3.le
    calc ‖w - (2 / 3 : ℂ) * u‖
        ≤ ‖w - ((2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2)‖ + ‖(1 / 3 : ℂ) * u ^ 2‖ := htri
      _ ≤ C_log3 * ‖u‖ ^ 3 + (1 / 3 : ℝ) * ‖u‖ ^ 2 := add_le_add hw_sub_quad h3.le
      _ ≤ C_log3 * ‖u‖ ^ 2 + (1 / 3 : ℝ) * ‖u‖ ^ 2 := add_le_add hlog3_le le_rfl
      _ = C_r * ‖u‖ ^ 2 := by rw [hC_r_def]; ring
  have hw_ge : (1 / 2 : ℝ) * ‖u‖ ≤ ‖w‖ := by
    have htri := norm_sub_norm_le ((2 / 3 : ℂ) * u) w
    rw [norm_sub_rev, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at htri
    have hCr_u : C_r * ‖u‖ ≤ 1 / 6 := by
      have hle := hu_lt_max.le.trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_left hle hC_r.le).trans_eq (by
        field_simp [hC_r.ne'])
    have hCr_sq : C_r * ‖u‖ ^ 2 ≤ (1 / 6 : ℝ) * ‖u‖ := by
      calc C_r * ‖u‖ ^ 2 = (C_r * ‖u‖) * ‖u‖ := by ring
        _ ≤ (1 / 6 : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_right hCr_u (norm_nonneg _)
    linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_sec : (1 / 4 : ℝ) * ‖w‖ ≤ w.re := by
    set ζ : ℂ := (1 - 5 * z) ^ (1 / 2 : ℂ)
    have hζ_norm : ‖ζ‖ = s := norm_cpow_half _
    have hζ_re : (1 / 2 : ℝ) * s < ζ.re := by
      dsimp only [ζ, s]
      exact re_one_sub_five_mul_cpow_half_gt hz_delta
    have hhv_err : ‖hvFactor z - (Real.sqrt 5 : ℂ)‖ ≤ 1 / 6 := by
      have h2 := hhv16_ball hz_dhv16
      rw [hvFactor_one_fifth, dist_eq_norm] at h2
      exact h2.le
    set rem : ℂ := (2 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ + (w - (2 / 3 : ℂ) * u)
    have hw_decomp : w = (((2 / 3 : ℝ) * Real.sqrt 5 : ℝ) : ℂ) * ζ + rem := by
      have hu_eq : u = hvFactor z * ζ := one_sub_vComplex_eq z
      dsimp only [rem]
      rw [hu_eq]
      push_cast
      ring
    have hrem_bd : ‖rem‖ ≤ (5 / 18 : ℝ) * s := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(2 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ‖ ≤ (1 / 9 : ℝ) * s := by
        rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat, hζ_norm]
        calc (2 / 3 : ℝ) * ‖hvFactor z - (Real.sqrt 5 : ℂ)‖ * s
            ≤ (2 / 3 : ℝ) * (1 / 6 : ℝ) * s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhv_err (by positivity))
                hs_pos.le
          _ = (1 / 9 : ℝ) * s := by ring
      have h2 : ‖w - (2 / 3 : ℂ) * u‖ ≤ (1 / 6 : ℝ) * s := by
        have hs_b : s ≤ 1 / (6 * C_r * Cu ^ 2) := hs_lt.le.trans (min_le_right _ _)
        have hCr_s : C_r * Cu ^ 2 * s ≤ 1 / 6 := by
          exact (mul_le_mul_of_nonneg_left hs_b (by positivity)).trans_eq (by
            field_simp [hC_r.ne', hCu_pos.ne'])
        calc ‖w - (2 / 3 : ℂ) * u‖ ≤ C_r * ‖u‖ ^ 2 := hw_sub_lin
          _ ≤ C_r * (Cu * s) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) hC_r.le
          _ = (C_r * Cu ^ 2 * s) * s := by ring
          _ ≤ (1 / 6 : ℝ) * s := mul_le_mul_of_nonneg_right hCr_s hs_pos.le
      linarith
    have hw_re_ge : (Real.sqrt 5 / 3 - 5 / 18) * s ≤ w.re := by
      rw [hw_decomp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have h1 : (Real.sqrt 5 / 3) * s ≤ ((2 / 3 : ℝ) * Real.sqrt 5) * ζ.re := by
        calc (Real.sqrt 5 / 3) * s = ((2 / 3 : ℝ) * Real.sqrt 5) * ((1 / 2 : ℝ) * s) := by ring
          _ ≤ ((2 / 3 : ℝ) * Real.sqrt 5) * ζ.re :=
              mul_le_mul_of_nonneg_left hζ_re.le (by positivity)
      have h2 : -(5 / 18 : ℝ) * s ≤ rem.re := by
        have h := Complex.neg_re rem ▸ Complex.re_le_norm (-rem)
        rw [norm_neg] at h
        linarith
      linarith
    have hw_norm_le : ‖w‖ ≤ ((2 / 3 : ℝ) * Real.sqrt 5 + 5 / 18) * s := by
      rw [hw_decomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hζ_norm]
      linarith
    have hs5_gt : (13 / 6 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h4_le : (1 / 4 : ℝ) * ((2 / 3 : ℝ) * Real.sqrt 5 + 5 / 18) ≤
        Real.sqrt 5 / 3 - 5 / 18 := by linarith
    calc (1 / 4 : ℝ) * ‖w‖
        ≤ (1 / 4 : ℝ) * (((2 / 3 : ℝ) * Real.sqrt 5 + 5 / 18) * s) :=
          mul_le_mul_of_nonneg_left hw_norm_le (by positivity)
      _ = ((1 / 4 : ℝ) * ((2 / 3 : ℝ) * Real.sqrt 5 + 5 / 18)) * s := by ring
      _ ≤ (Real.sqrt 5 / 3 - 5 / 18) * s :=
          mul_le_mul_of_nonneg_right h4_le hs_pos.le
      _ ≤ w.re := hw_re_ge
  have hP_sub_quad : ‖P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ ≤ 9 * ‖u‖ ^ 4 := by
    have hid := prefactor_sub_quad_eq hv_ne hv2_ne h2v1_ne
    change P - (4 / 9 : ℂ) * u ^ 2 * (1 + u) =
      u ^ 4 * (37 - 36 * u + 8 * u ^ 2) / (9 * (3 - u) * (1 - u) * (3 - 2 * u)) at hid
    rw [hid, norm_div, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hnum : ‖37 - 36 * u + 8 * u ^ 2‖ ≤ 81 := by
      have h12 : ‖(37 : ℂ) - 36 * u‖ ≤ ‖(37 : ℂ)‖ + ‖36 * u‖ := norm_sub_le _ _
      have htri : ‖(37 : ℂ) - 36 * u + 8 * u ^ 2‖ ≤ ‖(37 : ℂ)‖ + ‖36 * u‖ + ‖8 * u ^ 2‖ :=
        le_trans (norm_add_le ((37 : ℂ) - 36 * u) (8 * u ^ 2)) (add_le_add h12 le_rfl)
      rw [Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat,
        norm_pow] at htri
      have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu_le1
      linarith
    have hden : 9 ≤ 9 * ‖3 - u‖ * ‖1 - u‖ * ‖3 - 2 * u‖ := by
      have h1 : 1 ≤ ‖3 - u‖ * ‖1 - u‖ := by
        calc (1 : ℝ) = 2 * (1 / 2) := by ring
          _ ≤ ‖3 - u‖ * ‖1 - u‖ := mul_le_mul h3mu h1mu (by positivity) (by positivity)
      have h2 : 2 ≤ (‖3 - u‖ * ‖1 - u‖) * ‖3 - 2 * u‖ := by
        calc (2 : ℝ) = 1 * 2 := by ring
          _ ≤ (‖3 - u‖ * ‖1 - u‖) * ‖3 - 2 * u‖ :=
            mul_le_mul h1 h3m2u (by positivity) (by positivity)
      linarith
    calc ‖u‖ ^ 4 * ‖37 - 36 * u + 8 * u ^ 2‖ / (9 * ‖3 - u‖ * ‖1 - u‖ * ‖3 - 2 * u‖)
        ≤ (‖u‖ ^ 4 * 81) / 9 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
            (by norm_num) hden
      _ = 9 * ‖u‖ ^ 4 := by ring
  have hw_norm_ub : ‖w‖ ≤ (2 / 3 + C_r) * ‖u‖ := by
    have htri := norm_add_le ((2 / 3 : ℂ) * u) (w - (2 / 3 : ℂ) * u)
    rw [add_sub_cancel, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at htri
    have hu2 : ‖u‖ ^ 2 ≤ ‖u‖ := by
      calc ‖u‖ ^ 2 = ‖u‖ * ‖u‖ := by ring
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)
        _ = ‖u‖ := mul_one _
    have hCr_le : C_r * ‖u‖ ^ 2 ≤ C_r * ‖u‖ := mul_le_mul_of_nonneg_left hu2 hC_r.le
    linarith
  have hw_sub_P : ‖P - w ^ 2‖ ≤ C_P * ‖u‖ ^ 4 := by
    set q2 : ℂ := (2 / 3 : ℂ) * u + (1 / 3 : ℂ) * u ^ 2
    have hid : w ^ 2 - (4 / 9 : ℂ) * u ^ 2 * (1 + u) =
        (w - q2) * (w + q2) + (1 / 9 : ℂ) * u ^ 4 := by
      dsimp only [q2]
      ring
    have hq2_ub : ‖q2‖ ≤ 1 * ‖u‖ := by
      dsimp only [q2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
        norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
      have hu2 : ‖u‖ ^ 2 ≤ ‖u‖ := by
        calc ‖u‖ ^ 2 = ‖u‖ * ‖u‖ := by ring
          _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)
          _ = ‖u‖ := mul_one _
      linarith
    have hw_sq_err : ‖w ^ 2 - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ ≤ C_wsq4 * ‖u‖ ^ 4 := by
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h1 : ‖w - q2‖ * ‖w + q2‖ ≤ C_log3 * (5 / 3 + C_r) * ‖u‖ ^ 4 := by
        have hsum : ‖w + q2‖ ≤ (5 / 3 + C_r) * ‖u‖ := by
          refine (norm_add_le w q2).trans ?_
          linarith
        calc ‖w - q2‖ * ‖w + q2‖
            ≤ (C_log3 * ‖u‖ ^ 3) * ((5 / 3 + C_r) * ‖u‖) :=
              mul_le_mul hw_sub_quad hsum (norm_nonneg _) (by positivity)
          _ = C_log3 * (5 / 3 + C_r) * ‖u‖ ^ 4 := by ring
      have h2 : ‖(1 / 9 : ℂ) * u ^ 4‖ = (1 / 9 : ℝ) * ‖u‖ ^ 4 := by
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
      rw [hC_wsq4_def]
      linarith
    have htri : ‖P - w ^ 2‖ ≤
        ‖P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ + ‖w ^ 2 - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ := by
      have heq : P - w ^ 2 =
          (P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)) - (w ^ 2 - (4 / 9 : ℂ) * u ^ 2 * (1 + u)) := by
        ring
      rw [heq]
      exact norm_sub_le _ _
    have h_extra : 0 ≤ (2 / 3 + C_r) ^ 2 * ‖u‖ ^ 4 := by positivity
    calc ‖P - w ^ 2‖
        ≤ ‖P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ + ‖w ^ 2 - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ := htri
      _ ≤ 9 * ‖u‖ ^ 4 + C_wsq4 * ‖u‖ ^ 4 := add_le_add hP_sub_quad hw_sq_err
      _ ≤ 9 * ‖u‖ ^ 4 + C_wsq4 * ‖u‖ ^ 4 + (2 / 3 + C_r) ^ 2 * ‖u‖ ^ 4 :=
          le_add_of_nonneg_right h_extra
      _ = C_P * ‖u‖ ^ 4 := by rw [hC_P_def]; ring
  have hP_ub : ‖P‖ ≤ C_P * ‖u‖ ^ 2 := by
    have htri : ‖P‖ ≤ ‖P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ + ‖(4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ := by
      have h1 := norm_add_le (P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)) ((4 / 9 : ℂ) * u ^ 2 * (1 + u))
      rwa [sub_add_cancel] at h1
    have hu4 : ‖u‖ ^ 4 ≤ ‖u‖ ^ 2 := by
      have h1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu_le1
      calc ‖u‖ ^ 4 = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ‖u‖ ^ 2 := mul_one _
    have hmain : ‖(4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ ≤ (8 / 9 : ℝ) * ‖u‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow]
      have h1u : ‖1 + u‖ ≤ 2 := by
        refine (norm_add_le 1 u).trans ?_
        rw [norm_one]
        linarith
      calc (4 / 9 : ℝ) * ‖u‖ ^ 2 * ‖1 + u‖
          ≤ (4 / 9 : ℝ) * ‖u‖ ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left h1u (by positivity)
        _ = (8 / 9 : ℝ) * ‖u‖ ^ 2 := by ring
    have hCP_ge : 9 + (8 / 9 : ℝ) ≤ C_P := by
      have hcr : 1 ≤ 2 / 3 + C_r := by rw [hC_r_def]; linarith
      have hCr1 : 1 ≤ (2 / 3 + C_r) ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (2 / 3 + C_r) * (2 / 3 + C_r) := mul_le_mul hcr hcr zero_le_one (by positivity)
          _ = (2 / 3 + C_r) ^ 2 := by ring
      have hwsq_nn : 0 ≤ C_wsq4 := by rw [hC_wsq4_def]; positivity
      have h89 : (8 / 9 : ℝ) ≤ C_wsq4 + (2 / 3 + C_r) ^ 2 := by
        calc (8 / 9 : ℝ) ≤ 1 := by norm_num
          _ ≤ 0 + (2 / 3 + C_r) ^ 2 := by linarith
          _ ≤ C_wsq4 + (2 / 3 + C_r) ^ 2 := add_le_add hwsq_nn le_rfl
      calc 9 + (8 / 9 : ℝ) ≤ 9 + (C_wsq4 + (2 / 3 + C_r) ^ 2) := add_le_add le_rfl h89
        _ = C_P := by rw [hC_P_def]; ring
    calc ‖P‖
        ≤ ‖P - (4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ + ‖(4 / 9 : ℂ) * u ^ 2 * (1 + u)‖ := htri
      _ ≤ 9 * ‖u‖ ^ 4 + (8 / 9 : ℝ) * ‖u‖ ^ 2 := add_le_add hP_sub_quad hmain
      _ ≤ 9 * ‖u‖ ^ 2 + (8 / 9 : ℝ) * ‖u‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hu4 (by norm_num)) le_rfl
      _ = (9 + (8 / 9 : ℝ)) * ‖u‖ ^ 2 := by ring
      _ ≤ C_P * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hCP_ge (sq_nonneg ‖u‖)
  exact ⟨hv_ne, hw_ne, hw_sec, hw_ge, hw_sub_lin, hw_sub_P, hP_ub, hu_pos⟩

/-- Cancellation of `(1 - v^2)^2 / ((v + 2) v (2v + 1))` against `(-log q)^2` up to `O(‖1 - v‖^2)`
on `Δ_opt` near `z = 1 / 5`. -/
theorem prefactor_div_log_sq_cancellation :
    (fun z : ℂ ↦
      ((1 - vComplex z ^ 2) ^ 2 / ((vComplex z + 2) * vComplex z * (2 * vComplex z + 1))) /
        (-Complex.log (qComplex z)) ^ 2 - 1) =O[𝓝[Δ_opt] (1 / 5 : ℂ)]
      (fun z ↦ ‖1 - vComplex z‖ ^ 2) := by
  obtain ⟨δ, hδ, C_w, C_P, C_r, hC_w, hC_P, _, hbd⟩ := prefactor_log_bounds_on_deltaOpt
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_P / C_w ^ 2, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (1 / 5 : ℂ) hδ] with z hz_ball hz_delta
  have hloc := hbd z ⟨hz_delta, hz_ball⟩
  set u : ℂ := 1 - vComplex z
  set w : ℂ := -Complex.log (qComplex z)
  set P : ℂ := (1 - vComplex z ^ 2) ^ 2 /
    ((vComplex z + 2) * vComplex z * (2 * vComplex z + 1))
  have hw_ne : w ≠ 0 := hloc.2.1
  have hsub_eq : P / w ^ 2 - 1 = (P - w ^ 2) / w ^ 2 := by
    field_simp [hw_ne]
  rw [hsub_eq, norm_div, norm_pow, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
  have hden_ge : C_w ^ 2 * ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hloc.2.2.2.1 2
    rwa [mul_pow] at hp
  have hu_pos : 0 < ‖u‖ := hloc.2.2.2.2.2.2.2
  have hden_pos : 0 < C_w ^ 2 * ‖u‖ ^ 2 := mul_pos (sq_pos_of_pos hC_w) (sq_pos_of_pos hu_pos)
  calc ‖P - w ^ 2‖ / ‖w‖ ^ 2
      ≤ (C_P * ‖u‖ ^ 4) / (C_w ^ 2 * ‖u‖ ^ 2) :=
        div_le_div₀ (by positivity) hloc.2.2.2.2.2.1 hden_pos hden_ge
    _ = (C_P / C_w ^ 2) * ‖u‖ ^ 2 := by
        field_simp [hC_w.ne', hu_pos.ne']

/-- Singular expansion of `DComplex z` at `z = 1 / 5` along `Δ_opt`:
`D(z) = a₀_deepest - (√5 / 3) (1 - 5z)^(1/2) + o(‖1 - 5z‖^(1/2))`. -/
theorem DComplex_delta_expansion :
    (fun z : ℂ ↦ DComplex z - (a₀_deepest : ℂ) -
      (-Real.sqrt 5 / 3 : ℂ) * (1 - 5 * z) ^ (1 / 2 : ℂ)) =o[𝓝[Δ_opt] (1 / 5 : ℂ)]
      (fun z : ℂ ↦ ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨C_trap, htrap⟩ := trapezoidal_lambert_bound
  have htrap_nn : 0 ≤ C_trap := by
    have h1 := htrap (w := (1 : ℂ)) one_ne_zero (by norm_num)
    exact (norm_nonneg _).trans h1
  obtain ⟨δ_log, hδ_log, C_w, C_P, C_r, hC_w, hC_P, hC_r, hlog_bd⟩ :=
    prefactor_log_bounds_on_deltaOpt
  have hdiff_O := lambert_sum_diff_isBigO
  rw [Asymptotics.isBigO_iff] at hdiff_O
  obtain ⟨C_diff, hdiff_ev⟩ := hdiff_O
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdiff_ev
  obtain ⟨δ_diff, hδ_diff, hdiff_ball⟩ := hdiff_ev
  obtain ⟨δ_hv, hδ_hv, hhv_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hvFactor 1 zero_lt_one
  obtain ⟨Cu, hCu_def⟩ : ∃ x : ℝ, x = Real.sqrt 5 + 1 := ⟨_, rfl⟩
  have hCu : 0 < Cu := by rw [hCu_def]; positivity
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ_hv_eps, hδ_hv_eps, hhv_eps_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_hvFactor (ε / 2) (by positivity)
  let K_rem : ℝ :=
    1 / 5 +
      |c₀_exact| * (C_P / C_w ^ 2) * Cu ^ 2 +
      (1 / 2 : ℝ) * C_r * Cu ^ 2 +
      (1 / 3 : ℝ) * (C_P / C_w ^ 2) * Cu ^ 3 +
      (1 / 2 : ℝ) * (C_P / C_w ^ 2) * C_r * Cu ^ 4 +
      C_P * Cu ^ 2 * (C_trap + max C_diff 0)
  have hK_rem : 0 < K_rem := by positivity
  let s_eps : ℝ := min 1 ((5 * ε / 6) / K_rem)
  have hs_eps : 0 < s_eps := by positivity
  let δ_eps : ℝ := s_eps ^ 2 / 5
  have hδ_eps : 0 < δ_eps := by positivity
  let δ : ℝ := min δ_log (min δ_diff (min δ_hv (min δ_hv_eps δ_eps)))
  have hδ : 0 < δ := lt_min hδ_log (lt_min hδ_diff (lt_min hδ_hv (lt_min hδ_hv_eps hδ_eps)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (1 / 5 : ℂ) hδ] with z hz_ball hz_delta
  have hz_dlog : dist z (1 / 5 : ℂ) < δ_log :=
    (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
  have hz_ddiff : dist z (1 / 5 : ℂ) < δ_diff :=
    (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_dhv : dist z (1 / 5 : ℂ) < δ_hv :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_dhveps : dist z (1 / 5 : ℂ) < δ_hv_eps :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
  have hz_deps : dist z (1 / 5 : ℂ) < δ_eps :=
    (Metric.mem_ball.mp hz_ball).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
  have hloc := hlog_bd z ⟨hz_delta, hz_dlog⟩
  set v : ℂ := vComplex z
  set q : ℂ := qComplex z
  set u : ℂ := 1 - v
  set w : ℂ := -Complex.log q
  set P : ℂ := (1 - v ^ 2) ^ 2 / ((v + 2) * v * (2 * v + 1))
  set ζ : ℂ := (1 - 5 * z) ^ (1 / 2 : ℂ)
  set s : ℝ := ‖1 - 5 * z‖ ^ (1 / 2 : ℝ)
  have h15_ne : 1 - 5 * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_five_mul_mem_slitPlane hz_delta)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (norm_pos_iff.mpr h15_ne) _
  have hζ_norm : ‖ζ‖ = s := norm_cpow_half _
  rw [Real.norm_of_nonneg hs_pos.le]
  have hs_lt : s < s_eps := by
    have h5z : ‖1 - 5 * z‖ = 5 * dist z (1 / 5 : ℂ) := by
      rw [dist_eq_norm, show (1 - 5 * z : ℂ) = (-5 : ℂ) * (z - 1 / 5) by ring, norm_mul]
      simp
    have h5δ : 5 * δ_eps = s_eps ^ 2 := by dsimp only [δ_eps]; ring
    have hlt_sq : ‖1 - 5 * z‖ < s_eps ^ 2 := by linarith
    have hsqrt : s = Real.sqrt ‖1 - 5 * z‖ := (Real.sqrt_eq_rpow _).symm
    rw [hsqrt]
    exact (Real.sqrt_lt' hs_eps).mpr hlt_sq
  have hs_le1 : s ≤ 1 := hs_lt.le.trans (min_le_left _ _)
  have hv_ne : v ≠ 0 := hloc.1
  have hw_ne : w ≠ 0 := hloc.2.1
  have hw_sec : (1 / 4 : ℝ) * ‖w‖ ≤ w.re := hloc.2.2.1
  have hw_ge : C_w * ‖u‖ ≤ ‖w‖ := hloc.2.2.2.1
  have hw_sub_lin : ‖w - (2 / 3 : ℂ) * u‖ ≤ C_r * ‖u‖ ^ 2 := hloc.2.2.2.2.1
  have hP_sub_w2 : ‖P - w ^ 2‖ ≤ C_P * ‖u‖ ^ 4 := hloc.2.2.2.2.2.1
  have hP_ub : ‖P‖ ≤ C_P * ‖u‖ ^ 2 := hloc.2.2.2.2.2.2.1
  have hu_pos : 0 < ‖u‖ := hloc.2.2.2.2.2.2.2
  have hu_le : ‖u‖ ≤ Cu * s := by
    have h2 := hhv_ball hz_dhv
    rw [hvFactor_one_fifth, dist_eq_norm] at h2
    have h1 := norm_sub_norm_le (hvFactor z) (Real.sqrt 5 : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)] at h1
    dsimp only [u, v, s]
    rw [one_sub_vComplex_eq, norm_mul, norm_cpow_half, hCu_def]
    exact mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
  have hPq_ratio : ‖(P - w ^ 2) / w ^ 2‖ ≤ (C_P / C_w ^ 2) * ‖u‖ ^ 2 := by
    rw [norm_div, norm_pow]
    have hden_ge : C_w ^ 2 * ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hw_ge 2
      rwa [mul_pow] at hp
    have hden_pos : 0 < C_w ^ 2 * ‖u‖ ^ 2 := mul_pos (sq_pos_of_pos hC_w) (sq_pos_of_pos hu_pos)
    calc ‖P - w ^ 2‖ / ‖w‖ ^ 2
        ≤ (C_P * ‖u‖ ^ 4) / (C_w ^ 2 * ‖u‖ ^ 2) :=
          div_le_div₀ (by positivity) hP_sub_w2 hden_pos hden_ge
      _ = (C_P / C_w ^ 2) * ‖u‖ ^ 2 := by
          field_simp [hC_w.ne', hu_pos.ne']
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hw_ne
    simp [w, h0]
  have hexp_neg_w : Complex.exp (-w) = q := by
    dsimp only [w]
    rw [neg_neg]
    exact Complex.exp_log hq_ne
  set S_v : ℂ := ∑' k : ℕ, (k + 1 : ℂ) * v ^ (2 * (k + 1)) * q ^ (k + 1) / (1 - q ^ (k + 1))
  set S_q : ℂ := ∑' k : ℕ, (k + 1 : ℂ) * q ^ (4 * (k + 1)) / (1 - q ^ (k + 1))
  have hD_eq : DComplex z = z + P * S_v := by
    rw [DComplex_def]
    have hsum_v : S_v = v * ∑' k : ℕ,
        (k + 1 : ℂ) * v ^ (2 * k + 1) * q ^ (k + 1) / (1 - q ^ (k + 1)) := by
      dsimp only [S_v]
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hpow : v ^ (2 * (k + 1)) = v * v ^ (2 * k + 1) := by ring
      rw [hpow]
      ring
    have hPv : P * v = (1 - v ^ 2) ^ 2 / ((v + 2) * (2 * v + 1)) := by
      dsimp only [P]
      field_simp [hv_ne]
    rw [hsum_v, ← mul_assoc, hPv]
  set R_trap : ℂ := S_q - ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w))
  set R_diff : ℂ := S_v - S_q
  have hR_trap_bd : ‖R_trap‖ ≤ C_trap := by
    have htrap_w := htrap hw_ne hw_sec
    have hSq_exp : S_q = ∑' k : ℕ,
        (k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * w) /
          (1 - Complex.exp (-(k + 1 : ℂ) * w)) := by
      dsimp only [S_q]
      refine tsum_congr fun k ↦ ?_
      have h1 : Complex.exp (-4 * (k + 1 : ℂ) * w) = q ^ (4 * (k + 1)) := by
        rw [show -4 * (k + 1 : ℂ) * w = ((4 * (k + 1) : ℕ) : ℂ) * (-w) by push_cast; ring,
          Complex.exp_nat_mul, hexp_neg_w]
      have h2 : Complex.exp (-(k + 1 : ℂ) * w) = q ^ (k + 1) := by
        rw [show -(k + 1 : ℂ) * w = ((k + 1 : ℕ) : ℂ) * (-w) by push_cast; ring,
          Complex.exp_nat_mul, hexp_neg_w]
      rw [h1, h2]
    rwa [← hSq_exp] at htrap_w
  have hR_diff_bd : ‖R_diff‖ ≤ max C_diff 0 := by
    have h1 := hdiff_ball hz_ddiff hz_delta
    rw [norm_one, mul_one] at h1
    exact h1.trans (le_max_left _ _)
  have hD_decomp : DComplex z - (a₀_deepest : ℂ) - (-Real.sqrt 5 / 3 : ℂ) * ζ =
      -(1 / 5 : ℂ) * (1 - 5 * z) -
        (1 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ +
        (c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2) -
        (1 / 2 : ℂ) * (w - (2 / 3 : ℂ) * u) -
        (1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w +
        P * (R_trap + R_diff) := by
    have ha0 : (a₀_deepest : ℂ) = 1 / 5 + (c₀_exact : ℂ) := by
      rw [a₀_deepest_def]
      push_cast
      ring
    have hSv_eq : S_v = (c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w) + (R_trap + R_diff) := by
      dsimp only [R_trap, R_diff]
      ring
    have hu_eq : u = hvFactor z * ζ := one_sub_vComplex_eq z
    rw [hD_eq, hSv_eq, ha0]
    have hPw : P * ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w)) =
        (c₀_exact : ℂ) + (c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2) -
          (1 / 2 : ℂ) * w - (1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w := by
      field_simp [hw_ne]
      ring
    rw [mul_add P _ (R_trap + R_diff), hPw]
    calc z + ((c₀_exact : ℂ) + (c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2) -
            (1 / 2 : ℂ) * w - (1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w +
            P * (R_trap + R_diff)) -
          (1 / 5 + (c₀_exact : ℂ)) - (-Real.sqrt 5 / 3 : ℂ) * ζ
        = -(1 / 5 : ℂ) * (1 - 5 * z) - (1 / 3 : ℂ) * u +
            (-(-(Real.sqrt 5 : ℂ) / 3 : ℂ)) * ζ +
            (c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2) -
            (1 / 2 : ℂ) * (w - (2 / 3 : ℂ) * u) -
            (1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w +
            P * (R_trap + R_diff) := by ring
      _ = _ := by rw [hu_eq]; ring
  have h15_norm : ‖1 - 5 * z‖ = s ^ 2 := by
    have h := (Real.sqrt_eq_rpow ‖1 - 5 * z‖).symm
    change s = Real.sqrt ‖1 - 5 * z‖ at h
    rw [h, Real.sq_sqrt (norm_nonneg _)]
  have ht1 : ‖-(1 / 5 : ℂ) * (1 - 5 * z)‖ ≤ (1 / 5 : ℝ) * s ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat, h15_norm]
  have ht2 : ‖(1 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ‖ ≤ (ε / 6) * s := by
    have h2 := hhv_eps_ball hz_dhveps
    rw [hvFactor_one_fifth, dist_eq_norm] at h2
    rw [norm_mul, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, hζ_norm]
    calc (1 / 3 : ℝ) * ‖hvFactor z - (Real.sqrt 5 : ℂ)‖ * s
        ≤ (1 / 3 : ℝ) * (ε / 2) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2.le (by positivity)) hs_pos.le
      _ = (ε / 6) * s := by ring
  have hu2_le : ‖u‖ ^ 2 ≤ Cu ^ 2 * s ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    rwa [mul_pow] at hp
  have ht3 : ‖(c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2)‖ ≤
      (|c₀_exact| * (C_P / C_w ^ 2) * Cu ^ 2) * s ^ 2 := by
    rw [norm_mul, Complex.norm_real]
    calc |c₀_exact| * ‖(P - w ^ 2) / w ^ 2‖
        ≤ |c₀_exact| * ((C_P / C_w ^ 2) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hPq_ratio (abs_nonneg _)
      _ ≤ |c₀_exact| * ((C_P / C_w ^ 2) * (Cu ^ 2 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu2_le (by positivity)) (abs_nonneg _)
      _ = (|c₀_exact| * (C_P / C_w ^ 2) * Cu ^ 2) * s ^ 2 := by ring
  have ht4 : ‖(1 / 2 : ℂ) * (w - (2 / 3 : ℂ) * u)‖ ≤
      ((1 / 2 : ℝ) * C_r * Cu ^ 2) * s ^ 2 := by
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    calc (1 / 2 : ℝ) * ‖w - (2 / 3 : ℂ) * u‖
        ≤ (1 / 2 : ℝ) * (C_r * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_sub_lin (by positivity)
      _ ≤ (1 / 2 : ℝ) * (C_r * (Cu ^ 2 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu2_le hC_r) (by positivity)
      _ = ((1 / 2 : ℝ) * C_r * Cu ^ 2) * s ^ 2 := by ring
  have ht5 : ‖(1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w‖ ≤
      ((1 / 3 : ℝ) * (C_P / C_w ^ 2) * Cu ^ 3 +
        (1 / 2 : ℝ) * (C_P / C_w ^ 2) * C_r * Cu ^ 4) * s ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have hu3_le : ‖u‖ ^ 3 ≤ Cu ^ 3 * s ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hu_le 3
      rw [mul_pow] at hp
      have hs3 : s ^ 3 ≤ s ^ 2 := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hs_le1 (sq_nonneg _)
          _ = s ^ 2 := mul_one _
      calc ‖u‖ ^ 3 ≤ Cu ^ 3 * s ^ 3 := hp
        _ ≤ Cu ^ 3 * s ^ 2 := mul_le_mul_of_nonneg_left hs3 (by positivity)
    have hu4_le : ‖u‖ ^ 4 ≤ Cu ^ 4 * s ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hu_le 4
      rw [mul_pow] at hp
      have hs4 : s ^ 4 ≤ s ^ 2 := by
        have hs2_le1 : s ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
        calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
          _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hs2_le1 (sq_nonneg _)
          _ = s ^ 2 := mul_one _
      calc ‖u‖ ^ 4 ≤ Cu ^ 4 * s ^ 4 := hp
        _ ≤ Cu ^ 4 * s ^ 2 := mul_le_mul_of_nonneg_left hs4 (by positivity)
    have hw_ub : ‖w‖ ≤ (2 / 3) * ‖u‖ + C_r * ‖u‖ ^ 2 := by
      have htri := norm_add_le ((2 / 3 : ℂ) * u) (w - (2 / 3 : ℂ) * u)
      rw [add_sub_cancel, norm_mul, Complex.norm_div, Complex.norm_ofNat,
        Complex.norm_ofNat] at htri
      linarith
    calc (1 / 2 : ℝ) * ‖(P - w ^ 2) / w ^ 2‖ * ‖w‖
        ≤ (1 / 2 : ℝ) * ((C_P / C_w ^ 2) * ‖u‖ ^ 2) * ((2 / 3) * ‖u‖ + C_r * ‖u‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPq_ratio (by positivity))
            hw_ub (norm_nonneg _) (by positivity)
      _ = (1 / 3 : ℝ) * (C_P / C_w ^ 2) * ‖u‖ ^ 3 +
            (1 / 2 : ℝ) * (C_P / C_w ^ 2) * C_r * ‖u‖ ^ 4 := by ring
      _ ≤ (1 / 3 : ℝ) * (C_P / C_w ^ 2) * (Cu ^ 3 * s ^ 2) +
            (1 / 2 : ℝ) * (C_P / C_w ^ 2) * C_r * (Cu ^ 4 * s ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hu3_le (by positivity))
            (mul_le_mul_of_nonneg_left hu4_le (by positivity))
      _ = _ := by ring
  have ht6 : ‖P * (R_trap + R_diff)‖ ≤ (C_P * Cu ^ 2 * (C_trap + max C_diff 0)) * s ^ 2 := by
    rw [norm_mul]
    have hR : ‖R_trap + R_diff‖ ≤ C_trap + max C_diff 0 :=
      (norm_add_le _ _).trans (add_le_add hR_trap_bd hR_diff_bd)
    calc ‖P‖ * ‖R_trap + R_diff‖
        ≤ (C_P * ‖u‖ ^ 2) * (C_trap + max C_diff 0) :=
          mul_le_mul hP_ub hR (norm_nonneg _) (by positivity)
      _ ≤ (C_P * (Cu ^ 2 * s ^ 2)) * (C_trap + max C_diff 0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu2_le hC_P) (by positivity)
      _ = (C_P * Cu ^ 2 * (C_trap + max C_diff 0)) * s ^ 2 := by ring
  have hK_s : K_rem * s ≤ 5 * ε / 6 := by
    have hle := hs_lt.le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hle hK_rem.le).trans_eq (by
      field_simp [hK_rem.ne'])
  have htri_all :
      ‖-(1 / 5 : ℂ) * (1 - 5 * z) -
        (1 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ +
        (c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2) -
        (1 / 2 : ℂ) * (w - (2 / 3 : ℂ) * u) -
        (1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w +
        P * (R_trap + R_diff)‖ ≤
      ‖-(1 / 5 : ℂ) * (1 - 5 * z)‖ +
        ‖(1 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ‖ +
        ‖(c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2)‖ +
        ‖(1 / 2 : ℂ) * (w - (2 / 3 : ℂ) * u)‖ +
        ‖(1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w‖ +
        ‖P * (R_trap + R_diff)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [hD_decomp]
  calc ‖-(1 / 5 : ℂ) * (1 - 5 * z) -
        (1 / 3 : ℂ) * (hvFactor z - (Real.sqrt 5 : ℂ)) * ζ +
        (c₀_exact : ℂ) * ((P - w ^ 2) / w ^ 2) -
        (1 / 2 : ℂ) * (w - (2 / 3 : ℂ) * u) -
        (1 / 2 : ℂ) * ((P - w ^ 2) / w ^ 2) * w +
        P * (R_trap + R_diff)‖
      ≤ K_rem * s ^ 2 + (ε / 6) * s := by
        dsimp only [K_rem]
        linarith
    _ = (K_rem * s) * s + (ε / 6) * s := by ring
    _ ≤ (5 * ε / 6) * s + (ε / 6) * s :=
        add_le_add (mul_le_mul_of_nonneg_right hK_s hs_pos.le) le_rfl
    _ = ε * s := by ring

end Papers.arxiv_2202_05455
