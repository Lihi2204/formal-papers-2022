module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.CovarianceKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Collapsed-Kernel Variance Cell Averaging and Deterministic $L^1$ Step Approximation

Defines the normalized collapsed-kernel variance `collapseVar` on $[0, \infty)$, proves piecewise
continuity on Euler discretization cells $[i/n, (i+1)/n)$, Borel measurability, local interval
integrability, the exact cell-integral formula in terms of `kappa2TrueTerm`, and uniform
convergence of cell averages to `kappa2TrueSq` over subintervals $[a, b] \subseteq [0, T]$.
Also establishes a general $L^1$ step-function approximation theorem on $[0, u_0]$ for functions
continuous on $[0, u_0)$ and integrable on $[0, u_0]$, together with its application to the
singular Volterra product kernel $s \mapsto (t_1 - s)^\alpha (t_2 - s)^\alpha$.

## Main declarations

* `Papers.«arxiv-2203.02460».collapseVar`: normalized collapsed-kernel variance
  $n^{2\alpha + 1} \int_0^s \psi_{\mathrm{collapse},n}(u, s)^2\,du$.
* `Papers.«arxiv-2203.02460».continuousOn_collapseVar_cell`,
  `Papers.«arxiv-2203.02460».measurable_collapseVar`,
  `Papers.«arxiv-2203.02460».intervalIntegrable_collapseVar`: cell-by-cell continuity, Borel
  measurability, and interval integrability of `collapseVar`.
* `Papers.«arxiv-2203.02460».collapseVar_cell_integral`,
  `Papers.«arxiv-2203.02460».tendsto_collapseVar_cellAvg`,
  `Papers.«arxiv-2203.02460».tendsto_sup_abs_integral_collapseVar_sub`: exact cell average
  expansion and uniform interval-integral convergence to `kappa2TrueSq`.
* `Papers.«arxiv-2203.02460».exists_step_approx_of_integrableOn_continuousOn_Ico`,
  `Papers.«arxiv-2203.02460».integrableOn_rpow_sub_mul_rpow_sub`,
  `Papers.«arxiv-2203.02460».continuousOn_rpow_sub_mul_rpow_sub`: deterministic $L^1$ step
  approximation on $[0, u_0]$ and regularity/integrability of $(t_1 - s)^\alpha (t_2 - s)^\alpha$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`), Section 4.3:
  deterministic cell-averaging and $L^1$ step-function approximation ingredients for the second
  term limit (`Proposition second_term`, repaired via `psiCollapse` and `kappa2TrueSq`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

/-! ### 1. Collapsed-kernel variance `collapseVar` and uniform bounds -/

/-- Normalized $L^2$ variance of the collapsed kernel $\psi_{\mathrm{collapse},n}(\cdot, s)$:
$n^{2\alpha + 1} \int_0^s \psi_{\mathrm{collapse},n}(u, s)^2\,du$. -/
def collapseVar (n : ℕ) (α s : ℝ) : ℝ :=
  (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2

theorem collapseVar_def (n : ℕ) (α s : ℝ) :
    collapseVar n α s = (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2 := by
  rfl

@[simp]
theorem collapseVar_apply (n : ℕ) (α s : ℝ) :
    collapseVar n α s = (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2 := by
  rfl

theorem collapseVar_nonneg (n : ℕ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ collapseVar n α s := by
  rw [collapseVar_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _)

theorem collapseVar_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s → collapseVar n α s ≤ C := by
  simpa only [collapseVar_def] using integral_psiCollapse_sq_le hα_lo hα_hi

/-! ### 2. Cell continuity, Borel measurability, and interval integrability -/

private lemma integrableOn_Ioo_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun z : ℝ ↦ (1 - z) ^ r) (Ioo 0 1) volume := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have h1 : IntervalIntegrable (fun z : ℝ ↦ (1 - z) ^ r) volume 0 1 := by
    simpa [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1

private lemma continuousOn_kappa2Term_inner {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (k : ℕ) :
    ContinuousOn (fun y : ℝ ↦ ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) (Icc 0 1) := by
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : (1 : ℝ) ≤ m := by dsimp only [m]; norm_cast; omega
  let F : ℝ → ℝ → ℝ := fun y z ↦ ((y + m - z) ^ α - m ^ α) ^ 2
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let C0 : ℝ := 2 * m ^ (2 * α)
  let bound : ℝ → ℝ := fun z ↦ C0 + 2 * max ((m + 1) ^ (2 * α)) ((1 - z) ^ (2 * α))
  have hFy_meas : ∀ y ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (F y) μ := by
    intro y hy
    have hcont : ContinuousOn (fun z : ℝ ↦ (y + m - z) ^ α) (Ioo 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.1, hz.2, hm])
    exact ((hcont.sub continuousOn_const).pow 2).aestronglyMeasurable measurableSet_Ioo
  have hbound_ae : ∀ y ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂μ, ‖F y z‖ ≤ bound z := by
    intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have hyz_pos : 0 < y + m - z := by linarith [hy.1, hz.2, hm]
    have hsub_sq : ((y + m - z) ^ α - m ^ α) ^ 2 ≤
        2 * ((y + m - z) ^ α) ^ 2 + 2 * (m ^ α) ^ 2 := by
      nlinarith [sq_nonneg ((y + m - z) ^ α + m ^ α)]
    have h1 : ((y + m - z) ^ α) ^ 2 = (y + m - z) ^ (2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hyz_pos.le, mul_comm α 2]
    have h2 : (m ^ α) ^ 2 = m ^ (2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by linarith : 0 ≤ m), mul_comm α 2]
    have hbd : (y + m - z) ^ (2 * α) ≤ max ((m + 1) ^ (2 * α)) ((1 - z) ^ (2 * α)) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_rpow hyz_pos.le (by linarith [hy.2, hz.1])
          (by linarith)).trans (le_max_left _ _)
      · push Not at hα0
        exact (Real.rpow_le_rpow_of_nonpos h1z_pos (by linarith [hy.1, hm])
          (by linarith)).trans (le_max_right _ _)
    calc ((y + m - z) ^ α - m ^ α) ^ 2
        ≤ 2 * (y + m - z) ^ (2 * α) + 2 * m ^ (2 * α) := by rw [← h1, ← h2]; exact hsub_sq
      _ ≤ bound z := by dsimp only [bound, C0]; linarith
  have hint_bound : Integrable bound μ := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ C0 + 2 * (m + 1) ^ (2 * α)) (Ioo 0 1) volume :=
      integrableOn_const (by simp)
    have hrpow : IntegrableOn (fun z : ℝ ↦ 2 * (1 - z) ^ (2 * α)) (Ioo 0 1) volume :=
      (integrableOn_Ioo_one_sub_rpow (by linarith)).const_mul 2
    refine (hconst.add hrpow).mono'
      ((measurable_const.add ((measurable_const.max
        ((measurable_const.sub measurable_id).pow_const _)).const_mul 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hm1_nn : 0 ≤ (m + 1) ^ (2 * α) := Real.rpow_nonneg (by linarith) _
    have h1z_nn : 0 ≤ (1 - z) ^ (2 * α) := Real.rpow_nonneg (sub_pos.mpr hz.2).le _
    have hC0_nn : 0 ≤ C0 := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    have hnn : 0 ≤ bound z :=
      add_nonneg hC0_nn (mul_nonneg (by norm_num) (le_trans hm1_nn (le_max_left _ _)))
    rw [Real.norm_of_nonneg hnn]
    have hmax : max ((m + 1) ^ (2 * α)) ((1 - z) ^ (2 * α)) ≤
        (m + 1) ^ (2 * α) + (1 - z) ^ (2 * α) :=
      max_le (le_add_of_nonneg_right h1z_nn) (le_add_of_nonneg_left hm1_nn)
    change bound z ≤ (C0 + 2 * (m + 1) ^ (2 * α)) + 2 * (1 - z) ^ (2 * α)
    dsimp only [bound]
    linarith
  have hFz_cont : ∀ᵐ z ∂μ, ContinuousOn (fun y ↦ F y z) (Icc 0 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hcont : ContinuousOn (fun y : ℝ ↦ (y + m - z) ^ α) (Icc 0 1) :=
      ((continuousOn_id.add continuousOn_const).sub continuousOn_const).rpow_const
        fun y hy ↦ Or.inl (by simp only [Pi.sub_apply, Pi.add_apply, id_eq]
                              linarith [hy.1, hz.2, hm])
    exact (hcont.sub continuousOn_const).pow 2
  have hcont := continuousOn_of_dominated hFy_meas hbound_ae hint_bound hFz_cont
  refine hcont.congr fun y _ ↦ ?_
  dsimp only [F, m]
  rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private def collapseVarCellFormula (n : ℕ) (α : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) * s - (i : ℝ)) ^ (2 * α + 1) / (2 * α + 1) +
    ∑ k ∈ Finset.range i, ∫ z in (0 : ℝ)..1,
      (((n : ℝ) * s - (i : ℝ) + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2

private lemma collapseVar_eq_cellFormula {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) {i : ℕ} {s : ℝ}
    (hs : s ∈ Ico ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)) :
    collapseVar n α s = collapseVarCellFormula n α i s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
  have h1 : (i : ℝ) ≤ (n : ℝ) * s := by
    rw [mul_comm]
    exact (div_le_iff₀ hn_pos).mp hs.1
  have h2 : (n : ℝ) * s < (i : ℝ) + 1 := by
    have h := (lt_div_iff₀ hn_pos).mp hs.2
    push_cast at h
    linarith
  have hfl : Nat.floor ((n : ℝ) * s) = i :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) h1)).mpr ⟨h1, by exact_mod_cast h2⟩
  rw [collapseVar_def]
  have heq := integral_psiCollapse_sq_eq hn hα_lo hs0
  dsimp only at heq
  rw [hfl] at heq
  exact heq

private lemma continuousOn_collapseVarCellFormula {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (i : ℕ) :
    ContinuousOn (collapseVarCellFormula n α i) (Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let y : ℝ → ℝ := fun s ↦ (n : ℝ) * s - (i : ℝ)
  have hy_cont : ContinuousOn y (Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)) :=
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
  have hy_maps : MapsTo y (Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)) (Icc 0 1) := by
    intro s hs
    have hlo : (i : ℝ) ≤ (n : ℝ) * s := by
      rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp hs.1
    have hhi : (n : ℝ) * s ≤ (i : ℝ) + 1 := by
      have h := (le_div_iff₀ hn_pos).mp hs.2
      rw [mul_comm] at h
      push_cast at h
      linarith
    exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add'.mpr hhi⟩
  let F : ℝ → ℝ := fun t ↦ t ^ (2 * α + 1) / (2 * α + 1) +
    ∑ k ∈ Finset.range i, ∫ z in (0 : ℝ)..1,
      ((t + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * α + 1) / (2 * α + 1)) (Icc 0 1) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith : 0 ≤ 2 * α + 1)).div_const _
    have h2 : ContinuousOn (fun t : ℝ ↦ ∑ k ∈ Finset.range i, ∫ z in (0 : ℝ)..1,
        ((t + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) (Icc 0 1) :=
      continuousOn_finsetSum (Finset.range i) fun k _ ↦ continuousOn_kappa2Term_inner hα_lo k
    exact h1.add h2
  exact hF_cont.comp hy_cont hy_maps

theorem continuousOn_collapseVar_cell {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (i : ℕ) :
    ContinuousOn (collapseVar n α) (Ico ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)) :=
  ((continuousOn_collapseVarCellFormula hn hα_lo i).mono Ico_subset_Icc_self).congr
    fun _ hs ↦ collapseVar_eq_cellFormula hn hα_lo hs

private lemma continuousOn_collapseVar_Iio_zero {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) :
    ContinuousOn (collapseVar n α) (Iio 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun v ↦ ((0 : ℝ) ^ α - (-v) ^ α) ^ 2
  intro s₀ hs₀
  let B : ℝ := -s₀ + 1
  have hB : 0 < B := by dsimp only [B]; linarith [mem_Iio.mp hs₀]
  have hg_int_Ioo : IntegrableOn g (Ioo 0 B) volume := by
    have hmaj : IntegrableOn (fun v : ℝ ↦ 2 * ((0 : ℝ) ^ α) ^ 2 + 2 * v ^ (2 * α))
        (Ioo 0 B) volume := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ 2 * ((0 : ℝ) ^ α) ^ 2) (Ioo 0 B) volume :=
        integrableOn_const (by simp)
      have h2 : IntegrableOn (fun v : ℝ ↦ 2 * v ^ (2 * α)) (Ioo 0 B) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * α))).const_mul 2
      exact h1.add h2
    have hg_meas : Measurable g :=
      ((measurable_const.sub (measurable_neg.pow_const α)).pow_const 2)
    refine hmaj.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hv_pos : 0 < v := hv.1
    have hneg_rpow : (-v) ^ α = v ^ α * Real.cos (α * Real.pi) := by
      rw [Real.rpow_def_of_neg (neg_lt_zero.mpr hv_pos), Real.log_neg_eq_log,
        Real.rpow_def_of_pos hv_pos]
    have hneg_sq : ((-v) ^ α) ^ 2 ≤ v ^ (2 * α) := by
      rw [hneg_rpow, mul_pow, ← Real.rpow_two (v ^ α), ← Real.rpow_mul hv_pos.le, mul_comm α 2]
      have hcos : Real.cos (α * Real.pi) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
      exact mul_le_of_le_one_right (Real.rpow_nonneg hv_pos.le _) hcos
    have hsub_sq : ((0 : ℝ) ^ α - (-v) ^ α) ^ 2 ≤
        2 * ((0 : ℝ) ^ α) ^ 2 + 2 * ((-v) ^ α) ^ 2 := by
      nlinarith [sq_nonneg ((0 : ℝ) ^ α + (-v) ^ α)]
    calc ((0 : ℝ) ^ α - (-v) ^ α) ^ 2
        ≤ 2 * ((0 : ℝ) ^ α) ^ 2 + 2 * ((-v) ^ α) ^ 2 := hsub_sq
      _ ≤ 2 * ((0 : ℝ) ^ α) ^ 2 + 2 * v ^ (2 * α) := by linarith
  have hg_int_Icc : IntegrableOn g (uIcc 0 B) volume := by
    rw [uIcc_of_le hB.le, IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hg_int_Ioo
  have hprim : ContinuousOn (fun x : ℝ ↦ -(n : ℝ) ^ (2 * α + 1) * ∫ v in (0 : ℝ)..x, g v)
      (Icc 0 B) := by
    rw [← uIcc_of_le hB.le]
    exact continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hg_int_Icc)
  have hmaps : MapsTo (fun s : ℝ ↦ -s) (Ioo (-B) 0) (Icc 0 B) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcomp : ContinuousOn (fun s : ℝ ↦ -(n : ℝ) ^ (2 * α + 1) * ∫ v in (0 : ℝ)..(-s), g v)
      (Ioo (-B) 0) :=
    hprim.comp continuousOn_neg hmaps
  have hcongr : ContinuousOn (collapseVar n α) (Ioo (-B) 0) := by
    refine hcomp.congr fun s hs ↦ ?_
    have hs_neg : s < 0 := hs.2
    have hfl_s : Nat.floor ((n : ℝ) * s) = 0 :=
      Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn_pos.le hs_neg.le)
    have heta_s : etaGrid n s = 0 := by rw [etaGrid_of_pos hn, hfl_s]; simp
    have hint_eq : ∫ u in s..0, psiCollapse n α u s ^ 2 =
        ∫ u in s..0, ((0 : ℝ) ^ α - (s - u) ^ α) ^ 2 := by
      refine intervalIntegral_congr_Ioo_of_le hs_neg.le fun u hu ↦ ?_
      have hu_neg : u < 0 := hu.2
      have hfl_u : Nat.floor ((n : ℝ) * u) = 0 :=
        Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn_pos.le hu_neg.le)
      have heta_u : etaGrid n u = 0 := by rw [etaGrid_of_pos hn, hfl_u]; simp
      rw [psiCollapse_def, heta_s, heta_u, sub_zero,
        ite_eq_left_iff.mpr fun h ↦ (h hu_neg).elim]
    rw [collapseVar_def, intervalIntegral.integral_symm s 0, mul_neg, ← neg_mul, hint_eq]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right g (-s) (a := s) (b := 0)
    simp only [add_neg_cancel, zero_add] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g]
    ring_nf
  have hs_mem : s₀ ∈ Ioo (-B) 0 := ⟨by dsimp only [B]; linarith, hs₀⟩
  exact (hcongr.continuousAt (isOpen_Ioo.mem_nhds hs_mem)).continuousWithinAt

theorem measurable_collapseVar {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) :
    Measurable (collapseVar n α) := by
  refine measurable_of_countable_not_continuousAt ?_
  refine (Set.countable_range fun i : ℕ ↦ (i : ℝ) / n).mono fun s hs ↦ ?_
  by_contra hs_not
  apply hs
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact (continuousOn_collapseVar_Iio_zero hn hα_lo).continuousAt (isOpen_Iio.mem_nhds hs0)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let i : ℕ := Nat.floor ((n : ℝ) * s)
    have hne : s ≠ (i : ℝ) / n := fun h ↦ hs_not ⟨i, h.symm⟩
    have hlo : (i : ℝ) / n ≤ s :=
      (div_le_iff₀ hn_pos).mpr ((Nat.floor_le (mul_nonneg hn_pos.le hs0)).trans_eq (mul_comm _ _))
    have hhi : s < ((i + 1 : ℕ) : ℝ) / n := by
      rw [lt_div_iff₀ hn_pos, mul_comm]
      push_cast
      exact Nat.lt_floor_add_one ((n : ℝ) * s)
    have hmem : s ∈ Ioo ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) :=
      ⟨lt_of_le_of_ne hlo hne.symm, hhi⟩
    exact ((continuousOn_collapseVar_cell hn hα_lo i).mono Ioo_subset_Ico_self).continuousAt
      (isOpen_Ioo.mem_nhds hmem)

private lemma intervalIntegrable_collapseVar_cell {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (i : ℕ) :
    IntervalIntegrable (collapseVar n α) volume ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) := by
  have hle : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n := by gcongr; exact Nat.le_succ i
  exact intervalIntegrable_congr_Ioo_of_le hle
    ((continuousOn_collapseVarCellFormula hn hα_lo i).intervalIntegrable_of_Icc hle)
    fun _ hs ↦ collapseVar_eq_cellFormula hn hα_lo (Ioo_subset_Ico_self hs)

theorem intervalIntegrable_collapseVar {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (collapseVar n α) volume a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_int : ∀ K : ℕ, IntervalIntegrable (collapseVar n α) volume 0 ((K : ℝ) / n) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      exact ih.trans (intervalIntegrable_collapseVar_cell hn hα_lo k)
  let K : ℕ := Nat.ceil ((n : ℝ) * b)
  have hb_le : b ≤ (K : ℝ) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact Nat.le_ceil ((n : ℝ) * b)
  have hsub : uIcc a b ⊆ uIcc 0 ((K : ℝ) / n) := by
    rw [uIcc_of_le hab, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc ha hb_le
  exact (hK_int K).mono_set hsub

/-! ### 3. Exact cell average identity and uniform convergence -/

private lemma mul_integral_etaCell_eq {n : ℕ} (hn : 0 < n) (j : ℕ) (f : ℝ → ℝ) :
    (n : ℝ) * ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f ((n : ℝ) * s + -(j : ℝ)) =
      ∫ y in (0 : ℝ)..1, f y := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (j : ℝ) / n)
    (b := ((j + 1 : ℕ) : ℝ) / n) (f := f) (c := (n : ℝ)) (d := -(j : ℝ))
  rwa [mul_div_cancel₀ _ hn_ne, add_neg_cancel, show (n : ℝ) * (((j + 1 : ℕ) : ℝ) / n) +
    -(j : ℝ) = 1 by rw [mul_div_cancel₀ _ hn_ne]; push_cast; ring] at hsub

theorem collapseVar_cell_integral {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (i : ℕ) :
    (n : ℝ) * ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), collapseVar n α s =
      1 / ((2 * α + 1) * (2 * α + 2)) + ∑ k ∈ Finset.range i, kappa2TrueTerm α k := by
  have hle : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n := by gcongr; exact Nat.le_succ i
  rw [intervalIntegral_congr_Ioo_of_le hle fun _ hs ↦
    collapseVar_eq_cellFormula hn hα_lo (Ioo_subset_Ico_self hs)]
  let F : ℝ → ℝ := fun y ↦ y ^ (2 * α + 1) / (2 * α + 1) +
    ∑ k ∈ Finset.range i, ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2
  have hF_eq : ∀ s : ℝ, collapseVarCellFormula n α i s = F ((n : ℝ) * s + -(i : ℝ)) := by
    intro s
    simp only [collapseVarCellFormula, F, ← sub_eq_add_neg]
  simp_rw [hF_eq, mul_integral_etaCell_eq hn i F]
  have hrpow_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (2 * α + 1) / (2 * α + 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * α + 1)).div_const _
  have hsum_int : ∀ k ∈ Finset.range i, IntervalIntegrable
      (fun y : ℝ ↦ ∫ z in (0 : ℝ)..1,
        ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) volume 0 1 :=
    fun k _ ↦ (continuousOn_kappa2Term_inner hα_lo k).intervalIntegrable_of_Icc zero_le_one
  have hsum_int_all : IntervalIntegrable (fun y : ℝ ↦ ∑ k ∈ Finset.range i,
      ∫ z in (0 : ℝ)..1,
        ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) volume 0 1 := by
    have hpi : (fun y : ℝ ↦ ∑ k ∈ Finset.range i, ∫ z in (0 : ℝ)..1,
        ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) =
        ∑ k ∈ Finset.range i, fun y : ℝ ↦ ∫ z in (0 : ℝ)..1,
          ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by
      ext y; simp
    rw [hpi]
    exact IntervalIntegrable.sum (Finset.range i) hsum_int
  change (∫ y in (0 : ℝ)..1, (y ^ (2 * α + 1) / (2 * α + 1) +
    ∑ k ∈ Finset.range i, ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2)) = _
  rw [intervalIntegral.integral_add hrpow_int hsum_int_all,
    intervalIntegral.integral_div,
    integral_rpow (Or.inl (by linarith : -1 < 2 * α + 1)),
    Real.one_rpow, Real.zero_rpow (by linarith : 2 * α + 1 + 1 ≠ 0), sub_zero,
    intervalIntegral.integral_finsetSum hsum_int]
  have hterm1 : (1 / (2 * α + 1 + 1)) / (2 * α + 1) = 1 / ((2 * α + 1) * (2 * α + 2)) := by
    have h1 : 2 * α + 1 ≠ 0 := by linarith
    have h2 : 2 * α + 2 ≠ 0 := by linarith
    rw [show 2 * α + 1 + 1 = 2 * α + 2 by ring]
    field_simp [h1, h2]
  rw [hterm1]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kappa2TrueTerm_def]

theorem tendsto_collapseVar_cellAvg {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    Tendsto
      (fun i : ℕ ↦ 1 / ((2 * α + 1) * (2 * α + 2)) + ∑ k ∈ Finset.range i, kappa2TrueTerm α k)
      atTop (𝓝 (kappa2TrueSq α)) := by
  rw [kappa2TrueSq_def]
  exact ((summable_kappa2TrueTerm hα_lo hα_hi).hasSum.tendsto_sum_nat).const_add _

private lemma abs_integral_sub_le_mul_length {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hM : ∀ s ∈ Icc a b, |f s| ≤ M) :
    |∫ s in a..b, f s| ≤ (b - a) * M := by
  have hle : |∫ s in a..b, f s| ≤ ∫ s in a..b, M := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    exact intervalIntegral.integral_mono_on hab hf.norm intervalIntegrable_const
      fun s hs ↦ by simpa only [Real.norm_eq_abs] using hM s hs
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]

theorem tendsto_sup_abs_integral_collapseVar_sub {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {T : ℝ} (hT : 0 ≤ T) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      |∫ s in a..b, (collapseVar n α s - kappa2TrueSq α)| < ε := by
  intro ε hε
  obtain ⟨C, hC_pos, hC_le⟩ := collapseVar_le hα_lo hα_hi
  have hk_nn : 0 ≤ kappa2TrueSq α := (kappa2TrueSq_pos hα_lo).le
  let M : ℝ := C + kappa2TrueSq α
  have hM_pos : 0 < M := by positivity
  let cellAvg : ℕ → ℝ := fun i ↦
    1 / ((2 * α + 1) * (2 * α + 2)) + ∑ k ∈ Finset.range i, kappa2TrueTerm α k
  let T₁ : ℝ := T + 1
  have hT₁_pos : 0 < T₁ := by linarith
  let η : ℝ := ε / (3 * T₁)
  have hη_pos : 0 < η := by positivity
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp (tendsto_collapseVar_cellAvg hα_lo hα_hi) η hη_pos
  let N : ℕ := max 1 (Nat.ceil (3 * ((I : ℝ) + 2) * M / ε))
  refine ⟨N, fun n hn a b ha hab hbT ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hN_bound : ((I : ℝ) + 2) * M / (n : ℝ) ≤ ε / 3 := by
    have hceil : 3 * ((I : ℝ) + 2) * M / ε ≤ (n : ℝ) := by
      have h1 : (Nat.ceil (3 * ((I : ℝ) + 2) * M / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right 1 _).trans hn
      exact (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hn_pos]
    have h2 := mul_le_mul_of_nonneg_right hceil (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 3))
    calc ((I : ℝ) + 2) * M = (3 * ((I : ℝ) + 2) * M / ε) * (ε / 3) := by
          field_simp [hε.ne']
      _ ≤ (n : ℝ) * (ε / 3) := h2
      _ = ε / 3 * (n : ℝ) := mul_comm _ _
  have hbd_f : ∀ s : ℝ, 0 ≤ s → |collapseVar n α s - kappa2TrueSq α| ≤ M := fun s hs ↦
    abs_le.mpr ⟨by linarith [collapseVar_nonneg n α hs], by linarith [hC_le n hn1 s hs]⟩
  have hint_ab : IntervalIntegrable (fun s ↦ collapseVar n α s - kappa2TrueSq α) volume a b :=
    (intervalIntegrable_collapseVar hn1 hα_lo ha hab).sub intervalIntegrable_const
  let i₀ : ℕ := Nat.ceil ((n : ℝ) * a)
  let i₁ : ℕ := Nat.floor ((n : ℝ) * b)
  have ha_le_i₀ : a ≤ (i₀ : ℝ) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm]; exact Nat.le_ceil ((n : ℝ) * a)
  have hi₀_lt_a : (i₀ : ℝ) / n - a < 1 / n := by
    have hceil : (i₀ : ℝ) < (n : ℝ) * a + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hn_pos.le ha)
    calc (i₀ : ℝ) / n - a
        < ((n : ℝ) * a + 1) / n - a :=
          sub_lt_sub_right (div_lt_div_of_pos_right hceil hn_pos) a
      _ = 1 / n := by field_simp [hn_pos.ne']; ring
  have hi₁_le_b : (i₁ : ℝ) / n ≤ b := by
    rw [div_le_iff₀ hn_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hn_pos.le (ha.trans hab))
  have hb_lt_i₁ : b - (i₁ : ℝ) / n < 1 / n := by
    have hfl : (n : ℝ) * b < (i₁ : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * b)
    have hb_lt : b < ((i₁ : ℝ) + 1) / n := by
      rw [lt_div_iff₀ hn_pos, mul_comm]
      exact hfl
    calc b - (i₁ : ℝ) / n
        < ((i₁ : ℝ) + 1) / n - (i₁ : ℝ) / n := sub_lt_sub_right hb_lt _
      _ = 1 / n := by ring
  by_cases hi : i₁ ≤ i₀
  · have hba_le : b - a ≤ 2 / (n : ℝ) := by
      have hi_cast : (i₁ : ℝ) ≤ (i₀ : ℝ) := Nat.cast_le.mpr hi
      have hi_div : (i₁ : ℝ) / n ≤ (i₀ : ℝ) / n := div_le_div_of_nonneg_right hi_cast hn_pos.le
      have h2n : (1 : ℝ) / n + 1 / n = 2 / n := by ring
      linarith [h2n]
    have h1 := abs_integral_sub_le_mul_length hab hint_ab fun s hs ↦ hbd_f s (ha.trans hs.1)
    have h2 : (b - a) * M ≤ 2 * M / (n : ℝ) := by
      calc (b - a) * M ≤ (2 / (n : ℝ)) * M := mul_le_mul_of_nonneg_right hba_le hM_pos.le
        _ = 2 * M / (n : ℝ) := by ring
    have h3 : 2 * M / (n : ℝ) ≤ ((I : ℝ) + 2) * M / (n : ℝ) := by
      have hI2 : (2 : ℝ) ≤ (I : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg I)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI2 hM_pos.le) hn_pos.le
    linarith
  · push Not at hi
    have h_i₀_i₁ : (i₀ : ℝ) / n ≤ (i₁ : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) hn_pos.le
    have hint_0_b :
        IntervalIntegrable (fun s ↦ collapseVar n α s - kappa2TrueSq α) volume 0 b :=
      (intervalIntegrable_collapseVar hn1 hα_lo le_rfl (ha.trans hab)).sub
        intervalIntegrable_const
    have hmem_a : a ∈ Set.uIcc 0 b := Set.mem_uIcc.mpr (Or.inl ⟨ha, hab⟩)
    have hmem_i₀ : (i₀ : ℝ) / n ∈ Set.uIcc 0 b :=
      Set.mem_uIcc.mpr (Or.inl ⟨by positivity, h_i₀_i₁.trans hi₁_le_b⟩)
    have hmem_i₁ : (i₁ : ℝ) / n ∈ Set.uIcc 0 b :=
      Set.mem_uIcc.mpr (Or.inl ⟨by positivity, hi₁_le_b⟩)
    have hmem_b : b ∈ Set.uIcc 0 b := Set.right_mem_uIcc
    have hint_a_i₀ := hint_0_b.mono_set (uIcc_subset_uIcc hmem_a hmem_i₀)
    have hint_i₀_i₁ := hint_0_b.mono_set (uIcc_subset_uIcc hmem_i₀ hmem_i₁)
    have hint_i₁_b := hint_0_b.mono_set (uIcc_subset_uIcc hmem_i₁ hmem_b)
    have hsplit : ∫ s in a..b, (collapseVar n α s - kappa2TrueSq α) =
        (∫ s in a..((i₀ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)) +
        (∫ s in ((i₀ : ℝ) / n)..((i₁ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)) +
        (∫ s in ((i₁ : ℝ) / n)..b, (collapseVar n α s - kappa2TrueSq α)) := by
      have h12 := (intervalIntegral.integral_add_adjacent_intervals hint_a_i₀ hint_i₀_i₁).symm
      have h123 :=
        (intervalIntegral.integral_add_adjacent_intervals (hint_a_i₀.trans hint_i₀_i₁) hint_i₁_b)
      rw [← h123, h12]
    have h_left : |∫ s in a..((i₀ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)| ≤
        M / (n : ℝ) := by
      have h1 := abs_integral_sub_le_mul_length ha_le_i₀ hint_a_i₀
        fun s hs ↦ hbd_f s (ha.trans hs.1)
      have h2 : ((i₀ : ℝ) / n - a) * M ≤ (1 / (n : ℝ)) * M :=
        mul_le_mul_of_nonneg_right hi₀_lt_a.le hM_pos.le
      exact h1.trans (h2.trans_eq (by ring))
    have h_right : |∫ s in ((i₁ : ℝ) / n)..b, (collapseVar n α s - kappa2TrueSq α)| ≤
        M / (n : ℝ) := by
      have h1 := abs_integral_sub_le_mul_length hi₁_le_b hint_i₁_b
        fun s hs ↦ hbd_f s (le_trans (by positivity) hs.1)
      have h2 : (b - (i₁ : ℝ) / n) * M ≤ (1 / (n : ℝ)) * M :=
        mul_le_mul_of_nonneg_right hb_lt_i₁.le hM_pos.le
      exact h1.trans (h2.trans_eq (by ring))
    have h_mid_sum :
        ∫ s in ((i₀ : ℝ) / n)..((i₁ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α) =
          ∑ k ∈ Finset.range (i₁ - i₀),
            ∫ s in (((i₀ + k : ℕ) : ℝ) / n)..(((i₀ + k + 1 : ℕ) : ℝ) / n),
              (collapseVar n α s - kappa2TrueSq α) := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun s ↦ collapseVar n α s - kappa2TrueSq α)
        (a := fun k : ℕ ↦ ((i₀ + k : ℕ) : ℝ) / n) (n := i₁ - i₀) fun k hk ↦ by
          have hk1 : i₀ + k ≤ i₁ := by omega
          have hk2 : i₀ + (k + 1) ≤ i₁ := by omega
          have hm1 : ((i₀ + k : ℕ) : ℝ) / n ∈ Set.uIcc 0 b :=
            Set.mem_uIcc.mpr (Or.inl ⟨by positivity,
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk1) hn_pos.le).trans hi₁_le_b⟩)
          have hm2 : ((i₀ + (k + 1) : ℕ) : ℝ) / n ∈ Set.uIcc 0 b :=
            Set.mem_uIcc.mpr (Or.inl ⟨by positivity,
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk2) hn_pos.le).trans hi₁_le_b⟩)
          exact hint_0_b.mono_set (uIcc_subset_uIcc hm1 hm2)
      simp only [Nat.add_zero] at hsum
      have hi1_eq : i₀ + (i₁ - i₀) = i₁ := Nat.add_sub_of_le hi.le
      rw [hi1_eq] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show i₀ + (k + 1) = i₀ + k + 1 by omega]
    have h_cell_eq : ∀ i : ℕ,
        ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), (collapseVar n α s - kappa2TrueSq α) =
          (n : ℝ)⁻¹ * (cellAvg i - kappa2TrueSq α) := fun i ↦ by
      have hi_int := intervalIntegrable_collapseVar_cell hn1 hα_lo i
      rw [intervalIntegral.integral_sub hi_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hlen : (((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n) = (n : ℝ)⁻¹ := by
        push_cast; field_simp [hn_pos.ne']; ring
      have hcell : ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), collapseVar n α s =
          (n : ℝ)⁻¹ * cellAvg i := by
        have h := collapseVar_cell_integral hn1 hα_lo i
        calc ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), collapseVar n α s
            = (n : ℝ)⁻¹ * ((n : ℝ) *
                ∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), collapseVar n α s) := by
              rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
          _ = (n : ℝ)⁻¹ * cellAvg i := by rw [h]
      rw [hcell, hlen]; ring
    have h_cell_bd : ∀ i : ℕ,
        |∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)| ≤
          M / (n : ℝ) := fun i ↦ by
      have hi_le : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n := by gcongr; exact Nat.le_succ i
      have hi_int : IntervalIntegrable (fun s ↦ collapseVar n α s - kappa2TrueSq α) volume
          ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) :=
        (intervalIntegrable_collapseVar_cell hn1 hα_lo i).sub intervalIntegrable_const
      have h1 := abs_integral_sub_le_mul_length hi_le hi_int
        fun s hs ↦ hbd_f s (le_trans (by positivity) hs.1)
      have hlen : (((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n) = (n : ℝ)⁻¹ := by
        push_cast; field_simp [hn_pos.ne']; ring
      rw [hlen] at h1
      exact h1.trans_eq (by ring)
    have h_cell_η : ∀ i : ℕ, I ≤ i →
        |∫ s in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)| ≤
          (n : ℝ)⁻¹ * η := fun i hi_ge ↦ by
      rw [h_cell_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hdist := hI i hi_ge
      rw [Real.dist_eq] at hdist
      exact mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.mpr hn_pos.le)
    let S := Finset.range (i₁ - i₀)
    have h_mid_abs :
        |∫ s in ((i₀ : ℝ) / n)..((i₁ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)| ≤
          (I : ℝ) * M / (n : ℝ) + (i₁ : ℝ) * (n : ℝ)⁻¹ * η := by
      rw [h_mid_sum]
      refine (Finset.abs_sum_le_sum_abs _ S).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ i₀ + k < I)]
      have hlt_card : (S.filter fun k ↦ i₀ + k < I).card ≤ I := by
        have hsub : (S.filter fun k ↦ i₀ + k < I).image (fun k ↦ i₀ + k) ⊆ Finset.range I := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        have hinj : Set.InjOn (fun k : ℕ ↦ i₀ + k) (S.filter fun k ↦ i₀ + k < I) :=
          fun x _ y _ hxy ↦ add_left_cancel hxy
        calc (S.filter fun k ↦ i₀ + k < I).card
            = ((S.filter fun k ↦ i₀ + k < I).image (fun k ↦ i₀ + k)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range I).card := Finset.card_le_card hsub
          _ = I := Finset.card_range I
      have hsum1 : (∑ k ∈ S.filter (fun k ↦ i₀ + k < I),
          |∫ s in (((i₀ + k : ℕ) : ℝ) / n)..(((i₀ + k + 1 : ℕ) : ℝ) / n),
            (collapseVar n α s - kappa2TrueSq α)|) ≤ (I : ℝ) * M / (n : ℝ) := by
        calc ∑ k ∈ S.filter (fun k ↦ i₀ + k < I),
              |∫ s in (((i₀ + k : ℕ) : ℝ) / n)..(((i₀ + k + 1 : ℕ) : ℝ) / n),
                (collapseVar n α s - kappa2TrueSq α)|
            ≤ ∑ _ ∈ S.filter (fun k ↦ i₀ + k < I), M / (n : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ h_cell_bd (i₀ + k)
          _ = ((S.filter fun k ↦ i₀ + k < I).card : ℝ) * (M / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (I : ℝ) * (M / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt_card) (by positivity)
          _ = (I : ℝ) * M / (n : ℝ) := by ring
      have hge_card : (S.filter (fun k ↦ ¬i₀ + k < I)).card ≤ i₁ := by
        calc (S.filter (fun k ↦ ¬i₀ + k < I)).card
            ≤ S.card := Finset.card_filter_le _ _
          _ = i₁ - i₀ := Finset.card_range _
          _ ≤ i₁ := Nat.sub_le _ _
      have hsum2 : (∑ k ∈ S.filter (fun k ↦ ¬i₀ + k < I),
          |∫ s in (((i₀ + k : ℕ) : ℝ) / n)..(((i₀ + k + 1 : ℕ) : ℝ) / n),
            (collapseVar n α s - kappa2TrueSq α)|) ≤ (i₁ : ℝ) * (n : ℝ)⁻¹ * η := by
        calc ∑ k ∈ S.filter (fun k ↦ ¬i₀ + k < I),
              |∫ s in (((i₀ + k : ℕ) : ℝ) / n)..(((i₀ + k + 1 : ℕ) : ℝ) / n),
                (collapseVar n α s - kappa2TrueSq α)|
            ≤ ∑ _ ∈ S.filter (fun k ↦ ¬i₀ + k < I), (n : ℝ)⁻¹ * η :=
              Finset.sum_le_sum fun k hk ↦
                h_cell_η (i₀ + k) (not_lt.mp (Finset.mem_filter.mp hk).2)
          _ = ((S.filter (fun k ↦ ¬i₀ + k < I)).card : ℝ) * ((n : ℝ)⁻¹ * η) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (i₁ : ℝ) * ((n : ℝ)⁻¹ * η) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge_card) (by positivity)
          _ = (i₁ : ℝ) * (n : ℝ)⁻¹ * η := by ring
      exact add_le_add hsum1 hsum2
    have hi₁_η : (i₁ : ℝ) * (n : ℝ)⁻¹ * η < ε / 3 := by
      have hi₁_T : (i₁ : ℝ) * (n : ℝ)⁻¹ ≤ T := by
        simpa [div_eq_mul_inv] using hi₁_le_b.trans hbT
      have hT_T₁ : T < T₁ := by dsimp only [T₁]; linarith
      calc (i₁ : ℝ) * (n : ℝ)⁻¹ * η
          ≤ T * η := mul_le_mul_of_nonneg_right hi₁_T hη_pos.le
        _ < T₁ * η := mul_lt_mul_of_pos_right hT_T₁ hη_pos
        _ = ε / 3 := by dsimp only [η]; field_simp [hT₁_pos.ne']
    have htri : |∫ s in a..b, (collapseVar n α s - kappa2TrueSq α)| ≤
        |∫ s in a..((i₀ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)| +
        |∫ s in ((i₀ : ℝ) / n)..((i₁ : ℝ) / n), (collapseVar n α s - kappa2TrueSq α)| +
        |∫ s in ((i₁ : ℝ) / n)..b, (collapseVar n α s - kappa2TrueSq α)| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hM_sum : M / (n : ℝ) + (I : ℝ) * M / (n : ℝ) + M / (n : ℝ) =
        ((I : ℝ) + 2) * M / (n : ℝ) := by ring
    linarith [htri, h_left, h_mid_abs, h_right, hM_sum, hN_bound, hi₁_η]

/-! ### 4. Deterministic $L^1$ step-function approximation and singular product integrability -/

theorem exists_step_approx_of_integrableOn_continuousOn_Ico {u₀ : ℝ} (hu₀ : 0 ≤ u₀)
    {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Icc 0 u₀) volume)
    (hφ_cont : ContinuousOn φ (Ico 0 u₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a b c : Fin m → ℝ),
      (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ u₀) ∧
      ((∀ s ∈ Ico 0 u₀, 0 ≤ φ s) → ∀ j, 0 ≤ c j) ∧
      ∫ s in (0 : ℝ)..u₀, |φ s - ∑ j : Fin m, if a j < s ∧ s ≤ b j then c j else 0| < ε := by
  rcases eq_or_lt_of_le hu₀ with rfl | hu₀_pos
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun _ j ↦ j.elim0, ?_⟩
    simpa using hε
  · have hnorm_int : IntegrableOn (fun s ↦ |φ s|) (uIcc 0 u₀) volume := by
      rw [uIcc_of_le hu₀]
      exact hφ_int.norm
    have hprim := intervalIntegral.continuousOn_primitive_interval_left hnorm_int
    rw [uIcc_of_le hu₀] at hprim
    have hca : ContinuousWithinAt (fun x ↦ ∫ s in x..u₀, |φ s|) (Icc 0 u₀) u₀ :=
      hprim u₀ ⟨hu₀, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hca
    obtain ⟨δ, hδ_pos, hδ⟩ := hca (ε / 2) (half_pos hε)
    let u₁ : ℝ := u₀ - min (u₀ / 2) (δ / 2)
    have hu₁_pos : 0 < u₁ := by
      dsimp only [u₁]
      linarith [min_le_left (u₀ / 2) (δ / 2)]
    have hu₁_lt : u₁ < u₀ := by
      dsimp only [u₁]
      have hmin : 0 < min (u₀ / 2) (δ / 2) := lt_min (half_pos hu₀_pos) (half_pos hδ_pos)
      linarith
    have htail_lt : ∫ s in u₁..u₀, |φ s| < ε / 2 := by
      have hu₁_mem : u₁ ∈ Icc 0 u₀ := ⟨hu₁_pos.le, hu₁_lt.le⟩
      have hu₁_dist : dist u₁ u₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₁_lt)]
        dsimp only [u₁]
        linarith [min_le_right (u₀ / 2) (δ / 2)]
      have h := hδ hu₁_mem hu₁_dist
      rw [intervalIntegral.integral_same, Real.dist_eq, sub_zero,
        abs_of_nonneg (intervalIntegral.integral_nonneg hu₁_lt.le fun _ _ ↦ abs_nonneg _)] at h
      exact h
    have hφ_u₁ : ContinuousOn φ (Icc 0 u₁) :=
      hφ_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hu₁_lt⟩
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hφ_u₁
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨r, hr_pos, hr⟩ := huc (ε / (2 * u₁)) (div_pos hε (by positivity))
    let K : ℕ := Nat.ceil (u₁ / r) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    let h : ℝ := u₁ / K
    have hh_pos : 0 < h := div_pos hu₁_pos hK_pos_r
    have hh_lt_r : h < r := by
      dsimp only [h]
      rw [div_lt_iff₀ hK_pos_r]
      have hceil : u₁ / r ≤ (Nat.ceil (u₁ / r) : ℝ) := Nat.le_ceil _
      have hK_gt : u₁ / r < (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      calc u₁ = (u₁ / r) * r := by field_simp [hr_pos.ne']
        _ < (K : ℝ) * r := mul_lt_mul_of_pos_right hK_gt hr_pos
        _ = r * (K : ℝ) := mul_comm _ _
    let a : Fin K → ℝ := fun j ↦ (j : ℝ) * h
    let b : Fin K → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * h
    let c : Fin K → ℝ := fun j ↦ φ (a j)
    let S : ℝ → ℝ := fun s ↦ ∑ j : Fin K, if a j < s ∧ s ≤ b j then c j else 0
    have hb_u₁ : ∀ j : Fin K, b j ≤ u₁ := fun j ↦ by
      have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
      calc b j = ((j : ℕ) + 1 : ℝ) * h := by dsimp only [b]; push_cast; rfl
        _ ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hj1 hh_pos.le
        _ = u₁ := by dsimp only [h]; field_simp [hK_pos_r.ne']
    have hab_bound : ∀ j : Fin K, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ u₀ := fun j ↦ by
      have ha_nn : 0 ≤ a j := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      have hab_j : a j ≤ b j := by
        dsimp only [a, b]; push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
      exact ⟨ha_nn, hab_j, (hb_u₁ j).trans hu₁_lt.le⟩
    have hc_nn : (∀ s ∈ Ico 0 u₀, 0 ≤ φ s) → ∀ j : Fin K, 0 ≤ c j := fun hnn j ↦ by
      have ha_lt_u₁ : a j < u₁ := by
        have hjK : ((j : ℕ) : ℝ) < (K : ℝ) := Nat.cast_lt.mpr j.isLt
        calc a j = (j : ℝ) * h := rfl
          _ < (K : ℝ) * h := mul_lt_mul_of_pos_right hjK hh_pos
          _ = u₁ := by dsimp only [h]; field_simp [hK_pos_r.ne']
      exact hnn (a j) ⟨(hab_bound j).1, ha_lt_u₁.trans hu₁_lt⟩
    refine ⟨K, a, b, c, hab_bound, hc_nn, ?_⟩
    have hS_tail : ∀ s ∈ Ioc u₁ u₀, S s = 0 := fun s hs ↦ by
      dsimp only [S]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬(a j < s ∧ s ≤ b j) := fun hjs ↦
        (hs.1.trans_le (hjs.2.trans (hb_u₁ j))).false
      rw [ite_eq_right_iff.mpr (fun hc ↦ (hnot hc).elim)]
    have hS_head : ∀ s ∈ Ioc 0 u₁, |φ s - S s| ≤ ε / (2 * u₁) := fun s hs ↦ by
      have hs_div_pos : 0 < s / h := div_pos hs.1 hh_pos
      have hs_div_le : s / h ≤ (K : ℝ) := by
        rw [div_le_iff₀ hh_pos]
        calc s ≤ u₁ := hs.2
          _ = (K : ℝ) * h := by dsimp only [h]; field_simp [hK_pos_r.ne']
      let n₀ : ℕ := Nat.ceil (s / h)
      have hn₀_pos : 1 ≤ n₀ :=
        Nat.one_le_iff_ne_zero.mpr (mt Nat.ceil_eq_zero.mp hs_div_pos.not_ge)
      have hn₀_le : n₀ ≤ K := Nat.ceil_le.mpr hs_div_le
      let j₀ : Fin K := ⟨n₀ - 1, by omega⟩
      have hj₀_succ : (j₀ : ℕ) + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
      have hj₀_lo : a j₀ < s := by
        dsimp only [a]
        rw [← lt_div_iff₀ hh_pos]
        by_contra! hle
        have hceil : n₀ ≤ (j₀ : ℕ) := Nat.ceil_le.mpr hle
        omega
      have hj₀_hi : s ≤ b j₀ := by
        dsimp only [b]
        rw [← div_le_iff₀ hh_pos, hj₀_succ]
        exact Nat.le_ceil (s / h)
      have hS_eq : S s = c j₀ := by
        dsimp only [S]
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hj₀_lo, hj₀_hi⟩).elim]
        · intro j _ hj_ne
          refine ite_eq_right_iff.mpr fun hjs ↦ False.elim (hj_ne (Fin.ext ?_))
          by_contra! hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hle : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hlt
            have hbj_le : b j ≤ a j₀ := mul_le_mul_of_nonneg_right hle hh_pos.le
            linarith [hjs.2]
          · have hle : (((j₀ : ℕ) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
            have hbj₀_le : b j₀ ≤ a j := mul_le_mul_of_nonneg_right hle hh_pos.le
            linarith [hjs.1]
        · intro hj₀_mem
          exact (hj₀_mem (Finset.mem_univ j₀)).elim
      rw [hS_eq]
      dsimp only [c]
      have ha_mem : a j₀ ∈ Icc 0 u₁ :=
        ⟨(hab_bound j₀).1, (hab_bound j₀).2.1.trans (hb_u₁ j₀)⟩
      have hs_mem : s ∈ Icc 0 u₁ := ⟨hs.1.le, hs.2⟩
      have hdist : dist s (a j₀) < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hj₀_lo)]
        have hdiff : b j₀ - a j₀ = h := by
          dsimp only [a, b]; push_cast; ring
        linarith [hj₀_hi]
      exact (hr s hs_mem (a j₀) ha_mem hdist).le
    have hS_meas : Measurable S := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact measurable_const.ite (measurableSet_Ioi.inter measurableSet_Iic) measurable_const
    have hS_int : IntervalIntegrable S volume 0 u₀ := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀).mpr ?_
      let M_S : ℝ := ∑ j : Fin K, |c j|
      refine (integrableOn_const (C := M_S) (hs := by simp)).mono'
        hS_meas.aestronglyMeasurable ?_
      filter_upwards with s
      rw [Real.norm_eq_abs]
      dsimp only [S]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      split_ifs <;> simp [abs_nonneg]
    have hdiff_int : IntervalIntegrable (fun s ↦ |φ s - S s|) volume 0 u₀ := by
      have hφ_ivl : IntervalIntegrable φ volume 0 u₀ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀).mpr
          (hφ_int.mono_set Ioc_subset_Icc_self)
      exact (hφ_ivl.sub hS_int).abs
    have hmem_u₁ : u₁ ∈ Set.uIcc 0 u₀ := Set.mem_uIcc.mpr (Or.inl ⟨hu₁_pos.le, hu₁_lt.le⟩)
    have h1_int := hdiff_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem_u₁)
    have h2_int := hdiff_int.mono_set (uIcc_subset_uIcc hmem_u₁ Set.right_mem_uIcc)
    have hsplit : ∫ s in (0 : ℝ)..u₀, |φ s - S s| =
        (∫ s in (0 : ℝ)..u₁, |φ s - S s|) + (∫ s in u₁..u₀, |φ s - S s|) :=
      (intervalIntegral.integral_add_adjacent_intervals h1_int h2_int).symm
    have h1_le : ∫ s in (0 : ℝ)..u₁, |φ s - S s| ≤ ε / 2 := by
      rw [intervalIntegral.integral_of_le hu₁_pos.le]
      have hle_set : ∫ s in Ioc 0 u₁, |φ s - S s| ≤ ∫ s in Ioc 0 u₁, (ε / (2 * u₁)) := by
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁_pos.le).mp h1_int)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁_pos.le).mp intervalIntegrable_const)
          measurableSet_Ioc hS_head
      refine hle_set.trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hu₁_pos.le, sub_zero, smul_eq_mul]
      field_simp [hu₁_pos.ne']
    have h2_lt : ∫ s in u₁..u₀, |φ s - S s| < ε / 2 := by
      have heq : ∫ s in u₁..u₀, |φ s - S s| = ∫ s in u₁..u₀, |φ s| := by
        rw [intervalIntegral.integral_of_le hu₁_lt.le, intervalIntegral.integral_of_le hu₁_lt.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [hS_tail s hs, sub_zero]
      rw [heq]
      exact htail_lt
    linarith

theorem continuousOn_rpow_sub_mul_rpow_sub (α t₁ t₂ : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (t₁ - s) ^ α * (t₂ - s) ^ α) (Ico 0 (min t₁ t₂)) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ (t₁ - s) ^ α) (Ico 0 (min t₁ t₂)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2, min_le_left t₁ t₂])
  have h2 : ContinuousOn (fun s : ℝ ↦ (t₂ - s) ^ α) (Ico 0 (min t₁ t₂)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hs.2, min_le_right t₁ t₂])
  exact h1.mul h2

theorem integrableOn_rpow_sub_mul_rpow_sub {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    IntegrableOn (fun s : ℝ ↦ (t₁ - s) ^ α * (t₂ - s) ^ α) (Icc 0 (min t₁ t₂)) volume := by
  let u₀ : ℝ := min t₁ t₂
  have hu₀ : 0 ≤ u₀ := le_min ht₁ ht₂
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t₁ - s) ^ (2 * α)) volume 0 u₀ :=
    (TauCeti.intervalIntegrable_sub_rpow (by linarith : -1 < 2 * α) 0 t₁).mono_set
      (by rw [uIcc_of_le hu₀, uIcc_of_le ht₁]; exact Icc_subset_Icc le_rfl (min_le_left t₁ t₂))
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (2 * α)) volume 0 u₀ :=
    (TauCeti.intervalIntegrable_sub_rpow (by linarith : -1 < 2 * α) 0 t₂).mono_set
      (by rw [uIcc_of_le hu₀, uIcc_of_le ht₂]; exact Icc_subset_Icc le_rfl (min_le_right t₁ t₂))
  have hmaj : IntegrableOn (fun s : ℝ ↦ (t₁ - s) ^ (2 * α) + (t₂ - s) ^ (2 * α))
      (Icc 0 u₀) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀).mp (h1.add h2)
  have hmeas : Measurable (fun s : ℝ ↦ (t₁ - s) ^ α * (t₂ - s) ^ α) :=
    ((measurable_const.sub measurable_id).pow_const α).mul
      ((measurable_const.sub measurable_id).pow_const α)
  refine hmaj.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs1 : 0 ≤ t₁ - s := by linarith [hs.2, min_le_left t₁ t₂]
  have hs2 : 0 ≤ t₂ - s := by linarith [hs.2, min_le_right t₁ t₂]
  have hp1 : 0 ≤ (t₁ - s) ^ α := Real.rpow_nonneg hs1 _
  have hp2 : 0 ≤ (t₂ - s) ^ α := Real.rpow_nonneg hs2 _
  rw [Real.norm_of_nonneg (mul_nonneg hp1 hp2)]
  have hsq1 : ((t₁ - s) ^ α) ^ 2 = (t₁ - s) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs1, mul_comm α 2]
  have hsq2 : ((t₂ - s) ^ α) ^ 2 = (t₂ - s) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs2, mul_comm α 2]
  nlinarith [sq_nonneg ((t₁ - s) ^ α - (t₂ - s) ^ α)]

end

end

end Papers.arxiv_2203_02460
