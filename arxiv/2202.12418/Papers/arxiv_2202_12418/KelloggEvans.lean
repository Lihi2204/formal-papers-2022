module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12418.WienerCriterion

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Borel Measurability of Regular Sets and Kellogg–Evans-Type Theorem

This module builds on `Papers.arxiv_2202_12418.WienerCriterion` to establish the Borel
measurability of the inner $\alpha$-regular and inner $\alpha$-irregular point sets $A^r$ and
$A_I$, and the Kellogg–Evans-type theorem $c_\alpha(A \cap A_I) = 0$ on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms.

## Main declarations
* `Papers.arxiv_2202_12418.measurableSet_innerRieszRegularPoints`,
  `Papers.arxiv_2202_12418.measurableSet_innerRieszIrregularPoints`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_inter_innerRieszIrregularPoints_eq_zero`

## Source correspondence
* Section 3, line 451 (Borel measurability of $A^r$ and $A_I$):
  `measurableSet_innerRieszRegularPoints`, `measurableSet_innerRieszIrregularPoints`.
* Section 3, Eq. `\label{KE}` (Kellogg–Evans-type theorem):
  `innerRieszCapacity_inter_innerRieszIrregularPoints_eq_zero`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private noncomputable def denseSeqEuclidean (n : ℕ) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Classical.choose (TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n)))

private theorem denseRange_denseSeqEuclidean (n : ℕ) : DenseRange (denseSeqEuclidean n) :=
  Classical.choose_spec (TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n)))

private noncomputable def testBallMeasure (n k m : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.restrict (closedBall (denseSeqEuclidean n k) (((m : ℝ) + 1)⁻¹))

private theorem isRieszAdmissible_testBallMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (k m : ℕ) :
    IsRieszAdmissible n α (testBallMeasure n k m) :=
  (isFiniteRieszEnergy_volume_restrict_closedBall hα0 hαn
    (denseSeqEuclidean n k) (((m : ℝ) + 1)⁻¹)).isRieszAdmissible

private theorem lintegral_ball_rieszKernel_ratio_tendsto_zero {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {εy : Measure (EuclideanSpace ℝ (Fin n))} (hεy_univ : εy univ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (hy_zero : εy {y} = 0)
    (hball_eq : ∀ j : ℕ,
      (∫⁻ z in ball y ((1 / 4 : ℝ) ^ (j + 1)), rieszPotential n α εy z ∂volume) =
        ∫⁻ z in ball y ((1 / 4 : ℝ) ^ (j + 1)), rieszKernel n α y z ∂volume) :
    False := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hfin_ne : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  let κ : ℝ := α / (n : ℝ)
  have hκ0 : 0 < κ := div_pos hα0 hn_pos
  have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
  have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
  let Ctc : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ))
  have hCtc_top : Ctc ≠ ⊤ := ENNReal.ofReal_ne_top
  have htc_bound : ∀ (r : ℝ) (w : E),
      (∫⁻ z in ball y r, rieszKernel n α z w ∂volume) ≤ Ctc * volume (ball y r) ^ κ := by
    intro r w
    simp_rw [rieszKernel_comm n α _ w, rieszKernel_def, ← hexp]
    exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 measurableSet_ball w
  let ρ : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) ^ (j + 1)
  have hρ_pos : ∀ j : ℕ, 0 < ρ j := fun j ↦ by dsimp only [ρ]; positivity
  let v1 : ℝ≥0∞ := volume (ball (0 : E) 1)
  have hv1_pos : 0 < v1 := measure_ball_pos volume (0 : E) zero_lt_one
  have hv1_top : v1 < ⊤ := measure_ball_lt_top
  have hvol_ball : ∀ r : ℝ, 0 < r → volume (ball y r) = ENNReal.ofReal (r ^ n) * v1 := fun r hr ↦ by
    rw [Measure.addHaar_ball volume y hr.le, finrank_euclideanSpace_fin]
  let N : ℕ → E → ℝ≥0∞ := fun j w ↦ ∫⁻ z in ball y (ρ j), rieszKernel n α z w ∂volume
  let D : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ z in ball y (ρ j), rieszKernel n α y z ∂volume
  let Cden : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * v1
  have hCden_pos : 0 < Cden := ENNReal.mul_pos (by simp) hv1_pos.ne'
  have hCden_top : Cden ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv1_top.ne
  have hD_ge : ∀ j : ℕ, Cden * ENNReal.ofReal ((ρ j) ^ α) ≤ D j := fun j ↦ by
    have hrj := hρ_pos j
    let shell : Set E := ball y (ρ j) \ ball y (ρ j / 2)
    have hshell_sub : shell ⊆ ball y (ρ j) := sdiff_subset
    have hshell_vol : ENNReal.ofReal ((1 / 2 : ℝ) * (ρ j) ^ n) * v1 ≤ volume shell := by
      rw [measure_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, hvol_ball (ρ j) hrj, hvol_ball (ρ j / 2) (by linarith),
        ← ENNReal.sub_mul (fun _ _ ↦ hv1_top.ne)]
      refine mul_le_mul_left ?_ v1
      rw [← ENNReal.ofReal_sub _ (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_half : (ρ j / 2) ^ n = (1 / 2 : ℝ) ^ n * (ρ j) ^ n := by
        rw [div_eq_mul_inv, mul_comm (ρ j), mul_pow, one_div]
      have hhalf_le : (1 / 2 : ℝ) ^ n ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hn1).trans_eq (pow_one _)
      nlinarith [pow_pos hrj n]
    have hker_ge : ∀ z ∈ shell, ENNReal.ofReal ((ρ j) ^ (α - (n : ℝ))) ≤ rieszKernel n α y z := by
      intro z ⟨hz1, hz2⟩
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz1
      rw [mem_ball, dist_eq_norm] at hz2
      push Not at hz2
      have hne : y ≠ z := fun h ↦ by subst h; simp at hz2; linarith
      rw [rieszKernel_of_ne hne]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (norm_sub_pos_iff.mpr hne) hz1.le (sub_nonpos.mpr hαn.le))
    have hprod1 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((ρ j) ^ α) =
        ENNReal.ofReal ((ρ j) ^ (α - (n : ℝ))) *
          ENNReal.ofReal ((1 / 2 : ℝ) * (ρ j) ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (ρ j) n, ← mul_assoc, mul_comm ((ρ j) ^ (α - (n : ℝ))),
        mul_assoc, ← Real.rpow_add hrj, sub_add_cancel]
    calc Cden * ENNReal.ofReal ((ρ j) ^ α)
        = ENNReal.ofReal ((ρ j) ^ (α - (n : ℝ))) *
            (ENNReal.ofReal ((1 / 2 : ℝ) * (ρ j) ^ n) * v1) := by
          dsimp only [Cden]
          rw [mul_right_comm (ENNReal.ofReal (1 / 2)), hprod1]
          ac_rfl
      _ ≤ ENNReal.ofReal ((ρ j) ^ (α - (n : ℝ))) * volume shell :=
          mul_le_mul_of_nonneg_left hshell_vol zero_le
      _ = ∫⁻ _ in shell, ENNReal.ofReal ((ρ j) ^ (α - (n : ℝ))) ∂volume :=
          (setLIntegral_const shell _).symm
      _ ≤ ∫⁻ z in shell, rieszKernel n α y z ∂volume := setLIntegral_mono'
          (measurableSet_ball.diff measurableSet_ball) hker_ge
      _ ≤ D j := lintegral_mono_set hshell_sub
  let Cnum : ℝ≥0∞ := Ctc * v1 ^ κ
  have hCnum_top : Cnum ≠ ⊤ :=
    ENNReal.mul_ne_top hCtc_top (ENNReal.rpow_lt_top_of_nonneg hκ0.le hv1_top.ne).ne
  have hN_le : ∀ (j : ℕ) (w : E), N j w ≤ Cnum * ENNReal.ofReal ((ρ j) ^ α) := fun j w ↦ by
    have hrj := hρ_pos j
    calc N j w ≤ Ctc * volume (ball y (ρ j)) ^ κ := htc_bound (ρ j) w
      _ = Ctc * (ENNReal.ofReal ((ρ j) ^ n) * v1) ^ κ := by rw [hvol_ball (ρ j) hrj]
      _ = Cnum * ENNReal.ofReal ((ρ j) ^ α) := by
          dsimp only [Cnum]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hκ0.le,
            ENNReal.ofReal_rpow_of_pos (pow_pos hrj n), ← Real.rpow_natCast (ρ j) n,
            ← Real.rpow_mul hrj.le]
          have hmul : (n : ℝ) * κ = α := by
            dsimp only [κ]; exact mul_div_cancel₀ α hn_pos.ne'
          rw [hmul]; ac_rfl
  have hD_pos : ∀ j : ℕ, 0 < D j := fun j ↦
    (ENNReal.mul_pos hCden_pos.ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hρ_pos j) α)).ne').trans_le (hD_ge j)
  have hD_top : ∀ j : ℕ, D j ≠ ⊤ := fun j ↦ by
    have hDy : D j = N j y := lintegral_congr fun z ↦ rieszKernel_comm n α y z
    rw [hDy]
    exact ((hN_le j y).trans_lt (ENNReal.mul_lt_top hCnum_top.lt_top ENNReal.ofReal_lt_top)).ne
  let Mdom : ℝ≥0∞ := Cnum / Cden
  have hMdom_top : Mdom ≠ ⊤ := ENNReal.div_ne_top hCnum_top hCden_pos.ne'
  have hratio_le : ∀ (j : ℕ) (w : E), N j w / D j ≤ Mdom := fun j w ↦ by
    have hrj_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ρ j) ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hρ_pos j) α)
    have hrj_top : ENNReal.ofReal ((ρ j) ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc N j w / D j
        ≤ (Cnum * ENNReal.ofReal ((ρ j) ^ α)) / (Cden * ENNReal.ofReal ((ρ j) ^ α)) :=
          ENNReal.div_le_div (hN_le j w) (hD_ge j)
      _ = Mdom := ENNReal.mul_div_mul_right Cnum Cden hrj_pos.ne' hrj_top
  have hne_ae : ∀ᵐ w ∂εy, w ≠ y := ae_iff.mpr (by simpa [ne_eq, Decidable.not_not] using hy_zero)
  have hratio_pt : ∀ᵐ w ∂εy, Tendsto (fun j : ℕ ↦ N j w / D j) atTop (𝓝 0) := by
    filter_upwards [hne_ae] with w hw
    have hwy : w ≠ y := hw
    have hdist_pos : 0 < ‖w - y‖ := norm_sub_pos_iff.mpr hwy
    let Cw : ℝ≥0∞ := (ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ))) * v1) / Cden
    have hCw_top : Cw ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv1_top.ne) hCden_pos.ne'
    have hρ_lim : Tendsto ρ atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) |>.comp
        (tendsto_add_atTop_nat 1)
    have hev_small : ∀ᶠ j in atTop, ρ j ≤ ‖w - y‖ / 2 :=
      hρ_lim.eventually (ge_mem_nhds (by positivity))
    have hlim_zero : Tendsto (fun j : ℕ ↦ Cw * ENNReal.ofReal ((ρ j) ^ ((n : ℝ) - α)))
        atTop (𝓝 0) := by
      have hpow0_real : Tendsto (fun j : ℕ ↦ (ρ j) ^ ((n : ℝ) - α)) atTop (𝓝 0) := by
        have hcomp :=
          (Real.continuous_rpow_const (sub_nonneg.mpr hαn.le)).continuousAt.tendsto.comp hρ_lim
        rw [Real.zero_rpow (sub_ne_zero.mpr hαn.ne')] at hcomp
        exact hcomp
      have hpow0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((ρ j) ^ ((n : ℝ) - α))) atTop (𝓝 0) := by
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hpow0_real
        rw [ENNReal.ofReal_zero] at hcomp
        exact hcomp
      simpa using ENNReal.Tendsto.const_mul hpow0 (Or.inr hCw_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hev_small] with j hj
    have hrj := hρ_pos j
    have hNj_far : N j w ≤ ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ)) * (ρ j) ^ n) * v1 := by
      have hker_far : ∀ z ∈ ball y (ρ j),
          rieszKernel n α z w ≤ ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ))) := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        have hzw_ge : ‖w - y‖ / 2 ≤ ‖z - w‖ := by
          have htri : ‖w - y‖ ≤ ‖w - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          rw [norm_sub_rev w z] at htri
          linarith
        have hzw_ne : z ≠ w := fun h ↦ by subst h; simp at hzw_ge; linarith
        rw [rieszKernel_of_ne hzw_ne]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
          (by positivity) hzw_ge (sub_nonpos.mpr hαn.le))
      calc N j w
          ≤ ∫⁻ _ in ball y (ρ j), ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ))) ∂volume :=
            setLIntegral_mono' measurableSet_ball hker_far
        _ = ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ))) * volume (ball y (ρ j)) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ)) * (ρ j) ^ n) * v1 := by
            rw [hvol_ball (ρ j) hrj, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    calc N j w / D j
        ≤ (ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ)) * (ρ j) ^ n) * v1) /
            (Cden * ENNReal.ofReal ((ρ j) ^ α)) :=
          ENNReal.div_le_div hNj_far (hD_ge j)
      _ = Cw * ENNReal.ofReal ((ρ j) ^ ((n : ℝ) - α)) := by
          have hrj_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ρ j) ^ α) :=
            ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hrj α)
          have hrj_top : ENNReal.ofReal ((ρ j) ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
          have hprod2 : ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ)) * (ρ j) ^ n) =
              ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ))) *
                ENNReal.ofReal ((ρ j) ^ ((n : ℝ) - α)) * ENNReal.ofReal ((ρ j) ^ α) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← Real.rpow_natCast (ρ j) n, mul_assoc, ← Real.rpow_add hrj, sub_add_cancel]
          have hsplit : ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ)) * (ρ j) ^ n) * v1 =
              (ENNReal.ofReal ((‖w - y‖ / 2) ^ (α - (n : ℝ))) * v1 *
                ENNReal.ofReal ((ρ j) ^ ((n : ℝ) - α))) * ENNReal.ofReal ((ρ j) ^ α) := by
            rw [hprod2]; ac_rfl
          rw [hsplit, ENNReal.mul_div_mul_right _ _ hrj_pos.ne' hrj_top]
          dsimp only [Cw]
          simp only [ENNReal.div_eq_inv_mul]
          ac_rfl
  have hmeas_ratio : ∀ j : ℕ, Measurable (fun w : E ↦ N j w / D j) := fun j ↦
    ((measurable_rieszKernel n α).lintegral_prod_left').div_const (D j)
  have hdct := tendsto_lintegral_of_dominated_convergence (μ := εy) (fun _ ↦ Mdom) hmeas_ratio
    (fun j ↦ Eventually.of_forall fun w ↦ hratio_le j w)
    (by
      rw [lintegral_const]
      exact (ENNReal.mul_lt_top hMdom_top.lt_top (hεy_univ.trans_lt ENNReal.one_lt_top)).ne)
    hratio_pt
  have : IsFiniteMeasure εy := ⟨hεy_univ.trans_lt ENNReal.one_lt_top⟩
  have hint_one : ∀ j : ℕ, (∫⁻ w, N j w / D j ∂εy) = 1 := fun j ↦ by
    have hswap : (∫⁻ w, N j w ∂εy) = D j := by
      calc (∫⁻ w, N j w ∂εy)
          = ∫⁻ z in ball y (ρ j), (∫⁻ w, rieszKernel n α z w ∂εy) ∂volume :=
            (lintegral_lintegral_swap (measurable_rieszKernel n α).aemeasurable).symm
        _ = ∫⁻ z in ball y (ρ j), rieszPotential n α εy z ∂volume := rfl
        _ = D j := hball_eq j
    calc (∫⁻ w, N j w / D j ∂εy)
        = ∫⁻ w, (D j)⁻¹ * N j w ∂εy := by simp_rw [ENNReal.div_eq_inv_mul]
      _ = (D j)⁻¹ * ∫⁻ w, N j w ∂εy :=
          lintegral_const_mul _ ((measurable_rieszKernel n α).lintegral_prod_left')
      _ = (D j)⁻¹ * D j := by rw [hswap]
      _ = 1 := ENNReal.inv_mul_cancel (hD_pos j).ne' (hD_top j)
  simp only [lintegral_zero] at hdct
  exact zero_ne_one
    (tendsto_nhds_unique hdct (tendsto_const_nhds.congr fun j ↦ (hint_one j).symm))

private theorem mem_innerRieszRegularPoints_iff_forall_testBallMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ innerRieszRegularPoints n α A ↔
      ∀ k m : ℕ,
        rieszPotential n α (innerRieszBalayage n α A (testBallMeasure n k m)) y =
          rieszPotential n α (testBallMeasure n k m) y := by
  refine ⟨fun hy k m ↦ (mem_innerRieszRegularPoints_iff_forall_rieszPotential_eq hα0 hα2 hαn A y).mp
    hy _ (isRieszAdmissible_testBallMeasure hα0 hαn k m), fun hall ↦ ?_⟩
  by_contra hy_nreg
  let E := EuclideanSpace ℝ (Fin n)
  let εy : Measure E := innerHarmonicMeasure n α A y
  have hεy_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y
  have := hεy_adm.isLocallyFiniteMeasure
  have hεy_univ : εy univ ≤ 1 := measure_univ_innerHarmonicMeasure_le hα0 hα2 hαn A y
  have hy_zero : εy {y} = 0 :=
    innerHarmonicMeasure_singleton_eq_zero_of_not_isInnerRieszRegular hα0 hα2 hαn A y hy_nreg
  obtain ⟨k, hk⟩ := (denseRange_denseSeqEuclidean n).exists_mem_open isOpen_ball
    ⟨y, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
  let B0 : Set E := closedBall (denseSeqEuclidean n k) (((0 : ℕ) : ℝ) + 1)⁻¹
  have hball_B0 : ball y (1 / 2) ⊆ B0 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm] at hk
    dsimp only [B0]; rw [mem_closedBall, dist_eq_norm]
    calc ‖z - denseSeqEuclidean n k‖
        ≤ ‖z - y‖ + ‖y - denseSeqEuclidean n k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖z - y‖ + ‖denseSeqEuclidean n k - y‖ := by rw [norm_sub_rev y]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hz.le hk.le
      _ = (((0 : ℕ) : ℝ) + 1)⁻¹ := by norm_num
  have hB0_ball2 : B0 ⊆ ball y 2 := by
    intro z hz
    dsimp only [B0] at hz; rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm] at hk ⊢
    calc ‖z - y‖
        ≤ ‖z - denseSeqEuclidean n k‖ + ‖denseSeqEuclidean n k - y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (((0 : ℕ) : ℝ) + 1)⁻¹ + 1 / 2 := add_le_add hz hk.le
      _ < 2 := by norm_num
  have hrec0 := rieszMutualEnergy_innerRieszBalayage_comm hα0 hα2 hαn A
    (isRieszAdmissible_testBallMeasure hα0 hαn k 0) (isRieszAdmissible_dirac hα0 hαn y)
  have := (isRieszAdmissible_testBallMeasure hα0 hαn k 0).isLocallyFiniteMeasure
  have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A
    (isRieszAdmissible_testBallMeasure hα0 hαn k 0)).isLocallyFiniteMeasure
  rw [← innerHarmonicMeasure_def, rieszMutualEnergy_comm _ (Measure.dirac y),
    rieszMutualEnergy_def, lintegral_dirac' _ (measurable_rieszPotential n α _),
    hall k 0, rieszPotential_def, rieszMutualEnergy_def] at hrec0
  have hint_B0_eq : (∫⁻ z in B0, rieszPotential n α εy z ∂volume) =
      ∫⁻ z in B0, rieszKernel n α y z ∂volume := by
    simpa only [testBallMeasure, Measure.restrict_apply_univ] using hrec0.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  let κ : ℝ := α / (n : ℝ)
  have hκ0 : 0 < κ := div_pos hα0 hn_pos
  have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
  have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
  let Ctc : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ))
  have hint_B0_lt : (∫⁻ z in B0, rieszKernel n α y z ∂volume) < ⊤ := by
    calc (∫⁻ z in B0, rieszKernel n α y z ∂volume)
        ≤ ∫⁻ z in ball y 2, rieszKernel n α y z ∂volume := lintegral_mono_set hB0_ball2
      _ = ∫⁻ z in ball y 2, rieszKernel n α z y ∂volume := by
          simp_rw [rieszKernel_comm n α y]
      _ ≤ Ctc * volume (ball y 2) ^ κ := by
          simp_rw [rieszKernel_comm n α _ y, rieszKernel_def, ← hexp]
          exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 measurableSet_ball y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hκ0.le measure_ball_lt_top.ne)
  have hle_B0 : ∀ᵐ z ∂(volume.restrict B0),
      rieszPotential n α εy z ≤ rieszKernel n α y z :=
    Eventually.of_forall fun z ↦
      (rieszPotential_innerHarmonicMeasure_le hα0 hα2 hαn A y z).trans_eq
        (rieszKernel_comm n α z y)
  have hint_pot_lt : (∫⁻ z in B0, rieszPotential n α εy z ∂volume) < ⊤ :=
    (lintegral_mono_ae hle_B0).trans_lt hint_B0_lt
  have hae_B0 : ∀ᵐ z ∂(volume.restrict B0),
      rieszPotential n α εy z = rieszKernel n α y z :=
    ae_eq_of_ae_le_of_lintegral_le hle_B0 hint_pot_lt.ne
      ((measurable_rieszKernel n α).comp (measurable_prodMk_left (x := y))).aemeasurable
      hint_B0_eq.ge
  refine lintegral_ball_rieszKernel_ratio_tendsto_zero hα0 hαn hεy_univ y hy_zero fun j ↦ ?_
  have hρ_lt : (1 / 4 : ℝ) ^ (j + 1) < 1 / 2 := by
    calc (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos j)
      _ < 1 / 2 := by norm_num
  have hball_sub : ball y ((1 / 4 : ℝ) ^ (j + 1)) ⊆ B0 :=
    (Metric.ball_subset_ball hρ_lt.le).trans hball_B0
  exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hball_sub hae_B0)

/-- For any $A \subseteq \mathbb{R}^n$, the set $A^r$ of inner $\alpha$-regular points for $A$ is
Borel measurable (Section 3, line 451). -/
theorem measurableSet_innerRieszRegularPoints {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (innerRieszRegularPoints n α A) := by
  have heq : innerRieszRegularPoints n α A =
      ⋂ k : ℕ, ⋂ m : ℕ,
        {y | rieszPotential n α (innerRieszBalayage n α A (testBallMeasure n k m)) y =
          rieszPotential n α (testBallMeasure n k m) y} := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    exact mem_innerRieszRegularPoints_iff_forall_testBallMeasure hα0 hα2 hαn A y
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun m ↦
    measurableSet_eq_fun (measurable_rieszPotential n α _) (measurable_rieszPotential n α _)

/-- For any $A \subseteq \mathbb{R}^n$, the set $A_I = \overline{A} \setminus A^r$ of inner
$\alpha$-irregular points for $A$ is Borel measurable (Section 3, line 451). -/
theorem measurableSet_innerRieszIrregularPoints {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (innerRieszIrregularPoints n α A) :=
  isClosed_closure.measurableSet.diff (measurableSet_innerRieszRegularPoints hα0 hα2 hαn A)

/-- **Kellogg–Evans-type theorem** (Section 3, Eq. `\label{KE}`): for $0 < \alpha \le 2$,
$\alpha < n$, and any subset $A \subseteq \mathbb{R}^n$, the set $A \cap A_I$ of inner
$\alpha$-irregular points belonging to $A$ has zero inner $\alpha$-Riesz capacity:
$c_\alpha(A \cap A_I) = 0$. -/
theorem innerRieszCapacity_inter_innerRieszIrregularPoints_eq_zero {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α (A ∩ innerRieszIrregularPoints n α A) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Bi : ℕ → Set E := fun i ↦
    {y | rieszPotential n α
        (innerRieszBalayage n α A (testBallMeasure n (Nat.unpair i).1 (Nat.unpair i).2)) y ≠
      rieszPotential n α (testBallMeasure n (Nat.unpair i).1 (Nat.unpair i).2) y}
  have hBi_meas : ∀ i : ℕ, MeasurableSet (Bi i) := fun i ↦
    (measurableSet_eq_fun (measurable_rieszPotential n α _)
      (measurable_rieszPotential n α _)).compl
  have hBi_cap : ∀ i : ℕ, innerRieszCapacity n α (A ∩ Bi i) = 0 := fun i ↦
    nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn A
      (isRieszAdmissible_testBallMeasure hα0 hαn (Nat.unpair i).1 (Nat.unpair i).2)
  have hsub : A ∩ innerRieszIrregularPoints n α A ⊆ ⋃ i : ℕ, A ∩ Bi i := by
    intro y ⟨hxA, _, hy_nreg⟩
    rw [mem_innerRieszRegularPoints_iff_forall_testBallMeasure hα0 hα2 hαn A y] at hy_nreg
    push Not at hy_nreg
    obtain ⟨k, m, hne⟩ := hy_nreg
    refine mem_iUnion.mpr ⟨Nat.pair k m, hxA, ?_⟩
    dsimp only [Bi]
    rw [mem_ofPred_eq, Nat.unpair_pair]
    exact hne
  exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub).trans_eq
    (innerRieszCapacity_iUnion_inter_borel_eq_zero (A := A) hα0 hαn hBi_meas hBi_cap))

end Papers.arxiv_2202_12418
