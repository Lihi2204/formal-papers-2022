module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.NormalApproxConvolution
public import Papers.arxiv_2211_04406.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# MolavianJazi–Laneman Ball Normal Approximation

This module proves the MolavianJazi–Laneman normal approximation lemma (`\label{lem:apx-spherical}`)
for sums of `L ≥ 2` i.i.d. uniform ball vectors in `ℝⁿ` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».apx_spherical_ball_measure_uniform`: dimension- and variance-uniform
  measure domination `ballSumMeasure n P L ≤ κ • gaussSumMeasure n P L` for all `L ≥ 2`, `P > 0`,
  and `n ≥ 1`.
- `Papers.«arxiv-2211.04406».apx_spherical_ball_measure`,
  `Papers.«arxiv-2211.04406».apx_spherical_ball_density`: MolavianJazi–Laneman normal
  approximation lemma (`\label{lem:apx-spherical}`) in measure and pointwise density forms.

## Source correspondence

Corresponds to Lemma `\label{lem:apx-spherical}` in Section 12.1
(`\label{sec:spherical-normal-apx}`) of `arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

/-! ### Elementary Analytic and Geometric Helpers -/

private lemma unitBallVolume_pred_div_le {n : ℕ} (hn : 3 ≤ n) :
    Metric.unitBallVolume (n - 1) / Metric.unitBallVolume n ≤
      Real.exp 6 * Real.sqrt ((n : ℝ) / Real.pi) := by
  have hn1 : 1 ≤ n := by omega
  set x : ℝ := (n : ℝ) / 2
  set y : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hy_ge1 : (1 : ℝ) ≤ y := by
    have : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hxy : x = y + 1 / 2 := by dsimp only [x, y]; rw [Nat.cast_sub hn1, Nat.cast_one]; ring
  have hx_pos : 0 < x := by linarith
  have hGx_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGy_pos : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGx_le : Real.Gamma (x + 1) ≤
      Real.exp (2 / x) * (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) := by
    have h1 := Real.exp_le_exp.2 (abs_le.1 (abs_log_gamma_add_one_div_stirling_le hx_pos)).2
    rw [Real.exp_log (div_pos hGx_pos (by positivity))] at h1
    exact (div_le_iff₀ (by positivity)).1 h1
  have hGy_ge : Real.exp (-(2 / y)) * (Real.sqrt (2 * Real.pi * y) * (y / Real.exp 1) ^ y) ≤
      Real.Gamma (y + 1) := by
    have h1 := Real.exp_le_exp.2 (abs_le.1 (abs_log_gamma_add_one_div_stirling_le hy_pos)).1
    rw [Real.exp_log (div_pos hGy_pos (by positivity))] at h1
    exact (le_div_iff₀ (by positivity)).1 h1
  have hratio_eq : Metric.unitBallVolume (n - 1) / Metric.unitBallVolume n =
      (Real.pi ^ (-(1 / 2 : ℝ))) * (Real.Gamma (x + 1) / Real.Gamma (y + 1)) := by
    rw [Metric.unitBallVolume_def, Metric.unitBallVolume_def]
    change Real.pi ^ y / Real.Gamma (y + 1) / (Real.pi ^ x / Real.Gamma (x + 1)) = _
    rw [← show Real.pi ^ y / Real.pi ^ x = Real.pi ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_sub Real.pi_pos, hxy]; congr 1; ring]
    field_simp [hGx_pos.ne', hGy_pos.ne', (Real.rpow_pos_of_pos Real.pi_pos x).ne']
  have hpow_rat : (x / Real.exp 1) ^ x / (y / Real.exp 1) ^ y ≤
      Real.exp (1 / 2) * Real.sqrt (x / Real.exp 1) := by
    rw [hxy, Real.rpow_add (by positivity), mul_div_right_comm,
      ← Real.div_rpow (by positivity) (by positivity),
      show (y + 1 / 2) / Real.exp 1 / (y / Real.exp 1) = 1 + 1 / (2 * y) by
        field_simp [hy_pos.ne', (Real.exp_pos 1).ne'], ← Real.sqrt_eq_rpow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc (1 + 1 / (2 * y)) ^ y
        ≤ (Real.exp (1 / (2 * y))) ^ y := Real.rpow_le_rpow (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (2 * y))]) hy_pos.le
      _ = Real.exp (1 / 2) := by rw [← Real.exp_mul]; congr 1; field_simp [hy_pos.ne']
  have hsqrt_rat : Real.sqrt (2 * Real.pi * x) / Real.sqrt (2 * Real.pi * y) ≤ 2 := by
    rw [← Real.sqrt_div (by positivity), mul_div_mul_left x y (by positivity : 2 * Real.pi ≠ 0)]
    refine (Real.sqrt_le_sqrt (by rw [div_le_iff₀ hy_pos, hxy]; linarith : x / y ≤ 4)).trans_eq ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_sum : 2 / x + 2 / y ≤ 4 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 3 / 2) (by linarith [hy_ge1, hxy] : 3 / 2 ≤ x)
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) one_pos hy_ge1
    linarith
  have hgam_rat : Real.Gamma (x + 1) / Real.Gamma (y + 1) ≤
      Real.exp 4 * 2 * (Real.exp (1 / 2) * Real.sqrt (x / Real.exp 1)) := by
    refine (div_le_div₀ (by positivity) hGx_le (by positivity) hGy_ge).trans ?_
    rw [show Real.exp (2 / x) * (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) /
          (Real.exp (-(2 / y)) * (Real.sqrt (2 * Real.pi * y) * (y / Real.exp 1) ^ y)) =
        Real.exp (2 / x + 2 / y) * (Real.sqrt (2 * Real.pi * x) / Real.sqrt (2 * Real.pi * y)) *
          ((x / Real.exp 1) ^ x / (y / Real.exp 1) ^ y) by
      rw [Real.exp_add, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne', (Real.sqrt_pos.2 (by positivity)).ne',
        (Real.rpow_pos_of_pos (by positivity) y).ne']]
    exact mul_le_mul (mul_le_mul (Real.exp_le_exp.2 hexp_sum) hsqrt_rat (by positivity)
      (by positivity)) hpow_rat (by positivity) (by positivity)
  have hpi_sqrt : Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (x / Real.exp 1) ≤
      Real.sqrt ((n : ℝ) / Real.pi) := by
    rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div,
      ← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_div, div_le_div_iff₀ (by positivity) Real.pi_pos]
    have := Real.one_le_exp zero_le_one
    have : (0 : ℝ) ≤ (n : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le
    dsimp only [x]; nlinarith
  have hconst : Real.exp 4 * 2 * Real.exp (1 / 2) ≤ Real.exp 6 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp 4 * 2 * Real.exp (1 / 2)
        ≤ Real.exp 4 * Real.exp 1 * Real.exp (1 / 2) := by gcongr
      _ = Real.exp (4 + 1 + 1 / 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp 6 := Real.exp_le_exp.2 (by norm_num)
  rw [hratio_eq]
  calc Real.pi ^ (-(1 / 2 : ℝ)) * (Real.Gamma (x + 1) / Real.Gamma (y + 1))
      ≤ (Real.exp 4 * 2 * Real.exp (1 / 2)) *
          (Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (x / Real.exp 1)) :=
        (mul_le_mul_of_nonneg_left hgam_rat (Real.rpow_pos_of_pos Real.pi_pos _).le).trans_eq
          (by ring)
    _ ≤ Real.exp 6 * Real.sqrt ((n : ℝ) / Real.pi) :=
        mul_le_mul hconst hpi_sqrt (by positivity) (by positivity)

private lemma lintegral_exp_neg_mul_abs_Ioo_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ s in Ioo (-a) a, ENNReal.ofReal (Real.exp (-c * |s|)) ≤ ENNReal.ofReal (2 / c) := by
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-c * |s|) := by fun_prop
  have hpos_int : ∫⁻ s in Icc 0 a, ENNReal.ofReal (Real.exp (-c * |s|)) ≤
      ENNReal.ofReal (1 / c) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ∫ s in Icc 0 a, Real.exp (-c * |s|) = ∫ s in (0 : ℝ)..a, Real.exp (-c * s) by
      rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [abs_of_pos hs.1]]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun u ↦ -Real.exp (-c * u) / c) (Real.exp (-c * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul (-c)
      exact (((Real.hasDerivAt_exp (-c * s)).comp s h1).neg.div_const c).congr_deriv
        (by field_simp [hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-c * s)).intervalIntegrable _ _)]
    have hexp_pos : 0 < Real.exp (-c * a) / c := by positivity
    simp only [mul_zero, Real.exp_zero, neg_div, sub_neg_eq_add]; linarith
  have hneg_eq : ∫⁻ s in Icc (-a) 0, ENNReal.ofReal (Real.exp (-c * |s|)) =
      ∫⁻ s in Icc 0 a, ENNReal.ofReal (Real.exp (-c * |s|)) := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_neg_eq_self (μ := (volume : Measure ℝ)) _]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Icc 0 a
    · rw [Set.indicator_of_mem hs,
        Set.indicator_of_mem (by constructor <;> linarith [hs.1, hs.2]), abs_neg]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
        (fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩)]
  calc ∫⁻ s in Ioo (-a) a, ENNReal.ofReal (Real.exp (-c * |s|))
      ≤ ∫⁻ s in Icc (-a) 0 ∪ Icc 0 a, ENNReal.ofReal (Real.exp (-c * |s|)) :=
        lintegral_mono_set fun s hs ↦
          (le_total s 0).imp (fun h ↦ ⟨hs.1.le, h⟩) (fun h ↦ ⟨h, hs.2.le⟩)
    _ ≤ (∫⁻ s in Icc (-a) 0, ENNReal.ofReal (Real.exp (-c * |s|))) +
          (∫⁻ s in Icc 0 a, ENNReal.ofReal (Real.exp (-c * |s|))) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (1 / c) + ENNReal.ofReal (1 / c) := by
        rw [hneg_eq]; exact add_le_add hpos_int hpos_int
    _ = ENNReal.ofReal (2 / c) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Slice upper bound on the lens volume `volume.real (ball 0 R ∩ ball y R)` for `n ≥ 3` and
`R / 2 < ‖y‖ < 2 * R`. -/
private lemma volume_real_inter_ball_slice_le {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin n)} (hy_lo : R / 2 < ‖y‖) (hy_hi : ‖y‖ < 2 * R) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ball y R) ≤
      (8 / ((n - 1 : ℕ) : ℝ)) * Metric.unitBallVolume (n - 1) *
        (R ^ 2 - ‖y‖ ^ 2 / 4) ^ ((n : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set r : ℝ := ‖y‖
  have hr_pos : 0 < r := by linarith
  set A : ℝ := R ^ 2 - r ^ 2 / 4
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hA_le : A ≤ R ^ 2 := by dsimp only [A]; nlinarith
  let y' : EuclideanSpace ℝ (Fin (k + 1)) := r • EuclideanSpace.single (0 : Fin (k + 1)) 1
  let Φ : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    Submodule.reflection (ℝ ∙ (y - y'))ᗮ
  have hΦy : Φ y = y' := Submodule.reflection_sub (by simp [y', r, norm_smul, PiLp.norm_single])
  have hvol_rot : volume (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y R) =
      volume (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y' R) := by
    rw [← show Φ ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y' R) =
        ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y R by
      ext x; simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, Φ.norm_map]
      rw [show ‖Φ x - y'‖ = ‖x - y‖ by rw [← hΦy, ← map_sub, Φ.norm_map]],
      ← Measure.map_apply Φ.continuous.measurable (measurableSet_ball.inter measurableSet_ball),
      Φ.measurePreserving.map_eq]
  let eSplit : EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin k) :=
    ((MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin k → ℝ)))
  have hmp_pi : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0)
      volume (volume.prod volume) := by
    simpa only [volume_pi] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) 0
  have hmp_split : MeasurePreserving eSplit (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin k)))) :=
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))).comp
      (hmp_pi.comp (PiLp.volume_preserving_toLp (Fin (k + 1))).symm)
  set S : Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
    {p | |p.1 - r / 2| < R - r / 2 ∧ ‖p.2‖ ^ 2 < R ^ 2 - (|p.1 - r / 2| + r / 2) ^ 2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt (f := fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ |p.1 - r / 2|) (by fun_prop)
      measurable_const).inter
      (measurableSet_lt (f := fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ ‖p.2‖ ^ 2) (by fun_prop)
        (g := fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ R ^ 2 - (|p.1 - r / 2| + r / 2) ^ 2)
        (by fun_prop))
  have hsub_S : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y' R ⊆ eSplit ⁻¹' S := by
    intro x ⟨hx0, hxy'⟩
    rw [mem_ball_zero_iff] at hx0; rw [mem_ball, dist_eq_norm] at hxy'
    have hsq0 : (eSplit x).1 ^ 2 + ‖(eSplit x).2‖ ^ 2 < R ^ 2 := by
      rw [show (eSplit x).1 ^ 2 + ‖(eSplit x).2‖ ^ 2 = ‖x‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
        rfl]
      exact sq_lt_sq' (by linarith [norm_nonneg x]) hx0
    have hsqy : ((eSplit x).1 - r) ^ 2 + ‖(eSplit x).2‖ ^ 2 < R ^ 2 := by
      rw [show ((eSplit x).1 - r) ^ 2 + ‖(eSplit x).2‖ ^ 2 = ‖x - y'‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
        have h0 : (x - y') 0 = (eSplit x).1 - r := by
          simp [y', eSplit, PiLp.sub_apply, PiLp.smul_apply]; rfl
        have hs : ∀ j : Fin k, (x - y') j.succ = (eSplit x).2 j := fun j ↦ by
          simp [y', eSplit, PiLp.sub_apply, PiLp.smul_apply, Fin.succ_ne_zero]; rfl
        rw [h0]; simp_rw [hs]]
      exact sq_lt_sq' (by linarith [norm_nonneg (x - y')]) hxy'
    have hmax : (|((eSplit x).1 - r / 2)| + r / 2) ^ 2 + ‖(eSplit x).2‖ ^ 2 < R ^ 2 := by
      rcases le_total (r / 2) (eSplit x).1 with hle | hle
      · rw [abs_of_nonneg (by linarith), show (eSplit x).1 - r / 2 + r / 2 = (eSplit x).1 by ring]
        exact hsq0
      · rw [abs_of_nonpos (by linarith),
          show -((eSplit x).1 - r / 2) + r / 2 = -((eSplit x).1 - r) by ring, neg_sq]
        exact hsqy
    refine ⟨?_, by linarith⟩
    have : (|((eSplit x).1 - r / 2)| + r / 2) ^ 2 < R ^ 2 := by
      nlinarith [sq_nonneg ‖(eSplit x).2‖]
    nlinarith [abs_nonneg ((eSplit x).1 - r / 2)]
  have hmeas_S_le :
      volume (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y' R) ≤
        ENNReal.ofReal ((8 / (k : ℝ)) * Metric.unitBallVolume k *
          A ^ (((k + 1 : ℕ) : ℝ) / 2)) := by
    calc volume (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) R ∩ ball y' R)
        ≤ volume (eSplit ⁻¹' S) := measure_mono hsub_S
      _ = ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin k)))) S :=
          hmp_split.measure_preimage hS_meas.nullMeasurableSet
      _ = ∫⁻ x₀ : ℝ, volume (Prod.mk x₀ ⁻¹' S) := Measure.prod_apply hS_meas
      _ = ∫⁻ s : ℝ, volume (Prod.mk (s + r / 2) ⁻¹' S) :=
          (lintegral_add_right_eq_self _ (r / 2)).symm
      _ ≤ ∫⁻ s in Ioo (-(R - r / 2)) (R - r / 2),
            ENNReal.ofReal (Metric.unitBallVolume k * A ^ ((k : ℝ) / 2) *
              Real.exp (-(k : ℝ) * r / (2 * A) * |s|)) := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun s ↦ ?_
          by_cases hs : |s| < R - r / 2
          · rw [Set.indicator_of_mem (abs_lt.1 hs)]
            set ρsq : ℝ := R ^ 2 - (|s| + r / 2) ^ 2
            have hρ_pos : 0 < ρsq := by dsimp only [ρsq]; nlinarith [abs_nonneg s]
            have hvol_sec : volume (Prod.mk (s + r / 2) ⁻¹' S) ≤
                ENNReal.ofReal (Metric.unitBallVolume k * ρsq ^ ((k : ℝ) / 2)) := by
              refine (measure_mono (t := ball (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt ρsq))
                fun w hw ↦ ?_).trans_eq ?_
              · simp only [mem_preimage, S, mem_ofPred_eq, add_sub_cancel_right] at hw
                rw [mem_ball_zero_iff]
                simpa only [Real.sqrt_sq (norm_nonneg w)] using
                  Real.sqrt_lt_sqrt (sq_nonneg ‖w‖) hw.2
              · rw [← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
                  Metric.volume_real_ball_euclideanSpace_of_pos k (Real.sqrt_pos.2 hρ_pos),
                  ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ_pos.le]
                congr 3; ring
            refine hvol_sec.trans (ENNReal.ofReal_le_ofReal ?_)
            have hρ_le_exp : ρsq ≤ A * Real.exp (-(r / A) * |s|) := by
              have h1 : ρsq ≤ A - r * |s| := by dsimp only [ρsq, A]; nlinarith [sq_nonneg |s|]
              have h2 : A - r * |s| = A * (1 + (-(r / A) * |s|)) := by
                field_simp [hA_pos.ne']; ring
              nlinarith [Real.add_one_le_exp (-(r / A) * |s|)]
            have hrpow_le : ρsq ^ ((k : ℝ) / 2) ≤
                A ^ ((k : ℝ) / 2) * Real.exp (-(k : ℝ) * r / (2 * A) * |s|) :=
              (Real.rpow_le_rpow hρ_pos.le hρ_le_exp (by positivity)).trans_eq <| by
                rw [Real.mul_rpow hA_pos.le (Real.exp_pos _).le, ← Real.exp_mul,
                  show -(r / A) * |s| * ((k : ℝ) / 2) = -(k : ℝ) * r / (2 * A) * |s| by
                    field_simp [hA_pos.ne']]
            exact (mul_le_mul_of_nonneg_left hrpow_le (Metric.unitBallVolume_pos k).le).trans_eq
              (by ring)
          · rw [Set.indicator_of_notMem (fun h ↦ hs (abs_lt.2 h)),
              show Prod.mk (s + r / 2) ⁻¹' S = ∅ by
                ext w; simp only [mem_preimage, S, mem_ofPred_eq, add_sub_cancel_right,
                  mem_empty_iff_false, iff_false]; exact fun hw ↦ hs hw.1, measure_empty]
      _ = ENNReal.ofReal (Metric.unitBallVolume k * A ^ ((k : ℝ) / 2)) *
            ∫⁻ s in Ioo (-(R - r / 2)) (R - r / 2),
              ENNReal.ofReal (Real.exp (-((k : ℝ) * r / (2 * A)) * |s|)) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (Metric.unitBallVolume_pos k).le
            (Real.rpow_pos_of_pos hA_pos _).le),
            show -((k : ℝ) * r / (2 * A)) * |s| = -(k : ℝ) * r / (2 * A) * |s| by ring]
      _ ≤ ENNReal.ofReal (Metric.unitBallVolume k * A ^ ((k : ℝ) / 2)) *
            ENNReal.ofReal (2 / ((k : ℝ) * r / (2 * A))) :=
          mul_le_mul_right (lintegral_exp_neg_mul_abs_Ioo_le (by linarith) (by positivity)) _
      _ ≤ ENNReal.ofReal ((8 / (k : ℝ)) * Metric.unitBallVolume k *
            A ^ (((k + 1 : ℕ) : ℝ) / 2)) := by
          have hVk : 0 < Metric.unitBallVolume k := Metric.unitBallVolume_pos k
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hA_pow : A ^ ((k : ℝ) / 2) * A = A ^ (((k + 1 : ℕ) : ℝ) / 2) * Real.sqrt A := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos, ← Real.rpow_add_one hA_pos.ne']
            congr 1; push_cast; ring
          have hsqrtA_le : Real.sqrt A / r ≤ 2 :=
            (div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt hA_le).trans_eq (Real.sqrt_sq hR.le))
              hr_pos.le).trans (by rw [div_le_iff₀ hr_pos]; linarith)
          calc Metric.unitBallVolume k * A ^ ((k : ℝ) / 2) * (2 / ((k : ℝ) * r / (2 * A)))
              = (4 / (k : ℝ)) * Metric.unitBallVolume k * (A ^ ((k : ℝ) / 2) * A) / r := by
                field_simp [hk_pos.ne', hr_pos.ne', hA_pos.ne']; ring
            _ = (4 / (k : ℝ)) * Metric.unitBallVolume k *
                  A ^ (((k + 1 : ℕ) : ℝ) / 2) * (Real.sqrt A / r) := by rw [hA_pow]; ring
            _ ≤ (4 / (k : ℝ)) * Metric.unitBallVolume k *
                  A ^ (((k + 1 : ℕ) : ℝ) / 2) * 2 :=
                mul_le_mul_of_nonneg_left hsqrtA_le (by positivity)
            _ = (8 / (k : ℝ)) * Metric.unitBallVolume k * A ^ (((k + 1 : ℕ) : ℝ) / 2) := by ring
  rw [Measure.real_def, hvol_rot]
  have hVk : 0 < Metric.unitBallVolume k := Metric.unitBallVolume_pos k
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_S_le
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  simpa [A, r, Nat.add_sub_cancel] using hle

/-! ### MolavianJazi–Laneman Ball Normal Approximation (`\label{lem:apx-spherical}`) -/

private lemma ballSumPDFReal_two_eq {n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballSumPDFReal n P 2 y =
      ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))))⁻¹) ^ 2 *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)) ∩
          ball y (Real.sqrt ((n : ℝ) * P))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  rw [ballSumPDFReal_add_two]
  have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦ ballSumPDFReal n P 1 (y - x)) =
      (ball y R).indicator (fun _ ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹) := by
    funext x; rw [ballSumPDFReal_one]
    by_cases hx : x ∈ ball y R
    · have hyx : y - x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; exact hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hyx]
    · have hyx : y - x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R := fun h ↦ hx <| by
        rw [mem_ball, dist_comm, dist_eq_norm]; simpa [mem_ball_zero_iff] using h
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hyx]
  rw [hind, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    Measure.real_def, uniformBallMeasure_apply hR_pos.ne', ENNReal.toReal_div,
    ← Measure.real_def, ← Measure.real_def, div_eq_mul_inv]
  ring

private lemma ballSumPDFReal_two_le {n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballSumPDFReal n P 2 y ≤
      12 * Real.exp 10 *
        multivariateGaussianPDFReal 0 (((2 : ℕ) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  have hR_sq : R ^ 2 = (n : ℝ) * P := Real.sq_sqrt (mul_pos hn_pos hP).le
  have hRn : R ^ n = ((n : ℝ) * P) ^ ((n : ℝ) / 2) := by
    dsimp only [R]
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hn_pos hP).le]
    congr 1; ring
  have hvolR : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      Metric.unitBallVolume n * R ^ n :=
    Metric.volume_real_ball_euclideanSpace_of_pos n hR_pos
  have hpdf : multivariateGaussianPDFReal 0
        (((2 : ℕ) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      (4 * Real.pi * P) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * P)) := by
    rw [isotropic_gaussian_pdf_formula n 0 (by positivity)]
    simp only [sub_zero, Nat.cast_ofNat]; congr 2 <;> ring
  have hpdf_pos : 0 < multivariateGaussianPDFReal 0
      (((2 : ℕ) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by rw [hpdf]; positivity
  by_cases hy_ge : 2 * R ≤ ‖y‖
  · rw [ballSumPDFReal_two_eq hn hP, show ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ball y R = ∅ by
        ext x; simp only [mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, mem_empty_iff_false,
          iff_false]
        rintro ⟨hx0, hxy⟩
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [sub_sub_cancel] using norm_sub_le x (x - y)
        linarith, measureReal_empty, mul_zero]
    positivity
  push Not at hy_ge
  set t : ℝ := ‖y‖ ^ 2 / (4 * (n : ℝ) * P)
  have ht_lt1 : t < 1 := by
    dsimp only [t]; rw [div_lt_one (by positivity)]
    have h1 : ‖y‖ ^ 2 < (2 * R) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y]) hy_ge
    nlinarith [hR_sq]
  have h1mt_pos : 0 < 1 - t := sub_pos.2 ht_lt1
  have hA_eq : R ^ 2 - ‖y‖ ^ 2 / 4 = R ^ 2 * (1 - t) := by
    dsimp only [t]; rw [hR_sq]; field_simp [hn_pos.ne', hP.ne']
  have hratio_alg :
      (Metric.unitBallVolume n * R ^ n)⁻¹ * (1 - t) ^ ((n : ℝ) / 2) /
          ((4 * Real.pi * P) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * P))) =
        ((2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
          (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2))) *
          ((2 / Real.exp 1) * (1 - t) * Real.exp (2 * t)) ^ ((n : ℝ) / 2) := by
    rw [div_eq_mul_inv,
      show ((4 * Real.pi * P) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * P)))⁻¹ =
          (4 * Real.pi * P) ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * t) by
        rw [mul_inv, neg_div, Real.rpow_neg (by positivity), inv_inv, ← Real.exp_neg,
          show -(-‖y‖ ^ 2 / (4 * P)) = (n : ℝ) * t by
            dsimp only [t]; field_simp [hn_pos.ne', hP.ne']],
      hRn,
      show (4 * Real.pi * P) ^ ((n : ℝ) / 2) =
          (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) * (2 / Real.exp 1) ^ ((n : ℝ) / 2) *
            P ^ ((n : ℝ) / 2) by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) hP.le]
        congr 1; field_simp [(Real.exp_pos 1).ne']; ring,
      show Real.exp ((n : ℝ) * t) = (Real.exp (2 * t)) ^ ((n : ℝ) / 2) by
        rw [← Real.exp_mul]; congr 1; ring,
      show ((2 / Real.exp 1) * (1 - t) * Real.exp (2 * t)) ^ ((n : ℝ) / 2) =
          (2 / Real.exp 1) ^ ((n : ℝ) / 2) * (1 - t) ^ ((n : ℝ) / 2) *
            (Real.exp (2 * t)) ^ ((n : ℝ) / 2) by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (by positivity) h1mt_pos.le],
      Real.mul_rpow hn_pos.le hP.le]
    field_simp [(Real.rpow_pos_of_pos hP _).ne', Metric.unitBallVolume_ne_zero n,
      (Real.rpow_pos_of_pos hn_pos _).ne']
  have hshape_le1 : (2 / Real.exp 1) * (1 - t) * Real.exp (2 * t) ≤ 1 := by
    have h1 : 2 * (1 - t) ≤ Real.exp (2 * (1 - t) - 1) := by
      linarith [Real.add_one_le_exp (2 * (1 - t) - 1)]
    rw [show (2 / Real.exp 1) * (1 - t) * Real.exp (2 * t) =
        (2 * (1 - t)) * (Real.exp (2 * (1 - t) - 1))⁻¹ by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg]
      calc 2 * Real.exp (-1) * (1 - t) * Real.exp (2 * t)
          = (2 * (1 - t)) * (Real.exp (-1) * Real.exp (2 * t)) := by ring
        _ = (2 * (1 - t)) * Real.exp (-(2 * (1 - t) - 1)) := by
            rw [← Real.exp_add]; congr 2; ring]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)
  have hball_crude : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ball y R) ≤
      Metric.unitBallVolume n * R ^ n * (1 - t) ^ ((n : ℝ) / 2) := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ball y R ⊆
        ball ((2 : ℝ)⁻¹ • y) (Real.sqrt (R ^ 2 - ‖y‖ ^ 2 / 4)) := by
      intro x ⟨hx0, hxy⟩
      rw [mem_ball_zero_iff] at hx0; rw [mem_ball, dist_eq_norm] at hxy ⊢
      have hhalf : ‖(2 : ℝ)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), mul_pow]
        ring
      have hpar : ‖x - (2 : ℝ)⁻¹ • y‖ ^ 2 + ‖(2 : ℝ)⁻¹ • y‖ ^ 2 =
          (‖x‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, hhalf]; ring
      have hsq0 : ‖x‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg x]) hx0
      have hsqy : ‖x - y‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (x - y)]) hxy
      simpa only [Real.sqrt_sq (norm_nonneg _)] using
        Real.sqrt_lt_sqrt (sq_nonneg _)
          (by linarith : ‖x - (2 : ℝ)⁻¹ • y‖ ^ 2 < R ^ 2 - ‖y‖ ^ 2 / 4)
    have hA_pos : 0 < R ^ 2 - ‖y‖ ^ 2 / 4 := by rw [hA_eq]; positivity
    refine (MeasureTheory.measureReal_mono hsub measure_ball_lt_top.ne).trans_eq ?_
    rw [Measure.real_def, Measure.addHaar_ball_center volume, ← Measure.real_def,
      Metric.volume_real_ball_euclideanSpace_of_pos n (Real.sqrt_pos.2 hA_pos), hA_eq,
      ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (sq_nonneg R) h1mt_pos.le,
      show (R ^ 2) ^ ((1 / 2 : ℝ) * (n : ℝ)) = R ^ n by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le, ← Real.rpow_natCast R n]
        congr 1; push_cast; ring,
      show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
    ring
  have hcrude_step : ((Metric.unitBallVolume n * R ^ n)⁻¹) ^ 2 *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ball y R) ≤
      (Metric.unitBallVolume n * R ^ n)⁻¹ * (1 - t) ^ ((n : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left hball_crude (sq_nonneg _)).trans_eq <| by
      field_simp [Metric.unitBallVolume_ne_zero n, (pow_pos hR_pos n).ne']
  rw [← div_le_iff₀ hpdf_pos, hpdf, ballSumPDFReal_two_eq hn hP, hvolR]
  by_cases hn3 : 3 ≤ n
  · by_cases hy_lo : R / 2 < ‖y‖
    · have hslice := volume_real_inter_ball_slice_le hn3 hR_pos hy_lo hy_ge
      rw [show (R ^ 2 - ‖y‖ ^ 2 / 4) ^ ((n : ℝ) / 2) = R ^ n * (1 - t) ^ ((n : ℝ) / 2) by
        rw [hA_eq, Real.mul_rpow (sq_nonneg R) h1mt_pos.le, ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR_pos.le, ← Real.rpow_natCast R n]
        congr 2; push_cast; ring] at hslice
      have hstep : ((Metric.unitBallVolume n * R ^ n)⁻¹) ^ 2 *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ball y R) ≤
          (8 / ((n - 1 : ℕ) : ℝ)) * (Metric.unitBallVolume (n - 1) / Metric.unitBallVolume n) *
            ((Metric.unitBallVolume n * R ^ n)⁻¹ * (1 - t) ^ ((n : ℝ) / 2)) :=
        (mul_le_mul_of_nonneg_left hslice (sq_nonneg _)).trans_eq <| by
          field_simp [Metric.unitBallVolume_ne_zero n, (pow_pos hR_pos n).ne']
      refine (div_le_div_of_nonneg_right hstep (by positivity)).trans ?_
      rw [mul_div_assoc, hratio_alg]
      have hshape_pow : ((2 / Real.exp 1) * (1 - t) * Real.exp (2 * t)) ^ ((n : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) hshape_le1 (by positivity)
      have hsqrt_cancel : Real.sqrt ((n : ℝ) / Real.pi) * Real.sqrt (Real.pi * (n : ℝ)) =
          (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity),
          show (n : ℝ) / Real.pi * (Real.pi * (n : ℝ)) = (n : ℝ) ^ 2 by
            field_simp [Real.pi_pos.ne'], Real.sqrt_sq hn_pos.le]
      have hn_rat : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 3 / 2 := by
        rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < n - 1)), Nat.cast_sub hn, Nat.cast_one]
        linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]
      have h64 : Real.exp 6 * Real.exp 4 = Real.exp 10 := by rw [← Real.exp_add]; norm_num
      calc (8 / ((n - 1 : ℕ) : ℝ)) * (Metric.unitBallVolume (n - 1) / Metric.unitBallVolume n) *
              (((2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) /
                (Metric.unitBallVolume n * (n : ℝ) ^ ((n : ℝ) / 2))) *
                ((2 / Real.exp 1) * (1 - t) * Real.exp (2 * t)) ^ ((n : ℝ) / 2))
          ≤ (8 / ((n - 1 : ℕ) : ℝ)) * (Real.exp 6 * Real.sqrt ((n : ℝ) / Real.pi)) *
              ((Real.exp 4 * Real.sqrt (Real.pi * (n : ℝ))) * 1) := by
            have := unitBallVolume_pred_div_le hn3; have := stirling_ball_ratio_le hn
            have := Metric.unitBallVolume_pos n; have := Metric.unitBallVolume_pos (n - 1); gcongr
        _ = 8 * Real.exp 10 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
            calc _ = 8 * (Real.exp 6 * Real.exp 4) *
                    (Real.sqrt ((n : ℝ) / Real.pi) * Real.sqrt (Real.pi * (n : ℝ))) /
                    ((n - 1 : ℕ) : ℝ) := by ring
              _ = _ := by rw [h64, hsqrt_cancel]; ring
        _ ≤ 8 * Real.exp 10 * (3 / 2) := by gcongr
        _ = 12 * Real.exp 10 := by ring
    · push Not at hy_lo
      have ht_le : t ≤ 1 / 16 := by
        dsimp only [t]; rw [div_le_iff₀ (by positivity)]
        nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy_lo 2, hR_sq]
      have h2_le_exp : (2 : ℝ) ≤ Real.exp (3 / 4) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have hshape_small : (2 / Real.exp 1) * (1 - t) * Real.exp (2 * t) ≤
          Real.exp (-(1 / 8)) := by
        have ht_nn : 0 ≤ t := by positivity
        calc (2 / Real.exp 1) * (1 - t) * Real.exp (2 * t)
            ≤ (2 / Real.exp 1) * 1 * Real.exp (2 * (1 / 16)) := by gcongr; linarith
          _ ≤ (Real.exp (3 / 4) / Real.exp 1) * 1 * Real.exp (1 / 8) := by
              rw [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num]; gcongr
          _ = Real.exp (-(1 / 8)) := by
              rw [mul_one, ← Real.exp_sub, ← Real.exp_add]; congr 1; norm_num
      refine (div_le_div_of_nonneg_right hcrude_step (by positivity)).trans ?_
      rw [hratio_alg]
      have hpow_exp : ((2 / Real.exp 1) * (1 - t) * Real.exp (2 * t)) ^ ((n : ℝ) / 2) ≤
          Real.exp (-(n : ℝ) / 16) :=
        (Real.rpow_le_rpow (by positivity) hshape_small (by positivity)).trans_eq
          (by rw [← Real.exp_mul]; congr 1; ring)
      have hsqrt_n_exp : Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) / 16) ≤ 12 := by
        have h2 : Real.pi * (n : ℝ) * Real.exp (-(n : ℝ) / 8) ≤ 8 * Real.pi := by
          rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp ((n : ℝ) / 8), Real.pi_pos]
        have h3 := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_mul (by positivity),
          show Real.sqrt (Real.exp (-(n : ℝ) / 8)) = Real.exp (-(n : ℝ) / 16) by
            rw [← Real.exp_half]; congr 1; ring] at h3
        exact h3.trans <| by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      calc _ ≤ Real.exp 4 * (Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) / 16)) :=
            (mul_le_mul (stirling_ball_ratio_le hn) hpow_exp (by positivity)
              (by positivity)).trans_eq (by ring)
        _ ≤ Real.exp 4 * 12 := mul_le_mul_of_nonneg_left hsqrt_n_exp (by positivity)
        _ ≤ 12 * Real.exp 10 := by linarith [Real.exp_le_exp.2 (by norm_num : (4 : ℝ) ≤ 10)]
  · have hn_le2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    refine (div_le_div_of_nonneg_right hcrude_step (by positivity)).trans ?_
    rw [hratio_alg]
    have hsq_le : Real.sqrt (Real.pi * (n : ℝ)) ≤ 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
    calc _ ≤ (Real.exp 4 * Real.sqrt (Real.pi * (n : ℝ))) * 1 :=
          mul_le_mul (stirling_ball_ratio_le hn)
            (Real.rpow_le_one (by positivity) hshape_le1 (by positivity))
            (by positivity) (by positivity)
      _ ≤ Real.exp 4 * 12 := by rw [mul_one]; gcongr
      _ ≤ 12 * Real.exp 10 := by linarith [Real.exp_le_exp.2 (by norm_num : (4 : ℝ) ≤ 10)]

/-- Explicit dimension- and variance-independent normal approximation constant for `L`-fold
uniform ball sums (`L ≥ 2`). -/
private noncomputable def ballApproxConst : ℕ → ℝ
  | 0 => 1 | 1 => 1 | 2 => 12 * Real.exp 10
  | k + 3 => ballApproxConst (k + 2) *
      (Real.exp 8 * Real.sqrt (2 * Real.pi) * ((((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ)))

private lemma ballApproxConst_pos (L : ℕ) : 0 < ballApproxConst L := by
  induction L with
  | zero => exact zero_lt_one
  | succ m ih =>
    rcases m with _ | _ | j
    · exact zero_lt_one
    · unfold ballApproxConst; positivity
    · exact mul_pos (by exact ih) (by positivity)

private lemma ballSumMeasure_two_eq_withDensity {n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P) :
    ballSumMeasure n P 2 =
      volume.withDensity fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (ballSumPDFReal n P 2 y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    rw [Metric.volume_real_ball_euclideanSpace_of_pos n hR_pos]
    exact mul_pos (Metric.unitBallVolume_pos n) (pow_pos hR_pos n)
  let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun _ ↦ ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_ball
  have hball_wd : uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R = volume.withDensity f := by
    rw [uniformBallMeasure_of_ne_zero hR_pos.ne', ProbabilityTheory.cond,
      withDensity_indicator measurableSet_ball, withDensity_const,
      show (volume (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹ =
          ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hvol_pos, Measure.real_def,
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
  have hpdf2_ofReal (y : EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal (ballSumPDFReal n P 2 y) =
        ∫⁻ x, f (y - x) ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [ballSumPDFReal_add_two]
    have hnonneg : ∀ x, 0 ≤ ballSumPDFReal n P 1 (y - x) := fun x ↦ by
      rw [ballSumPDFReal_one]
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 hvol_pos.le) _
    have hm1 : Measurable (ballSumPDFReal n P 1) := by
      rw [show ballSumPDFReal n P 1 = (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (fun _ ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹) by
        funext z; exact ballSumPDFReal_one n P z]
      exact measurable_const.indicator measurableSet_ball
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ballSumPDFReal n P 1 (y - x))
        (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) := by
      refine Integrable.of_bound
        (hm1.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹ (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x), ballSumPDFReal_one]
      by_cases hx : y - x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; positivity
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg)]
    refine lintegral_congr fun x ↦ ?_
    rw [ballSumPDFReal_one]; dsimp only [f]
    by_cases hx : y - x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hG_meas : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (ballSumPDFReal n P 2 y) := by
    simp_rw [hpdf2_ofReal]
    exact (hf_meas.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hinner : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ x, φ (z + x) ∂volume.withDensity f :=
    (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [ballSumMeasure_def, Measure.convolutionPower_succ, Measure.convolutionPower_one,
    Measure.lintegral_conv hφ, hball_wd,
    lintegral_withDensity_eq_lintegral_mul volume hf_meas hinner,
    lintegral_withDensity_eq_lintegral_mul volume hG_meas hφ]
  dsimp only [Pi.mul_apply]
  have hpull (z : EuclideanSpace ℝ (Fin n)) :
      f z * ∫⁻ x, φ (z + x) ∂volume.withDensity f =
        ∫⁻ x, f z * φ (z + x) ∂volume.withDensity f :=
    (lintegral_const_mul _ (hφ.comp (measurable_const.add measurable_id))).symm
  simp_rw [hpull]
  rw [lintegral_lintegral_swap ((hf_meas.comp measurable_fst).mul
    (hφ.comp (measurable_fst.add measurable_snd))).aemeasurable]
  simp_rw [fun x : EuclideanSpace ℝ (Fin n) ↦ show
    ∫⁻ z : EuclideanSpace ℝ (Fin n), f z * φ (z + x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n), f (y - x) * φ y by
    simpa only [add_sub_cancel_right] using
      lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun y ↦ f (y - x) * φ y) x]
  rw [lintegral_lintegral_swap ((hf_meas.comp (measurable_snd.sub measurable_fst)).mul
    (hφ.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [hpdf2_ofReal y, ← hball_wd]
  exact lintegral_mul_const (φ y) (hf_meas.comp (measurable_const.sub measurable_id))

private lemma ballSumMeasure_le_const {n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P)
    {L : ℕ} (hL : 2 ≤ L) :
    ballSumMeasure n P L ≤ ENNReal.ofReal (ballApproxConst L) • gaussSumMeasure n P L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isProbabilityMeasure_uniformBallMeasure hR_pos.le
  induction L, hL using Nat.le_induction with
  | base =>
    rw [ballSumMeasure_two_eq_withDensity hn hP, gaussSumMeasure_def,
      multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul (by positivity)) 0]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _)]
    refine setLIntegral_mono' hs fun y _ ↦ ?_
    rw [multivariateGaussianPDF_def, ← ENNReal.ofReal_mul (ballApproxConst_pos 2).le]
    exact ENNReal.ofReal_le_ofReal (ballSumPDFReal_two_le hn hP y)
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have _ : IsProbabilityMeasure (ballSumMeasure n P (j + 2)) := by
      rw [ballSumMeasure_def]; infer_instance
    have _ : IsProbabilityMeasure (gaussSumMeasure n P (j + 2)) := by
      rw [gaussSumMeasure_def]; infer_instance
    have hstep := oneStep_ball_measure_le hn hm_pos hP
    rw [show multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (((((j + 2 : ℕ) : ℝ) + 1) * P) • 1) = gaussSumMeasure n P (j + 3) by
      rw [gaussSumMeasure_def]; congr 2; push_cast; ring] at hstep
    calc ballSumMeasure n P (j + 3)
        = ballSumMeasure n P (j + 2) ∗
            uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [ballSumMeasure_def, ballSumMeasure_def, Measure.convolutionPower_succ]
      _ ≤ (ENNReal.ofReal (ballApproxConst (j + 2)) • gaussSumMeasure n P (j + 2)) ∗
            uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R := measure_conv_mono ih
      _ = ENNReal.ofReal (ballApproxConst (j + 2)) •
            (gaussSumMeasure n P (j + 2) ∗
              uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) :=
          measure_conv_smul_left _ _ _
      _ ≤ ENNReal.ofReal (ballApproxConst (j + 2)) •
            (ENNReal.ofReal (Real.exp 8 * Real.sqrt (2 * Real.pi) *
              ((((j + 2 : ℕ) : ℝ) + 1) / ((j + 2 : ℕ) : ℝ))) •
              gaussSumMeasure n P (j + 3)) := by
          rw [gaussSumMeasure_def]
          exact Measure.le_iff.2 fun s hs ↦ mul_le_mul_right (Measure.le_iff.1 hstep s hs) _
      _ = ENNReal.ofReal (ballApproxConst (j + 3)) • gaussSumMeasure n P (j + 3) := by
          rw [smul_smul, ← ENNReal.ofReal_mul (ballApproxConst_pos _).le]; rfl

private lemma ballSumPDFReal_le_const_and_prop {n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P)
    {L : ℕ} (hL : 2 ≤ L) :
    Measurable (ballSumPDFReal n P L) ∧
      (∀ y, 0 ≤ ballSumPDFReal n P L y) ∧
      (∀ y, ballSumPDFReal n P L y ≤
        ballApproxConst L *
          multivariateGaussianPDFReal 0 (((L : ℝ) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isProbabilityMeasure_uniformBallMeasure hR_pos.le
  induction L, hL using Nat.le_induction with
  | base =>
    have hmeas1 : Measurable (ballSumPDFReal n P 1) := by
      rw [show ballSumPDFReal n P 1 = (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (fun _ ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹) by
        funext z; exact ballSumPDFReal_one n P z]
      exact measurable_const.indicator measurableSet_ball
    have hmeas2 : Measurable (ballSumPDFReal n P 2) := by
      rw [show ballSumPDFReal n P 2 = fun y ↦
        ∫ x, ballSumPDFReal n P 1 (y - x) ∂uniformBallMeasure 0 R by
        funext y; exact ballSumPDFReal_add_two n P 0 y]
      have hsm : StronglyMeasurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin n) ↦
          ballSumPDFReal n P 1 (y - x)) :=
        (hmeas1.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
      exact hsm.integral_prod_right.measurable
    have hnn2 : ∀ y, 0 ≤ ballSumPDFReal n P 2 y := fun y ↦ by
      rw [ballSumPDFReal_add_two]
      exact integral_nonneg fun x ↦ by
        rw [ballSumPDFReal_one]
        exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 MeasureTheory.measureReal_nonneg) _
    exact ⟨hmeas2, hnn2, fun y ↦ by simpa [ballApproxConst] using ballSumPDFReal_two_le hn hP y⟩
  | succ m hm ih =>
    rcases ih with ⟨hm_meas, hm_nn, hm_le⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hmeas_next : Measurable (ballSumPDFReal n P (j + 3)) := by
      rw [show ballSumPDFReal n P (j + 3) = fun y ↦
        ∫ x, ballSumPDFReal n P (j + 2) (y - x) ∂uniformBallMeasure 0 R by
        funext y; exact ballSumPDFReal_add_two n P (j + 1) y]
      have hsm : StronglyMeasurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin n) ↦
          ballSumPDFReal n P (j + 2) (y - x)) :=
        (hm_meas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
      exact hsm.integral_prod_right.measurable
    refine ⟨hmeas_next, fun y ↦ by
      rw [ballSumPDFReal_add_two]; exact integral_nonneg fun _ ↦ hm_nn _, fun y ↦ ?_⟩
    have hint_g : Integrable
        (fun x ↦ multivariateGaussianPDFReal 0 ((((j + 2 : ℕ) : ℝ) * P) • 1) (y - x))
        (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) :=
      Integrable.of_bound
        ((measurable_multivariateGaussianPDFReal _ _).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
        ((2 * Real.pi * (((j + 2 : ℕ) : ℝ) * P)) ^ (-(n : ℝ) / 2)) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
            isotropic_gaussian_pdf_formula n 0 (by positivity)]
          exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (by positivity) _).le
            (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
              (by positivity))))
    have hint_f : Integrable (fun x ↦ ballSumPDFReal n P (j + 2) (y - x))
        (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) :=
      Integrable.mono' (hint_g.const_mul (ballApproxConst (j + 2)))
        (hm_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hm_nn _)]; exact hm_le _)
    have h1 : ballSumPDFReal n P (j + 3) y ≤
        ballApproxConst (j + 2) *
          ∫ x, multivariateGaussianPDFReal 0 ((((j + 2 : ℕ) : ℝ) * P) • 1) (y - x)
            ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [ballSumPDFReal_add_two, ← integral_const_mul]
      exact integral_mono hint_f (hint_g.const_mul _) fun x ↦ hm_le (y - x)
    have h2 := oneStep_ball_density_ratio_le hn hm_pos hP y
    rw [show ∫⁻ x, multivariateGaussianPDF 0 ((((j + 2 : ℕ) : ℝ) * P) • 1) (y - x)
            ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R =
          ENNReal.ofReal
            (∫ x, multivariateGaussianPDFReal 0 ((((j + 2 : ℕ) : ℝ) * P) • 1) (y - x)
              ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) R) by
        simpa only [multivariateGaussianPDF_def] using
          (ofReal_integral_eq_lintegral_ofReal hint_g
            (.of_forall fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)).symm,
      multivariateGaussianPDF_def, ← ENNReal.ofReal_mul (by positivity)] at h2
    have h2r := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (multivariateGaussianPDFReal_nonneg _ _ _))).1 h2
    rw [show (((j + 2 : ℕ) : ℝ) + 1) * P = ((j + 3 : ℕ) : ℝ) * P by push_cast; ring] at h2r
    refine (h1.trans (mul_le_mul_of_nonneg_left h2r (ballApproxConst_pos _).le)).trans_eq ?_
    change _ = (ballApproxConst (j + 2) * (Real.exp 8 * Real.sqrt (2 * Real.pi) *
      ((((j + 2 : ℕ) : ℝ) + 1) / ((j + 2 : ℕ) : ℝ)))) * _; ring

public section

/-- Dimension- and variance-uniform MolavianJazi–Laneman normal approximation for sums of `L ≥ 2`
i.i.d. uniform ball vectors (`\label{lem:apx-spherical}`): there exists `κ > 0` depending only on
`L` such that `ballSumMeasure n P L ≤ κ • gaussSumMeasure n P L` for all `P > 0` and `n ≥ 1`. -/
theorem apx_spherical_ball_measure_uniform {L : ℕ} (hL : 2 ≤ L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : ℝ}, 0 < P → ∀ n : ℕ, 1 ≤ n →
      ballSumMeasure n P L ≤ ENNReal.ofReal κ • gaussSumMeasure n P L :=
  ⟨ballApproxConst L, ballApproxConst_pos L, fun hP _ hn ↦ ballSumMeasure_le_const hn hP hL⟩

/-- MolavianJazi–Laneman normal approximation for sums of `L ≥ 2` i.i.d. uniform ball vectors
(`\label{lem:apx-spherical}`, measure form): `ballSumMeasure n P L ≤ κ • gaussSumMeasure n P L`
with `κ > 0` independent of the dimension `n ≥ 1`. -/
theorem apx_spherical_ball_measure {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 1 ≤ n →
      ballSumMeasure n P L ≤ ENNReal.ofReal κ • gaussSumMeasure n P L :=
  ⟨ballApproxConst L, ballApproxConst_pos L, fun _ hn ↦ ballSumMeasure_le_const hn hP hL⟩

/-- MolavianJazi–Laneman normal approximation for sums of `L ≥ 2` i.i.d. uniform ball vectors
(`\label{lem:apx-spherical}`, pointwise density form):
`ballSumPDFReal n P L y ≤ κ * multivariateGaussianPDFReal 0 ((L * P) • 1) y` for all `n ≥ 1` and
`y ∈ ℝⁿ`, with `κ > 0` independent of `n` and `y`. -/
theorem apx_spherical_ball_density {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : EuclideanSpace ℝ (Fin n),
      ballSumPDFReal n P L y ≤
        κ * multivariateGaussianPDFReal 0 (((L : ℝ) * P) • (1 : Matrix (Fin n) (Fin n) ℝ)) y :=
  ⟨ballApproxConst L, ballApproxConst_pos L, fun _ hn ↦
    (ballSumPDFReal_le_const_and_prop hn hP hL).2.2⟩

end

end Papers.arxiv_2211_04406
