/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.LuxemburgNormAPI

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Berezhnoĭ Bounded-Overlap Theorem on Log-Hölder Variable Lebesgue Spaces

Formalizes Theorem 1.1 (`\label{implication1}`, Diening–Harjulehto–Hästö–Růžička 2011,
Theorem 7.3.22) and Corollary 1.1 (`\label{solapamientoacotadoG}`) from Section 1 of Navas,
Pineda, and Urbina, *Boundedness of the Gaussian Riesz potentials on Gaussian variable Lebesgue
spaces* (`arXiv:2208.11864`):

- **Theorem 1.1 (`\label{implication1}`)**: `theorem_logHolder_memBerezhnoiG` proving
  $p \in \mathscr{P}(\mathbb{R}^d) \cap LH(\mathbb{R}^d) \implies p \in \mathcal{G}$.
- **Corollary 1.1 (`\label{solapamientoacotadoG}`)**:
  `corollary_pgammaInf_logHolder_memBerezhnoiG` proving
  $p \in \mathscr{P}(\mathbb{R}^d) \cap \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap
  LH_0(\mathbb{R}^d) \implies p \in \mathcal{G}$.

## Main declarations

- `Papers.«arxiv-2208.11864».theorem_logHolder_memBerezhnoiG`,
  `Papers.«arxiv-2208.11864».corollary_pgammaInf_logHolder_memBerezhnoiG`.

## Source correspondence

- `main.tex`:
  - `\label{implication1}` (lines 178–180, Diening–Harjulehto–Hästö–Růžička Theorem 7.3.22):
    `theorem_logHolder_memBerezhnoiG`.
  - `\label{solapamientoacotadoG}` (lines 208–210):
    `corollary_pgammaInf_logHolder_memBerezhnoiG`.
-/

public section

namespace Papers.arxiv_2208_11864

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal Topology

section BerezhnoiOverlapProof

private lemma tsum_setLIntegral_ball_le_of_isNFiniteBallFamily {d N : ℕ}
    {B : ℕ → EuclideanSpace ℝ (Fin d) × ℝ} (hB : IsNFiniteBallFamily N B)
    {H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hH : Measurable H) :
    ∑' k : ℕ, ∫⁻ x in Metric.ball (B k).1 (B k).2, H x ≤ (N : ℝ≥0∞) * ∫⁻ x, H x := by
  classical
  have hU_meas : ∀ k : ℕ, MeasurableSet (Metric.ball (B k).1 (B k).2) := fun _ ↦
    Metric.isOpen_ball.measurableSet
  have hind : ∀ k : ℕ, (∫⁻ x in Metric.ball (B k).1 (B k).2, H x) =
      ∫⁻ x, (Metric.ball (B k).1 (B k).2).indicator H x := fun k ↦
    (lintegral_indicator (hU_meas k) H).symm
  simp_rw [hind]
  rw [← lintegral_tsum fun k ↦ (hH.indicator (hU_meas k)).aemeasurable,
    ← lintegral_const_mul _ hH]
  refine lintegral_mono fun x ↦ ?_
  let S : Set ℕ := {k : ℕ | x ∈ Metric.ball (B k).1 (B k).2}
  have hS_enc : S.encard ≤ (N : ℕ∞) := hB.2 x
  have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS_enc.trans_lt (ENat.natCast_lt_top N))
  have hS_card : hS_fin.toFinset.card ≤ N := by
    have h1 : (hS_fin.toFinset.card : ℕ∞) ≤ (N : ℕ∞) := by
      rwa [← hS_fin.encard_eq_coe_toFinset_card]
    exact Nat.cast_le.mp h1
  have htsum_eq : (∑' k : ℕ, (Metric.ball (B k).1 (B k).2).indicator H x) =
      ∑ k ∈ hS_fin.toFinset, H x := by
    have hsum := tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := hS_fin.toFinset)
      (f := fun k ↦ (Metric.ball (B k).1 (B k).2).indicator H x) fun k hk ↦
      Set.indicator_of_notMem (fun hx ↦ hk (hS_fin.mem_toFinset.mpr (by exact hx))) H
    rw [hsum]
    exact Finset.sum_congr rfl fun k hk ↦
      Set.indicator_of_mem (show x ∈ Metric.ball (B k).1 (B k).2 from hS_fin.mem_toFinset.mp hk) H
  rw [htsum_eq, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hS_card) (H x)

private noncomputable def decayWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.exp 1 + ‖x‖) ^ (-((d : ℝ) + 1))

private lemma decayWeight_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 < decayWeight d x :=
  Real.rpow_pos_of_pos (by linarith [Real.exp_pos 1, norm_nonneg x]) _

private lemma decayWeight_continuous {d : ℕ} : Continuous (decayWeight d) :=
  (continuous_const.add continuous_norm).rpow_const
    (fun x ↦ Or.inl (by change Real.exp 1 + ‖x‖ ≠ 0; positivity))

private lemma decayWeight_integrable {d : ℕ} : Integrable (decayWeight d) volume := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + 1 := by
    simp [finrank_euclideanSpace]
  refine (integrable_one_add_norm (μ := volume) hfin).mono'
    decayWeight_continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have he : 1 + ‖x‖ ≤ Real.exp 1 + ‖x‖ := by linarith [Real.one_le_exp zero_le_one]
  rw [Real.norm_of_nonneg (decayWeight_pos x).le]
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h1) he (by linarith)

private lemma decayWeight_integral_pos {d : ℕ} (hd : 0 < d) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), decayWeight d x := by
  let s : ℝ := 1 / Real.sqrt d
  have hs_pos : 0 < s := div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  let Q : AxisCube d := ⟨0, s, hs_pos⟩
  have hQ_sub : Q.toSet ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm := Q.norm_sub_center_le hy
    simp only [Q, sub_zero] at hnorm
    have hmul : Real.sqrt d * (s / 2) = 1 / 2 := by
      dsimp only [s]
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne']
    linarith
  have hlow : (Real.exp 1 + 1) ^ (-((d : ℝ) + 1)) * Q.volume ≤
      ∫ x in Q.toSet, decayWeight d x := by
    have hconst : (Real.exp 1 + 1) ^ (-((d : ℝ) + 1)) * Q.volume =
        ∫ _ in Q.toSet, (Real.exp 1 + 1) ^ (-((d : ℝ) + 1)) := by
      rw [setIntegral_const, measureReal_def, Q.measureReal_toSet, smul_eq_mul, mul_comm]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := Q.measure_toSet_ne_top))
      decayWeight_integrable.integrableOn Q.measurableSet_toSet fun x hx ↦ ?_
    have hx_le : ‖x‖ ≤ 1 := by
      have := hQ_sub hx
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hpos_Q : 0 < (Real.exp 1 + 1) ^ (-((d : ℝ) + 1)) * Q.volume :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) Q.volume_pos
  have hle_all : ∫ x in Q.toSet, decayWeight d x ≤
      ∫ x : EuclideanSpace ℝ (Fin d), decayWeight d x :=
    setIntegral_le_integral decayWeight_integrable
      (Eventually.of_forall fun x ↦ (decayWeight_pos x).le)
  linarith

private lemma setIntegral_decayWeight_ball_ge {d : ℕ} (hd : 0 < d)
    {c z : EuclideanSpace ℝ (Fin d)} {r s R : ℝ} (hs : 0 < s)
    (hsub : Metric.ball z s ⊆ Metric.ball c r)
    (hnorm : ∀ y ∈ Metric.ball z s, ‖y‖ ≤ R) :
    (s / Real.sqrt d) ^ d * (Real.exp 1 + R) ^ (-((d : ℝ) + 1)) ≤
      ∫ x in Metric.ball c r, decayWeight d x := by
  let Q : AxisCube d := ⟨z, s / Real.sqrt d, div_pos hs (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))⟩
  have hQ_sub_z : Q.toSet ⊆ Metric.ball z s := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_y := Q.norm_sub_center_le hy
    have hmul : Real.sqrt d * (Q.sideLength / 2) = s / 2 := by
      dsimp only [Q]
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne']
    linarith
  have hconst : (s / Real.sqrt d) ^ d * (Real.exp 1 + R) ^ (-((d : ℝ) + 1)) =
      ∫ _ in Q.toSet, (Real.exp 1 + R) ^ (-((d : ℝ) + 1)) := by
    rw [setIntegral_const, measureReal_def, Q.measureReal_toSet, Q.volume_def, smul_eq_mul]
  calc (s / Real.sqrt d) ^ d * (Real.exp 1 + R) ^ (-((d : ℝ) + 1))
      = ∫ _ in Q.toSet, (Real.exp 1 + R) ^ (-((d : ℝ) + 1)) := hconst
    _ ≤ ∫ x in Q.toSet, decayWeight d x := by
        refine setIntegral_mono_on (integrableOn_const (hs := Q.measure_toSet_ne_top))
          decayWeight_integrable.integrableOn Q.measurableSet_toSet fun y hy ↦ ?_
        have hpos_base : 0 < Real.exp 1 + ‖y‖ := by linarith [Real.exp_pos 1, norm_nonneg y]
        exact Real.rpow_le_rpow_of_nonpos hpos_base
          (by linarith [hnorm y (hQ_sub_z hy)]) (by linarith)
    _ ≤ ∫ x in Metric.ball c r, decayWeight d x :=
        setIntegral_mono_set decayWeight_integrable.integrableOn
          (Eventually.of_forall fun y ↦ (decayWeight_pos y).le)
          (Eventually.of_forall (hQ_sub_z.trans hsub))

private lemma ball_inv_weight_small {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r → r ≤ 1 →
      (∫ x : EuclideanSpace ℝ (Fin d), decayWeight d x) /
          (∫ x in Metric.ball c r, decayWeight d x) ≤
        C * r ^ (-(d : ℝ)) * (Real.exp 1 + ‖c‖ + 1) ^ (d + 1) := by
  let I_W := ∫ x : EuclideanSpace ℝ (Fin d), decayWeight d x
  have hI_pos : 0 < I_W := decayWeight_integral_pos hd
  let C : ℝ := max 1 (I_W * (Real.sqrt d) ^ d)
  refine ⟨C, le_max_left 1 _, fun c r hr0 hr1 ↦ ?_⟩
  have hge := setIntegral_decayWeight_ball_ge (R := ‖c‖ + 1) hd hr0
    (Subset.rfl : Metric.ball c r ⊆ Metric.ball c r)
    (fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have htri : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := by simpa using norm_add_le c (y - c)
      linarith)
  have hge2 : (r / Real.sqrt d) ^ d * (Real.exp 1 + (‖c‖ + 1)) ^ (-((d : ℝ) + 1)) ≤
      ∫ x in Metric.ball c r, decayWeight d x := hge
  have hbase_pos : 0 < Real.exp 1 + ‖c‖ + 1 := by linarith [Real.exp_pos 1, norm_nonneg c]
  have hpow_neg : (Real.exp 1 + (‖c‖ + 1)) ^ (-((d : ℝ) + 1)) =
      ((Real.exp 1 + ‖c‖ + 1) ^ (d + 1))⁻¹ := by
    rw [show Real.exp 1 + (‖c‖ + 1) = Real.exp 1 + ‖c‖ + 1 by ring,
      Real.rpow_neg hbase_pos.le, ← Real.rpow_natCast]
    norm_cast
  calc I_W / ∫ x in Metric.ball c r, decayWeight d x
      ≤ I_W / ((r / Real.sqrt d) ^ d * (Real.exp 1 + (‖c‖ + 1)) ^ (-((d : ℝ) + 1))) :=
        div_le_div_of_nonneg_left hI_pos.le (by positivity) hge2
    _ = (I_W * (Real.sqrt d) ^ d) * r ^ (-(d : ℝ)) * (Real.exp 1 + ‖c‖ + 1) ^ (d + 1) := by
        rw [div_pow, hpow_neg, Real.rpow_neg hr0.le, Real.rpow_natCast]
        have hr_ne : r ^ d ≠ 0 := pow_ne_zero d hr0.ne'
        have hsq_ne : (Real.sqrt d) ^ d ≠ 0 :=
          pow_ne_zero d (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
        have hbase_ne : (Real.exp 1 + ‖c‖ + 1) ^ (d + 1) ≠ 0 := pow_ne_zero _ hbase_pos.ne'
        field_simp [hr_ne, hsq_ne, hbase_ne]
    _ ≤ C * r ^ (-(d : ℝ)) * (Real.exp 1 + ‖c‖ + 1) ^ (d + 1) := by
        gcongr
        exact le_max_right 1 _

private lemma ball_inv_weight_large {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 1 < r → x ∈ Metric.ball c r →
      (∫ y : EuclideanSpace ℝ (Fin d), decayWeight d y) /
          (∫ y in Metric.ball c r, decayWeight d y) ≤
        C * (Real.exp 1 + ‖x‖ + 1) ^ (d + 1) := by
  let I_W := ∫ y : EuclideanSpace ℝ (Fin d), decayWeight d y
  have hI_pos : 0 < I_W := decayWeight_integral_pos hd
  let C : ℝ := max 1 (I_W * (2 * Real.sqrt d) ^ d)
  refine ⟨C, le_max_left 1 _, fun c x r hr1 hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hexists_z : ∃ z : EuclideanSpace ℝ (Fin d),
      Metric.ball z (1 / 2) ⊆ Metric.ball c r ∧
      ∀ y ∈ Metric.ball z (1 / 2), ‖y‖ ≤ ‖x‖ + 1 := by
    by_cases hxc : ‖x - c‖ < 1 / 2
    · refine ⟨c, Metric.ball_subset_ball (by linarith), fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      have hyx : ‖y - x‖ ≤ ‖y - c‖ + ‖c - x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - c) (c - x)
      rw [norm_sub_rev c x] at hyx
      linarith
    · push Not at hxc
      let z : EuclideanSpace ℝ (Fin d) := x + (1 / (2 * ‖c - x‖)) • (c - x)
      have hcx_pos : 0 < ‖c - x‖ := by rw [norm_sub_rev]; linarith
      have hzx : ‖z - x‖ = 1 / 2 := by
        dsimp only [z]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hcx_pos.ne']
      have hzc : ‖z - c‖ = ‖c - x‖ - 1 / 2 := by
        have hid : z - c = (1 - 1 / (2 * ‖c - x‖)) • (x - c) := by
          dsimp only [z]; rw [sub_smul, one_smul, ← neg_sub c x, smul_neg]; abel
        have hc_ge : 1 / (2 * ‖c - x‖) ≤ 1 := by
          rw [div_le_one (by positivity), norm_sub_rev]; linarith
        rw [hid, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc_ge), norm_sub_rev x c,
          sub_mul, one_mul]
        field_simp [hcx_pos.ne']
      refine ⟨z, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have htri : ‖y - c‖ ≤ ‖y - z‖ + ‖z - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - c)
        rw [hzc, norm_sub_rev c x] at htri
        linarith
      · rw [Metric.mem_ball, dist_eq_norm] at hy
        have htri1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
        have htri2 : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - x)
        linarith
  obtain ⟨z, hz_sub, hz_norm⟩ := hexists_z
  have hge := setIntegral_decayWeight_ball_ge hd (by norm_num : (0 : ℝ) < 1 / 2) hz_sub hz_norm
  have hbase_pos : 0 < Real.exp 1 + ‖x‖ + 1 := by linarith [Real.exp_pos 1, norm_nonneg x]
  have hpow_half : ((1 / 2 : ℝ) / Real.sqrt d) ^ d = ((2 * Real.sqrt d) ^ d)⁻¹ := by
    rw [div_div, one_div, inv_pow, mul_comm 2 (Real.sqrt d)]
  have hpow_neg : (Real.exp 1 + (‖x‖ + 1)) ^ (-((d : ℝ) + 1)) =
      ((Real.exp 1 + ‖x‖ + 1) ^ (d + 1))⁻¹ := by
    rw [show Real.exp 1 + (‖x‖ + 1) = Real.exp 1 + ‖x‖ + 1 by ring,
      Real.rpow_neg hbase_pos.le, ← Real.rpow_natCast]
    norm_cast
  calc I_W / ∫ y in Metric.ball c r, decayWeight d y
      ≤ I_W / (((1 / 2 : ℝ) / Real.sqrt d) ^ d *
          (Real.exp 1 + (‖x‖ + 1)) ^ (-((d : ℝ) + 1))) :=
        div_le_div_of_nonneg_left hI_pos.le (by positivity) hge
    _ = (I_W * (2 * Real.sqrt d) ^ d) * (Real.exp 1 + ‖x‖ + 1) ^ (d + 1) := by
        rw [hpow_half, hpow_neg]
        have h1 : (2 * Real.sqrt d) ^ d ≠ 0 :=
          pow_ne_zero d (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne')
        have h2 : (Real.exp 1 + ‖x‖ + 1) ^ (d + 1) ≠ 0 := pow_ne_zero _ hbase_pos.ne'
        field_simp [h1, h2]
    _ ≤ C * (Real.exp 1 + ‖x‖ + 1) ^ (d + 1) := by
        gcongr
        exact le_max_right 1 _

private lemma rpow_sub_log_le {A B M s K δ D : ℝ} (hA1 : 1 ≤ A) (hB0 : 0 ≤ B)
    (hM1 : 1 ≤ M) (hs0 : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδD : δ ≤ D)
    (hAB : A ≤ M * (Real.exp 1 + B) ^ s)
    (hδ_log : δ ≤ K / Real.log (Real.exp 1 + B)) :
    A ^ δ ≤ M ^ D * Real.exp (K * s) := by
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + B) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + B) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_pos : 0 < Real.log (Real.exp 1 + B) := zero_lt_one.trans_le hlog_ge1
  have hbase_pos : 0 < Real.exp 1 + B := by linarith [Real.exp_pos 1]
  have hrpow1 : A ^ δ ≤ (M * (Real.exp 1 + B) ^ s) ^ δ :=
    Real.rpow_le_rpow (by linarith) hAB hδ0
  rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hbase_pos.le s),
    ← Real.rpow_mul hbase_pos.le] at hrpow1
  have hM_le : M ^ δ ≤ M ^ D := Real.rpow_le_rpow_of_exponent_le hM1 hδD
  have hB_le : (Real.exp 1 + B) ^ (s * δ) ≤ Real.exp (K * s) := by
    rw [Real.rpow_def_of_pos hbase_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := (le_div_iff₀ hlog_pos).mp hδ_log
    calc Real.log (Real.exp 1 + B) * (s * δ) = s * (δ * Real.log (Real.exp 1 + B)) := by ring
      _ ≤ s * K := mul_le_mul_of_nonneg_left hmul hs0
      _ = K * s := mul_comm s K
  exact hrpow1.trans (mul_le_mul hM_le hB_le (Real.rpow_nonneg hbase_pos.le _) (by positivity))

private lemma expInfUniv_le_of_isLogHolderAtInf {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP0 p)
    {pInf C₂ : ℝ} (hC₂ : 0 < C₂)
    (hbd : ∀ x : EuclideanSpace ℝ (Fin d), |p x - pInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖)) :
    expInfUniv p ≤ pInf := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := expInfUniv p - pInf
  have hδ : 0 < δ := sub_pos.mpr hlt
  let R : ℝ := Real.exp (C₂ / δ) + 1
  have hR_pos : 0 < R := by positivity
  let x0 : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single ⟨0, hd⟩ 1
  have hx0_norm : ‖x0‖ = R := by simp [x0, norm_smul, Real.norm_of_nonneg hR_pos.le]
  have hlog_gt : C₂ / δ < Real.log (Real.exp 1 + ‖x0‖) := by
    rw [hx0_norm]
    calc C₂ / δ = Real.log (Real.exp (C₂ / δ)) := (Real.log_exp _).symm
      _ < Real.log (Real.exp 1 + R) :=
        Real.log_lt_log (Real.exp_pos _) (by dsimp [R]; linarith [Real.exp_pos 1])
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖x0‖) := (div_pos hC₂ hδ).trans hlog_gt
  have hdiv_lt : C₂ / Real.log (Real.exp 1 + ‖x0‖) < δ := by
    rw [div_lt_iff₀ hlog_pos]
    have hmul := (div_lt_iff₀ hδ).mp hlog_gt
    linarith
  have hpx0 : expInfUniv p ≤ p x0 := hp.expInfUniv_le x0
  have habs : δ ≤ |p x0 - pInf| := by dsimp [δ]; linarith [le_abs_self (p x0 - pInf)]
  linarith [hbd x0]

private lemma ball_varLpNorm_le_rpow_expSup {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemP q) {U : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hα_le : ∫⁻ x in U, ENNReal.ofReal |u x| ^ q x ≤ ENNReal.ofReal μ)
    (hU_ne : U.Nonempty) :
    varLpNorm q Set.univ (U.indicator u) ≤ ENNReal.ofReal (μ ^ (1 / expSup q U)) := by
  have hP0 := hq.memP1.memP0
  obtain ⟨c₀, hc₀⟩ := hU_ne
  have hq_hi_pos : 0 < expSup q U := (hP0.pos c₀).trans_le (hP0.le_expSup hc₀)
  let η : ℝ := μ ^ (1 / expSup q U)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hμ0 _
  refine varLpNorm_le_of_varModular_le_one (ENNReal.ofReal_pos.mpr hη_pos)
    ENNReal.ofReal_lt_top ?_
  rw [ENNReal.toReal_ofReal hη_pos.le, varModular_def, Measure.restrict_univ]
  have hpt : ∀ x, ENNReal.ofReal |U.indicator u x / η| ^ q x ≤
      U.indicator (fun y ↦ (ENNReal.ofReal μ)⁻¹ * ENNReal.ofReal |u y| ^ q y) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hqx_le : q x ≤ expSup q U := hP0.le_expSup hx
      have hqx_pos : 0 < q x := hP0.pos x
      have hexp_le : q x / expSup q U ≤ 1 := (div_le_one hq_hi_pos).mpr hqx_le
      have hpow_ge : μ ≤ μ ^ (q x / expSup q U) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1 hexp_le
      have hη_pow : η ^ q x = μ ^ (q x / expSup q U) := by
        dsimp only [η]; rw [← Real.rpow_mul hμ0.le, one_div_mul_eq_div]
      have hinv_le : (η ^ q x)⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ0 (by linarith)
      rw [abs_div, abs_of_pos hη_pos,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg (abs_nonneg _) hη_pos.le) hqx_pos.le,
        Real.div_rpow (abs_nonneg _) hη_pos.le, div_eq_inv_mul,
        ← ENNReal.ofReal_inv_of_pos hμ0,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqx_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hμ0.le)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_div, abs_zero,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (hP0.pos x)]
  calc ∫⁻ x, ENNReal.ofReal |U.indicator u x / η| ^ q x
      ≤ ∫⁻ x, U.indicator (fun y ↦ (ENNReal.ofReal μ)⁻¹ * ENNReal.ofReal |u y| ^ q y) x :=
        lintegral_mono hpt
    _ = (ENNReal.ofReal μ)⁻¹ * ∫⁻ x in U, ENNReal.ofReal |u x| ^ q x := by
        rw [lintegral_indicator hU_meas,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hμ0).ne')]
    _ ≤ (ENNReal.ofReal μ)⁻¹ * ENNReal.ofReal μ := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hμ0).ne' ENNReal.ofReal_ne_top

private lemma ball_varLpNorm_ball_shift {d : ℕ} (hd : 0 < d) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemP q) {qInf C₁ C₂ : ℝ} (hqInf : expInfUniv q ≤ qInf) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hloc : ∀ x y : EuclideanSpace ℝ (Fin d),
      |q x - q y| ≤ C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖))
    (hinf : ∀ x : EuclideanSpace ℝ (Fin d), |q x - qInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖)) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (_hr0 : 0 < r)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1)
      (_hmod : ∫⁻ x in Metric.ball c r, ENNReal.ofReal |u x| ^ q x ≤ ENNReal.ofReal α),
      let θ := min 1 ((∫ y in Metric.ball c r, decayWeight d y) /
        (∫ y : EuclideanSpace ℝ (Fin d), decayWeight d y))
      let μ := max α θ
      let qRef := if r ≤ 1 then q c else qInf
      varLpNorm q Set.univ ((Metric.ball c r).indicator u) ≤
        ENNReal.ofReal (C_s * μ ^ (1 / qRef)) := by
  let I_W := ∫ y : EuclideanSpace ℝ (Fin d), decayWeight d y
  have hI_pos : 0 < I_W := decayWeight_integral_pos hd
  obtain ⟨Cw_sm, hCw_sm1, hw_sm⟩ := ball_inv_weight_small (d := d) hd
  obtain ⟨Cw_lg, hCw_lg1, hw_lg⟩ := ball_inv_weight_large (d := d) hd
  have hqMin_gt1 : 1 < expInfUniv q := hq.2.1
  have hqMin_pos : 0 < expInfUniv q := zero_lt_one.trans hqMin_gt1
  have hqInf_gt1 : 1 < qInf := hqMin_gt1.trans_le hqInf
  have hqInf_pos : 0 < qInf := zero_lt_one.trans hqInf_gt1
  let K₁ : ℝ := C₁ / (expInfUniv q) ^ 2
  let K₂ : ℝ := C₂ / (expInfUniv q * qInf)
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let C_loc : ℝ :=
    Real.exp (K₁ * (d : ℝ)) *
      max (Cw_sm * (Real.exp 1 + 3) ^ (d + 1))
        ((Cw_sm * (2 : ℝ) ^ (d + 1)) * Real.exp ((2 * K₂) * ((d : ℝ) + 1)))
  let C_inf : ℝ := (Cw_lg * (2 : ℝ) ^ (d + 1)) * Real.exp (K₂ * ((d : ℝ) + 1))
  let C_s : ℝ := 2 * max 1 (max C_loc C_inf)
  have hC_loc_ge1 : 1 ≤ C_loc := by
    have h1 : 1 ≤ Real.exp (K₁ * (d : ℝ)) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ Cw_sm * (Real.exp 1 + 3) ^ (d + 1) := by
      have : 1 ≤ (Real.exp 1 + 3) ^ (d + 1) :=
        one_le_pow₀ (by linarith [Real.one_le_exp zero_le_one])
      nlinarith
    exact one_le_mul_of_one_le_of_one_le h1 (h2.trans (le_max_left _ _))
  refine ⟨C_s, by positivity, fun c r hr0 u α hα0 hα1 hmod ↦ ?_⟩
  intro θ μ qRef
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c r
  have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hU_ne : U.Nonempty := ⟨c, Metric.mem_ball_self hr0⟩
  have hball_int_pos : 0 < ∫ y in U, decayWeight d y := by
    have hge := setIntegral_decayWeight_ball_ge (R := ‖c‖ + r) hd hr0 Subset.rfl fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have htri : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := by simpa using norm_add_le c (y - c)
      linarith
    have hbase_pos : 0 < Real.exp 1 + (‖c‖ + r) := by linarith [Real.exp_pos 1, norm_nonneg c]
    have hpos : 0 < (r / Real.sqrt d) ^ d * (Real.exp 1 + (‖c‖ + r)) ^ (-((d : ℝ) + 1)) := by
      positivity
    linarith
  have hball_int_le : (∫ y in U, decayWeight d y) ≤ I_W :=
    setIntegral_le_integral decayWeight_integrable
      (Eventually.of_forall fun y ↦ (decayWeight_pos y).le)
  have hratio_eq : θ = (∫ y in U, decayWeight d y) / I_W := by
    dsimp only [θ]
    exact min_eq_right ((div_le_one hI_pos).mpr hball_int_le)
  have hθ_pos : 0 < θ := by rw [hratio_eq]; exact div_pos hball_int_pos hI_pos
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hμ_pos : 0 < μ := lt_of_lt_of_le hθ_pos (le_max_right α θ)
  have hμ_le1 : μ ≤ 1 := max_le hα1 hθ_le1
  have hα_le_μ : α ≤ μ := le_max_left α θ
  have hmod_μ : ∫⁻ x in U, ENNReal.ofReal |u x| ^ q x ≤ ENNReal.ofReal μ :=
    hmod.trans (ENNReal.ofReal_le_ofReal hα_le_μ)
  have hball_norm := ball_varLpNorm_le_rpow_expSup hq hU_meas hμ_pos hμ_le1 hmod_μ hU_ne
  refine hball_norm.trans (ENNReal.ofReal_le_ofReal ?_)
  let q_hi : ℝ := expSup q U
  have hq_hi_ge : expInfUniv q ≤ q_hi := (hq.memP1.memP0.expInfUniv_le c).trans
    (hq.memP1.memP0.le_expSup (Metric.mem_ball_self hr0))
  have hq_hi_pos : 0 < q_hi := hqMin_pos.trans_le hq_hi_ge
  have hqRef_ge : expInfUniv q ≤ qRef := by
    dsimp only [qRef]
    split_ifs
    · exact hq.memP1.memP0.expInfUniv_le c
    · exact hqInf
  have hqRef_pos : 0 < qRef := hqMin_pos.trans_le hqRef_ge
  have hqRef_le_one : 1 / qRef ≤ 1 := by
    rw [div_le_one hqRef_pos]; exact hqMin_gt1.le.trans hqRef_ge
  by_cases hμ1 : μ = 1
  · rw [hμ1, Real.one_rpow, Real.one_rpow, mul_one]
    have : 1 ≤ max 1 (max C_loc C_inf) := le_max_left _ _
    dsimp only [C_s]; linarith
  · have hμ_lt1 : μ < 1 := lt_of_le_of_ne hμ_le1 hμ1
    have hlog_inv_pos : 0 < Real.log μ⁻¹ := Real.log_pos ((one_lt_inv₀ hμ_pos).mpr hμ_lt1)
    let ε₀ : ℝ := Real.log 2 / Real.log μ⁻¹ * (expInfUniv q) ^ 2
    have hε₀_pos : 0 < ε₀ := by positivity
    have hbdd_U : BddAbove (q '' U) := hq.2.2.mono (Set.image_subset_range q U)
    have hq_img_ne : (q '' U).Nonempty := ⟨q c, ⟨c, Metric.mem_ball_self hr0, rfl⟩⟩
    obtain ⟨_, ⟨x, hxU, rfl⟩, hx_near⟩ :=
      exists_lt_of_lt_csSup hq_img_ne (sub_lt_self q_hi hε₀_pos)
    have hqx_le : q x ≤ q_hi := hq.memP1.memP0.le_expSup hxU
    have hqx_ge : expInfUniv q ≤ q x := hq.memP1.memP0.expInfUniv_le x
    have hqx_pos : 0 < q x := hqMin_pos.trans_le hqx_ge
    have hgap_nn : 0 ≤ 1 / q x - 1 / q_hi := by
      have : 1 / q_hi ≤ 1 / q x := one_div_le_one_div_of_le hqx_pos hqx_le
      linarith
    have hgap_le : 1 / q x - 1 / q_hi ≤ Real.log 2 / Real.log μ⁻¹ := by
      have hden : (expInfUniv q) ^ 2 ≤ q x * q_hi := by nlinarith
      calc 1 / q x - 1 / q_hi = (q_hi - q x) / (q x * q_hi) := by
            field_simp [hqx_pos.ne', hq_hi_pos.ne']
        _ ≤ ε₀ / (expInfUniv q) ^ 2 :=
            div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hqMin_pos) hden
        _ = Real.log 2 / Real.log μ⁻¹ := by
            dsimp only [ε₀]; field_simp [(sq_pos_of_pos hqMin_pos).ne']
    have hnear_pow : (μ⁻¹) ^ (1 / q x - 1 / q_hi) ≤ 2 := by
      rw [Real.rpow_def_of_pos (inv_pos.mpr hμ_pos)]
      calc Real.exp (Real.log μ⁻¹ * (1 / q x - 1 / q_hi))
          ≤ Real.exp (Real.log 2) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := (le_div_iff₀ hlog_inv_pos).mp hgap_le
            linarith
        _ = 2 := Real.exp_log zero_lt_two
    let δ : ℝ := |1 / qRef - 1 / q x|
    have hδ0 : 0 ≤ δ := abs_nonneg _
    have hδ1 : δ ≤ 1 := by
      have h1 : 0 ≤ 1 / q x := by positivity
      have h2 : 1 / q x ≤ 1 := (div_le_one hqx_pos).mpr (hqMin_gt1.le.trans hqx_ge)
      have h3 : 0 ≤ 1 / qRef := by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hinv_θ_ge1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ_pos).mpr hθ_le1
    have hinv_μ_le_θ : μ⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ_pos (le_max_right α θ)
    have hshift_bound : θ⁻¹ ^ δ ≤ max C_loc C_inf := by
      have hinv_θ_eq : θ⁻¹ = I_W / ∫ y in U, decayWeight d y := by
        rw [hratio_eq, inv_div]
      by_cases hr1 : r ≤ 1
      · have hqRef_eq : qRef = q c := by dsimp [qRef]; simp [hr1]
        have hδ_eq : δ = |1 / q c - 1 / q x| := by dsimp [δ]; rw [hqRef_eq]
        have hw := hw_sm c hr0 hr1
        rw [show Metric.ball c r = U from rfl, ← hinv_θ_eq] at hw
        let F1 : ℝ := r ^ (-(d : ℝ))
        let F2 : ℝ := Cw_sm * (Real.exp 1 + ‖c‖ + 1) ^ (d + 1)
        have hF1_ge1 : 1 ≤ F1 := by
          dsimp only [F1]
          rw [Real.rpow_neg hr0.le, ← one_div]
          exact (one_le_div (by positivity)).mpr (Real.rpow_le_one hr0.le hr1 (Nat.cast_nonneg d))
        have hF2_ge1 : 1 ≤ F2 := by
          dsimp only [F2]
          exact one_le_mul_of_one_le_of_one_le hCw_sm1
            (one_le_pow₀ (by linarith [Real.one_le_exp zero_le_one, norm_nonneg c]))
        have hF_prod : θ⁻¹ ≤ F1 * F2 := by
          calc θ⁻¹ ≤ Cw_sm * r ^ (-(d : ℝ)) * (Real.exp 1 + ‖c‖ + 1) ^ (d + 1) := hw
            _ = F1 * F2 := by dsimp [F1, F2]; ring
        have hF1_pow : F1 ^ δ ≤ Real.exp (K₁ * (d : ℝ)) := by
          by_cases hxc : x = c
          · rw [hxc, sub_self, abs_zero] at hδ_eq
            rw [hδ_eq, Real.rpow_zero]
            exact Real.one_le_exp (by positivity)
          · have hxc_pos : 0 < ‖c - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxc))
            have hxc_lt : ‖c - x‖ < r := by
              rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hxU; exact hxU
            have hlog_mono : Real.log (Real.exp 1 + 1 / r) ≤
                Real.log (Real.exp 1 + 1 / ‖c - x‖) := by
              refine Real.log_le_log (by positivity) ?_
              have : 1 / r ≤ 1 / ‖c - x‖ := one_div_le_one_div_of_le hxc_pos hxc_lt.le
              linarith
            have hlog_sm_pos : 0 < Real.log (Real.exp 1 + 1 / r) := by
              have h0r : (0 : ℝ) ≤ 1 / r := by positivity
              have h1 : Real.exp 1 ≤ Real.exp 1 + 1 / r := by linarith
              calc (0 : ℝ) < 1 := zero_lt_one
                _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log (Real.exp 1 + 1 / r) := Real.log_le_log (Real.exp_pos 1) h1
            have hδ_loc : δ ≤ K₁ / Real.log (Real.exp 1 + 1 / r) := by
              rw [hδ_eq]
              have hqc_ge : expInfUniv q ≤ q c := hq.memP1.memP0.expInfUniv_le c
              have hqc_pos : 0 < q c := hqMin_pos.trans_le hqc_ge
              have hden : (expInfUniv q) ^ 2 ≤ q c * q x := by nlinarith
              have hid : 1 / q c - 1 / q x = (q x - q c) / (q c * q x) := by
                field_simp [hqc_pos.ne', hqx_pos.ne']
              calc |1 / q c - 1 / q x| = |q c - q x| / (q c * q x) := by
                    rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos hqc_pos hqx_pos)]
                _ ≤ (C₁ / Real.log (Real.exp 1 + 1 / ‖c - x‖)) / (expInfUniv q) ^ 2 :=
                    div_le_div₀ (div_nonneg hC₁.le (hlog_sm_pos.trans_le hlog_mono).le) (hloc c x)
                      (sq_pos_of_pos hqMin_pos) hden
                _ ≤ (C₁ / Real.log (Real.exp 1 + 1 / r)) / (expInfUniv q) ^ 2 := by
                    gcongr
                _ = K₁ / Real.log (Real.exp 1 + 1 / r) := by dsimp [K₁]; ring
            have hAB : F1 ≤ 1 * (Real.exp 1 + 1 / r) ^ (d : ℝ) := by
              dsimp only [F1]
              rw [one_mul, Real.rpow_neg hr0.le, ← one_div, Real.rpow_natCast, Real.rpow_natCast,
                ← one_div_pow]
              exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_pos 1]) d
            have hsub := rpow_sub_log_le hF1_ge1 (by positivity) le_rfl (Nat.cast_nonneg d)
              hδ0 hδ1 hAB hδ_loc
            simpa using hsub
        have hF2_pow : F2 ^ δ ≤ max (Cw_sm * (Real.exp 1 + 3) ^ (d + 1))
            ((Cw_sm * (2 : ℝ) ^ (d + 1)) * Real.exp ((2 * K₂) * ((d : ℝ) + 1))) := by
          by_cases hc2 : ‖c‖ ≤ 2
          · refine le_trans ?_ (le_max_left _ _)
            have hF2_le : F2 ≤ Cw_sm * (Real.exp 1 + 3) ^ (d + 1) := by
              dsimp only [F2]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
            calc F2 ^ δ ≤ F2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hF2_ge1 hδ1
              _ = F2 := Real.rpow_one F2
              _ ≤ Cw_sm * (Real.exp 1 + 3) ^ (d + 1) := hF2_le
          · push Not at hc2
            refine le_trans ?_ (le_max_right _ _)
            have hx_ge : ‖c‖ / 2 ≤ ‖x‖ := by
              rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hxU
              have htri : ‖c‖ ≤ ‖x‖ + ‖c - x‖ := by simpa using norm_add_le x (c - x)
              linarith
            have hc_ge : ‖c‖ / 2 ≤ ‖c‖ := by linarith [norm_nonneg c]
            have hlog_pos_half : 0 < Real.log (Real.exp 1 + ‖c‖ / 2) := by
              calc (0 : ℝ) < 1 := zero_lt_one
                _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log (Real.exp 1 + ‖c‖ / 2) :=
                    Real.log_le_log (Real.exp_pos 1) (by linarith [norm_nonneg c])
            have hinv_decay : ∀ z : EuclideanSpace ℝ (Fin d),
                |1 / q z - 1 / qInf| ≤ K₂ / Real.log (Real.exp 1 + ‖z‖) := by
              intro z
              have hqz_ge : expInfUniv q ≤ q z := hq.memP1.memP0.expInfUniv_le z
              have hqz_pos : 0 < q z := hqMin_pos.trans_le hqz_ge
              have hden : expInfUniv q * qInf ≤ q z * qInf :=
                mul_le_mul_of_nonneg_right hqz_ge hqInf_pos.le
              have hid : 1 / q z - 1 / qInf = (qInf - q z) / (q z * qInf) := by
                field_simp [hqz_pos.ne', hqInf_pos.ne']
              have hlog_nn : 0 ≤ Real.log (Real.exp 1 + ‖z‖) :=
                Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one, norm_nonneg z])
              calc |1 / q z - 1 / qInf| = |q z - qInf| / (q z * qInf) := by
                    rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos hqz_pos hqInf_pos)]
                _ ≤ (C₂ / Real.log (Real.exp 1 + ‖z‖)) / (expInfUniv q * qInf) :=
                    div_le_div₀ (div_nonneg hC₂.le hlog_nn) (hinf z)
                      (mul_pos hqMin_pos hqInf_pos) hden
                _ = K₂ / Real.log (Real.exp 1 + ‖z‖) := by dsimp [K₂]; ring
            have hδ_inf : δ ≤ (2 * K₂) / Real.log (Real.exp 1 + ‖c‖ / 2) := by
              rw [hδ_eq]
              have htri : |1 / q c - 1 / q x| ≤ |1 / q c - 1 / qInf| + |1 / q x - 1 / qInf| := by
                calc |1 / q c - 1 / q x| ≤ |1 / q c - 1 / qInf| + |1 / qInf - 1 / q x| :=
                      abs_sub_le (1 / q c) (1 / qInf) (1 / q x)
                  _ = |1 / q c - 1 / qInf| + |1 / q x - 1 / qInf| := by
                      rw [abs_sub_comm (1 / qInf) (1 / q x)]
              have h1 : K₂ / Real.log (Real.exp 1 + ‖c‖) ≤
                  K₂ / Real.log (Real.exp 1 + ‖c‖ / 2) := by gcongr
              have h2 : K₂ / Real.log (Real.exp 1 + ‖x‖) ≤
                  K₂ / Real.log (Real.exp 1 + ‖c‖ / 2) := by gcongr
              rw [mul_div_assoc]
              linarith [hinv_decay c, hinv_decay x]
            have hAB : F2 ≤ (Cw_sm * (2 : ℝ) ^ (d + 1)) *
                (Real.exp 1 + ‖c‖ / 2) ^ ((d : ℝ) + 1) := by
              dsimp only [F2]
              have hsum : Real.exp 1 + ‖c‖ + 1 ≤ 2 * (Real.exp 1 + ‖c‖ / 2) := by
                linarith [Real.one_le_exp zero_le_one]
              calc Cw_sm * (Real.exp 1 + ‖c‖ + 1) ^ (d + 1)
                  ≤ Cw_sm * (2 * (Real.exp 1 + ‖c‖ / 2)) ^ (d + 1) := by
                    gcongr
                _ = (Cw_sm * (2 : ℝ) ^ (d + 1)) * (Real.exp 1 + ‖c‖ / 2) ^ (d + 1) := by
                    rw [mul_pow]; ring
                _ = (Cw_sm * (2 : ℝ) ^ (d + 1)) * (Real.exp 1 + ‖c‖ / 2) ^ ((d : ℝ) + 1) := by
                    rw [← Real.rpow_natCast]; norm_cast
            have hM1 : 1 ≤ Cw_sm * (2 : ℝ) ^ (d + 1) :=
              one_le_mul_of_one_le_of_one_le hCw_sm1 (one_le_pow₀ one_le_two)
            have hsub := rpow_sub_log_le hF2_ge1 (by positivity) hM1 (by positivity) hδ0 hδ1
              hAB hδ_inf
            simpa [Real.rpow_one] using hsub
        refine le_trans ?_ (le_max_left C_loc C_inf)
        calc θ⁻¹ ^ δ ≤ (F1 * F2) ^ δ :=
              Real.rpow_le_rpow (inv_nonneg.mpr hθ_pos.le) hF_prod hδ0
          _ = F1 ^ δ * F2 ^ δ :=
              Real.mul_rpow (le_trans zero_le_one hF1_ge1) (le_trans zero_le_one hF2_ge1)
          _ ≤ C_loc := mul_le_mul hF1_pow hF2_pow (by positivity) (by positivity)
      · push Not at hr1
        have hqRef_eq : qRef = qInf := by dsimp [qRef]; simp [not_le.mpr hr1]
        have hδ_eq : δ = |1 / qInf - 1 / q x| := by dsimp [δ]; rw [hqRef_eq]
        have hw := hw_lg c x hr1 hxU
        rw [show Metric.ball c r = U from rfl, ← hinv_θ_eq] at hw
        have hAB : θ⁻¹ ≤ (Cw_lg * (2 : ℝ) ^ (d + 1)) * (Real.exp 1 + ‖x‖) ^ ((d : ℝ) + 1) := by
          have hsum : Real.exp 1 + ‖x‖ + 1 ≤ 2 * (Real.exp 1 + ‖x‖) := by
            linarith [Real.one_le_exp zero_le_one, norm_nonneg x]
          calc θ⁻¹ ≤ Cw_lg * (Real.exp 1 + ‖x‖ + 1) ^ (d + 1) := hw
            _ ≤ Cw_lg * (2 * (Real.exp 1 + ‖x‖)) ^ (d + 1) := by gcongr
            _ = (Cw_lg * (2 : ℝ) ^ (d + 1)) * (Real.exp 1 + ‖x‖) ^ ((d : ℝ) + 1) := by
                rw [mul_pow, ← Real.rpow_natCast]; norm_cast; ring
        have hδ_inf : δ ≤ K₂ / Real.log (Real.exp 1 + ‖x‖) := by
          rw [hδ_eq]
          have hden : expInfUniv q * qInf ≤ q x * qInf :=
            mul_le_mul_of_nonneg_right hqx_ge hqInf_pos.le
          have hid : 1 / qInf - 1 / q x = (q x - qInf) / (q x * qInf) := by
            field_simp [hqInf_pos.ne', hqx_pos.ne']
          have hlog_nn : 0 ≤ Real.log (Real.exp 1 + ‖x‖) :=
            Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one, norm_nonneg x])
          calc |1 / qInf - 1 / q x| = |q x - qInf| / (q x * qInf) := by
                rw [hid, abs_div, abs_of_pos (mul_pos hqx_pos hqInf_pos)]
            _ ≤ (C₂ / Real.log (Real.exp 1 + ‖x‖)) / (expInfUniv q * qInf) :=
                div_le_div₀ (div_nonneg hC₂.le hlog_nn) (hinf x)
                  (mul_pos hqMin_pos hqInf_pos) hden
            _ = K₂ / Real.log (Real.exp 1 + ‖x‖) := by dsimp [K₂]; ring
        have hM1 : 1 ≤ Cw_lg * (2 : ℝ) ^ (d + 1) :=
          one_le_mul_of_one_le_of_one_le hCw_lg1 (one_le_pow₀ one_le_two)
        have hsub := rpow_sub_log_le hinv_θ_ge1 (norm_nonneg x) hM1 (by positivity) hδ0 hδ1
          hAB hδ_inf
        refine le_trans ?_ (le_max_right C_loc C_inf)
        simpa [Real.rpow_one] using hsub
    have hpow_split : μ ^ (1 / q_hi) = μ ^ (1 / q_hi - 1 / qRef) * μ ^ (1 / qRef) := by
      rw [← Real.rpow_add hμ_pos]; congr 1; ring
    have hexp_le : 1 / qRef - 1 / q_hi ≤ (1 / q x - 1 / q_hi) + δ := by
      have : 1 / qRef - 1 / q x ≤ δ := le_abs_self _
      linarith
    have hpref_le : μ ^ (1 / q_hi - 1 / qRef) ≤ C_s := by
      have heq_neg : μ ^ (1 / q_hi - 1 / qRef) = (μ⁻¹) ^ (1 / qRef - 1 / q_hi) := by
        rw [Real.inv_rpow hμ_pos.le, ← Real.rpow_neg hμ_pos.le]; congr 1; ring
      rw [heq_neg]
      have hinv_ge1 : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ_pos).mpr hμ_le1
      calc (μ⁻¹) ^ (1 / qRef - 1 / q_hi)
          ≤ (μ⁻¹) ^ ((1 / q x - 1 / q_hi) + δ) :=
            Real.rpow_le_rpow_of_exponent_le hinv_ge1 hexp_le
        _ = (μ⁻¹) ^ (1 / q x - 1 / q_hi) * (μ⁻¹) ^ δ := Real.rpow_add (inv_pos.mpr hμ_pos) _ _
        _ ≤ 2 * (θ⁻¹ ^ δ) := by
            refine mul_le_mul hnear_pow
              (Real.rpow_le_rpow (inv_nonneg.mpr hμ_pos.le) hinv_μ_le_θ hδ0)
              (by positivity) zero_le_two
        _ ≤ 2 * max C_loc C_inf := by gcongr
        _ ≤ C_s := mul_le_mul_of_nonneg_left (le_max_right 1 _) zero_le_two
    rw [hpow_split]
    exact mul_le_mul_of_nonneg_right hpref_le (Real.rpow_nonneg hμ_pos.le _)

end BerezhnoiOverlapProof

/-- **Theorem 1.1** (`\label{implication1}`, Diening–Harjulehto–Hästö–Růžička 2011,
Theorem 7.3.22): if $p \in \mathscr{P}(\mathbb{R}^d) \cap LH(\mathbb{R}^d)$, then $p$ satisfies
Berezhnoĭ's bounded-overlap condition $\mathcal{G}$. -/
theorem theorem_logHolder_memBerezhnoiG {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hLH : IsLogHolder Set.univ p) : MemBerezhnoiG p := by
  intro N
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun B hB ↦ ?_⟩
    exfalso
    have hball : ∀ k : ℕ, (0 : EuclideanSpace ℝ (Fin 0)) ∈ Metric.ball (B k).1 (B k).2 := by
      intro k
      have h0 : (B k).1 = 0 := Subsingleton.elim _ _
      rw [h0, Metric.mem_ball, dist_self]
      exact hB.1 k
    have huniv : {k : ℕ | (0 : EuclideanSpace ℝ (Fin 0)) ∈ Metric.ball (B k).1 (B k).2} =
        Set.univ := Set.eq_univ_iff_forall.mpr hball
    have hle := hB.2 0
    rw [huniv, Set.encard_univ] at hle
    simp at hle
  · have hq : MemP (conjExponent p) := hp.conjExponent
    have hLH_q : IsLogHolder Set.univ (conjExponent p) := hLH.conjExponent hp
    obtain ⟨C₁, hC₁, hloc_p⟩ := isLocalLogHolder_iff.mp hLH.1
    obtain ⟨pInf, C₂, hC₂, hinf_p⟩ := isLogHolderAtInf_iff.mp hLH.2
    obtain ⟨C₁', hC₁', hloc_q⟩ := isLocalLogHolder_iff.mp hLH_q.1
    have hpMin_le_inf : expInfUniv p ≤ pInf :=
      expInfUniv_le_of_isLogHolderAtInf hd hp.memP1.memP0 hC₂ fun x ↦ hinf_p x (Set.mem_univ x)
    have hpInf_gt1 : 1 < pInf := hp.2.1.trans_le hpMin_le_inf
    have hpInf_sub : 0 < pInf - 1 := sub_pos.mpr hpInf_gt1
    let qInf : ℝ := pInf / (pInf - 1)
    have hqInf_gt1 : 1 < qInf := (one_lt_div hpInf_sub).mpr (sub_one_lt pInf)
    let C₂' : ℝ := C₂ / ((expInfUniv p - 1) * (pInf - 1))
    have hm_sub : 0 < expInfUniv p - 1 := sub_pos.mpr hp.2.1
    have hC₂'_pos : 0 < C₂' := div_pos hC₂ (mul_pos hm_sub hpInf_sub)
    have hinf_q : ∀ x : EuclideanSpace ℝ (Fin d),
        |conjExponent p x - qInf| ≤ C₂' / Real.log (Real.exp 1 + ‖x‖) := by
      intro x
      have hpx_sub : 0 < p x - 1 := sub_pos.mpr (hp.one_lt x)
      have hmx : expInfUniv p - 1 ≤ p x - 1 := sub_le_sub_right (hp.memP1.memP0.expInfUniv_le x) 1
      have hdiff : conjExponent p x - qInf = (pInf - p x) / ((p x - 1) * (pInf - 1)) := by
        rw [conjExponent_apply]; dsimp only [qInf]; field_simp [hpx_sub.ne', hpInf_sub.ne']; ring
      rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hpx_sub hpInf_sub)]
      have hden : (expInfUniv p - 1) * (pInf - 1) ≤ (p x - 1) * (pInf - 1) := by nlinarith
      calc |p x - pInf| / ((p x - 1) * (pInf - 1))
          ≤ |p x - pInf| / ((expInfUniv p - 1) * (pInf - 1)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hm_sub hpInf_sub) hden
        _ ≤ (C₂ / Real.log (Real.exp 1 + ‖x‖)) / ((expInfUniv p - 1) * (pInf - 1)) :=
            div_le_div_of_nonneg_right (hinf_p x (Set.mem_univ x)) (mul_pos hm_sub hpInf_sub).le
        _ = C₂' / Real.log (Real.exp 1 + ‖x‖) := by dsimp only [C₂']; ring
    have hqMin_le_inf : expInfUniv (conjExponent p) ≤ qInf :=
      expInfUniv_le_of_isLogHolderAtInf hd hq.memP1.memP0 hC₂'_pos hinf_q
    obtain ⟨Cp, hCp, hshift_p⟩ := ball_varLpNorm_ball_shift hd hp hpMin_le_inf hC₁ hC₂
      (fun x y ↦ hloc_p x (Set.mem_univ x) y (Set.mem_univ y))
      (fun x ↦ hinf_p x (Set.mem_univ x))
    obtain ⟨Cq, hCq, hshift_q⟩ := ball_varLpNorm_ball_shift hd hq hqMin_le_inf hC₁' hC₂'_pos
      (fun x y ↦ hloc_q x (Set.mem_univ x) y (Set.mem_univ y)) hinf_q
    let C_N : ℝ := Cp * Cq * ((4 : ℝ) * (N : ℝ) + 1)
    refine ⟨C_N, by positivity, fun B hB f g hf hg ↦ ?_⟩
    have hP0 := hp.memP1.memP0
    have hQ0 := hq.memP1.memP0
    by_cases hf0 : varLpNorm p Set.univ f = 0
    · have hae : f =ᵐ[volume] 0 := by
        simpa using (varLpNorm_eq_zero_iff_ae hP0 hf.1).mp hf0
      have hterm0 : ∀ k : ℕ,
          varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) *
            varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g) =
          0 := by
        intro k
        have hfk0 : varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) = 0 := by
          rw [← varLpNormENNReal_ofReal_abs]
          refine (varLpNormENNReal_congr_ae ?_).trans (varLpNormENNReal_zero hP0.pos)
          filter_upwards [ae_restrict_of_ae hae] with x hx
          by_cases hxB : x ∈ Metric.ball (B k).1 (B k).2 <;> simp [hxB, hx]
        simp [hfk0]
      simp_rw [hterm0, tsum_zero, hf0, mul_zero, zero_mul, le_rfl]
    · by_cases hg0 : varLpNorm (conjExponent p) Set.univ g = 0
      · have hae : g =ᵐ[volume] 0 := by
          simpa using (varLpNorm_eq_zero_iff_ae hQ0 hg.1).mp hg0
        have hterm0 : ∀ k : ℕ,
            varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) *
              varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g) =
            0 := by
          intro k
          have hgk0 : varLpNorm (conjExponent p) Set.univ
              ((Metric.ball (B k).1 (B k).2).indicator g) = 0 := by
            rw [← varLpNormENNReal_ofReal_abs]
            refine (varLpNormENNReal_congr_ae ?_).trans (varLpNormENNReal_zero hQ0.pos)
            filter_upwards [ae_restrict_of_ae hae] with x hx
            by_cases hxB : x ∈ Metric.ball (B k).1 (B k).2 <;> simp [hxB, hx]
          simp [hgk0]
        simp_rw [hterm0, tsum_zero, hg0, mul_zero, le_rfl]
      · set A := varLpNorm p Set.univ f
        set G := varLpNorm (conjExponent p) Set.univ g
        have hA_lt : A < ⊤ := (memVarLp_iff_varLpNorm_lt_top hP0 hf.1).mp hf
        have hG_lt : G < ⊤ := (memVarLp_iff_varLpNorm_lt_top hQ0 hg.1).mp hg
        set a := A.toReal
        set b := G.toReal
        have ha_pos : 0 < a := ENNReal.toReal_pos hf0 hA_lt.ne
        have hb_pos : 0 < b := ENNReal.toReal_pos hg0 hG_lt.ne
        let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x / a
        let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g x / b
        have hf₀_mod : varModular p Set.univ f₀ ≤ 1 :=
          varModular_div_varLpNorm_le_one hP0 hf hf0
        have hg₀_mod : varModular (conjExponent p) Set.univ g₀ ≤ 1 :=
          varModular_div_varLpNorm_le_one hQ0 hg hg0
        let I_W : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), decayWeight d y
        have hI_pos : 0 < I_W := decayWeight_integral_pos hd
        have hterm_le : ∀ k : ℕ,
            varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f₀) *
              varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g₀) ≤
            ENNReal.ofReal (Cp * Cq) *
              (∫⁻ x in Metric.ball (B k).1 (B k).2,
                (ENNReal.ofReal |f₀ x| ^ p x +
                  ENNReal.ofReal |g₀ x| ^ conjExponent p x +
                  ENNReal.ofReal (2 * (decayWeight d x / I_W)))) := by
          intro k
          set c := (B k).1
          set r := (B k).2
          have hr0 : 0 < r := hB.1 k
          set αe : ℝ≥0∞ := ∫⁻ x in Metric.ball c r, ENNReal.ofReal |f₀ x| ^ p x
          set βe : ℝ≥0∞ := ∫⁻ x in Metric.ball c r, ENNReal.ofReal |g₀ x| ^ conjExponent p x
          have hαe_le1 : αe ≤ 1 := (setLIntegral_le_lintegral (Metric.ball c r) _).trans
            (by simpa [varModular_def] using hf₀_mod)
          have hβe_le1 : βe ≤ 1 := (setLIntegral_le_lintegral (Metric.ball c r) _).trans
            (by simpa [varModular_def] using hg₀_mod)
          have hαe_top : αe < ⊤ := hαe_le1.trans_lt ENNReal.one_lt_top
          have hβe_top : βe < ⊤ := hβe_le1.trans_lt ENNReal.one_lt_top
          set α : ℝ := αe.toReal
          set β : ℝ := βe.toReal
          have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
          have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
          have hα1 : α ≤ 1 := by
            have := ENNReal.toReal_mono ENNReal.one_ne_top hαe_le1; simpa [α] using this
          have hβ1 : β ≤ 1 := by
            have := ENNReal.toReal_mono ENNReal.one_ne_top hβe_le1; simpa [β] using this
          have hmod_f : ∫⁻ x in Metric.ball c r, ENNReal.ofReal |f₀ x| ^ p x ≤ ENNReal.ofReal α :=
            (ENNReal.ofReal_toReal hαe_top.ne).symm.le
          have hmod_g : ∫⁻ x in Metric.ball c r, ENNReal.ofReal |g₀ x| ^ conjExponent p x ≤
              ENNReal.ofReal β := (ENNReal.ofReal_toReal hβe_top.ne).symm.le
          have hfp := hshift_p c hr0 hα0 hα1 hmod_f
          have hgq := hshift_q c hr0 hβ0 hβ1 hmod_g
          let θ : ℝ := min 1 ((∫ y in Metric.ball c r, decayWeight d y) / I_W)
          let μ : ℝ := max α θ
          let ν : ℝ := max β θ
          let pRef : ℝ := if r ≤ 1 then p c else pInf
          let qRef : ℝ := if r ≤ 1 then conjExponent p c else qInf
          have hθ0 : 0 ≤ θ := le_min zero_le_one (div_nonneg
            (setIntegral_nonneg Metric.isOpen_ball.measurableSet
              fun y _ ↦ (decayWeight_pos y).le) hI_pos.le)
          have hμ0 : 0 ≤ μ := le_trans hθ0 (le_max_right α θ)
          have hν0 : 0 ≤ ν := le_trans hθ0 (le_max_right β θ)
          have hpRef_gt1 : 1 < pRef := by
            dsimp only [pRef]; split_ifs
            · exact hp.one_lt c
            · exact hpInf_gt1
          have hqRef_eq : qRef = pRef / (pRef - 1) := by
            dsimp only [pRef, qRef]; split_ifs with hr1
            · rw [conjExponent_apply]
            · rfl
          have hconj : pRef.HolderConjugate qRef :=
            (Real.holderConjugate_iff_eq_conjExponent hpRef_gt1).mpr hqRef_eq
          have hpRef_pos : 0 < pRef := zero_lt_one.trans hpRef_gt1
          have hqRef_pos : 0 < qRef := hconj.symm.pos
          have hyoung := hconj.mul_le_rpow_div_add_rpow_div
            (Real.rpow_nonneg hμ0 (1 / pRef)) (Real.rpow_nonneg hν0 (1 / qRef))
          rw [← Real.rpow_mul hμ0, one_div_mul_cancel hpRef_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hν0, one_div_mul_cancel hqRef_pos.ne', Real.rpow_one] at hyoung
          have hqRef_gt1 : 1 < qRef := by
            dsimp only [qRef]
            split_ifs
            · exact hq.one_lt c
            · exact hqInf_gt1
          have h1 : μ / pRef ≤ μ := div_le_self hμ0 hpRef_gt1.le
          have h2 : ν / qRef ≤ ν := div_le_self hν0 hqRef_gt1.le
          have hθ_eq : θ = (∫ y in Metric.ball c r, decayWeight d y) / I_W := by
            dsimp only [θ]
            exact min_eq_right ((div_le_one hI_pos).mpr
              (setIntegral_le_integral decayWeight_integrable
                (Eventually.of_forall fun y ↦ (decayWeight_pos y).le)))
          have hθ_int_eq : ENNReal.ofReal θ =
              ∫⁻ x in Metric.ball c r, ENNReal.ofReal (decayWeight d x / I_W) := by
            rw [hθ_eq, ← integral_div, ofReal_integral_eq_lintegral_ofReal
              (decayWeight_integrable.div_const I_W).integrableOn
              (Eventually.of_forall fun x ↦ div_nonneg (decayWeight_pos x).le hI_pos.le)]
          have hμ_le : μ ≤ α + θ := max_le (le_add_of_nonneg_right hθ0) (le_add_of_nonneg_left hα0)
          have hν_le : ν ≤ β + θ := max_le (le_add_of_nonneg_right hθ0) (le_add_of_nonneg_left hβ0)
          have hsum_e : ENNReal.ofReal (μ ^ (1 / pRef) * ν ^ (1 / qRef)) ≤
              ∫⁻ x in Metric.ball c r,
                (ENNReal.ofReal |f₀ x| ^ p x +
                  ENNReal.ofReal |g₀ x| ^ conjExponent p x +
                  ENNReal.ofReal (2 * (decayWeight d x / I_W))) := by
            have hreal_le : μ ^ (1 / pRef) * ν ^ (1 / qRef) ≤ α + β + 2 * θ := by linarith
            calc ENNReal.ofReal (μ ^ (1 / pRef) * ν ^ (1 / qRef))
                ≤ ENNReal.ofReal (α + β + 2 * θ) := ENNReal.ofReal_le_ofReal hreal_le
              _ = αe + βe + ENNReal.ofReal 2 * ENNReal.ofReal θ := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity),
                    ENNReal.ofReal_add hα0 hβ0,
                    ENNReal.ofReal_mul zero_le_two,
                    ENNReal.ofReal_toReal hαe_top.ne,
                    ENNReal.ofReal_toReal hβe_top.ne]
              _ = (∫⁻ x in Metric.ball c r, ENNReal.ofReal |f₀ x| ^ p x) +
                    (∫⁻ x in Metric.ball c r, ENNReal.ofReal |g₀ x| ^ conjExponent p x) +
                    ∫⁻ x in Metric.ball c r, ENNReal.ofReal (2 * (decayWeight d x / I_W)) := by
                  rw [hθ_int_eq, ← lintegral_const_mul (ENNReal.ofReal 2)
                    (f := fun x ↦ ENNReal.ofReal (decayWeight d x / I_W))
                    (ENNReal.measurable_ofReal.comp
                      (decayWeight_continuous.measurable.div_const I_W))]
                  congr 1; refine lintegral_congr fun x ↦ ?_
                  rw [ENNReal.ofReal_mul zero_le_two]
              _ = ∫⁻ x in Metric.ball c r,
                    (ENNReal.ofReal |f₀ x| ^ p x +
                      ENNReal.ofReal |g₀ x| ^ conjExponent p x +
                      ENNReal.ofReal (2 * (decayWeight d x / I_W))) := by
                  have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal |f₀ x| ^ p x)
                      (volume.restrict (Metric.ball c r)) := by
                    have h1 : AEMeasurable (fun x ↦ |f₀ x|)
                        (volume.restrict (Metric.ball c r)) := by
                      simpa [f₀, Real.norm_eq_abs, abs_div, abs_of_pos ha_pos] using
                        (hf.1.norm.aemeasurable.div_const a).mono_measure Measure.restrict_le_self
                    exact (ENNReal.measurable_ofReal.comp_aemeasurable h1).pow hp.1.aemeasurable
                  have hm2 : AEMeasurable (fun x ↦ ENNReal.ofReal |g₀ x| ^ conjExponent p x)
                      (volume.restrict (Metric.ball c r)) := by
                    have h2 : AEMeasurable (fun x ↦ |g₀ x|)
                        (volume.restrict (Metric.ball c r)) := by
                      simpa [g₀, Real.norm_eq_abs, abs_div, abs_of_pos hb_pos] using
                        (hg.1.norm.aemeasurable.div_const b).mono_measure Measure.restrict_le_self
                    exact (ENNReal.measurable_ofReal.comp_aemeasurable h2).pow hq.1.aemeasurable
                  have hm12 : AEMeasurable (fun x ↦
                      ENNReal.ofReal |f₀ x| ^ p x + ENNReal.ofReal |g₀ x| ^ conjExponent p x)
                      (volume.restrict (Metric.ball c r)) := hm1.add hm2
                  rw [← lintegral_add_left' hm1]
                  exact (lintegral_add_left' hm12 _).symm
          calc varLpNorm p Set.univ ((Metric.ball c r).indicator f₀) *
                  varLpNorm (conjExponent p) Set.univ ((Metric.ball c r).indicator g₀)
              ≤ ENNReal.ofReal (Cp * μ ^ (1 / pRef)) *
                  ENNReal.ofReal (Cq * ν ^ (1 / qRef)) := mul_le_mul' hfp hgq
            _ = ENNReal.ofReal (Cp * Cq) * ENNReal.ofReal (μ ^ (1 / pRef) * ν ^ (1 / qRef)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
            _ ≤ ENNReal.ofReal (Cp * Cq) * ∫⁻ x in Metric.ball c r,
                  (ENNReal.ofReal |f₀ x| ^ p x +
                    ENNReal.ofReal |g₀ x| ^ conjExponent p x +
                    ENNReal.ofReal (2 * (decayWeight d x / I_W))) := by gcongr
        have hscale_term : ∀ k : ℕ,
            varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) *
              varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g) =
            (A * G) *
              (varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f₀) *
                varLpNorm (conjExponent p) Set.univ
                  ((Metric.ball (B k).1 (B k).2).indicator g₀)) := by
          intro k
          have hf_eq : (Metric.ball (B k).1 (B k).2).indicator f =
              fun x ↦ a * (Metric.ball (B k).1 (B k).2).indicator f₀ x := by
            ext x; dsimp only [f₀]
            by_cases hx : x ∈ Metric.ball (B k).1 (B k).2
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
              exact (mul_div_cancel₀ _ ha_pos.ne').symm
            · simp [Set.indicator_of_notMem hx]
          have hg_eq : (Metric.ball (B k).1 (B k).2).indicator g =
              fun x ↦ b * (Metric.ball (B k).1 (B k).2).indicator g₀ x := by
            ext x; dsimp only [g₀]
            by_cases hx : x ∈ Metric.ball (B k).1 (B k).2
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
              exact (mul_div_cancel₀ _ hb_pos.ne').symm
            · simp [Set.indicator_of_notMem hx]
          rw [hf_eq, hg_eq, varLpNorm_const_mul hP0.pos, varLpNorm_const_mul hQ0.pos,
            abs_of_pos ha_pos, abs_of_pos hb_pos,
            ENNReal.ofReal_toReal hA_lt.ne, ENNReal.ofReal_toReal hG_lt.ne]
          ring
        have hf_meas : AEStronglyMeasurable f volume := by
          simpa [Measure.restrict_univ] using hf.1
        have hg_meas : AEStronglyMeasurable g volume := by
          simpa [Measure.restrict_univ] using hg.1
        let H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
          ENNReal.ofReal |hf_meas.mk f x / a| ^ p x +
            ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x +
            ENNReal.ofReal (2 * (decayWeight d x / I_W))
        have hm1_H : Measurable (fun x ↦ ENNReal.ofReal |hf_meas.mk f x / a| ^ p x) :=
          ((ENNReal.measurable_ofReal.comp
            (hf_meas.stronglyMeasurable_mk.measurable.div_const a).norm).pow hp.1)
        have hm2_H : Measurable
            (fun x ↦ ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x) :=
          ((ENNReal.measurable_ofReal.comp
            (hg_meas.stronglyMeasurable_mk.measurable.div_const b).norm).pow hq.1)
        have hm12_H : Measurable (fun x ↦
            ENNReal.ofReal |hf_meas.mk f x / a| ^ p x +
              ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x) := hm1_H.add hm2_H
        have hm3_H : Measurable (fun x ↦ ENNReal.ofReal (2 * (decayWeight d x / I_W))) :=
          ENNReal.measurable_ofReal.comp
            ((decayWeight_continuous.measurable.div_const I_W).const_mul 2)
        have hH_meas : Measurable H := hm12_H.add hm3_H
        have htsum_H : (∑' k : ℕ, ∫⁻ x in Metric.ball (B k).1 (B k).2, H x) ≤
            (N : ℝ≥0∞) * 4 := by
          calc ∑' k : ℕ, ∫⁻ x in Metric.ball (B k).1 (B k).2, H x
              ≤ (N : ℝ≥0∞) * ∫⁻ x, H x :=
                tsum_setLIntegral_ball_le_of_isNFiniteBallFamily hB hH_meas
            _ = (N : ℝ≥0∞) *
                  ((∫⁻ x, ENNReal.ofReal |hf_meas.mk f x / a| ^ p x) +
                    (∫⁻ x, ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x) +
                    ∫⁻ x, ENNReal.ofReal (2 * (decayWeight d x / I_W))) := by
                have hsplit1 : (∫⁻ x, H x) =
                    (∫⁻ x, ENNReal.ofReal |hf_meas.mk f x / a| ^ p x +
                      ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x) +
                    ∫⁻ x, ENNReal.ofReal (2 * (decayWeight d x / I_W)) :=
                  lintegral_add_left hm12_H _
                have hsplit2 : (∫⁻ x, ENNReal.ofReal |hf_meas.mk f x / a| ^ p x +
                      ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x) =
                    (∫⁻ x, ENNReal.ofReal |hf_meas.mk f x / a| ^ p x) +
                    ∫⁻ x, ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x :=
                  lintegral_add_left hm1_H _
                rw [hsplit1, hsplit2]
            _ = (N : ℝ≥0∞) * (varModular p Set.univ f₀ +
                  varModular (conjExponent p) Set.univ g₀ + 2) := by
                have h1 : (∫⁻ x, ENNReal.ofReal |hf_meas.mk f x / a| ^ p x) =
                    varModular p Set.univ f₀ := by
                  rw [varModular_def, Measure.restrict_univ]
                  refine lintegral_congr_ae ?_
                  filter_upwards [hf_meas.ae_eq_mk] with x hx
                  dsimp only [f₀]; rw [hx]
                have h2 : (∫⁻ x, ENNReal.ofReal |hg_meas.mk g x / b| ^ conjExponent p x) =
                    varModular (conjExponent p) Set.univ g₀ := by
                  rw [varModular_def, Measure.restrict_univ]
                  refine lintegral_congr_ae ?_
                  filter_upwards [hg_meas.ae_eq_mk] with x hx
                  dsimp only [g₀]; rw [hx]
                have h3 : (∫⁻ x, ENNReal.ofReal (2 * (decayWeight d x / I_W))) = 2 := by
                  have hint : Integrable (fun x ↦ 2 * (decayWeight d x / I_W)) volume :=
                    (decayWeight_integrable.div_const I_W).const_mul 2
                  rw [← ofReal_integral_eq_lintegral_ofReal hint
                    (Eventually.of_forall fun x ↦ mul_nonneg zero_le_two
                      (div_nonneg (decayWeight_pos x).le hI_pos.le)),
                    integral_const_mul, integral_div, div_self hI_pos.ne', mul_one,
                    ENNReal.ofReal_ofNat]
                rw [h1, h2, h3]
            _ ≤ (N : ℝ≥0∞) * (1 + 1 + 2) := by gcongr
            _ = (N : ℝ≥0∞) * 4 := by ring_nf
        have hball_congr : ∀ k : ℕ,
            (∫⁻ x in Metric.ball (B k).1 (B k).2,
              (ENNReal.ofReal |f₀ x| ^ p x +
                ENNReal.ofReal |g₀ x| ^ conjExponent p x +
                ENNReal.ofReal (2 * (decayWeight d x / I_W)))) =
            ∫⁻ x in Metric.ball (B k).1 (B k).2, H x := by
          intro k
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hf_meas.ae_eq_mk,
            ae_restrict_of_ae hg_meas.ae_eq_mk] with x hfx hgx
          dsimp only [H, f₀, g₀]
          rw [hfx, hgx]
        have htsum_unit : (∑' k : ℕ,
              varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f₀) *
                varLpNorm (conjExponent p) Set.univ
                  ((Metric.ball (B k).1 (B k).2).indicator g₀)) ≤
            ENNReal.ofReal C_N := by
          calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (Cp * Cq) *
                  ∫⁻ x in Metric.ball (B k).1 (B k).2, H x := by
                refine tsum_le_tsum fun k ↦ ?_
                rw [← hball_congr k]
                exact hterm_le k
            _ = ENNReal.ofReal (Cp * Cq) * ∑' k : ℕ, ∫⁻ x in Metric.ball (B k).1 (B k).2, H x :=
                ENNReal.tsum_mul_left
            _ ≤ ENNReal.ofReal (Cp * Cq) * ((N : ℝ≥0∞) * 4) := by gcongr
            _ ≤ ENNReal.ofReal C_N := by
                have heq : ENNReal.ofReal (Cp * Cq) * ((N : ℝ≥0∞) * 4) =
                    ENNReal.ofReal (Cp * Cq * ((4 : ℝ) * (N : ℝ))) := by
                  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_ofNat (n := 4),
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; ring
                rw [heq]
                exact ENNReal.ofReal_le_ofReal (by dsimp [C_N]; nlinarith)
        calc ∑' k : ℕ,
              varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) *
                varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g)
            = ∑' k : ℕ, (A * G) *
                (varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f₀) *
                  varLpNorm (conjExponent p) Set.univ
                    ((Metric.ball (B k).1 (B k).2).indicator g₀)) := by
                congr 1; ext k; exact hscale_term k
          _ = (A * G) * ∑' k : ℕ,
                (varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f₀) *
                  varLpNorm (conjExponent p) Set.univ
                    ((Metric.ball (B k).1 (B k).2).indicator g₀)) := ENNReal.tsum_mul_left
          _ ≤ (A * G) * ENNReal.ofReal C_N := by gcongr
          _ = ENNReal.ofReal C_N * A * G := by ring

/-- **Corollary 1.1** (`\label{solapamientoacotadoG}`): if
$p \in \mathscr{P}(\mathbb{R}^d) \cap \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap
LH_0(\mathbb{R}^d)$, then $p$ satisfies Berezhnoĭ's bounded-overlap condition $\mathcal{G}$. -/
theorem corollary_pgammaInf_logHolder_memBerezhnoiG {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hγ : MemPGammaInf p) (hloc : IsLocalLogHolder Set.univ p) :
    MemBerezhnoiG p :=
  theorem_logHolder_memBerezhnoiG hp (hγ.isLogHolder hp hloc)

end Papers.arxiv_2208_11864
