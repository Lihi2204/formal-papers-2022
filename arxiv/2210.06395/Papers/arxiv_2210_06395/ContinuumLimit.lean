/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06395.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SpecialFunctions.FermiDiracMoments
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Continuum-Limit Spectral Actions and Critical Density for `arXiv:2210.06395`

Six explicit continuum spectral action formulas (`\eqref{1asdt1}`, `\eqref{1asdt0}`, and the four
`q ≤ 0` formulas of Section 4), critical density convergence (`z ↑ 1/q`), integrability threshold
characterization (`d ≥ 2` massless, `d ≥ 3` massive), and high-temperature condensate negligibility
(Remark (i)) for Fabio Ciolli and Francesco Fidaleo, *"Spectral actions for $q$-particles and their
asymptotics"* (`arXiv:2210.06395`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2210_06395

/-! ### 1. Continuum Particle-Number Spectral Actions -/

/-- Continuum particle-number spectral action `S_Number(β)` for massless particles (`ε(p) = c‖p‖`)
in `d` spatial dimensions (`Section 4`, `\eqref{b4}`). -/
def continuumMasslessNumber (d : ℕ) (V h c q β z : ℝ) : ℝ :=
  V / h ^ d * ∫ p : EuclideanSpace ℝ (Fin d), fNumber h q β z (c * ‖p‖)

theorem continuumMasslessNumber_def (d : ℕ) (V h c q β z : ℝ) :
    continuumMasslessNumber d V h c q β z =
      V / h ^ d * ∫ p : EuclideanSpace ℝ (Fin d), fNumber h q β z (c * ‖p‖) := (rfl)

/-- Continuum particle-number spectral action `S_Number(β)` for non-relativistic massive
particles (`ε(p) = ‖p‖^2 / (2m)`) in `d` spatial dimensions (`Section 4`, `\eqref{b4}`). -/
def continuumMassiveNumber (d : ℕ) (V h m q β z : ℝ) : ℝ :=
  V / h ^ d * ∫ p : EuclideanSpace ℝ (Fin d), fNumber h q β z (‖p‖ ^ 2 / (2 * m))

theorem continuumMassiveNumber_def (d : ℕ) (V h m q β z : ℝ) :
    continuumMassiveNumber d V h m q β z =
      V / h ^ d * ∫ p : EuclideanSpace ℝ (Fin d), fNumber h q β z (‖p‖ ^ 2 / (2 * m)) := (rfl)

private lemma toSphere_real_univ_eq_solidAngle {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ = solidAngle d := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, hfin,
    ← solidAngle_eq_two_mul_pi_rpow_div_Gamma hd,
    ENNReal.toReal_ofReal (solidAngle_pos hd).le]

private lemma pow_mul_exp_neg_le_const {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ N * Real.exp (-a * r) ≤ C := by
  refine ⟨(N.factorial : ℝ) / a ^ N, by positivity, fun r hr ↦ ?_⟩
  have hterm : (a * r) ^ N / (N.factorial : ℝ) ≤ Real.exp (a * r) :=
    Real.pow_div_factorial_le_exp (a * r) (mul_nonneg ha.le hr) N
  have hexp : r ^ N * Real.exp (-a * r) = r ^ N / Real.exp (a * r) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  rw [hexp, div_le_div_iff₀ (Real.exp_pos _) (pow_pos ha N)]
  have hmul : (a * r) ^ N ≤ Real.exp (a * r) * (N.factorial : ℝ) := by
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at hterm
  calc
    r ^ N * a ^ N = (a * r) ^ N := by ring
    _ ≤ Real.exp (a * r) * (N.factorial : ℝ) := hmul
    _ = (N.factorial : ℝ) * Real.exp (a * r) := mul_comm _ _

private lemma integrable_exp_neg_mul_norm {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖p‖)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let N : ℕ := μ.integrablePower
  obtain ⟨C, hC0, hC⟩ := pow_mul_exp_neg_le_const ha N
  have h1 : ∀ p : EuclideanSpace ℝ (Fin d), ‖Real.exp (-a * ‖p‖)‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg p)
  have h2 : ∀ p : EuclideanSpace ℝ (Fin d),
      ‖p‖ ^ (0 + N) * ‖Real.exp (-a * ‖p‖)‖ ≤ C := fun p ↦ by
    rw [zero_add, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC ‖p‖ (norm_nonneg p)
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖p‖)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  have hint := integrable_of_le_of_pow_mul_le (μ := μ) h1 h2 hmeas
  simp only [pow_zero, one_mul] at hint
  exact (integrable_norm_iff hmeas).mp hint

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖p‖ ^ 2)) := by
  have hint := integrable_exp_neg_mul_norm (d := d) ha
  have hmeas :
      AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖p‖ ^ 2)) volume :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
  refine (hint.const_mul (Real.exp a)).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (‖p‖ - 1)]

private lemma exists_planckDist_bound {q β z : ℝ}
    (hz : IsAdmissibleActivity q β 0 z) (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → |planckDist q β z ε| ≤ C * Real.exp (-β * ε) := by
  rcases le_or_gt q 0 with hq0 | hq0
  · refine ⟨z, hz.pos.le, fun ε hε ↦ ?_⟩
    rw [abs_of_pos (planckDist_pos hz hβ.le hε)]
    exact planckDist_le_boltzmann hz.pos hq0
  · have hden : 0 < 1 - z * q * Real.exp (-β * 0) := hz.one_sub_mul_exp_pos hβ.le le_rfl
    refine ⟨z / (1 - z * q * Real.exp (-β * 0)), div_nonneg hz.pos.le hden.le, fun ε hε ↦ ?_⟩
    rw [abs_of_pos (planckDist_pos hz hβ.le hε)]
    exact planckDist_le_const_mul_boltzmann hz hq0 hβ.le hε

theorem integrable_fNumber_massless {d : ℕ} {h c q β z : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ fNumber h q β z (c * ‖p‖)) := by
  obtain ⟨C, -, hC⟩ := exists_planckDist_bound hz hβ
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) ↦ fNumber h q β z (c * ‖p‖)) volume := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ↦ fNumber h q β z (c * ‖p‖)) := by
      simp_rw [fNumber_def, planckDist_def]
      refine continuous_const.mul (Continuous.inv₀ ?_ fun p ↦ ?_)
      · exact (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul continuous_norm)))).sub continuous_const
      · exact (hz.inv_mul_exp_sub_pos hβ.le (mul_nonneg hc.le (norm_nonneg p))).ne'
    exact hcont.aestronglyMeasurable
  refine ((integrable_exp_neg_mul_norm (d := d) (mul_pos hβ hc)).const_mul (|h| * C)).mono'
    hmeas (Eventually.of_forall fun p ↦ ?_)
  rw [fNumber_def, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hbd := hC (c * ‖p‖) (mul_nonneg hc.le (norm_nonneg p))
  have hexp : Real.exp (-(β * c) * ‖p‖) = Real.exp (-β * (c * ‖p‖)) := by congr 1; ring
  rw [hexp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg h)

theorem integrable_fNumber_massive {d : ℕ} {h m q β z : ℝ} (hm : 0 < m)
    (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ fNumber h q β z (‖p‖ ^ 2 / (2 * m))) := by
  obtain ⟨C, -, hC⟩ := exists_planckDist_bound hz hβ
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) ↦ fNumber h q β z (‖p‖ ^ 2 / (2 * m))) volume := by
    have hcont :
        Continuous (fun p : EuclideanSpace ℝ (Fin d) ↦ fNumber h q β z (‖p‖ ^ 2 / (2 * m))) := by
      simp_rw [fNumber_def, planckDist_def]
      refine continuous_const.mul (Continuous.inv₀ ?_ fun p ↦ ?_)
      · exact (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_norm.pow 2).div_const _)))).sub continuous_const
      · exact (hz.inv_mul_exp_sub_pos hβ.le
          (div_nonneg (sq_nonneg _) (by positivity))).ne'
    exact hcont.aestronglyMeasurable
  have ha : 0 < β / (2 * m) := by positivity
  refine ((integrable_exp_neg_mul_norm_sq (d := d) ha).const_mul (|h| * C)).mono'
    hmeas (Eventually.of_forall fun p ↦ ?_)
  rw [fNumber_def, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hbd := hC (‖p‖ ^ 2 / (2 * m)) (div_nonneg (sq_nonneg _) (by positivity))
  have hexp : Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) = Real.exp (-β * (‖p‖ ^ 2 / (2 * m))) := by
    congr 1; ring
  rw [hexp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg h)

private lemma integral_radial_eq_solidAngle_mul_Ioi {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ g ‖p‖)) :
    ∫ p : EuclideanSpace ℝ (Fin d), g ‖p‖ =
      solidAngle d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
      simp at h0⟩⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hconst : ∀ r : ℝ,
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ‖r • (u : EuclideanSpace ℝ (Fin d))‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      solidAngle d * g |r| := fun r ↦ by
    have hnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = |r| := fun u ↦ by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, toSphere_real_univ_eq_solidAngle hd]
  have hcongr :
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin d))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ∫ r in Ioi (0 : ℝ), solidAngle d * (r ^ (d - 1) * g r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hfin, hconst r, abs_of_pos hr, smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul]

private lemma integral_Ioi_pow_mul_comp_mul {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * φ (b * r) =
      b ^ (-(d : ℤ)) * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * φ y := by
  have hcongr :
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * φ (b * r) =
      b ^ (-(d - 1 : ℕ) : ℤ) * ∫ r in Ioi (0 : ℝ), (b * r) ^ (d - 1) * φ (b * r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [mul_pow, zpow_neg, zpow_natCast]
    field_simp [hb.ne']
  have hsub :=
    MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ ↦ y ^ (d - 1) * φ y) 0 hb
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hcongr, hsub, ← mul_assoc]
  congr 1
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv_rev, mul_comm b, ← pow_succ,
    Nat.sub_add_cancel hd]

private lemma integral_Ioi_pow_mul_comp_mul' {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * φ (b * r) =
      (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * φ y) / b ^ d := by
  have h := integral_Ioi_pow_mul_comp_mul hd hb φ
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div] at h
  exact h

/-! ### 2. The Six Continuum Cases (Section 4) -/

private lemma fNumber_neg_eq {h q β z E : ℝ} (hq : q < 0) :
    fNumber h q β z E =
      (h / |q|) * (((z * |q|)⁻¹ * Real.exp (β * E) + 1)⁻¹) := by
  simp only [fNumber_def, planckDist_def, abs_of_neg hq]
  have hid : z⁻¹ * Real.exp (β * E) - q =
      ((z * (-q))⁻¹ * Real.exp (β * E) + 1) * (-q) := by
    calc z⁻¹ * Real.exp (β * E) - q
        = (z⁻¹ * Real.exp (β * E)) * ((-q)⁻¹ * (-q)) + (-q) := by
          rw [inv_mul_cancel₀ (neg_ne_zero.mpr hq.ne), mul_one, sub_eq_add_neg]
      _ = ((z * (-q))⁻¹ * Real.exp (β * E) + 1) * (-q) := by
          rw [mul_inv_rev]; ring
  rw [hid, mul_inv_rev]
  ring

private lemma fNumber_pos_eq {h q β z E : ℝ} (hq : 0 < q) (hz : 0 < z) :
    fNumber h q β z E =
      (h / q) * (((z * q)⁻¹ * Real.exp (β * E) - 1)⁻¹) := by
  simp only [fNumber_def, planckDist_def]
  have hid : z⁻¹ * Real.exp (β * E) - q =
      ((z * q)⁻¹ * Real.exp (β * E) - 1) * q := by
    field_simp [hq.ne', hz.ne']
  rw [hid, mul_inv_rev]
  ring

/-- Section 4, Case 1: Massless continuum spectral action for `q ∈ [-1, 0)`. -/
theorem continuumMasslessNumber_of_neg {d : ℕ} (hd : 1 ≤ d) {V h c q β z : ℝ}
    (hc : 0 < c) (hh : 0 < h) (_hq_ge : -1 ≤ q) (hq : q < 0) (hβ : 0 < β) (hz : 0 < z) :
    continuumMasslessNumber d V h c q β z =
      (V * solidAngle d / (|q| * h ^ (d - 1) * c ^ d) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * |q|)⁻¹ * Real.exp y + 1)) / β ^ d := by
  have hz_adm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr ⟨hz, fun hpos ↦ absurd (hpos.trans hq) (lt_irrefl 0)⟩
  have hint := integrable_fNumber_massless (d := d) (h := h) hc hβ hz_adm
  rw [continuumMasslessNumber_def]
  rw [integral_radial_eq_solidAngle_mul_Ioi hd (g := fun r ↦ fNumber h q β z (c * r)) hint]
  have hfn : (fun r ↦ r ^ (d - 1) * fNumber h q β z (c * r)) =
      fun r ↦ (h / |q|) * (r ^ (d - 1) *
        (fun y ↦ ((z * |q|)⁻¹ * Real.exp y + 1)⁻¹) ((β * c) * r)) := by
    ext r
    rw [fNumber_neg_eq hq, show β * (c * r) = (β * c) * r by ring]
    ring
  rw [hfn, integral_const_mul,
    integral_Ioi_pow_mul_comp_mul' hd (mul_pos hβ hc)
      (fun y ↦ ((z * |q|)⁻¹ * Real.exp y + 1)⁻¹)]
  have hI :
      (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * ((z * |q|)⁻¹ * Real.exp y + 1)⁻¹) =
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * |q|)⁻¹ * Real.exp y + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (div_eq_mul_inv _ _).symm
  rw [hI]
  set I : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * |q|)⁻¹ * Real.exp y + 1)
  have hhd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [mul_pow, hhd]
  field_simp [hh.ne', hc.ne', hβ.ne', hq.ne']

/-- Section 4, Case 2: Massless continuum spectral action for `q = 0`. -/
theorem continuumMasslessNumber_zero {d : ℕ} (hd : 1 ≤ d) {V h c β z : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hβ : 0 < β) (hz : 0 < z) :
    continuumMasslessNumber d V h c 0 β z =
      (z * V * solidAngle d / (h ^ (d - 1) * c ^ d) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-y)) / β ^ d := by
  have hz_adm : IsAdmissibleActivity 0 β 0 z :=
    (isAdmissibleActivity_def 0 β 0 z).mpr ⟨hz, fun hpos ↦ absurd rfl hpos.ne⟩
  have hint := integrable_fNumber_massless (d := d) (h := h) hc hβ hz_adm
  rw [continuumMasslessNumber_def]
  rw [integral_radial_eq_solidAngle_mul_Ioi hd (g := fun r ↦ fNumber h 0 β z (c * r)) hint]
  have hfn : (fun r ↦ r ^ (d - 1) * fNumber h 0 β z (c * r)) =
      fun r ↦ (z * h) * (r ^ (d - 1) * (fun y ↦ Real.exp (-y)) ((β * c) * r)) := by
    ext r
    simp only [fNumber_def, planckDist_zero_left]
    rw [show -β * (c * r) = -((β * c) * r) by ring]
    ring
  rw [hfn, integral_const_mul,
    integral_Ioi_pow_mul_comp_mul' hd (mul_pos hβ hc) (fun y ↦ Real.exp (-y))]
  set I : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-y)
  have hhd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [mul_pow, hhd]
  field_simp [hh.ne', hc.ne', hβ.ne']

/-- Closed-form Gamma/factorial evaluation of the `q = 0` massless integral (`(d - 1)!`). -/
theorem continuumMasslessNumber_zero_eq_factorial {d : ℕ} (hd : 1 ≤ d) {V h c β z : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hβ : 0 < β) (hz : 0 < z) :
    continuumMasslessNumber d V h c 0 β z =
      (z * V * solidAngle d * ((d - 1).factorial : ℝ) / (h ^ (d - 1) * c ^ d)) / β ^ d := by
  rw [continuumMasslessNumber_zero hd hc hh hβ hz]
  have hint_eq : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-y) = ((d - 1).factorial : ℝ) := by
    have hg := TauCeti.integral_pow_mul_exp_neg_mul_Ioi (d - 1) one_pos
    simp only [one_mul, one_pow, div_one] at hg
    exact hg
  rw [hint_eq]
  ring

private lemma sqrt_div_pow_eq (d : ℕ) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    Real.sqrt (β / (2 * m)) ^ d = β ^ ((d : ℝ) / 2) / (2 * m) ^ ((d : ℝ) / 2) := by
  calc
    Real.sqrt (β / (2 * m)) ^ d = (Real.sqrt (β / (2 * m))) ^ (d : ℝ) :=
      (Real.rpow_natCast _ d).symm
    _ = ((β / (2 * m)) ^ (1 / 2 : ℝ)) ^ (d : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ = (β / (2 * m)) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    _ = β ^ ((d : ℝ) / 2) / (2 * m) ^ ((d : ℝ) / 2) :=
      Real.div_rpow hβ (by positivity) _

private lemma massive_prefactor_eq {d : ℕ} (hd : 1 ≤ d) {V h m β C I : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β) :
    V / h ^ d * (solidAngle d * (h * C * (I / Real.sqrt (β / (2 * m)) ^ d))) =
      C * (V * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / h ^ (d - 1) * I) /
        β ^ ((d : ℝ) / 2) := by
  have hbd : Real.sqrt (β / (2 * m)) ^ d = β ^ ((d : ℝ) / 2) / (2 * m) ^ ((d : ℝ) / 2) :=
    sqrt_div_pow_eq d hβ.le hm.le
  have hhd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hm_pos : (0 : ℝ) < (2 * m) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hβ_pos : (0 : ℝ) < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβ _
  rw [hbd, hhd]
  field_simp [hh.ne', hm_pos.ne', hβ_pos.ne']

/-- Section 4, Case 3: Massive non-relativistic continuum spectral action for `q ∈ [-1, 0)`. -/
theorem continuumMassiveNumber_of_neg {d : ℕ} (hd : 1 ≤ d) {V h m q β z : ℝ}
    (hm : 0 < m) (hh : 0 < h) (_hq_ge : -1 ≤ q) (hq : q < 0) (hβ : 0 < β) (hz : 0 < z) :
    continuumMassiveNumber d V h m q β z =
      (V * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / (|q| * h ^ (d - 1)) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * |q|)⁻¹ * Real.exp (y ^ 2) + 1)) /
        β ^ ((d : ℝ) / 2) := by
  have hz_adm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr ⟨hz, fun hpos ↦ absurd (hpos.trans hq) (lt_irrefl 0)⟩
  have hint := integrable_fNumber_massive (d := d) (h := h) hm hβ hz_adm
  rw [continuumMassiveNumber_def]
  rw [integral_radial_eq_solidAngle_mul_Ioi hd
    (g := fun r ↦ fNumber h q β z (r ^ 2 / (2 * m))) hint]
  let b : ℝ := Real.sqrt (β / (2 * m))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b ^ 2 = β / (2 * m) := Real.sq_sqrt (by positivity)
  have hfn : (fun r ↦ r ^ (d - 1) * fNumber h q β z (r ^ 2 / (2 * m))) =
      fun r ↦ (h / |q|) * (r ^ (d - 1) *
        (fun y ↦ ((z * |q|)⁻¹ * Real.exp (y ^ 2) + 1)⁻¹) (b * r)) := by
    ext r
    rw [fNumber_neg_eq hq, show β * (r ^ 2 / (2 * m)) = (b * r) ^ 2 by rw [mul_pow, hb2]; ring]
    ring
  rw [hfn, integral_const_mul,
    integral_Ioi_pow_mul_comp_mul' hd hb (fun y ↦ ((z * |q|)⁻¹ * Real.exp (y ^ 2) + 1)⁻¹)]
  have hI :
      (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * ((z * |q|)⁻¹ * Real.exp (y ^ 2) + 1)⁻¹) =
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * |q|)⁻¹ * Real.exp (y ^ 2) + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (div_eq_mul_inv _ _).symm
  rw [hI, show h / |q| = h * |q|⁻¹ from div_eq_mul_inv _ _,
    massive_prefactor_eq hd hm hh hβ]
  ring

/-- Section 4, Case 4: Massive non-relativistic continuum spectral action for `q = 0`. -/
theorem continuumMassiveNumber_zero {d : ℕ} (hd : 1 ≤ d) {V h m β z : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β) (hz : 0 < z) :
    continuumMassiveNumber d V h m 0 β z =
      (z * V * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / h ^ (d - 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-y ^ 2)) / β ^ ((d : ℝ) / 2) := by
  have hz_adm : IsAdmissibleActivity 0 β 0 z :=
    (isAdmissibleActivity_def 0 β 0 z).mpr ⟨hz, fun hpos ↦ absurd rfl hpos.ne⟩
  have hint := integrable_fNumber_massive (d := d) (h := h) hm hβ hz_adm
  rw [continuumMassiveNumber_def]
  rw [integral_radial_eq_solidAngle_mul_Ioi hd
    (g := fun r ↦ fNumber h 0 β z (r ^ 2 / (2 * m))) hint]
  let b : ℝ := Real.sqrt (β / (2 * m))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b ^ 2 = β / (2 * m) := Real.sq_sqrt (by positivity)
  have hfn : (fun r ↦ r ^ (d - 1) * fNumber h 0 β z (r ^ 2 / (2 * m))) =
      fun r ↦ (z * h) * (r ^ (d - 1) * (fun y ↦ Real.exp (-y ^ 2)) (b * r)) := by
    ext r
    simp only [fNumber_def, planckDist_zero_left]
    rw [show -β * (r ^ 2 / (2 * m)) = -(b * r) ^ 2 by rw [mul_pow, hb2]; ring]
    ring
  rw [hfn, integral_const_mul,
    integral_Ioi_pow_mul_comp_mul' hd hb (fun y ↦ Real.exp (-y ^ 2)), mul_comm z h,
    massive_prefactor_eq hd hm hh hβ]
  ring

/-- Section 4, Case 5 (`\eqref{1asdt1}`): Massless continuum spectral action for `q ∈ (0, 1]`
with condensate term `a * (h * z / (1 - z * q))`. -/
theorem continuumMasslessNumber_of_pos {d : ℕ} (hd : 1 ≤ d) {V h c q β z a : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hq0 : 0 < q) (_hq1 : q ≤ 1) (hβ : 0 < β) (hz0 : 0 < z)
    (hz1 : z < 1 / q) :
    continuumMasslessNumber d V h c q β z + a * (h * z / (1 - z * q)) =
      (V * solidAngle d / (q * h ^ (d - 1) * c ^ d) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp y - 1)) / β ^ d +
        a * (h * z / (1 - z * q)) := by
  have hz_adm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr ⟨hz0, fun _ ↦ by simpa using hz1⟩
  have hint := integrable_fNumber_massless (d := d) (h := h) hc hβ hz_adm
  congr 1
  rw [continuumMasslessNumber_def]
  rw [integral_radial_eq_solidAngle_mul_Ioi hd (g := fun r ↦ fNumber h q β z (c * r)) hint]
  have hfn : (fun r ↦ r ^ (d - 1) * fNumber h q β z (c * r)) =
      fun r ↦ (h / q) * (r ^ (d - 1) *
        (fun y ↦ ((z * q)⁻¹ * Real.exp y - 1)⁻¹) ((β * c) * r)) := by
    ext r
    rw [fNumber_pos_eq hq0 hz0, show β * (c * r) = (β * c) * r by ring]
    ring
  rw [hfn, integral_const_mul,
    integral_Ioi_pow_mul_comp_mul' hd (mul_pos hβ hc)
      (fun y ↦ ((z * q)⁻¹ * Real.exp y - 1)⁻¹)]
  have hI :
      (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * ((z * q)⁻¹ * Real.exp y - 1)⁻¹) =
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp y - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (div_eq_mul_inv _ _).symm
  rw [hI]
  set I : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp y - 1)
  have hhd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [mul_pow, hhd]
  field_simp [hh.ne', hc.ne', hβ.ne', hq0.ne']

/-- Section 4, Case 6 (`\eqref{1asdt0}`): Massive non-relativistic continuum spectral action for
`q ∈ (0, 1]` with condensate term `a * (h * z / (1 - z * q))`. -/
theorem continuumMassiveNumber_of_pos {d : ℕ} (hd : 1 ≤ d) {V h m q β z a : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hq0 : 0 < q) (_hq1 : q ≤ 1) (hβ : 0 < β) (hz0 : 0 < z)
    (hz1 : z < 1 / q) :
    continuumMassiveNumber d V h m q β z + a * (h * z / (1 - z * q)) =
      (V * solidAngle d * (2 * m) ^ ((d : ℝ) / 2) / (q * h ^ (d - 1)) *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ 2) - 1)) /
        β ^ ((d : ℝ) / 2) + a * (h * z / (1 - z * q)) := by
  have hz_adm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr ⟨hz0, fun _ ↦ by simpa using hz1⟩
  have hint := integrable_fNumber_massive (d := d) (h := h) hm hβ hz_adm
  congr 1
  rw [continuumMassiveNumber_def]
  rw [integral_radial_eq_solidAngle_mul_Ioi hd
    (g := fun r ↦ fNumber h q β z (r ^ 2 / (2 * m))) hint]
  let b : ℝ := Real.sqrt (β / (2 * m))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b ^ 2 = β / (2 * m) := Real.sq_sqrt (by positivity)
  have hfn : (fun r ↦ r ^ (d - 1) * fNumber h q β z (r ^ 2 / (2 * m))) =
      fun r ↦ (h / q) * (r ^ (d - 1) *
        (fun y ↦ ((z * q)⁻¹ * Real.exp (y ^ 2) - 1)⁻¹) (b * r)) := by
    ext r
    rw [fNumber_pos_eq hq0 hz0, show β * (r ^ 2 / (2 * m)) = (b * r) ^ 2 by rw [mul_pow, hb2]; ring]
    ring
  rw [hfn, integral_const_mul,
    integral_Ioi_pow_mul_comp_mul' hd hb (fun y ↦ ((z * q)⁻¹ * Real.exp (y ^ 2) - 1)⁻¹)]
  have hI :
      (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * ((z * q)⁻¹ * Real.exp (y ^ 2) - 1)⁻¹) =
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ 2) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (div_eq_mul_inv _ _).symm
  rw [hI, show h / q = h * q⁻¹ from div_eq_mul_inv _ _,
    massive_prefactor_eq hd hm hh hβ]
  ring

/-! ### 3. Critical Density, Condensation Thresholds, and Remark (i) -/

/-- Massless Bose/critical-density kernel `y ^ (d - 1) / (exp y - 1)` is integrable on `(0, ∞)` if
and only if `d ≥ 2` (Section 4, L647–652). -/
theorem integrableOn_massless_critical_iff {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp y - 1)) (Ioi 0) ↔ 2 ≤ d := by
  constructor
  · intro hint
    by_contra hd2
    have hd1 : d = 1 := by omega
    subst hd1
    simp only [Nat.sub_self, pow_zero] at hint
    exact Real.not_integrableOn_div_exp_sub_one_Ioi one_pos (by simpa only [one_mul] using hint)
  · intro hd2
    simpa only [one_mul] using
      Real.integrableOn_pow_div_exp_sub_one_Ioi one_pos (by omega : 1 ≤ d - 1)

private lemma integrableOn_massive_critical_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 2) - 1)) (Ioi 0) := by
  have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; constructor
    · intro hy; exact by_cases (fun h : y ≤ 1 ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr (not_le.mp h))
    · rintro (⟨hy, _⟩ | hy1) <;> [exact hy; exact zero_lt_one.trans hy1]
  rw [h_split]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 2) - 1)) (volume.restrict (Ioc 0 1)) :=
      ((continuousOn_id.pow _).div
        (((Real.continuous_exp.comp (continuous_id.pow 2)).sub continuous_const).continuousOn)
        fun (y : ℝ) (hy : y ∈ Ioc 0 1) ↦
          sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_pos hy.1)).ne').aestronglyMeasurable
        measurableSet_Ioc
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    have hlow : y ^ 2 ≤ Real.exp (y ^ 2) - 1 := by linarith [Real.add_one_le_exp (y ^ 2)]
    have hden : 0 < Real.exp (y ^ 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_pos hy0))
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy0.le _) hden.le)]
    calc
      y ^ (d - 1) / (Real.exp (y ^ 2) - 1) ≤ y ^ (d - 1) / y ^ 2 :=
        div_le_div_of_nonneg_left (pow_nonneg hy0.le _) (sq_pos_of_pos hy0) hlow
      _ = y ^ (d - 3) := by
        rw [show d - 1 = (d - 3) + 2 by omega, pow_add,
          mul_div_cancel_right₀ _ (sq_pos_of_pos hy0).ne']
      _ ≤ 1 := pow_le_one₀ hy0.le hy.2
  · have hint1 : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp y - 1)) (Ioi 1) := by
      have h0 := Real.integrableOn_pow_div_exp_sub_one_Ioi one_pos (by omega : 1 ≤ d - 1)
      have h0' : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp y - 1)) (Ioi 0) := by
        simpa only [one_mul] using h0
      exact h0'.mono_set fun _ hy ↦ zero_lt_one.trans hy
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 2) - 1)) (volume.restrict (Ioi 1)) :=
      ((continuousOn_id.pow _).div
        (((Real.continuous_exp.comp (continuous_id.pow 2)).sub continuous_const).continuousOn)
        fun y hy ↦ sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
          (sq_pos_of_pos (zero_lt_one.trans hy))).ne').aestronglyMeasurable measurableSet_Ioi
    refine hint1.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hden1 : 0 < Real.exp y - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one.trans hy))
    have hden2 : 0 < Real.exp (y ^ 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_pos (zero_lt_one.trans hy)))
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (zero_lt_one.trans hy).le _) hden2.le)]
    exact div_le_div_of_nonneg_left (pow_nonneg (zero_lt_one.trans hy).le _) hden1
      (sub_le_sub_right (Real.exp_le_exp.mpr (le_self_pow₀ hy.le two_ne_zero)) 1)

/-- Massive Bose/critical-density kernel `y ^ (d - 1) / (exp (y ^ 2) - 1)` is integrable on
`(0, ∞)` if and only if `d ≥ 3` (Section 4, L647–652). -/
theorem integrableOn_massive_critical_iff {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 2) - 1)) (Ioi 0) ↔ 3 ≤ d := by
  constructor
  · intro hint
    by_contra hd3
    have hint_sub :
        IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 2) - 1)) (Ioc 0 (1 / 2)) :=
      hint.mono_set fun _ hy ↦ hy.1
    have hinv_int : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * y⁻¹) (Ioc 0 (1 / 2)) := by
      refine hint_sub.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      have hy_half : y ≤ 1 / 2 := hy.2
      have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
      have hupper : Real.exp (y ^ 2) - 1 ≤ 2 * y ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(y ^ 2)))
          (Real.exp_nonneg (y ^ 2))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul] at h1
        have hexp_le : Real.exp (y ^ 2) ≤ 2 := by
          have : 1 - y ^ 2 ≥ 1 / 2 := by linarith
          nlinarith
        nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        (1 / 2 : ℝ) * y⁻¹ ≤ y ^ (d - 1) / (2 * y ^ 2) := by
          rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
          · simp only [Nat.sub_self, pow_zero]
            have hle1 : y ≤ 1 := by linarith
            calc
              (1 / 2 : ℝ) * y⁻¹ = y / (2 * y ^ 2) := by field_simp [hy0.ne']
              _ ≤ 1 / (2 * y ^ 2) := div_le_div_of_nonneg_right hle1 (by positivity)
          · simp only [show 2 - 1 = 1 by rfl, pow_one]
            rw [show y / (2 * y ^ 2) = (1 / 2 : ℝ) * y⁻¹ by field_simp [hy0.ne']]
        _ ≤ y ^ (d - 1) / (Real.exp (y ^ 2) - 1) :=
          div_le_div_of_nonneg_left (pow_nonneg hy0.le _)
            (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_pos hy0))) hupper
    have hinv_Ioc : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioc 0 (1 / 2)) :=
      IntegrableOn.congr_fun (hinv_int.const_mul 2)
        (g := fun y : ℝ ↦ y⁻¹) (fun y _ ↦ by dsimp only; ring) measurableSet_Ioc
    have hint_iv :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hinv_Ioc
    rw [intervalIntegrable_inv_iff] at hint_iv
    exact hint_iv.elim (by norm_num) fun h ↦ h (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
      ⟨le_rfl, by norm_num⟩)
  · exact integrableOn_massive_critical_of_three_le

private lemma tendsto_critical_integral_of_integrable {α : ℕ} {d : ℕ}
    {q : ℝ} (hq : 0 < q)
    (hint : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (Ioi 0)) :
    Tendsto
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1))
      (𝓝[<] (1 / q))
      (𝓝 (∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (Real.exp (y ^ α) - 1))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun z y ↦ y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1))
    (f := fun y ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1))
    (bound := fun y ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) ?_ ?_ hint ?_
  · filter_upwards [eventually_mem_nhdsWithin,
      Ioo_mem_nhdsLT (div_pos one_pos hq)] with z _ hz0
    have hzq : 1 < (z * q)⁻¹ := (one_lt_inv₀ (mul_pos hz0.1 hq)).mpr ((lt_div_iff₀ hq).mp hz0.2)
    refine ((continuousOn_id.pow _).div ?_ fun y hy ↦ ?_).aestronglyMeasurable measurableSet_Ioi
    · exact (continuousOn_const.mul
        ((Real.continuous_exp.comp (continuous_id.pow α)).continuousOn)).sub continuousOn_const
    · have hexp : 1 ≤ Real.exp (y ^ α) := Real.one_le_exp (pow_nonneg hy.le α)
      exact (sub_pos.mpr (one_lt_mul_of_lt_of_le hzq hexp)).ne'
  · filter_upwards [eventually_mem_nhdsWithin,
      Ioo_mem_nhdsLT (div_pos one_pos hq)] with z _ hz0
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hzq : 1 < (z * q)⁻¹ := (one_lt_inv₀ (mul_pos hz0.1 hq)).mpr ((lt_div_iff₀ hq).mp hz0.2)
    have hexp1 : 1 < Real.exp (y ^ α) := Real.one_lt_exp_iff.mpr (pow_pos hy α)
    have hden0 : 0 < Real.exp (y ^ α) - 1 := sub_pos.mpr hexp1
    have hden : Real.exp (y ^ α) - 1 ≤ (z * q)⁻¹ * Real.exp (y ^ α) - 1 := by
      nlinarith [Real.exp_pos (y ^ α)]
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy.le _) (hden0.trans_le hden).le)]
    exact div_le_div_of_nonneg_left (pow_nonneg hy.le _) hden0 hden
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hexp1 : 1 < Real.exp (y ^ α) := Real.one_lt_exp_iff.mpr (pow_pos hy α)
    have hden0 : 0 < Real.exp (y ^ α) - 1 := sub_pos.mpr hexp1
    have hinv : Tendsto (fun z : ℝ ↦ (z * q)⁻¹ * Real.exp (y ^ α) - 1)
        (𝓝[<] (1 / q)) (𝓝 (Real.exp (y ^ α) - 1)) := by
      have hz_lim : Tendsto (fun z : ℝ ↦ (z * q)⁻¹) (𝓝[<] (1 / q)) (𝓝 1) := by
        have hmul : Tendsto (fun z : ℝ ↦ z * q) (𝓝[<] (1 / q)) (𝓝 1) := by
          have h0 : Tendsto (fun z : ℝ ↦ z * q) (𝓝 (1 / q)) (𝓝 (1 / q * q)) :=
            (continuous_id.mul continuous_const).tendsto (1 / q)
          rw [div_mul_cancel₀ _ hq.ne'] at h0
          exact tendsto_nhdsWithin_of_tendsto_nhds h0
        simpa using hmul.inv₀ one_ne_zero
      simpa using (hz_lim.mul_const (Real.exp (y ^ α))).sub_const 1
    exact tendsto_const_nhds.div hinv hden0.ne'

/-- Section 4 critical-density convergence (`z ↑ (1 / q)⁻`) in the massless regime (`d ≥ 2`). -/
theorem tendsto_critical_massless_integral {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp y - 1))
      (𝓝[<] (1 / q))
      (𝓝 (∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (Real.exp y - 1))) := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 1) - 1)) (Ioi 0) := by
    simpa only [pow_one] using (integrableOn_massless_critical_iff (by omega)).mpr hd
  simpa only [pow_one] using tendsto_critical_integral_of_integrable (α := 1) hq hint

/-- Section 4 critical-density convergence (`z ↑ (1 / q)⁻`) in the massive regime (`d ≥ 3`). -/
theorem tendsto_critical_massive_integral {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ 2) - 1))
      (𝓝[<] (1 / q))
      (𝓝 (∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (Real.exp (y ^ 2) - 1))) :=
  tendsto_critical_integral_of_integrable (α := 2) hq
    (integrableOn_massive_critical_of_three_le hd)

private lemma tendsto_critical_integral_atTop_of_not_integrable {α : ℕ} (hα : 1 ≤ α) {d : ℕ}
    {q : ℝ} (hq : 0 < q)
    (hnot : ¬ IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (Ioi 0)) :
    Tendsto
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1))
      (𝓝[<] (1 / q)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (Ioi 0) :=
    (continuousOn_id.pow _).div
      ((Real.continuous_exp.comp (continuous_id.pow α)).sub continuous_const).continuousOn
      fun y hy ↦ sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (pow_pos hy α)).ne'
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y ^ (d - 1) / (Real.exp (y ^ α) - 1) := fun y hy ↦
    div_nonneg (pow_nonneg hy.le _) (sub_nonneg.mpr (Real.one_le_exp (pow_nonneg hy.le α)))
  have hi1 : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (Ioi 1) := by
    have hint1 : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp y - 1)) (Ioi 1) := by
      rcases le_or_gt d 1 with hd1 | hd2
      · have h1 : IntegrableOn (fun y : ℝ ↦ y ^ 1 / (Real.exp y - 1)) (Ioi 1) := by
          have h0 := Real.integrableOn_pow_div_exp_sub_one_Ioi one_pos le_rfl
          have h0' : IntegrableOn (fun y : ℝ ↦ y ^ 1 / (Real.exp y - 1)) (Ioi 0) := by
            simpa only [one_mul] using h0
          exact h0'.mono_set fun _ hy ↦ zero_lt_one.trans hy
        have hmeas1 : AEStronglyMeasurable
            (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp y - 1)) (volume.restrict (Ioi 1)) :=
          ((continuousOn_id.pow _).div
            ((Real.continuous_exp.sub continuous_const).continuousOn)
            fun y (hy : 1 < y) ↦
              sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one.trans hy)).ne'
            ).aestronglyMeasurable measurableSet_Ioi
        refine h1.mono' hmeas1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (zero_lt_one.trans hy).le _)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one.trans hy))).le)]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hy.le (by omega))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one.trans hy))).le
      · have h0 := Real.integrableOn_pow_div_exp_sub_one_Ioi one_pos (by omega : 1 ≤ d - 1)
        have h0' : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp y - 1)) (Ioi 0) := by
          simpa only [one_mul] using h0
        exact h0'.mono_set fun _ hy ↦ zero_lt_one.trans hy
    refine hint1.mono' (hmeas.mono_set fun _ hy ↦ zero_lt_one.trans hy) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    rw [Real.norm_of_nonneg (hnonneg y (zero_lt_one.trans hy))]
    exact div_le_div_of_nonneg_left (pow_nonneg (zero_lt_one.trans hy).le _)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one.trans hy)))
      (sub_le_sub_right (Real.exp_le_exp.mpr (le_self_pow₀ hy.le (by omega))) 1)
  have hnot_Ioc :
      ¬ IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (Ioc 0 1) := by
    intro hint01
    apply hnot
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by
      ext y; constructor
      · intro hy; exact by_cases (fun h : y ≤ 1 ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr (not_le.mp h))
      · rintro (⟨hy, _⟩ | hy1) <;> [exact hy; exact zero_lt_one.trans hy1]]
    exact hint01.union hi1
  have htop_Ioc :
      ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ (d - 1) / (Real.exp (y ^ α) - 1)) = ⊤ := by
    by_contra hlt
    apply hnot_Ioc
    refine ⟨hmeas.mono_set fun _ h ↦ h.1, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.mpr hlt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hnonneg y hy.1
  have htrunc_lim : Tendsto
      (fun n : ℕ ↦ ∫ y in Ioc (1 / ((n : ℝ) + 1)) 1, y ^ (d - 1) / (Real.exp (y ^ α) - 1))
      atTop atTop := by
    let s : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 1)) 1
    let φ : ℝ → ENNReal := fun y ↦ ENNReal.ofReal (y ^ (d - 1) / (Real.exp (y ^ α) - 1))
    have hmono_set : Monotone s := fun m n hmn y hy ↦
      ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hy.1, hy.2⟩
    have hs_meas : ∀ n : ℕ, Measurable ((s n).indicator φ) := fun n ↦
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (d - 1)).div
        ((Real.continuous_exp.measurable.comp (measurable_id.pow_const α)).sub
          measurable_const))).indicator measurableSet_Ioc
    have h_mono : ∀ᵐ y ∂volume, Monotone (fun n ↦ (s n).indicator φ y) :=
      Eventually.of_forall fun y m n hmn ↦
        Set.indicator_le_indicator_of_subset (hmono_set hmn) (fun _ ↦ zero_le) y
    have h_tendsto : ∀ᵐ y ∂volume,
        Tendsto (fun n ↦ (s n).indicator φ y) atTop (𝓝 ((Ioc (0 : ℝ) 1).indicator φ y)) := by
      filter_upwards with y
      by_cases hy : y ∈ Ioc (0 : ℝ) 1
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hy.1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with m hm
        have hm' : 1 / ((m : ℝ) + 1) < y :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hN
        have hym : y ∈ s m := ⟨hm', hy.2⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hym]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
        have hm_not : y ∉ s m := fun hm ↦ hy ⟨lt_trans (by positivity) hm.1, hm.2⟩
        dsimp only
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hm_not]
    have hl_sup := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hs_meas n).aemeasurable) h_mono h_tendsto
    dsimp only [s, φ] at hl_sup
    simp_rw [lintegral_indicator measurableSet_Ioc] at hl_sup
    rw [htop_Ioc] at hl_sup
    rw [Filter.tendsto_atTop]
    intro K
    have hl_ev := (tendsto_order.mp hl_sup).1 (ENNReal.ofReal (max K 0 + 1)) ENNReal.ofReal_lt_top
    filter_upwards [hl_ev] with m hm
    have hint_m :
        IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1))
          (Ioc (1 / ((m : ℝ) + 1)) 1) :=
      (hcont.mono fun _ (hy : _ ∈ Icc (1 / ((m : ℝ) + 1)) 1) ↦
        lt_of_lt_of_le (by positivity) hy.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heq_set :
        ENNReal.ofReal
          (∫ y in Ioc (1 / ((m : ℝ) + 1)) 1, y ^ (d - 1) / (Real.exp (y ^ α) - 1)) =
        ∫⁻ y in Ioc (1 / ((m : ℝ) + 1)) 1,
          ENNReal.ofReal (y ^ (d - 1) / (Real.exp (y ^ α) - 1)) := by
      refine ofReal_integral_eq_lintegral_ofReal hint_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hnonneg y (lt_trans (by positivity) hy.1)
    have hK_le : max K 0 + 1 ≤
        ∫ y in Ioc (1 / ((m : ℝ) + 1)) 1, y ^ (d - 1) / (Real.exp (y ^ α) - 1) := by
      rw [← ENNReal.ofReal_le_ofReal_iff
        (setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hnonneg y (lt_trans (by positivity) hy.1)),
        heq_set]
      exact hm.le
    linarith [le_max_left K 0]
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htrunc_lim (M + 1)).exists
  let a : ℝ := 1 / ((N : ℝ) + 1)
  have ha0 : 0 < a := by positivity
  have hlim_Ioc : Tendsto
      (fun z : ℝ ↦ ∫ y in Ioc a 1, y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1))
      (𝓝[<] (1 / q))
      (𝓝 (∫ y in Ioc a 1, y ^ (d - 1) / (Real.exp (y ^ α) - 1))) := by
    have hint_a :
        IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) (Ioc a 1) :=
      (hcont.mono fun _ (hy : _ ∈ Icc a 1) ↦ lt_of_lt_of_le ha0 hy.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y ↦ y ^ (d - 1) / (Real.exp (y ^ α) - 1)) ?_ ?_ hint_a ?_
    · filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsLT (div_pos one_pos hq)] with z _ hz0
      have hzq : 1 < (z * q)⁻¹ := (one_lt_inv₀ (mul_pos hz0.1 hq)).mpr ((lt_div_iff₀ hq).mp hz0.2)
      refine ((continuousOn_id.pow _).div ?_ fun y hy ↦ ?_).aestronglyMeasurable
          measurableSet_Ioc
      · exact (continuousOn_const.mul
          ((Real.continuous_exp.comp (continuous_id.pow α)).continuousOn)).sub continuousOn_const
      · have hy0 : 0 < y := lt_trans ha0 hy.1
        exact (sub_pos.mpr (one_lt_mul_of_lt_of_le hzq
          (Real.one_le_exp (pow_nonneg hy0.le α)))).ne'
    · filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsLT (div_pos one_pos hq)] with z _ hz0
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := lt_trans ha0 hy.1
      have hzq : 1 < (z * q)⁻¹ := (one_lt_inv₀ (mul_pos hz0.1 hq)).mpr ((lt_div_iff₀ hq).mp hz0.2)
      have hden0 : 0 < Real.exp (y ^ α) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (pow_pos hy0 α))
      have hden : Real.exp (y ^ α) - 1 ≤ (z * q)⁻¹ * Real.exp (y ^ α) - 1 := by
        nlinarith [Real.exp_pos (y ^ α)]
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy0.le _) (hden0.trans_le hden).le)]
      exact div_le_div_of_nonneg_left (pow_nonneg hy0.le _) hden0 hden
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := lt_trans ha0 hy.1
      have hden0 : 0 < Real.exp (y ^ α) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (pow_pos hy0 α))
      have hinv : Tendsto (fun z : ℝ ↦ (z * q)⁻¹ * Real.exp (y ^ α) - 1)
          (𝓝[<] (1 / q)) (𝓝 (Real.exp (y ^ α) - 1)) := by
        have hz_lim : Tendsto (fun z : ℝ ↦ (z * q)⁻¹) (𝓝[<] (1 / q)) (𝓝 1) := by
          have hmul : Tendsto (fun z : ℝ ↦ z * q) (𝓝[<] (1 / q)) (𝓝 1) := by
            have h0 : Tendsto (fun z : ℝ ↦ z * q) (𝓝 (1 / q)) (𝓝 (1 / q * q)) :=
              (continuous_id.mul continuous_const).tendsto (1 / q)
            rw [div_mul_cancel₀ _ hq.ne'] at h0
            exact tendsto_nhdsWithin_of_tendsto_nhds h0
          simpa using hmul.inv₀ one_ne_zero
        simpa using (hz_lim.mul_const (Real.exp (y ^ α))).sub_const 1
      exact tendsto_const_nhds.div hinv hden0.ne'
  filter_upwards [hlim_Ioc.eventually (Ioi_mem_nhds (by linarith : M < _)),
    eventually_mem_nhdsWithin, Ioo_mem_nhdsLT (div_pos one_pos hq)] with z hzM _ hz0
  have hzq : 1 < (z * q)⁻¹ := (one_lt_inv₀ (mul_pos hz0.1 hq)).mpr ((lt_div_iff₀ hq).mp hz0.2)
  have hint_full : IntegrableOn
      (fun y : ℝ ↦ y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1)) (Ioi 0) := by
    have h_split : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext y; constructor
      · intro hy; exact by_cases (fun h : y ≤ 1 ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr (not_le.mp h))
      · rintro (⟨hy, _⟩ | hy1) <;> [exact hy; exact zero_lt_one.trans hy1]
    rw [h_split]
    refine IntegrableOn.union ?_ ?_
    · have hc0 : ContinuousOn
          (fun y : ℝ ↦ y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1)) (Icc 0 1) :=
        (continuousOn_id.pow _).div
          ((continuousOn_const.mul ((Real.continuous_exp.comp
            (continuous_id.pow α)).continuousOn)).sub continuousOn_const)
          fun y hy ↦ (sub_pos.mpr (one_lt_mul_of_lt_of_le hzq
            (Real.one_le_exp (pow_nonneg hy.1 α)))).ne'
      exact hc0.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hc1 : IntegrableOn
          (fun y : ℝ ↦ ((z * q)⁻¹ - 1)⁻¹ * (y ^ (d - 1) * Real.exp (-(1 * y)))) (Ioi 1) :=
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (d - 1) one_pos).mono_set
          fun _ hy ↦ zero_lt_one.trans hy).const_mul _
      refine hc1.mono' (((continuousOn_id.pow _).div ?_ fun y hy ↦ ?_).aestronglyMeasurable
        measurableSet_Ioi) ?_
      · exact (continuousOn_const.mul ((Real.continuous_exp.comp
          (continuous_id.pow α)).continuousOn)).sub continuousOn_const
      · exact (sub_pos.mpr (one_lt_mul_of_lt_of_le hzq
          (Real.one_le_exp (pow_nonneg (zero_lt_one.trans hy).le α)))).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
        have hden : 0 < (z * q)⁻¹ * Real.exp (y ^ α) - 1 :=
          sub_pos.mpr (one_lt_mul_of_lt_of_le hzq
            (Real.one_le_exp (pow_nonneg (zero_lt_one.trans hy).le α)))
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (zero_lt_one.trans hy).le _) hden.le)]
        have hexp_le : Real.exp y ≤ Real.exp (y ^ α) :=
          Real.exp_le_exp.mpr (le_self_pow₀ hy.le (by omega))
        have hzq1 : 0 < (z * q)⁻¹ - 1 := sub_pos.mpr hzq
        have hden_ge : ((z * q)⁻¹ - 1) * Real.exp y ≤ (z * q)⁻¹ * Real.exp (y ^ α) - 1 := by
          have : 1 ≤ Real.exp y := Real.one_le_exp (zero_lt_one.trans hy).le
          nlinarith
        calc
          y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1)
            ≤ y ^ (d - 1) / (((z * q)⁻¹ - 1) * Real.exp y) :=
              div_le_div_of_nonneg_left (pow_nonneg (zero_lt_one.trans hy).le _)
                (mul_pos hzq1 (Real.exp_pos y)) hden_ge
          _ = ((z * q)⁻¹ - 1)⁻¹ * (y ^ (d - 1) * Real.exp (-(1 * y))) := by
              rw [one_mul, Real.exp_neg, div_eq_mul_inv, mul_inv]
              ring
  have hmono_int :
      ∫ y in Ioc a 1, y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1) ≤
      ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ α) - 1) := by
    refine setIntegral_mono_set hint_full ?_
      (Set.Ioc_subset_Ioi_self.trans
        (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ a))).eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact div_nonneg (pow_nonneg hy.le _) (sub_pos.mpr (one_lt_mul_of_lt_of_le hzq
      (Real.one_le_exp (pow_nonneg hy.le α)))).le
  exact (hzM.trans_le hmono_int).le

/-- Section 4 critical-density divergence (`z ↑ (1 / q)⁻`) in the `d = 1` massless regime. -/
theorem tendsto_critical_massless_dim_one_atTop {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), 1 / ((z * q)⁻¹ * Real.exp y - 1))
      (𝓝[<] (1 / q)) atTop := by
  have hnot : ¬ IntegrableOn (fun y : ℝ ↦ y ^ (1 - 1) / (Real.exp (y ^ 1) - 1)) (Ioi 0) := by
    simpa [Nat.sub_self, pow_zero, pow_one, one_mul] using
      Real.not_integrableOn_div_exp_sub_one_Ioi one_pos
  simpa [Nat.sub_self, pow_zero, pow_one] using
    tendsto_critical_integral_atTop_of_not_integrable (α := 1) le_rfl (d := 1) hq hnot

/-- Section 4 critical-density divergence (`z ↑ (1 / q)⁻`) in the `d = 1, 2` massive regime. -/
theorem tendsto_critical_massive_integral_atTop {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / ((z * q)⁻¹ * Real.exp (y ^ 2) - 1))
      (𝓝[<] (1 / q)) atTop := by
  have hnot : ¬ IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / (Real.exp (y ^ 2) - 1)) (Ioi 0) := by
    rw [integrableOn_massive_critical_iff hd1]
    omega
  exact tendsto_critical_integral_atTop_of_not_integrable (α := 2) (by omega) hq hnot

/-- Section 4, Remark (i) (L690): in the massless regime (`d ≥ 1`), the condensate constant
`a * (h * z / (1 - z * q))` is `o(β ^ (-d))` as `β ↓ 0`. -/
theorem condensate_isLittleO_massless {d : ℕ} (hd : 1 ≤ d) (a h q z : ℝ) :
    (fun _ : ℝ ↦ a * (h * z / (1 - z * q))) =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
  have h0 : Tendsto (fun β : ℝ ↦ β ^ (d : ℤ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [zpow_natCast]
    simpa only [zero_pow (by omega : d ≠ 0)] using
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow d).tendsto (0 : ℝ))
  have hlim : Tendsto (fun β : ℝ ↦ (a * (h * z / (1 - z * q))) / β ^ (-(d : ℤ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun β : ℝ ↦ (a * (h * z / (1 - z * q))) * β ^ (d : ℤ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul (a * (h * z / (1 - z * q)))
    refine hmul.congr' (Eventually.of_forall fun β ↦ ?_)
    dsimp only
    rw [zpow_neg, div_inv_eq_mul]
  refine isLittleO_of_tendsto' ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) hzero
  exact False.elim (zpow_ne_zero _ hβ.ne' hzero)

/-- Section 4, Remark (i) (L690): in the massive regime (`d ≥ 1`), the condensate constant
`a * (h * z / (1 - z * q))` is `o(β ^ (-d / 2))` as `β ↓ 0`. -/
theorem condensate_isLittleO_massive {d : ℕ} (hd : 1 ≤ d) (a h q z : ℝ) :
    (fun _ : ℝ ↦ a * (h * z / (1 - z * q))) =o[𝓝[>] 0]
      fun β : ℝ ↦ β ^ (-((d : ℝ) / 2)) := by
  have hpos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have h0 : Tendsto (fun β : ℝ ↦ β ^ ((d : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hpos.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.rpow_const fun _ ↦ Or.inr hpos.le).tendsto 0)
  have hlim : Tendsto (fun β : ℝ ↦ (a * (h * z / (1 - z * q))) / β ^ (-((d : ℝ) / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun β : ℝ ↦ (a * (h * z / (1 - z * q))) * β ^ ((d : ℝ) / 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul (a * (h * z / (1 - z * q)))
    refine hmul.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [Real.rpow_neg hβ.le, div_inv_eq_mul]
  refine isLittleO_of_tendsto' ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) hzero
  exact False.elim ((Real.rpow_pos_of_pos hβ _).ne' hzero)

end Papers.arxiv_2210_06395
