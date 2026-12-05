/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10245.AngularAnalyticity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nilpotent Center Asymptotics of the Period Function (`λ = -1`)

Formalization of the nilpotent-center pole behavior (`\label{PHDPH}`, part 2) of the period
function $T(h)$ and its derivative $T'(h)$ at `λ = -1` for the planar potential system
$x' = -y$, $y' = x + \lambda \sin x$ from Jihua Wang,
*"A potential system with infinitely many critical periods"*.

## Main declarations

* `Papers.arxiv_2210_10245.tendsto_evenCenterPeriod_potentialSystem_neg_one_zero`
* `Papers.arxiv_2210_10245.tendsto_deriv_evenCenterPeriod_potentialSystem_neg_one_zero`
* `Papers.arxiv_2210_10245.evenCenterPeriod_potentialSystem_neg_one_bounds`
* `Papers.arxiv_2210_10245.isBigO_evenCenterPeriod_potentialSystem_neg_one_zero`
* `Papers.arxiv_2210_10245.tendsto_mul_evenCenterPeriod_potentialSystem_neg_one_zero`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{PHDPH}` (lines 176–178, nilpotent center `λ = -1`):
    `tendsto_evenCenterPeriod_potentialSystem_neg_one_zero`,
    `tendsto_deriv_evenCenterPeriod_potentialSystem_neg_one_zero`,
    `evenCenterPeriod_potentialSystem_neg_one_bounds`,
    `isBigO_evenCenterPeriod_potentialSystem_neg_one_zero`,
    `tendsto_mul_evenCenterPeriod_potentialSystem_neg_one_zero`.

## Formalization notes

See `Papers/arxiv_2210_10245/README.md` (`## Formalization Notes`, item 2): at the nilpotent
center `λ = -1`, the period function satisfies two-sided `h^(-1/4)` Puiseux growth bounds
(`evenCenterPeriod_potentialSystem_neg_one_bounds`,
`isBigO_evenCenterPeriod_potentialSystem_neg_one_zero`), so `h * T(h) → 0` as `h → 0⁺`
(`tendsto_mul_evenCenterPeriod_potentialSystem_neg_one_zero`); the phrase "pole of order 1 at `O`"
in `\label{PHDPH}` refers to a nilpotent center of index `1` (`h^(-1/4)` Puiseux singularity
order) rather than a meromorphic simple pole in `h` (refuted in
`Papers.arxiv_2210_10245.Errata`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Nilpotent center asymptotics (`\label{PHDPH}`, case `λ = -1`) -/

private lemma intervalIntegrable_inv_sqrt_sub_energy_nilp {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) {h : ℝ} (hh : 0 < h) :
    IntervalIntegrable (fun x ↦ (Real.sqrt (h - G x))⁻¹) volume 0 (turningPoint G h) := by
  have ha : 0 < turningPoint G h := turningPoint_pos hc hh
  have hGa := energy_turningPoint hc hh
  have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun x ↦ -g x) (U := fun x ↦ 2 * G x) (E := 2 * h) ha
    (fun x ↦ ((hc.hasDerivAt_energy x).const_mul 2).congr_deriv (by ring))
    (fun x hx ↦ by have hlt := hc.strictMonoOn_energy hx.1 ha.le hx.2; linarith)
    (by linarith) (by linarith [hc.force_pos (turningPoint G h) ha])
  refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
  rw [show 2 * h - 2 * G x = 2 * (h - G x) by ring, Real.sqrt_mul two_pos.le, mul_inv]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']

private lemma nonneg_on_Icc_of_deriv_nonneg {b : ℝ} (hb : 0 ≤ b) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc 0 b, 0 ≤ f' x) : ∀ x ∈ Icc 0 b, 0 ≤ f x := by
  have hcont : ContinuousOn f (Icc 0 b) := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 b)) := fun x hx ↦
    (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont hdiff fun x hx ↦ by
    rw [(hd x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx)
  intro x hx
  simpa [hf0] using hm ⟨le_rfl, hb⟩ hx hx.1

private lemma trig_bounds_Icc_zero_one :
    ∀ y ∈ Icc (0 : ℝ) 1,
      y ^ 3 / 12 ≤ y - Real.sin y ∧
      y - Real.sin y ≤ y ^ 3 / 6 ∧
      y ^ 3 / 6 ≤ Real.sin y - y * Real.cos y ∧
      y ^ 4 / 48 ≤ potentialSystemEnergy (-1) y ∧
      potentialSystemEnergy (-1) y ≤ y ^ 4 / 24 := by
  have hf3 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ y - Real.sin y :=
    nonneg_on_Icc_of_deriv_nonneg zero_le_one (by simp)
      (fun u _ ↦ (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
      (fun u _ ↦ sub_nonneg.mpr (Real.cos_le_one u))
  have hf2 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) :=
    nonneg_on_Icc_of_deriv_nonneg zero_le_one (by simp)
      (fun u _ ↦ ((((hasDerivAt_id u).pow 2).div_const 2).congr_deriv (by simp [id_eq])).sub
        (((Real.hasDerivAt_cos u).const_sub (1 : ℝ)).congr_deriv (by ring)))
      hf3
  have hf1 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ y ^ 3 / 6 - (y - Real.sin y) :=
    nonneg_on_Icc_of_deriv_nonneg zero_le_one (by simp)
      (fun u _ ↦ ((((hasDerivAt_id u).pow 3).div_const 6).congr_deriv (by simp [id_eq]; ring)).sub
        ((hasDerivAt_id u).sub (Real.hasDerivAt_sin u)))
      hf2
  have hf0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ y ^ 4 / 24 - potentialSystemEnergy (-1) y :=
    nonneg_on_Icc_of_deriv_nonneg zero_le_one (by simp [potentialSystemEnergy_apply])
      (fun u _ ↦ by
        have h2 := hasDerivAt_potentialSystemEnergy (-1) u
        simp only [potentialSystemForce_apply] at h2
        exact ((((hasDerivAt_id u).pow 4).div_const 24).congr_deriv (by simp [id_eq]; ring)).sub
          (h2.congr_deriv (by ring)))
      hf1
  have hg_low : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ y - Real.sin y - y ^ 3 / 12 :=
    nonneg_on_Icc_of_deriv_nonneg (f' := fun u ↦ 1 - Real.cos u - u ^ 2 / 4) zero_le_one (by simp)
      (fun u _ ↦ ((hasDerivAt_id u).sub (Real.hasDerivAt_sin u)).sub
        ((((hasDerivAt_id u).pow 3).div_const 12).congr_deriv (by simp [id_eq]; ring)))
      fun u hu ↦ by
        have h0 := hf0 u hu
        rw [potentialSystemEnergy_apply] at h0
        have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
        linarith [sq_nonneg u,
          show u ^ 2 / 2 + -1 * (1 - Real.cos u) = u ^ 2 / 2 - (1 - Real.cos u) by ring]
  have hG_low : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ potentialSystemEnergy (-1) y - y ^ 4 / 48 :=
    nonneg_on_Icc_of_deriv_nonneg (f' := fun u ↦ (u - Real.sin u) - u ^ 3 / 12)
      zero_le_one (by simp [potentialSystemEnergy_apply])
      (fun u _ ↦ by
        have h2 := hasDerivAt_potentialSystemEnergy (-1) u
        simp only [potentialSystemForce_apply] at h2
        exact (h2.congr_deriv (by ring)).sub
          ((((hasDerivAt_id u).pow 4).div_const 48).congr_deriv (by simp [id_eq]; ring)))
      fun u hu ↦ by linarith [hg_low u hu]
  have hvir : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin y - y * Real.cos y - y ^ 3 / 6 :=
    nonneg_on_Icc_of_deriv_nonneg (f' := fun u ↦ u * Real.sin u - u ^ 2 / 2) zero_le_one (by simp)
      (fun u _ ↦ (((Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u))).congr_deriv (by simp [id_eq])).sub
        ((((hasDerivAt_id u).pow 3).div_const 6).congr_deriv (by simp [id_eq]; ring)))
      fun u hu ↦ by
        have h1 := hf1 u hu
        have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        have hu3 : u ^ 3 ≤ u := by nlinarith [hu.1, sq_nonneg u]
        have hsin : u / 2 ≤ Real.sin u := by linarith [hu.1]
        nlinarith [hu.1, mul_le_mul_of_nonneg_left hsin hu.1]
  intro y hy
  exact ⟨by linarith [hg_low y hy], by linarith [hf1 y hy], by linarith [hvir y hy],
    by linarith [hG_low y hy], by linarith [hf0 y hy]⟩

private lemma continuous_potentialSystemForce_neg_one : Continuous (potentialSystemForce (-1)) := by
  rw [potentialSystemForce_def]; fun_prop

private noncomputable def nilpW (θ t : ℝ) : ℝ := Real.sin θ + t * (1 - Real.sin θ)
private noncomputable def nilpI (x θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, potentialSystemForce (-1) (x * nilpW θ t)
private noncomputable def nilpQ (x θ : ℝ) : ℝ := (x * (1 + Real.sin θ)) / nilpI x θ

private lemma nilpW_mem_Icc {θ t : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2))
    (ht : t ∈ Icc (0 : ℝ) 1) : nilpW θ t ∈ Icc (0 : ℝ) 1 := by
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hsin_le := Real.sin_le_one θ
  exact ⟨by dsimp only [nilpW]; nlinarith [ht.1, ht.2],
    by dsimp only [nilpW]; nlinarith [ht.1, ht.2]⟩

private lemma nilpI_low {x θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) : x ^ 3 / 192 ≤ nilpI x θ := by
  have hc : Continuous fun t ↦ potentialSystemForce (-1) (x * nilpW θ t) :=
    continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)
  have h1 : (1 / 2 : ℝ) * (x ^ 3 / 96) ≤
      ∫ t in (1 / 2 : ℝ)..1, potentialSystemForce (-1) (x * nilpW θ t) := by
    have hm := intervalIntegral.integral_mono_on (a := 1 / 2) (b := 1) (by norm_num)
      (intervalIntegrable_const (μ := volume) (c := x ^ 3 / 96)) (hc.intervalIntegrable (1 / 2) 1)
      fun t ht ↦ by
        have hw := nilpW_mem_Icc hθ ⟨by linarith [ht.1], ht.2⟩
        have hy : x * nilpW θ t ∈ Icc 0 1 := ⟨mul_nonneg hx0.le hw.1, by nlinarith [hw.1, hw.2]⟩
        have hsin_nn :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
        have hw_ge : 1 / 2 ≤ nilpW θ t := by
          dsimp only [nilpW]; nlinarith [ht.1, ht.2, hsin_nn]
        have hcub : (x / 2) ^ 3 ≤ (x * nilpW θ t) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) 3
        rw [potentialSystemForce_apply]
        linarith [(trig_bounds_Icc_zero_one (x * nilpW θ t) hy).1,
          show x * nilpW θ t + -1 * Real.sin (x * nilpW θ t) =
            x * nilpW θ t - Real.sin (x * nilpW θ t) by ring,
          show (x / 2) ^ 3 / 12 = x ^ 3 / 96 by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have h2 : ∫ t in (1 / 2 : ℝ)..1, potentialSystemForce (-1) (x * nilpW θ t) ≤ nilpI x θ := by
    dsimp only [nilpI]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), potentialSystemForce (-1) (x * nilpW θ t) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ by
        have hw := nilpW_mem_Icc hθ ⟨ht.1, by linarith [ht.2]⟩
        have hy : x * nilpW θ t ∈ Icc 0 1 := ⟨mul_nonneg hx0.le hw.1, by nlinarith [hw.1, hw.2]⟩
        rw [potentialSystemForce_apply]
        linarith [(trig_bounds_Icc_zero_one _ hy).1, pow_nonneg hy.1 3,
          show x * nilpW θ t + -1 * Real.sin (x * nilpW θ t) =
            x * nilpW θ t - Real.sin (x * nilpW θ t) by ring]
    linarith
  linarith

private lemma nilpQ_up {x θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) : nilpQ x θ ≤ 384 / x ^ 2 := by
  have hnum : x * (1 + Real.sin θ) ≤ 2 * x := by nlinarith [Real.sin_le_one θ]
  calc nilpQ x θ ≤ (2 * x) / (x ^ 3 / 192) :=
        div_le_div₀ (by positivity) hnum (by positivity) (nilpI_low hx0 hx1 hθ)
    _ = 384 / x ^ 2 := by field_simp [hx0.ne']; norm_num

private lemma turningPoint_neg_one_bounds {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) (potentialSystemEnergy (-1) 1)) :
    let a := turningPoint (potentialSystemEnergy (-1)) h
    0 < a ∧ a < 1 ∧ (24 * h) ^ (1 / 4 : ℝ) ≤ a := by
  have hc := isGlobalEvenCenter_potentialSystem
    (isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩)
  set a := turningPoint (potentialSystemEnergy (-1)) h
  have ha : 0 < a := turningPoint_pos hc hh.1
  have hGa : potentialSystemEnergy (-1) a = h := energy_turningPoint hc hh.1
  have ha_lt_one : a < 1 := lt_of_not_ge fun hge ↦
    absurd ((hc.strictMonoOn_energy.le_iff_le zero_le_one ha.le).mpr hge) (by linarith [hh.2])
  have ha_quartic : h ≤ a ^ 4 / 24 :=
    hGa ▸ (trig_bounds_Icc_zero_one a ⟨ha.le, ha_lt_one.le⟩).2.2.2.2
  have ha_low : (24 * h) ^ (1 / 4 : ℝ) ≤ a := by
    calc (24 * h) ^ (1 / 4 : ℝ) ≤ (a ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith [hh.1]) (by linarith) (by norm_num)
      _ = a := by rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha.le]; norm_num
  exact ⟨ha, ha_lt_one, ha_low⟩

/-- Nilpotent-center period blowup limit: for `λ = -1` (nilpotent center
of order 1), `T(h) → +∞` as `h → 0⁺`. -/
theorem tendsto_evenCenterPeriod_potentialSystem_neg_one_zero :
    Tendsto (evenCenterPeriod (potentialSystemEnergy (-1))) (𝓝[>] 0) atTop := by
  have hlam : IsGlobalPotentialParam (-1) :=
    isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hc := isGlobalEvenCenter_potentialSystem hlam
  rw [tendsto_atTop]
  intro M
  let C : ℝ := 2 * Real.sqrt 2 * (24 : ℝ) ^ (1 / 4 : ℝ)
  have hC_pos : 0 < C := by positivity
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hG1_pos : 0 < potentialSystemEnergy (-1) 1 := hc.energy_pos_of_ne one_ne_zero
  filter_upwards [Ioo_mem_nhdsGT (lt_min hG1_pos (pow_pos (div_pos hC_pos hM'_pos) 4))] with h hh
  have hh_lt1 : h < potentialSystemEnergy (-1) 1 := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_lt2 : h < (C / M') ^ 4 := lt_of_lt_of_le hh.2 (min_le_right _ _)
  set a := turningPoint (potentialSystemEnergy (-1)) h
  have ha : 0 < a := turningPoint_pos hc hh.1
  have hGa : potentialSystemEnergy (-1) a = h := energy_turningPoint hc hh.1
  have ha_lt_one : a < 1 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h1 : potentialSystemEnergy (-1) 1 = h := heq ▸ hGa
      linarith
    · have := hc.strictMonoOn_energy zero_le_one ha.le hgt; linarith
  have ha_quartic : h ≤ a ^ 4 / 24 := by
    rw [← hGa]; exact (trig_bounds_Icc_zero_one a ⟨ha.le, ha_lt_one.le⟩).2.2.2.2
  have ha_low : (24 * h) ^ (1 / 4 : ℝ) ≤ a := by
    calc (24 * h) ^ (1 / 4 : ℝ) ≤ (a ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith [hh.1]) (by linarith) (by norm_num)
      _ = a := by rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha.le]; norm_num
  rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hh.1]
  have hint_pot := intervalIntegrable_inv_sqrt_sub_energy_nilp hc hh.1
  have hmono_int : a * (Real.sqrt h)⁻¹ ≤
      ∫ x in (0 : ℝ)..a, (Real.sqrt (h - potentialSystemEnergy (-1) x))⁻¹ := by
    have h1 : ∫ _ in (0 : ℝ)..a, (Real.sqrt h)⁻¹ ≤
        ∫ x in (0 : ℝ)..a, (Real.sqrt (h - potentialSystemEnergy (-1) x))⁻¹ := by
      rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hint_pot) measurableSet_Ioo ?_
      intro x hx
      have hsub_pos : 0 < h - potentialSystemEnergy (-1) x := by
        have := hc.strictMonoOn_energy hx.1.le ha.le hx.2; linarith [hGa]
      have hGx_nn : 0 ≤ potentialSystemEnergy (-1) x := (hc.energy_pos_of_ne hx.1.ne').le
      exact inv_anti₀ (Real.sqrt_pos.mpr hsub_pos) (Real.sqrt_le_sqrt (by linarith))
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have hsq_h : (Real.sqrt h)⁻¹ = h ^ (-(1 / 4 : ℝ)) * h ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hh.1, Real.sqrt_eq_rpow, ← Real.rpow_neg hh.1.le]; congr 1; norm_num
  have hcancel : h ^ (1 / 4 : ℝ) * h ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hh.1, add_neg_cancel, Real.rpow_zero]
  have hh_lt : h ^ (1 / 4 : ℝ) < C / M' := by
    have hlt := Real.rpow_lt_rpow hh.1.le hh_lt2 (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_natCast (C / M') 4, ← Real.rpow_mul (div_pos hC_pos hM'_pos).le,
      show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hlt
  have hlow_prod : M' ≤ 2 * Real.sqrt 2 * (a * (Real.sqrt h)⁻¹) := by
    have h2 : M' ≤ C * h ^ (-(1 / 4 : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left hh_lt hM'_pos
      rw [mul_div_cancel₀ _ hM'_pos.ne'] at hmul
      calc M' = (M' * h ^ (1 / 4 : ℝ)) * h ^ (-(1 / 4 : ℝ)) := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ C * h ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul.le (Real.rpow_nonneg hh.1.le _)
    have h1 : C * h ^ (-(1 / 4 : ℝ)) ≤ 2 * Real.sqrt 2 * (a * (Real.sqrt h)⁻¹) := by
      calc C * h ^ (-(1 / 4 : ℝ))
            = 2 * Real.sqrt 2 * (((24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) *
                (h ^ (-(1 / 4 : ℝ)) * h ^ (-(1 / 4 : ℝ)))) := by
              dsimp only [C]; linear_combination
                (2 * Real.sqrt 2 * (24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (-(1 / 4 : ℝ))) * hcancel.symm
        _ = 2 * Real.sqrt 2 * ((24 * h) ^ (1 / 4 : ℝ) * (Real.sqrt h)⁻¹) := by
              rw [Real.mul_rpow (by norm_num) hh.1.le, hsq_h]
        _ ≤ 2 * Real.sqrt 2 * (a * (Real.sqrt h)⁻¹) := by gcongr
    exact h2.trans h1
  exact (le_max_left M 1).trans (hlow_prod.trans
    (mul_le_mul_of_nonneg_left hmono_int (by positivity)))

private noncomputable def nilpI' (x θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - Real.cos (x * nilpW θ t)) * nilpW θ t
private noncomputable def nilpQ' (x θ : ℝ) : ℝ :=
  ((1 + Real.sin θ) * (nilpI x θ - x * nilpI' x θ)) / (nilpI x θ) ^ 2
private noncomputable def nilpPhi (x : ℝ) : ℝ :=
  2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (nilpQ x θ)

private lemma mem_Icc_of_mem_closedBall {a x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx : x ∈ Metric.closedBall a (min (a / 4) ((1 - a) / 4))) : 0 < x ∧ x ≤ 1 := by
  have hx_dist := Metric.mem_closedBall.mp hx
  rw [Real.dist_eq, abs_le] at hx_dist
  exact ⟨by linarith [hx_dist.1, min_le_left (a / 4) ((1 - a) / 4)],
    by linarith [hx_dist.2, min_le_right (a / 4) ((1 - a) / 4)]⟩

private lemma nilpPhi_hasDerivAt_and_bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ D : ℝ, HasDerivAt nilpPhi D a ∧
      Real.sqrt 2 * ((3 / (16 * Real.sqrt 384)) / a ^ 2) ≤ -D := by
  let r := min (a / 4) ((1 - a) / 4)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hsin_nn : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.sin θ := fun θ hθ ↦
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hI_pos : ∀ x ∈ Metric.closedBall a r, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < nilpI x θ :=
    fun x hx θ hθ ↦ by
      obtain ⟨hx0, hx1⟩ := mem_Icc_of_mem_closedBall ha ha1 hx
      exact lt_of_lt_of_le (by positivity) (nilpI_low hx0 hx1 hθ)
  have hQ_pos : ∀ x ∈ Metric.closedBall a r, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < nilpQ x θ :=
    fun x hx θ hθ ↦ by
      obtain ⟨hx0, _⟩ := mem_Icc_of_mem_closedBall ha ha1 hx
      exact div_pos (mul_pos hx0 (by linarith [hsin_nn θ hθ])) (hI_pos x hx θ hθ)
  have hI_deriv : ∀ x ∈ Metric.ball a r, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun z ↦ nilpI z θ) (nilpI' x θ) x := fun x hx θ _ ↦ by
    refine hasDerivAt_paramIntegral_real zero_le_one
      (half_pos (sub_pos.mpr (Metric.mem_ball.mp hx)))
      (fun z t ↦ potentialSystemForce (-1) (z * nilpW θ t))
      (fun z t ↦ (1 - Real.cos (z * nilpW θ t)) * nilpW θ t)
      (continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)).continuousOn
      (by unfold nilpW; fun_prop) fun z _ t _ ↦ by
        simp only [potentialSystemForce_apply]
        exact (((hasDerivAt_id z).mul_const (nilpW θ t)).add
          (((Real.hasDerivAt_sin (z * nilpW θ t)).comp z
            ((hasDerivAt_id z).mul_const (nilpW θ t))).const_mul (-1))).congr_deriv (by ring)
  let K2 : Set (ℝ × ℝ) := Metric.closedBall a r ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nilpI p.1 p.2) K2 := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : K2) (t : ℝ) ↦ potentialSystemForce (-1) (p.1.1 * nilpW p.1.2 t))
      (continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)) (0 : ℝ) 1
  have hI'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nilpI' p.1 p.2) K2 := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : K2) (t : ℝ) ↦ (1 - Real.cos (p.1.1 * nilpW p.1.2 t)) * nilpW p.1.2 t)
      (by unfold nilpW; fun_prop) (0 : ℝ) 1
  have hQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nilpQ p.1 p.2) K2 :=
    ((continuous_fst.mul
      (continuous_const.add (Real.continuous_sin.comp continuous_snd))).continuousOn).div
      hI_cont fun p hp ↦ (hI_pos p.1 hp.1 p.2 hp.2).ne'
  have hQ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nilpQ' p.1 p.2) K2 :=
    (((continuous_const.add (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
      (hI_cont.sub (continuous_fst.continuousOn.mul hI'_cont))).div
      (hI_cont.pow 2) fun p hp ↦ pow_ne_zero 2 (hI_pos p.1 hp.1 p.2 hp.2).ne')
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hK_sub : Metric.closedBall a (r / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 2) ⊆ K2 :=
    fun _ hp ↦ ⟨Metric.closedBall_subset_closedBall (half_le_self hr.le) hp.1, hp.2⟩
  have hΦ_deriv : HasDerivAt nilpPhi
      (2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))) a := by
    refine (hasDerivAt_paramIntegral_real hpi2 (half_pos hr)
      (fun z θ ↦ Real.sqrt (nilpQ z θ))
      (fun z θ ↦ nilpQ' z θ / (2 * Real.sqrt (nilpQ z θ)))
      (hQ_cont.sqrt.mono hK_sub)
      ((hQ'_cont.div (continuousOn_const.mul hQ_cont.sqrt) fun p hp ↦
        mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hQ_pos p.1 hp.1 p.2 hp.2)).ne').mono hK_sub)
      fun z hz θ hθ ↦ ?_).const_mul (2 * Real.sqrt 2)
    have hz_r : z ∈ Metric.ball a r := Metric.ball_subset_ball (half_le_self hr.le) hz
    have hQd : HasDerivAt (fun u ↦ nilpQ u θ) (nilpQ' z θ) z :=
      (((hasDerivAt_id z).mul_const (1 + Real.sin θ)).div (hI_deriv z hz_r θ hθ)
        (hI_pos z (Metric.ball_subset_closedBall hz_r) θ hθ).ne').congr_deriv
        (by dsimp only [nilpQ', id_eq]; field_simp)
    have hQpos' := hQ_pos z (Metric.ball_subset_closedBall hz_r) θ hθ
    simp_rw [Real.sqrt_eq_rpow]
    exact (hQd.rpow_const (Or.inl hQpos'.ne')).congr_deriv (by
      field_simp; rw [mul_assoc, ← Real.rpow_add hQpos',
        show (1 - 2 : ℝ) / 2 + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one])
  refine ⟨_, hΦ_deriv, ?_⟩
  have ha_mem : a ∈ Metric.closedBall a r := Metric.mem_closedBall_self hr.le
  have hnum_neg : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), nilpI a θ - a * nilpI' a θ ≤ 0 := fun θ hθ ↦ by
    dsimp only [nilpI, nilpI']
    have hc1 : Continuous fun t ↦ potentialSystemForce (-1) (a * nilpW θ t) :=
      continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)
    have hc2 : Continuous fun t ↦ a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) := by
      unfold nilpW; fun_prop
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on zero_le_one
        ((hc1.intervalIntegrable 0 1).sub (hc2.intervalIntegrable 0 1))
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) fun t ht ↦ by
          have hw := nilpW_mem_Icc hθ ht
          have hy : a * nilpW θ t ∈ Icc 0 1 := ⟨mul_nonneg ha.le hw.1, by nlinarith [hw.1, hw.2]⟩
          rw [potentialSystemForce_apply]
          linarith [(trig_bounds_Icc_zero_one (a * nilpW θ t) hy).2.2.1, pow_nonneg hy.1 3,
            show a * nilpW θ t + -1 * Real.sin (a * nilpW θ t) -
                a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) =
              -(Real.sin (a * nilpW θ t) - a * nilpW θ t * Real.cos (a * nilpW θ t)) by ring]
  have hint_nonpos : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ)) ≤ 0 := fun θ hθ ↦
    div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hsin_nn θ hθ]) (hnum_neg θ hθ))
      (sq_nonneg _)) (by positivity)
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcont_neg : ContinuousOn (fun θ ↦ -(nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))))
      (Icc 0 (Real.pi / 2)) :=
    ((hQ'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨ha_mem, hθ⟩).div
      (continuousOn_const.mul ((hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨ha_mem, hθ⟩).sqrt))
      fun θ hθ ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hQ_pos a ha_mem θ hθ)).ne').neg
  have h_sub_int : ∫ θ in (0 : ℝ)..(1 / 2), -(nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), -(nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont_neg.mono (Icc_subset_Icc le_rfl hhalf_le)).intervalIntegrable_of_Icc (by norm_num))
      ((hcont_neg.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc hhalf_le)]
    have hrest : 0 ≤ ∫ θ in (1 / 2 : ℝ)..(Real.pi / 2),
        -(nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))) :=
      intervalIntegral.integral_nonneg hhalf_le fun θ hθ ↦
        neg_nonneg.mpr (hint_nonpos θ ⟨by linarith [hθ.1], hθ.2⟩)
    linarith
  have h_low_piece : (1 / 2 : ℝ) * ((3 / (16 * Real.sqrt 384)) / a ^ 2) ≤
      ∫ θ in (0 : ℝ)..(1 / 2), -(nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))) := by
    have h1 := intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (μ := volume) (c := (3 / (16 * Real.sqrt 384)) / a ^ 2))
      ((hcont_neg.mono (Icc_subset_Icc le_rfl hhalf_le)).intervalIntegrable_of_Icc (by norm_num))
      fun θ hθ ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1; exact h1
    have hθ' : θ ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hθ.2.trans hhalf_le⟩
    have hI_up : nilpI a θ ≤ a ^ 3 / 6 := by
      have hc : Continuous fun t ↦ potentialSystemForce (-1) (a * nilpW θ t) :=
        continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)
      have h2 := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume) (c := a ^ 3 / 6)) fun t ht ↦ by
          have hw := nilpW_mem_Icc hθ' ht
          have hy : a * nilpW θ t ∈ Icc 0 1 := ⟨mul_nonneg ha.le hw.1, by nlinarith [hw.1, hw.2]⟩
          have hcub : (a * nilpW θ t) ^ 3 ≤ a ^ 3 :=
            pow_le_pow_left₀ hy.1 (mul_le_of_le_one_right ha.le hw.2) 3
          rw [potentialSystemForce_apply]
          linarith [(trig_bounds_Icc_zero_one (a * nilpW θ t) hy).2.1,
            show a * nilpW θ t + -1 * Real.sin (a * nilpW θ t) =
              a * nilpW θ t - Real.sin (a * nilpW θ t) by ring]
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h2
    have hQ_up : nilpQ a θ ≤ 384 / a ^ 2 := nilpQ_up ha ha1.le hθ'
    have hsqrtQ_up : Real.sqrt (nilpQ a θ) ≤ Real.sqrt 384 / a := by
      simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 384), Real.sqrt_sq ha.le] using
        Real.sqrt_le_sqrt hQ_up
    have hvir_int : a ^ 3 / 96 ≤ a * nilpI' a θ - nilpI a θ := by
      have hc1 : Continuous fun t ↦ a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) := by
        unfold nilpW; fun_prop
      have hc2 : Continuous fun t ↦ potentialSystemForce (-1) (a * nilpW θ t) :=
        continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)
      have h1 := intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_const (μ := volume) (c := a ^ 3 / 48))
        ((hc1.intervalIntegrable (1 / 2) 1).sub (hc2.intervalIntegrable (1 / 2) 1))
        fun t ht ↦ by
          have hw := nilpW_mem_Icc hθ' ⟨by linarith [ht.1], ht.2⟩
          have hy : a * nilpW θ t ∈ Icc 0 1 := ⟨mul_nonneg ha.le hw.1, by nlinarith [hw.1, hw.2]⟩
          have hw_ge : 1 / 2 ≤ nilpW θ t := by
            have := hsin_nn θ hθ'; dsimp only [nilpW]; nlinarith [ht.1, ht.2]
          have hcub : (a / 2) ^ 3 ≤ (a * nilpW θ t) ^ 3 :=
            pow_le_pow_left₀ (by linarith) (by nlinarith) 3
          rw [potentialSystemForce_apply]
          linarith [(trig_bounds_Icc_zero_one (a * nilpW θ t) hy).2.2.1,
            show a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) -
                (a * nilpW θ t + -1 * Real.sin (a * nilpW θ t)) =
              Real.sin (a * nilpW θ t) - (a * nilpW θ t) * Real.cos (a * nilpW θ t) by ring]
      have h2 : ∫ t in (1 / 2 : ℝ)..1, (a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) -
            potentialSystemForce (-1) (a * nilpW θ t)) ≤ a * nilpI' a θ - nilpI a θ := by
        dsimp only [nilpI', nilpI]
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((hc1.intervalIntegrable 0 (1 / 2)).sub (hc2.intervalIntegrable 0 (1 / 2)))
            ((hc1.intervalIntegrable (1 / 2) 1).sub (hc2.intervalIntegrable (1 / 2) 1))]
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), (a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) -
              potentialSystemForce (-1) (a * nilpW θ t)) :=
          intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ by
            have hw := nilpW_mem_Icc hθ' ⟨ht.1, by linarith [ht.2]⟩
            have hy : a * nilpW θ t ∈ Icc 0 1 := ⟨mul_nonneg ha.le hw.1, by nlinarith [hw.1, hw.2]⟩
            rw [potentialSystemForce_apply]
            linarith [(trig_bounds_Icc_zero_one _ hy).2.2.1, pow_nonneg hy.1 3,
              show a * ((1 - Real.cos (a * nilpW θ t)) * nilpW θ t) -
                  (a * nilpW θ t + -1 * Real.sin (a * nilpW θ t)) =
                Real.sin (a * nilpW θ t) - (a * nilpW θ t) * Real.cos (a * nilpW θ t) by ring]
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    have hI_pos' := hI_pos a ha_mem θ hθ'
    have hnum_ge : a ^ 3 / 96 ≤ (1 + Real.sin θ) * (a * nilpI' a θ - nilpI a θ) := by
      nlinarith [hvir_int, hsin_nn θ hθ']
    have hnegQ'_lo : (3 / 8) / a ^ 3 ≤ -nilpQ' a θ := by
      rw [show -nilpQ' a θ =
          ((1 + Real.sin θ) * (a * nilpI' a θ - nilpI a θ)) / (nilpI a θ) ^ 2 by
        dsimp only [nilpQ']; ring]
      calc (3 / 8) / a ^ 3 = (a ^ 3 / 96) / (a ^ 3 / 6) ^ 2 := by field_simp [ha.ne']; norm_num
        _ ≤ _ := div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge (sq_pos_of_pos hI_pos')
          (pow_le_pow_left₀ hI_pos'.le hI_up 2)
    have hsqrtQ_pos : 0 < Real.sqrt (nilpQ a θ) := Real.sqrt_pos.mpr (hQ_pos a ha_mem θ hθ')
    rw [show -(nilpQ' a θ / (2 * Real.sqrt (nilpQ a θ))) =
        (-nilpQ' a θ) / (2 * Real.sqrt (nilpQ a θ)) by ring]
    calc (3 / (16 * Real.sqrt 384)) / a ^ 2
          = ((3 / 8) / a ^ 3) / (2 * (Real.sqrt 384 / a)) := by
            field_simp [ha.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 384)).ne']; norm_num
      _ ≤ (-nilpQ' a θ) / (2 * Real.sqrt (nilpQ a θ)) :=
          div_le_div₀ (le_trans (by positivity) hnegQ'_lo) hnegQ'_lo (by positivity) (by linarith)
  have htot := mul_le_mul_of_nonneg_left (h_low_piece.trans h_sub_int)
    (by positivity : 0 ≤ 2 * Real.sqrt 2)
  rw [intervalIntegral.integral_neg, mul_neg] at htot
  linarith [show 2 * Real.sqrt 2 * ((1 / 2 : ℝ) * ((3 / (16 * Real.sqrt 384)) / a ^ 2)) =
    Real.sqrt 2 * ((3 / (16 * Real.sqrt 384)) / a ^ 2) by ring]

/-- Nilpotent-center period derivative blowup limit: for `λ = -1`
(nilpotent center of order 1), `T'(h) → -∞` as `h → 0⁺`. -/
theorem tendsto_deriv_evenCenterPeriod_potentialSystem_neg_one_zero :
    Tendsto (deriv (evenCenterPeriod (potentialSystemEnergy (-1)))) (𝓝[>] 0) atBot := by
  have hlam : IsGlobalPotentialParam (-1) :=
    isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hG1_pos : 0 < potentialSystemEnergy (-1) 1 := hc.energy_pos_of_ne one_ne_zero
  rw [tendsto_atBot]
  intro B
  let B' := max (-B) 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right (-B) 1)
  let c : ℝ := (Real.sqrt 2 * (3 / (16 * Real.sqrt 384))) * 6
  have hc_pos : 0 < c := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hG1_pos (by positivity : 0 < (c / B') ^ 4 / 48))]
    with h hh
  have hh_lt2 : h < (c / B') ^ 4 / 48 := lt_of_lt_of_le hh.2 (min_le_right _ _)
  set a := turningPoint (potentialSystemEnergy (-1)) h
  have ha : 0 < a := turningPoint_pos hc hh.1
  have hGa : potentialSystemEnergy (-1) a = h := energy_turningPoint hc hh.1
  have ha_lt_one : a < 1 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h1 : potentialSystemEnergy (-1) 1 = h := heq ▸ hGa
      linarith [lt_of_lt_of_le hh.2 (min_le_left _ _)]
    · have := hc.strictMonoOn_energy zero_le_one ha.le hgt
      linarith [lt_of_lt_of_le hh.2 (min_le_left _ _)]
  have ha_quartic_low : a ^ 4 / 48 ≤ h := by
    rw [← hGa]; exact (trig_bounds_Icc_zero_one a ⟨ha.le, ha_lt_one.le⟩).2.2.2.1
  have ha5_lt : a ^ 5 < c / B' := by
    have ha_lt_ratio : a < c / B' := by
      by_contra hge; push Not at hge
      have hpow : (c / B') ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (div_pos hc_pos hB'_pos).le hge 4
      linarith
    have h4 : a ^ 4 ≤ 1 := pow_le_one₀ ha.le ha_lt_one.le
    exact (by nlinarith [ha.le] : a ^ 5 ≤ a).trans_lt ha_lt_ratio
  have htp_deriv : HasDerivAt (turningPoint (potentialSystemEnergy (-1)))
      (potentialSystemForce (-1) a)⁻¹ h := by
    have hG := hc.hasDerivAt_energy a
    have hne := (hlam a ha).ne'
    rw [← turningPoint_eq_of_eq hc ha] at hG hne
    have h1 := HasDerivAt.of_local_left_inverse
      (tendsto_turningPoint_nhds hc (hc.energy_pos_of_ne ha.ne')) hG hne
      (Eventually.mono (Ioi_mem_nhds (hc.energy_pos_of_ne ha.ne'))
        fun y hy ↦ energy_turningPoint hc hy)
    rwa [turningPoint_eq_of_eq hc ha, hGa] at h1
  obtain ⟨D, hΦ_deriv, hD_bound⟩ := nilpPhi_hasDerivAt_and_bound ha ha_lt_one
  have hev_eq : evenCenterPeriod (potentialSystemEnergy (-1)) =ᶠ[𝓝 h]
      nilpPhi ∘ turningPoint (potentialSystemEnergy (-1)) := by
    filter_upwards [Ioi_mem_nhds hh.1] with y hy
    simp only [Function.comp_apply, nilpPhi, nilpQ, nilpI, nilpW]
    exact evenCenterPeriod_eq_angular_integral hlam hy
  rw [((hΦ_deriv.comp h htp_deriv).congr_of_eventuallyEq hev_eq).deriv]
  have hga_inv_lo : 6 / a ^ 3 ≤ (potentialSystemForce (-1) a)⁻¹ := by
    have hga_up : potentialSystemForce (-1) a ≤ a ^ 3 / 6 := by
      rw [potentialSystemForce_apply]
      linarith [(trig_bounds_Icc_zero_one a ⟨ha.le, ha_lt_one.le⟩).2.1,
        show a + -1 * Real.sin a = a - Real.sin a by ring]
    calc 6 / a ^ 3 = (a ^ 3 / 6)⁻¹ := by field_simp [ha.ne']
      _ ≤ (potentialSystemForce (-1) a)⁻¹ := inv_anti₀ (hlam a ha) hga_up
  have hprod_lo : c / a ^ 5 ≤ -(D * (potentialSystemForce (-1) a)⁻¹) := by
    rw [show -(D * (potentialSystemForce (-1) a)⁻¹) = (-D) * (potentialSystemForce (-1) a)⁻¹ by
      ring]
    calc c / a ^ 5 = (Real.sqrt 2 * ((3 / (16 * Real.sqrt 384)) / a ^ 2)) * (6 / a ^ 3) := by
          dsimp only [c]; ring
      _ ≤ (-D) * (potentialSystemForce (-1) a)⁻¹ :=
          mul_le_mul hD_bound hga_inv_lo (by positivity) (le_trans (by positivity) hD_bound)
  have hB_lt : B' < c / a ^ 5 := by
    have h1 := mul_lt_mul_of_pos_left ha5_lt hB'_pos
    rw [mul_div_cancel₀ _ hB'_pos.ne'] at h1
    exact (lt_div_iff₀ (pow_pos ha 5)).mpr h1
  linarith [le_max_left (-B) 1]

/-- Two-sided `h^(-1/4)` growth bounds for `evenCenterPeriod (potentialSystemEnergy (-1))` on
`(0, G_{-1}(1))`. -/
theorem evenCenterPeriod_potentialSystem_neg_one_bounds :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ h ∈ Ioo (0 : ℝ) (potentialSystemEnergy (-1) 1),
        c_lo * h ^ (-(1 / 4 : ℝ)) ≤ evenCenterPeriod (potentialSystemEnergy (-1)) h ∧
        evenCenterPeriod (potentialSystemEnergy (-1)) h ≤ c_hi * h ^ (-(1 / 4 : ℝ)) := by
  let c_lo : ℝ := 2 * Real.sqrt 2 * (24 : ℝ) ^ (1 / 4 : ℝ)
  let c_hi : ℝ := Real.pi * Real.sqrt 2 * Real.sqrt 384 / (24 : ℝ) ^ (1 / 4 : ℝ)
  refine ⟨c_lo, c_hi, by positivity, by positivity, fun h hh ↦ ?_⟩
  have hlam : IsGlobalPotentialParam (-1) :=
    isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hc := isGlobalEvenCenter_potentialSystem hlam
  set a := turningPoint (potentialSystemEnergy (-1)) h
  have hGa : potentialSystemEnergy (-1) a = h := energy_turningPoint hc hh.1
  obtain ⟨ha, ha_lt_one, ha_low⟩ := turningPoint_neg_one_bounds hh
  refine ⟨?_, ?_⟩
  · rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hh.1]
    have hint_pot := intervalIntegrable_inv_sqrt_sub_energy_nilp hc hh.1
    have hmono_int : a * (Real.sqrt h)⁻¹ ≤
        ∫ x in (0 : ℝ)..a, (Real.sqrt (h - potentialSystemEnergy (-1) x))⁻¹ := by
      have h1 : ∫ _ in (0 : ℝ)..a, (Real.sqrt h)⁻¹ ≤
          ∫ x in (0 : ℝ)..a, (Real.sqrt (h - potentialSystemEnergy (-1) x))⁻¹ := by
        rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hint_pot) measurableSet_Ioo ?_
        intro x hx
        have hsub_pos : 0 < h - potentialSystemEnergy (-1) x := by
          have := hc.strictMonoOn_energy hx.1.le ha.le hx.2; linarith [hGa]
        have hGx_nn : 0 ≤ potentialSystemEnergy (-1) x := (hc.energy_pos_of_ne hx.1.ne').le
        exact inv_anti₀ (Real.sqrt_pos.mpr hsub_pos) (Real.sqrt_le_sqrt (by linarith))
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have hsq_h : (Real.sqrt h)⁻¹ = h ^ (-(1 / 4 : ℝ)) * h ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hh.1, Real.sqrt_eq_rpow, ← Real.rpow_neg hh.1.le]; congr 1; norm_num
    have hcancel : h ^ (1 / 4 : ℝ) * h ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh.1, add_neg_cancel, Real.rpow_zero]
    have hlow_prod : c_lo * h ^ (-(1 / 4 : ℝ)) ≤ 2 * Real.sqrt 2 * (a * (Real.sqrt h)⁻¹) := by
      calc c_lo * h ^ (-(1 / 4 : ℝ))
            = 2 * Real.sqrt 2 * (((24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) *
                (h ^ (-(1 / 4 : ℝ)) * h ^ (-(1 / 4 : ℝ)))) := by
              dsimp only [c_lo]; linear_combination
                (2 * Real.sqrt 2 * (24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (-(1 / 4 : ℝ))) * hcancel.symm
        _ = 2 * Real.sqrt 2 * ((24 * h) ^ (1 / 4 : ℝ) * (Real.sqrt h)⁻¹) := by
              rw [Real.mul_rpow (by norm_num) hh.1.le, hsq_h]
        _ ≤ 2 * Real.sqrt 2 * (a * (Real.sqrt h)⁻¹) := by gcongr
    exact hlow_prod.trans (mul_le_mul_of_nonneg_left hmono_int (by positivity))
  · rw [evenCenterPeriod_eq_angular_integral hlam hh.1]
    have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hI_cont : Continuous (fun θ ↦ nilpI a θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ t ↦ potentialSystemForce (-1) (a * nilpW θ t))
        (continuous_potentialSystemForce_neg_one.comp (by unfold nilpW; fun_prop)) 0 1
    have hQ_cont : ContinuousOn (fun θ ↦ Real.sqrt (nilpQ a θ)) (Icc 0 (Real.pi / 2)) :=
      (((continuous_const.mul (continuous_const.add Real.continuous_sin)).continuousOn).div
        hI_cont.continuousOn fun θ hθ ↦
          (lt_of_lt_of_le (by positivity) (nilpI_low ha ha_lt_one.le hθ)).ne').sqrt
    have hint_up : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (nilpQ a θ) ≤
        (Real.pi / 2) * (Real.sqrt 384 / a) := by
      have hm := intervalIntegral.integral_mono_on hpi2 (hQ_cont.intervalIntegrable_of_Icc hpi2)
        (intervalIntegrable_const (μ := volume) (c := Real.sqrt 384 / a)) fun θ hθ ↦ by
          simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 384), Real.sqrt_sq ha.le] using
            Real.sqrt_le_sqrt (nilpQ_up ha ha_lt_one.le hθ)
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    have ha_inv : a⁻¹ ≤ ((24 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * h ^ (-(1 / 4 : ℝ)) := by
      have hpos : 0 < (24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hh.1 _)
      have hle : (24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) ≤ a := by
        rw [← Real.mul_rpow (by norm_num) hh.1.le]; exact ha_low
      calc a⁻¹ ≤ ((24 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ))⁻¹ := inv_anti₀ hpos hle
        _ = (h ^ (1 / 4 : ℝ))⁻¹ * ((24 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := mul_inv_rev _ _
        _ = ((24 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * h ^ (-(1 / 4 : ℝ)) := by
            rw [mul_comm, Real.rpow_neg hh.1.le]
    calc 2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (nilpQ a θ)
          ≤ 2 * Real.sqrt 2 * ((Real.pi / 2) * (Real.sqrt 384 / a)) :=
            mul_le_mul_of_nonneg_left hint_up (by positivity)
      _ = (Real.pi * Real.sqrt 2 * Real.sqrt 384) * a⁻¹ := by ring
      _ ≤ (Real.pi * Real.sqrt 2 * Real.sqrt 384) *
            (((24 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * h ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left ha_inv (by positivity)
      _ = c_hi * h ^ (-(1 / 4 : ℝ)) := by dsimp only [c_hi]; ring

/-- Big-O asymptotic bound `T(h) = O(h^(-1/4))` as `h → 0⁺` for `λ = -1`. -/
theorem isBigO_evenCenterPeriod_potentialSystem_neg_one_zero :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (evenCenterPeriod (potentialSystemEnergy (-1))) (fun h : ℝ ↦ h ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨c_lo, c_hi, hc_lo, _, hbounds⟩ := evenCenterPeriod_potentialSystem_neg_one_bounds
  have hlam : IsGlobalPotentialParam (-1) :=
    isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hG1_pos : 0 < potentialSystemEnergy (-1) 1 :=
    (isGlobalEvenCenter_potentialSystem hlam).energy_pos_of_ne one_ne_zero
  rw [Asymptotics.isBigO_iff]
  refine ⟨c_hi, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hG1_pos] with h hh
  obtain ⟨hlo, hhi⟩ := hbounds h hh
  have hrpow_nn : 0 ≤ h ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hh.1.le _
  have hT_nn : 0 ≤ evenCenterPeriod (potentialSystemEnergy (-1)) h :=
    le_trans (mul_nonneg hc_lo.le hrpow_nn) hlo
  rwa [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg hrpow_nn]

/-- Removable-singularity limit `h * T(h) → 0` as `h → 0⁺` for `λ = -1`. -/
theorem tendsto_mul_evenCenterPeriod_potentialSystem_neg_one_zero :
    Tendsto (fun h : ℝ ↦ h * evenCenterPeriod (potentialSystemEnergy (-1)) h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨c_lo, c_hi, hc_lo, _, hbounds⟩ := evenCenterPeriod_potentialSystem_neg_one_bounds
  have hlam : IsGlobalPotentialParam (-1) :=
    isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hG1_pos : 0 < potentialSystemEnergy (-1) 1 :=
    (isGlobalEvenCenter_potentialSystem hlam).energy_pos_of_ne one_ne_zero
  have h_upper_lim : Tendsto (fun h : ℝ ↦ c_hi * h ^ (3 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ c_hi * h ^ (3 / 4 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num)).continuousAt.const_mul c_hi
    have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) hcont.tendsto
    simpa [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hG1_pos] with h hh
    obtain ⟨hlo, _⟩ := hbounds h hh
    have hT_nn : 0 ≤ evenCenterPeriod (potentialSystemEnergy (-1)) h :=
      le_trans (mul_nonneg hc_lo.le (Real.rpow_nonneg hh.1.le _)) hlo
    exact mul_nonneg hh.1.le hT_nn
  · filter_upwards [Ioo_mem_nhdsGT hG1_pos] with h hh
    obtain ⟨_, hhi⟩ := hbounds h hh
    calc h * evenCenterPeriod (potentialSystemEnergy (-1)) h
          ≤ h * (c_hi * h ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hhi hh.1.le
        _ = c_hi * (h ^ (1 : ℝ) * h ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = c_hi * h ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hh.1]; congr 2; norm_num

end Papers.arxiv_2210_10245
