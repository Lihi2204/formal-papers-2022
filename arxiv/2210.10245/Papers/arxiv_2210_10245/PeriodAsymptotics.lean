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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2210_10245.AngularAnalyticity

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Center Asymptotics of the Period Function (`λ > -1`)

Formalization of the simple-center (`λ > -1`, covering `λ ∈ (-1, λ_m)` in `\label{PHDPH}`)
small-oscillation analytic extension and asymptotic expansion (both explicit in `λ` and in terms
of `g'(0), g''(0), g'''(0)`) from `\label{PHDPH}` of Jihua Wang, *"A potential system with
infinitely many critical periods"* for $x' = -y$, $y' = x + \lambda \sin x$. (The nilpotent center
case `λ = -1` lives in `Papers.arxiv_2210_10245.NilpotentAsymptotics`.)

## Main declarations

* **Simple center (`λ > -1`) asymptotics**:
  `Papers.arxiv_2210_10245.tendsto_evenCenterPeriod_potentialSystem_zero`,
  `Papers.arxiv_2210_10245.exists_analyticAt_evenCenterPeriod_zero`,
  `Papers.arxiv_2210_10245.tendsto_deriv_evenCenterPeriod_potentialSystem_zero`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_potentialSystem_asymptotics_deriv_formula`,
  `Papers.arxiv_2210_10245.tendsto_evenCenterPeriod_potentialSystem_ten_zero`,
  `Papers.arxiv_2210_10245.exists_analyticAt_evenCenterPeriod_ten_zero`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{PHDPH}` (lines 164–175, including `\eqref` at lines 171–174):
    `tendsto_evenCenterPeriod_potentialSystem_zero`,
    `exists_analyticAt_evenCenterPeriod_zero`,
    `tendsto_deriv_evenCenterPeriod_potentialSystem_zero`,
    `evenCenterPeriod_potentialSystem_asymptotics_deriv_formula`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Small-oscillation asymptotics (`\label{PHDPH}`, simple center `λ > -1`) -/

/-- Small-oscillation limit of the period function: for `λ > -1`,
`T(0⁺) = 2 * π / √(1 + λ)`. -/
theorem tendsto_evenCenterPeriod_potentialSystem_zero {lam : ℝ} (hlam1 : -1 < lam) :
    Tendsto (evenCenterPeriod (potentialSystemEnergy lam)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt (1 + lam))) := by
  have hw := isHamiltonianWell_potentialSystemEnergy_of_le_pi hlam1 zero_lt_one
    (by linarith [Real.two_le_pi])
  have hlim := ODE.tendsto_hamiltonianPeriod_zero hw
  simp only [Real.cos_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hw.E_max_pos)] with h hh
  exact (evenCenterPeriod_potentialSystem_local_eq_chiconePeriod hlam1 hh.1 hh.2).symm

private noncomputable def cosQuotCoeff (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k / (((2 * k + 2).factorial : ℕ) : ℂ)

private noncomputable def cosQuotSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ cosQuotCoeff

private noncomputable def cosQuot (w : ℂ) : ℂ :=
  cosQuotSeries.sum w

private noncomputable def energyQuotC (lam : ℝ) (w : ℂ) : ℂ :=
  1 / 2 + (lam : ℂ) * cosQuot w

private lemma cosQuotSeries_radius_eq_top : cosQuotSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ cosQuotCoeff
    (Eventually.of_forall fun k ↦ div_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
  have hnorm : ∀ m : ℕ, ‖cosQuotCoeff m‖ = ((2 * m + 2).factorial : ℝ)⁻¹ := fun m ↦ by
    rw [cosQuotCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      one_div]
  have hratio : (fun k : ℕ ↦ ‖cosQuotCoeff (k + 1)‖ / ‖cosQuotCoeff k‖) =
      fun k : ℕ ↦ ((2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3))⁻¹ := by
    funext k
    rw [hnorm (k + 1), hnorm k, div_eq_mul_inv, inv_inv,
      show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, Nat.factorial_succ,
      show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.factorial_succ]
    push_cast
    have hfac : ((2 * k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
    ring
  rw [hratio]
  have hge : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp hge

private lemma analyticAt_energyQuotC (lam : ℝ) (w : ℂ) : AnalyticAt ℂ (energyQuotC lam) w := by
  have hpos : 0 < cosQuotSeries.radius := by rw [cosQuotSeries_radius_eq_top]; simp
  have hball := cosQuotSeries.hasFPowerSeriesOnBall hpos
  have hw : w ∈ Metric.eball (0 : ℂ) cosQuotSeries.radius := by
    rw [cosQuotSeries_radius_eq_top]; simp
  exact analyticAt_const.add (analyticAt_const.mul (hball.analyticAt_of_mem hw))

private lemma sq_mul_energyQuotC_sq (lam : ℝ) (z : ℂ) :
    z ^ 2 * energyQuotC lam (z ^ 2) = potentialSystemEnergyC lam z := by
  have hcos := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_cos z)
  simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one] at hcos
  have h1mc := hcos.neg
  have hmem : z ^ 2 ∈ Metric.eball (0 : ℂ) cosQuotSeries.radius := by
    rw [cosQuotSeries_radius_eq_top]; simp
  have hcq := (cosQuotSeries.hasSum hmem).mul_left (z ^ 2)
  have hdiff : z ^ 2 * cosQuot (z ^ 2) = 1 - Complex.cos z := by
    have hcongr : HasSum (fun n : ℕ ↦
        -((-1 : ℂ) ^ (n + 1) * z ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℂ)))
        (z ^ 2 * cosQuot (z ^ 2)) := by
      refine hcq.congr_fun fun n ↦ ?_
      rw [cosQuotSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul,
        cosQuotCoeff, show 2 * (n + 1) = 2 * n + 2 by omega, pow_succ,
        show z ^ (2 * n + 2) = z ^ 2 * z ^ (2 * n) by rw [pow_add]; ring]
      ring
    rw [hcongr.unique h1mc]
    ring
  rw [energyQuotC, mul_add, mul_left_comm, hdiff, potentialSystemEnergyC_apply]
  ring

private lemma energyQuotC_zero (lam : ℝ) :
    energyQuotC lam 0 = (((1 + lam) / 2 : ℝ) : ℂ) := by
  have hmem : (0 : ℂ) ∈ Metric.eball (0 : ℂ) cosQuotSeries.radius := by
    rw [cosQuotSeries_radius_eq_top]; simp
  have h0 := (cosQuotSeries.hasSum hmem).tsum_eq
  have hts : cosQuot 0 = 1 / 2 := by
    rw [cosQuot, ← h0, tsum_eq_single 0]
    · simp [cosQuotSeries, cosQuotCoeff]
    · intro k hk
      simp [cosQuotSeries, hk]
  rw [energyQuotC, hts]
  push_cast; ring

private lemma energyQuotC_im_ofReal (lam : ℝ) (x : ℝ) :
    (energyQuotC lam (x : ℂ)).im = 0 := by
  have hmem : (x : ℂ) ∈ Metric.eball (0 : ℂ) cosQuotSeries.radius := by
    rw [cosQuotSeries_radius_eq_top]; simp
  have hs := Complex.imCLM.hasSum (cosQuotSeries.hasSum hmem)
  have him0 : (cosQuot (x : ℂ)).im = 0 := by
    rw [Complex.imCLM_apply] at hs
    have hs0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (cosQuot (x : ℂ)).im := by
      refine hs.congr_fun fun k ↦ ?_
      rw [Complex.imCLM_apply, cosQuotSeries, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul, cosQuotCoeff]
      norm_cast
    exact hs0.unique hasSum_zero
  simp [energyQuotC, him0]

private lemma iteratedDeriv_four_potentialSystemEnergyC (lam : ℝ) :
    iteratedDeriv 4 (potentialSystemEnergyC lam) 0 = -(lam : ℂ) := by
  have hd1 : deriv (potentialSystemEnergyC lam) = potentialSystemForceC lam :=
    funext fun z ↦ (hasDerivAt_potentialSystemEnergyC lam z).deriv
  have hd2 : deriv (potentialSystemForceC lam) = fun z ↦ 1 + (lam : ℂ) * Complex.cos z :=
    funext fun z ↦ (hasDerivAt_potentialSystemForceC lam z).deriv
  have hd3 : deriv (fun z ↦ 1 + (lam : ℂ) * Complex.cos z) =
      fun z ↦ -(lam : ℂ) * Complex.sin z :=
    funext fun z ↦
      ((((Complex.hasDerivAt_cos z).const_mul (lam : ℂ)).const_add (1 : ℂ)).congr_deriv
        (by ring)).deriv
  have hd4 : deriv (fun z ↦ -(lam : ℂ) * Complex.sin z) =
      fun z ↦ -(lam : ℂ) * Complex.cos z :=
    funext fun z ↦
      (((Complex.hasDerivAt_sin z).const_mul (-(lam : ℂ))).congr_deriv (by ring)).deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hd1,
    show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hd2,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hd3,
    iteratedDeriv_one, hd4]
  simp

private lemma exists_even_powerSeries {F : ℂ → ℂ} (hF_an : AnalyticAt ℂ F 0)
    (hF_even : ∀ᶠ z in 𝓝 0, F (-z) = F z) :
    ∃ (ψ : ℂ → ℂ) (ρ₀ : ℝ), 0 < ρ₀ ∧
      AnalyticOnNhd ℂ ψ (Metric.ball 0 ρ₀) ∧
      (∀ ζ : ℂ, ‖ζ‖ ^ 2 < ρ₀ → ψ (ζ ^ 2) = F ζ) ∧
      ψ 0 = F 0 ∧ deriv ψ 0 = iteratedDeriv 2 F 0 / 2 := by
  let cF : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 / (n.factorial : ℂ)
  let pF : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ cF
  obtain ⟨rF, hrF_ball⟩ := hF_an.hasFPowerSeriesAt
  have hodd : ∀ k : ℕ, cF (2 * k + 1) = 0 := fun k ↦ by
    have hderiv_eq := Filter.EventuallyEq.iteratedDeriv_eq (2 * k + 1) hF_even
    rw [iteratedDeriv_comp_neg, neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      pow_one, neg_one_smul] at hderiv_eq
    have h0 : iteratedDeriv (2 * k + 1) F 0 = 0 := by
      have : (2 : ℂ) * iteratedDeriv (2 * k + 1) F 0 = 0 := by linear_combination -hderiv_eq
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    simp [cF, h0]
  let cψ : ℕ → ℂ := fun k ↦ cF (2 * k)
  let pψ : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ cψ
  let ψ : ℂ → ℂ := pψ.sum
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrF_ball.r_pos
  have hr₀_posR : (0 : ℝ) < r₀ := ENNReal.coe_pos.mp hr₀_pos
  obtain ⟨C, _, hC⟩ := pF.norm_mul_pow_le_of_lt_radius (hr₀_lt.trans_le hrF_ball.r_le)
  have hpψ_rad : ((r₀ ^ 2 : NNReal) : ENNReal) ≤ pψ.radius := by
    refine pψ.le_radius_of_bound C fun k ↦ ?_
    have hk := hC (2 * k)
    rw [FormalMultilinearSeries.ofScalars_norm] at hk ⊢
    simpa [cψ, pow_mul] using hk
  have hpψ_pos : 0 < pψ.radius :=
    (ENNReal.coe_pos.mpr (pow_pos (ENNReal.coe_pos.mp hr₀_pos) 2)).trans_le hpψ_rad
  have hψ_ball : HasFPowerSeriesOnBall ψ pψ 0 pψ.radius := pψ.hasFPowerSeriesOnBall hpψ_pos
  let ρ₀ : ℝ := (r₀ : ℝ) ^ 2
  have hρ₀ : 0 < ρ₀ := pow_pos hr₀_posR 2
  have hsub : Metric.ball (0 : ℂ) ρ₀ ⊆ Metric.eball (0 : ℂ) pψ.radius := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
    have hnn : ‖w‖₊ < r₀ ^ 2 := by exact_mod_cast hw
    exact (ENNReal.coe_lt_coe.mpr hnn).trans_le hpψ_rad
  refine ⟨ψ, ρ₀, hρ₀, hψ_ball.analyticOnNhd.mono hsub, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hζ_norm : ‖ζ‖ < r₀ := by
      by_contra hge; push Not at hge
      have hsq : (r₀ : ℝ) ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ hr₀_posR.le hge 2
      linarith
    have hζ_eb : ζ ∈ Metric.eball (0 : ℂ) rF := by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
      have hnn : ‖ζ‖₊ < r₀ := by exact_mod_cast hζ_norm
      exact (ENNReal.coe_lt_coe.mpr hnn).trans hr₀_lt
    have hζ2_eb : ζ ^ 2 ∈ Metric.eball (0 : ℂ) pψ.radius :=
      hsub (by rw [Metric.mem_ball, dist_zero_right, norm_pow]; exact hζ)
    have hsumF := hrF_ball.hasSum hζ_eb
    have hsumψ := hψ_ball.hasSum hζ2_eb
    simp only [zero_add] at hsumF hsumψ
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
    have hzero_odd : ∀ n ∉ range (fun k : ℕ ↦ 2 * k), (pF n fun _ ↦ ζ) = 0 := fun n hn ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact False.elim (hn ⟨k, by ring⟩)
      · dsimp only [pF]
        rw [FormalMultilinearSeries.ofScalars_apply_eq, hodd, zero_smul]
    have hcomp := (hinj.hasSum_iff hzero_odd).mpr hsumF
    have heq_fun : ((fun n ↦ pF n fun _ ↦ ζ) ∘ fun k ↦ 2 * k) =
        fun k ↦ pψ k fun _ ↦ ζ ^ 2 := by
      funext k
      simp [pF, pψ, cψ, pow_mul]
    rw [heq_fun] at hcomp
    exact hsumψ.unique hcomp
  · have h0 := hψ_ball.coeff_zero (fun _ ↦ 1)
    rw [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul, mul_one] at h0
    simp [← h0, cψ, cF]
  · have h_eq := hψ_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries
      hψ_ball.analyticAt.hasFPowerSeriesAt
    have h1 := congrArg (fun q ↦ FormalMultilinearSeries.coeff q 1) h_eq
    simp only [pψ, FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_one, Nat.factorial_one,
      Nat.cast_one, div_one] at h1
    simp only [cψ, cF, Nat.factorial_two, Nat.cast_ofNat, mul_one] at h1
    exact h1.symm

private lemma analyticAt_energyQuotC_sq {lam : ℝ} (hlam1 : -1 < lam) :
    AnalyticAt ℂ (fun z : ℂ ↦ (energyQuotC lam (z ^ 2)) ^ ((1 / 2 : ℝ) : ℂ)) 0 := by
  have hhalf_pos : 0 < (1 + lam) / 2 := by linarith
  have h_slit : energyQuotC lam ((0 : ℂ) ^ 2) ∈ Complex.slitPlane := by
    rw [zero_pow two_ne_zero, energyQuotC_zero]
    exact Complex.ofReal_mem_slitPlane.mpr hhalf_pos
  have hsq : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) 0 := analyticAt_id.pow 2
  have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ energyQuotC lam (z ^ 2)) 0 :=
    (analyticAt_energyQuotC lam 0).comp_of_eq hsq (by norm_num)
  exact hcomp.cpow analyticAt_const h_slit

private noncomputable def energySqrtC (lam : ℝ) (z : ℂ) : ℂ :=
  z * (energyQuotC lam (z ^ 2)) ^ ((1 / 2 : ℝ) : ℂ)

private lemma analyticAt_energySqrtC {lam : ℝ} (hlam1 : -1 < lam) :
    AnalyticAt ℂ (energySqrtC lam) 0 :=
  analyticAt_id.mul (analyticAt_energyQuotC_sq hlam1)

private lemma energySqrtC_odd (lam : ℝ) (z : ℂ) :
    energySqrtC lam (-z) = -energySqrtC lam z := by
  simp only [energySqrtC, neg_sq]
  ring

private lemma energySqrtC_sq (lam : ℝ) (z : ℂ) :
    (energySqrtC lam z) ^ 2 = potentialSystemEnergyC lam z := by
  have hs_sq : ((energyQuotC lam (z ^ 2)) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 =
      energyQuotC lam (z ^ 2) := by
    by_cases hz : energyQuotC lam (z ^ 2) = 0
    · simp [hz]
    · rw [sq, ← Complex.cpow_add _ _ hz]
      norm_num
  rw [energySqrtC, mul_pow, hs_sq, sq_mul_energyQuotC_sq]

private lemma energySqrtC_zero (lam : ℝ) : energySqrtC lam 0 = 0 := by
  simp [energySqrtC]

private lemma deriv_energySqrtC_zero {lam : ℝ} (hlam1 : -1 < lam) :
    deriv (energySqrtC lam) 0 = (Real.sqrt ((1 + lam) / 2) : ℂ) := by
  have hhalf_pos : 0 < (1 + lam) / 2 := by linarith
  have h1 : HasDerivAt (energySqrtC lam)
      (1 * (energyQuotC lam ((0 : ℂ) ^ 2)) ^ ((1 / 2 : ℝ) : ℂ) +
        0 * deriv (fun z : ℂ ↦ (energyQuotC lam (z ^ 2)) ^ ((1 / 2 : ℝ) : ℂ)) 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul (analyticAt_energyQuotC_sq hlam1).differentiableAt.hasDerivAt
  have hs0 : (energyQuotC lam ((0 : ℂ) ^ 2)) ^ ((1 / 2 : ℝ) : ℂ) =
      (Real.sqrt ((1 + lam) / 2) : ℂ) := by
    rw [zero_pow two_ne_zero, energyQuotC_zero, ← Complex.ofReal_cpow hhalf_pos.le,
      ← Real.sqrt_eq_rpow]
  have h1d := h1.deriv
  rw [hs0, zero_mul, add_zero, one_mul] at h1d
  exact h1d

private lemma deriv_energySqrtC_zero_ne {lam : ℝ} (hlam1 : -1 < lam) :
    deriv (energySqrtC lam) 0 ≠ 0 := by
  rw [deriv_energySqrtC_zero hlam1]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'

private lemma iteratedDeriv_two_energySqrtC_zero (lam : ℝ) :
    iteratedDeriv 2 (energySqrtC lam) 0 = 0 := by
  have hneg_eq : (fun z : ℂ ↦ energySqrtC lam (-z)) = fun z : ℂ ↦ -energySqrtC lam z :=
    funext (energySqrtC_odd lam)
  have h1 := iteratedDeriv_comp_neg 2 (energySqrtC lam) 0
  rw [hneg_eq, iteratedDeriv_fun_neg, neg_zero, neg_one_sq, one_smul] at h1
  have h2 : (2 : ℂ) * iteratedDeriv 2 (energySqrtC lam) 0 = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma iteratedDeriv_three_energySqrtC_zero {lam : ℝ} (hlam1 : -1 < lam) :
    iteratedDeriv 3 (energySqrtC lam) 0 = -(lam : ℂ) / (8 * (Real.sqrt ((1 + lam) / 2) : ℂ)) := by
  have hmul_eq : energySqrtC lam * energySqrtC lam = potentialSystemEnergyC lam := by
    funext z; simp [Pi.mul_apply, ← sq, energySqrtC_sq]
  have h4 := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 4 f 0) hmul_eq
  have huC_an := analyticAt_energySqrtC hlam1
  rw [iteratedDeriv_four_potentialSystemEnergyC,
    iteratedDeriv_mul huC_an.contDiffAt huC_an.contDiffAt] at h4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h4
  rw [show 4 - 1 = 3 by rfl, show 4 - 3 = 1 by rfl, show 4 - 4 = 0 by rfl,
    show 4 - 2 = 2 by rfl, show 4 - 0 = 4 by rfl] at h4
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide,
    Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one, energySqrtC_zero,
    deriv_energySqrtC_zero hlam1, iteratedDeriv_two_energySqrtC_zero, zero_mul, mul_zero,
    add_zero, zero_add] at h4
  have ha₁_ne : (Real.sqrt ((1 + lam) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [eq_div_iff (mul_ne_zero (by norm_num) ha₁_ne)]
  linear_combination h4

private noncomputable def energySqrtInvC {lam : ℝ} (hlam1 : -1 < lam) : ℂ → ℂ :=
  (analyticAt_energySqrtC hlam1).hasStrictDerivAt.localInverse
    (energySqrtC lam) (deriv (energySqrtC lam) 0) 0 (deriv_energySqrtC_zero_ne hlam1)

private lemma analyticAt_energySqrtInvC {lam : ℝ} (hlam1 : -1 < lam) :
    AnalyticAt ℂ (energySqrtInvC hlam1) 0 := by
  have h := (analyticAt_energySqrtC hlam1).analyticAt_localInverse (deriv_energySqrtC_zero_ne hlam1)
  rwa [energySqrtC_zero] at h

private lemma energySqrtInvC_eventually_left {lam : ℝ} (hlam1 : -1 < lam) :
    ∀ᶠ z in 𝓝 (0 : ℂ), energySqrtInvC hlam1 (energySqrtC lam z) = z :=
  (analyticAt_energySqrtC hlam1).hasStrictDerivAt.eventually_left_inverse
    (deriv_energySqrtC_zero_ne hlam1)

private lemma energySqrtInvC_eventually_right {lam : ℝ} (hlam1 : -1 < lam) :
    ∀ᶠ w in 𝓝 (0 : ℂ), energySqrtC lam (energySqrtInvC hlam1 w) = w := by
  have h := (analyticAt_energySqrtC hlam1).hasStrictDerivAt.eventually_right_inverse
    (deriv_energySqrtC_zero_ne hlam1)
  rwa [energySqrtC_zero] at h

private lemma energySqrtInvC_zero {lam : ℝ} (hlam1 : -1 < lam) :
    energySqrtInvC hlam1 0 = 0 := by
  have h := (energySqrtInvC_eventually_left hlam1).self_of_nhds
  rwa [energySqrtC_zero] at h

private lemma energySqrtInvC_eventually_odd {lam : ℝ} (hlam1 : -1 < lam) :
    ∀ᶠ w in 𝓝 (0 : ℂ), energySqrtInvC hlam1 (-w) = -energySqrtInvC hlam1 w := by
  have hcont_neg : Tendsto (fun w : ℂ ↦ -energySqrtInvC hlam1 w) (𝓝 0) (𝓝 0) := by
    have h0 := (analyticAt_energySqrtInvC hlam1).continuousAt.tendsto.neg
    rwa [energySqrtInvC_zero hlam1, neg_zero] at h0
  filter_upwards [energySqrtInvC_eventually_right hlam1,
    hcont_neg.eventually (energySqrtInvC_eventually_left hlam1)] with w hw1 hw2
  calc energySqrtInvC hlam1 (-w)
      = energySqrtInvC hlam1 (-(energySqrtC lam (energySqrtInvC hlam1 w))) := by rw [hw1]
    _ = energySqrtInvC hlam1 (energySqrtC lam (-energySqrtInvC hlam1 w)) := by rw [energySqrtC_odd]
    _ = -energySqrtInvC hlam1 w := hw2

private lemma deriv_energySqrtInvC_zero {lam : ℝ} (hlam1 : -1 < lam) :
    deriv (energySqrtInvC hlam1) 0 = (Real.sqrt ((1 + lam) / 2) : ℂ)⁻¹ := by
  have h1 := (analyticAt_energySqrtC hlam1).hasStrictDerivAt.to_localInverse
    (deriv_energySqrtC_zero_ne hlam1)
  have h1d : deriv (energySqrtInvC hlam1) (energySqrtC lam 0) = (deriv (energySqrtC lam) 0)⁻¹ :=
    h1.hasDerivAt.deriv
  rwa [energySqrtC_zero, deriv_energySqrtC_zero hlam1] at h1d

private lemma deriv_energySqrtInvC_eventually_even {lam : ℝ} (hlam1 : -1 < lam) :
    ∀ᶠ w in 𝓝 (0 : ℂ), deriv (energySqrtInvC hlam1) (-w) = deriv (energySqrtInvC hlam1) w := by
  have hφ_an := analyticAt_energySqrtInvC hlam1
  have hneg_t : Tendsto Neg.neg (𝓝 (0 : ℂ)) (𝓝 0) := by simpa using tendsto_neg (0 : ℂ)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    ((energySqrtInvC_eventually_odd hlam1).and (hφ_an.eventually_analyticAt.and
      (hneg_t.eventually hφ_an.eventually_analyticAt)))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have h_eq : (fun z : ℂ ↦ energySqrtInvC hlam1 (-z)) =ᶠ[𝓝 w]
      (fun z : ℂ ↦ -energySqrtInvC hlam1 z) := by
    filter_upwards [Metric.ball_mem_nhds w (sub_pos.mpr hw)] with z hz
    have hz0 : dist z 0 < δ :=
      (dist_triangle z w 0).trans_lt (by linarith [Metric.mem_ball.mp hz])
    exact (hδ_prop hz0).1
  have hdL : HasDerivAt (fun z : ℂ ↦ energySqrtInvC hlam1 (-z))
      (-deriv (energySqrtInvC hlam1) (-w)) w :=
    (((hδ_prop hw).2.2.differentiableAt.hasDerivAt).comp w (hasDerivAt_neg w)).congr_deriv
      (by ring)
  have hdR : HasDerivAt (fun z : ℂ ↦ -energySqrtInvC hlam1 z)
      (-deriv (energySqrtInvC hlam1) w) w :=
    (hδ_prop hw).2.1.differentiableAt.hasDerivAt.neg
  have hdeq := h_eq.deriv_eq
  rw [hdL.deriv, hdR.deriv] at hdeq
  exact neg_inj.mp hdeq

private lemma iteratedDeriv_two_deriv_energySqrtInvC_zero {lam : ℝ} (hlam1 : -1 < lam) :
    iteratedDeriv 2 (deriv (energySqrtInvC hlam1)) 0 =
      (lam : ℂ) / (8 * (Real.sqrt ((1 + lam) / 2) : ℂ) ^ 5) := by
  have hid3 : iteratedDeriv 3 (id : ℂ → ℂ) 0 = 0 := by
    have hid1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext fun _ ↦ by simp
    have hid2 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = (0 : ℂ → ℂ) := funext fun _ ↦ deriv_const _ _
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hid1,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hid2, iteratedDeriv_const_zero]
  have hcomp_eq : (energySqrtInvC hlam1 ∘ energySqrtC lam) =ᶠ[𝓝 (0 : ℂ)] id :=
    energySqrtInvC_eventually_left hlam1
  have h3 := hcomp_eq.iteratedDeriv_eq 3
  have hφ_an : AnalyticAt ℂ (energySqrtInvC hlam1) (energySqrtC lam 0) := by
    rw [energySqrtC_zero]; exact analyticAt_energySqrtInvC hlam1
  rw [hid3, iteratedDeriv_comp_three hφ_an.contDiffAt
    (analyticAt_energySqrtC hlam1).contDiffAt] at h3
  rw [energySqrtC_zero, deriv_energySqrtC_zero hlam1, iteratedDeriv_two_energySqrtC_zero,
    iteratedDeriv_three_energySqrtC_zero hlam1] at h3
  have h3' : iteratedDeriv 2 (deriv (energySqrtInvC hlam1)) 0 *
      (Real.sqrt ((1 + lam) / 2) : ℂ) ^ 3 +
      (Real.sqrt ((1 + lam) / 2) : ℂ)⁻¹ *
        (-(lam : ℂ) / (8 * (Real.sqrt ((1 + lam) / 2) : ℂ))) = 0 := by
    have hs3 : iteratedDeriv 3 (energySqrtInvC hlam1) 0 =
        iteratedDeriv 2 (deriv (energySqrtInvC hlam1)) 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ']
    rw [hs3, deriv_energySqrtInvC_zero hlam1] at h3
    linear_combination h3
  have ha₁_ne : (Real.sqrt ((1 + lam) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 ha₁_ne))]
  have hpow : (Real.sqrt ((1 + lam) / 2) : ℂ) ^ 5 =
      (Real.sqrt ((1 + lam) / 2) : ℂ) * (Real.sqrt ((1 + lam) / 2) : ℂ) *
        (Real.sqrt ((1 + lam) / 2) : ℂ) ^ 3 := by ring
  calc iteratedDeriv 2 (deriv (energySqrtInvC hlam1)) 0 *
          (8 * (Real.sqrt ((1 + lam) / 2) : ℂ) ^ 5)
        = 8 * (Real.sqrt ((1 + lam) / 2) : ℂ) * (Real.sqrt ((1 + lam) / 2) : ℂ) *
            (iteratedDeriv 2 (deriv (energySqrtInvC hlam1)) 0 *
              (Real.sqrt ((1 + lam) / 2) : ℂ) ^ 3) := by rw [hpow]; ring
    _ = 8 * (Real.sqrt ((1 + lam) / 2) : ℂ) * (Real.sqrt ((1 + lam) / 2) : ℂ) *
          -((Real.sqrt ((1 + lam) / 2) : ℂ)⁻¹ *
            (-(lam : ℂ) / (8 * (Real.sqrt ((1 + lam) / 2) : ℂ)))) := by
          linear_combination
            (8 * (Real.sqrt ((1 + lam) / 2) : ℂ) * (Real.sqrt ((1 + lam) / 2) : ℂ)) * h3'
    _ = (lam : ℂ) := by field_simp [ha₁_ne]

private lemma exists_real_energySqrtInv_on {lam : ℝ} (hlam1 : -1 < lam) :
    ∃ r₁ r_y : ℝ, 0 < r₁ ∧ 0 < r_y ∧ r_y < r₁ ∧
      AnalyticOnNhd ℂ (deriv (energySqrtInvC hlam1)) (Metric.ball 0 r₁) ∧
      (∀ y ∈ Icc (-r_y) r_y,
        potentialSystemEnergy lam ((energySqrtInvC hlam1 (y : ℂ)).re) = y ^ 2) ∧
      (∀ y ∈ Icc 0 r_y, 0 ≤ (energySqrtInvC hlam1 (y : ℂ)).re) ∧
      (∀ y ∈ Ioo (-r_y) r_y,
        HasDerivAt (fun t : ℝ ↦ (energySqrtInvC hlam1 (t : ℂ)).re)
          (deriv (energySqrtInvC hlam1) (y : ℂ)).re y) := by
  have hhalf_pos : 0 < (1 + lam) / 2 := by linarith
  let q : ℝ → ℝ := fun x ↦ (energyQuotC lam ((x ^ 2 : ℝ) : ℂ)).re
  have hq_cont : Continuous q :=
    Complex.continuous_re.comp ((continuous_iff_continuousAt.mpr fun z : ℂ ↦
      (analyticAt_energyQuotC lam z).continuousAt).comp
      (Complex.continuous_ofReal.comp (continuous_id.pow 2)))
  have hq0 : q 0 = (1 + lam) / 2 := by simp [q, energyQuotC_zero]
  have hq_ev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < q x := by
    have hc : ContinuousAt q 0 := hq_cont.continuousAt
    have ht := hc.tendsto
    rw [hq0] at ht
    exact ht.eventually (Ioi_mem_nhds hhalf_pos)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff.mp
    ((energySqrtInvC_eventually_left hlam1).and
      (analyticAt_energySqrtInvC hlam1).eventually_analyticAt)
  let uR : ℝ → ℝ := fun x ↦ x * Real.sqrt (q x)
  have huR_cont : Continuous uR := continuous_id.mul hq_cont.sqrt
  have huR0 : uR 0 = 0 := by simp [uR]
  have huR_ev : ∀ᶠ x in 𝓝 (0 : ℝ),
      0 < q x ∧ dist (x : ℂ) 0 < r₁ ∧ dist (uR x : ℂ) 0 < r₁ := by
    have hnorm1 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
      rw [← Complex.ofReal_zero]; exact Complex.continuous_ofReal.continuousAt.tendsto
    have hnorm2 : Tendsto (fun x : ℝ ↦ (uR x : ℂ)) (𝓝 0) (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      nth_rw 2 [← huR0]
      exact ((Complex.continuous_ofReal.comp huR_cont).continuousAt (x := (0 : ℝ))).tendsto
    exact hq_ev.and ((hnorm1.eventually (Metric.ball_mem_nhds 0 hr₁_pos)).and
      (hnorm2.eventually (Metric.ball_mem_nhds 0 hr₁_pos)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp huR_ev
  let δ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hδ_mem : ∀ x ∈ Icc (-δ) δ, dist x 0 < δ₁ := fun x hx ↦ by
    rw [Real.dist_eq, sub_zero, abs_lt]
    dsimp only [δ] at hx
    exact ⟨by linarith [hx.1, hδ₁_pos], by linarith [hx.2, hδ₁_pos]⟩
  have huC_real : ∀ x ∈ Icc (-δ) δ, energySqrtC lam (x : ℂ) = (uR x : ℂ) := fun x hx ↦ by
    have hqx := (hδ₁_prop (hδ_mem x hx)).1
    have h_eq : energyQuotC lam ((x : ℂ) ^ 2) = (q x : ℂ) :=
      Complex.ext (by simp [q])
        (by rw [← Complex.ofReal_pow, energyQuotC_im_ofReal, Complex.ofReal_im])
    have hs_eq : ((energyQuotC lam ((x : ℂ) ^ 2)) ^ ((1 / 2 : ℝ) : ℂ)) =
        (Real.sqrt (q x) : ℂ) := by
      rw [h_eq, ← Complex.ofReal_cpow hqx.le, ← Real.sqrt_eq_rpow]
    rw [energySqrtC, hs_eq]; dsimp only [uR]; push_cast; rfl
  let r_y : ℝ := uR δ
  have hr_y_pos : 0 < r_y :=
    mul_pos hδ_pos (Real.sqrt_pos.mpr (hδ₁_prop (hδ_mem δ ⟨by linarith, le_rfl⟩)).1)
  have hr_y_lt : r_y < r₁ := by
    have h2 := (hδ₁_prop (hδ_mem δ ⟨by linarith, le_rfl⟩)).2.2
    rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_y_pos] at h2
  have huR_neg : ∀ x : ℝ, uR (-x) = -uR x := fun x ↦ by simp [uR, q]
  have hφR_spec : ∀ y ∈ Icc (-r_y) r_y,
      energySqrtInvC hlam1 (y : ℂ) = (((energySqrtInvC hlam1 (y : ℂ)).re : ℝ) : ℂ) ∧
        (energySqrtInvC hlam1 (y : ℂ)).re ∈ Icc (-δ) δ ∧
        uR ((energySqrtInvC hlam1 (y : ℂ)).re) = y := fun y hy ↦ by
    have hy_mem : y ∈ Icc (uR (-δ)) (uR δ) := by rw [huR_neg]; exact hy
    obtain ⟨x, hx, hux⟩ :=
      intermediate_value_Icc (by linarith : -δ ≤ δ) huR_cont.continuousOn hy_mem
    have hφ_x : energySqrtInvC hlam1 (energySqrtC lam (x : ℂ)) = (x : ℂ) :=
      (hr₁_prop (hδ₁_prop (hδ_mem x hx)).2.1).1
    rw [huC_real x hx, hux] at hφ_x
    have hφR_eq : (energySqrtInvC hlam1 (y : ℂ)).re = x := by rw [hφ_x, Complex.ofReal_re]
    rw [hφR_eq]
    exact ⟨hφ_x, hx, hux⟩
  refine ⟨r₁, r_y, hr₁_pos, hr_y_pos, hr_y_lt, ?_, ?_, ?_, ?_⟩
  · exact fun w hw ↦ ((hr₁_prop (Metric.mem_ball.mp hw)).2).deriv
  · intro y hy
    obtain ⟨_, hx, h2⟩ := hφR_spec y hy
    have hsq_C : potentialSystemEnergyC lam ((energySqrtInvC hlam1 (y : ℂ)).re : ℂ) =
        (y : ℂ) ^ 2 := by
      rw [← energySqrtC_sq, huC_real _ hx, h2]
    rw [potentialSystemEnergyC_ofReal] at hsq_C
    exact_mod_cast hsq_C
  · intro y hy
    obtain ⟨_, hx, h2⟩ := hφR_spec y ⟨by linarith [hy.1], hy.2⟩
    have hsq_pos : 0 < Real.sqrt (q ((energySqrtInvC hlam1 (y : ℂ)).re)) :=
      Real.sqrt_pos.mpr (hδ₁_prop (hδ_mem ((energySqrtInvC hlam1 (y : ℂ)).re) hx)).1
    by_contra hlt; push Not at hlt
    have hneg : uR ((energySqrtInvC hlam1 (y : ℂ)).re) < 0 := mul_neg_of_neg_of_pos hlt hsq_pos
    linarith [hy.1]
  · intro y hy
    have hy_r1 : dist (y : ℂ) 0 < r₁ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lt.mpr hy).trans hr_y_lt
    exact (hr₁_prop hy_r1).2.differentiableAt.hasDerivAt.real_of_complex

private lemma potentialSystemForce_pos_local {lam x : ℝ} (hlam1 : -1 < lam)
    (hx0 : 0 < x) (hxpi : x ≤ Real.pi) : 0 < potentialSystemForce lam x := by
  rcases le_or_gt lam 1 with hle | hgt
  · exact isGlobalPotentialParam_of_mem_Icc ⟨hlam1.le, hle⟩ x hx0
  · rw [potentialSystemForce_apply]
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hxpi
    nlinarith

private lemma intervalIntegrable_inv_sqrt_sub_energy_local {lam h : ℝ} (hlam1 : -1 < lam)
    (hh0 : 0 < h) (hh_lt : h < min (1 / 2) (potentialSystemEnergy lam 1)) :
    IntervalIntegrable (fun x ↦ (Real.sqrt (h - potentialSystemEnergy lam x))⁻¹) volume 0
      (turningPoint (potentialSystemEnergy lam) h) := by
  obtain ⟨ha, ha1, hGa⟩ := turningPoint_potentialSystem_local_spec hlam1 hh0 hh_lt
  have ha_pi : turningPoint (potentialSystemEnergy lam) h ≤ Real.pi :=
    ha1.le.trans (by linarith [Real.two_le_pi])
  have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun x ↦ -potentialSystemForce lam x) (U := fun x ↦ 2 * potentialSystemEnergy lam x)
    (E := 2 * h) ha
    (fun x ↦ ((hasDerivAt_potentialSystemEnergy lam x).const_mul 2).congr_deriv (by ring))
    (fun x hx ↦ by
      have hlt := strictMonoOn_potentialSystemEnergy_Icc_pi hlam1
        ⟨hx.1, hx.2.le.trans ha_pi⟩ ⟨ha.le, ha_pi⟩ hx.2
      linarith [hGa])
    (by linarith) (by linarith [potentialSystemForce_pos_local hlam1 ha ha_pi])
  refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
  rw [show 2 * h - 2 * potentialSystemEnergy lam x = 2 * (h - potentialSystemEnergy lam x) by ring,
    Real.sqrt_mul two_pos.le, mul_inv]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']

private lemma periodExt_eq_evenCenterPeriod {lam : ℝ} (hlam1 : -1 < lam)
    {ψ : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 ρ₀))
    (hψ_sq : ∀ ζ : ℂ, ‖ζ‖ ^ 2 < ρ₀ → ψ (ζ ^ 2) = deriv (energySqrtInvC hlam1) ζ) :
    ∀ᶠ (h : ℝ) in 𝓝[>] 0,
      (((2 * Real.sqrt 2 : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ ((h : ℂ) * (Real.sin θ : ℂ) ^ 2)).re =
        evenCenterPeriod (potentialSystemEnergy lam) h := by
  obtain ⟨r₁, r_y, _, hr_y_pos, hr_y_lt, hF_an_ball, hG_φR, hφR_nonneg, hφR_deriv⟩ :=
    exists_real_energySqrtInv_on hlam1
  let F : ℂ → ℂ := deriv (energySqrtInvC hlam1)
  let φR : ℝ → ℝ := fun y ↦ (energySqrtInvC hlam1 (y : ℂ)).re
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsin_nn : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.sin θ := fun θ hθ ↦
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hsin_sq : ∀ θ : ℝ, Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one
  have hG_mono := strictMonoOn_potentialSystemEnergy_Icc_pi hlam1
  have hG_cont : Continuous (potentialSystemEnergy lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialSystemEnergy lam x).continuousAt
  have hG1_pos : 0 < potentialSystemEnergy lam 1 := by
    rw [show (0 : ℝ) = potentialSystemEnergy lam 0 by simp]
    exact hG_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨zero_le_one, hpi1⟩ zero_lt_one
  have hbound_pos :
      0 < min ρ₀ (min (r_y ^ 2) (min (1 / 2) (potentialSystemEnergy lam 1))) :=
    lt_min hρ₀ (lt_min (pow_pos hr_y_pos 2) (lt_min (by norm_num) hG1_pos))
  have hlt_one_of_G : ∀ x : ℝ, 0 ≤ x →
      potentialSystemEnergy lam x < min (1 / 2) (potentialSystemEnergy lam 1) → x < 1 := by
    intro x hx0 hGx
    rcases le_or_gt lam 1 with hlam_le | hlam_gt
    · have hc := isGlobalEvenCenter_potentialSystem
        (isGlobalPotentialParam_of_mem_Icc ⟨hlam1.le, hlam_le⟩)
      by_contra hge; push Not at hge
      have hmono : potentialSystemEnergy lam 1 ≤ potentialSystemEnergy lam x :=
        hc.strictMonoOn_energy.monotoneOn zero_le_one hx0 hge
      linarith [hGx.trans_le (min_le_right _ _)]
    · have hsq_le : x ^ 2 / 2 ≤ potentialSystemEnergy lam x := by
        rw [potentialSystemEnergy_apply]
        have h1 : 0 ≤ lam * (1 - Real.cos x) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one x))
        linarith
      have hlt_half : x ^ 2 / 2 < 1 / 2 := hsq_le.trans_lt (hGx.trans_le (min_le_left _ _))
      by_contra hge; push Not at hge
      have h1sq : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      linarith
  filter_upwards [Ioo_mem_nhdsGT hbound_pos] with h hh
  have hh_rho : h < ρ₀ := hh.2.trans_le (min_le_left _ _)
  have hh_ry2 : h < r_y ^ 2 := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_loc : h < min (1 / 2) (potentialSystemEnergy lam 1) :=
    hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsqh_lt : Real.sqrt h < r_y := by
    rw [← Real.sqrt_sq hr_y_pos.le]
    exact Real.sqrt_lt_sqrt hh.1.le hh_ry2
  have hsqh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh.1
  set a := turningPoint (potentialSystemEnergy lam) h
  obtain ⟨ha, ha1, hGa⟩ := turningPoint_potentialSystem_local_spec hlam1 hh.1 hh_loc
  have ha_pi : a ≤ Real.pi := ha1.le.trans hpi1
  have hφ_tp : φR (Real.sqrt h) = a := by
    have hnn := hφR_nonneg (Real.sqrt h) ⟨hsqh_pos.le, hsqh_lt.le⟩
    have hG := hG_φR (Real.sqrt h) ⟨by linarith, hsqh_lt.le⟩
    rw [Real.sq_sqrt hh.1.le] at hG
    have hpos : 0 < φR (Real.sqrt h) := by
      rcases eq_or_lt_of_le hnn with heq | hlt
      · exfalso; rw [← heq] at hG; simp [potentialSystemEnergy_apply] at hG; linarith [hh.1]
      · exact hlt
    have hφ_lt1 : φR (Real.sqrt h) < 1 := hlt_one_of_G _ hnn (hG.symm ▸ hh_loc)
    exact (turningPoint_eq_of_eq_potentialSystem_local hlam1 hpos hφ_lt1
      (hG.symm ▸ hh_loc)).symm.trans (congrArg (turningPoint (potentialSystemEnergy lam)) hG)
  have hF_ball_real : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      ((Real.sqrt h * Real.sin θ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := fun θ hθ ↦ by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hsqh_pos.le (hsin_nn θ hθ))]
    exact (mul_le_of_le_one_right hsqh_pos.le (Real.sin_le_one θ)).trans_lt (hsqh_lt.trans hr_y_lt)
  have hF_cont : ContinuousOn (fun θ ↦ (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re)
      (Icc 0 (Real.pi / 2)) :=
    Complex.continuous_re.comp_continuousOn (hF_an_ball.continuousOn.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sin)).continuousOn
      hF_ball_real)
  have hψ_F_eq : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      ψ ((h : ℂ) * (Real.sin θ : ℂ) ^ 2) = F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ) := fun θ _ ↦ by
    have hCeq : (h : ℂ) * (Real.sin θ : ℂ) ^ 2 = ((Real.sqrt h * Real.sin θ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow (Real.sqrt h) 2, Real.sq_sqrt hh.1.le]
    rw [hCeq]
    refine hψ_sq _ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hh.1.le]
    nlinarith [hh.1, hsin_sq θ, hh_rho]
  have hψ_int : IntervalIntegrable (fun θ ↦ ψ ((h : ℂ) * (Real.sin θ : ℂ) ^ 2))
      volume 0 (Real.pi / 2) := by
    have hcont_ψ : ContinuousOn (fun θ ↦ ψ ((h : ℂ) * (Real.sin θ : ℂ) ^ 2))
        (Icc 0 (Real.pi / 2)) := by
      refine hψ_an.continuousOn.comp
        ((continuous_const.mul
          ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2))).continuousOn
        fun θ _ ↦ ?_
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh.1, sq_abs]
      nlinarith [hh.1, hsin_sq θ, hh_rho]
    exact hcont_ψ.intervalIntegrable_of_Icc hpi2_nn
  have hT_ext_int : (((2 * Real.sqrt 2 : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ ((h : ℂ) * (Real.sin θ : ℂ) ^ 2)).re =
      2 * Real.sqrt 2 *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re := by
    have hmul_re : ∀ z : ℂ, (((2 * Real.sqrt 2 : ℝ) : ℂ) * z).re = 2 * Real.sqrt 2 * z.re :=
      fun z ↦ by simp [Complex.mul_re]
    rw [hmul_re, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hψ_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hpi2_nn] at hθ
    simp only [Complex.reCLM_apply, hψ_F_eq θ hθ]
  rw [hT_ext_int, evenCenterPeriod_potentialSystem_local_eq_integral hlam1 hh.1 hh_loc]
  congr 1
  let G := potentialSystemEnergy lam
  let K : ℝ → ℝ := fun x ↦ (Real.sqrt (h - G x))⁻¹
  have hK_int : IntervalIntegrable K volume 0 a :=
    intervalIntegrable_inv_sqrt_sub_energy_local hlam1 hh.1 hh_loc
  have hK_cont : ContinuousOn K (Ico 0 a) :=
    ContinuousOn.inv₀ (continuous_const.sub hG_cont).sqrt.continuousOn
      fun x hx ↦ (Real.sqrt_pos.mpr (by
        have hlt := hG_mono ⟨hx.1, hx.2.le.trans ha_pi⟩ ⟨ha.le, ha_pi⟩ hx.2
        linarith [hGa])).ne'
  have hφ_in_Ico : ∀ θ ∈ Ico (0 : ℝ) (Real.pi / 2), φR (Real.sqrt h * Real.sin θ) ∈ Ico 0 a :=
    fun θ hθ ↦ by
      have hcos_θ : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hy_mem : Real.sqrt h * Real.sin θ ∈ Icc 0 r_y :=
        ⟨mul_nonneg hsqh_pos.le (hsin_nn θ ⟨hθ.1, hθ.2.le⟩),
          (mul_le_of_le_one_right hsqh_pos.le (Real.sin_le_one θ)).trans hsqh_lt.le⟩
      have hx_nn := hφR_nonneg _ hy_mem
      have hx_G : G (φR (Real.sqrt h * Real.sin θ)) = (Real.sqrt h * Real.sin θ) ^ 2 :=
        hG_φR _ ⟨by linarith [hy_mem.1], hy_mem.2⟩
      have hy_sq_lt : (Real.sqrt h * Real.sin θ) ^ 2 < h := by
        rw [mul_pow, Real.sq_sqrt hh.1.le]
        have hsin_sq_lt : Real.sin θ ^ 2 < 1 := by
          nlinarith [sq_pos_of_pos hcos_θ, Real.sin_sq_add_cos_sq θ]
        nlinarith [hh.1]
      have hx_lt1 : φR (Real.sqrt h * Real.sin θ) < 1 :=
        hlt_one_of_G _ hx_nn (by dsimp only [G] at hx_G; rw [hx_G]; exact hy_sq_lt.trans hh_loc)
      have hx_lt_a : φR (Real.sqrt h * Real.sin θ) < a := by
        by_contra hge; push Not at hge
        have hGa_eq : G a = h := hGa
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq, hGa_eq] at hx_G; linarith
        · have hlt' : G a < G (φR (Real.sqrt h * Real.sin θ)) :=
            hG_mono ⟨ha.le, ha_pi⟩ ⟨hx_nn, hx_lt1.le.trans hpi1⟩ hlt
          linarith
      exact ⟨hx_nn, hx_lt_a⟩
  have hsub_eq : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ x in (0 : ℝ)..(φR (Real.sqrt h * Real.sin b)), K x =
        ∫ θ in (0 : ℝ)..b, (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re := fun b hb ↦ by
    let xθ : ℝ → ℝ := fun θ ↦ φR (Real.sqrt h * Real.sin θ)
    let xθ' : ℝ → ℝ := fun θ ↦
      (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re * (Real.sqrt h * Real.cos θ)
    have himg : xθ '' uIcc 0 b ⊆ Ico 0 a := by
      rintro _ ⟨θ, hθ, rfl⟩
      rw [uIcc_of_le hb.1.le] at hθ
      exact hφ_in_Ico θ ⟨hθ.1, hθ.2.trans_lt hb.2⟩
    have hx_deriv : ∀ θ ∈ uIcc 0 b, HasDerivAt xθ (xθ' θ) θ := fun θ hθ ↦ by
      rw [uIcc_of_le hb.1.le] at hθ
      have hy_mem : Real.sqrt h * Real.sin θ ∈ Ioo (-r_y) r_y :=
        ⟨by linarith [mul_nonneg hsqh_pos.le (hsin_nn θ ⟨hθ.1, hθ.2.trans hb.2.le⟩)],
          (mul_le_of_le_one_right hsqh_pos.le (Real.sin_le_one θ)).trans_lt hsqh_lt⟩
      exact (hφR_deriv _ hy_mem).comp θ ((Real.hasDerivAt_sin θ).const_mul (Real.sqrt h))
    have hx'_cont : ContinuousOn xθ' (uIcc 0 b) := by
      rw [uIcc_of_le hb.1.le]
      exact (hF_cont.mono (Icc_subset_Icc le_rfl hb.2.le)).mul
        (continuous_const.mul Real.continuous_cos).continuousOn
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hx_deriv hx'_cont (hK_cont.mono himg)
    have hx0 : xθ 0 = 0 := by simp [xθ, φR, energySqrtInvC_zero hlam1]
    rw [hx0] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hb.1.le] at hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hb.2⟩
    have hy_mem : Real.sqrt h * Real.sin θ ∈ Icc (-r_y) r_y :=
      ⟨by linarith [mul_nonneg hsqh_pos.le (hsin_nn θ ⟨hθ.1, hθ.2.trans hb.2.le⟩)],
        (mul_le_of_le_one_right hsqh_pos.le (Real.sin_le_one θ)).trans hsqh_lt.le⟩
    have hGx := hG_φR _ hy_mem
    dsimp only [Function.comp_apply, K, xθ, xθ', G, φR]
    rw [hGx, show h - (Real.sqrt h * Real.sin θ) ^ 2 = h * Real.cos θ ^ 2 by
      rw [mul_pow, Real.sq_sqrt hh.1.le]
      linear_combination -h * Real.sin_sq_add_cos_sq θ]
    rw [Real.sqrt_mul hh.1.le, Real.sqrt_sq hcos_pos.le]
    field_simp [hsqh_pos.ne', hcos_pos.ne']
  have hF_intOn : IntegrableOn (fun θ ↦ (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re)
      (uIcc 0 (Real.pi / 2)) volume := by
    rw [uIcc_of_le hpi2_nn]; exact hF_cont.integrableOn_Icc
  have hprim_F : ContinuousOn
      (fun c ↦ ∫ θ in (0 : ℝ)..c, (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re)
      (Icc 0 (Real.pi / 2)) := by
    simpa [uIcc_of_le hpi2_nn] using intervalIntegral.continuousOn_primitive_interval hF_intOn
  have ha_le : (0 : ℝ) ≤ a := ha.le
  have hK_intOn : IntegrableOn K (uIcc 0 a) volume := by
    rw [uIcc_of_le ha_le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha_le).mp hK_int
  have hprim_K : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, K t) (Icc 0 a) := by
    have hcont_prim := intervalIntegral.continuousOn_primitive_interval hK_intOn
    rwa [uIcc_of_le ha_le] at hcont_prim
  have hlim_F : Tendsto (fun b ↦ ∫ θ in (0 : ℝ)..b, (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re)
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), (F ((Real.sqrt h * Real.sin θ : ℝ) : ℂ)).re)) :=
    (hprim_F (Real.pi / 2) ⟨hpi2_nn, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono (Ioo_mem_nhdsLT hpi2_pos) fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩))
  have hlim_K : Tendsto (fun b ↦ ∫ x in (0 : ℝ)..(φR (Real.sqrt h * Real.sin b)), K x)
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ x in (0 : ℝ)..a, K x)) := by
    have hφ_lim : Tendsto (fun b ↦ φR (Real.sqrt h * Real.sin b)) (𝓝[<] (Real.pi / 2))
        (𝓝[Icc 0 a] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsin_lim : Tendsto (fun b ↦ Real.sqrt h * Real.sin b) (𝓝[<] (Real.pi / 2))
            (𝓝 (Real.sqrt h)) := by
          have ht : Tendsto (fun b ↦ Real.sqrt h * Real.sin b) (𝓝[<] (Real.pi / 2))
              (𝓝 (Real.sqrt h * Real.sin (Real.pi / 2))) :=
            (continuous_const.mul Real.continuous_sin).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          rwa [Real.sin_pi_div_two, mul_one] at ht
        rw [← hφ_tp]
        exact (hφR_deriv (Real.sqrt h) ⟨by linarith, hsqh_lt⟩).continuousAt.tendsto.comp hsin_lim
      · filter_upwards [Ioo_mem_nhdsLT hpi2_pos] with b hb
        exact Ico_subset_Icc_self (hφ_in_Ico b ⟨hb.1.le, hb.2⟩)
    exact (hprim_K a ⟨ha.le, le_rfl⟩).tendsto.comp hφ_lim
  exact tendsto_nhds_unique
    (hlim_F.congr' (Eventually.mono (Ioo_mem_nhdsLT hpi2_pos) fun b hb ↦ (hsub_eq b hb).symm))
    hlim_K

private lemma hasDerivAt_periodExtC {ψ : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 ρ₀)) :
    let T_extC : ℂ → ℂ := fun w ↦
      ((2 * Real.sqrt 2 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ (w * (Real.sin θ : ℂ) ^ 2)
    ∀ z₀ ∈ Metric.ball (0 : ℂ) (ρ₀ / 2),
      HasDerivAt T_extC (((2 * Real.sqrt 2 : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          deriv ψ (z₀ * (Real.sin θ : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ 2) z₀ := by
  intro T_extC z₀ hz₀
  have hz₀_norm : ‖z₀‖ < ρ₀ / 2 := by simpa [dist_zero_right] using Metric.mem_ball.mp hz₀
  have hmap_mem : ∀ p ∈ Metric.closedBall z₀ (ρ₀ / 4) ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      p.1 * (Real.sin p.2 : ℂ) ^ 2 ∈ Metric.ball (0 : ℂ) ρ₀ := fun p hp ↦ by
    have hp1 : ‖p.1‖ < ρ₀ := by
      have hp_d : dist p.1 z₀ ≤ ρ₀ / 4 := Metric.mem_closedBall.mp hp.1
      calc ‖p.1‖ = dist p.1 0 := (dist_zero_right p.1).symm
        _ ≤ dist p.1 z₀ + dist z₀ 0 := dist_triangle p.1 z₀ 0
        _ < ρ₀ := by rw [dist_zero_right]; linarith
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    nlinarith [norm_nonneg p.1, Real.sin_sq_le_one p.2]
  have hsinC : Continuous (fun p : ℂ × ℝ ↦ (Real.sin p.2 : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).pow 2
  have hmap_cont : Continuous (fun p : ℂ × ℝ ↦ p.1 * (Real.sin p.2 : ℂ) ^ 2) :=
    continuous_fst.mul hsinC
  exact (hasDerivAt_paramIntegral_complex (by linarith [Real.pi_pos]) (by linarith : 0 < ρ₀ / 4)
    (fun w θ ↦ ψ (w * (Real.sin θ : ℂ) ^ 2))
    (fun w θ ↦ deriv ψ (w * (Real.sin θ : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ 2)
    (hψ_an.continuousOn.comp hmap_cont.continuousOn hmap_mem)
    ((hψ_an.deriv.continuousOn.comp hmap_cont.continuousOn hmap_mem).mul hsinC.continuousOn)
    fun w hw θ hθ ↦ by
      have hw_mem := hmap_mem (w, θ) ⟨Metric.ball_subset_closedBall hw, hθ⟩
      exact (((hψ_an _ hw_mem).differentiableAt.hasDerivAt).comp w
        ((hasDerivAt_id' w).mul_const ((Real.sin θ : ℂ) ^ 2))).congr_deriv (by ring)).const_mul
    ((2 * Real.sqrt 2 : ℝ) : ℂ)

/-- Real-analytic extension of the period function across `h = 0`: for
`λ > -1`, `T(h)` extends real-analytically across `h = 0` with `T_ext(0) = 2 * π / √(1 + λ)` and
`T_ext'(0) = λ * π / (4 * (1 + λ)^(5/2))`. -/
theorem exists_analyticAt_evenCenterPeriod_zero {lam : ℝ} (hlam1 : -1 < lam) :
    ∃ T_ext : ℝ → ℝ, AnalyticAt ℝ T_ext 0 ∧
      (∀ᶠ h in 𝓝[>] 0, T_ext h = evenCenterPeriod (potentialSystemEnergy lam) h) ∧
      T_ext 0 = 2 * Real.pi / Real.sqrt (1 + lam) ∧
      deriv T_ext 0 = lam * Real.pi / (4 * (1 + lam) ^ ((5 : ℝ) / 2)) := by
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hhalf_pos : 0 < (1 + lam) / 2 := by linarith
  let a₁ : ℝ := Real.sqrt ((1 + lam) / 2)
  obtain ⟨ψ, ρ₀, hρ₀, hψ_an, hψ_sq, hψ0, hψ_d0⟩ :=
    exists_even_powerSeries (analyticAt_energySqrtInvC hlam1).deriv
      (deriv_energySqrtInvC_eventually_even hlam1)
  let T_extC : ℂ → ℂ := fun w ↦
    ((2 * Real.sqrt 2 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ (w * (Real.sin θ : ℂ) ^ 2)
  let T_ext : ℝ → ℝ := fun h ↦ (T_extC (h : ℂ)).re
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hT_extC_diff := hasDerivAt_periodExtC hρ₀ hψ_an
  have hT_extC_an : AnalyticAt ℂ T_extC 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ₀)] with z hz
    exact (hT_extC_diff z hz).differentiableAt
  have hT_ext_an : AnalyticAt ℝ T_ext 0 := hT_extC_an.re_ofReal
  have hT_ext0 : T_ext 0 = 2 * Real.pi / Real.sqrt (1 + lam) := by
    have hψ0_eq : ψ 0 = ((a₁⁻¹ : ℝ) : ℂ) := by
      rw [hψ0, deriv_energySqrtInvC_zero hlam1]; push_cast; rfl
    have hTc0 : T_extC (0 : ℝ) = ((2 * Real.sqrt 2 * (Real.pi / 2) * a₁⁻¹ : ℝ) : ℂ) := by
      change ((2 * Real.sqrt 2 : ℝ) : ℂ) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ ((0 : ℂ) * (Real.sin θ : ℂ) ^ 2) = _
      simp only [zero_mul, hψ0_eq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast; ring
    change (T_extC (0 : ℝ)).re = 2 * Real.pi / Real.sqrt (1 + lam)
    rw [hTc0, Complex.ofReal_re, show a₁ = Real.sqrt (1 + lam) / Real.sqrt 2 by
      dsimp only [a₁]; rw [← Real.sqrt_div h1lam_pos.le 2]]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr h1lam_pos).ne']
    rw [Real.sq_sqrt two_pos.le]
  have hT_ext_d0 : deriv T_ext 0 = lam * Real.pi / (4 * (1 + lam) ^ ((5 : ℝ) / 2)) := by
    have hsin_sq_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ : ℂ) ^ 2 =
        ((Real.pi / 4 : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
        (f := fun θ : ℝ ↦ Real.sin θ ^ 2) (a := (0 : ℝ)) (b := Real.pi / 2)
        ((Real.continuous_sin.pow 2).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      have hreal : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by
        rw [integral_sin_sq]
        simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at hcomm
      rw [hreal] at hcomm
      exact hcomm
    have hdC := hT_extC_diff 0 (Metric.mem_ball_self (half_pos hρ₀))
    simp only [zero_mul, intervalIntegral.integral_const_mul, hsin_sq_int] at hdC
    have hψd0_eq : deriv ψ 0 = ((lam / (16 * a₁ ^ 5) : ℝ) : ℂ) := by
      rw [hψ_d0, iteratedDeriv_two_deriv_energySqrtInvC_zero hlam1]
      dsimp only [a₁]; push_cast; ring
    rw [hψd0_eq] at hdC
    rw [hdC.real_of_complex.deriv, show (((2 * Real.sqrt 2 : ℝ) : ℂ) *
        (((lam / (16 * a₁ ^ 5) : ℝ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ))).re =
        2 * Real.sqrt 2 * (lam / (16 * a₁ ^ 5) * (Real.pi / 4)) by norm_cast]
    have h2_pow : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 2) = 8 := by
      rw [← Real.rpow_add two_pos, show (1 : ℝ) / 2 + 5 / 2 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; norm_num
    have ha₁_pow : a₁ ^ 5 = (1 + lam) ^ ((5 : ℝ) / 2) / (2 : ℝ) ^ ((5 : ℝ) / 2) := by
      dsimp only [a₁]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hhalf_pos.le,
        show (1 / 2 : ℝ) * (5 : ℕ) = (5 : ℝ) / 2 by norm_num, Real.div_rpow h1lam_pos.le two_pos.le]
    rw [ha₁_pow, Real.sqrt_eq_rpow]
    have h_ne1 : (1 + lam) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1lam_pos _).ne'
    have h_ne2 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [show 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (lam / (16 * ((1 + lam) ^ ((5 : ℝ) / 2) /
          (2 : ℝ) ^ ((5 : ℝ) / 2))) * (Real.pi / 4)) =
        2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 2)) * lam * Real.pi /
          (64 * (1 + lam) ^ ((5 : ℝ) / 2)) by field_simp [h_ne1, h_ne2]; ring, h2_pow]
    ring
  exact ⟨T_ext, hT_ext_an, periodExt_eq_evenCenterPeriod hlam1 hρ₀ hψ_an hψ_sq,
    hT_ext0, hT_ext_d0⟩

/-- Right-hand derivative of the period function at `h = 0`: for `λ > -1`,
`T'(0⁺) = λ * π / (4 * (1 + λ)^(5/2))`. -/
theorem tendsto_deriv_evenCenterPeriod_potentialSystem_zero {lam : ℝ} (hlam1 : -1 < lam) :
    Tendsto (deriv (evenCenterPeriod (potentialSystemEnergy lam))) (𝓝[>] 0)
      (𝓝 (lam * Real.pi / (4 * (1 + lam) ^ ((5 : ℝ) / 2)))) := by
  obtain ⟨T_ext, hT_an, hev, _, hderiv0⟩ := exists_analyticAt_evenCenterPeriod_zero hlam1
  have hderiv_eq : ∀ᶠ h in 𝓝[>] 0, deriv (evenCenterPeriod (potentialSystemEnergy lam)) h =
      deriv T_ext h := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have heq : evenCenterPeriod (potentialSystemEnergy lam) =ᶠ[𝓝 h] T_ext := by
      filter_upwards [Ioo_mem_nhds hh.1 hh.2] with u hu
      refine (hclose ?_ hu.1).symm
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2
    exact heq.deriv_eq
  rw [← hderiv0]
  exact ((hT_an.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    (hderiv_eq.mono fun _ h ↦ h.symm)

/-- General restoring-force small-oscillation asymptotics (`\label{PHDPH}`, `\eqref` at
`main.tex:174–175`): for `λ > -1`, with `g = potentialSystemForce lam`, the period function
satisfies `T(0⁺) = 2π / √(g'(0))` and
`T'(0⁺) = π * (5 * (g''(0))^2 - 3 * g'(0) * g'''(0)) / (12 * (g'(0))^(7/2))`. -/
theorem evenCenterPeriod_potentialSystem_asymptotics_deriv_formula {lam : ℝ} (hlam1 : -1 < lam) :
    let g := potentialSystemForce lam
    Tendsto (evenCenterPeriod (potentialSystemEnergy lam)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt (deriv g 0))) ∧
    Tendsto (deriv (evenCenterPeriod (potentialSystemEnergy lam))) (𝓝[>] 0)
      (𝓝 (Real.pi * (5 * (iteratedDeriv 2 g 0) ^ 2 -
        3 * deriv g 0 * iteratedDeriv 3 g 0) /
        (12 * (deriv g 0) ^ ((7 : ℝ) / 2)))) := by
  dsimp only
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hd1_fun : deriv (potentialSystemForce lam) = fun x ↦ 1 + lam * Real.cos x :=
    funext fun x ↦ (hasDerivAt_potentialSystemForce lam x).deriv
  have hd1 : deriv (potentialSystemForce lam) 0 = 1 + lam := by
    rw [hd1_fun]; simp
  have hd2_fun : iteratedDeriv 2 (potentialSystemForce lam) = fun x ↦ -lam * Real.sin x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1_fun]
    exact funext fun x ↦ (hasDerivAt_deriv_potentialSystemForce lam x).deriv
  have hd2 : iteratedDeriv 2 (potentialSystemForce lam) 0 = 0 := by
    rw [hd2_fun]; simp
  have hd3 : iteratedDeriv 3 (potentialSystemForce lam) 0 = -lam := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2_fun]
    have h := (hasDerivAt_secondDeriv_potentialSystemForce lam 0).deriv
    simp at h ⊢
  rw [hd1, hd2, hd3]
  refine ⟨tendsto_evenCenterPeriod_potentialSystem_zero hlam1, ?_⟩
  have hpow : (1 + lam) ^ ((7 : ℝ) / 2) = (1 + lam) * (1 + lam) ^ ((5 : ℝ) / 2) := by
    rw [show (7 : ℝ) / 2 = 1 + (5 : ℝ) / 2 by norm_num, Real.rpow_add h1lam_pos, Real.rpow_one]
  have halg : Real.pi * (5 * (0 : ℝ) ^ 2 - 3 * (1 + lam) * -lam) /
      (12 * (1 + lam) ^ ((7 : ℝ) / 2)) =
      lam * Real.pi / (4 * (1 + lam) ^ ((5 : ℝ) / 2)) := by
    rw [hpow]
    have h_ne1 : 1 + lam ≠ 0 := h1lam_pos.ne'
    have h_ne2 : (1 + lam) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1lam_pos _).ne'
    field_simp [h_ne1, h_ne2]
    ring
  rw [halg]
  exact tendsto_deriv_evenCenterPeriod_potentialSystem_zero hlam1

/-- Explicit non-global-center instance check (`λ = 10`, outside `IsGlobalPotentialParam`):
the small-oscillation period limit applies without a global-center assumption. -/
theorem tendsto_evenCenterPeriod_potentialSystem_ten_zero :
    Tendsto (evenCenterPeriod (potentialSystemEnergy 10)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt (1 + 10))) :=
  tendsto_evenCenterPeriod_potentialSystem_zero (by norm_num)

/-- Explicit non-global-center instance check (`λ = 10`, outside `IsGlobalPotentialParam`):
the local analytic extension across `h = 0` applies at `λ = 10`. -/
theorem exists_analyticAt_evenCenterPeriod_ten_zero :
    ∃ T_ext : ℝ → ℝ, AnalyticAt ℝ T_ext 0 ∧
      (∀ᶠ h in 𝓝[>] 0, T_ext h = evenCenterPeriod (potentialSystemEnergy 10) h) ∧
      T_ext 0 = 2 * Real.pi / Real.sqrt (1 + 10) ∧
      deriv T_ext 0 = 10 * Real.pi / (4 * (1 + 10) ^ ((5 : ℝ) / 2)) :=
  exists_analyticAt_evenCenterPeriod_zero (by norm_num)

end Papers.arxiv_2210_10245
