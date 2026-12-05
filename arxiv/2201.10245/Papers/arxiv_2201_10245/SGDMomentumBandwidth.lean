/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10245.SGDMomentumSchedules
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Momentum SGD Uniform Boundedness: Linear, Cosine, Bandwidth Schedules, and Non-Vacuity

Horizon-independent uniform boundedness theorems for linearly decaying, cosine decaying, and
stage-wise bandwidth-based step-size policies in Section 3.3 and Appendix B of Xiaoyu Wang and
Mikael Johansson, *On Uniform Boundedness Properties
of SGD and its Momentum Variants* (`arXiv:2201.10245v1`), lines 504–525 and 1074–1268 of
`main_extension.tex`, together with an unconditional non-degenerate stochastic-oracle witness.

## Main results

* `thm_mom_decay_linear` ( (2), L508): horizon-independent uniform
  boundedness for `linearStep ηMax c T`.
* `thm_mom_decay_cosine` ( (3), L509): horizon-independent uniform
  boundedness for `cosineStep A B T`.
* `thm_mom_band` (, L519) and concrete stage-mode corollaries
  `thm_mom_band_step_decay`, `thm_mom_band_poly`, `thm_mom_band_linear`, `thm_mom_band_cosine`:
  stage-length- and horizon-independent uniform boundedness for stage-wise bandwidth policies.
* `nonvacuity_mom_quadratic`: unconditional non-degenerate stochastic witness instantiating both
  `thm_mom_const` and `thm_mom_decay_poly`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Explicit horizon-independent bounds for linear, cosine, and bandwidth schedules -/

/-- Horizon-independent Lyapunov bound for linear decay (`thm_mom_decay_linear`). -/
@[expose] def momLinearBound (L θ₁ θ₂ R ρ σ β ηMax c M₀ : ℝ) : ℝ :=
  let M := momStandardBound L θ₁ θ₂ R ρ σ β ηMax 1 M₀
  let ratio := max 1 ((2 * Real.sqrt (ηMax / θ₁) + 2 * ηMax) / c)
  ratio ^ momStateCoeff β * (M + momDriftNoise L θ₁ θ₂ R σ β ηMax * (2 / θ₁ + ηMax))

theorem momLinearBound_def (L θ₁ θ₂ R ρ σ β ηMax c M₀ : ℝ) :
    momLinearBound L θ₁ θ₂ R ρ σ β ηMax c M₀ =
      (max 1 ((2 * Real.sqrt (ηMax / θ₁) + 2 * ηMax) / c)) ^ momStateCoeff β *
        (momStandardBound L θ₁ θ₂ R ρ σ β ηMax 1 M₀ +
          momDriftNoise L θ₁ θ₂ R σ β ηMax * (2 / θ₁ + ηMax)) := rfl

/-- Horizon-independent Lyapunov bound for cosine decay (`thm_mom_decay_cosine`). -/
@[expose] def momCosineBound (L θ₁ θ₂ R ρ σ β ηMax c M₀ : ℝ) : ℝ :=
  let M := momStandardBound L θ₁ θ₂ R ρ σ β ηMax 1 M₀
  let T₀ := 243 * ηMax * Real.pi ^ 4 / (1024 * θ₁ ^ 2 * c ^ 3)
  let ratio := max 1 (ηMax * T₀ / c)
  let Mpre := max M (ratio ^ momStateCoeff β *
    (M + momDriftNoise L θ₁ θ₂ R σ β ηMax * (T₀ ^ 2 * ηMax)))
  max Mpre (momJumpCoeff L ρ β ηMax 1 * Mpre + momJumpNoise σ β ηMax)

theorem momCosineBound_def (L θ₁ θ₂ R ρ σ β ηMax c M₀ : ℝ) :
    momCosineBound L θ₁ θ₂ R ρ σ β ηMax c M₀ =
      let M := momStandardBound L θ₁ θ₂ R ρ σ β ηMax 1 M₀
      let T₀ := 243 * ηMax * Real.pi ^ 4 / (1024 * θ₁ ^ 2 * c ^ 3)
      let ratio := max 1 (ηMax * T₀ / c)
      let Mpre := max M (ratio ^ momStateCoeff β *
        (M + momDriftNoise L θ₁ θ₂ R σ β ηMax * (T₀ ^ 2 * ηMax)))
      max Mpre (momJumpCoeff L ρ β ηMax 1 * Mpre + momJumpNoise σ β ηMax) := rfl

/-- Single-stage Lyapunov propagation operator for bandwidth step-size schedules. -/
@[expose] def momBandStageStep (L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound M : ℝ) : ℝ :=
  let M₁ := max M (momJumpCoeff L ρ β ηMax₀ s * M + momJumpNoise σ β ηMax₀)
  let M₂ := max M₁ (momJumpCoeff L ρ β ηMax₀ 1 * M₁ + momJumpNoise σ β ηMax₀)
  let M₃ := max M₂ (s ^ momStateCoeff β *
    (M₂ + momDriftNoise L θ₁ θ₂ R σ β ηMax₀ * sumBound))
  let M₄ := max M₃ (max (momJumpCoeff L ρ β ηMax₀ 1 * M₃ + momJumpNoise σ β ηMax₀)
    (momDriftCeiling L θ₁ θ₂ R σ β ηMax₀ 1))
  max M₄ (momJumpCoeff L ρ β ηMax₀ 1 * M₄ + momJumpNoise σ β ηMax₀)

theorem momBandStageStep_def (L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound M : ℝ) :
    momBandStageStep L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound M =
      let M₁ := max M (momJumpCoeff L ρ β ηMax₀ s * M + momJumpNoise σ β ηMax₀)
      let M₂ := max M₁ (momJumpCoeff L ρ β ηMax₀ 1 * M₁ + momJumpNoise σ β ηMax₀)
      let M₃ := max M₂ (s ^ momStateCoeff β *
        (M₂ + momDriftNoise L θ₁ θ₂ R σ β ηMax₀ * sumBound))
      let M₄ := max M₃ (max (momJumpCoeff L ρ β ηMax₀ 1 * M₃ + momJumpNoise σ β ηMax₀)
        (momDriftCeiling L θ₁ θ₂ R σ β ηMax₀ 1))
      max M₄ (momJumpCoeff L ρ β ηMax₀ 1 * M₄ + momJumpNoise σ β ηMax₀) := rfl

/-- Stage-length- and horizon-independent Lyapunov bound across `N` bandwidth stages. -/
@[expose] def momBandBound (L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound : ℝ) (N : ℕ) (M₀ : ℝ) : ℝ :=
  (momBandStageStep L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound)^[N] (momInitBound L β ηMax₀ M₀)

theorem momBandBound_def (L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound : ℝ) (N : ℕ) (M₀ : ℝ) :
    momBandBound L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound N M₀ =
      (momBandStageStep L θ₁ θ₂ R ρ σ β ηMax₀ s sumBound)^[N] (momInitBound L β ηMax₀ M₀) := rfl

/-- Stage-interior mode condition for `thm_mom_band`: inside each stage `t < N` (on `[a, b)`),
the interior `[a + 2, b')` (with `b ≤ b' + 1`) has non-increasing `momPrevStepProd` and splits at
`m` into a bounded-sum prefix `∑_{[a+2, m)} η k ≤ sumBound` and a drift suffix `[m, b')`. -/
@[expose] def IsBandwidthStageMode (η : ℕ → ℝ) (S : ℕ → ℕ) (θ₁ sumBound : ℝ) (N : ℕ) : Prop :=
  ∀ t < N,
    let a := stageStart S t
    let b := stageStart S (t + 1)
    ∃ b' m : ℕ, b ≤ b' + 1 ∧ b' ≤ b ∧ min (a + 2) b' ≤ m ∧ m ≤ b' ∧
      (∀ k, a + 2 ≤ k → k < b' → momPrevStepProd η (k + 1) ≤ momPrevStepProd η k) ∧
      (∑ k ∈ Finset.Ico (a + 2) m, η k ≤ sumBound) ∧
      (∀ k, m ≤ k → k < b' → 1 * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k))

theorem isBandwidthStageMode_def (η : ℕ → ℝ) (S : ℕ → ℕ) (θ₁ sumBound : ℝ) (N : ℕ) :
    IsBandwidthStageMode η S θ₁ sumBound N =
      (∀ t < N, let a := stageStart S t; let b := stageStart S (t + 1)
        ∃ b' m : ℕ, b ≤ b' + 1 ∧ b' ≤ b ∧ min (a + 2) b' ≤ m ∧ m ≤ b' ∧
          (∀ k, a + 2 ≤ k → k < b' → momPrevStepProd η (k + 1) ≤ momPrevStepProd η k) ∧
          (∑ k ∈ Finset.Ico (a + 2) m, η k ≤ sumBound) ∧
          (∀ k, m ≤ k → k < b' → 1 * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k))) := rfl

/-! ### Linear and cosine decaying schedules (`thm:mom:decay` (2)–(3)) -/

section LinearCosine

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma linearStep_eq_sub {ηMax c : ℝ} {T : ℕ} (hT : 2 ≤ T) (k : ℕ) :
    linearStep ηMax c T k = ηMax - ((ηMax - c / Real.sqrt T) / ((T : ℝ) - 1)) * (k : ℝ) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  rw [linearStep_def]; field_simp [hT1]; ring

private lemma linear_prod_dec_step {x y z B : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hB : 0 ≤ B) (h1 : z = y - B) (h2 : x = y + B) :
    z * (z / y) ≤ y * (y / x) := by
  rw [show z * (z / y) = z ^ 2 / y by ring, show y * (y / x) = y ^ 2 / x by ring,
    div_le_div_iff₀ hy hx]
  have hid : y ^ 2 * y - z ^ 2 * x = B * (y ^ 2 + B * z) := by rw [h1, h2]; ring
  have hnn : 0 ≤ B * (y ^ 2 + B * z) := by positivity
  linarith

/-- Theorem `thm:mom:decay` (2) (`main_extension.tex:508`): horizon-independent uniform boundedness
for the linearly decaying step-size `linearStep ηMax c T` (`T ≥ 2`, `0 < c`, `c / √T ≤ ηMax`,
`ηMax ≤ momStepUB`). -/
theorem thm_mom_decay_linear {L θ₁ θ₂ R ρ σ β ηMax c : ℝ} {T : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g (linearStep ηMax c T) β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 2 ≤ T) (hc : 0 < c) (hmin_le : c / Real.sqrt T ≤ ηMax)
    (hη_ub : ηMax ≤ momStepUB L θ₁ ρ β) :
    ∀ n ≤ T,
      (∫ ω, ‖momIterate x₀ g (linearStep ηMax c T) β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momLinearBound L θ₁ θ₂ R ρ σ β ηMax c (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g (linearStep ηMax c T) β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momLinearBound L θ₁ θ₂ R ρ σ β ηMax c (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  set η := linearStep ηMax c T; set ηMin := c / Real.sqrt T
  set B := (ηMax - ηMin) / ((T : ℝ) - 1); set M₀ := ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ
  set M := momStandardBound L θ₁ θ₂ R ρ σ β ηMax 1 M₀
  set MB := momLinearBound L θ₁ θ₂ R ρ σ β ηMax c M₀
  have hθ₁ := hdiss.pos_θ₁; have hT_pos : (0 : ℝ) < T := by positivity
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hηMin_pos : 0 < ηMin := div_pos hc hsqT_pos
  have hηMax_pos : 0 < ηMax := hηMin_pos.trans_le hmin_le
  have hB_nn : 0 ≤ B := div_nonneg (sub_nonneg.mpr hmin_le) hT1_pos.le
  have hη_eq : ∀ k, η k = ηMax - B * (k : ℝ) := fun k ↦ linearStep_eq_sub hT k
  have hη_ge : ∀ k < T, ηMin ≤ η k := fun k hk ↦ by
    have hk1 : (k : ℝ) ≤ (T : ℝ) - 1 := by
      have h1 : (k : ℝ) + 1 ≤ T := by exact_mod_cast (show k + 1 ≤ T by omega)
      linarith
    rw [hη_eq k]
    have hmul := mul_le_mul_of_nonneg_left hk1 hB_nn
    have hBT : B * ((T : ℝ) - 1) = ηMax - ηMin := div_mul_cancel₀ _ hT1_pos.ne'
    linarith
  have hη_pos : ∀ k < T, 0 < η k := fun k hk ↦ hηMin_pos.trans_le (hη_ge k hk)
  have hη_le : ∀ k < T, η k ≤ ηMax := fun k _ ↦ by
    rw [hη_eq k]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hη_dec : ∀ k < T, η k ≤ momPrevStep η k := fun k _ ↦ by
    cases k with
    | zero => rw [momPrevStep_zero]
    | succ m => rw [momPrevStep_succ, hη_eq (m + 1), hη_eq m]; push_cast; linarith
  have hprev_pos : ∀ k < T, 0 < momPrevStep η k := fun k hk ↦ (hη_pos k hk).trans_le (hη_dec k hk)
  have hprod_dec : ∀ k < T, momPrevStepProd η (k + 1) ≤ momPrevStepProd η k := fun k hk ↦ by
    match k with
    | 0 => simp [momPrevStepProd_def]
    | 1 =>
      rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_zero (hη_pos 0 (by omega)).ne',
        mul_one, momStepRatio_succ]
      have h10 : η 1 ≤ η 0 := by simpa only [momPrevStep_succ] using hη_dec 1 hk
      exact (mul_le_of_le_one_right (hη_pos 1 hk).le
        ((div_le_one (hη_pos 0 (by omega))).mpr h10)).trans h10
    | m + 2 =>
      rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_succ, momStepRatio_succ]
      exact linear_prod_dec_step (hη_pos m (by omega)) (hη_pos (m + 1) (by omega))
        (hη_pos (m + 2) hk) hB_nn (by rw [hη_eq (m + 2), hη_eq (m + 1)]; push_cast; ring)
        (by rw [hη_eq m, hη_eq (m + 1)]; push_cast; ring)
  have hM_le_MB : M ≤ MB := by
    rw [show MB = momLinearBound L θ₁ θ₂ R ρ σ β ηMax c M₀ from rfl, momLinearBound_def]
    have hC₀ : 0 ≤ momDriftNoise L θ₁ θ₂ R σ β ηMax :=
      momDriftNoise_nonneg hL.le hθ₁ hηMax_pos.le
    have hW0 := integral_momLyapunovDecay_zero_le (η := η) (ηMax := ηMax) (M₀ := M₀) hsmooth hmin
      hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1
      (hη_pos 0 (by omega)) (hη_le 0 (by omega)) le_rfl
    have hM_nn : 0 ≤ M := (momLyapunovDecay_nonneg hsmooth hmin hx₀_meas hx₀_L2
      horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1
      (momPrevStepProd_nonneg (N := T) (by omega) hη_pos (Nat.zero_le T))).trans
      (hW0.trans (le_max_left _ _))
    have h1 := Real.one_le_rpow (le_max_left (1 : ℝ) ((2 * Real.sqrt (ηMax / θ₁) + 2 * ηMax) / c))
      (momStateCoeff_pos β).le
    have h2 : 0 ≤ 2 / θ₁ + ηMax := by positivity
    exact (le_add_of_nonneg_right (mul_nonneg hC₀ h2)).trans
      (le_mul_of_one_le_left (by nlinarith) h1)
  have hdrift_of_crit : ∀ k < T, Real.sqrt (2 * B / θ₁) ≤ η k →
      1 * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k) := fun k hk hge ↦ by
    cases k with
    | zero =>
      rw [momStepRatio_zero (hη_pos 0 (by omega)).ne', sub_self, sub_zero]
      linarith [mul_pos hθ₁ (hη_pos 0 (by omega))]
    | succ m =>
      rw [momStepRatio_succ, one_sub_div (hη_pos m (by omega)).ne',
        show η m - η (m + 1) = B by rw [hη_eq m, hη_eq (m + 1)]; push_cast; ring]
      have hsq : 2 * B / θ₁ ≤ η (m + 1) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
        rwa [Real.sq_sqrt (by positivity)] at h
      have hB_le : B ≤ θ₁ * η (m + 1) ^ 2 / 2 := by
        have h := mul_le_mul_of_nonneg_left hsq hθ₁.le
        rw [mul_div_cancel₀ _ hθ₁.ne'] at h; linarith
      have hle : η (m + 1) ≤ η m := by simpa only [momPrevStep_succ] using hη_dec (m + 1) hk
      have hdiv : B / η m ≤ θ₁ * η (m + 1) / 2 :=
        (div_le_div_of_nonneg_left hB_nn (hη_pos (m + 1) hk) hle).trans
          ((div_le_div_of_nonneg_right hB_le (hη_pos (m + 1) hk).le).trans_eq
            (by field_simp [(hη_pos (m + 1) hk).ne']))
      linarith
  have hW_all : ∀ n ≤ T, ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ MB := by
    set ηCrit := Real.sqrt (2 * B / θ₁)
    set S_tail := (Finset.range T).filter (fun k ↦ η k < ηCrit)
    by_cases hS : S_tail.Nonempty
    · set k₁ := S_tail.min' hS
      have hk₁_mem := Finset.min'_mem S_tail hS
      have hk₁_lt : k₁ < T := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1
      have hk₁_crit : η k₁ < ηCrit := (Finset.mem_filter.mp hk₁_mem).2
      have hB_pos : 0 < B := by
        by_contra hle; push Not at hle
        have hB0 : B = 0 := le_antisymm hle hB_nn
        have : ηCrit = 0 := by simp [ηCrit, hB0]
        linarith [hη_pos k₁ hk₁_lt]
      have hpre : ∀ n ≤ k₁, ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ M :=
        momLyapunovDecay_standard_bound (K := k₁) (ηMax := ηMax) (cθ := 1) hL hsmooth hmin hdiss
          horacle hx₀_meas hx₀_L2 hβ0 hβ1 one_pos (hη_pos 0 (by omega)) (hη_le 0 (by omega))
          (fun k hk ↦ hprev_pos k (hk.trans hk₁_lt)) (fun k hk ↦ hη_pos k (hk.trans hk₁_lt))
          (fun k hk ↦ hη_dec k (hk.trans hk₁_lt)) (fun k hk ↦ hη_le k (hk.trans hk₁_lt))
          (fun k hk ↦ (hη_le k (hk.trans hk₁_lt)).trans hη_ub)
          (fun k hk ↦ hprod_dec k (hk.trans hk₁_lt))
          (fun k hk ↦ hdrift_of_crit k (hk.trans hk₁_lt) (by
            by_contra hlt; push Not at hlt
            exact absurd (Finset.min'_le S_tail k
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hk.trans hk₁_lt), hlt⟩))
              (not_le.mpr hk)))
      have hprev_hi : momPrevStep η k₁ ≤ ηCrit + B := by
        cases hk1 : k₁ with
        | zero => rw [momPrevStep_zero]; linarith [hk1 ▸ hk₁_crit]
        | succ m =>
          rw [momPrevStep_succ]
          have : η m = η (m + 1) + B := by rw [hη_eq m, hη_eq (m + 1)]; push_cast; ring
          linarith [hk1 ▸ hk₁_crit]
      have hsum_tail : ∑ k ∈ Finset.Ico k₁ T, η k ≤ 2 / θ₁ + ηMax := by
        have hcard : ∑ k ∈ Finset.Ico k₁ T, η k ≤ ((T - k₁ : ℕ) : ℝ) * η k₁ := by
          calc ∑ k ∈ Finset.Ico k₁ T, η k ≤ ∑ _k ∈ Finset.Ico k₁ T, η k₁ :=
                Finset.sum_le_sum fun k hk ↦ by
                  rw [hη_eq k, hη_eq k₁]
                  have : (k₁ : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1; nlinarith
            _ = ((T - k₁ : ℕ) : ℝ) * η k₁ := by simp [Nat.card_Ico]
        have hlen : ((T - k₁ : ℕ) : ℝ) ≤ η k₁ / B + 1 := by
          have h1 : η k₁ = ηMin + ((T - 1 - k₁ : ℕ) : ℝ) * B := by
            rw [hη_eq k₁, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            have hBT : ((T : ℝ) - 1) * B = ηMax - ηMin := mul_div_cancel₀ _ hT1_pos.ne'
            linarith
          have h3 := (le_div_iff₀ hB_pos).mpr (show ((T - 1 - k₁ : ℕ) : ℝ) * B ≤ η k₁ by linarith)
          have hcast2 : ((T - k₁ : ℕ) : ℝ) = ((T - 1 - k₁ : ℕ) : ℝ) + 1 := by
            rw [show T - k₁ = (T - 1 - k₁) + 1 by omega, Nat.cast_add, Nat.cast_one]
          linarith
        have hsq : η k₁ ^ 2 ≤ 2 * B / θ₁ := by
          have := pow_le_pow_left₀ (hη_pos k₁ hk₁_lt).le hk₁_crit.le 2
          rwa [Real.sq_sqrt (by positivity)] at this
        have hdiv : η k₁ ^ 2 / B ≤ 2 / θ₁ := by
          rw [div_le_iff₀ hB_pos]; linarith [show 2 / θ₁ * B = 2 * B / θ₁ by ring]
        calc ∑ k ∈ Finset.Ico k₁ T, η k
            ≤ (η k₁ / B + 1) * η k₁ := hcard.trans
              (mul_le_mul_of_nonneg_right hlen (hη_pos k₁ hk₁_lt).le)
          _ = η k₁ ^ 2 / B + η k₁ := by ring
          _ ≤ 2 / θ₁ + ηMax := add_le_add hdiv (hη_le k₁ hk₁_lt)
      have hratio_le : (ηCrit + B) / ηMin ≤ (2 * Real.sqrt (ηMax / θ₁) + 2 * ηMax) / c := by
        have hB_le : B ≤ 2 * ηMax / (T : ℝ) := by rw [div_le_div_iff₀ hT1_pos hT_pos]; nlinarith
        have hcrit_le : ηCrit ≤ 2 * Real.sqrt (ηMax / θ₁) / Real.sqrt T := by
          have h2B : 2 * B ≤ 4 * ηMax / (T : ℝ) := by
            linarith [hB_le, show 2 * (2 * ηMax / (T : ℝ)) = 4 * ηMax / (T : ℝ) by ring]
          have h1 : 2 * B / θ₁ ≤ 4 * (ηMax / θ₁) / (T : ℝ) :=
            (div_le_div_of_nonneg_right h2B hθ₁.le).trans_eq (by ring)
          calc ηCrit ≤ Real.sqrt (4 * (ηMax / θ₁) / (T : ℝ)) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (4 * (ηMax / θ₁)) / Real.sqrt T := Real.sqrt_div (by positivity) _
            _ = 2 * Real.sqrt (ηMax / θ₁) / Real.sqrt T := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hB_div : B / ηMin ≤ 2 * ηMax / c := by
          rw [show ηMin = c / Real.sqrt T from rfl, div_div_eq_mul_div, div_le_div_iff₀ hc hc]
          have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
          have h1 : B * Real.sqrt T ≤ 2 * ηMax / Real.sqrt T :=
            (mul_le_mul_of_nonneg_right hB_le hsqT_pos.le).trans_eq (by
              calc 2 * ηMax / (T : ℝ) * Real.sqrt T
                  = 2 * ηMax / (Real.sqrt T * Real.sqrt T) * Real.sqrt T := by rw [hsq]
                _ = 2 * ηMax / Real.sqrt T := by field_simp [hsqT_pos.ne'])
          have h2 : 2 * ηMax / Real.sqrt T ≤ 2 * ηMax :=
            div_le_self (by positivity) (Real.one_le_sqrt.mpr (by linarith))
          nlinarith
        have hcrit_div : ηCrit / ηMin ≤ 2 * Real.sqrt (ηMax / θ₁) / c :=
          (div_le_div_of_nonneg_right hcrit_le hηMin_pos.le).trans_eq (by
            simp only [ηMin]; field_simp [hsqT_pos.ne', hc.ne'])
        rw [add_div, add_div]; linarith
      have htail := momLyapunovDecay_tail_bound (k₁ := k₁) (K := T) (ηMax := ηMax) (ηLo := ηMin)
        (ηHi := ηCrit + B) (sumBound := 2 / θ₁ + ηMax) hL hsmooth hmin hdiss horacle hx₀_meas
        hx₀_L2 hβ0 hβ1 hηMax_pos.le hηMin_pos (by linarith [hη_ge k₁ hk₁_lt]) (by positivity)
        hprev_hi (momPrevStepProd_nonneg (N := T) (by omega) hη_pos hk₁_lt.le)
        (fun k _ hk ↦ hprev_pos k hk) (fun k _ hk ↦ hη_pos k hk) (fun k _ hk ↦ hη_dec k hk)
        (fun k _ hk ↦ hη_le k hk) (fun k _ hk ↦ (hη_le k hk).trans hη_ub)
        (fun k _ hk ↦ hη_ge k hk) (fun k _ hk ↦ hprod_dec k hk) hsum_tail
      intro n hn
      by_cases hnk : n ≤ k₁
      · exact (hpre n hnk).trans hM_le_MB
      · push Not at hnk
        have hpow := Real.rpow_le_rpow (div_nonneg (by positivity) hηMin_pos.le)
          (hratio_le.trans (le_max_right (1 : ℝ) _)) (momStateCoeff_pos β).le
        have hW_k₁_nn := momLyapunovDecay_nonneg (n := k₁) hsmooth hmin hx₀_meas hx₀_L2
          horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1
          (momPrevStepProd_nonneg (N := T) (by omega) hη_pos hk₁_lt.le)
        have hC₀ : 0 ≤ momDriftNoise L θ₁ θ₂ R σ β ηMax :=
          momDriftNoise_nonneg hL.le hθ₁ hηMax_pos.le
        rw [show MB = momLinearBound L θ₁ θ₂ R ρ σ β ηMax c M₀ from rfl, momLinearBound_def]
        exact (htail n hnk.le hn).trans (mul_le_mul hpow
          (add_le_add (hpre k₁ le_rfl) le_rfl) (by positivity) (by positivity))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      intro n hn
      exact (momLyapunovDecay_standard_bound (K := T) (ηMax := ηMax) (cθ := 1) hL hsmooth hmin
        hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 one_pos (hη_pos 0 (by omega)) (hη_le 0 (by omega))
        (fun k hk ↦ hprev_pos k hk) (fun k hk ↦ hη_pos k hk) (fun k hk ↦ hη_dec k hk)
        (fun k hk ↦ hη_le k hk) (fun k hk ↦ (hη_le k hk).trans hη_ub) (fun k hk ↦ hprod_dec k hk)
        (fun k hk ↦ hdrift_of_crit k hk (by
          by_contra hlt; push Not at hlt
          have hmem : k ∈ S_tail := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hlt⟩
          rw [hS] at hmem; exact Finset.notMem_empty k hmem)) n hn).trans hM_le_MB
  intro n hn
  exact extract_pair_from_lyapunov hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g hβ0 hβ1 (momPrevStepProd_nonneg (N := T) (by omega) hη_pos hn) (hW_all n hn)

private lemma cosineStep_step_dec {A B : ℝ} {T m : ℕ} (hB : 0 ≤ B) (hm : m + 1 < T) :
    cosineStep A B T (m + 1) ≤ cosineStep A B T m := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  rw [cosineStep_def, cosineStep_def]
  have h1 : 0 ≤ ((m : ℝ) + 1) * Real.pi / T := by positivity
  have h2 : (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T ≤ Real.pi := by
    rw [div_le_iff₀ hT_pos]
    have : ((m + 1 : ℕ) : ℝ) + 1 ≤ T := by exact_mod_cast (show m + 2 ≤ T by omega)
    nlinarith [Real.pi_pos]
  have hle : ((m : ℝ) + 1) * Real.pi / T ≤ (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T := by
    apply div_le_div_of_nonneg_right _ hT_pos.le; push_cast; nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos.antitoneOn ⟨h1, hle.trans h2⟩ ⟨h1.trans hle, h2⟩ hle
  linarith [mul_le_mul_of_nonneg_left hcos hB]

/-- Elementary trigonometric monotonicity of `momPrevStepProd` for cosine decay on `0 ≤ k < T - 1`.
-/
theorem cosineStep_prod_dec {A B : ℝ} {T : ℕ} (hB : 0 ≤ B) (hmin_pos : 0 < A - B)
    (hT : 2 ≤ T) {k : ℕ} (hk : k + 1 < T) :
    momPrevStepProd (cosineStep A B T) (k + 1) ≤ momPrevStepProd (cosineStep A B T) k := by
  set η := cosineStep A B T; have hT_pos : (0 : ℝ) < T := by positivity
  have hη_pos : ∀ j < T, 0 < η j := fun j _ ↦ by
    dsimp only [η]; rw [cosineStep_def]
    nlinarith [Real.neg_one_le_cos (((j : ℝ) + 1) * Real.pi / T)]
  have hη_dec : ∀ j, j + 1 < T → η (j + 1) ≤ η j := fun j hj ↦ cosineStep_step_dec hB hj
  match k with
  | 0 => simp [momPrevStepProd_def]
  | 1 =>
    rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_zero (hη_pos 0 (by omega)).ne',
      mul_one, momStepRatio_succ]
    have h10 := hη_dec 0 (by omega)
    exact (mul_le_of_le_one_right (hη_pos 1 (by omega)).le
      ((div_le_one (hη_pos 0 (by omega))).mpr h10)).trans h10
  | m + 2 =>
    rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_succ, momStepRatio_succ]
    have hx := hη_pos m (by omega); have hy := hη_pos (m + 1) (by omega)
    have hz := hη_pos (m + 2) (by omega)
    rw [show η (m + 2) * (η (m + 2) / η (m + 1)) = η (m + 2) ^ 2 / η (m + 1) by ring,
      show η (m + 1) * (η (m + 1) / η m) = η (m + 1) ^ 2 / η m by ring, div_le_div_iff₀ hy hx]
    set d₁ := η m - η (m + 1); set d₂ := η (m + 1) - η (m + 2)
    have hd₂ : 0 ≤ d₂ := sub_nonneg.mpr (hη_dec (m + 1) (by omega))
    have hid : η (m + 1) ^ 2 * η (m + 1) - η (m + 2) ^ 2 * η m =
        (2 * d₂ - d₁) * η (m + 2) ^ 2 + 3 * d₂ ^ 2 * η (m + 2) + d₂ ^ 3 := by
      have hy_eq : η (m + 1) = η (m + 2) + d₂ := by simp [d₂]
      have hx_eq : η m = η (m + 2) + d₂ + d₁ := by simp [d₁, d₂]
      rw [hy_eq, hx_eq]; ring
    suffices h2d : d₁ ≤ 2 * d₂ by nlinarith [sq_nonneg (η (m + 2)), sq_nonneg d₂]
    set h := Real.pi / T; have hh_pos : 0 < h := div_pos Real.pi_pos hT_pos
    have hT4 : (4 : ℝ) ≤ T := by exact_mod_cast (show 4 ≤ T by omega)
    have hh_le : h ≤ Real.pi / 4 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num)]; nlinarith [Real.pi_pos]
    have hd_sin : ∀ q : ℕ, η q - η (q + 1) =
        2 * B * Real.sin (h / 2) * Real.sin (((2 * (q : ℝ) + 3) / 2) * h) := fun q ↦ by
      simp only [η, cosineStep_def]
      rw [show A + B * Real.cos (((q : ℝ) + 1) * Real.pi / T) -
          (A + B * Real.cos ((((q + 1 : ℕ) : ℝ) + 1) * Real.pi / T)) =
          B * (Real.cos (((q : ℝ) + 1) * h) - Real.cos (((q : ℝ) + 2) * h)) by
            simp only [h]; push_cast; ring_nf, Real.cos_sub_cos,
        show (((q : ℝ) + 1) * h + ((q : ℝ) + 2) * h) / 2 = ((2 * (q : ℝ) + 3) / 2) * h by ring,
        show (((q : ℝ) + 1) * h - ((q : ℝ) + 2) * h) / 2 = -(h / 2) by ring, Real.sin_neg]; ring
    rw [show d₁ = η m - η (m + 1) from rfl, show d₂ = η (m + 1) - η (m + 2) from rfl,
      hd_sin m, hd_sin (m + 1)]
    have hsin_h : 0 ≤ Real.sin (h / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    suffices hs : Real.sin (((2 * (m : ℝ) + 3) / 2) * h) ≤
        2 * Real.sin (((2 * ((m + 1 : ℕ) : ℝ) + 3) / 2) * h) by
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB) hsin_h]
    set α := ((2 * (m : ℝ) + 3) / 2) * h; set β' := ((2 * ((m + 1 : ℕ) : ℝ) + 3) / 2) * h
    have hβ'_eq : β' = α + h := by simp only [α, β']; push_cast; ring
    have hm_ub : (m : ℝ) + 4 ≤ T := by exact_mod_cast (show m + 4 ≤ T by omega)
    have hβ'_ub : β' ≤ Real.pi - 3 * h / 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (show (2 * ((m + 1 : ℕ) : ℝ) + 3) / 2 + 3 / 2 ≤ (T : ℝ) by push_cast; linarith) hh_pos.le
      have hTh : (T : ℝ) * h = Real.pi := mul_div_cancel₀ _ hT_pos.ne'
      simp only [β']; linarith
    by_cases hmid : β' ≤ Real.pi / 2
    · have hα_nn : 0 ≤ α := by positivity
      have hle : Real.sin α ≤ Real.sin β' :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid (by linarith)
      have hnn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_nn (by linarith)
      linarith
    · push Not at hmid; set u := Real.pi - β'
      have hu_lo : 3 * h / 2 ≤ u := by simp only [u]; linarith
      have hu_hi : u < Real.pi / 2 := by simp only [u]; linarith
      have hsβ : Real.sin β' = Real.sin u := by simp only [u, Real.sin_pi_sub]
      have hsα : Real.sin α = Real.sin (u + h) := by
        rw [← Real.sin_pi_sub]; congr 1; simp only [u, hβ'_eq]; ring
      rw [hsβ, hsα, Real.sin_add]
      have hsin_u_nn : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hsin_h_nn : 0 ≤ Real.sin h :=
        Real.sin_nonneg_of_nonneg_of_le_pi hh_pos.le (by linarith [Real.pi_pos])
      have hsin_h_le_u : Real.sin h ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_hi.le (by linarith)
      nlinarith [Real.cos_le_one h, Real.cos_le_one u]

private lemma cosineStep_amgm {ηMin B x y : ℝ} (hηMin : 0 < ηMin) (hB : 0 ≤ B)
    (hy : ηMin + 2 * B * x ^ 2 ≤ y) :
    (512 / 27 : ℝ) * ηMin ^ 3 * B * x ^ 2 ≤ y ^ 4 := by
  set a := ηMin / 3; set b := 2 * B * x ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hpoly : 256 * a ^ 3 * b ≤ (3 * a + b) ^ 4 := by
    have hid : (3 * a + b) ^ 4 - 256 * a ^ 3 * b =
        (a - b) ^ 2 * (81 * a ^ 2 + 14 * a * b + b ^ 2) := by ring
    have hnn : 0 ≤ (a - b) ^ 2 * (81 * a ^ 2 + 14 * a * b + b ^ 2) := by positivity
    linarith
  have hpow4 := pow_le_pow_left₀ (by positivity) (show 3 * a + b ≤
    y by simp only [a, b]; linarith) 4
  linarith [show 256 * a ^ 3 * b = (512 / 27 : ℝ) * ηMin ^ 3 * B * x ^ 2 by
    simp only [a, b]; ring]

private lemma cosineStep_drift_of_big {θ₁ ηMax c : ℝ} {T : ℕ}
    (hθ₁ : 0 < θ₁) (hT : 2 ≤ T) (hc : 0 < c) (hmin_le : c / Real.sqrt T ≤ ηMax)
    (hTbig : 243 * ηMax * Real.pi ^ 4 / (1024 * θ₁ ^ 2 * c ^ 3) ≤ Real.sqrt T)
    {k : ℕ} (hk : k < T - 1) :
    let η := cosineStep ((ηMax + c / Real.sqrt T) / 2) ((ηMax - c / Real.sqrt T) / 2) T
    1 * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k) := by
  intro η
  set ηMin := c / Real.sqrt T; set A := (ηMax + ηMin) / 2; set B := (ηMax - ηMin) / 2
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqT_pos := Real.sqrt_pos.mpr hT_pos
  have hηMin_pos : 0 < ηMin := div_pos hc hsqT_pos
  have hB_nn : 0 ≤ B := by simp only [B]; linarith
  have hAB_sub : A - B = ηMin := by simp only [A, B]; ring
  have hη_pos : ∀ q < T, 0 < η q := fun q _ ↦ by
    have hcos := Real.neg_one_le_cos (((q : ℝ) + 1) * Real.pi / T)
    have : η q = A + B * Real.cos (((q : ℝ) + 1) * Real.pi / T) := rfl
    nlinarith
  cases k with
  | zero =>
    rw [momStepRatio_zero (hη_pos 0 (by omega)).ne', sub_self, sub_zero]
    linarith [mul_pos hθ₁ (hη_pos 0 (by omega))]
  | succ m =>
    rw [momStepRatio_succ]
    by_cases hB0 : B = 0
    · have hsame : η (m + 1) = η m := by
        change A + B * Real.cos _ = A + B * Real.cos _; simp [hB0]
      rw [hsame, div_self (hη_pos m (by omega)).ne', sub_self, sub_zero]
      linarith [mul_pos hθ₁ (hη_pos m (by omega))]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      set j : ℕ := T - 1 - (m + 1)
      have hj_pos : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have hj_le : (j : ℝ) ≤ T := by exact_mod_cast (show j ≤ T by omega)
      set x : ℝ := (j : ℝ) / (T : ℝ); have hx_pos : 0 < x := div_pos (by linarith) hT_pos
      have hjcast : (j : ℝ) = (T : ℝ) - ((m : ℝ) + 2) := by
        have h1 : (j : ℝ) + ((m + 2 : ℕ) : ℝ) = T := by
          exact_mod_cast (show j + (m + 2) = T by omega)
        push_cast at h1; linarith
      have hη_lb : ηMin + 2 * B * x ^ 2 ≤ η (m + 1) := by
        have hang : (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T = Real.pi - (j : ℝ) * Real.pi / T := by
          rw [hjcast]; push_cast; field_simp [hT_pos.ne']; ring
        have hcos_eq : 1 + Real.cos (Real.pi - (j : ℝ) * Real.pi / T) =
            2 * Real.sin ((j : ℝ) * Real.pi / (2 * T)) ^ 2 := by
          rw [Real.cos_pi_sub]
          have h2 := Real.cos_two_mul ((j : ℝ) * Real.pi / (2 * T))
          rw [show 2 * ((j : ℝ) * Real.pi / (2 * T)) = (j : ℝ) * Real.pi / T by ring] at h2
          nlinarith [Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi / (2 * T))]
        have hsin_lb : x ≤ Real.sin ((j : ℝ) * Real.pi / (2 * T)) := by
          have hle_pi2 : (j : ℝ) * Real.pi / (2 * T) ≤ Real.pi / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
          have hmul := Real.mul_le_sin (by positivity) hle_pi2
          linarith [show 2 / Real.pi * ((j : ℝ) * Real.pi / (2 * T)) = x by
            simp only [x]; field_simp [Real.pi_ne_zero, hT_pos.ne']]
        have hη_rw : η (m + 1) =
            ηMin + B * (1 + Real.cos (Real.pi - (j : ℝ) * Real.pi / T)) := by
          rw [show η (m + 1) = A + B * Real.cos ((((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T) from rfl,
            hang]; linarith [hAB_sub]
        rw [hη_rw, hcos_eq]; nlinarith [pow_le_pow_left₀ hx_pos.le hsin_lb 2]
      have hdiff_ub : η m - η (m + 1) ≤ 3 / 2 * B * Real.pi ^ 2 * x / T := by
        have hsub := Real.cos_sub_cos (((m : ℝ) + 1) * Real.pi / T)
          ((((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T)
        have harg1 : (((m : ℝ) + 1) * Real.pi / T +
            (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T) / 2 =
            Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (2 * T) := by
          rw [hjcast]; push_cast; field_simp [hT_pos.ne']; ring
        have harg2 : (((m : ℝ) + 1) * Real.pi / T -
            (((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T) / 2 = -(Real.pi / (2 * T)) := by
          push_cast; field_simp [hT_pos.ne']; ring
        rw [harg1, harg2, Real.sin_pi_sub, Real.sin_neg] at hsub
        have hs1 := Real.sin_le (show 0 ≤ Real.pi / (2 * T) by positivity)
        have hs2 := Real.sin_le (show 0 ≤ (2 * (j : ℝ) + 1) * Real.pi / (2 * T) by positivity)
        have hs2_nn : 0 ≤ Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (2 * T)) := by
          refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
          rw [div_le_iff₀ (by positivity)]
          have : 2 * (j : ℝ) + 1 ≤ 2 * T := by exact_mod_cast (show 2 * j + 1 ≤ 2 * T by omega)
          nlinarith [Real.pi_pos]
        have hprod_le := mul_le_mul hs1 hs2 hs2_nn (by positivity)
        have h2j : (2 * (j : ℝ) + 1) * Real.pi / (2 * T) ≤ 3 * (j : ℝ) * Real.pi / (2 * T) :=
          div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left h2j (show 0 ≤ Real.pi / (2 * T) by positivity)
        have hfin := mul_le_mul_of_nonneg_left (hprod_le.trans hstep2) (show 0 ≤
          2 * B by positivity)
        have hid : 2 * B * ((Real.pi / (2 * T)) * (3 * (j : ℝ) * Real.pi / (2 * T))) =
            3 / 2 * B * Real.pi ^ 2 * x / T := by simp only [x]; field_simp [hT_pos.ne']
        have heq : η m - η (m + 1) = 2 * B * (Real.sin (Real.pi / (2 * T)) *
            Real.sin ((2 * (j : ℝ) + 1) * Real.pi / (2 * T))) := by
          change (A + B * Real.cos (((m : ℝ) + 1) * Real.pi / T)) -
            (A + B * Real.cos ((((m + 1 : ℕ) : ℝ) + 1) * Real.pi / T)) = _
          linear_combination B * hsub
        linarith
      have hamgm := cosineStep_amgm hηMin_pos hB_nn hη_lb
      have hbig : (9 / 4 : ℝ) * B ^ 2 * Real.pi ^ 4 * x ^ 2 / (T : ℝ) ^ 2 ≤
          (θ₁ ^ 2 / 4) * η (m + 1) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hTbig (show 0 ≤ 1024 * θ₁ ^ 2 * c ^ 3 by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h1
        have hηMin3 : ηMin ^ 3 * (T : ℝ) ^ 2 = c ^ 3 * Real.sqrt T := by
          simp only [ηMin]; rw [div_pow, show Real.sqrt T ^ 3 = (T : ℝ) * Real.sqrt T by
            rw [pow_succ, pow_two, Real.mul_self_sqrt hT_pos.le]]
          field_simp [hT_pos.ne', hsqT_pos.ne']
          exact (Real.sq_sqrt hT_pos.le).symm
        have hB2 : 2 * B * Real.pi ^ 4 ≤ ηMax * Real.pi ^ 4 :=
          mul_le_mul_of_nonneg_right (by simp only [B]; linarith) (by positivity)
        have h2 : (9 / 4 : ℝ) * B * Real.pi ^ 4 ≤
            (θ₁ ^ 2 / 4) * (512 / 27 : ℝ) * (c ^ 3 * Real.sqrt T) := by linarith
        have h3 : (9 / 4 : ℝ) * B ^ 2 * Real.pi ^ 4 * x ^ 2 ≤
            (θ₁ ^ 2 / 4) * ((512 / 27 : ℝ) * ηMin ^ 3 * B * x ^ 2) * (T : ℝ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B * x ^ 2 by positivity)
          linear_combination hm + (θ₁ ^ 2 / 4) * (512 / 27 : ℝ) * B * x ^ 2 * hηMin3.symm
        have h4 : (θ₁ ^ 2 / 4) * ((512 / 27 : ℝ) * ηMin ^ 3 * B * x ^ 2) * (T : ℝ) ^ 2 ≤
            (θ₁ ^ 2 / 4) * η (m + 1) ^ 4 * (T : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm (by positivity))
            (sq_nonneg (T : ℝ))
        exact (div_le_iff₀ (sq_pos_of_pos hT_pos)).mpr (h3.trans h4)
      have hle : η (m + 1) ≤ η m := cosineStep_step_dec hB_nn (by omega)
      have hdiff_nn : 0 ≤ η m - η (m + 1) := sub_nonneg.mpr hle
      have hdiff_sq : (η m - η (m + 1)) ^ 2 ≤ (θ₁ / 2 * η (m + 1) ^ 2) ^ 2 := by
        have hsq1 := pow_le_pow_left₀ hdiff_nn hdiff_ub 2
        have h1 : (3 / 2 * B * Real.pi ^ 2 * x / (T : ℝ)) ^ 2 =
            (9 / 4 : ℝ) * B ^ 2 * Real.pi ^ 4 * x ^ 2 / (T : ℝ) ^ 2 := by ring
        have h2 : (θ₁ / 2 * η (m + 1) ^ 2) ^ 2 = (θ₁ ^ 2 / 4) * η (m + 1) ^ 4 := by ring
        linarith
      have hdiff_lin : η m - η (m + 1) ≤ θ₁ / 2 * η (m + 1) ^ 2 := by
        have hnn : 0 ≤ θ₁ / 2 * η (m + 1) ^ 2 := by positivity
        have hs := Real.sqrt_le_sqrt hdiff_sq
        rwa [Real.sqrt_sq hdiff_nn, Real.sqrt_sq hnn] at hs
      have h1τ : 1 - η (m + 1) / η m ≤ θ₁ * η (m + 1) / 2 := by
        rw [one_sub_div (hη_pos m (by omega)).ne']
        exact (div_le_div_of_nonneg_left hdiff_nn (hη_pos (m + 1) (by omega)) hle).trans
          ((div_le_div_of_nonneg_right hdiff_lin (hη_pos (m + 1) (by omega)).le).trans_eq
            (by field_simp [(hη_pos (m + 1) (by omega)).ne']))
      linarith

/-- Theorem `thm:mom:decay` (3) (`main_extension.tex:509`): horizon-independent uniform boundedness
for the cosine decaying step-size `cosineStep A B T` with `A = (ηMax + c / √T) / 2`,
`B = (ηMax - c / √T) / 2`, `T ≥ 2`, `0 < c`, `c / √T ≤ ηMax`, `ηMax ≤ momStepUB`. -/
theorem thm_mom_decay_cosine {L θ₁ θ₂ R ρ σ β ηMax c : ℝ} {T : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf
      (momIterate x₀ g (cosineStep ((ηMax + c / Real.sqrt T) / 2)
        ((ηMax - c / Real.sqrt T) / 2) T) β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 2 ≤ T) (hc : 0 < c) (hmin_le : c / Real.sqrt T ≤ ηMax)
    (hη_ub : ηMax ≤ momStepUB L θ₁ ρ β) :
    ∀ n ≤ T,
      (∫ ω, ‖momIterate x₀ g (cosineStep ((ηMax + c / Real.sqrt T) / 2)
          ((ηMax - c / Real.sqrt T) / 2) T) β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momCosineBound L θ₁ θ₂ R ρ σ β ηMax c (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g (cosineStep ((ηMax + c / Real.sqrt T) / 2)
          ((ηMax - c / Real.sqrt T) / 2) T) β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momCosineBound L θ₁ θ₂ R ρ σ β ηMax c (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  set ηMin := c / Real.sqrt T; set A := (ηMax + ηMin) / 2; set B := (ηMax - ηMin) / 2
  set η := cosineStep A B T; set M₀ := ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ
  set M := momStandardBound L θ₁ θ₂ R ρ σ β ηMax 1 M₀
  set T₀ := 243 * ηMax * Real.pi ^ 4 / (1024 * θ₁ ^ 2 * c ^ 3)
  set ratio := max 1 (ηMax * T₀ / c)
  set Mpre := max M (ratio ^ momStateCoeff β *
    (M + momDriftNoise L θ₁ θ₂ R σ β ηMax * (T₀ ^ 2 * ηMax)))
  set MC := momCosineBound L θ₁ θ₂ R ρ σ β ηMax c M₀
  have hθ₁ := hdiss.pos_θ₁; have hT_pos : (0 : ℝ) < T := by positivity
  have hsqT_pos := Real.sqrt_pos.mpr hT_pos; have hηMin_pos : 0 < ηMin := div_pos hc hsqT_pos
  have hηMax_pos : 0 < ηMax := hηMin_pos.trans_le hmin_le
  have hB_nn : 0 ≤ B := by simp only [B]; linarith
  have hAB_sub : A - B = ηMin := by simp only [A, B]; ring
  have hη_ge : ∀ k < T, ηMin ≤ η k := fun k _ ↦ by
    dsimp only [η]; rw [cosineStep_def]
    nlinarith [Real.neg_one_le_cos (((k : ℝ) + 1) * Real.pi / T)]
  have hη_le : ∀ k < T, η k ≤ ηMax := fun k _ ↦ by
    dsimp only [η]; rw [cosineStep_def]
    have hAB_add : A + B = ηMax := by simp only [A, B]; ring
    nlinarith [Real.cos_le_one (((k : ℝ) + 1) * Real.pi / T)]
  have hη_pos : ∀ k < T, 0 < η k := fun k hk ↦ hηMin_pos.trans_le (hη_ge k hk)
  have hη_dec : ∀ k < T, η k ≤ momPrevStep η k := fun k hk ↦ by
    cases k with
    | zero => rw [momPrevStep_zero]
    | succ m => rw [momPrevStep_succ]; exact cosineStep_step_dec hB_nn hk
  have hprev_pos : ∀ k < T, 0 < momPrevStep η k := fun k hk ↦ (hη_pos k hk).trans_le (hη_dec k hk)
  have hprod_dec : ∀ k < T - 1, momPrevStepProd η (k + 1) ≤ momPrevStepProd η k := fun k hk ↦
    cosineStep_prod_dec hB_nn (by linarith) hT (by omega)
  have hW_pre : ∀ n ≤ T - 1, ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ Mpre := by
    by_cases hTbig : T₀ ≤ Real.sqrt T
    · intro n hn
      exact (momLyapunovDecay_standard_bound (K := T - 1) (ηMax := ηMax) (cθ := 1) hL hsmooth hmin
        hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 one_pos (hη_pos 0 (by omega)) (hη_le 0 (by omega))
        (fun k hk ↦ hprev_pos k (by omega)) (fun k hk ↦ hη_pos k (by omega))
        (fun k hk ↦ hη_dec k (by omega)) (fun k hk ↦ hη_le k (by omega))
        (fun k hk ↦ (hη_le k (by omega)).trans hη_ub) (fun k hk ↦ hprod_dec k hk)
        (fun k hk ↦ cosineStep_drift_of_big hθ₁ hT hc hmin_le hTbig hk) n hn).trans
        (le_max_left _ _)
    · push Not at hTbig
      have hT_le : (T : ℝ) ≤ T₀ ^ 2 := by
        have := pow_le_pow_left₀ hsqT_pos.le hTbig.le 2; rwa [Real.sq_sqrt hT_pos.le] at this
      have hsum : ∑ k ∈ Finset.Ico 0 (T - 1), η k ≤ T₀ ^ 2 * ηMax := by
        calc ∑ k ∈ Finset.Ico 0 (T - 1), η k ≤ ∑ _k ∈ Finset.Ico 0 (T - 1), ηMax :=
              Finset.sum_le_sum fun k hk ↦ hη_le k (by have := (Finset.mem_Ico.mp hk).2; omega)
          _ = ((T - 1 : ℕ) : ℝ) * ηMax := by simp
          _ ≤ (T : ℝ) * ηMax := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.sub_le T 1) hηMax_pos.le
          _ ≤ T₀ ^ 2 * ηMax := mul_le_mul_of_nonneg_right hT_le hηMax_pos.le
      have htail := momLyapunovDecay_tail_bound (k₁ := 0) (K := T - 1) (ηMax := ηMax)
        (ηLo := ηMin) (ηHi := ηMax) (sumBound := T₀ ^ 2 * ηMax) hL hsmooth hmin hdiss horacle
        hx₀_meas hx₀_L2 hβ0 hβ1 hηMax_pos.le hηMin_pos hmin_le (by positivity)
        (by rw [momPrevStep_zero]; exact hη_le 0 (by omega))
        (momPrevStepProd_nonneg (N := T) (by omega) hη_pos (Nat.zero_le T))
        (fun k _ hk ↦ hprev_pos k (by omega)) (fun k _ hk ↦ hη_pos k (by omega))
        (fun k _ hk ↦ hη_dec k (by omega)) (fun k _ hk ↦ hη_le k (by omega))
        (fun k _ hk ↦ (hη_le k (by omega)).trans hη_ub) (fun k _ hk ↦ hη_ge k (by omega))
        (fun k _ hk ↦ hprod_dec k hk) hsum
      have hratio_le : ηMax / ηMin ≤ ratio := by
        have h1 : ηMax / ηMin = ηMax * Real.sqrt T / c := by
          simp only [ηMin]; field_simp [hsqT_pos.ne', hc.ne']
        rw [h1]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTbig.le hηMax_pos.le)
          hc.le).trans (le_max_right _ _)
      have hpow := Real.rpow_le_rpow (div_nonneg hηMax_pos.le hηMin_pos.le) hratio_le
        (momStateCoeff_pos β).le
      have hW0 := integral_momLyapunovDecay_zero_le (η := η) (ηMax := ηMax) (M₀ := M₀) hsmooth hmin
        hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1
        (hη_pos 0 (by omega)) (hη_le 0 (by omega)) le_rfl
      have hW0_nn := momLyapunovDecay_nonneg (n := 0) hsmooth hmin hx₀_meas hx₀_L2
        horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1
        (momPrevStepProd_nonneg (N := T) (by omega) hη_pos (Nat.zero_le T))
      have hC₀ : 0 ≤ momDriftNoise L θ₁ θ₂ R σ β ηMax :=
        momDriftNoise_nonneg hL.le hθ₁ hηMax_pos.le
      intro n hn
      exact ((htail n (Nat.zero_le n) hn).trans (mul_le_mul hpow
        (add_le_add (hW0.trans (le_max_left _ _)) le_rfl) (by positivity) (by positivity))).trans
        (le_max_right _ _)
  have hW_all : ∀ n ≤ T, ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ MC := fun n hn ↦ by
    by_cases hn1 : n ≤ T - 1
    · exact (hW_pre n hn1).trans (le_max_left _ _)
    · have hnT : n = T := by omega
      rw [hnT, show T = (T - 1) + 1 by omega]
      have hj := momLyapunovDecay_one_step_jump (k := T - 1) (ηMax := ηMax) (s := 1) hsmooth hmin
        horacle hx₀_meas hx₀_L2 hβ0 hβ1 (hprev_pos (T - 1) (by omega)) (hη_pos (T - 1) (by omega))
        (hη_le (T - 1) (by omega))
        ((div_le_one (hprev_pos (T - 1) (by omega))).mpr (hη_dec (T - 1) (by omega)))
        (momPrevStepProd_nonneg (N := T) (by omega) hη_pos (by omega))
      have hc_nn := momJumpCoeff_nonneg hL.le horacle.nonneg_ρ hβ0 hβ1 hηMax_pos.le zero_le_one
      have hpre := hW_pre (T - 1) le_rfl
      exact (hj.trans (by nlinarith)).trans (le_max_right _ _)
  intro n hn
  exact extract_pair_from_lyapunov hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g hβ0 hβ1 (momPrevStepProd_nonneg (N := T) (by omega) hη_pos hn) (hW_all n hn)

end LinearCosine

/-! ### Stage-wise bandwidth-based step-size theorems (`thm:mom:band`) -/

section Bandwidth

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma stageStart_mono (S : ℕ → ℕ) : Monotone (stageStart S) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [stageStart_succ]; exact Nat.le_add_right _ _

private lemma stage_bounds_le_zero {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ} {N : ℕ}
    (hband : IsStageBandwidthStep η S ηMin ηMax N) {t : ℕ} (ht : t < N) :
    ηMax t ≤ ηMax 0 := by
  induction t with
  | zero => exact le_rfl
  | succ m ih => exact (hband.2.2.2.2.2.1 m ht).2.trans (ih (by omega))

private lemma band_step_pos {S : ℕ → ℕ} {N k : ℕ} (hk : k < stageStart S N) :
    ∃ t < N, stageStart S t ≤ k ∧ k < stageStart S (t + 1) := by
  induction N with
  | zero => simp at hk
  | succ m ih =>
    by_cases hkm : k < stageStart S m
    · obtain ⟨t, ht, hlo, hhi⟩ := ih hkm; exact ⟨t, by omega, hlo, hhi⟩
    · exact ⟨m, Nat.lt_succ_self m, by omega, hk⟩

/-- Theorem `thm:mom:band` (`main_extension.tex:519`): stage-length- and horizon-independent
uniform boundedness for stage-wise bandwidth step-sizes under any stage mode satisfying
`IsBandwidthStageMode`. -/
theorem thm_mom_band {L θ₁ θ₂ R ρ σ β s sumBound : ℝ} {N : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hband : IsStageBandwidthStep η S ηMin ηMax N)
    (hs0 : 0 < s) (hs_le : ∀ t < N, ηMax t ≤ s * ηMin t)
    (hηMax0_ub : ηMax 0 ≤ momStepUB L θ₁ ρ β)
    (hSb : 0 ≤ sumBound) (hmode : IsBandwidthStageMode η S θ₁ sumBound N) :
    ∀ n ≤ stageStart S N,
      (∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s sumBound N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s sumBound N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  have hθ₁ := hdiss.pos_θ₁
  have hN0 : 0 < N := hband.1
  have hT_pos : 1 ≤ stageStart S N := by
    have h1 := hband.2.1 0 hN0
    have h2 : stageStart S 1 ≤ stageStart S N := stageStart_mono S (by omega)
    rw [stageStart_succ, stageStart_zero, zero_add] at h2; omega
  have hη_pos_all : ∀ k < stageStart S N, 0 < η k := fun k hk ↦ by
    obtain ⟨t, ht, hlo, hhi⟩ := band_step_pos hk
    exact (hband.2.2.1 t ht).trans_le (hband.2.2.2.1 t ht k hlo hhi).1
  have hη_le0_all : ∀ k < stageStart S N, η k ≤ ηMax 0 := fun k hk ↦ by
    obtain ⟨t, ht, hlo, hhi⟩ := band_step_pos hk
    exact (hband.2.2.2.1 t ht k hlo hhi).2.trans (stage_bounds_le_zero hband ht)
  have hηMax0_pos : 0 < ηMax 0 := (hη_pos_all 0 (by omega)).trans_le (hη_le0_all 0 (by omega))
  have hs_ge1 : 1 ≤ s := by
    have hS0 := hband.2.1 0 hN0
    have h0 := hband.2.2.2.1 0 hN0 0 (by simp)
      (by rw [stageStart_succ, stageStart_zero, zero_add]; omega)
    have hmin0 := hband.2.2.1 0 hN0
    have h1 : ηMin 0 ≤ s * ηMin 0 := h0.1.trans (h0.2.trans (hs_le 0 hN0))
    nlinarith
  have hprev_pos_all : ∀ k < stageStart S N, 0 < momPrevStep η k := fun k hk ↦ by
    cases k with
    | zero => rw [momPrevStep_zero]; exact hη_pos_all 0 hk
    | succ m => rw [momPrevStep_succ]; exact hη_pos_all m (by omega)
  set step := momBandStageStep L θ₁ θ₂ R ρ σ β (ηMax 0) s sumBound
  set M₀ := ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ
  have hstep_ge : ∀ x, x ≤ step x := fun x ↦ by
    simp only [step, momBandStageStep_def]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _))))
  have hiter_mono : ∀ i j, i ≤ j → step^[i] (momInitBound L β (ηMax 0) M₀) ≤
      step^[j] (momInitBound L β (ηMax 0) M₀) := fun i j hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_ge _)
  have hc_s := momJumpCoeff_nonneg hL.le horacle.nonneg_ρ hβ0 hβ1 hηMax0_pos.le hs0.le
  have hc_1 := momJumpCoeff_nonneg hL.le horacle.nonneg_ρ hβ0 hβ1 hηMax0_pos.le zero_le_one
  -- Single-stage propagation lemma
  have hstage : ∀ t < N, ∀ M : ℝ,
      ∫ ω, momLyapunovDecay f xStar x₀ g η β (stageStart S t) ω ∂μ ≤ M →
      ∀ n, stageStart S t ≤ n → n ≤ stageStart S (t + 1) →
        ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ step M := by
    intro t ht M hMa
    set a := stageStart S t; set b := stageStart S (t + 1)
    have hab : a < b := by rw [show b = a + S t from stageStart_succ S t]; linarith [hband.2.1 t ht]
    have hbN : b ≤ stageStart S N := stageStart_mono S (by omega)
    set M₁ := max M (momJumpCoeff L ρ β (ηMax 0) s * M + momJumpNoise σ β (ηMax 0))
    set M₂ := max M₁ (momJumpCoeff L ρ β (ηMax 0) 1 * M₁ + momJumpNoise σ β (ηMax 0))
    set M₃ := max M₂ (s ^ momStateCoeff β *
      (M₂ + momDriftNoise L θ₁ θ₂ R σ β (ηMax 0) * sumBound))
    set M₄ := max M₃ (max (momJumpCoeff L ρ β (ηMax 0) 1 * M₃ + momJumpNoise σ β (ηMax 0))
      (momDriftCeiling L θ₁ θ₂ R σ β (ηMax 0) 1))
    set M₅ := max M₄ (momJumpCoeff L ρ β (ηMax 0) 1 * M₄ + momJumpNoise σ β (ηMax 0))
    have hM12 : M₁ ≤ M₂ := le_max_left _ _; have hM23 : M₂ ≤ M₃ := le_max_left _ _
    have hM34 : M₃ ≤ M₄ := le_max_left _ _; have hM45 : M₄ ≤ M₅ := le_max_left _ _
    have hτ_a : momStepRatio η a ≤ s := by
      cases t with
      | zero =>
        simp only [a, stageStart_zero,
          momStepRatio_zero (hη_pos_all 0 (by omega)).ne']; exact hs_ge1
      | succ t' =>
        have ha_pos : 0 < a := by
          have : 0 < S t' := hband.2.1 t' (by omega)
          have : stageStart S (t' + 1) = stageStart S t' + S t' := stageStart_succ S t'
          omega
        obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
        rw [hp, momStepRatio_succ, div_le_iff₀ (hη_pos_all p (by omega))]
        have hp_in : stageStart S t' ≤ p ∧ p < stageStart S (t' + 1) := by
          have : stageStart S (t' + 1) = stageStart S t' + S t' := stageStart_succ S t'
          have : 0 < S t' := hband.2.1 t' (by omega)
          omega
        have h1 : η (p + 1) ≤ ηMax (t' + 1) := (hband.2.2.2.1 (t' + 1) ht (p + 1)
          (by omega) (by omega)).2
        have h2 : ηMax (t' + 1) ≤ ηMax t' := (hband.2.2.2.2.2.1 t' ht).2
        have h3 : ηMax t' ≤ s * ηMin t' := hs_le t' (by omega)
        have h4 : ηMin t' ≤ η p := (hband.2.2.2.1 t' (by omega) p hp_in.1 hp_in.2).1
        nlinarith
    have hWa1 : ∫ ω, momLyapunovDecay f xStar x₀ g η β (a + 1) ω ∂μ ≤ M₁ := by
      have hj := momLyapunovDecay_one_step_jump (k := a) (ηMax := ηMax 0) (s := s) hsmooth hmin
        horacle hx₀_meas hx₀_L2 hβ0 hβ1 (hprev_pos_all a (by omega)) (hη_pos_all a (by omega))
        (hη_le0_all a (by omega)) hτ_a (momPrevStepProd_nonneg hT_pos hη_pos_all (by omega))
      exact (hj.trans (by nlinarith)).trans (le_max_right _ _)
    have hstep_dec_in : ∀ k, a + 1 ≤ k → k < b → η k ≤ momPrevStep η k := fun k hk1 hkb ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [momPrevStep_succ]; exact hband.2.2.2.2.1 t ht j (by omega) hkb
    have hjump1 : ∀ k B, a + 1 ≤ k → k < b →
        ∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ ≤ B →
        ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
          momJumpCoeff L ρ β (ηMax 0) 1 * B + momJumpNoise σ β (ηMax 0) := fun k B hk1 hkb hBk ↦ by
      have hj := momLyapunovDecay_one_step_jump (k := k) (ηMax := ηMax 0) (s := 1) hsmooth hmin
        horacle hx₀_meas hx₀_L2 hβ0 hβ1 (hprev_pos_all k (by omega)) (hη_pos_all k (by omega))
        (hη_le0_all k (by omega))
        ((div_le_one (hprev_pos_all k (by omega))).mpr (hstep_dec_in k hk1 hkb))
        (momPrevStepProd_nonneg hT_pos hη_pos_all (by omega))
      nlinarith
    obtain ⟨b', m, hb_le, hb'_le, hm_lo, hm_hi, hprod_in, hsum_in, hdrift_in⟩ := hmode t ht
    intro n hna hnb
    change ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ M₅
    by_cases hna0 : n = a
    · subst hna0
      exact hMa.trans ((le_max_left _ _).trans (hM12.trans (hM23.trans (hM34.trans hM45))))
    · by_cases hna1 : n = a + 1
      · subst hna1; exact hWa1.trans (hM12.trans (hM23.trans (hM34.trans hM45)))
      · have hab2 : a + 2 ≤ b := by omega
        have hWa2 : ∫ ω, momLyapunovDecay f xStar x₀ g η β (a + 2) ω ∂μ ≤ M₂ :=
          (hjump1 (a + 1) M₁ le_rfl (by omega) hWa1).trans (le_max_right _ _)
        by_cases hna2 : n = a + 2
        · subst hna2; exact hWa2.trans (hM23.trans (hM34.trans hM45))
        · by_cases hb'2 : b' ≤ a + 2
          · have hnb3 : n = a + 3 := by omega
            subst hnb3
            exact (hjump1 (a + 2) M₄ (by omega) (by omega)
              (hWa2.trans (hM23.trans hM34))).trans (le_max_right _ _)
          · push Not at hb'2
            have hm_ge : a + 2 ≤ m := by omega
            have hpre : ∀ q, a + 2 ≤ q → q ≤ m →
                ∫ ω, momLyapunovDecay f xStar x₀ g η β q ω ∂μ ≤ M₃ := by
              have htail := momLyapunovDecay_tail_bound (k₁ := a + 2) (K := m) (ηMax := ηMax 0)
                (ηLo := ηMin t) (ηHi := ηMax t) (sumBound := sumBound) hL hsmooth hmin hdiss
                horacle hx₀_meas hx₀_L2 hβ0 hβ1 hηMax0_pos.le (hband.2.2.1 t ht)
                ((hband.2.2.2.1 t ht a le_rfl hab).1.trans (hband.2.2.2.1 t ht a le_rfl hab).2) hSb
                (by rw [momPrevStep_succ]; exact (hband.2.2.2.1 t ht (a +
                  1) (by omega) (by omega)).2)
                (momPrevStepProd_nonneg hT_pos hη_pos_all (by omega))
                (fun k _ hk ↦ hprev_pos_all k (by omega)) (fun k _ hk ↦ hη_pos_all k (by omega))
                (fun k hk1 hk ↦ hstep_dec_in k (by omega) (by omega))
                (fun k _ hk ↦ hη_le0_all k (by omega))
                (fun k _ hk ↦ (hη_le0_all k (by omega)).trans hηMax0_ub)
                (fun k hk1 hk ↦ (hband.2.2.2.1 t ht k (by omega) (by omega)).1)
                (fun k hk1 hk ↦ hprod_in k hk1 (by omega)) hsum_in
              have hpow := Real.rpow_le_rpow
                (div_nonneg ((hband.2.2.1 t ht).le.trans
                  ((hband.2.2.2.1 t ht a le_rfl hab).1.trans (hband.2.2.2.1 t ht a le_rfl hab).2))
                  (hband.2.2.1 t ht).le)
                ((div_le_iff₀ (hband.2.2.1 t ht)).mpr (hs_le t ht)) (momStateCoeff_pos β).le
              have hW2_nn := momLyapunovDecay_nonneg (n := a + 2) hsmooth hmin hx₀_meas hx₀_L2
                horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1
                (momPrevStepProd_nonneg hT_pos hη_pos_all (by omega))
              have hC₀ : 0 ≤ momDriftNoise L θ₁ θ₂ R σ β (ηMax 0) :=
                momDriftNoise_nonneg hL.le hθ₁ hηMax0_pos.le
              intro q hq1 hq2
              exact ((htail q hq1 hq2).trans (mul_le_mul hpow (add_le_add hWa2 le_rfl)
                (by positivity) (by positivity))).trans (le_max_right _ _)
            have hsuf : ∀ q, m ≤ q → q ≤ b' →
                ∫ ω, momLyapunovDecay f xStar x₀ g η β q ω ∂μ ≤ M₄ := by
              exact momLyapunovDecay_uniform_bound (k₀ := m) (K := b') (ηMax := ηMax 0) (cθ := 1)
                (M := M₄) hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 one_pos
                hηMax0_pos.le (fun k _ hk ↦ hprev_pos_all k (by omega))
                (fun k _ hk ↦ hη_pos_all k (by omega))
                (fun k hk1 hk ↦ hstep_dec_in k (by omega) (by omega))
                (fun k _ hk ↦ hη_le0_all k (by omega))
                (fun k _ hk ↦ (hη_le0_all k (by omega)).trans hηMax0_ub)
                (fun k hk1 hk ↦ hprod_in k (by omega) hk) hdrift_in
                ((hpre m hm_ge le_rfl).trans hM34)
                (fun hm_lt ↦ (hjump1 m M₃ (by omega) (by omega) (hpre m hm_ge le_rfl)).trans
                  ((le_max_left _ _).trans (le_max_right _ _)))
                ((le_max_right _ _).trans (le_max_right _ _))
            by_cases hnm : n ≤ m
            · exact (hpre n (by omega) hnm).trans (hM34.trans hM45)
            · by_cases hnb' : n ≤ b'
              · exact (hsuf n (by omega) hnb').trans hM45
              · have hnb_eq : n = b' + 1 := by omega
                subst hnb_eq
                exact (hjump1 b' M₄ (by omega) (by omega) (hsuf b' hm_hi le_rfl)).trans
                  (le_max_right _ _)
  -- Induct across the N stages
  have hind : ∀ t ≤ N, ∀ n ≤ stageStart S t,
      ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤
        step^[t] (momInitBound L β (ηMax 0) M₀) := by
    intro t
    induction t with
    | zero =>
      intro _ n hn; have hn0 : n = 0 := by simpa [stageStart_zero] using hn
      subst hn0; simp only [Function.iterate_zero, id_eq]
      exact integral_momLyapunovDecay_zero_le hsmooth hmin hx₀_meas hx₀_L2
        horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 (hη_pos_all 0 (by omega))
        (hη_le0_all 0 (by omega)) le_rfl
    | succ k ih =>
      intro hkN n hn
      rw [Function.iterate_succ_apply']
      by_cases hnk : n ≤ stageStart S k
      · exact (ih (by omega) n hnk).trans (hstep_ge _)
      · exact hstage k (by omega) (step^[k] (momInitBound L β (ηMax 0) M₀))
          (ih (by omega) (stageStart S k) le_rfl) n (by omega) hn
  intro n hn
  exact extract_pair_from_lyapunov hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g hβ0 hβ1 (momPrevStepProd_nonneg hT_pos hη_pos_all hn) (hind N le_rfl n hn)

/-- Concrete instantiation of `thm_mom_band` for stage-wise constant (step-decay) step-sizes
(`main_extension.tex:1214`). -/
theorem thm_mom_band_step_decay {L θ₁ θ₂ R ρ σ β s : ℝ} {N : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hband : IsStageBandwidthStep η S ηMin ηMax N)
    (hs0 : 0 < s) (hs_le : ∀ t < N, ηMax t ≤ s * ηMin t)
    (hηMax0_ub : ηMax 0 ≤ momStepUB L θ₁ ρ β)
    (hconst : ∀ t < N, ∀ k, stageStart S t ≤ k → k < stageStart S (t + 1) → η k = ηMin t) :
    ∀ n ≤ stageStart S N,
      (∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s 0 N (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s 0 N (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  refine thm_mom_band hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 hband hs0 hs_le
    hηMax0_ub le_rfl (fun t ht ↦ ?_)
  set a := stageStart S t; set b := stageStart S (t + 1)
  refine ⟨b, min (a + 2) b, by omega, le_rfl, le_rfl, min_le_right _ _, ?_, ?_, ?_⟩
  · intro k hk1 hkb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_succ, momStepRatio_succ,
      hconst t ht (p + 2) (by omega) hkb, hconst t ht (p + 1) (by omega) (by omega),
      hconst t ht p (by omega) (by omega)]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · intro k hk1 hkb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [momStepRatio_succ, hconst t ht (m + 1) (by omega) hkb,
      hconst t ht m (by omega) (by omega), div_self (hband.2.2.1 t ht).ne', sub_self, sub_zero]
    linarith [mul_pos hdiss.pos_θ₁ (hband.2.2.1 t ht)]

private lemma isBandwidthStageMode_poly {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ}
    {θ₁ s r : ℝ} {N : ℕ} (hθ₁ : 0 < θ₁) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hband : IsStageBandwidthStep η S ηMin ηMax N) (hs_le : ∀ t < N, ηMax t ≤ s * ηMin t)
    (hpoly : ∀ t < N, ∀ i < S t, η (stageStart S t + i) = polyStep (ηMax t) r i) :
    IsBandwidthStageMode η S θ₁ (2 * s / θ₁) N := by
  intro t ht
  set a := stageStart S t; set b := stageStart S (t + 1)
  have hb_eq : b = a + S t := stageStart_succ S t
  have hSt_pos : 1 ≤ S t := hband.2.1 t ht; have hηMin_pos : 0 < ηMin t := hband.2.2.1 t ht
  have hηMax_pos : 0 < ηMax t := hηMin_pos.trans_le
    ((hband.2.2.2.1 t ht a le_rfl (by omega)).1.trans (hband.2.2.2.1 t ht a le_rfl (by omega)).2)
  set i₀ := Nat.ceil (2 / (θ₁ * ηMin t)); set m := min b (max (a + 2) (a + i₀))
  refine ⟨b, m, by omega, le_rfl, by omega, min_le_left _ _, ?_, ?_, ?_⟩
  · intro k hk1 hkb
    set i := k - a; have hpd := polyStep_prod_dec hηMax_pos hr0 i
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [show k = (a + (q + 1)) + 1 by omega, momPrevStepProd_succ, momPrevStepProd_succ,
      momStepRatio_succ, show a + (q + 1) = (a + q) + 1 by omega, momStepRatio_succ,
      show a + q + 1 + 1 = a + (q + 2) by omega, show a + q + 1 = a + (q + 1) by omega,
      hpoly t ht (q + 2) (by omega), hpoly t ht (q + 1) (by omega), hpoly t ht q (by omega)]
    simpa only [hj, hq, momPrevStepProd_succ, momStepRatio_succ] using hpd
  · have hlen : ((m - (a + 2) : ℕ) : ℝ) ≤ 2 / (θ₁ * ηMin t) := by
      by_cases hi : i₀ ≤ 2
      · have : m - (a + 2) = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
      · have h2 : ((i₀ - 1 : ℕ) : ℝ) < 2 / (θ₁ * ηMin t) := by
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 / (θ₁ * ηMin t) by positivity)
          have hcast : ((i₀ - 1 : ℕ) : ℝ) + 1 = (i₀ : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
          linarith
        have h3 : ((m - (a + 2) : ℕ) : ℝ) ≤ ((i₀ - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m - (a + 2) ≤ i₀ - 1)
        linarith
    have hsum_le : ∑ k ∈ Finset.Ico (a + 2) m, η k ≤ ∑ _k ∈ Finset.Ico (a + 2) m, ηMax t :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk1 := (Finset.mem_Ico.mp hk).1; have hk2 := (Finset.mem_Ico.mp hk).2
        exact (hband.2.2.2.1 t ht k (by omega) (by omega)).2
    calc ∑ k ∈ Finset.Ico (a + 2) m, η k ≤ ∑ _k ∈ Finset.Ico (a + 2) m, ηMax t := hsum_le
      _ = ((m - (a + 2) : ℕ) : ℝ) * ηMax t := by simp [Nat.card_Ico]
      _ ≤ (2 / (θ₁ * ηMin t)) * (s * ηMin t) :=
          mul_le_mul hlen (hs_le t ht) hηMax_pos.le (by positivity)
      _ = 2 * s / θ₁ := by field_simp [hθ₁.ne', hηMin_pos.ne']
  · intro k hkm hkb
    set i := k - a; have hk_eq : k = (a + (i - 1)) + 1 := by omega
    rw [hk_eq, momStepRatio_succ, show a + (i - 1) + 1 = a + i by omega,
      hpoly t ht i (by omega), hpoly t ht (i - 1) (by omega), polyStep_def, polyStep_def]
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast]
    have hratio : (ηMax t / ((i : ℝ) + 1) ^ r) / (ηMax t / (i : ℝ) ^ r) =
        ((i : ℝ) / ((i : ℝ) + 1)) ^ r := by
      rw [Real.div_rpow hi_pos.le (by positivity) r]
      field_simp [hηMax_pos.ne', (Real.rpow_pos_of_pos hi_pos r).ne',
        (Real.rpow_pos_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity) r).ne']
    have hbern : (i : ℝ) / ((i : ℝ) + 1) ≤ ((i : ℝ) / ((i : ℝ) + 1)) ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (div_pos hi_pos (by positivity)) ((div_le_one (by positivity)).mpr (by linarith)) hr1
    have h1τ : 1 - ((i : ℝ) / ((i : ℝ) + 1)) ^ r ≤ 1 / ((i : ℝ) + 1) := by
      rw [show (1 : ℝ) / ((i : ℝ) + 1) = 1 - (i : ℝ) / ((i : ℝ) + 1) by
        field_simp [(show (i : ℝ) + 1 ≠ 0 by positivity)]; ring]
      linarith
    have hi_ge : 2 / (θ₁ * ηMin t) ≤ (i : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show i₀ ≤ i + 1 by omega))
    have hbd : 1 / ((i : ℝ) + 1) ≤ θ₁ * ηMin t / 2 := by
      rw [div_le_iff₀ (show (0 : ℝ) < (i : ℝ) + 1 by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hi_ge (show 0 ≤ θ₁ * ηMin t by positivity)
      rw [mul_div_cancel₀ _ (mul_ne_zero hθ₁.ne' hηMin_pos.ne')] at h1; linarith
    have hη_ge : ηMin t ≤ ηMax t / ((i : ℝ) + 1) ^ r := by
      rw [← polyStep_def, ← hpoly t ht i (by omega)]
      exact (hband.2.2.2.1 t ht (a + i) (by omega) (by omega)).1
    rw [hratio]; nlinarith

/-- Concrete instantiation of `thm_mom_band` for stage-wise polynomial decay
(`main_extension.tex:1243`). -/
theorem thm_mom_band_poly {L θ₁ θ₂ R ρ σ β s r : ℝ} {N : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hband : IsStageBandwidthStep η S ηMin ηMax N)
    (hs0 : 0 < s) (hs_le : ∀ t < N, ηMax t ≤ s * ηMin t)
    (hηMax0_ub : ηMax 0 ≤ momStepUB L θ₁ ρ β)
    (hpoly : ∀ t < N, ∀ i < S t, η (stageStart S t + i) = polyStep (ηMax t) r i) :
    ∀ n ≤ stageStart S N,
      (∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s (2 * s / θ₁) N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s (2 * s / θ₁) N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) :=
  thm_mom_band hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 hband hs0 hs_le
    hηMax0_ub (div_nonneg (by positivity) hdiss.pos_θ₁.le)
    (isBandwidthStageMode_poly hdiss.pos_θ₁ hr0 hr1 hband hs_le hpoly)

/-- Concrete instantiation of `thm_mom_band` for stage-wise linear decay
(`main_extension.tex:1243`). -/
theorem thm_mom_band_linear {L θ₁ θ₂ R ρ σ β s : ℝ} {N : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hband : IsStageBandwidthStep η S ηMin ηMax N)
    (hs0 : 0 < s) (hs_le : ∀ t < N, ηMax t ≤ s * ηMin t)
    (hηMax0_ub : ηMax 0 ≤ momStepUB L θ₁ ρ β)
    (hlin : ∀ t < N, 2 ≤ S t ∧ ∀ i < S t,
      η (stageStart S t + i) = linearStep (ηMax t) (ηMin t * Real.sqrt (S t)) (S t) i) :
    ∀ n ≤ stageStart S N,
      (∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s (2 * s ^ 2 / θ₁) N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s (2 * s ^ 2 / θ₁) N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  have hθ₁ := hdiss.pos_θ₁
  refine thm_mom_band hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 hband hs0 hs_le
    hηMax0_ub (by positivity) (fun t ht ↦ ?_)
  set a := stageStart S t; set b := stageStart S (t + 1)
  have hb_eq : b = a + S t := stageStart_succ S t
  have hSt2 : 2 ≤ S t := (hlin t ht).1
  have hSt_pos : (0 : ℝ) < S t := by positivity
  have hSt1_pos : (0 : ℝ) < (S t : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ S t := by exact_mod_cast hSt2
    linarith
  have hηMin_pos : 0 < ηMin t := hband.2.2.1 t ht
  have hηMin_le : ηMin t ≤ ηMax t := (hband.2.2.2.1 t ht a le_rfl (by omega)).1.trans
    (hband.2.2.2.1 t ht a le_rfl (by omega)).2
  set Bt := (ηMax t - ηMin t) / ((S t : ℝ) - 1)
  have hBt_nn : 0 ≤ Bt := div_nonneg (sub_nonneg.mpr hηMin_le) hSt1_pos.le
  have hη_sub : ∀ i < S t, η (a + i) = ηMax t - Bt * (i : ℝ) := fun i hi ↦ by
    rw [(hlin t ht).2 i hi, linearStep_eq_sub hSt2 i,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hSt_pos).ne']
  have hprod_in : ∀ k, a + 2 ≤ k → k < b → momPrevStepProd η (k + 1) ≤ momPrevStepProd η k := by
    intro k hk1 hkb
    set i := k - a
    rw [show k = (a + (i - 1)) + 1 by omega, momPrevStepProd_succ, momPrevStepProd_succ,
      momStepRatio_succ, show a + (i - 1) = (a + (i - 2)) + 1 by omega,
      momStepRatio_succ, show a + (i - 2) + 1 + 1 = a + i by omega,
      show a + (i - 2) + 1 = a + (i - 1) by omega]
    have hi_cast1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      exact_mod_cast (by omega : i - 1 + 1 = i)
    have hi_cast2 : ((i - 2 : ℕ) : ℝ) + 1 = ((i - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i - 2 + 1 = i - 1)
    exact linear_prod_dec_step
      (hηMin_pos.trans_le (hband.2.2.2.1 t ht (a + (i - 2)) (by omega) (by omega)).1)
      (hηMin_pos.trans_le (hband.2.2.2.1 t ht (a + (i - 1)) (by omega) (by omega)).1)
      (hηMin_pos.trans_le (hband.2.2.2.1 t ht (a + i) (by omega) (by omega)).1) hBt_nn
      (by rw [hη_sub i (by omega), hη_sub (i - 1) (by omega), ← hi_cast1]; ring)
      (by rw [hη_sub (i - 2) (by omega), hη_sub (i - 1) (by omega), ← hi_cast2]; ring)
  by_cases hcase : Bt / ηMin t ≤ θ₁ * ηMin t / 2
  · refine ⟨b, min (a + 2) b, by omega, le_rfl, le_rfl, min_le_right _ _, hprod_in,
      by rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity, ?_⟩
    intro k hk1 hkb
    set i := k - a
    have hk_eq : k = (a + (i - 1)) + 1 := by omega
    rw [hk_eq, momStepRatio_succ, show a + (i - 1) + 1 = a + i by omega,
      one_sub_div (hηMin_pos.trans_le (hband.2.2.2.1 t ht (a +
        (i - 1)) (by omega) (by omega)).1).ne',
      show η (a + (i - 1)) - η (a + i) = Bt by
        rw [hη_sub (i - 1) (by omega), hη_sub i (by omega), Nat.cast_sub (by omega),
          Nat.cast_one]; ring]
    have hdiv : Bt / η (a + (i - 1)) ≤ Bt / ηMin t :=
      div_le_div_of_nonneg_left hBt_nn hηMin_pos
        (hband.2.2.2.1 t ht (a + (i - 1)) (by omega) (by omega)).1
    have hge := (hband.2.2.2.1 t ht (a + i) (by omega) (by omega)).1
    nlinarith
  · push Not at hcase
    refine ⟨b, b, by omega, le_rfl, min_le_right _ _, le_rfl, hprod_in, ?_, fun _ h1 h2 ↦ by omega⟩
    have hS1_lt : (S t : ℝ) - 1 ≤ 2 * s / (θ₁ * ηMin t) := by
      have h1 : θ₁ * ηMin t ^ 2 / 2 < Bt := by
        have := mul_lt_mul_of_pos_right hcase hηMin_pos
        rwa [div_mul_cancel₀ _ hηMin_pos.ne', show θ₁ * ηMin t / 2 * ηMin t =
          θ₁ * ηMin t ^ 2 / 2 by ring] at this
      have h2 : θ₁ * ηMin t ^ 2 / 2 * ((S t : ℝ) - 1) ≤ ηMax t := by
        have := mul_le_mul_of_nonneg_right h1.le hSt1_pos.le
        rw [show Bt * ((S t : ℝ) - 1) = ηMax t - ηMin t from div_mul_cancel₀ _ hSt1_pos.ne'] at this
        linarith
      have h3 : θ₁ * ηMin t ^ 2 / 2 * ((S t : ℝ) - 1) ≤ s * ηMin t := h2.trans (hs_le t ht)
      rw [le_div_iff₀ (mul_pos hθ₁ hηMin_pos)]
      have h4 : (S t : ℝ) - 1 ≤ 2 * s / (θ₁ * ηMin t) := by
        rw [le_div_iff₀ (mul_pos hθ₁ hηMin_pos)]; nlinarith
      exact (le_div_iff₀ (mul_pos hθ₁ hηMin_pos)).mp h4
    have hcard : ((b - (a + 2) : ℕ) : ℝ) ≤ (S t : ℝ) - 1 := by
      have : b - (a + 2) ≤ S t - 1 := by omega
      have hcast : ((S t - 1 : ℕ) : ℝ) = (S t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact (Nat.cast_le.mpr this).trans_eq hcast
    have hsum_le : ∑ k ∈ Finset.Ico (a + 2) b, η k ≤ ∑ _k ∈ Finset.Ico (a + 2) b, ηMax t :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk1 := (Finset.mem_Ico.mp hk).1; have hk2 := (Finset.mem_Ico.mp hk).2
        exact (hband.2.2.2.1 t ht k (by omega) hk2).2
    calc ∑ k ∈ Finset.Ico (a + 2) b, η k ≤ ∑ _k ∈ Finset.Ico (a + 2) b, ηMax t := hsum_le
      _ = ((b - (a + 2) : ℕ) : ℝ) * ηMax t := by simp [Nat.card_Ico]
      _ ≤ (2 * s / (θ₁ * ηMin t)) * (s * ηMin t) :=
          mul_le_mul (hcard.trans hS1_lt) (hs_le t ht)
            (hηMin_pos.trans_le hηMin_le).le (by positivity)
      _ = 2 * s ^ 2 / θ₁ := by field_simp [hθ₁.ne', hηMin_pos.ne']

/-- Concrete instantiation of `thm_mom_band` for stage-wise cosine decay
(`main_extension.tex:1259`). -/
theorem thm_mom_band_cosine {L θ₁ θ₂ R ρ σ β s : ℝ} {N : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hband : IsStageBandwidthStep η S ηMin ηMax N)
    (hs0 : 0 < s) (hs_le : ∀ t < N, ηMax t ≤ s * ηMin t)
    (hηMax0_ub : ηMax 0 ≤ momStepUB L θ₁ ρ β)
    (hcos : ∀ t < N, 2 ≤ S t ∧ ∀ i < S t,
      η (stageStart S t + i) =
        cosineStep ((ηMax t + ηMin t) / 2) ((ηMax t - ηMin t) / 2) (S t) i) :
    ∀ n ≤ stageStart S N,
      (∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s (s ^ 2 * Real.pi / θ₁) N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momBandBound L θ₁ θ₂ R ρ σ β (ηMax 0) s (s ^ 2 * Real.pi / θ₁) N
            (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  have hθ₁ := hdiss.pos_θ₁
  refine thm_mom_band hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 hband hs0 hs_le
    hηMax0_ub (by positivity) (fun t ht ↦ ?_)
  set a := stageStart S t; set b := stageStart S (t + 1)
  have hb_eq : b = a + S t := stageStart_succ S t
  have hSt2 : 2 ≤ S t := (hcos t ht).1
  have hSt_pos : (0 : ℝ) < S t := by positivity
  have hηMin_pos : 0 < ηMin t := hband.2.2.1 t ht
  have hηMin_le : ηMin t ≤ ηMax t := (hband.2.2.2.1 t ht a le_rfl (by omega)).1.trans
    (hband.2.2.2.1 t ht a le_rfl (by omega)).2
  set At := (ηMax t + ηMin t) / 2; set Bt := (ηMax t - ηMin t) / 2
  have hBt_nn : 0 ≤ Bt := by simp only [Bt]; linarith
  have hprod_in : ∀ k, a + 2 ≤ k → k < b - 1 →
      momPrevStepProd η (k + 1) ≤ momPrevStepProd η k := by
    intro k hk1 hkb
    set i := k - a
    have hpd := cosineStep_prod_dec (A := At) (B := Bt) hBt_nn (by simp only [At, Bt]; linarith)
      hSt2 (show i + 1 < S t by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [show k = (a + (q + 1)) + 1 by omega, momPrevStepProd_succ, momPrevStepProd_succ,
      momStepRatio_succ, show a + (q + 1) = (a + q) + 1 by omega, momStepRatio_succ,
      show a + q + 1 + 1 = a + (q + 2) by omega, show a + q + 1 = a + (q + 1) by omega,
      (hcos t ht).2 (q + 2) (by omega), (hcos t ht).2 (q + 1) (by omega),
      (hcos t ht).2 q (by omega)]
    simpa only [hj, hq, momPrevStepProd_succ, momStepRatio_succ] using hpd
  by_cases hcase : s * Real.pi / (2 * (S t : ℝ)) ≤ θ₁ * ηMin t / 2
  · refine ⟨b - 1, min (a + 2) (b - 1), by omega, by omega, le_rfl, min_le_right _ _, hprod_in,
      by rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity, ?_⟩
    intro k hk1 hkb
    set i := k - a
    rw [show k = (a + (i - 1)) + 1 by omega, momStepRatio_succ,
      show a + (i - 1) + 1 = a + i by omega,
      one_sub_div (hηMin_pos.trans_le (hband.2.2.2.1 t ht (a +
        (i - 1)) (by omega) (by omega)).1).ne']
    have hdiff : η (a + (i - 1)) - η (a + i) ≤ Bt * Real.pi / (S t : ℝ) := by
      rw [(hcos t ht).2 (i - 1) (by omega), (hcos t ht).2 i (by omega),
        cosineStep_def, cosineStep_def]
      have hsub := Real.cos_sub_cos ((((i - 1 : ℕ) : ℝ) + 1) * Real.pi / (S t : ℝ))
        (((i : ℝ) + 1) * Real.pi / (S t : ℝ))
      have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hcast] at hsub ⊢
      have harg2 : ((i : ℝ) * Real.pi / (S t : ℝ) - ((i : ℝ) + 1) * Real.pi / (S t : ℝ)) / 2 =
          -(Real.pi / (2 * (S t : ℝ))) := by field_simp [hSt_pos.ne']; ring
      rw [harg2, Real.sin_neg] at hsub
      have hs1 := Real.sin_le (show 0 ≤ Real.pi / (2 * (S t : ℝ)) by positivity)
      have hs1_nn : 0 ≤ Real.sin (Real.pi / (2 * (S t : ℝ))) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        rw [div_le_iff₀ (by positivity)]
        have hSt2' : (2 : ℝ) ≤ S t := by exact_mod_cast hSt2
        nlinarith [Real.pi_pos]
      have hs2 := Real.sin_le_one (((i : ℝ) * Real.pi / (S t : ℝ) + ((i : ℝ) +
        1) * Real.pi / (S t : ℝ)) / 2)
      have hprod_le : Real.sin (((i : ℝ) * Real.pi / (S t : ℝ) + ((i : ℝ) +
        1) * Real.pi / (S t : ℝ)) / 2) *
          Real.sin (Real.pi / (2 * (S t : ℝ))) ≤ Real.pi / (2 * (S t : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hs2 hs1_nn]
      have hid : At + Bt * Real.cos ((i : ℝ) * Real.pi / (S t : ℝ)) -
          (At + Bt * Real.cos (((i : ℝ) + 1) * Real.pi / (S t : ℝ))) =
          2 * Bt * (Real.sin (((i : ℝ) * Real.pi / (S t : ℝ) + ((i : ℝ) +
            1) * Real.pi / (S t : ℝ)) / 2) *
            Real.sin (Real.pi / (2 * (S t : ℝ)))) := by linear_combination Bt * hsub
      have hmul := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 2 * Bt by positivity)
      change At + Bt * Real.cos ((i : ℝ) * Real.pi / (S t : ℝ)) -
        (At + Bt * Real.cos (((i : ℝ) + 1) * Real.pi / (S t : ℝ))) ≤ Bt * Real.pi / (S t : ℝ)
      linarith [show 2 * Bt * (Real.pi / (2 * (S t : ℝ))) = Bt * Real.pi / (S t : ℝ) by ring]
    have hdiv : (η (a + (i - 1)) - η (a + i)) / η (a + (i - 1)) ≤
      s * Real.pi / (2 * (S t : ℝ)) := by
      have h1 : (η (a + (i - 1)) - η (a + i)) / η (a + (i - 1)) ≤
        (Bt * Real.pi / (S t : ℝ)) / ηMin t :=
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (by
          have := hband.2.2.2.2.1 t ht (a + (i - 1)) (by omega) (by omega)
          rwa [show a + (i - 1) + 1 = a + i by omega] at this)) hηMin_pos
          (hband.2.2.2.1 t ht (a + (i - 1)) (by omega) (by omega)).1).trans
          (div_le_div_of_nonneg_right hdiff hηMin_pos.le)
      have h2 : Bt * Real.pi / (S t : ℝ) / ηMin t ≤ s * Real.pi / (2 * (S t : ℝ)) := by
        rw [div_div, div_le_div_iff₀ (mul_pos hSt_pos hηMin_pos) (by positivity)]
        have h2B : 2 * Bt ≤ s * ηMin t := by simp only [Bt]; linarith [hs_le t ht]
        have hmul := mul_le_mul_of_nonneg_right h2B (mul_pos hSt_pos Real.pi_pos).le
        linarith
      exact h1.trans h2
    have hge := (hband.2.2.2.1 t ht (a + i) (by omega) (by omega)).1
    nlinarith
  · push Not at hcase
    refine ⟨b - 1, b - 1, by omega, by omega, min_le_right _ _, le_rfl, hprod_in, ?_,
      fun _ h1 h2 ↦ by omega⟩
    have hS_lt : (S t : ℝ) ≤ s * Real.pi / (θ₁ * ηMin t) := by
      rw [le_div_iff₀ (mul_pos hθ₁ hηMin_pos)]
      have h1 := mul_lt_mul_of_pos_right hcase (show 0 < 2 * (S t : ℝ) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
    have hcard : ((b - 1 - (a + 2) : ℕ) : ℝ) ≤ (S t : ℝ) := by
      exact_mod_cast (by omega : b - 1 - (a + 2) ≤ S t)
    have hsum_le : ∑ k ∈ Finset.Ico (a + 2) (b - 1), η k ≤
        ∑ _k ∈ Finset.Ico (a + 2) (b - 1), ηMax t :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk1 := (Finset.mem_Ico.mp hk).1; have hk2 := (Finset.mem_Ico.mp hk).2
        exact (hband.2.2.2.1 t ht k (by omega) (by omega)).2
    calc ∑ k ∈ Finset.Ico (a + 2) (b - 1), η k
        ≤ ∑ _k ∈ Finset.Ico (a + 2) (b - 1), ηMax t := hsum_le
      _ = ((b - 1 - (a + 2) : ℕ) : ℝ) * ηMax t := by simp [Nat.card_Ico]
      _ ≤ (s * Real.pi / (θ₁ * ηMin t)) * (s * ηMin t) :=
          mul_le_mul (hcard.trans hS_lt) (hs_le t ht)
            (hηMin_pos.trans_le hηMin_le).le (by positivity)
      _ = s ^ 2 * Real.pi / θ₁ := by field_simp [hθ₁.ne', hηMin_pos.ne']

end Bandwidth

/-! ### Unconditional non-degenerate stochastic-oracle witness -/

section NonVacuity

private def witnessState (η : ℕ → ℝ) : ℕ → Bool → ℝ × ℝ
  | 0 => fun _ ↦ (1, 0)
  | k + 1 => fun ω ↦
      let gk := if k = 0 then (if ω then (2 : ℝ) else 0) else (witnessState η k ω).1
      let v' := (1 / 2 : ℝ) * (witnessState η k ω).2 + (1 / 2 : ℝ) * gk
      ((witnessState η k ω).1 - η k * v', v')

private def witnessGrad (η : ℕ → ℝ) (k : ℕ) (ω : Bool) : ℝ :=
  if k = 0 then (if ω then 2 else 0) else (witnessState η k ω).1

private lemma witness_iter_eq (η : ℕ → ℝ) (n : ℕ) (ω : Bool) :
    momIterate (fun _ : Bool ↦ (1 : ℝ)) (witnessGrad η) η (1 / 2) n ω = (witnessState η n ω).1 ∧
      momVelocity (witnessGrad η) (1 / 2) n ω = (witnessState η n ω).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · simp only [momIterate_succ, momVelocity_succ, ih.1, ih.2, smul_eq_mul, witnessState,
        witnessGrad]; ring
    · simp only [momVelocity_succ, ih.2, smul_eq_mul, witnessState, witnessGrad]; ring

/-- Unconditional non-degenerate witness on `Ω = Bool`, `E = ℝ`, `f(x) = x^2 / 2` with a genuinely
stochastic gradient (`g 0 false = 0 ≠ 1 = gradf (x₀ false)`), simultaneously instantiating the
standing hypotheses of `thm_mom_const` (`ηConst = 1 / 10`) and `thm_mom_decay_poly` (`η₁ = 2`,
`r = 1`). -/
theorem nonvacuity_mom_quadratic :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let gradf : ℝ → ℝ := fun x ↦ x
    let x₀ : Bool → ℝ := fun _ ↦ 1
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
      { seq := fun n ↦ if n = 0 then ⊥ else inferInstance
        mono' := fun i j hij ↦ by
          by_cases hi : i = 0
          · simp [hi]
          · have hj : j ≠ 0 := by omega
            simp [hi, hj]
        le' := fun n ↦ by by_cases hn : n = 0 <;> simp [hn] }
    let ηc : ℕ → ℝ := fun _ ↦ 1 / 10
    let ηp : ℕ → ℝ := polyStep 2 1
    ∃ gc gp : ℕ → Bool → ℝ,
      IsProbabilityMeasure μ ∧
      IsLSmooth 1 f gradf ∧
      (∀ x, f 0 ≤ f x) ∧
      IsRDissipative gradf 0 1 0 0 ∧
      StronglyMeasurable[ℱ 0] x₀ ∧
      MemLp x₀ 2 μ ∧
      IsStochasticOracle gradf (momIterate x₀ gc ηc (1 / 2)) gc ℱ μ 0 1 ∧
      IsStochasticOracle gradf (momIterate x₀ gp ηp (1 / 2)) gp ℱ μ 0 1 ∧
      (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ momStepUB 1 1 0 (1 / 2)) ∧
      ((2 : ℝ) / 1 ≤ 2) ∧
      gc 0 false ≠ gradf (x₀ false) ∧
      gp 0 false ≠ gradf (x₀ false) := by
  intro f gradf x₀ μ ℱ ηc ηp
  refine ⟨witnessGrad ηc, witnessGrad ηp, ?_⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hsm : ∀ u : Bool → ℝ, StronglyMeasurable u := fun u ↦
    (measurable_of_countable u).stronglyMeasurable
  have hml : ∀ u : Bool → ℝ, MemLp u 2 μ := fun u ↦
    MemLp.of_bound (hsm u).aestronglyMeasurable (|u true| + |u false|)
      (Filter.Eventually.of_forall fun ω ↦ by cases ω <;> simp [Real.norm_eq_abs])
  have hint_μ : ∀ u : Bool → ℝ, ∫ ω, u ω ∂μ = (1 / 2 : ℝ) * u true + (1 / 2 : ℝ) * u false :=
    fun u ↦ by
      have hfin : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
        ⟨by
          rw [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
          simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
          exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)⟩
      have _ := hfin true
      have _ := hfin false
      dsimp only [μ]
      rw [integral_add_measure (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac true)
          (ν := (1 / 2 : ℝ≥0∞) • Measure.dirac false) Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [smul_eq_mul]
  have hsmooth : IsLSmooth 1 f gradf := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [gradf]⟩
    have hd : HasDerivAt f x x := by
      convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1
      · ext y; simp [f, sq]
      · simp
    have heq : innerSL ℝ (gradf x) = ContinuousLinearMap.toSpanSingleton ℝ x := by
      ext; simp [gradf, RCLike.inner_apply]
    rw [heq]; exact hd.hasFDerivAt
  have hmin : ∀ x, f 0 ≤ f x := fun x ↦ by simp only [f, zero_pow two_ne_zero, zero_div]; positivity
  have hdiss : IsRDissipative gradf 0 1 0 0 :=
    ⟨one_pos, le_rfl, le_rfl, fun x _ ↦ by
      simp only [gradf, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        sq_abs]; nlinarith⟩
  have horacle : ∀ η : ℕ → ℝ,
      IsStochasticOracle gradf (momIterate x₀ (witnessGrad η) η (1 / 2))
        (witnessGrad η) ℱ μ 0 1 := by
    intro η
    refine ⟨le_rfl, zero_le_one, fun n ↦ hsm _, fun n ↦ hml _, fun n ↦ ?_, fun n ↦ hml _,
      fun n ↦ ?_, fun n ↦ ?_⟩
    · cases n with
      | zero => change StronglyMeasurable[⊥] _; exact stronglyMeasurable_const
      | succ m => exact hsm _
    · cases n with
      | zero =>
        change μ[witnessGrad η 0 | ⊥] =ᵐ[μ] _
        rw [MeasureTheory.condExp_bot]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        rw [hint_μ]; simp only [witnessGrad, momIterate_zero, x₀, gradf]; norm_num
      | succ m =>
        change μ[witnessGrad η (m + 1) | inferInstance] =ᵐ[μ] _
        rw [condExp_of_stronglyMeasurable le_rfl (hsm _) Integrable.of_finite]
        exact Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [x₀]; rw [(witness_iter_eq η (m + 1) ω).1]; simp [witnessGrad, gradf]
    · cases n with
      | zero =>
        change μ[fun ω ↦ ‖witnessGrad η 0 ω -
          gradf (momIterate x₀ (witnessGrad η) η (1 / 2) 0 ω)‖ ^ 2 | ⊥] ≤ᵐ[μ] _
        rw [MeasureTheory.condExp_bot]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        rw [hint_μ]; simp only [witnessGrad, momIterate_zero, x₀, gradf]; norm_num
      | succ m =>
        change μ[fun ω ↦ ‖witnessGrad η (m + 1) ω -
          gradf (momIterate x₀ (witnessGrad η) η (1 / 2) (m + 1) ω)‖ ^ 2 | inferInstance] ≤ᵐ[μ] _
        rw [condExp_of_stronglyMeasurable le_rfl (hsm _) Integrable.of_finite]
        exact Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [x₀]; rw [(witness_iter_eq η (m + 1) ω).1]; simp [witnessGrad, gradf]
  have hub : (1 / 10 : ℝ) ≤ momStepUB 1 1 0 (1 / 2) := by rw [momStepUB_def]; norm_num
  refine ⟨hprob, hsmooth, hmin, hdiss, stronglyMeasurable_const, memLp_const 1,
    horacle ηc, horacle ηp, ⟨by norm_num, hub⟩, by norm_num, ?_, ?_⟩ <;>
    simp [witnessGrad, gradf, x₀]

end NonVacuity

end Papers.arxiv_2201_10245
