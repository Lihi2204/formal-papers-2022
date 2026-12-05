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

public import Papers.arxiv_2201_10245.SGDMomentumQuadratic

/-!
# Momentum SGD Uniform Boundedness: Core Induction and Constant/Polynomial/Exponential Schedules

Core Lyapunov uniform-boundedness induction, single-step jump bound, decreasing-tail growth
bound, and uniform boundedness theorems for Section 3.3 and Appendix B of Xiaoyu Wang and Mikael
Johansson, *On Uniform Boundedness Properties
of SGD and its Momentum Variants* (`arXiv:2201.10245v1`), lines 485–516 and 890–1172 of
`main_extension.tex`.

## Main results

* `momLyapunovDecay_one_step_jump`: unconditional one-step multiplicative/additive bound on
  `𝔼[W_{k+1}]` for any step `k` with bounded ratio `τ_k ≤ s`.
* `momLyapunovDecay_tail_bound`: growth bound on `𝔼[W_n]` over any decreasing tail `[k₁, K]`.
* `momLyapunovDecay_uniform_bound`, `momLyapunovDecay_standard_bound`: three-case Lyapunov
  uniform-boundedness induction on `[k₀, K]` and `[0, K]`.
* `thm_mom_const` (, L485): constant step-size uniform boundedness.
* `thm_mom_decay_poly`, `thm_mom_decay_exp` (, L507, L510): horizon-
  independent uniform bounds for polynomial and exponential decaying schedules. Linear decay,
  cosine decay, stage-wise bandwidth schedules, and non-vacuity live in
  `SGDMomentumBandwidth.lean`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Explicit closed-form constants for momentum Lyapunov bounds -/

/-- Step-size upper bound shared across Section 3.3 (`thm:mom:const`, `thm:mom:decay`). -/
@[expose] def momStepUB (L θ₁ ρ β : ℝ) : ℝ :=
  min ((1 - β ^ 2) / (β * L * (1 - β + (1 - β)⁻¹)))
    (θ₁ / (2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2))

theorem momStepUB_def (L θ₁ ρ β : ℝ) :
    momStepUB L θ₁ ρ β = min ((1 - β ^ 2) / (β * L * (1 - β + (1 - β)⁻¹)))
      (θ₁ / (2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2)) := rfl

/-- Conversion factor from `𝔼[W_n]` to `𝔼[‖x_n - x*‖^2]`. -/
@[expose] def momStateCoeff (β : ℝ) : ℝ := 1 + β ^ 2 / (1 - β) ^ 2

theorem momStateCoeff_def (β : ℝ) : momStateCoeff β = 1 + β ^ 2 / (1 - β) ^ 2 := rfl

/-- Multiplicative factor in the one-step Lyapunov jump bound for ratio bound `s`. -/
@[expose] def momJumpCoeff (L ρ β ηMax s : ℝ) : ℝ :=
  (2 + momGammaBeta β * ηMax * s * L +
      2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * (ρ + 1) * L ^ 2) * momStateCoeff β +
    2 * (1 + 2 / (1 - β) ^ 2) * (s * β) ^ 2

theorem momJumpCoeff_def (L ρ β ηMax s : ℝ) :
    momJumpCoeff L ρ β ηMax s = (2 + momGammaBeta β * ηMax * s * L +
      2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * (ρ + 1) * L ^ 2) * momStateCoeff β +
      2 * (1 + 2 / (1 - β) ^ 2) * (s * β) ^ 2 := rfl

/-- Additive noise term in the one-step Lyapunov jump bound. -/
@[expose] def momJumpNoise (σ β ηMax : ℝ) : ℝ := 2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * σ ^ 2

theorem momJumpNoise_def (σ β ηMax : ℝ) :
    momJumpNoise σ β ηMax = 2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * σ ^ 2 := rfl

/-- Effective per-step noise constant `C₀` in the momentum Lyapunov drift inequality. -/
@[expose] def momDriftNoise (L θ₁ θ₂ R σ β ηMax : ℝ) : ℝ :=
  2 * max θ₂ ((θ₁ + L) * R ^ 2) + ((1 - β) ^ 2 + 1) * σ ^ 2 * ηMax

theorem momDriftNoise_def (L θ₁ θ₂ R σ β ηMax : ℝ) :
    momDriftNoise L θ₁ θ₂ R σ β ηMax =
      2 * max θ₂ ((θ₁ + L) * R ^ 2) + ((1 - β) ^ 2 + 1) * σ ^ 2 * ηMax := rfl

/-- Interior Lyapunov ceiling in the three-case drift induction with drift coefficient `cθ`. -/
@[expose] def momDriftCeiling (L θ₁ θ₂ R σ β ηMax cθ : ℝ) : ℝ :=
  (2 * (1 + β ^ 2) / (1 - β) ^ 2 + 4 + momGammaBeta β * ηMax * L) *
      (2 * momDriftNoise L θ₁ θ₂ R σ β ηMax / (cθ * θ₁)) +
    momDriftNoise L θ₁ θ₂ R σ β ηMax * ηMax

theorem momDriftCeiling_def (L θ₁ θ₂ R σ β ηMax cθ : ℝ) :
    momDriftCeiling L θ₁ θ₂ R σ β ηMax cθ =
      (2 * (1 + β ^ 2) / (1 - β) ^ 2 + 4 + momGammaBeta β * ηMax * L) *
        (2 * momDriftNoise L θ₁ θ₂ R σ β ηMax / (cθ * θ₁)) +
        momDriftNoise L θ₁ θ₂ R σ β ηMax * ηMax := rfl

/-- Initial Lyapunov bound at `n = 0` from initial second moment `M₀`. -/
@[expose] def momInitBound (L β ηMax M₀ : ℝ) : ℝ := (1 + momGammaBeta β * ηMax * L) * M₀

theorem momInitBound_def (L β ηMax M₀ : ℝ) :
    momInitBound L β ηMax M₀ = (1 + momGammaBeta β * ηMax * L) * M₀ := rfl

/-- Standard uniform Lyapunov bound for schedules satisfying the drift condition from `k₀ = 0`. -/
@[expose] def momStandardBound (L θ₁ θ₂ R ρ σ β ηMax cθ M₀ : ℝ) : ℝ :=
  max (momInitBound L β ηMax M₀)
    (max (momJumpCoeff L ρ β ηMax 1 * momInitBound L β ηMax M₀ + momJumpNoise σ β ηMax)
      (momDriftCeiling L θ₁ θ₂ R σ β ηMax cθ))

theorem momStandardBound_def (L θ₁ θ₂ R ρ σ β ηMax cθ M₀ : ℝ) :
    momStandardBound L θ₁ θ₂ R ρ σ β ηMax cθ M₀ = max (momInitBound L β ηMax M₀)
      (max (momJumpCoeff L ρ β ηMax 1 * momInitBound L β ηMax M₀ + momJumpNoise σ β ηMax)
        (momDriftCeiling L θ₁ θ₂ R σ β ηMax cθ)) := rfl

/-! ### Core Lyapunov extraction, jump, tail, and 3-case drift lemmas -/

section CoreBounds

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_add_sq_le_two (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_sub_sq_le_two (u v : E) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using norm_add_sq_le_two u (-v)

omit [IsProbabilityMeasure μ] in
private lemma integral_mono_add_mul {p q1 q2 : Ω → ℝ} {c1 c2 : ℝ}
    (hp : Integrable p μ) (hq1 : Integrable q1 μ) (hq2 : Integrable q2 μ)
    (hpt : ∀ ω, p ω ≤ c1 * q1 ω + c2 * q2 ω) :
    ∫ ω, p ω ∂μ ≤ c1 * ∫ ω, q1 ω ∂μ + c2 * ∫ ω, q2 ω ∂μ := by
  have h := integral_mono hp ((hq1.const_mul c1).add (hq2.const_mul c2)) hpt
  simpa only [Pi.add_apply, integral_add (hq1.const_mul c1) (hq2.const_mul c2),
    integral_const_mul] using h

/-- Nonnegativity of `momDriftNoise`. -/
theorem momDriftNoise_nonneg {L θ₁ θ₂ R σ β ηMax : ℝ}
    (hL : 0 ≤ L) (hθ₁ : 0 < θ₁) (hηMax : 0 ≤ ηMax) :
    0 ≤ momDriftNoise L θ₁ θ₂ R σ β ηMax := by
  rw [momDriftNoise_def]
  have h2 : 0 ≤ max θ₂ ((θ₁ + L) * R ^ 2) := (by positivity : 0 ≤ (θ₁ + L) * R ^ 2).trans
    (le_max_right _ _)
  positivity

/-- Positivity of `momStateCoeff β`. -/
theorem momStateCoeff_pos (β : ℝ) : 0 < momStateCoeff β := by rw [momStateCoeff_def]; positivity

/-- Nonnegativity of `momJumpCoeff`. -/
theorem momJumpCoeff_nonneg {L ρ β ηMax s : ℝ}
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β < 1) (hηMax : 0 ≤ ηMax) (hs : 0 ≤ s) :
    0 ≤ momJumpCoeff L ρ β ηMax s := by
  have hγ := momGammaBeta_pos hβ0 hβ1; have hsc := momStateCoeff_pos β
  rw [momJumpCoeff_def]; positivity

/-- Nonnegativity of `momJumpNoise`. -/
theorem momJumpNoise_nonneg (σ β ηMax : ℝ) : 0 ≤ momJumpNoise σ β ηMax := by
  rw [momJumpNoise_def]; positivity

omit [CompleteSpace E] in
/-- Nonnegativity of the expected momentum Lyapunov function `momLyapunovDecay`. -/
theorem momLyapunovDecay_nonneg {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hprod : 0 ≤ momPrevStepProd η n) :
    0 ≤ ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ := by
  rw [integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 hg_meas hg_L2 n]
  have h1 : 0 ≤ ∫ ω, ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ ω, ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ ω, (f (momPrevIterate x₀ g η β n ω) - f xStar) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
  have hγ := momGammaBeta_pos hβ0 hβ1; positivity

omit [CompleteSpace E] in
/-- Extracting `𝔼[‖x_n - x*‖^2]` from `𝔼[momLyapunovDecay n]`. -/
theorem integral_norm_sub_xStar_sq_le_lyapunov {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hprod : 0 ≤ momPrevStepProd η n) :
    ∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤
      momStateCoeff β * ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ := by
  have hx_L2 := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 hg_L2 n
  have hp_L2 := prevIterate_memLp (η := η) (β := β) hx₀_L2 hg_L2 n
  have ht_L2 := tildeIterate_memLp (η := η) (β := β) hx₀_L2 hg_L2 n
  have hx_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β n ω - xStar‖ ^ 2) μ :=
    (hx_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have ht_sq : Integrable (fun ω ↦ ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2) μ :=
    (ht_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_sq : Integrable (fun ω ↦
      ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) μ :=
    (hx_L2.sub hp_L2).integrable_norm_pow (by norm_num)
  have h1 := integral_mono_add_mul hx_sq ht_sq hd_sq (c1 := momStateCoeff β) (c2 := momStateCoeff β)
    (fun ω ↦ by
      have h := norm_sub_xStar_sq_le_tilde_add_step (x₀ := x₀) (g := g) (η := η) hβ1.ne xStar n ω
      rw [← momStateCoeff_def] at h; linarith)
  have hsplit := integral_momLyapunovDecay_split (η := η) (β := β) hsmooth hmin hx₀_meas hx₀_L2
    hg_meas hg_L2 n
  have hf_nn : 0 ≤ ∫ ω, (f (momPrevIterate x₀ g η β n ω) - f xStar) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
  have hγ := momGammaBeta_pos hβ0 hβ1; have hsc := (momStateCoeff_pos β).le
  nlinarith [show 0 ≤ 2 * momGammaBeta β * momPrevStepProd η n *
    ∫ ω, (f (momPrevIterate x₀ g η β n ω) - f xStar) ∂μ by positivity]

omit [CompleteSpace E] in
/-- Extracting `𝔼[f(x_n) - f(x*)]` from `𝔼[‖x_n - x*‖^2]` via `L`-smoothness. -/
theorem integral_obj_sub_le_half_L_mul {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ) (n : ℕ) :
    ∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤
      (L / 2) * ∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ := by
  have hadapt := ProbabilityTheory.sgdMomentumIter_stronglyAdapted (η := η) (β := β) hx₀_meas
    hg_meas
  have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 hg_L2
  have hf_int := integrable_obj_sub_of_isLSmooth hsmooth hmin ((hadapt n).mono (ℱ.le n)) (hmem n)
  have hx_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β n ω - xStar‖ ^ 2) μ :=
    ((hmem n).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  rw [← integral_const_mul]
  exact integral_mono hf_int (hx_sq.const_mul (L / 2))
    (fun ω ↦ hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin (fun x _ ↦ hmin x) _)

omit [CompleteSpace E] in
/-- Extracting both `𝔼[‖x_n - x*‖^2]` and `𝔼[f(x_n) - f(x*)]` from a Lyapunov bound `B`. -/
theorem extract_pair_from_lyapunov {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β B : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hprod : 0 ≤ momPrevStepProd η n)
    (hW : ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ B) :
    (∫ ω, ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ ≤ momStateCoeff β * B) ∧
      (∫ ω, (f (momIterate x₀ g η β n ω) - f xStar) ∂μ ≤ (L / 2) * momStateCoeff β * B) := by
  have hE := (integral_norm_sub_xStar_sq_le_lyapunov hsmooth hmin hx₀_meas hx₀_L2 hg_meas hg_L2
    hβ0 hβ1 hprod).trans (mul_le_mul_of_nonneg_left hW (momStateCoeff_pos β).le)
  have hF := (integral_obj_sub_le_half_L_mul (η := η) (β := β) hsmooth hmin hx₀_meas hx₀_L2
    hg_meas hg_L2 n).trans (mul_le_mul_of_nonneg_left hE (by linarith [hsmooth.nonneg]))
  exact ⟨hE, by linarith⟩

omit [CompleteSpace E] in
/-- Initial Lyapunov bound at `n = 0`. -/
theorem integral_momLyapunovDecay_zero_le {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β ηMax M₀ : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη0_pos : 0 < η 0) (hη0_le : η 0 ≤ ηMax)
    (hM₀ : ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ ≤ M₀) :
    ∫ ω, momLyapunovDecay f xStar x₀ g η β 0 ω ∂μ ≤ momInitBound L β ηMax M₀ := by
  rw [integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 hg_meas hg_L2 0]
  have h0_tilde : (fun ω ↦ ‖momTildeIterate x₀ g η β 0 ω - xStar‖ ^ 2) =
      fun ω ↦ ‖x₀ ω - xStar‖ ^ 2 := by ext ω; rw [momTildeIterate_zero x₀ g η hβ1.ne ω]
  have h0_diff : (fun ω ↦ ‖momIterate x₀ g η β 0 ω - momPrevIterate x₀ g η β 0 ω‖ ^ 2) =
      fun _ ↦ 0 := by ext ω; simp
  have hf0 : ∫ ω, (f (momPrevIterate x₀ g η β 0 ω) - f xStar) ∂μ ≤
      (L / 2) * ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := by
    simpa only [momPrevIterate_zero, momIterate_zero] using
      integral_obj_sub_le_half_L_mul (η := η) (β := β) hsmooth hmin hx₀_meas hx₀_L2 hg_meas hg_L2 0
  have hprod0 : momPrevStepProd η 0 = η 0 := by
    rw [momPrevStepProd_zero, momStepRatio_zero hη0_pos.ne', mul_one]
  rw [h0_tilde, h0_diff, integral_zero, add_zero, hprod0, momInitBound_def]
  have hγ := momGammaBeta_pos hβ0 hβ1; have hL := hsmooth.nonneg
  have hf_nn : 0 ≤ ∫ ω, (f (momPrevIterate x₀ g η β 0 ω) - f xStar) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
  have hηMax : 0 ≤ ηMax := hη0_pos.le.trans hη0_le
  have h1 := mul_le_mul (show 2 * momGammaBeta β * η 0 ≤ 2 * momGammaBeta β * ηMax by nlinarith)
    hf0 hf_nn (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hM₀ (show 0 ≤ momGammaBeta β * ηMax * L by positivity)
  linarith

omit [CompleteSpace E] in
/-- Bounding `𝔼[momLyapunovDecay (k + 1)]` when `𝔼[‖x_{k+1} - x*‖^2]` and `𝔼[‖x_k - x*‖^2]`
are both `≤ rSq` and `momPrevStepProd η (k + 1) ≤ ηMax`. -/
theorem integral_momLyapunovDecay_le_of_second_moment_le {L : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β ηMax rSq : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hprod_nn : 0 ≤ momPrevStepProd η (k + 1)) (hprod_le : momPrevStepProd η (k + 1) ≤ ηMax)
    (hE_curr : ∫ ω, ‖momIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2 ∂μ ≤ rSq)
    (hE_prev : ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ ≤ rSq) :
    ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
      (2 * (1 + β ^ 2) / (1 - β) ^ 2 + 4 + momGammaBeta β * ηMax * L) * rSq := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 hg_L2
  have ht_L2 := tildeIterate_memLp (η := η) (β := β) hx₀_L2 hg_L2 (k + 1)
  have hx1_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2) μ :=
    ((hmem (k + 1)).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hx0_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β k ω - xStar‖ ^ 2) μ :=
    ((hmem k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have ht_sq : Integrable (fun ω ↦ ‖momTildeIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2) μ :=
    (ht_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_sq : Integrable (fun ω ↦
      ‖momIterate x₀ g η β (k + 1) ω - momPrevIterate x₀ g η β (k + 1) ω‖ ^ 2) μ :=
    ((hmem (k + 1)).sub (hmem k)).integrable_norm_pow (by norm_num)
  have htilde_int : ∫ ω, ‖momTildeIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (2 * (1 + β ^ 2) / (1 - β) ^ 2) * rSq := by
    have hmono := integral_mono_add_mul ht_sq hx1_sq hx0_sq (c1 := 2 / (1 - β) ^ 2)
      (c2 := 2 * β ^ 2 / (1 - β) ^ 2) (fun ω ↦ by
        have heq : momTildeIterate x₀ g η β (k + 1) ω - xStar =
            (1 - β)⁻¹ • (momIterate x₀ g η β (k + 1) ω - xStar) -
              (β / (1 - β)) • (momIterate x₀ g η β k ω - xStar) := by
          rw [momTildeIterate_succ]
          set a := momIterate x₀ g η β (k + 1) ω; set b := momIterate x₀ g η β k ω
          have h1 : (1 - β)⁻¹ • (a - β • b) - xStar -
              ((1 - β)⁻¹ • (a - xStar) - (β / (1 - β)) • (b - xStar)) =
              ((1 - β)⁻¹ - β / (1 - β) - 1) • xStar + (β / (1 - β) - (1 - β)⁻¹ * β) • b := by
            module
          have hc1 : (1 - β)⁻¹ - β / (1 - β) - 1 = 0 := by field_simp [h1β.ne']; ring
          have hc2 : β / (1 - β) - (1 - β)⁻¹ * β = 0 := by ring
          rw [hc1, hc2, zero_smul, zero_smul, add_zero] at h1; exact sub_eq_zero.mp h1
        rw [heq]
        have h2 := norm_sub_sq_le_two ((1 - β)⁻¹ • (momIterate x₀ g η β (k + 1) ω - xStar))
          ((β / (1 - β)) • (momIterate x₀ g η β k ω - xStar))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
          sq_abs, sq_abs, inv_pow, div_pow] at h2
        simp only [div_eq_mul_inv] at h2 ⊢; linarith)
    have h1 := mul_le_mul_of_nonneg_left hE_curr (show 0 ≤ 2 / (1 - β) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hE_prev (show 0 ≤ 2 * β ^ 2 / (1 - β) ^ 2 by positivity)
    linarith [show (2 / (1 - β) ^ 2) * rSq + (2 * β ^ 2 / (1 - β) ^ 2) * rSq =
      (2 * (1 + β ^ 2) / (1 - β) ^ 2) * rSq by ring]
  have hdiff_int := integral_mono_add_mul hd_sq hx1_sq hx0_sq (c1 := 2) (c2 := 2) (fun ω ↦ by
    have heq : momIterate x₀ g η β (k + 1) ω - momPrevIterate x₀ g η β (k + 1) ω =
        (momIterate x₀ g η β (k + 1) ω - xStar) - (momIterate x₀ g η β k ω - xStar) := by
      simp only [momPrevIterate_succ]; abel
    rw [heq]; exact norm_sub_sq_le_two _ _)
  have hf_int : 2 * momGammaBeta β * momPrevStepProd η (k + 1) *
      ∫ ω, (f (momPrevIterate x₀ g η β (k + 1) ω) - f xStar) ∂μ ≤
      momGammaBeta β * ηMax * L * rSq := by
    simp only [momPrevIterate_succ]
    have hf_le := integral_obj_sub_le_half_L_mul (η := η) (β := β) hsmooth hmin hx₀_meas hx₀_L2
      hg_meas hg_L2 k
    have hγ := momGammaBeta_pos hβ0 hβ1; have hL := hsmooth.nonneg
    have hf_nn : 0 ≤ ∫ ω, (f (momIterate x₀ g η β k ω) - f xStar) ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
    have hηMax : 0 ≤ ηMax := hprod_nn.trans hprod_le
    have h1 := mul_le_mul (show 2 * momGammaBeta β * momPrevStepProd η (k + 1) ≤
      2 * momGammaBeta β * ηMax by nlinarith) hf_le hf_nn (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hE_prev (show 0 ≤ momGammaBeta β * ηMax * L by positivity)
    linarith
  rw [integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 hg_meas hg_L2 (k + 1)]
  linarith

/-- Unconditional one-step multiplicative/additive jump bound on `𝔼[momLyapunovDecay]` for any
step `k` with `0 < η k ≤ ηMax` and `momStepRatio η k ≤ s`. -/
theorem momLyapunovDecay_one_step_jump {L ρ σ β ηMax s : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hη_prev : 0 < momPrevStep η k) (hηk_pos : 0 < η k) (hηk_le : η k ≤ ηMax)
    (hτ_le : momStepRatio η k ≤ s) (hprod_nn : 0 ≤ momPrevStepProd η k) :
    ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
      momJumpCoeff L ρ β ηMax s * (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) +
        momJumpNoise σ β ηMax := by
  have hstat := grad_eq_zero_of_isMin hsmooth hmin; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hL := hsmooth.nonneg; have hρ := horacle.nonneg_ρ; have hγ := momGammaBeta_pos hβ0 hβ1
  have hτ_pos : 0 < momStepRatio η k := div_pos hηk_pos hη_prev
  have hs_pos : 0 < s := hτ_pos.trans_le hτ_le; have hηMax_pos : 0 < ηMax := hηk_pos.trans_le hηk_le
  have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have hp_L2 := prevIterate_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have ht_L2 := tildeIterate_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have hx_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β k ω - xStar‖ ^ 2) μ :=
    ((hmem k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_sq : Integrable (fun ω ↦
      ‖momIterate x₀ g η β (k + 1) ω - momIterate x₀ g η β k ω‖ ^ 2) μ :=
    ((hmem (k + 1)).sub (hmem k)).integrable_norm_pow (by norm_num)
  have hd0_sq : Integrable (fun ω ↦
      ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2) μ :=
    ((hmem k).sub (hp_L2 k)).integrable_norm_pow (by norm_num)
  have ht1_sq : Integrable (fun ω ↦ ‖momTildeIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2) μ :=
    ((ht_L2 (k + 1)).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hg_sq : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) μ :=
    (horacle.memLp_g k).integrable_norm_pow (by norm_num)
  have hD_le : ∫ ω, ‖momIterate x₀ g η β (k + 1) ω - momIterate x₀ g η β k ω‖ ^ 2 ∂μ ≤
      2 * (s * β) ^ 2 * (∫ ω, ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2 ∂μ) +
        2 * ηMax ^ 2 * (1 - β) ^ 2 *
          ((ρ + 1) * L ^ 2 * (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) + σ ^ 2) := by
    have hg_lip := integral_g_sq_le_lip hsmooth hstat horacle hx₀_L2 k
    cases k with
    | zero =>
      have h0 := (lem_mom_1_zero (x₀ := x₀) (g := g) (η := η) (β := β) (ℱ := ℱ) (μ := μ)).2
      simp only [momIterate_zero, momPrevIterate_zero, sub_self, norm_zero, zero_pow two_ne_zero,
        integral_zero, mul_zero, zero_add] at h0 ⊢
      have hg_nn : 0 ≤ ∫ ω, ‖g 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq := pow_le_pow_left₀ hηk_pos.le hηk_le 2
      have h1 : η 0 ^ 2 * (1 - β) ^ 2 ≤ 2 * ηMax ^ 2 * (1 - β) ^ 2 := by
        nlinarith [sq_nonneg (1 - β), sq_nonneg ηMax]
      exact h0.le.trans ((mul_le_mul_of_nonneg_right h1 hg_nn).trans
        (mul_le_mul_of_nonneg_left (by simpa only [momIterate_zero] using hg_lip) (by positivity)))
    | succ m =>
      rw [momPrevStep_succ] at hη_prev
      have hmono := integral_mono_add_mul hd_sq hd0_sq hg_sq (c1 := 2 * (s * β) ^ 2)
        (c2 := 2 * ηMax ^ 2 * (1 - β) ^ 2) (fun ω ↦ by
          rw [step_succ_eq (x₀ := x₀) (g := g) (η := η) (β := β) hη_prev.ne' ω, momPrevIterate_succ]
          have h2 := norm_sub_sq_le_two
            ((η (m + 1) * β / η m) • (momIterate x₀ g η β (m + 1) ω - momIterate x₀ g η β m ω))
            ((η (m + 1) * (1 - β)) • g (m + 1) ω)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
            sq_abs, sq_abs] at h2
          have hc1 : (η (m + 1) * β / η m) ^ 2 ≤ (s * β) ^ 2 := by
            rw [show η (m + 1) * β / η m = momStepRatio η (m + 1) * β by
              rw [momStepRatio_succ]; ring]
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hτ_le hβ0.le) 2
          have hc2 : (η (m + 1) * (1 - β)) ^ 2 ≤ ηMax ^ 2 * (1 - β) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hηk_pos.le hηk_le 2) (sq_nonneg _)
          nlinarith [sq_nonneg ‖momIterate x₀ g η β (m + 1) ω - momIterate x₀ g η β m ω‖,
            sq_nonneg ‖g (m + 1) ω‖])
      linarith [mul_le_mul_of_nonneg_left hg_lip (show 0 ≤ 2 * ηMax ^ 2 * (1 - β) ^ 2 by
        positivity)]
  have hT_le := integral_mono_add_mul ht1_sq hx_sq hd_sq (c1 := 2) (c2 := 2 / (1 - β) ^ 2)
    (fun ω ↦ by
      have heq : momTildeIterate x₀ g η β (k + 1) ω - xStar =
          (momIterate x₀ g η β k ω - xStar) +
            (1 - β)⁻¹ • (momIterate x₀ g η β (k + 1) ω - momIterate x₀ g η β k ω) := by
        rw [momTildeIterate_succ]
        set a := momIterate x₀ g η β (k + 1) ω; set b := momIterate x₀ g η β k ω
        have h1 : (1 - β)⁻¹ • (a - β • b) - xStar - ((b - xStar) + (1 - β)⁻¹ • (a - b)) =
            ((1 - β)⁻¹ * (1 - β) - 1) • b := by module
        rw [inv_mul_cancel₀ h1β.ne', sub_self, zero_smul] at h1; exact sub_eq_zero.mp h1
      rw [heq]
      have h2 := norm_add_sq_le_two (momIterate x₀ g η β k ω - xStar)
        ((1 - β)⁻¹ • (momIterate x₀ g η β (k + 1) ω - momIterate x₀ g η β k ω))
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow] at h2
      rw [div_eq_mul_inv]; linarith)
  have hF_le : 2 * momGammaBeta β * momPrevStepProd η (k + 1) *
      ∫ ω, (f (momPrevIterate x₀ g η β (k + 1) ω) - f xStar) ∂μ ≤
      momGammaBeta β * ηMax * s * L * ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ := by
    simp only [momPrevIterate_succ, momPrevStepProd_succ]
    have hf_le := integral_obj_sub_le_half_L_mul (η := η) (β := β) hsmooth hmin hx₀_meas hx₀_L2
      horacle.stronglyMeasurable_g horacle.memLp_g k
    have hf_nn : 0 ≤ ∫ ω, (f (momIterate x₀ g η β k ω) - f xStar) ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
    have hprod_le := mul_le_mul hηk_le hτ_le hτ_pos.le hηMax_pos.le
    linarith [mul_le_mul (show 2 * momGammaBeta β * (η k * momStepRatio η k) ≤
      2 * momGammaBeta β * (ηMax * s) by nlinarith) hf_le hf_nn (by positivity)]
  have hE_le := integral_norm_sub_xStar_sq_le_lyapunov hsmooth hmin hx₀_meas hx₀_L2
    horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 hprod_nn
  have hd0_le_W : ∫ ω, ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2 ∂μ ≤
      ∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ := by
    rw [integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
      horacle.memLp_g k]
    have h1 : 0 ≤ ∫ ω, ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
    nlinarith [show 0 ≤ 2 * momGammaBeta β * momPrevStepProd η k *
      ∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ by positivity]
  rw [integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g (k + 1), momJumpCoeff_def, momJumpNoise_def]
  simp only [momPrevIterate_succ] at hF_le ⊢
  have h1β2 : (1 + 2 / (1 - β) ^ 2) * (1 - β) ^ 2 = (1 - β) ^ 2 + 2 := by field_simp [h1β.ne']
  have hmulD := mul_le_mul_of_nonneg_left hD_le (show 0 ≤ 1 + 2 / (1 - β) ^ 2 by positivity)
  have hmulE := mul_le_mul_of_nonneg_left hE_le
    (show 0 ≤ 2 + momGammaBeta β * ηMax * s * L +
      2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * (ρ + 1) * L ^ 2 by positivity)
  have hmuld0 := mul_le_mul_of_nonneg_left hd0_le_W
    (show 0 ≤ 2 * (1 + 2 / (1 - β) ^ 2) * (s * β) ^ 2 by positivity)
  have halg1 : (1 + 2 / (1 - β) ^ 2) * (2 * ηMax ^ 2 * (1 - β) ^ 2 *
      ((ρ + 1) * L ^ 2 * (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) + σ ^ 2)) =
      2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * (ρ + 1) * L ^ 2 *
        (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) +
      2 * ((1 - β) ^ 2 + 2) * ηMax ^ 2 * σ ^ 2 := by
    linear_combination (2 * ηMax ^ 2 *
      ((ρ + 1) * L ^ 2 * (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) + σ ^ 2)) * h1β2
  linarith

private lemma momLyapunovDecay_step_simplified {L θ₁ θ₂ R ρ σ β ηMax : ℝ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hp : 0 < momPrevStep η k) (hηk : 0 < η k) (hdec : η k ≤ momPrevStep η k)
    (hle : η k ≤ ηMax) (hub : η k ≤ momStepUB L θ₁ ρ β)
    (hprod : momPrevStepProd η (k + 1) ≤ momPrevStepProd η k) :
    ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
      (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) -
        (3 * θ₁ * η k / 2 - (1 - momStepRatio η k)) *
          (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) +
        momDriftNoise L θ₁ θ₂ R σ β ηMax * η k := by
  have h1 := momLyapunovDecay_one_step hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1
    hp hηk (div_nonneg hηk.le hp.le) ((div_le_one hp).mpr hdec) hub
  have hf_nn : 0 ≤ ∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin _)
  have hγ := momGammaBeta_pos hβ0 hβ1
  have hfp : 2 * momGammaBeta β * (momPrevStepProd η (k + 1) - momPrevStepProd η k) *
      ∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ ≤ 0 := by
    nlinarith [sub_nonpos.mpr hprod, mul_nonneg hγ.le hf_nn]
  have hsq : η k ^ 2 ≤ ηMax * η k := by nlinarith
  rw [momDriftNoise_def]; nlinarith [show 0 ≤ ((1 - β) ^ 2 + 1) * σ ^ 2 by positivity]

/-- Decreasing-tail growth bound on `𝔼[momLyapunovDecay]` over any range `[k₁, K]` where `η` is
positive, decreasing, `≤ momStepUB`, and `momPrevStepProd` is non-increasing. -/
theorem momLyapunovDecay_tail_bound {L θ₁ θ₂ R ρ σ β ηMax ηLo ηHi sumBound : ℝ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k₁ K : ℕ}
    (hηMax : 0 ≤ ηMax) (hηLo : 0 < ηLo) (hηHi : ηLo ≤ ηHi) (hSb : 0 ≤ sumBound)
    (hprev_k₁ : momPrevStep η k₁ ≤ ηHi) (hprod_k₁ : 0 ≤ momPrevStepProd η k₁)
    (hη_prev : ∀ k, k₁ ≤ k → k < K → 0 < momPrevStep η k)
    (hη_pos : ∀ k, k₁ ≤ k → k < K → 0 < η k)
    (hη_dec : ∀ k, k₁ ≤ k → k < K → η k ≤ momPrevStep η k)
    (hη_le_max : ∀ k, k₁ ≤ k → k < K → η k ≤ ηMax)
    (hη_ub : ∀ k, k₁ ≤ k → k < K → η k ≤ momStepUB L θ₁ ρ β)
    (hη_lo : ∀ k, k₁ ≤ k → k < K → ηLo ≤ η k)
    (hprod_dec : ∀ k, k₁ ≤ k → k < K → momPrevStepProd η (k + 1) ≤ momPrevStepProd η k)
    (hsum : ∑ k ∈ Finset.Ico k₁ K, η k ≤ sumBound) :
    ∀ n, k₁ ≤ n → n ≤ K →
      ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤
        (ηHi / ηLo) ^ momStateCoeff β *
          ((∫ ω, momLyapunovDecay f xStar x₀ g η β k₁ ω ∂μ) +
            momDriftNoise L θ₁ θ₂ R σ β ηMax * sumBound) := by
  set Kβ := momStateCoeff β; set C₀ := momDriftNoise L θ₁ θ₂ R σ β ηMax
  have hKβ := momStateCoeff_pos β; have hC₀ : 0 ≤ C₀ :=
    momDriftNoise_nonneg hL.le hdiss.pos_θ₁ hηMax
  have hηHi_pos : 0 < ηHi := hηLo.trans_le hηHi
  have hη_le_hi : ∀ k, k₁ ≤ k → k < K → η k ≤ ηHi := fun k ↦ by
    induction k with
    | zero => intro h1 h2; have : k₁ = 0 := by omega
              subst this; exact (hη_dec 0 le_rfl h2).trans hprev_k₁
    | succ m ih =>
      intro hk1 hkK; by_cases hm : k₁ = m + 1
      · rw [← hm]; exact (hη_dec k₁ le_rfl (hm ▸ hkK)).trans hprev_k₁
      · exact (hη_dec (m + 1) hk1 hkK).trans (ih (by omega) (by omega))
  have hprod_nn : ∀ n, k₁ ≤ n → n ≤ K → 0 ≤ momPrevStepProd η n := fun n hn1 hnK ↦ by
    by_cases h : n = k₁
    · subst h; exact hprod_k₁
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [momPrevStepProd_succ]
      exact mul_nonneg (hη_pos m (by omega) (by omega)).le
        (div_nonneg (hη_pos m (by omega) (by omega)).le (hη_prev m (by omega) (by omega)).le)
  have hstepU : ∀ k, k₁ ≤ k → k < K →
      (momPrevStep η (k + 1)) ^ Kβ * (∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ) ≤
        (momPrevStep η k) ^ Kβ * (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) +
          C₀ * ηHi ^ Kβ * η k := fun k hk1 hkK ↦ by
    have hp_k := hη_prev k hk1 hkK; have hη_k := hη_pos k hk1 hkK
    have hτ1 : momStepRatio η k ≤ 1 := (div_le_one hp_k).mpr (hη_dec k hk1 hkK)
    have h1 := momLyapunovDecay_step_simplified hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2
      hβ0 hβ1 hp_k hη_k (hη_dec k hk1 hkK) (hη_le_max k hk1 hkK) (hη_ub k hk1 hkK)
      (hprod_dec k hk1 hkK)
    have hW_nn := momLyapunovDecay_nonneg hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
      horacle.memLp_g hβ0 hβ1 (hprod_nn k hk1 hkK.le)
    have hE_le := integral_norm_sub_xStar_sq_le_lyapunov hsmooth hmin hx₀_meas hx₀_L2
      horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 (hprod_nn k hk1 hkK.le)
    have hE_nn : 0 ≤ ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hθ1 := hdiss.pos_θ₁
    have hW1 : ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
        (1 + Kβ * (1 - momStepRatio η k)) * (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) +
          C₀ * η k := by
      have hdrop : 0 ≤ (3 * θ₁ * η k / 2) * ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ := by
        positivity
      linarith [mul_le_mul_of_nonneg_left hE_le (sub_nonneg.mpr hτ1)]
    have hlog : 1 - momStepRatio η k ≤ Real.log (momPrevStep η k / η k) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hη_k hp_k); rw [← momStepRatio_def] at h
      have hinv : Real.log (momPrevStep η k / η k) = -Real.log (momStepRatio η k) := by
        rw [momStepRatio_def, ← Real.log_inv, inv_div]
      linarith
    have hfac : 1 + Kβ * (1 - momStepRatio η k) ≤ (momPrevStep η k) ^ Kβ / (η k) ^ Kβ := by
      calc 1 + Kβ * (1 - momStepRatio η k)
          ≤ Real.exp (Kβ * (1 - momStepRatio η k)) := by
            linarith [Real.add_one_le_exp (Kβ * (1 - momStepRatio η k))]
        _ ≤ Real.exp (Kβ * Real.log (momPrevStep η k / η k)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hKβ.le)
        _ = (momPrevStep η k / η k) ^ Kβ := by
            rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hp_k hη_k)]
        _ = (momPrevStep η k) ^ Kβ / (η k) ^ Kβ := Real.div_rpow hp_k.le hη_k.le Kβ
    have hηk_p := Real.rpow_pos_of_pos hη_k Kβ
    have hηk_le := Real.rpow_le_rpow hη_k.le (hη_le_hi k hk1 hkK) hKβ.le
    rw [momPrevStep_succ]
    have h2 := mul_le_mul_of_nonneg_left (hW1.trans (add_le_add
      (mul_le_mul_of_nonneg_right hfac hW_nn) le_rfl)) hηk_p.le
    have hid : (η k) ^ Kβ * ((momPrevStep η k) ^ Kβ / (η k) ^ Kβ *
        (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) + C₀ * η k) =
        (momPrevStep η k) ^ Kβ * (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) +
          C₀ * (η k) ^ Kβ * η k := by field_simp [hηk_p.ne']
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηk_le hC₀) hη_k.le]
  have hind : ∀ n, k₁ ≤ n → n ≤ K →
      (momPrevStep η n) ^ Kβ * (∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ) ≤
        (momPrevStep η k₁) ^ Kβ * (∫ ω, momLyapunovDecay f xStar x₀ g η β k₁ ω ∂μ) +
          C₀ * ηHi ^ Kβ * ∑ k ∈ Finset.Ico k₁ n, η k := fun n ↦ by
    induction n with
    | zero => intro h1 _; have : k₁ = 0 := by omega
              subst this; simp
    | succ m ih =>
      intro hn1 hnK; by_cases hm : k₁ = m + 1
      · subst hm; simp
      · rw [Finset.sum_Ico_succ_top (by omega)]
        linarith [hstepU m (by omega) (by omega), ih (by omega) (by omega)]
  intro n hn1 hnK
  by_cases hnk₁ : n = k₁
  · subst hnk₁
    have hW_nn := momLyapunovDecay_nonneg hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
      horacle.memLp_g hβ0 hβ1 hprod_k₁
    exact (le_add_of_nonneg_right (mul_nonneg hC₀ hSb)).trans
      (le_mul_of_one_le_left (by nlinarith [mul_nonneg hC₀ hSb])
        (Real.one_le_rpow ((one_le_div hηLo).mpr hηHi) hKβ.le))
  · have hprev_n_ge : ηLo ≤ momPrevStep η n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [momPrevStep_succ]; exact hη_lo m (by omega) (by omega)
    have hW_k₁_nn := momLyapunovDecay_nonneg hsmooth hmin hx₀_meas hx₀_L2
      horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 hprod_k₁
    have hW_n_nn := momLyapunovDecay_nonneg hsmooth hmin hx₀_meas hx₀_L2
      horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 (hprod_nn n hn1 hnK)
    have hsub_sum : ∑ k ∈ Finset.Ico k₁ n, η k ≤ sumBound :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hnK)
        (fun k hk _ ↦ (hη_pos k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).le)).trans hsum
    have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hηLo.le hprev_n_ge hKβ.le) hW_n_nn
    have h2 := hind n hn1 hnK
    have h3 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hη_prev k₁ le_rfl (by omega)).le hprev_k₁ hKβ.le) hW_k₁_nn
    have h4 := mul_le_mul_of_nonneg_left hsub_sum (show 0 ≤ C₀ * ηHi ^ Kβ by positivity)
    rw [Real.div_rpow hηHi_pos.le hηLo.le Kβ, div_mul_eq_mul_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hηLo Kβ)]
    linarith

/-- Three-case Lyapunov uniform-boundedness induction on `[k₀, K]`. -/
theorem momLyapunovDecay_uniform_bound {L θ₁ θ₂ R ρ σ β ηMax cθ M : ℝ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcθ : 0 < cθ) (hηMax : 0 ≤ ηMax) {k₀ K : ℕ}
    (hη_prev : ∀ k, k₀ ≤ k → k < K → 0 < momPrevStep η k)
    (hη_pos : ∀ k, k₀ ≤ k → k < K → 0 < η k)
    (hη_dec : ∀ k, k₀ ≤ k → k < K → η k ≤ momPrevStep η k)
    (hη_le_max : ∀ k, k₀ ≤ k → k < K → η k ≤ ηMax)
    (hη_ub : ∀ k, k₀ ≤ k → k < K → η k ≤ momStepUB L θ₁ ρ β)
    (hprod_dec : ∀ k, k₀ ≤ k → k < K → momPrevStepProd η (k + 1) ≤ momPrevStepProd η k)
    (hdrift : ∀ k, k₀ ≤ k → k < K → cθ * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k))
    (hM0 : ∫ ω, momLyapunovDecay f xStar x₀ g η β k₀ ω ∂μ ≤ M)
    (hM1 : k₀ < K → ∫ ω, momLyapunovDecay f xStar x₀ g η β (k₀ + 1) ω ∂μ ≤ M)
    (hMceil : momDriftCeiling L θ₁ θ₂ R σ β ηMax cθ ≤ M) :
    ∀ n, k₀ ≤ n → n ≤ K → ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ M := by
  set C₀ := momDriftNoise L θ₁ θ₂ R σ β ηMax; set rSq := 2 * C₀ / (cθ * θ₁)
  have hθ₁ := hdiss.pos_θ₁; have hC₀ : 0 ≤ C₀ := momDriftNoise_nonneg hL.le hθ₁ hηMax
  have hstep : ∀ k, k₀ ≤ k → k < K →
      ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
        (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) -
          cθ * θ₁ * η k * (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) + C₀ * η k := by
    intro k hk0 hkK
    have h1 := momLyapunovDecay_step_simplified hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2
      hβ0 hβ1 (hη_prev k hk0 hkK) (hη_pos k hk0 hkK) (hη_dec k hk0 hkK)
      (hη_le_max k hk0 hkK) (hη_ub k hk0 hkK) (hprod_dec k hk0 hkK)
    have hE_nn : 0 ≤ ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right (hdrift k hk0 hkK) hE_nn]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hnK
    by_cases h0 : n = k₀
    · subst h0; exact hM0
    · by_cases h1 : n = k₀ + 1
      · subst h1; exact hM1 (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hWm := ih m (by omega) (by omega) (by omega)
        have hWm1 := ih (m + 1) (by omega) (by omega) (by omega)
        have hs1 := hstep (m + 1) (by omega) (by omega); have hs0 := hstep m (by omega) (by omega)
        have hη1 := hη_pos (m + 1) (by omega) (by omega); have hη0 := hη_pos m (by omega) (by omega)
        have hE1_nn : 0 ≤ ∫ ω, ‖momIterate x₀ g η β (m + 1) ω - xStar‖ ^ 2 ∂μ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        by_cases hcase1 : rSq < ∫ ω, ‖momIterate x₀ g η β (m + 1) ω - xStar‖ ^ 2 ∂μ
        · have hmul := mul_le_mul_of_nonneg_left hcase1.le (show 0 ≤ cθ * θ₁ * η (m + 1) by
            positivity)
          have hid : cθ * θ₁ * η (m + 1) * rSq = 2 * C₀ * η (m + 1) := by
            simp only [rSq]; field_simp [hcθ.ne', hθ₁.ne']
          nlinarith [mul_nonneg hC₀ hη1.le]
        · push Not at hcase1
          by_cases hcase2 : rSq < ∫ ω, ‖momIterate x₀ g η β m ω - xStar‖ ^ 2 ∂μ
          · have hmul := mul_le_mul_of_nonneg_left hcase2.le (show 0 ≤ cθ * θ₁ * η m by
              positivity)
            have hid : cθ * θ₁ * η m * rSq = 2 * C₀ * η m := by
              simp only [rSq]; field_simp [hcθ.ne', hθ₁.ne']
            have hCdec := mul_le_mul_of_nonneg_left (show η (m + 1) ≤ η m by
              simpa only [momPrevStep_succ] using hη_dec (m + 1) (by omega) (by omega)) hC₀
            linarith [show 0 ≤ cθ * θ₁ * η (m + 1) *
              ∫ ω, ‖momIterate x₀ g η β (m + 1) ω - xStar‖ ^ 2 ∂μ by positivity]
          · push Not at hcase2
            have hprod_nn : 0 ≤ momPrevStepProd η (m + 1) := by
              rw [momPrevStepProd_succ]
              exact mul_nonneg hη0.le (div_nonneg hη0.le (hη_prev m (by omega) (by omega)).le)
            have hprod_le : momPrevStepProd η (m + 1) ≤ ηMax := by
              rw [momPrevStepProd_succ]
              have hτm : momStepRatio η m ≤ 1 :=
                (div_le_one (hη_prev m (by omega) (by omega))).mpr (hη_dec m (by omega) (by omega))
              exact (mul_le_of_le_one_right hη0.le hτm).trans (hη_le_max m (by omega) (by omega))
            have hW_b := integral_momLyapunovDecay_le_of_second_moment_le hsmooth hmin hx₀_meas
              hx₀_L2 horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 hprod_nn hprod_le
              hcase1 hcase2
            have hCmax := mul_le_mul_of_nonneg_left (hη_le_max (m + 1) (by omega) (by omega)) hC₀
            have hdrop : 0 ≤ cθ * θ₁ * η (m + 1) *
                ∫ ω, ‖momIterate x₀ g η β (m + 1) ω - xStar‖ ^ 2 ∂μ := by positivity
            have hceil_eq : momDriftCeiling L θ₁ θ₂ R σ β ηMax cθ =
                (2 * (1 + β ^ 2) / (1 - β) ^ 2 + 4 + momGammaBeta β * ηMax * L) * rSq +
                  C₀ * ηMax := by simp only [momDriftCeiling_def, rSq, C₀]
            linarith

/-- Convenience wrapper applying `momLyapunovDecay_uniform_bound` from `k₀ = 0`. -/
theorem momLyapunovDecay_standard_bound {L θ₁ θ₂ R ρ σ β ηMax cθ : ℝ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcθ : 0 < cθ) (hη0_pos : 0 < η 0) (hη0_le : η 0 ≤ ηMax)
    {K : ℕ}
    (hη_prev : ∀ k < K, 0 < momPrevStep η k) (hη_pos : ∀ k < K, 0 < η k)
    (hη_dec : ∀ k < K, η k ≤ momPrevStep η k) (hη_le : ∀ k < K, η k ≤ ηMax)
    (hη_ub : ∀ k < K, η k ≤ momStepUB L θ₁ ρ β)
    (hprod_dec : ∀ k < K, momPrevStepProd η (k + 1) ≤ momPrevStepProd η k)
    (hdrift : ∀ k < K, cθ * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k)) :
    ∀ n ≤ K, ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤
      momStandardBound L θ₁ θ₂ R ρ σ β ηMax cθ (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) := by
  set M₀ := ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ
  set M := momStandardBound L θ₁ θ₂ R ρ σ β ηMax cθ M₀
  have hηMax_pos : 0 < ηMax := hη0_pos.trans_le hη0_le
  have hW0 := integral_momLyapunovDecay_zero_le (η := η) (ηMax := ηMax) (M₀ := M₀) hsmooth hmin
    hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 hη0_pos hη0_le le_rfl
  have hW1 : 0 < K → ∫ ω, momLyapunovDecay f xStar x₀ g η β 1 ω ∂μ ≤ M := fun hK ↦ by
    have hj := momLyapunovDecay_one_step_jump (k := 0) (ηMax := ηMax) (s := 1) hsmooth hmin horacle
      hx₀_meas hx₀_L2 hβ0 hβ1 (hη_prev 0 hK) hη0_pos hη0_le
      (by rw [momStepRatio_zero hη0_pos.ne'])
      (by rw [momPrevStepProd_zero, momStepRatio_zero hη0_pos.ne', mul_one]; exact hη0_pos.le)
    have hc_nn := momJumpCoeff_nonneg hL.le horacle.nonneg_ρ hβ0 hβ1 hηMax_pos.le zero_le_one
    exact (hj.trans (by nlinarith)).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro n hn
  exact momLyapunovDecay_uniform_bound (k₀ := 0) (K := K) (ηMax := ηMax) (cθ := cθ) (M := M)
    hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 hcθ hηMax_pos.le
    (fun k _ hk ↦ hη_prev k hk) (fun k _ hk ↦ hη_pos k hk) (fun k _ hk ↦ hη_dec k hk)
    (fun k _ hk ↦ hη_le k hk) (fun k _ hk ↦ hη_ub k hk) (fun k _ hk ↦ hprod_dec k hk)
    (fun k _ hk ↦ hdrift k hk) (hW0.trans (le_max_left _ _)) hW1
    ((le_max_right _ _).trans (le_max_right _ _)) n (Nat.zero_le n) hn

end CoreBounds

/-! ### Constant, polynomial, and exponential schedules (`thm:mom:const`, `thm:mom:decay`) -/

section MainSchedules

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem `thm:mom:const` (`main_extension.tex:485`): uniform boundedness of SGD with momentum
for any constant step-size `0 < ηConst ≤ momStepUB L θ₁ ρ β`. -/
theorem thm_mom_const {L θ₁ θ₂ R ρ σ β ηConst : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g (fun _ ↦ ηConst) β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη_pos : 0 < ηConst) (hη_ub : ηConst ≤ momStepUB L θ₁ ρ β)
    (n : ℕ) :
    (∫ ω, ‖momIterate x₀ g (fun _ ↦ ηConst) β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momStandardBound L θ₁ θ₂ R ρ σ β ηConst (3 / 2) (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g (fun _ ↦ ηConst) β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momStandardBound L θ₁ θ₂ R ρ σ β ηConst (3 / 2) (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  set η : ℕ → ℝ := fun _ ↦ ηConst
  have hprev : ∀ k, momPrevStep η k = ηConst := fun k ↦ by cases k <;> rfl
  have hτ : ∀ k, momStepRatio η k = 1 :=
    fun k ↦ by rw [momStepRatio_def, hprev k, div_self hη_pos.ne']
  have hprod : ∀ k, momPrevStepProd η k = ηConst := fun k ↦ by
    cases k <;> simp [momPrevStepProd_def, hτ, η]
  have hWn := momLyapunovDecay_standard_bound (K := n) (ηMax := ηConst) (cθ := 3 / 2)
    hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 (by norm_num) hη_pos le_rfl
    (fun k _ ↦ by rw [hprev]; exact hη_pos) (fun _ _ ↦ hη_pos) (fun k _ ↦ by rw [hprev])
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ hη_ub) (fun k _ ↦ by rw [hprod, hprod])
    (fun k _ ↦ by rw [hτ]; simp only [η]; linarith) n le_rfl
  exact extract_pair_from_lyapunov hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g hβ0 hβ1 (by rw [hprod]; exact hη_pos.le) hWn

/-- Subadditivity `(a + 1)^r ≤ a^r + 1` for `a ≥ 0` and `r ∈ (0, 1]`. -/
theorem rpow_add_one_le {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + 1) ^ r ≤ a ^ r + 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.zero_rpow hr0.ne']
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); have ha1_pos : 0 < a + 1 := by linarith
    have hx1 : a / (a + 1) ≤ (a / (a + 1)) ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (div_pos ha_pos ha1_pos) ((div_le_one ha1_pos).mpr (by linarith)) hr1
    have hy1 : 1 / (a + 1) ≤ (1 / (a + 1)) ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (div_pos one_pos ha1_pos) ((div_le_one ha1_pos).mpr (by linarith)) hr1
    rw [Real.div_rpow ha_pos.le ha1_pos.le r] at hx1
    rw [Real.div_rpow zero_le_one ha1_pos.le r, Real.one_rpow] at hy1
    have hid : a / (a + 1) + 1 / (a + 1) = 1 := by field_simp [ha1_pos.ne']
    exact (one_le_div (Real.rpow_pos_of_pos ha1_pos r)).mp (by
      linarith [show a ^ r / (a + 1) ^ r + 1 / (a + 1) ^ r = (a ^ r + 1) / (a + 1) ^ r by ring])

/-- Monotonicity of `momPrevStepProd` for polynomial decay `polyStep η₁ r` (`r > 0`, `η₁ > 0`). -/
theorem polyStep_prod_dec {η₁ r : ℝ} (hη₁ : 0 < η₁) (hr0 : 0 < r) (k : ℕ) :
    momPrevStepProd (polyStep η₁ r) (k + 1) ≤ momPrevStepProd (polyStep η₁ r) k := by
  set η := polyStep η₁ r
  have hη_pos : ∀ j, 0 < η j := fun j ↦ div_pos hη₁ (Real.rpow_pos_of_pos (by positivity) r)
  match k with
  | 0 => simp [momPrevStepProd_def]
  | 1 =>
    rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_zero (hη_pos 0).ne', mul_one,
      momStepRatio_succ]
    have h10 : η 1 ≤ η 0 := div_le_div_of_nonneg_left hη₁.le
      (Real.rpow_pos_of_pos (by positivity) r)
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hr0.le)
    exact (mul_le_of_le_one_right (hη_pos 1).le ((div_le_one (hη_pos 0)).mpr h10)).trans h10
  | m + 2 =>
    rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_succ, momStepRatio_succ]
    have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hc : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hpa := Real.rpow_pos_of_pos ha r; have hpb := Real.rpow_pos_of_pos hb r
    have hpc := Real.rpow_pos_of_pos hc r
    have hrpow := Real.rpow_le_rpow (by positivity)
      (show ((m : ℝ) + 2) ^ 3 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 3) ^ 2 by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]) hr0.le
    have hL_eq : (((m : ℝ) + 2) ^ 3) ^ r = (((m : ℝ) + 2) ^ r) ^ 3 := by
      rw [← Real.rpow_natCast ((m : ℝ) + 2) 3, ← Real.rpow_mul hb.le, mul_comm ((3 : ℕ) : ℝ) r,
        Real.rpow_mul hb.le, Real.rpow_natCast]
    have hR_eq : (((m : ℝ) + 1) * ((m : ℝ) + 3) ^ 2) ^ r =
        ((m : ℝ) + 1) ^ r * (((m : ℝ) + 3) ^ r) ^ 2 := by
      rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast ((m : ℝ) + 3) 2,
        ← Real.rpow_mul hc.le, mul_comm ((2 : ℕ) : ℝ) r, Real.rpow_mul hc.le, Real.rpow_natCast]
    rw [hL_eq, hR_eq] at hrpow
    simp only [η, polyStep_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, show (m : ℝ) + 2 + 1 = (m : ℝ) + 3 by ring]
    rw [show η₁ / ((m : ℝ) + 3) ^ r * (η₁ / ((m : ℝ) + 3) ^ r / (η₁ / ((m : ℝ) + 2) ^ r)) =
        η₁ * (((m : ℝ) + 2) ^ r / (((m : ℝ) + 3) ^ r) ^ 2) by
          field_simp [hη₁.ne', hpb.ne', hpc.ne'],
      show η₁ / ((m : ℝ) + 2) ^ r * (η₁ / ((m : ℝ) + 2) ^ r / (η₁ / ((m : ℝ) + 1) ^ r)) =
        η₁ * (((m : ℝ) + 1) ^ r / (((m : ℝ) + 2) ^ r) ^ 2) by
          field_simp [hη₁.ne', hpa.ne', hpb.ne']]
    apply mul_le_mul_of_nonneg_left _ hη₁.le
    rw [div_le_div_iff₀ (sq_pos_of_pos hpc) (sq_pos_of_pos hpb)]
    nlinarith [show ((m : ℝ) + 2) ^ r * (((m : ℝ) + 2) ^ r) ^ 2 = (((m : ℝ) + 2) ^ r) ^ 3 by ring]

/-- Positivity of `momStepUB L θ₁ ρ β` for `L > 0, θ₁ > 0, ρ ≥ 0, β ∈ (0, 1)`. -/
theorem momStepUB_pos {L θ₁ ρ β : ℝ} (hL : 0 < L) (hθ₁ : 0 < θ₁) (hρ : 0 ≤ ρ)
    (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < momStepUB L θ₁ ρ β := by
  rw [momStepUB_def]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have hinv : 0 < (1 - β)⁻¹ := inv_pos.mpr h1β
  exact lt_min (by positivity) (by positivity)

/-- Horizon-independent Lyapunov bound for polynomial decay `polyStep η₁ r` with arbitrary
`η₁ ≥ 2 / θ₁` (handling the finitely many initial steps where `η k > momStepUB` by jumps). -/
@[expose] def momPolyBound (L θ₁ θ₂ R ρ σ β η₁ r M₀ : ℝ) : ℝ :=
  let k₀ := Nat.ceil ((η₁ / momStepUB L θ₁ ρ β) ^ (1 / r))
  let step : ℝ → ℝ := fun M ↦ max M (momJumpCoeff L ρ β η₁ 1 * M + momJumpNoise σ β η₁)
  max (step^[k₀ + 1] (momInitBound L β η₁ M₀)) (momDriftCeiling L θ₁ θ₂ R σ β η₁ 1)

theorem momPolyBound_def (L θ₁ θ₂ R ρ σ β η₁ r M₀ : ℝ) :
    momPolyBound L θ₁ θ₂ R ρ σ β η₁ r M₀ =
      let k₀ := Nat.ceil ((η₁ / momStepUB L θ₁ ρ β) ^ (1 / r))
      let step : ℝ → ℝ := fun M ↦ max M (momJumpCoeff L ρ β η₁ 1 * M + momJumpNoise σ β η₁)
      max (step^[k₀ + 1] (momInitBound L β η₁ M₀)) (momDriftCeiling L θ₁ θ₂ R σ β η₁ 1) := rfl

/-- Theorem `thm:mom:decay` (1) (`main_extension.tex:507`): uniform boundedness for the polynomial
decaying step-size `polyStep η₁ r` with `r ∈ (0, 1]` and `2 / θ₁ ≤ η₁` (no upper bound on `η₁`
needed, since `η k ≤ momStepUB` holds automatically for all `k ≥ ⌈(η₁ / momStepUB)^(1/r)⌉`). -/
theorem thm_mom_decay_poly {L θ₁ θ₂ R ρ σ β η₁ r : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g (polyStep η₁ r) β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hη₁_lo : 2 / θ₁ ≤ η₁) (n : ℕ) :
    (∫ ω, ‖momIterate x₀ g (polyStep η₁ r) β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momPolyBound L θ₁ θ₂ R ρ σ β η₁ r (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g (polyStep η₁ r) β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momPolyBound L θ₁ θ₂ R ρ σ β η₁ r (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  set η := polyStep η₁ r; have hθ₁ := hdiss.pos_θ₁
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le (by positivity) hη₁_lo
  have hη_pos : ∀ k, 0 < η k := fun k ↦ div_pos hη₁_pos (Real.rpow_pos_of_pos (by positivity) r)
  have hη_le : ∀ k, η k ≤ η₁ := fun k ↦ div_le_self hη₁_pos.le
    (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr0.le)
  have hη_dec : ∀ k, η k ≤ momPrevStep η k := fun k ↦ by
    cases k with
    | zero => rw [momPrevStep_zero]
    | succ m =>
      simp only [momPrevStep_succ, η, polyStep_def]
      exact div_le_div_of_nonneg_left hη₁_pos.le (Real.rpow_pos_of_pos (by positivity) r)
        (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hr0.le)
  have hprev_pos : ∀ k, 0 < momPrevStep η k := fun k ↦ (hη_pos k).trans_le (hη_dec k)
  have hdrift : ∀ k, 1 * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k) := fun k ↦ by
    cases k with
    | zero =>
      rw [momStepRatio_zero (hη_pos 0).ne', sub_self, sub_zero]
      linarith [mul_pos hθ₁ (hη_pos 0)]
    | succ m =>
      rw [momStepRatio_succ]
      have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpa := Real.rpow_pos_of_pos ha r
      have hpb := Real.rpow_pos_of_pos (show (0 : ℝ) < (m : ℝ) + 2 by positivity) r
      have hτ_eq : η (m + 1) / η m = ((m : ℝ) + 1) ^ r / ((m : ℝ) + 2) ^ r := by
        simp only [η, polyStep_def, Nat.cast_add, Nat.cast_one,
          show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
        field_simp [hη₁_pos.ne', hpa.ne', hpb.ne']
      have hsub : ((m : ℝ) + 2) ^ r ≤ ((m : ℝ) + 1) ^ r + 1 := by
        simpa only [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using rpow_add_one_le ha.le hr0 hr1
      have h1τ : 1 - η (m + 1) / η m ≤ 1 / ((m : ℝ) + 2) ^ r := by
        rw [hτ_eq, one_sub_div hpb.ne']; exact div_le_div_of_nonneg_right (by linarith) hpb.le
      have hθ1_η1 : 1 ≤ θ₁ * η₁ / 2 := by
        have := mul_le_mul_of_nonneg_left hη₁_lo hθ₁.le
        rw [mul_div_cancel₀ _ hθ₁.ne'] at this; linarith
      have hη_eq : η (m + 1) = η₁ / ((m : ℝ) + 2) ^ r := by
        simp only [η, polyStep_def, Nat.cast_add, Nat.cast_one,
          show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      have hbound : 1 / ((m : ℝ) + 2) ^ r ≤ θ₁ * η (m + 1) / 2 := by
        rw [hη_eq, show θ₁ * (η₁ / ((m : ℝ) + 2) ^ r) / 2 =
          (θ₁ * η₁ / 2) / ((m : ℝ) + 2) ^ r by ring]
        exact div_le_div_of_nonneg_right hθ1_η1 hpb.le
      linarith
  set ηUB := momStepUB L θ₁ ρ β
  have hηUB_pos : 0 < ηUB := momStepUB_pos hL hθ₁ horacle.nonneg_ρ hβ0 hβ1
  set k₀ : ℕ := Nat.ceil ((η₁ / ηUB) ^ (1 / r))
  set M₀ := ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ
  set step : ℝ → ℝ := fun M ↦ max M (momJumpCoeff L ρ β η₁ 1 * M + momJumpNoise σ β η₁)
  set M := momPolyBound L θ₁ θ₂ R ρ σ β η₁ r M₀
  have hstep_ge : ∀ x, x ≤ step x := fun _ ↦ le_max_left _ _
  have hstep_mono : Monotone step := fun a b hab ↦ by
    have hc := momJumpCoeff_nonneg hL.le horacle.nonneg_ρ hβ0 hβ1 hη₁_pos.le zero_le_one
    exact max_le_max hab (by nlinarith)
  have hiter_mono : ∀ i j, i ≤ j → step^[i] (momInitBound L β η₁ M₀) ≤
      step^[j] (momInitBound L β η₁ M₀) := fun i j hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_ge _)
  have hW_iter : ∀ j, ∫ ω, momLyapunovDecay f xStar x₀ g η β j ω ∂μ ≤
      step^[j] (momInitBound L β η₁ M₀) := fun j ↦ by
    induction j with
    | zero =>
      exact integral_momLyapunovDecay_zero_le hsmooth hmin hx₀_meas hx₀_L2
        horacle.stronglyMeasurable_g horacle.memLp_g hβ0 hβ1 (hη_pos 0) (hη_le 0) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hj := momLyapunovDecay_one_step_jump (k := m) (ηMax := η₁) (s := 1) hsmooth hmin
        horacle hx₀_meas hx₀_L2 hβ0 hβ1 (hprev_pos m) (hη_pos m) (hη_le m)
        ((div_le_one (hprev_pos m)).mpr (hη_dec m))
        (momPrevStepProd_nonneg (N := m + 1) (by omega) (fun k _ ↦ hη_pos k) (Nat.le_succ m))
      have hc := momJumpCoeff_nonneg hL.le horacle.nonneg_ρ hβ0 hβ1 hη₁_pos.le zero_le_one
      exact (hj.trans (by nlinarith)).trans (le_max_right _ _)
  have hη_ub_tail : ∀ k, k₀ ≤ k → η k ≤ ηUB := fun k hk ↦ by
    have h1 : (η₁ / ηUB) ^ (1 / r) ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show k₀ ≤ k + 1 by omega))
    have h2 : η₁ / ηUB ≤ ((k : ℝ) + 1) ^ r := by
      have hpow := Real.rpow_le_rpow (by positivity) h1 hr0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
    rw [show η k =
      η₁ / ((k : ℝ) + 1) ^ r from rfl, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) r)]
    have h3 := mul_le_mul_of_nonneg_left h2 hηUB_pos.le
    rw [mul_div_cancel₀ _ hηUB_pos.ne'] at h3; linarith
  have hWn : ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ ≤ M := by
    by_cases hn : n ≤ k₀
    · exact ((hW_iter n).trans (hiter_mono n (k₀ + 1) (by omega))).trans (le_max_left _ _)
    · push Not at hn
      exact momLyapunovDecay_uniform_bound (k₀ := k₀) (K := n) (ηMax := η₁) (cθ := 1) (M := M)
        hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 one_pos hη₁_pos.le
        (fun k _ _ ↦ hprev_pos k) (fun k _ _ ↦ hη_pos k) (fun k _ _ ↦ hη_dec k)
        (fun k _ _ ↦ hη_le k) (fun k hk _ ↦ hη_ub_tail k hk)
        (fun k _ _ ↦ polyStep_prod_dec hη₁_pos hr0 k) (fun k _ _ ↦ hdrift k)
        (((hW_iter k₀).trans (hiter_mono k₀ (k₀ + 1) (Nat.le_succ k₀))).trans (le_max_left _ _))
        (fun _ ↦ (hW_iter (k₀ + 1)).trans (le_max_left _ _)) (le_max_right _ _) n hn.le le_rfl
  exact extract_pair_from_lyapunov hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g hβ0 hβ1
    (momPrevStepProd_nonneg (N := n + 1) (by omega) (fun k _ ↦ hη_pos k) (Nat.le_succ n)) hWn

/-- Theorem `thm:mom:decay` (4) (`main_extension.tex:510`): horizon-independent uniform boundedness
for the exponentially decaying step-size `expStep η₁ ν T` with `1 ≤ ν < T` and
`2 * log (T / ν) / (θ₁ * ν) ≤ η₁ ≤ momStepUB`. -/
theorem thm_mom_decay_exp {L θ₁ θ₂ R ρ σ β η₁ ν : ℝ} {T : ℕ}
    {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g (expStep η₁ ν T) β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hν1 : 1 ≤ ν) (hνT : ν < (T : ℝ))
    (hη₁_lo : 2 * Real.log ((T : ℝ) / ν) / (θ₁ * ν) ≤ η₁)
    (hη₁_ub : η₁ ≤ momStepUB L θ₁ ρ β) :
    ∀ n ≤ T,
      (∫ ω, ‖momIterate x₀ g (expStep η₁ ν T) β n ω - xStar‖ ^ 2 ∂μ ≤
        momStateCoeff β *
          momStandardBound L θ₁ θ₂ R ρ σ β η₁ 1 (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) ∧
      (∫ ω, (f (momIterate x₀ g (expStep η₁ ν T) β n ω) - f xStar) ∂μ ≤
        (L / 2) * momStateCoeff β *
          momStandardBound L θ₁ θ₂ R ρ σ β η₁ 1 (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ)) := by
  set η := expStep η₁ ν T; set α := (ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ))
  have hθ₁ := hdiss.pos_θ₁; have hν_pos : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hT_pos : (0 : ℝ) < T := hν_pos.trans hνT
  have hT1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.cast_pos.mp hT_pos)
  have hratio_gt1 : 1 < (T : ℝ) / ν := (one_lt_div hν_pos).mpr hνT
  have hlog_pos := Real.log_pos hratio_gt1
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le (by positivity) hη₁_lo
  have hα_eq : α = ((T : ℝ) / ν) ^ ((1 : ℝ) / (T : ℝ)) := by
    simp only [α]
    rw [show -(1 : ℝ) / (T : ℝ) = -((1 : ℝ) / (T : ℝ)) by ring,
      Real.rpow_neg (div_nonneg hν_pos.le hT_pos.le),
      ← Real.inv_rpow (div_nonneg hν_pos.le hT_pos.le), inv_div]
  have hα_gt1 : 1 < α := by rw [hα_eq]; exact Real.one_lt_rpow hratio_gt1 (by positivity)
  have hα_pos : 0 < α := one_pos.trans hα_gt1
  have hα_powT : α ^ T = (T : ℝ) / ν := by
    rw [hα_eq, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hT_pos.le hν_pos.le),
      one_div_mul_cancel hT_pos.ne', Real.rpow_one]
  have hη_eq : ∀ k, η k = η₁ / α ^ k := fun _ ↦ rfl
  have hη_pos : ∀ k, 0 < η k := fun k ↦ div_pos hη₁_pos (pow_pos hα_pos k)
  have hη_le : ∀ k, η k ≤ η₁ := fun k ↦ div_le_self hη₁_pos.le (one_le_pow₀ hα_gt1.le)
  have hη_dec : ∀ k, η k ≤ momPrevStep η k := fun k ↦ by
    cases k with
    | zero => rw [momPrevStep_zero]
    | succ m =>
      rw [momPrevStep_succ, hη_eq (m + 1), hη_eq m]
      exact div_le_div_of_nonneg_left hη₁_pos.le (pow_pos hα_pos m)
        (pow_le_pow_right₀ hα_gt1.le (Nat.le_succ m))
  have hτ_succ : ∀ m, momStepRatio η (m + 1) = α⁻¹ := fun m ↦ by
    rw [momStepRatio_succ, hη_eq (m + 1), hη_eq m, pow_succ]
    field_simp [hη₁_pos.ne', hα_pos.ne']
  have hprod_dec : ∀ k, momPrevStepProd η (k + 1) ≤ momPrevStepProd η k := fun k ↦ by
    match k with
    | 0 => simp [momPrevStepProd_def]
    | 1 =>
      rw [momPrevStepProd_succ, momPrevStepProd_succ, momStepRatio_zero (hη_pos 0).ne', mul_one,
        hτ_succ 0]
      have h10 : η 1 ≤ η 0 := by simpa only [momPrevStep_succ] using hη_dec 1
      exact (mul_le_of_le_one_right (hη_pos 1).le (inv_le_one_of_one_le₀ hα_gt1.le)).trans h10
    | m + 2 =>
      rw [momPrevStepProd_succ, momPrevStepProd_succ, hτ_succ (m + 1), hτ_succ m]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [momPrevStep_succ] using hη_dec (m + 2)) (inv_nonneg.mpr hα_pos.le)
  have hdrift : ∀ k < T, 1 * θ₁ * η k ≤ 3 * θ₁ * η k / 2 - (1 - momStepRatio η k) := fun k hk ↦ by
    cases k with
    | zero =>
      rw [momStepRatio_zero (hη_pos 0).ne', sub_self, sub_zero]
      linarith [mul_pos hθ₁ (hη_pos 0)]
    | succ m =>
      rw [hτ_succ m]
      have h1τ : 1 - α⁻¹ ≤ Real.log ((T : ℝ) / ν) / (T : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hα_pos); rw [Real.log_inv] at h1
        have hlogα : Real.log α = Real.log ((T : ℝ) / ν) / (T : ℝ) := by
          rw [hα_eq, Real.log_rpow (by positivity), one_div_mul_eq_div]
        linarith
      have hη_lb : η₁ * ν / (T : ℝ) ≤ η (m + 1) := by
        rw [hη_eq (m + 1)]
        have hpow := (pow_le_pow_right₀ hα_gt1.le hk.le).trans_eq hα_powT
        calc η₁ * ν / (T : ℝ) = η₁ / ((T : ℝ) / ν) := by field_simp [hT_pos.ne', hν_pos.ne']
          _ ≤ η₁ / α ^ (m + 1) := div_le_div_of_nonneg_left hη₁_pos.le (pow_pos hα_pos _) hpow
      have h2 : Real.log ((T : ℝ) / ν) / (T : ℝ) ≤ θ₁ * (η₁ * ν / (T : ℝ)) / 2 := by
        have hm := mul_le_mul_of_nonneg_left hη₁_lo (show 0 ≤ θ₁ * ν by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at hm
        have hd := div_le_div_of_nonneg_right hm (show 0 ≤ 2 * (T : ℝ) by positivity)
        linarith [show 2 * Real.log ((T : ℝ) / ν) / (2 * (T : ℝ)) =
            Real.log ((T : ℝ) / ν) / (T : ℝ) by ring,
          show θ₁ * ν * η₁ / (2 * (T : ℝ)) = θ₁ * (η₁ * ν / (T : ℝ)) / 2 by ring]
      linarith [show θ₁ * (η₁ * ν / (T : ℝ)) / 2 ≤ θ₁ * η (m + 1) / 2 by nlinarith]
  intro n hn
  have hWn := momLyapunovDecay_standard_bound (K := T) (ηMax := η₁) (cθ := 1)
    hL hsmooth hmin hdiss horacle hx₀_meas hx₀_L2 hβ0 hβ1 one_pos (hη_pos 0) (hη_le 0)
    (fun k _ ↦ (hη_pos k).trans_le (hη_dec k)) (fun k _ ↦ hη_pos k) (fun k _ ↦ hη_dec k)
    (fun k _ ↦ hη_le k) (fun k _ ↦ (hη_le k).trans hη₁_ub) (fun k _ ↦ hprod_dec k)
    (fun k hk ↦ hdrift k hk) n hn
  exact extract_pair_from_lyapunov hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
    horacle.memLp_g hβ0 hβ1 (momPrevStepProd_nonneg (N := T) hT1 (fun k _ ↦ hη_pos k) hn) hWn

end MainSchedules

/-- Case-1 threshold incompatibility (`thm:mom:decay` (1), `main_extension.tex:505–507`): on any
nontrivial real inner product space, `L`-smoothness and `R`-dissipativity force `θ₁ ≤ L`, so the
standing step-size upper bound `momStepUB L θ₁ ρ β` is strictly smaller than the polynomial-decay
lower bound `2 / θ₁`. Thus no initial step-size `η₁` can satisfy both bounds simultaneously. -/
theorem erratum_thm_mom_decay_poly_threshold_incompatible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {L θ₁ θ₂ R ρ β : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hL : 0 < L) (hsmooth : IsLSmooth L f gradf)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    momStepUB L θ₁ ρ β < 2 / θ₁ ∧ ¬ ∃ η₁ : ℝ, 2 / θ₁ ≤ η₁ ∧ η₁ ≤ momStepUB L θ₁ ρ β := by
  have hθ₁ : 0 < θ₁ := hdiss.pos_θ₁
  have hθ₁L : θ₁ ≤ L := Optimization.IsRDissipative.le_lipschitz_const (exists_ne 0) hsmooth hdiss
  have hden : 0 < 2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2 := by positivity
  have hlt : θ₁ / (2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2) < 2 / θ₁ := by
    rw [div_lt_div_iff₀ hden hθ₁]
    have hsq : θ₁ ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hθ₁L
    have h1β : 0 < (1 - β) ^ 2 := sq_pos_of_pos (sub_pos.mpr hβ1)
    have hfac : 1 < 4 * ((1 - β) ^ 2 + 1) * (ρ + 1) := by nlinarith
    nlinarith [sq_pos_of_pos hL]
  have hlt' : momStepUB L θ₁ ρ β < 2 / θ₁ :=
    lt_of_le_of_lt (min_le_right _ _) hlt
  exact ⟨hlt', by rintro ⟨η₁, hlo, hhi⟩; linarith⟩

end Papers.arxiv_2201_10245
