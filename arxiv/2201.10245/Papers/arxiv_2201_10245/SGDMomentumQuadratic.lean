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

public import Papers.arxiv_2201_10245.Defs

/-!
# Core Momentum SGD Lemmas and Lyapunov Drift under Quadratic Dissipativity

Core step-difference lemmas, auxiliary iterate bounds, and one-step momentum Lyapunov drift
inequality for Section 3.3 and Appendix B of
Xiaoyu Wang and Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum
Variants* (`arXiv:2201.10245v1`), lines 474–525 and 783–1036 of `main_extension.tex`.

## Main results

* `lem_mom_1_zero`, `lem_mom_1` (, L786, proof L812): conditional and
  unconditional $L^2$ step-difference bounds for momentum SGD (`n = 0` base case and `n + 1`
  general step; the formal inequality matches proof L812 with `≤` and factor `2`, correcting the
  printed `=` without factor `2` at L788).
* `lem_mom_2_const`, `lem_mom_2_decay` (, L816): conditional $L^2$ bounds on
  `momTildeIterate` for constant (`τ_n = 1`) and decaying (`τ_n ∈ [0, 1]`) step-size ratios.
* `momLyapunovDecay_one_step`: unconditional one-step Lyapunov drift inequality for
  `momLyapunovDecay`.
* Downstream uniform boundedness theorems live in `SGDMomentumSchedules.lean` (`thm_mom_const`,
  `thm_mom_decay_poly`, `thm_mom_decay_exp`,
  `erratum_thm_mom_decay_poly_threshold_incompatible`) and `SGDMomentumBandwidth.lean`
  (`thm_mom_decay_linear`, `thm_mom_decay_cosine`, `thm_mom_band`, `nonvacuity_mom_quadratic`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Momentum Lyapunov potentials (`thm:mom:const`, `thm:mom:decay`, `thm:mom:band`) -/

/-- Momentum Lyapunov weight `γ_β = β * (1 - β + (1 - β)⁻¹)`. -/
@[expose] def momGammaBeta (β : ℝ) : ℝ := β * (1 - β + (1 - β)⁻¹)

theorem momGammaBeta_def (β : ℝ) : momGammaBeta β = β * (1 - β + (1 - β)⁻¹) := rfl

@[simp, grind =]
theorem momGammaBeta_apply (β : ℝ) : momGammaBeta β = β * (1 - β + (1 - β)⁻¹) := rfl

/-- Positivity of `momGammaBeta β` for `β ∈ (0, 1)`. -/
theorem momGammaBeta_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < momGammaBeta β := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ1
  have h2 : 0 < (1 - β)⁻¹ := inv_pos.mpr h1
  rw [momGammaBeta_def]; positivity

/-- Shifted step-ratio product `η_{n-1} * τ_{n-1}` with `n = 0` value `η 0 * momStepRatio η 0`. -/
@[expose] def momPrevStepProd (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => η 0 * momStepRatio η 0
  | n + 1 => η n * momStepRatio η n

theorem momPrevStepProd_def (η : ℕ → ℝ) (n : ℕ) :
    momPrevStepProd η n = match n with
      | 0 => η 0 * momStepRatio η 0
      | k + 1 => η k * momStepRatio η k := by cases n <;> rfl

@[simp, grind =]
theorem momPrevStepProd_zero (η : ℕ → ℝ) : momPrevStepProd η 0 = η 0 * momStepRatio η 0 := rfl

@[simp, grind =]
theorem momPrevStepProd_succ (η : ℕ → ℝ) (n : ℕ) :
    momPrevStepProd η (n + 1) = η n * momStepRatio η n := rfl

/-- Nonnegativity of `momPrevStepProd η n` for `n ≤ N` when `1 ≤ N` and `η > 0` on `k < N`. -/
theorem momPrevStepProd_nonneg {η : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hη : ∀ k < N, 0 < η k) {n : ℕ} (hn : n ≤ N) :
    0 ≤ momPrevStepProd η n := by
  match n with
  | 0 =>
    rw [momPrevStepProd_zero, momStepRatio_zero (hη 0 (by omega)).ne', mul_one]
    exact (hη 0 (by omega)).le
  | 1 =>
    rw [momPrevStepProd_succ, momStepRatio_zero (hη 0 (by omega)).ne', mul_one]
    exact (hη 0 (by omega)).le
  | m + 2 =>
    rw [momPrevStepProd_succ, momStepRatio_succ]
    exact mul_nonneg (hη (m + 1) (by omega)).le
      (div_nonneg (hη (m + 1) (by omega)).le (hη m (by omega)).le)

/-- Constant-step-size momentum Lyapunov function `W_n`. -/
@[expose] def momLyapunovConst {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ)
    (β ηConst : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 +
    ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2 +
    2 * ηConst * momGammaBeta β * (f (momPrevIterate x₀ g η β n ω) - f xStar)

theorem momLyapunovConst_def {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ)
    (β ηConst : ℝ) (n : ℕ) (ω : Ω) :
    momLyapunovConst f xStar x₀ g η β ηConst n ω =
      ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 +
        ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2 +
        2 * ηConst * momGammaBeta β * (f (momPrevIterate x₀ g η β n ω) - f xStar) := rfl

/-- Time-varying momentum Lyapunov function `W_n`. -/
@[expose] def momLyapunovDecay {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ)
    (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 +
    ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2 +
    2 * momGammaBeta β * momPrevStepProd η n * (f (momPrevIterate x₀ g η β n ω) - f xStar)

theorem momLyapunovDecay_def {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (xStar : E) (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ)
    (β : ℝ) (n : ℕ) (ω : Ω) :
    momLyapunovDecay f xStar x₀ g η β n ω =
      ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 +
        ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2 +
        2 * momGammaBeta β * momPrevStepProd η n *
          (f (momPrevIterate x₀ g η β n ω) - f xStar) := rfl

/-- Explicit one-step Lyapunov jump ceiling given step-ratio bound `s` and second-moment bound `M`.
-/
@[expose] def momJumpBound (L ρ σ β ηMax s M : ℝ) : ℝ :=
  let ΔSq := 3 * ((1 + β * s) ^ 2 + (β * s) ^ 2) * M +
    3 * ηMax ^ 2 * (1 - β) ^ 2 * ((1 + ρ) * L ^ 2 * M + σ ^ 2)
  ((1 + β ^ 2) / (1 - β) ^ 2 + 2) * (ΔSq + M) + ηMax * s * momGammaBeta β * L * M

theorem momJumpBound_def (L ρ σ β ηMax s M : ℝ) :
    momJumpBound L ρ σ β ηMax s M =
      ((1 + β ^ 2) / (1 - β) ^ 2 + 2) *
        ((3 * ((1 + β * s) ^ 2 + (β * s) ^ 2) * M +
          3 * ηMax ^ 2 * (1 - β) ^ 2 * ((1 + ρ) * L ^ 2 * M + σ ^ 2)) + M) +
      ηMax * s * momGammaBeta β * L * M := rfl

/-! ### Private algebraic, measurability, and integrability helpers -/

section Helpers

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma iterate_sub_xStar_eq_tilde_sub {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {β : ℝ} (hβ1 : β ≠ 1) (xStar : E) (n : ℕ) (ω : Ω) :
    momIterate x₀ g η β n ω - xStar =
      (momTildeIterate x₀ g η β n ω - xStar) -
        (β / (1 - β)) • (momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  rw [momTildeIterate_def]
  set x := momIterate x₀ g η β n ω
  set xp := momPrevIterate x₀ g η β n ω
  have h1 : ((1 - β)⁻¹ • (x - β • xp) - xStar) - (β / (1 - β)) • (x - xp) =
      ((1 - β)⁻¹ - β / (1 - β)) • x +
        (β / (1 - β) - β * (1 - β)⁻¹) • xp - xStar := by module
  have hc1 : (1 - β)⁻¹ - β / (1 - β) = 1 := by field_simp [h1β]
  have hc2 : β / (1 - β) - β * (1 - β)⁻¹ = 0 := by ring
  rw [h1, hc1, hc2, one_smul, zero_smul, add_zero]

/-- Pointwise squared-norm bound on `x_n - xStar` via `x̃_n - xStar` and `x_n - x_{n-1}`. -/
theorem norm_sub_xStar_sq_le_tilde_add_step {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {β : ℝ} (hβ1 : β ≠ 1) (xStar : E) (n : ℕ) (ω : Ω) :
    ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 ≤
      (1 + β ^ 2 / (1 - β) ^ 2) *
        (‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 +
          ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
  rw [iterate_sub_xStar_eq_tilde_sub hβ1 xStar n ω]
  set u := momTildeIterate x₀ g η β n ω - xStar
  set v := momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω
  set c := β / (1 - β)
  have htri : ‖u - c • v‖ ≤ ‖u‖ + |c| * ‖v‖ :=
    (norm_sub_le u (c • v)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hcs : (‖u‖ + |c| * ‖v‖) ^ 2 ≤ (1 + c ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hsq : 0 ≤ (|c| * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hid : (‖u‖ + |c| * ‖v‖) ^ 2 + (|c| * ‖u‖ - ‖v‖) ^ 2 =
        (1 + c ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      calc (‖u‖ + |c| * ‖v‖) ^ 2 + (|c| * ‖u‖ - ‖v‖) ^ 2
          = (1 + |c| ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
        _ = (1 + c ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by rw [sq_abs]
    linarith
  have hc2 : c ^ 2 = β ^ 2 / (1 - β) ^ 2 := by simp [c, div_pow]
  rw [← hc2]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma vel_succ_eq_inv_smul_sub {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {β : ℝ} {n : ℕ} (hη : η n ≠ 0) (ω : Ω) :
    momVelocity g β (n + 1) ω =
      (η n)⁻¹ • (momIterate x₀ g η β n ω - momIterate x₀ g η β (n + 1) ω) := by
  have h1 : momIterate x₀ g η β n ω - momIterate x₀ g η β (n + 1) ω =
      η n • momVelocity g β (n + 1) ω := by
    simp only [momIterate_succ, sub_sub_cancel]
  rw [h1, inv_smul_smul₀ hη]

/-- Two-step momentum difference identity expressing `x_{n+2} - x_{n+1}` via `x_{n+1} - x_n` and
`g_{n+1}`. -/
theorem step_succ_eq {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {β : ℝ} {n : ℕ} (hη : η n ≠ 0) (ω : Ω) :
    momIterate x₀ g η β (n + 2) ω - momIterate x₀ g η β (n + 1) ω =
      (η (n + 1) * β / η n) • (momIterate x₀ g η β (n + 1) ω - momIterate x₀ g η β n ω) -
        (η (n + 1) * (1 - β)) • g (n + 1) ω := by
  have h1 : momIterate x₀ g η β (n + 2) ω - momIterate x₀ g η β (n + 1) ω =
      -(η (n + 1) • (β • momVelocity g β (n + 1) ω + (1 - β) • g (n + 1) ω)) := by
    simp only [momIterate_succ, momVelocity_succ, sub_sub_cancel_left]
  rw [h1, vel_succ_eq_inv_smul_sub (x₀ := x₀) (η := η) hη ω]
  set d := momIterate x₀ g η β (n + 1) ω - momIterate x₀ g η β n ω
  have hneg : momIterate x₀ g η β n ω - momIterate x₀ g η β (n + 1) ω = -d := (neg_sub _ _).symm
  rw [hneg]
  have hmod : -(η (n + 1) • (β • ((η n)⁻¹ • -d) + (1 - β) • g (n + 1) ω)) =
      (η (n + 1) * β * (η n)⁻¹) • d - (η (n + 1) * (1 - β)) • g (n + 1) ω := by module
  rw [hmod, div_eq_mul_inv]

private lemma tilde_succ_sub_xStar_eq {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    {β : ℝ} (hβ1 : β ≠ 1) {n : ℕ} (hη : momPrevStep η n ≠ 0) (xStar : E) (ω : Ω) :
    momTildeIterate x₀ g η β (n + 1) ω - xStar =
      momStepRatio η n • (momTildeIterate x₀ g η β n ω - xStar) +
        (1 - momStepRatio η n) • (momIterate x₀ g η β n ω - xStar) -
        η n • g n ω := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  cases n with
  | zero =>
    rw [momPrevStep_zero] at hη
    rw [momStepRatio_zero hη, one_smul, sub_self, zero_smul, add_zero,
      momTildeIterate_zero x₀ g η hβ1 ω, momTildeIterate_succ]
    have hx1 : momIterate x₀ g η β 1 ω = x₀ ω - η 0 • (1 - β) • g 0 ω := by
      simp only [momIterate_succ, momIterate_zero, momVelocity_succ, momVelocity_zero,
        smul_zero, zero_add]
    rw [hx1, momIterate_zero]
    have hmod : (1 - β)⁻¹ • (x₀ ω - η 0 • (1 - β) • g 0 ω - β • x₀ ω) - xStar =
        ((1 - β)⁻¹ * (1 - β)) • x₀ ω - ((1 - β)⁻¹ * (1 - β)) • (η 0 • g 0 ω) - xStar := by
      module
    rw [hmod, inv_mul_cancel₀ h1β, one_smul, one_smul]
    abel
  | succ m =>
    rw [momPrevStep_succ] at hη
    rw [momStepRatio_succ, momTildeIterate_succ, momTildeIterate_succ]
    have hstep : momIterate x₀ g η β (m + 1 + 1) ω =
        momIterate x₀ g η β (m + 1) ω -
          η (m + 1) • (β • momVelocity g β (m + 1) ω + (1 - β) • g (m + 1) ω) := by
      simp only [momIterate_succ, momVelocity_succ]
    rw [hstep, vel_succ_eq_inv_smul_sub (x₀ := x₀) (η := η) hη ω]
    have hc1 : (1 - β)⁻¹ * (1 - β + η (m + 1) * (β * (η m)⁻¹)) =
        η (m + 1) / η m * (1 - β)⁻¹ + (1 - η (m + 1) / η m) := by field_simp [h1β, hη]; ring
    have hc2 : -((1 - β)⁻¹ * (η (m + 1) * (β * (η m)⁻¹))) =
        -(η (m + 1) / η m * ((1 - β)⁻¹ * β)) := by field_simp [h1β, hη]
    have hc3 : (1 - β)⁻¹ * (η (m + 1) * (1 - β)) = η (m + 1) := by field_simp [h1β]
    calc (1 - β)⁻¹ • (momIterate x₀ g η β (m + 1) ω -
            η (m + 1) • (β • ((η m)⁻¹ • (momIterate x₀ g η β m ω -
              momIterate x₀ g η β (m + 1) ω)) + (1 - β) • g (m + 1) ω) -
            β • momIterate x₀ g η β (m + 1) ω) - xStar
        = ((1 - β)⁻¹ * (1 - β + η (m + 1) * (β * (η m)⁻¹))) •
            momIterate x₀ g η β (m + 1) ω +
          (-((1 - β)⁻¹ * (η (m + 1) * (β * (η m)⁻¹)))) •
            momIterate x₀ g η β m ω -
          ((1 - β)⁻¹ * (η (m + 1) * (1 - β))) • g (m + 1) ω - xStar := by module
      _ = (η (m + 1) / η m * (1 - β)⁻¹ + (1 - η (m + 1) / η m)) •
            momIterate x₀ g η β (m + 1) ω +
          (-(η (m + 1) / η m * ((1 - β)⁻¹ * β))) •
            momIterate x₀ g η β m ω -
          η (m + 1) • g (m + 1) ω - xStar := by rw [hc1, hc2, hc3]
      _ = (η (m + 1) / η m) • ((1 - β)⁻¹ •
            (momIterate x₀ g η β (m + 1) ω -
              β • momIterate x₀ g η β m ω) - xStar) +
          (1 - η (m + 1) / η m) • (momIterate x₀ g η β (m + 1) ω - xStar) -
          η (m + 1) • g (m + 1) ω := by module

private lemma global_dissipative_of_isRDissipative {f : E → ℝ} {gradf : E → E} {xStar : E}
    {L θ₁ θ₂ R : ℝ} (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R) (x : E) :
    θ₁ * ‖x - xStar‖ ^ 2 - max θ₂ ((θ₁ + L) * R ^ 2) ≤ ⟪x - xStar, gradf x⟫_ℝ := by
  by_cases hxR : R ≤ ‖x - xStar‖
  · exact le_trans (sub_le_sub_left (le_max_left _ _) _) (hdiss.inner_ge hxR)
  · push Not at hxR
    have hL : 0 ≤ L := hsmooth.nonneg; have hθ₁ : 0 < θ₁ := hdiss.pos_θ₁
    have hlip : ‖gradf x‖ ≤ L * ‖x - xStar‖ := by
      simpa [hstat] using hsmooth.lipschitz x xStar
    have hcs := (abs_le.mp (abs_real_inner_le_norm (x - xStar) (gradf x))).1
    have h1 : ‖x - xStar‖ * ‖gradf x‖ ≤ L * ‖x - xStar‖ ^ 2 := by
      calc ‖x - xStar‖ * ‖gradf x‖ ≤ ‖x - xStar‖ * (L * ‖x - xStar‖) :=
            mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
        _ = L * ‖x - xStar‖ ^ 2 := by ring
    have hsq : ‖x - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR.le 2
    have h2 : (θ₁ + L) * ‖x - xStar‖ ^ 2 ≤ (θ₁ + L) * R ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hmax : (θ₁ + L) * R ^ 2 ≤ max θ₂ ((θ₁ + L) * R ^ 2) := le_max_right _ _
    linarith

/-- Strong measurability of the shifted momentum iterate `momPrevIterate`. -/
theorem prevIterate_stronglyMeasurable {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (n : ℕ) : StronglyMeasurable[ℱ n] (momPrevIterate x₀ g η β n) := by
  have hadapt := ProbabilityTheory.sgdMomentumIter_stronglyAdapted (η := η) (β := β) hx₀ hg
  cases n with
  | zero => exact hx₀
  | succ m => exact (hadapt m).mono (ℱ.mono (Nat.le_succ m))

/-- Square-integrability of the shifted momentum iterate `momPrevIterate`. -/
theorem prevIterate_memLp {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hx₀ : MemLp x₀ 2 μ) (hg : ∀ k, MemLp (g k) 2 μ) (n : ℕ) :
    MemLp (momPrevIterate x₀ g η β n) 2 μ := by
  cases n with
  | zero => exact hx₀
  | succ m => exact ProbabilityTheory.sgdMomentumIter_memLp hx₀ hg m

private lemma tildeIterate_stronglyMeasurable {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (n : ℕ) : StronglyMeasurable[ℱ n] (momTildeIterate x₀ g η β n) := by
  have hx := ProbabilityTheory.sgdMomentumIter_stronglyAdapted (η := η) (β := β) hx₀ hg n
  have hprev := prevIterate_stronglyMeasurable (η := η) (β := β) hx₀ hg n
  exact (hx.sub (hprev.const_smul β)).const_smul (1 - β)⁻¹

/-- Square-integrability of the auxiliary momentum iterate `momTildeIterate`. -/
theorem tildeIterate_memLp {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hx₀ : MemLp x₀ 2 μ) (hg : ∀ k, MemLp (g k) 2 μ) (n : ℕ) :
    MemLp (momTildeIterate x₀ g η β n) 2 μ := by
  have hx := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀ hg n
  have hprev := prevIterate_memLp (η := η) (β := β) hx₀ hg n
  exact (hx.sub (hprev.const_smul β)).const_smul (1 - β)⁻¹

private lemma integrable_inner_of_memLp {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  have hdom := ((hu.integrable_norm_pow (by norm_num)).add
    (hv.integrable_norm_pow (by norm_num))).const_mul ((1 : ℝ) / 2)
  refine hdom.mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  have hsq : 0 ≤ (‖u ω‖ - ‖v ω‖) ^ 2 := sq_nonneg _
  have hid : 2 * (‖u ω‖ * ‖v ω‖) + (‖u ω‖ - ‖v ω‖) ^ 2 = ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 := by ring
  change |⟪u ω, v ω⟫_ℝ| ≤ (1 / 2) * (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2)
  linarith

/-- Stationarity at a global minimizer of an `L`-smooth objective function. -/
theorem grad_eq_zero_of_isMin {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x) :
    gradf xStar = 0 := by
  by_contra hne
  have hpos : 0 < ‖gradf xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hL_nn : 0 ≤ L := hsmooth.nonneg
  let t : ℝ := 1 / (L + 1)
  have ht_pos : 0 < t := by positivity
  have hsand := (abs_le.mp (hsmooth.abs_sub_sub_inner_le xStar (xStar - t • gradf xStar))).2
  have hsub : (xStar - t • gradf xStar) - xStar = -(t • gradf xStar) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg ht_pos.le, mul_pow] at hsand
  have hmf : 0 ≤ f (xStar - t • gradf xStar) - f xStar := sub_nonneg.mpr (hmin _)
  have hlt : (L / 2) * t ^ 2 < t := by
    have h1 : (L / 2) * t < 1 := by
      dsimp only [t]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
    have hm := mul_lt_mul_of_pos_right h1 ht_pos
    linarith [show (L / 2) * t * t = (L / 2) * t ^ 2 by ring]
  have hstrict := mul_lt_mul_of_pos_right hlt hpos
  linarith

/-- Integrability of objective suboptimality `f (u ω) - f xStar` for an `L^2` random variable `u`.
-/
theorem integrable_obj_sub_of_isLSmooth {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    {u : Ω → E} (hu_meas : StronglyMeasurable u) (hu_L2 : MemLp u 2 μ) :
    Integrable (fun ω ↦ f (u ω) - f xStar) μ := by
  have hminOn : IsMinOn f univ xStar := fun x _ ↦ hmin x
  have hdom : Integrable (fun ω ↦ L / 2 * ‖u ω - xStar‖ ^ 2) μ :=
    ((hu_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)).const_mul (L / 2)
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (u ω) - f xStar) μ :=
    ((hsmooth.continuous.sub continuous_const).comp_stronglyMeasurable hu_meas).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (u ω)))]
  exact hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hminOn (u ω)

/-- Additive decomposition of the expected momentum Lyapunov function `momLyapunovDecay`. -/
theorem integral_momLyapunovDecay_split {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (n : ℕ) :
    ∫ ω, momLyapunovDecay f xStar x₀ g η β n ω ∂μ =
      (∫ ω, ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 ∂μ) +
        (∫ ω, ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2 ∂μ) +
        2 * momGammaBeta β * momPrevStepProd η n *
          (∫ ω, (f (momPrevIterate x₀ g η β n ω) - f xStar) ∂μ) := by
  have hx_L2 := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 hg_L2 n
  have hp_meas := prevIterate_stronglyMeasurable (η := η) (β := β) hx₀_meas hg_meas n
  have hp_L2 := prevIterate_memLp (η := η) (β := β) hx₀_L2 hg_L2 n
  have ht_L2 := tildeIterate_memLp (η := η) (β := β) hx₀_L2 hg_L2 n
  have h1 : Integrable (fun ω ↦ ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2) μ :=
    (ht_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun ω ↦ ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) μ :=
    (hx_L2.sub hp_L2).integrable_norm_pow (by norm_num)
  have h12 : Integrable (fun ω ↦ ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 +
      ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) μ := h1.add h2
  have h3 := integrable_obj_sub_of_isLSmooth hsmooth hmin (hp_meas.mono (ℱ.le n)) hp_L2
  simp only [momLyapunovDecay_def]
  rw [integral_add h12 (h3.const_mul (2 * momGammaBeta β * momPrevStepProd η n)),
    integral_add h1 h2, integral_const_mul]

end Helpers

/-! ### Step-difference and auxiliary iterate lemmas (`lem:mom:1`, `lem:mom:2`) -/

section CoreLemmas

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- Base case `n = 0` of Lemma `lem:mom:1`: conditional and unconditional $L^2$ identity for
the initial momentum step `x₁ - x₀`. -/
theorem lem_mom_1_zero {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ} :
    (μ[fun ω ↦ ‖momIterate x₀ g η β 1 ω - momIterate x₀ g η β 0 ω‖ ^ 2 | ℱ 0] =ᵐ[μ]
      fun ω ↦ η 0 ^ 2 * (1 - β) ^ 2 * μ[fun ω' ↦ ‖g 0 ω'‖ ^ 2 | ℱ 0] ω) ∧
    (∫ ω, ‖momIterate x₀ g η β 1 ω - momIterate x₀ g η β 0 ω‖ ^ 2 ∂μ =
      η 0 ^ 2 * (1 - β) ^ 2 * ∫ ω, ‖g 0 ω‖ ^ 2 ∂μ) := by
  have hpt : (fun ω ↦ ‖momIterate x₀ g η β 1 ω - momIterate x₀ g η β 0 ω‖ ^ 2) =
      fun ω ↦ (η 0 ^ 2 * (1 - β) ^ 2) * ‖g 0 ω‖ ^ 2 := by
    ext ω
    rw [momIterate_succ, momIterate_zero, sub_sub_cancel_left, momVelocity_succ, momVelocity_zero,
      smul_zero, zero_add, smul_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_pow]
  refine ⟨?_, by rw [hpt, integral_const_mul]⟩
  rw [hpt]
  exact condExp_smul (η 0 ^ 2 * (1 - β) ^ 2) (fun ω ↦ ‖g 0 ω‖ ^ 2) (ℱ 0)

/-- Conditional and unconditional $L^2$ step-difference inequality for momentum SGD at step `n + 1`
(`lem:mom:1`). -/
theorem lem_mom_1 {L : ℝ} {f : E → ℝ} {gradf : E → E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η : ℕ → ℝ} {β ρ σ : ℝ} (hsmooth : IsLSmooth L f gradf)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hηn : 0 < η n) (hηn1 : 0 < η (n + 1)) :
    (μ[fun ω ↦ ‖momIterate x₀ g η β (n + 2) ω - momIterate x₀ g η β (n + 1) ω‖ ^ 2 |
        ℱ (n + 1)] ≤ᵐ[μ]
      fun ω ↦
        (η (n + 1) ^ 2 * β ^ 2 / η n ^ 2) *
            ‖momIterate x₀ g η β (n + 1) ω - momIterate x₀ g η β n ω‖ ^ 2 +
          η (n + 1) ^ 2 * (1 - β) ^ 2 * μ[fun ω' ↦ ‖g (n + 1) ω'‖ ^ 2 | ℱ (n + 1)] ω +
          (2 * η (n + 1) ^ 2 * β * (1 - β) / η n) *
            (f (momIterate x₀ g η β n ω) - f (momIterate x₀ g η β (n + 1) ω) +
              L / 2 * ‖momIterate x₀ g η β (n + 1) ω - momIterate x₀ g η β n ω‖ ^ 2)) ∧
    (∫ ω, ‖momIterate x₀ g η β (n + 2) ω - momIterate x₀ g η β (n + 1) ω‖ ^ 2 ∂μ ≤
      (η (n + 1) ^ 2 * β ^ 2 / η n ^ 2) *
          (∫ ω, ‖momIterate x₀ g η β (n + 1) ω - momIterate x₀ g η β n ω‖ ^ 2 ∂μ) +
        η (n + 1) ^ 2 * (1 - β) ^ 2 * (∫ ω, ‖g (n + 1) ω‖ ^ 2 ∂μ) +
        (2 * η (n + 1) ^ 2 * β * (1 - β) / η n) *
          ∫ ω, (f (momIterate x₀ g η β n ω) - f (momIterate x₀ g η β (n + 1) ω) +
            L / 2 * ‖momIterate x₀ g η β (n + 1) ω - momIterate x₀ g η β n ω‖ ^ 2) ∂μ) := by
  let x := momIterate x₀ g η β
  let d : Ω → E := fun ω ↦ x (n + 1) ω - x n ω
  let u : Ω → E := fun ω ↦ x n ω - x (n + 1) ω
  let a : ℝ := η (n + 1) * β / η n
  let b : ℝ := η (n + 1) * (1 - β)
  let c : ℝ := 2 * η (n + 1) ^ 2 * β * (1 - β) / η n
  have hadapt := ProbabilityTheory.sgdMomentumIter_stronglyAdapted
    (η := η) (β := β) hx₀_meas horacle.stronglyMeasurable_g
  have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have hd_meas : StronglyMeasurable[ℱ (n + 1)] d :=
    (hadapt (n + 1)).sub ((hadapt n).mono (ℱ.mono (Nat.le_succ n)))
  have hu_meas : StronglyMeasurable[ℱ (n + 1)] u :=
    ((hadapt n).mono (ℱ.mono (Nat.le_succ n))).sub (hadapt (n + 1))
  have hd_sq : Integrable (fun ω ↦ ‖d ω‖ ^ 2) μ :=
    ((hmem (n + 1)).sub (hmem n)).integrable_norm_pow (by norm_num)
  have hg_sq : Integrable (fun ω ↦ ‖g (n + 1) ω‖ ^ 2) μ :=
    (horacle.memLp_g (n + 1)).integrable_norm_pow (by norm_num)
  have hu_L2 : MemLp u 2 μ := (hmem n).sub (hmem (n + 1))
  have hinner_int := integrable_inner_of_memLp hu_L2 (horacle.memLp_g (n + 1))
  have hexpand : (fun ω ↦ ‖x (n + 2) ω - x (n + 1) ω‖ ^ 2) =
      ((a ^ 2) • (fun ω ↦ ‖d ω‖ ^ 2) + (b ^ 2) • (fun ω ↦ ‖g (n + 1) ω‖ ^ 2)) +
        c • (fun ω ↦ ⟪u ω, g (n + 1) ω⟫_ℝ) := by
    ext ω
    have hstep := step_succ_eq (x₀ := x₀) (g := g) (η := η) (β := β) hηn.ne' ω
    change x (n + 2) ω - x (n + 1) ω = a • d ω - b • g (n + 1) ω at hstep
    rw [hstep, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, conj_trivial, u, d]
    have hneg : ⟪x (n + 1) ω - x n ω, g (n + 1) ω⟫_ℝ = -⟪x n ω - x (n + 1) ω, g (n + 1) ω⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    rw [hneg]
    have hc_eq : 2 * (a * (b * -⟪x n ω - x (n + 1) ω, g (n + 1) ω⟫_ℝ)) =
        -(c * ⟪x n ω - x (n + 1) ω, g (n + 1) ω⟫_ℝ) := by simp only [a, b, c]; ring
    linarith
  have hcond_d : μ[(a ^ 2) • (fun ω ↦ ‖d ω‖ ^ 2) | ℱ (n + 1)] =
      (a ^ 2) • (fun ω ↦ ‖d ω‖ ^ 2) :=
    condExp_of_stronglyMeasurable (ℱ.le (n + 1))
      ((hd_meas.norm.pow 2).const_smul (a ^ 2)) (hd_sq.smul (a ^ 2))
  have hc_nonneg : 0 ≤ c := by
    have : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le; simp only [c]; positivity
  have hcond_ae :
      μ[fun ω ↦ ‖x (n + 2) ω - x (n + 1) ω‖ ^ 2 | ℱ (n + 1)] ≤ᵐ[μ]
        fun ω ↦
          (η (n + 1) ^ 2 * β ^ 2 / η n ^ 2) * ‖d ω‖ ^ 2 +
            η (n + 1) ^ 2 * (1 - β) ^ 2 * μ[fun ω' ↦ ‖g (n + 1) ω'‖ ^ 2 | ℱ (n + 1)] ω +
            c * (f (x n ω) - f (x (n + 1) ω) + L / 2 * ‖d ω‖ ^ 2) := by
    rw [hexpand]
    filter_upwards [condExp_add ((hd_sq.smul (a ^ 2)).add (hg_sq.smul (b ^ 2)))
        (hinner_int.smul c) (ℱ (n + 1)),
      condExp_add (hd_sq.smul (a ^ 2)) (hg_sq.smul (b ^ 2)) (ℱ (n + 1)),
      condExp_smul (b ^ 2) (fun ω ↦ ‖g (n + 1) ω‖ ^ 2) (ℱ (n + 1)),
      condExp_smul c (fun ω ↦ ⟪u ω, g (n + 1) ω⟫_ℝ) (ℱ (n + 1)),
      horacle.condExp_inner_left_ae_eq hu_meas hu_L2] with ω h1 h2 hg hi hin
    rw [h1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 hg hi hin ⊢
    rw [h2, hcond_d, hg, hi, hin]; simp only [Pi.smul_apply, smul_eq_mul]
    have ha2 : a ^ 2 = η (n + 1) ^ 2 * β ^ 2 / η n ^ 2 := by simp [a, div_pow, mul_pow]
    have hb2 : b ^ 2 = η (n + 1) ^ 2 * (1 - β) ^ 2 := by simp [b, mul_pow]
    have hlip := (abs_le.mp (hsmooth.abs_sub_sub_inner_le (x (n + 1) ω) (x n ω))).1
    have hcomm : ⟪gradf (x (n + 1) ω), x n ω - x (n + 1) ω⟫_ℝ =
        ⟪u ω, gradf (x (n + 1) ω)⟫_ℝ := real_inner_comm _ _
    have hnorm : ‖x n ω - x (n + 1) ω‖ ^ 2 = ‖d ω‖ ^ 2 := by simp [d, norm_sub_rev]
    rw [hcomm, hnorm] at hlip
    have hlip' : ⟪u ω, gradf (x (n + 1) ω)⟫_ℝ ≤
        f (x n ω) - f (x (n + 1) ω) + L / 2 * ‖d ω‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlip' hc_nonneg
    rw [ha2, hb2]
    linarith
  refine ⟨hcond_ae, ?_⟩
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) μ := fun k ↦ by
    have hdom_k : Integrable (fun ω ↦ |f 0| + ‖gradf 0‖ * ‖x k ω‖ + L / 2 * ‖x k ω‖ ^ 2) μ :=
      ((integrable_const _).add (((hmem k).integrable one_le_two).norm.const_mul _)).add
        (((hmem k).integrable_norm_pow (by norm_num)).const_mul (L / 2))
    refine hdom_k.mono' (hsmooth.continuous.comp_stronglyMeasurable
      ((hadapt k).mono (ℱ.le k))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0 := abs_sub_le_iff.mp (hsmooth.abs_sub_sub_inner_le 0 (x k ω))
    have hcs := abs_real_inner_le_norm (gradf 0) (x k ω)
    simp only [sub_zero] at h0; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (f 0), (abs_le.mp hcs).1],
      by linarith [le_abs_self (f 0), (abs_le.mp hcs).2]⟩
  let f1 : Ω → ℝ := fun ω ↦ (η (n + 1) ^ 2 * β ^ 2 / η n ^ 2) * ‖d ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    η (n + 1) ^ 2 * (1 - β) ^ 2 * μ[fun ω' ↦ ‖g (n + 1) ω'‖ ^ 2 | ℱ (n + 1)] ω
  let f3 : Ω → ℝ := fun ω ↦ c * (f (x n ω) - f (x (n + 1) ω) + L / 2 * ‖d ω‖ ^ 2)
  have hf1 : Integrable f1 μ := hd_sq.const_mul _
  have hf2 : Integrable f2 μ := integrable_condExp.const_mul _
  have hf3 : Integrable f3 μ :=
    (((hf_int n).sub (hf_int (n + 1))).add (hd_sq.const_mul (L / 2))).const_mul c
  have hmono := integral_mono_ae integrable_condExp ((hf1.add hf2).add hf3) hcond_ae
  have hadd12 : ∫ ω, (f1 + f2 + f3) ω ∂μ = (∫ ω, (f1 + f2) ω ∂μ) + ∫ ω, f3 ω ∂μ :=
    integral_add (hf1.add hf2) hf3
  have hadd1 : ∫ ω, (f1 + f2) ω ∂μ = (∫ ω, f1 ω ∂μ) + ∫ ω, f2 ω ∂μ := integral_add hf1 hf2
  rw [integral_condExp (ℱ.le (n + 1)), hadd12, hadd1] at hmono
  simp only [f1, f2, f3, integral_const_mul, integral_condExp (ℱ.le (n + 1))] at hmono
  exact hmono

/-- Conditional $L^2$ bound for `momTildeIterate` when `momStepRatio η n ∈ [0, 1]`
(`lem:mom:2` part (ii)). -/
theorem lem_mom_2_decay {L θ₁ θ₂ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β ρ σ : ℝ}
    (hsmooth : IsLSmooth L f gradf)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hη_prev : momPrevStep η n ≠ 0) (hηn : 0 < η n)
    (hτ0 : 0 ≤ momStepRatio η n) (hτ1 : momStepRatio η n ≤ 1)
    (hdiss_at : ∀ ω, θ₁ * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 - θ₂ ≤
      ⟪momIterate x₀ g η β n ω - xStar, gradf (momIterate x₀ g η β n ω)⟫_ℝ) :
    μ[fun ω ↦ ‖momTildeIterate x₀ g η β (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        momStepRatio η n * ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
          (2 * η n * θ₁ - (1 - momStepRatio η n)) * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 +
          2 * η n * θ₂ + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
          (2 * β * momStepRatio η n * η n / (1 - β)) *
            (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
              L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
  let x := momIterate x₀ g η β; let xprev := momPrevIterate x₀ g η β
  let xtilde := momTildeIterate x₀ g η β; let τ := momStepRatio η n
  let u : Ω → E := fun ω ↦ xtilde n ω - xStar; let v : Ω → E := fun ω ↦ x n ω - xStar
  have hu_meas : StronglyMeasurable[ℱ n] u :=
    (tildeIterate_stronglyMeasurable (η := η) (β := β) hx₀_meas horacle.stronglyMeasurable_g n).sub
      stronglyMeasurable_const
  have hv_meas : StronglyMeasurable[ℱ n] v :=
    (ProbabilityTheory.sgdMomentumIter_stronglyAdapted (η := η) (β := β) hx₀_meas
      horacle.stronglyMeasurable_g n).sub stronglyMeasurable_const
  have hu_L2 : MemLp u 2 μ :=
    (tildeIterate_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g n).sub (memLp_const xStar)
  have hv_L2 : MemLp v 2 μ :=
    (ProbabilityTheory.sgdMomentumIter_memLp hx₀_L2 horacle.memLp_g n).sub (memLp_const xStar)
  let q : Ω → ℝ := fun ω ↦ ‖τ • u ω + (1 - τ) • v ω‖ ^ 2
  have hq_meas : StronglyMeasurable[ℱ n] q :=
    ((hu_meas.const_smul τ).add (hv_meas.const_smul (1 - τ))).norm.pow 2
  have hq_int : Integrable q μ :=
    ((hu_L2.const_smul τ).add (hv_L2.const_smul (1 - τ))).integrable_norm_pow (by norm_num)
  have hg_sq : Integrable (fun ω ↦ ‖g n ω‖ ^ 2) μ :=
    (horacle.memLp_g n).integrable_norm_pow (by norm_num)
  have hinu_int := integrable_inner_of_memLp hu_L2 (horacle.memLp_g n)
  have hinv_int := integrable_inner_of_memLp hv_L2 (horacle.memLp_g n)
  have hexpand : (fun ω ↦ ‖xtilde (n + 1) ω - xStar‖ ^ 2) =
      ((q + (η n ^ 2) • (fun ω ↦ ‖g n ω‖ ^ 2)) -
        (2 * τ * η n) • (fun ω ↦ ⟪u ω, g n ω⟫_ℝ)) -
        (2 * (1 - τ) * η n) • (fun ω ↦ ⟪v ω, g n ω⟫_ℝ) := by
    ext ω
    have hrec := tilde_succ_sub_xStar_eq (x₀ := x₀) (g := g) (η := η) hβ1.ne hη_prev xStar ω
    change xtilde (n + 1) ω - xStar = (τ • u ω + (1 - τ) • v ω) - η n • g n ω at hrec
    rw [hrec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, conj_trivial]; ring
  have hq_cond := condExp_of_stronglyMeasurable (ℱ.le n) hq_meas hq_int
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  rw [hexpand]
  filter_upwards [condExp_sub (((hq_int.add (hg_sq.smul (η n ^ 2))).sub
      (hinu_int.smul (2 * τ * η n)))) (hinv_int.smul (2 * (1 - τ) * η n)) (ℱ n),
    condExp_sub (hq_int.add (hg_sq.smul (η n ^ 2))) (hinu_int.smul (2 * τ * η n)) (ℱ n),
    condExp_add hq_int (hg_sq.smul (η n ^ 2)) (ℱ n),
    condExp_smul (η n ^ 2) (fun ω ↦ ‖g n ω‖ ^ 2) (ℱ n),
    condExp_smul (2 * τ * η n) (fun ω ↦ ⟪u ω, g n ω⟫_ℝ) (ℱ n),
    condExp_smul (2 * (1 - τ) * η n) (fun ω ↦ ⟪v ω, g n ω⟫_ℝ) (ℱ n),
    horacle.condExp_inner_left_ae_eq hu_meas hu_L2,
    horacle.condExp_inner_left_ae_eq hv_meas hv_L2] with ω c1 c2 c3 cg ciu civ eiu eiv
  rw [c1]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at c2 c3 cg ciu civ eiu eiv ⊢
  rw [c2, c3, hq_cond, cg, ciu, civ, eiu, eiv]
  have hq_le : q ω ≤ τ * ‖u ω‖ ^ 2 + (1 - τ) * ‖v ω‖ ^ 2 := by
    simp only [q]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hcs : 2 * ⟪u ω, v ω⟫_ℝ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm (u ω) (v ω))).2
      have h2 : 0 ≤ (‖u ω‖ - ‖v ω‖) ^ 2 := sq_nonneg _; linarith
    have hprod : 0 ≤ τ * (1 - τ) := mul_nonneg hτ0 h1τ
    have hmul := mul_le_mul_of_nonneg_left hcs hprod
    have hquad_id :
        τ ^ 2 * ‖u ω‖ ^ 2 + 2 * (τ * ((1 - τ) * ⟪u ω, v ω⟫_ℝ)) + (1 - τ) ^ 2 * ‖v ω‖ ^ 2 =
          τ * ‖u ω‖ ^ 2 + (1 - τ) * ‖v ω‖ ^ 2 -
            τ * (1 - τ) * (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 - 2 * ⟪u ω, v ω⟫_ℝ) := by ring
    linarith
  have hu_eq : u ω = v ω - (β / (1 - β)) • (xprev n ω - x n ω) := by
    have hsub := iterate_sub_xStar_eq_tilde_sub (x₀ := x₀) (g := g) (η := η) hβ1.ne xStar n ω
    change v ω = u ω - (β / (1 - β)) • (x n ω - xprev n ω) at hsub
    have hneg : xprev n ω - x n ω = -(x n ω - xprev n ω) := (neg_sub _ _).symm
    rw [hneg, smul_neg, sub_neg_eq_add]; exact eq_add_of_sub_eq hsub.symm
  have hlip := (abs_le.mp (hsmooth.abs_sub_sub_inner_le (x n ω) (xprev n ω))).1
  have hcomm : ⟪gradf (x n ω), xprev n ω - x n ω⟫_ℝ =
      ⟪xprev n ω - x n ω, gradf (x n ω)⟫_ℝ := real_inner_comm _ _
  have hnorm : ‖xprev n ω - x n ω‖ ^ 2 = ‖x n ω - xprev n ω‖ ^ 2 := by rw [norm_sub_rev]
  rw [hcomm, hnorm] at hlip
  have hlip' : ⟪xprev n ω - x n ω, gradf (x n ω)⟫_ℝ ≤
      f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2 := by linarith
  have hdiss_v := hdiss_at ω
  have hinner_u : -⟪u ω, gradf (x n ω)⟫_ℝ ≤
      -(θ₁ * ‖v ω‖ ^ 2 - θ₂) +
        (β / (1 - β)) * (f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2) := by
    rw [hu_eq, inner_sub_left, inner_smul_left]; simp only [conj_trivial]
    have hcoeff_nn : 0 ≤ β / (1 - β) := div_nonneg hβ0.le h1β.le
    linarith [mul_le_mul_of_nonneg_left hlip' hcoeff_nn]
  have halg :
      2 * τ * η n * (-(θ₁ * ‖v ω‖ ^ 2 - θ₂) +
        (β / (1 - β)) * (f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2)) +
      2 * (1 - τ) * η n * (-(θ₁ * ‖v ω‖ ^ 2 - θ₂)) =
      -2 * η n * θ₁ * ‖v ω‖ ^ 2 + 2 * η n * θ₂ +
        (2 * β * τ * η n / (1 - β)) *
          (f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2) := by
    field_simp [h1β.ne']; ring
  have h2τη_nn : 0 ≤ 2 * τ * η n := by positivity
  have h21τη_nn : 0 ≤ 2 * (1 - τ) * η n := by positivity
  have hv_inner : -⟪v ω, gradf (x n ω)⟫_ℝ ≤ -(θ₁ * ‖v ω‖ ^ 2 - θ₂) := by linarith
  linarith [mul_le_mul_of_nonneg_left hinner_u h2τη_nn,
    mul_le_mul_of_nonneg_left hv_inner h21τη_nn]

/-- Conditional $L^2$ bound for `momTildeIterate` when `momStepRatio η n = 1`
(`lem:mom:2` part (i)). -/
theorem lem_mom_2_const {L θ₁ θ₂ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β ρ σ : ℝ}
    (hsmooth : IsLSmooth L f gradf)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hη_prev : momPrevStep η n ≠ 0) (hηn : 0 < η n)
    (hτ_eq : momStepRatio η n = 1)
    (hdiss_at : ∀ ω, θ₁ * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 - θ₂ ≤
      ⟪momIterate x₀ g η β n ω - xStar, gradf (momIterate x₀ g η β n ω)⟫_ℝ) :
    μ[fun ω ↦ ‖momTildeIterate x₀ g η β (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
          2 * θ₁ * η n * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 +
          2 * θ₂ * η n + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
          (2 * β * η n / (1 - β)) *
            (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
              L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
  have h := lem_mom_2_decay hsmooth horacle hx₀_meas hx₀_L2 hβ0 hβ1 hη_prev hηn
    (by linarith) (by linarith) hdiss_at
  filter_upwards [h] with ω hω
  rw [hτ_eq] at hω
  have hsimp :
      (1 : ℝ) * ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
          (2 * η n * θ₁ - (1 - (1 : ℝ))) * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 +
          2 * η n * θ₂ + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
        2 * β * 1 * η n / (1 - β) *
          (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
            L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) =
      ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
        2 * θ₁ * η n * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 +
        2 * θ₂ * η n + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
        2 * β * η n / (1 - β) *
          (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
            L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
    ring
  linarith

end CoreLemmas

/-! ### One-step momentum Lyapunov drift (`momLyapunovDecay_one_step`) -/

section LyapunovDrift

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Second-moment upper bound on the stochastic gradient `g k` via `L`-smoothness at `xStar`. -/
theorem integral_g_sq_le_lip {L ρ σ β : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_L2 : MemLp x₀ 2 μ) (k : ℕ) :
    ∫ ω, ‖g k ω‖ ^ 2 ∂μ ≤
      (ρ + 1) * L ^ 2 * (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) + σ ^ 2 := by
  have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have hx_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β k ω - xStar‖ ^ 2) μ :=
    ((hmem k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have h1 := horacle.integral_norm_sq_le k
  have hgrad_le : ∫ ω, ‖gradf (momIterate x₀ g η β k ω)‖ ^ 2 ∂μ ≤
      L ^ 2 * ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ := by
    refine (integral_mono ((horacle.memLp_grad k).integrable_norm_pow (by norm_num))
      (hx_sq.const_mul (L ^ 2)) fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
    have hl := hsmooth.lipschitz (momIterate x₀ g η β k ω) xStar
    rw [hstat, sub_zero] at hl
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
    linarith [show (L * ‖momIterate x₀ g η β k ω - xStar‖) ^ 2 =
      L ^ 2 * ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 by ring]
  have hρ : 0 ≤ ρ := horacle.nonneg_ρ
  have hmul := mul_le_mul_of_nonneg_left hgrad_le (by linarith : 0 ≤ ρ + 1)
  linarith

private lemma lem_mom_2_decay_integral {L θ₁ θ₂ R ρ σ β : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hη_prev : 0 < momPrevStep η k) (hηk : 0 < η k)
    (hτ0 : 0 ≤ momStepRatio η k) (hτ1 : momStepRatio η k ≤ 1) :
    ∫ ω, ‖momTildeIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      momStepRatio η k * (∫ ω, ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) -
        (2 * η k * θ₁ - (1 - momStepRatio η k)) *
          (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) +
        2 * η k * max θ₂ ((θ₁ + L) * R ^ 2) + η k ^ 2 * (∫ ω, ‖g k ω‖ ^ 2 ∂μ) +
        (2 * β * momStepRatio η k * η k / (1 - β)) *
          ((∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ) -
            (∫ ω, (f (momIterate x₀ g η β k ω) - f xStar) ∂μ) +
            L / 2 * (∫ ω, ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2 ∂μ)) := by
  have hstat : gradf xStar = 0 := grad_eq_zero_of_isMin hsmooth hmin
  let θ₂Eff := max θ₂ ((θ₁ + L) * R ^ 2)
  let τ := momStepRatio η k
  have hadapt := ProbabilityTheory.sgdMomentumIter_stronglyAdapted
    (η := η) (β := β) hx₀_meas horacle.stronglyMeasurable_g
  have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have hp_meas := prevIterate_stronglyMeasurable (η := η) (β := β) hx₀_meas
    horacle.stronglyMeasurable_g
  have hp_L2 := prevIterate_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have ht_L2 := tildeIterate_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
  have hx_sq : Integrable (fun ω ↦ ‖momIterate x₀ g η β k ω - xStar‖ ^ 2) μ :=
    ((hmem k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have ht_sq : Integrable (fun ω ↦ ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2) μ :=
    ((ht_L2 k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hd_sq : Integrable (fun ω ↦
      ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2) μ :=
    ((hmem k).sub (hp_L2 k)).integrable_norm_pow (by norm_num)
  have hf_prev : Integrable (fun ω ↦ f (momPrevIterate x₀ g η β k ω) - f xStar) μ :=
    integrable_obj_sub_of_isLSmooth hsmooth hmin ((hp_meas k).mono (ℱ.le k)) (hp_L2 k)
  have hf_curr : Integrable (fun ω ↦ f (momIterate x₀ g η β k ω) - f xStar) μ :=
    integrable_obj_sub_of_isLSmooth hsmooth hmin ((hadapt k).mono (ℱ.le k)) (hmem k)
  have hlem2 := lem_mom_2_decay hsmooth horacle hx₀_meas hx₀_L2 hβ0 hβ1 hη_prev.ne' hηk hτ0 hτ1
    (fun ω ↦ global_dissipative_of_isRDissipative hsmooth hstat hdiss _)
  let p1 : Ω → ℝ := fun ω ↦ τ * ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2
  let p2 : Ω → ℝ := fun ω ↦ (2 * η k * θ₁ - (1 - τ)) * ‖momIterate x₀ g η β k ω - xStar‖ ^ 2
  let p3 : Ω → ℝ := fun _ ↦ 2 * η k * θ₂Eff
  let p4 : Ω → ℝ := fun ω ↦ η k ^ 2 * μ[fun ω' ↦ ‖g k ω'‖ ^ 2 | ℱ k] ω
  let p5 : Ω → ℝ := fun ω ↦ (2 * β * τ * η k / (1 - β)) *
    ((f (momPrevIterate x₀ g η β k ω) - f xStar) - (f (momIterate x₀ g η β k ω) - f xStar) +
      L / 2 * ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2)
  have hp1 : Integrable p1 μ := ht_sq.const_mul _
  have hp2 : Integrable p2 μ := hx_sq.const_mul _
  have hp3 : Integrable p3 μ := integrable_const _
  have hp4 : Integrable p4 μ := integrable_condExp.const_mul _
  have hp5 : Integrable p5 μ := ((hf_prev.sub hf_curr).add (hd_sq.const_mul (L / 2))).const_mul _
  have hae : μ[fun ω ↦ ‖momTildeIterate x₀ g η β (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      (((p1 - p2) + p3) + p4) + p5 := by
    filter_upwards [hlem2] with ω hω
    simp only [p1, p2, p3, p4, p5, Pi.add_apply, Pi.sub_apply]
    have : f (momPrevIterate x₀ g η β k ω) - f (momIterate x₀ g η β k ω) =
        (f (momPrevIterate x₀ g η β k ω) - f xStar) -
          (f (momIterate x₀ g η β k ω) - f xStar) := by ring
    linarith
  have hm := integral_mono_ae integrable_condExp ((((hp1.sub hp2).add hp3).add hp4).add hp5) hae
  have hp12 : Integrable (fun ω ↦ p1 ω - p2 ω) μ := hp1.sub hp2
  have hp123 : Integrable (fun ω ↦ p1 ω - p2 ω + p3 ω) μ := hp12.add hp3
  have hp1234 : Integrable (fun ω ↦ p1 ω - p2 ω + p3 ω + p4 ω) μ := hp123.add hp4
  simp only [Pi.add_apply, Pi.sub_apply] at hm
  rw [integral_condExp (ℱ.le k), integral_add hp1234 hp5, integral_add hp123 hp4,
    integral_add hp12 hp3, integral_sub hp1 hp2] at hm
  have hreal1 : μ.real Set.univ = 1 := by simp [Measure.real_def]
  simp only [p1, p2, p3, p4, p5, integral_const_mul, integral_const, smul_eq_mul, hreal1,
    one_mul, integral_condExp (ℱ.le k)] at hm
  have hfp : Integrable (fun ω ↦ (f (momPrevIterate x₀ g η β k ω) - f xStar) -
      (f (momIterate x₀ g η β k ω) - f xStar)) μ := hf_prev.sub hf_curr
  rw [integral_add hfp (hd_sq.const_mul (L / 2)), integral_sub hf_prev hf_curr,
    integral_const_mul] at hm
  exact hm

private lemma lem_mom_1_step_integral {L ρ σ β : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hη_prev : 0 < momPrevStep η k) (hηk : 0 < η k) :
    ∫ ω, ‖momIterate x₀ g η β (k + 1) ω - momIterate x₀ g η β k ω‖ ^ 2 ∂μ ≤
      (momStepRatio η k ^ 2 * β ^ 2) *
          (∫ ω, ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2 ∂μ) +
        η k ^ 2 * (1 - β) ^ 2 * (∫ ω, ‖g k ω‖ ^ 2 ∂μ) +
        (2 * β * (1 - β) * momStepRatio η k * η k) *
          ((∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ) -
            (∫ ω, (f (momIterate x₀ g η β k ω) - f xStar) ∂μ) +
            L / 2 * (∫ ω, ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2 ∂μ)) := by
  cases k with
  | zero =>
    simp only [momPrevIterate_zero, momIterate_zero, sub_self, norm_zero, zero_pow two_ne_zero,
      integral_zero, mul_zero, zero_add, add_zero]
    have h0 := (lem_mom_1_zero (x₀ := x₀) (g := g) (η := η) (β := β) (ℱ := ℱ) (μ := μ)).2
    simp only [momIterate_zero] at h0
    exact h0.le
  | succ m =>
    rw [momPrevStep_succ] at hη_prev
    have hadapt := ProbabilityTheory.sgdMomentumIter_stronglyAdapted
      (η := η) (β := β) hx₀_meas horacle.stronglyMeasurable_g
    have hmem := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
    have hp_meas := prevIterate_stronglyMeasurable (η := η) (β := β) hx₀_meas
      horacle.stronglyMeasurable_g
    have hp_L2 := prevIterate_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g
    have hd_sq : Integrable (fun ω ↦
        ‖momIterate x₀ g η β (m + 1) ω - momPrevIterate x₀ g η β (m + 1) ω‖ ^ 2) μ :=
      ((hmem (m + 1)).sub (hp_L2 (m + 1))).integrable_norm_pow (by norm_num)
    have hf_prev := integrable_obj_sub_of_isLSmooth hsmooth hmin
      ((hp_meas (m + 1)).mono (ℱ.le (m + 1))) (hp_L2 (m + 1))
    have hf_curr := integrable_obj_sub_of_isLSmooth hsmooth hmin
      ((hadapt (m + 1)).mono (ℱ.le (m + 1))) (hmem (m + 1))
    have h1 := (lem_mom_1 hsmooth horacle hx₀_meas hx₀_L2 hβ0 hβ1 hη_prev hηk).2
    have hsplit : ∫ ω, (f (momIterate x₀ g η β m ω) - f (momIterate x₀ g η β (m + 1) ω) +
          L / 2 * ‖momIterate x₀ g η β (m + 1) ω - momIterate x₀ g η β m ω‖ ^ 2) ∂μ =
        (∫ ω, (f (momPrevIterate x₀ g η β (m + 1) ω) - f xStar) ∂μ) -
          (∫ ω, (f (momIterate x₀ g η β (m + 1) ω) - f xStar) ∂μ) +
          L / 2 * (∫ ω, ‖momIterate x₀ g η β (m + 1) ω -
            momPrevIterate x₀ g η β (m + 1) ω‖ ^ 2 ∂μ) := by
      have hfun : (fun ω ↦ f (momIterate x₀ g η β m ω) - f (momIterate x₀ g η β (m + 1) ω) +
            L / 2 * ‖momIterate x₀ g η β (m + 1) ω - momIterate x₀ g η β m ω‖ ^ 2) =
          fun ω ↦ (f (momPrevIterate x₀ g η β (m + 1) ω) - f xStar) -
            (f (momIterate x₀ g η β (m + 1) ω) - f xStar) +
            L / 2 * ‖momIterate x₀ g η β (m + 1) ω -
              momPrevIterate x₀ g η β (m + 1) ω‖ ^ 2 := by
        ext ω; simp only [momPrevIterate_succ]; ring
      have hfp : Integrable (fun ω ↦ (f (momPrevIterate x₀ g η β (m + 1) ω) - f xStar) -
          (f (momIterate x₀ g η β (m + 1) ω) - f xStar)) μ := hf_prev.sub hf_curr
      rw [hfun, integral_add hfp (hd_sq.const_mul (L / 2)), integral_sub hf_prev hf_curr,
        integral_const_mul]
    rw [hsplit] at h1
    have hc1 : η (m + 1) ^ 2 * β ^ 2 / η m ^ 2 = momStepRatio η (m + 1) ^ 2 * β ^ 2 := by
      simp only [momStepRatio_succ]; field_simp [hη_prev.ne']
    have hc2 : 2 * η (m + 1) ^ 2 * β * (1 - β) / η m =
        2 * β * (1 - β) * momStepRatio η (m + 1) * η (m + 1) := by
      simp only [momStepRatio_succ]; field_simp [hη_prev.ne']
    rw [hc1, hc2] at h1
    simpa only [momPrevIterate_succ] using h1

/-- One-step unconditional drift inequality for the time-varying momentum Lyapunov function
`momLyapunovDecay` whenever `momStepRatio η k ∈ [0, 1]` and `η k` satisfies the step-size bound. -/
theorem momLyapunovDecay_one_step {L θ₁ θ₂ R ρ σ β : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : IsLSmooth L f gradf) (hmin : ∀ x, f xStar ≤ f x)
    (hdiss : IsRDissipative gradf xStar θ₁ θ₂ R)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hη_prev : 0 < momPrevStep η k) (hηk : 0 < η k)
    (hτ0 : 0 ≤ momStepRatio η k) (hτ1 : momStepRatio η k ≤ 1)
    (hη_ub : η k ≤ min ((1 - β ^ 2) / (β * L * (1 - β + (1 - β)⁻¹)))
      (θ₁ / (2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2))) :
    ∫ ω, momLyapunovDecay f xStar x₀ g η β (k + 1) ω ∂μ ≤
      (∫ ω, momLyapunovDecay f xStar x₀ g η β k ω ∂μ) -
        (3 * θ₁ * η k / 2 - (1 - momStepRatio η k)) *
          (∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) +
        2 * max θ₂ ((θ₁ + L) * R ^ 2) * η k +
        ((1 - β) ^ 2 + 1) * σ ^ 2 * η k ^ 2 +
        2 * momGammaBeta β * (momPrevStepProd η (k + 1) - momPrevStepProd η k) *
          (∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ) := by
  have hstat : gradf xStar = 0 := grad_eq_zero_of_isMin hsmooth hmin
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hρ : 0 ≤ ρ := horacle.nonneg_ρ
  let τ := momStepRatio η k
  have hlem2_int := lem_mom_2_decay_integral hsmooth hmin hdiss horacle hx₀_meas hx₀_L2
    hβ0 hβ1 hη_prev hηk hτ0 hτ1
  have hstep_bound := lem_mom_1_step_integral hsmooth hmin horacle hx₀_meas hx₀_L2
    hβ0 hβ1 hη_prev hηk
  have hg_bound := integral_g_sq_le_lip hsmooth hstat horacle hx₀_L2 k
  have hη_ub1 : η k ≤ (1 - β ^ 2) / (β * L * (1 - β + (1 - β)⁻¹)) :=
    hη_ub.trans (min_le_left _ _)
  have hη_ub2 : η k ≤ θ₁ / (2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2) :=
    hη_ub.trans (min_le_right _ _)
  have hquad_η : ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2 * η k ^ 2 ≤ θ₁ * η k / 2 := by
    have hden : 0 < 2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hη_ub2 hden.le
    rw [mul_div_cancel₀ _ hden.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hηk.le
    linarith [show 2 * ((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2 * η k * η k =
      2 * (((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2 * η k ^ 2) by ring]
  rw [integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
      horacle.memLp_g (k + 1),
    integral_momLyapunovDecay_split hsmooth hmin hx₀_meas hx₀_L2 horacle.stronglyMeasurable_g
      horacle.memLp_g k]
  simp only [momPrevIterate_succ]
  have hγ_sum : 2 * β * τ * η k / (1 - β) + 2 * β * (1 - β) * τ * η k =
      2 * momGammaBeta β * momPrevStepProd η (k + 1) := by
    rw [momGammaBeta_def, momPrevStepProd_succ]; simp only [τ]; field_simp [h1β.ne']; ring
  have hd_coeff : τ ^ 2 * β ^ 2 +
      (2 * β * τ * η k / (1 - β) + 2 * β * (1 - β) * τ * η k) * (L / 2) ≤ 1 := by
    have hden : 0 < β * L * (1 - β + (1 - β)⁻¹) := by
      have : 0 < (1 - β)⁻¹ := inv_pos.mpr h1β; positivity
    have h1 : η k * (β * L * (1 - β + (1 - β)⁻¹)) ≤ 1 - β ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hη_ub1 hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hm
    have hτ_sq : τ ^ 2 ≤ 1 := by nlinarith
    have hτ_prod : τ * (η k * (β * L * (1 - β + (1 - β)⁻¹))) ≤ 1 - β ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hτ0).trans (mul_le_of_le_one_left (by nlinarith) hτ1)
    have halg : (2 * β * τ * η k / (1 - β) + 2 * β * (1 - β) * τ * η k) * (L / 2) =
        τ * (η k * (β * L * (1 - β + (1 - β)⁻¹))) := by field_simp [h1β.ne']; ring
    rw [halg]; nlinarith
  have ht_le : τ * (∫ ω, ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ) ≤
      ∫ ω, ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ :=
    mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) hτ1
  have hd_le := mul_le_mul_of_nonneg_right hd_coeff
    (integral_nonneg (μ := μ) fun ω ↦
      sq_nonneg ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖)
  have hg_mul := mul_le_mul_of_nonneg_left hg_bound (show 0 ≤ ((1 - β) ^ 2 + 1) * η k ^ 2 by
    positivity)
  have hq_mul := mul_le_mul_of_nonneg_right hquad_η
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖momIterate x₀ g η β k ω - xStar‖)
  set I_t := ∫ ω, ‖momTildeIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ
  set I_d := ∫ ω, ‖momIterate x₀ g η β k ω - momPrevIterate x₀ g η β k ω‖ ^ 2 ∂μ
  set I_x := ∫ ω, ‖momIterate x₀ g η β k ω - xStar‖ ^ 2 ∂μ
  set I_g := ∫ ω, ‖g k ω‖ ^ 2 ∂μ
  set I_fp := ∫ ω, (f (momPrevIterate x₀ g η β k ω) - f xStar) ∂μ
  set I_fc := ∫ ω, (f (momIterate x₀ g η β k ω) - f xStar) ∂μ
  have hcancel :
      (2 * β * τ * η k / (1 - β)) * (I_fp - I_fc) + (2 * β * (1 - β) * τ * η k) * (I_fp - I_fc) +
        2 * momGammaBeta β * momPrevStepProd η (k + 1) * I_fc =
      2 * momGammaBeta β * momPrevStepProd η k * I_fp +
        2 * momGammaBeta β * (momPrevStepProd η (k + 1) - momPrevStepProd η k) * I_fp := by
    linear_combination (I_fp - I_fc) * hγ_sum
  have hnoise_id : η k ^ 2 * I_g + η k ^ 2 * (1 - β) ^ 2 * I_g = ((1 - β) ^ 2 + 1) * η k ^ 2 * I_g
      := by ring
  have hnoise_rhs : ((1 - β) ^ 2 + 1) * η k ^ 2 * ((ρ + 1) * L ^ 2 * I_x + σ ^ 2) =
      (((1 - β) ^ 2 + 1) * (ρ + 1) * L ^ 2 * η k ^ 2) * I_x + ((1 - β) ^ 2 + 1) * σ ^ 2 * η k ^ 2
      := by ring
  have h32 : (2 * η k * θ₁ - (1 - τ)) * I_x - (θ₁ * η k / 2) * I_x =
      (3 * θ₁ * η k / 2 - (1 - τ)) * I_x := by ring
  have h2θ : 2 * η k * max θ₂ ((θ₁ + L) * R ^ 2) = 2 * max θ₂ ((θ₁ + L) * R ^ 2) * η k := by ring
  have hstep_comb :
      (τ ^ 2 * β ^ 2 + (2 * β * τ * η k / (1 - β) + 2 * β * (1 - β) * τ * η k) * (L / 2)) * I_d =
      (τ ^ 2 * β ^ 2) * I_d + (2 * β * τ * η k / (1 - β)) * (L / 2 * I_d) +
        (2 * β * (1 - β) * τ * η k) * (L / 2 * I_d) := by ring
  dsimp only [τ] at ht_le hd_le hcancel h32 hstep_comb
  linarith

end LyapunovDrift

end Papers.arxiv_2201_10245
