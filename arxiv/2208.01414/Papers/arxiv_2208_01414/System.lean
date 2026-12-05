module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v1 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.Defs

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Closed-Loop Trajectory, Mean Equation, and Augmented System

This module formalizes the closed-loop linear discrete mean-field stochastic (LDMFS) trajectory
`state`, its mean `meanState`, the non-fragile control output `controlOutput`, the deterministic
mean-state recurrence, the centered/augmented state reformulation `augState` with block matrices
`augA₁`, `augA₂`, `augC₁`, `augC₂`, and the quadratic-form decoupling identity from Sections 2
and 3 of Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time Stabilization for
Discrete Mean-field Stochastic Systems* (`ss.tex`,
`arXiv:2208.01414v1`).

## Main declarations

- `Papers.arxiv_2208_01414.state`, `Papers.arxiv_2208_01414.meanState`,
  `Papers.arxiv_2208_01414.controlOutput`
- `Papers.arxiv_2208_01414.state_zero`, `Papers.arxiv_2208_01414.state_succ_of_lt`,
  `Papers.arxiv_2208_01414.state_succ_of_lt_openLoop`,
  `Papers.arxiv_2208_01414.controlOutput_zero_ctrl`,
  `Papers.arxiv_2208_01414.state_succ_of_lt_unforced`,
  `Papers.arxiv_2208_01414.state_succ_of_le`
- `Papers.arxiv_2208_01414.state_measurable_pastSigma`,
  `Papers.arxiv_2208_01414.state_memLp_two`,
  `Papers.arxiv_2208_01414.indepFun_w_prod_state_α`,
  `Papers.arxiv_2208_01414.indepFun_α_state`,
  `Papers.arxiv_2208_01414.meanState_succ_of_lt`
- `Papers.arxiv_2208_01414.centeredState`,
  `Papers.arxiv_2208_01414.centeredState_integral_zero`,
  `Papers.arxiv_2208_01414.augState`, `Papers.arxiv_2208_01414.augA₁`,
  `Papers.arxiv_2208_01414.augA₂`, `Papers.arxiv_2208_01414.augC₁`,
  `Papers.arxiv_2208_01414.augC₂`, `Papers.arxiv_2208_01414.augState_succ_of_lt`,
  `Papers.arxiv_2208_01414.integral_dotProduct_state_eq_augState`,
  `Papers.arxiv_2208_01414.integral_dotProduct_state_self_eq_augState`

## Source correspondence

- Section 2:
  `Papers.arxiv_2208_01414.controlOutput`, `Papers.arxiv_2208_01414.state`,
  `Papers.arxiv_2208_01414.state_succ_of_lt`,
  `Papers.arxiv_2208_01414.state_succ_of_lt_openLoop`.
- Section 3 preamble (`\label{2019finite-system6}`, second-moment identity):
  `Papers.arxiv_2208_01414.meanState_succ_of_lt`, `Papers.arxiv_2208_01414.centeredState`,
  `Papers.arxiv_2208_01414.augState`, `Papers.arxiv_2208_01414.augA₁`,
  `Papers.arxiv_2208_01414.augA₂`, `Papers.arxiv_2208_01414.augC₁`,
  `Papers.arxiv_2208_01414.augC₂`, `Papers.arxiv_2208_01414.augState_succ_of_lt`,
  `Papers.arxiv_2208_01414.integral_dotProduct_state_eq_augState`,
  `Papers.arxiv_2208_01414.integral_dotProduct_state_self_eq_augState`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal

/-! ### Closed-loop state trajectory and mean-state equation -/

/-- Closed-loop state trajectory `x_k` of the LDMFS system under the non-fragile state-feedback
controller `ctrl` and admissible uncertainty `F`, initialized at `x_0 = ξ` and frozen for
`k ≥ T`. -/
noncomputable def state {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0 => fun _ ↦ ξ
  | k + 1 =>
    if hk : k < T then
      let k' : Fin T := ⟨k, hk⟩
      let x := state plant ctrl F noise ξ k
      let mx : Fin n → ℝ := fun i ↦ ∫ ω, x ω i ∂P
      fun ω ↦
        (plant.A₁ + plant.B * ctrl.K₁ +
            noise.α k' ω • (plant.B * deltaK₁ plant F k')) *ᵥ x ω +
          (plant.A₂ + plant.B * ctrl.K₂ +
            noise.α k' ω • (plant.B * deltaK₂ plant F k')) *ᵥ mx +
          noise.w k' ω •
            ((plant.C₁ + plant.D * ctrl.K₁ +
                noise.α k' ω • (plant.D * deltaK₁ plant F k')) *ᵥ x ω +
              (plant.C₂ + plant.D * ctrl.K₂ +
                noise.α k' ω • (plant.D * deltaK₂ plant F k')) *ᵥ mx)
    else state plant ctrl F noise ξ k

/-- Mean state trajectory `E[x_k]` defined componentwise at step `k`. -/
noncomputable def meanState {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i ↦ ∫ ω, state plant ctrl F noise ξ k ω i ∂P

/-- Non-fragile feedback actuator output `u_k^F = (K₁ + α_k ΔK₁,k) x_k + (K₂ + α_k ΔK₂,k) E[x_k]`
at step `k : Fin T`. -/
noncomputable def controlOutput {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : Fin T) (ω : Ω) : Fin m → ℝ :=
  (ctrl.K₁ + noise.α k ω • deltaK₁ plant F k) *ᵥ state plant ctrl F noise ξ k ω +
    (ctrl.K₂ + noise.α k ω • deltaK₂ plant F k) *ᵥ meanState plant ctrl F noise ξ k

/-- Definitional equation for `meanState`. -/
theorem meanState_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : ℕ) :
    meanState plant ctrl F noise ξ k = fun i ↦ ∫ ω, state plant ctrl F noise ξ k ω i ∂P :=
  rfl

/-- Definitional equation for `controlOutput`. -/
theorem controlOutput_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : Fin T) (ω : Ω) :
    controlOutput plant ctrl F noise ξ k ω =
      (ctrl.K₁ + noise.α k ω • deltaK₁ plant F k) *ᵥ state plant ctrl F noise ξ k ω +
        (ctrl.K₂ + noise.α k ω • deltaK₂ plant F k) *ᵥ meanState plant ctrl F noise ξ k :=
  rfl

/-- Initial state `x_0 = ξ`. -/
@[simp]
theorem state_zero {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (ω : Ω) :
    state plant ctrl F noise ξ 0 ω = ξ :=
  rfl

/-- Closed-loop one-step transition equation for `k < T`. -/
theorem state_succ_of_lt {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) {k : ℕ} (hk : k < T) (ω : Ω) :
    state plant ctrl F noise ξ (k + 1) ω =
      (plant.A₁ + plant.B * ctrl.K₁ +
          noise.α ⟨k, hk⟩ ω • (plant.B * deltaK₁ plant F ⟨k, hk⟩)) *ᵥ
          state plant ctrl F noise ξ k ω +
        (plant.A₂ + plant.B * ctrl.K₂ +
          noise.α ⟨k, hk⟩ ω • (plant.B * deltaK₂ plant F ⟨k, hk⟩)) *ᵥ
          meanState plant ctrl F noise ξ k +
        noise.w ⟨k, hk⟩ ω •
          ((plant.C₁ + plant.D * ctrl.K₁ +
              noise.α ⟨k, hk⟩ ω • (plant.D * deltaK₁ plant F ⟨k, hk⟩)) *ᵥ
              state plant ctrl F noise ξ k ω +
            (plant.C₂ + plant.D * ctrl.K₂ +
              noise.α ⟨k, hk⟩ ω • (plant.D * deltaK₂ plant F ⟨k, hk⟩)) *ᵥ
              meanState plant ctrl F noise ξ k) := by
  dsimp only [state]
  split_ifs
  rfl

/-- Open-loop system equation written with `controlOutput` (`u_k^F`) for `k < T`. -/
theorem state_succ_of_lt_openLoop {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) {k : ℕ} (hk : k < T) (ω : Ω) :
    state plant ctrl F noise ξ (k + 1) ω =
      plant.A₁ *ᵥ state plant ctrl F noise ξ k ω +
        plant.A₂ *ᵥ meanState plant ctrl F noise ξ k +
        plant.B *ᵥ controlOutput plant ctrl F noise ξ ⟨k, hk⟩ ω +
        noise.w ⟨k, hk⟩ ω •
          (plant.C₁ *ᵥ state plant ctrl F noise ξ k ω +
            plant.C₂ *ᵥ meanState plant ctrl F noise ξ k +
            plant.D *ᵥ controlOutput plant ctrl F noise ξ ⟨k, hk⟩ ω) := by
  rw [state_succ_of_lt plant ctrl F noise ξ hk ω, controlOutput_def]
  simp only [add_mulVec, smul_mulVec]
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec, smul_add]
  abel

/-- For the zero controller `⟨0, 0⟩` and zero uncertainty `0`, `controlOutput` vanishes
identically. -/
@[simp]
theorem controlOutput_zero_ctrl {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)
    (k : Fin T) (ω : Ω) :
    controlOutput plant ⟨0, 0⟩ 0 noise ξ k ω = 0 := by
  simp [controlOutput_def, deltaK₁_def, deltaK₂_def]

/-- Unforced system dynamics (`u_k = 0`) for `k < T`: setting `ctrl = ⟨0, 0⟩` and `F = 0`
recovers the uncontrolled LDMFS recursion. -/
theorem state_succ_of_lt_unforced {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)
    {k : ℕ} (hk : k < T) (ω : Ω) :
    state plant ⟨0, 0⟩ 0 noise ξ (k + 1) ω =
      plant.A₁ *ᵥ state plant ⟨0, 0⟩ 0 noise ξ k ω +
        plant.A₂ *ᵥ meanState plant ⟨0, 0⟩ 0 noise ξ k +
        noise.w ⟨k, hk⟩ ω •
          (plant.C₁ *ᵥ state plant ⟨0, 0⟩ 0 noise ξ k ω +
            plant.C₂ *ᵥ meanState plant ⟨0, 0⟩ 0 noise ξ k) := by
  rw [state_succ_of_lt_openLoop plant ⟨0, 0⟩ 0 noise ξ hk ω, controlOutput_zero_ctrl]
  simp only [mulVec_zero, add_zero]

/-- State trajectory remains constant for steps `k ≥ T`. -/
theorem state_succ_of_le {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) {k : ℕ} (hk : T ≤ k) :
    state plant ctrl F noise ξ (k + 1) = state plant ctrl F noise ξ k := by
  simp [state, not_lt.mpr hk]

section StateProperties

variable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
  (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)

/-- Initial mean state equals the deterministic initial condition `ξ`. -/
@[simp]
theorem meanState_zero [IsProbabilityMeasure P] :
    meanState plant ctrl F noise ξ 0 = ξ := by
  ext i
  simp [meanState]

/-- The state `x_k` is measurable with respect to the past σ-algebra `pastSigma noise k`. -/
theorem state_measurable_pastSigma :
    ∀ k : ℕ, Measurable[pastSigma noise k] (state plant ctrl F noise ξ k)
  | 0 => measurable_const
  | k + 1 => by
    by_cases hk : k < T
    · have hxk : Measurable[pastSigma noise (k + 1)] (state plant ctrl F noise ξ k) :=
        (state_measurable_pastSigma k).mono (pastSigma_mono noise (Nat.le_succ k)) le_rfl
      have hwk : Measurable[pastSigma noise (k + 1)] (noise.w ⟨k, hk⟩) :=
        w_measurable_pastSigma noise (Nat.lt_succ_self k)
      have hαk : Measurable[pastSigma noise (k + 1)] (noise.α ⟨k, hk⟩) :=
        α_measurable_pastSigma noise (Nat.lt_succ_self k)
      let mx := meanState plant ctrl F noise ξ k
      have hfun : state plant ctrl F noise ξ (k + 1) = fun ω ↦
          ((plant.A₁ + plant.B * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω +
            noise.α ⟨k, hk⟩ ω •
              ((plant.B * deltaK₁ plant F ⟨k, hk⟩) *ᵥ state plant ctrl F noise ξ k ω)) +
            ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ mx +
              noise.α ⟨k, hk⟩ ω • ((plant.B * deltaK₂ plant F ⟨k, hk⟩) *ᵥ mx)) +
            noise.w ⟨k, hk⟩ ω •
              (((plant.C₁ + plant.D * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω +
                noise.α ⟨k, hk⟩ ω •
                  ((plant.D * deltaK₁ plant F ⟨k, hk⟩) *ᵥ state plant ctrl F noise ξ k ω)) +
                ((plant.C₂ + plant.D * ctrl.K₂) *ᵥ mx +
                  noise.α ⟨k, hk⟩ ω • ((plant.D * deltaK₂ plant F ⟨k, hk⟩) *ᵥ mx))) := by
        ext ω i
        simp only [state_succ_of_lt plant ctrl F noise ξ hk ω, add_mulVec, smul_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mx]
      rw [hfun]
      exact (((measurable_mulVec _ hxk).add (hαk.smul (measurable_mulVec _ hxk))).add
          (measurable_const.add (hαk.smul measurable_const))).add
        (hwk.smul (((measurable_mulVec _ hxk).add (hαk.smul (measurable_mulVec _ hxk))).add
          (measurable_const.add (hαk.smul measurable_const))))
    · rw [state_succ_of_le plant ctrl F noise ξ (not_lt.mp hk)]
      exact (state_measurable_pastSigma k).mono (pastSigma_mono noise (Nat.le_succ k)) le_rfl

/-- Measurability of `state ... k` with respect to the ambient σ-algebra on `Ω`. -/
theorem state_measurable (k : ℕ) : Measurable (state plant ctrl F noise ξ k) :=
  (state_measurable_pastSigma plant ctrl F noise ξ k).mono (pastSigma_le noise k) le_rfl

/-- For `k : Fin T`, `w_k` is independent of `(x_k, α_k)`. -/
theorem indepFun_w_prod_state_α (k : Fin T) :
    IndepFun (noise.w k) (fun ω ↦ (state plant ctrl F noise ξ k ω, noise.α k ω)) P :=
  indepFun_w_prod_of_measurable_pastSigma noise k
    (state_measurable_pastSigma plant ctrl F noise ξ k)

/-- For `k : Fin T`, `α_k` is independent of `x_k`. -/
theorem indepFun_α_state (k : Fin T) :
    IndepFun (noise.α k) (state plant ctrl F noise ξ k) P :=
  indepFun_α_of_measurable_pastSigma noise k (state_measurable_pastSigma plant ctrl F noise ξ k)

/-- Every closed-loop state `x_k` belongs to `L²(P)`. -/
theorem state_memLp_two [IsProbabilityMeasure P] :
    ∀ k : ℕ, MemLp (state plant ctrl F noise ξ k) 2 P
  | 0 => memLp_const ξ
  | k + 1 => by
    by_cases hk : k < T
    · let k' : Fin T := ⟨k, hk⟩
      have hfun : state plant ctrl F noise ξ (k + 1) = fun ω ↦
          ((plant.A₁ + plant.B * ctrl.K₁ +
              noise.α k' ω • (plant.B * deltaK₁ plant F k')) *ᵥ state plant ctrl F noise ξ k ω +
            ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k +
              noise.α k' ω •
                ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k))) +
          noise.w k' ω •
            ((plant.C₁ + plant.D * ctrl.K₁ +
                noise.α k' ω • (plant.D * deltaK₁ plant F k')) *ᵥ state plant ctrl F noise ξ k ω +
              ((plant.C₂ + plant.D * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k +
                noise.α k' ω •
                  ((plant.D * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k))) := by
        ext ω i
        simp only [state_succ_of_lt plant ctrl F noise ξ hk ω, add_mulVec, smul_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, k']
      rw [hfun]
      exact memLp_two_bernoulliWhiteNoise_step noise k'
        (plant.A₁ + plant.B * ctrl.K₁) (plant.B * deltaK₁ plant F k')
        (plant.C₁ + plant.D * ctrl.K₁) (plant.D * deltaK₁ plant F k')
        ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k)
        ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k)
        ((plant.C₂ + plant.D * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k)
        ((plant.D * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k)
        (state_measurable_pastSigma plant ctrl F noise ξ k) (state_memLp_two k)
    · rw [state_succ_of_le plant ctrl F noise ξ (not_lt.mp hk)]
      exact state_memLp_two k

/-- Every closed-loop state `x_k` is `P`-integrable. -/
theorem state_integrable [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (state plant ctrl F noise ξ k) P :=
  (state_memLp_two plant ctrl F noise ξ k).integrable one_le_two

/-- `meanState ... k` equals the Bochner integral `∫ ω, state ... k ω ∂P`. -/
theorem meanState_eq_integral [IsProbabilityMeasure P] (k : ℕ) :
    meanState plant ctrl F noise ξ k = ∫ ω, state plant ctrl F noise ξ k ω ∂P := by
  ext i
  exact (eval_integral (fun j ↦ (state_integrable plant ctrl F noise ξ k).eval j) i).symm

private lemma meanState_noise_integrable [IsProbabilityMeasure P] {k : ℕ} (hk : k < T)
    (i : Fin n) :
    Integrable (fun ω ↦
      noise.w ⟨k, hk⟩ ω *
        ((plant.C₁ + plant.D * ctrl.K₁ +
            noise.α ⟨k, hk⟩ ω • (plant.D * deltaK₁ plant F ⟨k, hk⟩)) *ᵥ
            state plant ctrl F noise ξ k ω +
          (plant.C₂ + plant.D * ctrl.K₂ +
            noise.α ⟨k, hk⟩ ω • (plant.D * deltaK₂ plant F ⟨k, hk⟩)) *ᵥ
            meanState plant ctrl F noise ξ k) i) P := by
  let k' : Fin T := ⟨k, hk⟩
  have hxk_mem : MemLp (state plant ctrl F noise ξ k) 2 P :=
    state_memLp_two plant ctrl F noise ξ k
  have hxk_meas : Measurable (state plant ctrl F noise ξ k) :=
    state_measurable plant ctrl F noise ξ k
  have hα_prod_mem : MemLp (fun ω ↦
      noise.α k' ω * ((plant.D * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i) 2 P :=
    (memLp_two_mulVec _ hxk_mem |>.eval i).of_le_mul (c := 1)
      (((noise.α_measurable k').mul
        ((measurable_pi_apply i).comp (measurable_mulVec _ hxk_meas))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using noise.α_norm_le_one k' ω))
  have hα_const_mem : MemLp (fun ω ↦ noise.α k' ω *
      ((plant.D * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i) 2 P :=
    MemLp.of_bound ((noise.α_measurable k').mul measurable_const).aestronglyMeasurable
      ‖((plant.D * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i‖
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using noise.α_norm_le_one k' ω))
  have hrhs_mem : MemLp (fun ω ↦
      ((plant.C₁ + plant.D * ctrl.K₁ +
          noise.α k' ω • (plant.D * deltaK₁ plant F k')) *ᵥ
          state plant ctrl F noise ξ k ω +
        (plant.C₂ + plant.D * ctrl.K₂ +
          noise.α k' ω • (plant.D * deltaK₂ plant F k')) *ᵥ
          meanState plant ctrl F noise ξ k) i) 2 P := by
    have hrew : ∀ ω, ((plant.C₁ + plant.D * ctrl.K₁ +
          noise.α k' ω • (plant.D * deltaK₁ plant F k')) *ᵥ
          state plant ctrl F noise ξ k ω +
        (plant.C₂ + plant.D * ctrl.K₂ +
          noise.α k' ω • (plant.D * deltaK₂ plant F k')) *ᵥ
          meanState plant ctrl F noise ξ k) i =
        (((plant.C₁ + plant.D * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω) i +
          noise.α k' ω * ((plant.D * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i) +
        (((plant.C₂ + plant.D * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k) i +
          noise.α k' ω *
            ((plant.D * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i) := by
      intro ω
      rw [Pi.add_apply, add_mulVec (plant.C₁ + plant.D * ctrl.K₁), smul_mulVec,
        add_mulVec (plant.C₂ + plant.D * ctrl.K₂), smul_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrew]
    exact (((memLp_two_mulVec _ hxk_mem).eval i).add hα_prod_mem).add
      ((memLp_const _).add hα_const_mem)
  exact (noise.w_memLp k').integrable_mul hrhs_mem

private lemma meanState_noise_integral_zero {k : ℕ} (hk : k < T)
    (i : Fin n) :
    ∫ ω, noise.w ⟨k, hk⟩ ω *
      ((plant.C₁ + plant.D * ctrl.K₁ +
          noise.α ⟨k, hk⟩ ω • (plant.D * deltaK₁ plant F ⟨k, hk⟩)) *ᵥ
          state plant ctrl F noise ξ k ω +
        (plant.C₂ + plant.D * ctrl.K₂ +
          noise.α ⟨k, hk⟩ ω • (plant.D * deltaK₂ plant F ⟨k, hk⟩)) *ᵥ
          meanState plant ctrl F noise ξ k) i ∂P = 0 := by
  let k' : Fin T := ⟨k, hk⟩
  let ψ : (Fin n → ℝ) × ℝ → ℝ := fun p ↦
    ((plant.C₁ + plant.D * ctrl.K₁ + p.2 • (plant.D * deltaK₁ plant F k')) *ᵥ p.1 +
      (plant.C₂ + plant.D * ctrl.K₂ + p.2 • (plant.D * deltaK₂ plant F k')) *ᵥ
        meanState plant ctrl F noise ξ k) i
  have hψ_meas : Measurable ψ := by
    dsimp only [ψ]
    simp_rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
      dotProduct]
    fun_prop
  have hind : IndepFun (noise.w k')
      (fun ω ↦ ψ (state plant ctrl F noise ξ k ω, noise.α k' ω)) P :=
    (indepFun_w_prod_state_α plant ctrl F noise ξ k').comp measurable_id hψ_meas
  have hxk_meas := state_measurable plant ctrl F noise ξ k
  rw [hind.integral_fun_mul_eq_mul_integral (noise.w_measurable k').aestronglyMeasurable
    (hψ_meas.comp (hxk_meas.prodMk (noise.α_measurable k'))).aestronglyMeasurable,
    noise.w_integral_zero k', zero_mul]

/-- **Mean-state transition equation**: for `k < T`, `E[x_{k+1}]` satisfies the deterministic
recursion `E[x_{k+1}] = (A₁ + A₂ + B (K₁ + K₂) + αBar B (ΔK₁,k + ΔK₂,k)) E[x_k]`. -/
theorem meanState_succ_of_lt [IsProbabilityMeasure P] {k : ℕ} (hk : k < T) :
    meanState plant ctrl F noise ξ (k + 1) =
      (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂) +
        noise.αBar •
          (plant.B * (deltaK₁ plant F ⟨k, hk⟩ + deltaK₂ plant F ⟨k, hk⟩))) *ᵥ
        meanState plant ctrl F noise ξ k := by
  let k' : Fin T := ⟨k, hk⟩
  have hxk_mem : MemLp (state plant ctrl F noise ξ k) 2 P :=
    state_memLp_two plant ctrl F noise ξ k
  have hxk_int : ∀ j, Integrable (fun ω ↦ state plant ctrl F noise ξ k ω j) P :=
    fun j ↦ (hxk_mem.eval j).integrable one_le_two
  have hxk_meas : Measurable (state plant ctrl F noise ξ k) :=
    state_measurable plant ctrl F noise ξ k
  ext i
  rw [meanState_def]
  dsimp only
  simp_rw [state_succ_of_lt plant ctrl F noise ξ hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit_eq : ∀ ω,
      ((plant.A₁ + plant.B * ctrl.K₁ + noise.α k' ω • (plant.B * deltaK₁ plant F k')) *ᵥ
          state plant ctrl F noise ξ k ω) i +
        ((plant.A₂ + plant.B * ctrl.K₂ + noise.α k' ω • (plant.B * deltaK₂ plant F k')) *ᵥ
          meanState plant ctrl F noise ξ k) i =
      (((plant.A₁ + plant.B * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω) i +
        noise.α k' ω * ((plant.B * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i) +
      (((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k) i +
        noise.α k' ω * ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i) := by
    intro ω
    rw [add_mulVec (plant.A₁ + plant.B * ctrl.K₁), smul_mulVec,
      add_mulVec (plant.A₂ + plant.B * ctrl.K₂), smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha1 : Integrable (fun ω ↦
      ((plant.A₁ + plant.B * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω) i) P :=
    ((memLp_two_mulVec _ hxk_mem).eval i).integrable one_le_two
  have ha2 : Integrable (fun ω ↦
      noise.α k' ω * ((plant.B * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i) P :=
    (noise.α_memLp_two k').integrable_mul ((memLp_two_mulVec _ hxk_mem).eval i)
  have hb1 : Integrable (fun _ : Ω ↦
      ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k) i) P :=
    integrable_const _
  have hb2 : Integrable (fun ω ↦
      noise.α k' ω * ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i) P :=
    (noise.α_integrable k').mul_const _
  have ha12 : Integrable (fun ω ↦
      ((plant.A₁ + plant.B * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω) i +
        noise.α k' ω * ((plant.B * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i) P :=
    ha1.add ha2
  have hb12 : Integrable (fun ω ↦
      ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k) i +
        noise.α k' ω * ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i) P :=
    hb1.add hb2
  have h_drift_int : Integrable (fun ω ↦
      ((plant.A₁ + plant.B * ctrl.K₁ +
          noise.α k' ω • (plant.B * deltaK₁ plant F k')) *ᵥ
          state plant ctrl F noise ξ k ω) i +
        ((plant.A₂ + plant.B * ctrl.K₂ +
          noise.α k' ω • (plant.B * deltaK₂ plant F k')) *ᵥ
          meanState plant ctrl F noise ξ k) i) P := by
    simp_rw [hsplit_eq]
    exact ha12.add hb12
  rw [integral_add h_drift_int (meanState_noise_integrable plant ctrl F noise ξ hk i),
    meanState_noise_integral_zero plant ctrl F noise ξ hk i, add_zero]
  simp_rw [hsplit_eq]
  rw [integral_add ha12 hb12, integral_add ha1 ha2, integral_add hb1 hb2]
  have hint1 : ∫ ω, ((plant.A₁ + plant.B * ctrl.K₁) *ᵥ state plant ctrl F noise ξ k ω) i ∂P =
      ((plant.A₁ + plant.B * ctrl.K₁) *ᵥ meanState plant ctrl F noise ξ k) i :=
    integral_mulVec _ hxk_int i
  have hint2 : ∫ ω, noise.α k' ω *
      ((plant.B * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i ∂P =
      noise.αBar * ((plant.B * deltaK₁ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i := by
    have hind : IndepFun (noise.α k')
        (fun ω ↦ ((plant.B * deltaK₁ plant F k') *ᵥ state plant ctrl F noise ξ k ω) i) P :=
      (indepFun_α_state plant ctrl F noise ξ k').comp measurable_id
        ((measurable_pi_apply i).comp (measurable_mulVec _ measurable_id))
    rw [hind.integral_fun_mul_eq_mul_integral (noise.α_measurable k').aestronglyMeasurable
      ((measurable_pi_apply i).comp (measurable_mulVec _ hxk_meas)).aestronglyMeasurable,
      noise.α_integral_eq k', integral_mulVec _ hxk_int i]
    rfl
  have hint3 : ∫ _ : Ω, ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k) i ∂P =
      ((plant.A₂ + plant.B * ctrl.K₂) *ᵥ meanState plant ctrl F noise ξ k) i := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint4 : ∫ ω, noise.α k' ω *
      ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i ∂P =
      noise.αBar * ((plant.B * deltaK₂ plant F k') *ᵥ meanState plant ctrl F noise ξ k) i := by
    rw [integral_mul_const, noise.α_integral_eq k']
  rw [hint1, hint2, hint3, hint4]
  simp only [add_mulVec, smul_mulVec, Matrix.mul_add, smul_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end StateProperties

/-! ### Centered state, augmented system, and quadratic-form decoupling -/

/-- Centered state `x̂_k = x_k - E[x_k]`. -/
noncomputable def centeredState {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : ℕ) (ω : Ω) : Fin n → ℝ :=
  state plant ctrl F noise ξ k ω - meanState plant ctrl F noise ξ k

/-- Definitional equation for `centeredState`. -/
theorem centeredState_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : ℕ) (ω : Ω) :
    centeredState plant ctrl F noise ξ k ω =
      state plant ctrl F noise ξ k ω - meanState plant ctrl F noise ξ k :=
  rfl

/-- Augmented state `x̃_k = [E[x_k]; x̂_k] : Fin n ⊕ Fin n → ℝ`. -/
noncomputable def augState {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : ℕ) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (meanState plant ctrl F noise ξ k) (centeredState plant ctrl F noise ξ k ω)

/-- Definitional equation for `augState`. -/
theorem augState_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ) (k : ℕ) (ω : Ω) :
    augState plant ctrl F noise ξ k ω =
      Sum.elim (meanState plant ctrl F noise ξ k) (centeredState plant ctrl F noise ξ k ω) :=
  rfl

/-- Nominal drift block matrix `A_{1,k}^{aug}` in the augmented system representation. -/
def augA₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks
    (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂) +
      αBar • (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k)))
    0
    (-(αBar • (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k))))
    (plant.A₁ + plant.B * ctrl.K₁)

/-- Definitional equation for `augA₁`. -/
theorem augA₁_def {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    augA₁ plant ctrl F αBar k =
      fromBlocks
        (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂) +
          αBar • (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k)))
        0
        (-(αBar • (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k))))
        (plant.A₁ + plant.B * ctrl.K₁) :=
  rfl

@[simp]
theorem toBlocks₁₁_augA₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    (augA₁ plant ctrl F αBar k).toBlocks₁₁ =
      plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂) +
        αBar • (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k)) :=
  rfl

@[simp]
theorem toBlocks₁₂_augA₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    (augA₁ plant ctrl F αBar k).toBlocks₁₂ = 0 :=
  rfl

@[simp]
theorem toBlocks₂₁_augA₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    (augA₁ plant ctrl F αBar k).toBlocks₂₁ =
      -(αBar • (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k))) :=
  rfl

@[simp]
theorem toBlocks₂₂_augA₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    (augA₁ plant ctrl F αBar k).toBlocks₂₂ = plant.A₁ + plant.B * ctrl.K₁ :=
  rfl

/-- Bernoulli drift-perturbation block matrix `A_{2,k}^{aug}` in the augmented system. -/
def augA₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 0 0 (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k)) (plant.B * deltaK₁ plant F k)

/-- Definitional equation for `augA₂`. -/
theorem augA₂_def {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    augA₂ plant F k =
      fromBlocks 0 0 (plant.B * (deltaK₁ plant F k + deltaK₂ plant F k))
        (plant.B * deltaK₁ plant F k) :=
  rfl

@[simp]
theorem toBlocks₁₁_augA₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augA₂ plant F k).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem toBlocks₁₂_augA₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augA₂ plant F k).toBlocks₁₂ = 0 :=
  rfl

@[simp]
theorem toBlocks₂₁_augA₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augA₂ plant F k).toBlocks₂₁ = plant.B * (deltaK₁ plant F k + deltaK₂ plant F k) :=
  rfl

@[simp]
theorem toBlocks₂₂_augA₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augA₂ plant F k).toBlocks₂₂ = plant.B * deltaK₁ plant F k :=
  rfl

/-- Nominal multiplicative-noise block matrix `C_1^{aug}` in the augmented system. -/
def augC₁ {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 0 0 (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
    (plant.C₁ + plant.D * ctrl.K₁)

/-- Definitional equation for `augC₁`. -/
theorem augC₁_def {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n) :
    augC₁ plant ctrl =
      fromBlocks 0 0 (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
        (plant.C₁ + plant.D * ctrl.K₁) :=
  rfl

@[simp]
theorem toBlocks₁₁_augC₁ {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n) :
    (augC₁ plant ctrl).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem toBlocks₁₂_augC₁ {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n) :
    (augC₁ plant ctrl).toBlocks₁₂ = 0 :=
  rfl

@[simp]
theorem toBlocks₂₁_augC₁ {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n) :
    (augC₁ plant ctrl).toBlocks₂₁ = plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁) :=
  rfl

@[simp]
theorem toBlocks₂₂_augC₁ {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n) :
    (augC₁ plant ctrl).toBlocks₂₂ = plant.C₁ + plant.D * ctrl.K₁ :=
  rfl

/-- Bernoulli multiplicative-noise perturbation block matrix `C_{2,k}^{aug}` in the augmented
system. -/
def augC₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 0 0 (plant.D * (deltaK₂ plant F k + deltaK₁ plant F k)) (plant.D * deltaK₁ plant F k)

/-- Definitional equation for `augC₂`. -/
theorem augC₂_def {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    augC₂ plant F k =
      fromBlocks 0 0 (plant.D * (deltaK₂ plant F k + deltaK₁ plant F k))
        (plant.D * deltaK₁ plant F k) :=
  rfl

@[simp]
theorem toBlocks₁₁_augC₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augC₂ plant F k).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem toBlocks₁₂_augC₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augC₂ plant F k).toBlocks₁₂ = 0 :=
  rfl

@[simp]
theorem toBlocks₂₁_augC₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augC₂ plant F k).toBlocks₂₁ = plant.D * (deltaK₂ plant F k + deltaK₁ plant F k) :=
  rfl

@[simp]
theorem toBlocks₂₂_augC₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    (augC₂ plant F k).toBlocks₂₂ = plant.D * deltaK₁ plant F k :=
  rfl

section AugmentedProperties

variable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
  (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)

/-- Centered state vanishes identically at `k = 0`. -/
@[simp]
theorem centeredState_zero [IsProbabilityMeasure P] (ω : Ω) :
    centeredState plant ctrl F noise ξ 0 ω = 0 := by
  simp [centeredState]

/-- Centered state has zero expectation componentwise at every step `k`. -/
theorem centeredState_integral_zero [IsProbabilityMeasure P] (k : ℕ) (i : Fin n) :
    ∫ ω, centeredState plant ctrl F noise ξ k ω i ∂P = 0 := by
  have hint : Integrable (fun ω ↦ state plant ctrl F noise ξ k ω i) P :=
    (state_integrable plant ctrl F noise ξ k).eval i
  simp_rw [centeredState, Pi.sub_apply]
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, meanState_def, sub_self]

/-- Centered state `x̂_k` is `pastSigma noise k`-measurable. -/
theorem centeredState_measurable_pastSigma (k : ℕ) :
    Measurable[pastSigma noise k] (centeredState plant ctrl F noise ξ k) :=
  (state_measurable_pastSigma plant ctrl F noise ξ k).sub measurable_const

/-- Centered state `x̂_k` belongs to `L²(P)`. -/
theorem centeredState_memLp_two [IsProbabilityMeasure P] (k : ℕ) :
    MemLp (centeredState plant ctrl F noise ξ k) 2 P :=
  (state_memLp_two plant ctrl F noise ξ k).sub (memLp_const _)

/-- Initial augmented state equals `[ξ; 0]`. -/
@[simp]
theorem augState_zero [IsProbabilityMeasure P] (ω : Ω) :
    augState plant ctrl F noise ξ 0 ω = Sum.elim ξ 0 := by
  simp [augState]

/-- Augmented state remains constant for `k ≥ T`. -/
theorem augState_succ_of_le {k : ℕ} (hk : T ≤ k) :
    augState plant ctrl F noise ξ (k + 1) = augState plant ctrl F noise ξ k := by
  ext ω x
  cases x with
  | inl i =>
    simp [augState, meanState, state_succ_of_le plant ctrl F noise ξ hk]
  | inr i =>
    simp [augState, centeredState, meanState, state_succ_of_le plant ctrl F noise ξ hk]

/-- Augmented state `x̃_k` is `pastSigma noise k`-measurable. -/
theorem augState_measurable_pastSigma (k : ℕ) :
    Measurable[pastSigma noise k] (augState plant ctrl F noise ξ k) := by
  rw [@measurable_pi_iff]
  intro x
  cases x with
  | inl i => exact measurable_const
  | inr i =>
    exact (@measurable_pi_iff _ _ _ (pastSigma noise k) _).mp
      (centeredState_measurable_pastSigma plant ctrl F noise ξ k) i

/-- Ambient measurability of `augState ... k`. -/
theorem augState_measurable (k : ℕ) : Measurable (augState plant ctrl F noise ξ k) :=
  (augState_measurable_pastSigma plant ctrl F noise ξ k).mono (pastSigma_le noise k) le_rfl

/-- Augmented state `x̃_k` belongs to `L²(P)`. -/
theorem augState_memLp_two [IsProbabilityMeasure P] (k : ℕ) :
    MemLp (augState plant ctrl F noise ξ k) 2 P := by
  rw [memLp_pi_iff]
  intro x
  cases x with
  | inl i => exact memLp_const _
  | inr i => exact (centeredState_memLp_two plant ctrl F noise ξ k).eval i

/-- For `k : Fin T`, `w_k` is independent of `(x̃_k, α_k)`. -/
theorem indepFun_w_prod_augState_α (k : Fin T) :
    IndepFun (noise.w k) (fun ω ↦ (augState plant ctrl F noise ξ k ω, noise.α k ω)) P :=
  indepFun_w_prod_of_measurable_pastSigma noise k
    (augState_measurable_pastSigma plant ctrl F noise ξ k)

/-- For `k : Fin T`, `α_k` is independent of `x̃_k`. -/
theorem indepFun_α_augState (k : Fin T) :
    IndepFun (noise.α k) (augState plant ctrl F noise ξ k) P :=
  indepFun_α_of_measurable_pastSigma noise k
    (augState_measurable_pastSigma plant ctrl F noise ξ k)

/-- **Augmented state dynamics** for `k < T`:
`x̃_{k+1} = (A_{1,k}^{aug} + α_k A_{2,k}^{aug}) x̃_k + w_k (C_1^{aug} + α_k C_{2,k}^{aug}) x̃_k`. -/
theorem augState_succ_of_lt [IsProbabilityMeasure P] {k : ℕ} (hk : k < T) (ω : Ω) :
    augState plant ctrl F noise ξ (k + 1) ω =
      (augA₁ plant ctrl F noise.αBar ⟨k, hk⟩ +
          noise.α ⟨k, hk⟩ ω • augA₂ plant F ⟨k, hk⟩) *ᵥ
          augState plant ctrl F noise ξ k ω +
        noise.w ⟨k, hk⟩ ω •
          ((augC₁ plant ctrl +
              noise.α ⟨k, hk⟩ ω • augC₂ plant F ⟨k, hk⟩) *ᵥ
              augState plant ctrl F noise ξ k ω) := by
  have hmean := meanState_succ_of_lt plant ctrl F noise ξ hk
  have hstate := state_succ_of_lt plant ctrl F noise ξ hk ω
  have hsplit : state plant ctrl F noise ξ k ω =
      centeredState plant ctrl F noise ξ k ω + meanState plant ctrl F noise ξ k := by
    ext i
    simp [centeredState]
  simp only [augState, augA₁_def, augA₂_def, augC₁_def, augC₂_def, fromBlocks_smul,
    fromBlocks_add, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, smul_zero]
  ext x
  cases x with
  | inl i =>
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      add_zero]
    exact congr_fun hmean i
  | inr i =>
    simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [centeredState_def, Pi.sub_apply, hstate, congr_fun hmean i, hsplit]
    simp only [mulVec_add, add_mulVec, smul_mulVec, neg_mulVec, Matrix.mul_add, smul_add,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Integrability of quadratic forms `x_kᵀ Q x_k`. -/
theorem dotProduct_mulVec_state_integrable [IsProbabilityMeasure P]
    (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Integrable (fun ω ↦ state plant ctrl F noise ξ k ω ⬝ᵥ (Q *ᵥ state plant ctrl F noise ξ k ω))
      P :=
  integrable_dotProduct_mulVec_of_memLp_two Q (state_memLp_two plant ctrl F noise ξ k)
    (state_memLp_two plant ctrl F noise ξ k)

/-- Integrability of augmented quadratic forms `x̃_kᵀ Q̃ x̃_k`. -/
theorem dotProduct_mulVec_augState_integrable [IsProbabilityMeasure P]
    (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k : ℕ) :
    Integrable
      (fun ω ↦ augState plant ctrl F noise ξ k ω ⬝ᵥ (Q *ᵥ augState plant ctrl F noise ξ k ω)) P :=
  integrable_dotProduct_mulVec_of_memLp_two Q (augState_memLp_two plant ctrl F noise ξ k)
    (augState_memLp_two plant ctrl F noise ξ k)

/-- **Quadratic-form decoupling identity**: for any matrix `Q : Matrix (Fin n) (Fin n) ℝ` and any
time step `k`, `E[x_kᵀ Q x_k] = E[x̃_kᵀ diag(Q, Q) x̃_k]`. -/
theorem integral_dotProduct_state_eq_augState [IsProbabilityMeasure P]
    (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∫ ω, state plant ctrl F noise ξ k ω ⬝ᵥ (Q *ᵥ state plant ctrl F noise ξ k ω) ∂P =
      ∫ ω, augState plant ctrl F noise ξ k ω ⬝ᵥ
        (fromBlocks Q 0 0 Q *ᵥ augState plant ctrl F noise ξ k ω) ∂P := by
  let mx := meanState plant ctrl F noise ξ k
  let hx := centeredState plant ctrl F noise ξ k
  have hsplit : ∀ ω, state plant ctrl F noise ξ k ω = mx + hx ω := fun ω ↦ by
    ext i
    simp [mx, hx, centeredState]
  have hhx_mem : MemLp hx 2 P := centeredState_memLp_two plant ctrl F noise ξ k
  have hhx_int : ∀ i, Integrable (fun ω ↦ hx ω i) P :=
    fun i ↦ (hhx_mem.eval i).integrable one_le_two
  have hint_cross₁ : ∫ ω, mx ⬝ᵥ (Q *ᵥ hx ω) ∂P = 0 := by
    have hdot : ∀ ω, mx ⬝ᵥ (Q *ᵥ hx ω) = ∑ i, (mx ᵥ* Q) i * hx ω i := fun ω ↦ by
      rw [dotProduct_mulVec]
      rfl
    simp_rw [hdot]
    rw [integral_finsetSum _ fun i _ ↦ (hhx_int i).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, centeredState_integral_zero, mul_zero]
  have hint_cross₂ : ∫ ω, hx ω ⬝ᵥ (Q *ᵥ mx) ∂P = 0 := by
    simp_rw [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ (hhx_int i).mul_const _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_mul_const, centeredState_integral_zero, zero_mul]
  have hint_m : Integrable (fun _ : Ω ↦ mx ⬝ᵥ (Q *ᵥ mx)) P := integrable_const _
  have hint_c₁ : Integrable (fun ω ↦ mx ⬝ᵥ (Q *ᵥ hx ω)) P := by
    have hdot : (fun ω ↦ mx ⬝ᵥ (Q *ᵥ hx ω)) = fun ω ↦ ∑ i, (mx ᵥ* Q) i * hx ω i := by
      ext ω
      rw [dotProduct_mulVec]
      rfl
    rw [hdot]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hhx_int i).const_mul _
  have hint_c₂ : Integrable (fun ω ↦ hx ω ⬝ᵥ (Q *ᵥ mx)) P := by
    simp_rw [dotProduct]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hhx_int i).mul_const _
  have hint_q : Integrable (fun ω ↦ hx ω ⬝ᵥ (Q *ᵥ hx ω)) P :=
    integrable_dotProduct_mulVec_of_memLp_two Q hhx_mem hhx_mem
  have hint_mc₁ : Integrable (fun ω ↦ mx ⬝ᵥ (Q *ᵥ mx) + mx ⬝ᵥ (Q *ᵥ hx ω)) P :=
    hint_m.add hint_c₁
  have hint_c₂q : Integrable (fun ω ↦ hx ω ⬝ᵥ (Q *ᵥ mx) + hx ω ⬝ᵥ (Q *ᵥ hx ω)) P :=
    hint_c₂.add hint_q
  have hexpand : ∀ ω, state plant ctrl F noise ξ k ω ⬝ᵥ (Q *ᵥ state plant ctrl F noise ξ k ω) =
      (mx ⬝ᵥ (Q *ᵥ mx) + mx ⬝ᵥ (Q *ᵥ hx ω)) + (hx ω ⬝ᵥ (Q *ᵥ mx) + hx ω ⬝ᵥ (Q *ᵥ hx ω)) := by
    intro ω
    rw [hsplit ω, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have haug : ∀ ω, augState plant ctrl F noise ξ k ω ⬝ᵥ
      (fromBlocks Q 0 0 Q *ᵥ augState plant ctrl F noise ξ k ω) =
      mx ⬝ᵥ (Q *ᵥ mx) + hx ω ⬝ᵥ (Q *ᵥ hx ω) := by
    intro ω
    simp [augState, fromBlocks_mulVec, sumElim_dotProduct_sumElim, mx, hx]
  simp_rw [hexpand, haug]
  rw [integral_add hint_mc₁ hint_c₂q, integral_add hint_m hint_c₁, integral_add hint_c₂ hint_q,
    hint_cross₁, hint_cross₂, add_zero, zero_add, integral_add hint_m hint_q]

/-- **Second-moment identity**: `E[‖x_k‖^2] = E[‖x̃_k‖^2]` for all `k`. -/
theorem integral_dotProduct_state_self_eq_augState [IsProbabilityMeasure P] (k : ℕ) :
    ∫ ω, state plant ctrl F noise ξ k ω ⬝ᵥ state plant ctrl F noise ξ k ω ∂P =
      ∫ ω, augState plant ctrl F noise ξ k ω ⬝ᵥ augState plant ctrl F noise ξ k ω ∂P := by
  have h := integral_dotProduct_state_eq_augState plant ctrl F noise ξ 1 k
  have hI : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  simpa [hI, one_mulVec] using h

end AugmentedProperties

end Papers.arxiv_2208_01414
