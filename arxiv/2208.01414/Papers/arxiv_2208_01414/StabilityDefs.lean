module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v3 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.System

import Mathlib.Probability.Independence.Integration

/-!
# Finite-Time Stability, Abstract Linear Stochastic Step, and Concrete Witness

This module defines the abstract linear discrete stochastic step `augLinearStep` and trajectory
`augLinearState`, connects `augState` to `augLinearState`, formalizes finite-time stability and
stabilizability (`IsFiniteTimeStable`, `IsFiniteTimeStabilizable`) together with the full-space
and subspace predicates (`IsLinearStochFiniteTimeStable`, `IsLinearStochFiniteTimeStableOn`),
proves their equivalence/comparison relations, and establishes a concrete non-degenerate 2D
stabilizability witness on `productNoise`.

## Main declarations

- `Papers.arxiv_2208_01414.augLinearStep`, `Papers.arxiv_2208_01414.augLinearState`,
  `Papers.arxiv_2208_01414.augLinearState_zero`,
  `Papers.arxiv_2208_01414.augLinearState_succ_of_lt`,
  `Papers.arxiv_2208_01414.augLinearState_succ_of_le`
- `Papers.arxiv_2208_01414.augLinearState_measurable_pastSigma`,
  `Papers.arxiv_2208_01414.augLinearState_memLp_two`,
  `Papers.arxiv_2208_01414.indepFun_w_prod_augLinearState_α`,
  `Papers.arxiv_2208_01414.indepFun_α_augLinearState`,
  `Papers.arxiv_2208_01414.augState_eq_augLinearState`
- `Papers.arxiv_2208_01414.IsFiniteTimeStable`,
  `Papers.arxiv_2208_01414.IsFiniteTimeStabilizable`,
  `Papers.arxiv_2208_01414.IsLinearStochFiniteTimeStable`,
  `Papers.arxiv_2208_01414.IsLinearStochFiniteTimeStableOn`,
  `Papers.arxiv_2208_01414.IsLinearStochFiniteTimeStable.on`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_augLinear`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_of_augLinear`
- `Papers.arxiv_2208_01414.samplePlant`, `Papers.arxiv_2208_01414.sampleController`,
  `Papers.arxiv_2208_01414.samplePlant_finiteTimeStabilizable`

## Source correspondence

- Definition 2.1:
  `Papers.arxiv_2208_01414.IsFiniteTimeStable`,
  `Papers.arxiv_2208_01414.IsFiniteTimeStabilizable`.
- Section 3:
  `Papers.arxiv_2208_01414.augLinearStep`, `Papers.arxiv_2208_01414.augLinearState`,
  `Papers.arxiv_2208_01414.augState_eq_augLinearState`,
  `Papers.arxiv_2208_01414.IsLinearStochFiniteTimeStable`,
  `Papers.arxiv_2208_01414.IsLinearStochFiniteTimeStableOn`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_augLinear`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder ENNReal

/-! ### Abstract linear stochastic step and trajectory -/

/-- One-step update of a linear discrete stochastic system with random Bernoulli coefficients:
`z_{k+1} = (A₁ + α A₂) z + w (C₁ + α C₂) z`. -/
def augLinearStep {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (w α : ℝ) (z : ι → ℝ) : ι → ℝ :=
  (A₁ + α • A₂) *ᵥ z + w • ((C₁ + α • C₂) *ᵥ z)

/-- Definitional equation for `augLinearStep`. -/
theorem augLinearStep_def {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (w α : ℝ) (z : ι → ℝ) :
    augLinearStep A₁ A₂ C₁ C₂ w α z = (A₁ + α • A₂) *ᵥ z + w • ((C₁ + α • C₂) *ᵥ z) :=
  rfl

/-- Trajectory `z_k` of an abstract linear discrete stochastic system with Bernoulli coefficients
`A₁, A₂, C₁, C₂ : Fin T → Matrix ι ι ℝ`, initialized at `z₀ : ι → ℝ` and frozen for `k ≥ T`. -/
noncomputable def augLinearState {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => fun _ ↦ z₀
  | k + 1 =>
    if hk : k < T then
      let k' : Fin T := ⟨k, hk⟩
      fun ω ↦ augLinearStep (A₁ k') (A₂ k') (C₁ k') (C₂ k') (noise.w k' ω) (noise.α k' ω)
        (augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)
    else augLinearState A₁ A₂ C₁ C₂ noise z₀ k

section AugLinearProperties

variable {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)

/-- Initial state `z_0` of `augLinearState`. -/
@[simp]
theorem augLinearState_zero (ω : Ω) :
    augLinearState A₁ A₂ C₁ C₂ noise z₀ 0 ω = z₀ :=
  rfl

/-- One-step recursion of `augLinearState` for `k < T`. -/
theorem augLinearState_succ_of_lt {k : ℕ} (hk : k < T) (ω : Ω) :
    augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω =
      augLinearStep (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩)
        (noise.w ⟨k, hk⟩ ω) (noise.α ⟨k, hk⟩ ω)
        (augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) := by
  simp [augLinearState, hk]

/-- Trajectory `augLinearState` remains constant for `k ≥ T`. -/
theorem augLinearState_succ_of_le {k : ℕ} (hk : T ≤ k) :
    augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) =
      augLinearState A₁ A₂ C₁ C₂ noise z₀ k := by
  simp [augLinearState, not_lt.mpr hk]

/-- `augLinearState ... k` is `pastSigma noise k`-measurable. -/
theorem augLinearState_measurable_pastSigma :
    ∀ k : ℕ, Measurable[pastSigma noise k] (augLinearState A₁ A₂ C₁ C₂ noise z₀ k)
  | 0 => measurable_const
  | k + 1 => by
    by_cases hk : k < T
    · have hzk : Measurable[pastSigma noise (k + 1)]
          (augLinearState A₁ A₂ C₁ C₂ noise z₀ k) :=
        (augLinearState_measurable_pastSigma k).mono
          (pastSigma_mono noise (Nat.le_succ k)) le_rfl
      have hwk : Measurable[pastSigma noise (k + 1)] (noise.w ⟨k, hk⟩) :=
        w_measurable_pastSigma noise (Nat.lt_succ_self k)
      have hαk : Measurable[pastSigma noise (k + 1)] (noise.α ⟨k, hk⟩) :=
        α_measurable_pastSigma noise (Nat.lt_succ_self k)
      have hfun : augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) = fun ω ↦
          ((A₁ ⟨k, hk⟩ *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) +
            noise.α ⟨k, hk⟩ ω • (A₂ ⟨k, hk⟩ *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) +
          noise.w ⟨k, hk⟩ ω •
            ((C₁ ⟨k, hk⟩ *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) +
            noise.α ⟨k, hk⟩ ω • (C₂ ⟨k, hk⟩ *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) := by
        ext ω i
        simp [augLinearState_succ_of_lt A₁ A₂ C₁ C₂ noise z₀ hk ω, augLinearStep, add_mulVec,
          smul_mulVec]
      rw [hfun]
      exact ((measurable_mulVec _ hzk).add (hαk.smul (measurable_mulVec _ hzk))).add
        (hwk.smul ((measurable_mulVec _ hzk).add (hαk.smul (measurable_mulVec _ hzk))))
    · rw [augLinearState_succ_of_le A₁ A₂ C₁ C₂ noise z₀ (not_lt.mp hk)]
      exact (augLinearState_measurable_pastSigma k).mono
        (pastSigma_mono noise (Nat.le_succ k)) le_rfl

/-- Ambient measurability of `augLinearState ... k`. -/
theorem augLinearState_measurable (k : ℕ) :
    Measurable (augLinearState A₁ A₂ C₁ C₂ noise z₀ k) :=
  (augLinearState_measurable_pastSigma A₁ A₂ C₁ C₂ noise z₀ k).mono (pastSigma_le noise k) le_rfl

/-- For `k : Fin T`, `w_k` is independent of `(z_k, α_k)`. -/
theorem indepFun_w_prod_augLinearState_α (k : Fin T) :
    IndepFun (noise.w k) (fun ω ↦ (augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω, noise.α k ω)) P :=
  indepFun_w_prod_of_measurable_pastSigma noise k
    (augLinearState_measurable_pastSigma A₁ A₂ C₁ C₂ noise z₀ k)

/-- For `k : Fin T`, `α_k` is independent of `z_k`. -/
theorem indepFun_α_augLinearState (k : Fin T) :
    IndepFun (noise.α k) (augLinearState A₁ A₂ C₁ C₂ noise z₀ k) P :=
  indepFun_α_of_measurable_pastSigma noise k
    (augLinearState_measurable_pastSigma A₁ A₂ C₁ C₂ noise z₀ k)

/-- Every state `z_k` of `augLinearState` belongs to `L²(P)`. -/
theorem augLinearState_memLp_two [IsProbabilityMeasure P] :
    ∀ k : ℕ, MemLp (augLinearState A₁ A₂ C₁ C₂ noise z₀ k) 2 P
  | 0 => memLp_const z₀
  | k + 1 => by
    by_cases hk : k < T
    · let k' : Fin T := ⟨k, hk⟩
      have hfun : augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) = fun ω ↦
          ((A₁ k' + noise.α k' ω • A₂ k') *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω +
            ((0 : ι → ℝ) + noise.α k' ω • (0 : ι → ℝ))) +
          noise.w k' ω • ((C₁ k' + noise.α k' ω • C₂ k') *ᵥ
            augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω +
            ((0 : ι → ℝ) + noise.α k' ω • (0 : ι → ℝ))) := by
        ext ω i
        simp [augLinearState_succ_of_lt A₁ A₂ C₁ C₂ noise z₀ hk ω, augLinearStep, k']
      rw [hfun]
      exact memLp_two_bernoulliWhiteNoise_step noise k' (A₁ k') (A₂ k') (C₁ k') (C₂ k') 0 0 0 0
        (augLinearState_measurable_pastSigma A₁ A₂ C₁ C₂ noise z₀ k) (augLinearState_memLp_two k)
    · rw [augLinearState_succ_of_le A₁ A₂ C₁ C₂ noise z₀ (not_lt.mp hk)]
      exact augLinearState_memLp_two k

/-- Integrability of quadratic forms `z_kᵀ Q z_k` for `augLinearState`. -/
theorem dotProduct_mulVec_augLinearState_integrable [IsProbabilityMeasure P]
    (Q : Matrix ι ι ℝ) (k : ℕ) :
    Integrable (fun ω ↦
      augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
        (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) P :=
  integrable_dotProduct_mulVec_of_memLp_two Q
    (augLinearState_memLp_two A₁ A₂ C₁ C₂ noise z₀ k)
    (augLinearState_memLp_two A₁ A₂ C₁ C₂ noise z₀ k)

end AugLinearProperties

/-- The augmented state trajectory `augState` equals `augLinearState` instantiated with the
augmented block matrices `(augA₁, augA₂, augC₁, augC₂)` and initial vector `Sum.elim ξ 0`. -/
theorem augState_eq_augLinearState {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    (ξ : Fin n → ℝ) (k : ℕ) :
    augState plant ctrl F noise ξ k =
      augLinearState (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise (Sum.elim ξ 0) k := by
  induction k with
  | zero =>
    ext ω x
    simp
  | succ k ih =>
    by_cases hk : k < T
    · ext ω x
      rw [augState_succ_of_lt plant ctrl F noise ξ hk ω,
        augLinearState_succ_of_lt _ _ _ _ noise (Sum.elim ξ 0) hk ω, augLinearStep_def, ih]
    · have hk' := not_lt.mp hk
      rw [augState_succ_of_le plant ctrl F noise ξ hk',
        augLinearState_succ_of_le _ _ _ _ noise (Sum.elim ξ 0) hk', ih]

/-! ### Finite-time stability and stabilizability predicates -/

/-- Finite-time stability of the closed-loop LDMFS system for a fixed controller `ctrl` and
uncertainty sequence `F` with respect to `(ε₁, ε₂, T, R)`. -/
def IsFiniteTimeStable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ (R 0 *ᵥ ξ) ≤ ε₁ →
    ∀ k : Fin (T + 1),
      ∫ ω, state plant ctrl F noise ξ k ω ⬝ᵥ (R k *ᵥ state plant ctrl F noise ξ k ω) ∂P ≤ ε₂

/-- Definitional equation for `IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R =
      ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ (R 0 *ᵥ ξ) ≤ ε₁ →
        ∀ k : Fin (T + 1),
          ∫ ω, state plant ctrl F noise ξ k ω ⬝ᵥ (R k *ᵥ state plant ctrl F noise ξ k ω) ∂P ≤
            ε₂ :=
  rfl

@[simp, grind =]
theorem isFiniteTimeStable_iff {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ (R 0 *ᵥ ξ) ≤ ε₁ →
        ∀ k : Fin (T + 1),
          ∫ ω, state plant ctrl F noise ξ k ω ⬝ᵥ (R k *ᵥ state plant ctrl F noise ξ k ω) ∂P ≤
            ε₂ :=
  Iff.rfl

/-- Finite-time stabilizability of the LDMFS plant with respect to `(ε₁, ε₂, T, R)` via a
non-fragile state-feedback controller robust against all admissible uncertainties. -/
def IsFiniteTimeStabilizable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
    IsAdmissibleUncertainty F → IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R

/-- Definitional equation for `IsFiniteTimeStabilizable`. -/
theorem isFiniteTimeStabilizable_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R =
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  rfl

@[simp, grind =]
theorem isFiniteTimeStabilizable_iff {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F → IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  Iff.rfl

/-- Finite-time stability of an abstract linear stochastic system with Bernoulli coefficients
starting from arbitrary initial states `z₀ : ι → ℝ`. -/
def IsLinearStochFiniteTimeStable {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix ι ι ℝ) : Prop :=
  ∀ z₀ : ι → ℝ, z₀ ⬝ᵥ (R 0 *ᵥ z₀) ≤ ε₁ →
    ∀ k : Fin (T + 1),
      ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
        (R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P ≤ ε₂

/-- Definitional equation for `IsLinearStochFiniteTimeStable`. -/
theorem isLinearStochFiniteTimeStable_def {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix ι ι ℝ) :
    IsLinearStochFiniteTimeStable P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R =
      ∀ z₀ : ι → ℝ, z₀ ⬝ᵥ (R 0 *ᵥ z₀) ≤ ε₁ →
        ∀ k : Fin (T + 1),
          ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
            (R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P ≤ ε₂ :=
  rfl

@[simp, grind =]
theorem isLinearStochFiniteTimeStable_iff {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix ι ι ℝ) :
    IsLinearStochFiniteTimeStable P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R ↔
      ∀ z₀ : ι → ℝ, z₀ ⬝ᵥ (R 0 *ᵥ z₀) ≤ ε₁ →
        ∀ k : Fin (T + 1),
          ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
            (R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P ≤ ε₂ :=
  Iff.rfl

/-- Finite-time stability of an abstract linear stochastic system restricted to initial states in
a subset `S ⊆ (ι → ℝ)`, such as `{Sum.elim ξ 0 | ξ : Fin n → ℝ}`. -/
def IsLinearStochFiniteTimeStableOn {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix ι ι ℝ)
    (S : Set (ι → ℝ)) : Prop :=
  ∀ z₀ ∈ S, z₀ ⬝ᵥ (R 0 *ᵥ z₀) ≤ ε₁ →
    ∀ k : Fin (T + 1),
      ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
        (R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P ≤ ε₂

/-- Definitional equation for `IsLinearStochFiniteTimeStableOn`. -/
theorem isLinearStochFiniteTimeStableOn_def {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix ι ι ℝ)
    (S : Set (ι → ℝ)) :
    IsLinearStochFiniteTimeStableOn P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R S =
      ∀ z₀ ∈ S, z₀ ⬝ᵥ (R 0 *ᵥ z₀) ≤ ε₁ →
        ∀ k : Fin (T + 1),
          ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
            (R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P ≤ ε₂ :=
  rfl

@[simp, grind =]
theorem isLinearStochFiniteTimeStableOn_iff {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix ι ι ℝ)
    (S : Set (ι → ℝ)) :
    IsLinearStochFiniteTimeStableOn P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R S ↔
      ∀ z₀ ∈ S, z₀ ⬝ᵥ (R 0 *ᵥ z₀) ≤ ε₁ →
        ∀ k : Fin (T + 1),
          ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
            (R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P ≤ ε₂ :=
  Iff.rfl

/-- Full-space linear stochastic finite-time stability implies stability on every initial-state
subset `S`. -/
theorem IsLinearStochFiniteTimeStable.on {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ}
    {noise : BernoulliWhiteNoise Ω P T} {ε₁ ε₂ : ℝ} {R : Fin (T + 1) → Matrix ι ι ℝ}
    (h : IsLinearStochFiniteTimeStable P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R) (S : Set (ι → ℝ)) :
    IsLinearStochFiniteTimeStableOn P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R S :=
  fun z₀ _ hz₀ k ↦ h z₀ hz₀ k

/-- Finite-time stability of the LDMFS closed-loop system is equivalent to finite-time stability
of the augmented linear stochastic system restricted to initial vectors of the form
`Sum.elim ξ 0` with block-diagonal weight `fromBlocks (R k) 0 0 (R k)`. -/
theorem isFiniteTimeStable_iff_augLinear {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      IsLinearStochFiniteTimeStableOn P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂
        (fun k ↦ fromBlocks (R k) 0 0 (R k)) (Set.range fun ξ : Fin n → ℝ ↦ Sum.elim ξ 0) := by
  constructor
  · rintro hstab _ ⟨ξ, rfl⟩ hz₀ k
    have hinit : ξ ⬝ᵥ (R 0 *ᵥ ξ) ≤ ε₁ := by
      simpa [fromBlocks_mulVec, sumElim_dotProduct_sumElim] using hz₀
    have hgoal := hstab ξ hinit k
    rw [integral_dotProduct_state_eq_augState plant ctrl F noise ξ (R k) k] at hgoal
    simpa [augState_eq_augLinearState] using hgoal
  · intro haug ξ hξ k
    have hinit : Sum.elim ξ 0 ⬝ᵥ (fromBlocks (R 0) 0 0 (R 0) *ᵥ Sum.elim ξ 0) ≤ ε₁ := by
      simpa [fromBlocks_mulVec, sumElim_dotProduct_sumElim] using hξ
    have hgoal := haug (Sum.elim ξ 0) ⟨ξ, rfl⟩ hinit k
    rw [integral_dotProduct_state_eq_augState plant ctrl F noise ξ (R k) k]
    simpa [augState_eq_augLinearState] using hgoal

/-- Full-space finite-time stability of the augmented linear stochastic system implies finite-time
stability of the original LDMFS closed-loop system. -/
theorem isFiniteTimeStable_of_augLinear {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (haug : IsLinearStochFiniteTimeStable P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
      (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂
      (fun k ↦ fromBlocks (R k) 0 0 (R k))) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  (isFiniteTimeStable_iff_augLinear P plant ctrl F noise ε₁ ε₂ R).mpr (haug.on _)

/-! ### Non-degenerate concrete instantiation and sanity check -/

/-- Non-degenerate 2-dimensional plant with nonzero drift, mean-field coupling, multiplicative
noise, and controller-uncertainty matrices. -/
noncomputable def samplePlant : Plant 2 2 2 2 where
  A₁ := (1 / 4 : ℝ) • 1
  A₂ := (1 / 4 : ℝ) • 1
  C₁ := (1 / 4 : ℝ) • 1
  C₂ := (1 / 4 : ℝ) • 1
  B := 1
  D := 1
  M := (1 / 4 : ℝ) • 1
  N₁ := (1 / 2 : ℝ) • 1
  N₂ := (1 / 2 : ℝ) • 1

/-- Stabilizing non-fragile controller for `samplePlant`. -/
noncomputable def sampleController : Controller 2 2 where
  K₁ := (-1 / 4 : ℝ) • 1
  K₂ := (-1 / 4 : ℝ) • 1

private lemma samplePlant_state_succ_eq {T : ℕ} (F : Fin T → Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) {j : ℕ} (hj : j < T) (ω : ProductNoiseOmega T) :
    let noise := productNoise T (1 / 2) (by norm_num) (by norm_num)
    let j' : Fin T := ⟨j, hj⟩
    state samplePlant sampleController F noise ξ (j + 1) ω =
      ((1 / 8 : ℝ) * (noise.α j' ω * (1 + noise.w j' ω))) •
        (F j' *ᵥ (state samplePlant sampleController F noise ξ j ω +
          meanState samplePlant sampleController F noise ξ j)) := by
  dsimp only
  rw [state_succ_of_lt samplePlant sampleController F _ ξ hj ω]
  have hAK₁ : samplePlant.A₁ + samplePlant.B * sampleController.K₁ = 0 := by
    simp [samplePlant, sampleController, ← add_smul]; norm_num
  have hAK₂ : samplePlant.A₂ + samplePlant.B * sampleController.K₂ = 0 := by
    simp [samplePlant, sampleController, ← add_smul]; norm_num
  have hCK₁ : samplePlant.C₁ + samplePlant.D * sampleController.K₁ = 0 := by
    simp [samplePlant, sampleController, ← add_smul]; norm_num
  have hCK₂ : samplePlant.C₂ + samplePlant.D * sampleController.K₂ = 0 := by
    simp [samplePlant, sampleController, ← add_smul]; norm_num
  have hd₁ : samplePlant.B * deltaK₁ samplePlant F ⟨j, hj⟩ = (1 / 8 : ℝ) • F ⟨j, hj⟩ := by
    rw [deltaK₁_def]; simp [samplePlant, smul_smul]; norm_num
  have hd₂ : samplePlant.B * deltaK₂ samplePlant F ⟨j, hj⟩ = (1 / 8 : ℝ) • F ⟨j, hj⟩ := by
    rw [deltaK₂_def]; simp [samplePlant, smul_smul]; norm_num
  have he₁ : samplePlant.D * deltaK₁ samplePlant F ⟨j, hj⟩ = (1 / 8 : ℝ) • F ⟨j, hj⟩ := by
    rw [deltaK₁_def]; simp [samplePlant, smul_smul]; norm_num
  have he₂ : samplePlant.D * deltaK₂ samplePlant F ⟨j, hj⟩ = (1 / 8 : ℝ) • F ⟨j, hj⟩ := by
    rw [deltaK₂_def]; simp [samplePlant, smul_smul]; norm_num
  rw [hAK₁, hAK₂, hCK₁, hCK₂, zero_add, zero_add, zero_add, zero_add, hd₁, hd₂, he₁, he₂]
  ext i
  simp only [smul_mulVec, mulVec_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma samplePlant_step_norm_le {T : ℕ} (F : Fin T → Matrix (Fin 2) (Fin 2) ℝ)
    (hF : IsAdmissibleUncertainty F) (ξ : Fin 2 → ℝ) {j : ℕ} (hj : j < T)
    (ω : ProductNoiseOmega T) :
    let noise := productNoise T (1 / 2) (by norm_num) (by norm_num)
    let j' : Fin T := ⟨j, hj⟩
    let x := state samplePlant sampleController F noise ξ j
    let mx := meanState samplePlant sampleController F noise ξ j
    state samplePlant sampleController F noise ξ (j + 1) ω ⬝ᵥ
        state samplePlant sampleController F noise ξ (j + 1) ω ≤
      (1 / 32 : ℝ) * (1 + noise.w j' ω) ^ 2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) := by
  dsimp only
  set noise := productNoise T (1 / 2) (by norm_num) (by norm_num)
  let j' : Fin T := ⟨j, hj⟩
  let x := state samplePlant sampleController F noise ξ j
  let mx := meanState samplePlant sampleController F noise ξ j
  let v := F j' *ᵥ (x ω + mx)
  rw [samplePlant_state_succ_eq F ξ hj ω, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  have hv_le : v ⬝ᵥ v ≤ (x ω + mx) ⬝ᵥ (x ω + mx) := by
    have hpos : (1 - (F j')ᵀ * F j').PosSemidef := (sub_nonneg.mpr (hF j')).posSemidef
    have hnonneg : 0 ≤ (x ω + mx) ⬝ᵥ ((1 - (F j')ᵀ * F j') *ᵥ (x ω + mx)) := by
      simpa using hpos.dotProduct_mulVec_nonneg (x ω + mx)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_transpose_mulVec] at hnonneg
    simpa [v] using sub_nonneg.mp hnonneg
  have hquad_le : (x ω + mx) ⬝ᵥ (x ω + mx) ≤ 2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) := by
    have h0 : 0 ≤ (x ω - mx) ⬝ᵥ (x ω - mx) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm mx (x ω)] at h0
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm mx (x ω)]
    linarith
  have hα_sq_le : (noise.α j' ω) ^ 2 ≤ 1 := by
    rw [noise.α_sq_eq]
    exact noise.α_le_one j' ω
  have hw_sq_nonneg : 0 ≤ (1 + noise.w j' ω) ^ 2 := sq_nonneg _
  have hv_nonneg : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  calc
    ((1 / 8 : ℝ) * (noise.α j' ω * (1 + noise.w j' ω))) *
        (((1 / 8 : ℝ) * (noise.α j' ω * (1 + noise.w j' ω))) * (v ⬝ᵥ v))
      = (1 / 64 : ℝ) * (noise.α j' ω) ^ 2 * (1 + noise.w j' ω) ^ 2 * (v ⬝ᵥ v) := by ring
    _ ≤ (1 / 64 : ℝ) * 1 * (1 + noise.w j' ω) ^ 2 * (v ⬝ᵥ v) := by gcongr
    _ ≤ (1 / 64 : ℝ) * 1 * (1 + noise.w j' ω) ^ 2 * (2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx)) := by
        gcongr; exact hv_le.trans hquad_le
    _ = (1 / 32 : ℝ) * (1 + noise.w j' ω) ^ 2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) := by ring

private lemma samplePlant_secondMoment_le_one {T : ℕ} (F : Fin T → Matrix (Fin 2) (Fin 2) ℝ)
    (hF : IsAdmissibleUncertainty F) (ξ : Fin 2 → ℝ) (hξ : ξ ⬝ᵥ (1 *ᵥ ξ) ≤ 1) :
    let P := productNoiseMeasure T (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise T (1 / 2) (by norm_num) (by norm_num)
    ∀ j : ℕ,
      ∫ ω, state samplePlant sampleController F noise ξ j ω ⬝ᵥ
        state samplePlant sampleController F noise ξ j ω ∂P ≤ 1 := by
  dsimp only
  set P := productNoiseMeasure T (1 / 2) (by norm_num) (by norm_num)
  set noise := productNoise T (1 / 2) (by norm_num) (by norm_num)
  intro j
  induction j with
  | zero =>
    simpa [one_mulVec, probReal_univ] using hξ
  | succ j ih =>
    by_cases hj : j < T
    · let j' : Fin T := ⟨j, hj⟩
      let x := state samplePlant sampleController F noise ξ j
      let mx := meanState samplePlant sampleController F noise ξ j
      have hint_lhs : Integrable (fun ω ↦
          state samplePlant sampleController F noise ξ (j + 1) ω ⬝ᵥ
            state samplePlant sampleController F noise ξ (j + 1) ω) P :=
        (dotProduct_mulVec_state_integrable samplePlant sampleController F noise ξ 1 (j + 1)).congr
          (Eventually.of_forall fun ω ↦ by simp [one_mulVec])
      have hx_dot_int : Integrable (fun ω ↦ x ω ⬝ᵥ x ω) P :=
        (dotProduct_mulVec_state_integrable samplePlant sampleController F noise ξ 1 j).congr
          (Eventually.of_forall fun ω ↦ by dsimp only; rw [one_mulVec])
      have hw1_int : Integrable (fun ω ↦ (1 + noise.w j' ω) ^ 2) P := by
        have h1 : (fun ω ↦ (1 + noise.w j' ω) ^ 2) =
            fun ω ↦ (1 + 2 * noise.w j' ω) + (noise.w j' ω) ^ 2 := by
          ext ω; ring
        rw [h1]
        exact ((integrable_const 1).add ((noise.w_integrable j').const_mul 2)).add
          (noise.w_sq_integrable j')
      have hw1_meas : Measurable (fun ω ↦ (1 + noise.w j' ω) ^ 2) :=
        (measurable_const.add (noise.w_measurable j')).pow_const 2
      have hxm_meas : Measurable (fun ω ↦ x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) := by
        have hx_meas := state_measurable samplePlant sampleController F noise ξ j
        simp only [dotProduct]
        exact (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_iff.mp hx_meas i).mul (measurable_pi_iff.mp hx_meas i))).add
          measurable_const
      have hind_w : IndepFun (fun ω ↦ (1 + noise.w j' ω) ^ 2)
          (fun ω ↦ x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) P := by
        have h0 : IndepFun (noise.w j') x P := by
          simpa only [Function.comp_def, id_eq] using
            (indepFun_w_prod_state_α samplePlant sampleController F noise ξ j').comp
              measurable_id measurable_fst
        exact h0.comp (measurable_const.add measurable_id |>.pow_const 2)
          ((Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_pi_apply i).mul (measurable_pi_apply i)).add measurable_const)
      have hint_rhs : Integrable (fun ω ↦
          (1 / 32 : ℝ) * (1 + noise.w j' ω) ^ 2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx)) P := by
        simp_rw [mul_assoc]
        exact (hind_w.integrable_mul hw1_int (hx_dot_int.add (integrable_const _))).const_mul _
      have hmx_le : mx ⬝ᵥ mx ≤ ∫ ω, x ω ⬝ᵥ x ω ∂P := by
        have hdec : ∫ ω, x ω ⬝ᵥ x ω ∂P =
            ∫ ω, augState samplePlant sampleController F noise ξ j ω ⬝ᵥ
              augState samplePlant sampleController F noise ξ j ω ∂P :=
          integral_dotProduct_state_self_eq_augState samplePlant sampleController F noise ξ j
        have hc_int : Integrable (fun ω ↦
            centeredState samplePlant sampleController F noise ξ j ω ⬝ᵥ
              centeredState samplePlant sampleController F noise ξ j ω) P :=
          (integrable_dotProduct_mulVec_of_memLp_two 1
            (centeredState_memLp_two samplePlant sampleController F noise ξ j)
            (centeredState_memLp_two samplePlant sampleController F noise ξ j)).congr
            (Eventually.of_forall fun ω ↦ by simp [one_mulVec])
        have hc_nonneg : 0 ≤ ∫ ω,
            centeredState samplePlant sampleController F noise ξ j ω ⬝ᵥ
              centeredState samplePlant sampleController F noise ξ j ω ∂P := by
          refine integral_nonneg fun ω ↦ ?_
          simp only [dotProduct]
          exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have hsum_eq : ∀ ω,
            augState samplePlant sampleController F noise ξ j ω ⬝ᵥ
              augState samplePlant sampleController F noise ξ j ω =
            mx ⬝ᵥ mx +
              centeredState samplePlant sampleController F noise ξ j ω ⬝ᵥ
                centeredState samplePlant sampleController F noise ξ j ω := fun ω ↦ by
          simp [augState_def, sumElim_dotProduct_sumElim, mx]
        simp_rw [hsum_eq] at hdec
        rw [integral_add (integrable_const _) hc_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul] at hdec
        linarith
      have hint_w_eq : ∫ ω, (1 + noise.w j' ω) ^ 2 ∂P = 2 := by
        have h1 : (fun ω ↦ (1 + noise.w j' ω) ^ 2) =
            fun ω ↦ (1 + 2 * noise.w j' ω) + (noise.w j' ω) ^ 2 := by
          ext ω; ring
        have h12 : Integrable (fun ω ↦ 1 + 2 * noise.w j' ω) P :=
          (integrable_const 1).add ((noise.w_integrable j').const_mul 2)
        rw [h1, integral_add h12 (noise.w_sq_integrable j'),
          integral_add (integrable_const 1) ((noise.w_integrable j').const_mul 2),
          integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
          noise.w_integral_zero j', noise.w_sq_integral_one j']
        norm_num
      calc
        ∫ ω, state samplePlant sampleController F noise ξ (j + 1) ω ⬝ᵥ
            state samplePlant sampleController F noise ξ (j + 1) ω ∂P
          ≤ ∫ ω, (1 / 32 : ℝ) * (1 + noise.w j' ω) ^ 2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) ∂P :=
            integral_mono hint_lhs hint_rhs (samplePlant_step_norm_le F hF ξ hj)
        _ = (1 / 32 : ℝ) * ∫ ω, (1 + noise.w j' ω) ^ 2 * (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) ∂P := by
            simp_rw [mul_assoc]; exact integral_const_mul _ _
        _ = (1 / 32 : ℝ) * ((∫ ω, (1 + noise.w j' ω) ^ 2 ∂P) *
              ∫ ω, (x ω ⬝ᵥ x ω + mx ⬝ᵥ mx) ∂P) := by
            congr 1
            exact hind_w.integral_fun_mul_eq_mul_integral
              hw1_meas.aestronglyMeasurable hxm_meas.aestronglyMeasurable
        _ = (1 / 16 : ℝ) * ((∫ ω, x ω ⬝ᵥ x ω ∂P) + mx ⬝ᵥ mx) := by
            rw [hint_w_eq, integral_add hx_dot_int (integrable_const _), integral_const,
              probReal_univ, smul_eq_mul, one_mul]
            ring
        _ ≤ (1 / 16 : ℝ) * (1 + 1) := by gcongr; exact hmx_le.trans ih
        _ ≤ 1 := by norm_num
    · rw [state_succ_of_le samplePlant sampleController F noise ξ (not_lt.mp hj)]
      exact ih

/-- Concrete finite-time stabilizability witness on `productNoise T (1 / 2)` for arbitrary
horizon `T : ℕ`, verifying joint non-vacuity of `Plant`, `Controller`, `IsAdmissibleUncertainty`,
`BernoulliWhiteNoise`, and `IsFiniteTimeStabilizable` in dimension `n = 2`. -/
theorem samplePlant_finiteTimeStabilizable (T : ℕ) :
    IsFiniteTimeStabilizable (productNoiseMeasure T (1 / 2) (by norm_num) (by norm_num))
      samplePlant (productNoise T (1 / 2) (by norm_num) (by norm_num)) 1 2 (fun _ ↦ 1) := by
  refine ⟨sampleController, fun F hF ξ hξ k ↦ ?_⟩
  simp only [one_mulVec]
  exact (samplePlant_secondMoment_le_one F hF ξ hξ k).trans (by norm_num : (1 : ℝ) ≤ 2)

end Papers.arxiv_2208_01414
