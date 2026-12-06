module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas, "Exact
   SDP Formulation for Discrete-Time Covariance Steering with Wasserstein Terminal Cost",
   arXiv:2205.10740, https://arxiv.org/abs/2205.10740. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_10740.ProblemSetup

import PaperLib.Analysis.Matrix.NuclearNorm
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.Sqrt

/-!
# State-History Feedback Policies (`Π₁`), Q-Parametrization, and DCP Decomposition

Formalizes Section 3 of Balci–Bakolas (`arXiv:2205.10740v1`): the affine state-history policy
class `Π₁`, deterministic causality, concatenated trajectory matrices `(Γ, G_u, G_w, K)`, the
bijective Q-parametrization `Θ = K (I - G_u K)⁻¹` and `K = Θ (I + G_u Θ)⁻¹` (correcting the
sign typo in Eq. (9b) of the source), concatenated covariance formulas with `S̄`, and the
difference-of-convex decomposition `J̃(v, Θ) = J₁(v) + J₂(Θ) + J₃(Θ) - J₄(Θ)` with convexity of
each component.

## Main declarations

- `StateHistoryPolicy`, `stateMean`, `toCausalPolicy`, `isDeterministicCausal_toCausalPolicy`:
  policy class `Π₁` and open-loop mean recursion.
- `gammaMat`, `guMat`, `gwMat`, `termProjMat`, `calR`, `barS`, `openLoopNoiseMat`: concatenated
  system matrices and closed-loop noise covariance `S̄`.
- `IsCausalTimeBlock`, `qParamOfGain`, `gainOfQParam`, `qParamEquiv`: causal block-triangularity
  and bijective Q-parametrization between `K` and `Θ`.
- `concatState_eq_affine`, `concatControl_eq_affine`, `covMatrix_concatState`,
  `covMatrix_concatControl`: exact affine noise representation and covariance formulas Eq. (10).
- `dcpJ1`, `dcpJ2`, `dcpJ3`, `dcpJ4`, `dcpJ`, `realObjective_stateHistory_eq_dcpJ`,
  `convexOn_dcpJ1`, `convexOn_dcpJ2`, `convexOn_dcpJ3`, `convexOn_dcpJ4`: DCP decomposition Eq.
  (11) and convexity of every component.

## Source correspondence

- `main.tex` (`\label{s:state-history}`, lines 158–235):
  - Eq. `\eqref{eq:affine-policy}`: `StateHistoryPolicy`, `StateHistoryPolicy.toCausalPolicy`.
  - Eq. `\eqref{eq:compact-dynamics}`: `concatState_eq_rollout`, `concatControl_eq_feedback`.
  - Eq. `\eqref{eq:variable-transformation1}`: `qParamOfGain`, `gainOfQParam`, `qParamEquiv`.
  - Eq. `\eqref{eq:covXcovu}`: `covMatrix_concatState`, `covMatrix_concatControl`.
  - Eq. `\eqref{eq:Jdecomp}` and Remark (lines 228–234): `dcpJ`,
    `realObjective_stateHistory_eq_dcpJ`, `convexOn_dcpJ1`–`convexOn_dcpJ4`.

## Formalization Notes

- Eq. `\eqref{eq:variable-transformation1-eq2}` (`main.tex` line 195) writes
  `K = Θ (I - G_u Θ)⁻¹`; the true inverse of `Θ = K (I - G_u K)⁻¹` is `K = Θ (I + G_u Θ)⁻¹`
  (established in `gainOfQParam_qParamOfGain` and disproved for `-` in `WitnessesAndErrata`).
- `main.tex` line 168 writes `j ∈ {0, ..., N-1}` with `k ≥ j`; `StateHistoryPolicy` uses
  `0 ≤ τ ≤ k ≤ N - 1`, matching Eq. `\eqref{eq:affine-policy}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2205_10740

/-! ### 1. State-History Policies (`Π₁`) and Open-Loop Mean Trajectory -/

/-- Space `Π₁` of affine state-history feedback policies
`m_k^{(1)}(X^k) = v_k^{(1)} + ∑_{τ=0}^k K_{k,τ}^{(1)} (x_τ - x̄_τ)` from
Eq. `\eqref{eq:affine-policy}`. -/
@[ext]
structure StateHistoryPolicy (N : ℕ) (ι κ : Type*) where
  /-- Feedforward control mean terms `v_k^{(1)}`. -/
  v : Fin N → EuclideanSpace ℝ κ
  /-- Causal state-history feedback gains `K_{k,τ}^{(1)}` for `τ ≤ k`. -/
  K : ∀ k : Fin N, Fin (k.1 + 1) → Matrix κ ι ℝ

section StateMean

variable {N : ℕ} {ι κ : Type*}

private def stateMeanAux [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => P.μ₀
  | k + 1 =>
    if hk : k < N then
      (P.A ⟨k, hk⟩).toEuclideanLin (stateMeanAux P v k) +
        (P.B ⟨k, hk⟩).toEuclideanLin (v ⟨k, hk⟩)
    else 0

/-- Deterministic state mean trajectory `x̄₀, ..., x̄_N` driven by `μ_{k+1} = A_k μ_k + B_k v_k`. -/
def stateMean [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ)
    (k : Fin (N + 1)) : EuclideanSpace ℝ ι :=
  stateMeanAux P v k.1

@[simp]
theorem stateMean_zero [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) :
    stateMean P v 0 = P.μ₀ := by
  rfl

@[simp]
theorem stateMean_succ [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) (k : Fin N) :
    stateMean P v k.succ =
      (P.A k).toEuclideanLin (stateMean P v k.castSucc) + (P.B k).toEuclideanLin (v k) := by
  simp [stateMean, stateMeanAux, k.2]

end StateMean

section ToCausalPolicy

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Embeds a state-history policy `π ∈ Π₁` into the space `Π₀` of causal policies
(`CausalPolicy`), matching Eq. `\eqref{eq:affine-policy}` since `stateMean P π.v τ` equals
`∫ ω, stateSeq P (π.toCausalPolicy P) ω τ ∂(noiseMeasure P)` (`integral_stateSeq_stateHistory`). -/
def StateHistoryPolicy.toCausalPolicy (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) : CausalPolicy N ι κ where
  law k x _ :=
    π.v k + ∑ τ : Fin (k.1 + 1),
      (π.K k τ).toEuclideanLin
        (x τ - stateMean P π.v (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ))
  measurable_law k := by
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun τ _ ↦ ?_)
    exact (π.K k τ).toEuclideanLin.toContinuousLinearMap.measurable.comp
      (((measurable_pi_apply τ).comp measurable_fst).sub measurable_const)

theorem StateHistoryPolicy.toCausalPolicy_law (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) (k : Fin N) (x : Fin (k.1 + 1) → EuclideanSpace ℝ ι)
    (z : Fin (k.1 + 1) → EuclideanSpace ℝ κ) :
    (π.toCausalPolicy P).law k x z =
      π.v k + ∑ τ : Fin (k.1 + 1),
        (π.K k τ).toEuclideanLin
          (x τ - stateMean P π.v (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ)) := by
  rfl

/-- Every state-history feedback policy `π ∈ Π₁` is deterministic (`IsDeterministicCausal`). -/
theorem StateHistoryPolicy.isDeterministicCausal_toCausalPolicy
    (P : CovarianceSteeringProblem N ι κ) (π : StateHistoryPolicy N ι κ) :
    IsDeterministicCausal (π.toCausalPolicy P) := by
  rw [isDeterministicCausal_iff]
  intro _ _ _ _
  rfl

end ToCausalPolicy

/-! ### 2. Concatenated Trajectory Matrices (`Γ`, `G_u`, `G_w`, `F`, `R`, `S̄`) -/

section ConcatMatrices

variable {N : ℕ} {ι κ : Type*}

private def transMat [Fintype ι] [DecidableEq ι]
    (A : Fin N → Matrix ι ι ℝ) : ℕ → ℕ → Matrix ι ι ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => if j = k + 1 then 1 else if h : k < N then A ⟨k, h⟩ * transMat A k j else 0

private lemma transMat_self [Fintype ι] [DecidableEq ι]
    (A : Fin N → Matrix ι ι ℝ) (k : ℕ) : transMat A k k = 1 := by
  cases k <;> simp [transMat]

private lemma transMat_eq_zero_of_lt [Fintype ι] [DecidableEq ι]
    (A : Fin N → Matrix ι ι ℝ) : ∀ {k j : ℕ}, k < j → transMat A k j = 0
  | 0, j, h => by simp [transMat, h.ne']
  | k + 1, j, h => by
    have hlt : k < j := Nat.lt_of_succ_lt h
    by_cases hk : k < N <;>
      simp [transMat, h.ne', hk, transMat_eq_zero_of_lt A hlt]

private lemma transMat_succ_of_le [Fintype ι] [DecidableEq ι]
    (A : Fin N → Matrix ι ι ℝ) {k j : ℕ} (hk : k < N) (hjk : j ≤ k) :
    transMat A (k + 1) j = A ⟨k, hk⟩ * transMat A k j := by
  have hne : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hjk)
  simp [transMat, hne, hk]

/-- Initial-state propagation matrix `Γ ∈ ℝ^{n(N+1) × n}` from Eq. `\eqref{eq:compact-dynamics}`.
-/
def gammaMat [Fintype ι] [DecidableEq ι] (P : CovarianceSteeringProblem N ι κ) :
    Matrix (ι × Fin (N + 1)) ι ℝ :=
  Matrix.of fun ik j ↦ transMat P.A ik.2.1 0 ik.1 j

/-- Control-input propagation matrix `G_u ∈ ℝ^{n(N+1) × mN}` from Eq.
`\eqref{eq:compact-dynamics}`. -/
def guMat [Fintype ι] [DecidableEq ι] (P : CovarianceSteeringProblem N ι κ) :
    Matrix (ι × Fin (N + 1)) (κ × Fin N) ℝ :=
  Matrix.of fun ik lj ↦ (transMat P.A ik.2.1 (lj.2.1 + 1) * P.B lj.2) ik.1 lj.1

/-- Disturbance propagation matrix `G_w ∈ ℝ^{n(N+1) × nN}` from Eq.
`\eqref{eq:compact-dynamics}`. -/
def gwMat [Fintype ι] [DecidableEq ι] (P : CovarianceSteeringProblem N ι κ) :
    Matrix (ι × Fin (N + 1)) (ι × Fin N) ℝ :=
  Matrix.of fun ik lj ↦ transMat P.A ik.2.1 (lj.2.1 + 1) ik.1 lj.1

/-- Terminal state projection `F = [0, ..., 0, I_n] ∈ ℝ^{n × n(N+1)}`. -/
def termProjMat (N : ℕ) (ι : Type*) [DecidableEq ι] : Matrix ι (ι × Fin (N + 1)) ℝ :=
  Matrix.of fun i lk ↦ if lk.2 = Fin.last N ∧ i = lk.1 then 1 else 0

/-- Block-diagonal running cost matrix `R = bdiag(R₀, ..., R_{N-1})`. -/
def calR (P : CovarianceSteeringProblem N ι κ) : Matrix (κ × Fin N) (κ × Fin N) ℝ :=
  Matrix.blockDiagonal P.R

/-- Open-loop concatenated state disturbance covariance
`S̄ = Γ Σ₀ Γᵀ + G_w bdiag(W) G_wᵀ` appearing in Eq. `\eqref{eq:covXcovu}`. -/
def barS [Fintype ι] [DecidableEq ι] (P : CovarianceSteeringProblem N ι κ) :
    Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) ℝ :=
  gammaMat P * P.S₀ * (gammaMat P)ᵀ + gwMat P * Matrix.blockDiagonal P.W * (gwMat P)ᵀ

/-- Concatenated feedback matrix `K ∈ ℝ^{mN × n(N+1)}` associated with `π ∈ Π₁`. -/
def StateHistoryPolicy.gainMat (π : StateHistoryPolicy N ι κ) :
    Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ :=
  Matrix.of fun jk iτ ↦
    if h : iτ.2.1 ≤ jk.2.1 then π.K jk.2 ⟨iτ.2.1, Nat.lt_succ_of_le h⟩ jk.1 iτ.1 else 0

lemma StateHistoryPolicy.gainMat_apply (π : StateHistoryPolicy N ι κ)
    (j : κ) (k : Fin N) (i : ι) (τ : Fin (N + 1)) :
    π.gainMat (j, k) (i, τ) =
      if h : τ.1 ≤ k.1 then π.K k ⟨τ.1, Nat.lt_succ_of_le h⟩ j i else 0 := by
  rfl

lemma calR_def (P : CovarianceSteeringProblem N ι κ) :
    calR P = Matrix.blockDiagonal P.R := by
  rfl

lemma barS_def [Fintype ι] [DecidableEq ι] (P : CovarianceSteeringProblem N ι κ) :
    barS P = gammaMat P * P.S₀ * (gammaMat P)ᵀ +
      gwMat P * Matrix.blockDiagonal P.W * (gwMat P)ᵀ := by
  rfl

private lemma posSemidef_blockDiagonal' {o m : Type*} [Finite o] [DecidableEq o] [Finite m]
    {M : o → Matrix m m ℝ} (hM : ∀ k, (M k).PosSemidef) :
    (Matrix.blockDiagonal M).PosSemidef := by
  have := Fintype.ofFinite o
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.blockDiagonal_transpose]
    congr 1; funext k; exact (hM k).isHermitian.eq
  · have hsum : star x ⬝ᵥ Matrix.blockDiagonal M *ᵥ x =
        ∑ k : o, (fun i ↦ x (i, k)) ⬝ᵥ M k *ᵥ (fun i ↦ x (i, k)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa only [star_trivial] using (hM k).dotProduct_mulVec_nonneg (fun i ↦ x (i, k))

/-- `S̄` is positive semidefinite when `S₀` and all `W_k` are positive semidefinite. -/
theorem posSemidef_barS [Fintype ι] [DecidableEq ι]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) :
    (barS P).PosSemidef := by
  have h1 : (gammaMat P * P.S₀ * (gammaMat P)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₀.mul_mul_conjTranspose_same (gammaMat P)
  have h2 : (gwMat P * Matrix.blockDiagonal P.W * (gwMat P)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_blockDiagonal' hW).mul_mul_conjTranspose_same (gwMat P)
  rw [barS_def]
  exact h1.add h2

/-- `calR P` is positive semidefinite when every `R_k` is positive semidefinite. -/
theorem posSemidef_calR [Finite κ] (P : CovarianceSteeringProblem N ι κ)
    (hR : ∀ k, (P.R k).PosSemidef) : (calR P).PosSemidef := by
  rw [calR_def]
  exact posSemidef_blockDiagonal' hR

end ConcatMatrices

/-! ### 3. Causal Block Triangularity and Bijective Q-Parametrization (Eq. (9)) -/

section QParametrization

variable {N : ℕ} {ι κ : Type*}

/-- Predicate characterizing causal `mN × n(N+1)` feedback matrices whose `(k, τ)` block
vanishes whenever `k < τ`. -/
def IsCausalTimeBlock (M : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) : Prop :=
  ∀ (k : Fin N) (τ : Fin (N + 1)), k.1 < τ.1 → ∀ j i, M (j, k) (i, τ) = 0

/-- Predicate characterizing strictly lower block-triangular square matrices on `α × Fin M_len`. -/
def IsStrictlyLowerTimeBlock {M_len : ℕ} {α : Type*}
    (M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ) : Prop :=
  ∀ k τ : Fin M_len, k.1 ≤ τ.1 → ∀ i j, M (i, k) (j, τ) = 0

/-- Predicate characterizing lower block-triangular square matrices on `α × Fin M_len`. -/
def IsLowerTimeBlock {M_len : ℕ} {α : Type*}
    (M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ) : Prop :=
  ∀ k τ : Fin M_len, k.1 < τ.1 → ∀ i j, M (i, k) (j, τ) = 0

lemma StateHistoryPolicy.isCausalTimeBlock_gainMat (π : StateHistoryPolicy N ι κ) :
    IsCausalTimeBlock π.gainMat := by
  intro k τ hkt j i
  simp [StateHistoryPolicy.gainMat, Nat.not_le.mpr hkt]

lemma guMat_eq_zero_of_le [Fintype ι] [DecidableEq ι]
    (P : CovarianceSteeringProblem N ι κ) {k : Fin (N + 1)} {l : Fin N} (hkl : k.1 ≤ l.1)
    (i : ι) (j : κ) :
    guMat P (i, k) (j, l) = 0 := by
  simp only [guMat, Matrix.of_apply,
    transMat_eq_zero_of_lt P.A (Nat.lt_succ_of_le hkl), Matrix.zero_mul, Matrix.zero_apply]

lemma isStrictlyLowerTimeBlock_guMat_mul [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hK : IsCausalTimeBlock K) :
    IsStrictlyLowerTimeBlock (guMat P * K) := by
  intro k τ hkτ i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hkl : k.1 ≤ r.1
  · rw [guMat_eq_zero_of_le P hkl, zero_mul]
  · have hrk : r.1 < k.1 := Nat.lt_of_not_ge hkl
    have hrτ : r.1 < τ.1 := lt_of_lt_of_le hrk hkτ
    rw [hK r τ hrτ, mul_zero]

private lemma isStrictlyLowerTimeBlock_neg {M_len : ℕ} {α : Type*}
    {M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ} (hM : IsStrictlyLowerTimeBlock M) :
    IsStrictlyLowerTimeBlock (-M) := fun k τ hkt i j ↦ by
  simp [hM k τ hkt i j]

private lemma pow_eq_zero_of_isStrictlyLowerTimeBlock {M_len : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ}
    (hM : IsStrictlyLowerTimeBlock M) :
    ∀ r : ℕ, ∀ (k τ : Fin M_len), k.1 < τ.1 + r → ∀ i j, (M ^ r) (i, k) (j, τ) = 0
  | 0, k, τ, h, i, j => by
    have hne : (i, k) ≠ (j, τ) := fun heq ↦ h.ne (congrArg (Fin.val ∘ Prod.snd) heq)
    simp [hne]
  | r + 1, k, τ, h, i, j => by
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hks : k.1 ≤ s.1
    · rw [hM k s hks i l, zero_mul]
    · have hsk : s.1 < k.1 := Nat.lt_of_not_ge hks
      have hsτ : s.1 < τ.1 + r := by omega
      rw [pow_eq_zero_of_isStrictlyLowerTimeBlock hM r s τ hsτ l j, mul_zero]

private lemma isLowerTimeBlock_pow_of_isStrictlyLowerTimeBlock {M_len : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ}
    (hM : IsStrictlyLowerTimeBlock M) (r : ℕ) :
    IsLowerTimeBlock (M ^ r) := fun k τ hkτ i j ↦
  pow_eq_zero_of_isStrictlyLowerTimeBlock hM r k τ
    (Nat.lt_of_lt_of_le hkτ (Nat.le_add_right _ _)) i j

private lemma pow_card_eq_zero_of_isStrictlyLowerTimeBlock {M_len : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ}
    (hM : IsStrictlyLowerTimeBlock M) :
    M ^ M_len = 0 := by
  ext ⟨i, k⟩ ⟨j, τ⟩
  exact pow_eq_zero_of_isStrictlyLowerTimeBlock hM M_len k τ
    (Nat.lt_of_lt_of_le k.2 (Nat.le_add_left _ _)) i j

private lemma isUnit_one_sub_of_isStrictlyLowerTimeBlock {M_len : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {M : Matrix (α × Fin M_len) (α × Fin M_len) ℝ}
    (hM : IsStrictlyLowerTimeBlock M) :
    IsUnit (1 - M) ∧ IsLowerTimeBlock (1 - M)⁻¹ := by
  let S : Matrix (α × Fin M_len) (α × Fin M_len) ℝ := ∑ r ∈ Finset.range M_len, M ^ r
  have hnil : M ^ M_len = 0 := pow_card_eq_zero_of_isStrictlyLowerTimeBlock hM
  have hMS : M * S + 1 = S := by
    calc M * S + 1
        = (∑ r ∈ Finset.range M_len, M ^ (r + 1)) + M ^ 0 := by
          simp only [S, Finset.mul_sum, pow_succ', pow_zero]
      _ = ∑ r ∈ Finset.range (M_len + 1), M ^ r := by
          rw [Finset.sum_range_succ', add_comm]
      _ = S + M ^ M_len := Finset.sum_range_succ _ M_len
      _ = S := by rw [hnil, add_zero]
  have hSM : S * M + 1 = S := by
    calc S * M + 1
        = (∑ r ∈ Finset.range M_len, M ^ (r + 1)) + M ^ 0 := by
          simp only [S, Finset.sum_mul, pow_succ, pow_zero]
      _ = ∑ r ∈ Finset.range (M_len + 1), M ^ r := by
          rw [Finset.sum_range_succ', add_comm]
      _ = S + M ^ M_len := Finset.sum_range_succ _ M_len
      _ = S := by rw [hnil, add_zero]
  have hleft : (1 - M) * S = 1 := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add, eq_comm]; simpa [add_comm] using hMS
  have hright : S * (1 - M) = 1 := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add, eq_comm]; simpa [add_comm] using hSM
  have hinv : (1 - M)⁻¹ = S := Matrix.inv_eq_right_inv hleft
  have hunit : IsUnit (1 - M) := isUnit_iff_exists.mpr ⟨S, hleft, hright⟩
  have hlow : IsLowerTimeBlock (1 - M)⁻¹ := by
    intro k τ hkτ i j
    rw [hinv]
    simp only [S, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun r _ ↦
      isLowerTimeBlock_pow_of_isStrictlyLowerTimeBlock hM r k τ hkτ i j
  exact ⟨hunit, hlow⟩

private lemma isCausalTimeBlock_mul_isLowerTimeBlock [Fintype ι]
    {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    {L : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) ℝ}
    (hK : IsCausalTimeBlock K) (hL : IsLowerTimeBlock L) :
    IsCausalTimeBlock (K * L) := by
  intro k τ hkτ j i
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hks : k.1 < s.1
  · rw [hK k s hks j l, zero_mul]
  · have hsl : s.1 < τ.1 := lt_of_le_of_lt (Nat.le_of_not_gt hks) hkτ
    rw [hL s τ hsl l i, mul_zero]

/-- Forward Q-parametrization map Eq. `\eqref{eq:variable-transformation1}`:
`Θ = K (I - G_u K)⁻¹`. -/
def qParamOfGain [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) (K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) :
    Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ :=
  K * (1 - guMat P * K)⁻¹

lemma qParamOfGain_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) (K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) :
    qParamOfGain P K = K * (1 - guMat P * K)⁻¹ := by
  rfl

/-- Inverse Q-parametrization map (correcting sign typo in Eq.
`\eqref{eq:variable-transformation1-eq2}`): `K = Θ (I + G_u Θ)⁻¹`. -/
def gainOfQParam [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) (Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) :
    Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ :=
  Θ * (1 + guMat P * Θ)⁻¹

lemma gainOfQParam_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) (Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) :
    gainOfQParam P Θ = Θ * (1 + guMat P * Θ)⁻¹ := by
  rfl

theorem isUnit_one_sub_guMat_mul [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hK : IsCausalTimeBlock K) :
    IsUnit (1 - guMat P * K) :=
  (isUnit_one_sub_of_isStrictlyLowerTimeBlock (isStrictlyLowerTimeBlock_guMat_mul P hK)).1

theorem isUnit_one_add_guMat_mul [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hΘ : IsCausalTimeBlock Θ) :
    IsUnit (1 + guMat P * Θ) := by
  simpa only [sub_neg_eq_add] using
    (isUnit_one_sub_of_isStrictlyLowerTimeBlock
      (isStrictlyLowerTimeBlock_neg (isStrictlyLowerTimeBlock_guMat_mul P hΘ))).1

theorem isCausalTimeBlock_qParamOfGain [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hK : IsCausalTimeBlock K) :
    IsCausalTimeBlock (qParamOfGain P K) :=
  isCausalTimeBlock_mul_isLowerTimeBlock hK
    (isUnit_one_sub_of_isStrictlyLowerTimeBlock (isStrictlyLowerTimeBlock_guMat_mul P hK)).2

theorem isCausalTimeBlock_gainOfQParam [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hΘ : IsCausalTimeBlock Θ) :
    IsCausalTimeBlock (gainOfQParam P Θ) := by
  have hlow := (isUnit_one_sub_of_isStrictlyLowerTimeBlock
    (isStrictlyLowerTimeBlock_neg (isStrictlyLowerTimeBlock_guMat_mul P hΘ))).2
  rw [sub_neg_eq_add] at hlow
  exact isCausalTimeBlock_mul_isLowerTimeBlock hΘ hlow

theorem one_add_guMat_mul_qParamOfGain [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hK : IsCausalTimeBlock K) :
    1 + guMat P * qParamOfGain P K = (1 - guMat P * K)⁻¹ := by
  let _ : Invertible (1 - guMat P * K) := (isUnit_one_sub_guMat_mul P hK).invertible
  symm
  apply Matrix.inv_eq_right_inv
  have hcomm : (1 - guMat P * K) * (guMat P * K) = (guMat P * K) * (1 - guMat P * K) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  calc (1 - guMat P * K) * (1 + guMat P * qParamOfGain P K)
      = (1 - guMat P * K) + (1 - guMat P * K) * ((guMat P * K) * (1 - guMat P * K)⁻¹) := by
        rw [Matrix.mul_add, Matrix.mul_one, qParamOfGain, Matrix.mul_assoc]
    _ = (1 - guMat P * K) + guMat P * K := by
        rw [← Matrix.mul_assoc (1 - guMat P * K) (guMat P * K), hcomm, Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = 1 := by simp

theorem one_sub_guMat_mul_gainOfQParam [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hΘ : IsCausalTimeBlock Θ) :
    1 - guMat P * gainOfQParam P Θ = (1 + guMat P * Θ)⁻¹ := by
  let _ : Invertible (1 + guMat P * Θ) := (isUnit_one_add_guMat_mul P hΘ).invertible
  symm
  apply Matrix.inv_eq_right_inv
  have hcomm : (1 + guMat P * Θ) * (guMat P * Θ) = (guMat P * Θ) * (1 + guMat P * Θ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  calc (1 + guMat P * Θ) * (1 - guMat P * gainOfQParam P Θ)
      = (1 + guMat P * Θ) - (1 + guMat P * Θ) * ((guMat P * Θ) * (1 + guMat P * Θ)⁻¹) := by
        rw [Matrix.mul_sub, Matrix.mul_one, gainOfQParam, Matrix.mul_assoc]
    _ = (1 + guMat P * Θ) - guMat P * Θ := by
        rw [← Matrix.mul_assoc (1 + guMat P * Θ) (guMat P * Θ), hcomm, Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = 1 := by simp

theorem gainOfQParam_qParamOfGain [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hK : IsCausalTimeBlock K) :
    gainOfQParam P (qParamOfGain P K) = K := by
  let _ : Invertible (1 - guMat P * K) := (isUnit_one_sub_guMat_mul P hK).invertible
  have hinv2 : (1 - guMat P * K)⁻¹⁻¹ = 1 - guMat P * K :=
    Matrix.inv_eq_left_inv (Matrix.mul_inv_of_invertible (1 - guMat P * K))
  rw [gainOfQParam, one_add_guMat_mul_qParamOfGain P hK, hinv2,
    qParamOfGain, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]

theorem qParamOfGain_gainOfQParam [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) {Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ}
    (hΘ : IsCausalTimeBlock Θ) :
    qParamOfGain P (gainOfQParam P Θ) = Θ := by
  let _ : Invertible (1 + guMat P * Θ) := (isUnit_one_add_guMat_mul P hΘ).invertible
  have hinv2 : (1 + guMat P * Θ)⁻¹⁻¹ = 1 + guMat P * Θ :=
    Matrix.inv_eq_left_inv (Matrix.mul_inv_of_invertible (1 + guMat P * Θ))
  rw [qParamOfGain, one_sub_guMat_mul_gainOfQParam P hΘ, hinv2,
    gainOfQParam, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- Bijective Q-parametrization equivalence Eq. `\eqref{eq:variable-transformation1}` between
causal state-history feedback matrices `K` and causal Q-parameters `Θ`. -/
def qParamEquiv [Fintype ι] [DecidableEq ι] [Fintype κ] (P : CovarianceSteeringProblem N ι κ) :
    {K : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ // IsCausalTimeBlock K} ≃
      {Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ // IsCausalTimeBlock Θ} where
  toFun K := ⟨qParamOfGain P K.1, isCausalTimeBlock_qParamOfGain P K.2⟩
  invFun Θ := ⟨gainOfQParam P Θ.1, isCausalTimeBlock_gainOfQParam P Θ.2⟩
  left_inv K := Subtype.ext (gainOfQParam_qParamOfGain P K.2)
  right_inv Θ := Subtype.ext (qParamOfGain_gainOfQParam P Θ.2)

end QParametrization

/-! ### 4. Concatenated Trajectory Identities and Covariances (Eq. (7), (8), (10)) -/

section ConcatTrajectory

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Concatenated state vector `x = vertcat(x₀, ..., x_N)` along a causal policy. -/
def concatState (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : EuclideanSpace ℝ (ι × Fin (N + 1)) :=
  WithLp.toLp 2 fun ik ↦ stateSeq P π ω ik.2 ik.1

/-- Concatenated control vector `u = vertcat(u₀, ..., u_{N-1})` along a causal policy. -/
def concatControl (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : EuclideanSpace ℝ (κ × Fin N) :=
  WithLp.toLp 2 fun jk ↦ controlSeq P π ω jk.2 jk.1

/-- Concatenated disturbance vector `w = vertcat(w₀, ..., w_{N-1})`. -/
def allDisturbanceRV (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : EuclideanSpace ℝ (ι × Fin N) :=
  WithLp.toLp 2 fun ik ↦ disturbanceRV ik.2 ω ik.1

/-- Concatenated feedforward vector `v = vertcat(v₀, ..., v_{N-1})`. -/
def concatV (v : Fin N → EuclideanSpace ℝ κ) : EuclideanSpace ℝ (κ × Fin N) :=
  WithLp.toLp 2 fun jk ↦ v jk.2 jk.1

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma concatV_apply (v : Fin N → EuclideanSpace ℝ κ) (j : κ) (k : Fin N) :
    concatV v (j, k) = v k j := by
  rfl

/-- Concatenated state mean vector `x̄ = vertcat(x̄₀, ..., x̄_N)`. -/
def concatStateMean (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι × Fin (N + 1)) :=
  WithLp.toLp 2 fun ik ↦ stateMean P v ik.2 ik.1

lemma concatStateMean_apply (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ)
    (i : ι) (k : Fin (N + 1)) :
    concatStateMean P v (i, k) = stateMean P v k i := by
  rfl

/-- Matrix projecting `(x₀, w, z)` onto the concatenated disturbance vector `w`. -/
def allDisturbanceProjMat : Matrix (ι × Fin N) (NoiseIdx N ι κ) ℝ :=
  Matrix.of fun ik idx ↦
    match idx with
    | Sum.inr (Sum.inl ik') => if ik = ik' then 1 else 0
    | _ => 0

private lemma toEuclideanLin_allDisturbanceProjMat (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (allDisturbanceProjMat (N := N) (ι := ι) (κ := κ)).toEuclideanLin ω = allDisturbanceRV ω := by
  ext ⟨i, k⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, allDisturbanceProjMat,
    Matrix.of_apply, allDisturbanceRV, disturbanceRV_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i' _ hi'; refine Finset.sum_eq_zero fun k' _ ↦ ?_; simp [Ne.symm hi']
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Open-loop noise propagation matrix `Γ P_x₀ + G_w P_w` sending `ω` to `Γ x₀ + G_w w`. -/
def openLoopNoiseMat (P : CovarianceSteeringProblem N ι κ) :
    Matrix (ι × Fin (N + 1)) (NoiseIdx N ι κ) ℝ :=
  gammaMat P * initStateProjMat + gwMat P * allDisturbanceProjMat

private lemma toEuclideanLin_add_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (M₁ M₂ : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    (M₁ + M₂).toEuclideanLin x = M₁.toEuclideanLin x + M₂.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_sub_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (M₁ M₂ : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    (M₁ - M₂).toEuclideanLin x = M₁.toEuclideanLin x - M₂.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) :
    (1 : Matrix α α ℝ).toEuclideanLin x = x := by
  simp

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (M₁ : Matrix α β ℝ) (M₂ : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_openLoopNoiseMat (P : CovarianceSteeringProblem N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (openLoopNoiseMat P).toEuclideanLin ω =
      (gammaMat P).toEuclideanLin (initStateRV ω) +
        (gwMat P).toEuclideanLin (allDisturbanceRV ω) := by
  rw [openLoopNoiseMat, toEuclideanLin_add_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply, toEuclideanLin_initStateProjMat,
    toEuclideanLin_allDisturbanceProjMat]

private lemma toEuclideanLin_openLoopNoiseMat_noiseMean (P : CovarianceSteeringProblem N ι κ) :
    (openLoopNoiseMat P).toEuclideanLin (noiseMean P.μ₀) = (gammaMat P).toEuclideanLin P.μ₀ := by
  rw [toEuclideanLin_openLoopNoiseMat, ← toEuclideanLin_initStateProjMat,
    toEuclideanLin_initStateProjMat_noiseMean]
  have hall : allDisturbanceRV (noiseMean (N := N) (κ := κ) P.μ₀) = 0 := by
    ext ⟨i, k⟩; simp [allDisturbanceRV]
  rw [hall, map_zero, add_zero]

private lemma linear_recurrence_rollout
    (A : Fin N → Matrix ι ι ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ ι)
    (d : Fin N → EuclideanSpace ℝ ι)
    (hstep : ∀ k : Fin N, x k.succ = (A k).toEuclideanLin (x k.castSucc) + d k) :
    ∀ (m : ℕ) (hm : m ≤ N),
      x ⟨m, Nat.lt_succ_of_le hm⟩ =
        (transMat A m 0).toEuclideanLin (x 0) +
          ∑ j : Fin N, (transMat A m (j.1 + 1)).toEuclideanLin (d j)
  | 0, _ => by simp [transMat]
  | m + 1, hm => by
    have hm_lt : m < N := hm
    let kIdx : Fin N := ⟨m, hm_lt⟩
    have ih := linear_recurrence_rollout A x d hstep m (Nat.le_of_lt hm_lt)
    have hsucc : x ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
        (A kIdx).toEuclideanLin (x ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩) + d kIdx := by
      simpa [kIdx] using hstep kIdx
    rw [hsucc, ih, map_add, map_sum]
    have h0 : (A kIdx).toEuclideanLin ((transMat A m 0).toEuclideanLin (x 0)) =
        (transMat A (m + 1) 0).toEuclideanLin (x 0) := by
      rw [transMat_succ_of_le A hm_lt (Nat.zero_le m), toEuclideanLin_mul_apply]
    have hsum : (∑ j : Fin N,
          (A kIdx).toEuclideanLin ((transMat A m (j.1 + 1)).toEuclideanLin (d j))) + d kIdx =
        ∑ j : Fin N, (transMat A (m + 1) (j.1 + 1)).toEuclideanLin (d j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kIdx)]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kIdx)]
      have hk_term : (transMat A (m + 1) (kIdx.1 + 1)).toEuclideanLin (d kIdx) = d kIdx := by
        simp [kIdx, transMat_self]
      have hk_old : (A kIdx).toEuclideanLin ((transMat A m (kIdx.1 + 1)).toEuclideanLin (d kIdx)) =
          0 := by
        simp [kIdx, transMat_eq_zero_of_lt A (Nat.lt_succ_self m)]
      rw [hk_old, zero_add, hk_term, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      rcases lt_or_gt_of_ne hjne with hjlt | hjgt
      · rw [transMat_succ_of_le A hm_lt hjlt, toEuclideanLin_mul_apply]
      · simp [transMat_eq_zero_of_lt A (Nat.lt_trans hjgt (Nat.lt_succ_self j.1)),
          transMat_eq_zero_of_lt A (Nat.succ_lt_succ hjgt)]
    rw [h0, add_assoc, hsum]

private lemma euclideanSpace_sum_apply {α β : Type*} [Fintype α] (f : α → EuclideanSpace ℝ β)
    (b : β) : (∑ a : α, f a) b = ∑ a : α, f a b := by
  classical
  have h : ∀ s : Finset α, (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact h Finset.univ

private lemma concat_of_rollout
    (P : CovarianceSteeringProblem N ι κ) (x : Fin (N + 1) → EuclideanSpace ℝ ι)
    (u : Fin N → EuclideanSpace ℝ κ) (w : Fin N → EuclideanSpace ℝ ι)
    (hstep : ∀ k : Fin N,
      x k.succ = (P.A k).toEuclideanLin (x k.castSucc) +
        (P.B k).toEuclideanLin (u k) + w k) :
    (WithLp.toLp 2 fun ik : ι × Fin (N + 1) ↦ x ik.2 ik.1) =
      (gammaMat P).toEuclideanLin (x 0) +
        (guMat P).toEuclideanLin (WithLp.toLp 2 fun jk : κ × Fin N ↦ u jk.2 jk.1) +
        (gwMat P).toEuclideanLin (WithLp.toLp 2 fun ik : ι × Fin N ↦ w ik.2 ik.1) := by
  ext ⟨i, k⟩
  have hk := linear_recurrence_rollout P.A x (fun j ↦ (P.B j).toEuclideanLin (u j) + w j)
    (fun j ↦ by rw [hstep j, add_assoc]) k.1 (Nat.lt_succ_iff.mp k.2)
  have hkeq : (⟨k.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp k.2)⟩ : Fin (N + 1)) = k := Fin.ext rfl
  rw [hkeq] at hk
  have hcoord := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hk
  rw [PiLp.add_apply, euclideanSpace_sum_apply] at hcoord
  have hterm : ∀ j : Fin N,
      (transMat P.A k.1 (j.1 + 1)).toEuclideanLin ((P.B j).toEuclideanLin (u j) + w j) i =
        (∑ l : κ, (transMat P.A k.1 (j.1 + 1) * P.B j) i l * u j l) +
          (∑ l : ι, transMat P.A k.1 (j.1 + 1) i l * w j l) := fun j ↦ by
    rw [map_add, PiLp.add_apply, ← toEuclideanLin_mul_apply]
    rfl
  simp_rw [hterm, Finset.sum_add_distrib] at hcoord
  change x k i = _
  rw [hcoord]
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gammaMat, guMat,
    gwMat, Matrix.of_apply, Fintype.sum_prod_type]
  conv_rhs =>
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l j ↦ (transMat P.A k.1 (j.1 + 1) * P.B j) i l * u j l)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l j ↦ transMat P.A k.1 (j.1 + 1) i l * w j l)]
  ring

/-- Concatenated state rollout Eq. `\eqref{eq:compact-dynamics}` (part 1):
`x = Γ x₀ + G_u u + G_w w`. -/
theorem concatState_eq_rollout (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    concatState P π ω =
      (gammaMat P).toEuclideanLin (initStateRV ω) +
        (guMat P).toEuclideanLin (concatControl P π ω) +
        (gwMat P).toEuclideanLin (allDisturbanceRV ω) := by
  have h := concat_of_rollout P (stateSeq P π ω) (controlSeq P π ω) (fun k ↦ disturbanceRV k ω)
    (fun k ↦ stateSeq_succ P π ω k)
  simpa [concatState, concatControl, allDisturbanceRV, stateSeq_zero] using h

/-- Concatenated mean trajectory `x̄ = Γ μ₀ + G_u v`. -/
theorem concatStateMean_eq (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) :
    concatStateMean P v =
      (gammaMat P).toEuclideanLin P.μ₀ + (guMat P).toEuclideanLin (concatV v) := by
  have h := concat_of_rollout P (stateMean P v) v (fun _ ↦ 0) (fun k ↦ by simp)
  have h0 : (WithLp.toLp 2 fun _ : ι × Fin N ↦ (0 : ℝ)) =
      (0 : EuclideanSpace ℝ (ι × Fin N)) := by ext; rfl
  simpa [concatStateMean, concatV, stateMean_zero, h0] using h

/-- Concatenated control feedback Eq. `\eqref{eq:compact-dynamics}` (part 2):
`u = v + K (x - x̄)` for `π ∈ Π₁`. -/
theorem concatControl_eq_feedback (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    concatControl P (π.toCausalPolicy P) ω =
      concatV π.v +
        π.gainMat.toEuclideanLin
          (concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v) := by
  ext ⟨j, k⟩
  simp only [concatControl, controlSeq_eq, StateHistoryPolicy.toCausalPolicy_law, concatV,
    PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    StateHistoryPolicy.gainMat_apply, Fintype.sum_prod_type, PiLp.sub_apply, concatState,
    concatStateMean, WithLp.ofLp_toLp]
  rw [euclideanSpace_sum_apply]
  congr 1
  rw [Finset.sum_comm]
  have hzero : ∀ τ : Fin (N + 1), ¬ τ.1 ≤ k.1 →
      (∑ i : ι, (if h : τ.1 ≤ k.1 then π.K k ⟨τ.1, Nat.lt_succ_of_le h⟩ j i else 0) *
        (stateSeq P (π.toCausalPolicy P) ω τ i - stateMean P π.v τ i)) = 0 := fun τ hτ ↦ by
    simp [hτ]
  have hfilt : ∑ τ : Fin (N + 1),
      (∑ i : ι, (if h : τ.1 ≤ k.1 then π.K k ⟨τ.1, Nat.lt_succ_of_le h⟩ j i else 0) *
        (stateSeq P (π.toCausalPolicy P) ω τ i - stateMean P π.v τ i)) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (N + 1) ↦ τ.1 ≤ k.1),
      (∑ i : ι, (if h : τ.1 ≤ k.1 then π.K k ⟨τ.1, Nat.lt_succ_of_le h⟩ j i else 0) *
        (stateSeq P (π.toCausalPolicy P) ω τ i - stateMean P π.v τ i)) :=
    (Finset.sum_filter_of_ne (fun τ _ hne ↦ by_contra fun hnot ↦ hne (hzero τ hnot))).symm
  rw [hfilt]
  refine (Finset.sum_bij'
    (s := Finset.univ)
    (t := Finset.univ.filter fun τ : Fin (N + 1) ↦ τ.1 ≤ k.1)
    (fun (τ : Fin (k.1 + 1)) _ ↦ Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ)
    (fun (τ : Fin (N + 1)) hτ ↦ ⟨τ.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hτ).2⟩)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ τ.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)
    fun τ _ ↦ ?_)
  simp only [Fin.val_castLE, Nat.le_of_lt_succ τ.2, ↓reduceDIte, Matrix.mulVec, dotProduct,
    PiLp.sub_apply]

private lemma openLoopNoiseMat_cov (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) :
    openLoopNoiseMat P * noiseCov P.S₀ P.W * (openLoopNoiseMat P)ᵀ = barS P := by
  let P₀ : Matrix ι (NoiseIdx N ι κ) ℝ := initStateProjMat
  let Pw : Matrix (ι × Fin N) (NoiseIdx N ι κ) ℝ := allDisturbanceProjMat
  have h1 : P₀ * noiseCov P.S₀ P.W * P₀ᵀ = P.S₀ := by
    have hcov := covMatrix_affine_noiseMeasure P hS₀ hW P₀ 0
    have hf : (fun ω ↦ P₀.toEuclideanLin ω + 0) = initStateRV :=
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_initStateProjMat]
    rw [hf, map_initStateRV_noiseMeasure P hS₀ hW,
      TauCeti.Probability.covMatrix_multivariateGaussian P.μ₀ hS₀] at hcov
    exact hcov.symm
  have h2 : P₀ * noiseCov P.S₀ P.W * Pwᵀ = (0 : Matrix ι (ι × Fin N) ℝ) := by
    have hcross := crossCovMatrix_affine_noiseMeasure P hS₀ hW P₀ 0 Pw 0
    have hf1 : (fun ω ↦ P₀.toEuclideanLin ω + 0) = initStateRV :=
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_initStateProjMat]
    have hf2 : (fun ω ↦ Pw.toEuclideanLin ω + 0) = allDisturbanceRV :=
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_allDisturbanceProjMat]
    rw [hf1, hf2] at hcross
    rw [← hcross]
    ext i ⟨j, k⟩
    simpa [crossCovMatrix_apply, allDisturbanceRV] using
      congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (crossCovMatrix_initState_disturbance P hS₀ hW k)
  have h3 : Pw * noiseCov P.S₀ P.W * P₀ᵀ = (0 : Matrix (ι × Fin N) ι ℝ) := by
    have hsymm : (noiseCov (N := N) (κ := κ) P.S₀ P.W)ᵀ = noiseCov P.S₀ P.W := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_noiseCov hS₀ hW).isHermitian.eq
    calc Pw * noiseCov P.S₀ P.W * P₀ᵀ
        = (P₀ * (noiseCov P.S₀ P.W)ᵀ * Pwᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hsymm, h2, Matrix.transpose_zero]
  have h4 : Pw * noiseCov P.S₀ P.W * Pwᵀ = Matrix.blockDiagonal P.W := by
    have hcross := crossCovMatrix_affine_noiseMeasure P hS₀ hW Pw 0 Pw 0
    have hf2 : (fun ω ↦ Pw.toEuclideanLin ω + 0) = allDisturbanceRV :=
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_allDisturbanceProjMat]
    rw [hf2] at hcross
    rw [← hcross]
    ext ⟨i, k⟩ ⟨j, l⟩
    have hkl := congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
      (crossCovMatrix_disturbance_disturbance P hS₀ hW k l)
    by_cases h : k = l
    · subst h
      simpa [crossCovMatrix_apply, allDisturbanceRV, Matrix.blockDiagonal_apply] using hkl
    · simpa [crossCovMatrix_apply, allDisturbanceRV, Matrix.blockDiagonal_apply, h] using hkl
  change (gammaMat P * P₀ + gwMat P * Pw) * noiseCov P.S₀ P.W *
      (gammaMat P * P₀ + gwMat P * Pw)ᵀ = barS P
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.mul_assoc]
  have ha : gammaMat P * (P₀ * (noiseCov P.S₀ P.W * (P₀ᵀ * (gammaMat P)ᵀ))) =
      gammaMat P * P.S₀ * (gammaMat P)ᵀ := by
    calc gammaMat P * (P₀ * (noiseCov P.S₀ P.W * (P₀ᵀ * (gammaMat P)ᵀ)))
        = gammaMat P * (P₀ * noiseCov P.S₀ P.W * P₀ᵀ) * (gammaMat P)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = gammaMat P * P.S₀ * (gammaMat P)ᵀ := by rw [h1]
  have hb : gammaMat P * (P₀ * (noiseCov P.S₀ P.W * (Pwᵀ * (gwMat P)ᵀ))) =
      (0 : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) ℝ) := by
    calc gammaMat P * (P₀ * (noiseCov P.S₀ P.W * (Pwᵀ * (gwMat P)ᵀ)))
        = gammaMat P * (P₀ * noiseCov P.S₀ P.W * Pwᵀ) * (gwMat P)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  have hc : gwMat P * (Pw * (noiseCov P.S₀ P.W * (P₀ᵀ * (gammaMat P)ᵀ))) =
      (0 : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) ℝ) := by
    calc gwMat P * (Pw * (noiseCov P.S₀ P.W * (P₀ᵀ * (gammaMat P)ᵀ)))
        = gwMat P * (Pw * noiseCov P.S₀ P.W * P₀ᵀ) * (gammaMat P)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h3, Matrix.mul_zero, Matrix.zero_mul]
  have hd : gwMat P * (Pw * (noiseCov P.S₀ P.W * (Pwᵀ * (gwMat P)ᵀ))) =
      gwMat P * Matrix.blockDiagonal P.W * (gwMat P)ᵀ := by
    calc gwMat P * (Pw * (noiseCov P.S₀ P.W * (Pwᵀ * (gwMat P)ᵀ)))
        = gwMat P * (Pw * noiseCov P.S₀ P.W * Pwᵀ) * (gwMat P)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = gwMat P * Matrix.blockDiagonal P.W * (gwMat P)ᵀ := by rw [h4]
  rw [ha, hb, hc, hd, add_zero, zero_add, barS_def]

/-- Exact affine representation of the concatenated state `x` under `π ∈ Π₁`:
`x(ω) = (I + G_u Θ) M_open ω + (G_u v - G_u Θ Γ μ₀)`. -/
theorem concatState_eq_affine (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    concatState P (π.toCausalPolicy P) ω =
      ((1 + guMat P * qParamOfGain P π.gainMat) * openLoopNoiseMat P).toEuclideanLin ω +
        ((guMat P).toEuclideanLin (concatV π.v) -
          (guMat P * qParamOfGain P π.gainMat * gammaMat P).toEuclideanLin P.μ₀) := by
  have hK := π.isCausalTimeBlock_gainMat
  have hinv := one_add_guMat_mul_qParamOfGain P hK
  let _ : Invertible (1 - guMat P * π.gainMat) := (isUnit_one_sub_guMat_mul P hK).invertible
  have hdx_eq : (1 - guMat P * π.gainMat).toEuclideanLin
      (concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v) =
      (openLoopNoiseMat P).toEuclideanLin ω - (gammaMat P).toEuclideanLin P.μ₀ := by
    have hroll := concatState_eq_rollout P (π.toCausalPolicy P) ω
    have hfb := concatControl_eq_feedback P π ω
    have hmean := concatStateMean_eq P π.v
    rw [hfb, map_add] at hroll
    rw [toEuclideanLin_sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_openLoopNoiseMat]
    calc (concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v) -
          (guMat P).toEuclideanLin (π.gainMat.toEuclideanLin
            (concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v))
        = (concatState P (π.toCausalPolicy P) ω -
            ((gammaMat P).toEuclideanLin P.μ₀ + (guMat P).toEuclideanLin (concatV π.v))) -
            (guMat P).toEuclideanLin (π.gainMat.toEuclideanLin
              (concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v)) := by rw [← hmean]
      _ = ((gammaMat P).toEuclideanLin (initStateRV ω) +
            (gwMat P).toEuclideanLin (allDisturbanceRV ω)) -
            (gammaMat P).toEuclideanLin P.μ₀ := by
          conv_lhs => lhs; lhs; rw [hroll]
          abel
  have hdx_solved : concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v =
      (1 + guMat P * qParamOfGain P π.gainMat).toEuclideanLin
        ((openLoopNoiseMat P).toEuclideanLin ω - (gammaMat P).toEuclideanLin P.μ₀) := by
    have hmul := congrArg (1 - guMat P * π.gainMat)⁻¹.toEuclideanLin hdx_eq
    rw [← toEuclideanLin_mul_apply, Matrix.inv_mul_of_invertible, toEuclideanLin_one_apply] at hmul
    rwa [hinv]
  have hsub := eq_add_of_sub_eq' hdx_solved
  rw [hsub, concatStateMean_eq, map_sub, toEuclideanLin_mul_apply,
    toEuclideanLin_add_apply (1 : Matrix _ _ ℝ) (guMat P * qParamOfGain P π.gainMat)
      ((gammaMat P).toEuclideanLin P.μ₀),
    toEuclideanLin_one_apply, toEuclideanLin_mul_apply (guMat P * qParamOfGain P π.gainMat)]
  abel

/-- Exact affine representation of the concatenated control `u` under `π ∈ Π₁`:
`u(ω) = Θ M_open ω + (v - Θ Γ μ₀)`. -/
theorem concatControl_eq_affine (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    concatControl P (π.toCausalPolicy P) ω =
      (qParamOfGain P π.gainMat * openLoopNoiseMat P).toEuclideanLin ω +
        (concatV π.v - (qParamOfGain P π.gainMat * gammaMat P).toEuclideanLin P.μ₀) := by
  have hKΘ : π.gainMat * (1 + guMat P * qParamOfGain P π.gainMat) =
      qParamOfGain P π.gainMat := by
    rw [one_add_guMat_mul_qParamOfGain P π.isCausalTimeBlock_gainMat]; rfl
  have hdx : concatState P (π.toCausalPolicy P) ω - concatStateMean P π.v =
      (1 + guMat P * qParamOfGain P π.gainMat).toEuclideanLin
        ((openLoopNoiseMat P).toEuclideanLin ω - (gammaMat P).toEuclideanLin P.μ₀) := by
    rw [concatState_eq_affine P π ω, concatStateMean_eq, map_sub,
      toEuclideanLin_mul_apply (1 + guMat P * qParamOfGain P π.gainMat) (openLoopNoiseMat P),
      toEuclideanLin_add_apply (1 : Matrix _ _ ℝ) (guMat P * qParamOfGain P π.gainMat)
        ((gammaMat P).toEuclideanLin P.μ₀),
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply (guMat P * qParamOfGain P π.gainMat)]
    abel
  rw [concatControl_eq_feedback P π ω, hdx, ← toEuclideanLin_mul_apply, hKΘ, map_sub,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  abel

/-- Mean of `concatState` under `π ∈ Π₁` equals `concatStateMean P π.v`. -/
theorem integral_concatState_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) :
    ∫ ω, concatState P (π.toCausalPolicy P) ω ∂(noiseMeasure P) = concatStateMean P π.v := by
  have hfun : concatState P (π.toCausalPolicy P) =
      fun ω ↦ ((1 + guMat P * qParamOfGain P π.gainMat) * openLoopNoiseMat P).toEuclideanLin ω +
        ((guMat P).toEuclideanLin (concatV π.v) -
          (guMat P * qParamOfGain P π.gainMat * gammaMat P).toEuclideanLin P.μ₀) :=
    funext (concatState_eq_affine P π)
  rw [hfun, integral_affine_noiseMeasure P hS₀ hW, toEuclideanLin_mul_apply,
    toEuclideanLin_openLoopNoiseMat_noiseMean, toEuclideanLin_add_apply,
    toEuclideanLin_one_apply, toEuclideanLin_mul_apply (guMat P * qParamOfGain P π.gainMat),
    concatStateMean_eq]
  abel

private def stateStepProjMat (k : Fin (N + 1)) : Matrix ι (ι × Fin (N + 1)) ℝ :=
  Matrix.of fun a bs ↦ if bs.2 = k ∧ a = bs.1 then 1 else 0

private def controlStepProjMat (k : Fin N) : Matrix κ (κ × Fin N) ℝ :=
  Matrix.of fun a bs ↦ if bs.2 = k ∧ a = bs.1 then 1 else 0

private lemma toEuclideanLin_stepProj_apply {α : Type*} {M_len : ℕ} [Fintype α] [DecidableEq α]
    (k : Fin M_len) (v : EuclideanSpace ℝ (α × Fin M_len)) :
    (Matrix.of fun (a : α) (bs : α × Fin M_len) ↦
      if bs.2 = k ∧ a = bs.1 then (1 : ℝ) else 0).toEuclideanLin v =
      WithLp.toLp 2 fun a ↦ v (a, k) := by
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro s _ hs; simp [hs]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro b _ hb; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [Ne.symm hb]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma toEuclideanLin_stateStepProjMat (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (k : Fin (N + 1)) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (stateStepProjMat (N := N) (ι := ι) k).toEuclideanLin (concatState P π ω) =
      stateSeq P π ω k := by
  rw [stateStepProjMat, toEuclideanLin_stepProj_apply]; ext a; rfl

private lemma toEuclideanLin_controlStepProjMat (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (controlStepProjMat (N := N) (κ := κ) k).toEuclideanLin (concatControl P π ω) =
      controlSeq P π ω k := by
  rw [controlStepProjMat, toEuclideanLin_stepProj_apply]; ext a; rfl

/-- Every state vector `x_k` under `π ∈ Π₁` is `MemLp 2`. -/
theorem memLp_stateSeq_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) (k : Fin (N + 1)) :
    MemLp (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) 2 (noiseMeasure P) := by
  have hmem : MemLp (concatState P (π.toCausalPolicy P)) 2 (noiseMeasure P) := by
    rw [show concatState P (π.toCausalPolicy P) = _ from funext (concatState_eq_affine P π)]
    exact memLp_affine_noiseMeasure P _ _
  rw [show (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (stateStepProjMat k).toEuclideanLin (concatState P (π.toCausalPolicy P) ω) from
    funext fun ω ↦ (toEuclideanLin_stateStepProjMat P (π.toCausalPolicy P) k ω).symm]
  exact (stateStepProjMat k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hmem

/-- Every control vector `u_k` under `π ∈ Π₁` is `MemLp 2`. -/
theorem memLp_controlSeq_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (π : StateHistoryPolicy N ι κ) (k : Fin N) :
    MemLp (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) 2 (noiseMeasure P) := by
  have hmem : MemLp (concatControl P (π.toCausalPolicy P)) 2 (noiseMeasure P) := by
    rw [show concatControl P (π.toCausalPolicy P) = _ from funext (concatControl_eq_affine P π)]
    exact memLp_affine_noiseMeasure P _ _
  rw [show (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (controlStepProjMat k).toEuclideanLin (concatControl P (π.toCausalPolicy P) ω) from
    funext fun ω ↦ (toEuclideanLin_controlStepProjMat P (π.toCausalPolicy P) k ω).symm]
  exact (controlStepProjMat k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hmem

/-- State expectation `∫ ω, stateSeq ... ω k` equals `stateMean P π.v k` for `π ∈ Π₁`. -/
theorem integral_stateSeq_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) (k : Fin (N + 1)) :
    ∫ ω, stateSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) = stateMean P π.v k := by
  have hmem : MemLp (concatState P (π.toCausalPolicy P)) 2 (noiseMeasure P) := by
    rw [show concatState P (π.toCausalPolicy P) = _ from funext (concatState_eq_affine P π)]
    exact memLp_affine_noiseMeasure P _ _
  rw [show (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (stateStepProjMat k).toEuclideanLin (concatState P (π.toCausalPolicy P) ω) from
    funext fun ω ↦ (toEuclideanLin_stateStepProjMat P (π.toCausalPolicy P) k ω).symm]
  have hint := ((stateStepProjMat k).toEuclideanLin.toContinuousLinearMap.integral_comp_comm
    (hmem.integrable one_le_two)).symm
  change ∫ ω, (stateStepProjMat k).toEuclideanLin.toContinuousLinearMap
      (concatState P (π.toCausalPolicy P) ω) ∂(noiseMeasure P) = _
  rw [← hint, integral_concatState_stateHistory P hS₀ hW π]
  change (stateStepProjMat k).toEuclideanLin (concatStateMean P π.v) = _
  rw [stateStepProjMat, toEuclideanLin_stepProj_apply]; ext a; rfl

/-- Control expectation `∫ ω, controlSeq ... ω k` equals `π.v k` for `π ∈ Π₁`. -/
theorem integral_controlSeq_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) (k : Fin N) :
    ∫ ω, controlSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) = π.v k := by
  have hfun : concatControl P (π.toCausalPolicy P) =
      fun ω ↦ (qParamOfGain P π.gainMat * openLoopNoiseMat P).toEuclideanLin ω +
        (concatV π.v - (qParamOfGain P π.gainMat * gammaMat P).toEuclideanLin P.μ₀) :=
    funext (concatControl_eq_affine P π)
  have hmem : MemLp (concatControl P (π.toCausalPolicy P)) 2 (noiseMeasure P) := by
    rw [hfun]; exact memLp_affine_noiseMeasure P _ _
  have hmean_concat : ∫ ω, concatControl P (π.toCausalPolicy P) ω ∂(noiseMeasure P) =
      concatV π.v := by
    rw [hfun, integral_affine_noiseMeasure P hS₀ hW, toEuclideanLin_mul_apply,
      toEuclideanLin_openLoopNoiseMat_noiseMean, toEuclideanLin_mul_apply]
    abel
  rw [show (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (controlStepProjMat k).toEuclideanLin (concatControl P (π.toCausalPolicy P) ω) from
    funext fun ω ↦ (toEuclideanLin_controlStepProjMat P (π.toCausalPolicy P) k ω).symm]
  have hint := ((controlStepProjMat k).toEuclideanLin.toContinuousLinearMap.integral_comp_comm
    (hmem.integrable one_le_two)).symm
  change ∫ ω, (controlStepProjMat k).toEuclideanLin.toContinuousLinearMap
      (concatControl P (π.toCausalPolicy P) ω) ∂(noiseMeasure P) = _
  rw [← hint, hmean_concat]
  change (controlStepProjMat k).toEuclideanLin (concatV π.v) = _
  rw [controlStepProjMat, toEuclideanLin_stepProj_apply]; ext a; rfl

/-- Covariance matrix Eq. `\eqref{eq:covXcovu}` (part 1):
`Cov(x) = (I + G_u Θ) S̄ (I + G_u Θ)ᵀ`. -/
theorem covMatrix_concatState (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) :
    TauCeti.covMatrix ((noiseMeasure P).map (concatState P (π.toCausalPolicy P))) =
      (1 + guMat P * qParamOfGain P π.gainMat) * barS P *
        (1 + guMat P * qParamOfGain P π.gainMat)ᵀ := by
  rw [show concatState P (π.toCausalPolicy P) = _ from funext (concatState_eq_affine P π),
    covMatrix_affine_noiseMeasure P hS₀ hW]
  let A := 1 + guMat P * qParamOfGain P π.gainMat
  calc A * openLoopNoiseMat P * noiseCov P.S₀ P.W * (A * openLoopNoiseMat P)ᵀ
      = A * (openLoopNoiseMat P * noiseCov P.S₀ P.W * (openLoopNoiseMat P)ᵀ) * Aᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = A * barS P * Aᵀ := by rw [openLoopNoiseMat_cov P hS₀ hW]

/-- Covariance matrix Eq. `\eqref{eq:covXcovu}` (part 2):
`Cov(u) = Θ S̄ Θᵀ`. -/
theorem covMatrix_concatControl (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) :
    TauCeti.covMatrix ((noiseMeasure P).map (concatControl P (π.toCausalPolicy P))) =
      qParamOfGain P π.gainMat * barS P * (qParamOfGain P π.gainMat)ᵀ := by
  rw [show concatControl P (π.toCausalPolicy P) = _ from funext (concatControl_eq_affine P π),
    covMatrix_affine_noiseMeasure P hS₀ hW]
  let Θ := qParamOfGain P π.gainMat
  calc Θ * openLoopNoiseMat P * noiseCov P.S₀ P.W * (Θ * openLoopNoiseMat P)ᵀ
      = Θ * (openLoopNoiseMat P * noiseCov P.S₀ P.W * (openLoopNoiseMat P)ᵀ) * Θᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Θ * barS P * Θᵀ := by rw [openLoopNoiseMat_cov P hS₀ hW]

/-- Marginal Gaussian law of every state `x_k` under `π ∈ Π₁`. -/
theorem map_stateSeq_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) (k : Fin (N + 1)) :
    (noiseMeasure P).map (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      multivariateGaussian (stateMean P π.v k)
        (TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k)) := by
  let M := stateStepProjMat k * ((1 + guMat P * qParamOfGain P π.gainMat) * openLoopNoiseMat P)
  let c := (stateStepProjMat k).toEuclideanLin
    ((guMat P).toEuclideanLin (concatV π.v) -
      (guMat P * qParamOfGain P π.gainMat * gammaMat P).toEuclideanLin P.μ₀)
  have hfun : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ M.toEuclideanLin ω + c := by
    funext ω
    rw [← toEuclideanLin_stateStepProjMat P (π.toCausalPolicy P) k ω,
      concatState_eq_affine P π ω, map_add, ← toEuclideanLin_mul_apply]
  have hmean : M.toEuclideanLin (noiseMean P.μ₀) + c = stateMean P π.v k := by
    rw [← integral_affine_noiseMeasure P hS₀ hW M c, ← hfun,
      integral_stateSeq_stateHistory P hS₀ hW π k]
  have hcov : M * noiseCov P.S₀ P.W * Mᵀ =
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) := by
    rw [← covMatrix_affine_noiseMeasure P hS₀ hW M c, ← hfun]
  conv_lhs => rw [hfun, map_affine_noiseMeasure P hS₀ hW M c, hmean, hcov]

end ConcatTrajectory

/-! ### 5. Difference-of-Convex (DCP) Decomposition and Component Convexity (Eq. (11)) -/

section DCPDecomposition

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- First convex component `J₁(v) := vᵀ R v + λ ‖F (Γ μ₀ + G_u v) - μ_d‖²` in Eq.
`\eqref{eq:Jdecomp}`. -/
def dcpJ1 (P : CovarianceSteeringProblem N ι κ) (v : EuclideanSpace ℝ (κ × Fin N)) : ℝ :=
  ⟪v, (calR P).toEuclideanLin v⟫_ℝ +
    P.lam * ‖(termProjMat N ι).toEuclideanLin
      ((gammaMat P).toEuclideanLin P.μ₀ + (guMat P).toEuclideanLin v) - P.μd‖ ^ 2

/-- Second convex component `J₂(Θ) := tr(R Θ S̄ Θᵀ)` in Eq. `\eqref{eq:Jdecomp}`. -/
def dcpJ2 (P : CovarianceSteeringProblem N ι κ)
    (Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) : ℝ :=
  (calR P * (Θ * barS P * Θᵀ)).trace

/-- Third convex component `J₃(Θ) := λ tr(F (I + G_u Θ) S̄ (I + G_u Θ)ᵀ Fᵀ + Σ_d)` in Eq.
`\eqref{eq:Jdecomp}`. -/
def dcpJ3 (P : CovarianceSteeringProblem N ι κ)
    (Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) : ℝ :=
  P.lam * (termProjMat N ι * ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ) *
    (termProjMat N ι)ᵀ + P.Sd).trace

/-- Fourth convex component
`J₄(Θ) := 2 λ tr((√Σ_d F (I + G_u Θ) S̄ (I + G_u Θ)ᵀ Fᵀ √Σ_d)^{1/2})` in Eq.
`\eqref{eq:Jdecomp}`. -/
def dcpJ4 (P : CovarianceSteeringProblem N ι κ)
    (Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) : ℝ :=
  2 * P.lam * (CFC.sqrt (CFC.sqrt P.Sd *
    (termProjMat N ι * ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ) *
      (termProjMat N ι)ᵀ) * CFC.sqrt P.Sd)).trace

/-- Full difference-of-convex objective `J̃(v, Θ) := J₁(v) + J₂(Θ) + J₃(Θ) - J₄(Θ)` from
Section 3. -/
def dcpJ (P : CovarianceSteeringProblem N ι κ)
    (v : EuclideanSpace ℝ (κ × Fin N)) (Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ) : ℝ :=
  dcpJ1 P v + dcpJ2 P Θ + dcpJ3 P Θ - dcpJ4 P Θ

private lemma toEuclideanLin_termProjMat_concatStateMean
    (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) :
    (termProjMat N ι).toEuclideanLin (concatStateMean P v) = stateMean P v (Fin.last N) := by
  rw [termProjMat, toEuclideanLin_stepProj_apply]; ext a; rfl

private lemma covMatrix_terminal_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (π : StateHistoryPolicy N ι κ) :
    TauCeti.covMatrix
      ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω (Fin.last N)) =
      termProjMat N ι *
        ((1 + guMat P * qParamOfGain P π.gainMat) * barS P *
          (1 + guMat P * qParamOfGain P π.gainMat)ᵀ) * (termProjMat N ι)ᵀ := by
  let A := 1 + guMat P * qParamOfGain P π.gainMat
  let M := termProjMat N ι * (A * openLoopNoiseMat P)
  let c := (termProjMat N ι).toEuclideanLin
    ((guMat P).toEuclideanLin (concatV π.v) -
      (guMat P * qParamOfGain P π.gainMat * gammaMat P).toEuclideanLin P.μ₀)
  have hterm_eq : termProjMat N ι = stateStepProjMat (Fin.last N) := rfl
  have hfun : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω (Fin.last N)) =
      fun ω ↦ M.toEuclideanLin ω + c := by
    funext ω
    dsimp only [M, c]
    rw [hterm_eq, ← toEuclideanLin_stateStepProjMat P (π.toCausalPolicy P) (Fin.last N) ω,
      concatState_eq_affine P π ω, map_add, ← toEuclideanLin_mul_apply]
  rw [hfun, covMatrix_affine_noiseMeasure P hS₀ hW M c]
  calc termProjMat N ι * (A * openLoopNoiseMat P) * noiseCov P.S₀ P.W *
        (termProjMat N ι * (A * openLoopNoiseMat P))ᵀ
      = termProjMat N ι *
          (A * (openLoopNoiseMat P * noiseCov P.S₀ P.W * (openLoopNoiseMat P)ᵀ) * Aᵀ) *
          (termProjMat N ι)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = termProjMat N ι * (A * barS P * Aᵀ) * (termProjMat N ι)ᵀ := by
        rw [openLoopNoiseMat_cov P hS₀ hW]

/-- Exact equivalence between Problem 1's objective `realObjective P (π.toCausalPolicy P)` and the
DCP objective `dcpJ P (concatV π.v) (qParamOfGain P π.gainMat)` under `π ∈ Π₁`
(Eq. `\eqref{eq:Jdecomp}`). -/
theorem realObjective_stateHistory_eq_dcpJ (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosSemidef)
    (π : StateHistoryPolicy N ι κ) :
    realObjective P (π.toCausalPolicy P) =
      dcpJ P (concatV π.v) (qParamOfGain P π.gainMat) := by
  let πc := π.toCausalPolicy P
  let Θ := qParamOfGain P π.gainMat
  have hsum_run : realRunningCost P πc =
      ∫ ω, ⟪concatControl P πc ω, (calR P).toEuclideanLin (concatControl P πc ω)⟫_ℝ
        ∂(noiseMeasure P) := by
    rw [realRunningCost_def]
    have hpt : ∀ ω, (∑ k : Fin N,
        ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ) =
        ⟪concatControl P πc ω, (calR P).toEuclideanLin (concatControl P πc ω)⟫_ℝ := fun ω ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, calR_def, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
        concatControl, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_comm
    have hint_k : ∀ k : Fin N,
        Integrable (fun ω ↦ ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ)
          (noiseMeasure P) := fun k ↦ by
      have hu := memLp_controlSeq_stateHistory P π k
      have hRu := (P.R k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hu
      refine (hu.norm.integrable_mul hRu.norm).mono'
        (hu.aestronglyMeasurable.inner hRu.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      change |⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ| ≤
        ‖controlSeq P πc ω k‖ * ‖(P.R k).toEuclideanLin (controlSeq P πc ω k)‖
      exact abs_real_inner_le_norm _ _
    have hint_sum : ∀ s : Finset (Fin N),
        (∑ k ∈ s, ∫ ω, ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ
          ∂(noiseMeasure P)) =
        ∫ ω, (∑ k ∈ s, ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ)
          ∂(noiseMeasure P) := fun s ↦ by
      have hint_s : ∀ t : Finset (Fin N),
          Integrable (fun ω ↦ ∑ k ∈ t,
            ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ)
            (noiseMeasure P) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          have heq : (fun ω ↦ ∑ k ∈ insert b t,
              ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ) =
              fun ω ↦ ⟪controlSeq P πc ω b, (P.R b).toEuclideanLin (controlSeq P πc ω b)⟫_ℝ +
                ∑ k ∈ t, ⟪controlSeq P πc ω k, (P.R k).toEuclideanLin (controlSeq P πc ω k)⟫_ℝ :=
            funext fun ω ↦ Finset.sum_insert hb
          rw [heq]
          exact (hint_k b).add iht
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, ih]
        exact (integral_add (hint_k a) (hint_s s)).symm
    rw [hint_sum Finset.univ]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hfun_u : concatControl P πc =
      fun ω ↦ (Θ * openLoopNoiseMat P).toEuclideanLin ω +
        (concatV π.v - (Θ * gammaMat P).toEuclideanLin P.μ₀) :=
    funext (concatControl_eq_affine P π)
  have hmem_u : MemLp (concatControl P πc) 2 (noiseMeasure P) := by
    rw [hfun_u]; exact memLp_affine_noiseMeasure P _ _
  have hmean_u : ∫ ω, concatControl P πc ω ∂(noiseMeasure P) = concatV π.v := by
    rw [hfun_u, integral_affine_noiseMeasure P hS₀ hW, toEuclideanLin_mul_apply,
      toEuclideanLin_openLoopNoiseMat_noiseMean, toEuclideanLin_mul_apply]
    abel
  rw [integral_quadratic_of_memLp hmem_u (calR P), hmean_u,
    covMatrix_concatControl P hS₀ hW π] at hsum_run
  have hcovN := covMatrix_terminal_stateHistory P hS₀ hW π
  have hSN_psd : (termProjMat N ι * ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ) *
      (termProjMat N ι)ᵀ).PosSemidef := by
    have h1 : ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_barS P hS₀ hW).mul_mul_conjTranspose_same (1 + guMat P * Θ)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h1.mul_mul_conjTranspose_same (termProjMat N ι)
  have hlawN : (noiseMeasure P).map (fun ω ↦ stateSeq P πc ω (Fin.last N)) =
      multivariateGaussian (stateMean P π.v (Fin.last N))
        (termProjMat N ι * ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ) *
          (termProjMat N ι)ᵀ) := by
    rw [← hcovN]; exact map_stateSeq_stateHistory P hS₀ hW π (Fin.last N)
  have hterm := realTerminalCost_of_gaussian P πc (stateMean P π.v (Fin.last N)) hSN_psd hSd hlawN
  rw [MeasureTheory.gaussianWassersteinSq_comm hSN_psd hSd, TauCeti.gaussianWassersteinSq_def,
    norm_sub_rev] at hterm
  have hμN : stateMean P π.v (Fin.last N) =
      (termProjMat N ι).toEuclideanLin
        ((gammaMat P).toEuclideanLin P.μ₀ + (guMat P).toEuclideanLin (concatV π.v)) := by
    rw [← concatStateMean_eq, toEuclideanLin_termProjMat_concatStateMean]
  rw [hμN] at hterm
  rw [realObjective_def, hsum_run, hterm, dcpJ, dcpJ1, dcpJ2, dcpJ3, dcpJ4, Matrix.trace_add]
  ring

private lemma convexOn_comp_linear_add {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (L : E →ₗ[ℝ] F) (c : F) :
    ConvexOn ℝ Set.univ (fun x ↦ f (L x + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : L (a • x + b • y) + c = a • (L x + c) + b • (L y + c) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc a • L x + b • L y + c = a • L x + b • L y + (a • c + b • c) := by rw [hc]
      _ = a • L x + a • c + (b • L y + b • c) := by abel
  dsimp only
  rw [hlin]
  exact hf.2 trivial trivial ha hb hab

private lemma convexOn_norm_sq_euclidean {α : Type*} [Fintype α] :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ α)) (fun x ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
    have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [h1, h2]
    have ha' : a = 1 - b := by linarith
    subst ha'
    ring
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]

/-- Convexity of `J₁(v)` on `ℝ^{mN}` when `R_k ⪰ 0` and `λ ≥ 0`. -/
theorem convexOn_dcpJ1 (P : CovarianceSteeringProblem N ι κ)
    (hR : ∀ k, (P.R k).PosSemidef) (hlam : 0 ≤ P.lam) :
    ConvexOn ℝ Set.univ (dcpJ1 P) := by
  have hcalR : (calR P).PosSemidef := posSemidef_calR P hR
  let L1 : EuclideanSpace ℝ (κ × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (κ × Fin N) :=
    (CFC.sqrt (calR P)).toEuclideanLin
  have hquad_eq : (fun v : EuclideanSpace ℝ (κ × Fin N) ↦ ⟪v, (calR P).toEuclideanLin v⟫_ℝ) =
      (fun w ↦ ‖w‖ ^ 2) ∘ L1 := by
    funext v
    have hsqrt_symm : (CFC.sqrt (calR P))ᴴ = CFC.sqrt (calR P) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (calR P))).isHermitian.eq
    calc ⟪v, (calR P).toEuclideanLin v⟫_ℝ
        = ⟪v, (CFC.sqrt (calR P) * CFC.sqrt (calR P)).toEuclideanLin v⟫_ℝ := by
          rw [CFC.sqrt_mul_sqrt_self (calR P) hcalR.nonneg]
      _ = ⟪v, ((CFC.sqrt (calR P))ᴴ).toEuclideanLin (L1 v)⟫_ℝ := by
          rw [toEuclideanLin_mul_apply, hsqrt_symm]
      _ = ⟪L1 v, L1 v⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ‖L1 v‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hconv1 : ConvexOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (κ × Fin N) ↦ ⟪v, (calR P).toEuclideanLin v⟫_ℝ) := by
    rw [hquad_eq]
    exact convexOn_norm_sq_euclidean.comp_linearMap L1
  let L2 : EuclideanSpace ℝ (κ × Fin N) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (termProjMat N ι).toEuclideanLin.comp (guMat P).toEuclideanLin
  let c2 : EuclideanSpace ℝ ι :=
    (termProjMat N ι).toEuclideanLin ((gammaMat P).toEuclideanLin P.μ₀) - P.μd
  have hconv2 : ConvexOn ℝ Set.univ (fun v ↦ P.lam • (‖L2 v + c2‖ ^ 2)) :=
    (convexOn_comp_linear_add convexOn_norm_sq_euclidean L2 c2).smul hlam
  refine (hconv1.add hconv2).congr fun v _ ↦ ?_
  simp only [Pi.add_apply, dcpJ1, L2, c2, LinearMap.comp_apply, map_add, smul_eq_mul]
  congr 3
  abel_nf

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) :
    (X * Xᵀ).trace = ∑ i : m, ∑ j : n, X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma convexOn_finset_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ a ∈ s, ConvexOn ℝ Set.univ (f a)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (h1.add h2).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma convexOn_sum_entry_sq {m n : Type*} [Fintype m] [Fintype n] :
    ConvexOn ℝ (Set.univ : Set (Matrix m n ℝ)) (fun X ↦ ∑ i : m, ∑ j : n, X i j ^ 2) := by
  refine convexOn_finset_sum Finset.univ _ fun i _ ↦
    convexOn_finset_sum Finset.univ _ fun j _ ↦ ?_
  let proj : Matrix m n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (Even.convexOn_pow (n := 2) ⟨1, rfl⟩).comp_linearMap proj

omit [DecidableEq κ] in
/-- Convexity of `J₂(Θ)` on `ℝ^{mN × n(N+1)}` when `R_k ⪰ 0`, `Σ₀ ⪰ 0`, and `W_k ⪰ 0`. -/
theorem convexOn_dcpJ2 (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hR : ∀ k, (P.R k).PosSemidef) :
    ConvexOn ℝ Set.univ (dcpJ2 P) := by
  classical
  have hcalR := posSemidef_calR P hR
  have hbarS := posSemidef_barS P hS₀ hW
  let L : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ →ₗ[ℝ] Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ :=
    { toFun := fun Θ ↦ CFC.sqrt (calR P) * Θ * CFC.sqrt (barS P)
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hR_symm : (CFC.sqrt (calR P))ᵀ = CFC.sqrt (calR P) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (calR P))).isHermitian.eq
  have hS_symm : (CFC.sqrt (barS P))ᵀ = CFC.sqrt (barS P) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (barS P))).isHermitian.eq
  have heq : dcpJ2 P = (fun X ↦ ∑ i, ∑ j, X i j ^ 2) ∘ L := by
    funext Θ
    simp only [Function.comp_apply, ← frobenius_norm_sq_eq_trace, L, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.transpose_mul, hR_symm, hS_symm, dcpJ2]
    symm
    calc (CFC.sqrt (calR P) * Θ * CFC.sqrt (barS P) *
          (CFC.sqrt (barS P) * (Θᵀ * CFC.sqrt (calR P)))).trace
        = (CFC.sqrt (calR P) * (Θ * (CFC.sqrt (barS P) * CFC.sqrt (barS P)) * Θᵀ) *
            CFC.sqrt (calR P)).trace := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt (calR P) * (Θ * barS P * Θᵀ) * CFC.sqrt (calR P)).trace := by
          rw [CFC.sqrt_mul_sqrt_self (barS P) hbarS.nonneg]
      _ = ((Θ * barS P * Θᵀ) * calR P).trace := hcalR.trace_sqrt_mul_mul_sqrt _
      _ = (calR P * (Θ * barS P * Θᵀ)).trace := Matrix.trace_mul_comm _ _
  rw [heq]
  exact convexOn_sum_entry_sq.comp_linearMap L

omit [DecidableEq κ] in
/-- Convexity of `J₃(Θ)` on `ℝ^{mN × n(N+1)}` when `Σ₀ ⪰ 0`, `W_k ⪰ 0`, and `λ ≥ 0`. -/
theorem convexOn_dcpJ3 (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hlam : 0 ≤ P.lam) :
    ConvexOn ℝ Set.univ (dcpJ3 P) := by
  have hbarS := posSemidef_barS P hS₀ hW
  let linPart : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ →ₗ[ℝ] Matrix ι (ι × Fin (N + 1)) ℝ :=
    { toFun := fun Θ ↦ termProjMat N ι * (guMat P * Θ) * CFC.sqrt (barS P)
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let c0 : Matrix ι (ι × Fin (N + 1)) ℝ := termProjMat N ι * CFC.sqrt (barS P)
  have hS_symm : (CFC.sqrt (barS P))ᵀ = CFC.sqrt (barS P) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (barS P))).isHermitian.eq
  have hconv_base : ConvexOn ℝ Set.univ
      (fun Θ : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ ↦
        P.lam • (∑ i, ∑ j, (linPart Θ + c0) i j ^ 2)) :=
    (convexOn_comp_linear_add convexOn_sum_entry_sq linPart c0).smul hlam
  have hconst : ConvexOn ℝ (Set.univ : Set (Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ))
      (fun _ ↦ P.lam * P.Sd.trace) := convexOn_const _ convex_univ
  refine (hconv_base.add hconst).congr fun Θ _ ↦ ?_
  have haff : linPart Θ + c0 = termProjMat N ι * (1 + guMat P * Θ) * CFC.sqrt (barS P) := by
    change termProjMat N ι * (guMat P * Θ) * CFC.sqrt (barS P) +
        termProjMat N ι * CFC.sqrt (barS P) = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    exact add_comm _ _
  simp only [Pi.add_apply, smul_eq_mul, ← frobenius_norm_sq_eq_trace, haff, dcpJ3, Matrix.trace_add,
    mul_add]
  congr 2
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_symm]
  calc (termProjMat N ι * (1 + guMat P * Θ) * CFC.sqrt (barS P) *
        (CFC.sqrt (barS P) * ((1 + guMat P * Θ)ᵀ * (termProjMat N ι)ᵀ))).trace
      = (termProjMat N ι * ((1 + guMat P * Θ) * (CFC.sqrt (barS P) * CFC.sqrt (barS P)) *
          (1 + guMat P * Θ)ᵀ) * (termProjMat N ι)ᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (termProjMat N ι * ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ) *
          (termProjMat N ι)ᵀ).trace := by rw [CFC.sqrt_mul_sqrt_self (barS P) hbarS.nonneg]

omit [DecidableEq κ] in
/-- Convexity of `J₄(Θ)` on `ℝ^{mN × n(N+1)}` via the matrix nuclear norm
`J₄(Θ) = 2 λ ‖√Σ_d F (I + G_u Θ) √S̄‖_*` (`Matrix.convexOn_nuclearNorm`) when
`Σ₀ ⪰ 0`, `W_k ⪰ 0`, and `λ ≥ 0`. -/
theorem convexOn_dcpJ4 (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hlam : 0 ≤ P.lam) :
    ConvexOn ℝ Set.univ (dcpJ4 P) := by
  have hbarS := posSemidef_barS P hS₀ hW
  let linPart : Matrix (κ × Fin N) (ι × Fin (N + 1)) ℝ →ₗ[ℝ] Matrix ι (ι × Fin (N + 1)) ℝ :=
    { toFun := fun Θ ↦ CFC.sqrt P.Sd * (termProjMat N ι * (guMat P * Θ) * CFC.sqrt (barS P))
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let c0 : Matrix ι (ι × Fin (N + 1)) ℝ := CFC.sqrt P.Sd * (termProjMat N ι * CFC.sqrt (barS P))
  have hSd_symm : (CFC.sqrt P.Sd)ᵀ = CFC.sqrt P.Sd := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P.Sd)).isHermitian.eq
  have hS_symm : (CFC.sqrt (barS P))ᵀ = CFC.sqrt (barS P) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (barS P))).isHermitian.eq
  have hconv := (convexOn_comp_linear_add Matrix.convexOn_nuclearNorm linPart c0).smul
    (mul_nonneg zero_le_two hlam)
  refine hconv.congr fun Θ _ ↦ ?_
  have haff : linPart Θ + c0 =
      CFC.sqrt P.Sd * (termProjMat N ι * (1 + guMat P * Θ) * CFC.sqrt (barS P)) := by
    change CFC.sqrt P.Sd * (termProjMat N ι * (guMat P * Θ) * CFC.sqrt (barS P)) +
        CFC.sqrt P.Sd * (termProjMat N ι * CFC.sqrt (barS P)) = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add]
    exact add_comm _ _
  simp only [smul_eq_mul, dcpJ4]
  congr 1
  have hnuc := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm
    (1 : Matrix ι ι ℝ) (linPart Θ + c0)
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, CFC.sqrt_one] at hnuc
  rw [← hnuc, haff]
  congr 2
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hSd_symm, hS_symm]
  calc CFC.sqrt P.Sd * (termProjMat N ι * (1 + guMat P * Θ) * CFC.sqrt (barS P)) *
        (CFC.sqrt (barS P) * ((1 + guMat P * Θ)ᵀ * (termProjMat N ι)ᵀ) * CFC.sqrt P.Sd)
      = CFC.sqrt P.Sd *
          (termProjMat N ι * ((1 + guMat P * Θ) * (CFC.sqrt (barS P) * CFC.sqrt (barS P)) *
            (1 + guMat P * Θ)ᵀ) * (termProjMat N ι)ᵀ) * CFC.sqrt P.Sd := by
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt P.Sd *
          (termProjMat N ι * ((1 + guMat P * Θ) * barS P * (1 + guMat P * Θ)ᵀ) *
            (termProjMat N ι)ᵀ) * CFC.sqrt P.Sd := by
        rw [CFC.sqrt_mul_sqrt_self (barS P) hbarS.nonneg]

end DCPDecomposition

end Papers.arxiv_2205_10740
