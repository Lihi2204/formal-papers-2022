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

public import Papers.arxiv_2205_10740.StateHistoryPolicy
public import TauCeti.Analysis.Matrix.SchurComplement

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Independence.Map

/-!
# Randomized State-Feedback Policies (`Π₂`) and Moment/Objective Equivalence

Formalizes Section 4 of Balci–Bakolas (`arXiv:2205.10740v1`): the randomized affine state-feedback
policy class `Π₂`, exact Gaussian propagation of state and control means and covariances
(Eqs. (13)–(14)), state-covariance dynamics under general `L²` causal and state-history policies
(Eqs. (15)–(16)), Assumption 1 (`NonSingularStateCov`), Lemma 1 (exact matching of all state and
control first and second moments by a randomized state-feedback policy — proved both under
Assumption 1 using `(Σ_k^{(1)})⁻¹` and unconditionally for arbitrary singular covariances using
`Matrix.covariancePseudoInverse`, plus the Remark on general causal policies `π ∈ Π₀`), and
Theorem 1 (`J₂⋆ ≤ J₁⋆` unconditionally without Assumption 1).

## Main declarations

- `RandomizedPolicy`, `randStateCov`, `randControlCov`, `RandomizedPolicy.toCausalPolicy`:
  randomized policy class `Π₂` and recursive covariance operators.
- `map_stateSeq_randomized`, `map_controlSeq_randomized`, `integral_stateSeq_randomized`,
  `covMatrix_stateSeq_randomized`, `covMatrix_controlSeq_randomized`: exact Gaussian law and
  moment propagation Eqs. (13)–(14).
- `covMatrix_stateSeq_succ_causal`: general causal state covariance step Eq. (15).
- `NonSingularStateCov`: Assumption 1 (`Σ_k ≻ 0` for all `π ∈ Π₁` and `k ∈ {0, ..., N}`).
- `matchedRandomizedPolicy_pseudoInv`, `equivalence_policies_causal_pseudoInv`,
  `equivalence_policies_pseudoInv`, `equivalence_policies`, `equivalence_policies_causal_posDef`:
  Lemma 1 and Remark (lines 355–360).
- `realObjective_matched_eq`, `optimal_randomized_le_stateHistory`,
  `sInf_randomized_le_sInf_stateHistory`: Theorem 1 (`J₂⋆ ≤ J₁⋆`).

## Source correspondence

- `main.tex` (`\label{s:randomized-policy}`, lines 238–386):
  - Eq. `\eqref{eq:random-state-policy}`: `RandomizedPolicy`, `RandomizedPolicy.toCausalPolicy`.
  - Eqs. `\eqref{eq:state-mean-cov-under-random-policy}`,
    `\eqref{eq:control-mean-cov-under-random-policy}`: `randStateCov`, `randControlCov`,
    `integral_stateSeq_randomized`, `covMatrix_stateSeq_randomized`,
    `integral_controlSeq_randomized`, `covMatrix_controlSeq_randomized`.
  - Eqs. `\eqref{eq:state-cov-under-history}`, `\eqref{eq:LandMdef}`:
    `covMatrix_stateSeq_succ_causal`.
  - Assumption 1: `NonSingularStateCov`.
  - Lemma 1: `equivalence_policies`,
    `equivalence_policies_pseudoInv`.
  - Remark (lines 355–360): `equivalence_policies_causal_posDef`,
    `equivalence_policies_causal_pseudoInv`.
  - Theorem 1 (lines 362–385): `optimal_randomized_le_stateHistory`,
    `sInf_randomized_le_sInf_stateHistory`.

## Formalization Notes

- `main.tex` line 246 writes `Q_k^{(2)} ∈ S_n^+` instead of `S_m^+` (`Matrix κ κ ℝ`).
- `main.tex` lines 277–278 and 333 write `K_τ^{(1)}` (missing index `k`) and `M_k` (for `U_k`).
- Theorem 1 (`main.tex` lines 362–385) omits Assumption 1 in its statement while citing Lemma 1
  in its proof; Theorem 1 holds unconditionally as stated by replacing `(Σ_k^{(1)})⁻¹` with
  `Matrix.covariancePseudoInverse` (`equivalence_policies_pseudoInv`), which reduces to
  `(Σ_k^{(1)})⁻¹` whenever `Σ_k^{(1)} ≻ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2205_10740

/-! ### 1. Randomized State-Feedback Policies (`Π₂`) and Covariance Recursion -/

/-- Space `Π₂` of randomized affine state-feedback policies
`m_k^{(2)}(x_k) = v_k^{(2)} + K_k^{(2)} (x_k - x̄_k) + n_k` with `n_k ~ N(0, Q_k^{(2)})` and
`Q_k^{(2)} ∈ S_m^+` (Eq. `\eqref{eq:random-state-policy}`). -/
@[ext]
structure RandomizedPolicy (N : ℕ) (ι κ : Type*) where
  /-- Feedforward control mean vectors `v_k^{(2)}`. -/
  v : Fin N → EuclideanSpace ℝ κ
  /-- Memoryless state-feedback gain matrices `K_k^{(2)}`. -/
  K : Fin N → Matrix κ ι ℝ
  /-- Randomization covariance matrices `Q_k^{(2)} ∈ S_m^+`. -/
  Q : Fin N → Matrix κ κ ℝ
  /-- Positive semidefiniteness of `Q_k^{(2)}` at every step. -/
  posSemidef_Q : ∀ k : Fin N, (Q k).PosSemidef

section RandCovRecursion

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

private def randStateCovAux (P : CovarianceSteeringProblem N ι κ)
    (K : Fin N → Matrix κ ι ℝ) (Q : Fin N → Matrix κ κ ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => P.S₀
  | k + 1 =>
    if hk : k < N then
      let kIdx : Fin N := ⟨k, hk⟩
      (P.A kIdx + P.B kIdx * K kIdx) * randStateCovAux P K Q k *
        (P.A kIdx + P.B kIdx * K kIdx)ᵀ +
        P.B kIdx * Q kIdx * (P.B kIdx)ᵀ + P.W kIdx
    else 0

/-- State covariance trajectory `Σ₀, ..., Σ_N` induced by `(K, Q)` via Eq.
`\eqref{eq:state-cov-under-random-policy}`. -/
def randStateCov (P : CovarianceSteeringProblem N ι κ)
    (K : Fin N → Matrix κ ι ℝ) (Q : Fin N → Matrix κ κ ℝ)
    (k : Fin (N + 1)) : Matrix ι ι ℝ :=
  randStateCovAux P K Q k.1

@[simp]
theorem randStateCov_zero (P : CovarianceSteeringProblem N ι κ)
    (K : Fin N → Matrix κ ι ℝ) (Q : Fin N → Matrix κ κ ℝ) :
    randStateCov P K Q 0 = P.S₀ := by
  rfl

@[simp]
theorem randStateCov_succ (P : CovarianceSteeringProblem N ι κ)
    (K : Fin N → Matrix κ ι ℝ) (Q : Fin N → Matrix κ κ ℝ) (k : Fin N) :
    randStateCov P K Q k.succ =
      (P.A k + P.B k * K k) * randStateCov P K Q k.castSucc * (P.A k + P.B k * K k)ᵀ +
        P.B k * Q k * (P.B k)ᵀ + P.W k := by
  simp [randStateCov, randStateCovAux, k.2]

/-- Control covariance `U_k = K_k Σ_k K_kᵀ + Q_k` from Eq.
`\eqref{eq:control-mean-cov-under-random-policy}`. -/
def randControlCov (P : CovarianceSteeringProblem N ι κ)
    (K : Fin N → Matrix κ ι ℝ) (Q : Fin N → Matrix κ κ ℝ) (k : Fin N) : Matrix κ κ ℝ :=
  K k * randStateCov P K Q k.castSucc * (K k)ᵀ + Q k

lemma randControlCov_def (P : CovarianceSteeringProblem N ι κ)
    (K : Fin N → Matrix κ ι ℝ) (Q : Fin N → Matrix κ κ ℝ) (k : Fin N) :
    randControlCov P K Q k = K k * randStateCov P K Q k.castSucc * (K k)ᵀ + Q k := by
  rfl

theorem posSemidef_randStateCov (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (K : Fin N → Matrix κ ι ℝ) {Q : Fin N → Matrix κ κ ℝ} (hQ : ∀ k, (Q k).PosSemidef) :
    ∀ k : Fin (N + 1), (randStateCov P K Q k).PosSemidef := by
  intro k
  induction k using Fin.induction with
  | zero => simpa using hS₀
  | succ k ih =>
    rw [randStateCov_succ]
    have h1 : ((P.A k + P.B k * K k) * randStateCov P K Q k.castSucc *
        (P.A k + P.B k * K k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ih.mul_mul_conjTranspose_same (P.A k + P.B k * K k)
    have h2 : (P.B k * Q k * (P.B k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hQ k).mul_mul_conjTranspose_same (P.B k)
    exact (h1.add h2).add (hW k)

theorem posSemidef_randControlCov (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (K : Fin N → Matrix κ ι ℝ) {Q : Fin N → Matrix κ κ ℝ} (hQ : ∀ k, (Q k).PosSemidef)
    (k : Fin N) :
    (randControlCov P K Q k).PosSemidef := by
  rw [randControlCov_def]
  have h1 : (K k * randStateCov P K Q k.castSucc * (K k)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_randStateCov P hS₀ hW K hQ k.castSucc).mul_mul_conjTranspose_same (K k)
  exact h1.add (hQ k)

end RandCovRecursion

/-! ### 2. Embedding into `Π₀` and Exact Gaussian Propagation (Eqs. (13)–(14)) -/

section RandGaussianPropagation

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Embeds a randomized state-feedback policy `π ∈ Π₂` into `CausalPolicy N ι κ` (`Π₀`) by
realizing `n_k = √Q_k z_k` from the independent standard Gaussian sequence `z_k`. -/
def RandomizedPolicy.toCausalPolicy (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) : CausalPolicy N ι κ where
  law k x z :=
    π.v k + (π.K k).toEuclideanLin (x (Fin.last k.1) - stateMean P π.v k.castSucc) +
      (CFC.sqrt (π.Q k)).toEuclideanLin (z (Fin.last k.1))
  measurable_law k := by
    refine (measurable_const.add ?_).add ?_
    · exact (π.K k).toEuclideanLin.toContinuousLinearMap.measurable.comp
        (((measurable_pi_apply (Fin.last k.1)).comp measurable_fst).sub measurable_const)
    · exact (CFC.sqrt (π.Q k)).toEuclideanLin.toContinuousLinearMap.measurable.comp
        ((measurable_pi_apply (Fin.last k.1)).comp measurable_snd)

theorem RandomizedPolicy.toCausalPolicy_law (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin N)
    (x : Fin (k.1 + 1) → EuclideanSpace ℝ ι) (z : Fin (k.1 + 1) → EuclideanSpace ℝ κ) :
    (π.toCausalPolicy P).law k x z =
      π.v k + (π.K k).toEuclideanLin (x (Fin.last k.1) - stateMean P π.v k.castSucc) +
        (CFC.sqrt (π.Q k)).toEuclideanLin (z (Fin.last k.1)) := by
  rfl

/-- If `Q_k = 0` for all `k`, `π.toCausalPolicy P` is deterministic (`IsDeterministicCausal`). -/
theorem RandomizedPolicy.isDeterministicCausal_of_Q_eq_zero
    (P : CovarianceSteeringProblem N ι κ) (π : RandomizedPolicy N ι κ)
    (hQ : ∀ k, π.Q k = 0) :
    IsDeterministicCausal (π.toCausalPolicy P) := by
  rw [isDeterministicCausal_iff]
  intro k x z₁ z₂
  simp [RandomizedPolicy.toCausalPolicy_law, hQ k, CFC.sqrt_zero]

private def randStateNoiseMatAux (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) : ℕ → Matrix ι (NoiseIdx N ι κ) ℝ
  | 0 => initStateProjMat
  | m + 1 =>
    if hm : m < N then
      let k : Fin N := ⟨m, hm⟩
      (P.A k + P.B k * π.K k) * randStateNoiseMatAux P π m +
        P.B k * CFC.sqrt (π.Q k) * auxNoiseProjMat k + disturbanceProjMat k
    else 0

/-- Explicit linear noise map `M_k^x` such that `x_k(ω) - μ_k = M_k^x (ω - noiseMean μ₀)`. -/
private def randStateNoiseMat (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin (N + 1)) : Matrix ι (NoiseIdx N ι κ) ℝ :=
  randStateNoiseMatAux P π k.1

/-- Explicit linear noise map `M_k^u` such that `u_k(ω) - v_k = M_k^u (ω - noiseMean μ₀)`. -/
private def randControlNoiseMat (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin N) : Matrix κ (NoiseIdx N ι κ) ℝ :=
  π.K k * randStateNoiseMat P π k.castSucc + CFC.sqrt (π.Q k) * auxNoiseProjMat k

private lemma randStateNoiseMat_zero (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) :
    randStateNoiseMat P π 0 = initStateProjMat := rfl

private lemma randStateNoiseMat_succ (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    randStateNoiseMat P π k.succ =
      (P.A k + P.B k * π.K k) * randStateNoiseMat P π k.castSucc +
        P.B k * CFC.sqrt (π.Q k) * auxNoiseProjMat k + disturbanceProjMat k := by
  simp [randStateNoiseMat, randStateNoiseMatAux, k.2]

/-- Support vanishing above time step `k`: columns `(l, s)` with `k ≤ s` are zero. -/
private lemma randStateNoiseMatAux_future_zero (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) :
    ∀ (m : ℕ) (s : Fin N), m ≤ s.1 →
      (∀ i l, randStateNoiseMatAux P π m i (Sum.inr (Sum.inl (l, s))) = 0) ∧
      (∀ i j, randStateNoiseMatAux P π m i (Sum.inr (Sum.inr (j, s))) = 0)
  | 0, s, _ =>
    ⟨fun _ _ ↦ by simp [randStateNoiseMatAux], fun _ _ ↦ by simp [randStateNoiseMatAux]⟩
  | m + 1, s, hms => by
    by_cases hm : m < N
    · have ih := randStateNoiseMatAux_future_zero P π m s (Nat.le_of_succ_le hms)
      have hne : (⟨m, hm⟩ : Fin N) ≠ s := fun heq ↦
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hms)) (congrArg Fin.val heq)
      refine ⟨fun i l ↦ ?_, fun i j ↦ ?_⟩
      · simp only [randStateNoiseMatAux, hm, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply,
          disturbanceProjMat_apply, auxNoiseProjMat_apply, ih.1, mul_zero,
          Finset.sum_const_zero, add_zero, hne, and_false, ↓reduceIte]
      · simp only [randStateNoiseMatAux, hm, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply,
          disturbanceProjMat_apply, auxNoiseProjMat_apply, ih.2, mul_zero,
          Finset.sum_const_zero, add_zero, hne, and_false, ↓reduceIte]
    · simp [randStateNoiseMatAux, hm]

private lemma randStateNoiseMat_orth_disturbance (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    randStateNoiseMat P π k.castSucc * noiseCov P.S₀ P.W *
      (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (0 : Matrix ι ι ℝ) := by
  have hfut := (randStateNoiseMatAux_future_zero P π k.1 k le_rfl).1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, disturbanceProjMat_apply,
    noiseCov_def, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.blockDiagonal_apply, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hsk : k = s
  · subst hsk
    have hinner : ∑ x : ι, ∑ x_1 : Fin N,
        randStateNoiseMat P π k.castSucc i (Sum.inr (Sum.inl (x, x_1))) *
          (if x_1 = k then P.W x_1 x l else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x_1 _ ↦ ?_
      by_cases hx : x_1 = k
      · subst hx; simp [randStateNoiseMat, hfut i x]
      · simp [hx]
    rw [hinner, zero_mul]
  · simp [hsk]

private lemma randStateNoiseMat_orth_auxNoise (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    randStateNoiseMat P π k.castSucc * noiseCov P.S₀ P.W *
      (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (0 : Matrix ι κ ℝ) := by
  have hfut := (randStateNoiseMatAux_future_zero P π k.1 k le_rfl).2
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, auxNoiseProjMat_apply,
    noiseCov_def, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hsk : k = s
  · subst hsk
    have hinner : ∑ x : κ, ∑ x_1 : Fin N,
        randStateNoiseMat P π k.castSucc i (Sum.inr (Sum.inr (x, x_1))) *
          (if (x, x_1) = (l, k) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x_1 _ ↦ ?_
      by_cases hx : x_1 = k
      · subst hx; simp [randStateNoiseMat, hfut i x]
      · simp [Prod.ext_iff, hx]
    rw [hinner, zero_mul]
  · simp [hsk]

private lemma stateSeq_randomized_affine (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    ∀ k : Fin (N + 1),
      stateSeq P (π.toCausalPolicy P) ω k =
        (randStateNoiseMat P π k).toEuclideanLin ω +
          (stateMean P π.v k - (randStateNoiseMat P π k).toEuclideanLin (noiseMean P.μ₀)) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [stateSeq_zero, stateMean_zero, randStateNoiseMat_zero,
      toEuclideanLin_initStateProjMat, toEuclideanLin_initStateProjMat_noiseMean, sub_self,
      add_zero]
  | succ k ih =>
    have hlast : stateSeq P (π.toCausalPolicy P) ω
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) (Fin.last k.1)) =
        stateSeq P (π.toCausalPolicy P) ω k.castSucc := by
      congr 1
    have hzlast : auxNoiseRV ⟨(Fin.last k.1).1, Nat.lt_of_lt_of_le (Fin.last k.1).2 k.2⟩ ω =
        auxNoiseRV k ω := by
      congr 1
    have hctrl : controlSeq P (π.toCausalPolicy P) ω k =
        π.v k + (π.K k).toEuclideanLin
          (stateSeq P (π.toCausalPolicy P) ω k.castSucc - stateMean P π.v k.castSucc) +
          (CFC.sqrt (π.Q k)).toEuclideanLin (auxNoiseRV k ω) := by
      rw [controlSeq_eq, RandomizedPolicy.toCausalPolicy_law, hlast, hzlast]
    have hdist0 : disturbanceRV (N := N) (ι := ι) (κ := κ) k (noiseMean P.μ₀) = 0 := by
      ext i; simp
    have haux0 : auxNoiseRV (N := N) (ι := ι) (κ := κ) k (noiseMean P.μ₀) = 0 := by
      ext j; simp
    rw [stateSeq_succ, hctrl, ih, randStateNoiseMat_succ, stateMean_succ]
    simp only [LinearMap.add_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add,
      map_sub, toEuclideanLin_auxNoiseProjMat, toEuclideanLin_disturbanceProjMat, hdist0, haux0,
      map_zero]
    abel

private lemma controlSeq_randomized_affine (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (k : Fin N) :
    controlSeq P (π.toCausalPolicy P) ω k =
      (randControlNoiseMat P π k).toEuclideanLin ω +
        (π.v k - (randControlNoiseMat P π k).toEuclideanLin (noiseMean P.μ₀)) := by
  have hlast : stateSeq P (π.toCausalPolicy P) ω
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) (Fin.last k.1)) =
      stateSeq P (π.toCausalPolicy P) ω k.castSucc := by
    congr 1
  have hzlast : auxNoiseRV ⟨(Fin.last k.1).1, Nat.lt_of_lt_of_le (Fin.last k.1).2 k.2⟩ ω =
      auxNoiseRV k ω := by
    congr 1
  have haux0 : auxNoiseRV (N := N) (ι := ι) (κ := κ) k (noiseMean P.μ₀) = 0 := by
    ext j; simp
  rw [controlSeq_eq, RandomizedPolicy.toCausalPolicy_law, hlast, hzlast,
    stateSeq_randomized_affine P π ω k.castSucc, randControlNoiseMat]
  simp only [LinearMap.add_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add, map_sub,
    toEuclideanLin_auxNoiseProjMat, haux0, map_zero]
  abel

private lemma randStateNoiseMat_cov_eq (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (π : RandomizedPolicy N ι κ) :
    ∀ k : Fin (N + 1),
      randStateNoiseMat P π k * noiseCov P.S₀ P.W * (randStateNoiseMat P π k)ᵀ =
        randStateCov P π.K π.Q k := by
  have hsymm : (noiseCov (N := N) (κ := κ) P.S₀ P.W)ᵀ = noiseCov P.S₀ P.W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_noiseCov hS₀ hW).isHermitian.eq
  have hW_cov : ∀ k : Fin N,
      (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov P.S₀ P.W *
        (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = P.W k := fun k ↦ by
    have hc := covMatrix_affine_noiseMeasure P hS₀ hW
      (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k) 0
    have hf : (fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0) =
        disturbanceRV k := by funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
    rw [hf, map_disturbanceRV_noiseMeasure P hS₀ hW k,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 (hW k)] at hc
    exact hc.symm
  have hZ_cov : ∀ k : Fin N,
      (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov P.S₀ P.W *
        (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (1 : Matrix κ κ ℝ) := fun k ↦ by
    have hc := covMatrix_affine_noiseMeasure P hS₀ hW
      (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) 0
    have hf : (fun ω ↦ (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0) =
        auxNoiseRV k := by funext ω; rw [add_zero, toEuclideanLin_auxNoiseProjMat]
    rw [hf, map_auxNoiseRV_noiseMeasure P hS₀ hW k,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one] at hc
    exact hc.symm
  have hWZ : ∀ k : Fin N,
      (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov P.S₀ P.W *
        (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (0 : Matrix ι κ ℝ) := fun k ↦ by
    have hc := crossCovMatrix_affine_noiseMeasure P hS₀ hW
      (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k) 0
      (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) 0
    have hf1 : (fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0) =
        disturbanceRV k := by funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
    have hf2 : (fun ω ↦ (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0) =
        auxNoiseRV k := by funext ω; rw [add_zero, toEuclideanLin_auxNoiseProjMat]
    rw [hf1, hf2, crossCovMatrix_disturbance_auxNoise P hS₀ hW k k] at hc
    exact hc.symm
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [randStateNoiseMat_zero, randStateCov_zero]
    have hc := covMatrix_affine_noiseMeasure P hS₀ hW
      (initStateProjMat (N := N) (ι := ι) (κ := κ)) 0
    have hf : (fun ω ↦ (initStateProjMat (N := N) (ι := ι) (κ := κ)).toEuclideanLin ω + 0) =
        initStateRV := by
      funext ω; rw [add_zero, toEuclideanLin_initStateProjMat]
    rw [hf, map_initStateRV_noiseMeasure P hS₀ hW,
      TauCeti.Probability.covMatrix_multivariateGaussian P.μ₀ hS₀] at hc
    exact hc.symm
  | succ k ih =>
    rw [randStateNoiseMat_succ, randStateCov_succ]
    let X := (P.A k + P.B k * π.K k) * randStateNoiseMat P π k.castSucc
    let Y := (P.B k * CFC.sqrt (π.Q k)) * auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k
    let Z := disturbanceProjMat (N := N) (ι := ι) (κ := κ) k
    let C := noiseCov (N := N) (κ := κ) P.S₀ P.W
    have hXY : X * C * Yᵀ = 0 := by
      calc X * C * Yᵀ
          = (P.A k + P.B k * π.K k) *
              (randStateNoiseMat P π k.castSucc * C *
                (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ) *
              (P.B k * CFC.sqrt (π.Q k))ᵀ := by
            dsimp only [X, Y, C]
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [randStateNoiseMat_orth_auxNoise P π k, Matrix.mul_zero, Matrix.zero_mul]
    have hXZ : X * C * Zᵀ = 0 := by
      calc X * C * Zᵀ
          = (P.A k + P.B k * π.K k) *
              (randStateNoiseMat P π k.castSucc * C * Zᵀ) := by
            dsimp only [X, Z, C]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [randStateNoiseMat_orth_disturbance P π k, Matrix.mul_zero]
    have hYZ : Y * C * Zᵀ = 0 := by
      have hZW : Z * C * (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = 0 := hWZ k
      have hWZ' : (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) * C * Zᵀ = 0 := by
        calc (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) * C * Zᵀ
            = (Z * Cᵀ * (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = 0 := by rw [hsymm, hZW, Matrix.transpose_zero]
      calc Y * C * Zᵀ
          = (P.B k * CFC.sqrt (π.Q k)) *
              ((auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) * C * Zᵀ) := by
            dsimp only [Y, Z, C]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hWZ', Matrix.mul_zero]
    have hYX : Y * C * Xᵀ = 0 := by
      have : (X * Cᵀ * Yᵀ)ᵀ = 0 := by rw [hsymm, hXY, Matrix.transpose_zero]
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this
    have hZX : Z * C * Xᵀ = 0 := by
      have : (X * Cᵀ * Zᵀ)ᵀ = 0 := by rw [hsymm, hXZ, Matrix.transpose_zero]
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this
    have hZY : Z * C * Yᵀ = 0 := by
      have : (Y * Cᵀ * Zᵀ)ᵀ = 0 := by rw [hsymm, hYZ, Matrix.transpose_zero]
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this
    have hexpand : (X + Y + Z) * C * (X + Y + Z)ᵀ = X * C * Xᵀ + Y * C * Yᵀ + Z * C * Zᵀ := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      rw [hXY, hXZ, hYX, hYZ, hZX, hZY]; abel
    change (X + Y + Z) * C * (X + Y + Z)ᵀ = _
    rw [hexpand]
    have hXX : X * C * Xᵀ =
        (P.A k + P.B k * π.K k) * randStateCov P π.K π.Q k.castSucc *
          (P.A k + P.B k * π.K k)ᵀ := by
      dsimp only [X, C]
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (randStateNoiseMat P π k.castSucc),
        ← Matrix.mul_assoc (randStateNoiseMat P π k.castSucc * noiseCov P.S₀ P.W), ih]
    have hYY : Y * C * Yᵀ = P.B k * π.Q k * (P.B k)ᵀ := by
      let Aproj := auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k
      have hA : Aproj * C * Aprojᵀ = (1 : Matrix κ κ ℝ) := hZ_cov k
      calc Y * C * Yᵀ
          = (P.B k * CFC.sqrt (π.Q k)) * (Aproj * C * Aprojᵀ) * (P.B k * CFC.sqrt (π.Q k))ᵀ := by
            dsimp only [Y, Aproj, C]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = P.B k * (CFC.sqrt (π.Q k) * (CFC.sqrt (π.Q k))ᵀ) * (P.B k)ᵀ := by
            rw [hA, Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = P.B k * π.Q k * (P.B k)ᵀ := by rw [(π.posSemidef_Q k).sqrt_mul_transpose_sqrt]
    rw [hXX, hYY, hW_cov k]

private lemma randControlNoiseMat_cov_eq (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    randControlNoiseMat P π k * noiseCov P.S₀ P.W * (randControlNoiseMat P π k)ᵀ =
      randControlCov P π.K π.Q k := by
  have hsymm : (noiseCov (N := N) (κ := κ) P.S₀ P.W)ᵀ = noiseCov P.S₀ P.W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_noiseCov hS₀ hW).isHermitian.eq
  have hZ_cov : (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov P.S₀ P.W *
      (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (1 : Matrix κ κ ℝ) := by
    have hc := covMatrix_affine_noiseMeasure P hS₀ hW
      (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) 0
    have hf : (fun ω ↦ (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0) =
        auxNoiseRV k := by funext ω; rw [add_zero, toEuclideanLin_auxNoiseProjMat]
    rw [hf, map_auxNoiseRV_noiseMeasure P hS₀ hW k,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one] at hc
    exact hc.symm
  let X := π.K k * randStateNoiseMat P π k.castSucc
  let Y := CFC.sqrt (π.Q k) * auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k
  let C := noiseCov (N := N) (κ := κ) P.S₀ P.W
  have hXY : X * C * Yᵀ = 0 := by
    calc X * C * Yᵀ
        = π.K k *
            (randStateNoiseMat P π k.castSucc * C *
              (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ) *
            (CFC.sqrt (π.Q k))ᵀ := by
          dsimp only [X, Y, C]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [randStateNoiseMat_orth_auxNoise P π k, Matrix.mul_zero, Matrix.zero_mul]
  have hYX : Y * C * Xᵀ = 0 := by
    have : (X * Cᵀ * Yᵀ)ᵀ = 0 := by rw [hsymm, hXY, Matrix.transpose_zero]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this
  have hstep : (X + Y) * C * (X + Y)ᵀ = X * C * Xᵀ + Y * C * Yᵀ := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    rw [hXY, hYX, add_zero, zero_add]
  change (X + Y) * C * (X + Y)ᵀ = randControlCov P π.K π.Q k
  rw [hstep, randControlCov_def]
  have hXX : X * C * Xᵀ = π.K k * randStateCov P π.K π.Q k.castSucc * (π.K k)ᵀ := by
    dsimp only [X, C]
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (randStateNoiseMat P π k.castSucc),
      ← Matrix.mul_assoc (randStateNoiseMat P π k.castSucc * noiseCov P.S₀ P.W),
      randStateNoiseMat_cov_eq P hS₀ hW π k.castSucc]
  have hYY : Y * C * Yᵀ = π.Q k := by
    let Aproj := auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k
    calc Y * C * Yᵀ
        = CFC.sqrt (π.Q k) * (Aproj * C * Aprojᵀ) * (CFC.sqrt (π.Q k))ᵀ := by
          dsimp only [Y, Aproj, C]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = π.Q k := by rw [hZ_cov, Matrix.mul_one, (π.posSemidef_Q k).sqrt_mul_transpose_sqrt]
  rw [hXX, hYY]

/-- Every state `x_k` under `π ∈ Π₂` is `MemLp 2`. -/
theorem memLp_stateSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin (N + 1)) :
    MemLp (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) 2 (noiseMeasure P) := by
  have hf : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (randStateNoiseMat P π k).toEuclideanLin ω +
        (stateMean P π.v k - (randStateNoiseMat P π k).toEuclideanLin (noiseMean P.μ₀)) :=
    funext fun ω ↦ stateSeq_randomized_affine P π ω k
  rw [hf]
  exact memLp_affine_noiseMeasure P _ _

/-- Every control `u_k` under `π ∈ Π₂` is `MemLp 2`. -/
theorem memLp_controlSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    MemLp (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) 2 (noiseMeasure P) := by
  have hf : (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (randControlNoiseMat P π k).toEuclideanLin ω +
        (π.v k - (randControlNoiseMat P π k).toEuclideanLin (noiseMean P.μ₀)) :=
    funext fun ω ↦ controlSeq_randomized_affine P π ω k
  rw [hf]
  exact memLp_affine_noiseMeasure P _ _

/-- Marginal Gaussian law of state `x_k` under `π ∈ Π₂`:
`x_k ~ N(μ_k, Σ_k)` (Eq. `\eqref{eq:state-mean-cov-under-random-policy}`). -/
theorem map_stateSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin (N + 1)) :
    (noiseMeasure P).map (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      multivariateGaussian (stateMean P π.v k) (randStateCov P π.K π.Q k) := by
  have hf : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (randStateNoiseMat P π k).toEuclideanLin ω +
        (stateMean P π.v k - (randStateNoiseMat P π k).toEuclideanLin (noiseMean P.μ₀)) :=
    funext fun ω ↦ stateSeq_randomized_affine P π ω k
  rw [hf, map_affine_noiseMeasure P hS₀ hW, add_sub_cancel,
    randStateNoiseMat_cov_eq P hS₀ hW π k]

/-- Marginal Gaussian law of control `u_k` under `π ∈ Π₂`:
`u_k ~ N(v_k, U_k)` (Eq. `\eqref{eq:control-mean-cov-under-random-policy}`). -/
theorem map_controlSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    (noiseMeasure P).map (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
      multivariateGaussian (π.v k) (randControlCov P π.K π.Q k) := by
  have hf : (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
      fun ω ↦ (randControlNoiseMat P π k).toEuclideanLin ω +
        (π.v k - (randControlNoiseMat P π k).toEuclideanLin (noiseMean P.μ₀)) :=
    funext fun ω ↦ controlSeq_randomized_affine P π ω k
  rw [hf, map_affine_noiseMeasure P hS₀ hW, add_sub_cancel,
    randControlNoiseMat_cov_eq P hS₀ hW π k]

/-- State mean under `π ∈ Π₂` satisfies Eq. `\eqref{eq:state-mean-random-policy}`. -/
theorem integral_stateSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin (N + 1)) :
    ∫ ω, stateSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) = stateMean P π.v k := by
  have hlaw : HasLaw (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k)
      (multivariateGaussian (stateMean P π.v k) (randStateCov P π.K π.Q k)) (noiseMeasure P) :=
    ⟨(measurable_stateSeq P _ k).aemeasurable, map_stateSeq_randomized P hS₀ hW π k⟩
  exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw

/-- State covariance under `π ∈ Π₂` satisfies Eq. `\eqref{eq:state-cov-under-random-policy}`. -/
theorem covMatrix_stateSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin (N + 1)) :
    TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      randStateCov P π.K π.Q k := by
  rw [map_stateSeq_randomized P hS₀ hW π k, TauCeti.Probability.covMatrix_multivariateGaussian]
  exact posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q k

/-- Control mean under `π ∈ Π₂` satisfies Eq. `\eqref{eq:control-mean-cov-under-random-policy}`
(part 1). -/
theorem integral_controlSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    ∫ ω, controlSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) = π.v k := by
  have hlaw : HasLaw (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k)
      (multivariateGaussian (π.v k) (randControlCov P π.K π.Q k)) (noiseMeasure P) :=
    ⟨(measurable_controlSeq P _ k).aemeasurable, map_controlSeq_randomized P hS₀ hW π k⟩
  exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw

/-- Control covariance under `π ∈ Π₂` satisfies Eq.
`\eqref{eq:control-mean-cov-under-random-policy}` (part 2). -/
theorem covMatrix_controlSeq_randomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
      randControlCov P π.K π.Q k := by
  rw [map_controlSeq_randomized P hS₀ hW π k, TauCeti.Probability.covMatrix_multivariateGaussian]
  exact posSemidef_randControlCov P hS₀ hW π.K π.posSemidef_Q k

end RandGaussianPropagation

/-! ### 3. General Causal Covariance Dynamics, Assumption 1, Lemma 1, and Theorem 1 -/

section EquivalenceAndOptimality

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Past noise projection `(x₀, w_{< k}, z_{≤ k})` on which `(x_k, u_k)` depends for any causal
policy `π ∈ Π₀`. -/
private def pastNoiseProj (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    EuclideanSpace ℝ (NoiseIdx N ι κ) :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl i => ω (Sum.inl i)
    | Sum.inr (Sum.inl (i, s)) => if s.1 < k.1 then ω (Sum.inr (Sum.inl (i, s))) else 0
    | Sum.inr (Sum.inr (j, s)) => if s.1 ≤ k.1 then ω (Sum.inr (Sum.inr (j, s))) else 0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma measurable_pastNoiseProj (k : Fin N) :
    Measurable (pastNoiseProj k : EuclideanSpace ℝ (NoiseIdx N ι κ) →
      EuclideanSpace ℝ (NoiseIdx N ι κ)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun idx ↦ ?_)
  cases idx with
  | inl i => exact (measurable_pi_apply (Sum.inl i)).comp (WithLp.measurable_ofLp 2 _)
  | inr rest =>
    cases rest with
    | inl p =>
      by_cases hp : p.2.1 < k.1
      · simp only [hp, ↓reduceIte]
        exact (measurable_pi_apply (Sum.inr (Sum.inl p))).comp (WithLp.measurable_ofLp 2 _)
      · simp only [hp, ↓reduceIte]; exact measurable_const
    | inr q =>
      by_cases hq : q.2.1 ≤ k.1
      · simp only [hq, ↓reduceIte]
        exact (measurable_pi_apply (Sum.inr (Sum.inr q))).comp (WithLp.measurable_ofLp 2 _)
      · simp only [hq, ↓reduceIte]; exact measurable_const

private lemma stateSeq_eq_on_pastNoiseProj (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    ∀ (m : ℕ) (hm : m ≤ k.1),
      stateSeq P π (pastNoiseProj k ω) ⟨m, Nat.lt_succ_of_le (Nat.le_trans hm (Nat.le_of_lt k.2))⟩ =
        stateSeq P π ω ⟨m, Nat.lt_succ_of_le (Nat.le_trans hm (Nat.le_of_lt k.2))⟩
  | 0, _ => by
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.le_trans (Nat.zero_le k.1) (Nat.le_of_lt k.2))⟩ :
        Fin (N + 1)) = 0 := Fin.ext rfl
    rw [h0, stateSeq_zero, stateSeq_zero]
    ext i; simp [initStateRV_apply, pastNoiseProj]
  | m + 1, hm => by
    have hm_lt_k : m < k.1 := hm
    have hm_lt_N : m < N := Nat.lt_trans hm_lt_k k.2
    let mIdx : Fin N := ⟨m, hm_lt_N⟩
    have ih : ∀ τ : Fin (m + 1),
        stateSeq P π (pastNoiseProj k ω)
          (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt hm_lt_N)) τ) =
        stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt hm_lt_N)) τ) := fun τ ↦
      stateSeq_eq_on_pastNoiseProj P π k ω τ.1
        (Nat.le_trans (Nat.le_of_lt_succ τ.2) (Nat.le_of_lt hm_lt_k))
    have hz : (fun τ : Fin (m + 1) ↦
          auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 hm_lt_N⟩ (pastNoiseProj k ω)) =
        fun τ : Fin (m + 1) ↦
          auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 hm_lt_N⟩ ω := by
      funext τ; ext j
      have hτk : τ.1 ≤ k.1 := Nat.le_trans (Nat.le_of_lt_succ τ.2) (Nat.le_of_lt hm_lt_k)
      simp only [auxNoiseRV_apply, pastNoiseProj, hτk, ↓reduceIte]
    have hw : disturbanceRV mIdx (pastNoiseProj k ω) = disturbanceRV mIdx ω := by
      ext i
      simp only [disturbanceRV_apply, pastNoiseProj, mIdx, hm_lt_k, ↓reduceIte]
    have hsucc : (⟨m + 1, Nat.lt_succ_of_le (Nat.le_trans hm (Nat.le_of_lt k.2))⟩ :
        Fin (N + 1)) = mIdx.succ := Fin.ext rfl
    rw [hsucc, stateSeq_succ, stateSeq_succ, controlSeq_eq, controlSeq_eq]
    have hcast : stateSeq P π (pastNoiseProj k ω) mIdx.castSucc =
        stateSeq P π ω mIdx.castSucc :=
      stateSeq_eq_on_pastNoiseProj P π k ω m (Nat.le_of_lt hm_lt_k)
    have hhist : (fun τ : Fin (mIdx.1 + 1) ↦
        stateSeq P π (pastNoiseProj k ω) (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt mIdx.2)) τ)) =
        fun τ : Fin (mIdx.1 + 1) ↦
          stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt mIdx.2)) τ) :=
      funext ih
    rw [hcast, hhist, hz, hw]

private lemma controlSeq_comp_pastNoiseProj (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    controlSeq P π (pastNoiseProj k ω) k = controlSeq P π ω k := by
  rw [controlSeq_eq, controlSeq_eq]
  have hhist : (fun τ : Fin (k.1 + 1) ↦
      stateSeq P π (pastNoiseProj k ω) (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ)) =
      fun τ : Fin (k.1 + 1) ↦
        stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ) :=
    funext fun τ ↦ stateSeq_eq_on_pastNoiseProj P π k ω τ.1 (Nat.le_of_lt_succ τ.2)
  have hz : (fun τ : Fin (k.1 + 1) ↦
      auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 k.2⟩ (pastNoiseProj k ω)) =
      fun τ : Fin (k.1 + 1) ↦ auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 k.2⟩ ω := by
    funext τ; ext j
    have hτk : τ.1 ≤ k.1 := Nat.le_of_lt_succ τ.2
    simp only [auxNoiseRV_apply, pastNoiseProj, hτk, ↓reduceIte]
  rw [hhist, hz]

private lemma indepFun_pastNoiseProj_disturbance (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    IndepFun (pastNoiseProj k) (disturbanceRV k) (noiseMeasure P) := by
  let PMat : Matrix (NoiseIdx N ι κ) (NoiseIdx N ι κ) ℝ :=
    Matrix.of fun idx₁ idx₂ ↦
      if idx₁ = idx₂ then
        match idx₁ with
        | Sum.inl _ => 1
        | Sum.inr (Sum.inl (_, s)) => if s.1 < k.1 then 1 else 0
        | Sum.inr (Sum.inr (_, s)) => if s.1 ≤ k.1 then 1 else 0
      else 0
  have hPMat : ∀ ω, PMat.toEuclideanLin ω = pastNoiseProj k ω := fun ω ↦ by
    ext idx
    simp only [PMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pastNoiseProj,
      WithLp.ofLp_toLp]
    cases idx with
    | inl i => simp
    | inr r =>
      cases r with
      | inl p => by_cases h : p.2.1 < k.1 <;> simp [h]
      | inr q => by_cases h : q.2.1 ≤ k.1 <;> simp [h]
  let J : Matrix (NoiseIdx N ι κ ⊕ ι) (NoiseIdx N ι κ) ℝ :=
    Matrix.fromRows PMat (disturbanceProjMat k)
  have hmap := map_affine_noiseMeasure P hS₀ hW J 0
  have hcov_orth : PMat * noiseCov P.S₀ P.W * (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ =
      (0 : Matrix (NoiseIdx N ι κ) ι ℝ) := by
    ext idx j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, disturbanceProjMat_apply, PMat,
      Matrix.of_apply, noiseCov_def, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.blockDiagonal_apply, Matrix.one_apply,
      mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hks : k = s
    · subst hks
      have hinner : ∑ x : ι, ∑ x_1 : Fin N,
          (if idx = Sum.inr (Sum.inl (x, x_1)) then
            match idx with
            | Sum.inl _ => 1
            | Sum.inr (Sum.inl (_, s')) => if s'.1 < k.1 then 1 else 0
            | Sum.inr (Sum.inr (_, s')) => if s'.1 ≤ k.1 then 1 else 0
          else 0) * (if x_1 = k then P.W x_1 x l else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x_1 _ ↦ ?_
        by_cases hx : x_1 = k
        · subst hx
          by_cases hidx : idx = Sum.inr (Sum.inl (x, x_1))
          · subst hidx; simp
          · simp [hidx]
        · simp [hx]
      rw [hinner, zero_mul]
    · simp [hks]
  have hJ_psd : (J * noiseCov P.S₀ P.W * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_noiseCov hS₀ hW).mul_mul_conjTranspose_same J
  have hsub_zero : (J * noiseCov P.S₀ P.W * Jᵀ).submatrix Sum.inl Sum.inr = 0 := by
    ext idx j
    have hentry := congrArg (fun M : Matrix _ _ ℝ ↦ M idx j) hcov_orth
    simpa only [J, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply] using hentry
  have hind_gauss := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (J.toEuclideanLin (noiseMean P.μ₀) + 0) hJ_psd).mpr hsub_zero
  have hmJ : AEMeasurable (fun ω ↦ J.toEuclideanLin ω + 0) (noiseMeasure P) :=
    (J.toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const).aemeasurable
  have hind_comp :
      IndepFun ((Prod.fst ∘ EuclideanSpace.sumEquivProd) ∘ fun ω ↦ J.toEuclideanLin ω + 0)
        ((Prod.snd ∘ EuclideanSpace.sumEquivProd) ∘ fun ω ↦ J.toEuclideanLin ω + 0)
        (noiseMeasure P) := by
    rw [← ProbabilityTheory.indepFun_map_iff_comp hmJ
      (continuous_fst.comp EuclideanSpace.sumEquivProd.continuous).measurable.aemeasurable
      (continuous_snd.comp EuclideanSpace.sumEquivProd.continuous).measurable.aemeasurable, hmap]
    exact hind_gauss
  have hf : ((Prod.fst ∘ EuclideanSpace.sumEquivProd) ∘
      fun ω ↦ J.toEuclideanLin ω + 0) = pastNoiseProj k := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, add_zero, ← hPMat ω]
    ext idx
    simp only [EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, J]
    rfl
  have hg : ((Prod.snd ∘ EuclideanSpace.sumEquivProd) ∘
      fun ω ↦ J.toEuclideanLin ω + 0) = disturbanceRV k := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, add_zero,
      ← toEuclideanLin_disturbanceProjMat (N := N) (ι := ι) (κ := κ) k ω]
    ext i
    simp only [EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, J]
    rfl
  rwa [hf, hg] at hind_comp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma memLp_coord {α : Type*} [Fintype α]
    {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))}
    {X : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ α}
    (hX : MemLp X 2 μ) (i : α) :
    MemLp (fun ω ↦ X ω i) 2 μ := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := α) i).comp_memLp' hX

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma crossCovMatrix_eq_zero_of_indepFun {α β : Type*} [Fintype α] [Fintype β]
    {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))}
    {X : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ α}
    {Y : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ β}
    (hind : IndepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ X Y = 0 := by
  ext i j
  rw [crossCovMatrix_apply, Matrix.zero_apply]
  have hind_ij : IndepFun (fun ω ↦ X ω i) (fun ω ↦ Y ω j) μ :=
    hind.comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
      ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _))
  exact hind_ij.covariance_eq_zero (memLp_coord hX i) (memLp_coord hY j)

private lemma crossCovMatrix_stateSeq_disturbance (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : CausalPolicy N ι κ) (k : Fin N)
    (hX : MemLp (fun ω ↦ stateSeq P π ω k.castSucc) 2 (noiseMeasure P)) :
    crossCovMatrix (noiseMeasure P) (fun ω ↦ stateSeq P π ω k.castSucc) (disturbanceRV k) = 0 := by
  have hind0 := indepFun_pastNoiseProj_disturbance P hS₀ hW k
  have hcomp : (fun ω ↦ stateSeq P π ω k.castSucc) =
      (fun ω ↦ stateSeq P π ω k.castSucc) ∘ pastNoiseProj k :=
    funext fun ω ↦ (stateSeq_eq_on_pastNoiseProj P π k ω k.1 le_rfl).symm
  have hind : IndepFun (fun ω ↦ stateSeq P π ω k.castSucc) (disturbanceRV k) (noiseMeasure P) := by
    rw [hcomp]; exact hind0.comp (measurable_stateSeq P π k.castSucc) measurable_id
  have hW_mem : MemLp (disturbanceRV k) 2 (noiseMeasure P) := by
    rw [show (disturbanceRV (N := N) (ι := ι) (κ := κ) k) =
        fun ω ↦ (disturbanceProjMat k).toEuclideanLin ω + 0 from
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_disturbanceProjMat]]
    exact memLp_affine_noiseMeasure P _ _
  exact crossCovMatrix_eq_zero_of_indepFun hind hX hW_mem

private lemma crossCovMatrix_controlSeq_disturbance (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : CausalPolicy N ι κ) (k : Fin N)
    (hU : MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    crossCovMatrix (noiseMeasure P) (fun ω ↦ controlSeq P π ω k) (disturbanceRV k) = 0 := by
  have hind0 := indepFun_pastNoiseProj_disturbance P hS₀ hW k
  have hcomp : (fun ω ↦ controlSeq P π ω k) =
      (fun ω ↦ controlSeq P π ω k) ∘ pastNoiseProj k :=
    funext fun ω ↦ (controlSeq_comp_pastNoiseProj P π k ω).symm
  have hind : IndepFun (fun ω ↦ controlSeq P π ω k) (disturbanceRV k) (noiseMeasure P) := by
    rw [hcomp]; exact hind0.comp (measurable_controlSeq P π k) measurable_id
  have hW_mem : MemLp (disturbanceRV k) 2 (noiseMeasure P) := by
    rw [show (disturbanceRV (N := N) (ι := ι) (κ := κ) k) =
        fun ω ↦ (disturbanceProjMat k).toEuclideanLin ω + 0 from
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_disturbanceProjMat]]
    exact memLp_affine_noiseMeasure P _ _
  exact crossCovMatrix_eq_zero_of_indepFun hind hU hW_mem

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma crossCovMatrix_eq_crossSecondMoment_centered {α β : Type*} [Fintype α] [Fintype β]
    {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))} [IsProbabilityMeasure μ]
    {X : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ α}
    {Y : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ β}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ X Y =
      crossSecondMomentMatrix μ (fun ω ↦ X ω - ∫ z, X z ∂μ) (fun ω ↦ Y ω - ∫ z, Y z ∂μ) := by
  ext i j
  have hmi : (∫ z, X z ∂μ) i = ∫ z, X z i ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := α) i).integral_comp_comm (hX.integrable one_le_two)).symm
  have hmj : (∫ z, Y z ∂μ) j = ∫ z, Y z j ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := β) j).integral_comp_comm (hY.integrable one_le_two)).symm
  rw [crossCovMatrix_apply, covariance, crossSecondMomentMatrix_apply]
  simp only [PiLp.sub_apply, hmi, hmj]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma crossCovMatrix_add_left {α β : Type*} [Fintype α] [Fintype β]
    {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))} [IsProbabilityMeasure μ]
    {X₁ X₂ : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ α}
    {Y : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ β}
    (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ (fun ω ↦ X₁ ω + X₂ ω) Y = crossCovMatrix μ X₁ Y + crossCovMatrix μ X₂ Y := by
  ext i j
  rw [crossCovMatrix_apply, Matrix.add_apply, crossCovMatrix_apply, crossCovMatrix_apply]
  exact covariance_add_left (memLp_coord hX₁ i) (memLp_coord hX₂ i) (memLp_coord hY j)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma crossCovMatrix_add_right {α β : Type*} [Fintype α] [Fintype β]
    {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))} [IsProbabilityMeasure μ]
    {X : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ α}
    {Y₁ Y₂ : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ β}
    (hX : MemLp X 2 μ) (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ) :
    crossCovMatrix μ X (fun ω ↦ Y₁ ω + Y₂ ω) = crossCovMatrix μ X Y₁ + crossCovMatrix μ X Y₂ := by
  ext i j
  rw [crossCovMatrix_apply, Matrix.add_apply, crossCovMatrix_apply, crossCovMatrix_apply]
  exact covariance_add_right (memLp_coord hX i) (memLp_coord hY₁ j) (memLp_coord hY₂ j)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma crossCovMatrix_linear_left {α β γ : Type*} [Finite α] [Fintype β] [DecidableEq β]
    [Fintype γ] {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))} [IsProbabilityMeasure μ]
    (M : Matrix α β ℝ)
    {X : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ β}
    {Y : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ γ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ (fun ω ↦ M.toEuclideanLin (X ω)) Y = M * crossCovMatrix μ X Y := by
  have := Fintype.ofFinite α
  ext i j
  rw [crossCovMatrix_apply, Matrix.mul_apply]
  have hlin : (fun ω ↦ M.toEuclideanLin (X ω) i) = fun ω ↦ ∑ l : β, M i l * X ω l := by
    funext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin, covariance_fun_sum_left (fun l ↦ (memLp_coord hX l).const_mul (M i l))
    (memLp_coord hY j)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [covariance_const_mul_left, crossCovMatrix_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma crossCovMatrix_linear_right {α β γ : Type*} [Fintype α] [Finite β] [Fintype γ]
    [DecidableEq γ] {μ : Measure (EuclideanSpace ℝ (NoiseIdx N ι κ))} [IsProbabilityMeasure μ]
    (M : Matrix β γ ℝ)
    {X : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ α}
    {Y : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ γ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ X (fun ω ↦ M.toEuclideanLin (Y ω)) = crossCovMatrix μ X Y * Mᵀ := by
  have := Fintype.ofFinite β
  calc crossCovMatrix μ X (fun ω ↦ M.toEuclideanLin (Y ω))
      = (crossCovMatrix μ (fun ω ↦ M.toEuclideanLin (Y ω)) X)ᵀ := by rw [crossCovMatrix_transpose]
    _ = (M * crossCovMatrix μ Y X)ᵀ := by rw [crossCovMatrix_linear_left M hY hX]
    _ = crossCovMatrix μ X Y * Mᵀ := by rw [Matrix.transpose_mul, crossCovMatrix_transpose]

/-- State mean recursion under any `L²` causal policy `π ∈ Π₀`:
`μ_{k+1} = A_k μ_k + B_k ū_k`. -/
theorem integral_stateSeq_succ_causal (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : CausalPolicy N ι κ) (k : Fin N)
    (hX : MemLp (fun ω ↦ stateSeq P π ω k.castSucc) 2 (noiseMeasure P))
    (hU : MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    ∫ ω, stateSeq P π ω k.succ ∂(noiseMeasure P) =
      (P.A k).toEuclideanLin (∫ ω, stateSeq P π ω k.castSucc ∂(noiseMeasure P)) +
        (P.B k).toEuclideanLin (∫ ω, controlSeq P π ω k ∂(noiseMeasure P)) := by
  have hAX : Integrable (fun ω ↦ (P.A k).toEuclideanLin (stateSeq P π ω k.castSucc))
      (noiseMeasure P) :=
    ((P.A k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hX).integrable one_le_two
  have hBU : Integrable (fun ω ↦ (P.B k).toEuclideanLin (controlSeq P π ω k))
      (noiseMeasure P) :=
    ((P.B k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hU).integrable one_le_two
  have hW_int : Integrable (disturbanceRV k) (noiseMeasure P) := by
    have hmem : MemLp (disturbanceRV k) 2 (noiseMeasure P) := by
      rw [show (disturbanceRV (N := N) (ι := ι) (κ := κ) k) =
          fun ω ↦ (disturbanceProjMat k).toEuclideanLin ω + 0 from
        funext fun ω ↦ by rw [add_zero, toEuclideanLin_disturbanceProjMat]]
      exact memLp_affine_noiseMeasure P _ _
    exact hmem.integrable one_le_two
  have hstep : (fun ω ↦ stateSeq P π ω k.succ) =
      fun ω ↦ ((P.A k).toEuclideanLin (stateSeq P π ω k.castSucc) +
        (P.B k).toEuclideanLin (controlSeq P π ω k)) + disturbanceRV k ω :=
    funext fun ω ↦ stateSeq_succ P π ω k
  have hadd1 : ∫ ω, ((P.A k).toEuclideanLin (stateSeq P π ω k.castSucc) +
      (P.B k).toEuclideanLin (controlSeq P π ω k)) + disturbanceRV k ω ∂(noiseMeasure P) =
      (∫ ω, (P.A k).toEuclideanLin (stateSeq P π ω k.castSucc) +
        (P.B k).toEuclideanLin (controlSeq P π ω k) ∂(noiseMeasure P)) +
      ∫ ω, disturbanceRV k ω ∂(noiseMeasure P) :=
    integral_add (hAX.add hBU) hW_int
  have hadd2 : ∫ ω, (P.A k).toEuclideanLin (stateSeq P π ω k.castSucc) +
      (P.B k).toEuclideanLin (controlSeq P π ω k) ∂(noiseMeasure P) =
      (∫ ω, (P.A k).toEuclideanLin (stateSeq P π ω k.castSucc) ∂(noiseMeasure P)) +
      ∫ ω, (P.B k).toEuclideanLin (controlSeq P π ω k) ∂(noiseMeasure P) :=
    integral_add hAX hBU
  rw [hstep, hadd1, hadd2, integral_disturbanceRV P hS₀ hW k, add_zero]
  exact congrArg₂ (· + ·)
    ((P.A k).toEuclideanLin.toContinuousLinearMap.integral_comp_comm (hX.integrable one_le_two))
    ((P.B k).toEuclideanLin.toContinuousLinearMap.integral_comp_comm (hU.integrable one_le_two))

/-- General causal state covariance recursion Eq. `\eqref{eq:state-cov-under-history}`:
`Σ_{k+1} = A_k Σ_k A_kᵀ + A_k L_kᵀ B_kᵀ + B_k L_k A_kᵀ + B_k U_k B_kᵀ + W_k`, where
`L_k = crossCovMatrix (noiseMeasure P) u_k x_k`. -/
theorem covMatrix_stateSeq_succ_causal (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : CausalPolicy N ι κ) (k : Fin N)
    (hX : MemLp (fun ω ↦ stateSeq P π ω k.castSucc) 2 (noiseMeasure P))
    (hU : MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.succ) =
      P.A k * TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc) *
          (P.A k)ᵀ +
        P.A k * (crossCovMatrix (noiseMeasure P)
          (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc))ᵀ * (P.B k)ᵀ +
        P.B k * crossCovMatrix (noiseMeasure P)
          (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc) * (P.A k)ᵀ +
        P.B k * TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k) * (P.B k)ᵀ +
        P.W k := by
  let μ := noiseMeasure P
  let X := fun ω ↦ stateSeq P π ω k.castSucc
  let U := fun ω ↦ controlSeq P π ω k
  let W := disturbanceRV (N := N) (ι := ι) (κ := κ) k
  let AX := fun ω ↦ (P.A k).toEuclideanLin (X ω)
  let BU := fun ω ↦ (P.B k).toEuclideanLin (U ω)
  let AB := fun ω ↦ AX ω + BU ω
  have hAX : MemLp AX 2 μ := (P.A k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hBU : MemLp BU 2 μ := (P.B k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hU
  have hAB : MemLp AB 2 μ := hAX.add hBU
  have hW_mem : MemLp W 2 μ := by
    rw [show W = fun ω ↦ (disturbanceProjMat k).toEuclideanLin ω + 0 from
      funext fun ω ↦ by rw [add_zero, toEuclideanLin_disturbanceProjMat]]
    exact memLp_affine_noiseMeasure P _ _
  have hXW : crossCovMatrix μ X W = 0 := crossCovMatrix_stateSeq_disturbance P hS₀ hW π k hX
  have hUW : crossCovMatrix μ U W = 0 := crossCovMatrix_controlSeq_disturbance P hS₀ hW π k hU
  have hWX : crossCovMatrix μ W X = 0 := by
    rw [← crossCovMatrix_transpose, hXW, Matrix.transpose_zero]
  have hWU : crossCovMatrix μ W U = 0 := by
    rw [← crossCovMatrix_transpose, hUW, Matrix.transpose_zero]
  have hXX : crossCovMatrix μ X X = TauCeti.covMatrix (μ.map X) :=
    crossCovMatrix_self_eq_covMatrix_map (measurable_stateSeq P π k.castSucc).aemeasurable
  have hUU : crossCovMatrix μ U U = TauCeti.covMatrix (μ.map U) :=
    crossCovMatrix_self_eq_covMatrix_map (measurable_controlSeq P π k).aemeasurable
  have hWW : crossCovMatrix μ W W = P.W k := by
    rw [crossCovMatrix_self_eq_covMatrix_map (measurable_disturbanceRV k).aemeasurable,
      map_disturbanceRV_noiseMeasure P hS₀ hW k,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 (hW k)]
  have hstep : (fun ω ↦ stateSeq P π ω k.succ) = fun ω ↦ AB ω + W ω :=
    funext fun ω ↦ stateSeq_succ P π ω k
  have hABW_mem : MemLp (fun ω ↦ AB ω + W ω) 2 μ := hAB.add hW_mem
  have hAXBU_mem : MemLp (fun ω ↦ AX ω + BU ω) 2 μ := hAX.add hBU
  rw [← crossCovMatrix_self_eq_covMatrix_map (measurable_stateSeq P π k.succ).aemeasurable, hstep]
  change crossCovMatrix μ (fun ω ↦ AB ω + W ω) (fun ω ↦ AB ω + W ω) = _
  rw [crossCovMatrix_add_left hAB hW_mem hABW_mem,
    crossCovMatrix_add_right hAB hAB hW_mem, crossCovMatrix_add_right hW_mem hAB hW_mem]
  have hABAB : crossCovMatrix μ AB AB =
      crossCovMatrix μ AX AX + crossCovMatrix μ AX BU +
      (crossCovMatrix μ BU AX + crossCovMatrix μ BU BU) := by
    change crossCovMatrix μ (fun ω ↦ AX ω + BU ω) (fun ω ↦ AX ω + BU ω) = _
    rw [crossCovMatrix_add_left hAX hBU hAXBU_mem,
      crossCovMatrix_add_right hAX hAX hBU, crossCovMatrix_add_right hBU hAX hBU]
  have hABW : crossCovMatrix μ AB W = crossCovMatrix μ AX W + crossCovMatrix μ BU W :=
    crossCovMatrix_add_left hAX hBU hW_mem
  have hWAB : crossCovMatrix μ W AB = crossCovMatrix μ W AX + crossCovMatrix μ W BU :=
    crossCovMatrix_add_right hW_mem hAX hBU
  rw [hABAB, hABW, hWAB]
  rw [crossCovMatrix_linear_left (P.A k) hX hAX, crossCovMatrix_linear_right (P.A k) hX hX, hXX,
    crossCovMatrix_linear_left (P.A k) hX hBU, crossCovMatrix_linear_right (P.B k) hX hU,
    ← crossCovMatrix_transpose μ U X,
    crossCovMatrix_linear_left (P.B k) hU hAX, crossCovMatrix_linear_right (P.A k) hU hX,
    crossCovMatrix_linear_left (P.B k) hU hBU, crossCovMatrix_linear_right (P.B k) hU hU, hUU,
    crossCovMatrix_linear_left (P.A k) hX hW_mem, hXW, Matrix.mul_zero,
    crossCovMatrix_linear_left (P.B k) hU hW_mem, hUW, Matrix.mul_zero,
    crossCovMatrix_linear_right (P.A k) hW_mem hX, hWX, Matrix.zero_mul,
    crossCovMatrix_linear_right (P.B k) hW_mem hU, hWU, Matrix.zero_mul, hWW]
  simp only [add_zero, zero_add, Matrix.mul_assoc]
  abel

/-- Assumption 1: every state-history policy `π ∈ Π₁`
induces a positive-definite state covariance `Σ_k ≻ 0` at every time step `k ∈ {0, ..., N}`. -/
def NonSingularStateCov (P : CovarianceSteeringProblem N ι κ) : Prop :=
  ∀ (π : StateHistoryPolicy N ι κ) (k : Fin (N + 1)),
    (TauCeti.covMatrix
      ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k)).PosDef

lemma nonSingularStateCov_iff (P : CovarianceSteeringProblem N ι κ) :
    NonSingularStateCov P ↔
      ∀ (π : StateHistoryPolicy N ι κ) (k : Fin (N + 1)),
        (TauCeti.covMatrix
          ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k)).PosDef := by
  rfl

private lemma posSemidef_fromBlocks_control_state (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (k : Fin N)
    (hX : MemLp (fun ω ↦ stateSeq P π ω k.castSucc) 2 (noiseMeasure P))
    (hU : MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    (Matrix.fromBlocks
      (TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k))
      (crossCovMatrix (noiseMeasure P)
        (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc))
      (crossCovMatrix (noiseMeasure P)
        (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc))ᵀ
      (TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc))).PosSemidef := by
  let μ := noiseMeasure P
  let X := fun ω ↦ stateSeq P π ω k.castSucc
  let U := fun ω ↦ controlSeq P π ω k
  let Xc := fun ω ↦ X ω - ∫ z, X z ∂μ
  let Uc := fun ω ↦ U ω - ∫ z, U z ∂μ
  have hXc : MemLp Xc 2 μ := hX.sub (memLp_const _)
  have hUc : MemLp Uc 2 μ := hU.sub (memLp_const _)
  have hpsd := ProbabilityTheory.posSemidef_fromBlocks_secondMoment hUc hXc
  have hUU : secondMomentMatrix μ Uc = TauCeti.covMatrix (μ.map U) := by
    rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      ← crossCovMatrix_eq_crossSecondMoment_centered hU hU,
      crossCovMatrix_self_eq_covMatrix_map (measurable_controlSeq P π k).aemeasurable]
  have hXX : secondMomentMatrix μ Xc = TauCeti.covMatrix (μ.map X) := by
    rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      ← crossCovMatrix_eq_crossSecondMoment_centered hX hX,
      crossCovMatrix_self_eq_covMatrix_map (measurable_stateSeq P π k.castSucc).aemeasurable]
  have hUX : crossSecondMomentMatrix μ Uc Xc = crossCovMatrix μ U X :=
    (crossCovMatrix_eq_crossSecondMoment_centered hU hX).symm
  have hXU : crossSecondMomentMatrix μ Xc Uc = (crossCovMatrix μ U X)ᵀ := by
    rw [← crossSecondMomentMatrix_transpose, hUX]
  simpa only [hUU, hXX, hUX, hXU] using hpsd

/-- Unconditional matched randomized state-feedback policy `π̃ ∈ Π₂` constructed from any `L²`
causal policy `π ∈ Π₀` using `Matrix.covariancePseudoInverse` (reducing to Eq.
`\eqref{eq:KandQdef-lemma-proof}` whenever `Σ_k ≻ 0`). -/
def matchedRandomizedPolicyCausal (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ)
    (hX : ∀ k : Fin (N + 1), MemLp (fun ω ↦ stateSeq P π ω k) 2 (noiseMeasure P))
    (hU : ∀ k : Fin N, MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    RandomizedPolicy N ι κ where
  v k := ∫ ω, controlSeq P π ω k ∂(noiseMeasure P)
  K k :=
    crossCovMatrix (noiseMeasure P)
        (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc) *
      (TauCeti.covMatrix
        ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc)).covariancePseudoInverse
  Q k :=
    TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k) -
      crossCovMatrix (noiseMeasure P)
          (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc) *
        (TauCeti.covMatrix
          ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc)).covariancePseudoInverse *
        (crossCovMatrix (noiseMeasure P)
          (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc))ᵀ
  posSemidef_Q k := by
    have hblk := posSemidef_fromBlocks_control_state P π k (hX k.castSucc) (hU k)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hblk.schur_complement₂₂_covariancePseudoInverse

/-- Generalized Remark after Lemma 1 (`main.tex` lines 355–360) without requiring non-singularity:
every `L²` causal policy `π ∈ Π₀` is matched in all state and control means and covariances by
`matchedRandomizedPolicyCausal`. -/
theorem equivalence_policies_causal_pseudoInv (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : CausalPolicy N ι κ)
    (hX : ∀ k : Fin (N + 1), MemLp (fun ω ↦ stateSeq P π ω k) 2 (noiseMeasure P))
    (hU : ∀ k : Fin N, MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    let π₂ := matchedRandomizedPolicyCausal P π hX hU
    (∀ k : Fin (N + 1),
      ∫ ω, stateSeq P π ω k ∂(noiseMeasure P) =
        ∫ ω, stateSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
    (∀ k : Fin N,
      ∫ ω, controlSeq P π ω k ∂(noiseMeasure P) =
        ∫ ω, controlSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
    (∀ k : Fin (N + 1),
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k) =
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω k)) ∧
    (∀ k : Fin N,
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k) =
        TauCeti.covMatrix
          ((noiseMeasure P).map fun ω ↦ controlSeq P (π₂.toCausalPolicy P) ω k)) := by
  intro π₂
  have hmean_u : ∀ k : Fin N,
      ∫ ω, controlSeq P π ω k ∂(noiseMeasure P) =
        ∫ ω, controlSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P) := fun k ↦ by
    rw [integral_controlSeq_randomized P hS₀ hW π₂ k]; rfl
  have hmean_x : ∀ k : Fin (N + 1),
      ∫ ω, stateSeq P π ω k ∂(noiseMeasure P) =
        ∫ ω, stateSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P) := fun k ↦ by
    rw [integral_stateSeq_randomized P hS₀ hW π₂ k]
    induction k using Fin.induction with
    | zero =>
      rw [stateMean_zero]
      have h0 : (fun ω ↦ stateSeq P π ω 0) = initStateRV := funext fun ω ↦ stateSeq_zero P π ω
      rw [h0, integral_initStateRV P hS₀ hW]
    | succ k ih =>
      rw [integral_stateSeq_succ_causal P hS₀ hW π k (hX k.castSucc) (hU k), stateMean_succ, ih]
      rfl
  have hcov_x : ∀ k : Fin (N + 1),
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k) =
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω k) := by
    intro k
    rw [covMatrix_stateSeq_randomized P hS₀ hW π₂ k]
    induction k using Fin.induction with
    | zero =>
      rw [randStateCov_zero]
      have h0 : (fun ω ↦ stateSeq P π ω 0) = initStateRV := funext fun ω ↦ stateSeq_zero P π ω
      rw [h0, map_initStateRV_noiseMeasure P hS₀ hW,
        TauCeti.Probability.covMatrix_multivariateGaussian P.μ₀ hS₀]
    | succ k ih =>
      let S := TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc)
      let U := TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k)
      let L := crossCovMatrix (noiseMeasure P)
        (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc)
      have hblk := posSemidef_fromBlocks_control_state P π k (hX k.castSucc) (hU k)
      have hrange : L * S.covariancePseudoInverse * S = L :=
        hblk.toBlocks₁₂_mul_covariancePseudoInverse_mul
      have hS_psd : S.PosSemidef := hblk.toBlocks₂₂
      have hS_symm : Sᵀ = S := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
      have hpinv_symm : S.covariancePseudoInverseᵀ = S.covariancePseudoInverse := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_covariancePseudoInverse S).isHermitian.eq
      have hK_eq : π₂.K k = L * S.covariancePseudoInverse := rfl
      have hQ_eq : π₂.Q k = U - L * S.covariancePseudoInverse * Lᵀ := rfl
      have hKS : π₂.K k * S = L := by rw [hK_eq]; exact hrange
      have hSKt : S * (π₂.K k)ᵀ = Lᵀ := by
        calc S * (π₂.K k)ᵀ = (π₂.K k * Sᵀ)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = Lᵀ := by rw [hS_symm, hKS]
      have hKSKt : π₂.K k * S * (π₂.K k)ᵀ = L * S.covariancePseudoInverse * Lᵀ := by
        calc π₂.K k * S * (π₂.K k)ᵀ = L * (L * S.covariancePseudoInverse)ᵀ := by rw [hKS, hK_eq]
          _ = L * S.covariancePseudoInverse * Lᵀ := by
              rw [Matrix.transpose_mul, hpinv_symm, Matrix.mul_assoc]
      rw [covMatrix_stateSeq_succ_causal P hS₀ hW π k (hX k.castSucc) (hU k),
        randStateCov_succ, ← ih]
      change P.A k * S * (P.A k)ᵀ + P.A k * Lᵀ * (P.B k)ᵀ + P.B k * L * (P.A k)ᵀ +
          P.B k * U * (P.B k)ᵀ + P.W k =
        (P.A k + P.B k * π₂.K k) * S * (P.A k + P.B k * π₂.K k)ᵀ +
          P.B k * π₂.Q k * (P.B k)ᵀ + P.W k
      have hexp : (P.A k + P.B k * π₂.K k) * S * (P.A k + P.B k * π₂.K k)ᵀ =
          P.A k * S * (P.A k)ᵀ + P.A k * (S * (π₂.K k)ᵀ) * (P.B k)ᵀ +
          P.B k * (π₂.K k * S) * (P.A k)ᵀ + P.B k * (π₂.K k * S * (π₂.K k)ᵀ) * (P.B k)ᵀ := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_assoc]
        abel
      rw [hexp, hKSKt, hKS, hSKt, hQ_eq, Matrix.mul_sub, Matrix.sub_mul]
      abel
  have hcov_u : ∀ k : Fin N,
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k) =
        TauCeti.covMatrix
          ((noiseMeasure P).map fun ω ↦ controlSeq P (π₂.toCausalPolicy P) ω k) := by
    intro k
    rw [covMatrix_controlSeq_randomized P hS₀ hW π₂ k, randControlCov_def]
    have hSk := hcov_x k.castSucc
    rw [covMatrix_stateSeq_randomized P hS₀ hW π₂ k.castSucc] at hSk
    rw [← hSk]
    let S := TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc)
    let U := TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k)
    let L := crossCovMatrix (noiseMeasure P)
      (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc)
    have hblk := posSemidef_fromBlocks_control_state P π k (hX k.castSucc) (hU k)
    have hrange : L * S.covariancePseudoInverse * S = L :=
      hblk.toBlocks₁₂_mul_covariancePseudoInverse_mul
    have hpinv_symm : S.covariancePseudoInverseᵀ = S.covariancePseudoInverse := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_covariancePseudoInverse S).isHermitian.eq
    change U = L * S.covariancePseudoInverse * S * (L * S.covariancePseudoInverse)ᵀ +
      (U - L * S.covariancePseudoInverse * Lᵀ)
    rw [hrange, Matrix.transpose_mul, hpinv_symm, ← Matrix.mul_assoc]
    abel
  exact ⟨hmean_x, hmean_u, hcov_x, hcov_u⟩

/-- Unconditional version of Lemma 1 for any state-history policy `π ∈ Π₁`, using
`Matrix.covariancePseudoInverse` so it holds without Assumption 1. -/
theorem equivalence_policies_pseudoInv (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : StateHistoryPolicy N ι κ) :
    ∃ π₂ : RandomizedPolicy N ι κ,
      (∀ k : Fin (N + 1),
        ∫ ω, stateSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) =
          ∫ ω, stateSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
      (∀ k : Fin N,
        ∫ ω, controlSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) =
          ∫ ω, controlSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
      (∀ k : Fin (N + 1),
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
          TauCeti.covMatrix
            ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω k)) ∧
      (∀ k : Fin N,
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
          TauCeti.covMatrix
            ((noiseMeasure P).map fun ω ↦ controlSeq P (π₂.toCausalPolicy P) ω k)) :=
  ⟨matchedRandomizedPolicyCausal P (π.toCausalPolicy P)
      (memLp_stateSeq_stateHistory P π) (memLp_controlSeq_stateHistory P π),
    equivalence_policies_causal_pseudoInv P hS₀ hW (π.toCausalPolicy P)
      (memLp_stateSeq_stateHistory P π) (memLp_controlSeq_stateHistory P π)⟩

/-- Lemma 1: under Assumption 1 (`NonSingularStateCov P`),
for every `π ∈ Π₁` there exists `π₂ ∈ Π₂` with explicit parameters
`v_k^{(2)} = v_k^{(1)}`, `K_k^{(2)} = L_k (Σ_k^{(1)})⁻¹`,
`Q_k^{(2)} = U_k^{(1)} - L_k (Σ_k^{(1)})⁻¹ L_kᵀ` (Eq. `\eqref{eq:KandQdef-lemma-proof}`) matching
all state and control first and second moments (Eq. `\eqref{eq:equivalence-relations}`). -/
theorem equivalence_policies (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hAssump : NonSingularStateCov P) (π : StateHistoryPolicy N ι κ) :
    ∃ π₂ : RandomizedPolicy N ι κ,
      (∀ k : Fin N,
        π₂.v k = π.v k ∧
        π₂.K k =
          crossCovMatrix (noiseMeasure P)
              (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k)
              (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k.castSucc) *
            (TauCeti.covMatrix
              ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k.castSucc))⁻¹ ∧
        π₂.Q k =
          TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) -
            crossCovMatrix (noiseMeasure P)
                (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k)
                (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k.castSucc) *
              (TauCeti.covMatrix
                ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k.castSucc))⁻¹ *
              (crossCovMatrix (noiseMeasure P)
                (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k)
                (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k.castSucc))ᵀ) ∧
      (∀ k : Fin (N + 1),
        ∫ ω, stateSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) =
          ∫ ω, stateSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
      (∀ k : Fin N,
        ∫ ω, controlSeq P (π.toCausalPolicy P) ω k ∂(noiseMeasure P) =
          ∫ ω, controlSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
      (∀ k : Fin (N + 1),
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
          TauCeti.covMatrix
            ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω k)) ∧
      (∀ k : Fin N,
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P (π.toCausalPolicy P) ω k) =
          TauCeti.covMatrix
            ((noiseMeasure P).map fun ω ↦ controlSeq P (π₂.toCausalPolicy P) ω k)) := by
  let π₂ := matchedRandomizedPolicyCausal P (π.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π) (memLp_controlSeq_stateHistory P π)
  have hmom := equivalence_policies_causal_pseudoInv P hS₀ hW (π.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π) (memLp_controlSeq_stateHistory P π)
  refine ⟨π₂, fun k ↦ ?_, hmom.1, hmom.2.1, hmom.2.2.1, hmom.2.2.2⟩
  have hpinv := Matrix.covariancePseudoInverse_of_posDef (hAssump π k.castSucc)
  refine ⟨integral_controlSeq_stateHistory P hS₀ hW π k, ?_, ?_⟩
  · dsimp only [π₂, matchedRandomizedPolicyCausal]; rw [hpinv]
  · dsimp only [π₂, matchedRandomizedPolicyCausal]; rw [hpinv]

/-- Remark after Lemma 1 (`main.tex` lines 355–360): for any linear or nonlinear `L²` causal
policy `π ∈ Π₀` inducing non-singular state covariances `Σ_k ≻ 0`, there exists `π₂ ∈ Π₂` matching
all first and second state and control moments. -/
theorem equivalence_policies_causal_posDef (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π : CausalPolicy N ι κ)
    (hX : ∀ k : Fin (N + 1), MemLp (fun ω ↦ stateSeq P π ω k) 2 (noiseMeasure P))
    (hU : ∀ k : Fin N, MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P))
    (hpd : ∀ k : Fin (N + 1),
      (TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k)).PosDef) :
    ∃ π₂ : RandomizedPolicy N ι κ,
      (∀ k : Fin N,
        π₂.K k =
          crossCovMatrix (noiseMeasure P)
              (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc) *
            (TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc))⁻¹ ∧
        π₂.Q k =
          TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k) -
            crossCovMatrix (noiseMeasure P)
                (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc) *
              (TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k.castSucc))⁻¹ *
              (crossCovMatrix (noiseMeasure P)
                (fun ω ↦ controlSeq P π ω k) (fun ω ↦ stateSeq P π ω k.castSucc))ᵀ) ∧
      (∀ k : Fin (N + 1),
        ∫ ω, stateSeq P π ω k ∂(noiseMeasure P) =
          ∫ ω, stateSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
      (∀ k : Fin N,
        ∫ ω, controlSeq P π ω k ∂(noiseMeasure P) =
          ∫ ω, controlSeq P (π₂.toCausalPolicy P) ω k ∂(noiseMeasure P)) ∧
      (∀ k : Fin (N + 1),
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P π ω k) =
          TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω k)) ∧
      (∀ k : Fin N,
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k) =
          TauCeti.covMatrix
            ((noiseMeasure P).map fun ω ↦ controlSeq P (π₂.toCausalPolicy P) ω k)) := by
  let π₂ := matchedRandomizedPolicyCausal P π hX hU
  have hmom := equivalence_policies_causal_pseudoInv P hS₀ hW π hX hU
  refine ⟨π₂, fun k ↦ ?_, hmom.1, hmom.2.1, hmom.2.2.1, hmom.2.2.2⟩
  have hpinv := Matrix.covariancePseudoInverse_of_posDef (hpd k.castSucc)
  constructor
  · dsimp only [π₂, matchedRandomizedPolicyCausal]; rw [hpinv]
  · dsimp only [π₂, matchedRandomizedPolicyCausal]; rw [hpinv]

/-- Exact objective matching: for every `π₁ ∈ Π₁`, the matched policy `π₂ ∈ Π₂` achieves the exact
same real-valued objective `realObjective P (π₂.toCausalPolicy P) =
realObjective P (π₁.toCausalPolicy P)` unconditionally (without Assumption 1). -/
theorem realObjective_matched_eq (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π₁ : StateHistoryPolicy N ι κ) :
    let π₂ := matchedRandomizedPolicyCausal P (π₁.toCausalPolicy P)
      (memLp_stateSeq_stateHistory P π₁) (memLp_controlSeq_stateHistory P π₁)
    realObjective P (π₂.toCausalPolicy P) = realObjective P (π₁.toCausalPolicy P) := by
  intro π₂
  have hmom := equivalence_policies_causal_pseudoInv P hS₀ hW (π₁.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π₁) (memLp_controlSeq_stateHistory P π₁)
  have hrun : realRunningCost P (π₂.toCausalPolicy P) =
      realRunningCost P (π₁.toCausalPolicy P) := by
    rw [realRunningCost_eq_sum_moment P (π₂.toCausalPolicy P) (memLp_controlSeq_randomized P π₂),
      realRunningCost_eq_sum_moment P (π₁.toCausalPolicy P) (memLp_controlSeq_stateHistory P π₁)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmom.2.1 k, hmom.2.2.2 k]
  have hlaw_eq :
      (noiseMeasure P).map (fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω (Fin.last N)) =
      (noiseMeasure P).map (fun ω ↦ stateSeq P (π₁.toCausalPolicy P) ω (Fin.last N)) := by
    rw [map_stateSeq_randomized P hS₀ hW π₂ (Fin.last N),
      map_stateSeq_stateHistory P hS₀ hW π₁ (Fin.last N)]
    have hμ : stateMean P π₂.v (Fin.last N) = stateMean P π₁.v (Fin.last N) := by
      rw [← integral_stateSeq_randomized P hS₀ hW π₂ (Fin.last N),
        ← integral_stateSeq_stateHistory P hS₀ hW π₁ (Fin.last N), hmom.1 (Fin.last N)]
    have hS : randStateCov P π₂.K π₂.Q (Fin.last N) =
        TauCeti.covMatrix
          ((noiseMeasure P).map fun ω ↦ stateSeq P (π₁.toCausalPolicy P) ω (Fin.last N)) := by
      rw [← covMatrix_stateSeq_randomized P hS₀ hW π₂ (Fin.last N), hmom.2.2.1 (Fin.last N)]
    rw [hμ, hS]
  rw [realObjective_def, realObjective_def, hrun, realTerminalCost_def, realTerminalCost_def,
    hlaw_eq]

/-- Theorem 1 (`main.tex` lines 362–385), minimizer form: if `π₁⋆ ∈ Π₁` and `π₂⋆ ∈ Π₂` minimize
Problem 1 over `Π₁` and `Π₂` respectively, then `J(π₂⋆) ≤ J(π₁⋆)` unconditionally (without
Assumption 1). -/
theorem optimal_randomized_le_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (π₁Star : StateHistoryPolicy N ι κ) (π₂Star : RandomizedPolicy N ι κ)
    (hmin₂ : ∀ π₂ : RandomizedPolicy N ι κ,
      realObjective P (π₂Star.toCausalPolicy P) ≤ realObjective P (π₂.toCausalPolicy P)) :
    realObjective P (π₂Star.toCausalPolicy P) ≤ realObjective P (π₁Star.toCausalPolicy P) := by
  let π₂' := matchedRandomizedPolicyCausal P (π₁Star.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π₁Star) (memLp_controlSeq_stateHistory P π₁Star)
  calc realObjective P (π₂Star.toCausalPolicy P)
      ≤ realObjective P (π₂'.toCausalPolicy P) := hmin₂ π₂'
    _ = realObjective P (π₁Star.toCausalPolicy P) := realObjective_matched_eq P hS₀ hW π₁Star

/-- Theorem 1 (`main.tex` lines 362–385), infimum form (requiring no existence of minimizers):
`inf_{π ∈ Π₂} J(π) ≤ inf_{π ∈ Π₁} J(π)` when `R_k ⪰ 0` and `λ ≥ 0`. -/
theorem sInf_randomized_le_sInf_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hR : ∀ k, (P.R k).PosSemidef) (hlam : 0 ≤ P.lam) :
    sInf (Set.range fun π : RandomizedPolicy N ι κ ↦ realObjective P (π.toCausalPolicy P)) ≤
      sInf (Set.range fun π : StateHistoryPolicy N ι κ ↦ realObjective P (π.toCausalPolicy P)) := by
  have hnonneg : ∀ π : RandomizedPolicy N ι κ, 0 ≤ realObjective P (π.toCausalPolicy P) := by
    intro π
    rw [realObjective_def]
    have hrun : 0 ≤ realRunningCost P (π.toCausalPolicy P) := by
      rw [realRunningCost_def]
      refine Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ ?_
      change 0 ≤ ⟪controlSeq P (π.toCausalPolicy P) ω k,
        (P.R k).toEuclideanLin (controlSeq P (π.toCausalPolicy P) ω k)⟫_ℝ
      have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr (hR k)
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_left _
    have hterm : 0 ≤ realTerminalCost P (π.toCausalPolicy P) := by
      rw [realTerminalCost_def]; exact mul_nonneg hlam (sq_nonneg _)
    linarith
  have hbdd : BddBelow (Set.range fun π : RandomizedPolicy N ι κ ↦
      realObjective P (π.toCausalPolicy P)) :=
    ⟨0, by rintro _ ⟨π, rfl⟩; exact hnonneg π⟩
  have hne : (Set.range fun π : StateHistoryPolicy N ι κ ↦
      realObjective P (π.toCausalPolicy P)).Nonempty :=
    ⟨realObjective P ((⟨fun _ ↦ 0, fun _ _ ↦ 0⟩ : StateHistoryPolicy N ι κ).toCausalPolicy P),
      ⟨⟨fun _ ↦ 0, fun _ _ ↦ 0⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨π₁, rfl⟩
  dsimp only
  let π₂' := matchedRandomizedPolicyCausal P (π₁.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π₁) (memLp_controlSeq_stateHistory P π₁)
  rw [← realObjective_matched_eq P hS₀ hW π₁]
  exact csInf_le hbdd ⟨π₂', rfl⟩

/-- `ℝ≥0∞`-valued Theorem 1 matching Eq. `\eqref{eq:infinite-dim-problem-objective}` (`objective`):
`J(π₂⋆) ≤ J(π₁⋆)` when `R_k ⪰ 0` and `λ ≥ 0`. -/
theorem objective_optimal_randomized_le_stateHistory (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hR : ∀ k, (P.R k).PosSemidef) (hlam : 0 ≤ P.lam)
    (π₁Star : StateHistoryPolicy N ι κ) (π₂Star : RandomizedPolicy N ι κ)
    (hmin₂ : ∀ π₂ : RandomizedPolicy N ι κ,
      objective P (π₂Star.toCausalPolicy P) ≤ objective P (π₂.toCausalPolicy P)) :
    objective P (π₂Star.toCausalPolicy P) ≤ objective P (π₁Star.toCausalPolicy P) := by
  let π₂' := matchedRandomizedPolicyCausal P (π₁Star.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π₁Star) (memLp_controlSeq_stateHistory P π₁Star)
  have heq₂' : objective P (π₂'.toCausalPolicy P) =
      ENNReal.ofReal (realObjective P (π₂'.toCausalPolicy P)) :=
    objective_eq_ofReal P (π₂'.toCausalPolicy P) hR hlam
      (memLp_controlSeq_randomized P π₂') (memLp_stateSeq_randomized P π₂' (Fin.last N))
  have heq₁ : objective P (π₁Star.toCausalPolicy P) =
      ENNReal.ofReal (realObjective P (π₁Star.toCausalPolicy P)) :=
    objective_eq_ofReal P (π₁Star.toCausalPolicy P) hR hlam
      (memLp_controlSeq_stateHistory P π₁Star)
      (memLp_stateSeq_stateHistory P π₁Star (Fin.last N))
  calc objective P (π₂Star.toCausalPolicy P)
      ≤ objective P (π₂'.toCausalPolicy P) := hmin₂ π₂'
    _ = ENNReal.ofReal (realObjective P (π₂'.toCausalPolicy P)) := heq₂'
    _ = ENNReal.ofReal (realObjective P (π₁Star.toCausalPolicy P)) := by
        rw [realObjective_matched_eq P hS₀ hW π₁Star]
    _ = objective P (π₁Star.toCausalPolicy P) := heq₁.symm

end EquivalenceAndOptimality

end Papers.arxiv_2205_10740
