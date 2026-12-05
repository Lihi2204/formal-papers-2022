module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Niklas Wulkow, "Measuring dependencies between
variables of a dynamical system using fuzzy affiliations", arXiv:2203.05993v1,
https://arxiv.org/abs/2203.05993v1. Original paper copyright (c) 2022 Niklas Wulkow, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_05993.BarycentricCoordinates

import Mathlib.Probability.Independence.Integration

/-!
# Conditional-Expectation Interpretation, Rank-Deficient Identification, and Nonlinear Separation

This module formalizes the probabilistic and asymptotic theory connecting SPA II transition matrices
to conditional expectations and empirical means (`\label{rem:condexp}` and `\label{sec:Appendix}`)
of Niklas Wulkow, *Measuring dependencies between variables of a dynamical system using fuzzy
affiliations* (`arXiv:2203.05993v1`), covering:

1. **Constant-column action**: invariance `(Matrix.replicateCol (Fin KX) v) *ᵥ γ = v` on
   `TauCeti.probVecSet KX` and exact action on `Matrix.lagSourceMatrix`.
2. **Empirical target mean and Frobenius optimality**: `Matrix.empiricalTargetMean` and
   `Matrix.fullCesaroMean`, probability-simplex preservation, the exact Pythagorean Frobenius
   identity, unique constant-column optimality, and `T → ∞` asymptotic equivalence.
3. **Finite-`T` prediction collapse, rank-deficient non-uniqueness, and repaired convergence**:
   exact prediction collapse `Λ *ᵥ γX s = empiricalTargetMean γY T` for every SPA II minimizer
   under the constant-column loss-equality hypothesis, a concrete `KX = KY = 2` rank-deficient
   counterexample (`Matrix.rankDeficientSPAMinimizerSeq` tending to `1 ≠ replicateCol [1/2, 1/2]`),
   and the sharp repaired uniqueness and `T → ∞` convergence theorem under finite-horizon spanning
   of `γX`.
4. **Measure-theoretic independence and population risk**: `Matrix.expectedBarycentricVec` on a
   probability space `(Ω, P)` and the exact `L²(P)` Pythagorean risk decomposition for independent
   simplex-valued random variables `γX ⟂ᵢ[P] γY`, establishing global optimality of
   `Matrix.replicateCol (Fin KX) (Matrix.expectedBarycentricVec P γY)`.
5. **Empirical lag cross-covariance vs. SPA II on nonlinear dynamics**:
   `Matrix.empiricalLagCrossCov` and a deterministic quadratic trajectory `Y_t = X_{t-1}²` with
   `empiricalLagCrossCov X Y 5 = 0` whose unique SPA II minimizer `Matrix.quadTransitionMatrix`
   achieves zero loss, distinct columns, and `√(3 / 2) < nuclearNorm quadTransitionMatrix`.

## Main declarations

* `Matrix.replicateCol_mulVec_of_mem_probVecSet`, `Matrix.replicateCol_mul_lagSourceMatrix`.
* `Matrix.empiricalTargetMean`, `Matrix.fullCesaroMean`,
  `Matrix.norm_lagTargetMatrix_sub_replicateCol_sq`,
  `Matrix.tendsto_empiricalTargetMean_sub_fullCesaroMean`,
  `Matrix.tendsto_fullCesaroMean_iff_empiricalTargetMean`.
* `Matrix.isSPATwoMinimizer_replicateCol_empiricalTargetMean`,
  `Matrix.mulVec_eq_empiricalTargetMean_of_isSPATwoMinimizer`,
  `Matrix.constHalfBary`, `Matrix.altOddBary`, `Matrix.rankDeficientSPAMinimizerSeq`,
  `Matrix.isSPATwoMinimizer_rankDeficientSPAMinimizerSeq`,
  `Matrix.tendsto_rankDeficientSPAMinimizerSeq_one`,
  `Matrix.eq_replicateCol_of_isSPATwoMinimizer_of_span_eq_top`,
  `Matrix.tendsto_spaTwoMinimizer_replicateCol_of_span_eq_top`.
* `Matrix.expectedBarycentricVec`, `Matrix.expectedBarycentricVec_mem_probVecSet`,
  `Matrix.integral_norm_sub_mulVec_sq_of_indepFun`,
  `Matrix.integral_norm_sub_replicateCol_expectedBarycentricVec_le`.
* `Matrix.empiricalLagCrossCov`, `Matrix.quadExampleX`, `Matrix.quadExampleY`,
  `Matrix.quadTransitionMatrix`, `Matrix.empiricalLagCrossCov_quadExample_eq_zero`,
  `Matrix.isSPATwoMinimizer_quad_iff`, `Matrix.sqrt_three_div_two_lt_nuclearNorm_quad`.

## Source correspondence

Read against `SPA.tex` (`\label{rem:condexp}`, lines 173–188) and
`Appendix.tex` (`\label{sec:App_condexp}`, lines 5–41;
`\label{sec:differences}`, lines 225–233):

* `\label{eq:lambdaOneColumn}`: `Matrix.replicateCol_mulVec_of_mem_probVecSet`,
  `Matrix.replicateCol_mul_lagSourceMatrix`.
* `\label{sec:App_condexp}` (finite-horizon empirical mean and asymptotic limit):
  `Matrix.empiricalTargetMean`, `Matrix.fullCesaroMean`,
  `Matrix.norm_lagTargetMatrix_sub_replicateCol_sq`,
  `Matrix.isSPATwoMinimizer_replicateCol_empiricalTargetMean`,
  `Matrix.mulVec_eq_empiricalTargetMean_of_isSPATwoMinimizer`,
  `Matrix.rankDeficientSPAMinimizerSeq`,
  `Matrix.isSPATwoMinimizer_rankDeficientSPAMinimizerSeq`,
  `Matrix.tendsto_rankDeficientSPAMinimizerSeq_one`,
  `Matrix.eq_replicateCol_of_isSPATwoMinimizer_of_span_eq_top`,
  `Matrix.tendsto_spaTwoMinimizer_replicateCol_of_span_eq_top`.
* `\label{eq:condexpLambdaXY}` and `\label{rem:condexp}`: `Matrix.expectedBarycentricVec`,
  `Matrix.expectedBarycentricVec_mem_probVecSet`,
  `Matrix.integral_norm_sub_mulVec_sq_of_indepFun`,
  `Matrix.integral_norm_sub_replicateCol_expectedBarycentricVec_le`.
* `\label{sec:differences}`: `Matrix.empiricalLagCrossCov`,
  `Matrix.empiricalLagCrossCov_quadExample_eq_zero`, `Matrix.isSPATwoMinimizer_quad_iff`,
  `Matrix.sqrt_three_div_two_lt_nuclearNorm_quad`.

See `README.md#formalization-notes` for details on the spanning (persistency of excitation)
condition in `Appendix.tex` (`\label{sec:App_condexp}`, lines 21–33, `arXiv:2203.05993v1`),
witnessed by `Papers.arxiv_2203_05993.isSPATwoMinimizer_rankDeficientSPAMinimizerSeq` and
`Papers.arxiv_2203_05993.tendsto_rankDeficientSPAMinimizerSeq_one` and repaired in
`Papers.arxiv_2203_05993.eq_replicateCol_of_isSPATwoMinimizer_of_span_eq_top` and
`Papers.arxiv_2203_05993.tendsto_spaTwoMinimizer_replicateCol_of_span_eq_top`.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2203_05993

/-! ### 1. Constant-column action on probability vectors and trajectory matrices -/

section ConstantColumn

/-- A constant-column matrix `Matrix.replicateCol (Fin KX) v` maps every probability vector
`γ ∈ TauCeti.probVecSet KX` to `v`. -/
theorem replicateCol_mulVec_of_mem_probVecSet {KX KY : ℕ}
    (v : Fin KY → ℝ) {γ : Fin KX → ℝ} (hγ : γ ∈ TauCeti.probVecSet KX) :
    Matrix.replicateCol (Fin KX) v *ᵥ γ = v := by
  rw [TauCeti.mem_probVecSet_iff] at hγ
  ext i
  simp [mulVec, dotProduct, ← Finset.mul_sum, hγ.2]

/-- Multiplying `Matrix.replicateCol (Fin KX) v` against `Matrix.lagSourceMatrix γX τ T` yields
`Matrix.replicateCol (Fin (T - τ)) v` whenever every windowed vector `γX s` lies in
`TauCeti.probVecSet KX`. -/
theorem replicateCol_mul_lagSourceMatrix {KX KY : ℕ} (v : Fin KY → ℝ)
    {γX : ℕ → Fin KX → ℝ} {τ T : ℕ}
    (hγX : ∀ s : Fin (T - τ), γX s.1 ∈ TauCeti.probVecSet KX) :
    Matrix.replicateCol (Fin KX) v * lagSourceMatrix γX τ T =
      Matrix.replicateCol (Fin (T - τ)) v := by
  ext i s
  have hs := congr_fun (replicateCol_mulVec_of_mem_probVecSet v (hγX s)) i
  simpa [Matrix.mul_apply, mulVec, dotProduct] using hs

end ConstantColumn

/-! ### 2. Empirical target mean, Pythagorean optimality, and Cesàro equivalence -/

section EmpiricalMean

/-- Empirical mean `((T - 1) : ℝ)⁻¹ • ∑_{s < T - 1} γY (s + 1)` of the lag-`1` target window. -/
noncomputable def empiricalTargetMean {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (T : ℕ) : Fin KY → ℝ :=
  ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ s : Fin (T - 1), γY (s.1 + 1)

/-- Definitional expansion of `Matrix.empiricalTargetMean`. -/
theorem empiricalTargetMean_def {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (T : ℕ) :
    empiricalTargetMean γY T = ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ s : Fin (T - 1), γY (s.1 + 1) := rfl

@[simp, grind =]
theorem empiricalTargetMean_apply {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (T : ℕ) (i : Fin KY) :
    empiricalTargetMean γY T i = ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (T - 1), γY (s.1 + 1) i := by
  simp [empiricalTargetMean_def]

/-- Full `T`-step Cesàro mean `(T : ℝ)⁻¹ • ∑_{t < T} γY t`. -/
noncomputable def fullCesaroMean {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (T : ℕ) : Fin KY → ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, γY t

/-- Definitional expansion of `Matrix.fullCesaroMean`. -/
theorem fullCesaroMean_def {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (T : ℕ) :
    fullCesaroMean γY T = (T : ℝ)⁻¹ • ∑ t : Fin T, γY t := rfl

@[simp, grind =]
theorem fullCesaroMean_apply {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (T : ℕ) (i : Fin KY) :
    fullCesaroMean γY T i = (T : ℝ)⁻¹ * ∑ t : Fin T, γY t i := by
  simp [fullCesaroMean_def]

/-- For `2 ≤ T`, `Matrix.empiricalTargetMean γY T` preserves `TauCeti.probVecSet KY`. -/
theorem empiricalTargetMean_mem_probVecSet {KY : ℕ} {γY : ℕ → Fin KY → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY) :
    empiricalTargetMean γY T ∈ TauCeti.probVecSet KY := by
  have hN : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [TauCeti.mem_probVecSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [empiricalTargetMean_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun s _ ↦ (TauCeti.mem_probVecSet_iff.mp (hγY (s.1 + 1))).1 i)
  · simp_rw [empiricalTargetMean_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ s : Fin (T - 1), ∑ i : Fin KY, γY (s.1 + 1) i = 1 :=
      fun s ↦ (TauCeti.mem_probVecSet_iff.mp (hγY (s.1 + 1))).2
    simp [hsum, hN]

/-- For `1 ≤ T`, `Matrix.fullCesaroMean γY T` preserves `TauCeti.probVecSet KY`. -/
theorem fullCesaroMean_mem_probVecSet {KY : ℕ} {γY : ℕ → Fin KY → ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY) :
    fullCesaroMean γY T ∈ TauCeti.probVecSet KY := by
  have hN : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [TauCeti.mem_probVecSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [fullCesaroMean_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun t _ ↦ (TauCeti.mem_probVecSet_iff.mp (hγY t.1)).1 i)
  · simp_rw [fullCesaroMean_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ t : Fin T, ∑ i : Fin KY, γY t.1 i = 1 :=
      fun t ↦ (TauCeti.mem_probVecSet_iff.mp (hγY t.1)).2
    simp [hsum, hN]

private lemma frobenius_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply]
  simp [sq]

/-- Exact Pythagorean Frobenius decomposition around `Matrix.empiricalTargetMean γY T` for `2 ≤ T`.
-/
theorem norm_lagTargetMatrix_sub_replicateCol_sq {KY : ℕ}
    (γY : ℕ → Fin KY → ℝ) {T : ℕ} (hT : 2 ≤ T) (v : Fin KY → ℝ) :
    ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖ ^ 2 =
      ‖lagTargetMatrix γY 1 T -
          Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean γY T)‖ ^ 2 +
        ((T - 1 : ℕ) : ℝ) * ∑ i : Fin KY, (v i - empiricalTargetMean γY T i) ^ 2 := by
  let μ := empiricalTargetMean γY T
  let N : ℝ := ((T - 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [frobenius_sq_eq, frobenius_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_sum_μ : ∑ s : Fin (T - 1), γY (s.1 + 1) i = N * μ i := by
    have hμ : μ i = N⁻¹ * ∑ s : Fin (T - 1), γY (s.1 + 1) i := empiricalTargetMean_apply γY T i
    rw [hμ, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have h_cent : ∑ s : Fin (T - 1), (γY (s.1 + 1) i - μ i) = 0 := by
    simp [Finset.sum_sub_distrib, h_sum_μ, N]
  have h_expand : ∀ s : Fin (T - 1),
      (γY (s.1 + 1) i - v i) ^ 2 =
        (γY (s.1 + 1) i - μ i) ^ 2 + 2 * (μ i - v i) * (γY (s.1 + 1) i - μ i) +
          (v i - μ i) ^ 2 := fun _ ↦ by ring
  simp only [Matrix.sub_apply, lagTargetMatrix_apply, replicateCol_apply]
  simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.mul_sum, h_cent, mul_zero, add_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rfl

/-- `Matrix.empiricalTargetMean γY T` uniquely minimizes
`v ↦ ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖` over `Fin KY → ℝ` for `2 ≤ T`.
-/
theorem norm_lagTargetMatrix_sub_replicateCol_le_iff_eq {KY : ℕ}
    (γY : ℕ → Fin KY → ℝ) {T : ℕ} (hT : 2 ≤ T) (v : Fin KY → ℝ) :
    (∀ w : Fin KY → ℝ,
        ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖ ≤
          ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) w‖) ↔
      v = empiricalTargetMean γY T := by
  have hN_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hmin
    have hsq : ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖ ^ 2 ≤
        ‖lagTargetMatrix γY 1 T -
          Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean γY T)‖ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hmin (empiricalTargetMean γY T))
    rw [norm_lagTargetMatrix_sub_replicateCol_sq γY hT v] at hsq
    have hsum_zero : ∑ i : Fin KY, (v i - empiricalTargetMean γY T i) ^ 2 = 0 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i : Fin KY ↦ fun _ ↦
        sq_nonneg (v i - empiricalTargetMean γY T i)]
    ext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i
        (Finset.mem_univ i)))
  · rintro rfl w
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_lagTargetMatrix_sub_replicateCol_sq γY hT w]
    have h_sq_nonneg : 0 ≤ ∑ i : Fin KY, (w i - empiricalTargetMean γY T i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith

/-- For `2 ≤ T`, the unconstrained infimum of `‖lagTargetMatrix γY 1 T - replicateCol v‖` over
`v : Fin KY → ℝ` is achieved at `Matrix.empiricalTargetMean γY T`. -/
theorem iInf_norm_lagTargetMatrix_sub_replicateCol {KY : ℕ}
    (γY : ℕ → Fin KY → ℝ) {T : ℕ} (hT : 2 ≤ T) :
    (⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖) =
      ‖lagTargetMatrix γY 1 T -
        Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean γY T)‖ := by
  have hle := (norm_lagTargetMatrix_sub_replicateCol_le_iff_eq γY hT
    (empiricalTargetMean γY T)).mpr rfl
  exact le_antisymm
    (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (empiricalTargetMean γY T))
    (le_ciInf hle)

/-- For simplex-valued `γY`, `empiricalTargetMean γY T - fullCesaroMean γY T → 0` as `T → ∞`. -/
theorem tendsto_empiricalTargetMean_sub_fullCesaroMean {KY : ℕ} {γY : ℕ → Fin KY → ℝ}
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY) :
    Tendsto (fun T : ℕ ↦ empiricalTargetMean γY T - fullCesaroMean γY T) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Pi.sub_apply, Pi.zero_apply]
  have h_inv : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h_inv
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_split : ∑ t : Fin T, γY t i = γY 0 i + ∑ s : Fin (T - 1), γY (s.1 + 1) i := by
    let e : Fin ((T - 1) + 1) ≃ Fin T := finCongr (by omega)
    rw [← Equiv.sum_comp e (fun t ↦ γY t i), Fin.sum_univ_succ]
    simp [e]
  have h_diff : empiricalTargetMean γY T i - fullCesaroMean γY T i =
      (empiricalTargetMean γY T i - γY 0 i) / (T : ℝ) := by
    have hS : ∑ s : Fin (T - 1), γY (s.1 + 1) i =
        ((T - 1 : ℕ) : ℝ) * empiricalTargetMean γY T i := by
      rw [empiricalTargetMean_apply, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    have hcast : (T : ℝ) = ((T - 1 : ℕ) : ℝ) + 1 := by
      have : T = (T - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; rfl
    rw [fullCesaroMean_apply, h_split, hS]
    field_simp [hT_pos.ne']
    rw [hcast]; ring
  have hμ_mem := TauCeti.mem_probVecSet_iff.mp (empiricalTargetMean_mem_probVecSet hT hγY)
  have h0_mem := TauCeti.mem_probVecSet_iff.mp (hγY 0)
  have hμ_le : empiricalTargetMean γY T i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hμ_mem.1 j) (Finset.mem_univ i)).trans_eq hμ_mem.2
  have h0_le : γY 0 i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ h0_mem.1 j) (Finset.mem_univ i)).trans_eq h0_mem.2
  rw [h_diff, Real.norm_eq_abs, abs_div, abs_of_pos hT_pos]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hμ_mem.1 i], by linarith [h0_mem.1 i]⟩) hT_pos.le

/-- For simplex-valued `γY`, `Matrix.fullCesaroMean γY` converges to `μY` as `T → ∞` if and only if
`Matrix.empiricalTargetMean γY` converges to `μY`. -/
theorem tendsto_fullCesaroMean_iff_empiricalTargetMean {KY : ℕ} {γY : ℕ → Fin KY → ℝ}
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY) (μY : Fin KY → ℝ) :
    Tendsto (fullCesaroMean γY) atTop (𝓝 μY) ↔
      Tendsto (empiricalTargetMean γY) atTop (𝓝 μY) := by
  have h_diff := tendsto_empiricalTargetMean_sub_fullCesaroMean hγY
  refine ⟨fun h_full ↦ by simpa using h_diff.add h_full, fun h_emp ↦ ?_⟩
  have h_eq : fullCesaroMean γY =
      fun T ↦ empiricalTargetMean γY T - (empiricalTargetMean γY T - fullCesaroMean γY T) := by
    ext T i; simp
  rw [h_eq]
  simpa using h_emp.sub h_diff

end EmpiricalMean

/-! ### 3. Finite-`T` prediction collapse, rank-deficient counterexample, and sharp repair -/

section PropositionA1

/-- If the unconstrained matrix Frobenius infimum equals the constant-column Frobenius infimum,
then the column-stochastic SPA II infimum also equals the constant-column Frobenius infimum. -/
theorem iInf_colStochastic_eq_of_iInf_univ_eq {KX KY : ℕ}
    {γX : ℕ → Fin KX → ℝ} {γY : ℕ → Fin KY → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hγX : ∀ t, γX t ∈ TauCeti.probVecSet KX)
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY)
    (h_unconstr :
      (⨅ Λ : Matrix (Fin KY) (Fin KX) ℝ,
          ‖lagTargetMatrix γY 1 T - Λ * lagSourceMatrix γX 1 T‖) =
        ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖) :
    (⨅ Λ : ↑(colStochasticSet (Fin KY) (Fin KX)),
        spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ.1) =
      ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖ := by
  let Λ₀ := Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)
  have hΛ₀_mem : Λ₀ ∈ colStochasticSet (Fin KY) (Fin KX) :=
    replicateCol_mem_colStochasticSet_of_mem (Fin KX) (empiricalTargetMean_mem_probVecSet hT hγY)
  have hΛ₀_loss : spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ₀ =
      ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖ := by
    rw [spaTwoLoss_def, replicateCol_mul_lagSourceMatrix _ fun s ↦ hγX s.1,
      iInf_norm_lagTargetMatrix_sub_replicateCol γY hT]
  let : Nonempty ↑(colStochasticSet (Fin KY) (Fin KX)) := ⟨⟨Λ₀, hΛ₀_mem⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← hΛ₀_loss]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ spaTwoLoss_nonneg _ _ _⟩
      (⟨Λ₀, hΛ₀_mem⟩ : ↑(colStochasticSet (Fin KY) (Fin KX)))
  · rw [← h_unconstr]
    exact le_ciInf fun Λ : ↑(colStochasticSet (Fin KY) (Fin KX)) ↦
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ Λ.1

/-- Under the constant-column loss-equality hypothesis,
`Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)` is an optimal SPA II transition matrix. -/
theorem isSPATwoMinimizer_replicateCol_empiricalTargetMean {KX KY : ℕ}
    {γX : ℕ → Fin KX → ℝ} {γY : ℕ → Fin KY → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hγX : ∀ t, γX t ∈ TauCeti.probVecSet KX)
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY)
    (h_min :
      (⨅ Λ : ↑(colStochasticSet (Fin KY) (Fin KX)),
          spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ.1) =
        ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖) :
    IsSPATwoMinimizer (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T)
      (Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)) := by
  let Λ₀ := Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)
  have hΛ₀_mem : Λ₀ ∈ colStochasticSet (Fin KY) (Fin KX) :=
    replicateCol_mem_colStochasticSet_of_mem (Fin KX) (empiricalTargetMean_mem_probVecSet hT hγY)
  rw [isSPATwoMinimizer_iff]
  refine ⟨hΛ₀_mem, fun Λ' hΛ' ↦ ?_⟩
  have hΛ₀_loss : spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ₀ =
      ⨅ Λ : ↑(colStochasticSet (Fin KY) (Fin KX)),
        spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ.1 := by
    rw [h_min, spaTwoLoss_def, replicateCol_mul_lagSourceMatrix _ fun s ↦ hγX s.1,
      iInf_norm_lagTargetMatrix_sub_replicateCol γY hT]
  rw [hΛ₀_loss]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ spaTwoLoss_nonneg _ _ _⟩
    (⟨Λ', hΛ'⟩ : ↑(colStochasticSet (Fin KY) (Fin KX)))

/-- **Finite-`T` prediction collapse**: under the constant-column loss-equality hypothesis, *every*
SPA II minimizer `Λ` predicts `Λ *ᵥ γX s.1 = empiricalTargetMean γY T` at every sample
`s : Fin (T - 1)`. -/
theorem mulVec_eq_empiricalTargetMean_of_isSPATwoMinimizer {KX KY : ℕ}
    {γX : ℕ → Fin KX → ℝ} {γY : ℕ → Fin KY → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hγX : ∀ t, γX t ∈ TauCeti.probVecSet KX)
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY)
    (h_min :
      (⨅ Λ : ↑(colStochasticSet (Fin KY) (Fin KX)),
          spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ.1) =
        ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖)
    {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : IsSPATwoMinimizer (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ)
    (s : Fin (T - 1)) :
    Λ *ᵥ γX s.1 = empiricalTargetMean γY T := by
  let Ym := lagTargetMatrix γY 1 T
  let Xm := lagSourceMatrix γX 1 T
  let Λ₀ := Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)
  have hΛ₀ := isSPATwoMinimizer_replicateCol_empiricalTargetMean hT hγX hγY h_min
  have h_eq_loss : ‖Ym - Λ * Xm‖ = ‖Ym - Λ₀ * Xm‖ :=
    le_antisymm (hΛ.2 Λ₀ hΛ₀.1) (hΛ₀.2 Λ hΛ.1)
  let M : Matrix (Fin KY) (Fin KX) ℝ := (1 / 2 : ℝ) • Λ + (1 / 2 : ℝ) • Λ₀
  have hM_mem : M ∈ colStochasticSet (Fin KY) (Fin KX) :=
    convex_colStochasticSet hΛ.1 hΛ₀.1 (by norm_num) (by norm_num) (by norm_num)
  have h_mid_le : ‖Ym - Λ₀ * Xm‖ ≤ ‖Ym - M * Xm‖ := hΛ₀.2 M hM_mem
  let U := Ym - Λ * Xm
  let V := Ym - Λ₀ * Xm
  have h_mid_eq : Ym - M * Xm = (1 / 2 : ℝ) • (U + V) := by
    ext i r
    simp only [M, U, V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul,
      Matrix.smul_mul, smul_eq_mul]
    ring
  have h_sum_norm : 2 * ‖V‖ ≤ ‖U + V‖ := by
    rw [h_mid_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      at h_mid_le
    linarith
  have h_par := parallelogram_law_with_norm ℝ U V
  have h_uv_zero : ‖U - V‖ * ‖U - V‖ ≤ 0 := by
    have h0 : 0 ≤ 2 * ‖V‖ := mul_nonneg (by norm_num) (norm_nonneg V)
    have hUV : ‖U‖ = ‖V‖ := h_eq_loss
    rw [hUV] at h_par
    nlinarith [mul_self_le_mul_self h0 h_sum_norm]
  have hU_eq_V : U = V := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (U - V)]) (norm_nonneg _)))
  have h_prod : Λ * Xm = Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean γY T) := by
    have h1 : Λ * Xm = Λ₀ * Xm := by
      ext i r
      have hir := congr_fun (congr_fun hU_eq_V i) r
      simp only [U, V, Matrix.sub_apply] at hir
      linarith
    rw [h1, replicateCol_mul_lagSourceMatrix _ fun r ↦ hγX r.1]
  ext i
  simpa [Xm, Matrix.mul_apply, mulVec, dotProduct] using congr_fun (congr_fun h_prod i) s

/-- Constant uniform barycentric trajectory `t ↦ ![1/2, 1/2]` in `TauCeti.probVecSet 2`. -/
noncomputable def constHalfBary : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]

/-- Non-constant alternating barycentric trajectory `t ↦ ![1, 0]` (odd `t`) / `![0, 1]` (even `t`)
in `TauCeti.probVecSet 2`. -/
def altOddBary : ℕ → Fin 2 → ℝ := fun t ↦ if Odd t then ![1, 0] else ![0, 1]

/-- Every state of `Matrix.constHalfBary` belongs to `TauCeti.probVecSet 2`. -/
theorem constHalfBary_mem_probVecSet (t : ℕ) : constHalfBary t ∈ TauCeti.probVecSet 2 := by
  rw [TauCeti.mem_probVecSet_iff]
  refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_two, constHalfBary]⟩
  fin_cases i <;> norm_num [constHalfBary]

/-- Every state of `Matrix.altOddBary` belongs to `TauCeti.probVecSet 2`. -/
theorem altOddBary_mem_probVecSet (t : ℕ) : altOddBary t ∈ TauCeti.probVecSet 2 := by
  rw [TauCeti.mem_probVecSet_iff]
  by_cases ht : Odd t <;> refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, altOddBary, ht]⟩ <;>
    fin_cases i <;> simp [altOddBary, ht]

private lemma sum_range_altOddBary (T : ℕ) :
    ∑ t ∈ Finset.range T, altOddBary t 0 = ((T / 2 : ℕ) : ℝ) ∧
      ∑ t ∈ Finset.range T, altOddBary t 1 = (((T + 1) / 2 : ℕ) : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
      rcases Nat.even_or_odd T with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hnot : ¬ Odd (k + k) := by rw [Nat.not_odd_iff_even]; exact ⟨k, rfl⟩
        have h1 : (k + k + 1) / 2 = k := by omega
        have h2 : (k + k) / 2 = k := by omega
        have h3 : (k + k + 1 + 1) / 2 = k + 1 := by omega
        simp only [altOddBary, hnot, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, h1, h2, h3]
        push_cast; exact ⟨by ring, by ring⟩
      · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have h3 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
        simp only [altOddBary, hodd, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, h1, h2, h3]
        push_cast; exact ⟨by ring, by ring⟩

/-- The Cesàro mean of `Matrix.altOddBary` converges to `![1/2, 1/2]` as `T → ∞`. -/
theorem tendsto_fullCesaroMean_altOddBary :
    Tendsto (fullCesaroMean altOddBary) atTop (𝓝 ![1 / 2, 1 / 2]) := by
  rw [tendsto_pi_nhds]
  intro i
  have h_inv : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (2 * (T : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    exact h0.congr fun T ↦ by ring
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h_inv
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h_sum := sum_range_altOddBary T
  have h_fin : ∀ j : Fin 2, ∑ t : Fin T, altOddBary t j = ∑ t ∈ Finset.range T, altOddBary t j :=
    fun j ↦ Fin.sum_univ_eq_sum_range (fun t ↦ altOddBary t j) T
  fin_cases i
  · simp only [Fin.zero_eta, fullCesaroMean_apply, h_fin 0, h_sum.1, Matrix.cons_val_zero,
      Real.norm_eq_abs]
    have h_lo : (T : ℝ) - 1 ≤ 2 * ((T / 2 : ℕ) : ℝ) := by
      have hnat : ((T - 1 : ℕ) : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : T - 1 ≤ 2 * (T / 2))
      have hsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by simp [Nat.cast_sub hT]
      linarith
    have h_hi : 2 * ((T / 2 : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (by omega : 2 * (T / 2) ≤ T)
    have h_eq : (T : ℝ)⁻¹ * ((T / 2 : ℕ) : ℝ) - 1 / 2 =
        (2 * ((T / 2 : ℕ) : ℝ) - (T : ℝ)) / (2 * (T : ℝ)) := by field_simp [hT_pos.ne']
    rw [h_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  · simp only [Fin.mk_one, fullCesaroMean_apply, h_fin 1, h_sum.2, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs]
    have h_lo : (T : ℝ) ≤ 2 * (((T + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : T ≤ 2 * ((T + 1) / 2))
    have h_hi : 2 * (((T + 1) / 2 : ℕ) : ℝ) ≤ (T : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((T + 1) / 2) ≤ T + 1)
    have h_eq : (T : ℝ)⁻¹ * (((T + 1) / 2 : ℕ) : ℝ) - 1 / 2 =
        (2 * (((T + 1) / 2 : ℕ) : ℝ) - (T : ℝ)) / (2 * (T : ℝ)) := by field_simp [hT_pos.ne']
    rw [h_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

/-- For every `T ≥ 2`, both the unconstrained and column-stochastic SPA II Frobenius infima on
`(altOddBary, constHalfBary)` equal the constant-column Frobenius infimum. -/
theorem iInf_loss_altOddBary_constHalfBary {T : ℕ} (hT : 2 ≤ T) :
    (⨅ Λ : Matrix (Fin 2) (Fin 2) ℝ,
        ‖lagTargetMatrix altOddBary 1 T - Λ * lagSourceMatrix constHalfBary 1 T‖) =
      (⨅ v : Fin 2 → ℝ, ‖lagTargetMatrix altOddBary 1 T - Matrix.replicateCol (Fin (T - 1)) v‖) ∧
    (⨅ Λ : ↑(colStochasticSet (Fin 2) (Fin 2)),
        spaTwoLoss (lagTargetMatrix altOddBary 1 T) (lagSourceMatrix constHalfBary 1 T) Λ.1) =
      (⨅ v : Fin 2 → ℝ,
        ‖lagTargetMatrix altOddBary 1 T - Matrix.replicateCol (Fin (T - 1)) v‖) := by
  have h_unconstr :
      (⨅ Λ : Matrix (Fin 2) (Fin 2) ℝ,
          ‖lagTargetMatrix altOddBary 1 T - Λ * lagSourceMatrix constHalfBary 1 T‖) =
        ⨅ v : Fin 2 → ℝ,
          ‖lagTargetMatrix altOddBary 1 T - Matrix.replicateCol (Fin (T - 1)) v‖ := by
    refine le_antisymm ?_ ?_
    · rw [iInf_norm_lagTargetMatrix_sub_replicateCol altOddBary hT]
      let Λ₀ := Matrix.replicateCol (Fin 2) (empiricalTargetMean altOddBary T)
      have hmul : Λ₀ * lagSourceMatrix constHalfBary 1 T =
          Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean altOddBary T) :=
        replicateCol_mul_lagSourceMatrix _ fun s ↦ constHalfBary_mem_probVecSet s.1
      rw [← hmul]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ Λ₀
    · refine le_ciInf fun Λ ↦ ?_
      have hmul : Λ * lagSourceMatrix constHalfBary 1 T =
          Matrix.replicateCol (Fin (T - 1)) (Λ *ᵥ ![1 / 2, 1 / 2]) := by
        ext i s
        simp [constHalfBary, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmul]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (Λ *ᵥ ![1 / 2, 1 / 2])
  exact ⟨h_unconstr, iInf_colStochastic_eq_of_iInf_univ_eq hT constHalfBary_mem_probVecSet
    altOddBary_mem_probVecSet h_unconstr⟩

/-- Sequence of rank-deficient-input SPA II minimizers `[[1, 2 p_T - 1], [0, 2 - 2 p_T]]` where
`p_T = empiricalTargetMean altOddBary T 0`. -/
noncomputable def rankDeficientSPAMinimizerSeq (T : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := empiricalTargetMean altOddBary T 0
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 2 * p - 1)
    else (if j.1 = 0 then 0 else 2 - 2 * p)

private lemma half_le_empiricalTargetMean_altOddBary_zero {T : ℕ} (hT : 2 ≤ T) :
    1 / 2 ≤ empiricalTargetMean altOddBary T 0 ∧ empiricalTargetMean altOddBary T 0 ≤ 1 := by
  let m := T - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_sum_shift : ∑ s : Fin m, altOddBary (s.1 + 1) 0 = (((m + 1) / 2 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun s ↦ altOddBary (s + 1) 0) m]
    have h_succ := (sum_range_altOddBary (m + 1)).1
    rw [Finset.sum_range_succ'] at h_succ
    have h0 : altOddBary 0 0 = 0 := by simp [altOddBary]
    linarith
  rw [empiricalTargetMean_apply]
  change 1 / 2 ≤ (m : ℝ)⁻¹ * ∑ s : Fin m, altOddBary (s.1 + 1) 0 ∧
    (m : ℝ)⁻¹ * ∑ s : Fin m, altOddBary (s.1 + 1) 0 ≤ 1
  rw [h_sum_shift]
  have hlo : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ 2 * ((m + 1) / 2))
  have hhi : (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by omega : (m + 1) / 2 ≤ m)
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ hm_pos]; linarith
  · rw [inv_mul_eq_div, div_le_one hm_pos]; exact hhi

/-- For every `T ≥ 2`, `Matrix.rankDeficientSPAMinimizerSeq T` is an optimal column-stochastic
SPA II minimizer for `(altOddBary, constHalfBary)`. -/
theorem isSPATwoMinimizer_rankDeficientSPAMinimizerSeq {T : ℕ} (hT : 2 ≤ T) :
    IsSPATwoMinimizer (lagTargetMatrix altOddBary 1 T) (lagSourceMatrix constHalfBary 1 T)
      (rankDeficientSPAMinimizerSeq T) := by
  obtain ⟨hp_lo, hp_hi⟩ := half_le_empiricalTargetMean_altOddBary_zero hT
  have h_mem : rankDeficientSPAMinimizerSeq T ∈ colStochasticSet (Fin 2) (Fin 2) := by
    rw [mem_colStochasticSet_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        dsimp [rankDeficientSPAMinimizerSeq] <;> linarith
    · fin_cases j <;> norm_num [Fin.sum_univ_two, rankDeficientSPAMinimizerSeq]
  have hμ_prob := TauCeti.mem_probVecSet_iff.mp
    (empiricalTargetMean_mem_probVecSet hT altOddBary_mem_probVecSet)
  have hμ_sum : empiricalTargetMean altOddBary T 0 + empiricalTargetMean altOddBary T 1 = 1 := by
    simpa only [Fin.sum_univ_two] using hμ_prob.2
  have h_mul : rankDeficientSPAMinimizerSeq T * lagSourceMatrix constHalfBary 1 T =
      Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean altOddBary T) := by
    ext i s
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, rankDeficientSPAMinimizerSeq,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, lagSourceMatrix_apply,
        constHalfBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        replicateCol_apply]
      ring
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, rankDeficientSPAMinimizerSeq,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, lagSourceMatrix_apply,
        constHalfBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        replicateCol_apply]
      linarith
  have hΛ₀ := isSPATwoMinimizer_replicateCol_empiricalTargetMean hT
    constHalfBary_mem_probVecSet altOddBary_mem_probVecSet
    (iInf_loss_altOddBary_constHalfBary hT).2
  have hΛ₀_mul : Matrix.replicateCol (Fin 2) (empiricalTargetMean altOddBary T) *
      lagSourceMatrix constHalfBary 1 T =
      Matrix.replicateCol (Fin (T - 1)) (empiricalTargetMean altOddBary T) :=
    replicateCol_mul_lagSourceMatrix _ fun s ↦ constHalfBary_mem_probVecSet s.1
  rw [isSPATwoMinimizer_iff]
  exact ⟨h_mem, fun Λ' hΛ' ↦ by simpa [spaTwoLoss_def, h_mul, hΛ₀_mul] using hΛ₀.2 Λ' hΛ'⟩

/-- `Matrix.rankDeficientSPAMinimizerSeq T` converges as `T → ∞` to the identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℝ`, which is distinct from `Matrix.replicateCol (Fin 2) ![1/2, 1/2]`. -/
theorem tendsto_rankDeficientSPAMinimizerSeq_one :
    Tendsto rankDeficientSPAMinimizerSeq atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ Matrix.replicateCol (Fin 2) ![1 / 2, 1 / 2] := by
  have h_emp : Tendsto (empiricalTargetMean altOddBary) atTop (𝓝 ![1 / 2, 1 / 2]) :=
    (tendsto_fullCesaroMean_iff_empiricalTargetMean altOddBary_mem_probVecSet _).mp
      tendsto_fullCesaroMean_altOddBary
  have hp : Tendsto (fun T ↦ empiricalTargetMean altOddBary T 0) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_pi_nhds.mp h_emp 0)
  refine ⟨?_, ?_⟩
  · let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then 1 else 2 * p - 1)
      else (if j.1 = 0 then 0 else 2 - 2 * p)
    have hF_cont : Continuous F := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> dsimp [F] <;> fun_prop
    have hF_half : F (1 / 2) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [F]
    have h_comp : Tendsto (fun T ↦ F (empiricalTargetMean altOddBary T 0)) atTop
        (𝓝 (F (1 / 2))) := (hF_cont.tendsto (1 / 2)).comp hp
    rw [hF_half] at h_comp
    exact h_comp
  · intro h_eq
    have h00 := congr_fun (congr_fun h_eq 0) 0
    norm_num at h00

/-- **Repaired finite-`T` uniqueness**: when the source vectors `γX 0, …, γX (T₀ - 2)` span
`Fin KX → ℝ`, `Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)` is the *unique* SPA II
minimizer for every `T ≥ T₀` satisfying the constant-column loss-equality condition. -/
theorem eq_replicateCol_of_isSPATwoMinimizer_of_span_eq_top {KX KY : ℕ}
    {γX : ℕ → Fin KX → ℝ} {γY : ℕ → Fin KY → ℝ} {T₀ T : ℕ}
    (hT₀ : 2 ≤ T₀) (hTT₀ : T₀ ≤ T)
    (h_span : Submodule.span ℝ (Set.range fun s : Fin (T₀ - 1) ↦ γX s.1) = ⊤)
    (hγX : ∀ t, γX t ∈ TauCeti.probVecSet KX)
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY)
    (h_min :
      (⨅ Λ : ↑(colStochasticSet (Fin KY) (Fin KX)),
          spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ.1) =
        ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖)
    {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : IsSPATwoMinimizer (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) Λ) :
    Λ = Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T) := by
  let Λ₀ := Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T)
  have hT : 2 ≤ T := le_trans hT₀ hTT₀
  have h_on_gen : ∀ v ∈ Set.range (fun s : Fin (T₀ - 1) ↦ γX s.1),
      Λ.mulVecLin v = Λ₀.mulVecLin v := by
    rintro _ ⟨s₀, rfl⟩
    let s : Fin (T - 1) := Fin.castLE (by omega) s₀
    have h1 := mulVec_eq_empiricalTargetMean_of_isSPATwoMinimizer hT hγX hγY h_min hΛ s
    have h2 := replicateCol_mulVec_of_mem_probVecSet (empiricalTargetMean γY T) (hγX s₀.1)
    simpa [s, Λ₀, mulVecLin_apply] using h1.trans h2.symm
  have h_lin : Λ.mulVecLin = Λ₀.mulVecLin := by
    ext j i
    have h_mem : (Pi.single j (1 : ℝ) : Fin KX → ℝ) ∈
        Submodule.span ℝ (Set.range fun s : Fin (T₀ - 1) ↦ γX s.1) := by
      rw [h_span]; trivial
    have h_eq : Λ.mulVecLin (Pi.single j 1) = Λ₀.mulVecLin (Pi.single j 1) :=
      Submodule.span_induction h_on_gen (by simp)
        (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
        (fun c x _ hx ↦ by simp [map_smul, hx]) h_mem
    exact congr_fun h_eq i
  ext i j
  have hij := congr_fun (LinearMap.congr_fun h_lin (Pi.single j 1)) i
  simpa only [mulVecLin_apply, mulVec_single_one, col_apply] using hij

/-- **Repaired asymptotic convergence**: if `γX` spans `Fin KX → ℝ` on `[0, T₀ - 1)` (`2 ≤ T₀`),
`fullCesaroMean γY → μY`, and `Λ T` minimizes SPA II under the constant-column loss-equality
condition for all `T ≥ T₀`, then `Λ T → Matrix.replicateCol (Fin KX) μY` as `T → ∞`. -/
theorem tendsto_spaTwoMinimizer_replicateCol_of_span_eq_top {KX KY : ℕ}
    {γX : ℕ → Fin KX → ℝ} {γY : ℕ → Fin KY → ℝ} {T₀ : ℕ}
    (hT₀ : 2 ≤ T₀)
    (h_span : Submodule.span ℝ (Set.range fun s : Fin (T₀ - 1) ↦ γX s.1) = ⊤)
    (hγX : ∀ t, γX t ∈ TauCeti.probVecSet KX)
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY)
    {μY : Fin KY → ℝ} (h_cesaro : Tendsto (fullCesaroMean γY) atTop (𝓝 μY))
    {Λ : ℕ → Matrix (Fin KY) (Fin KX) ℝ}
    (h_min : ∀ T ≥ T₀,
      (⨅ M : ↑(colStochasticSet (Fin KY) (Fin KX)),
          spaTwoLoss (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) M.1) =
        ⨅ v : Fin KY → ℝ, ‖lagTargetMatrix γY 1 T - Matrix.replicateCol (Fin (T - 1)) v‖)
    (hΛ : ∀ T ≥ T₀,
      IsSPATwoMinimizer (lagTargetMatrix γY 1 T) (lagSourceMatrix γX 1 T) (Λ T)) :
    Tendsto Λ atTop (𝓝 (Matrix.replicateCol (Fin KX) μY)) := by
  have h_emp : Tendsto (empiricalTargetMean γY) atTop (𝓝 μY) :=
    (tendsto_fullCesaroMean_iff_empiricalTargetMean hγY μY).mp h_cesaro
  have h_rep : Tendsto (fun T ↦ Matrix.replicateCol (Fin KX) (empiricalTargetMean γY T))
      atTop (𝓝 (Matrix.replicateCol (Fin KX) μY)) :=
    (continuous_id.matrix_replicateCol (ι := Fin KX)).tendsto μY |>.comp h_emp
  refine h_rep.congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with T hTT₀
  exact (eq_replicateCol_of_isSPATwoMinimizer_of_span_eq_top hT₀ hTT₀ h_span hγX hγY
    (h_min T hTT₀) (hΛ T hTT₀)).symm

end PropositionA1

/-! ### 4. Measure-theoretic independence and population risk optimality -/

section PopulationRisk

/-- Coordinatewise expectation `i ↦ ∫ ω, γY ω i ∂P` of a barycentric random vector `γY`. -/
noncomputable def expectedBarycentricVec {Ω : Type*} [MeasurableSpace Ω] {KY : ℕ}
    (P : Measure Ω) (γY : Ω → Fin KY → ℝ) : Fin KY → ℝ :=
  fun i ↦ ∫ ω, γY ω i ∂P

/-- Definitional expansion of `Matrix.expectedBarycentricVec`. -/
theorem expectedBarycentricVec_def {Ω : Type*} [MeasurableSpace Ω] {KY : ℕ}
    (P : Measure Ω) (γY : Ω → Fin KY → ℝ) :
    expectedBarycentricVec P γY = fun i ↦ ∫ ω, γY ω i ∂P := rfl

@[simp, grind =]
theorem expectedBarycentricVec_apply {Ω : Type*} [MeasurableSpace Ω] {KY : ℕ}
    (P : Measure Ω) (γY : Ω → Fin KY → ℝ) (i : Fin KY) :
    expectedBarycentricVec P γY i = ∫ ω, γY ω i ∂P := rfl

private lemma integrable_coord_of_mem_probVecSet {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : Ω → Fin K → ℝ}
    (h_meas : Measurable γ) (h_prob : ∀ ω, γ ω ∈ TauCeti.probVecSet K) (i : Fin K) :
    Integrable (fun ω ↦ γ ω i) P := by
  refine Integrable.of_mem_Icc 0 1 (((measurable_pi_apply i).comp h_meas).aemeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hω := TauCeti.mem_probVecSet_iff.mp (h_prob ω)
  exact ⟨hω.1 i, (Finset.single_le_sum (fun j _ ↦ hω.1 j) (Finset.mem_univ i)).trans_eq hω.2⟩

/-- For a measurable simplex-valued random vector `γY` on a probability space `(Ω, P)`,
`Matrix.expectedBarycentricVec P γY` belongs to `TauCeti.probVecSet KY`. -/
theorem expectedBarycentricVec_mem_probVecSet {Ω : Type*} [MeasurableSpace Ω] {KY : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {γY : Ω → Fin KY → ℝ}
    (hY_meas : Measurable γY) (hγY : ∀ ω, γY ω ∈ TauCeti.probVecSet KY) :
    expectedBarycentricVec P γY ∈ TauCeti.probVecSet KY := by
  rw [TauCeti.mem_probVecSet_iff]
  refine ⟨fun i ↦ integral_nonneg fun ω ↦ (TauCeti.mem_probVecSet_iff.mp (hγY ω)).1 i, ?_⟩
  simp_rw [expectedBarycentricVec_apply]
  rw [← integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_coord_of_mem_probVecSet hY_meas hγY i)]
  have hsum : (fun ω ↦ ∑ i : Fin KY, γY ω i) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ (TauCeti.mem_probVecSet_iff.mp (hγY ω)).2
  simp [hsum]

/-- **Population `L²(P)` Pythagorean risk identity under independence**: when `γX` and `γY` are
independent simplex-valued random vectors on `(Ω, P)`, the expected squared Euclidean prediction
error of any `Λ` decomposes into the irreducible variance around `expectedBarycentricVec P γY` plus
`∫ ω, ‖(Λ - replicateCol (expectedBarycentricVec P γY)) *ᵥ γX ω‖₂² ∂P`. -/
theorem integral_norm_sub_mulVec_sq_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {KX KY : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {γX : Ω → Fin KX → ℝ} {γY : Ω → Fin KY → ℝ}
    (hX_meas : Measurable γX) (hY_meas : Measurable γY)
    (h_indep : γX ⟂ᵢ[P] γY)
    (hγX : ∀ ω, γX ω ∈ TauCeti.probVecSet KX)
    (hγY : ∀ ω, γY ω ∈ TauCeti.probVecSet KY)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    (∫ ω, ‖WithLp.toLp 2 (γY ω - Λ *ᵥ γX ω)‖ ^ 2 ∂P) =
      (∫ ω, ‖WithLp.toLp 2 (γY ω - expectedBarycentricVec P γY)‖ ^ 2 ∂P) +
        ∫ ω, ‖WithLp.toLp 2
          ((Λ - Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY)) *ᵥ γX ω)‖ ^ 2 ∂P := by
  let μY := expectedBarycentricVec P γY
  let Δ := Λ - Matrix.replicateCol (Fin KX) μY
  have hΔ_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (ω : Ω) (i : Fin KY), |(Δ *ᵥ γX ω) i| ≤ B := by
    refine ⟨∑ i : Fin KY, ∑ j : Fin KX, |Δ i j|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun ω i ↦ ?_⟩
    have hω := TauCeti.mem_probVecSet_iff.mp (hγX ω)
    have h1 : |(Δ *ᵥ γX ω) i| ≤ ∑ j : Fin KX, |Δ i j| := by
      rw [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hj_le : γX ω j ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ hω.1 k) (Finset.mem_univ j)).trans_eq hω.2
      rw [abs_mul, abs_of_nonneg (hω.1 j)]
      exact mul_le_of_le_one_right (abs_nonneg _) hj_le
    exact h1.trans (Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin KX, |Δ i' j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨B, hB0, hB⟩ := hΔ_bound
  have hY_abs : ∀ (ω : Ω) (i : Fin KY), |γY ω i - μY i| ≤ 1 := by
    intro ω i
    have hω := TauCeti.mem_probVecSet_iff.mp (hγY ω)
    have hμ := TauCeti.mem_probVecSet_iff.mp
      (expectedBarycentricVec_mem_probVecSet P hY_meas hγY)
    have hω1 : γY ω i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hω.1 j) (Finset.mem_univ i)).trans_eq hω.2
    have hμ1 : μY i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hμ.1 j) (Finset.mem_univ i)).trans_eq hμ.2
    exact abs_le.mpr ⟨by linarith [hω.1 i], by linarith [hμ.1 i]⟩
  have hY_sq_int : ∀ i : Fin KY, Integrable (fun ω ↦ (γY ω i - μY i) ^ 2) P := fun i ↦
    Integrable.of_mem_Icc 0 1
      ((((measurable_pi_apply i).comp hY_meas).sub measurable_const).pow_const 2).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨sq_nonneg _,
        by nlinarith [hY_abs ω i, sq_abs (γY ω i - μY i), abs_nonneg (γY ω i - μY i)]⟩)
  have hΔ_meas : ∀ i : Fin KY, Measurable fun x : Fin KX → ℝ ↦ (Δ *ᵥ x) i :=
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hΔ_sq_int : ∀ i : Fin KY, Integrable (fun ω ↦ ((Δ *ᵥ γX ω) i) ^ 2) P := fun i ↦
    Integrable.of_mem_Icc 0 (B ^ 2) (((hΔ_meas i).comp hX_meas).pow_const 2).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨sq_nonneg _,
        sq_le_sq.mpr (by simpa [abs_of_nonneg hB0] using hB ω i)⟩)
  have hcross_int : ∀ i : Fin KY, Integrable (fun ω ↦ (γY ω i - μY i) * (Δ *ᵥ γX ω) i) P :=
    fun i ↦ Integrable.of_mem_Icc (-B) B
      ((((measurable_pi_apply i).comp hY_meas).sub measurable_const).mul
        ((hΔ_meas i).comp hX_meas)).aemeasurable
      (Eventually.of_forall fun ω ↦ abs_le.mp (by
        rw [abs_mul]
        exact (mul_le_mul (hY_abs ω i) (hB ω i) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)))
  have h_ptwise : ∀ ω : Ω, ‖WithLp.toLp 2 (γY ω - Λ *ᵥ γX ω)‖ ^ 2 =
      (∑ i : Fin KY, (γY ω i - μY i) ^ 2 + ∑ i : Fin KY, ((Δ *ᵥ γX ω) i) ^ 2) -
        ∑ i : Fin KY, 2 * ((γY ω i - μY i) * (Δ *ᵥ γX ω) i) := by
    intro ω
    have hrep := replicateCol_mulVec_of_mem_probVecSet μY (hγX ω)
    have hvec : γY ω - Λ *ᵥ γX ω = (γY ω - μY) - Δ *ᵥ γX ω := by
      ext i
      have hi := congr_fun hrep i
      simp only [Δ, Matrix.sub_mulVec, Pi.sub_apply, hi]; ring
    rw [hvec, EuclideanSpace.real_norm_sq_eq]
    simp only [Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h_ptwise, EuclideanSpace.real_norm_sq_eq, Pi.sub_apply]
  have hint1 : Integrable (fun ω ↦ ∑ i : Fin KY, (γY ω i - μY i) ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hY_sq_int i
  have hint2 : Integrable (fun ω ↦ ∑ i : Fin KY, ((Δ *ᵥ γX ω) i) ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hΔ_sq_int i
  have hint3 : Integrable (fun ω ↦ ∑ i : Fin KY, 2 * ((γY ω i - μY i) * (Δ *ᵥ γX ω) i)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hcross_int i).const_mul 2
  rw [integral_sub (f := fun ω ↦ ∑ i : Fin KY, (γY ω i - μY i) ^ 2 +
        ∑ i : Fin KY, ((Δ *ᵥ γX ω) i) ^ 2)
      (g := fun ω ↦ ∑ i : Fin KY, 2 * ((γY ω i - μY i) * (Δ *ᵥ γX ω) i))
      (hint1.add hint2) hint3,
    integral_add (f := fun ω ↦ ∑ i : Fin KY, (γY ω i - μY i) ^ 2)
      (g := fun ω ↦ ∑ i : Fin KY, ((Δ *ᵥ γX ω) i) ^ 2) hint1 hint2,
    integral_finsetSum Finset.univ fun i _ ↦ (hcross_int i).const_mul 2]
  have hcross_zero : ∀ i : Fin KY, ∫ ω, 2 * ((γY ω i - μY i) * (Δ *ᵥ γX ω) i) ∂P = 0 := by
    intro i
    rw [integral_const_mul]
    let φ : (Fin KY → ℝ) → ℝ := fun y ↦ y i - μY i
    let ψ : (Fin KX → ℝ) → ℝ := fun x ↦ (Δ *ᵥ x) i
    have hφ : Measurable φ := (measurable_pi_apply i).sub measurable_const
    have h_prod : (fun ω ↦ (γY ω i - μY i) * (Δ *ᵥ γX ω) i) = ((φ ∘ γY) * (ψ ∘ γX)) := rfl
    rw [h_prod]
    change 2 * P[(φ ∘ γY) * (ψ ∘ γX)] = 0
    rw [h_indep.symm.integral_comp_mul_comp hY_meas.aemeasurable hX_meas.aemeasurable
      hφ.aestronglyMeasurable (hΔ_meas i).aestronglyMeasurable]
    have hmean0 : P[φ ∘ γY] = 0 := by
      change (∫ ω, (γY ω i - μY i) ∂P) = 0
      rw [integral_sub (integrable_coord_of_mem_probVecSet hY_meas hγY i) (integrable_const _)]
      simp [μY]
    rw [hmean0, zero_mul, mul_zero]
  simp_rw [hcross_zero, Finset.sum_const_zero, sub_zero]
  rfl

/-- Under independence `γX ⟂ᵢ[P] γY`, the constant-column matrix
`Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY)` belongs to
`Matrix.colStochasticSet (Fin KY) (Fin KX)` and globally minimizes the expected squared Euclidean
prediction error over `Matrix.colStochasticSet (Fin KY) (Fin KX)`. -/
theorem integral_norm_sub_replicateCol_expectedBarycentricVec_le {Ω : Type*} [MeasurableSpace Ω]
    {KX KY : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {γX : Ω → Fin KX → ℝ} {γY : Ω → Fin KY → ℝ}
    (hX_meas : Measurable γX) (hY_meas : Measurable γY)
    (h_indep : γX ⟂ᵢ[P] γY)
    (hγX : ∀ ω, γX ω ∈ TauCeti.probVecSet KX)
    (hγY : ∀ ω, γY ω ∈ TauCeti.probVecSet KY) :
    Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY) ∈
        colStochasticSet (Fin KY) (Fin KX) ∧
      ∀ Λ ∈ colStochasticSet (Fin KY) (Fin KX),
        (∫ ω, ‖WithLp.toLp 2 (γY ω -
            Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY) *ᵥ γX ω)‖ ^ 2 ∂P) ≤
          ∫ ω, ‖WithLp.toLp 2 (γY ω - Λ *ᵥ γX ω)‖ ^ 2 ∂P := by
  refine ⟨replicateCol_mem_colStochasticSet_of_mem (Fin KX)
    (expectedBarycentricVec_mem_probVecSet P hY_meas hγY), fun Λ _ ↦ ?_⟩
  rw [integral_norm_sub_mulVec_sq_of_indepFun P hX_meas hY_meas h_indep hγX hγY
    (Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY)),
    integral_norm_sub_mulVec_sq_of_indepFun P hX_meas hY_meas h_indep hγX hγY Λ]
  have hzero : ∫ ω, ‖WithLp.toLp 2 ((Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY) -
      Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY)) *ᵥ γX ω)‖ ^ 2 ∂P = 0 := by simp
  have hnonneg : 0 ≤ ∫ ω, ‖WithLp.toLp 2
      ((Λ - Matrix.replicateCol (Fin KX) (expectedBarycentricVec P γY)) *ᵥ γX ω)‖ ^ 2 ∂P :=
    integral_nonneg (μ := P) fun _ ↦ sq_nonneg _
  linarith

end PopulationRisk

/-! ### 5. Empirical lag cross-covariance vs. SPA II on nonlinear dynamics -/

section NonlinearSeparation

/-- Empirical lag-`1` cross-covariance matrix
`((T - 1) : ℝ)⁻¹ • ∑_{s < T - 1} (X_s - X̄) (Y_{s + 1} - Ȳ)ᵀ`. -/
noncomputable def empiricalLagCrossCov {D E : ℕ}
    (X : ℕ → Fin D → ℝ) (Y : ℕ → Fin E → ℝ) (T : ℕ) : Matrix (Fin D) (Fin E) ℝ :=
  let xMean : Fin D → ℝ := ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ r : Fin (T - 1), X r.1
  let yMean : Fin E → ℝ := ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ r : Fin (T - 1), Y (r.1 + 1)
  ((T - 1 : ℕ) : ℝ)⁻¹ •
    ∑ s : Fin (T - 1), Matrix.vecMulVec (X s.1 - xMean) (Y (s.1 + 1) - yMean)

/-- Definitional expansion of `Matrix.empiricalLagCrossCov`. -/
theorem empiricalLagCrossCov_def {D E : ℕ}
    (X : ℕ → Fin D → ℝ) (Y : ℕ → Fin E → ℝ) (T : ℕ) :
    empiricalLagCrossCov X Y T =
      let xMean : Fin D → ℝ := ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ r : Fin (T - 1), X r.1
      let yMean : Fin E → ℝ := ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ r : Fin (T - 1), Y (r.1 + 1)
      ((T - 1 : ℕ) : ℝ)⁻¹ •
        ∑ s : Fin (T - 1), Matrix.vecMulVec (X s.1 - xMean) (Y (s.1 + 1) - yMean) := rfl

/-- Period-`4` symmetric state trajectory `(-1, 0, 1, 0, …)` in `ℝ¹`. -/
def quadExampleX (t : ℕ) : Fin 1 → ℝ :=
  if t % 4 = 0 then ![-1] else if t % 4 = 2 then ![1] else ![0]

/-- Deterministic quadratic response `Y_0 = 0`, `Y_{t + 1} = (X_t)²` in `ℝ¹`. -/
def quadExampleY : ℕ → Fin 1 → ℝ
  | 0 => ![0]
  | t + 1 => ![(quadExampleX t 0) ^ 2]

/-- Landmark matrix `[-1, 0, 1]` (`1 × 3`) for `Matrix.quadExampleX`. -/
def quadLandmarksX : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then -1 else if j = 2 then 1 else 0

/-- Landmark matrix `[0, 1]` (`1 × 2`) for `Matrix.quadExampleY`. -/
def quadLandmarksY : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ i ↦ if i = 0 then 0 else 1

/-- Lossless barycentric coordinate trajectory of `Matrix.quadExampleX` in `TauCeti.probVecSet 3`.
-/
def quadBaryX (t : ℕ) : Fin 3 → ℝ :=
  if t % 4 = 0 then ![1, 0, 0] else if t % 4 = 2 then ![0, 0, 1] else ![0, 1, 0]

/-- Lossless barycentric coordinate trajectory of `Matrix.quadExampleY` in `TauCeti.probVecSet 2`.
-/
def quadBaryY : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | t + 1 => if t % 2 = 0 then ![0, 1] else ![1, 0]

/-- Exact `2 × 3` column-stochastic SPA II transition matrix `[[0, 1, 0], [1, 0, 1]]` for the
quadratic map `Y_{t + 1} = X_t²`. -/
def quadTransitionMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else (if j = 1 then 0 else 1)

/-- Definitional expansion of `Matrix.quadTransitionMatrix`. -/
theorem quadTransitionMatrix_def :
    quadTransitionMatrix =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 1 else 0)
        else (if j = 1 then 0 else 1) := rfl

@[simp, grind =]
theorem quadTransitionMatrix_apply (i : Fin 2) (j : Fin 3) :
    quadTransitionMatrix i j =
      if i = 0 then (if j = 1 then 1 else 0)
      else (if j = 1 then 0 else 1) := rfl

/-- `Matrix.quadBaryX` and `Matrix.quadBaryY` are lossless probability-simplex representations of
`Matrix.quadExampleX` and `Matrix.quadExampleY` at every time `t : ℕ`. -/
theorem quadBary_lossless (t : ℕ) :
    quadBaryX t ∈ TauCeti.probVecSet 3 ∧ quadLandmarksX *ᵥ quadBaryX t = quadExampleX t ∧
      quadBaryY t ∈ TauCeti.probVecSet 2 ∧ quadLandmarksY *ᵥ quadBaryY t = quadExampleY t := by
  have hX : quadBaryX t ∈ TauCeti.probVecSet 3 ∧
      quadLandmarksX *ᵥ quadBaryX t = quadExampleX t := by
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    all_goals
      rw [TauCeti.mem_probVecSet_iff]
      refine ⟨⟨fun j ↦ ?_, by simp [Fin.sum_univ_three, quadBaryX, h]⟩, ?_⟩
      · fin_cases j <;> simp [quadBaryX, h]
      · ext d; fin_cases d
        simp [mulVec, dotProduct, Fin.sum_univ_three, quadLandmarksX, quadBaryX, quadExampleX, h]
  refine ⟨hX.1, hX.2, ?_⟩
  cases t with
  | zero =>
      rw [TauCeti.mem_probVecSet_iff]
      refine ⟨⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, quadBaryY]⟩, ?_⟩
      · fin_cases i <;> simp [quadBaryY]
      · ext d; fin_cases d
        simp [mulVec, dotProduct, Fin.sum_univ_two, quadLandmarksY, quadBaryY, quadExampleY]
  | succ s =>
      have hmod : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      all_goals
        have h2 : s % 2 = (s % 4) % 2 := (Nat.mod_mod_of_dvd s (by decide : 2 ∣ 4)).symm
        rw [TauCeti.mem_probVecSet_iff]
        refine ⟨⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, quadBaryY, h2, h]⟩, ?_⟩
        · fin_cases i <;> simp [quadBaryY, h2, h]
        · ext d; fin_cases d
          simp [mulVec, dotProduct, Fin.sum_univ_two, quadLandmarksY, quadBaryY, quadExampleY,
            quadExampleX, h2, h]

/-- Despite exact functional dependence `quadExampleY (t + 1) = (quadExampleX t)²`, the empirical
lag-`1` cross-covariance over `T = 5` vanishes identically. -/
theorem empiricalLagCrossCov_quadExample_eq_zero :
    empiricalLagCrossCov quadExampleX quadExampleY 5 = 0 := by
  have hxMean : ((5 - 1 : ℕ) : ℝ)⁻¹ • ∑ r : Fin (5 - 1), quadExampleX r.1 = 0 := by
    ext d; fin_cases d
    simp only [Fin.zero_eta, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ quadExampleX r 0) (5 - 1)]
    norm_num [Finset.sum_range_succ, quadExampleX]
  have hyMean : ((5 - 1 : ℕ) : ℝ)⁻¹ • ∑ r : Fin (5 - 1), quadExampleY (r.1 + 1) = ![1 / 2] := by
    ext d; fin_cases d
    simp only [Fin.zero_eta, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ quadExampleY (r + 1) 0) (5 - 1)]
    norm_num [Finset.sum_range_succ, quadExampleY, quadExampleX]
  rw [empiricalLagCrossCov_def]
  dsimp only
  rw [hxMean, hyMean]
  ext i j
  fin_cases i
  fin_cases j
  simp only [Fin.zero_eta, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, sub_zero, Matrix.cons_val_zero, smul_eq_mul, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun s ↦ quadExampleX s 0 * (quadExampleY (s + 1) 0 - 1 / 2)) (5 - 1)]
  norm_num [Finset.sum_range_succ, quadExampleX, quadExampleY]

/-- `Matrix.quadTransitionMatrix` achieves zero SPA II loss on `(quadBaryY, quadBaryX)` at `T = 5`
and is the *unique* optimal SPA II transition matrix. -/
theorem isSPATwoMinimizer_quad_iff (Λ : Matrix (Fin 2) (Fin 3) ℝ) :
    IsSPATwoMinimizer (lagTargetMatrix quadBaryY 1 5) (lagSourceMatrix quadBaryX 1 5) Λ ↔
      Λ = quadTransitionMatrix := by
  have hQ_mem : quadTransitionMatrix ∈ colStochasticSet (Fin 2) (Fin 3) := by
    rw [mem_colStochasticSet_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [quadTransitionMatrix]
    · fin_cases j <;> simp [Fin.sum_univ_two, quadTransitionMatrix]
  have hQ_zero :
      spaTwoLoss (lagTargetMatrix quadBaryY 1 5) (lagSourceMatrix quadBaryX 1 5)
        quadTransitionMatrix = 0 := by
    rw [spaTwoLoss_lag_eq_zero_iff]
    intro s
    fin_cases s <;> ext i <;> fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, quadTransitionMatrix, quadBaryX, quadBaryY]
  constructor
  · intro hΛ
    have h_le := hΛ.2 quadTransitionMatrix hQ_mem
    rw [hQ_zero] at h_le
    have hΛ_zero : spaTwoLoss (lagTargetMatrix quadBaryY 1 5) (lagSourceMatrix quadBaryX 1 5) Λ =
        0 := le_antisymm h_le (spaTwoLoss_nonneg _ _ _)
    have h_prop := (spaTwoLoss_lag_eq_zero_iff quadBaryY quadBaryX 1 5 Λ).mp hΛ_zero
    ext i j
    fin_cases j
    · have h0 := congr_fun (h_prop 0) i
      fin_cases i <;>
        simpa [mulVec, dotProduct, Fin.sum_univ_three, quadBaryX, quadBaryY,
          quadTransitionMatrix] using h0.symm
    · have h1 := congr_fun (h_prop 1) i
      fin_cases i <;>
        simpa [mulVec, dotProduct, Fin.sum_univ_three, quadBaryX, quadBaryY,
          quadTransitionMatrix] using h1.symm
    · have h2 := congr_fun (h_prop 2) i
      fin_cases i <;>
        simpa [mulVec, dotProduct, Fin.sum_univ_three, quadBaryX, quadBaryY,
          quadTransitionMatrix] using h2.symm
  · rintro rfl
    rw [isSPATwoMinimizer_iff]
    exact ⟨hQ_mem, fun _ _ ↦ hQ_zero ▸ spaTwoLoss_nonneg _ _ _⟩

/-- `Matrix.quadTransitionMatrix` has distinct columns (`col 0 ≠ col 1`) and nuclear norm strictly
exceeding the uninformative `2 × 3` constant-column baseline `√(3 / 2)`. -/
theorem sqrt_three_div_two_lt_nuclearNorm_quad :
    quadTransitionMatrix.col 0 ≠ quadTransitionMatrix.col 1 ∧
      Real.sqrt ((3 : ℝ) / 2) < nuclearNorm quadTransitionMatrix := by
  refine ⟨fun h ↦ by have h0 := congr_fun h 0; simp [quadTransitionMatrix] at h0, ?_⟩
  have h_frob_sq : ‖quadTransitionMatrix‖ ^ 2 = 3 := by
    rw [frobenius_sq_eq]
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, quadTransitionMatrix]
  have h_frob : ‖quadTransitionMatrix‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg quadTransitionMatrix), h_frob_sq]
  exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_le
    (h_frob ▸ frobenius_norm_le_nuclearNorm quadTransitionMatrix)

end NonlinearSeparation

end Papers.arxiv_2203_05993
