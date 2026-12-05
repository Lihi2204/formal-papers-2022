module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Yuguang Fang, Haixia Zhang,
   Shuaishuai Guo, Dongfeng Yuan, "Cooperative Beamforming Design for Multiple RIS-Assisted
   Communication Systems", arXiv:2209.15156 (v1), https://arxiv.org/abs/2209.15156. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15156.ChannelModel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Fractional Programming Transforms and Active Beamforming Optimization

Formalizes the Lagrangian dual transform, closed-form auxiliary variable update `α_k^{op} = γ_k`
(Proposition 1), complex quadratic transform for the BS active beamforming subproblem `(P2.1a)` /
`(P2.1b)`, regularized channel Gram matrix, closed-form active beamformer `w_k^{op}(λ)` and
auxiliary variable `ξ_k^{op}`, exact KKT optimality, and existence and uniqueness of the power
multiplier `λ^{op}` in the active-constraint regime (Proposition 2 and Appendix A) from Section III
of `arXiv:2209.15156v1`.

## Main declarations

- `lagrangianDualScalar_hasDerivAt`, `lagrangianDualScalar_le_log`,
  `lagrangianDualScalar_lt_log_of_ne`, `lagrangianDualScalar_eq_log_iff`: Scalar concavity,
  derivative formula, and unique maximization of `log(1 + α) - α + (1 + α) γ / (1 + γ)`.
- `optimalAlpha`, `lagrangianDualObj_le_sumRateObj`, `lagrangianDualObj_optimalAlpha_eq_sumRateObj`,
  `prop1_optimalAlpha_maximizes`, `prop1_optimalAlpha_unique`: Closed-form optimal `α^{op}` and
  equivalence between `(P1)` and `(P2)` (Proposition 1).
- `complexQuadTransform_eq`, `complexQuadTransform_le`, `complexQuadTransform_eq_iff`: Scalar
  complex quadratic transform identity and maximization.
- `weightedSinrSumObj`, `quadTransformActiveObj`, `optimalXi`,
  `quadTransformActiveObj_le_weightedSinrSumObj`, `quadTransformActiveObj_optimalXi_eq`,
  `prop2_optimalXi_maximizes`: Weighted SINR sum `(P2.1a)` and quadratic transform `(P2.1b)`.
- `beamformingGramMatrix`, `optimalBeamformer`, `activeBeamformingLagrangian`: Regularized Gram
  matrix, closed-form active beamformer `w_k^{op}(λ)`, and Lagrangian `f_{2.1b}^{(L)}`.
- `prop2_optimalBeamformer_stationarity_of_isUnit`, `prop2_optimalBeamformer_stationarity`,
  `prop2_optimalBeamformer_maximizes_lagrangian`, `prop2_optimalBeamformer_kkt_optimal`,
  `prop2_existsUnique_multiplier_of_active`, `optimalMultiplier`,
  `optimalBeamformer_optimalMultiplier_isPowerFeasible`, `prop2_optimalBeamformer_globally_optimal`,
  `step2_update_increases_lagrangianDualObj`: KKT optimality, totalized optimal multiplier `λ^{op}`,
  global optimality in `(P2.1b)`, and monotonic improvement of `f₂` (Proposition 2 & Appendix A).

## Source correspondence

- `arXiv:2209.15156v1`, Section III.a–b, Section III.1–2 (Proposition 1, subproblems `(P2.1)`,
  `(P2.1a)`, `(P2.1b)`, and Proposition 2), and Appendix A.
-/

public section

namespace Papers.arxiv_2209_15156

open scoped BigOperators Matrix Topology ComplexOrder

/-! ### Section III.a & III.1: Lagrangian Dual Transform and Proposition 1 -/

/-- Derivative of the scalar Lagrangian dual surrogate `a ↦ log(1 + a) - a + (1 + a) γ / (1 + γ)`
for `a > -1`. -/
theorem lagrangianDualScalar_hasDerivAt (γ α : ℝ) (hγ : -1 < γ) (hα : -1 < α) :
    HasDerivAt (fun a ↦ Real.log (1 + a) - a + (1 + a) * γ / (1 + γ))
      ((γ - α) / ((1 + γ) * (1 + α))) α := by
  have h1α : 1 + α ≠ 0 := by linarith
  have h1γ : 1 + γ ≠ 0 := by linarith
  have hd_add : HasDerivAt (fun a ↦ 1 + a) 1 α := (hasDerivAt_id α).const_add 1
  have hd_log : HasDerivAt (fun a ↦ Real.log (1 + a)) (1 / (1 + α)) α :=
    hd_add.log h1α
  have hd_lin : HasDerivAt (fun a ↦ (1 + a) * γ / (1 + γ)) (1 * γ / (1 + γ)) α :=
    (hd_add.mul_const γ).div_const (1 + γ)
  have hd : HasDerivAt (fun a ↦ Real.log (1 + a) - a + (1 + a) * γ / (1 + γ))
      (1 / (1 + α) - 1 + 1 * γ / (1 + γ)) α :=
    ((hd_log.sub (hasDerivAt_id α)).add hd_lin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hval : 1 / (1 + α) - 1 + 1 * γ / (1 + γ) = (γ - α) / ((1 + γ) * (1 + α)) := by
    field_simp [h1α, h1γ]
    ring
  rwa [hval] at hd

/-- Scalar Lagrangian dual inequality: for `γ ≥ 0` and `α > -1`,
`log(1 + α) - α + (1 + α) γ / (1 + γ) ≤ log(1 + γ)`. -/
theorem lagrangianDualScalar_le_log {γ α : ℝ} (hγ : 0 ≤ γ) (hα : -1 < α) :
    Real.log (1 + α) - α + (1 + α) * γ / (1 + γ) ≤ Real.log (1 + γ) := by
  have h1α : 0 < 1 + α := by linarith
  have h1γ : 0 < 1 + γ := by linarith
  have hquot_pos : 0 < (1 + α) / (1 + γ) := div_pos h1α h1γ
  have hlog := Real.log_le_sub_one_of_pos hquot_pos
  rw [Real.log_div (ne_of_gt h1α) (ne_of_gt h1γ)] at hlog
  have hsub : (1 + α) / (1 + γ) - 1 = α - (1 + α) * γ / (1 + γ) := by
    field_simp [ne_of_gt h1γ]
    ring
  linarith

/-- Strict scalar Lagrangian dual inequality when `α ≠ γ`. -/
theorem lagrangianDualScalar_lt_log_of_ne {γ α : ℝ} (hγ : 0 ≤ γ) (hα : -1 < α) (hne : α ≠ γ) :
    Real.log (1 + α) - α + (1 + α) * γ / (1 + γ) < Real.log (1 + γ) := by
  have h1α : 0 < 1 + α := by linarith
  have h1γ : 0 < 1 + γ := by linarith
  have hquot_pos : 0 < (1 + α) / (1 + γ) := div_pos h1α h1γ
  have hquot_ne : (1 + α) / (1 + γ) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (ne_of_gt h1γ)] at h
    exact hne (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos hquot_pos hquot_ne
  rw [Real.log_div (ne_of_gt h1α) (ne_of_gt h1γ)] at hlog
  have hsub : (1 + α) / (1 + γ) - 1 = α - (1 + α) * γ / (1 + γ) := by
    field_simp [ne_of_gt h1γ]
    ring
  linarith

/-- Equality characterization for the scalar Lagrangian dual transform:
`log(1 + α) - α + (1 + α) γ / (1 + γ) = log(1 + γ)` iff `α = γ`. -/
theorem lagrangianDualScalar_eq_log_iff {γ α : ℝ} (hγ : 0 ≤ γ) (hα : -1 < α) :
    Real.log (1 + α) - α + (1 + α) * γ / (1 + γ) = Real.log (1 + γ) ↔ α = γ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact ne_of_lt (lagrangianDualScalar_lt_log_of_ne hγ hα hne) heq
  · subst h
    have h1α : 1 + α ≠ 0 := by linarith
    have hsimp : -α + (1 + α) * α / (1 + α) = 0 := by
      field_simp [h1α]
      ring
    linarith

/-- Closed-form optimal auxiliary vector `α_k^{op} = γ_k` for problem `(P2)` (Proposition 1). -/
noncomputable def optimalAlpha (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) : Fin sys.numUsers → ℝ :=
  fun k ↦ userSinr sys φ W k

theorem optimalAlpha_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) :
    optimalAlpha sys φ W = fun k ↦ userSinr sys φ W k := by
  unfold optimalAlpha
  rfl

@[simp]
theorem optimalAlpha_apply (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    optimalAlpha sys φ W k = userSinr sys φ W k := by
  unfold optimalAlpha
  rfl

theorem optimalAlpha_nonneg (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    0 ≤ optimalAlpha sys φ W k := by
  rw [optimalAlpha_apply]
  exact userSinr_nonneg sys φ W k

/-- The Lagrangian dual objective `f₂(α, W, φ)` is bounded above by the sum-rate objective
`f(W, φ)` for all `α` with `α_k > -1`. -/
theorem lagrangianDualObj_le_sumRateObj (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (hα : ∀ k, -1 < α k) :
    lagrangianDualObj sys α φ W ≤ sumRateObj sys φ W := by
  rw [lagrangianDualObj_def, sumRateObj_def]
  exact Finset.sum_le_sum fun k _ ↦
    lagrangianDualScalar_le_log (userSinr_nonneg sys φ W k) (hα k)

/-- Evaluating `f₂` at `α^{op}` recovers the original sum-rate objective `f(W, φ)`. -/
theorem lagrangianDualObj_optimalAlpha_eq_sumRateObj (sys : MultiRISSystem)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    lagrangianDualObj sys (optimalAlpha sys φ W) φ W = sumRateObj sys φ W := by
  rw [lagrangianDualObj_def, sumRateObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [optimalAlpha_apply]
  have hγ := userSinr_nonneg sys φ W k
  exact (lagrangianDualScalar_eq_log_iff hγ (by linarith)).mpr rfl

/-- Proposition 1 (maximization): `α^{op} = γ` maximizes `f₂(α, W, φ)` over all nonnegative
auxiliary vectors `α_k ≥ 0`. -/
theorem prop1_optimalAlpha_maximizes (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (hα : ∀ k, 0 ≤ α k) :
    lagrangianDualObj sys α φ W ≤ lagrangianDualObj sys (optimalAlpha sys φ W) φ W := by
  rw [lagrangianDualObj_optimalAlpha_eq_sumRateObj]
  exact lagrangianDualObj_le_sumRateObj sys α φ W fun k ↦ by linarith [hα k]

/-- Proposition 1 (uniqueness): `α^{op} = γ` is the unique nonnegative vector achieving
`f₂(α, W, φ) = f(W, φ)`. -/
theorem prop1_optimalAlpha_unique (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (hα : ∀ k, 0 ≤ α k)
    (heq : lagrangianDualObj sys α φ W = sumRateObj sys φ W) :
    α = optimalAlpha sys φ W := by
  funext k
  rw [optimalAlpha_apply]
  rw [lagrangianDualObj_def, sumRateObj_def] at heq
  have hle : ∀ i ∈ Finset.univ,
      Real.log (1 + α i) - α i + (1 + α i) * userSinr sys φ W i / (1 + userSinr sys φ W i) ≤
        Real.log (1 + userSinr sys φ W i) := fun i _ ↦
    lagrangianDualScalar_le_log (userSinr_nonneg sys φ W i) (by linarith [hα i])
  have hk_eq := (Finset.sum_eq_sum_iff_of_le hle).mp heq k (Finset.mem_univ k)
  exact (lagrangianDualScalar_eq_log_iff (userSinr_nonneg sys φ W k) (by linarith [hα k])).mp hk_eq

/-! ### Section III.b & III.2: Complex Quadratic Transform and Active Beamforming `(P2.1)` -/

/-- Scalar complex quadratic transform identity completing the square:
`2 Re(ξ^* A) - |ξ|² B = |A|² / B - B |ξ - A / B|²` for `B > 0`. -/
theorem complexQuadTransform_eq (A ξ : ℂ) {B : ℝ} (hB : 0 < B) :
    2 * (star ξ * A).re - ‖ξ‖ ^ 2 * B = ‖A‖ ^ 2 / B - B * ‖ξ - A / (B : ℂ)‖ ^ 2 := by
  have hB_ne : B ≠ 0 := ne_of_gt hB
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  field_simp [hB_ne]
  ring

/-- Scalar complex quadratic transform upper bound: `2 Re(ξ^* A) - |ξ|² B ≤ |A|² / B` for `B > 0`.
-/
theorem complexQuadTransform_le (A ξ : ℂ) {B : ℝ} (hB : 0 < B) :
    2 * (star ξ * A).re - ‖ξ‖ ^ 2 * B ≤ ‖A‖ ^ 2 / B := by
  rw [complexQuadTransform_eq A ξ hB]
  have hnonneg : 0 ≤ B * ‖ξ - A / (B : ℂ)‖ ^ 2 := mul_nonneg (le_of_lt hB) (sq_nonneg _)
  linarith

/-- Equality holds in the scalar complex quadratic transform iff `ξ = A / B`. -/
theorem complexQuadTransform_eq_iff (A ξ : ℂ) {B : ℝ} (hB : 0 < B) :
    2 * (star ξ * A).re - ‖ξ‖ ^ 2 * B = ‖A‖ ^ 2 / B ↔ ξ = A / (B : ℂ) := by
  rw [complexQuadTransform_eq A ξ hB]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hzero : B * ‖ξ - A / (B : ℂ)‖ ^ 2 = 0 := by linarith
  have hsq : ‖ξ - A / (B : ℂ)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hB)
  have hnorm : ‖ξ - A / (B : ℂ)‖ = 0 := sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Weighted SINR sum objective `f_{2.1a}(W) = ∑_{k=1}^K (1 + α_k) γ_k / (1 + γ_k)` of subproblems
`(P2.1)` and `(P2.1a)`. -/
noncomputable def weightedSinrSumObj (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) : ℝ :=
  ∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k)

theorem weightedSinrSumObj_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    weightedSinrSumObj sys α φ W =
      ∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k) := by
  unfold weightedSinrSumObj
  rfl

/-- Decomposition of `f₂(α, W, φ)` into the `(W, φ)`-independent term `∑_k (log(1 + α_k) - α_k)`
plus the weighted SINR sum `weightedSinrSumObj`. -/
theorem lagrangianDualObj_eq_add_weightedSinrSumObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    lagrangianDualObj sys α φ W =
      (∑ k : Fin sys.numUsers, (Real.log (1 + α k) - α k)) + weightedSinrSumObj sys α φ W := by
  rw [lagrangianDualObj_def, weightedSinrSumObj_def, ← Finset.sum_add_distrib]

/-- Explicit ratio form `(1 + α_k) |h_k^H w_k|² / (∑_i |h_k^H w_i|² + σ₀²)` of the weighted SINR
sum objective in `(P2.1a)`. -/
theorem weightedSinrSumObj_eq_signal_div_total (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    weightedSinrSumObj sys α φ W =
      ∑ k : Fin sys.numUsers,
        (1 + α k) * signalPower sys φ W k k / totalReceivedPowerPlusNoise sys φ W k := by
  rw [weightedSinrSumObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_assoc, userSinr_div_one_add_userSinr_eq, mul_div_assoc]

/-- Quadratic-transform objective `f_{2.1b}(W, ξ)` for active beamforming optimization `(P2.1b)`:
`∑_{k=1}^K (2 √(1 + α_k) Re(ξ_k^* h_k^H w_k) - |ξ_k|² (∑_{i=1}^K |h_k^H w_i|² + σ₀²))`. -/
noncomputable def quadTransformActiveObj (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ξ : Fin sys.numUsers → ℂ) : ℝ :=
  ∑ k : Fin sys.numUsers,
    (2 * Real.sqrt (1 + α k) *
      (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re -
      ‖ξ k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k)

theorem quadTransformActiveObj_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ξ : Fin sys.numUsers → ℂ) :
    quadTransformActiveObj sys α φ W ξ =
      ∑ k : Fin sys.numUsers,
        (2 * Real.sqrt (1 + α k) *
          (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re -
          ‖ξ k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k) := by
  unfold quadTransformActiveObj
  rfl

/-- Closed-form optimal complex auxiliary variable
`ξ_k^{op} = √(1 + α_k) h_k^H w_k / (∑_{i=1}^K |h_k^H w_i|² + σ₀²)` in Proposition 2. -/
noncomputable def optimalXi (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) : Fin sys.numUsers → ℂ :=
  fun k ↦
    ((Real.sqrt (1 + α k) : ℂ) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) /
      (totalReceivedPowerPlusNoise sys φ W k : ℂ)

theorem optimalXi_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    optimalXi sys α φ W = fun k ↦
      ((Real.sqrt (1 + α k) : ℂ) *
        (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) /
        (totalReceivedPowerPlusNoise sys φ W k : ℂ) := by
  unfold optimalXi
  rfl

@[simp]
theorem optimalXi_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    optimalXi sys α φ W k =
      ((Real.sqrt (1 + α k) : ℂ) *
        (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) /
        (totalReceivedPowerPlusNoise sys φ W k : ℂ) := by
  unfold optimalXi
  rfl

private lemma activeQuadSummand_eq (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (k : Fin sys.numUsers) :
    2 * Real.sqrt (1 + α k) *
        (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re -
        ‖ξ k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k =
      2 * (star (ξ k) *
        ((Real.sqrt (1 + α k) : ℂ) *
          (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m))).re -
        ‖ξ k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k := by
  have hre :
      (star (ξ k) *
          ((Real.sqrt (1 + α k) : ℂ) *
            (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m))).re =
        Real.sqrt (1 + α k) *
          (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re := by
    have hmul :
        star (ξ k) *
            ((Real.sqrt (1 + α k) : ℂ) *
              (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) =
          (Real.sqrt (1 + α k) : ℂ) *
            (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) := by
      ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hre]
  ring

private lemma norm_sq_scaled_signal_eq (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (k : Fin sys.numUsers)
    (hαk : -1 ≤ α k) :
    ‖(Real.sqrt (1 + α k) : ℂ) *
        (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)‖ ^ 2 =
      (1 + α k) * signalPower sys φ W k k := by
  have h1α : 0 ≤ 1 + α k := by linarith
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1α,
    signalPower_def]

/-- The quadratic-transform objective `f_{2.1b}(W, ξ)` is bounded above by `f_{2.1a}(W)` for all
`ξ` whenever `α_k ≥ -1`. -/
theorem quadTransformActiveObj_le_weightedSinrSumObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ξ : Fin sys.numUsers → ℂ) (hα : ∀ k, -1 ≤ α k) :
    quadTransformActiveObj sys α φ W ξ ≤ weightedSinrSumObj sys α φ W := by
  rw [quadTransformActiveObj_def, weightedSinrSumObj_eq_signal_div_total]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [activeQuadSummand_eq, ← norm_sq_scaled_signal_eq sys α φ W k (hα k)]
  exact complexQuadTransform_le _ (ξ k) (totalReceivedPowerPlusNoise_pos sys φ W k)

/-- Evaluating `f_{2.1b}(W, ξ)` at `ξ = optimalXi` recovers `f_{2.1a}(W)` whenever `α_k ≥ -1`. -/
theorem quadTransformActiveObj_optimalXi_eq (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (hα : ∀ k, -1 ≤ α k) :
    quadTransformActiveObj sys α φ W (optimalXi sys α φ W) = weightedSinrSumObj sys α φ W := by
  rw [quadTransformActiveObj_def, weightedSinrSumObj_eq_signal_div_total]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [activeQuadSummand_eq, ← norm_sq_scaled_signal_eq sys α φ W k (hα k)]
  exact (complexQuadTransform_eq_iff _ _ (totalReceivedPowerPlusNoise_pos sys φ W k)).mpr
    (optimalXi_apply sys α φ W k)

/-- Proposition 2 (maximization in `ξ`): for fixed `(α, φ, W)`, `optimalXi` uniquely maximizes
`quadTransformActiveObj sys α φ W` over all `ξ : Fin sys.numUsers → ℂ`. -/
theorem prop2_optimalXi_maximizes (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ξ : Fin sys.numUsers → ℂ) :
    quadTransformActiveObj sys α φ W ξ ≤
      quadTransformActiveObj sys α φ W (optimalXi sys α φ W) := by
  rw [quadTransformActiveObj_def, quadTransformActiveObj_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [activeQuadSummand_eq, activeQuadSummand_eq]
  have hB := totalReceivedPowerPlusNoise_pos sys φ W k
  have heq := (complexQuadTransform_eq_iff
    ((Real.sqrt (1 + α k) : ℂ) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m))
    (optimalXi sys α φ W k) hB).mpr (optimalXi_apply sys α φ W k)
  rw [heq]
  exact complexQuadTransform_le _ (ξ k) hB

/-! ### Regularized Channel Gram Matrix and Closed-Form Beamformer (Proposition 2 & Appendix A) -/

/-- Regularized channel Gram matrix `∑_{i=1}^K |ξ_i|² h_i h_i^H + λ I_M` in Proposition 2. -/
noncomputable def beamformingGramMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) :
    Matrix (Fin sys.numAntennas) (Fin sys.numAntennas) ℂ :=
  (∑ i : Fin sys.numUsers,
    (‖ξ i‖ ^ 2 : ℂ) • Matrix.vecMulVec (equivChannelVec sys φ i) (equivChannelRow sys φ i)) +
    (lam : ℂ) • (1 : Matrix (Fin sys.numAntennas) (Fin sys.numAntennas) ℂ)

theorem beamformingGramMatrix_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) :
    beamformingGramMatrix sys φ ξ lam =
      (∑ i : Fin sys.numUsers,
        (‖ξ i‖ ^ 2 : ℂ) • Matrix.vecMulVec (equivChannelVec sys φ i) (equivChannelRow sys φ i)) +
        (lam : ℂ) • (1 : Matrix (Fin sys.numAntennas) (Fin sys.numAntennas) ℂ) := by
  unfold beamformingGramMatrix
  rfl

private lemma equivChannelRow_eq_star_vec (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (i : Fin sys.numUsers) :
    equivChannelRow sys φ i = star (equivChannelVec sys φ i) := by
  rw [equivChannelVec_def, star_star]

private lemma gramSummand_posSemidef (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) :
    (∑ i : Fin sys.numUsers,
      (‖ξ i‖ ^ 2 : ℂ) •
        Matrix.vecMulVec (equivChannelVec sys φ i) (equivChannelRow sys φ i)).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  rw [equivChannelRow_eq_star_vec]
  have hpsd := Matrix.posSemidef_vecMulVec_self_star (equivChannelVec sys φ i)
  have hnonneg : (0 : ℂ) ≤ (‖ξ i‖ ^ 2 : ℂ) := by exact_mod_cast sq_nonneg ‖ξ i‖
  exact hpsd.smul hnonneg

/-- The regularized channel Gram matrix is Hermitian for every real multiplier `λ`. -/
theorem beamformingGramMatrix_isHermitian (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) :
    (beamformingGramMatrix sys φ ξ lam).IsHermitian := by
  rw [beamformingGramMatrix_def]
  refine (gramSummand_posSemidef sys φ ξ).isHermitian.add ?_
  ext p q
  by_cases hpq : p = q <;> simp [hpq, eq_comm]

/-- The regularized channel Gram matrix is positive semidefinite for `λ ≥ 0`. -/
theorem beamformingGramMatrix_posSemidef (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (beamformingGramMatrix sys φ ξ lam).PosSemidef := by
  rw [beamformingGramMatrix_def]
  have hlamC : (0 : ℂ) ≤ (lam : ℂ) := by exact_mod_cast hlam
  exact (gramSummand_posSemidef sys φ ξ).add (Matrix.PosSemidef.one.smul hlamC)

/-- The regularized channel Gram matrix is strictly positive definite for `λ > 0`. -/
theorem beamformingGramMatrix_posDef (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    (beamformingGramMatrix sys φ ξ lam).PosDef := by
  rw [beamformingGramMatrix_def]
  have hlamC : (0 : ℂ) < (lam : ℂ) := by exact_mod_cast hlam
  exact Matrix.PosDef.posSemidef_add (gramSummand_posSemidef sys φ ξ)
    (Matrix.PosDef.one.smul hlamC)

/-- The regularized channel Gram matrix is invertible (`IsUnit`) for every `λ > 0`. -/
theorem isUnit_beamformingGramMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (beamformingGramMatrix sys φ ξ lam) :=
  (beamformingGramMatrix_posDef sys φ ξ hlam).isUnit

/-- Closed-form active beamformer
`w_k^{op}(λ) = √(1 + α_k) ξ_k (∑_i |ξ_i|² h_i h_i^H + λ I_M)⁻¹ h_k` from Proposition 2. -/
noncomputable def optimalBeamformer (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) : BeamformingConfig sys :=
  fun k ↦ WithLp.toLp 2
    ((Real.sqrt (1 + α k) : ℂ) • ξ k •
      ((beamformingGramMatrix sys φ ξ lam)⁻¹ *ᵥ equivChannelVec sys φ k))

theorem optimalBeamformer_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) :
    optimalBeamformer sys α φ ξ lam = fun k ↦ WithLp.toLp 2
      ((Real.sqrt (1 + α k) : ℂ) • ξ k •
        ((beamformingGramMatrix sys φ ξ lam)⁻¹ *ᵥ equivChannelVec sys φ k)) := by
  unfold optimalBeamformer
  rfl

@[simp]
theorem optimalBeamformer_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ)
    (k : Fin sys.numUsers) (m : Fin sys.numAntennas) :
    optimalBeamformer sys α φ ξ lam k m =
      (Real.sqrt (1 + α k) : ℂ) * ξ k *
        ((beamformingGramMatrix sys φ ξ lam)⁻¹ *ᵥ equivChannelVec sys φ k) m := by
  unfold optimalBeamformer
  simp [mul_assoc]

/-- Lagrangian function `f_{2.1b}^{(L)}(λ, W, ξ) = f_{2.1b}(W, ξ) - λ (∑_{k=1}^K ‖w_k‖² - P_T)`
for constrained active beamforming optimization in Appendix A. -/
noncomputable def activeBeamformingLagrangian (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) (W : BeamformingConfig sys) : ℝ :=
  quadTransformActiveObj sys α φ W ξ -
    lam * ((∑ k : Fin sys.numUsers, ‖W k‖ ^ 2) - sys.maxPower)

theorem activeBeamformingLagrangian_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) (W : BeamformingConfig sys) :
    activeBeamformingLagrangian sys α φ ξ lam W =
      quadTransformActiveObj sys α φ W ξ -
        lam * ((∑ k : Fin sys.numUsers, ‖W k‖ ^ 2) - sys.maxPower) := by
  unfold activeBeamformingLagrangian
  rfl

/-- First-order stationarity of `optimalBeamformer` at any `λ` where `beamformingGramMatrix` is
invertible (including all `λ > 0`, and `λ = 0` whenever `∑_i |ξ_i|² h_i h_i^H` is nonsingular):
`(∑_i |ξ_i|² h_i h_i^H + λ I_M) w_k^{op}(λ) = √(1 + α_k) ξ_k h_k`. -/
theorem prop2_optimalBeamformer_stationarity_of_isUnit (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ)
    (hunit : IsUnit (beamformingGramMatrix sys φ ξ lam)) (k : Fin sys.numUsers) :
    beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ optimalBeamformer sys α φ ξ lam k m) =
      ((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k := by
  have hdet : IsUnit (beamformingGramMatrix sys φ ξ lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hvec :
      (fun m ↦ optimalBeamformer sys α φ ξ lam k m) =
        ((Real.sqrt (1 + α k) : ℂ) * ξ k) •
          ((beamformingGramMatrix sys φ ξ lam)⁻¹ *ᵥ equivChannelVec sys φ k) := by
    ext m
    simp [optimalBeamformer_apply]
  rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- First-order stationarity of `optimalBeamformer` for `λ > 0`:
`(∑_i |ξ_i|² h_i h_i^H + λ I_M) w_k^{op}(λ) = √(1 + α_k) ξ_k h_k`. -/
theorem prop2_optimalBeamformer_stationarity (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) {lam : ℝ} (hlam : 0 < lam)
    (k : Fin sys.numUsers) :
    beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ optimalBeamformer sys α φ ξ lam k m) =
      ((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k :=
  prop2_optimalBeamformer_stationarity_of_isUnit sys α φ ξ lam
    (isUnit_beamformingGramMatrix sys φ ξ hlam) k

private lemma euclideanSpace_norm_sq {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖ ^ 2 = ∑ m : Fin n, ‖v m‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma re_star_dotProduct_gramMatrix_self (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) (x : Fin sys.numAntennas → ℂ) :
    (star x ⬝ᵥ (beamformingGramMatrix sys φ ξ lam *ᵥ x)).re =
      (∑ i : Fin sys.numUsers,
        ‖ξ i‖ ^ 2 * ‖∑ m : Fin sys.numAntennas, equivChannelRow sys φ i m * x m‖ ^ 2) +
        lam * ∑ m : Fin sys.numAntennas, ‖x m‖ ^ 2 := by
  have hgram :
      star x ⬝ᵥ (beamformingGramMatrix sys φ ξ lam *ᵥ x) =
        (∑ i : Fin sys.numUsers,
          ((‖ξ i‖ ^ 2 : ℝ) : ℂ) *
            (star x ⬝ᵥ (Matrix.vecMulVec (equivChannelVec sys φ i) (equivChannelRow sys φ i) *ᵥ
              x))) +
          (lam : ℂ) * (star x ⬝ᵥ x) := by
    rw [beamformingGramMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    rfl
  rw [hgram, Complex.add_re, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvmv :
        star x ⬝ᵥ
            (Matrix.vecMulVec (equivChannelVec sys φ i) (equivChannelRow sys φ i) *ᵥ x) =
          (star (∑ m : Fin sys.numAntennas, equivChannelRow sys φ i m * x m)) *
            (∑ m : Fin sys.numAntennas, equivChannelRow sys φ i m * x m) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, equivChannelVec_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hvmv, Complex.re_ofReal_mul]
    congr 1
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [Complex.re_ofReal_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma lagrangian_eq_quadratic_form (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (lam : ℝ) (W : BeamformingConfig sys) :
    activeBeamformingLagrangian sys α φ ξ lam W =
      (∑ k : Fin sys.numUsers,
        (2 * (star (fun m ↦ W k m) ⬝ᵥ
            (((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)).re -
          (star (fun m ↦ W k m) ⬝ᵥ
            (beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ W k m))).re)) +
      (lam * sys.maxPower - ∑ k : Fin sys.numUsers, ‖ξ k‖ ^ 2 * sys.noisePower) := by
  rw [activeBeamformingLagrangian_def, quadTransformActiveObj_def]
  have hlin : ∀ k : Fin sys.numUsers,
      2 * Real.sqrt (1 + α k) *
          (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re =
        2 * (star (fun m ↦ W k m) ⬝ᵥ
          (((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)).re := by
    intro k
    have hconj :
        star (star (fun m ↦ W k m) ⬝ᵥ
            (((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)) =
          (Real.sqrt (1 + α k) : ℂ) *
            (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) := by
      simp only [dotProduct, Pi.smul_apply, Pi.star_apply, equivChannelVec_apply, smul_eq_mul,
        star_sum, star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.conj_ofReal]
      ring
    have hre :
        (star (fun m ↦ W k m) ⬝ᵥ
            (((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)).re =
          Real.sqrt (1 + α k) *
            (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re := by
      rw [← Complex.conj_re, ← Complex.star_def, hconj, Complex.re_ofReal_mul]
    rw [hre]
    ring
  have hquad_sum :
      (∑ k : Fin sys.numUsers,
        (star (fun m ↦ W k m) ⬝ᵥ
          (beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ W k m))).re) =
        (∑ k : Fin sys.numUsers, ‖ξ k‖ ^ 2 *
          (∑ i : Fin sys.numUsers, signalPower sys φ W k i)) +
        lam * ∑ k : Fin sys.numUsers, ‖W k‖ ^ 2 := by
    simp_rw [re_star_dotProduct_gramMatrix_self, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← signalPower_def, ← euclideanSpace_norm_sq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have htot :
      (∑ k : Fin sys.numUsers, ‖ξ k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k) =
        (∑ k : Fin sys.numUsers, ‖ξ k‖ ^ 2 *
          (∑ i : Fin sys.numUsers, signalPower sys φ W k i)) +
        ∑ k : Fin sys.numUsers, ‖ξ k‖ ^ 2 * sys.noisePower := by
    simp_rw [totalReceivedPowerPlusNoise_def, mul_add, Finset.sum_add_distrib]
  simp_rw [hlin, Finset.sum_sub_distrib]
  linarith

private lemma hermitian_quad_completion {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hH : G.IsHermitian) {w wStar b : Fin n → ℂ} (hstat : G *ᵥ wStar = b) :
    2 * (star w ⬝ᵥ b).re - (star w ⬝ᵥ (G *ᵥ w)).re =
      (2 * (star wStar ⬝ᵥ b).re - (star wStar ⬝ᵥ (G *ᵥ wStar)).re) -
        (star (w - wStar) ⬝ᵥ (G *ᵥ (w - wStar))).re := by
  rw [← hstat]
  have hcomm : (star (w - wStar) ⬝ᵥ (G *ᵥ wStar)).re = (star wStar ⬝ᵥ (G *ᵥ (w - wStar))).re := by
    rw [← hH.star_dotProduct_mulVec_comm (w - wStar) wStar, Complex.star_def, Complex.conj_re]
  have hexp :
      star w ⬝ᵥ (G *ᵥ w) =
        star wStar ⬝ᵥ (G *ᵥ wStar) + star (w - wStar) ⬝ᵥ (G *ᵥ wStar) +
          star wStar ⬝ᵥ (G *ᵥ (w - wStar)) + star (w - wStar) ⬝ᵥ (G *ᵥ (w - wStar)) := by
    have hw : w = wStar + (w - wStar) := by abel
    conv_lhs => rw [hw]
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    abel
  have hlin : star w ⬝ᵥ (G *ᵥ wStar) =
      star wStar ⬝ᵥ (G *ᵥ wStar) + star (w - wStar) ⬝ᵥ (G *ᵥ wStar) := by
    have hw : w = wStar + (w - wStar) := by abel
    conv_lhs => rw [hw]
    rw [star_add, add_dotProduct]
  have hexp_re := congrArg Complex.re hexp
  have hlin_re := congrArg Complex.re hlin
  simp only [Complex.add_re] at hexp_re hlin_re
  linarith

/-- Any beamformer `W*` satisfying the first-order stationarity equation globally maximizes the
Lagrangian `activeBeamformingLagrangian` whenever `λ ≥ 0`. -/
theorem prop2_optimalBeamformer_maximizes_lagrangian (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    {lam : ℝ} (hlam : 0 ≤ lam) (WStar W : BeamformingConfig sys)
    (hstat : ∀ k : Fin sys.numUsers,
      beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ WStar k m) =
        ((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k) :
    activeBeamformingLagrangian sys α φ ξ lam W ≤
      activeBeamformingLagrangian sys α φ ξ lam WStar := by
  rw [lagrangian_eq_quadratic_form sys α φ ξ lam W,
    lagrangian_eq_quadratic_form sys α φ ξ lam WStar]
  have hH := beamformingGramMatrix_isHermitian sys φ ξ lam
  have hpsd := beamformingGramMatrix_posSemidef sys φ ξ hlam
  have hle :
      (∑ k : Fin sys.numUsers,
        (2 * (star (fun m ↦ W k m) ⬝ᵥ
            (((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)).re -
          (star (fun m ↦ W k m) ⬝ᵥ
            (beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ W k m))).re)) ≤
      ∑ k : Fin sys.numUsers,
        (2 * (star (fun m ↦ WStar k m) ⬝ᵥ
            (((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)).re -
          (star (fun m ↦ WStar k m) ⬝ᵥ
            (beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ WStar k m))).re) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hermitian_quad_completion hH (hstat k)]
    have hnonneg :
        0 ≤ (star ((fun m ↦ W k m) - (fun m ↦ WStar k m)) ⬝ᵥ
          (beamformingGramMatrix sys φ ξ lam *ᵥ ((fun m ↦ W k m) - (fun m ↦ WStar k m)))).re :=
      hpsd.re_dotProduct_nonneg _
    linarith
  linarith

/-- KKT sufficiency for `(P2.1b)`: if `λ ≥ 0` and `W*` satisfies stationarity, power feasibility,
and complementary slackness `λ (∑_k ‖W* k‖² - P_T) = 0`, then `W*` globally maximizes
`quadTransformActiveObj` over all power-feasible `W`. -/
theorem prop2_optimalBeamformer_kkt_optimal (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    {lam : ℝ} (hlam : 0 ≤ lam) (WStar : BeamformingConfig sys)
    (hstat : ∀ k : Fin sys.numUsers,
      beamformingGramMatrix sys φ ξ lam *ᵥ (fun m ↦ WStar k m) =
        ((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k)
    (_hfeasStar : IsPowerFeasible sys WStar)
    (hslack : lam * ((∑ k : Fin sys.numUsers, ‖WStar k‖ ^ 2) - sys.maxPower) = 0)
    (W : BeamformingConfig sys) (hfeas : IsPowerFeasible sys W) :
    quadTransformActiveObj sys α φ W ξ ≤ quadTransformActiveObj sys α φ WStar ξ := by
  have hlag := prop2_optimalBeamformer_maximizes_lagrangian sys α φ ξ hlam WStar W hstat
  rw [activeBeamformingLagrangian_def, activeBeamformingLagrangian_def, hslack, sub_zero] at hlag
  rw [isPowerFeasible_def] at hfeas
  have hpen : lam * ((∑ k : Fin sys.numUsers, ‖W k‖ ^ 2) - sys.maxPower) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hfeas)
  linarith

private lemma norm_optimalBeamformer_strictAnti_of_ne_zero (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : lam₁ < lam₂)
    {k : Fin sys.numUsers} (hne : optimalBeamformer sys α φ ξ lam₁ k ≠ 0) :
    ‖optimalBeamformer sys α φ ξ lam₂ k‖ ^ 2 < ‖optimalBeamformer sys α φ ξ lam₁ k‖ ^ 2 := by
  have hlam₂_pos : 0 < lam₂ := lt_trans hlam₁ hlam₂
  let u₁ : Fin sys.numAntennas → ℂ := fun m ↦ optimalBeamformer sys α φ ξ lam₁ k m
  let u₂ : Fin sys.numAntennas → ℂ := fun m ↦ optimalBeamformer sys α φ ξ lam₂ k m
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    apply hne
    ext m
    exact congrFun h0 m
  have hstat₁ := prop2_optimalBeamformer_stationarity sys α φ ξ hlam₁ k
  have hstat₂ := prop2_optimalBeamformer_stationarity sys α φ ξ hlam₂_pos k
  have hdiff_eq :
      beamformingGramMatrix sys φ ξ lam₂ *ᵥ (u₁ - u₂) = ((lam₂ - lam₁ : ℝ) : ℂ) • u₁ := by
    have hsub : beamformingGramMatrix sys φ ξ lam₂ *ᵥ u₁ -
        beamformingGramMatrix sys φ ξ lam₁ *ᵥ u₁ = ((lam₂ - lam₁ : ℝ) : ℂ) • u₁ := by
      simp only [beamformingGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext m
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
      ring
    rw [Matrix.mulVec_sub, hstat₂, ← hstat₁, hsub]
  have hpd₂ := beamformingGramMatrix_posDef sys φ ξ hlam₂_pos
  by_cases hu₂_zero : u₂ = 0
  · have h2 : optimalBeamformer sys α φ ξ lam₂ k = 0 := by
      ext m
      exact congrFun hu₂_zero m
    have hnorm₂ : ‖optimalBeamformer sys α φ ξ lam₂ k‖ ^ 2 = 0 := by simp [h2]
    have hpos₁ : 0 < ‖optimalBeamformer sys α φ ξ lam₁ k‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  · have hdiff_ne : u₁ - u₂ ≠ 0 := by
      intro h0
      have hsmul0 : ((lam₂ - lam₁ : ℝ) : ℂ) • u₁ = 0 := by
        rw [← hdiff_eq, h0, Matrix.mulVec_zero]
      have hlam_ne : ((lam₂ - lam₁ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (sub_pos.mpr hlam₂)
      exact hu₁_ne ((smul_eq_zero.mp hsmul0).resolve_left hlam_ne)
    have hpos_diff : 0 < (star (u₁ - u₂) ⬝ᵥ (beamformingGramMatrix sys φ ξ lam₂ *ᵥ (u₁ - u₂))).re :=
      hpd₂.re_dotProduct_pos hdiff_ne
    rw [hdiff_eq, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hpos_diff
    have hinner_pos : 0 < (star (u₁ - u₂) ⬝ᵥ u₁).re :=
      pos_of_mul_pos_right hpos_diff (le_of_lt (sub_pos.mpr hlam₂))
    have hdiff_eq₁ :
        beamformingGramMatrix sys φ ξ lam₁ *ᵥ (u₁ - u₂) = ((lam₂ - lam₁ : ℝ) : ℂ) • u₂ := by
      have hsub : beamformingGramMatrix sys φ ξ lam₂ *ᵥ u₂ -
          beamformingGramMatrix sys φ ξ lam₁ *ᵥ u₂ = ((lam₂ - lam₁ : ℝ) : ℂ) • u₂ := by
        simp only [beamformingGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec]
        ext m
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
        ring
      rw [Matrix.mulVec_sub, hstat₁, ← hstat₂, hsub]
    have hpd₁ := beamformingGramMatrix_posDef sys φ ξ hlam₁
    have hpos_diff₁ :
        0 < (star (u₁ - u₂) ⬝ᵥ (beamformingGramMatrix sys φ ξ lam₁ *ᵥ (u₁ - u₂))).re :=
      hpd₁.re_dotProduct_pos hdiff_ne
    rw [hdiff_eq₁, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hpos_diff₁
    have hinner₂_pos : 0 < (star (u₁ - u₂) ⬝ᵥ u₂).re :=
      pos_of_mul_pos_right hpos_diff₁ (le_of_lt (sub_pos.mpr hlam₂))
    have hsum_id :
        (∑ m : Fin sys.numAntennas, ‖u₁ m‖ ^ 2) - (∑ m : Fin sys.numAntennas, ‖u₂ m‖ ^ 2) =
          (star (u₁ - u₂) ⬝ᵥ u₁).re + (star (u₁ - u₂) ⬝ᵥ u₂).re := by
      simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Complex.re_sum,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq]
    change ∑ m, ‖u₂ m‖ ^ 2 < ∑ m, ‖u₁ m‖ ^ 2
    linarith

private lemma norm_optimalBeamformer_le_of_lt (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : lam₁ < lam₂) (k : Fin sys.numUsers) :
    ‖optimalBeamformer sys α φ ξ lam₂ k‖ ^ 2 ≤ ‖optimalBeamformer sys α φ ξ lam₁ k‖ ^ 2 := by
  by_cases hne : optimalBeamformer sys α φ ξ lam₁ k = 0
  · have hlam₂_pos : 0 < lam₂ := lt_trans hlam₁ hlam₂
    have hstat₁ := prop2_optimalBeamformer_stationarity sys α φ ξ hlam₁ k
    have hu₁0 : (fun m ↦ optimalBeamformer sys α φ ξ lam₁ k m) = 0 := by
      ext m; simp [hne]
    rw [hu₁0, Matrix.mulVec_zero] at hstat₁
    have hstat₂ := prop2_optimalBeamformer_stationarity sys α φ ξ hlam₂_pos k
    rw [← hstat₁] at hstat₂
    have hinj := (beamformingGramMatrix_posDef sys φ ξ hlam₂_pos).mulVec_injective
    have hu₂0 : (fun m ↦ optimalBeamformer sys α φ ξ lam₂ k m) = 0 := by
      apply hinj
      rw [hstat₂, Matrix.mulVec_zero]
    have h2 : optimalBeamformer sys α φ ξ lam₂ k = 0 := by
      ext m; exact congrFun hu₂0 m
    simp [hne, h2]
  · exact le_of_lt (norm_optimalBeamformer_strictAnti_of_ne_zero sys α φ ξ hlam₁ hlam₂ hne)

private lemma norm_optimalBeamformer_sq_le_bound (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    {lam : ℝ} (hlam : 0 < lam) (k : Fin sys.numUsers) :
    ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2 ≤
      ‖(Real.sqrt (1 + α k) : ℂ) * ξ k‖ ^ 2 *
        (∑ m : Fin sys.numAntennas, ‖equivChannelVec sys φ k m‖ ^ 2) / lam ^ 2 := by
  let u : Fin sys.numAntennas → ℂ := fun m ↦ optimalBeamformer sys α φ ξ lam k m
  let b : Fin sys.numAntennas → ℂ := ((Real.sqrt (1 + α k) : ℂ) * ξ k) • equivChannelVec sys φ k
  have hstat := prop2_optimalBeamformer_stationarity sys α φ ξ hlam k
  have hgram_ge :
      lam * (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) ≤ (star u ⬝ᵥ b).re := by
    have hre := re_star_dotProduct_gramMatrix_self sys φ ξ lam u
    rw [hstat] at hre
    have hpsd_sum : 0 ≤ ∑ i : Fin sys.numUsers,
        ‖ξ i‖ ^ 2 * ‖∑ m : Fin sys.numAntennas, equivChannelRow sys φ i m * u m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hcs :
      (star u ⬝ᵥ b).re ≤
        Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) *
          Real.sqrt (∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2) := by
    calc
      (star u ⬝ᵥ b).re ≤ ‖star u ⬝ᵥ b‖ := Complex.re_le_norm _
      _ ≤ ∑ m : Fin sys.numAntennas, ‖star (u m) * b m‖ := norm_sum_le _ _
      _ = ∑ m : Fin sys.numAntennas, ‖u m‖ * ‖b m‖ := by simp
      _ ≤ Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) *
            Real.sqrt (∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  have hu_sq : 0 ≤ ∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_sq : 0 ≤ ∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le :
      lam * (Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2)) ^ 2 ≤
        Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) *
          Real.sqrt (∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2) := by
    rw [Real.sq_sqrt hu_sq]
    exact le_trans hgram_ge hcs
  have hsqrt_le :
      lam * Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) ≤
        Real.sqrt (∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2) := by
    by_cases h0 : Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) = 0
    · rw [h0, mul_zero]
      exact Real.sqrt_nonneg _
    · have hpos : 0 < Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      nlinarith
  have hsq_both :
      lam ^ 2 * (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2) ≤
        ∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2 := by
    have h1 : (lam * Real.sqrt (∑ m : Fin sys.numAntennas, ‖u m‖ ^ 2)) ^ 2 ≤
        (Real.sqrt (∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2)) ^ 2 := by
      nlinarith [mul_nonneg (le_of_lt hlam) (Real.sqrt_nonneg (∑ m, ‖u m‖ ^ 2))]
    rwa [mul_pow, Real.sq_sqrt hu_sq, Real.sq_sqrt hb_sq] at h1
  have hb_expand :
      ∑ m : Fin sys.numAntennas, ‖b m‖ ^ 2 =
        ‖(Real.sqrt (1 + α k) : ℂ) * ξ k‖ ^ 2 *
          ∑ m : Fin sys.numAntennas, ‖equivChannelVec sys φ k m‖ ^ 2 := by
    simp only [b, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [euclideanSpace_norm_sq]
  change ∑ m, ‖u m‖ ^ 2 ≤ _
  rw [le_div_iff₀ (sq_pos_of_pos hlam), mul_comm, ← hb_expand]
  linarith

private lemma continuousAt_optimalBeamformer_power_of_isUnit (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    {lam : ℝ} (hunit : IsUnit (beamformingGramMatrix sys φ ξ lam)) :
    ContinuousAt (fun t : ℝ ↦ ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ t k‖ ^ 2)
      lam := by
  have hgram_cont : Continuous (fun t : ℝ ↦ beamformingGramMatrix sys φ ξ t) := by
    refine continuous_matrix fun p q ↦ ?_
    simp only [beamformingGramMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hinv_at : ContinuousAt (fun t : ℝ ↦ (beamformingGramMatrix sys φ ξ t)⁻¹) lam := by
    have hdet_ne : (beamformingGramMatrix sys φ ξ lam).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    have hrinv : ContinuousAt Ring.inverse (beamformingGramMatrix sys φ ξ lam).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet_ne
    exact (continuousAt_matrix_inv _ hrinv).comp hgram_cont.continuousAt
  have hsumAt : ∀ {ι M : Type} [DecidableEq ι] [AddCommMonoid M] [TopologicalSpace M]
      [ContinuousAdd M] (s : Finset ι) (f : ι → ℝ → M),
      (∀ i ∈ s, ContinuousAt (f i) lam) → ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) lam := by
    intro ι M _ _ _ _ s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | @insert a s ha ih =>
      have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
        ext t
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  simp_rw [euclideanSpace_norm_sq]
  refine hsumAt (Finset.univ : Finset (Fin sys.numUsers)) _ fun k _ ↦ ?_
  refine hsumAt (Finset.univ : Finset (Fin sys.numAntennas)) _ fun m _ ↦ ?_
  refine ContinuousAt.pow (ContinuousAt.norm ?_) 2
  simp_rw [optimalBeamformer_apply, Matrix.mulVec, dotProduct]
  refine ContinuousAt.mul continuousAt_const ?_
  refine hsumAt (Finset.univ : Finset (Fin sys.numAntennas)) _ fun j _ ↦ ?_
  exact ((continuous_apply j).continuousAt.comp
    ((continuous_apply m).continuousAt.comp hinv_at)).mul continuousAt_const

private lemma continuousOn_optimalBeamformer_power_Ioi (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) :
    ContinuousOn (fun lam : ℝ ↦ ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2)
      (Set.Ioi 0) :=
  fun _lam hlam ↦ (continuousAt_optimalBeamformer_power_of_isUnit sys α φ ξ
    (isUnit_beamformingGramMatrix sys φ ξ hlam)).continuousWithinAt

/-- Proposition 2 (active power-constraint regime): whenever `P_T > 0` and
some positive multiplier `λ₀ > 0` exceeds the power budget `∑_k ‖w_k^{op}(λ₀)‖² > P_T`, there
exists a unique positive multiplier `λ^{op} > 0` achieving exact power equality
`∑_k ‖w_k^{op}(λ^{op})‖² = P_T`. -/
theorem prop2_existsUnique_multiplier_of_active (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hPT : 0 < sys.maxPower) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hactive : sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam₀ k‖ ^ 2) :
    ∃! lam : ℝ, 0 < lam ∧
      ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2 = sys.maxPower := by
  let P : ℝ → ℝ := fun lam ↦ ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2
  let C : ℝ := ∑ k : Fin sys.numUsers,
    ‖(Real.sqrt (1 + α k) : ℂ) * ξ k‖ ^ 2 *
      (∑ m : Fin sys.numAntennas, ‖equivChannelVec sys φ k m‖ ^ 2)
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let lam₁ : ℝ := max lam₀ (Real.sqrt (C / sys.maxPower) + 1)
  have hlam₀_le_lam₁ : lam₀ ≤ lam₁ := le_max_left _ _
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le hlam₀ hlam₀_le_lam₁
  have hlam₁_gt : Real.sqrt (C / sys.maxPower) < lam₁ := by
    have hle : Real.sqrt (C / sys.maxPower) + 1 ≤ lam₁ := le_max_right _ _
    linarith
  have hP_lam₁ : P lam₁ ≤ sys.maxPower := by
    have hbound : P lam₁ ≤ C / lam₁ ^ 2 := by
      dsimp [P, C]
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun k _ ↦
        norm_optimalBeamformer_sq_le_bound sys α φ ξ hlam₁_pos k
    have hsq_gt : C / sys.maxPower < lam₁ ^ 2 := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (C / sys.maxPower) := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (C / sys.maxPower)) ^ 2 < lam₁ ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (div_nonneg hC_nonneg (le_of_lt hPT))] at hsq
    have hdiv_le : C / lam₁ ^ 2 ≤ sys.maxPower := by
      rw [div_le_iff₀ (sq_pos_of_pos hlam₁_pos)]
      rw [div_lt_iff₀ hPT] at hsq_gt
      linarith
    exact le_trans hbound hdiv_le
  have hcont_Icc : ContinuousOn P (Set.Icc lam₀ lam₁) :=
    (continuousOn_optimalBeamformer_power_Ioi sys α φ ξ).mono fun x hx ↦
      lt_of_lt_of_le hlam₀ hx.1
  have hmem : sys.maxPower ∈ Set.Icc (P lam₁) (P lam₀) := ⟨hP_lam₁, le_of_lt hactive⟩
  obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ :=
    intermediate_value_Icc' hlam₀_le_lam₁ hcont_Icc hmem
  have hlamStar_pos : 0 < lamStar := lt_of_lt_of_le hlam₀ hlamStar_mem.1
  have hstrict : ∀ {x y : ℝ}, 0 < x → x < y → P x = sys.maxPower → P y < P x := by
    intro x y hx hxy hPx
    have hex_ne : ∃ k : Fin sys.numUsers, optimalBeamformer sys α φ ξ x k ≠ 0 := by
      by_contra hall
      push Not at hall
      have hPx0 : P x = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
      linarith
    obtain ⟨k₀, hk₀⟩ := hex_ne
    exact Finset.sum_lt_sum
      (fun k _ ↦ norm_optimalBeamformer_le_of_lt sys α φ ξ hx hxy k)
      ⟨k₀, Finset.mem_univ k₀,
        norm_optimalBeamformer_strictAnti_of_ne_zero sys α φ ξ hx hxy hk₀⟩
  refine ⟨lamStar, ⟨hlamStar_pos, hlamStar_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y lamStar with hlt | rfl | hgt
  · exfalso
    have := hstrict hy_pos hlt hy_eq
    linarith
  · rfl
  · exfalso
    have := hstrict hlamStar_pos hgt hlamStar_eq
    linarith

private lemma isUnit_gramMatrix_zero_of_active_zero (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hPT : 0 < sys.maxPower)
    (hactive₀ : sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2) :
    IsUnit (beamformingGramMatrix sys φ ξ 0) := by
  by_contra hnot
  have hdet_not : ¬IsUnit (beamformingGramMatrix sys φ ξ 0).det :=
    mt (Matrix.isUnit_iff_isUnit_det _).mpr hnot
  have hinv0 : (beamformingGramMatrix sys φ ξ 0)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ hdet_not
  have hP0 : ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : optimalBeamformer sys α φ ξ 0 k = 0 := by
      ext m
      simp [optimalBeamformer_apply, hinv0]
    simp [hk0]
  linarith

private lemma existsUnique_multiplier_of_active_zero (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hPT : 0 < sys.maxPower)
    (hactive₀ : sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2) :
    ∃! lam : ℝ, 0 < lam ∧
      ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2 = sys.maxPower := by
  have hunit₀ := isUnit_gramMatrix_zero_of_active_zero sys α φ ξ hPT hactive₀
  have hcont₀ := continuousAt_optimalBeamformer_power_of_isUnit sys α φ ξ hunit₀
  have hev : ∀ᶠ lam in nhds (0 : ℝ),
      sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2 :=
    hcont₀.eventually (eventually_gt_nhds hactive₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hlam₀_pos : 0 < δ / 2 := half_pos hδ_pos
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam₀_pos]
    exact half_lt_self hδ_pos
  exact prop2_existsUnique_multiplier_of_active sys α φ ξ hPT hlam₀_pos (hδ hdist)

/-- Totalized optimal Lagrangian multiplier `λ^{op} ≥ 0` in Proposition 2:
`λ^{op} = 0` when `∑_k ‖w_k^{op}(0)‖² ≤ P_T` (or `P_T ≤ 0`), and otherwise the unique
`λ^{op} > 0` achieving `∑_k ‖w_k^{op}(λ^{op})‖² = P_T`. -/
noncomputable def optimalMultiplier (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) : ℝ :=
  if h : 0 < sys.maxPower ∧
      sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2 then
    Classical.choose (existsUnique_multiplier_of_active_zero sys α φ ξ h.1 h.2).exists
  else
    0

/-- The totalized optimal multiplier `λ^{op}` is always nonnegative. -/
theorem optimalMultiplier_nonneg (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) :
    0 ≤ optimalMultiplier sys α φ ξ := by
  unfold optimalMultiplier
  split_ifs with h
  · exact le_of_lt (Classical.choose_spec
      (existsUnique_multiplier_of_active_zero sys α φ ξ h.1 h.2).exists).1
  · exact le_rfl

/-- When the zero-multiplier beamformer already satisfies the power budget, `λ^{op} = 0`. -/
theorem optimalMultiplier_eq_zero_of_le (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hle : ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2 ≤ sys.maxPower) :
    optimalMultiplier sys α φ ξ = 0 := by
  unfold optimalMultiplier
  exact dite_eq_right (fun h ↦ not_lt_of_ge hle h.2)

/-- In the active power-constraint regime (`0 < P_T < ∑_k ‖w_k^{op}(0)‖²`), `λ^{op} > 0` and
achieves exact power equality `∑_k ‖w_k^{op}(λ^{op})‖² = P_T`. -/
theorem optimalMultiplier_spec_of_active (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (hPT : 0 < sys.maxPower)
    (hactive : sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2) :
    0 < optimalMultiplier sys α φ ξ ∧
      ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ (optimalMultiplier sys α φ ξ) k‖ ^ 2 =
        sys.maxPower := by
  have h : 0 < sys.maxPower ∧
      sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2 := ⟨hPT, hactive⟩
  have hdef : optimalMultiplier sys α φ ξ =
      Classical.choose (existsUnique_multiplier_of_active_zero sys α φ ξ h.1 h.2).exists := by
    unfold optimalMultiplier
    exact dite_eq_left h
  rw [hdef]
  exact Classical.choose_spec (existsUnique_multiplier_of_active_zero sys α φ ξ h.1 h.2).exists

/-- Uniqueness of the positive power-saturating multiplier `λ^{op}` in the active regime. -/
theorem optimalMultiplier_unique_of_active (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ) (hPT : 0 < sys.maxPower)
    (hactive : sys.maxPower < ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : ∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ lam k‖ ^ 2 = sys.maxPower) :
    lam = optimalMultiplier sys α φ ξ := by
  have hex := existsUnique_multiplier_of_active_zero sys α φ ξ hPT hactive
  have hspec := optimalMultiplier_spec_of_active sys α φ ξ hPT hactive
  exact hex.unique ⟨hlam, heq⟩ hspec

/-- Power feasibility of `w^{op}(λ^{op})` whenever `P_T > 0`. -/
theorem optimalBeamformer_optimalMultiplier_isPowerFeasible (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hPT : 0 < sys.maxPower) :
    IsPowerFeasible sys (optimalBeamformer sys α φ ξ (optimalMultiplier sys α φ ξ)) := by
  rw [isPowerFeasible_def]
  rcases le_or_gt (∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2) sys.maxPower with
    hle | hgt
  · rwa [optimalMultiplier_eq_zero_of_le sys α φ ξ hle]
  · exact le_of_eq (optimalMultiplier_spec_of_active sys α φ ξ hPT hgt).2

/-- Complementary slackness `λ^{op} (∑_k ‖w_k^{op}(λ^{op})‖² - P_T) = 0` whenever `P_T > 0`. -/
theorem optimalMultiplier_complementary_slackness (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hPT : 0 < sys.maxPower) :
    optimalMultiplier sys α φ ξ *
      ((∑ k : Fin sys.numUsers,
        ‖optimalBeamformer sys α φ ξ (optimalMultiplier sys α φ ξ) k‖ ^ 2) - sys.maxPower) = 0 := by
  rcases le_or_gt (∑ k : Fin sys.numUsers, ‖optimalBeamformer sys α φ ξ 0 k‖ ^ 2) sys.maxPower with
    hle | hgt
  · rw [optimalMultiplier_eq_zero_of_le sys α φ ξ hle, zero_mul]
  · rw [(optimalMultiplier_spec_of_active sys α φ ξ hPT hgt).2, sub_self, mul_zero]

/-- Global KKT optimality of `optimalBeamformer` at `optimalMultiplier` (Proposition 2):
for `P_T > 0` and nonsingular zero-multiplier channel Gram matrix
`∑_i |ξ_i|² h_i h_i^H`, `W* = w^{op}(λ^{op})` is power-feasible and globally maximizes
`f_{2.1b}(W, ξ)` over all power-feasible `W`. -/
theorem prop2_optimalBeamformer_globally_optimal (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (ξ : Fin sys.numUsers → ℂ)
    (hPT : 0 < sys.maxPower)
    (hunit₀ : IsUnit (beamformingGramMatrix sys φ ξ 0)) :
    IsPowerFeasible sys (optimalBeamformer sys α φ ξ (optimalMultiplier sys α φ ξ)) ∧
      ∀ W : BeamformingConfig sys, IsPowerFeasible sys W →
        quadTransformActiveObj sys α φ W ξ ≤
          quadTransformActiveObj sys α φ
            (optimalBeamformer sys α φ ξ (optimalMultiplier sys α φ ξ)) ξ := by
  let lamStar := optimalMultiplier sys α φ ξ
  let WStar := optimalBeamformer sys α φ ξ lamStar
  have hfeasStar : IsPowerFeasible sys WStar :=
    optimalBeamformer_optimalMultiplier_isPowerFeasible sys α φ ξ hPT
  have hlam_nonneg : 0 ≤ lamStar := optimalMultiplier_nonneg sys α φ ξ
  have hslack : lamStar * ((∑ k : Fin sys.numUsers, ‖WStar k‖ ^ 2) - sys.maxPower) = 0 :=
    optimalMultiplier_complementary_slackness sys α φ ξ hPT
  have hunitStar : IsUnit (beamformingGramMatrix sys φ ξ lamStar) := by
    rcases eq_or_lt_of_le hlam_nonneg with h0 | hpos
    · simpa [← h0] using hunit₀
    · exact isUnit_beamformingGramMatrix sys φ ξ hpos
  have hstat := prop2_optimalBeamformer_stationarity_of_isUnit sys α φ ξ lamStar hunitStar
  exact ⟨hfeasStar, fun W hW ↦
    prop2_optimalBeamformer_kkt_optimal sys α φ ξ hlam_nonneg WStar hstat hfeasStar hslack W hW⟩

/-- Step 2 monotonicity in Algorithm 1: updating `ξ = optimalXi sys α φ W` and updating `W'` to a
KKT-optimal power-feasible beamformer for `(α, φ, ξ)` monotonically increases `f₂(α, ·, φ)`. -/
theorem step2_update_increases_lagrangianDualObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W W' : BeamformingConfig sys)
    (ξ : Fin sys.numUsers → ℂ) (hα : ∀ k, -1 ≤ α k)
    (hW : IsPowerFeasible sys W) (hξ : ξ = optimalXi sys α φ W)
    (_hW' : IsPowerFeasible sys W')
    (hkkt : ∀ W₀ : BeamformingConfig sys, IsPowerFeasible sys W₀ →
      quadTransformActiveObj sys α φ W₀ ξ ≤ quadTransformActiveObj sys α φ W' ξ) :
    lagrangianDualObj sys α φ W ≤ lagrangianDualObj sys α φ W' := by
  rw [lagrangianDualObj_eq_add_weightedSinrSumObj sys α φ W,
    lagrangianDualObj_eq_add_weightedSinrSumObj sys α φ W']
  suffices h : weightedSinrSumObj sys α φ W ≤ weightedSinrSumObj sys α φ W' by linarith
  calc
    weightedSinrSumObj sys α φ W
      = quadTransformActiveObj sys α φ W (optimalXi sys α φ W) :=
        (quadTransformActiveObj_optimalXi_eq sys α φ W hα).symm
    _ = quadTransformActiveObj sys α φ W ξ := by rw [← hξ]
    _ ≤ quadTransformActiveObj sys α φ W' ξ := hkkt W hW
    _ ≤ weightedSinrSumObj sys α φ W' :=
        quadTransformActiveObj_le_weightedSinrSumObj sys α φ W' ξ hα

end Papers.arxiv_2209_15156
