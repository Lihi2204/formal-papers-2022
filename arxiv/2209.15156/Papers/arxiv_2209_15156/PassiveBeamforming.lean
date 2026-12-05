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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2209_15156.ChannelReformulation

/-!
# Passive Beamforming Quadratic Transform and Proposition 3

Formalizes the passive-beamforming quadratic transform objective `f_{3.2b}(φ_l, ε)` for
subproblem `(P3.2b)`, the un-contracted and block-contracted quadratic form reformulations, and
the closed-form coordinate phase update of Proposition 3 and Appendix B from `arXiv:2209.15156v1`.

## Main declarations

- `quadTransformPhaseObj`, `optimalEpsilon`: Passive-beamforming quadratic transform
  objective `f_{3.2b}` and optimal auxiliary variable `ε_k^{op}`.
- `repeatedPhaseQuadMat`, `repeatedPhaseLinearVec`, `contractedPhaseQuadMat`,
  `contractedPhaseLinearVec`, `contractedPhaseEta`, `uncontractedPhaseEta`: Un-contracted
  (`P`, `d_l`) and block-contracted (`P̃_l`, `d̃_l`, `η̃_{l,n}`) quadratic-form parameters.
- `unitPhaseProj`, `coordPhaseUpdate`: Closed-form unit-modulus phase projection
  `e^{-j ∠ η}` and coordinate phase update, together with Proposition 3 optimality and
  monotonicity theorems (`prop3_coordPhaseUpdate_maximizes`,
  `prop3_lastRIS_matches_uncontracted_eta`, `prop3_coordPhaseUpdate_increases_lagrangianDualObj`).

## Source correspondence

- `arXiv:2209.15156v1`, Section III.3 (subproblem `(P3.2b)` and Proposition 3) and Appendix B
  (quadratic-form expansion and coordinate-wise phase optimization). See
  `README.md#formalization-notes` for the block-contraction details.
-/

public section

namespace Papers.arxiv_2209_15156

open scoped BigOperators Matrix

/-! ### Quadratic Transform for Passive Beamforming -/

/-- Passive-beamforming quadratic transform objective `f_{3.2b}(φ, ε)` (Section III.3):
`∑_k 2 √(1 + α_k) Re(ε_k* h_k^H(φ) w_k) - ∑_k |ε_k|² (∑_i |h_k^H(φ) w_i|² + σ₀²)`. -/
noncomputable def quadTransformPhaseObj (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ) : ℝ :=
  ∑ k : Fin sys.numUsers,
    (2 * Real.sqrt (1 + α k) *
        (star (ε k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re -
      ‖ε k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k)

theorem quadTransformPhaseObj_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ) :
    quadTransformPhaseObj sys α φ W ε =
      ∑ k : Fin sys.numUsers,
        (2 * Real.sqrt (1 + α k) *
            (star (ε k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)).re -
          ‖ε k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k) := by
  unfold quadTransformPhaseObj
  rfl

/-- Closed-form optimal auxiliary variable `ε_k^{op}` (Proposition 3) maximizing `f_{3.2b}(φ, ε)`
for fixed `(α, φ, W)`. -/
noncomputable def optimalEpsilon (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) : Fin sys.numUsers → ℂ :=
  fun k ↦
    ((Real.sqrt (1 + α k) : ℂ) *
        (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) /
      (totalReceivedPowerPlusNoise sys φ W k : ℂ)

theorem optimalEpsilon_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    optimalEpsilon sys α φ W =
      fun k ↦
        ((Real.sqrt (1 + α k) : ℂ) *
            (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) /
          (totalReceivedPowerPlusNoise sys φ W k : ℂ) := by
  unfold optimalEpsilon
  rfl

@[simp]
theorem optimalEpsilon_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    optimalEpsilon sys α φ W k =
      ((Real.sqrt (1 + α k) : ℂ) *
          (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m)) /
        (totalReceivedPowerPlusNoise sys φ W k : ℂ) := by
  unfold optimalEpsilon
  rfl

private lemma complex_norm_sq_eq_re_im (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma complex_quad_completion (A : ℂ) {B : ℝ} (hB : 0 < B) (ε : ℂ) :
    2 * (star ε * A).re - ‖ε‖ ^ 2 * B =
      ‖A‖ ^ 2 / B - B * ‖ε - A / (B : ℂ)‖ ^ 2 := by
  have hBne : B ≠ 0 := ne_of_gt hB
  rw [complex_norm_sq_eq_re_im ε, complex_norm_sq_eq_re_im A,
    complex_norm_sq_eq_re_im (ε - A / (B : ℂ))]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [hBne]
  ring

/-- Quadratic transform upper bound: for `∀ k, -1 ≤ α k`, `f_{3.2b}(φ, ε)` never exceeds the
weighted SINR-ratio sum `∑_k (1 + α_k) γ_k / (1 + γ_k)`. -/
theorem quadTransformPhaseObj_le_weightedSinrSumObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (hα : ∀ k, -1 ≤ α k) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ) :
    quadTransformPhaseObj sys α φ W ε ≤
      ∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k) := by
  rw [quadTransformPhaseObj_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let s : ℂ := ∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m
  let A : ℂ := (Real.sqrt (1 + α k) : ℂ) * s
  let B : ℝ := totalReceivedPowerPlusNoise sys φ W k
  have hB : 0 < B := totalReceivedPowerPlusNoise_pos sys φ W k
  have h1α : 0 ≤ 1 + α k := by linarith [hα k]
  have hre : 2 * Real.sqrt (1 + α k) * (star (ε k) * s).re = 2 * (star (ε k) * A).re := by
    have : star (ε k) * A = (Real.sqrt (1 + α k) : ℂ) * (star (ε k) * s) := by
      dsimp [A]
      ring
    rw [this, Complex.re_ofReal_mul]
    ring
  have hnormA : ‖A‖ ^ 2 = (1 + α k) * signalPower sys φ W k k := by
    dsimp [A, s]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1α, signalPower_def]
  have hsinr :
      (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k) =
        (1 + α k) * signalPower sys φ W k k / B := by
    rw [mul_div_assoc, userSinr_div_one_add_userSinr_eq sys φ W k, mul_div_assoc]
  rw [hre, complex_quad_completion A hB (ε k), hnormA, hsinr]
  have hnonneg : 0 ≤ B * ‖ε k - A / (B : ℂ)‖ ^ 2 :=
    mul_nonneg (le_of_lt hB) (sq_nonneg _)
  linarith

/-- Evaluating `f_{3.2b}(φ, ε)` at `ε = optimalEpsilon sys α φ W` recovers the exact weighted
SINR-ratio sum `∑_k (1 + α_k) γ_k / (1 + γ_k)` when `∀ k, -1 ≤ α k`. -/
theorem quadTransformPhaseObj_optimalEpsilon_eq (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (hα : ∀ k, -1 ≤ α k) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) :
    quadTransformPhaseObj sys α φ W (optimalEpsilon sys α φ W) =
      ∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k) := by
  rw [quadTransformPhaseObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let s : ℂ := ∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m
  let A : ℂ := (Real.sqrt (1 + α k) : ℂ) * s
  let B : ℝ := totalReceivedPowerPlusNoise sys φ W k
  have hB : 0 < B := totalReceivedPowerPlusNoise_pos sys φ W k
  have h1α : 0 ≤ 1 + α k := by linarith [hα k]
  have hre :
      2 * Real.sqrt (1 + α k) * (star (optimalEpsilon sys α φ W k) * s).re =
        2 * (star (optimalEpsilon sys α φ W k) * A).re := by
    have : star (optimalEpsilon sys α φ W k) * A =
        (Real.sqrt (1 + α k) : ℂ) * (star (optimalEpsilon sys α φ W k) * s) := by
      dsimp [A]
      ring
    rw [this, Complex.re_ofReal_mul]
    ring
  have hnormA : ‖A‖ ^ 2 = (1 + α k) * signalPower sys φ W k k := by
    dsimp [A, s]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1α, signalPower_def]
  have hsinr :
      (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k) =
        (1 + α k) * signalPower sys φ W k k / B := by
    rw [mul_div_assoc, userSinr_div_one_add_userSinr_eq sys φ W k, mul_div_assoc]
  have hopt : optimalEpsilon sys α φ W k = A / (B : ℂ) := by
    simp [optimalEpsilon_apply, A, B, s]
  rw [hre, complex_quad_completion A hB (optimalEpsilon sys α φ W k), hopt, sub_self,
    norm_zero, zero_pow (by decide), mul_zero, sub_zero, hnormA, hsinr]

/-! ### Un-Contracted and Block-Contracted Quadratic Forms for RIS `l` -/

private noncomputable def stackedBeamVec (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) (l : Fin sys.numRIS) :
    Fin (sys.numRIS - l.1) × Fin (sys.numElements l) → ℂ :=
  fun p ↦ ∑ m : Fin sys.numAntennas, stackedFactorMatrix sys φ k l p m * W i m

private noncomputable def contractedBeamVec (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) (l : Fin sys.numRIS) :
    Fin (sys.numElements l) → ℂ :=
  fun n ↦ ∑ m : Fin sys.numAntennas, contractedFactorMatrix sys φ k l n m * W i m

private noncomputable def otherHopScalar (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) (l : Fin sys.numRIS) : ℂ :=
  ∑ m : Fin sys.numAntennas, otherHopChannelRow sys φ k l m * W i m

/-- Un-contracted quadratic form matrix `P_l ∈ ℂ^{((L - l) × N_l) × ((L - l) × N_l)}`
from Proposition 3 / Appendix B, summed over all user channels `k` and transmit beams `i`:
`∑_k |ε_k|² ∑_i z_{l,k,i} z_{l,k,i}^H`. -/
noncomputable def repeatedPhaseQuadMat (sys : MultiRISSystem) (_α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    Matrix (Fin (sys.numRIS - l.1) × Fin (sys.numElements l))
      (Fin (sys.numRIS - l.1) × Fin (sys.numElements l)) ℂ :=
  Matrix.of fun p q ↦
    ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
      ∑ i : Fin sys.numUsers,
        stackedBeamVec sys φ W k i l p * star (stackedBeamVec sys φ W k i l q)

theorem repeatedPhaseQuadMat_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    repeatedPhaseQuadMat sys α φ W ε l =
      Matrix.of fun p q ↦
        ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
          ∑ i : Fin sys.numUsers,
            (∑ m, stackedFactorMatrix sys φ k l p m * W i m) *
              star (∑ m, stackedFactorMatrix sys φ k l q m * W i m) := by
  unfold repeatedPhaseQuadMat stackedBeamVec
  rfl

@[simp]
theorem repeatedPhaseQuadMat_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS)
    (p q : Fin (sys.numRIS - l.1) × Fin (sys.numElements l)) :
    repeatedPhaseQuadMat sys α φ W ε l p q =
      ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
        ∑ i : Fin sys.numUsers,
          (∑ m, stackedFactorMatrix sys φ k l p m * W i m) *
            star (∑ m, stackedFactorMatrix sys φ k l q m * W i m) := by
  unfold repeatedPhaseQuadMat stackedBeamVec
  rfl

/-- Un-contracted linear coefficient vector `d_l ∈ ℂ^{((L - l) × N_l)}` from Proposition 3 /
Appendix B: `∑_k √(1 + α_k) ε_k* z_{l,k,k} - ∑_k |ε_k|² ∑_i z_{l,k,i} c_{l,k,i}*`. -/
noncomputable def repeatedPhaseLinearVec (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    Fin (sys.numRIS - l.1) × Fin (sys.numElements l) → ℂ :=
  fun p ↦
    (∑ k : Fin sys.numUsers,
      (Real.sqrt (1 + α k) : ℂ) * star (ε k) * stackedBeamVec sys φ W k k l p) -
    ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
      ∑ i : Fin sys.numUsers,
        stackedBeamVec sys φ W k i l p * star (otherHopScalar sys φ W k i l)

theorem repeatedPhaseLinearVec_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    repeatedPhaseLinearVec sys α φ W ε l =
      fun p ↦
        (∑ k : Fin sys.numUsers,
          (Real.sqrt (1 + α k) : ℂ) * star (ε k) *
            (∑ m, stackedFactorMatrix sys φ k l p m * W k m)) -
        ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
          ∑ i : Fin sys.numUsers,
            (∑ m, stackedFactorMatrix sys φ k l p m * W i m) *
              star (∑ m, otherHopChannelRow sys φ k l m * W i m) := by
  unfold repeatedPhaseLinearVec stackedBeamVec otherHopScalar
  rfl

@[simp]
theorem repeatedPhaseLinearVec_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (p : Fin (sys.numRIS - l.1) × Fin (sys.numElements l)) :
    repeatedPhaseLinearVec sys α φ W ε l p =
      (∑ k : Fin sys.numUsers,
        (Real.sqrt (1 + α k) : ℂ) * star (ε k) *
          (∑ m, stackedFactorMatrix sys φ k l p m * W k m)) -
      ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
        ∑ i : Fin sys.numUsers,
          (∑ m, stackedFactorMatrix sys φ k l p m * W i m) *
            star (∑ m, otherHopChannelRow sys φ k l m * W i m) := by
  unfold repeatedPhaseLinearVec stackedBeamVec otherHopScalar
  rfl

/-- Block-contracted quadratic form matrix `P̃_l ∈ ℂ^{N_l × N_l}` acting on the independent
phase vector `φ_l`: `∑_k |ε_k|² ∑_i z̃_{l,k,i} z̃_{l,k,i}^H`, where `z̃_{l,k,i} = Ã_{l,k} w_i`. -/
noncomputable def contractedPhaseQuadMat (sys : MultiRISSystem) (_α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    Matrix (Fin (sys.numElements l)) (Fin (sys.numElements l)) ℂ :=
  Matrix.of fun n j ↦
    ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
      ∑ i : Fin sys.numUsers,
        contractedBeamVec sys φ W k i l n * star (contractedBeamVec sys φ W k i l j)

theorem contractedPhaseQuadMat_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    contractedPhaseQuadMat sys α φ W ε l =
      Matrix.of fun n j ↦
        ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
          ∑ i : Fin sys.numUsers,
            (∑ m, contractedFactorMatrix sys φ k l n m * W i m) *
              star (∑ m, contractedFactorMatrix sys φ k l j m * W i m) := by
  unfold contractedPhaseQuadMat contractedBeamVec
  rfl

@[simp]
theorem contractedPhaseQuadMat_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n j : Fin (sys.numElements l)) :
    contractedPhaseQuadMat sys α φ W ε l n j =
      ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
        ∑ i : Fin sys.numUsers,
          (∑ m, contractedFactorMatrix sys φ k l n m * W i m) *
            star (∑ m, contractedFactorMatrix sys φ k l j m * W i m) := by
  unfold contractedPhaseQuadMat contractedBeamVec
  rfl

/-- Block-contracted linear coefficient vector `d̃_l ∈ ℂ^{N_l}` acting on `φ_l`:
`∑_k √(1 + α_k) ε_k* z̃_{l,k,k} - ∑_k |ε_k|² ∑_i z̃_{l,k,i} c_{l,k,i}*`. -/
noncomputable def contractedPhaseLinearVec (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    Fin (sys.numElements l) → ℂ :=
  fun n ↦
    (∑ k : Fin sys.numUsers,
      (Real.sqrt (1 + α k) : ℂ) * star (ε k) * contractedBeamVec sys φ W k k l n) -
    ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
      ∑ i : Fin sys.numUsers,
        contractedBeamVec sys φ W k i l n * star (otherHopScalar sys φ W k i l)

theorem contractedPhaseLinearVec_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    contractedPhaseLinearVec sys α φ W ε l =
      fun n ↦
        (∑ k : Fin sys.numUsers,
          (Real.sqrt (1 + α k) : ℂ) * star (ε k) *
            (∑ m, contractedFactorMatrix sys φ k l n m * W k m)) -
        ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
          ∑ i : Fin sys.numUsers,
            (∑ m, contractedFactorMatrix sys φ k l n m * W i m) *
              star (∑ m, otherHopChannelRow sys φ k l m * W i m) := by
  unfold contractedPhaseLinearVec contractedBeamVec otherHopScalar
  rfl

@[simp]
theorem contractedPhaseLinearVec_apply (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) :
    contractedPhaseLinearVec sys α φ W ε l n =
      (∑ k : Fin sys.numUsers,
        (Real.sqrt (1 + α k) : ℂ) * star (ε k) *
          (∑ m, contractedFactorMatrix sys φ k l n m * W k m)) -
      ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
        ∑ i : Fin sys.numUsers,
          (∑ m, contractedFactorMatrix sys φ k l n m * W i m) *
            star (∑ m, otherHopChannelRow sys φ k l m * W i m) := by
  unfold contractedPhaseLinearVec contractedBeamVec otherHopScalar
  rfl

/-- Constant offset `2 Re(q₁) - c₁` of `f_{3.2b}(φ, ε)` independent of `φ_l` (Appendix B). -/
noncomputable def contractedPhaseConstTerm (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) : ℝ :=
  2 * (∑ k : Fin sys.numUsers,
      (Real.sqrt (1 + α k) : ℂ) * star (ε k) * otherHopScalar sys φ W k k l).re -
    ∑ k : Fin sys.numUsers, ‖ε k‖ ^ 2 *
      ((∑ i : Fin sys.numUsers, ‖otherHopScalar sys φ W k i l‖ ^ 2) + sys.noisePower)

theorem contractedPhaseConstTerm_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    contractedPhaseConstTerm sys α φ W ε l =
      2 * (∑ k : Fin sys.numUsers,
          (Real.sqrt (1 + α k) : ℂ) * star (ε k) *
            (∑ m, otherHopChannelRow sys φ k l m * W k m)).re -
        ∑ k : Fin sys.numUsers, ‖ε k‖ ^ 2 *
          ((∑ i : Fin sys.numUsers, ‖∑ m, otherHopChannelRow sys φ k l m * W i m‖ ^ 2) +
            sys.noisePower) := by
  unfold contractedPhaseConstTerm otherHopScalar
  rfl

/-- Effective coordinate linear coefficient `η̃_{l,n} = d̃_{l,n} - ∑_{j ≠ n} P̃_{l,n,j} φ_{l,j}*`
governing single-element phase optimization at `(l, n)`. -/
noncomputable def contractedPhaseEta (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) : ℂ :=
  contractedPhaseLinearVec sys α φ W ε l n -
    ∑ j ∈ Finset.univ.erase n, contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j)

theorem contractedPhaseEta_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) :
    contractedPhaseEta sys α φ W ε l n =
      contractedPhaseLinearVec sys α φ W ε l n -
        ∑ j ∈ Finset.univ.erase n, contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j) := by
  unfold contractedPhaseEta
  rfl

/-- Un-contracted coordinate coefficient `η_n = d_{l,(0,n)} - ∑_{p ≠ (0,n)} P_{l,(0,n),p} φ̄_{l,p}*`
written in Proposition 3. -/
noncomputable def uncontractedPhaseEta (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) : ℂ :=
  let p₀ : Fin (sys.numRIS - l.1) × Fin (sys.numElements l) := (⟨0, by omega⟩, n)
  repeatedPhaseLinearVec sys α φ W ε l p₀ -
    ∑ q ∈ Finset.univ.erase p₀,
      repeatedPhaseQuadMat sys α φ W ε l p₀ q * star (repeatedPhaseRow sys φ l q)

theorem uncontractedPhaseEta_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) :
    uncontractedPhaseEta sys α φ W ε l n =
      repeatedPhaseLinearVec sys α φ W ε l (⟨0, by omega⟩, n) -
        ∑ q ∈ Finset.univ.erase ((⟨0, by omega⟩, n) :
            Fin (sys.numRIS - l.1) × Fin (sys.numElements l)),
          repeatedPhaseQuadMat sys α φ W ε l (⟨0, by omega⟩, n) q *
            star (repeatedPhaseRow sys φ l q) := by
  unfold uncontractedPhaseEta
  rfl

/-- Hermitian symmetry `P̃_l^H = P̃_l` of the block-contracted quadratic form matrix. -/
theorem contractedPhaseQuadMat_isHermitian (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) :
    (contractedPhaseQuadMat sys α φ W ε l).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext n j
  simp only [Matrix.conjTranspose_apply, contractedPhaseQuadMat_apply, star_sum, star_mul',
    star_star]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnorm : star ((‖ε k‖ ^ 2 : ℂ)) = (‖ε k‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal]
  rw [hnorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma contractedPhaseQuadMat_update_self (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    contractedPhaseQuadMat sys α (Function.update φ l v) W ε l =
      contractedPhaseQuadMat sys α φ W ε l := by
  ext n j
  simp only [contractedPhaseQuadMat_apply, contractedFactorMatrix_update_self sys φ _ l v]

private lemma contractedPhaseLinearVec_update_self (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    contractedPhaseLinearVec sys α (Function.update φ l v) W ε l =
      contractedPhaseLinearVec sys α φ W ε l := by
  ext n
  simp only [contractedPhaseLinearVec_apply, contractedFactorMatrix_update_self sys φ _ l v,
    otherHopChannelRow_update_self sys φ _ l v]

private lemma contractedPhaseConstTerm_update_self (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) (v : Fin (sys.numElements l) → ℂ) :
    contractedPhaseConstTerm sys α (Function.update φ l v) W ε l =
      contractedPhaseConstTerm sys α φ W ε l := by
  simp only [contractedPhaseConstTerm_def, otherHopChannelRow_update_self sys φ _ l v]

private lemma equivChannel_dot_beam_eq_contracted (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) (l : Fin sys.numRIS) :
    (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W i m) =
      (∑ n : Fin (sys.numElements l), φ l n * contractedBeamVec sys φ W k i l n) +
        otherHopScalar sys φ W k i l := by
  rw [equivChannelRow_eq_contracted_reformulation sys φ k l]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, otherHopScalar, contractedBeamVec,
    Matrix.vecMul, dotProduct]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma complex_norm_sq_add (u c : ℂ) :
    ‖u + c‖ ^ 2 = (u * star u).re + 2 * (u * star c).re + ‖c‖ ^ 2 := by
  rw [complex_norm_sq_eq_re_im (u + c), complex_norm_sq_eq_re_im c]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma sum_comm_two {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := Finset.sum_comm

/-- Quadratic-form representation of `f_{3.2b}(φ, ε)` with respect to the `l`-th RIS phase vector
`φ_l` (Appendix B):
`f_{3.2b}(φ, ε) = - Re(φ_l P̃_l φ_l^H) + 2 Re(φ_l d̃_l) + const_l`. -/
theorem quadTransformPhaseObj_eq_contractedQuadraticForm (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) :
    quadTransformPhaseObj sys α φ W ε =
      -(∑ n : Fin (sys.numElements l), ∑ j : Fin (sys.numElements l),
          φ l n * contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j)).re +
        2 * (∑ n : Fin (sys.numElements l),
          φ l n * contractedPhaseLinearVec sys α φ W ε l n).re +
        contractedPhaseConstTerm sys α φ W ε l := by
  have hquad_sum :
      (∑ n : Fin (sys.numElements l), ∑ j : Fin (sys.numElements l),
          φ l n * contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j)).re =
        ∑ k : Fin sys.numUsers, ‖ε k‖ ^ 2 *
          ∑ i : Fin sys.numUsers,
            ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
              star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re := by
    have hEq :
        (∑ n : Fin (sys.numElements l), ∑ j : Fin (sys.numElements l),
            φ l n * contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j)) =
          ∑ k : Fin sys.numUsers, (‖ε k‖ ^ 2 : ℂ) *
            ∑ i : Fin sys.numUsers,
              (∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
                star (∑ j, φ l j * contractedBeamVec sys φ W k i l j) := by
      let term (n j : Fin (sys.numElements l)) (k i : Fin sys.numUsers) : ℂ :=
        φ l n * (contractedBeamVec sys φ W k i l n *
          star (contractedBeamVec sys φ W k i l j)) * star (φ l j)
      have hterm : ∀ (k i : Fin sys.numUsers),
          (∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
            star (∑ j, φ l j * contractedBeamVec sys φ W k i l j) =
          ∑ n, ∑ j, term n j k i := by
        intro k i
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [term]
        rw [map_mul]
        ring
      calc
        (∑ n, ∑ j, φ l n * contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j))
          = ∑ n, ∑ j, ∑ k, (‖ε k‖ ^ 2 : ℂ) * ∑ i, term n j k i := by
              refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [contractedPhaseQuadMat_apply]
              rw [Finset.mul_sum, Finset.sum_mul (s := (Finset.univ : Finset (Fin sys.numUsers)))]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_left_comm (φ l n), mul_assoc (‖ε k‖ ^ 2 : ℂ) (φ l n * _)]
              congr 1
              rw [Finset.mul_sum, Finset.sum_mul (s := (Finset.univ : Finset (Fin sys.numUsers)))]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp [term, contractedBeamVec]
        _ = ∑ k, ∑ n, ∑ j, (‖ε k‖ ^ 2 : ℂ) * ∑ i, term n j k i :=
              sum_comm_two _
        _ = ∑ k, (‖ε k‖ ^ 2 : ℂ) * ∑ n, ∑ j, ∑ i, term n j k i := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [← Finset.mul_sum]
        _ = ∑ k, (‖ε k‖ ^ 2 : ℂ) * ∑ i, ∑ n, ∑ j, term n j k i := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sum_comm_two]
        _ = ∑ k, (‖ε k‖ ^ 2 : ℂ) * ∑ i,
              (∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
                star (∑ j, φ l j * contractedBeamVec sys φ W k i l j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ (hterm k i).symm
    rw [hEq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : ((‖ε k‖ ^ 2 : ℂ) * ∑ i, (∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
        star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re =
      ‖ε k‖ ^ 2 * (∑ i, (∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
        star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [this, Complex.re_sum]
  have hlin_sum :
      (∑ n : Fin (sys.numElements l), φ l n * contractedPhaseLinearVec sys α φ W ε l n).re =
        ∑ k : Fin sys.numUsers,
          (Real.sqrt (1 + α k) *
              (star (ε k) * (∑ n, φ l n * contractedBeamVec sys φ W k k l n)).re -
            ‖ε k‖ ^ 2 * ∑ i : Fin sys.numUsers,
              ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
                star (otherHopScalar sys φ W k i l)).re) := by
    have hEq :
        (∑ n : Fin (sys.numElements l), φ l n * contractedPhaseLinearVec sys α φ W ε l n) =
          ∑ k : Fin sys.numUsers,
            ((Real.sqrt (1 + α k) : ℂ) *
                (star (ε k) * (∑ n, φ l n * contractedBeamVec sys φ W k k l n)) -
              (‖ε k‖ ^ 2 : ℂ) * ∑ i : Fin sys.numUsers,
                (∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
                  star (otherHopScalar sys φ W k i l)) := by
      trans (∑ n, ∑ k,
        ((Real.sqrt (1 + α k) : ℂ) * (star (ε k) * (φ l n * contractedBeamVec sys φ W k k l n)) -
          (‖ε k‖ ^ 2 : ℂ) * ∑ i,
            (φ l n * contractedBeamVec sys φ W k i l n) * star (otherHopScalar sys φ W k i l)))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        unfold contractedPhaseLinearVec
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        · ring
        · rw [← mul_assoc, mul_comm (φ l n), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul]
    rw [hEq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.sub_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Complex.re_sum]
  rw [hquad_sum, hlin_sum, quadTransformPhaseObj_def]
  have hlhs :
      -(∑ k : Fin sys.numUsers, ‖ε k‖ ^ 2 *
          ∑ i : Fin sys.numUsers,
            ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
              star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re) +
        2 * (∑ k : Fin sys.numUsers,
          (Real.sqrt (1 + α k) *
              (star (ε k) * (∑ n, φ l n * contractedBeamVec sys φ W k k l n)).re -
            ‖ε k‖ ^ 2 * ∑ i : Fin sys.numUsers,
              ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
                star (otherHopScalar sys φ W k i l)).re)) +
        contractedPhaseConstTerm sys α φ W ε l =
      ∑ k : Fin sys.numUsers,
        (-(‖ε k‖ ^ 2 * ∑ i, ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
              star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re) +
          2 * (Real.sqrt (1 + α k) *
              (star (ε k) * (∑ n, φ l n * contractedBeamVec sys φ W k k l n)).re -
            ‖ε k‖ ^ 2 * ∑ i, ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
              star (otherHopScalar sys φ W k i l)).re) +
          (2 * ((Real.sqrt (1 + α k) : ℂ) * star (ε k) * otherHopScalar sys φ W k k l).re -
            ‖ε k‖ ^ 2 * ((∑ i, ‖otherHopScalar sys φ W k i l‖ ^ 2) + sys.noisePower))) := by
    unfold contractedPhaseConstTerm
    rw [Complex.re_sum]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add, mul_neg,
      Finset.mul_sum]
  rw [hlhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [totalReceivedPowerPlusNoise_def]
  have hsig_k :
      (star (ε k) * (∑ m, equivChannelRow sys φ k m * W k m)).re =
        (star (ε k) * (∑ n, φ l n * contractedBeamVec sys φ W k k l n)).re +
          (star (ε k) * otherHopScalar sys φ W k k l).re := by
    rw [equivChannel_dot_beam_eq_contracted sys φ W k k l, mul_add, Complex.add_re]
  have hq1 :
      ((Real.sqrt (1 + α k) : ℂ) * star (ε k) * otherHopScalar sys φ W k k l).re =
        Real.sqrt (1 + α k) * (star (ε k) * otherHopScalar sys φ W k k l).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hpow_sum :
      (∑ i : Fin sys.numUsers, signalPower sys φ W k i) =
        (∑ i, ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
            star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re) +
          2 * (∑ i, ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
            star (otherHopScalar sys φ W k i l)).re) +
          (∑ i, ‖otherHopScalar sys φ W k i l‖ ^ 2) := by
    trans (∑ i : Fin sys.numUsers,
      (((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
          star (∑ j, φ l j * contractedBeamVec sys φ W k i l j)).re +
        2 * ((∑ n, φ l n * contractedBeamVec sys φ W k i l n) *
          star (otherHopScalar sys φ W k i l)).re +
        ‖otherHopScalar sys φ W k i l‖ ^ 2))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [signalPower_def, equivChannel_dot_beam_eq_contracted sys φ W k i l]
      exact complex_norm_sq_add _ _
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsig_k, hq1, hpow_sum]
  ring

private lemma hermitian_quadForm_singleCoord_diff {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : P.IsHermitian) (d v : Fin N → ℂ) (n : Fin N) (hv : ‖v n‖ = 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    let v' := Function.update v n z
    (-(∑ i, ∑ j, v' i * P i j * star (v' j)).re + 2 * (∑ i, v' i * d i).re) -
      (-(∑ i, ∑ j, v i * P i j * star (v j)).re + 2 * (∑ i, v i * d i).re) =
      2 * ((z - v n) * (d n - ∑ j ∈ Finset.univ.erase n, P n j * star (v j))).re := by
  intro v'
  have hlin :
      (∑ i, v' i * d i) - (∑ i, v i * d i) = (z - v n) * d n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
      ← Finset.add_sum_erase _ (fun i ↦ v i * d i) (Finset.mem_univ n)]
    have herase :
        ∑ i ∈ Finset.univ.erase n, v' i * d i = ∑ i ∈ Finset.univ.erase n, v i * d i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [v', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase]
    simp only [v', Function.update_self]
    ring
  have hquad_split : ∀ w : Fin N → ℂ,
      (∑ i, ∑ j, w i * P i j * star (w j)) =
        w n * P n n * star (w n) +
          (∑ j ∈ Finset.univ.erase n, w n * P n j * star (w j)) +
          (∑ i ∈ Finset.univ.erase n, w i * P i n * star (w n)) +
          (∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase n, w i * P i j * star (w j)) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    rw [← Finset.add_sum_erase _ (fun j ↦ w n * P n j * star (w j)) (Finset.mem_univ n)]
    have hinner :
        (∑ i ∈ Finset.univ.erase n, ∑ j, w i * P i j * star (w j)) =
          (∑ i ∈ Finset.univ.erase n, w i * P i n * star (w n)) +
            ∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase n, w i * P i j * star (w j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    rw [hinner]
    ring
  have hdiag : z * P n n * star z = v n * P n n * star (v n) := by
    have hz1 : z * star z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', hz]
      norm_num
    have hv1 : v n * star (v n) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', hv]
      norm_num
    calc
      z * P n n * star z = (z * star z) * P n n := by ring
      _ = (v n * star (v n)) * P n n := by rw [hz1, hv1]
      _ = v n * P n n * star (v n) := by ring
  have hoff1 :
      (∑ j ∈ Finset.univ.erase n, v' n * P n j * star (v' j)) =
        z * ∑ j ∈ Finset.univ.erase n, P n j * star (v j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Finset.ne_of_mem_erase hj
    simp only [v', Function.update_self, Function.update_of_ne hjn]
    ring
  have hoff1_v :
      (∑ j ∈ Finset.univ.erase n, v n * P n j * star (v j)) =
        v n * ∑ j ∈ Finset.univ.erase n, P n j * star (v j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff2 : ∀ w : Fin N → ℂ,
      (∑ i ∈ Finset.univ.erase n, w i * P i n * star (w n)) =
        star (∑ j ∈ Finset.univ.erase n, w n * P n j * star (w j)) := by
    intro w
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hPin : P i n = star (P n i) := by
      have := congrArg (fun M ↦ M i n) hP.symm
      simpa [Matrix.conjTranspose_apply] using this
    rw [hPin]
    simp only [star_mul', star_star]
    ring
  have hoff_rest :
      (∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase n, v' i * P i j * star (v' j)) =
        ∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase n, v i * P i j * star (v j) := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp [v', Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hquad_diff :
      (∑ i, ∑ j, v' i * P i j * star (v' j)).re -
        (∑ i, ∑ j, v i * P i j * star (v j)).re =
        2 * ((z - v n) * ∑ j ∈ Finset.univ.erase n, P n j * star (v j)).re := by
    rw [hquad_split v', hquad_split v, hoff2 v', hoff2 v, hoff_rest, hoff1, hoff1_v]
    simp only [v', Function.update_self]
    rw [hdiag]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    have hsub :
        (z * ∑ j ∈ Finset.univ.erase n, P n j * (starRingEnd ℂ) (v j)).re -
          (v n * ∑ j ∈ Finset.univ.erase n, P n j * (starRingEnd ℂ) (v j)).re =
          ((z - v n) * ∑ j ∈ Finset.univ.erase n, P n j * (starRingEnd ℂ) (v j)).re := by
      rw [sub_mul, Complex.sub_re]
    linarith
  have hlin_re :
      (∑ i, v' i * d i).re - (∑ i, v i * d i).re = ((z - v n) * d n).re := by
    rw [← Complex.sub_re, hlin]
  have hgoal_rhs :
      ((z - v n) * (d n - ∑ j ∈ Finset.univ.erase n, P n j * star (v j))).re =
        ((z - v n) * d n).re -
          ((z - v n) * ∑ j ∈ Finset.univ.erase n, P n j * star (v j)).re := by
    rw [mul_sub, Complex.sub_re]
  rw [hgoal_rhs]
  linarith

/-- Single-coordinate difference identity (Appendix B) for `f_{3.2b}`: when `‖φ l n‖ = 1` and
`‖z‖ = 1`, updating coordinate `(l, n)` to `z` changes `f_{3.2b}` by exactly
`2 Re((z - φ l n) η̃_{l,n})`. -/
theorem quadTransformPhaseObj_singleCoord_decomp (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) (n : Fin (sys.numElements l))
    (hφn : ‖φ l n‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    quadTransformPhaseObj sys α (Function.update φ l (Function.update (φ l) n z)) W ε -
      quadTransformPhaseObj sys α φ W ε =
      2 * ((z - φ l n) * contractedPhaseEta sys α φ W ε l n).re := by
  let v' := Function.update (φ l) n z
  let φ' := Function.update φ l v'
  rw [quadTransformPhaseObj_eq_contractedQuadraticForm sys α φ' W ε l,
    quadTransformPhaseObj_eq_contractedQuadraticForm sys α φ W ε l]
  have hP : contractedPhaseQuadMat sys α φ' W ε l = contractedPhaseQuadMat sys α φ W ε l :=
    contractedPhaseQuadMat_update_self sys α φ W ε l v'
  have hd : contractedPhaseLinearVec sys α φ' W ε l = contractedPhaseLinearVec sys α φ W ε l :=
    contractedPhaseLinearVec_update_self sys α φ W ε l v'
  have hc : contractedPhaseConstTerm sys α φ' W ε l = contractedPhaseConstTerm sys α φ W ε l :=
    contractedPhaseConstTerm_update_self sys α φ W ε l v'
  have hφ'l : φ' l = v' := Function.update_self l v' φ
  rw [hP, hd, hc, hφ'l, contractedPhaseEta_def]
  have hdiff := hermitian_quadForm_singleCoord_diff
    (contractedPhaseQuadMat sys α φ W ε l)
    (contractedPhaseQuadMat_isHermitian sys α φ W ε l)
    (contractedPhaseLinearVec sys α φ W ε l) (φ l) n hφn z hz
  dsimp only at hdiff
  linarith

/-! ### Unit-Modulus Phase Projection and Proposition 3 Optimality -/

/-- Closed-form unit-modulus phase projection maximizing `z ↦ Re(z η)` over `|z| = 1`:
equals `1` if `η = 0` and `η* / ‖η‖ = e^{-j ∠ η}` otherwise (Proposition 3). -/
noncomputable def unitPhaseProj (η : ℂ) : ℂ :=
  if η = 0 then 1 else star η / (‖η‖ : ℂ)

theorem unitPhaseProj_def (η : ℂ) :
    unitPhaseProj η = if η = 0 then 1 else star η / (‖η‖ : ℂ) := by
  unfold unitPhaseProj
  rfl

/-- `unitPhaseProj η` always lies on the complex unit circle `‖unitPhaseProj η‖ = 1`. -/
@[simp]
theorem norm_unitPhaseProj (η : ℂ) : ‖unitPhaseProj η‖ = 1 := by
  rw [unitPhaseProj_def]
  split_ifs with hη
  · simp
  · have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos),
      div_self (ne_of_gt hpos)]

/-- `Re(unitPhaseProj η * η) = ‖η‖` for every `η : ℂ`. -/
theorem re_unitPhaseProj_mul (η : ℂ) : (unitPhaseProj η * η).re = ‖η‖ := by
  rw [unitPhaseProj_def]
  split_ifs with hη
  · subst hη
    simp
  · have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hconj : star η * η = ((‖η‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.normSq_eq_norm_sq]
      norm_cast
      rw [Complex.normSq_eq_norm_sq]
    have hdiv : star η / (‖η‖ : ℂ) * η = (star η * η) / (‖η‖ : ℂ) := div_mul_eq_mul_div _ _ _
    rw [hdiv, hconj, Complex.div_ofReal_re, Complex.ofReal_re, sq,
      mul_div_cancel_right₀ _ (ne_of_gt hpos)]

/-- Cauchy–Schwarz optimality on the unit circle: `Re(z η) ≤ Re(unitPhaseProj η * η)` for every
`z : ℂ` with `‖z‖ = 1`. -/
theorem re_mul_le_re_unitPhaseProj_mul {z : ℂ} (hz : ‖z‖ = 1) (η : ℂ) :
    (z * η).re ≤ (unitPhaseProj η * η).re := by
  rw [re_unitPhaseProj_mul]
  calc
    (z * η).re ≤ ‖z * η‖ := Complex.re_le_norm (z * η)
    _ = ‖z‖ * ‖η‖ := norm_mul z η
    _ = ‖η‖ := by rw [hz, one_mul]

/-- Polar angle representation `unitPhaseProj η = e^{-j ∠ η}` (Proposition 3) for nonzero `η`. -/
theorem unitPhaseProj_eq_exp_neg_arg {η : ℂ} (hη : η ≠ 0) :
    unitPhaseProj η = Complex.exp (-Complex.I * Complex.arg η) := by
  rw [unitPhaseProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hη)]
  have hnorm_ne : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη)
  have hpolar : (‖η‖ : ℂ) * Complex.exp ((Complex.arg η : ℂ) * Complex.I) = η :=
    Complex.norm_mul_exp_arg_mul_I η
  have hconj := congrArg star hpolar
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, mul_neg] at hconj
  have hexp_arg :
      -((Complex.arg η : ℂ) * Complex.I) = -Complex.I * (Complex.arg η : ℂ) := by ring
  rw [Complex.star_def, ← hconj, hexp_arg, mul_div_cancel_left₀ _ hnorm_ne]

/-- Coordinate passive-beamforming update of Proposition 3 at RIS `l`, element `n`, setting
`φ'_{l,n} = unitPhaseProj (contractedPhaseEta sys α φ W ε l n)` while fixing all other phases. -/
noncomputable def coordPhaseUpdate (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) : PhaseConfig sys :=
  Function.update φ l (Function.update (φ l) n
    (unitPhaseProj (contractedPhaseEta sys α φ W ε l n)))

theorem coordPhaseUpdate_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) :
    coordPhaseUpdate sys α φ W ε l n =
      Function.update φ l (Function.update (φ l) n
        (unitPhaseProj (contractedPhaseEta sys α φ W ε l n))) := by
  unfold coordPhaseUpdate
  rfl

/-- `coordPhaseUpdate` preserves the unit-modulus constraint `|φ_{l',n'}| = 1` across all RISs
and elements. -/
theorem coordPhaseUpdate_isUnitModulus (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (hφ : IsUnitModulusPhase sys φ) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) :
    IsUnitModulusPhase sys (coordPhaseUpdate sys α φ W ε l n) := by
  rw [isUnitModulusPhase_def] at hφ ⊢
  intro l' n'
  rw [coordPhaseUpdate_def]
  by_cases hl : l' = l
  · subst hl
    rw [Function.update_self]
    by_cases hn : n' = n
    · subst hn
      rw [Function.update_self, norm_unitPhaseProj]
    · rw [Function.update_of_ne hn]
      exact hφ l' n'
  · rw [Function.update_of_ne hl]
    exact hφ l' n'

/-- Proposition 3 (Coordinate Optimality): For fixed `(α, W, ε)` and any unit-modulus `φ` at
`(l, n)`, `coordPhaseUpdate` globally maximizes `z ↦ f_{3.2b}(φ_{l,n ← z}, ε)` over all unit-modulus
complex phases `‖z‖ = 1`. -/
theorem prop3_coordPhaseUpdate_maximizes (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (ε : Fin sys.numUsers → ℂ)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) (hφn : ‖φ l n‖ = 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    quadTransformPhaseObj sys α (Function.update φ l (Function.update (φ l) n z)) W ε ≤
      quadTransformPhaseObj sys α (coordPhaseUpdate sys α φ W ε l n) W ε := by
  let η := contractedPhaseEta sys α φ W ε l n
  have h1 := quadTransformPhaseObj_singleCoord_decomp sys α φ W ε l n hφn hz
  have h2 := quadTransformPhaseObj_singleCoord_decomp sys α φ W ε l n hφn (norm_unitPhaseProj η)
  rw [coordPhaseUpdate_def]
  have hle : ((z - φ l n) * η).re ≤ ((unitPhaseProj η - φ l n) * η).re := by
    rw [sub_mul, sub_mul, Complex.sub_re, Complex.sub_re]
    linarith [re_mul_le_re_unitPhaseProj_mul hz η]
  linarith

/-- On the final RIS (`l.1 + 1 = sys.numRIS`, i.e., `l = L` in 1-indexed notation where only a
single hop block exists), `contractedPhaseEta` coincides identically with the un-contracted
formula `uncontractedPhaseEta` of Proposition 3. -/
theorem prop3_lastRIS_matches_uncontracted_eta (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (φ : PhaseConfig sys) (W : BeamformingConfig sys)
    (ε : Fin sys.numUsers → ℂ) (l : Fin sys.numRIS) (hl : l.1 + 1 = sys.numRIS)
    (n : Fin (sys.numElements l)) :
    contractedPhaseEta sys α φ W ε l n = uncontractedPhaseEta sys α φ W ε l n := by
  let d₀ : Fin (sys.numRIS - l.1) := ⟨0, by omega⟩
  have huniv_d : (Finset.univ : Finset (Fin (sys.numRIS - l.1))) = {d₀} := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    dsimp [d₀]
    omega
  have hA : ∀ (k : Fin sys.numUsers) (j : Fin (sys.numElements l)) (m : Fin sys.numAntennas),
      contractedFactorMatrix sys φ k l j m = stackedFactorMatrix sys φ k l (d₀, j) m := by
    intro k j m
    rw [contractedFactorMatrix_apply, huniv_d, Finset.sum_singleton]
  have hd_eq : contractedPhaseLinearVec sys α φ W ε l n =
      repeatedPhaseLinearVec sys α φ W ε l (d₀, n) := by
    simp only [contractedPhaseLinearVec_apply, repeatedPhaseLinearVec_apply, hA]
  have hP_eq : ∀ j : Fin (sys.numElements l),
      contractedPhaseQuadMat sys α φ W ε l n j =
        repeatedPhaseQuadMat sys α φ W ε l (d₀, n) (d₀, j) := by
    intro j
    simp only [contractedPhaseQuadMat_apply, repeatedPhaseQuadMat_apply, hA]
  rw [contractedPhaseEta_def, uncontractedPhaseEta_def]
  change contractedPhaseLinearVec sys α φ W ε l n -
      ∑ j ∈ Finset.univ.erase n, contractedPhaseQuadMat sys α φ W ε l n j * star (φ l j) =
    repeatedPhaseLinearVec sys α φ W ε l (d₀, n) -
      ∑ q ∈ Finset.univ.erase (d₀, n),
        repeatedPhaseQuadMat sys α φ W ε l (d₀, n) q * star (repeatedPhaseRow sys φ l q)
  rw [hd_eq]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ (d₀, j))
    (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ hEq ↦ (Prod.mk.inj hEq).2)
    (fun q hq ↦ ?_)
    (fun j _ ↦ ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    intro hEq
    exact hj (Prod.mk.inj hEq).2
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
    have hqd : q.1 = d₀ := by
      ext
      dsimp [d₀]
      omega
    have hqn : q.2 ≠ n := by
      intro hEq
      apply hq
      ext
      · rw [hqd]
      · exact congrArg Fin.val hEq
    exact ⟨q.2, Finset.mem_erase.mpr ⟨hqn, Finset.mem_univ _⟩, Prod.ext hqd.symm rfl⟩
  · rw [hP_eq j, repeatedPhaseRow_apply]

/-- Monotonicity of the Lagrangian dual objective `f₂(α, W, φ)` under the coordinate passive
beamforming update of Proposition 3 with optimal auxiliary variable `ε = optimalEpsilon`. -/
theorem prop3_coordPhaseUpdate_increases_lagrangianDualObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (hα : ∀ k, -1 ≤ α k) (φ : PhaseConfig sys)
    (hφ : IsUnitModulusPhase sys φ) (W : BeamformingConfig sys)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) :
    let ε := optimalEpsilon sys α φ W
    let φ' := coordPhaseUpdate sys α φ W ε l n
    lagrangianDualObj sys α φ W ≤ lagrangianDualObj sys α φ' W := by
  intro ε φ'
  have hφn : ‖φ l n‖ = 1 := by
    rw [isUnitModulusPhase_def] at hφ
    exact hφ l n
  have hself : Function.update φ l (Function.update (φ l) n (φ l n)) = φ := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have hstep1 :
      (∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k)) =
        quadTransformPhaseObj sys α φ W ε :=
    (quadTransformPhaseObj_optimalEpsilon_eq sys α hα φ W).symm
  have hstep2 : quadTransformPhaseObj sys α φ W ε ≤ quadTransformPhaseObj sys α φ' W ε := by
    have hmax := prop3_coordPhaseUpdate_maximizes sys α φ W ε l n hφn hφn
    rw [hself] at hmax
    exact hmax
  have hstep3 :
      quadTransformPhaseObj sys α φ' W ε ≤
        ∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ' W k / (1 + userSinr sys φ' W k) :=
    quadTransformPhaseObj_le_weightedSinrSumObj sys α hα φ' W ε
  have hw_le :
      (∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k)) ≤
        ∑ k : Fin sys.numUsers, (1 + α k) * userSinr sys φ' W k / (1 + userSinr sys φ' W k) :=
    le_trans (le_of_eq hstep1) (le_trans hstep2 hstep3)
  rw [lagrangianDualObj_def, lagrangianDualObj_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

end Papers.arxiv_2209_15156
