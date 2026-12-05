module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Fisher, Anuradha M. Annaswamy,
   "Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners",
   arXiv:2204.12634, https://arxiv.org/abs/2204.12634. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12634.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real

/-!
# Error Models, Preliminary Lemmas, and Loss Geometry (`arXiv:2204.12634`)

Formalization of Sections 2, 3, and 4 (equations `(1)`–`(20)`) of Fisher and Annaswamy,
*Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners*
(`arXiv:2204.12634`).

## Main declarations

- `PlantAssumptions`: standing controllability, full-column-rank `B`, and global Lipschitz
  nonlinearity assumptions (`asn:plant_assumptions`).
- `mulVec_injective_of_linearIndependent_cols`, `posDef_transpose_mul_self_of_linearIndependent`,
  `transpose_mul_self_inv_mul_transpose_mulVec`: invertibility of `Bᵀ * B` and left-inversion.
- `plantStep_optimalControl`, `tendsto_norm_stateError_optimalControl`: ideal feedback linearization
  and exact reference-model tracking when parameters are known (`eqn:optimal_feedback`).
- `adaptivePlantState_succ_eq_rearranged`, `adaptiveStateError_succ_eq`,
  `adaptivePredictionError_eq_thetaTilde_mulVec`,
  `adaptiveStateError_succ_eq_add_predictionError`: dynamical error model (`eqn:error_model_2`)
  and equivalent algebraic error model (`eqn:error_model_1`, `eqn:error_model_2_1`).
- `pro_dlyap`: discrete-time Lyapunov characterization of Schur stability (`pro:dlyap`).
- `lem_phi_O_x`: quadratic growth bound `‖φ_k‖² ≤ C ‖x_{pk}‖²` (`lem:phi_O_x`).
- `convexOn_lossFn`, `isLipschitzGrad_lossFn`, `convexOn_normLossFn`,
  `isLipschitzGrad_normLossFn`: convexity and smoothness (`1`-smoothness of the normalized loss
  `f̄_k`) in the Frobenius inner product space (`4_gd_adaptive_control.tex`).

## Source correspondence

- `asn:plant_assumptions` (`2_problem_setting.tex:36-42`): `PlantAssumptions`
- `eqn:optimal_feedback` (`2_problem_setting.tex:72-78`): `plantStep_optimalControl`,
  `tendsto_norm_stateError_optimalControl`
- `eqn:feedback_rearranged` (`2_problem_setting.tex:95-99`):
  `certaintyControl_eq_optimalControl_add_thetaTilde`
- `eqn:plant_rearranged`, `eqn:error_model_2`, `eqn:error_model_1`, `eqn:error_model_2_1`
  (`2_problem_setting.tex:109-131`): `adaptivePlantState_succ_eq_rearranged`,
  `adaptiveStateError_succ_eq`, `adaptivePredictionError_eq_thetaTilde_mulVec`,
  `adaptiveStateError_succ_eq_add_predictionError`
- `pro:dlyap`, `eqn:dlyap` (`3_preliminaries.tex:21-30`): `pro_dlyap`
- `lem:phi_O_x` (`3_preliminaries.tex:33-35`): `norm_regressor_sq_le`, `lem_phi_O_x`
- `eqn:loss_function`–`eqn:f_gradient` (`4_gd_adaptive_control.tex:15-33`): `convexOn_lossFn`,
  `isLipschitzGrad_lossFn`, `convexOn_normLossFn`, `isLipschitzGrad_normLossFn`
- `eqn:ht_L_gradient_k`, `eqn:ht_L_gradient_k+1` (`5_ht_adaptive_control.tex:53-55`):
  `causalLossGrad_eq_lossGrad`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_12634

open Filter Matrix Topology

section PlantAndInverse

/-- Assumption 1 (`asn:plant_assumptions`, `2_problem_setting.tex:36-42`):
`(A_p, B)` is controllable, the columns of `B` are linearly independent, and each known
nonlinearity `f i` is globally `M i`-Lipschitz with `f i 0 = 0`. -/
def PlantAssumptions {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (f : p → EuclideanSpace ℝ n → ℝ) (M : p → NNReal) : Prop :=
  Matrix.IsControllable Ap B ∧
    LinearIndependent ℝ B.col ∧
    (∀ i : p, LipschitzWith (M i) (f i) ∧ f i 0 = 0)

/-- Definitional unfolding of `PlantAssumptions`. -/
theorem plantAssumptions_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (f : p → EuclideanSpace ℝ n → ℝ) (M : p → NNReal) :
    PlantAssumptions Ap B f M =
      (Matrix.IsControllable Ap B ∧
        LinearIndependent ℝ B.col ∧
        (∀ i : p, LipschitzWith (M i) (f i) ∧ f i 0 = 0)) := (rfl)

@[simp]
theorem plantAssumptions_iff {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (f : p → EuclideanSpace ℝ n → ℝ) (M : p → NNReal) :
    PlantAssumptions Ap B f M ↔
      Matrix.IsControllable Ap B ∧
        LinearIndependent ℝ B.col ∧
        (∀ i : p, LipschitzWith (M i) (f i) ∧ f i 0 = 0) :=
  Iff.rfl

/-- Linear independence of the columns of `B` implies `B.mulVec` is injective. -/
theorem mulVec_injective_of_linearIndependent_cols {n m : Type*} [Fintype m]
    {B : Matrix n m ℝ} (hB : LinearIndependent ℝ B.col) : Function.Injective B.mulVec := by
  intro v₁ v₂ hv
  have hsub : B *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  have hsum : ∑ j : m, (v₁ j - v₂ j) • B.col j = 0 := by
    ext i
    have hi := congrFun hsub i
    simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hi
  have hzero := (Fintype.linearIndependent_iff.mp hB) (v₁ - v₂) hsum
  exact funext fun j ↦ sub_eq_zero.mp (hzero j)

/-- Linear independence of the columns of `B` implies `Bᵀ * B` is positive definite. -/
theorem posDef_transpose_mul_self_of_linearIndependent {n m : Type*} [Fintype n] [Finite m]
    {B : Matrix n m ℝ} (hB : LinearIndependent ℝ B.col) :
    (Bᵀ * B).PosDef := by
  have := Fintype.ofFinite m
  simpa using Matrix.PosDef.conjTranspose_mul_self B (mulVec_injective_of_linearIndependent_cols hB)

/-- Linear independence of the columns of `B` implies `Bᵀ * B` is a unit matrix. -/
theorem isUnit_transpose_mul_self_of_linearIndependent {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {B : Matrix n m ℝ} (hB : LinearIndependent ℝ B.col) :
    IsUnit (Bᵀ * B) :=
  (posDef_transpose_mul_self_of_linearIndependent hB).isUnit

/-- Left-inverse identity `((Bᵀ * B)⁻¹ * Bᵀ) * B = 1` when columns of `B` are linearly
independent. -/
theorem transpose_mul_self_inv_mul_transpose_mul {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {B : Matrix n m ℝ} (hB : LinearIndependent ℝ B.col) :
    ((Bᵀ * B)⁻¹ * Bᵀ) * B = 1 := by
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Bᵀ * B)
    ((Matrix.isUnit_iff_isUnit_det (Bᵀ * B)).mp (isUnit_transpose_mul_self_of_linearIndependent hB))

/-- Vector left-inverse identity `((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (B *ᵥ v) = v` when columns of `B` are
linearly independent. -/
theorem transpose_mul_self_inv_mul_transpose_mulVec {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {B : Matrix n m ℝ} (hB : LinearIndependent ℝ B.col) (v : m → ℝ) :
    ((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, transpose_mul_self_inv_mul_transpose_mul hB, Matrix.one_mulVec]

end PlantAndInverse

section FeedbackAndErrorModels

/-- Action of the concatenated parameter matrix `thetaParam K a` on `regressor f x`. -/
theorem thetaParam_mulVec_regressor {n m p : Type*} [Fintype n] [Fintype p]
    (K : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    thetaParam K a *ᵥ (regressor f x).ofLp =
      K *ᵥ x.ofLp - (∑ i : p, f i x • a i).ofLp := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, thetaParam_inl, regressor_inl,
    thetaParam_inr, regressor_inr, Pi.sub_apply]
  have hsum : (∑ i : p, (a i).ofLp r * (-f i x)) = -(∑ i : p, f i x • a i).ofLp r := by
    simp [Finset.sum_neg_distrib, mul_comm]
  rw [hsum, ← sub_eq_add_neg]

/-- `certaintyControl` expressed via `thetaParam` and `regressor`. -/
theorem certaintyControl_eq_thetaParam {n m p : Type*} [Fintype n] [Fintype p]
    (Khat : Matrix m n ℝ) (ahat : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    certaintyControl Khat ahat f x r =
      WithLp.toLp 2 (thetaParam Khat ahat *ᵥ (regressor f x).ofLp) + r := by
  apply PiLp.ext
  intro j
  simp [certaintyControl_def, thetaParam_mulVec_regressor, sub_eq_add_neg, add_assoc, add_comm]

/-- `optimalControl` expressed via `thetaParam` and `regressor`. -/
theorem optimalControl_eq_thetaParam {n m p : Type*} [Fintype n] [Fintype p]
    (KStar : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    optimalControl KStar a f x r =
      WithLp.toLp 2 (thetaParam KStar a *ᵥ (regressor f x).ofLp) + r := by
  simpa [optimalControl_def, certaintyControl_def] using
    certaintyControl_eq_thetaParam KStar a f x r

/-- Rearrangement of an arbitrary control law `u = Θ̂ φ(x) + r` around the ideal controller
(`eqn:feedback_rearranged`, `2_problem_setting.tex:95-99`). -/
theorem certaintyControl_eq_optimalControl_add_thetaTilde {n m p : Type*} [Fintype n] [Fintype p]
    (KStar : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (thetaHat : Matrix m (n ⊕ p) ℝ)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    WithLp.toLp 2 (thetaHat *ᵥ (regressor f x).ofLp) + r =
      optimalControl KStar a f x r +
        WithLp.toLp 2 (thetaTilde thetaHat (thetaParam KStar a) *ᵥ (regressor f x).ofLp) := by
  rw [optimalControl_eq_thetaParam]
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply, thetaTilde_def, Matrix.sub_mulVec, Pi.sub_apply]
  ring

/-- Ideal feedback linearizing control `optimalControl` forces the plant to match the reference
dynamics (`2_problem_setting.tex:72-78`). -/
theorem plantStep_optimalControl {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    (hMatch : Am = Ap + B * KStar) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    plantStep Ap B a f x (optimalControl KStar a f x r) = refStep Am B x r := by
  apply PiLp.ext
  intro i
  rw [plantStep_def, refStep_def, optimalControl_def]
  have hsum : (∑ q : p, f q x • a q).ofLp +
      (WithLp.toLp 2 (KStar *ᵥ x.ofLp) + r - ∑ q : p, f q x • a q).ofLp =
      KStar *ᵥ x.ofLp + r.ofLp := by
    ext j; simp
  have hm : (Ap + B * KStar) *ᵥ x.ofLp + B *ᵥ r.ofLp =
      Ap *ᵥ x.ofLp + B *ᵥ (KStar *ᵥ x.ofLp + r.ofLp) := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc]
  simp only [hsum, hMatch]
  exact congrArg (fun v ↦ v i) hm.symm

/-- If the ideal controller `optimalControl` is applied to a Schur-stable reference model, then the
tracking error decays exponentially to `0` (`2_problem_setting.tex:72-78`). -/
theorem tendsto_norm_stateError_optimalControl {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    (hMatch : Am = Ap + B * KStar) (hAm : Am.IsSchurStable)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (r : ℕ → EuclideanSpace ℝ m) (xp₀ xm₀ : EuclideanSpace ℝ n) :
    let xp : ℕ → EuclideanSpace ℝ n :=
      Nat.rec xp₀ fun k xk ↦ plantStep Ap B a f xk (optimalControl KStar a f xk (r k))
    let xm : ℕ → EuclideanSpace ℝ n :=
      Nat.rec xm₀ fun k xk ↦ refStep Am B xk (r k)
    Tendsto (fun k : ℕ ↦ ‖xp k - xm k‖) atTop (𝓝 0) := by
  intro xp xm
  have hstep : ∀ k : ℕ, xp k - xm k = WithLp.toLp 2 ((Am ^ k) *ᵥ (xp₀ - xm₀).ofLp) := by
    intro k
    induction k with
    | zero =>
      apply PiLp.ext; intro i
      simp [xp, xm]
    | succ k ih =>
      apply PiLp.ext; intro i
      have hxp : xp (k + 1) = refStep Am B (xp k) (r k) :=
        plantStep_optimalControl hMatch a f (xp k) (r k)
      have hxm : xm (k + 1) = refStep Am B (xm k) (r k) := (rfl)
      have hdiff : (xp (k + 1) - xm (k + 1)).ofLp = Am *ᵥ (xp k - xm k).ofLp := by
        rw [hxp, hxm, refStep_def, refStep_def]
        ext j
        change (Am *ᵥ (xp k).ofLp + B *ᵥ (r k).ofLp) j -
            (Am *ᵥ (xm k).ofLp + B *ᵥ (r k).ofLp) j =
            (Am *ᵥ (xp k - xm k).ofLp) j
        have hmv : Am *ᵥ (xp k).ofLp - Am *ᵥ (xm k).ofLp = Am *ᵥ (xp k - xm k).ofLp := by
          rw [← Matrix.mulVec_sub]; rfl
        simp only [Pi.add_apply, add_sub_add_right_eq_sub]
        exact congrArg (fun v ↦ v j) hmv
      have hpow : (Am ^ (k + 1)) *ᵥ (xp₀ - xm₀).ofLp =
          Am *ᵥ ((Am ^ k) *ᵥ (xp₀ - xm₀).ofLp) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      change (xp (k + 1) - xm (k + 1)).ofLp i = ((Am ^ (k + 1)) *ᵥ (xp₀ - xm₀).ofLp) i
      rw [hdiff, ih, hpow]
  obtain ⟨M, _, γ, ⟨hγ₀, hγ₁⟩, hbd⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hAm
  have hpow : Tendsto (fun k : ℕ ↦ M * γ ^ k * ‖xp₀ - xm₀‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).const_mul M).mul_const
      ‖xp₀ - xm₀‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  rw [hstep k]
  simpa using hbd k (xp₀ - xm₀).ofLp

section LoopIdentities

variable {n m p S : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
  {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
  (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
  (r : ℕ → EuclideanSpace ℝ m)
  (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
    S × Matrix m (n ⊕ p) ℝ)
  (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S)

/-- Closed-loop plant update `x_{p(k+1)} = A_m x_{pk} + B r_k + B Θ̃_k φ_k`
(`eqn:plant_rearranged`, `2_problem_setting.tex:109`). -/
theorem adaptivePlantState_succ_eq_rearranged (hMatch : Am = Ap + B * KStar) (k : ℕ) :
    adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      WithLp.toLp 2 (Am *ᵥ (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp +
        B *ᵥ ((r k).ofLp +
          thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
            (thetaParam KStar a) *ᵥ
            (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp)) := by
  rw [adaptivePlantState_succ, adaptiveControlInput_def, adaptiveRegressor_def]
  set xpk := adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
  set thetaHatk := adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
  have hctrl : WithLp.toLp 2 (thetaHatk *ᵥ (regressor f xpk).ofLp) + r k =
      optimalControl KStar a f xpk (r k) +
        WithLp.toLp 2 (thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp) :=
    certaintyControl_eq_optimalControl_add_thetaTilde KStar a thetaHatk f xpk (r k)
  apply PiLp.ext
  intro i
  rw [plantStep_def]
  have hu : (WithLp.toLp 2 (thetaHatk *ᵥ (regressor f xpk).ofLp) + r k).ofLp =
      (optimalControl KStar a f xpk (r k)).ofLp +
        thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp := by
    rw [hctrl]; rfl
  rw [hu, optimalControl_def]
  have hsimp : (∑ q : p, f q xpk • a q).ofLp +
      ((WithLp.toLp 2 (KStar *ᵥ xpk.ofLp) + r k - ∑ q : p, f q xpk • a q).ofLp +
        thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp) =
      KStar *ᵥ xpk.ofLp +
        ((r k).ofLp + thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp) := by
    ext j; simp; ring
  have hm : Ap *ᵥ xpk.ofLp + B *ᵥ (KStar *ᵥ xpk.ofLp +
      ((r k).ofLp + thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp)) =
      Am *ᵥ xpk.ofLp + B *ᵥ ((r k).ofLp +
        thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp) := by
    rw [hMatch, Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, add_assoc]
  change (Ap *ᵥ xpk.ofLp + B *ᵥ ((∑ q : p, f q xpk • a q).ofLp +
      ((WithLp.toLp 2 (KStar *ᵥ xpk.ofLp) + r k - ∑ q : p, f q xpk • a q).ofLp +
        thetaTilde thetaHatk (thetaParam KStar a) *ᵥ (regressor f xpk).ofLp))) i = _
  rw [hsimp, hm]

/-- Dynamical error model `e_{k+1} = A_m e_k + B Θ̃_k φ_k`
(`eqn:error_model_2`, `2_problem_setting.tex:113`). -/
theorem adaptiveStateError_succ_eq (hMatch : Am = Ap + B * KStar) (k : ℕ) :
    adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      WithLp.toLp 2 (Am *ᵥ (adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp +
        B *ᵥ (thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
          (thetaParam KStar a) *ᵥ
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp)) := by
  rw [adaptiveStateError_def,
    adaptivePlantState_succ_eq_rearranged a f r adapt xp₀ xm₀ theta₀ s₀ hMatch k,
    adaptiveRefState_succ, refStep_def, adaptiveStateError_def]
  apply PiLp.ext
  intro i
  simp only [PiLp.sub_apply, Pi.add_apply]
  change (Am *ᵥ (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp +
      B *ᵥ ((r k).ofLp +
        thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
          (thetaParam KStar a) *ᵥ
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp)) i -
      (Am *ᵥ (adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp +
        B *ᵥ (r k).ofLp) i = _
  rw [Matrix.mulVec_add]
  have hsub : (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k -
      adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp =
      (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp -
        (adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp := rfl
  rw [hsub, Matrix.mulVec_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Equivalent algebraic error model `ε_{k+1} = Θ̃_k φ_k`
(`eqn:error_model_1`, `2_problem_setting.tex:122`). -/
theorem adaptivePredictionError_eq_thetaTilde_mulVec (hB : LinearIndependent ℝ B.col)
    (hMatch : Am = Ap + B * KStar) (k : ℕ) :
    adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      WithLp.toLp 2 (thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (thetaParam KStar a) *ᵥ
        (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp) := by
  rw [adaptivePredictionError_def, predictionError_def,
    adaptiveStateError_succ_eq a f r adapt xp₀ xm₀ theta₀ s₀ hMatch k]
  apply PiLp.ext
  intro i
  simp only [add_sub_cancel_left]
  exact congrArg (fun v ↦ v i) (transpose_mul_self_inv_mul_transpose_mulVec hB _)

/-- Prediction-error form of the dynamical error model `e_{k+1} = A_m e_k + B ε_{k+1}`
(`eqn:error_model_2_1`, `2_problem_setting.tex:130`). -/
theorem adaptiveStateError_succ_eq_add_predictionError (hB : LinearIndependent ℝ B.col)
    (hMatch : Am = Ap + B * KStar) (k : ℕ) :
    adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      WithLp.toLp 2 (Am *ᵥ (adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp +
        B *ᵥ (adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp) := by
  rw [adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ s₀ hB hMatch k]
  exact adaptiveStateError_succ_eq a f r adapt xp₀ xm₀ theta₀ s₀ hMatch k

end LoopIdentities

end FeedbackAndErrorModels

section Preliminaries

/-- Proposition 1 (`pro:dlyap`, `eqn:dlyap`, `3_preliminaries.tex:21-30`):
`A` is Schur-stable if and only if for every symmetric positive-definite `Q`, there exists a
unique symmetric positive-definite `P` satisfying `Aᵀ P A - P = -Q`. -/
theorem pro_dlyap {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A.IsSchurStable ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃! P : Matrix n n ℝ, Aᵀ * P * A - P = -Q ∧ P.PosDef := by
  rw [Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap]
  refine forall₂_congr fun Q _ ↦ existsUnique_congr fun P ↦ ?_
  rw [Matrix.steinLinearMap_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by rw [← neg_inj]; simpa using h1, h2⟩

/-- Exact squared Euclidean norm of `regressor f x`: `‖φ(x)‖² = ‖x‖² + ∑ i, f_i(x)²`. -/
theorem norm_regressor_sq_eq {n p : Type*} [Fintype n] [Fintype p]
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    ‖regressor f x‖ ^ 2 = ‖x‖ ^ 2 + ∑ i : p, (f i x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  congr 1
  · rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  · refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Quantitative growth bound (`lem:phi_O_x`):
`‖φ(x)‖² ≤ (1 + ∑ i, M_i²) ‖x‖²`. -/
theorem norm_regressor_sq_le {n p : Type*} [Fintype n] [Fintype p]
    (f : p → EuclideanSpace ℝ n → ℝ) (M : p → NNReal)
    (hf : ∀ i : p, LipschitzWith (M i) (f i) ∧ f i 0 = 0) (x : EuclideanSpace ℝ n) :
    ‖regressor f x‖ ^ 2 ≤ (1 + ∑ i : p, (M i : ℝ) ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_regressor_sq_eq]
  have hsum : ∑ i : p, (f i x) ^ 2 ≤ (∑ i : p, (M i : ℝ) ^ 2) * ‖x‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlip := (hf i).1.dist_le_mul x 0
    rw [(hf i).2, Real.dist_eq, sub_zero, dist_zero_right] at hlip
    have hlo : -((M i : ℝ) * ‖x‖) ≤ f i x := by
      have h1 : |f i x| ≤ (M i : ℝ) * ‖x‖ := hlip
      linarith [neg_abs_le (f i x)]
    have hhi : f i x ≤ (M i : ℝ) * ‖x‖ := (le_abs_self (f i x)).trans hlip
    have hsq := sq_le_sq' hlo hhi
    simpa [mul_pow] using hsq
  linarith [show (1 + ∑ i : p, (M i : ℝ) ^ 2) * ‖x‖ ^ 2 =
    ‖x‖ ^ 2 + (∑ i : p, (M i : ℝ) ^ 2) * ‖x‖ ^ 2 by ring]

/-- Lemma 1 (`lem:phi_O_x`, `3_preliminaries.tex:33-35`):
Under Assumption 1 (`PlantAssumptions`), there exists a known constant `C > 0` such that
`‖φ(x)‖² ≤ C ‖x‖²` for all `x` (in particular, along `x_{pk}` and `φ_k`). -/
theorem lem_phi_O_x {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {Ap : Matrix n n ℝ} {B : Matrix n m ℝ}
    {f : p → EuclideanSpace ℝ n → ℝ} {M : p → NNReal}
    (hAsn : PlantAssumptions Ap B f M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ n, ‖regressor f x‖ ^ 2 ≤ C * ‖x‖ ^ 2 :=
  ⟨1 + ∑ i : p, (M i : ℝ) ^ 2, by positivity, norm_regressor_sq_le f M hAsn.2.2⟩

end Preliminaries

section LossFunctions

open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma hasFDerivAt_of_quadratic_remainder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x : E} {C : ℝ}
    (hbd : ∀ H : E, ‖f (x + H) - f x - ⟪g x, H⟫_ℝ‖ ≤ C * ‖H‖ ^ 2) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun H : E ↦ f (x + H) - f x - (innerSL ℝ (g x)) H) =O[𝓝 0]
      (fun H : E ↦ ‖H‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound C <|
      Filter.Eventually.of_forall fun H ↦ by
        change ‖f (x + H) - f x - ⟪g x, H⟫_ℝ‖ ≤ C * ‖‖H‖ ^ 2‖
        simpa [Real.norm_of_nonneg (sq_nonneg ‖H‖)] using hbd H
  have ho : (fun H : E ↦ ‖H‖ ^ 2) =o[𝓝 0] (fun H ↦ H) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with H hH
    rw [mem_ball_zero_iff] at hH
    have hnn := norm_nonneg H
    rw [Real.norm_of_nonneg (sq_nonneg ‖H‖), sq]
    exact mul_le_mul_of_nonneg_right hH.le hnn
  exact hO.trans_isLittleO ho

private lemma hasFDerivAt_const_mul_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g g' : E} {x : E} (c : ℝ)
    (hf : HasFDerivAt f (innerSL ℝ g) x) (hg' : ∀ v, ⟪g', v⟫_ℝ = c * ⟪g, v⟫_ℝ) :
    HasFDerivAt (fun y ↦ c * f y) (innerSL ℝ g') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine Filter.Eventually.of_forall fun H ↦ ?_
    change ‖0 * f (x + H) - 0 * f x - ⟪g', H⟫_ℝ‖ ≤ ε * ‖H‖
    have h0 : ⟪g', H⟫_ℝ = 0 := by simpa using hg' H
    rw [h0]
    simp only [zero_mul, sub_self, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg H)
  · have hca : 0 < |c| := abs_pos.mpr hc
    filter_upwards [@hf (ε / |c|) (div_pos hε hca)] with H hH
    change ‖f (x + H) - f x - ⟪g, H⟫_ℝ‖ ≤ (ε / |c|) * ‖H‖ at hH
    change ‖c * f (x + H) - c * f x - ⟪g', H⟫_ℝ‖ ≤ ε * ‖H‖
    have heq : c * f (x + H) - c * f x - ⟪g', H⟫_ℝ =
        c * (f (x + H) - f x - ⟪g, H⟫_ℝ) := by
      rw [hg' H]; ring
    rw [heq, norm_mul, show ‖c‖ = |c| from Real.norm_eq_abs _]
    calc |c| * ‖f (x + H) - f x - ⟪g, H⟫_ℝ‖
        ≤ |c| * ((ε / |c|) * ‖H‖) := mul_le_mul_of_nonneg_left hH hca.le
      _ = ε * ‖H‖ := by rw [← mul_assoc, mul_div_cancel₀ ε hca.ne']

theorem normFactor_pos {n p : Type*} [Fintype n] [Fintype p]
    {mu : ℝ} (hmu : 0 < mu) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    0 < normFactor mu phi := by
  rw [normFactor_def]
  exact lt_of_lt_of_le hmu (le_max_left _ _)

theorem normFactor_ge_left {n p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    mu ≤ normFactor mu phi := by
  rw [normFactor_def]
  exact le_max_left _ _

theorem normFactor_ge_norm_sq {n p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    ‖phi‖ ^ 2 ≤ normFactor mu phi := by
  rw [normFactor_def]
  exact le_max_right _ _

/-- Frobenius inner product against a rank-one outer product `vecMulVec v w`. -/
theorem frobenius_inner_vecMulVec_eq {a b : Type*} [Fintype a] [Fintype b]
    (v : EuclideanSpace ℝ a) (w : EuclideanSpace ℝ b) (H : Matrix a b ℝ) :
    ⟪Matrix.vecMulVec v.ofLp w.ofLp, H⟫_ℝ = ⟪v, WithLp.toLp 2 (H *ᵥ w.ofLp)⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial]
  calc ∑ i : a, ∑ j : b, v.ofLp i * w.ofLp j * H i j
      = ∑ i : a, ∑ j : b, (H i j * w.ofLp j) * v.ofLp i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ x : a, (∑ j : b, H x j * w.ofLp j) * v.ofLp x := by
          refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm

/-- Squared Frobenius norm of a rank-one outer product `‖vecMulVec v w‖_F² = ‖v‖² ‖w‖²`. -/
theorem frobenius_norm_sq_vecMulVec_eq {a b : Type*} [Fintype a] [Fintype b]
    (v : EuclideanSpace ℝ a) (w : EuclideanSpace ℝ b) :
    ‖Matrix.vecMulVec v.ofLp w.ofLp‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Frobenius Cauchy-Schwarz bound for matrix-vector multiplication:
`‖H *ᵥ w‖ ≤ ‖H‖_F ‖w‖`. -/
theorem norm_toLp_mulVec_le_frobenius {a b : Type*} [Fintype a] [Fintype b]
    (H : Matrix a b ℝ) (w : EuclideanSpace ℝ b) :
    ‖WithLp.toLp 2 (H *ᵥ w.ofLp)‖ ≤ ‖H‖ * ‖w‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg H) (norm_nonneg w))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Real.norm_eq_abs, sq_abs, ← sq, Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset b) (fun j ↦ H i j) (fun j ↦ w.ofLp j)

/-- Inner product identity for `lossGrad`:
`⟪∇L_k(Θ̂), H⟫_F = ⟪(Θ̂ - Θ_*) φ_k, H φ_k⟫`. -/
theorem inner_lossGrad_eq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat H : Matrix m (n ⊕ p) ℝ) :
    ⟪lossGrad thetaStar phi thetaHat, H⟫_ℝ =
      ⟪WithLp.toLp 2 ((thetaHat - thetaStar) *ᵥ phi.ofLp),
        WithLp.toLp 2 (H *ᵥ phi.ofLp)⟫_ℝ := by
  rw [lossGrad_def]
  exact frobenius_inner_vecMulVec_eq (WithLp.toLp 2 ((thetaHat - thetaStar) *ᵥ phi.ofLp)) phi H

/-- `L_k` is convex (`4_gd_adaptive_control.tex:22`). -/
theorem convexOn_lossFn {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    ConvexOn ℝ Set.univ (lossFn thetaStar phi) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [lossFn_def, smul_eq_mul]
  set u := WithLp.toLp 2 ((x - thetaStar) *ᵥ phi.ofLp)
  set v := WithLp.toLp 2 ((y - thetaStar) *ᵥ phi.ofLp)
  have hlin : WithLp.toLp 2 ((a • x + b • y - thetaStar) *ᵥ phi.ofLp) = a • u + b • v := by
    apply PiLp.ext; intro i
    have h1 : a • x + b • y - thetaStar = a • (x - thetaStar) + b • (y - thetaStar) := by
      ext r c
      calc a * x r c + b * y r c - thetaStar r c
          = a * x r c + b * y r c - (a + b) * thetaStar r c := by rw [hab, one_mul]
        _ = a * (x r c - thetaStar r c) + b * (y r c - thetaStar r c) := by ring
    simp [u, v, h1, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hlin]
  have hconv : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    have hnn : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
    have hid : ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
      have ha2 : a ^ 2 + a * b = a := by linear_combination a * hab
      have hb2 : b ^ 2 + a * b = b := by linear_combination b * hab
      calc (a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2 +
            a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2)
          = (a ^ 2 + a * b) * ‖u‖ ^ 2 + (b ^ 2 + a * b) * ‖v‖ ^ 2 := by ring
        _ = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by rw [ha2, hb2]
    linarith
  nlinarith

/-- `L_k` is `‖φ_k‖²`-smooth (`eqn:L_gradient`, `4_gd_adaptive_control.tex:20-22`),
so `(isLipschitzGrad_lossFn thetaStar phi).hasFDerivAt` gives `HasFDerivAt` with gradient
`lossGrad thetaStar phi`. -/
theorem isLipschitzGrad_lossFn {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    TauCeti.HasLipschitzGrad (‖phi‖ ^ 2) (lossFn thetaStar phi) (lossGrad thetaStar phi) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨sq_nonneg _, fun thetaHat ↦ ?_, fun theta₁ theta₂ ↦ ?_⟩
  · refine hasFDerivAt_of_quadratic_remainder (C := (1 / 2 : ℝ) * ‖phi‖ ^ 2) fun H ↦ ?_
    have hid : lossFn thetaStar phi (thetaHat + H) - lossFn thetaStar phi thetaHat -
        ⟪lossGrad thetaStar phi thetaHat, H⟫_ℝ =
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ phi.ofLp)‖ ^ 2 := by
      simp only [lossFn_def, inner_lossGrad_eq]
      have hadd : WithLp.toLp 2 ((thetaHat + H - thetaStar) *ᵥ phi.ofLp) =
          WithLp.toLp 2 ((thetaHat - thetaStar) *ᵥ phi.ofLp) + WithLp.toLp 2 (H *ᵥ phi.ofLp) := by
        apply PiLp.ext; intro i
        simp [add_sub_right_comm, Matrix.add_mulVec]
      rw [hadd, norm_add_sq_real, real_inner_comm (WithLp.toLp 2 (H *ᵥ phi.ofLp))]
      ring
    rw [hid, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_toLp_mulVec_le_frobenius H phi
    have h2 : ‖WithLp.toLp 2 (H *ᵥ phi.ofLp)‖ ^ 2 ≤ (‖H‖ * ‖phi‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) h1
    linarith [show (‖H‖ * ‖phi‖) ^ 2 = ‖phi‖ ^ 2 * ‖H‖ ^ 2 by ring]
  · have hdiff : lossGrad thetaStar phi theta₁ - lossGrad thetaStar phi theta₂ =
        Matrix.vecMulVec ((theta₁ - theta₂) *ᵥ phi.ofLp) phi.ofLp := by
      ext i j
      simp only [lossGrad_def, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      calc (∑ c, (theta₁ i c - thetaStar i c) * phi.ofLp c) * phi.ofLp j -
            (∑ c, (theta₂ i c - thetaStar i c) * phi.ofLp c) * phi.ofLp j
          = ((∑ c, (theta₁ i c - thetaStar i c) * phi.ofLp c) -
              (∑ c, (theta₂ i c - thetaStar i c) * phi.ofLp c)) * phi.ofLp j := by ring
        _ = (∑ c, (theta₁ i c - theta₂ i c) * phi.ofLp c) * phi.ofLp j := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hdiff]
    refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    rw [frobenius_norm_sq_vecMulVec_eq]
    have hmv : ‖WithLp.toLp 2 ((theta₁ - theta₂) *ᵥ phi.ofLp)‖ ^ 2 ≤
        (‖theta₁ - theta₂‖ * ‖phi‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _)
        (norm_toLp_mulVec_le_frobenius (theta₁ - theta₂) phi)
    calc ‖WithLp.toLp 2 ((theta₁ - theta₂) *ᵥ phi.ofLp)‖ ^ 2 * ‖phi‖ ^ 2
        ≤ (‖theta₁ - theta₂‖ * ‖phi‖) ^ 2 * ‖phi‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmv (sq_nonneg _)
      _ = (‖phi‖ ^ 2 * ‖theta₁ - theta₂‖) ^ 2 := by ring

/-- `f̄_k` is convex for `μ > 0` (`4_gd_adaptive_control.tex:30`). -/
theorem convexOn_normLossFn {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu : ℝ} (hmu : 0 < mu) (thetaStar : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) :
    ConvexOn ℝ Set.univ (normLossFn mu thetaStar phi) := by
  have hfun : normLossFn mu thetaStar phi =
      fun theta ↦ (normFactor mu phi)⁻¹ * lossFn thetaStar phi theta := by
    ext theta; simp [normLossFn_def, div_eq_inv_mul]
  rw [hfun]
  exact (convexOn_lossFn thetaStar phi).smul (inv_nonneg.mpr (normFactor_pos hmu phi).le)

/-- `f̄_k` is `1`-smooth for `μ > 0` (`eqn:loss_normalized`, `eqn:f_gradient`,
`4_gd_adaptive_control.tex:24-32`), so `(isLipschitzGrad_normLossFn hmu thetaStar phi).hasFDerivAt`
gives `HasFDerivAt` with gradient `normLossGrad mu thetaStar phi`. -/
theorem isLipschitzGrad_normLossFn {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu : ℝ} (hmu : 0 < mu) (thetaStar : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) :
    TauCeti.HasLipschitzGrad 1 (normLossFn mu thetaStar phi)
      (normLossGrad mu thetaStar phi) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  have hL := isLipschitzGrad_lossFn thetaStar phi
  have hN : 0 < normFactor mu phi := normFactor_pos hmu phi
  refine ⟨zero_le_one, fun thetaHat ↦ ?_, fun theta₁ theta₂ ↦ ?_⟩
  · have hfun : normLossFn mu thetaStar phi =
        fun theta ↦ (normFactor mu phi)⁻¹ * lossFn thetaStar phi theta := by
      ext theta; simp [normLossFn_def, div_eq_inv_mul]
    rw [hfun]
    refine hasFDerivAt_const_mul_innerSL (normFactor mu phi)⁻¹ (hL.hasFDerivAt thetaHat) ?_
    intro H
    rw [normLossGrad_def, Matrix.frobenius_inner_smul_left, conj_trivial]
  · have hlip := hL.lipschitz theta₁ theta₂
    rw [normLossGrad_def, normLossGrad_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN.le), one_mul]
    calc (normFactor mu phi)⁻¹ * ‖lossGrad thetaStar phi theta₁ - lossGrad thetaStar phi theta₂‖
        ≤ (normFactor mu phi)⁻¹ * (‖phi‖ ^ 2 * ‖theta₁ - theta₂‖) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hN.le)
      _ = (‖phi‖ ^ 2 / normFactor mu phi) * ‖theta₁ - theta₂‖ := by ring
      _ ≤ 1 * ‖theta₁ - theta₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (div_le_one hN).mpr (normFactor_ge_norm_sq mu phi)
      _ = ‖theta₁ - theta₂‖ := one_mul _

/-- Causal gradient evaluator equals `lossGrad` whenever `ε = (Θ̂_k - Θ_*) φ_k`
(`eqn:ht_L_gradient_k+1`, `5_ht_adaptive_control.tex:54-55`). -/
theorem causalLossGrad_eq_lossGrad {n m p : Type*} [Fintype n] [Fintype p]
    (thetaStar thetaHat theta : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    causalLossGrad thetaHat phi eps theta = lossGrad thetaStar phi theta := by
  rw [causalLossGrad_def, lossGrad_def, heps]
  congr 1
  simp [thetaTilde_def, Matrix.sub_mulVec]

end LossFunctions

end Papers.arxiv_2204_12634
