/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.AsymptoticNormality
public import Papers.arxiv_2203_03075.ErrataCounterexamples
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Spall Gain Schedules and Joint Probability Model for Propositions 1 and 2

Formalizes Spall's standard gain schedule (–, L181–183) and constructs a
concrete probability model on `WitnessOmega := (ℕ × Fin 5) → Fin 12` with rotated anisotropic
quadratic objective `witnessF`, global negative-gradient flow `witnessFlow`, and nontrivial
noise (`σSq = 2 > 0`) for jointly witnessing Propositions 1 and 2 of Shiru Li, Yong Xia, and Zi
Xu (`arXiv:2203.03075v1`).

## Main declarations

* `spall_isSpsa1AGainSchedule`: verification of Assumption 1 for Spall's schedules `a_k = a / (k
  + 1 + A)^α`, `c_k = c / (k + 1)^γ`.
* `Papers.arxiv_2203_03075.witnessMatrixH`, `Papers.arxiv_2203_03075.witnessF`,
  `Papers.arxiv_2203_03075.witnessFlow`: rotated `2 × 2` anisotropic quadratic objective and
  its exact negative-gradient flow with global basin `Set.univ`.
* `Papers.arxiv_2203_03075.WitnessOmega`, `Papers.arxiv_2203_03075.witnessP`,
  `Papers.arxiv_2203_03075.witnessFiltration`, `Papers.arxiv_2203_03075.witnessXHat`:
  explicit probability space, filtration, perturbations, noisy gradient estimators, half-space
  sampling, and SPSA1-A iterates.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

/-! ### 1. Spall's Standard Gain Schedule (–) -/

/-- **Spall's gain schedule (–, L181–183)** satisfies Assumption 1
(`IsSpsa1AGainSchedule`): for `a₀, c₀ > 0`, `0 ≤ A`, `0 < α ≤ 1`, `0 < γ`, and `1 < 2 * (α - γ)`,
`a_k = a₀ / (k + 1 + A)^α` and `c_k = c₀ / (k + 1)^γ` satisfy `a_k, c_k > 0`, `a_k, c_k → 0`,
`∑ a_k = ∞`, and `∑ (a_k / c_k)² < ∞`. -/
theorem spall_isSpsa1AGainSchedule {a₀ c₀ A α γ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (hα_pos : 0 < α) (hα_le : α ≤ 1) (hγ_pos : 0 < γ)
    (h_exp : 1 < 2 * (α - γ)) :
    IsSpsa1AGainSchedule (fun k : ℕ ↦ a₀ / ((k : ℝ) + 1 + A) ^ α)
      (fun k : ℕ ↦ c₀ / ((k : ℝ) + 1) ^ γ) := by
  let a : ℕ → ℝ := fun k ↦ a₀ / ((k : ℝ) + 1 + A) ^ α
  let c : ℕ → ℝ := fun k ↦ c₀ / ((k : ℝ) + 1) ^ γ
  have h1A_pos : 0 < 1 + A := by linarith
  have hα_half : 1 / 2 < α := by linarith
  have ha_poly : a = ProbabilityTheory.polyStepSize a₀ (1 + A) α := by
    ext k; simp [a, ProbabilityTheory.polyStepSize_apply, add_assoc]
  have hrm : ProbabilityTheory.IsRobbinsMonroStepSize a := by
    rw [ha_poly, ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff ha₀ h1A_pos]
    exact ⟨hα_half, hα_le⟩
  have htop_c : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ_pos).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hc_zero : Tendsto c atTop (𝓝 0) := tendsto_const_nhds.div_atTop htop_c
  have hsum_maj : Summable (ProbabilityTheory.polyStepSize ((a₀ / c₀) ^ 2) 1 (2 * (α - γ))) :=
    (ProbabilityTheory.summable_polyStepSize_iff (by positivity) zero_lt_one).mpr h_exp
  have hsum_div : Summable (fun k ↦ (a k / c k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum_maj
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_le : ((k : ℝ) + 1) ^ α ≤ ((k : ℝ) + 1 + A) ^ α :=
      Real.rpow_le_rpow hk1_pos.le (by linarith) hα_pos.le
    have hk_α_pos : 0 < ((k : ℝ) + 1) ^ α := Real.rpow_pos_of_pos hk1_pos α
    have hkA_α_pos : 0 < ((k : ℝ) + 1 + A) ^ α := Real.rpow_pos_of_pos (by linarith) α
    have hk_γ_pos : 0 < ((k : ℝ) + 1) ^ γ := Real.rpow_pos_of_pos hk1_pos γ
    have hratio : ((k : ℝ) + 1) ^ γ / ((k : ℝ) + 1 + A) ^ α ≤
        ((k : ℝ) + 1) ^ γ / ((k : ℝ) + 1) ^ α :=
      div_le_div_of_nonneg_left hk_γ_pos.le hk_α_pos hpow_le
    have hdiv_eq : a k / c k = (a₀ / c₀) * (((k : ℝ) + 1) ^ γ / ((k : ℝ) + 1 + A) ^ α) := by
      dsimp only [a, c]; field_simp [hc₀.ne', hkA_α_pos.ne', hk_γ_pos.ne']
    have hsq_le : (a k / c k) ^ 2 ≤
        (a₀ / c₀) ^ 2 * (((k : ℝ) + 1) ^ γ / ((k : ℝ) + 1) ^ α) ^ 2 := by
      rw [hdiv_eq, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (sq_nonneg _)
    refine hsq_le.trans_eq ?_
    have hdiv : (a₀ / c₀) ^ 2 / ((k : ℝ) + 1) ^ (2 * (α - γ)) =
        (a₀ / c₀) ^ 2 * (((k : ℝ) + 1) ^ (2 * (α - γ)))⁻¹ := div_eq_mul_inv _ _
    rw [← Real.rpow_sub hk1_pos, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (γ - α)) 2,
      ← Real.rpow_mul hk1_pos.le, ProbabilityTheory.polyStepSize_apply, hdiv,
      ← Real.rpow_neg hk1_pos.le]
    congr 2; ring
  exact ⟨fun k ↦ by dsimp only [a]; positivity, fun k ↦ by dsimp only [c]; positivity,
    hrm.tendsto_zero, hrm.not_summable, hc_zero, hsum_div⟩

/-! ### 2. Rotated Anisotropic Quadratic Model and Negative-Gradient Flow -/

/-- Orthogonal `2 × 2` rotation matrix used in the joint witness. -/
@[expose] noncomputable def witnessRotMatrix : Matrix (Fin 2) (Fin 2) ℝ := errataRotMatrix

/-- Anisotropic damping eigenvalues `lam = ![1 / 2, 1]`. -/
@[expose] noncomputable def witnessLam : Fin 2 → ℝ := ![1 / 2, 1]

/-- Symmetric positive definite Hessian matrix `H = 4 • (Pᵀ * diag(1/2, 1) * P)`. -/
@[expose] noncomputable def witnessMatrixH : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 : ℝ) • (witnessRotMatrixᵀ * Matrix.diagonal witnessLam * witnessRotMatrix)

/-- Definitional formula for `witnessMatrixH`. -/
theorem witnessMatrixH_def :
    witnessMatrixH =
      (4 : ℝ) • (witnessRotMatrixᵀ * Matrix.diagonal witnessLam * witnessRotMatrix) := by
  rfl

/-- Rotated anisotropic quadratic objective `f(x) = (1 / 2) ⟪x, H x⟫_ℝ` on `ℝ²`. -/
@[expose] noncomputable def witnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ

/-- Definitional formula for `witnessF`. -/
theorem witnessF_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessF x = (1 / 2 : ℝ) * ⟪x, witnessMatrixH.toEuclideanLin x⟫_ℝ := by
  rfl

/-- Orthogonality `P * Pᵀ = 1` and `Pᵀ * P = 1` for `witnessRotMatrix`. -/
theorem witnessRotMatrix_orth :
    witnessRotMatrix * witnessRotMatrixᵀ = 1 ∧ witnessRotMatrixᵀ * witnessRotMatrix = 1 :=
  asymptotic_covariance_transpose_counterexample.1

/-- Symmetry of `witnessMatrixH`. -/
theorem witnessMatrixH_isSymm : witnessMatrixHᵀ = witnessMatrixH := by
  simp only [witnessMatrixH, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Smoothness (`ContDiff ℝ ⊤`) of `witnessF`. -/
theorem witnessF_contDiff : ContDiff ℝ ⊤ witnessF :=
  contDiff_const.mul
    (contDiff_id.inner ℝ witnessMatrixH.toEuclideanLin.toContinuousLinearMap.contDiff)

/-- Measurability of `witnessF`. -/
theorem witnessF_measurable : Measurable witnessF :=
  witnessF_contDiff.continuous.measurable

private lemma witnessF_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessF (witnessMatrixH.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, witnessMatrixH.toEuclideanLin v⟫_ℝ = ⟪witnessMatrixH.toEuclideanLin u, v⟫_ℝ := by
    intro u v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    change (witnessMatrixH *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (witnessMatrixH *ᵥ u.ofLp)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      witnessMatrixH_isSymm, dotProduct_comm]
  have hdiff : ∀ h : EuclideanSpace ℝ (Fin 2),
      witnessF (x + h) - witnessF x - (InnerProductSpace.toDual ℝ _
        (witnessMatrixH.toEuclideanLin x)) h =
        (1 / 2 : ℝ) * ⟪h, witnessMatrixH.toEuclideanLin h⟫_ℝ := fun h ↦ by
    simp only [witnessF, map_add, inner_add_left, inner_add_right,
      InnerProductSpace.toDual_apply_apply]
    have h1 : ⟪h, witnessMatrixH.toEuclideanLin x⟫_ℝ = ⟪witnessMatrixH.toEuclideanLin h, x⟫_ℝ :=
      hsym h x
    have h2 : ⟪x, witnessMatrixH.toEuclideanLin h⟫_ℝ = ⟪witnessMatrixH.toEuclideanLin h, x⟫_ℝ :=
      real_inner_comm _ _
    have h3 : ⟪witnessMatrixH.toEuclideanLin x, h⟫_ℝ = ⟪witnessMatrixH.toEuclideanLin h, x⟫_ℝ :=
      (real_inner_comm _ _).trans (hsym h x)
    rw [h1, h2, h3]; ring
  let C : ℝ := (1 / 2 : ℝ) * ‖witnessMatrixH.toEuclideanLin.toContinuousLinearMap‖
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hC1_pos : 0 < C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (div_pos hε hC1_pos)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hin := abs_real_inner_le_norm h (witnessMatrixH.toEuclideanLin h)
  have hle_op : ‖witnessMatrixH.toEuclideanLin h‖ ≤
      ‖witnessMatrixH.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖ :=
    witnessMatrixH.toEuclideanLin.toContinuousLinearMap.le_opNorm h
  have hC_le : C * ‖h‖ ≤ ε := by
    have h1 : ‖h‖ * (C + 1) < ε := (lt_div_iff₀ hC1_pos).mp hh
    nlinarith [norm_nonneg h]
  calc (1 / 2 : ℝ) * |⟪h, witnessMatrixH.toEuclideanLin h⟫_ℝ|
      ≤ (1 / 2 : ℝ) * (‖h‖ * (‖witnessMatrixH.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖)) := by
          gcongr; exact hin.trans (mul_le_mul_of_nonneg_left hle_op (norm_nonneg _))
    _ = (C * ‖h‖) * ‖h‖ := by dsimp only [C]; ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)

/-- Exact Fréchet gradient `∇ witnessF x = H x`. -/
theorem witnessF_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessF x = witnessMatrixH.toEuclideanLin x :=
  (witnessF_hasGradientAt x).gradient

private lemma witnessF_fderiv_eq :
    fderiv ℝ witnessF =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap.comp
        witnessMatrixH.toEuclideanLin.toContinuousLinearMap := by
  ext z v
  change fderiv ℝ witnessF z v =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (witnessMatrixH.toEuclideanLin z) v
  rw [(witnessF_hasGradientAt z).hasFDerivAt.fderiv]

/-- Orthogonal diagonalization `P * H(0) * Pᵀ = (1/4)⁻¹ • diag(1/2, 1)`. -/
theorem witnessF_hessian_diag :
    witnessRotMatrix * Optimization.hessianMatrix witnessF 0 * witnessRotMatrixᵀ =
      ((1 / 4 : ℝ)⁻¹) • Matrix.diagonal witnessLam := by
  have hgrad_fun : gradient witnessF =
      witnessMatrixH.toEuclideanLin.toContinuousLinearMap := by
    ext x i; simp [witnessF_gradient]
  have hfderiv_eq : fderiv ℝ (gradient witnessF) 0 =
      witnessMatrixH.toEuclideanLin.toContinuousLinearMap := by
    rw [hgrad_fun, ContinuousLinearMap.fderiv]
  have hf_d2 : DifferentiableAt ℝ (fderiv ℝ witnessF) 0 := by
    rw [witnessF_fderiv_eq]; exact ContinuousLinearMap.differentiableAt _
  have hH_eq : Optimization.hessianMatrix witnessF 0 = witnessMatrixH := by
    ext j k
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hf_d2 j k, hfderiv_eq]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    change (∑ i : Fin 2, witnessMatrixH k i * (EuclideanSpace.single j (1 : ℝ)).ofLp i) =
      witnessMatrixH j k
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact congrFun (congrArg (· j) witnessMatrixH_isSymm) k
  rw [hH_eq, witnessMatrixH, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  · norm_num
  · calc witnessRotMatrix * (witnessRotMatrixᵀ * Matrix.diagonal witnessLam * witnessRotMatrix) *
          witnessRotMatrixᵀ
        = (witnessRotMatrix * witnessRotMatrixᵀ) * Matrix.diagonal witnessLam *
            (witnessRotMatrix * witnessRotMatrixᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal witnessLam := by
            rw [witnessRotMatrix_orth.1, Matrix.one_mul, Matrix.mul_one]

private lemma witnessF_iteratedFDeriv_three_zero (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 witnessF x = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap.comp
      witnessMatrixH.toEuclideanLin.toContinuousLinearMap
  ext m
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (fderiv ℝ witnessF)) x (m 0) (m 1) (m 2) = 0
  have hfderiv2_const : fderiv ℝ (fderiv ℝ witnessF) = Function.const _ L := by
    ext z; rw [witnessF_fderiv_eq, ContinuousLinearMap.fderiv]; rfl
  rw [hfderiv2_const]
  simp only [fderiv_const, Pi.zero_apply, zero_apply]

/-- Uniform `C³` regularity along any iterate sequence for the quadratic objective `witnessF`. -/
theorem witnessF_hasUniformThirdDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (xHat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) :
    HasUniformThirdDerivAlongIterates P witnessF xHat :=
  ⟨1, zero_lt_one, ae_of_all P fun _ ↦ ⟨0, (witnessF_contDiff.of_le le_top).contDiffOn,
    0, le_rfl, fun z _ ↦ by rw [witnessF_iteratedFDeriv_three_zero z, norm_zero]⟩⟩

private noncomputable def witnessFlowMap (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessRotMatrixᵀ.toEuclideanLin
    (WithLp.toLp 2 fun i ↦
      Real.exp (-(4 * witnessLam i) * t) * (witnessRotMatrix.toEuclideanLin y) i)

/-- Exact global negative-gradient flow of `witnessF`: `φ(t, y) = Pᵀ diag(e^{-2t}, e^{-4t}) P y`.
-/
noncomputable def witnessFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := witnessFlowMap
  cont' := by
    refine witnessRotMatrixᵀ.toEuclideanLin.toContinuousLinearMap.continuous.comp ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hmul : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(4 * witnessLam i) * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have hlin : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (witnessRotMatrix.toEuclideanLin p.2) i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        witnessRotMatrix.toEuclideanLin.toContinuousLinearMap.continuous).comp continuous_snd
    exact hmul.mul hlin
  map_add' := fun t₁ t₂ y ↦ by
    dsimp only [witnessFlowMap]; congr 1; ext i
    have hPPt : ∀ v : EuclideanSpace ℝ (Fin 2),
        witnessRotMatrix.toEuclideanLin (witnessRotMatrixᵀ.toEuclideanLin v) = v := fun v ↦ by
      ext j
      have hmv : witnessRotMatrix *ᵥ (witnessRotMatrixᵀ *ᵥ v.ofLp) = v.ofLp := by
        rw [Matrix.mulVec_mulVec, witnessRotMatrix_orth.1, Matrix.one_mulVec]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmv j
    rw [hPPt]; simp only
    rw [show -(4 * witnessLam i) * (t₁ + t₂) =
        -(4 * witnessLam i) * t₁ + -(4 * witnessLam i) * t₂ by ring, Real.exp_add, mul_assoc]
  map_zero' := fun y ↦ by
    dsimp only [witnessFlowMap]
    have hPtP : witnessRotMatrixᵀ.toEuclideanLin (witnessRotMatrix.toEuclideanLin y) = y := by
      ext j
      have hmv : witnessRotMatrixᵀ *ᵥ (witnessRotMatrix *ᵥ y.ofLp) = y.ofLp := by
        rw [Matrix.mulVec_mulVec, witnessRotMatrix_orth.2, Matrix.one_mulVec]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmv j
    conv_rhs => rw [← hPtP]
    congr 1; ext i; simp

private lemma witnessFlow_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    witnessFlow t y = witnessFlowMap t y :=
  rfl

private lemma norm_witnessRotMatrix_mul (v : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessRotMatrix.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖witnessRotMatrix.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    change (witnessRotMatrix *ᵥ v.ofLp) ⬝ᵥ (witnessRotMatrix *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      witnessRotMatrix_orth.2, Matrix.one_mulVec]
  nlinarith [norm_nonneg (witnessRotMatrix.toEuclideanLin v), norm_nonneg v]

private lemma norm_witnessRotMatrix_transpose_mul (v : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessRotMatrixᵀ.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖witnessRotMatrixᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    change (witnessRotMatrixᵀ *ᵥ v.ofLp) ⬝ᵥ (witnessRotMatrixᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, witnessRotMatrix_orth.1, Matrix.one_mulVec]
  nlinarith [norm_nonneg (witnessRotMatrixᵀ.toEuclideanLin v), norm_nonneg v]

private lemma witnessFlow_tendsto_zero (y : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ witnessFlow t y) atTop (𝓝 0) := by
  have hcoord_lim : ∀ i : Fin 2, Tendsto (fun t : ℝ ↦
      Real.exp (-(4 * witnessLam i) * t) * (witnessRotMatrix.toEuclideanLin y) i)
      atTop (𝓝 0) := fun i ↦ by
    have hpos : 0 < 4 * witnessLam i := by fin_cases i <;> norm_num [witnessLam]
    have hmul : Tendsto (fun t : ℝ ↦ (4 * witnessLam i) * t) atTop atTop :=
      tendsto_id.const_mul_atTop hpos
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(4 * witnessLam i) * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun t ↦ by
        simp only [Function.comp_apply, neg_mul]
    simpa only [zero_mul] using h0.mul_const _
  have hvec_lim : Tendsto (fun t : ℝ ↦ (WithLp.toLp 2 fun i ↦
      Real.exp (-(4 * witnessLam i) * t) * (witnessRotMatrix.toEuclideanLin y) i))
      atTop (𝓝 0) := by
    have h0 : (WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
    refine Tendsto.congr (fun _ ↦ rfl) ?_
    rw [← h0]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hcoord_lim)
  have htot := witnessRotMatrixᵀ.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt
    |>.tendsto.comp hvec_lim
  rw [map_zero] at htot
  exact htot.congr fun t ↦ (witnessFlow_eq t y).symm

/-- Assumption 4: `0` is an asymptotically stable equilibrium of `witnessFlow`. -/
theorem witness_isAsymptoticallyStable :
    IsAsymptoticallyStableEquilibrium witnessF witnessFlow 0 := by
  refine ⟨fun y s ↦ ?_, fun ε hε ↦ ⟨ε, hε, fun y hy t ht ↦ ?_⟩,
    ⟨1, zero_lt_one, fun y _ ↦ witnessFlow_tendsto_zero y⟩⟩
  · have hcoord : ∀ i : Fin 2, HasDerivAt
        (fun τ : ℝ ↦ Real.exp (-(4 * witnessLam i) * τ) * (witnessRotMatrix.toEuclideanLin y) i)
        ((-(4 * witnessLam i)) *
          (Real.exp (-(4 * witnessLam i) * s) * (witnessRotMatrix.toEuclideanLin y) i)) s :=
      fun i ↦ by
        have hd : HasDerivAt (fun τ : ℝ ↦ -(4 * witnessLam i) * τ) (-(4 * witnessLam i)) s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-(4 * witnessLam i))
        convert (hd.exp).mul_const ((witnessRotMatrix.toEuclideanLin y) i) using 1
        ring
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hsplit : ∀ v : EuclideanSpace ℝ (Fin 2), v = v 0 • e0 + v 1 • e1 := fun v ↦ by
      ext i; fin_cases i <;> simp [e0, e1]
    have hfun : (fun τ ↦ witnessFlow τ y) = fun τ ↦
        (Real.exp (-(4 * witnessLam 0) * τ) * (witnessRotMatrix.toEuclideanLin y) 0) •
          witnessRotMatrixᵀ.toEuclideanLin e0 +
        (Real.exp (-(4 * witnessLam 1) * τ) * (witnessRotMatrix.toEuclideanLin y) 1) •
          witnessRotMatrixᵀ.toEuclideanLin e1 := funext fun τ ↦ by
      rw [witnessFlow_eq]
      dsimp only [witnessFlowMap]
      rw [hsplit (WithLp.toLp 2 fun i ↦ _), map_add, map_smul, map_smul]
    have hgrad_eq : -gradient witnessF (witnessFlow s y) =
        ((-(4 * witnessLam 0)) *
          (Real.exp (-(4 * witnessLam 0) * s) * (witnessRotMatrix.toEuclideanLin y) 0)) •
            witnessRotMatrixᵀ.toEuclideanLin e0 +
        ((-(4 * witnessLam 1)) *
          (Real.exp (-(4 * witnessLam 1) * s) * (witnessRotMatrix.toEuclideanLin y) 1)) •
            witnessRotMatrixᵀ.toEuclideanLin e1 := by
      rw [witnessF_gradient, ← map_smul, ← map_smul, ← map_add, witnessFlow_eq]
      dsimp only [witnessFlowMap, witnessMatrixH]
      ext j
      have hPPt : witnessRotMatrix * witnessRotMatrixᵀ = 1 := witnessRotMatrix_orth.1
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
        Real.exp (-(4 * witnessLam i) * s) * (witnessRotMatrix.toEuclideanLin y) i
      have hmv : -(witnessMatrixH *ᵥ (witnessRotMatrixᵀ *ᵥ v.ofLp)) =
          witnessRotMatrixᵀ *ᵥ (fun i ↦ -(4 * witnessLam i) * v.ofLp i) := by
        rw [witnessMatrixH, Matrix.smul_mulVec]
        have h1 : (witnessRotMatrixᵀ * Matrix.diagonal witnessLam * witnessRotMatrix) *ᵥ
            (witnessRotMatrixᵀ *ᵥ v.ofLp) =
            witnessRotMatrixᵀ *ᵥ (fun i ↦ witnessLam i * v.ofLp i) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hPPt, Matrix.mul_one, ← Matrix.mulVec_mulVec]
          exact congrArg (witnessRotMatrixᵀ *ᵥ ·)
            (funext fun i ↦ Matrix.mulVec_diagonal witnessLam v.ofLp i)
        rw [h1, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
        congr 1; ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hLHS : (-witnessMatrixH.toEuclideanLin (witnessRotMatrixᵀ.toEuclideanLin v)) j =
          (witnessRotMatrixᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦
            -(4 * witnessLam i) * v.ofLp i)) j := by
        simp only [PiLp.neg_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        exact congrFun hmv j
      refine hLHS.trans (congrArg (fun u ↦ (witnessRotMatrixᵀ.toEuclideanLin u) j) ?_)
      ext i; fin_cases i <;> simp [v, e0, e1]
    rw [hfun, hgrad_eq]
    exact ((hcoord 0).smul_const _).add ((hcoord 1).smul_const _)
  · rw [dist_zero_right] at hy ⊢
    rw [witnessFlow_eq]
    dsimp only [witnessFlowMap]
    rw [norm_witnessRotMatrix_transpose_mul]
    have hnorm_le : ‖(WithLp.toLp 2 fun i ↦
        Real.exp (-(4 * witnessLam i) * t) * (witnessRotMatrix.toEuclideanLin y) i)‖ ≤
        ‖witnessRotMatrix.toEuclideanLin y‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlam_nn : 0 ≤ witnessLam i := by fin_cases i <;> norm_num [witnessLam]
      have hexp_le : Real.exp (-(4 * witnessLam i) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le hexp_le)
    exact (hnorm_le.trans_eq (norm_witnessRotMatrix_mul y)).trans_lt hy

/-- Global basin of attraction `basinOfAttraction witnessFlow {0} = Set.univ`. -/
theorem witness_basinOfAttraction :
    Dynamics.Semigroup.basinOfAttraction witnessFlow ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty 0)]
  simpa only [Metric.infDist_singleton, ← tendsto_iff_dist_tendsto_zero] using
    witnessFlow_tendsto_zero y

/-! ### 3. Joint Probability Space, Perturbations, Half-Space Sampling, and Iterates -/

/-- Sample space `(ℕ × Fin 5) → Fin 12` supporting independent Rademacher perturbations,
symmetric measurement noises, and uniform half-space draws (`lcm(2, 3, 4) = 12`). -/
abbrev WitnessOmega : Type := (ℕ × Fin 5) → Fin 12

private noncomputable def witnessCoordProb : Measure (Fin 12) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin 12))

private instance instIsProbabilityMeasureWitnessCoordProb :
    IsProbabilityMeasure witnessCoordProb := by
  rw [witnessCoordProb]; infer_instance

/-- Infinite-product probability measure `P` on `WitnessOmega`. -/
noncomputable def witnessP : Measure WitnessOmega :=
  Measure.infinitePi fun _ : ℕ × Fin 5 ↦ witnessCoordProb

instance instIsProbabilityMeasureWitnessP : IsProbabilityMeasure witnessP := by
  rw [witnessP]; infer_instance

private def witnessCoord (p : ℕ × Fin 5) (ω : WitnessOmega) : Fin 12 := ω p

/-- Natural filtration `ℱ_k = σ({ω(m, r) : m < k})` on `WitnessOmega`. -/
noncomputable def witnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace WitnessOmega) where
  seq k := TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Fin 5 | p.1 < k}
  mono' _ _ h := TauCeti.Probability.blockSigma_mono fun _ hp ↦ lt_of_lt_of_le hp h
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_pi_apply p

/-- Step size sequence `a_0 = 1/4`, `a_k = (1/4) / k` (`k ≥ 1`). -/
@[expose] noncomputable def witnessA (k : ℕ) : ℝ :=
  if k = 0 then (1 / 4 : ℝ) else (1 / 4 : ℝ) / (k : ℝ) ^ (1 : ℝ)

/-- Evaluation of `witnessA` at `k = 0`. -/
@[simp] theorem witnessA_zero : witnessA 0 = 1 / 4 := by
  simp [witnessA]

/-- Evaluation of `witnessA` for `k ≥ 1`. -/
theorem witnessA_of_pos {k : ℕ} (hk : 1 ≤ k) : witnessA k = (1 / 4 : ℝ) / (k : ℝ) ^ (1 : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  simp [witnessA, hk0]

/-- Perturbation sequence `c_0 = 1`, `c_k = 1 / k^{3/8}` (`k ≥ 1`). -/
@[expose] noncomputable def witnessC (k : ℕ) : ℝ :=
  if k = 0 then (1 : ℝ) else (1 : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)

/-- Evaluation of `witnessC` at `k = 0`. -/
@[simp] theorem witnessC_zero : witnessC 0 = 1 := by
  simp [witnessC]

/-- Evaluation of `witnessC` for `k ≥ 1`. -/
theorem witnessC_of_pos {k : ℕ} (hk : 1 ≤ k) : witnessC k = (1 : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  simp [witnessC, hk0]

private def signOfFin12 (u : Fin 12) : ℝ := if u.val < 6 then 1 else -1

private def vecOfFin4 (j : Fin 4) : Fin 2 → ℝ :=
  fun i ↦ if (if i = 0 then j.val / 2 = 0 else j.val % 2 = 0) then 1 else -1

private noncomputable def hsMask (v : EuclideanSpace ℝ (Fin 2)) : Fin 4 → Bool :=
  fun j ↦ decide (0 ≤ vecOfFin4 j ⬝ᵥ v.ofLp)

private def pickIdxOfMask (m : Fin 4 → Bool) (u : Fin 12) : Fin 4 :=
  let L := ([0, 1, 2, 3] : List (Fin 4)).filter m
  if h : 0 < L.length then L[u.val % L.length]'(Nat.mod_lt _ h) else 0

private noncomputable def pickHalfSpace (v : EuclideanSpace ℝ (Fin 2)) (u : Fin 12) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (vecOfFin4 (pickIdxOfMask (hsMask v) u))

/-- Rademacher perturbation vector `ξ_k ∈ {-1, 1}²` built from coordinates `(k, 0), (k, 1)`. -/
noncomputable def witnessXi (k : ℕ) (ω : WitnessOmega) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ signOfFin12 (ω (k, Fin.castAdd 3 j))

/-- Symmetric `±1` measurement noise `ε_k^+` built from coordinate `(k, 2)`. -/
def witnessEpsPlus (k : ℕ) (ω : WitnessOmega) : ℝ := signOfFin12 (ω (k, 2))

/-- Symmetric `±1` measurement noise `ε_k^-` built from coordinate `(k, 3)`. -/
def witnessEpsMinus (k : ℕ) (ω : WitnessOmega) : ℝ := signOfFin12 (ω (k, 3))

/-- SPSA1-A gradient estimator `ĝ_k` for the witness model. -/
noncomputable def witnessGHat (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (ω : WitnessOmega) : EuclideanSpace ℝ (Fin 2) :=
  spsaGradEst
    (witnessF (x + witnessC k • witnessXi k ω) + witnessEpsPlus k ω)
    (witnessF (x - witnessC k • witnessXi k ω) + witnessEpsMinus k ω)
    (witnessC k) (witnessXi k ω)

/-- Definitional formula for `witnessGHat`. -/
theorem witnessGHat_def (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : WitnessOmega) :
    witnessGHat x k ω = spsaGradEst
      (witnessF (x + witnessC k • witnessXi k ω) + witnessEpsPlus k ω)
      (witnessF (x - witnessC k • witnessXi k ω) + witnessEpsMinus k ω)
      (witnessC k) (witnessXi k ω) := by
  rfl

/-- SPSA1-A iterates `(x̂_k)` starting at `x̂_0 = (1, -1)` and following Algorithm 1. -/
noncomputable def witnessXHat : ℕ → WitnessOmega → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ WithLp.toLp 2 ![1, -1]
  | k + 1 => fun ω ↦
      let x := witnessXHat k ω
      let g := witnessGHat x k ω
      spsa1AStep x g (pickHalfSpace g (ω (k, 4))) (witnessA k)

/-- Gradient estimator `ĝ_k(x̂_k)` along `witnessXHat`. -/
noncomputable def witnessGProcess (k : ℕ) (ω : WitnessOmega) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessGHat (witnessXHat k ω) k ω

/-- Definitional formula for `witnessGProcess`. -/
theorem witnessGProcess_def (k : ℕ) (ω : WitnessOmega) :
    witnessGProcess k ω = witnessGHat (witnessXHat k ω) k ω := by
  rfl

/-- Uniform half-space vector `ξ̂_k` along `witnessGProcess` drawn via coordinate `(k, 4)`. -/
noncomputable def witnessXiHat (k : ℕ) (ω : WitnessOmega) : EuclideanSpace ℝ (Fin 2) :=
  pickHalfSpace (witnessGProcess k ω) (ω (k, 4))

/-- Initial value `witnessXHat 0 ω = (1, -1)`. -/
theorem witnessXHat_zero (ω : WitnessOmega) : witnessXHat 0 ω = WithLp.toLp 2 ![1, -1] := by
  rfl

/-- Recursive step relation for `witnessXHat`. -/
theorem witnessXHat_succ (k : ℕ) (ω : WitnessOmega) :
    witnessXHat (k + 1) ω =
      spsa1AStep (witnessXHat k ω) (witnessGProcess k ω) (witnessXiHat k ω) (witnessA k) := by
  rfl

/-- Unit square identities `|ε_k^±| = 1` and `(ε_k^±)² = 1`. -/
theorem witnessEps_abs_eq_one (k : ℕ) (ω : WitnessOmega) :
    |witnessEpsPlus k ω| = 1 ∧ |witnessEpsMinus k ω| = 1 := by
  constructor <;> · simp only [witnessEpsPlus, witnessEpsMinus, signOfFin12]; split_ifs <;> norm_num

/-- Euclidean norm `‖witnessXi k ω‖ = √2` and `signVectors 2` membership. -/
theorem witnessXi_mem_and_norm (k : ℕ) (ω : WitnessOmega) :
    (witnessXi k ω).ofLp ∈ signVectors 2 ∧ ‖witnessXi k ω‖ = Real.sqrt 2 := by
  have hmem : (witnessXi k ω).ofLp ∈ signVectors 2 := mem_signVectors_iff.mpr fun j ↦ by
    simp only [witnessXi, WithLp.ofLp_toLp, signOfFin12]; split_ifs <;> simp
  exact ⟨hmem, norm_toLp_signVectors hmem⟩

/-- Assumption 1 for `(witnessA, witnessC)`. -/
theorem witness_isSpsa1AGainSchedule : IsSpsa1AGainSchedule witnessA witnessC := by
  have hsp := spall_isSpsa1AGainSchedule (a₀ := (1 / 4 : ℝ)) (c₀ := (1 : ℝ)) (A := 0)
    (α := 1) (γ := 3 / 8) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num) (by norm_num)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hk : k = 0
    · simp only [witnessA, hk, ↓reduceIte]; norm_num
    · simp only [witnessA, hk, ↓reduceIte]; positivity
  · by_cases hk : k = 0
    · simp only [witnessC, hk, ↓reduceIte]; norm_num
    · simp only [witnessC, hk, ↓reduceIte]; positivity
  · refine hsp.2.2.1.comp (tendsto_sub_atTop_nat 1) |>.congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : k ≠ 0 := by omega
    simp only [Function.comp_apply, witnessA, hk0, ↓reduceIte, add_zero]
    congr 2; rw [Nat.cast_sub hk, Nat.cast_one]; ring
  · intro hsum
    have hshift : Summable (fun k : ℕ ↦ witnessA (k + 1)) := (summable_nat_add_iff 1).mpr hsum
    have heq : (fun k : ℕ ↦ witnessA (k + 1)) =
        fun k : ℕ ↦ (1 / 4 : ℝ) / ((k : ℝ) + 1 + 0) ^ (1 : ℝ) := funext fun k ↦ by
      simp [witnessA, Nat.cast_add, add_zero]
    exact hsp.2.2.2.1 (heq ▸ hshift)
  · refine hsp.2.2.2.2.1.comp (tendsto_sub_atTop_nat 1) |>.congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : k ≠ 0 := by omega
    simp only [Function.comp_apply, witnessC, hk0, ↓reduceIte]
    congr 2; rw [Nat.cast_sub hk, Nat.cast_one]; ring
  · rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ ↦ (witnessA (k + 1) / witnessC (k + 1)) ^ 2) =
        fun k : ℕ ↦ ((1 / 4 : ℝ) / ((k : ℝ) + 1 + 0) ^ (1 : ℝ) /
          ((1 : ℝ) / ((k : ℝ) + 1) ^ (3 / 8 : ℝ))) ^ 2 := funext fun k ↦ by
      simp [witnessA, witnessC, Nat.cast_add, add_zero]
    exact heq ▸ hsp.2.2.2.2.2

private lemma witnessCoord_iIndepFun : ProbabilityTheory.iIndepFun witnessCoord witnessP :=
  ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma map_signOfFin12_eq_rademacher :
    witnessCoordProb.map signOfFin12 = TauCeti.Probability.rademacherMeasure := by
  classical
  rw [TauCeti.Probability.rademacherMeasure_eq]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (Measurable.of_discrete : Measurable signOfFin12) hs,
    witnessCoordProb, ProbabilityTheory.uniformOn_univ]
  have hfin_count : ∀ u : Finset (Fin 12), Measure.count (u : Set (Fin 12)) = (u.card : ℝ≥0∞) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      have hdisj : Disjoint ({a} : Set (Fin 12)) (u : Set (Fin 12)) :=
        Set.disjoint_singleton_left.mpr (by simpa only [Finset.mem_coe] using ha)
      rw [Finset.coe_insert, Set.insert_eq, measure_union hdisj (Finset.measurableSet u),
        Measure.count_singleton, ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        add_comm]
  have hcount : Measure.count (signOfFin12 ⁻¹' s) =
      ((Finset.univ.filter fun u : Fin 12 ↦ signOfFin12 u ∈ s).card : ℝ≥0∞) := by
    let t : Finset (Fin 12) := Finset.univ.filter fun u : Fin 12 ↦ signOfFin12 u ∈ s
    have ht : signOfFin12 ⁻¹' s = (t : Set (Fin 12)) := by ext u; simp [t]
    rw [ht, hfin_count t]
  have hsix : (6 : ℝ≥0∞) / 12 = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.div_eq_inv_mul, mul_comm, show (12 : ℝ≥0∞) = 6 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hcount, Fintype.card_fin]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
  · have hf : (Finset.univ.filter fun u : Fin 12 ↦ signOfFin12 u ∈ s) = Finset.univ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp only [signOfFin12]; split_ifs <;> assumption
    rw [hf, Finset.card_univ, Fintype.card_fin, Set.indicator_of_mem h1, Set.indicator_of_mem hm1]
    norm_num
    rw [ENNReal.div_self (by norm_num) (by norm_num), ← one_div, ENNReal.add_halves 1]
  · have hf : (Finset.univ.filter fun u : Fin 12 ↦ signOfFin12 u ∈ s) =
        Finset.univ.filter fun u : Fin 12 ↦ u.val < 6 := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [signOfFin12]; by_cases hu : u.val < 6 <;> simp [hu, h1, hm1]
    have hc : (Finset.univ.filter fun u : Fin 12 ↦ u.val < 6).card = 6 := by decide
    rw [hf, hc, Set.indicator_of_mem h1, Set.indicator_of_notMem hm1]
    norm_num; exact hsix
  · have hf : (Finset.univ.filter fun u : Fin 12 ↦ signOfFin12 u ∈ s) =
        Finset.univ.filter fun u : Fin 12 ↦ ¬ u.val < 6 := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [signOfFin12]; by_cases hu : u.val < 6 <;> simp [hu, h1, hm1]
    have hc : (Finset.univ.filter fun u : Fin 12 ↦ ¬ u.val < 6).card = 6 := by decide
    rw [hf, hc, Set.indicator_of_notMem h1, Set.indicator_of_mem hm1]
    norm_num; exact hsix
  · have hf : (Finset.univ.filter fun u : Fin 12 ↦ signOfFin12 u ∈ s) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      dsimp only [signOfFin12]; split_ifs <;> assumption
    rw [hf, Finset.card_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem hm1]
    simp

/-- Product Rademacher distribution of `witnessXi k` under `witnessP`. -/
theorem witnessXi_law (k : ℕ) :
    witnessP.map (fun ω ↦ (witnessXi k ω).ofLp) = rademacherSignVecMeasure 2 := by
  let f_idx : Fin 2 → ℕ × Fin 5 := fun j ↦ (k, Fin.castAdd 3 j)
  have hf_inj : Function.Injective f_idx := fun j₁ j₂ h ↦
    Fin.ext (by simpa [f_idx] using congrArg (fun p : ℕ × Fin 5 ↦ p.2.val) h)
  have hmap1 : witnessP.map (fun ω j ↦ ω (f_idx j)) =
      Measure.infinitePi fun _ : Fin 2 ↦ witnessCoordProb := by
    rw [witnessP]; exact Measure.map_infinitePi_infinitePi_of_inj hf_inj
  have heq : (fun ω ↦ (witnessXi k ω).ofLp) =
      (fun v j ↦ signOfFin12 (v j)) ∘ (fun ω j ↦ ω (f_idx j)) := funext fun _ ↦ rfl
  have hm1 : Measurable (fun (ω : WitnessOmega) j ↦ ω (f_idx j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f_idx j)
  have hm2 : Measurable (fun (v : Fin 2 → Fin 12) j ↦ signOfFin12 (v j)) :=
    measurable_pi_iff.mpr fun j ↦
      (Measurable.of_discrete : Measurable signOfFin12).comp (measurable_pi_apply j)
  rw [heq, ← Measure.map_map hm2 hm1, hmap1, Measure.infinitePi_eq_pi,
    Measure.pi_map_pi fun _ ↦ (Measurable.of_discrete : Measurable signOfFin12).aemeasurable,
    rademacherSignVecMeasure_def]
  simp_rw [map_signOfFin12_eq_rademacher]

private lemma measurable_pickHalfSpace (u : Fin 12) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ pickHalfSpace v u) := by
  have hmask : Measurable hsMask := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    have hdot : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ vecOfFin4 j ⬝ᵥ v.ofLp) := by
      have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ vecOfFin4 j ⬝ᵥ v.ofLp) =
          fun v ↦ vecOfFin4 j 0 * v 0 + vecOfFin4 j 1 * v 1 := funext fun v ↦ by
        simp [dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
    have hset : MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ vecOfFin4 j ⬝ᵥ v.ofLp} :=
      (isClosed_le continuous_const hdot).measurableSet
    have hm_ite : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        if 0 ≤ vecOfFin4 j ⬝ᵥ v.ofLp then true else false) :=
      Measurable.ite hset measurable_const measurable_const
    have heq_dec : (fun v : EuclideanSpace ℝ (Fin 2) ↦ hsMask v j) =
        fun v ↦ if 0 ≤ vecOfFin4 j ⬝ᵥ v.ofLp then true else false := funext fun v ↦ by
      simp only [hsMask]
      split_ifs with h
      · exact decide_eq_true h
      · exact decide_eq_false h
    rwa [heq_dec]
  have hpick_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ pickHalfSpace v u) =
      fun v ↦ ∑ m : Fin 4 → Bool, if hsMask v = m then
        (WithLp.toLp 2 (vecOfFin4 (pickIdxOfMask m u)) : EuclideanSpace ℝ (Fin 2)) else 0 := by
    funext v
    change WithLp.toLp 2 (vecOfFin4 (pickIdxOfMask (hsMask v) u)) = _
    symm
    refine (Finset.sum_eq_single (hsMask v) (fun m _ hne ↦ by simp [hne.symm])
      (by simp)).trans ?_
    simp
  rw [hpick_eq]
  exact Finset.measurable_sum _ fun m _ ↦
    Measurable.ite (hmask (measurableSet_singleton m)) measurable_const measurable_const

private lemma measurable_pickHalfSpace_pair :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Fin 12 ↦ pickHalfSpace p.1 p.2) := by
  have hpick_pair : (fun p : EuclideanSpace ℝ (Fin 2) × Fin 12 ↦ pickHalfSpace p.1 p.2) =
      fun p ↦ ∑ u : Fin 12, if p.2 = u then pickHalfSpace p.1 u else 0 := by
    funext ⟨v, u₀⟩
    symm
    refine (Finset.sum_eq_single u₀ (fun u _ hne ↦ by simp [hne.symm])
      (by simp)).trans ?_
    simp
  rw [hpick_pair]
  refine Finset.measurable_sum _ fun u _ ↦ ?_
  exact Measurable.ite (measurable_snd (measurableSet_singleton u))
    ((measurable_pickHalfSpace u).comp measurable_fst) measurable_const

private lemma witness_g_xiHat_step (k : ℕ)
    (hx : StronglyMeasurable[witnessFiltration k] (witnessXHat k)) :
    StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord
        ({p : ℕ × Fin 5 | p.1 < k} ∪ {(k, 0), (k, 1), (k, 2), (k, 3)})]
        (witnessGProcess k) ∧
      StronglyMeasurable[witnessFiltration (k + 1)] (witnessXiHat k) ∧
      StronglyMeasurable[witnessFiltration (k + 1)] (witnessXHat (k + 1)) := by
  let S_g : Set (ℕ × Fin 5) :=
    {p : ℕ × Fin 5 | p.1 < k} ∪ {(k, 0), (k, 1), (k, 2), (k, 3)}
  have hcoord_meas : ∀ (S : Set (ℕ × Fin 5)) {p : ℕ × Fin 5}, p ∈ S →
      Measurable[TauCeti.Probability.blockSigma witnessCoord S] (fun ω ↦ ω p) := by
    intro S p hp
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord) hp
  have hwf_k : witnessFiltration k =
      TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Fin 5 | p.1 < k} := rfl
  have hwf_k1 : witnessFiltration (k + 1) =
      TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Fin 5 | p.1 < k + 1} := rfl
  have hm_x : Measurable[TauCeti.Probability.blockSigma witnessCoord S_g] (witnessXHat k) := by
    refine (hx.mono ?_).measurable
    rw [hwf_k]
    exact TauCeti.Probability.blockSigma_mono Set.subset_union_left
  have hm_xi : Measurable[TauCeti.Probability.blockSigma witnessCoord S_g] (witnessXi k) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    rw [@measurable_pi_iff WitnessOmega _ _ (TauCeti.Probability.blockSigma witnessCoord S_g) _]
    intro j
    have hj : (k, Fin.castAdd 3 j) ∈ S_g := by fin_cases j <;> simp [S_g]
    exact (Measurable.of_discrete : Measurable signOfFin12).comp (hcoord_meas S_g hj)
  have hm_ep : Measurable[TauCeti.Probability.blockSigma witnessCoord S_g] (witnessEpsPlus k) :=
    (Measurable.of_discrete : Measurable signOfFin12).comp (hcoord_meas S_g (by simp [S_g]))
  have hm_em : Measurable[TauCeti.Probability.blockSigma witnessCoord S_g] (witnessEpsMinus k) :=
    (Measurable.of_discrete : Measurable signOfFin12).comp (hcoord_meas S_g (by simp [S_g]))
  have hm_g : Measurable[TauCeti.Probability.blockSigma witnessCoord S_g] (witnessGProcess k) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    rw [@measurable_pi_iff WitnessOmega _ _ (TauCeti.Probability.blockSigma witnessCoord S_g) _]
    intro i
    have hfp := witnessF_measurable.comp (hm_x.add (hm_xi.const_smul (witnessC k)))
    have hfm := witnessF_measurable.comp (hm_x.sub (hm_xi.const_smul (witnessC k)))
    exact ((((hfp.add hm_ep).sub (hfm.add hm_em)).div_const (2 * witnessC k)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hm_xi |>.inv))
  have hsub_g : S_g ⊆ {p : ℕ × Fin 5 | p.1 < k + 1} := fun p hp ↦ by
    rcases hp with hm' | h
    · exact Nat.lt_succ_of_lt hm'
    · rcases h with rfl | rfl | rfl | rfl <;> exact Nat.lt_succ_self _
  have hm_x' : Measurable[witnessFiltration (k + 1)] (witnessXHat k) := by
    rw [hwf_k1]; exact hm_x.mono (TauCeti.Probability.blockSigma_mono hsub_g) le_rfl
  have hm_g' : Measurable[witnessFiltration (k + 1)] (witnessGProcess k) := by
    rw [hwf_k1]; exact hm_g.mono (TauCeti.Probability.blockSigma_mono hsub_g) le_rfl
  have hm_u : Measurable[witnessFiltration (k + 1)] (fun ω ↦ ω (k, 4)) := by
    rw [hwf_k1]; exact hcoord_meas {p : ℕ × Fin 5 | p.1 < k + 1} (Nat.lt_succ_self k)
  have hm_xiHat : Measurable[witnessFiltration (k + 1)] (witnessXiHat k) := by
    have hxi_eq : witnessXiHat k =
        (fun p : EuclideanSpace ℝ (Fin 2) × Fin 12 ↦ pickHalfSpace p.1 p.2) ∘
          (fun ω ↦ (witnessGProcess k ω, ω (k, 4))) := rfl
    rw [hxi_eq]
    exact measurable_pickHalfSpace_pair.comp (hm_g'.prodMk hm_u)
  have hm_rho : Measurable[witnessFiltration (k + 1)]
      (fun ω ↦ (1 + spsa1ARhoK (witnessGProcess k ω))⁻¹) := by
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    exact ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hm_g'
  have hstep_eq : witnessXHat (k + 1) = fun ω ↦
      witnessXHat k ω -
        (witnessA k * (1 + spsa1ARhoK (witnessGProcess k ω))⁻¹) •
          (witnessGProcess k ω + witnessXiHat k ω) := by
    ext ω i
    simp only [witnessXHat_succ, spsa1AStep_eq, spsa1ADir_def, smul_smul]
  refine ⟨hm_g.stronglyMeasurable, hm_xiHat.stronglyMeasurable, ?_⟩
  rw [hstep_eq]
  exact (hm_x'.sub ((hm_rho.const_mul (witnessA k)).smul (hm_g'.add hm_xiHat))).stronglyMeasurable

private lemma witness_xHat_adapted (k : ℕ) :
    StronglyMeasurable[witnessFiltration k] (witnessXHat k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih => exact (witness_g_xiHat_step k ih).2.2

private lemma witness_g_blockSigma (k : ℕ) :
    StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord
      ({p : ℕ × Fin 5 | p.1 < k} ∪ {(k, 0), (k, 1), (k, 2), (k, 3)})]
      (witnessGProcess k) :=
  (witness_g_xiHat_step k (witness_xHat_adapted k)).1

/-- Adaptedness of `(witnessXHat, witnessGProcess, witnessXiHat)` and coordinate measurabilities. -/
theorem witness_adapted :
    (∀ k, StronglyMeasurable[witnessFiltration k] (witnessXHat k)) ∧
      (∀ k, StronglyMeasurable[witnessFiltration (k + 1)] (witnessGProcess k)) ∧
      (∀ k, StronglyMeasurable[witnessFiltration (k + 1)] (witnessXiHat k)) ∧
      (∀ k, Measurable (witnessXi k)) ∧
      (∀ k, Measurable (witnessEpsPlus k)) ∧
      (∀ k, Measurable (witnessEpsMinus k)) := by
  have hg_F : ∀ k, StronglyMeasurable[witnessFiltration (k + 1)] (witnessGProcess k) := fun k ↦ by
    change StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord
      {p : ℕ × Fin 5 | p.1 < k + 1}] (witnessGProcess k)
    exact (witness_g_blockSigma k).mono (TauCeti.Probability.blockSigma_mono fun p hp ↦ by
      rcases hp with hm | h
      · exact Nat.lt_succ_of_lt hm
      · rcases h with rfl | rfl | rfl | rfl <;> exact Nat.lt_succ_self _)
  have hxi_m : ∀ k, Measurable (witnessXi k) := fun k ↦
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (Measurable.of_discrete : Measurable signOfFin12).comp (measurable_pi_apply _))
  exact ⟨witness_xHat_adapted, hg_F,
    fun k ↦ (witness_g_xiHat_step k (witness_xHat_adapted k)).2.1, hxi_m,
    fun k ↦ (Measurable.of_discrete : Measurable signOfFin12).comp (measurable_pi_apply _),
    fun k ↦ (Measurable.of_discrete : Measurable signOfFin12).comp (measurable_pi_apply _)⟩

/-- Independence of `witnessXi k` from `witnessFiltration k`. -/
theorem witness_xi_indep (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (witnessXi k ω).ofLp) inferInstance)
      (witnessFiltration k) witnessP := by
  let S_xi : Set (ℕ × Fin 5) := {(k, 0), (k, 1)}
  have hdisj : Disjoint S_xi {p : ℕ × Fin 5 | p.1 < k} :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases hp₁ with rfl | rfl <;> exact Nat.lt_irrefl k hp₂
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint witnessCoord_iIndepFun
    (fun _ ↦ measurable_pi_apply _) hdisj
  have hle : MeasurableSpace.comap (fun ω ↦ (witnessXi k ω).ofLp) inferInstance ≤
      TauCeti.Probability.blockSigma witnessCoord S_xi := by
    refine Measurable.comap_le ?_
    rw [@measurable_pi_iff WitnessOmega _ _ (TauCeti.Probability.blockSigma witnessCoord S_xi) _]
    intro j
    have hj : (k, Fin.castAdd 3 j) ∈ S_xi := by fin_cases j <;> simp [S_xi]
    exact (Measurable.of_discrete : Measurable signOfFin12).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord) hj)
  exact ProbabilityTheory.indep_of_indep_of_le hind hle le_rfl

private lemma integral_signOfFin12 (p : ℕ × Fin 5) :
    ∫ ω : WitnessOmega, signOfFin12 (ω p) ∂witnessP = 0 := by
  have hmap : witnessP.map (fun ω : WitnessOmega ↦ signOfFin12 (ω p)) =
      TauCeti.Probability.rademacherMeasure := by
    have heq : (fun ω : WitnessOmega ↦ signOfFin12 (ω p)) = signOfFin12 ∘ (fun ω ↦ ω p) := rfl
    rw [heq, ← Measure.map_map (Measurable.of_discrete : Measurable signOfFin12)
      (measurable_pi_apply p)]
    have heval : witnessP.map (fun ω : WitnessOmega ↦ ω p) = witnessCoordProb := by
      rw [witnessP]; exact Measure.infinitePi_map_eval (fun _ : ℕ × Fin 5 ↦ witnessCoordProb) p
    rw [heval, map_signOfFin12_eq_rademacher]
  have hm : AEMeasurable (fun ω : WitnessOmega ↦ signOfFin12 (ω p)) witnessP :=
    ((Measurable.of_discrete : Measurable signOfFin12).comp (measurable_pi_apply p)).aemeasurable
  have hid : ∫ ω : WitnessOmega, signOfFin12 (ω p) ∂witnessP =
      ∫ x : ℝ, x ∂(witnessP.map fun ω ↦ signOfFin12 (ω p)) :=
    (integral_map hm aestronglyMeasurable_id).symm
  rw [hid, hmap]
  exact TauCeti.Probability.integral_id_rademacherMeasure

/-- Conditional mean zero and constant conditional variance `2` for `ε_k^+ - ε_k^-`. -/
theorem witness_eps_condExp (k : ℕ) :
    witnessP[fun ω ↦ witnessEpsPlus k ω - witnessEpsMinus k ω |
        witnessFiltration k ⊔
          MeasurableSpace.comap (fun ω ↦ (witnessXi k ω).ofLp) inferInstance] =ᵐ[witnessP] 0 ∧
      witnessP[fun ω ↦ (witnessEpsPlus k ω - witnessEpsMinus k ω) ^ 2 |
        witnessFiltration k] =ᵐ[witnessP] (fun _ ↦ (2 : ℝ)) ∧
      witnessP[fun ω ↦ (witnessEpsPlus k ω - witnessEpsMinus k ω) ^ 2 |
        witnessFiltration k ⊔
          MeasurableSpace.comap (fun ω ↦ (witnessXi k ω).ofLp) inferInstance] =ᵐ[witnessP]
        fun _ ↦ (2 : ℝ) := by
  let S_eps : Set (ℕ × Fin 5) := {(k, 2), (k, 3)}
  let S_past : Set (ℕ × Fin 5) := {p : ℕ × Fin 5 | p.1 < k} ∪ {(k, 0), (k, 1)}
  have hdisj1 : Disjoint S_eps S_past := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | (h | h) <;>
      first | exact Nat.lt_irrefl k h | simp at h
  have hdisj2 : Disjoint S_eps {p : ℕ × Fin 5 | p.1 < k} :=
    hdisj1.mono_right Set.subset_union_left
  have hwf_k : witnessFiltration k =
      TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Fin 5 | p.1 < k} := rfl
  have hsig_past : witnessFiltration k ⊔
      MeasurableSpace.comap (fun ω ↦ (witnessXi k ω).ofLp) inferInstance ≤
      TauCeti.Probability.blockSigma witnessCoord S_past := by
    refine sup_le ?_ ?_
    · rw [hwf_k]; exact TauCeti.Probability.blockSigma_mono Set.subset_union_left
    · refine Measurable.comap_le ?_
      rw [@measurable_pi_iff WitnessOmega _ _
        (TauCeti.Probability.blockSigma witnessCoord S_past) _]
      intro j
      have hj : (k, Fin.castAdd 3 j) ∈ S_past := by fin_cases j <;> simp [S_past]
      exact (Measurable.of_discrete : Measurable signOfFin12).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord) hj)
  have hsig_le : TauCeti.Probability.blockSigma witnessCoord S_past ≤
      (inferInstance : MeasurableSpace WitnessOmega) :=
    TauCeti.Probability.blockSigma_le S_past fun p _ ↦ measurable_pi_apply p
  have hsig_eps_le : TauCeti.Probability.blockSigma witnessCoord S_eps ≤
      (inferInstance : MeasurableSpace WitnessOmega) :=
    TauCeti.Probability.blockSigma_le S_eps fun p _ ↦ measurable_pi_apply p
  have hm_diff : StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord S_eps]
      (fun ω ↦ witnessEpsPlus k ω - witnessEpsMinus k ω) := by
    have hp := (Measurable.of_discrete : Measurable signOfFin12).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord) (S := S_eps)
        (i := (k, 2)) (by simp [S_eps]))
    have hm := (Measurable.of_discrete : Measurable signOfFin12).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord) (S := S_eps)
        (i := (k, 3)) (by simp [S_eps]))
    exact (hp.sub hm).stronglyMeasurable
  have hind1 : Indep (TauCeti.Probability.blockSigma witnessCoord S_eps)
      (witnessFiltration k ⊔
        MeasurableSpace.comap (fun ω ↦ (witnessXi k ω).ofLp) inferInstance) witnessP :=
    ProbabilityTheory.indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint witnessCoord_iIndepFun
        (fun _ ↦ measurable_pi_apply _) hdisj1) le_rfl hsig_past
  have hind2 : Indep (TauCeti.Probability.blockSigma witnessCoord S_eps)
      (witnessFiltration k) witnessP := by
    rw [hwf_k]
    exact TauCeti.Probability.indep_blockSigma_of_disjoint witnessCoord_iIndepFun
      (fun _ ↦ measurable_pi_apply _) hdisj2
  have hi1 : Integrable (witnessEpsPlus k) witnessP :=
    Integrable.of_bound
      (((Measurable.of_discrete : Measurable signOfFin12).comp
        (measurable_pi_apply (k, 2))).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, (witnessEps_abs_eq_one k ω).1])
  have hi2 : Integrable (witnessEpsMinus k) witnessP :=
    Integrable.of_bound
      (((Measurable.of_discrete : Measurable signOfFin12).comp
        (measurable_pi_apply (k, 3))).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, (witnessEps_abs_eq_one k ω).2])
  have hint_diff : ∫ ω, witnessEpsPlus k ω - witnessEpsMinus k ω ∂witnessP = 0 := by
    rw [integral_sub hi1 hi2]
    simp only [witnessEpsPlus, witnessEpsMinus]
    rw [integral_signOfFin12, integral_signOfFin12, sub_zero]
  have hint_sq : ∫ ω, (witnessEpsPlus k ω - witnessEpsMinus k ω) ^ 2 ∂witnessP = 2 := by
    have hsq_eq : (fun ω ↦ (witnessEpsPlus k ω - witnessEpsMinus k ω) ^ 2) =
        fun ω ↦ (2 : ℝ) - 2 * (witnessEpsPlus k ω * witnessEpsMinus k ω) := funext fun ω ↦ by
      have hp2 : witnessEpsPlus k ω ^ 2 = 1 := by
        rw [← sq_abs, (witnessEps_abs_eq_one k ω).1, one_pow]
      have hm2 : witnessEpsMinus k ω ^ 2 = 1 := by
        rw [← sq_abs, (witnessEps_abs_eq_one k ω).2, one_pow]
      linarith [show (witnessEpsPlus k ω - witnessEpsMinus k ω) ^ 2 =
        witnessEpsPlus k ω ^ 2 - 2 * (witnessEpsPlus k ω * witnessEpsMinus k ω) +
          witnessEpsMinus k ω ^ 2 by ring]
    have hind_pm : IndepFun (witnessEpsPlus k) (witnessEpsMinus k) witnessP :=
      (witnessCoord_iIndepFun.indepFun (show ((k, 2) : ℕ × Fin 5) ≠ (k, 3) by simp)).comp
        (Measurable.of_discrete : Measurable signOfFin12)
        (Measurable.of_discrete : Measurable signOfFin12)
    have hmul_int : Integrable (fun ω ↦ witnessEpsPlus k ω * witnessEpsMinus k ω) witnessP :=
      Integrable.of_bound (hi1.1.mul hi2.1) 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, (witnessEps_abs_eq_one k ω).1,
          (witnessEps_abs_eq_one k ω).2, one_mul])
    have hmul0 : ∫ ω, witnessEpsPlus k ω * witnessEpsMinus k ω ∂witnessP = 0 := by
      have hmul_eq : (fun ω ↦ witnessEpsPlus k ω * witnessEpsMinus k ω) =
          witnessEpsPlus k * witnessEpsMinus k := rfl
      rw [hmul_eq, hind_pm.integral_mul_eq_mul_integral hi1.1 hi2.1]
      simp only [witnessEpsPlus, witnessEpsMinus]
      rw [integral_signOfFin12, zero_mul]
    rw [hsq_eq, integral_sub (integrable_const _) (hmul_int.const_mul 2), integral_const,
      probReal_univ, one_smul, integral_const_mul, hmul0, mul_zero, sub_zero]
  have hm_diff_sq : StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord S_eps]
      (fun ω ↦ (witnessEpsPlus k ω - witnessEpsMinus k ω) ^ 2) := hm_diff.pow 2
  have hce1 := condExp_indep_eq hsig_eps_le (hsig_past.trans hsig_le) hm_diff hind1
  have hce2 := condExp_indep_eq hsig_eps_le (witnessFiltration.le k) hm_diff_sq hind2
  have hce3 := condExp_indep_eq hsig_eps_le (hsig_past.trans hsig_le) hm_diff_sq hind1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hce1] with ω hω; rw [hω, hint_diff]; rfl
  · filter_upwards [hce2] with ω hω; rw [hω, hint_sq]
  · filter_upwards [hce3] with ω hω; rw [hω, hint_sq]

/-- Equicontinuous conditional variance `HasEquicontinuousSpsaCondVar` with constant value `2`. -/
theorem witness_hasEquicontinuousCondVar :
    HasEquicontinuousSpsaCondVar witnessP witnessFiltration witnessC witnessXi
      witnessEpsPlus witnessEpsMinus := by
  refine ⟨fun _ _ _ ↦ (2 : ℝ), Metric.closedBall 0 2, isCompact_closedBall 0 2,
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).isConnected
      (Metric.nonempty_closedBall.mpr (by norm_num)),
    Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_,
    fun _ _ ↦ stronglyMeasurable_const,
    fun k ↦ (witness_eps_condExp k).2.2,
    ae_of_all _ fun _ ↦ ⟨0, fun _ _ ↦ continuousOn_const, fun ε hε ↦ ⟨1, one_pos,
      fun _ _ _ _ _ ↦ by simpa using hε⟩⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
  have hc_le : |witnessC k| ≤ 1 := by
    by_cases hk : k = 0
    · simp [witnessC, hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hpos : 0 < witnessC k := witness_isSpsa1AGainSchedule.2.1 k
      rw [abs_of_pos hpos, witnessC, ite_eq_right hk]
      exact (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mpr
        (Real.one_le_rpow hk1 (by norm_num))
  rw [(witnessXi_mem_and_norm k ω).2]
  calc |witnessC k| * Real.sqrt 2
      ≤ 1 * Real.sqrt 2 := mul_le_mul_of_nonneg_right hc_le (by positivity)
    _ ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma hsMask_pairs (v : EuclideanSpace ℝ (Fin 2)) :
    (hsMask v 0 || hsMask v 3) = true ∧ (hsMask v 1 || hsMask v 2) = true := by
  have h30 : vecOfFin4 3 = -vecOfFin4 0 := funext fun i ↦ by fin_cases i <;> simp [vecOfFin4]
  have h21 : vecOfFin4 2 = -vecOfFin4 1 := funext fun i ↦ by fin_cases i <;> simp [vecOfFin4]
  constructor
  · by_cases h0 : 0 ≤ vecOfFin4 0 ⬝ᵥ v.ofLp
    · simp only [hsMask, decide_eq_true h0, Bool.true_or]
    · have h3 : 0 ≤ vecOfFin4 3 ⬝ᵥ v.ofLp := by rw [h30, neg_dotProduct]; linarith
      simp only [hsMask, decide_eq_true h3, Bool.or_true]
  · by_cases h1 : 0 ≤ vecOfFin4 1 ⬝ᵥ v.ofLp
    · simp only [hsMask, decide_eq_true h1, Bool.true_or]
    · have h2 : 0 ≤ vecOfFin4 2 ⬝ᵥ v.ofLp := by rw [h21, neg_dotProduct]; linarith
      simp only [hsMask, decide_eq_true h2, Bool.or_true]

private lemma mask_pick_props :
    ∀ m : Fin 4 → Bool, (m 0 || m 3) = true → (m 1 || m 2) = true →
      0 < (([0, 1, 2, 3] : List (Fin 4)).filter m).length ∧
      (∀ u : Fin 12, m (pickIdxOfMask m u) = true) ∧
      (∀ j : Fin 4, (Finset.univ.filter fun u : Fin 12 ↦ pickIdxOfMask m u = j).card *
        (([0, 1, 2, 3] : List (Fin 4)).filter m).length = if m j then 12 else 0) := by
  decide

private lemma vecOfFin4_injective : Function.Injective vecOfFin4 := by
  have hbool : Function.Injective
      (fun j : Fin 4 ↦ fun i : Fin 2 ↦
        decide (if i = 0 then j.val / 2 = 0 else j.val % 2 = 0)) := by
    decide
  intro a b h
  apply hbool
  ext i
  have hi := congrFun h i
  dsimp only [vecOfFin4] at hi
  dsimp only
  by_cases h1 : (if i = 0 then a.val / 2 = 0 else a.val % 2 = 0) <;>
    by_cases h2 : (if i = 0 then b.val / 2 = 0 else b.val % 2 = 0)
  · rw [decide_eq_true h1, decide_eq_true h2]
  · rw [ite_eq_left h1, ite_eq_right h2] at hi; norm_num at hi
  · rw [ite_eq_right h1, ite_eq_left h2] at hi; norm_num at hi
  · rw [decide_eq_false h1, decide_eq_false h2]

private lemma image_vecOfFin4_eq_halfSpaceSigns (v : EuclideanSpace ℝ (Fin 2)) :
    (Finset.univ.filter fun j : Fin 4 ↦ hsMask v j = true).image vecOfFin4 =
      halfSpaceSigns 2 v := by
  ext d
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_halfSpaceSigns_iff, mem_signVectors_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨fun i ↦ ?_, by simpa [hsMask] using hj⟩
    fin_cases j <;> fin_cases i <;> simp [vecOfFin4]
  · rintro ⟨hd, hdot⟩
    have mk_mem : ∀ j : Fin 4, vecOfFin4 j = d →
        ∃ a : Fin 4, hsMask v a = true ∧ vecOfFin4 a = d := fun j hj ↦
      ⟨j, by simp only [hsMask, hj, decide_eq_true hdot], hj⟩
    rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1
    · exact mk_mem 0 (funext fun i ↦ by fin_cases i <;> simp [vecOfFin4, h0, h1])
    · exact mk_mem 1 (funext fun i ↦ by fin_cases i <;> simp [vecOfFin4, h0, h1])
    · exact mk_mem 2 (funext fun i ↦ by fin_cases i <;> simp [vecOfFin4, h0, h1])
    · exact mk_mem 3 (funext fun i ↦ by fin_cases i <;> simp [vecOfFin4, h0, h1])

private lemma card_filter_hsMask_eq_length (v : EuclideanSpace ℝ (Fin 2)) :
    (halfSpaceSigns 2 v).card = (([0, 1, 2, 3] : List (Fin 4)).filter (hsMask v)).length := by
  rw [← image_vecOfFin4_eq_halfSpaceSigns, Finset.card_image_of_injective _ vecOfFin4_injective]
  have hall : ∀ m : Fin 4 → Bool,
      (Finset.univ.filter fun j : Fin 4 ↦ m j = true).card =
        (([0, 1, 2, 3] : List (Fin 4)).filter m).length := by decide
  exact hall (hsMask v)

/-- Half-space support and exact uniform conditional distribution for `witnessXiHat k`. -/
theorem witness_xiHat_supp_and_cond (k : ℕ) :
    (∀ᵐ ω ∂witnessP, (witnessXiHat k ω).ofLp ∈ halfSpaceSigns 2 (witnessGProcess k ω)) ∧
      (∀ d ∈ signVectors 2,
        witnessP[fun ω' ↦ if (witnessXiHat k ω').ofLp = d then (1 : ℝ) else 0 |
          witnessFiltration k ⊔
            MeasurableSpace.comap (witnessGProcess k) inferInstance] =ᵐ[witnessP]
        fun ω ↦ if d ∈ halfSpaceSigns 2 (witnessGProcess k ω) then
          ((halfSpaceSigns 2 (witnessGProcess k ω)).card : ℝ)⁻¹ else 0) := by
  refine ⟨ae_of_all _ fun ω ↦ ?_, fun d _ ↦ ?_⟩
  · have hp := (mask_pick_props (hsMask (witnessGProcess k ω))
      (hsMask_pairs (witnessGProcess k ω)).1 (hsMask_pairs (witnessGProcess k ω)).2).2.1 (ω (k, 4))
    rw [← image_vecOfFin4_eq_halfSpaceSigns, Finset.mem_image]
    exact ⟨pickIdxOfMask (hsMask (witnessGProcess k ω)) (ω (k, 4)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · let S_g : Set (ℕ × Fin 5) :=
      {p : ℕ × Fin 5 | p.1 < k} ∪ {(k, 0), (k, 1), (k, 2), (k, 3)}
    have hdisj : Disjoint {(k, 4)} S_g := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rw [Set.mem_singleton_iff] at hp₁; subst hp₁
      rcases hp₂ with h | (h | h | h | h) <;> first | exact Nat.lt_irrefl k h | simp at h
    have hwf_k : witnessFiltration k =
        TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Fin 5 | p.1 < k} := rfl
    have hmg_le_Sg : witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance ≤
        TauCeti.Probability.blockSigma witnessCoord S_g := by
      refine sup_le ?_ (witness_g_blockSigma k).measurable.comap_le
      rw [hwf_k]; exact TauCeti.Probability.blockSigma_mono Set.subset_union_left
    have hSg_le : TauCeti.Probability.blockSigma witnessCoord S_g ≤
        (inferInstance : MeasurableSpace WitnessOmega) :=
      TauCeti.Probability.blockSigma_le S_g fun p _ ↦ measurable_pi_apply p
    have hind_u : Indep (TauCeti.Probability.blockSigma witnessCoord {(k, 4)})
        (witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance) witnessP :=
      ProbabilityTheory.indep_of_indep_of_le
        (TauCeti.Probability.indep_blockSigma_of_disjoint witnessCoord_iIndepFun
          (fun _ ↦ measurable_pi_apply _) hdisj) le_rfl hmg_le_Sg
    have hB_meas : ∀ u : Fin 12,
        StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord {(k, 4)}]
          (fun ω' : WitnessOmega ↦ if ω' (k, 4) = u then (1 : ℝ) else 0) := fun u ↦ by
      have hu := TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord)
        (S := {(k, 4)}) (Set.mem_singleton _)
      exact (Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const
        measurable_const).stronglyMeasurable
    have hB_int : ∀ u : Fin 12,
        Integrable (fun ω' : WitnessOmega ↦ if ω' (k, 4) = u then (1 : ℝ) else 0) witnessP :=
      fun u ↦ Integrable.of_bound
        ((hB_meas u).mono (TauCeti.Probability.blockSigma_le _
          fun p _ ↦ measurable_pi_apply p)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
    have hB_int_val : ∀ u : Fin 12,
        ∫ ω' : WitnessOmega, (if ω' (k, 4) = u then (1 : ℝ) else 0) ∂witnessP = (1 / 12 : ℝ) :=
      fun u ↦ by
        have heval : witnessP.map (fun ω' : WitnessOmega ↦ ω' (k, 4)) = witnessCoordProb := by
          rw [witnessP]; exact Measure.infinitePi_map_eval (fun _ : ℕ × Fin 5 ↦ witnessCoordProb)
            (k, 4)
        have hm_ind : Measurable (fun x : Fin 12 ↦ if x = u then (1 : ℝ) else 0) :=
          Measurable.of_discrete
        have hid : ∫ ω' : WitnessOmega, (if ω' (k, 4) = u then (1 : ℝ) else 0) ∂witnessP =
            ∫ x : Fin 12, (if x = u then (1 : ℝ) else 0)
              ∂(witnessP.map fun ω' : WitnessOmega ↦ ω' (k, 4)) :=
          (integral_map (φ := fun ω' : WitnessOmega ↦ ω' (k, 4))
            (f := fun x : Fin 12 ↦ if x = u then (1 : ℝ) else 0)
            (measurable_pi_apply (k, 4)).aemeasurable
            hm_ind.stronglyMeasurable.aestronglyMeasurable).symm
        rw [hid, heval, witnessCoordProb, TauCeti.Probability.integral_uniformOn_univ]
        simp [Fintype.card_fin]
    have hdecomp : (fun ω' : WitnessOmega ↦
          if (witnessXiHat k ω').ofLp = d then (1 : ℝ) else 0) =
        fun ω' ↦ ∑ u : Fin 12,
          (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 4) = u then (1 : ℝ) else 0) := funext fun ω' ↦ by
      simp only [witnessXiHat, mul_ite, mul_one, mul_zero]
      symm
      refine (Finset.sum_eq_single (ω' (k, 4)) (fun _ _ hne ↦ by simp [hne.symm])
        (by simp)).trans ?_
      rw [ite_eq_left rfl]
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hA_meas : ∀ u : Fin 12,
        StronglyMeasurable[witnessFiltration k ⊔
          MeasurableSpace.comap (witnessGProcess k) inferInstance]
          (fun ω' ↦ if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) :=
      fun u ↦ by
        have hg_m : Measurable[witnessFiltration k ⊔
            MeasurableSpace.comap (witnessGProcess k) inferInstance] (witnessGProcess k) :=
          Measurable.mono (measurable_iff_comap_le.mpr le_rfl) le_sup_right le_rfl
        have hcomp : Measurable[witnessFiltration k ⊔
            MeasurableSpace.comap (witnessGProcess k) inferInstance]
            (fun ω' ↦ (pickHalfSpace (witnessGProcess k ω') u).ofLp) :=
          ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pickHalfSpace u)).comp hg_m
        exact (Measurable.ite (measurableSet_eq_fun hcomp measurable_const) measurable_const
          measurable_const).stronglyMeasurable
    have hterm_int : ∀ u : Fin 12, Integrable (fun ω' : WitnessOmega ↦
        (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
          (if ω' (k, 4) = u then (1 : ℝ) else 0)) witnessP := fun u ↦
      Integrable.of_bound
        (((hA_meas u).mono (hmg_le_Sg.trans hSg_le)).mul
          ((hB_meas u).mono (TauCeti.Probability.blockSigma_le _
            fun p _ ↦ measurable_pi_apply p))).aestronglyMeasurable 1
        (ae_of_all _ fun ω' ↦ by split_ifs <;> norm_num)
    have hce_sum : witnessP[fun ω' : WitnessOmega ↦ ∑ u : Fin 12,
          (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 4) = u then (1 : ℝ) else 0) |
          witnessFiltration k ⊔
            MeasurableSpace.comap (witnessGProcess k) inferInstance] =ᵐ[witnessP]
        fun ω ↦ ∑ u : Fin 12, witnessP[fun ω' : WitnessOmega ↦
          (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 4) = u then (1 : ℝ) else 0) |
          witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω := by
      have haux : ∀ S : Finset (Fin 12),
          Integrable (fun ω' : WitnessOmega ↦ ∑ u ∈ S,
            (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
              (if ω' (k, 4) = u then (1 : ℝ) else 0)) witnessP ∧
          witnessP[fun ω' : WitnessOmega ↦ ∑ u ∈ S,
            (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
              (if ω' (k, 4) = u then (1 : ℝ) else 0) |
            witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance]
              =ᵐ[witnessP]
          fun ω ↦ ∑ u ∈ S, witnessP[fun ω' : WitnessOmega ↦
            (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
              (if ω' (k, 4) = u then (1 : ℝ) else 0) |
            witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact ⟨integrable_zero _ _ witnessP, EventuallyEq.of_eq condExp_zero⟩
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          refine ⟨(hterm_int a).add ih.1, ?_⟩
          have hadd := condExp_add (hterm_int a) ih.1
            (witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance)
          filter_upwards [hadd, ih.2] with ω h1 h2
          change witnessP[(fun ω' ↦ (if (pickHalfSpace (witnessGProcess k ω') a).ofLp = d then
              (1 : ℝ) else 0) * (if ω' (k, 4) = a then (1 : ℝ) else 0)) +
            (fun ω' ↦ ∑ u ∈ s, (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then
              (1 : ℝ) else 0) * (if ω' (k, 4) = u then (1 : ℝ) else 0)) |
            witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω = _
          rw [h1]
          change witnessP[fun ω' ↦ (if (pickHalfSpace (witnessGProcess k ω') a).ofLp = d then
              (1 : ℝ) else 0) * (if ω' (k, 4) = a then (1 : ℝ) else 0) |
            witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω +
            witnessP[fun ω' ↦ ∑ u ∈ s, (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then
              (1 : ℝ) else 0) * (if ω' (k, 4) = u then (1 : ℝ) else 0) |
            witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω = _
          rw [h2]
      exact (haux Finset.univ).2
    have hterm_ce : ∀ u : Fin 12,
        witnessP[fun ω' : WitnessOmega ↦
          (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 4) = u then (1 : ℝ) else 0) |
          witnessFiltration k ⊔
            MeasurableSpace.comap (witnessGProcess k) inferInstance] =ᵐ[witnessP]
        fun ω ↦ (if (pickHalfSpace (witnessGProcess k ω) u).ofLp = d then (1 : ℝ) else 0) *
          (1 / 12 : ℝ) := fun u ↦ by
      have hp := condExp_mul_of_stronglyMeasurable_left (hA_meas u) (hterm_int u) (hB_int u)
      have hi := condExp_indep_eq
        (TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_pi_apply p)
        (hmg_le_Sg.trans hSg_le) (hB_meas u) hind_u
      filter_upwards [hp, hi] with ω h1 h2
      change witnessP[(fun ω' ↦ if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then
          (1 : ℝ) else 0) * (fun ω' ↦ if ω' (k, 4) = u then (1 : ℝ) else 0) |
          witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω = _
      rw [h1]
      change (if (pickHalfSpace (witnessGProcess k ω) u).ofLp = d then (1 : ℝ) else 0) *
        witnessP[fun ω' ↦ if ω' (k, 4) = u then (1 : ℝ) else 0 |
          witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω = _
      rw [h2, hB_int_val u]
    have hall : ∀ᵐ ω ∂witnessP, ∀ u : Fin 12,
        witnessP[fun ω' : WitnessOmega ↦
          (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 4) = u then (1 : ℝ) else 0) |
          witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω =
        (if (pickHalfSpace (witnessGProcess k ω) u).ofLp = d then (1 : ℝ) else 0) *
          (1 / 12 : ℝ) :=
      ae_all_iff.mpr hterm_ce
    filter_upwards [hce_sum, hall] with ω hsum hterm
    rw [hdecomp, hsum]
    have hrew : (∑ u : Fin 12, witnessP[fun ω' ↦
          (if (pickHalfSpace (witnessGProcess k ω') u).ofLp = d then (1 : ℝ) else 0) *
            (if ω' (k, 4) = u then (1 : ℝ) else 0) |
          witnessFiltration k ⊔ MeasurableSpace.comap (witnessGProcess k) inferInstance] ω) =
        ((Finset.univ.filter fun u : Fin 12 ↦
          (pickHalfSpace (witnessGProcess k ω) u).ofLp = d).card : ℝ) / 12 := by
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_mul, Finset.sum_boole]
      ring
    rw [hrew]
    set v := witnessGProcess k ω
    have hprops := mask_pick_props (hsMask v) (hsMask_pairs v).1 (hsMask_pairs v).2
    by_cases hd_mem : d ∈ halfSpaceSigns 2 v
    · rw [ite_eq_left hd_mem, card_filter_hsMask_eq_length]
      have hd_img := hd_mem
      rw [← image_vecOfFin4_eq_halfSpaceSigns, Finset.mem_image] at hd_img
      obtain ⟨j, hj_mem, rfl⟩ := hd_img
      rw [Finset.mem_filter] at hj_mem
      have hfilt : (Finset.univ.filter fun u : Fin 12 ↦
            (pickHalfSpace v u).ofLp = vecOfFin4 j) =
          Finset.univ.filter fun u : Fin 12 ↦ pickIdxOfMask (hsMask v) u = j := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [pickHalfSpace, WithLp.ofLp_toLp]
        exact ⟨fun h ↦ vecOfFin4_injective h, fun h ↦ by rw [h]⟩
      rw [hfilt]
      have hcnt := hprops.2.2 j
      rw [ite_eq_left hj_mem.2] at hcnt
      have hcnt_R : ((Finset.univ.filter fun u : Fin 12 ↦
            pickIdxOfMask (hsMask v) u = j).card : ℝ) *
          ((([0, 1, 2, 3] : List (Fin 4)).filter (hsMask v)).length : ℝ) = 12 := by
        exact_mod_cast hcnt
      have hL_pos : (0 : ℝ) < ((([0, 1, 2, 3] : List (Fin 4)).filter (hsMask v)).length : ℝ) := by
        exact_mod_cast hprops.1
      field_simp [hL_pos.ne']
      linarith
    · rw [ite_eq_right hd_mem]
      have hfilt : (Finset.univ.filter fun u : Fin 12 ↦ (pickHalfSpace v u).ofLp = d) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro heq
        apply hd_mem
        rw [← heq, ← image_vecOfFin4_eq_halfSpaceSigns, Finset.mem_image]
        exact ⟨pickIdxOfMask (hsMask v) u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hprops.2.1 u⟩, rfl⟩
      simp [hfilt]

end Papers.arxiv_2203_03075
