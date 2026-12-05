/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CubicTaylor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.FPF

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Gradient

/-!
# FPF Observation Law, General Second-Order Functionals, and Banach Conjugate

This module sets up the discretized observation model, second-order FPF asymptotic functionals,
and exact partial Fenchel conjugate estimates for Proposition 2 (,
, `main.tex` lines 559–600) of Taghvaei and Hosseini (`arXiv:2203.11869v2`):

1. **Discretized observation joint law & second-order functionals**:
   `fpfObsJointMeasure`, `fpfJ2ExcessGeneral`, `fpfJ2ExcessGeneral_eq_fpfJ2Excess`, and
   `fpfJ2Tilde`.
2. **Exact partial Fenchel conjugate via Banach contraction**:
   Banach fixed-point construction `exists_shift_realPartialFenchelConjugate` for the maximizer
   `zStar = x + δ(x, y)` of `z ↦ ⟪z, x⟫ - fpfPotential ϕ ψ dt z y` when `|y|, |dt|` are small,
   and global quadratic growth bounds `realPartialFenchelConjugate_fpfPotential_bounds` valid for
   all `(x, y, dt)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Observation Joint Measure and Second-Order FPF Functionals -/

section Definitions

/-- Joint law `P_{XY}` of `(X, Y)` for the discretized FPF observation model
`Y = h(X) Δt + σ_w W_{Δt}` with `X ~ P_X` and `W_{Δt} ~ 𝒩(0, Δt)` independent (`eq:obs-FPF`,
`main.tex` line 560). -/
def fpfObsJointMeasure {E : Type*} [MeasurableSpace E] (P_X : Measure E) (h : E → ℝ)
    (σw dt : ℝ) (hdt : 0 < dt) : Measure (E × ℝ) :=
  (P_X.prod (gaussianReal 0 ⟨dt, hdt.le⟩)).map
    (fun p : E × ℝ ↦ (p.1, h p.1 * dt + σw * p.2))

/-- Definitional unfolding of `fpfObsJointMeasure`. -/
theorem fpfObsJointMeasure_def {E : Type*} [MeasurableSpace E] (P_X : Measure E) (h : E → ℝ)
    (σw dt : ℝ) (hdt : 0 < dt) :
    fpfObsJointMeasure P_X h σw dt hdt =
      (P_X.prod (gaussianReal 0 ⟨dt, hdt.le⟩)).map
        (fun p : E × ℝ ↦ (p.1, h p.1 * dt + σw * p.2)) := by
  rw [fpfObsJointMeasure]

/-- General-density second-order excess functional
`(1 / 2) 𝔼[‖∇ψ(X) - v_gen(X)‖^2]` using `fpfGeneralDriftTarget p h ϕ σw` (`eq:J-FPF`). -/
def fpfJ2ExcessGeneral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (p h ϕ ψ : E → ℝ) (σw : ℝ) : ℝ :=
  ∫ x, (1 / 2 : ℝ) * ‖gradient ψ x - fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 ∂μ

/-- Definitional unfolding of `fpfJ2ExcessGeneral`. -/
theorem fpfJ2ExcessGeneral_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (p h ϕ ψ : E → ℝ) (σw : ℝ) :
    fpfJ2ExcessGeneral μ p h ϕ ψ σw =
      ∫ x, (1 / 2 : ℝ) * ‖gradient ψ x - fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 ∂μ := by
  rw [fpfJ2ExcessGeneral]

/-- When `ϕ` solves the weighted Poisson equation `SolvesWeightedPoisson μ p h ϕ σw` (`σw ≠ 0`)
and `p` is nonvanishing, `fpfJ2ExcessGeneral` coincides with `fpfJ2Excess`. -/
theorem fpfJ2ExcessGeneral_eq_fpfJ2Excess {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure E} {p h ϕ ψ : E → ℝ} {σw : ℝ}
    (hwp : SolvesWeightedPoisson μ p h ϕ σw) (hp : ∀ x, p x ≠ 0) (hσw : σw ≠ 0) :
    fpfJ2ExcessGeneral μ p h ϕ ψ σw = fpfJ2Excess μ h ϕ ψ σw := by
  rw [fpfJ2ExcessGeneral_def, fpfJ2Excess_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fpfGeneralDriftTarget_eq_fpfDriftTarget hwp (hp x) hσw]

/-- The `ψ`-independent residual functional `J̃_2(ϕ)` in the `Δt^2` term of Proposition 2
(`eq:J-FPF`, `main.tex` line 595). -/
def fpfJ2Tilde {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (p h ϕ : E → ℝ) (σw : ℝ) : ℝ :=
  ∫ x, (-(1 / 2 : ℝ) * ‖fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 +
    (1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 -
    (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) +
    (3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
    (1 / 2 : ℝ) * σw ^ 4 *
      fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) ∂μ

/-- Definitional unfolding of `fpfJ2Tilde`. -/
theorem fpfJ2Tilde_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (p h ϕ : E → ℝ) (σw : ℝ) :
    fpfJ2Tilde μ p h ϕ σw =
      ∫ x, (-(1 / 2 : ℝ) * ‖fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 +
        (1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 -
        (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) +
        (3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
        (1 / 2 : ℝ) * σw ^ 4 *
          fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) ∂μ := by
  rw [fpfJ2Tilde]

end Definitions

/-! ### 2. Exact Partial Fenchel Conjugate via Banach Contraction -/

section ContractionConjugate

/-- Non-quadratic perturbation `η(z) = ϕ(z) y + ψ(z) dt` in `fpfPotential ϕ ψ dt z y`
(`eq:f-FPF`). -/
def fpfPerturb {E : Type*} (ϕ ψ : E → ℝ) (y dt : ℝ) (z : E) : ℝ :=
  ϕ z * y + ψ z * dt

/-- Definitional unfolding of `fpfPerturb`. -/
theorem fpfPerturb_def {E : Type*} (ϕ ψ : E → ℝ) (y dt : ℝ) :
    fpfPerturb ϕ ψ y dt = fun z ↦ ϕ z * y + ψ z * dt := by ext z; rw [fpfPerturb]

/-- Pointwise evaluation of `fpfPerturb`. -/
@[simp, grind =]
theorem fpfPerturb_apply {E : Type*} (ϕ ψ : E → ℝ) (y dt : ℝ) (z : E) :
    fpfPerturb ϕ ψ y dt z = ϕ z * y + ψ z * dt := by rw [fpfPerturb]

/-- Scalar-combination form of `fpfPerturb`. -/
theorem fpfPerturb_eq_smul_add_smul {E : Type*} (ϕ ψ : E → ℝ) (y dt : ℝ) :
    fpfPerturb ϕ ψ y dt = fun z ↦ y • ϕ z + dt • ψ z := by
  ext z
  simp [fpfPerturb_apply, mul_comm]

/-- Bounded `C^k` regularity of the perturbation `fpfPerturb ϕ ψ y dt`. -/
theorem isContDiffBoundedVal_fpfPerturb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal k ϕ) (hψ : ContDiff.IsContDiffBoundedVal k ψ)
    (y dt : ℝ) :
    ContDiff.IsContDiffBoundedVal k (fpfPerturb ϕ ψ y dt) := by
  rw [fpfPerturb_eq_smul_add_smul]
  exact (hϕ.smul y).add (hψ.smul dt)

/-- Linear growth of `contDiffBoundedNorm k (fpfPerturb ϕ ψ y dt)` in `|y|` and `|dt|`. -/
theorem contDiffBoundedNorm_fpfPerturb_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal k ϕ) (hψ : ContDiff.IsContDiffBoundedVal k ψ)
    (y dt : ℝ) :
    ContDiff.contDiffBoundedNorm k (fpfPerturb ϕ ψ y dt) ≤
      |y| * ContDiff.contDiffBoundedNorm k ϕ + |dt| * ContDiff.contDiffBoundedNorm k ψ := by
  rw [fpfPerturb_eq_smul_add_smul]
  calc ContDiff.contDiffBoundedNorm k (fun z ↦ y • ϕ z + dt • ψ z)
      ≤ ContDiff.contDiffBoundedNorm k (fun z ↦ y • ϕ z) +
          ContDiff.contDiffBoundedNorm k (fun z ↦ dt • ψ z) :=
        ContDiff.contDiffBoundedNorm_add_le (hϕ.smul y) (hψ.smul dt)
    _ = |y| * ContDiff.contDiffBoundedNorm k ϕ + |dt| * ContDiff.contDiffBoundedNorm k ψ := by
        rw [ContDiff.contDiffBoundedNorm_smul, ContDiff.contDiffBoundedNorm_smul]

/-- Uniform bound on the second Fréchet derivative of `fpfPerturb ϕ ψ y dt`. -/
theorem norm_fderiv_two_fpfPerturb_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (y dt : ℝ) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) z‖ ≤
      |y| * ContDiff.contDiffBoundedNorm 5 ϕ + |dt| * ContDiff.contDiffBoundedNorm 5 ψ := by
  have hη := isContDiffBoundedVal_fpfPerturb hϕ hψ y dt
  calc ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) z‖
      ≤ ContDiff.contDiffBoundedSeminorm 5 (fpfPerturb ϕ ψ y dt) :=
        ContDiff.norm_fderiv_two_le_contDiffBoundedSeminorm hη.isContDiffBounded (by norm_num) z
    _ ≤ ContDiff.contDiffBoundedNorm 5 (fpfPerturb ϕ ψ y dt) :=
        ContDiff.contDiffBoundedSeminorm_le_contDiffBoundedNorm 5 _
    _ ≤ |y| * ContDiff.contDiffBoundedNorm 5 ϕ + |dt| * ContDiff.contDiffBoundedNorm 5 ψ :=
        contDiffBoundedNorm_fpfPerturb_le hϕ hψ y dt

private lemma lipschitzWith_gradient_fpfPerturb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    {y dt : ℝ}
    (hsmall : |y| * ContDiff.contDiffBoundedNorm 5 ϕ +
      |dt| * ContDiff.contDiffBoundedNorm 5 ψ ≤ 1 / 4) :
    LipschitzWith (1 / 2 : ℝ≥0) (gradient (fpfPerturb ϕ ψ y dt)) := by
  have hη := isContDiffBoundedVal_fpfPerturb hϕ hψ y dt
  have hdiff1 : Differentiable ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) :=
    (hη.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hlip_fd : LipschitzWith (1 / 2 : ℝ≥0) (fderiv ℝ (fpfPerturb ϕ ψ y dt)) :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff1 fun z ↦ by
      rw [← NNReal.coe_le_coe]
      exact (norm_fderiv_two_fpfPerturb_le hϕ hψ y dt z).trans (hsmall.trans (by norm_num))
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have hnorm_eq : ‖gradient (fpfPerturb ϕ ψ y dt) z₁ - gradient (fpfPerturb ϕ ψ y dt) z₂‖ =
      ‖fderiv ℝ (fpfPerturb ϕ ψ y dt) z₁ - fderiv ℝ (fpfPerturb ϕ ψ y dt) z₂‖ := by
    simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [dist_eq_norm, hnorm_eq]
  simpa [dist_eq_norm] using hlip_fd.dist_le_mul z₁ z₂

private lemma contractingWith_fpfPerturb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    {y dt : ℝ}
    (hsmall : |y| * ContDiff.contDiffBoundedNorm 5 ϕ +
      |dt| * ContDiff.contDiffBoundedNorm 5 ψ ≤ 1 / 4) (x : E) :
    ContractingWith (1 / 2 : ℝ≥0) (fun z : E ↦ x - gradient (fpfPerturb ϕ ψ y dt) z) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
  exact (lipschitzWith_gradient_fpfPerturb hϕ hψ hsmall).dist_le_mul z₁ z₂

private lemma realPartialFenchelConjugate_fpfPotential_eq_of_fixedPoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    {y dt : ℝ}
    (hsmall : |y| * ContDiff.contDiffBoundedNorm 5 ϕ +
      |dt| * ContDiff.contDiffBoundedNorm 5 ψ ≤ 1 / 4) (x zStar : E)
    (hfix : x - gradient (fpfPerturb ϕ ψ y dt) zStar = zStar) :
    realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y =
      (((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖zStar - x‖ ^ 2 -
        fpfPerturb ϕ ψ y dt zStar : ℝ) : EReal) := by
  have hη := isContDiffBoundedVal_fpfPerturb hϕ hψ y dt
  have hgrad_z : gradient (fpfPerturb ϕ ψ y dt) zStar = x - zStar := by
    have h1 := congrArg (fun u ↦ u + gradient (fpfPerturb ϕ ψ y dt) zStar - zStar) hfix
    simpa using h1.symm
  have hval_z : ⟪zStar, x⟫ - fpfPotential ϕ ψ dt zStar y =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖zStar - x‖ ^ 2 - fpfPerturb ϕ ψ y dt zStar := by
    have hnorm : ‖zStar - x‖ ^ 2 = ‖zStar‖ ^ 2 - 2 * ⟪zStar, x⟫ + ‖x‖ ^ 2 :=
      norm_sub_sq_real zStar x
    rw [fpfPotential_def, add_assoc, fpfPerturb_apply]
    linarith
  have hle_all : ∀ z : E,
      ((⟪z, x⟫ - fpfPotential ϕ ψ dt z y : ℝ) : EReal) ≤
        (((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖zStar - x‖ ^ 2 -
          fpfPerturb ϕ ψ y dt zStar : ℝ) : EReal) := by
    intro z
    rw [EReal.coe_le_coe_iff, ← hval_z]
    set w : E := z - zStar
    have hz_eq : z = zStar + w := by simp [w]
    have hosc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) (zStar + t • w) -
          fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar‖ ≤ 1 / 2 := by
      intro t _
      calc ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) (zStar + t • w) -
              fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) (zStar + t • w)‖ +
              ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar‖ :=
            norm_sub_le (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) (zStar + t • w))
              (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar)
        _ ≤ 1 / 4 + 1 / 4 := add_le_add
              ((norm_fderiv_two_fpfPerturb_le hϕ hψ y dt _).trans hsmall)
              ((norm_fderiv_two_fpfPerturb_le hϕ hψ y dt _).trans hsmall)
        _ = 1 / 2 := by norm_num
    have hrem2 : |ContDiff.taylorRemainder2 (fpfPerturb ϕ ψ y dt) zStar w| ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using
        ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le
          (hη.contDiff.of_le (by norm_num)) hosc
    have hhess : |fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar w w| ≤
        (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
      calc |fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar w w|
          ≤ ‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar w‖ * ‖w‖ :=
            (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar w).le_opNorm w
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar‖ * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              ((fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar).le_opNorm w) (norm_nonneg w)
        _ ≤ ((1 / 4 : ℝ) * ‖w‖) * ‖w‖ := by
            have hd := (norm_fderiv_two_fpfPerturb_le hϕ hψ y dt zStar).trans hsmall
            gcongr
        _ = (1 / 4 : ℝ) * ‖w‖ ^ 2 := by ring
    have htay_eq : fpfPerturb ϕ ψ y dt z =
        fpfPerturb ϕ ψ y dt zStar + ⟪x - zStar, w⟫ +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) zStar w w +
          ContDiff.taylorRemainder2 (fpfPerturb ϕ ψ y dt) zStar w := by
      rw [hz_eq, ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real
        (fpfPerturb ϕ ψ y dt) zStar w]
      have hfd : fderiv ℝ (fpfPerturb ϕ ψ y dt) zStar w = ⟪x - zStar, w⟫ := by
        rw [← hgrad_z, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      rw [hfd]
    have hquad : (1 / 2 : ℝ) * ‖z‖ ^ 2 =
        (1 / 2 : ℝ) * ‖zStar‖ ^ 2 + ⟪zStar, w⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      rw [hz_eq, norm_add_sq_real]
      ring
    have hinner_z : ⟪z, x⟫ = ⟪zStar, x⟫ + ⟪w, x⟫ := by
      rw [hz_eq, inner_add_left]
    have hlow1 := (abs_le.mp hrem2).1
    have hlow2 := (abs_le.mp hhess).1
    have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    rw [fpfPotential_def, fpfPotential_def, add_assoc, add_assoc]
    change ⟪z, x⟫ - ((1 / 2 : ℝ) * ‖z‖ ^ 2 + fpfPerturb ϕ ψ y dt z) ≤
      ⟪zStar, x⟫ - ((1 / 2 : ℝ) * ‖zStar‖ ^ 2 + fpfPerturb ϕ ψ y dt zStar)
    rw [hinner_z, hquad, htay_eq, inner_sub_left (x := x), real_inner_comm w x]
    linarith
  rw [realPartialFenchelConjugate_def]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_) ?_
  · simpa only [innerₗ_apply_apply, EReal.coe_sub] using hle_all z
  · rw [← hval_z]
    simpa only [innerₗ_apply_apply, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun z ↦ (fpfPotential ϕ ψ dt z y : EReal)) zStar x

/-- Existence of the contraction shift `δ = -∇η(x + δ)` evaluating the exact partial Fenchel
conjugate `(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal` for small `|y|, |dt|`. -/
theorem exists_shift_realPartialFenchelConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    {y dt : ℝ}
    (hsmall : |y| * ContDiff.contDiffBoundedNorm 5 ϕ +
      |dt| * ContDiff.contDiffBoundedNorm 5 ψ ≤ 1 / 4) (x : E) :
    ∃ δ : E,
      δ = -gradient (fpfPerturb ϕ ψ y dt) (x + δ) ∧
      ‖δ‖ ≤ 2 * ‖gradient (fpfPerturb ϕ ψ y dt) x‖ ∧
      (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal =
        (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖δ‖ ^ 2 - fpfPerturb ϕ ψ y dt (x + δ) := by
  have hcontr := contractingWith_fpfPerturb hϕ hψ hsmall x
  set zStar :=
    ContractingWith.fixedPoint (fun z : E ↦ x - gradient (fpfPerturb ϕ ψ y dt) z) hcontr
  have hfix : x - gradient (fpfPerturb ϕ ψ y dt) zStar = zStar :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  have hδ_eq : zStar - x = -gradient (fpfPerturb ϕ ψ y dt) (x + (zStar - x)) := by
    have h1 : x + (zStar - x) = zStar := add_sub_cancel x zStar
    rw [h1]
    have h2 := congrArg (fun u ↦ u - x) hfix
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using h2.symm
  have hδ_norm : ‖zStar - x‖ ≤ 2 * ‖gradient (fpfPerturb ϕ ψ y dt) x‖ := by
    have hlip := (lipschitzWith_gradient_fpfPerturb hϕ hψ hsmall).dist_le_mul (x + (zStar - x)) x
    rw [add_sub_cancel x zStar, dist_eq_norm, dist_eq_norm] at hlip
    have htri : ‖zStar - x‖ ≤
        ‖gradient (fpfPerturb ϕ ψ y dt) zStar - gradient (fpfPerturb ϕ ψ y dt) x‖ +
          ‖gradient (fpfPerturb ϕ ψ y dt) x‖ := by
      calc ‖zStar - x‖
          = ‖gradient (fpfPerturb ϕ ψ y dt) zStar‖ := by
            rw [hδ_eq, add_sub_cancel x zStar, norm_neg]
        _ ≤ _ := norm_le_norm_sub_add _ _
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf] at hlip
    linarith
  refine ⟨zStar - x, hδ_eq, hδ_norm, ?_⟩
  rw [realPartialFenchelConjugate_fpfPotential_eq_of_fixedPoint hϕ hψ hsmall x zStar hfix,
    EReal.toReal_coe, add_sub_cancel]

/-- Global finite-valuedness and quadratic growth bound on
`realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y` valid for all `(x, y, dt)`. -/
theorem realPartialFenchelConjugate_fpfPotential_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (x : E) (y dt : ℝ) :
    realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y ≠ ⊤ ∧
      realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y ≠ ⊥ ∧
      |(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal| ≤
        ‖x‖ ^ 2 + (ContDiff.contDiffBoundedNorm 5 ϕ + ContDiff.contDiffBoundedNorm 5 ψ) *
          (|y| + |dt|) := by
  set M := ContDiff.contDiffBoundedNorm 5 ϕ + ContDiff.contDiffBoundedNorm 5 ψ
  have hpert_bd : ∀ z : E, |fpfPerturb ϕ ψ y dt z| ≤ M * (|y| + |dt|) := by
    intro z
    have hϕz : |ϕ z| ≤ ContDiff.contDiffBoundedNorm 5 ϕ := by
      simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hϕ z
    have hψz : |ψ z| ≤ ContDiff.contDiffBoundedNorm 5 ψ := by
      simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hψ z
    have hϕn := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have hψn := ContDiff.contDiffBoundedNorm_nonneg 5 ψ
    calc |fpfPerturb ϕ ψ y dt z|
        ≤ |ϕ z| * |y| + |ψ z| * |dt| := by
          rw [fpfPerturb_apply, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ContDiff.contDiffBoundedNorm 5 ϕ * |y| + ContDiff.contDiffBoundedNorm 5 ψ * |dt| := by
          gcongr
      _ ≤ M * (|y| + |dt|) := by
          dsimp [M]; nlinarith [abs_nonneg y, abs_nonneg dt]
  have hupper : realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y ≤
      ((‖x‖ ^ 2 + M * (|y| + |dt|) : ℝ) : EReal) := by
    rw [realPartialFenchelConjugate_def]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_
    simp only [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪z, x⟫ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 + ‖x‖ ^ 2 := by
      have h1 : ⟪z, x⟫ ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
      have h2 : 0 ≤ (‖z‖ / 2 - ‖x‖) ^ 2 := sq_nonneg _
      linarith
    have hp := (abs_le.mp (hpert_bd z)).1
    have hz_nn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    rw [fpfPotential_def, add_assoc]
    change ⟪z, x⟫ - ((1 / 2 : ℝ) * ‖z‖ ^ 2 + fpfPerturb ϕ ψ y dt z) ≤ ‖x‖ ^ 2 + M * (|y| + |dt|)
    linarith
  have hlower : (((-M * (|y| + |dt|) : ℝ) : EReal)) ≤
      realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y := by
    rw [realPartialFenchelConjugate_def]
    have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun z ↦ (fpfPotential ϕ ψ dt z y : EReal)) 0 x
    simp only [innerₗ_apply_apply, inner_zero_left, ← EReal.coe_sub] at h0
    refine le_trans ?_ h0
    rw [EReal.coe_le_coe_iff, fpfPotential_def, norm_zero, add_assoc]
    change -M * (|y| + |dt|) ≤ 0 - ((1 / 2 : ℝ) * 0 ^ 2 + fpfPerturb ϕ ψ y dt 0)
    have hp := (abs_le.mp (hpert_bd 0)).2
    linarith
  have hne_top : realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y ≠ ⊤ := fun htop ↦
    not_le_of_gt (EReal.coe_lt_top _) (htop ▸ hupper)
  have hne_bot : realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y ≠ ⊥ := fun hbot ↦
    not_le_of_gt (EReal.bot_lt_coe _) (hbot ▸ hlower)
  refine ⟨hne_top, hne_bot, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := EReal.toReal_le_toReal hlower (EReal.coe_ne_bot _) hne_top
    rw [EReal.toReal_coe] at h1
    have hx_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    linarith
  · have h2 := EReal.toReal_le_toReal hupper hne_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at h2
    exact h2

end ContractionConjugate

end Papers.arxiv_2203_11869
