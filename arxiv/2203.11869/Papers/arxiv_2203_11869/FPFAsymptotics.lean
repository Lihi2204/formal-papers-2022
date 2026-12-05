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
public import Papers.arxiv_2203_11869.FPFConjugate
public import Papers.arxiv_2203_11869.FPFMoments
public import Papers.arxiv_2203_11869.FPFIntegrals

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Asymptotic Expansion of the FPF Dual Objective (Proposition 2)

This module completes the proof of Proposition 2 (, ,
`main.tex` lines 585–600, 606) of Taghvaei and Hosseini (`arXiv:2203.11869v2`) under standard Lean
axioms, building on `FPFMoments` and `FPFIntegrals`:

1. **Gaussian weight-4 inner integration**: `gaussian_weight4_inner_integral` integrates
   `fpfConjugateWeight4` against the Gaussian increment law `𝒩(0, Δt)` and bounds the
   `Δt³` remainder polynomial.
2. **Global integration by parts & decomposition of `J₂`**: `integrable_weight4Order2_and_eq`
   establishes `∫ weight4Order2 ∂P_X = fpfJ2ExcessGeneral + fpfJ2Tilde`.
3. **Proposition 2 (`eq:J-FPF`)**: `mkDualObj_fpfPotential_asymptotic` (general smooth positive
   density `p`), `mkDualObj_fpfPotential_asymptotic_of_solvesWeightedPoisson` (reduction to
   `fpfJ2Excess` under `SolvesWeightedPoisson P_X p h ϕ σw`), and
   `mkDualObj_fpfPotential_asymptotic_of_solvesWeightedPoisson_witness` (non-degenerate 1D Gaussian
   joint-hypothesis witness).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Gaussian Weight-4 Moments, Integration by Parts, and Proposition 2 -/

section Proposition2

private lemma pow_le_one_add_pow_six {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ≤ 6) :
    u ^ k ≤ 1 + u ^ 6 := by
  rcases le_total u 1 with h1 | h1
  · exact (pow_le_one₀ hu h1).trans (le_add_of_nonneg_right (pow_nonneg hu 6))
  · exact (pow_le_pow_right₀ h1 hk).trans (le_add_of_nonneg_left zero_le_one)

private def weight4Order1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h ϕ ψ : E → ℝ) (σw : ℝ) (x : E) : ℝ :=
  -ϕ x * h x - ψ x + (1 / 2 : ℝ) * σw ^ 2 * ‖gradient ϕ x‖ ^ 2

private def weight4Order2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h ϕ ψ : E → ℝ) (σw : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 + h x * ⟪gradient ϕ x, gradient ψ x⟫ +
    (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 -
    (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) -
    σw ^ 2 * (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) +
    (3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
    (1 / 2 : ℝ) * σw ^ 4 * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
      (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)

private def weight4Rem3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h ϕ ψ : E → ℝ) (σw dt : ℝ) (x : E) : ℝ :=
  -(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) * h x ^ 3 -
    (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * h x ^ 2 +
    ((1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
      (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
        (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) *
      (6 * h x ^ 2 * σw ^ 2 + h x ^ 4 * dt)

private lemma pointwise_M_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ) (x : E) :
    let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
    1 ≤ M ∧ |ϕ x| ≤ M ∧ |ψ x| ≤ M ∧ ‖gradient ϕ x‖ ≤ M ∧ ‖gradient ψ x‖ ≤ M ∧
      ‖fderiv ℝ (gradient ϕ) x‖ ≤ M ∧ ‖fderiv ℝ (gradient ψ) x‖ ≤ M ∧
      |fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)| ≤ M ^ 3 ∧
      ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ≤ M ^ 2 ∧
      ‖fderiv ℝ (gradient ψ) x (gradient ϕ x)‖ ≤ M ^ 2 ∧
      |fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)| ≤
        M ^ 4 := by
  intro M
  have hM1 : 1 ≤ M := by
    have h0 := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    linarith
  have hϕM : ContDiff.contDiffBoundedNorm 5 ϕ ≤ M := by
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hψM : ContDiff.contDiffBoundedNorm 5 ψ ≤ M := by
    have hm := le_max_right (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hϕx : |ϕ x| ≤ M := (by
    simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hϕ x :
    |ϕ x| ≤ ContDiff.contDiffBoundedNorm 5 ϕ).trans hϕM
  have hψx : |ψ x| ≤ M := (by
    simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hψ x :
    |ψ x| ≤ ContDiff.contDiffBoundedNorm 5 ψ).trans hψM
  have hgϕ : ‖gradient ϕ x‖ ≤ M := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact (norm_fderiv1_le hϕ x).trans hϕM
  have hgψ : ‖gradient ψ x‖ ≤ M := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact (norm_fderiv1_le hψ x).trans hψM
  have hd3ϕ : |fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)| ≤
      M ^ 4 :=
    (norm_fderiv3_apply_le hϕ x _ _ _).trans (by
      calc ContDiff.contDiffBoundedNorm 5 ϕ * ‖gradient ϕ x‖ * ‖gradient ϕ x‖ * ‖gradient ϕ x‖
          ≤ M * M * M * M := by gcongr
        _ = M ^ 4 := by ring)
  let e : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he_op : ‖e‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul]; exact ((InnerProductSpace.toDual ℝ E).symm.norm_map L).le
  have hH1ϕ : ‖fderiv ℝ (gradient ϕ) x‖ ≤ M := (norm_fderiv12_comp_le e he_op hϕ x).1.trans hϕM
  have hH1ψ : ‖fderiv ℝ (gradient ψ) x‖ ≤ M := (norm_fderiv12_comp_le e he_op hψ x).1.trans hψM
  have hB2_le : |fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)| ≤ M ^ 3 :=
    (((fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ϕ) x).le_opNorm _) (norm_nonneg _))).trans
      (by
        have := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
        calc ‖fderiv ℝ (fderiv ℝ ϕ) x‖ * ‖gradient ϕ x‖ * ‖gradient ϕ x‖
            ≤ (ContDiff.contDiffBoundedNorm 5 ϕ) * M * M := by
              have := norm_fderiv2_le hϕ x; gcongr
          _ ≤ M * M * M := by gcongr
          _ = M ^ 3 := by ring)
  have hH1ϕg : ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ≤ M ^ 2 :=
    ((fderiv ℝ (gradient ϕ) x).le_opNorm _).trans
      (by calc ‖fderiv ℝ (gradient ϕ) x‖ * ‖gradient ϕ x‖ ≤ M * M := by gcongr
        _ = M ^ 2 := by ring)
  have hH1ψg : ‖fderiv ℝ (gradient ψ) x (gradient ϕ x)‖ ≤ M ^ 2 :=
    ((fderiv ℝ (gradient ψ) x).le_opNorm _).trans
      (by calc ‖fderiv ℝ (gradient ψ) x‖ * ‖gradient ϕ x‖ ≤ M * M := by gcongr
        _ = M ^ 2 := by ring)
  exact ⟨hM1, hϕx, hψx, hgϕ, hgψ, hH1ϕ, hH1ψ, hB2_le, hH1ϕg, hH1ψg, hd3ϕ⟩

private lemma gaussian_weight4_inner_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (σw : ℝ) {dt : ℝ} (hdt : 0 < dt) (hdt1 : dt ≤ 1) (x : E) :
    let ν := gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)
    (∫ w : ℝ, fpfConjugateWeight4 ϕ ψ x (h x * dt + σw * w) dt ∂ν =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + dt * weight4Order1 h ϕ ψ σw x +
        dt ^ 2 * weight4Order2 h ϕ ψ σw x + dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) ∧
      |weight4Rem3 h ϕ ψ σw dt x| ≤
        9 * (max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1) ^ 4 *
          (1 + σw ^ 2) * (1 + |h x| ^ 6) := by
  intro ν
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨dt, hdt.le⟩
  obtain ⟨hν_int, _, hm1, hm2, hm3, hm4, _, _⟩ := gaussianReal_zero_moments hdt
  have hwi : ∀ k ≤ 4, Integrable (fun w : ℝ ↦ w ^ k) ν := fun k hk ↦ hν_int k (by omega)
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const 1
  have hw1 : Integrable (fun w : ℝ ↦ w) ν := by simpa only [pow_one] using hwi 1 (by norm_num)
  have hw2 : Integrable (fun w : ℝ ↦ w ^ 2) ν := hwi 2 (by norm_num)
  have hw3 : Integrable (fun w : ℝ ↦ w ^ 3) ν := hwi 3 (by norm_num)
  have hw4 : Integrable (fun w : ℝ ↦ w ^ 4) ν := hwi 4 le_rfl
  let a0 := (1 / 2 : ℝ) * ‖x‖ ^ 2 - ψ x * dt + (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 * dt ^ 2
  let a1 := -ϕ x + ⟪gradient ϕ x, gradient ψ x⟫ * dt
  let a2 := (1 / 2 : ℝ) * ‖gradient ϕ x‖ ^ 2 -
    (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * dt
  let a3 := -(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)
  let a4 := (1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
    (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
      (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)
  let f0 : ℝ → ℝ := fun _ ↦
    (a0 + a1 * (h x * dt) + a2 * (h x * dt) ^ 2 + a3 * (h x * dt) ^ 3 + a4 * (h x * dt) ^ 4) * 1
  let f1 : ℝ → ℝ := fun w ↦ (a1 * σw + 2 * a2 * (h x * dt) * σw +
    3 * a3 * (h x * dt) ^ 2 * σw + 4 * a4 * (h x * dt) ^ 3 * σw) * w
  let f2 : ℝ → ℝ := fun w ↦
    (a2 * σw ^ 2 + 3 * a3 * (h x * dt) * σw ^ 2 + 6 * a4 * (h x * dt) ^ 2 * σw ^ 2) * w ^ 2
  let f3 : ℝ → ℝ := fun w ↦ (a3 * σw ^ 3 + 4 * a4 * (h x * dt) * σw ^ 3) * w ^ 3
  let f4 : ℝ → ℝ := fun w ↦ (a4 * σw ^ 4) * w ^ 4
  have hexp : ∀ w : ℝ, fpfConjugateWeight4 ϕ ψ x (h x * dt + σw * w) dt =
      f0 w + f1 w + f2 w + f3 w + f4 w := by
    intro w; simp only [f0, f1, f2, f3, f4, a0, a1, a2, a3, a4]
    rw [fpfConjugateWeight4_def]; ring
  simp_rw [hexp]
  have heq : ∫ w : ℝ, (f0 w + f1 w + f2 w + f3 w + f4 w) ∂ν =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + dt * weight4Order1 h ϕ ψ σw x +
        dt ^ 2 * weight4Order2 h ϕ ψ σw x + dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x := by
    have i0 : Integrable f0 ν := h1.const_mul _
    have i1 : Integrable f1 ν := hw1.const_mul _
    have i2 : Integrable f2 ν := hw2.const_mul _
    have i3 : Integrable f3 ν := hw3.const_mul _
    have i4 : Integrable f4 ν := hw4.const_mul _
    have i01 : Integrable (fun w ↦ f0 w + f1 w) ν :=
      (i0.add i1).congr (.of_forall fun _ ↦ rfl)
    have i012 : Integrable (fun w ↦ f0 w + f1 w + f2 w) ν :=
      (i01.add i2).congr (.of_forall fun _ ↦ rfl)
    have i0123 : Integrable (fun w ↦ f0 w + f1 w + f2 w + f3 w) ν :=
      (i012.add i3).congr (.of_forall fun _ ↦ rfl)
    rw [MeasureTheory.integral_add i0123 i4, MeasureTheory.integral_add i012 i3,
      MeasureTheory.integral_add i01 i2, MeasureTheory.integral_add i0 i1]
    dsimp [f0, f1, f2, f3, f4]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [MeasureTheory.integral_const_mul _ (fun w : ℝ ↦ w)]
    dsimp only [ν]
    simp only [hm1, hm2, hm3, hm4, mul_zero, add_zero]
    dsimp [a0, a1, a2, a3, a4, weight4Order1, weight4Order2, weight4Rem3]
    ring
  refine ⟨heq, ?_⟩
  let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
  obtain ⟨hM1, _, _, hgϕ, hgψ, _, _, hB2_le, hH1ϕg, hH1ψg, hd3ϕ⟩ := pointwise_M_bounds hϕ hψ x
  have hin1 : |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫| ≤ M ^ 3 :=
    (abs_real_inner_le_norm _ _).trans
      (by calc ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ * ‖gradient ψ x‖ ≤ M ^ 2 * M := by gcongr
        _ = M ^ 3 := by ring)
  have hin2 : |⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| ≤ M ^ 3 :=
    (abs_real_inner_le_norm _ _).trans
      (by calc ‖fderiv ℝ (gradient ψ) x (gradient ϕ x)‖ * ‖gradient ϕ x‖ ≤ M ^ 2 * M := by gcongr
        _ = M ^ 3 := by ring)
  have hM34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
  have hp2 : |h x| ^ 2 ≤ 1 + |h x| ^ 6 := pow_le_one_add_pow_six (abs_nonneg _) (by norm_num)
  have hp4 : |h x| ^ 4 ≤ 1 + |h x| ^ 6 := pow_le_one_add_pow_six (abs_nonneg _) (by norm_num)
  have hc1 : |-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) * h x ^ 3| ≤
      M ^ 4 * (1 + |h x| ^ 6) := by
    have hp3 : |h x| ^ 3 ≤ 1 + |h x| ^ 6 := pow_le_one_add_pow_six (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
    calc (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)| * |h x| ^ 3
        ≤ (1 / 2 : ℝ) * M ^ 3 * (1 + |h x| ^ 6) := by gcongr
      _ ≤ 1 * M ^ 4 * (1 + |h x| ^ 6) := by gcongr; norm_num
      _ = M ^ 4 * (1 + |h x| ^ 6) := by ring
  have hc2 : |(⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * h x ^ 2| ≤
      2 * M ^ 4 * (1 + |h x| ^ 6) := by
    rw [abs_mul, abs_pow]
    have ha : |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
        (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| ≤ 2 * M ^ 4 := by
      have htri := abs_add_le ⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫
        ((1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫)
      have hhalf : |(1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| =
          (1 / 2 : ℝ) * |⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [show 0 ≤ M ^ 3 by positivity]
    exact mul_le_mul ha hp2 (by positivity) (by positivity)
  have hc3 : |((1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
      (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
        (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) *
      (6 * h x ^ 2 * σw ^ 2 + h x ^ 4 * dt)| ≤
      6 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by
    rw [abs_mul]
    have ha : |(1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
        (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
          (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)| ≤ M ^ 4 := by
      have htri := abs_add_le ((1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2)
        ((1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
          (gradient ϕ x) (gradient ϕ x) (gradient ϕ x))
      have ha1 : |(1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2| =
          (1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 :=
        abs_of_nonneg (by positivity)
      have ha2 : |(1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
            (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)| =
          (1 / 6 : ℝ) * |fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
            (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hsq : ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 ≤ M ^ 4 := by
        calc _ ≤ (M ^ 2) ^ 2 := by gcongr
          _ = M ^ 4 := by ring
      linarith [show 0 ≤ M ^ 4 by positivity]
    have hb : |6 * h x ^ 2 * σw ^ 2 + h x ^ 4 * dt| ≤ 6 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by
      have htri := abs_add_le (6 * h x ^ 2 * σw ^ 2) (h x ^ 4 * dt)
      have hb1 : |6 * h x ^ 2 * σw ^ 2| = 6 * |h x| ^ 2 * σw ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_pow,
          abs_of_nonneg (sq_nonneg σw)]
      have hb2 : |h x ^ 4 * dt| = |h x| ^ 4 * dt := by
        rw [abs_mul, abs_pow, abs_of_nonneg hdt.le]
      rw [hb1, hb2] at htri
      calc |6 * h x ^ 2 * σw ^ 2 + h x ^ 4 * dt|
          ≤ 6 * (1 + |h x| ^ 6) * σw ^ 2 + (1 + |h x| ^ 6) * 1 :=
            htri.trans (add_le_add (by gcongr) (mul_le_mul hp4 hdt1 hdt.le (by positivity)))
        _ ≤ 6 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by
            nlinarith [show 0 ≤ 1 + |h x| ^ 6 by positivity, sq_nonneg σw]
    calc _ ≤ M ^ 4 * (6 * (1 + σw ^ 2) * (1 + |h x| ^ 6)) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = 6 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by ring
  dsimp [weight4Rem3]
  have hs1 := abs_add_le (-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) *
      h x ^ 3 - (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * h x ^ 2)
    (((1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
      (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
        (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) *
      (6 * h x ^ 2 * σw ^ 2 + h x ^ 4 * dt))
  have hs2 := abs_sub (-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) *
      h x ^ 3) ((⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * h x ^ 2)
  have h1s : (1 : ℝ) ≤ 1 + σw ^ 2 := le_add_of_nonneg_right (sq_nonneg σw)
  have h12 : (M ^ 4 + 2 * M ^ 4) * (1 + |h x| ^ 6) ≤
      3 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by
    calc (M ^ 4 + 2 * M ^ 4) * (1 + |h x| ^ 6)
        = 3 * M ^ 4 * 1 * (1 + |h x| ^ 6) := by ring
      _ ≤ 3 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by gcongr
  have hstep : |-(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) * h x ^ 3 -
      (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
        (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) * h x ^ 2| +
      |((1 / 2 : ℝ) * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
        (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
          (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) *
        (6 * h x ^ 2 * σw ^ 2 + h x ^ 4 * dt)| ≤
      9 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by
    calc _ ≤ (M ^ 4 * (1 + |h x| ^ 6) + 2 * M ^ 4 * (1 + |h x| ^ 6)) +
            6 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) :=
          add_le_add (hs2.trans (add_le_add hc1 hc2)) hc3
      _ = (M ^ 4 + 2 * M ^ 4) * (1 + |h x| ^ 6) +
            6 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by ring
      _ ≤ 3 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) +
            6 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := add_le_add h12 le_rfl
      _ = 9 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6) := by ring
  exact hs1.trans hstep

private lemma integrable_weight4Order2_and_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} [IsProbabilityMeasure P_X] {p h ϕ ψ : E → ℝ} {σw : ℝ}
    (hPX : P_X = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_smooth : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x) (hh : MemLp h 6 P_X)
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (hdiv : MemLp (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) 2 P_X) :
    Integrable (weight4Order2 h ϕ ψ σw) P_X ∧
      ∫ x, weight4Order2 h ϕ ψ σw x ∂P_X =
        fpfJ2ExcessGeneral P_X p h ϕ ψ σw + fpfJ2Tilde P_X p h ϕ σw := by
  let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  let pNN : E → ℝ≥0 := fun x ↦ ⟨p x, hp_nonneg x⟩
  have hpNN_coe : ∀ x, (pNN x : ℝ) = p x := fun _ ↦ rfl
  have hpNN_meas : Measurable pNN := (hp_smooth.continuous.subtype_mk hp_nonneg).measurable
  have hPX_coe : P_X = (volume : Measure E).withDensity (fun x ↦ (pNN x : ℝ≥0∞)) := by
    rw [hPX]; congr 1; ext x; exact ENNReal.ofReal_eq_coe_nnreal (hp_nonneg x)
  have hp_int : Integrable p (volume : Measure E) := by
    have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) P_X := integrable_const 1
    rw [hPX_coe, integrable_withDensity_iff_integrable_smul hpNN_meas] at h1
    simpa [NNReal.smul_def, hpNN_coe, smul_eq_mul] using h1
  let div_p : E → ℝ := fun x ↦
    LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x
  let V : E → E := fun z ↦ p z • gradient ϕ z
  let g : E → ℝ := fun z ↦ ⟪gradient ϕ z, gradient ψ z⟫
  let ibpIntegrand : E → ℝ := fun x ↦
    ⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
      ⟪gradient ϕ x, fderiv ℝ (gradient ψ) x (gradient ϕ x)⟫
  have hcgϕ : ContDiff ℝ 4 (gradient ϕ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hϕ.contDiff.fderiv_right (m := 4) (by norm_num))
  have hcgψ : ContDiff ℝ 4 (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hψ.contDiff.fderiv_right (m := 4) (by norm_num))
  have hV_c1 : ContDiff ℝ 1 V := hp_smooth.smul (hcgϕ.of_le (by norm_num))
  have hg_c1 : ContDiff ℝ 1 g :=
    (hcgϕ.of_le (m := 1) (by norm_num)).inner (𝕜 := ℝ) (hcgψ.of_le (m := 1) (by norm_num))
  have hg_diff_ϕ := hcgϕ.differentiable (by norm_num)
  have hg_diff_ψ := hcgψ.differentiable (by norm_num)
  have hV_inner : ∀ x, ⟪V x, gradient g x⟫ = p x * ibpIntegrand x := by
    intro x
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient, map_smul,
      smul_eq_mul, fderiv_inner_apply (𝕜 := ℝ) (hg_diff_ϕ x) (hg_diff_ψ x)]
    dsimp [ibpIntegrand]; ring
  have hflux_le : ∀ x, |g x| * ‖V x‖ ≤ M ^ 3 * p x := by
    intro x
    obtain ⟨_, _, _, hgϕ, hgψ, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
    have hg_bd : |g x| ≤ M ^ 2 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hgϕ hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hV_bd : ‖V x‖ ≤ p x * M := by
      rw [norm_smul, Real.norm_of_nonneg (hp_nonneg x)]
      exact mul_le_mul_of_nonneg_left hgϕ (hp_nonneg x)
    calc |g x| * ‖V x‖ ≤ M ^ 2 * (p x * M) :=
          mul_le_mul hg_bd hV_bd (norm_nonneg _) (by positivity)
      _ = M ^ 3 * p x := by ring
  have hint_flux : Integrable (fun x ↦ |g x| * ‖V x‖) (volume : Measure E) := by
    refine (hp_int.const_mul (M ^ 3)).mono'
      (hg_c1.continuous.abs.mul hV_c1.continuous.norm).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact hflux_le x
  have hint_lhs : Integrable (fun x ↦ ⟪V x, gradient g x⟫) (volume : Measure E) := by
    refine (hp_int.const_mul (2 * M ^ 3)).mono'
      (hV_c1.continuous.inner (hg_c1.continuous_gradient one_ne_zero)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    obtain ⟨_, _, _, hgϕ, hgψ, _, _, _, hH1ϕg, hH1ψg, _⟩ := pointwise_M_bounds hϕ hψ x
    have hibp_le : |ibpIntegrand x| ≤ 2 * M ^ 3 := by
      have h1 : |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫| ≤ M ^ 3 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hH1ϕg hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have h2 : |⟪gradient ϕ x, fderiv ℝ (gradient ψ) x (gradient ϕ x)⟫| ≤ M ^ 3 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hgϕ hH1ψg (norm_nonneg _) (by positivity)).trans_eq (by ring))
      exact (abs_add_le _ _).trans (by linarith)
    rw [hV_inner, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg x)]
    calc p x * |ibpIntegrand x| ≤ p x * (2 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hibp_le (hp_nonneg x)
      _ = 2 * M ^ 3 * p x := by ring
  have hint_gdiv_PX : Integrable (fun x ↦ g x * div_p x) P_X := by
    refine (hdiv.integrable one_le_two).bdd_mul (c := M ^ 2)
      hg_c1.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    obtain ⟨_, _, _, hgϕ, hgψ, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hgϕ hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hint_rhs : Integrable (fun x ↦
      g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) (volume : Measure E) := by
    have h1 := hint_gdiv_PX
    rw [hPX_coe, integrable_withDensity_iff_integrable_smul hpNN_meas] at h1
    refine h1.congr (.of_forall fun x ↦ ?_)
    simp_rw [NNReal.smul_def, hpNN_coe, smul_eq_mul]
    dsimp [div_p, V]
    field_simp [(hp_pos x).ne']
  have hibp_vol := integral_inner_gradient_eq_neg_integral_mul_trace_global hV_c1 hg_c1
    hint_flux hint_lhs hint_rhs
  have hibp_PX : ∫ x, ibpIntegrand x ∂P_X = -∫ x, g x * div_p x ∂P_X := by
    have hL : ∫ x, ibpIntegrand x ∂P_X = ∫ x, ⟪V x, gradient g x⟫ ∂(volume : Measure E) := by
      rw [hPX_coe, integral_withDensity_eq_integral_smul hpNN_meas]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp_rw [NNReal.smul_def, hpNN_coe, smul_eq_mul, hV_inner]
    have hR : ∫ x, g x * div_p x ∂P_X =
        ∫ x, g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂(volume : Measure E) := by
      rw [hPX_coe, integral_withDensity_eq_integral_smul hpNN_meas]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp_rw [NNReal.smul_def, hpNN_coe, smul_eq_mul]
      dsimp [div_p, V]
      field_simp [(hp_pos x).ne']
    rw [hL, hR, hibp_vol]
  obtain ⟨_, hh2⟩ := integrable_pow_of_memLp_six hh (by norm_num : 2 ≤ 6)
  have hdiv2 : Integrable (fun x ↦ div_p x ^ 2) P_X := by
    simpa only [Real.norm_eq_abs, sq_abs] using hdiv.integrable_norm_pow two_ne_zero
  obtain ⟨cϕ0, cϕg, cϕ2, cϕg1, _, cϕ3, _⟩ := contDiff5_fderiv_continuous hϕ.contDiff
  obtain ⟨cψ0, cψg, _, cψg1, _, _, _⟩ := contDiff5_fderiv_continuous hψ.contDiff
  have h_aesm : AEStronglyMeasurable h P_X := hh.aestronglyMeasurable
  have hdiv_aesm : AEStronglyMeasurable div_p P_X := hdiv.aestronglyMeasurable
  have hw2_aesm : AEStronglyMeasurable (weight4Order2 h ϕ ψ σw) P_X := by
    have c1 : Continuous (fun x ↦ ‖gradient ϕ x‖ ^ 2) := cϕg.norm.pow 2
    have c2 : Continuous (fun x ↦ ⟪gradient ϕ x, gradient ψ x⟫) := cϕg.inner cψg
    have c3 : Continuous (fun x ↦ ‖gradient ψ x‖ ^ 2) := cψg.norm.pow 2
    have c4 : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)) :=
      (cϕ2.clm_apply cϕg).clm_apply cϕg
    have c5 : Continuous (fun x ↦ ⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫) :=
      (cϕg1.clm_apply cϕg).inner cψg
    have c6 : Continuous (fun x ↦ ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) :=
      (cψg1.clm_apply cϕg).inner cϕg
    have c7 : Continuous (fun x ↦ ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2) :=
      (cϕg1.clm_apply cϕg).norm.pow 2
    have c8 : Continuous (fun x ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)) :=
      ((cϕ3.clm_apply cϕg).clm_apply cϕg).clm_apply cϕg
    unfold weight4Order2
    exact ((((((((hh2.aestronglyMeasurable.const_mul _).mul
      c1.aestronglyMeasurable).add (h_aesm.mul c2.aestronglyMeasurable)).add
      (c3.const_mul _).aestronglyMeasurable).sub (((h_aesm.const_mul _).mul
      c4.aestronglyMeasurable))).sub (((c5.add (c6.const_mul _)).const_mul
      (σw ^ 2)).aestronglyMeasurable)).add (c7.const_mul _).aestronglyMeasurable).add
      (c8.const_mul _).aestronglyMeasurable)
  have hw2_int : Integrable (weight4Order2 h ϕ ψ σw) P_X := by
    have h1_abs : Integrable (fun x ↦ |h x|) P_X :=
      (integrable_pow_of_memLp_six hh (k := 1) (by norm_num)).1.congr
        (.of_forall fun x ↦ by simp only [pow_one])
    have hdom : Integrable (fun x ↦
        (1 / 2 : ℝ) * M ^ 2 * h x ^ 2 + (M ^ 2 + (3 / 2 : ℝ) * σw ^ 2 * M ^ 3) * |h x| +
          ((1 / 2 : ℝ) * M ^ 2 + (3 / 2 : ℝ) * σw ^ 2 * M ^ 3 +
            (3 / 2 : ℝ) * σw ^ 4 * M ^ 4 + (1 / 2 : ℝ) * σw ^ 4 * M ^ 4)) P_X :=
      ((hh2.const_mul _).add (h1_abs.const_mul _)).add (integrable_const _)
    refine hdom.mono' hw2_aesm (.of_forall fun x ↦ ?_)
    obtain ⟨_, _, _, hgϕ, hgψ, _, _, hB2_le, hH1ϕg, hH1ψg, hd3ϕ⟩ := pointwise_M_bounds hϕ hψ x
    have hin1 : |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫| ≤ M ^ 3 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hH1ϕg hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hin2 : |⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| ≤ M ^ 3 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hH1ψg hgϕ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hin0 : |⟪gradient ϕ x, gradient ψ x⟫| ≤ M ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hgϕ hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht1 : |(1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2| ≤ (1 / 2 : ℝ) * M ^ 2 * h x ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖gradient ϕ x‖ ^ 2 ≤ M ^ 2 := by gcongr
      calc (1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 ≤ (1 / 2 : ℝ) * h x ^ 2 * M ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * M ^ 2 * h x ^ 2 := by ring
    have ht2 : |h x * ⟪gradient ϕ x, gradient ψ x⟫| ≤ M ^ 2 * |h x| := by
      rw [abs_mul]; calc |h x| * |⟪gradient ϕ x, gradient ψ x⟫| ≤ |h x| * M ^ 2 := by gcongr
        _ = M ^ 2 * |h x| := by ring
    have ht3 : |(1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2| ≤ (1 / 2 : ℝ) * M ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
      gcongr
    have ht4 : |(3 / 2 : ℝ) * σw ^ 2 * h x *
        fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)| ≤
        (3 / 2 : ℝ) * σw ^ 2 * M ^ 3 * |h x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
      calc (3 / 2 : ℝ) * σw ^ 2 * |h x| *
            |fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x)|
          ≤ (3 / 2 : ℝ) * σw ^ 2 * |h x| * M ^ 3 := by gcongr
        _ = (3 / 2 : ℝ) * σw ^ 2 * M ^ 3 * |h x| := by ring
    have ht5 : |σw ^ 2 * (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
        (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫)| ≤
        (3 / 2 : ℝ) * σw ^ 2 * M ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hsum : |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
          (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| ≤
          (3 / 2 : ℝ) * M ^ 3 := by
        have htri := abs_add_le ⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫
          ((1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫)
        have hhalf : |(1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| =
            (1 / 2 : ℝ) * |⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      calc σw ^ 2 * |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
            (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫|
          ≤ σw ^ 2 * ((3 / 2 : ℝ) * M ^ 3) := by gcongr
        _ = (3 / 2 : ℝ) * σw ^ 2 * M ^ 3 := by ring
    have ht6 : |(3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2| ≤
        (3 / 2 : ℝ) * σw ^ 4 * M ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity),
        abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 ≤ M ^ 4 := by
        calc _ ≤ (M ^ 2) ^ 2 := by gcongr
          _ = M ^ 4 := by ring
      gcongr
    have ht7 : |(1 / 2 : ℝ) * σw ^ 4 * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
        (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)| ≤ (1 / 2 : ℝ) * σw ^ 4 * M ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
      gcongr
    dsimp [weight4Order2]
    have s1 := abs_add_le ((1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 +
      h x * ⟪gradient ϕ x, gradient ψ x⟫ + (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 -
      (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) -
      σw ^ 2 * (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
        (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫) +
      (3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2)
      ((1 / 2 : ℝ) * σw ^ 4 * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x
        (gradient ϕ x) (gradient ϕ x) (gradient ϕ x))
    have s2 := abs_add_le ((1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 +
      h x * ⟪gradient ϕ x, gradient ψ x⟫ + (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 -
      (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) -
      σw ^ 2 * (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
        (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫))
      ((3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2)
    have s3 := abs_sub ((1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 +
      h x * ⟪gradient ϕ x, gradient ψ x⟫ + (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 -
      (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x))
      (σw ^ 2 * (⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫ +
        (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient ψ) x (gradient ϕ x), gradient ϕ x⟫))
    have s4 := abs_sub ((1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 +
      h x * ⟪gradient ϕ x, gradient ψ x⟫ + (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2)
      ((3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x))
    have s5 := abs_add_le ((1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 +
      h x * ⟪gradient ϕ x, gradient ψ x⟫) ((1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2)
    have s6 := abs_add_le ((1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2)
      (h x * ⟪gradient ϕ x, gradient ψ x⟫)
    linarith
  have hv_aesm : AEStronglyMeasurable (fpfGeneralDriftTarget p h ϕ σw) P_X := by
    have hcoeff : AEStronglyMeasurable (fun x ↦ -(h x + (σw ^ 2 / 2) * div_p x)) P_X :=
      (h_aesm.add (hdiv_aesm.const_mul _)).neg
    have ht1 : AEStronglyMeasurable
        (fun x ↦ -(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x) P_X :=
      hcoeff.smul cϕg.aestronglyMeasurable
    have ht2 : AEStronglyMeasurable
        (fun x ↦ (σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)) P_X :=
      ((cϕg1.clm_apply cϕg).const_smul (σw ^ 2 / 2)).aestronglyMeasurable
    exact (ht1.add ht2).congr (.of_forall fun x ↦ by
      simp only [Pi.add_apply, fpfGeneralDriftTarget_def, div_p])
  have hv_sq_int : Integrable (fun x ↦ ‖fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2) P_X := by
    have hdom : Integrable (fun x ↦ 4 * M ^ 2 * h x ^ 2 +
        4 * (σw ^ 2 / 2) ^ 2 * M ^ 2 * div_p x ^ 2 + 2 * (σw ^ 2 / 2) ^ 2 * M ^ 4) P_X :=
      ((hh2.const_mul _).add (hdiv2.const_mul _)).add (integrable_const _)
    refine hdom.mono' (hv_aesm.norm.pow 2) (.of_forall fun x ↦ ?_)
    obtain ⟨_, _, _, hgϕ, _, _, _, _, hH1ϕg, _, _⟩ := pointwise_M_bounds hϕ hψ x
    rw [Real.norm_of_nonneg (sq_nonneg _), fpfGeneralDriftTarget_def]
    have h1 := norm_add_le (-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x)
      ((σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x))
    have h2 : ‖-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x‖ ^ 2 ≤
        2 * M ^ 2 * h x ^ 2 + 2 * (σw ^ 2 / 2) ^ 2 * M ^ 2 * div_p x ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      have hsq : (h x + (σw ^ 2 / 2) * div_p x) ^ 2 ≤
          2 * h x ^ 2 + 2 * (σw ^ 2 / 2) ^ 2 * div_p x ^ 2 := by
        nlinarith [sq_nonneg (h x - (σw ^ 2 / 2) * div_p x)]
      have hg2 : ‖gradient ϕ x‖ ^ 2 ≤ M ^ 2 := by gcongr
      calc (h x + (σw ^ 2 / 2) * div_p x) ^ 2 * ‖gradient ϕ x‖ ^ 2
          ≤ (2 * h x ^ 2 + 2 * (σw ^ 2 / 2) ^ 2 * div_p x ^ 2) * M ^ 2 :=
            mul_le_mul hsq hg2 (sq_nonneg _) (by positivity)
        _ = 2 * M ^ 2 * h x ^ 2 + 2 * (σw ^ 2 / 2) ^ 2 * M ^ 2 * div_p x ^ 2 := by ring
    have h3 : ‖(σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 ≤
        (σw ^ 2 / 2) ^ 2 * M ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq : ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 ≤ M ^ 4 := by
        calc _ ≤ (M ^ 2) ^ 2 := by gcongr
          _ = M ^ 4 := by ring
      gcongr
    have h4 : ‖-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x +
        (σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 ≤
        2 * ‖-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x‖ ^ 2 +
          2 * ‖(σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 := by
      have hsq : (‖-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x‖ +
          ‖(σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖) ^ 2 ≤
          2 * ‖-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x‖ ^ 2 +
            2 * ‖(σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖-(h x + (σw ^ 2 / 2) * div_p x) • gradient ϕ x‖ -
          ‖(σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq
    linarith
  let excessFn : E → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ‖gradient ψ x - fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2
  let tildeFn : E → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 +
    (1 / 2 : ℝ) * h x ^ 2 * ‖gradient ϕ x‖ ^ 2 -
    (3 / 2 : ℝ) * σw ^ 2 * h x * fderiv ℝ (fderiv ℝ ϕ) x (gradient ϕ x) (gradient ϕ x) +
    (3 / 2 : ℝ) * σw ^ 4 * ‖fderiv ℝ (gradient ϕ) x (gradient ϕ x)‖ ^ 2 +
    (1 / 2 : ℝ) * σw ^ 4 *
      fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) x (gradient ϕ x) (gradient ϕ x) (gradient ϕ x)
  have hexcess_int : Integrable excessFn P_X := by
    have hdom : Integrable (fun x ↦ M ^ 2 + ‖fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2) P_X :=
      (integrable_const _).add hv_sq_int
    refine hdom.mono' (((cψg.aestronglyMeasurable.sub hv_aesm).norm.pow 2).const_mul _)
      (.of_forall fun x ↦ ?_)
    obtain ⟨_, _, _, _, hgψ, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
    rw [Real.norm_of_nonneg (by positivity)]
    have htr : ‖gradient ψ x - fpfGeneralDriftTarget p h ϕ σw x‖ ≤
        ‖gradient ψ x‖ + ‖fpfGeneralDriftTarget p h ϕ σw x‖ := norm_sub_le _ _
    have hsq : ‖gradient ψ x - fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 ≤
        2 * ‖gradient ψ x‖ ^ 2 + 2 * ‖fpfGeneralDriftTarget p h ϕ σw x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans (by
        nlinarith [sq_nonneg (‖gradient ψ x‖ - ‖fpfGeneralDriftTarget p h ϕ σw x‖)])
    have hψ2 : ‖gradient ψ x‖ ^ 2 ≤ M ^ 2 := by gcongr
    dsimp [excessFn]; linarith
  have hibp_int : Integrable ibpIntegrand P_X := by
    refine (integrable_const (2 * M ^ 3)).mono'
      (((cϕg1.clm_apply cϕg).inner cψg).add (cϕg.inner (cψg1.clm_apply cϕg))).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    obtain ⟨_, _, _, hgϕ, hgψ, _, _, _, hH1ϕg, hH1ψg, _⟩ := pointwise_M_bounds hϕ hψ x
    rw [Real.norm_eq_abs]
    have h1 : |⟪fderiv ℝ (gradient ϕ) x (gradient ϕ x), gradient ψ x⟫| ≤ M ^ 3 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hH1ϕg hgψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : |⟪gradient ϕ x, fderiv ℝ (gradient ψ) x (gradient ϕ x)⟫| ≤ M ^ 3 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hgϕ hH1ψg (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (abs_add_le _ _).trans (by linarith)
  have hpoint : ∀ x, tildeFn x = weight4Order2 h ϕ ψ σw x - excessFn x +
      (σw ^ 2 / 2) * (ibpIntegrand x + g x * div_p x) := by
    intro x
    dsimp only [tildeFn, weight4Order2, excessFn, ibpIntegrand, g]
    rw [norm_sub_sq_real, fpfGeneralDriftTarget_def, inner_add_right, inner_smul_right,
      inner_smul_right, real_inner_comm (gradient ψ x) (gradient ϕ x),
      real_inner_comm (gradient ψ x) (fderiv ℝ (gradient ϕ) x (gradient ϕ x)),
      real_inner_comm (fderiv ℝ (gradient ψ) x (gradient ϕ x)) (gradient ϕ x)]
    dsimp only [div_p]
    ring
  have htilde_int : Integrable tildeFn P_X :=
    ((hw2_int.sub hexcess_int).add ((hibp_int.add hint_gdiv_PX).const_mul _)).congr
      (.of_forall fun x ↦ (hpoint x).symm)
  refine ⟨hw2_int, ?_⟩
  have hzero_ibp : ∫ x, (σw ^ 2 / 2) * (ibpIntegrand x + g x * div_p x) ∂P_X = 0 := by
    rw [integral_const_mul, MeasureTheory.integral_add hibp_int hint_gdiv_PX, hibp_PX]; ring
  rw [fpfJ2ExcessGeneral_def, fpfJ2Tilde_def]
  change ∫ x, weight4Order2 h ϕ ψ σw x ∂P_X = ∫ x, excessFn x ∂P_X + ∫ x, tildeFn x ∂P_X
  have hex_tilde : Integrable (fun x ↦ excessFn x + tildeFn x) P_X :=
    (hexcess_int.add htilde_int).congr (.of_forall fun _ ↦ rfl)
  have hsum : ∫ x, excessFn x ∂P_X + ∫ x, tildeFn x ∂P_X =
      ∫ x, (excessFn x + tildeFn x) ∂P_X :=
    (MeasureTheory.integral_add hexcess_int htilde_int).symm
  rw [hsum]
  have hdiff_zero : ∫ x, ((excessFn x + tildeFn x) - weight4Order2 h ϕ ψ σw x) ∂P_X = 0 := by
    have heq : (fun x ↦ (excessFn x + tildeFn x) - weight4Order2 h ϕ ψ σw x) =
        fun x ↦ (σw ^ 2 / 2) * (ibpIntegrand x + g x * div_p x) := by
      ext x; rw [hpoint]; ring
    rw [heq]; exact hzero_ibp
  rw [MeasureTheory.integral_sub hex_tilde hw2_int] at hdiff_zero
  linarith

/-- **Proposition 2** (, , `main.tex` lines 585–600) for a
general smooth positive prior density `p`: the Monge–Kantorovich dual objective at
`fpfPotential ϕ ψ Δt` expands to order `Δt^2` as
`𝔼[‖X‖^2] + Δt J_1(ϕ) + Δt^2 (J_{2,gen}(ϕ, ψ) + J̃_2(ϕ)) + O(Δt^3)`. -/
theorem mkDualObj_fpfPotential_asymptotic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} [IsProbabilityMeasure P_X] {p h ϕ ψ : E → ℝ} {σw : ℝ}
    (hPX : P_X = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_smooth : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x)
    (hPX2 : MemLp id 2 P_X) (hh : MemLp h 6 P_X)
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (hdiv : MemLp (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) 2 P_X) :
    ∃ C > 0, ∃ dt₀ > 0, ∀ {dt : ℝ} (hdt : 0 < dt), dt ≤ dt₀ →
      let P_XY := fpfObsJointMeasure P_X h σw dt hdt
      let P_Y := P_XY.map Prod.snd
      IsDualIntegrable P_X P_Y P_XY (fpfPotential ϕ ψ dt) ∧
        |mkDualObj P_X P_Y P_XY (fpfPotential ϕ ψ dt) -
          ((∫ x, ‖x‖ ^ 2 ∂P_X) + dt * fpfJ1 P_X h ϕ σw +
            dt ^ 2 * (fpfJ2ExcessGeneral P_X p h ϕ ψ σw + fpfJ2Tilde P_X p h ϕ σw))| ≤
          C * dt ^ 3 := by
  let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
  obtain ⟨Cconj, hCconj_pos, dt₀, hdt₀_pos, hdt₀_1, hconj_est⟩ :=
    abs_integral_conjugate_sub_weight4_le hPX2 hh hϕ hψ σw
  obtain ⟨hw2_int, hw2_eq⟩ :=
    integrable_weight4Order2_and_eq (σw := σw) hPX hp_smooth hp_pos hh hϕ hψ hdiv
  obtain ⟨hh6, _⟩ := integrable_pow_of_memLp_six hh le_rfl
  let Cw4 : ℝ := 9 * M ^ 4 * (1 + σw ^ 2) * (1 + ∫ x, |h x| ^ 6 ∂P_X)
  have hint_h6_nn : 0 ≤ ∫ x, |h x| ^ 6 ∂P_X := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg _) 6
  have hM0 : 0 ≤ M := by
    have := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hCw4_nn : 0 ≤ Cw4 := by positivity
  refine ⟨Cconj + Cw4, by linarith, dt₀, hdt₀_pos, fun {dt} hdt hdt_le ↦ ?_⟩
  intro P_XY P_Y
  have hdt1 : dt ≤ 1 := hdt_le.trans hdt₀_1
  refine ⟨isDualIntegrable_fpfPotential hPX2 hh hϕ hψ σw hdt, ?_⟩
  let ν := gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨dt, hdt.le⟩
  obtain ⟨hΦ, _⟩ := obs_aemeasurable hh σw hdt
  let Φ : E × ℝ → E × ℝ := fun q ↦ (q.1, h q.1 * dt + σw * q.2)
  have hΦ' : AEMeasurable Φ (P_X.prod ν) := hΦ
  obtain ⟨hPXY_prob, _, _, hp1_sq, hp2_k, _, _⟩ := obs_integrability hPX2 hh σw hdt
  have : IsProbabilityMeasure P_XY := hPXY_prob
  have hPXY_eq : P_XY = (P_X.prod ν).map Φ := fpfObsJointMeasure_def P_X h σw dt hdt
  have hw4_cont := continuous_fpfConjugateWeight4 hϕ.contDiff hψ.contDiff dt
  have hw4_int : Integrable (fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt) P_XY :=
    integrable_fpfConjugateWeight4 hϕ hψ hdt.le hdt1 hp1_sq (hp2_k 5 (by norm_num))
  have hw4_aesm : AEStronglyMeasurable (fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt)
      ((P_X.prod ν).map Φ) := hw4_cont.aestronglyMeasurable
  have hw4_prod : Integrable (fun q : E × ℝ ↦
      fpfConjugateWeight4 ϕ ψ q.1 (h q.1 * dt + σw * q.2) dt) (P_X.prod ν) := by
    have hm := hw4_int
    rw [hPXY_eq] at hm
    exact (integrable_map_measure (g := fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt)
      hw4_aesm hΦ').mp hm
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  obtain ⟨_, cϕg, _, _, _, _, _⟩ := contDiff5_fderiv_continuous hϕ.contDiff
  have hw0_int : Integrable (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) P_X := hPX_sq.const_mul _
  have hw1_int : Integrable (weight4Order1 h ϕ ψ σw) P_X := by
    have h1_abs : Integrable (fun x ↦ |h x|) P_X :=
      (integrable_pow_of_memLp_six hh (k := 1) (by norm_num)).1.congr
        (.of_forall fun x ↦ by simp only [pow_one])
    have h1 : Integrable (fun x ↦ -ϕ x * h x) P_X := by
      refine (h1_abs.const_mul M).mono'
        (hϕ.contDiff.continuous.neg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      obtain ⟨_, hϕx, _, _, _, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
      rw [Real.norm_eq_abs, abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hϕx (abs_nonneg _)
    have h2 : Integrable (fun x ↦ -ψ x + (1 / 2 : ℝ) * σw ^ 2 * ‖gradient ϕ x‖ ^ 2) P_X := by
      refine (integrable_const (M + (1 / 2 : ℝ) * σw ^ 2 * M ^ 2)).mono'
        (hψ.contDiff.continuous.neg.add (cϕg.norm.pow 2 |>.const_mul _)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      obtain ⟨_, _, hψx, hgϕ, _, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
      rw [Real.norm_eq_abs]
      have hψx' : |ψ x| ≤ M := hψx
      have h2_le :
          (1 / 2 : ℝ) * σw ^ 2 * ‖gradient ϕ x‖ ^ 2 ≤ (1 / 2 : ℝ) * σw ^ 2 * M ^ 2 := by
        gcongr
      have htri := abs_add_le (-ψ x) ((1 / 2 : ℝ) * σw ^ 2 * ‖gradient ϕ x‖ ^ 2)
      have hσ_nn : |(1 / 2 : ℝ) * σw ^ 2 * ‖gradient ϕ x‖ ^ 2| =
          (1 / 2 : ℝ) * σw ^ 2 * ‖gradient ϕ x‖ ^ 2 := abs_of_nonneg (by positivity)
      rw [abs_neg, hσ_nn] at htri
      exact htri.trans (add_le_add hψx' h2_le)
    exact (h1.add h2).congr (.of_forall fun x ↦ by dsimp [weight4Order1]; ring)
  have hw_inner_eq : ∀ x : E,
      ∫ w : ℝ, fpfConjugateWeight4 ϕ ψ x (h x * dt + σw * w) dt ∂ν =
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + dt * weight4Order1 h ϕ ψ σw x +
          dt ^ 2 * weight4Order2 h ϕ ψ σw x + dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x :=
    fun x ↦ (gaussian_weight4_inner_integral hϕ hψ σw hdt hdt1 x).1
  have h01_int : Integrable (fun x : E ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + dt * weight4Order1 h ϕ ψ σw x) P_X :=
    (hw0_int.add (hw1_int.const_mul dt)).congr (.of_forall fun x ↦ by simp only [Pi.add_apply])
  have h012_int : Integrable (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 +
      dt * weight4Order1 h ϕ ψ σw x + dt ^ 2 * weight4Order2 h ϕ ψ σw x) P_X :=
    (h01_int.add (hw2_int.const_mul (dt ^ 2))).congr
      (.of_forall fun x ↦ by simp only [Pi.add_apply])
  have hrem3_int : Integrable (fun x : E ↦ dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) P_X := by
    have hsum := hw4_prod.integral_prod_left
    simp_rw [hw_inner_eq] at hsum
    exact (hsum.sub h012_int).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hrem3_est : |∫ x, (dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) ∂P_X| ≤ Cw4 * dt ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun x ↦ dt ^ 3 * (9 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6))) P_X :=
      (((integrable_const (1 : ℝ)).add hh6).const_mul _).const_mul _
    have hmono : ∫ x, ‖dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x‖ ∂P_X ≤
        ∫ x, dt ^ 3 * (9 * M ^ 4 * (1 + σw ^ 2) * (1 + |h x| ^ 6)) ∂P_X :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom
        (.of_forall fun x ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hdt.le 3)]
          exact mul_le_mul_of_nonneg_left
            (gaussian_weight4_inner_integral hϕ hψ σw hdt hdt1 x).2 (pow_nonneg hdt.le 3))
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_const_mul,
      MeasureTheory.integral_add (integrable_const (1 : ℝ)) hh6, integral_const, probReal_univ,
      one_smul]
    dsimp [Cw4]; ring
  have hw4_eval : ∫ p : E × ℝ, fpfConjugateWeight4 ϕ ψ p.1 p.2 dt ∂P_XY =
      (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂P_X + dt * ∫ x, weight4Order1 h ϕ ψ σw x ∂P_X +
        dt ^ 2 * (fpfJ2ExcessGeneral P_X p h ϕ ψ σw + fpfJ2Tilde P_X p h ϕ σw) +
        ∫ x, (dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) ∂P_X := by
    rw [hPXY_eq, integral_map (f := fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt)
      hΦ' hw4_aesm, integral_prod _ hw4_prod]
    dsimp only [Φ]
    simp_rw [hw_inner_eq]
    rw [MeasureTheory.integral_add h012_int hrem3_int,
      MeasureTheory.integral_add h01_int (hw2_int.const_mul (dt ^ 2)),
      MeasureTheory.integral_add hw0_int (hw1_int.const_mul dt),
      integral_const_mul, integral_const_mul, integral_const_mul, hw2_eq]
  have hj1_eq : (∫ x, ϕ x ∂P_X) * (∫ x, h x ∂P_X) + ∫ x, ψ x ∂P_X +
      ∫ x, weight4Order1 h ϕ ψ σw x ∂P_X = fpfJ1 P_X h ϕ σw := by
    have hϕ_int : Integrable ϕ P_X :=
      (integrable_const M).mono' hϕ.contDiff.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
        obtain ⟨_, hϕx, _, _, _, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
        rwa [Real.norm_eq_abs])
    have hψ_int : Integrable ψ P_X :=
      (integrable_const M).mono' hψ.contDiff.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
        obtain ⟨_, _, hψx, _, _, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
        rwa [Real.norm_eq_abs])
    have hg_sq : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2) P_X :=
      (integrable_const ((σw ^ 2 / 2) * M ^ 2)).mono'
        ((cϕg.norm.pow 2).const_mul _).aestronglyMeasurable (.of_forall fun x ↦ by
          obtain ⟨_, _, _, hgϕ, _, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
          rw [Real.norm_of_nonneg (by positivity)]
          gcongr)
    have hϕh_int : Integrable (fun x ↦ ϕ x * h x) P_X := by
      have hdom1 : Integrable (fun x ↦ M * |h x|) P_X :=
        ((integrable_pow_of_memLp_six hh (k := 1) (by norm_num)).1.congr
          (.of_forall fun x ↦ by simp only [pow_one])).const_mul M
      refine hdom1.mono'
        (hϕ.contDiff.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      obtain ⟨_, hϕx, _, _, _, _, _, _, _, _, _⟩ := pointwise_M_bounds hϕ hψ x
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hϕx (abs_nonneg _)
    have hϕc_int : Integrable (fun x ↦ ϕ x * (∫ z, h z ∂P_X)) P_X := hϕ_int.mul_const _
    have hmain_int : Integrable (fun x ↦ -ϕ x * h x + (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2) P_X :=
      (hϕh_int.neg.add hg_sq).congr (.of_forall fun x ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, neg_mul])
    have hsplit1 : ∀ x, weight4Order1 h ϕ ψ σw x =
        (-ϕ x * h x + (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2) - ψ x := fun x ↦ by
      dsimp [weight4Order1]; ring
    have hsplit2 : ∀ x, (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 - ϕ x * (h x - ∫ z, h z ∂P_X) =
        (-ϕ x * h x + (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2) +
          ϕ x * (∫ z, h z ∂P_X) := fun x ↦ by
      ring
    simp_rw [hsplit1, fpfJ1_def, hsplit2]
    rw [MeasureTheory.integral_sub hmain_int hψ_int,
      MeasureTheory.integral_add hmain_int hϕc_int, integral_mul_const]
    ring
  have hpot : ∫ p : E × ℝ, fpfPotential ϕ ψ dt p.1 p.2 ∂(P_X.prod P_Y) =
      (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂P_X +
        dt * ((∫ x, ϕ x ∂P_X) * (∫ x, h x ∂P_X) + ∫ x, ψ x ∂P_X) :=
    integral_fpfPotential_prod hPX2 hh hϕ hψ σw hdt
  have hmain_id : mkDualObj P_X P_Y P_XY (fpfPotential ϕ ψ dt) -
      ((∫ x, ‖x‖ ^ 2 ∂P_X) + dt * fpfJ1 P_X h ϕ σw +
        dt ^ 2 * (fpfJ2ExcessGeneral P_X p h ϕ ψ σw + fpfJ2Tilde P_X p h ϕ σw)) =
      (∫ p : E × ℝ, (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal ∂P_XY -
        ∫ p : E × ℝ, fpfConjugateWeight4 ϕ ψ p.1 p.2 dt ∂P_XY) +
        ∫ x, (dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) ∂P_X := by
    rw [mkDualObj_def]
    dsimp [P_Y] at hpot ⊢
    rw [hpot, ← hj1_eq]
    linarith [hw4_eval]
  rw [hmain_id]
  calc |(∫ p : E × ℝ, (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal ∂P_XY -
          ∫ p : E × ℝ, fpfConjugateWeight4 ϕ ψ p.1 p.2 dt ∂P_XY) +
        ∫ x, (dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) ∂P_X|
      ≤ |∫ p : E × ℝ, (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal ∂P_XY -
          ∫ p : E × ℝ, fpfConjugateWeight4 ϕ ψ p.1 p.2 dt ∂P_XY| +
        |∫ x, (dt ^ 3 * weight4Rem3 h ϕ ψ σw dt x) ∂P_X| := abs_add_le _ _
    _ ≤ Cconj * dt ^ 3 + Cw4 * dt ^ 3 := add_le_add (hconj_est hdt hdt_le) hrem3_est
    _ = (Cconj + Cw4) * dt ^ 3 := by ring

/-- Specialization of Proposition 2 (, , `main.tex` lines
585–600, 606) when `ϕ` solves the weighted Poisson equation `SolvesWeightedPoisson P_X p h ϕ σw`:
`fpfJ2ExcessGeneral` collapses to `fpfJ2Excess` and the weighted-divergence `L^2` hypothesis is
derived automatically from `hwp` and `hh`. -/
theorem mkDualObj_fpfPotential_asymptotic_of_solvesWeightedPoisson
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} [IsProbabilityMeasure P_X] {p h ϕ ψ : E → ℝ} {σw : ℝ}
    (hPX : P_X = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_smooth : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x)
    (hPX2 : MemLp id 2 P_X) (hh : MemLp h 6 P_X)
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (hwp : SolvesWeightedPoisson P_X p h ϕ σw) (hσw : σw ≠ 0) :
    ∃ C > 0, ∃ dt₀ > 0, ∀ {dt : ℝ} (hdt : 0 < dt), dt ≤ dt₀ →
      let P_XY := fpfObsJointMeasure P_X h σw dt hdt
      let P_Y := P_XY.map Prod.snd
      IsDualIntegrable P_X P_Y P_XY (fpfPotential ϕ ψ dt) ∧
        |mkDualObj P_X P_Y P_XY (fpfPotential ϕ ψ dt) -
          ((∫ x, ‖x‖ ^ 2 ∂P_X) + dt * fpfJ1 P_X h ϕ σw +
            dt ^ 2 * (fpfJ2Excess P_X h ϕ ψ σw + fpfJ2Tilde P_X p h ϕ σw))| ≤
          C * dt ^ 3 := by
  have hdiv_eq : (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) =
      fun x ↦ -(1 / σw ^ 2) * (h x - ∫ z, h z ∂P_X) := by
    ext x
    have hx := hwp x (hp_pos x).ne'
    linarith
  have hdiv : MemLp (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) 2 P_X := by
    rw [hdiv_eq]
    have hh2 : MemLp h 2 P_X := hh.mono_exponent (by norm_num)
    exact (hh2.sub (memLp_const (∫ z, h z ∂P_X))).const_mul (-(1 / σw ^ 2))
  obtain ⟨C, hC, dt₀, hdt₀, hasymp⟩ :=
    mkDualObj_fpfPotential_asymptotic hPX hp_smooth hp_pos hPX2 hh hϕ hψ hdiv
  refine ⟨C, hC, dt₀, hdt₀, fun {dt} hdt hdt_le ↦ ?_⟩
  have hmain := hasymp hdt hdt_le
  rwa [fpfJ2ExcessGeneral_eq_fpfJ2Excess hwp (fun x ↦ (hp_pos x).ne') hσw] at hmain

/-- Non-degenerate joint-hypothesis witness for
`mkDualObj_fpfPotential_asymptotic_of_solvesWeightedPoisson` (`main.tex` lines 585–600, 606):
on `ℝ` with standard Gaussian prior `P_X = 𝒩(0, 1)`, `h x = sin x + x cos x`, `ϕ = sin`,
`ψ = 0`, and `σw = 1`, all standing hypotheses hold simultaneously with `ϕ ≠ 0` and `h ≠ 0`. -/
theorem mkDualObj_fpfPotential_asymptotic_of_solvesWeightedPoisson_witness :
    let P_X : Measure ℝ := gaussianReal 0 1
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let h : ℝ → ℝ := fun x ↦ Real.sin x + x * Real.cos x
    let ϕ : ℝ → ℝ := Real.sin
    let ψ : ℝ → ℝ := 0
    P_X = (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
    ContDiff ℝ 1 p ∧
    (∀ x, 0 < p x) ∧
    MemLp id 2 P_X ∧
    MemLp h 6 P_X ∧
    ContDiff.IsContDiffBoundedVal 5 ϕ ∧
    ContDiff.IsContDiffBoundedVal 5 ψ ∧
    SolvesWeightedPoisson P_X p h ϕ 1 ∧
    (1 : ℝ) ≠ 0 ∧
    ϕ ≠ 0 ∧
    h ≠ 0 := by
  intro P_X p h ϕ ψ
  have hPX : P_X = (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    dsimp only [P_X, p]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hp_eq : p = fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z
    simp only [p, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have hp_smooth : ContDiff ℝ 1 p := by
    rw [hp_eq]
    exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).exp)
  have hp_pos : ∀ x, 0 < p x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hPX2 : MemLp id 2 P_X := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hh : MemLp h 6 P_X := by
    have hsin_lp : MemLp Real.sin 6 P_X := by
      refine (memLp_const (1 : ℝ)).mono' Real.continuous_sin.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x
    have hxcos_lp : MemLp (fun x : ℝ ↦ x * Real.cos x) 6 P_X := by
      refine (memLp_id_gaussianReal' 6 ENNReal.ofNat_ne_top).of_le
        (continuous_id.mul Real.continuous_cos).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, id_eq]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one x)
    exact hsin_lp.add hxcos_lp
  have hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ := ContDiff.isContDiffBoundedVal_sin 5
  have hψ : ContDiff.IsContDiffBoundedVal 5 ψ := ContDiff.isContDiffBoundedVal_const 5 (0 : ℝ)
  have hwp : SolvesWeightedPoisson P_X p h ϕ 1 := by
    have h_cont : Continuous h := Real.continuous_sin.add (continuous_id.mul Real.continuous_cos)
    have hmap : P_X.map (fun x : ℝ ↦ -x) = P_X := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
    have hodd : ∀ z : ℝ, h (-z) = -h z := fun z ↦ by
      simp only [h, Real.sin_neg, Real.cos_neg]
      ring
    have hint_eq : ∫ z, h z ∂P_X = -∫ z, h z ∂P_X := by
      calc ∫ z, h z ∂P_X
          = ∫ z, h z ∂(P_X.map (fun x : ℝ ↦ -x)) := by rw [hmap]
        _ = ∫ z, h (-z) ∂P_X :=
            integral_map continuous_neg.aemeasurable h_cont.aestronglyMeasurable
        _ = ∫ z, -h z ∂P_X := by simp_rw [hodd]
        _ = -∫ z, h z ∂P_X := integral_neg _
    have hh_int_zero : ∫ z, h z ∂P_X = 0 := by linarith
    have hgrad_phi : ∀ z : ℝ, gradient ϕ z = Real.cos z := fun z ↦
      (Real.hasDerivAt_sin z).hasGradientAt.gradient
    have hp_hasDeriv : ∀ x : ℝ, HasDerivAt p (-x * p x) x := by
      intro x
      rw [hp_eq]
      have hinner : HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2) (-x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ)) using 1
        ring
      convert (hinner.exp).const_mul (√(2 * Real.pi))⁻¹ using 1
      ring
    rw [solvesWeightedPoisson_iff]
    intro x hpx
    have htrace :
        LinearMap.trace ℝ ℝ (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : ℝ →ₗ[ℝ] ℝ) =
          -h x * p x := by
      rw [show (fun z : ℝ ↦ p z • gradient ϕ z) = fun z : ℝ ↦ p z * Real.cos z from
          funext fun z ↦ by rw [hgrad_phi z, smul_eq_mul],
        LinearMap.trace_eq_matrix_trace ℝ (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.toBasis_singleton, Module.Basis.singleton_apply,
        Module.Basis.singleton_repr, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      change deriv (fun z : ℝ ↦ p z * Real.cos z) x = -h x * p x
      have hderiv_prod : HasDerivAt (fun z : ℝ ↦ p z * Real.cos z)
          ((-x * p x) * Real.cos x + p x * (-Real.sin x)) x :=
        (hp_hasDeriv x).mul (Real.hasDerivAt_cos x)
      rw [hderiv_prod.deriv]
      dsimp only [h]
      ring
    rw [htrace, hh_int_zero]
    field_simp [hpx]
    ring
  have hϕ_ne : ϕ ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (Real.pi / 2)
    simp only [ϕ, Real.sin_pi_div_two, Pi.zero_apply] at hval
    norm_num at hval
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (Real.pi / 2)
    simp only [h, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, add_zero,
      Pi.zero_apply] at hval
    norm_num at hval
  exact ⟨hPX, hp_smooth, hp_pos, hPX2, hh, hϕ, hψ, hwp, one_ne_zero, hϕ_ne, hh_ne⟩

end Proposition2

end Papers.arxiv_2203_11869
