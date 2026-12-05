module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.KernelBlockDiag
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Normal

/-!
# Converse to Classical Optimality (Lemmas B.5, B.6, and Theorem 3.2)

This module formalizes Lemma B.5 (`lem:states_commute`), Lemma B.6 (`lem:single_param_case`),
and Theorem 3.2 (`thm:converse_to_optimality`) of
*Only Classical Parameterised States have Optimal Measurements under Least Squares Loss*
(`arXiv:2205.14142`).

## Main results

* `states_commute_of_optimal_single_param` (Lemma B.5 / `lem:states_commute`).
* `isClassical_of_optimal_single_param` (Lemma B.6 / `lem:single_param_case`).
* `isClassical_of_optimal_leastSquares` and `not_exists_optimal_of_not_classical`
  (Theorem 3.2 / `thm:converse_to_optimality`).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open scoped ComplexOrder Topology RealInnerProductSpace

/-- Helper for Lemma B.5: on a space where `ker(ρ₁') ∩ ker(ρ₂') = 0`, if `M'` is optimal on
`{θ₁, θ₂}` for `Θ`-valued estimators (with `Convex ℝ Θ`), then `ρ₁'` and `ρ₂'` commute. -/
private theorem commute_of_joint_ker_zero {A : Type*} {κ : Type}
    [Fintype A] [Fintype κ] [DecidableEq κ]
    {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ) (hne : θ₁ ≠ θ₂)
    {ρ₁' ρ₂' : Matrix κ κ ℂ} (hρ₁' : IsDensityMatrix ρ₁') (hρ₂' : IsDensityMatrix ρ₂')
    (hjoint : ∀ v : κ → ℂ, ρ₁' *ᵥ v = 0 → ρ₂' *ᵥ v = 0 → v = 0)
    (M' : POVM A κ)
    (hopt : ∀ {B : Type} [Fintype B] (F : POVM B κ) (estF : B → ℝ), (∀ b, estF b ∈ Θ) →
      ∃ estM : A → ℝ, (∀ a, estM a ∈ Θ) ∧
        (∑ a, M'.densityProb ρ₁' a * (estM a - θ₁) ^ 2 ≤
          ∑ b, F.densityProb ρ₁' b * (estF b - θ₁) ^ 2) ∧
        (∑ a, M'.densityProb ρ₂' a * (estM a - θ₂) ^ 2 ≤
          ∑ b, F.densityProb ρ₂' b * (estF b - θ₂) ^ 2)) :
    Commute ρ₁' ρ₂' := by
  classical
  have hstep₂ := kernel_block_diag_step hΘ h1 h2 hne hρ₁' hρ₂' hjoint M' hopt
  have hopt_swap : ∀ {B : Type} [Fintype B] (F : POVM B κ) (estF : B → ℝ), (∀ b, estF b ∈ Θ) →
      ∃ estM : A → ℝ, (∀ a, estM a ∈ Θ) ∧
        (∑ a, M'.densityProb ρ₂' a * (estM a - θ₂) ^ 2 ≤
          ∑ b, F.densityProb ρ₂' b * (estF b - θ₂) ^ 2) ∧
        (∑ a, M'.densityProb ρ₁' a * (estM a - θ₁) ^ 2 ≤
          ∑ b, F.densityProb ρ₁' b * (estF b - θ₁) ^ 2) := fun F estF hF => by
    obtain ⟨estM, hm, h1', h2'⟩ := hopt F estF hF
    exact ⟨estM, hm, h2', h1'⟩
  have hstep₁ := kernel_block_diag_step hΘ h2 h1 (Ne.symm hne) hρ₂' hρ₁'
    (fun v hv2 hv1 => hjoint v hv1 hv2) M' hopt_swap
  let K₁ := matKer ρ₁'
  let K₂ := matKer ρ₂'
  let PK₁ := subspaceIsometry K₁ * (subspaceIsometry K₁)ᴴ
  let PK₂ := subspaceIsometry K₂ * (subspaceIsometry K₂)ᴴ
  have hPK₁_H : PK₁.IsHermitian := (posSemidef_self_mul_conjTranspose _).isHermitian
  have hPK₂_H : PK₂.IsHermitian := (posSemidef_self_mul_conjTranspose _).isHermitian
  have hρ₁_PK₁ : ρ₁' * PK₁ = 0 := by
    ext i j
    have h0 : ρ₁' *ᵥ (PK₁ *ᵥ Pi.single j 1) = 0 := subspaceProj_mulVec_mem K₁ _
    rw [Matrix.mulVec_mulVec] at h0
    simpa [mulVec_single, Matrix.col_apply] using congrFun h0 i
  have hρ₂_PK₂ : ρ₂' * PK₂ = 0 := by
    ext i j
    have h0 : ρ₂' *ᵥ (PK₂ *ᵥ Pi.single j 1) = 0 := subspaceProj_mulVec_mem K₂ _
    rw [Matrix.mulVec_mulVec] at h0
    simpa [mulVec_single, Matrix.col_apply] using congrFun h0 i
  have hPK₁_ρ₁ : PK₁ * ρ₁' = 0 := by
    have := congrArg Matrix.conjTranspose hρ₁_PK₁
    rwa [Matrix.conjTranspose_mul, hPK₁_H.eq, hρ₁'.posSemidef.isHermitian.eq,
      Matrix.conjTranspose_zero] at this
  have hPK₂_ρ₂ : PK₂ * ρ₂' = 0 := by
    have := congrArg Matrix.conjTranspose hρ₂_PK₂
    rwa [Matrix.conjTranspose_mul, hPK₂_H.eq, hρ₂'.posSemidef.isHermitian.eq,
      Matrix.conjTranspose_zero] at this
  have hcomm₁₂ : Commute ρ₁' PK₂ := hstep₂.2.2.2
  have hcomm₂₁ : Commute ρ₂' PK₁ := hstep₁.2.2.2
  -- Show `K₁ ⊥ K₂`, i.e., `PK₁ * PK₂ = 0`
  have hK₁K₂ : PK₁ * PK₂ = 0 := by
    ext i j
    let v := PK₁ *ᵥ (PK₂ *ᵥ Pi.single j 1)
    have hv1 : ρ₁' *ᵥ v = 0 := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, hρ₁_PK₁, Matrix.zero_mulVec]
    have hv2 : ρ₂' *ᵥ v = 0 := by
      change ρ₂' *ᵥ (PK₁ *ᵥ (PK₂ *ᵥ Pi.single j 1)) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm₂₁.eq,
        Matrix.mul_assoc PK₁ ρ₂' PK₂, hρ₂_PK₂, Matrix.mul_zero, Matrix.zero_mulVec]
    have hv0 := hjoint v hv1 hv2
    dsimp only [v] at hv0
    rw [Matrix.mulVec_mulVec] at hv0
    simpa [mulVec_single, Matrix.col_apply] using congrFun hv0 i
  have hK₂K₁ : PK₂ * PK₁ = 0 := by
    have := congrArg Matrix.conjTranspose hK₁K₂
    rwa [Matrix.conjTranspose_mul, hPK₁_H.eq, hPK₂_H.eq, Matrix.conjTranspose_zero] at this
  -- Restrict to the joint support `W = (K₁ ⊔ K₂)⊥`
  let W : Submodule ℂ (EuclideanSpace ℂ κ) := (K₁ ⊔ K₂)ᗮ
  let VW := subspaceIsometry W
  have hVW' : VWᴴ * VW = 1 := subspaceIsometry_conjTranspose_mul W
  let PW := VW * VWᴴ
  have hPW_eq : PW = 1 - PK₁ - PK₂ := by
    ext i j
    let x : κ → ℂ := Pi.single j (1 : ℂ)
    let y : EuclideanSpace ℂ κ := WithLp.toLp 2 ((1 - PK₁ - PK₂) *ᵥ x)
    have hyK₁ : y ∈ K₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu1 := subspaceProj_mulVec_of_mem K₁ hu
      have h1 : inner ℂ u y = star u.ofLp ⬝ᵥ ((1 - PK₁ - PK₂) *ᵥ x) := by
        simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hH : (1 - PK₁ - PK₂).IsHermitian :=
        (Matrix.isHermitian_one.sub hPK₁_H).sub hPK₂_H
      have hu2 : PK₂ *ᵥ u.ofLp = 0 := by
        rw [← hu1, Matrix.mulVec_mulVec, hK₂K₁, Matrix.zero_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← hH.eq, ← Matrix.star_mulVec, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, hu1, hu2, sub_self, sub_zero, star_zero,
        zero_dotProduct]
    have hyK₂ : y ∈ K₂ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu2 := subspaceProj_mulVec_of_mem K₂ hu
      have h1 : inner ℂ u y = star u.ofLp ⬝ᵥ ((1 - PK₁ - PK₂) *ᵥ x) := by
        simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hH : (1 - PK₁ - PK₂).IsHermitian :=
        (Matrix.isHermitian_one.sub hPK₁_H).sub hPK₂_H
      have hu1 : PK₁ *ᵥ u.ofLp = 0 := by
        rw [← hu2, Matrix.mulVec_mulVec, hK₁K₂, Matrix.zero_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← hH.eq, ← Matrix.star_mulVec, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, hu1, hu2, sub_zero, sub_self, star_zero,
        zero_dotProduct]
    have hyW : y ∈ W := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_sup] at hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
      rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hu₁ hyK₁,
        Submodule.inner_right_of_mem_orthogonal hu₂ hyK₂, add_zero]
    have hPW_y : PW *ᵥ y.ofLp = y.ofLp := subspaceProj_mulVec_of_mem W hyW
    have hPW_K₁ : PW *ᵥ (PK₁ *ᵥ x) = 0 := by
      have hmem : WithLp.toLp 2 (PK₁ *ᵥ x) ∈ Wᗮ := by
        dsimp only [W]; rw [Submodule.orthogonal_orthogonal]
        exact Submodule.mem_sup_left (subspaceProj_mulVec_mem K₁ x)
      exact subspaceProj_mulVec_of_mem_orthogonal W hmem
    have hPW_K₂ : PW *ᵥ (PK₂ *ᵥ x) = 0 := by
      have hmem : WithLp.toLp 2 (PK₂ *ᵥ x) ∈ Wᗮ := by
        dsimp only [W]; rw [Submodule.orthogonal_orthogonal]
        exact Submodule.mem_sup_right (subspaceProj_mulVec_mem K₂ x)
      exact subspaceProj_mulVec_of_mem_orthogonal W hmem
    have hx_split : x = y.ofLp + PK₁ *ᵥ x + PK₂ *ᵥ x := by
      simp only [y, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have hPW_x : PW *ᵥ x = (1 - PK₁ - PK₂) *ᵥ x := by
      conv_lhs => rw [hx_split]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hPW_y, hPW_K₁, hPW_K₂, add_zero, add_zero]
    simpa [x, mulVec_single, Matrix.col_apply] using congrFun hPW_x i
  -- Show `ρ₁'` and `ρ₂'` commute via their restriction to `W`
  have hρ₁_PW : Commute ρ₁' PW := by
    rw [hPW_eq]
    exact (Commute.one_right ρ₁').sub_right (by rw [Commute, SemiconjBy, hρ₁_PK₁, hPK₁_ρ₁])
      |>.sub_right hcomm₁₂
  have hρ₂_PW : Commute ρ₂' PW := by
    rw [hPW_eq]
    exact (Commute.one_right ρ₂').sub_right hcomm₂₁
      |>.sub_right (by rw [Commute, SemiconjBy, hρ₂_PK₂, hPK₂_ρ₂])
  have hprod_eq : ρ₁' * ρ₂' = ρ₁' * PW * ρ₂' := by
    have h1 : (1 : Matrix κ κ ℂ) = PW + PK₁ + PK₂ := by rw [hPW_eq]; abel
    calc ρ₁' * ρ₂' = ρ₁' * (PW + PK₁ + PK₂) * ρ₂' := by rw [← h1, Matrix.mul_one]
      _ = ρ₁' * PW * ρ₂' + (ρ₁' * PK₁) * ρ₂' + ρ₁' * (PK₂ * ρ₂') := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = ρ₁' * PW * ρ₂' := by rw [hρ₁_PK₁, Matrix.zero_mul, hPK₂_ρ₂, Matrix.mul_zero, add_zero,
            add_zero]
  have hprod_eq' : ρ₂' * ρ₁' = ρ₂' * PW * ρ₁' := by
    have h1 : (1 : Matrix κ κ ℂ) = PW + PK₁ + PK₂ := by rw [hPW_eq]; abel
    calc ρ₂' * ρ₁' = ρ₂' * (PW + PK₁ + PK₂) * ρ₁' := by rw [← h1, Matrix.mul_one]
      _ = ρ₂' * PW * ρ₁' + ρ₂' * (PK₁ * ρ₁') + (ρ₂' * PK₂) * ρ₁' := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = ρ₂' * PW * ρ₁' := by rw [hPK₁_ρ₁, Matrix.mul_zero, hρ₂_PK₂, Matrix.zero_mul, add_zero,
            add_zero]
  let A_W := VWᴴ * ρ₁' * VW
  let B_W := VWᴴ * ρ₂' * VW
  have hcomm_W : Commute A_W B_W := by
    by_cases hW0 : Module.finrank ℂ W = 0
    · ext i; exact Fin.elim0 (hW0 ▸ i)
    · have : Nonempty (Fin (Module.finrank ℂ W)) :=
        Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hW0)
      have hAW_pd : A_W.PosDef := by
        rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
        refine ⟨hρ₁'.posSemidef.conjTranspose_mul_mul_same VW, fun u v huv => sub_eq_zero.mp ?_⟩
        have h0 : A_W *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        have hq : star (VW *ᵥ (u - v)) ⬝ᵥ (ρ₁' *ᵥ (VW *ᵥ (u - v))) = 0 := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          change star (u - v) ⬝ᵥ (A_W *ᵥ (u - v)) = 0
          rw [h0, dotProduct_zero]
        have hker1 : WithLp.toLp 2 (VW *ᵥ (u - v)) ∈ K₁ :=
          hρ₁'.posSemidef.dotProduct_mulVec_zero_iff.mp hq
        have hmemW : WithLp.toLp 2 (VW *ᵥ (u - v)) ∈ W := by
          have : VW *ᵥ (u - v) = PW *ᵥ (VW *ᵥ (u - v)) := by
            dsimp only [PW]
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc VW VWᴴ VW, hVW', Matrix.mul_one]
          rw [this]; exact subspaceProj_mulVec_mem W _
        have hzero : WithLp.toLp 2 (VW *ᵥ (u - v)) = 0 :=
          inner_self_eq_zero.mp
            (Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_left hker1) hmemW)
        have hzero' : VW *ᵥ (u - v) = 0 := congrArg WithLp.ofLp hzero
        calc u - v = (VWᴴ * VW) *ᵥ (u - v) := by rw [hVW', Matrix.one_mulVec]
          _ = VWᴴ *ᵥ (VW *ᵥ (u - v)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hzero', Matrix.mulVec_zero]
      have hBW_pd : B_W.PosDef := by
        rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
        refine ⟨hρ₂'.posSemidef.conjTranspose_mul_mul_same VW, fun u v huv => sub_eq_zero.mp ?_⟩
        have h0 : B_W *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        have hq : star (VW *ᵥ (u - v)) ⬝ᵥ (ρ₂' *ᵥ (VW *ᵥ (u - v))) = 0 := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          change star (u - v) ⬝ᵥ (B_W *ᵥ (u - v)) = 0
          rw [h0, dotProduct_zero]
        have hker2 : WithLp.toLp 2 (VW *ᵥ (u - v)) ∈ K₂ :=
          hρ₂'.posSemidef.dotProduct_mulVec_zero_iff.mp hq
        have hmemW : WithLp.toLp 2 (VW *ᵥ (u - v)) ∈ W := by
          have : VW *ᵥ (u - v) = PW *ᵥ (VW *ᵥ (u - v)) := by
            dsimp only [PW]
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc VW VWᴴ VW, hVW', Matrix.mul_one]
          rw [this]; exact subspaceProj_mulVec_mem W _
        have hzero : WithLp.toLp 2 (VW *ᵥ (u - v)) = 0 :=
          inner_self_eq_zero.mp
            (Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_right hker2) hmemW)
        have hzero' : VW *ᵥ (u - v) = 0 := congrArg WithLp.ofLp hzero
        calc u - v = (VWᴴ * VW) *ᵥ (u - v) := by rw [hVW', Matrix.one_mulVec]
          _ = VWᴴ *ᵥ (VW *ᵥ (u - v)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hzero', Matrix.mulVec_zero]
      -- Build pairwise-commuting Bayes operators `Λ_W(p)` on `W`
      let ρ2pt : ℝ → Matrix κ κ ℂ := fun θ => if θ = θ₁ then ρ₁' else ρ₂'
      have hρ2_all : ∀ θ ∈ Θ, IsDensityMatrix (ρ2pt θ) := fun θ _ => by
        dsimp only [ρ2pt]; split_ifs <;> assumption
      have hbayes : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
          ∃ est : A → ℝ,
            (∀ a, opLambda M' est * M'.effect a = (est a : ℂ) • M'.effect a) ∧
            anticommutator (opLambda M' est) (p • ρ₁' + (1 - p) • ρ₂') =
              (2 : ℂ) • ((p * θ₁) • ρ₁' + ((1 - p) * θ₂) • ρ₂') := by
        intro p hp
        let μ := twoPointPrior θ₁ θ₂ p
        have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointPrior θ₁ θ₂ hp
        have hμΘ : μ Θᶜ = 0 := twoPointPrior_compl_eq_zero h1 h2
        have hρ2pt₁ : ρ2pt θ₁ = ρ₁' := by simp [ρ2pt]
        have hρ2pt₂ : ρ2pt θ₂ = ρ₂' := by simp [ρ2pt, Ne.symm hne]
        have havg_eq : avgState ρ2pt μ = p • ρ₁' + (1 - p) • ρ₂' := by
          rw [avgState_twoPointPrior ρ2pt θ₁ θ₂ hp, hρ2pt₁, hρ2pt₂]
        have havgW_eq : avgWeightedState ρ2pt μ = (p * θ₁) • ρ₁' + ((1 - p) * θ₂) • ρ₂' := by
          rw [avgWeightedState_twoPointPrior ρ2pt θ₁ θ₂ hp, hρ2pt₁, hρ2pt₂]
        have havg_pd : (avgState ρ2pt μ).PosDef := by
          rw [havg_eq, Matrix.posDef_iff_posSemidef_and_mulVec_injective]
          refine ⟨(hρ₁'.posSemidef.smul hp.1.le).add (hρ₂'.posSemidef.smul (sub_pos.mpr hp.2).le),
            fun u v huv => sub_eq_zero.mp ?_⟩
          have h0 : (p • ρ₁' + (1 - p) • ρ₂') *ᵥ (u - v) = 0 := by
            rw [Matrix.mulVec_sub, huv, sub_self]
          have hsum_eq : p • ρ₁' + (1 - p) • ρ₂' =
              ∑ b : Bool, (bif b then 1 - p else p) • (bif b then ρ₂' else ρ₁') := by
            simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
            rw [add_comm]
          rw [hsum_eq] at h0
          have hall := (Matrix.mulVec_sum_smul_eq_zero_iff Finset.univ
            (fun b : Bool => bif b then 1 - p else p)
            (fun b : Bool => bif b then ρ₂' else ρ₁')
            (fun b _ => by cases b <;> [exact hp.1.le; exact (sub_pos.mpr hp.2).le])
            (fun b _ => by
              cases b
              · exact hρ₁'.posSemidef
              · exact hρ₂'.posSemidef) (u - v)).mp h0
          exact hjoint (u - v)
            (hall false (Finset.mem_univ _) hp.1.ne')
            (hall true (Finset.mem_univ _) (sub_pos.mpr hp.2).ne')
        have hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ2pt θ i j) μ := fun i j =>
          (integrable_twoPointPrior θ₁ θ₂ _).aestronglyMeasurable
        have hθ2 : Integrable (fun θ : ℝ => θ ^ 2) μ := integrable_twoPointPrior θ₁ θ₂ _
        obtain ⟨Λstar, ⟨hΛstar_H, hΛstar_eq⟩, _⟩ :=
          existsUnique_hermitian_anticommutator_eq havg_pd
            (avgWeightedState_isHermitian hμΘ hρ2_all)
        have hstar_bayes : IsBayesMeasurement ρ2pt Θ leastSquaresLoss μ
            (basisPOVM hΛstar_H.eigenvectorBasis) := by
          rw [isBayesMeasurement_iff_spectral_and_anticommutator hΘ hμΘ hρ2_all hmeas hθ2 havg_pd]
          refine ⟨Λstar, hΛstar_H, hΛstar_eq, hΛstar_H.eigenvalues, fun k => ?_⟩
          ext i j
          have hmv : Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp =
              (hΛstar_H.eigenvalues k : ℂ) • (hΛstar_H.eigenvectorBasis k).ofLp :=
            hΛstar_H.mulVec_eigenvectorBasis k
          simp only [basisPOVM_effect, Matrix.mul_apply, pureState_apply, Matrix.smul_apply,
            smul_eq_mul]
          have hsum : ∑ x, Λstar i x * ((hΛstar_H.eigenvectorBasis k).ofLp x *
              star ((hΛstar_H.eigenvectorBasis k).ofLp j)) =
              (Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp) i *
                star ((hΛstar_H.eigenvectorBasis k).ofLp j) := by
            simp only [mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum, hmv, Pi.smul_apply, smul_eq_mul, mul_assoc]
        obtain ⟨estStar, hpairStar⟩ := hstar_bayes
        obtain ⟨est, hest_mem, hle1, hle2⟩ := hopt (basisPOVM hΛstar_H.eigenvectorBasis) estStar
          hpairStar.1
        have hM_pair : IsBayesPair ρ2pt Θ leastSquaresLoss μ M' est := by
          refine ⟨hest_mem, fun m G estG hG => ?_⟩
          have hle_star : quantumBayesRisk ρ2pt leastSquaresLoss μ M' est ≤
              quantumBayesRisk ρ2pt leastSquaresLoss μ (basisPOVM hΛstar_H.eigenvectorBasis)
                estStar := by
            simp only [quantumBayesRisk_eq_integral, μ, integral_twoPointPrior θ₁ θ₂ hp,
              smul_eq_mul,
              quantumRisk_eq_sum, leastSquaresLoss_real, hρ2pt₁, hρ2pt₂]
            nlinarith [hp.1, sub_pos.mpr hp.2]
          exact hle_star.trans (hpairStar.2 m G estG hG)
        obtain ⟨_, heig, hanti⟩ :=
          (isBayesPair_iff_spectral_and_anticommutator hΘ hμΘ hρ2_all hmeas hθ2 havg_pd M' est).mp
            hM_pair
        rw [havg_eq, havgW_eq] at hanti
        exact ⟨est, heig, hanti⟩
      -- Every `M'.effect a` commutes with `PW`
      have hMe_comm_PW : ∀ a : A, Commute (M'.effect a) PW := by
        intro a
        have h1 : Commute (M'.effect a) PK₁ := by
          by_cases ha : M'.densityProb ρ₁' a = 0
          · have hm := hstep₁.2.1 a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
            have hm' := congrArg Matrix.conjTranspose hm
            rw [Matrix.conjTranspose_mul, hPK₁_H.eq, (M'.posSemidef a).isHermitian.eq] at hm'
            rw [Commute, SemiconjBy, hm', hm]
          · have hm := hstep₁.2.2.1 a (by simp [ha])
            have h0 : PK₁ * M'.effect a = 0 := by
              have h : (1 - PK₁) * M'.effect a = M'.effect a := hm
              rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at h
              exact h
            have h0' := congrArg Matrix.conjTranspose h0
            rw [Matrix.conjTranspose_mul, hPK₁_H.eq, (M'.posSemidef a).isHermitian.eq,
              Matrix.conjTranspose_zero] at h0'
            rw [Commute, SemiconjBy, h0', h0]
        have h2 : Commute (M'.effect a) PK₂ := by
          by_cases ha : M'.densityProb ρ₂' a = 0
          · have hm := hstep₂.2.1 a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
            have hm' := congrArg Matrix.conjTranspose hm
            rw [Matrix.conjTranspose_mul, hPK₂_H.eq, (M'.posSemidef a).isHermitian.eq] at hm'
            rw [Commute, SemiconjBy, hm', hm]
          · have hm := hstep₂.2.2.1 a (by simp [ha])
            have h0 : PK₂ * M'.effect a = 0 := by
              have h : (1 - PK₂) * M'.effect a = M'.effect a := hm
              rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at h
              exact h
            have h0' := congrArg Matrix.conjTranspose h0
            rw [Matrix.conjTranspose_mul, hPK₂_H.eq, (M'.posSemidef a).isHermitian.eq,
              Matrix.conjTranspose_zero] at h0'
            rw [Commute, SemiconjBy, h0', h0]
        rw [hPW_eq]
        exact ((Commute.one_right _).sub_right h1).sub_right h2
      let estFam : ℝ → A → ℝ := fun p =>
        if hp : p ∈ Set.Ioo (0 : ℝ) 1 then (hbayes p hp).choose else fun _ => 0
      let ΛW : ℝ → Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
        fun p => VWᴴ * opLambda M' (estFam p) * VW
      have hΛ_comm_PW : ∀ p, Commute (opLambda M' (estFam p)) PW := fun p => by
        rw [Commute, SemiconjBy, opLambda_eq_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, (hMe_comm_PW a).eq]
      have hcomm_ΛW : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
          Commute (ΛW p) (ΛW q) := by
        intro p hp q hq
        have hp_eig : ∀ a, opLambda M' (estFam p) * M'.effect a =
            (estFam p a : ℂ) • M'.effect a := by
          dsimp only [estFam]
          rw [dite_eq_left hp]
          exact (hbayes p hp).choose_spec.1
        have hq_eig : ∀ a, opLambda M' (estFam q) * M'.effect a =
            (estFam q a : ℂ) • M'.effect a := by
          dsimp only [estFam]
          rw [dite_eq_left hq]
          exact (hbayes q hq).choose_spec.1
        have hcomm_pq : opLambda M' (estFam p) * opLambda M' (estFam q) =
            opLambda M' (estFam q) * opLambda M' (estFam p) := by
          calc
            opLambda M' (estFam p) * opLambda M' (estFam q)
                = ∑ a, opLambda M' (estFam p) * ((estFam q a : ℂ) • M'.effect a) := by
                    rw [← Finset.mul_sum]; rfl
            _ = ∑ a, ((estFam q a : ℂ) * (estFam p a : ℂ)) • M'.effect a := by
                    refine Finset.sum_congr rfl fun a _ => by
                      rw [Matrix.mul_smul, hp_eig a, smul_smul]
            _ = ∑ a, ((estFam p a : ℂ) * (estFam q a : ℂ)) • M'.effect a := by
                    refine Finset.sum_congr rfl fun a _ => by rw [mul_comm]
            _ = ∑ a, opLambda M' (estFam q) * ((estFam p a : ℂ) • M'.effect a) := by
                    refine Finset.sum_congr rfl fun a _ => by
                      rw [Matrix.mul_smul, hq_eig a, smul_smul]
            _ = opLambda M' (estFam q) * opLambda M' (estFam p) := by
                    rw [← Finset.mul_sum]; rfl
        rw [Commute, SemiconjBy]
        dsimp only [ΛW]
        calc
          VWᴴ * opLambda M' (estFam p) * VW * (VWᴴ * opLambda M' (estFam q) * VW)
              = VWᴴ * (opLambda M' (estFam p) * PW * opLambda M' (estFam q)) * VW := by
                  simp only [PW, Matrix.mul_assoc]
          _ = VWᴴ * (PW * (opLambda M' (estFam p) * opLambda M' (estFam q))) * VW := by
                  rw [(hΛ_comm_PW p).eq]; simp only [Matrix.mul_assoc]
          _ = VWᴴ * (PW * (opLambda M' (estFam q) * opLambda M' (estFam p))) * VW := by
                  rw [hcomm_pq]
          _ = VWᴴ * (opLambda M' (estFam q) * PW * opLambda M' (estFam p)) * VW := by
                  rw [← Matrix.mul_assoc PW, ← (hΛ_comm_PW q).eq]
          _ = VWᴴ * opLambda M' (estFam q) * VW * (VWᴴ * opLambda M' (estFam p) * VW) := by
                  simp only [PW, Matrix.mul_assoc]
      have heq_ΛW : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
          anticommutator (ΛW p) (p • A_W + (1 - p) • B_W) =
            (2 : ℂ) • ((p * θ₁) • A_W + ((1 - p) * θ₂) • B_W) := by
        intro p hp
        have hanti : anticommutator (opLambda M' (estFam p)) (p • ρ₁' + (1 - p) • ρ₂') =
            (2 : ℂ) • ((p * θ₁) • ρ₁' + ((1 - p) * θ₂) • ρ₂') := by
          dsimp only [estFam]
          rw [dite_eq_left hp]
          exact (hbayes p hp).choose_spec.2
        have hconj := congrArg (fun X => VWᴴ * X * VW) hanti
        have hmix_comm : Commute (p • ρ₁' + (1 - p) • ρ₂') PW := by
          have hsmC (c : ℝ) (X : Matrix κ κ ℂ) : c • X = (c : ℂ) • X := by
            ext r c'; simp [Complex.real_smul]
          rw [hsmC, hsmC]
          exact (hρ₁_PW.smul_left _).add_left (hρ₂_PW.smul_left _)
        have hVW_PW : VWᴴ * PW = VWᴴ := by
          dsimp only [PW]; rw [← Matrix.mul_assoc, hVW', Matrix.one_mul]
        have h1 : VWᴴ * (opLambda M' (estFam p) * (p • ρ₁' + (1 - p) • ρ₂')) * VW =
            ΛW p * (p • A_W + (1 - p) • B_W) := by
          dsimp only [ΛW, A_W, B_W]
          have hmix : p • (VWᴴ * ρ₁' * VW) + (1 - p) • (VWᴴ * ρ₂' * VW) =
              VWᴴ * (p • ρ₁' + (1 - p) • ρ₂') * VW := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hmix]
          calc
            VWᴴ * (opLambda M' (estFam p) * (p • ρ₁' + (1 - p) • ρ₂')) * VW
                = (VWᴴ * PW) * (opLambda M' (estFam p) * (p • ρ₁' + (1 - p) • ρ₂')) * VW := by
                    rw [hVW_PW]
            _ = VWᴴ * (opLambda M' (estFam p) * PW * (p • ρ₁' + (1 - p) • ρ₂')) * VW := by
                    rw [(hΛ_comm_PW p).eq]; simp only [Matrix.mul_assoc]
            _ = VWᴴ * opLambda M' (estFam p) * VW * (VWᴴ * (p • ρ₁' + (1 - p) • ρ₂') * VW) := by
                    simp only [PW, Matrix.mul_assoc]
        have h2 : VWᴴ * ((p • ρ₁' + (1 - p) • ρ₂') * opLambda M' (estFam p)) * VW =
            (p • A_W + (1 - p) • B_W) * ΛW p := by
          dsimp only [ΛW, A_W, B_W]
          have hmix : p • (VWᴴ * ρ₁' * VW) + (1 - p) • (VWᴴ * ρ₂' * VW) =
              VWᴴ * (p • ρ₁' + (1 - p) • ρ₂') * VW := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hmix]
          calc
            VWᴴ * ((p • ρ₁' + (1 - p) • ρ₂') * opLambda M' (estFam p)) * VW
                = (VWᴴ * PW) * ((p • ρ₁' + (1 - p) • ρ₂') * opLambda M' (estFam p)) * VW := by
                    rw [hVW_PW]
            _ = VWᴴ * ((p • ρ₁' + (1 - p) • ρ₂') * PW * opLambda M' (estFam p)) * VW := by
                    rw [hmix_comm.eq]; simp only [Matrix.mul_assoc]
            _ = VWᴴ * (p • ρ₁' + (1 - p) • ρ₂') * VW * (VWᴴ * opLambda M' (estFam p) * VW) := by
                    simp only [PW, Matrix.mul_assoc]
        rw [anticommutator_eq_add, ← h1, ← h2]
        calc
          VWᴴ * (opLambda M' (estFam p) * (p • ρ₁' + (1 - p) • ρ₂')) * VW +
              VWᴴ * ((p • ρ₁' + (1 - p) • ρ₂') * opLambda M' (estFam p)) * VW
              = VWᴴ * anticommutator (opLambda M' (estFam p)) (p • ρ₁' + (1 - p) • ρ₂') * VW := by
                  simp only [anticommutator_eq_add, Matrix.mul_add, Matrix.add_mul]
          _ = VWᴴ * ((2 : ℂ) • ((p * θ₁) • ρ₁' + ((1 - p) * θ₂) • ρ₂')) * VW := hconj
          _ = (2 : ℂ) • ((p * θ₁) • A_W + ((1 - p) * θ₂) • B_W) := by
                  simp only [A_W, B_W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
                    Matrix.smul_mul]
      obtain ⟨Γ, Γ', _, _, hdiag, hΓ1, hΓ2⟩ :=
        exists_simultaneouslyDiag_anticommutator_of_family hAW_pd hBW_pd hne ΛW hcomm_ΛW heq_ΛW
      exact (commute_of_simultaneouslyDiag_anticommutator hBW_pd hAW_pd hdiag hΓ1 hΓ2).symm
  -- Lift `Commute A_W B_W` back to `Commute ρ₁' ρ₂'`
  have hPW2 : PW * PW = PW := by
    dsimp only [PW]
    calc VW * VWᴴ * (VW * VWᴴ) = VW * (VWᴴ * VW) * VWᴴ := by simp only [Matrix.mul_assoc]
      _ = VW * VWᴴ := by rw [hVW', Matrix.mul_one]
  have h1p : ρ₁' * PW = PW * ρ₁' * PW := by
    calc ρ₁' * PW = ρ₁' * (PW * PW) := by rw [hPW2]
      _ = (ρ₁' * PW) * PW := by rw [← Matrix.mul_assoc]
      _ = PW * ρ₁' * PW := by rw [hρ₁_PW.eq]
  have h2p : PW * ρ₂' = PW * ρ₂' * PW := by
    calc PW * ρ₂' = (PW * PW) * ρ₂' := by rw [hPW2]
      _ = PW * (PW * ρ₂') := by rw [Matrix.mul_assoc]
      _ = PW * (ρ₂' * PW) := by rw [← hρ₂_PW.eq]
      _ = PW * ρ₂' * PW := by rw [← Matrix.mul_assoc]
  have h2p' : ρ₂' * PW = PW * ρ₂' * PW := by
    calc ρ₂' * PW = ρ₂' * (PW * PW) := by rw [hPW2]
      _ = (ρ₂' * PW) * PW := by rw [← Matrix.mul_assoc]
      _ = PW * ρ₂' * PW := by rw [hρ₂_PW.eq]
  have h1p' : PW * ρ₁' = PW * ρ₁' * PW := by
    calc PW * ρ₁' = (PW * PW) * ρ₁' := by rw [hPW2]
      _ = PW * (PW * ρ₁') := by rw [Matrix.mul_assoc]
      _ = PW * (ρ₁' * PW) := by rw [← hρ₁_PW.eq]
      _ = PW * ρ₁' * PW := by rw [← Matrix.mul_assoc]
  rw [Commute, SemiconjBy, hprod_eq, hprod_eq']
  calc
    ρ₁' * PW * ρ₂' = (ρ₁' * PW) * (PW * ρ₂') := by
          calc ρ₁' * PW * ρ₂' = ρ₁' * (PW * PW) * ρ₂' := by rw [hPW2]
            _ = (ρ₁' * PW) * (PW * ρ₂') := by simp only [Matrix.mul_assoc]
    _ = (PW * ρ₁' * PW) * (PW * ρ₂' * PW) := by rw [← h1p, ← h2p]
    _ = VW * (A_W * B_W) * VWᴴ := by
          dsimp only [PW, A_W, B_W]
          calc VW * VWᴴ * ρ₁' * (VW * VWᴴ) * (VW * VWᴴ * ρ₂' * (VW * VWᴴ))
              = VW * (VWᴴ * ρ₁' * VW * ((VWᴴ * VW) * (VWᴴ * ρ₂' * VW))) * VWᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = VW * (VWᴴ * ρ₁' * VW * (VWᴴ * ρ₂' * VW)) * VWᴴ := by
                  rw [hVW', Matrix.one_mul]
    _ = VW * (B_W * A_W) * VWᴴ := by rw [hcomm_W.eq]
    _ = (PW * ρ₂' * PW) * (PW * ρ₁' * PW) := by
          dsimp only [PW, A_W, B_W]
          calc VW * (VWᴴ * ρ₂' * VW * (VWᴴ * ρ₁' * VW)) * VWᴴ
              = VW * (VWᴴ * ρ₂' * VW * ((VWᴴ * VW) * (VWᴴ * ρ₁' * VW))) * VWᴴ := by
                  rw [hVW', Matrix.one_mul]
            _ = VW * VWᴴ * ρ₂' * (VW * VWᴴ) * (VW * VWᴴ * ρ₁' * (VW * VWᴴ)) := by
                  simp only [Matrix.mul_assoc]
    _ = (ρ₂' * PW) * (PW * ρ₁') := by rw [← h2p', ← h1p']
    _ = ρ₂' * PW * ρ₁' := by
          calc (ρ₂' * PW) * (PW * ρ₁') = ρ₂' * (PW * PW) * ρ₁' := by simp only [Matrix.mul_assoc]
            _ = ρ₂' * PW * ρ₁' := by rw [hPW2]

/-- **Lemma B.5 (`lem:states_commute`)**: for any single-parameter state `ρ` on a convex `Θ ⊆ ℝ`
admitting an optimal measurement `M` under least-squares loss, `ρ(θ₁)` and `ρ(θ₂)` commute for all
`θ₁, θ₂ ∈ Θ` regardless of rank. -/
theorem states_commute_of_optimal_single_param {A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ}
    (hΘ : Convex ℝ Θ) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {M : POVM A ι} (hM : IsOptimalMeasurement ρ Θ leastSquaresLoss M)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ) :
    Commute (ρ θ₁) (ρ θ₂) := by
  by_cases hne : θ₁ = θ₂
  · subst hne; exact Commute.refl _
  classical
  -- Step 1: Restrict to `U⊥` where `U = ker(ρ₁) ∩ ker(ρ₂)`
  let U : Submodule ℂ (EuclideanSpace ℂ ι) := matKer (ρ θ₁) ⊓ matKer (ρ θ₂)
  let V : Matrix ι (Fin (Module.finrank ℂ (Uᗮ : Submodule ℂ (EuclideanSpace ℂ ι)))) ℂ :=
    subspaceIsometry (Uᗮ : Submodule ℂ (EuclideanSpace ℂ ι))
  have hVV' : Vᴴ * V = 1 := subspaceIsometry_conjTranspose_mul _
  have hρ₁_proj : ρ θ₁ * (V * Vᴴ) = ρ θ₁ :=
    mul_subspaceProj_of_ker_eq_zero (by
      rw [Submodule.orthogonal_orthogonal]; exact inf_le_left)
  have hρ₂_proj : ρ θ₂ * (V * Vᴴ) = ρ θ₂ :=
    mul_subspaceProj_of_ker_eq_zero (by
      rw [Submodule.orthogonal_orthogonal]; exact inf_le_right)
  have hproj_ρ₁ : (V * Vᴴ) * ρ θ₁ = ρ θ₁ := by
    have := congrArg Matrix.conjTranspose hρ₁_proj
    rwa [Matrix.conjTranspose_mul, (posSemidef_self_mul_conjTranspose V).isHermitian.eq,
      (hρ θ₁ h1).posSemidef.isHermitian.eq] at this
  have hproj_ρ₂ : (V * Vᴴ) * ρ θ₂ = ρ θ₂ := by
    have := congrArg Matrix.conjTranspose hρ₂_proj
    rwa [Matrix.conjTranspose_mul, (posSemidef_self_mul_conjTranspose V).isHermitian.eq,
      (hρ θ₂ h2).posSemidef.isHermitian.eq] at this
  let ρ₁' := Vᴴ * ρ θ₁ * V
  let ρ₂' := Vᴴ * ρ θ₂ * V
  have hrec₁ : V * ρ₁' * Vᴴ = ρ θ₁ := by
    dsimp only [ρ₁']
    calc V * (Vᴴ * ρ θ₁ * V) * Vᴴ = (V * Vᴴ) * (ρ θ₁ * (V * Vᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = ρ θ₁ := by rw [hρ₁_proj, hproj_ρ₁]
  have hrec₂ : V * ρ₂' * Vᴴ = ρ θ₂ := by
    dsimp only [ρ₂']
    calc V * (Vᴴ * ρ θ₂ * V) * Vᴴ = (V * Vᴴ) * (ρ θ₂ * (V * Vᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = ρ θ₂ := by rw [hρ₂_proj, hproj_ρ₂]
  have hρ₁' : IsDensityMatrix ρ₁' :=
    { posSemidef := (hρ θ₁ h1).posSemidef.conjTranspose_mul_mul_same V
      trace_eq_one := by
        rw [show ρ₁' = Vᴴ * ρ θ₁ * V from rfl, Matrix.trace_mul_comm (Vᴴ * ρ θ₁),
          ← Matrix.mul_assoc, hproj_ρ₁, (hρ θ₁ h1).trace_eq_one] }
  have hρ₂' : IsDensityMatrix ρ₂' :=
    { posSemidef := (hρ θ₂ h2).posSemidef.conjTranspose_mul_mul_same V
      trace_eq_one := by
        rw [show ρ₂' = Vᴴ * ρ θ₂ * V from rfl, Matrix.trace_mul_comm (Vᴴ * ρ θ₂),
          ← Matrix.mul_assoc, hproj_ρ₂, (hρ θ₂ h2).trace_eq_one] }
  have hjoint : ∀ v, ρ₁' *ᵥ v = 0 → ρ₂' *ᵥ v = 0 → v = 0 := by
    intro v hv1 hv2
    have hV1 : ρ θ₁ *ᵥ (V *ᵥ v) = 0 := by
      have : V *ᵥ (ρ₁' *ᵥ v) = 0 := by rw [hv1, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec] at this
      have hmat : V * ρ₁' = ρ θ₁ * V := by
        dsimp only [ρ₁']
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hproj_ρ₁]
      rwa [hmat, ← Matrix.mulVec_mulVec] at this
    have hV2 : ρ θ₂ *ᵥ (V *ᵥ v) = 0 := by
      have : V *ᵥ (ρ₂' *ᵥ v) = 0 := by rw [hv2, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec] at this
      have hmat : V * ρ₂' = ρ θ₂ * V := by
        dsimp only [ρ₂']
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hproj_ρ₂]
      rwa [hmat, ← Matrix.mulVec_mulVec] at this
    have hmemU : WithLp.toLp 2 (V *ᵥ v) ∈ U := ⟨hV1, hV2⟩
    have hmemUp : WithLp.toLp 2 (V *ᵥ v) ∈ (Uᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) := by
      have : V *ᵥ v = (V * Vᴴ) *ᵥ (V *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc V Vᴴ V, hVV', Matrix.mul_one]
      rw [this]
      exact subspaceProj_mulVec_mem _ _
    have hVv0 : WithLp.toLp 2 (V *ᵥ v) = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmemU hmemUp)
    have hVv0' : V *ᵥ v = 0 := congrArg WithLp.ofLp hVv0
    calc v = (Vᴴ * V) *ᵥ v := by rw [hVV', Matrix.one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVv0', Matrix.mulVec_zero]
  let M' : POVM A (Fin (Module.finrank ℂ (Uᗮ : Submodule ℂ (EuclideanSpace ℂ ι)))) :=
    { effect := fun a => Vᴴ * M.effect a * V
      posSemidef := fun a => (M.posSemidef a).conjTranspose_mul_mul_same V
      sum_effect := by
        have hsum : ∑ a : A, Vᴴ * M.effect a * V = Vᴴ * (∑ a : A, M.effect a) * V := by
          induction (Finset.univ : Finset A) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              simp only [Finset.sum_insert ha, Matrix.mul_add, Matrix.add_mul, ih]
        rw [hsum, M.sum_effect, Matrix.mul_one, hVV'] }
  have hM'_prob₁ : ∀ a, M'.densityProb ρ₁' a = M.densityProb (ρ θ₁) a := fun a => by
    simp only [POVM.densityProb, M']
    congr 1
    calc
      (Vᴴ * M.effect a * V * ρ₁').trace = (Vᴴ * (M.effect a * (V * ρ₁'))).trace := by
        simp only [Matrix.mul_assoc]
      _ = (M.effect a * (V * ρ₁') * Vᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (M.effect a * (V * ρ₁' * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (M.effect a * ρ θ₁).trace := by rw [hrec₁]
  have hM'_prob₂ : ∀ a, M'.densityProb ρ₂' a = M.densityProb (ρ θ₂) a := fun a => by
    simp only [POVM.densityProb, M']
    congr 1
    calc
      (Vᴴ * M.effect a * V * ρ₂').trace = (Vᴴ * (M.effect a * (V * ρ₂'))).trace := by
        simp only [Matrix.mul_assoc]
      _ = (M.effect a * (V * ρ₂') * Vᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (M.effect a * (V * ρ₂' * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (M.effect a * ρ θ₂).trace := by rw [hrec₂]
  have hopt : ∀ {B : Type} [Fintype B] (F : POVM B _) (estF : B → ℝ), (∀ b, estF b ∈ Θ) →
      ∃ estM : A → ℝ, (∀ a, estM a ∈ Θ) ∧
        (∑ a, M'.densityProb ρ₁' a * (estM a - θ₁) ^ 2 ≤
          ∑ b, F.densityProb ρ₁' b * (estF b - θ₁) ^ 2) ∧
        (∑ a, M'.densityProb ρ₂' a * (estM a - θ₂) ^ 2 ≤
          ∑ b, F.densityProb ρ₂' b * (estF b - θ₂) ^ 2) := by
    intro B _ F estF hF
    let F_lift : POVM (Option B) ι :=
      { effect := fun o => match o with
          | some b => V * F.effect b * Vᴴ
          | none => 1 - V * Vᴴ
        posSemidef := fun o => by
          cases o with
          | none => exact posSemidef_one_sub_subspaceProj _
          | some b => exact (F.posSemidef b).mul_mul_conjTranspose_same V
        sum_effect := by
          rw [Fintype.sum_option]
          change (1 - V * Vᴴ) + ∑ b : B, V * F.effect b * Vᴴ = 1
          have hsum : ∑ b : B, V * F.effect b * Vᴴ = V * (∑ b : B, F.effect b) * Vᴴ := by
            induction (Finset.univ : Finset B) using Finset.induction_on with
            | empty => simp
            | insert b s hb ih =>
                simp only [Finset.sum_insert hb, Matrix.mul_add, Matrix.add_mul, ih]
          rw [hsum, F.sum_effect, Matrix.mul_one]
          abel }
    let estLift : Option B → ℝ := fun o => o.elim θ₁ estF
    have hestLift_mem : ∀ o, estLift o ∈ Θ := fun o => by
      cases o with
      | none => exact h1
      | some b => exact hF b
    obtain ⟨estM, hM_mem, hle⟩ := hM.atLeastAsGood F_lift estLift hestLift_mem
    have hnone_prob (j : Bool) :
        F_lift.densityProb (bif j then ρ θ₂ else ρ θ₁) none = 0 := by
      cases j
      · simp only [Bool.cond_false, POVM.densityProb, F_lift, Matrix.sub_mul, Matrix.one_mul,
          hproj_ρ₁, sub_self, Matrix.trace_zero, Complex.zero_re]
      · simp only [Bool.cond_true, POVM.densityProb, F_lift, Matrix.sub_mul, Matrix.one_mul,
          hproj_ρ₂, sub_self, Matrix.trace_zero, Complex.zero_re]
    have hsome_prob₁ (b : B) : F_lift.densityProb (ρ θ₁) (some b) = F.densityProb ρ₁' b := by
      simp only [POVM.densityProb, F_lift, ρ₁']
      congr 1
      calc
        (V * F.effect b * Vᴴ * ρ θ₁).trace = (V * (F.effect b * (Vᴴ * ρ θ₁))).trace := by
          simp only [Matrix.mul_assoc]
        _ = (F.effect b * (Vᴴ * ρ θ₁) * V).trace := Matrix.trace_mul_comm _ _
        _ = (F.effect b * (Vᴴ * ρ θ₁ * V)).trace := by simp only [Matrix.mul_assoc]
    have hsome_prob₂ (b : B) : F_lift.densityProb (ρ θ₂) (some b) = F.densityProb ρ₂' b := by
      simp only [POVM.densityProb, F_lift, ρ₂']
      congr 1
      calc
        (V * F.effect b * Vᴴ * ρ θ₂).trace = (V * (F.effect b * (Vᴴ * ρ θ₂))).trace := by
          simp only [Matrix.mul_assoc]
        _ = (F.effect b * (Vᴴ * ρ θ₂) * V).trace := Matrix.trace_mul_comm _ _
        _ = (F.effect b * (Vᴴ * ρ θ₂ * V)).trace := by simp only [Matrix.mul_assoc]
    refine ⟨estM, hM_mem, ?_, ?_⟩
    · have h := hle θ₁ h1
      simp only [quantumRisk_eq_sum, leastSquaresLoss_real, Fintype.sum_option] at h
      have hn0 := hnone_prob false
      simp only [Bool.cond_false] at hn0
      simp only [hn0, zero_mul, zero_add, hsome_prob₁, estLift, Option.elim_some, ← hM'_prob₁] at h
      exact h
    · have h := hle θ₂ h2
      simp only [quantumRisk_eq_sum, leastSquaresLoss_real, Fintype.sum_option] at h
      have hn0 := hnone_prob true
      simp only [Bool.cond_true] at hn0
      simp only [hn0, zero_mul, zero_add, hsome_prob₂, estLift, Option.elim_some, ← hM'_prob₂] at h
      exact h
  have hcomm' : Commute ρ₁' ρ₂' :=
    commute_of_joint_ker_zero hΘ h1 h2 hne hρ₁' hρ₂' hjoint M' hopt
  -- Lift `Commute ρ₁' ρ₂'` back to `Commute (ρ θ₁) (ρ θ₂)`
  rw [Commute, SemiconjBy, ← hrec₁, ← hrec₂]
  calc
    V * ρ₁' * Vᴴ * (V * ρ₂' * Vᴴ) = V * (ρ₁' * (Vᴴ * V) * ρ₂') * Vᴴ := by
      simp only [Matrix.mul_assoc]
    _ = V * (ρ₁' * ρ₂') * Vᴴ := by rw [hVV', Matrix.mul_one]
    _ = V * (ρ₂' * ρ₁') * Vᴴ := by rw [hcomm'.eq]
    _ = V * (ρ₂' * (Vᴴ * V) * ρ₁') * Vᴴ := by rw [hVV', Matrix.mul_one]
    _ = V * ρ₂' * Vᴴ * (V * ρ₁' * Vᴴ) := by simp only [Matrix.mul_assoc]

/-- Pairwise commuting density matrices on `Θ` form a classical parameterised state. -/
private theorem isClassical_of_pairwise_commute {E ι : Type*} [Fintype ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E}
    (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hcomm : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, Commute (ρ θ₁) (ρ θ₂)) :
    IsClassicalState ρ Θ := by
  classical
  rw [isClassicalState_iff_unitary_diagonal]
  let fam : Θ → Matrix ι ι ℂ := fun θ => ρ θ.1
  have hnorm : ∀ θ : Θ, IsStarNormal (fam θ) := fun θ =>
    isStarNormal_of_isHermitian (hρ θ.1 θ.2).posSemidef.isHermitian
  have hpair : Pairwise fun θ₁ θ₂ : Θ => Commute (fam θ₁) (fam θ₂) := fun θ₁ θ₂ _ =>
    hcomm θ₁.1 θ₁.2 θ₂.1 θ₂.2
  obtain ⟨U, hU, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal fam hnorm hpair
  let p : E → ι → ℝ := fun θ i => if hθ : θ ∈ Θ then (d ⟨θ, hθ⟩ i).re else 0
  refine ⟨U, hU, p, fun θ hθ => ?_⟩
  have hdiag : Uᴴ * ρ θ * U = diagonal (d ⟨θ, hθ⟩) := hd ⟨θ, hθ⟩
  have hpsd_d : (diagonal (d ⟨θ, hθ⟩)).PosSemidef := by
    rw [← hdiag]
    exact (hρ θ hθ).posSemidef.conjTranspose_mul_mul_same U
  have hreal_nn : ∀ i, 0 ≤ (d ⟨θ, hθ⟩ i).re ∧ ((d ⟨θ, hθ⟩ i).re : ℂ) = d ⟨θ, hθ⟩ i := fun i => by
    have h0 := (Matrix.posSemidef_diagonal_iff.mp hpsd_d) i
    rw [Complex.nonneg_iff] at h0
    exact ⟨h0.1, Complex.ext rfl h0.2⟩
  refine ⟨fun i => by simp [p, hθ, (hreal_nn i).1], ?_, ?_⟩
  · have htr : (diagonal (d ⟨θ, hθ⟩)).trace = 1 := by
      have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
      rw [← hdiag, Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm, Matrix.mul_assoc,
        hUU, Matrix.mul_one, (hρ θ hθ).trace_eq_one]
    have hre := congrArg Complex.re htr
    simp only [Matrix.trace_diagonal, Complex.re_sum, Complex.one_re] at hre
    simpa [p, hθ] using hre
  · rw [hdiag]
    congr 1; ext i; simp [p, hθ, (hreal_nn i).2]

/-- **Lemma B.6 (`lem:single_param_case`)**: if a single-parameter state `ρ` on a convex set
`Θ ⊆ ℝ` admits an optimal measurement under least-squares loss, then `ρ` is classical. -/
theorem isClassical_of_optimal_single_param {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ}
    (hΘ : Convex ℝ Θ) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {M : POVM A ι} (hM : IsOptimalMeasurement ρ Θ leastSquaresLoss M) :
    IsClassicalState ρ Θ :=
  isClassical_of_pairwise_commute hρ fun _ h1 _ h2 =>
    states_commute_of_optimal_single_param hΘ hρ hM h1 h2

/-- **Theorem 3.2 (`thm:converse_to_optimality`, positive form)**: if `ρ` is a parameterised state
on a convex parameter space `Θ ⊆ E` (in particular `Θ ⊆ ℝ^N`) admitting an optimal measurement `M`
under least-squares loss, then `ρ` must be classical. -/
theorem isClassical_of_optimal_leastSquares {E A ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E}
    (hΘ : Convex ℝ Θ) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {M : POVM A ι} (hM : IsOptimalMeasurement ρ Θ leastSquaresLoss M) :
    IsClassicalState ρ Θ := by
  refine isClassical_of_pairwise_commute hρ fun θ₁ h1 θ₂ h2 => ?_
  by_cases hne : θ₁ = θ₂
  · subst hne; exact Commute.refl _
  set d : ℝ := ‖θ₂ - θ₁‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let u : E := d⁻¹ • (θ₂ - θ₁)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, d, hd_pos.ne']
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let T : Set ℝ := Set.Icc 0 d
  let γ : ℝ → E := fun t => θ₁ + t • u
  have hγ_mem : ∀ t ∈ T, γ t ∈ Θ := fun t ht => by
    have hEq : γ t = (1 - t / d) • θ₁ + (t / d) • θ₂ := by
      simp only [γ, u, smul_smul, smul_sub, sub_smul, one_smul, div_eq_mul_inv]
      abel
    rw [hEq]
    have ht0 : 0 ≤ t / d := div_nonneg ht.1 hd_pos.le
    have ht1 : 0 ≤ 1 - t / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr ht.2)
    exact hΘ h1 h2 ht1 ht0 (by ring)
  have hγ_dist : ∀ s t : ℝ, ‖γ t - γ s‖ ^ 2 = (t - s) ^ 2 := fun s t => by
    have hdiff : γ t - γ s = (t - s) • u := by simp only [γ, sub_smul]; abel
    rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hproj_le : ∀ (x : E) (s : ℝ), s ∈ T →
      (max 0 (min d ⟪x - θ₁, u⟫) - s) ^ 2 ≤ ‖x - γ s‖ ^ 2 := by
    intro x s hs
    set c : ℝ := ⟪x - θ₁, u⟫
    set t : ℝ := max 0 (min d c)
    have horth : ⟪(x - θ₁) - c • u, u⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hu_inner, mul_one, sub_self]
    have hdecomp : x - γ s = ((x - θ₁) - c • u) + (c - s) • u := by
      simp only [γ, sub_smul]; abel
    have hpyth : ‖x - γ s‖ ^ 2 = ‖(x - θ₁) - c • u‖ ^ 2 + (c - s) ^ 2 := by
      rw [hdecomp, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hclamp : (t - s) ^ 2 ≤ (c - s) ^ 2 := by
      have hs0 : 0 ≤ s := hs.1
      have hsd : s ≤ d := hs.2
      by_cases hc0 : c < 0
      · have ht : t = 0 := by
          dsimp only [t]; rw [min_eq_right (by linarith), max_eq_left hc0.le]
        rw [ht]; nlinarith
      · push Not at hc0
        by_cases hcd : d < c
        · have ht : t = d := by
            dsimp only [t]; rw [min_eq_left hcd.le, max_eq_right hd_pos.le]
          rw [ht]; nlinarith
        · push Not at hcd
          have ht : t = c := by
            dsimp only [t]; rw [min_eq_right hcd, max_eq_right hc0]
          rw [ht]
    nlinarith [sq_nonneg ‖(x - θ₁) - c • u‖]
  have hM_1d : IsOptimalMeasurement (fun t => ρ (γ t)) T leastSquaresLoss M := by
    intro n F estF hF
    obtain ⟨estM, _, hle⟩ := hM n F (fun k => γ (estF k)) (fun k => hγ_mem (estF k) (hF k))
    let estT : A → ℝ := fun a => max 0 (min d ⟪estM a - θ₁, u⟫)
    have hestT_mem : ∀ a, estT a ∈ T := fun a =>
      ⟨le_max_left _ _, max_le hd_pos.le (min_le_left _ _)⟩
    refine ⟨estT, hestT_mem, fun s hs => ?_⟩
    have h1 := hle (γ s) (hγ_mem s hs)
    have hproj_risk : quantumRisk (fun t => ρ (γ t)) leastSquaresLoss M estT s ≤
        quantumRisk ρ leastSquaresLoss M estM (γ s) := by
      simp only [quantumRisk_eq_sum, leastSquaresLoss_eq_norm_sq]
      refine Finset.sum_le_sum fun a _ => ?_
      have hnn := M.densityProb_nonneg (hρ (γ s) (hγ_mem s hs)).posSemidef a
      have hsq := hproj_le (estM a) s hs
      have hreal : ‖estT a - s‖ ^ 2 = (estT a - s) ^ 2 := by simp
      rw [hreal]
      exact mul_le_mul_of_nonneg_left hsq hnn
    have hF_eq : quantumRisk ρ leastSquaresLoss F (fun k => γ (estF k)) (γ s) =
        quantumRisk (fun t => ρ (γ t)) leastSquaresLoss F estF s := by
      simp only [quantumRisk_eq_sum, leastSquaresLoss_eq_norm_sq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hγ_dist s (estF k)]
      simp
    exact hproj_risk.trans (h1.trans_eq hF_eq)
  have hcomm_0d := states_commute_of_optimal_single_param (convex_Icc 0 d)
    (fun t ht => hρ (γ t) (hγ_mem t ht)) hM_1d ⟨le_rfl, hd_pos.le⟩ ⟨hd_pos.le, le_rfl⟩
  have hγ0 : γ 0 = θ₁ := by simp [γ]
  have hγd : γ d = θ₂ := by
    simp only [γ, u, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    abel
  rwa [hγ0, hγd] at hcomm_0d

/-- **Theorem 3.2 (`thm:converse_to_optimality`, no-go form)**: unless `ρ` is classical on a convex
parameter space `Θ ⊆ E` (in particular `Θ ⊆ ℝ^N`), no finite-outcome optimal measurement exists
under least-squares loss. -/
theorem not_exists_optimal_of_not_classical {E A ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E}
    (hΘ : Convex ℝ Θ) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hnot : ¬ IsClassicalState ρ Θ) :
    ¬ ∃ M : POVM A ι, IsOptimalMeasurement ρ Θ leastSquaresLoss M :=
  fun ⟨_, hM⟩ => hnot (isClassical_of_optimal_leastSquares hΘ hρ hM)

end Papers.arxiv_2205_14142
