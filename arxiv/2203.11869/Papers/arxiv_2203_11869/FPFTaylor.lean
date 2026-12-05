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
public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.FPFConjugate

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fourth-Order Taylor Expansion of the FPF Conjugate

This module proves the uniform sixth-order approximation (`O((|y| + |Δt|)^6)`) of the partial
Fenchel conjugate `(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal` by its
explicit weight-`≤ 4` polynomial `fpfConjugatePoly4` plus the odd weight-5 correction
`fpfConjugateOdd5`, needed for Proposition 2 (, `main.tex` lines 585–600 and
Appendix B lines 708–716, `arXiv:2203.11869v2`).

## Main declarations

* `fpfConjugatePoly4`, `fpfShiftCorrection3`, `fpfConjugateOdd5`: explicit Taylor expansion
  polynomials of the conjugate up to weight 5.
* `abs_conjugate_sub_poly4_sub_odd5_le`: uniform `O((|y| + |dt|)^6)` error bound when
  `|y| ‖ϕ‖_{C_b^5} + |dt| ‖ψ‖_{C_b^5} ≤ 1/4` and `|y| + |dt| ≤ 1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2203_11869

/-! ### 1. Pure Normed-Space Higher-Order Fréchet Helpers -/

section NormedHigherDeriv

private lemma iteratedFDeriv_three_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z : E) (m : Fin 3 → E) :
    iteratedFDeriv ℝ 3 f z m = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl

private lemma iteratedFDeriv_four_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z : E) (m : Fin 4 → E) :
    iteratedFDeriv ℝ 4 f z m =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z (m 0) (m 1) (m 2) (m 3) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_three_apply']; rfl

theorem norm_fderiv1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z : E) :
    ‖fderiv ℝ η z‖ ≤ ContDiff.contDiffBoundedNorm 5 η := by
  rw [ContDiff.norm_fderiv_one_eq_norm_iteratedFDeriv]
  exact ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη (by norm_num) z

theorem norm_fderiv2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z : E) :
    ‖fderiv ℝ (fderiv ℝ η) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η := by
  rw [ContDiff.norm_fderiv_two_eq_norm_iteratedFDeriv]
  exact ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη (by norm_num) z

theorem norm_fderiv3_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z u v w : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ η)) z u v w| ≤
      ContDiff.contDiffBoundedNorm 5 η * ‖u‖ * ‖v‖ * ‖w‖ := by
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ η)) z u v w = iteratedFDeriv ℝ 3 η z ![u, v, w] :=
    (iteratedFDeriv_three_apply' η z ![u, v, w]).symm
  rw [heq, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ 3 η z).le_opNorm ![u, v, w]
  have hT := ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη (j := 3) (by norm_num) z
  have hprod : ∏ i : Fin 3, ‖![u, v, w] i‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod] at hop
  calc ‖iteratedFDeriv ℝ 3 η z ![u, v, w]‖
      ≤ ‖iteratedFDeriv ℝ 3 η z‖ * (‖u‖ * ‖v‖ * ‖w‖) := hop
    _ ≤ ContDiff.contDiffBoundedNorm 5 η * (‖u‖ * ‖v‖ * ‖w‖) := by gcongr
    _ = ContDiff.contDiffBoundedNorm 5 η * ‖u‖ * ‖v‖ * ‖w‖ := by ring

theorem norm_fderiv4_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z u₁ u₂ u₃ u₄ : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) z u₁ u₂ u₃ u₄| ≤
      ContDiff.contDiffBoundedNorm 5 η * ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖ := by
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) z u₁ u₂ u₃ u₄ =
      iteratedFDeriv ℝ 4 η z ![u₁, u₂, u₃, u₄] :=
    (iteratedFDeriv_four_apply' η z ![u₁, u₂, u₃, u₄]).symm
  rw [heq, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ 4 η z).le_opNorm ![u₁, u₂, u₃, u₄]
  have hQ := ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη (j := 4) (by norm_num) z
  have hprod : ∏ i : Fin 4, ‖![u₁, u₂, u₃, u₄] i‖ = ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖ := by
    simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod] at hop
  calc ‖iteratedFDeriv ℝ 4 η z ![u₁, u₂, u₃, u₄]‖
      ≤ ‖iteratedFDeriv ℝ 4 η z‖ * (‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖) := hop
    _ ≤ ContDiff.contDiffBoundedNorm 5 η * (‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖) := by gcongr
    _ = ContDiff.contDiffBoundedNorm 5 η * ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * ‖u₄‖ := by ring

theorem norm_fderiv3_comp_apply_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : (E →L[ℝ] ℝ) →L[ℝ] G) (he : ‖e‖ ≤ 1)
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z u v w : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun s ↦ e (fderiv ℝ η s)))) z u v w‖ ≤
      ContDiff.contDiffBoundedNorm 5 η * ‖u‖ * ‖v‖ * ‖w‖ := by
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun s ↦ e (fderiv ℝ η s)))) z u v w =
      iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z ![u, v, w] :=
    (iteratedFDeriv_three_apply' (e ∘ fderiv ℝ η) z ![u, v, w]).symm
  have hfd : ContDiff ℝ 4 (fderiv ℝ η) := hη.contDiff.fderiv_right (m := 4) (by norm_num)
  have hcomp : iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z =
      e.compContinuousMultilinearMap (iteratedFDeriv ℝ 3 (fderiv ℝ η) z) :=
    e.iteratedFDeriv_comp_left (hfd.of_le (by norm_num)).contDiffAt le_rfl
  have hT : ‖iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η := by
    calc ‖iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z‖
        ≤ ‖e‖ * ‖iteratedFDeriv ℝ 3 (fderiv ℝ η) z‖ := by
          rw [hcomp]; exact e.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ 4 η z‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 4 η z‖ := one_mul _
      _ ≤ ContDiff.contDiffBoundedNorm 5 η :=
          ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη (by norm_num) z
  have hop := (iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z).le_opNorm ![u, v, w]
  have hprod : ∏ i : Fin 3, ‖![u, v, w] i‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod] at hop
  rw [heq]
  calc ‖iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z ![u, v, w]‖
      ≤ ‖iteratedFDeriv ℝ 3 (e ∘ fderiv ℝ η) z‖ * (‖u‖ * ‖v‖ * ‖w‖) := hop
    _ ≤ ContDiff.contDiffBoundedNorm 5 η * (‖u‖ * ‖v‖ * ‖w‖) := by gcongr
    _ = ContDiff.contDiffBoundedNorm 5 η * ‖u‖ * ‖v‖ * ‖w‖ := by ring

theorem norm_taylorRemainder3_comp_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (e : (E →L[ℝ] ℝ) →L[ℝ] G) (he : ‖e‖ ≤ 1)
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (x δ : E) :
    ‖ContDiff.taylorRemainder3 (fun s ↦ e (fderiv ℝ η s)) x δ‖ ≤
      (ContDiff.contDiffBoundedNorm 5 η / 24) * ‖δ‖ ^ 4 := by
  have hfd : ContDiff ℝ 4 (fderiv ℝ η) := hη.contDiff.fderiv_right (m := 4) (by norm_num)
  have hg : ContDiff ℝ 4 (fun s ↦ e (fderiv ℝ η s)) := e.contDiff.comp hfd
  refine ContDiff.norm_taylorRemainder3_le_twentyFourth_of_norm_fderiv_four_le hg fun s _ ↦ ?_
  have hcomp : iteratedFDeriv ℝ 4 (e ∘ fderiv ℝ η) (x + s • δ) =
      e.compContinuousMultilinearMap (iteratedFDeriv ℝ 4 (fderiv ℝ η) (x + s • δ)) :=
    e.iteratedFDeriv_comp_left hfd.contDiffAt le_rfl
  rw [ContDiff.norm_fderiv_four_eq_norm_iteratedFDeriv]
  calc ‖iteratedFDeriv ℝ 4 (e ∘ fderiv ℝ η) (x + s • δ)‖
      ≤ ‖e‖ * ‖iteratedFDeriv ℝ 4 (fderiv ℝ η) (x + s • δ)‖ := by
        rw [hcomp]; exact e.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ 5 η (x + s • δ)‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ 5 η (x + s • δ)‖ := one_mul _
    _ ≤ ContDiff.contDiffBoundedNorm 5 η :=
        ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη le_rfl _

theorem norm_fderiv12_comp_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : (E →L[ℝ] ℝ) →L[ℝ] G) (he : ‖e‖ ≤ 1)
    {η : E → ℝ} (hη : ContDiff.IsContDiffBoundedVal 5 η) (z : E) :
    ‖fderiv ℝ (fun s ↦ e (fderiv ℝ η s)) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η ∧
      ‖fderiv ℝ (fderiv ℝ (fun s ↦ e (fderiv ℝ η s))) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η := by
  have hfd : ContDiff ℝ 4 (fderiv ℝ η) := hη.contDiff.fderiv_right (m := 4) (by norm_num)
  have hit : ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (e ∘ fderiv ℝ η) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η := by
    intro k hk
    have hk4 : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (hk.trans (by norm_num))
    have hcomp : iteratedFDeriv ℝ k (e ∘ fderiv ℝ η) z =
        e.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ η) z) :=
      e.iteratedFDeriv_comp_left (hfd.of_le hk4).contDiffAt le_rfl
    change ‖iteratedFDeriv ℝ k (e ∘ fderiv ℝ η) z‖ ≤ ContDiff.contDiffBoundedNorm 5 η
    calc ‖iteratedFDeriv ℝ k (e ∘ fderiv ℝ η) z‖
        ≤ ‖e‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ η) z‖ := by
          rw [hcomp]; exact e.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) η z‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (k + 1) η z‖ := one_mul _
      _ ≤ ContDiff.contDiffBoundedNorm 5 η :=
          ContDiff.norm_iteratedFDeriv_le_contDiffBoundedNorm hη (by omega) z
  refine ⟨?_, ?_⟩
  · rw [ContDiff.norm_fderiv_one_eq_norm_iteratedFDeriv]; exact hit 1 (by norm_num)
  · rw [ContDiff.norm_fderiv_two_eq_norm_iteratedFDeriv]; exact hit 2 (by norm_num)

private lemma fderiv_linear_comb_normed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (y dt : ℝ) :
    fderiv ℝ (fun z ↦ y • f z + dt • g z) = fun z ↦ y • fderiv ℝ f z + dt • fderiv ℝ g z := by
  ext z v
  exact DFunLike.congr_fun
    (((hf z).hasFDerivAt.const_smul y).add ((hg z).hasFDerivAt.const_smul dt)).fderiv v

theorem fderiv_smul_add_smul_vec {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G₁ G₂ : E → F}
    (hG₁ : Differentiable ℝ G₁) (hG₂ : Differentiable ℝ G₂) (y dt : ℝ) :
    fderiv ℝ (fun z ↦ y • G₁ z + dt • G₂ z) = fun z ↦ y • fderiv ℝ G₁ z + dt • fderiv ℝ G₂ z :=
  fderiv_linear_comb_normed hG₁ hG₂ y dt

private lemma iteratedFDeriv_three_val {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w = iteratedFDeriv ℝ 3 f z ![u, v, w] := by
  rw [iteratedFDeriv_three_apply']; rfl

private lemma iteratedFDeriv_four_val {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z u₁ u₂ u₃ u₄ : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z u₁ u₂ u₃ u₄ =
      iteratedFDeriv ℝ 4 f z ![u₁, u₂, u₃, u₄] := by
  rw [iteratedFDeriv_four_apply']; rfl

theorem fderiv_smul_add_smul_scalar3_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ ψ : E → ℝ} (hϕ : ContDiff ℝ 5 ϕ) (hψ : ContDiff ℝ 5 ψ) (y dt : ℝ) (z u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun s ↦ y • ϕ s + dt • ψ s))) z u v w =
      y * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) z u v w +
        dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z u v w := by
  have hϕ3 : ContDiff ℝ 3 ϕ := hϕ.of_le (by norm_num)
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hsm1 : ContDiffAt ℝ 3 (fun s ↦ y • ϕ s) z := (hϕ3.const_smul y).contDiffAt
  have hsm2 : ContDiffAt ℝ 3 (fun s ↦ dt • ψ s) z := (hψ3.const_smul dt).contDiffAt
  rw [iteratedFDeriv_three_val (fun s ↦ y • ϕ s + dt • ψ s) z u v w,
    iteratedFDeriv_three_val ϕ z u v w, iteratedFDeriv_three_val ψ z u v w,
    show (fun s ↦ y • ϕ s + dt • ψ s) = (fun s ↦ y • ϕ s) + (fun s ↦ dt • ψ s) from rfl,
    iteratedFDeriv_add_apply hsm1 hsm2, add_apply,
    iteratedFDeriv_const_smul_apply' hϕ3.contDiffAt,
    iteratedFDeriv_const_smul_apply' hψ3.contDiffAt]
  simp [smul_eq_mul]

theorem fderiv_smul_add_smul_scalar4_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ ψ : E → ℝ} (hϕ : ContDiff ℝ 5 ϕ) (hψ : ContDiff ℝ 5 ψ) (y dt : ℝ)
    (z u₁ u₂ u₃ u₄ : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun s ↦ y • ϕ s + dt • ψ s)))) z u₁ u₂ u₃ u₄ =
      y * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) z u₁ u₂ u₃ u₄ +
        dt * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) z u₁ u₂ u₃ u₄ := by
  have hϕ4 : ContDiff ℝ 4 ϕ := hϕ.of_le (by norm_num)
  have hψ4 : ContDiff ℝ 4 ψ := hψ.of_le (by norm_num)
  have hsm1 : ContDiffAt ℝ 4 (fun s ↦ y • ϕ s) z := (hϕ4.const_smul y).contDiffAt
  have hsm2 : ContDiffAt ℝ 4 (fun s ↦ dt • ψ s) z := (hψ4.const_smul dt).contDiffAt
  rw [iteratedFDeriv_four_val (fun s ↦ y • ϕ s + dt • ψ s) z u₁ u₂ u₃ u₄,
    iteratedFDeriv_four_val ϕ z u₁ u₂ u₃ u₄, iteratedFDeriv_four_val ψ z u₁ u₂ u₃ u₄,
    show (fun s ↦ y • ϕ s + dt • ψ s) = (fun s ↦ y • ϕ s) + (fun s ↦ dt • ψ s) from rfl,
    iteratedFDeriv_add_apply hsm1 hsm2, add_apply,
    iteratedFDeriv_const_smul_apply' hϕ4.contDiffAt,
    iteratedFDeriv_const_smul_apply' hψ4.contDiffAt]
  simp [smul_eq_mul]

theorem fderiv3_map_add_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z : E) :
    (∀ u₁ u₂ v w, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (u₁ + u₂) v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u₁ v w +
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u₂ v w) ∧
    (∀ u v w, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (-u) v w =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w) ∧
    (∀ u v₁ v₂ w, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u (v₁ + v₂) w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v₁ w +
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v₂ w) ∧
    (∀ u v w, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u (-v) w =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w) ∧
    (∀ u v w₁ w₂, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v (w₁ + w₂) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w₁ +
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w₂) ∧
    (∀ u v w, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v (-w) =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z u v w) := by
  let M := iteratedFDeriv ℝ 3 f z
  have hadd0 : ∀ u₁ u₂ v w, M ![u₁ + u₂, v, w] = M ![u₁, v, w] + M ![u₂, v, w] :=
    fun u₁ u₂ v w ↦ by
      have h := M.map_update_add ![u₁, v, w] 0 u₁ u₂
      rwa [show Function.update ![u₁, v, w] 0 (u₁ + u₂) = ![u₁ + u₂, v, w] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![u₁, v, w] 0 u₁ = ![u₁, v, w] from by ext i; fin_cases i <;> rfl,
        show Function.update ![u₁, v, w] 0 u₂ = ![u₂, v, w] from by
          ext i; fin_cases i <;> rfl] at h
  have hneg0 : ∀ u v w, M ![-u, v, w] = -M ![u, v, w] := fun u v w ↦ by
    have h := M.map_update_smul ![u, v, w] 0 (-1 : ℝ) u
    rw [neg_one_smul, neg_one_smul] at h
    rwa [show Function.update ![u, v, w] 0 (-u) = ![-u, v, w] from by ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w] 0 u = ![u, v, w] from by ext i; fin_cases i <;> rfl] at h
  have hadd1 : ∀ u v₁ v₂ w, M ![u, v₁ + v₂, w] = M ![u, v₁, w] + M ![u, v₂, w] :=
    fun u v₁ v₂ w ↦ by
      have h := M.map_update_add ![u, v₁, w] 1 v₁ v₂
      rwa [show Function.update ![u, v₁, w] 1 (v₁ + v₂) = ![u, v₁ + v₂, w] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![u, v₁, w] 1 v₁ = ![u, v₁, w] from by ext i; fin_cases i <;> rfl,
        show Function.update ![u, v₁, w] 1 v₂ = ![u, v₂, w] from by
          ext i; fin_cases i <;> rfl] at h
  have hneg1 : ∀ u v w, M ![u, -v, w] = -M ![u, v, w] := fun u v w ↦ by
    have h := M.map_update_smul ![u, v, w] 1 (-1 : ℝ) v
    rw [neg_one_smul, neg_one_smul] at h
    rwa [show Function.update ![u, v, w] 1 (-v) = ![u, -v, w] from by ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w] 1 v = ![u, v, w] from by ext i; fin_cases i <;> rfl] at h
  have hadd2 : ∀ u v w₁ w₂, M ![u, v, w₁ + w₂] = M ![u, v, w₁] + M ![u, v, w₂] :=
    fun u v w₁ w₂ ↦ by
      have h := M.map_update_add ![u, v, w₁] 2 w₁ w₂
      rwa [show Function.update ![u, v, w₁] 2 (w₁ + w₂) = ![u, v, w₁ + w₂] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![u, v, w₁] 2 w₁ = ![u, v, w₁] from by ext i; fin_cases i <;> rfl,
        show Function.update ![u, v, w₁] 2 w₂ = ![u, v, w₂] from by
          ext i; fin_cases i <;> rfl] at h
  have hneg2 : ∀ u v w, M ![u, v, -w] = -M ![u, v, w] := fun u v w ↦ by
    have h := M.map_update_smul ![u, v, w] 2 (-1 : ℝ) w
    rw [neg_one_smul, neg_one_smul] at h
    rwa [show Function.update ![u, v, w] 2 (-w) = ![u, v, -w] from by ext i; fin_cases i <;> rfl,
      show Function.update ![u, v, w] 2 w = ![u, v, w] from by ext i; fin_cases i <;> rfl] at h
  simp_rw [iteratedFDeriv_three_val f z]
  exact ⟨hadd0, hneg0, hadd1, hneg1, hadd2, hneg2⟩

theorem fderiv4_map_add_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z : E) :
    (∀ a₁ a₂ b c d, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z (a₁ + a₂) b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a₁ b c d +
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a₂ b c d) ∧
    (∀ a b₁ b₂ c d, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a (b₁ + b₂) c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b₁ c d +
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b₂ c d) ∧
    (∀ a b c₁ c₂ d, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b (c₁ + c₂) d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c₁ d +
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c₂ d) ∧
    (∀ a b c d₁ d₂, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c (d₁ + d₂) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c d₁ +
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c d₂) ∧
    (∀ a b c d, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z (-a) (-b) (-c) (-d) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z a b c d) := by
  let M := iteratedFDeriv ℝ 4 f z
  have hadd0 : ∀ a₁ a₂ b c d, M ![a₁ + a₂, b, c, d] = M ![a₁, b, c, d] + M ![a₂, b, c, d] :=
    fun a₁ a₂ b c d ↦ by
      have h := M.map_update_add ![a₁, b, c, d] 0 a₁ a₂
      rwa [show Function.update ![a₁, b, c, d] 0 (a₁ + a₂) = ![a₁ + a₂, b, c, d] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a₁, b, c, d] 0 a₁ = ![a₁, b, c, d] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a₁, b, c, d] 0 a₂ = ![a₂, b, c, d] from by
          ext i; fin_cases i <;> rfl] at h
  have hadd1 : ∀ a b₁ b₂ c d, M ![a, b₁ + b₂, c, d] = M ![a, b₁, c, d] + M ![a, b₂, c, d] :=
    fun a b₁ b₂ c d ↦ by
      have h := M.map_update_add ![a, b₁, c, d] 1 b₁ b₂
      rwa [show Function.update ![a, b₁, c, d] 1 (b₁ + b₂) = ![a, b₁ + b₂, c, d] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a, b₁, c, d] 1 b₁ = ![a, b₁, c, d] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a, b₁, c, d] 1 b₂ = ![a, b₂, c, d] from by
          ext i; fin_cases i <;> rfl] at h
  have hadd2 : ∀ a b c₁ c₂ d, M ![a, b, c₁ + c₂, d] = M ![a, b, c₁, d] + M ![a, b, c₂, d] :=
    fun a b c₁ c₂ d ↦ by
      have h := M.map_update_add ![a, b, c₁, d] 2 c₁ c₂
      rwa [show Function.update ![a, b, c₁, d] 2 (c₁ + c₂) = ![a, b, c₁ + c₂, d] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a, b, c₁, d] 2 c₁ = ![a, b, c₁, d] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a, b, c₁, d] 2 c₂ = ![a, b, c₂, d] from by
          ext i; fin_cases i <;> rfl] at h
  have hadd3 : ∀ a b c d₁ d₂, M ![a, b, c, d₁ + d₂] = M ![a, b, c, d₁] + M ![a, b, c, d₂] :=
    fun a b c d₁ d₂ ↦ by
      have h := M.map_update_add ![a, b, c, d₁] 3 d₁ d₂
      rwa [show Function.update ![a, b, c, d₁] 3 (d₁ + d₂) = ![a, b, c, d₁ + d₂] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a, b, c, d₁] 3 d₁ = ![a, b, c, d₁] from by
          ext i; fin_cases i <;> rfl,
        show Function.update ![a, b, c, d₁] 3 d₂ = ![a, b, c, d₂] from by
          ext i; fin_cases i <;> rfl] at h
  have hneg4 : ∀ a b c d, M ![-a, -b, -c, -d] = M ![a, b, c, d] := fun a b c d ↦ by
    have hsm : (![-a, -b, -c, -d] : Fin 4 → E) = fun i ↦ (-1 : ℝ) • ![a, b, c, d] i := by
      ext i; fin_cases i <;> simp
    rw [hsm, M.map_smul_univ]
    norm_num
  simp_rw [iteratedFDeriv_four_val f z]
  exact ⟨hadd0, hadd1, hadd2, hadd3, hneg4⟩

end NormedHigherDeriv

/-! ### 2. Taylor Polynomials and Sixth-Order Remainder Estimate -/

section TaylorExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Identification of `⟪fderiv ℝ (gradient f) x u, v⟫` with the second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) x u v`. -/
theorem inner_fderiv_gradient_eq_fderiv_two {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) :
    ⟪fderiv ℝ (gradient f) x u, v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
  have hg : HasFDerivAt (gradient f)
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hf.hasFDerivAt
  rw [hg.fderiv]
  simp [InnerProductSpace.toDual_symm_apply]

/-- Symmetry of the second Fréchet derivative of a `C²` scalar function on `E`. -/
theorem fderiv_two_symm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hfg : HasFDerivAt (gradient f)
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hd.hasFDerivAt
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall (hf.differentiable (by norm_num))) hfg
  have h := hsymm u v
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x u), v⟫ =
    ⟪u, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v)⟫ at h
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply] at h
  exact h

/-- Symmetry of the first two arguments of the third Fréchet derivative of a `C³` function. -/
theorem fderiv_three_symm_12 {f : E → ℝ} (hf : ContDiff ℝ 3 f) (x u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have hf1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (hf1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hg : ContDiff ℝ 2 (fun z ↦ fderiv ℝ f z w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp hf1
  have hsym := fderiv_two_symm hg x u v
  have hd_g : ∀ z : E, fderiv ℝ (fun s ↦ fderiv ℝ f s w) z v =
      fderiv ℝ (fderiv ℝ f) z v w := by
    intro z
    have hz := ((hf1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
      one_ne_zero z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hz.fderiv
  have hd_gu : fderiv ℝ (fun z ↦ fderiv ℝ (fun s ↦ fderiv ℝ f s w) z v) x u =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ f z w)) x u v := by
    have hdg : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ fderiv ℝ f s w)) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hclm := hdg.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hclm.fderiv
  have hd_gv : fderiv ℝ (fun z ↦ fderiv ℝ (fun s ↦ fderiv ℝ f s w) z u) x v =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ f z w)) x v u := by
    have hdg : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ fderiv ℝ f s w)) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hclm := hdg.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hclm.fderiv
  have hf_vw : ∀ a b : E, fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ f) z a w) x b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b a w := by
    intro a b
    have hclm := (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
      (hasFDerivAt_const w x)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L b) hclm.fderiv
  have hleft : fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ f z w)) x u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
    rw [← hd_gu]
    simp_rw [hd_g]
    exact hf_vw v u
  have hright : fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ f z w)) x v u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
    rw [← hd_gv]
    have hd_gu' : ∀ z : E, fderiv ℝ (fun s ↦ fderiv ℝ f s w) z u =
        fderiv ℝ (fderiv ℝ f) z u w := fun z ↦ by
      have hz := ((hf1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
      simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hz.fderiv
    simp_rw [hd_gu']
    exact hf_vw u v
  rw [← hleft, ← hright, hsym]

/-- Symmetry of the last two arguments of the third Fréchet derivative of a `C³` function. -/
theorem fderiv_three_symm_23 {f : E → ℝ} (hf : ContDiff ℝ 3 f) (x u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero x
  have hf_ab : ∀ a b : E,
      fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ f) z a b) x u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u a b := fun a b ↦ by
    have hclm := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
      (hasFDerivAt_const b x)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hclm.fderiv
  have heq : (fun z ↦ fderiv ℝ (fderiv ℝ f) z v w) = (fun z ↦ fderiv ℝ (fderiv ℝ f) z w v) :=
    funext fun z ↦ fderiv_two_symm (hf.of_le (by norm_num)) z v w
  rw [← hf_ab v w, heq, hf_ab w v]

private def taylorRemainder4Real (η : E → ℝ) (x δ : E) : ℝ :=
  η (x + δ) - η x - fderiv ℝ η x δ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ η) x δ δ -
    (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x δ δ δ -
    (1 / 24 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x δ δ δ δ

private lemma integral_pow_four_unit : ∫ t in (0 : ℝ)..1, t ^ 4 = 1 / 5 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t :=
    fun t _ ↦ by convert (hasDerivAt_pow 5 t).div_const 5 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  norm_num

omit [CompleteSpace E] in
private lemma abs_taylorRemainder4Real_le {η : E → ℝ}
    (hη : ContDiff.IsContDiffBoundedVal 5 η) (x δ : E) :
    |taylorRemainder4Real η x δ| ≤ (ContDiff.contDiffBoundedNorm 5 η / 120) * ‖δ‖ ^ 5 := by
  have hd1 : Differentiable ℝ η := hη.contDiff.differentiable (by norm_num)
  have hftc : η (x + δ) - η x = ∫ t in (0 : ℝ)..1, fderiv ℝ η (x + t • δ) δ := by
    have hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ η (x + s • δ)) (fderiv ℝ η (x + t • δ) δ) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • δ) δ t := by
        simpa using ((hasDerivAt_id t).smul_const δ).const_add x
      exact (hd1 (x + t • δ)).hasFDerivAt.comp_hasDerivAt t hline
    have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ η (x + t • δ) δ) :=
      ((ContinuousLinearMap.apply ℝ ℝ δ).continuous.comp
        ((hη.contDiff.continuous_fderiv (by norm_num)).comp
          (by fun_prop : Continuous fun t : ℝ ↦ x + t • δ)))
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hcont.intervalIntegrable 0 1)).symm
  have hpoint : ∀ t : ℝ, fderiv ℝ η (x + t • δ) δ =
      (fderiv ℝ η x δ + t * fderiv ℝ (fderiv ℝ η) x δ δ +
        ((1 / 2 : ℝ) * t ^ 2) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x δ δ δ +
        ((1 / 6 : ℝ) * t ^ 3) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x δ δ δ δ) +
        ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ := by
    intro t
    have ht3 :=
      ContDiff.eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3
        (fderiv ℝ η) x (t • δ)
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L δ) ht3
    simp only [add_apply, smul_apply, ContinuousLinearMap.map_smul, smul_eq_mul] at happ
    rw [happ]; ring
  have hrem_eq : taylorRemainder4Real η x δ =
      ∫ t in (0 : ℝ)..1, ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ := by
    have hpoly_int : ∫ t in (0 : ℝ)..1,
        (fderiv ℝ η x δ + t * fderiv ℝ (fderiv ℝ η) x δ δ +
          ((1 / 2 : ℝ) * t ^ 2) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x δ δ δ +
          ((1 / 6 : ℝ) * t ^ 3) *
            fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x δ δ δ δ) =
        fderiv ℝ η x δ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ η) x δ δ +
          (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x δ δ δ +
          (1 / 24 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x δ δ δ δ := by
      have hi0 : IntervalIntegrable (fun _ : ℝ ↦ fderiv ℝ η x δ) volume 0 1 :=
        intervalIntegrable_const
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ t * fderiv ℝ (fderiv ℝ η) x δ δ) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x δ δ δ)
          volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable
          (fun t : ℝ ↦ ((1 / 6 : ℝ) * t ^ 3) *
            fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x δ δ δ δ) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
        intervalIntegral.integral_add (hi0.add hi1) hi2,
        intervalIntegral.integral_add hi0 hi1]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
        intervalIntegral.integral_mul_const, integral_id, one_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      norm_num
    have hrem_int : IntervalIntegrable
        (fun t : ℝ ↦ ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ) volume 0 1 := by
      have hcont : Continuous
          (fun t : ℝ ↦ ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ) := by
        simp only [ContDiff.taylorRemainder3_apply, sub_apply,
          smul_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
        have hc0 : Continuous (fun t : ℝ ↦ fderiv ℝ η (x + t • δ) δ) :=
          (ContinuousLinearMap.apply ℝ ℝ δ).continuous.comp
            ((hη.contDiff.continuous_fderiv (by norm_num)).comp
              (by fun_prop : Continuous fun t : ℝ ↦ x + t • δ))
        fun_prop
      exact hcont.intervalIntegrable 0 1
    have hpoly_all : IntervalIntegrable (fun t : ℝ ↦
        fderiv ℝ η x δ + t * fderiv ℝ (fderiv ℝ η) x δ δ +
          ((1 / 2 : ℝ) * t ^ 2) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x δ δ δ +
          ((1 / 6 : ℝ) * t ^ 3) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x δ δ δ δ)
        volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [taylorRemainder4Real, hftc]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_add hpoly_all hrem_int, hpoly_int]
    ring
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ‖ ≤
        ((ContDiff.contDiffBoundedNorm 5 η / 24) * ‖δ‖ ^ 5) * t ^ 4 := by
    intro t ht
    have ht3 := norm_taylorRemainder3_comp_le (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
      ContinuousLinearMap.norm_id_le hη x (t • δ)
    calc ‖ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ‖
        ≤ ‖ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ)‖ * ‖δ‖ :=
          (ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ)).le_opNorm δ
      _ ≤ ((ContDiff.contDiffBoundedNorm 5 η / 24) * ‖t • δ‖ ^ 4) * ‖δ‖ :=
          mul_le_mul_of_nonneg_right ht3 (norm_nonneg δ)
      _ = ((ContDiff.contDiffBoundedNorm 5 η / 24) * ‖δ‖ ^ 5) * t ^ 4 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]; ring
  rw [hrem_eq, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..1, ContDiff.taylorRemainder3 (fderiv ℝ η) x (t • δ) δ‖
      ≤ ∫ t in (0 : ℝ)..1, ((ContDiff.contDiffBoundedNorm 5 η / 24) * ‖δ‖ ^ 5) * t ^ 4 :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    _ = (ContDiff.contDiffBoundedNorm 5 η / 120) * ‖δ‖ ^ 5 := by
        rw [intervalIntegral.integral_const_mul, integral_pow_four_unit]; ring

/-- Explicit weight-`≤ 4` Taylor polynomial of `(f^*(x, y)).toReal`. -/
def fpfConjugatePoly4 (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 - fpfPerturb ϕ ψ y dt x +
    (1 / 2 : ℝ) * ‖gradient (fpfPerturb ϕ ψ y dt) x‖ ^ 2 -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) x
      (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x) +
    (1 / 2 : ℝ) * ‖fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x
      (gradient (fpfPerturb ϕ ψ y dt) x)‖ ^ 2 +
    (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) x
      (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)
      (gradient (fpfPerturb ϕ ψ y dt) x)

/-- Definitional unfolding of `fpfConjugatePoly4`. -/
theorem fpfConjugatePoly4_def (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) :
    fpfConjugatePoly4 ϕ ψ x y dt =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - fpfPerturb ϕ ψ y dt x +
        (1 / 2 : ℝ) * ‖gradient (fpfPerturb ϕ ψ y dt) x‖ ^ 2 -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) x
          (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x) +
        (1 / 2 : ℝ) * ‖fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x
          (gradient (fpfPerturb ϕ ψ y dt) x)‖ ^ 2 +
        (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) x
          (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)
          (gradient (fpfPerturb ϕ ψ y dt) x) := by
  rw [fpfConjugatePoly4]

/-- Leading weight-3 shift correction `-H₁(H₁ g) - (1/2) H₂(g, g)` in `δ + g`. -/
def fpfShiftCorrection3 (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) : E :=
  -fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x
      (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x)) -
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt))) x
      (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)

/-- Definitional unfolding of `fpfShiftCorrection3`. -/
theorem fpfShiftCorrection3_def (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) :
    fpfShiftCorrection3 ϕ ψ x y dt =
      -fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x
          (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x)) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt))) x
          (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x) := by
  rw [fpfShiftCorrection3]

/-- Explicit homogeneous weight-5 odd Taylor polynomial of `(f^*(x, y)).toReal`. -/
def fpfConjugateOdd5 (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) : ℝ :=
  -⟪fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x),
      fpfShiftCorrection3 ϕ ψ x y dt⟫ +
    fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) x
      (gradient (fpfPerturb ϕ ψ y dt) x) (fpfShiftCorrection3 ϕ ψ x y dt) -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) x
      (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x))
      (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x)) -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) x
      (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)
      (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x)) -
    (1 / 24 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)))) x
      (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)
      (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)

/-- Definitional unfolding of `fpfConjugateOdd5`. -/
theorem fpfConjugateOdd5_def (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) :
    fpfConjugateOdd5 ϕ ψ x y dt =
      -⟪fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x),
          fpfShiftCorrection3 ϕ ψ x y dt⟫ +
        fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) x
          (gradient (fpfPerturb ϕ ψ y dt) x) (fpfShiftCorrection3 ϕ ψ x y dt) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) x
          (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x))
          (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x)) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) x
          (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)
          (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) x (gradient (fpfPerturb ϕ ψ y dt) x)) -
        (1 / 24 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)))) x
          (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x)
          (gradient (fpfPerturb ϕ ψ y dt) x) (gradient (fpfPerturb ϕ ψ y dt) x) := by
  rw [fpfConjugateOdd5]

omit [CompleteSpace E] in
private lemma abs_quad_term_sub_le {δ g e₂ H₁g e₃ e₃₀ e₄ : E} {c1 c3 c4 : ℝ}
    (hδ : δ = -g + e₂) (he₂ : e₂ = H₁g + e₃) (he₃ : e₃ = e₃₀ + e₄)
    (h1 : ‖H₁g‖ ≤ c1) (h3 : ‖e₃‖ ≤ c3) (h4 : ‖e₄‖ ≤ c4) :
    |-(1 / 2 : ℝ) * ‖δ‖ ^ 2 - ⟪g, δ⟫ -
      ((1 / 2 : ℝ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * ‖H₁g‖ ^ 2 - ⟪H₁g, e₃₀⟫)| ≤
      c1 * c4 + (1 / 2 : ℝ) * c3 ^ 2 := by
  have hsq1 : ‖δ‖ ^ 2 = ‖g‖ ^ 2 - 2 * ⟪g, e₂⟫ + ‖e₂‖ ^ 2 := by
    rw [hδ, add_comm, norm_add_sq_real, norm_neg, inner_neg_right, real_inner_comm e₂ g]; ring
  have hin1 : ⟪g, δ⟫ = -‖g‖ ^ 2 + ⟪g, e₂⟫ := by
    rw [hδ, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have hsq2 : ‖e₂‖ ^ 2 = ‖H₁g‖ ^ 2 + 2 * ⟪H₁g, e₃⟫ + ‖e₃‖ ^ 2 := by
    rw [he₂, norm_add_sq_real]
  have hin2 : ⟪H₁g, e₃⟫ = ⟪H₁g, e₃₀⟫ + ⟪H₁g, e₄⟫ := by rw [he₃, inner_add_right]
  have halg : -(1 / 2 : ℝ) * ‖δ‖ ^ 2 - ⟪g, δ⟫ -
      ((1 / 2 : ℝ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * ‖H₁g‖ ^ 2 - ⟪H₁g, e₃₀⟫) =
      -⟪H₁g, e₄⟫ - (1 / 2 : ℝ) * ‖e₃‖ ^ 2 := by
    rw [hsq1, hin1, hsq2, hin2]; ring
  rw [halg]
  have ha1 : |⟪H₁g, e₄⟫| ≤ c1 * c4 :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h1 h4 (norm_nonneg _) (by linarith [norm_nonneg H₁g]))
  have ha2 : |(1 / 2 : ℝ) * ‖e₃‖ ^ 2| ≤ (1 / 2 : ℝ) * c3 ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  linarith [abs_sub (-⟪H₁g, e₄⟫) ((1 / 2 : ℝ) * ‖e₃‖ ^ 2), abs_neg ⟪H₁g, e₄⟫]

omit [CompleteSpace E] in
private lemma abs_hess_term_sub_le (B₂ : E →L[ℝ] E →L[ℝ] ℝ)
    {δ g e₂ H₁g e₃ e₃₀ e₄ : E} {cB cg c1 c3 c4 : ℝ}
    (hsym : ∀ u v : E, B₂ u v = B₂ v u) (hBH : B₂ g H₁g = ‖H₁g‖ ^ 2)
    (hδ : δ = -g + e₂) (he₂ : e₂ = H₁g + e₃) (he₃ : e₃ = e₃₀ + e₄)
    (hB : ‖B₂‖ ≤ cB) (hg : ‖g‖ ≤ cg) (h1 : ‖H₁g‖ ≤ c1) (h3 : ‖e₃‖ ≤ c3) (h4 : ‖e₄‖ ≤ c4)
    (hB0 : 0 ≤ cB) (hcg : 0 ≤ cg) (hc1 : 0 ≤ c1) (hc3 : 0 ≤ c3) :
    |-(1 / 2 : ℝ) * B₂ δ δ -
      (-(1 / 2 : ℝ) * B₂ g g + ‖H₁g‖ ^ 2 + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ H₁g H₁g)| ≤
      cB * cg * c4 + cB * c1 * c3 + (1 / 2 : ℝ) * (cB * c3 * c3) := by
  have hB2_δ : B₂ δ δ = B₂ g g - 2 * B₂ g e₂ + B₂ e₂ e₂ := by
    have : B₂ (-g + e₂) (-g + e₂) = B₂ g g - B₂ g e₂ - B₂ e₂ g + B₂ e₂ e₂ := by
      simp only [map_add, map_neg, add_apply, neg_apply]; ring
    rw [hδ, this, hsym e₂ g]; ring
  have hB2_ge2 : B₂ g e₂ = ‖H₁g‖ ^ 2 + B₂ g e₃₀ + B₂ g e₄ := by
    have : e₂ = H₁g + (e₃₀ + e₄) := by rw [he₂, he₃]
    rw [this, map_add, map_add, hBH]; ring
  have hB2_e2e2 : B₂ e₂ e₂ = B₂ H₁g H₁g + 2 * B₂ H₁g e₃ + B₂ e₃ e₃ := by
    rw [he₂]; simp only [map_add, add_apply]; rw [hsym e₃ H₁g]; ring
  have halg : -(1 / 2 : ℝ) * B₂ δ δ -
      (-(1 / 2 : ℝ) * B₂ g g + ‖H₁g‖ ^ 2 + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ H₁g H₁g) =
      B₂ g e₄ - B₂ H₁g e₃ - (1 / 2 : ℝ) * B₂ e₃ e₃ := by
    rw [hB2_δ, hB2_ge2, hB2_e2e2]; ring
  rw [halg]
  have nblm : ∀ u v : E, |B₂ u v| ≤ ‖B₂‖ * ‖u‖ * ‖v‖ := fun u v ↦
    ((B₂ u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B₂.le_opNorm u) (norm_nonneg v))
  have ha1 : |B₂ g e₄| ≤ cB * cg * c4 :=
    (nblm g e₄).trans (mul_le_mul (mul_le_mul hB hg (norm_nonneg _) hB0) h4
      (norm_nonneg _) (mul_nonneg hB0 hcg))
  have ha2 : |B₂ H₁g e₃| ≤ cB * c1 * c3 :=
    (nblm H₁g e₃).trans (mul_le_mul (mul_le_mul hB h1 (norm_nonneg _) hB0) h3
      (norm_nonneg _) (mul_nonneg hB0 hc1))
  have ha3 : |(1 / 2 : ℝ) * B₂ e₃ e₃| ≤ (1 / 2 : ℝ) * (cB * c3 * c3) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((nblm e₃ e₃).trans
      (mul_le_mul (mul_le_mul hB h3 (norm_nonneg _) hB0) h3
        (norm_nonneg _) (mul_nonneg hB0 hc3))) (by norm_num)
  linarith [abs_sub (B₂ g e₄ - B₂ H₁g e₃) ((1 / 2 : ℝ) * B₂ e₃ e₃),
    abs_sub (B₂ g e₄) (B₂ H₁g e₃)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma abs_cubic_term_sub_le (B₃ : E → E → E → ℝ)
    (hadd1 : ∀ u₁ u₂ v w, B₃ (u₁ + u₂) v w = B₃ u₁ v w + B₃ u₂ v w)
    (hneg1 : ∀ u v w, B₃ (-u) v w = -B₃ u v w)
    (hadd2 : ∀ u v₁ v₂ w, B₃ u (v₁ + v₂) w = B₃ u v₁ w + B₃ u v₂ w)
    (hneg2 : ∀ u v w, B₃ u (-v) w = -B₃ u v w)
    (hadd3 : ∀ u v w₁ w₂, B₃ u v (w₁ + w₂) = B₃ u v w₁ + B₃ u v w₂)
    (hneg3 : ∀ u v w, B₃ u v (-w) = -B₃ u v w)
    {δ g e₂ H₁g e₃ : E} {cB cg ce2 ce3 : ℝ}
    (hs12 : ∀ u v w : E, B₃ u v w = B₃ v u w) (hs23 : ∀ u v w : E, B₃ u v w = B₃ u w v)
    (hδ : δ = -g + e₂) (he₂ : e₂ = H₁g + e₃)
    (hB : ∀ u v w : E, |B₃ u v w| ≤ cB * ‖u‖ * ‖v‖ * ‖w‖)
    (hg : ‖g‖ ≤ cg) (h2 : ‖e₂‖ ≤ ce2) (h3 : ‖e₃‖ ≤ ce3)
    (hB0 : 0 ≤ cB) (hcg : 0 ≤ cg) (hce2 : 0 ≤ ce2) (hce3 : 0 ≤ ce3) :
    |-(1 / 6 : ℝ) * B₃ δ δ δ - ((1 / 6 : ℝ) * B₃ g g g - (1 / 2 : ℝ) * B₃ g g H₁g)| ≤
      (1 / 2 : ℝ) * (cB * cg * cg * ce3) + (1 / 2 : ℝ) * (cB * ce2 * ce2 * cg) +
        (1 / 6 : ℝ) * (cB * ce2 * ce2 * ce2) := by
  have h3_exp : B₃ δ δ δ = -B₃ g g g + (B₃ e₂ g g + B₃ g e₂ g + B₃ g g e₂) -
      (B₃ e₂ e₂ g + B₃ e₂ g e₂ + B₃ g e₂ e₂) + B₃ e₂ e₂ e₂ := by
    rw [hδ]
    simp_rw [hadd1, hadd2, hadd3, hneg1, hneg2, hneg3]
    ring
  have h3_lin : B₃ e₂ g g + B₃ g e₂ g + B₃ g g e₂ = 3 * B₃ g g H₁g + 3 * B₃ g g e₃ := by
    rw [hs12 e₂ g g, hs23 g e₂ g, he₂, hadd3]; ring
  have halg : -(1 / 6 : ℝ) * B₃ δ δ δ - ((1 / 6 : ℝ) * B₃ g g g - (1 / 2 : ℝ) * B₃ g g H₁g) =
      -(1 / 2 : ℝ) * B₃ g g e₃ + (1 / 6 : ℝ) * (B₃ e₂ e₂ g + B₃ e₂ g e₂ + B₃ g e₂ e₂) -
        (1 / 6 : ℝ) * B₃ e₂ e₂ e₂ := by
    rw [h3_exp, h3_lin]; ring
  rw [halg]
  have hb3 : ∀ {u v w : E} {cu cv cw : ℝ}, ‖u‖ ≤ cu → ‖v‖ ≤ cv → ‖w‖ ≤ cw →
      0 ≤ cu → 0 ≤ cv → 0 ≤ cw → |B₃ u v w| ≤ cB * cu * cv * cw := by
    intro u v w cu cv cw hu hv hw _ _ _
    exact (hB u v w).trans (by gcongr)
  have ha1 : |-(1 / 2 : ℝ) * B₃ g g e₃| ≤ (1 / 2 : ℝ) * (cB * cg * cg * ce3) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hb3 hg hg h3 hcg hcg hce3) (by norm_num)
  have ha2 : |(1 / 6 : ℝ) * (B₃ e₂ e₂ g + B₃ e₂ g e₂ + B₃ g e₂ e₂)| ≤
      (1 / 2 : ℝ) * (cB * ce2 * ce2 * cg) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hb_a := hb3 h2 h2 hg hce2 hce2 hcg
    have hb_b := hb3 h2 hg h2 hce2 hcg hce2
    have hb_c := hb3 hg h2 h2 hcg hce2 hce2
    have hsum : |B₃ e₂ e₂ g + B₃ e₂ g e₂ + B₃ g e₂ e₂| ≤ 3 * (cB * ce2 * ce2 * cg) := by
      have h12 := abs_add_le (B₃ e₂ e₂ g + B₃ e₂ g e₂) (B₃ g e₂ e₂)
      have h1 := abs_add_le (B₃ e₂ e₂ g) (B₃ e₂ g e₂)
      linarith
    linarith
  have ha3 : |(1 / 6 : ℝ) * B₃ e₂ e₂ e₂| ≤ (1 / 6 : ℝ) * (cB * ce2 * ce2 * ce2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hb3 h2 h2 h2 hce2 hce2 hce2) (by norm_num)
  linarith [abs_sub (-(1 / 2 : ℝ) * B₃ g g e₃ +
      (1 / 6 : ℝ) * (B₃ e₂ e₂ g + B₃ e₂ g e₂ + B₃ g e₂ e₂)) ((1 / 6 : ℝ) * B₃ e₂ e₂ e₂),
    abs_add_le (-(1 / 2 : ℝ) * B₃ g g e₃)
      ((1 / 6 : ℝ) * (B₃ e₂ e₂ g + B₃ e₂ g e₂ + B₃ g e₂ e₂))]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma abs_quartic_term_sub_le (B₄ : E → E → E → E → ℝ)
    (hadd1 : ∀ a₁ a₂ b c d, B₄ (a₁ + a₂) b c d = B₄ a₁ b c d + B₄ a₂ b c d)
    (hadd2 : ∀ a b₁ b₂ c d, B₄ a (b₁ + b₂) c d = B₄ a b₁ c d + B₄ a b₂ c d)
    (hadd3 : ∀ a b c₁ c₂ d, B₄ a b (c₁ + c₂) d = B₄ a b c₁ d + B₄ a b c₂ d)
    (hadd4 : ∀ a b c d₁ d₂, B₄ a b c (d₁ + d₂) = B₄ a b c d₁ + B₄ a b c d₂)
    (hneg4 : ∀ a b c d, B₄ (-a) (-b) (-c) (-d) = B₄ a b c d)
    {δ g e₂ : E} {cB cg cδ ce2 : ℝ} (hδ : δ = -g + e₂)
    (hB : ∀ a b c d : E, |B₄ a b c d| ≤ cB * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
    (hg : ‖g‖ ≤ cg) (hδn : ‖δ‖ ≤ cδ) (h2 : ‖e₂‖ ≤ ce2)
    (hB0 : 0 ≤ cB) (hcg : 0 ≤ cg) (hcδ : 0 ≤ cδ) (hce2 : 0 ≤ ce2) :
    |-(1 / 24 : ℝ) * B₄ δ δ δ δ - (-(1 / 24 : ℝ) * B₄ g g g g)| ≤
      (1 / 24 : ℝ) * (cB * ce2 * cδ ^ 3 + cB * cg * ce2 * cδ ^ 2 +
        cB * cg ^ 2 * ce2 * cδ + cB * cg ^ 3 * ce2) := by
  have h4_tel : B₄ δ δ δ δ - B₄ g g g g =
      B₄ e₂ δ δ δ + B₄ (-g) e₂ δ δ + B₄ (-g) (-g) e₂ δ + B₄ (-g) (-g) (-g) e₂ := by
    have hgg : B₄ (-g) (-g) (-g) (-g) = B₄ g g g g := hneg4 g g g g
    have hs1 : B₄ δ δ δ δ = B₄ (-g) δ δ δ + B₄ e₂ δ δ δ := by rw [hδ, hadd1]
    have hs2 : B₄ (-g) δ δ δ = B₄ (-g) (-g) δ δ + B₄ (-g) e₂ δ δ := by rw [hδ, hadd2]
    have hs3 : B₄ (-g) (-g) δ δ = B₄ (-g) (-g) (-g) δ + B₄ (-g) (-g) e₂ δ := by rw [hδ, hadd3]
    have hs4 : B₄ (-g) (-g) (-g) δ = B₄ (-g) (-g) (-g) (-g) + B₄ (-g) (-g) (-g) e₂ := by
      rw [hδ, hadd4]
    linarith
  have hb4 : ∀ {a b c d : E} {ca cb cc cd : ℝ}, ‖a‖ ≤ ca → ‖b‖ ≤ cb → ‖c‖ ≤ cc →
      ‖d‖ ≤ cd → 0 ≤ ca → 0 ≤ cb → 0 ≤ cc → 0 ≤ cd →
      |B₄ a b c d| ≤ cB * ca * cb * cc * cd := fun ha hb hc hd _ _ _ _ ↦
    (hB _ _ _ _).trans (by gcongr)
  have hng : ‖-g‖ ≤ cg := by rwa [norm_neg]
  have hq1 := hb4 h2 hδn hδn hδn hce2 hcδ hcδ hcδ
  have hq2 := hb4 hng h2 hδn hδn hcg hce2 hcδ hcδ
  have hq3 := hb4 hng hng h2 hδn hcg hcg hce2 hcδ
  have hq4 := hb4 hng hng hng h2 hcg hcg hcg hce2
  have halg : -(1 / 24 : ℝ) * B₄ δ δ δ δ - (-(1 / 24 : ℝ) * B₄ g g g g) =
      -(1 / 24 : ℝ) * (B₄ δ δ δ δ - B₄ g g g g) := by ring
  rw [halg, abs_mul, abs_neg, abs_of_nonneg (by norm_num), h4_tel]
  have htri : |B₄ e₂ δ δ δ + B₄ (-g) e₂ δ δ + B₄ (-g) (-g) e₂ δ + B₄ (-g) (-g) (-g) e₂| ≤
      |B₄ e₂ δ δ δ| + |B₄ (-g) e₂ δ δ| + |B₄ (-g) (-g) e₂ δ| + |B₄ (-g) (-g) (-g) e₂| := by
    linarith [abs_add_le (B₄ e₂ δ δ δ + B₄ (-g) e₂ δ δ + B₄ (-g) (-g) e₂ δ) (B₄ (-g) (-g) (-g) e₂),
      abs_add_le (B₄ e₂ δ δ δ + B₄ (-g) e₂ δ δ) (B₄ (-g) (-g) e₂ δ),
      abs_add_le (B₄ e₂ δ δ δ) (B₄ (-g) e₂ δ δ)]
  have hring : cB * ce2 * cδ * cδ * cδ + cB * cg * ce2 * cδ * cδ +
      cB * cg * cg * ce2 * cδ + cB * cg * cg * cg * ce2 =
      cB * ce2 * cδ ^ 3 + cB * cg * ce2 * cδ ^ 2 +
        cB * cg ^ 2 * ce2 * cδ + cB * cg ^ 3 * ce2 := by ring
  linarith

omit [CompleteSpace E] in
private lemma norm_shift_error_bounds
    (H₁ : E →L[ℝ] E) (H₂ : E →L[ℝ] E →L[ℝ] E) (H₃δ : E)
    {g δ Rgrad : E} {M r : ℝ} (hM1 : 1 ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hg : ‖g‖ ≤ M * r) (hδ : ‖δ‖ ≤ 2 * (M * r))
    (hH1 : ‖H₁‖ ≤ M * r) (hH2 : ‖H₂‖ ≤ M * r)
    (hH3 : ‖H₃δ‖ ≤ 8 * (M ^ 4 * r ^ 4)) (hR : ‖Rgrad‖ ≤ M ^ 5 * r ^ 5)
    (hfix : δ + g = -(H₁ δ + (1 / 2 : ℝ) • H₂ δ δ + (1 / 6 : ℝ) • H₃δ + Rgrad)) :
    ‖δ + g‖ ≤ 7 * (M ^ 5 * r ^ 2) ∧
      ‖δ + g - H₁ g‖ ≤ 12 * (M ^ 6 * r ^ 3) ∧
      ‖δ + g - H₁ g - (-H₁ (H₁ g) - (1 / 2 : ℝ) • H₂ g g)‖ ≤ 50 * (M ^ 11 * r ^ 4) := by
  have hM0 : 0 ≤ M := by linarith
  have hMr0 : 0 ≤ M * r := mul_nonneg hM0 hr0
  have hmon (a b c d : ℕ) (hab : a ≤ b) (hcd : d ≤ c) : M ^ a * r ^ c ≤ M ^ b * r ^ d :=
    mul_le_mul (pow_le_pow_right₀ hM1 hab) (pow_le_pow_of_le_one hr0 hr1 hcd)
      (pow_nonneg hr0 c) (pow_nonneg hM0 b)
  have nblm : ∀ u v : E, ‖H₂ u v‖ ≤ ‖H₂‖ * ‖u‖ * ‖v‖ := fun u v ↦
    ((H₂ u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H₂.le_opNorm u) (norm_nonneg v))
  have hH2δ : ‖(1 / 2 : ℝ) • H₂ δ δ‖ ≤ 2 * (M ^ 3 * r ^ 3) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖H₂ δ δ‖
        ≤ (1 / 2 : ℝ) * ((M * r) * (2 * (M * r)) * (2 * (M * r))) :=
          mul_le_mul_of_nonneg_left ((nblm δ δ).trans
            (mul_le_mul (mul_le_mul hH2 hδ (norm_nonneg _) hMr0) hδ
              (norm_nonneg _) (by positivity))) (by norm_num)
      _ = 2 * (M ^ 3 * r ^ 3) := by ring
  have hH3δ_le : ‖(1 / 6 : ℝ) • H₃δ‖ ≤ (4 / 3 : ℝ) * (M ^ 4 * r ^ 4) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 6 : ℝ) * ‖H₃δ‖
        ≤ (1 / 6 : ℝ) * (8 * (M ^ 4 * r ^ 4)) := mul_le_mul_of_nonneg_left hH3 (by norm_num)
      _ = (4 / 3 : ℝ) * (M ^ 4 * r ^ 4) := by ring
  have htri4 : ∀ u₁ u₂ u₃ u₄ : E, ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ :=
    fun u₁ u₂ u₃ u₄ ↦ by
      linarith [norm_add_le (u₁ + u₂ + u₃) u₄, norm_add_le (u₁ + u₂) u₃, norm_add_le u₁ u₂]
  have he2 : ‖δ + g‖ ≤ 7 * (M ^ 5 * r ^ 2) := by
    have h1 : ‖H₁ δ‖ ≤ 2 * (M ^ 5 * r ^ 2) :=
      (H₁.le_opNorm δ).trans ((mul_le_mul hH1 hδ (norm_nonneg _) hMr0).trans
        ((by ring : (M * r) * (2 * (M * r)) = 2 * (M ^ 2 * r ^ 2)) ▸
          mul_le_mul_of_nonneg_left (hmon 2 5 2 2 (by norm_num) le_rfl) (by norm_num)))
    have h2 := mul_le_mul_of_nonneg_left (hmon 3 5 3 2 (by norm_num) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := mul_le_mul_of_nonneg_left (hmon 4 5 4 2 (by norm_num) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have h4 := hmon 5 5 5 2 le_rfl (by norm_num)
    have htri := htri4 (H₁ δ) ((1 / 2 : ℝ) • H₂ δ δ) ((1 / 6 : ℝ) • H₃δ) Rgrad
    have hpos : 0 ≤ M ^ 5 * r ^ 2 := by positivity
    rw [hfix, norm_neg]
    linarith
  have he3_eq : δ + g - H₁ g =
      -(H₁ (δ + g) + (1 / 2 : ℝ) • H₂ δ δ + (1 / 6 : ℝ) • H₃δ + Rgrad) := by
    have hδ_e2 : δ = -g + (δ + g) := by abel
    have hH1_split : H₁ δ = -H₁ g + H₁ (δ + g) := by
      calc H₁ δ = H₁ (-g + (δ + g)) := by rw [← hδ_e2]
        _ = -H₁ g + H₁ (δ + g) := by rw [map_add, map_neg]
    calc δ + g - H₁ g
        = -(H₁ δ + (1 / 2 : ℝ) • H₂ δ δ + (1 / 6 : ℝ) • H₃δ + Rgrad) - H₁ g := by rw [hfix]
      _ = _ := by rw [hH1_split]; abel
  have he3 : ‖δ + g - H₁ g‖ ≤ 12 * (M ^ 6 * r ^ 3) := by
    have h1 : ‖H₁ (δ + g)‖ ≤ 7 * (M ^ 6 * r ^ 3) :=
      (H₁.le_opNorm _).trans ((mul_le_mul hH1 he2 (norm_nonneg _) hMr0).trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left (hmon 3 6 3 3 (by norm_num) le_rfl)
      (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := mul_le_mul_of_nonneg_left (hmon 4 6 4 3 (by norm_num) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have h4 := hmon 5 6 5 3 (by norm_num) (by norm_num)
    have htri := htri4 (H₁ (δ + g)) ((1 / 2 : ℝ) • H₂ δ δ) ((1 / 6 : ℝ) • H₃δ) Rgrad
    have hpos : 0 ≤ M ^ 6 * r ^ 3 := by positivity
    rw [he3_eq, norm_neg]
    linarith
  have he4 : ‖δ + g - H₁ g - (-H₁ (H₁ g) - (1 / 2 : ℝ) • H₂ g g)‖ ≤ 50 * (M ^ 11 * r ^ 4) := by
    have he4_eq : δ + g - H₁ g - (-H₁ (H₁ g) - (1 / 2 : ℝ) • H₂ g g) =
        -(H₁ (δ + g - H₁ g) + (1 / 2 : ℝ) • (H₂ δ δ - H₂ g g) + (1 / 6 : ℝ) • H₃δ + Rgrad) := by
      conv_lhs => rw [he3_eq]
      rw [map_sub, smul_sub]; abel
    have h1 : ‖H₁ (δ + g - H₁ g)‖ ≤ 12 * (M ^ 11 * r ^ 4) :=
      (H₁.le_opNorm _).trans ((mul_le_mul hH1 he3 (norm_nonneg _) hMr0).trans
        ((by ring : (M * r) * (12 * (M ^ 6 * r ^ 3)) = 12 * (M ^ 7 * r ^ 4)) ▸
          mul_le_mul_of_nonneg_left (hmon 7 11 4 4 (by norm_num) le_rfl) (by norm_num)))
    have hH2_diff : H₂ δ δ - H₂ g g =
        H₂ (δ + g) (-g) + H₂ (-g) (δ + g) + H₂ (δ + g) (δ + g) := by
      have hδ_e2 : δ = -g + (δ + g) := by abel
      have hgg : H₂ (-g) (-g) = H₂ g g := by simp
      calc H₂ δ δ - H₂ g g
          = H₂ (-g + (δ + g)) (-g + (δ + g)) - H₂ (-g) (-g) := by rw [← hδ_e2, hgg]
        _ = _ := by simp only [map_add, add_apply]; abel
    have hH2_diff_le : ‖(1 / 2 : ℝ) • (H₂ δ δ - H₂ g g)‖ ≤ 32 * (M ^ 11 * r ^ 4) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hH2_diff]
      have ha1 : ‖H₂ (δ + g) (-g)‖ ≤ 7 * (M ^ 11 * r ^ 4) :=
        (nblm _ _).trans (by
          rw [norm_neg]
          exact (mul_le_mul (mul_le_mul hH2 he2 (norm_nonneg _) hMr0) hg
            (norm_nonneg _) (by positivity)).trans
            ((by ring : (M * r) * (7 * (M ^ 5 * r ^ 2)) * (M * r) = 7 * (M ^ 7 * r ^ 4)) ▸
              mul_le_mul_of_nonneg_left (hmon 7 11 4 4 (by norm_num) le_rfl) (by norm_num)))
      have ha2 : ‖H₂ (-g) (δ + g)‖ ≤ 7 * (M ^ 11 * r ^ 4) :=
        (nblm _ _).trans (by
          rw [norm_neg]
          exact (mul_le_mul (mul_le_mul hH2 hg (norm_nonneg _) hMr0) he2
            (norm_nonneg _) (by positivity)).trans
            ((by ring : (M * r) * (M * r) * (7 * (M ^ 5 * r ^ 2)) = 7 * (M ^ 7 * r ^ 4)) ▸
              mul_le_mul_of_nonneg_left (hmon 7 11 4 4 (by norm_num) le_rfl) (by norm_num)))
      have ha3 : ‖H₂ (δ + g) (δ + g)‖ ≤ 49 * (M ^ 11 * r ^ 4) :=
        (nblm _ _).trans
          ((mul_le_mul (mul_le_mul hH2 he2 (norm_nonneg _) hMr0) he2
            (norm_nonneg _) (by positivity)).trans
            ((by ring : (M * r) * (7 * (M ^ 5 * r ^ 2)) * (7 * (M ^ 5 * r ^ 2)) =
                49 * (M ^ 11 * r ^ 5)) ▸
              mul_le_mul_of_nonneg_left (hmon 11 11 5 4 le_rfl (by norm_num)) (by norm_num)))
      have hsum : ‖H₂ (δ + g) (-g) + H₂ (-g) (δ + g) + H₂ (δ + g) (δ + g)‖ ≤
          63 * (M ^ 11 * r ^ 4) := by
        linarith [norm_add_le (H₂ (δ + g) (-g) + H₂ (-g) (δ + g)) (H₂ (δ + g) (δ + g)),
          norm_add_le (H₂ (δ + g) (-g)) (H₂ (-g) (δ + g))]
      have hpos : 0 ≤ M ^ 11 * r ^ 4 := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left (hmon 4 11 4 4 (by norm_num) le_rfl)
      (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have h4 := hmon 5 11 5 4 (by norm_num) (by norm_num)
    have htri := htri4 (H₁ (δ + g - H₁ g)) ((1 / 2 : ℝ) • (H₂ δ δ - H₂ g g))
      ((1 / 6 : ℝ) • H₃δ) Rgrad
    have hpos : 0 ≤ M ^ 11 * r ^ 4 := by positivity
    rw [he4_eq, norm_neg]
    linarith
  exact ⟨he2, he3, he4⟩

private lemma abs_perturb_conjugate_expansion_le {η : E → ℝ}
    (hη : ContDiff.IsContDiffBoundedVal 5 η) {M r : ℝ} (hM1 : 1 ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_norm : ContDiff.contDiffBoundedNorm 5 η ≤ M * r) (x δ : E)
    (hδ_fix : δ = -gradient η (x + δ)) (hδ_norm : ‖δ‖ ≤ 2 * ‖gradient η x‖) :
    let g := gradient η x
    let H₁ := fderiv ℝ (gradient η) x
    let H₂ := fderiv ℝ (fderiv ℝ (gradient η)) x
    let e₃₀ := -H₁ (H₁ g) - (1 / 2 : ℝ) • H₂ g g
    |((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖δ‖ ^ 2 - η (x + δ)) -
      (((1 / 2 : ℝ) * ‖x‖ ^ 2 - η x + (1 / 2 : ℝ) * ‖g‖ ^ 2 -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ η) x g g +
          (1 / 2 : ℝ) * ‖H₁ g‖ ^ 2 +
          (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x g g g) +
        (-⟪H₁ g, e₃₀⟫ + fderiv ℝ (fderiv ℝ η) x g e₃₀ -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ η) x (H₁ g) (H₁ g) -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x g g (H₁ g) -
          (1 / 24 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x g g g g))| ≤
      1000 * (M ^ 16 * r ^ 6) := by
  intro g H₁ H₂ e₃₀
  have hM0 : 0 ≤ M := by linarith
  have hMr0 : 0 ≤ M * r := mul_nonneg hM0 hr0
  have hmon (a b c d : ℕ) (hab : a ≤ b) (hcd : d ≤ c) : M ^ a * r ^ c ≤ M ^ b * r ^ d :=
    mul_le_mul (pow_le_pow_right₀ hM1 hab) (pow_le_pow_of_le_one hr0 hr1 hcd)
      (pow_nonneg hr0 c) (pow_nonneg hM0 b)
  let e : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he_op : ‖e‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul]; exact ((InnerProductSpace.toDual ℝ E).symm.norm_map L).le
  have he_grad : gradient η = fun s ↦ e (fderiv ℝ η s) := rfl
  obtain ⟨hg1, hg2⟩ := norm_fderiv12_comp_le e he_op hη x
  have hd1 : ‖fderiv ℝ η x‖ ≤ ContDiff.contDiffBoundedNorm 5 η := norm_fderiv1_le hη x
  have hd2 : ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ ContDiff.contDiffBoundedNorm 5 η := norm_fderiv2_le hη x
  set B₂ := fderiv ℝ (fderiv ℝ η) x
  have hg_le : ‖g‖ ≤ M * r := by
    rw [show g = gradient η x from rfl, TauCeti.norm_gradient_eq_norm_fderiv]
    exact hd1.trans hη_norm
  have hδ_le : ‖δ‖ ≤ 2 * (M * r) := hδ_norm.trans (by linarith)
  have hH1_le : ‖H₁‖ ≤ M * r := hg1.trans hη_norm
  have hH2_le : ‖H₂‖ ≤ M * r := hg2.trans hη_norm
  have hB2_le : ‖B₂‖ ≤ M * r := hd2.trans hη_norm
  have hH3_bd : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient η))) x δ δ δ‖ ≤ 8 * (M ^ 4 * r ^ 4) := by
    have hcomp := norm_fderiv3_comp_apply_le e he_op hη x δ δ δ
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient η))) x δ δ δ‖
        ≤ ContDiff.contDiffBoundedNorm 5 η * ‖δ‖ * ‖δ‖ * ‖δ‖ := hcomp
      _ ≤ (M * r) * (2 * (M * r)) * (2 * (M * r)) * (2 * (M * r)) := by gcongr
      _ = 8 * (M ^ 4 * r ^ 4) := by ring
  have hRgrad : ‖ContDiff.taylorRemainder3 (gradient η) x δ‖ ≤ M ^ 5 * r ^ 5 := by
    have ht3 := norm_taylorRemainder3_comp_le e he_op hη x δ
    calc ‖ContDiff.taylorRemainder3 (gradient η) x δ‖
        ≤ (ContDiff.contDiffBoundedNorm 5 η / 24) * ‖δ‖ ^ 4 := ht3
      _ ≤ (M * r / 24) * (2 * (M * r)) ^ 4 := by gcongr
      _ = (16 / 24 : ℝ) * (M ^ 5 * r ^ 5) := by ring
      _ ≤ 1 * (M ^ 5 * r ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = M ^ 5 * r ^ 5 := one_mul _
  have hgrad_exp : δ + g =
      -(H₁ δ + (1 / 2 : ℝ) • H₂ δ δ +
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient η))) x δ δ δ +
        ContDiff.taylorRemainder3 (gradient η) x δ) := by
    have ht :=
      ContDiff.eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3
        (gradient η) x δ
    have hgrad_neg : -gradient η (x + δ) =
        -(g + H₁ δ + (1 / 2 : ℝ) • H₂ δ δ +
          (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient η))) x δ δ δ +
          ContDiff.taylorRemainder3 (gradient η) x δ) := congrArg Neg.neg ht
    calc δ + g = -gradient η (x + δ) + g := congrArg (· + g) hδ_fix
      _ = _ := by rw [hgrad_neg]; abel
  obtain ⟨he₂_le, he₃_le, he₄_le⟩ := norm_shift_error_bounds H₁ H₂
    (fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient η))) x δ δ δ) hM1 hr0 hr1
    hg_le hδ_le hH1_le hH2_le hH3_bd hRgrad hgrad_exp
  have hRη : |taylorRemainder4Real η x δ| ≤ 1 * (M ^ 16 * r ^ 6) := by
    calc |taylorRemainder4Real η x δ|
        ≤ (ContDiff.contDiffBoundedNorm 5 η / 120) * ‖δ‖ ^ 5 := abs_taylorRemainder4Real_le hη x δ
      _ ≤ (M * r / 120) * (2 * (M * r)) ^ 5 := by gcongr
      _ = (32 / 120 : ℝ) * (M ^ 6 * r ^ 6) := by ring
      _ ≤ 1 * (M ^ 16 * r ^ 6) :=
          mul_le_mul (by norm_num) (hmon 6 16 6 6 (by norm_num) le_rfl) (by positivity) zero_le_one
  have hH1g_le : ‖H₁ g‖ ≤ M ^ 2 * r ^ 2 :=
    (H₁.le_opNorm g).trans ((mul_le_mul hH1_le hg_le (norm_nonneg _) hMr0).trans_eq (by ring))
  have hδ_e2 : δ = -g + (δ + g) := by abel
  have he2_e3 : δ + g = H₁ g + (δ + g - H₁ g) := by abel
  have he3_e4 : δ + g - H₁ g = e₃₀ + (δ + g - H₁ g - e₃₀) := by abel
  have hfd : fderiv ℝ η x δ = ⟪g, δ⟫ := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hd1_x : DifferentiableAt ℝ (fderiv ℝ η) x :=
    ((hη.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero x
  have hB2_H1 : B₂ g (H₁ g) = ‖H₁ g‖ ^ 2 := by
    rw [← inner_fderiv_gradient_eq_fderiv_two hd1_x, real_inner_self_eq_norm_sq]
  have hT1 : |-(1 / 2 : ℝ) * ‖δ‖ ^ 2 - ⟪g, δ⟫ -
      ((1 / 2 : ℝ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * ‖H₁ g‖ ^ 2 - ⟪H₁ g, e₃₀⟫)| ≤
      122 * (M ^ 16 * r ^ 6) := by
    calc |-(1 / 2 : ℝ) * ‖δ‖ ^ 2 - ⟪g, δ⟫ -
          ((1 / 2 : ℝ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * ‖H₁ g‖ ^ 2 - ⟪H₁ g, e₃₀⟫)|
        ≤ M ^ 2 * r ^ 2 * (50 * (M ^ 11 * r ^ 4)) + 1 / 2 * (12 * (M ^ 6 * r ^ 3)) ^ 2 :=
          abs_quad_term_sub_le hδ_e2 he2_e3 he3_e4 hH1g_le he₃_le he₄_le
      _ = 50 * (M ^ 13 * r ^ 6) + 72 * (M ^ 12 * r ^ 6) := by ring
      _ ≤ 50 * (M ^ 16 * r ^ 6) + 72 * (M ^ 16 * r ^ 6) :=
          add_le_add (mul_le_mul_of_nonneg_left (hmon 13 16 6 6 (by norm_num) le_rfl) (by norm_num))
            (mul_le_mul_of_nonneg_left (hmon 12 16 6 6 (by norm_num) le_rfl) (by norm_num))
      _ = 122 * (M ^ 16 * r ^ 6) := by ring
  have hT2 : |-(1 / 2 : ℝ) * B₂ δ δ -
      (-(1 / 2 : ℝ) * B₂ g g + ‖H₁ g‖ ^ 2 + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ (H₁ g) (H₁ g))| ≤
      134 * (M ^ 16 * r ^ 6) := by
    calc |-(1 / 2 : ℝ) * B₂ δ δ -
          (-(1 / 2 : ℝ) * B₂ g g + ‖H₁ g‖ ^ 2 + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ (H₁ g) (H₁ g))|
        ≤ M * r * (M * r) * (50 * (M ^ 11 * r ^ 4)) +
          M * r * (M ^ 2 * r ^ 2) * (12 * (M ^ 6 * r ^ 3)) +
          1 / 2 * (M * r * (12 * (M ^ 6 * r ^ 3)) * (12 * (M ^ 6 * r ^ 3))) :=
          abs_hess_term_sub_le B₂ (fderiv_two_symm (hη.contDiff.of_le (by norm_num)) x)
            hB2_H1 hδ_e2 he2_e3 he3_e4 hB2_le hg_le hH1g_le he₃_le he₄_le
            hMr0 hMr0 (by positivity) (by positivity)
      _ = 50 * (M ^ 13 * r ^ 6) + 12 * (M ^ 9 * r ^ 6) + 72 * (M ^ 13 * r ^ 7) := by ring
      _ ≤ 50 * (M ^ 16 * r ^ 6) + 12 * (M ^ 16 * r ^ 6) + 72 * (M ^ 16 * r ^ 6) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hmon 13 16 6 6 (by norm_num) le_rfl) (by norm_num))
            (mul_le_mul_of_nonneg_left (hmon 9 16 6 6 (by norm_num) le_rfl) (by norm_num)))
            (mul_le_mul_of_nonneg_left (hmon 13 16 7 6 (by norm_num) (by norm_num)) (by norm_num))
      _ = 134 * (M ^ 16 * r ^ 6) := by ring
  have hη3 : ContDiff ℝ 3 η := hη.contDiff.of_le (by norm_num)
  let B₃ : E → E → E → ℝ := fun u v w ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ η)) x u v w
  obtain ⟨h3a1, h3n1, h3a2, h3n2, h3a3, h3n3⟩ := fderiv3_map_add_neg η x
  have hB3_bd : ∀ u v w : E, |B₃ u v w| ≤ (M * r) * ‖u‖ * ‖v‖ * ‖w‖ := fun u v w ↦
    (norm_fderiv3_apply_le hη x u v w).trans (by gcongr)
  have hT3 : |-(1 / 6 : ℝ) * B₃ δ δ δ - ((1 / 6 : ℝ) * B₃ g g g - (1 / 2 : ℝ) * B₃ g g (H₁ g))| ≤
      88 * (M ^ 16 * r ^ 6) := by
    calc |-(1 / 6 : ℝ) * B₃ δ δ δ - ((1 / 6 : ℝ) * B₃ g g g - (1 / 2 : ℝ) * B₃ g g (H₁ g))|
        ≤ 1 / 2 * (M * r * (M * r) * (M * r) * (12 * (M ^ 6 * r ^ 3))) +
          1 / 2 * (M * r * (7 * (M ^ 5 * r ^ 2)) * (7 * (M ^ 5 * r ^ 2)) * (M * r)) +
          1 / 6 * (M * r * (7 * (M ^ 5 * r ^ 2)) * (7 * (M ^ 5 * r ^ 2)) *
            (7 * (M ^ 5 * r ^ 2))) :=
          abs_cubic_term_sub_le B₃ h3a1 h3n1 h3a2 h3n2 h3a3 h3n3
            (fderiv_three_symm_12 hη3 x) (fderiv_three_symm_23 hη3 x)
            hδ_e2 he2_e3 hB3_bd hg_le he₂_le he₃_le hMr0 hMr0 (by positivity) (by positivity)
      _ = 6 * (M ^ 9 * r ^ 6) + (49 / 2 : ℝ) * (M ^ 12 * r ^ 6) +
          (343 / 6 : ℝ) * (M ^ 16 * r ^ 7) := by ring
      _ ≤ 6 * (M ^ 16 * r ^ 6) + (49 / 2 : ℝ) * (M ^ 16 * r ^ 6) +
          (343 / 6 : ℝ) * (M ^ 16 * r ^ 6) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hmon 9 16 6 6 (by norm_num) le_rfl) (by norm_num))
            (mul_le_mul_of_nonneg_left (hmon 12 16 6 6 (by norm_num) le_rfl) (by norm_num)))
            (mul_le_mul_of_nonneg_left (hmon 16 16 7 6 le_rfl (by norm_num)) (by norm_num))
      _ = (6 + 49 / 2 + 343 / 6 : ℝ) * (M ^ 16 * r ^ 6) := by ring
      _ ≤ 88 * (M ^ 16 * r ^ 6) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  let B₄ : E → E → E → E → ℝ := fun a b c d ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) x a b c d
  obtain ⟨h4a1, h4a2, h4a3, h4a4, h4n4⟩ := fderiv4_map_add_neg η x
  have hB4_bd : ∀ a b c d : E, |B₄ a b c d| ≤ (M * r) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := fun a b c d ↦
    (norm_fderiv4_apply_le hη x a b c d).trans (by gcongr)
  have hT4 : |-(1 / 24 : ℝ) * B₄ δ δ δ δ - (-(1 / 24 : ℝ) * B₄ g g g g)| ≤
      5 * (M ^ 16 * r ^ 6) := by
    calc |-(1 / 24 : ℝ) * B₄ δ δ δ δ - (-(1 / 24 : ℝ) * B₄ g g g g)|
        ≤ 1 / 24 *
          (M * r * (7 * (M ^ 5 * r ^ 2)) * (2 * (M * r)) ^ 3 +
            M * r * (M * r) * (7 * (M ^ 5 * r ^ 2)) * (2 * (M * r)) ^ 2 +
            M * r * (M * r) ^ 2 * (7 * (M ^ 5 * r ^ 2)) * (2 * (M * r)) +
            M * r * (M * r) ^ 3 * (7 * (M ^ 5 * r ^ 2))) :=
          abs_quartic_term_sub_le B₄ h4a1 h4a2 h4a3 h4a4 h4n4 hδ_e2 hB4_bd hg_le hδ_le he₂_le
            hMr0 hMr0 (by positivity) (by positivity)
      _ = (35 / 8 : ℝ) * (M ^ 9 * r ^ 6) := by ring
      _ ≤ 5 * (M ^ 16 * r ^ 6) :=
          mul_le_mul (by norm_num) (hmon 9 16 6 6 (by norm_num) le_rfl)
            (by positivity) (by norm_num)
  let d1 : ℝ := -(1 / 2 : ℝ) * ‖δ‖ ^ 2 - ⟪g, δ⟫ -
    ((1 / 2 : ℝ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * ‖H₁ g‖ ^ 2 - ⟪H₁ g, e₃₀⟫)
  let d2 : ℝ := -(1 / 2 : ℝ) * B₂ δ δ -
    (-(1 / 2 : ℝ) * B₂ g g + ‖H₁ g‖ ^ 2 + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ (H₁ g) (H₁ g))
  let d3 : ℝ := -(1 / 6 : ℝ) * B₃ δ δ δ - ((1 / 6 : ℝ) * B₃ g g g - (1 / 2 : ℝ) * B₃ g g (H₁ g))
  let d4 : ℝ := -(1 / 24 : ℝ) * B₄ δ δ δ δ - (-(1 / 24 : ℝ) * B₄ g g g g)
  have hdiff_eq : ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖δ‖ ^ 2 - η (x + δ)) -
      (((1 / 2 : ℝ) * ‖x‖ ^ 2 - η x + (1 / 2 : ℝ) * ‖g‖ ^ 2 - (1 / 2 : ℝ) * B₂ g g +
          (1 / 2 : ℝ) * ‖H₁ g‖ ^ 2 + (1 / 6 : ℝ) * B₃ g g g) +
        (-⟪H₁ g, e₃₀⟫ + B₂ g e₃₀ - (1 / 2 : ℝ) * B₂ (H₁ g) (H₁ g) -
          (1 / 2 : ℝ) * B₃ g g (H₁ g) - (1 / 24 : ℝ) * B₄ g g g g)) =
      d1 + d2 + d3 + d4 - taylorRemainder4Real η x δ := by
    have hη_exp : η (x + δ) = η x + fderiv ℝ η x δ + (1 / 2 : ℝ) * B₂ δ δ +
        (1 / 6 : ℝ) * B₃ δ δ δ + (1 / 24 : ℝ) * B₄ δ δ δ δ + taylorRemainder4Real η x δ := by
      simp only [taylorRemainder4Real, B₂, B₃, B₄]; ring
    dsimp only [d1, d2, d3, d4]
    rw [hη_exp, hfd]; ring
  rw [hdiff_eq]
  have hs1 := abs_sub (d1 + d2 + d3 + d4) (taylorRemainder4Real η x δ)
  have hs2 := abs_add_le (d1 + d2 + d3) d4
  have hs3 := abs_add_le (d1 + d2) d3
  have hs4 := abs_add_le d1 d2
  have hpos : 0 ≤ M ^ 16 * r ^ 6 := by positivity
  linarith

/-- Uniform `O((|y| + |Δt|)^6)` Taylor approximation of the partial Fenchel conjugate
`(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal` by
`fpfConjugatePoly4 + fpfConjugateOdd5` on the small-parameter region. -/
theorem abs_conjugate_sub_poly4_sub_odd5_le
    {ϕ ψ : E → ℝ} (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ)
    (hψ : ContDiff.IsContDiffBoundedVal 5 ψ) :
    ∃ C > 0, ∀ (x : E) (y dt : ℝ),
      |y| * ContDiff.contDiffBoundedNorm 5 ϕ + |dt| * ContDiff.contDiffBoundedNorm 5 ψ ≤ 1 / 4 →
      |y| + |dt| ≤ 1 →
      |(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal -
        (fpfConjugatePoly4 ϕ ψ x y dt + fpfConjugateOdd5 ϕ ψ x y dt)| ≤
        C * (|y| + |dt|) ^ 6 := by
  let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
  have hM1 : 1 ≤ M := by
    have h0 := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    linarith
  refine ⟨1000 * M ^ 16, by positivity, fun x y dt hsmall hr1 ↦ ?_⟩
  have hr0 : 0 ≤ |y| + |dt| := add_nonneg (abs_nonneg y) (abs_nonneg dt)
  have hη_norm : ContDiff.contDiffBoundedNorm 5 (fpfPerturb ϕ ψ y dt) ≤ M * (|y| + |dt|) := by
    have h1 : ContDiff.contDiffBoundedNorm 5 ϕ ≤ M := by
      have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
      dsimp [M]; linarith
    have h2 : ContDiff.contDiffBoundedNorm 5 ψ ≤ M := by
      have hm := le_max_right (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
      dsimp [M]; linarith
    calc ContDiff.contDiffBoundedNorm 5 (fpfPerturb ϕ ψ y dt)
        ≤ |y| * ContDiff.contDiffBoundedNorm 5 ϕ + |dt| * ContDiff.contDiffBoundedNorm 5 ψ :=
          contDiffBoundedNorm_fpfPerturb_le hϕ hψ y dt
      _ ≤ |y| * M + |dt| * M := by gcongr
      _ = M * (|y| + |dt|) := by ring
  obtain ⟨δ, hδ_fix, hδ_norm, hconj_eq⟩ :=
    exists_shift_realPartialFenchelConjugate hϕ hψ hsmall x
  rw [hconj_eq, fpfConjugatePoly4_def, fpfConjugateOdd5_def, fpfShiftCorrection3_def]
  simpa only [mul_assoc] using
    abs_perturb_conjugate_expansion_le (isContDiffBoundedVal_fpfPerturb hϕ hψ y dt)
      hM1 hr0 hr1 hη_norm x δ hδ_fix hδ_norm

end TaylorExpansion

end Papers.arxiv_2203_11869
