module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05618.Model
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# SEIR Immigration Multi-Compartment Model: Well-Posedness and Jacobian Analysis

Formalization of Chapter 2, Section 2.3 of Vamsi et al., *A Mathematical Modeling Study of
COVID-19 With Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **Box Picard–Lindelöf**: `picardLindelof_box_existsUnique`, `lipschitzOnWith_of_fderiv_bound`,
  `picardLindelof_box_existsUnique_of_fderiv`,
  `picardLindelof_box_existsUnique_of_continuous_fderiv`.
- **Jacobians**: `seirJacobianFixedN`, `seirJacobian`, `hasFDerivAt_seirFieldFixedN`,
  `hasFDerivAt_seirField`, `continuousOn_seirJacobian`, `continuousOn_toEuclideanCLM_seirJacobian`,
  `exists_bound_seirJacobian_of_isCompact`.
- **Well-posedness**: `locallyLipschitzOn_seirField`,
  `exists_local_seirSol_of_picardLindelof_box`, `existsUnique_seirSolOn`,
  `existsUnique_globalSEIRSol`, `existsUnique_globalSEIRSol_in_posFeasibleRegion`,
  `existsUnique_globalSEIRSol_pos`.
- **Witnesses & source discrepancies**: `paperBaseline_existsUnique_globalSEIRSol`,
  `erratum_sec2_jacobian_discrepancies`, `erratum_sec2_jacobian_discrepancies_baseline`.

## Source correspondence & discrepancies

- `Chapters/chapter02.tex` (Section 2.3, Eq. (2.3.1)–(2.3.2)).
- Source discrepancies: Section 2.3 treats `N` as constant and prints incorrect entries in
  `∂f₁/∂S_u`, `∂f₂/∂S_u`, `∂f₅/∂I_u`, `∂f₆/∂I_u`, `|∂f₆/∂I_r|`, `∂f₇/∂S_r`, `∂f₇/∂I_r` (plus typos
  `β₁`, `s_r`, `R_7`, `f₂`, `f₁`), witnessed by `erratum_sec2_jacobian_discrepancies` and
  repaired by `seirJacobianFixedN`, `seirJacobian`, and `hasFDerivAt_seirField`. -/

public section

namespace Papers.arxiv_2205_05618

open Filter Function Metric Real Set
open scoped NNReal Topology

/-! ## 1. Box Picard–Lindelöf Existence and Uniqueness -/
section BoxPicardLindelof

/-- **Local Picard–Lindelöf existence and uniqueness on a closed box** of any real Banach space
`E` (`0 < a`, `0 < b`, `0 ≤ K`). -/
theorem picardLindelof_box_existsUnique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b K t₀ : ℝ} {x₀ : E} {f : ℝ → E → E} (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K)
    (hf_cont : ∀ x ∈ closedBall x₀ b, ContinuousOn (fun t ↦ f t x) (Icc (t₀ - a) (t₀ + a)))
    (hf_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ x₁ ∈ closedBall x₀ b, ∀ x₂ ∈ closedBall x₀ b,
      ‖f t x₂ - f t x₁‖ ≤ K * ‖x₂ - x₁‖) :
    ∃ δ ∈ Ioc 0 a, ∃ x : ℝ → E, ContinuousOn x (Icc (t₀ - δ) (t₀ + δ)) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ b) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivWithinAt x (f t (x t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) → y t₀ = x₀ →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), y t ∈ closedBall x₀ b) →
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t) →
        EqOn y x (Icc (t₀ - δ) (t₀ + δ))) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont x₀ (mem_closedBall_self hb.le))
  let L : ℝ := max M₀ 0 + K * b
  have hL0 : 0 ≤ L := add_nonneg (le_max_right _ _) (mul_nonneg hK hb.le)
  let δ : ℝ := min a (b / (L + 1)); have hδ_pos : 0 < δ := lt_min ha (div_pos hb (by linarith))
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (t₀ - a) (t₀ + a) := Icc_subset_Icc
    (by linarith [min_le_left a (b / (L + 1))]) (by linarith [min_le_left a (b / (L + 1))])
  let t0Icc : Icc (t₀ - δ) (t₀ + δ) := ⟨t₀, by linarith, by linarith⟩
  let bnn : ℝ≥0 := ⟨b, hb.le⟩; let Knn : ℝ≥0 := ⟨K, hK⟩; let Lnn : ℝ≥0 := ⟨L, hL0⟩
  have hpl : IsPicardLindelof f t0Icc x₀ bnn 0 Lnn Knn :=
    { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, show (Knn : ℝ) = K from rfl]
        exact hf_lip t (hsub ht) x₂ hx₂ x₁ hx₁
      continuousOn := fun x hx ↦ (hf_cont x hx).mono hsub
      norm_le := fun t ht x hx ↦ calc ‖f t x‖
        _ ≤ ‖f t x - f t x₀‖ + ‖f t x₀‖ := norm_le_norm_sub_add _ _
        _ ≤ K * ‖x - x₀‖ + M₀ := add_le_add (hf_lip t (hsub ht) x₀
            (mem_closedBall_self hb.le) x hx) (hM₀ t (hsub ht))
        _ ≤ K * b + max M₀ 0 := add_le_add (mul_le_mul_of_nonneg_left
            (mem_closedBall_iff_norm.mp hx) hK) (le_max_left _ _)
        _ = L := add_comm _ _
      mul_max_le := by
        simp only [t0Icc, add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_zero, sub_zero]
        calc L * δ ≤ L * (b / (L + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL0
          _ = (L / (L + 1)) * b := by ring
          _ ≤ 1 * b := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
              hb.le
          _ = b := one_mul b }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  let x : ℝ → E := α.compProj
  have hx_cont : ContinuousOn x (Icc (t₀ - δ) (t₀ + δ)) := α.continuous_compProj.continuousOn
  have hx0 : x t₀ = x₀ := by rw [show x t₀ = α.compProj t0Icc from rfl,
    ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hx_ball : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ b :=
    fun t _ ↦ α.compProj_mem_closedBall hpl.mul_max_le
  have hx_deriv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivWithinAt x (f t (x t)) (Icc (t₀ - δ) (t₀ + δ)) t := fun t ht ↦ by
    refine (ODE.hasDerivWithinAt_picard_Icc t0Icc.2 hpl.continuousOn_uncurry hx_cont hx_ball x₀
      ht).congr_of_mem (fun t' ht' ↦ ?_) ht
    change α.compProj t' = ODE.picard f t₀ x₀ α.compProj t'
    rw [ODE.FunSpace.compProj_of_mem ht']; nth_rw 1 [← hα]; rfl
  refine ⟨δ, ⟨hδ_pos, min_le_left _ _⟩, x, hx_cont, hx0, hx_ball, hx_deriv,
    fun y hy_cont hy0 hy_ball hy_deriv ↦ ODE_solution_unique_of_mem_Icc (v := f)
      (s := fun _ ↦ closedBall x₀ b) (K := Knn) (fun t ht ↦ hpl.lipschitzOnWith t
        (Ioo_subset_Icc_self ht)) ⟨by linarith, by linarith⟩ hy_cont hy_deriv
      (fun t ht ↦ hy_ball t (Ioo_subset_Icc_self ht)) hx_cont (fun t ht ↦ (hx_deriv t
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun t ht ↦ hx_ball t (Ioo_subset_Icc_self ht)) (hy0.trans hx0.symm)⟩

/-- Mean-value Lipschitz bound on a convex set from a uniform bound on the Fréchet derivative. -/
theorem lipschitzOnWith_of_fderiv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} {f' : E → E →L[ℝ] F} {K : ℝ} (hK : 0 ≤ K)
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf'_bound : ∀ x ∈ s, ‖f' x‖ ≤ K) : LipschitzOnWith ⟨K, hK⟩ f s :=
  hs.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hf fun x hx ↦ hf'_bound x hx

/-- Box Picard–Lindelöf existence and uniqueness from bounded Fréchet derivatives. -/
theorem picardLindelof_box_existsUnique_of_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b K t₀ : ℝ} {x₀ : E} {f : ℝ → E → E} {f' : ℝ → E → (E →L[ℝ] E)}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K)
    (hf_cont : ∀ x ∈ closedBall x₀ b, ContinuousOn (fun t ↦ f t x) (Icc (t₀ - a) (t₀ + a)))
    (hf_deriv : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ x ∈ closedBall x₀ b,
      HasFDerivWithinAt (f t) (f' t x) (closedBall x₀ b) x)
    (hf'_bound : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ x ∈ closedBall x₀ b, ‖f' t x‖ ≤ K) :
    ∃ δ ∈ Ioc 0 a, ∃ x : ℝ → E, ContinuousOn x (Icc (t₀ - δ) (t₀ + δ)) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ b) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivWithinAt x (f t (x t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) → y t₀ = x₀ →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), y t ∈ closedBall x₀ b) →
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t) →
        EqOn y x (Icc (t₀ - δ) (t₀ + δ))) :=
  picardLindelof_box_existsUnique ha hb hK hf_cont fun t ht _ hx₁ _ hx₂ ↦
    (lipschitzOnWith_of_fderiv_bound hK (convex_closedBall x₀ b)
      (hf_deriv t ht) (hf'_bound t ht)).norm_sub_le hx₂ hx₁

/-- On a proper real Banach space, continuity of `(t, x) ↦ f' t x` on the compact box
`[t₀ - a, t₀ + a] ×ˢ closedBall x₀ b` yields local existence and uniqueness. -/
theorem picardLindelof_box_existsUnique_of_continuous_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {a b t₀ : ℝ} {x₀ : E} {f : ℝ → E → E} {f' : ℝ → E → (E →L[ℝ] E)} (ha : 0 < a) (hb : 0 < b)
    (hf_cont : ∀ x ∈ closedBall x₀ b, ContinuousOn (fun t ↦ f t x) (Icc (t₀ - a) (t₀ + a)))
    (hf_deriv : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ x ∈ closedBall x₀ b,
      HasFDerivWithinAt (f t) (f' t x) (closedBall x₀ b) x)
    (hf'_cont : ContinuousOn (uncurry f') (Icc (t₀ - a) (t₀ + a) ×ˢ closedBall x₀ b)) :
    ∃ δ ∈ Ioc 0 a, ∃ x : ℝ → E, ContinuousOn x (Icc (t₀ - δ) (t₀ + δ)) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ b) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivWithinAt x (f t (x t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) → y t₀ = x₀ →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), y t ∈ closedBall x₀ b) →
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t) →
        EqOn y x (Icc (t₀ - δ) (t₀ + δ))) := by
  let ⟨K₀, hK₀⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ b)).exists_bound_of_continuousOn
    hf'_cont
  exact picardLindelof_box_existsUnique_of_fderiv ha hb (le_max_right K₀ 0) hf_cont hf_deriv
    fun t ht x hx ↦ (hK₀ (t, x) ⟨ht, hx⟩).trans (le_max_left K₀ 0)

end BoxPicardLindelof
/-! ## 2. Exact 9×9 Jacobians via `Matrix.toEuclideanCLM` -/
section Jacobian

/-- Exact `9 × 9` Jacobian matrix of the fixed-population vector field `seirFieldFixedN`. -/
noncomputable def seirJacobianFixedN (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) : Matrix Compartment Compartment ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | .Su, .Su => -params.β * x .Iu / N - params.μc - params.m | .Su, .Iu => -params.β * x .Su / N
    | .Eu, .Su => params.β * x .Iu / N | .Eu, .Eu => -(params.k + params.μc + params.m)
    | .Eu, .Iu => params.β * x .Su / N | .Iu, .Eu => params.k | .Iu, .Iu => -(params.γ + params.μc)
    | .Ru, .Iu => params.γ | .Ru, .Ru => -params.μc
    | .Qr, .Su => params.p * params.m | .Qr, .Eu => params.p * params.m | .Qr, .Qr => -params.d₁
    | .Sr, .Su => (1 - params.p) * params.m | .Sr, .Sr => -params.β * x .Ir / N - params.μc
    | .Sr, .Ir => -params.β * x .Sr / N | .Er, .Eu => (1 - params.p) * params.m
    | .Er, .Sr => params.β * x .Ir / N | .Er, .Er => -(params.k + params.μc)
    | .Er, .Ir => params.β * x .Sr / N | .Ir, .Er => params.k
    | .Ir, .Ir => -(params.γ + params.μc) | .Rr, .Ir => params.γ | .Rr, .Rr => -params.μc
    | _, _ => 0

/-- Defining equality for `seirJacobianFixedN`. -/
theorem seirJacobianFixedN_def (params : Params) (N : ℝ) (x : EuclideanSpace ℝ Compartment) :
    seirJacobianFixedN params N x =
      Matrix.of fun i j ↦ seirJacobianFixedN params N x i j := by rfl

/-- Entrywise evaluation of `seirJacobianFixedN`. -/
@[simp, grind =]
theorem seirJacobianFixedN_apply (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) (i j : Compartment) :
    seirJacobianFixedN params N x i j = match i, j with
      | .Su, .Su => -params.β * x .Iu / N - params.μc - params.m
      | .Su, .Iu => -params.β * x .Su / N | .Eu, .Su => params.β * x .Iu / N
      | .Eu, .Eu => -(params.k + params.μc + params.m) | .Eu, .Iu => params.β * x .Su / N
      | .Iu, .Eu => params.k | .Iu, .Iu => -(params.γ + params.μc)
      | .Ru, .Iu => params.γ | .Ru, .Ru => -params.μc
      | .Qr, .Su => params.p * params.m | .Qr, .Eu => params.p * params.m | .Qr, .Qr => -params.d₁
      | .Sr, .Su => (1 - params.p) * params.m | .Sr, .Sr => -params.β * x .Ir / N - params.μc
      | .Sr, .Ir => -params.β * x .Sr / N | .Er, .Eu => (1 - params.p) * params.m
      | .Er, .Sr => params.β * x .Ir / N | .Er, .Er => -(params.k + params.μc)
      | .Er, .Ir => params.β * x .Sr / N | .Ir, .Er => params.k
      | .Ir, .Ir => -(params.γ + params.μc) | .Rr, .Ir => params.γ | .Rr, .Rr => -params.μc
      | _, _ => 0 := by rfl

/-- Exact `9 × 9` Jacobian of `seirField params` at `x` (`N = totalPop x`), with `∂N/∂x_j = 1`. -/
noncomputable def seirJacobian (params : Params) (x : EuclideanSpace ℝ Compartment) :
    Matrix Compartment Compartment ℝ :=
  let N := totalPop x
  Matrix.of fun i j ↦ match i, j with
    | .Su, .Su => -params.β * (x .Iu * (N - x .Su) / N ^ 2) - params.μc - params.m
    | .Su, .Iu => -params.β * (x .Su * (N - x .Iu) / N ^ 2)
    | .Su, _  => params.β * (x .Su * x .Iu / N ^ 2)
    | .Eu, .Su => params.β * (x .Iu * (N - x .Su) / N ^ 2)
    | .Eu, .Eu => -params.β * (x .Su * x .Iu / N ^ 2) - (params.k + params.μc + params.m)
    | .Eu, .Iu => params.β * (x .Su * (N - x .Iu) / N ^ 2)
    | .Eu, _  => -params.β * (x .Su * x .Iu / N ^ 2)
    | .Iu, .Eu => params.k | .Iu, .Iu => -(params.γ + params.μc) | .Ru, .Iu => params.γ
    | .Ru, .Ru => -params.μc | .Qr, .Su => params.p * params.m | .Qr, .Eu => params.p * params.m
    | .Qr, .Qr => -params.d₁
    | .Sr, .Su => (1 - params.p) * params.m + params.β * (x .Sr * x .Ir / N ^ 2)
    | .Sr, .Sr => -params.β * (x .Ir * (N - x .Sr) / N ^ 2) - params.μc
    | .Sr, .Ir => -params.β * (x .Sr * (N - x .Ir) / N ^ 2)
    | .Sr, _  => params.β * (x .Sr * x .Ir / N ^ 2)
    | .Er, .Eu => (1 - params.p) * params.m - params.β * (x .Sr * x .Ir / N ^ 2)
    | .Er, .Sr => params.β * (x .Ir * (N - x .Sr) / N ^ 2)
    | .Er, .Er => -params.β * (x .Sr * x .Ir / N ^ 2) - (params.k + params.μc)
    | .Er, .Ir => params.β * (x .Sr * (N - x .Ir) / N ^ 2)
    | .Er, _  => -params.β * (x .Sr * x .Ir / N ^ 2) | .Ir, .Er => params.k
    | .Ir, .Ir => -(params.γ + params.μc) | .Rr, .Ir => params.γ
    | .Rr, .Rr => -params.μc | _, _ => 0

/-- Defining equality for `seirJacobian`. -/
theorem seirJacobian_def (params : Params) (x : EuclideanSpace ℝ Compartment) :
    seirJacobian params x = Matrix.of fun i j ↦ seirJacobian params x i j := by rfl

/-- Entrywise evaluation of `seirJacobian`. -/
@[simp, grind =]
theorem seirJacobian_apply (params : Params) (x : EuclideanSpace ℝ Compartment)
    (i j : Compartment) :
    seirJacobian params x i j =
      let N := totalPop x
      match i, j with
      | .Su, .Su => -params.β * (x .Iu * (N - x .Su) / N ^ 2) - params.μc - params.m
      | .Su, .Iu => -params.β * (x .Su * (N - x .Iu) / N ^ 2)
      | .Su, _  => params.β * (x .Su * x .Iu / N ^ 2)
      | .Eu, .Su => params.β * (x .Iu * (N - x .Su) / N ^ 2)
      | .Eu, .Eu => -params.β * (x .Su * x .Iu / N ^ 2) - (params.k + params.μc + params.m)
      | .Eu, .Iu => params.β * (x .Su * (N - x .Iu) / N ^ 2)
      | .Eu, _  => -params.β * (x .Su * x .Iu / N ^ 2)
      | .Iu, .Eu => params.k | .Iu, .Iu => -(params.γ + params.μc) | .Ru, .Iu => params.γ
      | .Ru, .Ru => -params.μc | .Qr, .Su => params.p * params.m | .Qr, .Eu => params.p * params.m
      | .Qr, .Qr => -params.d₁
      | .Sr, .Su => (1 - params.p) * params.m + params.β * (x .Sr * x .Ir / N ^ 2)
      | .Sr, .Sr => -params.β * (x .Ir * (N - x .Sr) / N ^ 2) - params.μc
      | .Sr, .Ir => -params.β * (x .Sr * (N - x .Ir) / N ^ 2)
      | .Sr, _  => params.β * (x .Sr * x .Ir / N ^ 2)
      | .Er, .Eu => (1 - params.p) * params.m - params.β * (x .Sr * x .Ir / N ^ 2)
      | .Er, .Sr => params.β * (x .Ir * (N - x .Sr) / N ^ 2)
      | .Er, .Er => -params.β * (x .Sr * x .Ir / N ^ 2) - (params.k + params.μc)
      | .Er, .Ir => params.β * (x .Sr * (N - x .Ir) / N ^ 2)
      | .Er, _  => -params.β * (x .Sr * x .Ir / N ^ 2) | .Ir, .Er => params.k
      | .Ir, .Ir => -(params.γ + params.μc) | .Rr, .Ir => params.γ | .Rr, .Rr => -params.μc
      | _, _ => 0 := by rfl

private noncomputable def coordCLM (c : Compartment) : EuclideanSpace ℝ Compartment →L[ℝ] ℝ :=
  EuclideanSpace.proj c
private lemma coordCLM_apply (c : Compartment) (x : EuclideanSpace ℝ Compartment) :
    coordCLM c x = x c := rfl
private noncomputable def totalPopCLM : EuclideanSpace ℝ Compartment →L[ℝ] ℝ :=
  ∑ c : Compartment, coordCLM c
private lemma totalPopCLM_apply (v : EuclideanSpace ℝ Compartment) :
    totalPopCLM v = totalPop v := by simp [totalPop_def, totalPopCLM, coordCLM_apply]
private lemma hasFDerivAt_coordMul (a : ℝ) (c : Compartment) (x : EuclideanSpace ℝ Compartment) :
    HasFDerivAt (fun y : EuclideanSpace ℝ Compartment ↦ a * y c) (a • coordCLM c) x :=
  ((coordCLM c).hasFDerivAt.const_smul a).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [coordCLM_apply])

private lemma hasFDerivAt_seirCommon (params : Params)
    {N : EuclideanSpace ℝ Compartment → ℝ} {x : EuclideanSpace ℝ Compartment}
    {M : Matrix Compartment Compartment ℝ} {q₁' q₂' : EuclideanSpace ℝ Compartment →L[ℝ] ℝ}
    (hq₁ : HasFDerivAt (fun y ↦ params.β * y .Su * y .Iu / N y) q₁' x)
    (hq₂ : HasFDerivAt (fun y ↦ params.β * y .Sr * y .Ir / N y) q₂' x)
    (hrow : ∀ i ∈ ({.Su, .Eu, .Sr, .Er} : Finset Compartment), ∀ v : EuclideanSpace ℝ Compartment,
      (match i with
        | .Su => -q₁' - params.μc • coordCLM .Su - params.m • coordCLM .Su
        | .Eu => q₁' - params.k • coordCLM .Eu - params.μc • coordCLM .Eu - params.m • coordCLM .Eu
        | .Sr => ((1 - params.p) * params.m) • coordCLM .Su - q₂' - params.μc • coordCLM .Sr
        | _ => ((1 - params.p) * params.m) • coordCLM .Eu + q₂' -
            params.k • coordCLM .Er - params.μc • coordCLM .Er) v = ∑ j, M i j * v j)
    (hlin : ∀ i ∈ ({.Iu, .Ru, .Qr, .Ir, .Rr} : Finset Compartment),
      ∀ j, M i j = seirJacobianFixedN params 1 x i j) :
    HasFDerivAt (fun y ↦ seirFieldFixedN params (N y) y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x := by
  let hd (a : ℝ) (c : Compartment) := hasFDerivAt_coordMul a c x
  let L : Compartment → EuclideanSpace ℝ Compartment →L[ℝ] ℝ := fun i ↦ match i with
    | .Su => -q₁' - params.μc • coordCLM .Su - params.m • coordCLM .Su
    | .Eu => q₁' - params.k • coordCLM .Eu - params.μc • coordCLM .Eu - params.m • coordCLM .Eu
    | .Iu => params.k • coordCLM .Eu - params.γ • coordCLM .Iu - params.μc • coordCLM .Iu
    | .Ru => params.γ • coordCLM .Iu - params.μc • coordCLM .Ru
    | .Qr => (params.p * params.m) • coordCLM .Su + (params.p * params.m) • coordCLM .Eu -
        params.d₁ • coordCLM .Qr
    | .Sr => ((1 - params.p) * params.m) • coordCLM .Su - q₂' - params.μc • coordCLM .Sr
    | .Er => ((1 - params.p) * params.m) • coordCLM .Eu + q₂' - params.k • coordCLM .Er -
        params.μc • coordCLM .Er
    | .Ir => params.k • coordCLM .Er - params.γ • coordCLM .Ir - params.μc • coordCLM .Ir
    | .Rr => params.γ • coordCLM .Ir - params.μc • coordCLM .Rr
  have hpi : HasFDerivAt (fun y ↦ WithLp.ofLp (seirFieldFixedN params (N y) y))
      (ContinuousLinearMap.pi L) x := hasFDerivAt_pi.mpr fun i ↦ by
    cases i
    · simp_rw [seirFieldFixedN_Su]
      exact ((((hasFDerivAt_const params.b₁ x).fun_sub hq₁).fun_sub (hd params.μc .Su)).fun_sub
        (hd params.m .Su)).congr_fderiv (by ext w; simp [L])
    · simp_rw [seirFieldFixedN_Eu]
      exact ((hq₁.fun_sub (hd params.k .Eu)).fun_sub (hd params.μc .Eu)).fun_sub (hd params.m .Eu)
    · simp_rw [seirFieldFixedN_Iu]
      exact ((hd params.k .Eu).fun_sub (hd params.γ .Iu)).fun_sub (hd params.μc .Iu)
    · simp_rw [seirFieldFixedN_Ru]
      exact (hd params.γ .Iu).fun_sub (hd params.μc .Ru)
    · have hqr : (fun y ↦ seirFieldFixedN params (N y) y .Qr) = fun y ↦ params.p * params.m *
          y .Su + params.p * params.m * y .Eu - params.d₁ * y .Qr := funext fun y ↦ by
        simp [seirFieldFixedN_Qr]; ring
      exact hqr ▸ ((hd (params.p * params.m) .Su).fun_add
        (hd (params.p * params.m) .Eu)).fun_sub (hd params.d₁ .Qr)
    · simp_rw [seirFieldFixedN_Sr]
      exact ((hd ((1 - params.p) * params.m) .Su).fun_sub hq₂).fun_sub (hd params.μc .Sr)
    · simp_rw [seirFieldFixedN_Er]
      exact (((hd ((1 - params.p) * params.m) .Eu).fun_add hq₂).fun_sub
        (hd params.k .Er)).fun_sub (hd params.μc .Er)
    · simp_rw [seirFieldFixedN_Ir]
      exact ((hd params.k .Er).fun_sub (hd params.γ .Ir)).fun_sub (hd params.μc .Ir)
    · simp_rw [seirFieldFixedN_Rr]
      exact (hd params.γ .Ir).fun_sub (hd params.μc .Rr)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Compartment ↦ ℝ)).symm
  have he : e.toContinuousLinearMap.comp (ContinuousLinearMap.pi L) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    ext v i
    have hlin_row c (hc : c ∈ ({.Iu, .Ru, .Qr, .Ir, .Rr} : Finset Compartment)) :
        L c v = ∑ j, M c j * v j := by
      have hM := hlin c hc; rw [sum_compartment]
      fin_cases hc <;> simp [hM, L, coordCLM_apply] <;> ring
    simp only [e, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply]
    change L i v = _
    cases i <;> first
      | exact hrow .Su (by simp) v | exact hrow .Eu (by simp) v
      | exact hrow .Sr (by simp) v | exact hrow .Er (by simp) v
      | exact hlin_row .Iu (by simp) | exact hlin_row .Ru (by simp)
      | exact hlin_row .Qr (by simp) | exact hlin_row .Ir (by simp)
      | exact hlin_row .Rr (by simp)
  rw [← he]; exact e.toContinuousLinearMap.hasFDerivAt.comp x hpi

private lemma hasFDerivAt_beta_mul_div_const (β N : ℝ) (a b : Compartment)
    (x : EuclideanSpace ℝ Compartment) : HasFDerivAt (fun y ↦ β * y a * y b / N)
      ((β / N) • (x a • coordCLM b + x b • coordCLM a)) x :=
  ((((coordCLM a).hasFDerivAt (x := x)).fun_mul ((coordCLM b).hasFDerivAt (x := x))).const_smul
    (β / N)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [coordCLM_apply, Pi.smul_apply, smul_eq_mul]; ring)
private lemma hasFDerivAt_beta_mul_div_totalPop {x : EuclideanSpace ℝ Compartment}
    (hx : totalPop x ≠ 0) (β : ℝ) (a b : Compartment) :
    HasFDerivAt (fun y ↦ β * y a * y b / totalPop y) ((β / totalPop x) •
      (x a • coordCLM b + x b • coordCLM a) -
      (β * x a * x b / totalPop x ^ 2) • totalPopCLM) x := by
  have htot : HasFDerivAt totalPop totalPopCLM x := (show totalPop =
    (totalPopCLM : EuclideanSpace ℝ Compartment → ℝ) from funext fun y ↦
      (totalPopCLM_apply y).symm) ▸ totalPopCLM.hasFDerivAt
  have hdiv := (((coordCLM a).hasFDerivAt.fun_mul (coordCLM b).hasFDerivAt).fun_mul
    ((hasFDerivAt_inv hx).comp x htot)).const_smul β
  dsimp only [coordCLM_apply, Function.comp_apply] at hdiv
  have hclm : β • ((x a * x b) • ((ContinuousLinearMap.toSpanSingleton ℝ
        (-(totalPop x ^ 2)⁻¹)).comp totalPopCLM) + (totalPop x)⁻¹ • (x a • coordCLM b +
      x b • coordCLM a)) = (β / totalPop x) • (x a • coordCLM b + x b • coordCLM a) -
      (β * x a * x b / totalPop x ^ 2) • totalPopCLM := by
    ext v; simp only [FunLike.coe_smul, add_apply, FunLike.coe_sub, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hclm] at hdiv; exact hdiv.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- `seirFieldFixedN params N` is Fréchet differentiable everywhere on
`EuclideanSpace ℝ Compartment` with derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobianFixedN ...)`. -/
theorem hasFDerivAt_seirFieldFixedN (params : Params) (N : ℝ) (x : EuclideanSpace ℝ Compartment) :
    HasFDerivAt (seirFieldFixedN params N)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobianFixedN params N x)) x :=
  hasFDerivAt_seirCommon params (N := fun _ ↦ N)
    (hasFDerivAt_beta_mul_div_const params.β N .Su .Iu x)
    (hasFDerivAt_beta_mul_div_const params.β N .Sr .Ir x)
    (fun i hi v ↦ by fin_cases hi <;> (rw [sum_compartment]; simp [coordCLM_apply]; ring))
    (fun i hi j ↦ by fin_cases hi <;> cases j <;> rfl)

/-- `seirField params` is Fréchet differentiable at every point `x` with `totalPop x ≠ 0`. -/
theorem hasFDerivAt_seirField_of_ne_zero (params : Params) {x : EuclideanSpace ℝ Compartment}
    (hx : totalPop x ≠ 0) :
    HasFDerivAt (seirField params)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x)) x := by
  have h_eq : seirField params = fun y ↦ seirFieldFixedN params (totalPop y) y :=
    funext fun y ↦ seirField_def params y
  rw [h_eq]
  exact hasFDerivAt_seirCommon params (N := totalPop)
    (hasFDerivAt_beta_mul_div_totalPop hx params.β .Su .Iu)
    (hasFDerivAt_beta_mul_div_totalPop hx params.β .Sr .Ir)
    (fun i hi v ↦ by fin_cases hi <;> (rw [sum_compartment]; simp [totalPopCLM_apply,
      coordCLM_apply, totalPop_def, sum_compartment]; field_simp [hx]; ring))
    (fun i hi j ↦ by fin_cases hi <;> cases j <;> rfl)

/-- `seirField params` is Fréchet differentiable at every point of `posPopRegion` with derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x)`. -/
theorem hasFDerivAt_seirField (params : Params) {x : EuclideanSpace ℝ Compartment}
    (hx : x ∈ posPopRegion) :
    HasFDerivAt (seirField params)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x)) x :=
  hasFDerivAt_seirField_of_ne_zero params hx.ne'

/-- Every entry `(i, j)` of `seirJacobian params` is continuous on `posPopRegion`. -/
theorem continuousOn_seirJacobian (params : Params) (i j : Compartment) :
    ContinuousOn (fun x ↦ seirJacobian params x i j) posPopRegion := by
  have hproj c : ContinuousOn (fun x : EuclideanSpace ℝ Compartment ↦ x c) posPopRegion :=
    (EuclideanSpace.proj c).continuous.continuousOn
  have hpop := continuous_totalPop.continuousOn (s := posPopRegion); have hpow := hpop.pow 2
  have hne : ∀ x ∈ posPopRegion, totalPop x ^ 2 ≠ 0 := fun x hx ↦ pow_ne_zero 2 hx.ne'
  have hq (c : ℝ) a b : ContinuousOn (fun x ↦ c * (x a * x b / totalPop x ^ 2)) posPopRegion :=
    continuousOn_const.mul (((hproj a).mul (hproj b)).div hpow hne)
  have hqs (c : ℝ) a b : ContinuousOn
      (fun x ↦ c * (x a * (totalPop x - x b) / totalPop x ^ 2)) posPopRegion :=
    continuousOn_const.mul (((hproj a).mul (hpop.sub (hproj b))).div hpow hne)
  cases i <;> cases j <;> simp only [seirJacobian_apply]
  all_goals first
    | exact continuousOn_const | exact hq _ _ _ | exact hqs _ _ _
    | exact ((hqs _ _ _).sub continuousOn_const).sub continuousOn_const
    | exact (hq _ _ _).sub continuousOn_const | exact (hqs _ _ _).sub continuousOn_const
    | exact continuousOn_const.add (hq _ _ _) | exact continuousOn_const.sub (hq _ _ _)

/-- The Jacobian operator `x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x)` is
continuous on `posPopRegion`. -/
theorem continuousOn_toEuclideanCLM_seirJacobian (params : Params) :
    ContinuousOn (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x))
      posPopRegion :=
  (Matrix.continuous_toEuclideanCLM (ι := Compartment) (𝕜 := ℝ)).continuousOn.comp
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      continuousOn_seirJacobian params i j) (mapsTo_univ _ _)

/-- On any compact subset `D ⊆ posPopRegion`, the Fréchet derivative operator and all 81 Jacobian
entries are uniformly bounded. -/
theorem exists_bound_seirJacobian_of_isCompact (params : Params)
    {D : Set (EuclideanSpace ℝ Compartment)} (hD : IsCompact D) (hD_sub : D ⊆ posPopRegion) :
    ∃ K ≥ (0 : ℝ), (∀ x ∈ D, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x)‖ ≤ K) ∧
      (∀ x ∈ D, ∀ i j : Compartment, |seirJacobian params x i j| ≤ K) := by
  obtain ⟨K_op, hK_op⟩ := hD.exists_bound_of_continuousOn
    ((continuousOn_toEuclideanCLM_seirJacobian params).mono hD_sub)
  have h_entry : ∀ i j : Compartment, ∃ C : ℝ, ∀ x ∈ D, |seirJacobian params x i j| ≤ C := by
    intro i j; simpa only [Real.norm_eq_abs] using hD.exists_bound_of_continuousOn
      ((continuousOn_seirJacobian params i j).mono hD_sub)
  choose C hC using h_entry
  refine ⟨max (max K_op 0) (∑ i, ∑ j, max (C i j) 0), le_trans (le_max_right _ _)
    (le_max_left _ _), fun x hx ↦ (hK_op x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun x hx i j ↦ ((hC i j x hx).trans (le_max_left _ _)).trans <| (Finset.single_le_sum
      (f := fun b ↦ max (C i b) 0) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)).trans <|
    (Finset.single_le_sum (f := fun a ↦ ∑ b, max (C a b) 0) (fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans (le_max_right _ _)⟩

end Jacobian
/-! ## 3. Local and Global Existence and Uniqueness of SEIR Solutions -/
section SEIRWellPosedness

/-- `seirField params` is locally Lipschitz on the open half-space `posPopRegion`. -/
theorem locallyLipschitzOn_seirField (params : Params) :
    LocallyLipschitzOn posPopRegion (seirField params) := fun x hx ↦ by
  have hx_pos : 0 < totalPop x := hx
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
    (continuous_totalPop.continuousAt (x := x)) (totalPop x / 2) (half_pos hx_pos)
  have hball : ∀ y ∈ closedBall x (δ / 2), totalPop x / 2 ≤ totalPop y := fun y hy ↦ by
    have hdiff := hδ_lt ((mem_closedBall.mp hy).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff; linarith
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_seirField_slab params (half_pos hx_pos)
    (add_nonneg (norm_nonneg x) (half_pos hδ).le)
  refine ⟨⟨L, hL0⟩, closedBall x (δ / 2),
    (isOpen_posPopRegion.nhdsWithin_eq hx).symm ▸ closedBall_mem_nhds x (half_pos hδ),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact hL y z (hball y hy) (hball z hz)
    ((norm_le_norm_sub_add y x).trans (by linarith [mem_closedBall_iff_norm.mp hy]))
    ((norm_le_norm_sub_add z x).trans (by linarith [mem_closedBall_iff_norm.mp hz]))

/-- Local Picard–Lindelöf existence and uniqueness for `seirField params` on
`closedBall x₀ b ⊆ posPopRegion`. -/
theorem exists_local_seirSol_of_picardLindelof_box (params : Params)
    {x₀ : EuclideanSpace ℝ Compartment} {a b t₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hball : closedBall x₀ b ⊆ posPopRegion) :
    ∃ δ ∈ Ioc 0 a, ∃ x : ℝ → EuclideanSpace ℝ Compartment,
      ContinuousOn x (Icc (t₀ - δ) (t₀ + δ)) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ b) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt x (seirField params (x t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ Compartment, ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) →
        y t₀ = x₀ → (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), y t ∈ closedBall x₀ b) →
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (seirField params (y t)) t) →
        EqOn y x (Icc (t₀ - δ) (t₀ + δ))) :=
  picardLindelof_box_existsUnique_of_continuous_fderiv (f := fun _ ↦ seirField params)
    (f' := fun _ x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (seirJacobian params x)) ha hb
    (fun _ _ ↦ continuousOn_const)
    (fun _ _ _ hx ↦ (hasFDerivAt_seirField params (hball hx)).hasFDerivWithinAt)
    ((continuousOn_toEuclideanCLM_seirJacobian params).comp continuousOn_snd
      fun _ hp ↦ hball hp.2)

private noncomputable def seirFieldSafe (params : Params) (ε₀ B : ℝ) (hB : 0 ≤ B)
    (y : EuclideanSpace ℝ Compartment) : EuclideanSpace ℝ Compartment :=
  let yPos := ODE.clampCube hB y
  seirFieldFixedN params (max (totalPop yPos) ε₀) yPos
private lemma seirFieldSafe_eq_seirField {params : Params} {ε₀ B : ℝ} (hB : 0 ≤ B)
    {y : EuclideanSpace ℝ Compartment} (hy_box : y ∈ ODE.boxCube Compartment 0 B)
    (hy_pop : ε₀ ≤ totalPop y) : seirFieldSafe params ε₀ B hB y = seirField params y := by
  dsimp only [seirFieldSafe]
  rw [ODE.clampCube_eq_self hB hy_box, max_eq_left hy_pop, seirField_def]
private lemma abs_mul_div_max_sub_le {ε₀ B : ℝ} (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    {u v : EuclideanSpace ℝ Compartment} (hu : u ∈ ODE.boxCube Compartment 0 B)
    (hv : v ∈ ODE.boxCube Compartment 0 B) (a b : Compartment) :
    |u a * u b / max (totalPop u) ε₀ - v a * v b / max (totalPop v) ε₀| ≤
      (2 * B / ε₀ + 9 * B ^ 2 / ε₀ ^ 2) * ‖u - v‖ := by
  let Nu := max (totalPop u) ε₀; let Nv := max (totalPop v) ε₀
  have hNu := le_max_right (totalPop u) ε₀; have hNv := le_max_right (totalPop v) ε₀
  have hNu_pos := hε₀.trans_le hNu; have hNv_pos := hε₀.trans_le hNv
  have hNu_ne : Nu ≠ 0 := hNu_pos.ne'; have hNv_ne : Nv ≠ 0 := hNv_pos.ne'
  have hid : u a * u b / Nu - v a * v b / Nv = ((u a - v a) * u b + v a * (u b - v b)) / Nu +
      v a * v b * (Nv - Nu) / (Nu * Nv) := by field_simp [hNu_ne, hNv_ne]; ring
  have hN_diff : |Nv - Nu| ≤ 9 * ‖u - v‖ := calc |Nv - Nu|
    _ ≤ |totalPop v - totalPop u| := abs_max_sub_max_le_abs _ _ _
    _ = |∑ c : Compartment, (v - u) c| := by rw [← totalPop_sub, totalPop_def]
    _ ≤ ∑ c : Compartment, |(v - u) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Compartment, ‖u - v‖ := Finset.sum_le_sum fun c _ ↦ by
        simpa only [norm_sub_rev] using abs_coord_le_norm (v - u) c
    _ = 9 * ‖u - v‖ := by simp [card_compartment]
  have habs {w : EuclideanSpace ℝ Compartment} (hw : w ∈ ODE.boxCube Compartment 0 B) c :
      |w c| ≤ B := by rw [abs_of_nonneg (hw c).1]; exact (hw c).2
  have hnum1 : |(u a - v a) * u b + v a * (u b - v b)| ≤ 2 * B * ‖u - v‖ := by
    have hna : |u a - v a| * |u b| ≤ ‖u - v‖ * B := by
      simpa only [PiLp.sub_apply] using mul_le_mul (abs_coord_le_norm (u - v) a) (habs hu b)
        (abs_nonneg _) (norm_nonneg _)
    have hnb : |v a| * |u b - v b| ≤ B * ‖u - v‖ := by
      simpa only [PiLp.sub_apply] using mul_le_mul (habs hv a) (abs_coord_le_norm (u - v) b)
        (abs_nonneg _) hB
    have hadd := abs_add_le ((u a - v a) * u b) (v a * (u b - v b))
    rw [abs_mul, abs_mul] at hadd; linarith only [hadd, hna, hnb]
  have h1 : |((u a - v a) * u b + v a * (u b - v b)) / Nu| ≤ (2 * B / ε₀) * ‖u - v‖ := by
    rw [abs_div, abs_of_pos hNu_pos]; exact (div_le_div₀ (by positivity) hnum1 hε₀ hNu).trans_eq
      (by ring)
  have h2 : |v a * v b * (Nv - Nu) / (Nu * Nv)| ≤ (9 * B ^ 2 / ε₀ ^ 2) * ‖u - v‖ := by
    rw [abs_div, abs_of_pos (mul_pos hNu_pos hNv_pos)]
    have hnum2 : |v a * v b * (Nv - Nu)| ≤ 9 * B ^ 2 * ‖u - v‖ := by
      rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul (habs hv a) (habs hv b)
        (abs_nonneg _) hB) hN_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) hnum2 (pow_pos hε₀ 2)
      (by rw [sq]; exact mul_le_mul hNu hNv hε₀.le hNu_pos.le)).trans_eq (by ring)
  rw [hid]; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
private lemma abs_sum4_le {x₁ x₂ x₃ x₄ b₁ b₂ b₃ b₄ B N : ℝ} (hN : 0 ≤ N) (h₁ : |x₁| ≤ b₁ * N)
    (h₂ : |x₂| ≤ b₂ * N) (h₃ : |x₃| ≤ b₃ * N) (h₄ : |x₄| ≤ b₄ * N) (hb : b₁ + b₂ + b₃ + b₄ ≤ B) :
    |x₁ + x₂ + x₃ + x₄| ≤ B * N :=
  ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
    le_rfl)) le_rfl)).trans <| (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans
    (by rw [← add_mul, ← add_mul, ← add_mul]; gcongr)
private lemma exists_lipschitzWith_seirFieldSafe (params : Params) {ε₀ B : ℝ}
    (hε₀ : 0 < ε₀) (hB : 0 ≤ B) : ∃ L : ℝ≥0, LipschitzWith L (seirFieldSafe params ε₀ B hB) := by
  let Q := 2 * B / ε₀ + 9 * B ^ 2 / ε₀ ^ 2
  let M := |params.β| * Q + |params.μc| + |params.m| + |params.k| + |params.γ| +
    |params.d₁| + |params.p * params.m| + |(1 - params.p) * params.m|
  refine ⟨NNReal.mk (9 * (2 * M)) (by positivity), LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  let u := ODE.clampCube hB y; let v := ODE.clampCube hB z
  have hu := ODE.clampCube_mem_boxCube hB y; have hv := ODE.clampCube_mem_boxCube hB z
  let Nu := max (totalPop u) ε₀; let Nv := max (totalPop v) ε₀
  have hβQ : 0 ≤ |params.β| * Q := by positivity
  have ha1 := abs_nonneg params.μc; have ha2 := abs_nonneg params.m; have ha3 := abs_nonneg params.k
  have ha4 := abs_nonneg params.γ; have ha5 := abs_nonneg params.d₁
  have ha6 := abs_nonneg (params.p * params.m); have ha7 := abs_nonneg ((1 - params.p) * params.m)
  let N := ‖u - v‖; have hN : 0 ≤ N := norm_nonneg _; let d (c : Compartment) := u c - v c
  let q₁ := params.β * (u .Su * u .Iu / Nu - v .Su * v .Iu / Nv)
  let q₂ := params.β * (u .Sr * u .Ir / Nu - v .Sr * v .Ir / Nv)
  have hl (α : ℝ) c : |α * d c| ≤ |α| * N := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (u - v) c) (abs_nonneg α)
  have hn (α : ℝ) c : |-(α * d c)| ≤ |α| * N := by rw [abs_neg]; exact hl α c
  have h0 : |(0 : ℝ)| ≤ 0 * N := by simp
  have hq a b : |params.β * (u a * u b / Nu - v a * v b / Nv)| ≤ |params.β| * Q * N := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mul_div_max_sub_le hε₀ hB hu hv a b) (abs_nonneg _)
  have hqn₁ := (abs_neg q₁).trans_le (hq .Su .Iu); have hqn₂ := (abs_neg q₂).trans_le (hq .Sr .Ir)
  let pm := params.p * params.m; let qm := (1 - params.p) * params.m
  have hcoord c : |seirFieldSafe params ε₀ B hB y c - seirFieldSafe params ε₀ B hB z c| ≤
      2 * M * N := by
    change |seirFieldFixedN params Nu u c - seirFieldFixedN params Nv v c| ≤ 2 * M * N
    cases c
    · rw [show seirFieldFixedN params Nu u .Su - seirFieldFixedN params Nv v .Su = -q₁ +
          -(params.μc * d .Su) + -(params.m * d .Su) + 0 by simp [q₁, d]; ring]
      exact abs_sum4_le hN hqn₁ (hn _ .Su) (hn _ .Su) h0 (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Eu - seirFieldFixedN params Nv v .Eu = q₁ +
          -(params.k * d .Eu) + -(params.μc * d .Eu) + -(params.m * d .Eu) by simp [q₁, d]; ring]
      exact abs_sum4_le hN (hq .Su .Iu) (hn _ .Eu) (hn _ .Eu) (hn _ .Eu) (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Iu - seirFieldFixedN params Nv v .Iu = params.k * d .Eu
          + -(params.γ * d .Iu) + -(params.μc * d .Iu) + 0 by simp [d]; ring]
      exact abs_sum4_le hN (hl _ .Eu) (hn _ .Iu) (hn _ .Iu) h0 (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Ru - seirFieldFixedN params Nv v .Ru = params.γ * d .Iu
          + -(params.μc * d .Ru) + 0 + 0 by simp [d]; ring]
      exact abs_sum4_le hN (hl _ .Iu) (hn _ .Ru) h0 h0 (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Qr - seirFieldFixedN params Nv v .Qr =
          pm * d .Su + pm * d .Eu + -(params.d₁ * d .Qr) + 0 by simp [pm, d]; ring]
      exact abs_sum4_le hN (hl _ .Su) (hl _ .Eu) (hn _ .Qr) h0 (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Sr - seirFieldFixedN params Nv v .Sr =
          qm * d .Su + -q₂ + -(params.μc * d .Sr) + 0 by simp [qm, q₂, d]; ring]
      exact abs_sum4_le hN (hl _ .Su) hqn₂ (hn _ .Sr) h0 (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Er - seirFieldFixedN params Nv v .Er =
          qm * d .Eu + q₂ + -(params.k * d .Er) + -(params.μc * d .Er) by simp [qm, q₂, d]; ring]
      exact abs_sum4_le hN (hl _ .Eu) (hq .Sr .Ir) (hn _ .Er) (hn _ .Er) (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Ir - seirFieldFixedN params Nv v .Ir = params.k * d .Er
          + -(params.γ * d .Ir) + -(params.μc * d .Ir) + 0 by simp [d]; ring]
      exact abs_sum4_le hN (hl _ .Er) (hn _ .Ir) (hn _ .Ir) h0 (by dsimp [M]; linarith)
    · rw [show seirFieldFixedN params Nu u .Rr - seirFieldFixedN params Nv v .Rr = params.γ * d .Ir
          + -(params.μc * d .Rr) + 0 + 0 by simp [d]; ring]
      exact abs_sum4_le hN (hl _ .Ir) (hn _ .Rr) h0 h0 (by dsimp [M]; linarith)
  have huv_le : N ≤ ‖y - z‖ := by simpa only [N, ← dist_eq_norm, NNReal.coe_one, one_mul] using
    (ODE.lipschitzWith_one_clampCube hB).dist_le_mul y z
  exact (norm_le_sum_abs_compartment _).trans <| (Finset.sum_le_sum fun c _ ↦ hcoord c).trans <|
    (by simp [card_compartment, mul_assoc] : ∑ _c : Compartment, 2 * M * N ≤ 9 * (2 * M) * N).trans
    (mul_le_mul_of_nonneg_left huv_le (by positivity))

private lemma seirFieldSafe_inward_nonneg {params : Params} (hp : params.IsBiological)
    {ε₀ B : ℝ} (hε₀ : 0 < ε₀) (hB : 0 ≤ B) {y : EuclideanSpace ℝ Compartment}
    (c : Compartment) (hyc : y c = 0) : 0 ≤ seirFieldSafe params ε₀ B hB y c := by
  let u := ODE.clampCube hB y
  have hu_nn (d : Compartment) : 0 ≤ u d := (ODE.clampCube_mem_boxCube hB y d).1
  have huc : u c = 0 := by rw [ODE.clampCube_apply, hyc, Set.projIcc_of_mem hB ⟨le_rfl, hB⟩]
  have hNs := (hε₀.trans_le (le_max_right (totalPop u) ε₀)).le
  have h1p := hp.one_sub_p_nonneg; rcases hp with ⟨hb₁, hβ, _, hm, hp0, _, hk, hγ, _⟩
  change 0 ≤ seirFieldFixedN params (max (totalPop u) ε₀) u c
  cases c <;> simp only [seirFieldFixedN_Su, seirFieldFixedN_Eu, seirFieldFixedN_Iu,
    seirFieldFixedN_Ru, seirFieldFixedN_Qr, seirFieldFixedN_Sr, seirFieldFixedN_Er,
    seirFieldFixedN_Ir, seirFieldFixedN_Rr, huc, mul_zero, zero_mul, zero_div, sub_zero] <;>
    first
    | exact hb₁ | exact mul_nonneg hk (hu_nn _) | exact mul_nonneg hγ (hu_nn _)
    | exact mul_nonneg (mul_nonneg h1p hm) (hu_nn _)
    | exact div_nonneg (mul_nonneg (mul_nonneg hβ (hu_nn .Su)) (hu_nn .Iu)) hNs
    | exact mul_nonneg (mul_nonneg hp0 hm) (add_nonneg (hu_nn .Su) (hu_nn .Eu))
    | exact add_nonneg (mul_nonneg (mul_nonneg h1p hm) (hu_nn .Eu))
        (div_nonneg (mul_nonneg (mul_nonneg hβ (hu_nn .Sr)) (hu_nn .Ir)) hNs)
private lemma clampCube_sub_Qr_nonneg {B : ℝ} (hB : 0 ≤ B) (y : EuclideanSpace ℝ Compartment) :
    0 ≤ totalPop (ODE.clampCube hB y) - ODE.clampCube hB y .Qr := by
  have hu := ODE.clampCube_mem_boxCube hB y; rw [totalPop_def, sum_compartment]; linarith
    [(hu .Su).1, (hu .Eu).1, (hu .Iu).1, (hu .Ru).1, (hu .Sr).1, (hu .Er).1, (hu .Ir).1,
      (hu .Rr).1]
private lemma seirFieldSafe_pop_ge {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} {T ε₀ B : ℝ} (hB : 0 ≤ B)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_0 : x 0 = x₀)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant Compartment)
    (hx_pop_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ totalPop (x s))
      (∑ c : Compartment, seirFieldSafe params ε₀ B hB (x t) c) t) :
    ∀ t ∈ Icc 0 T,
      totalPop x₀ * Real.exp (-params.maxDeathRate * t) ≤ totalPop (x t) := fun t ht ↦ by
  have hineq : ∀ s ∈ Ioo 0 t, 0 ≤ (∑ c : Compartment, seirFieldSafe params ε₀ B hB (x s) c) +
      params.maxDeathRate * totalPop (x s) := fun s hs ↦ by
    let u := ODE.clampCube hB (x s)
    have hpop_le : totalPop u ≤ totalPop (x s) := by
      rw [totalPop_def, totalPop_def]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [ODE.clampCube_apply]; exact (le_total (x s c) B).elim
        (fun h ↦ by rw [Set.projIcc_of_mem hB ⟨hx_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩ c, h⟩])
        (fun h ↦ by rw [Set.projIcc_of_right_le hB h]; exact h)
    have hμ := mul_le_mul_of_nonneg_right params.μc_le_maxDeathRate
      (clampCube_sub_Qr_nonneg hB (x s))
    have hd := mul_le_mul_of_nonneg_right params.d₁_le_maxDeathRate
      (ODE.clampCube_mem_boxCube hB (x s) .Qr).1
    have hM := mul_le_mul_of_nonneg_right hpop_le hp.maxDeathRate_pos.le
    change 0 ≤ (∑ c, seirFieldFixedN params (max (totalPop u) ε₀) u c) +
      params.maxDeathRate * totalPop (x s)
    rw [sum_seirFieldFixedN]; linarith only [hp.1, hμ, hd, hM]
  have hcont : ContinuousOn (fun s ↦ totalPop (x s)) (Icc 0 t) :=
    continuous_totalPop.comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right ht.2))
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hcont
    continuousOn_const intervalIntegrable_const (fun s hs ↦ hx_pop_deriv s ⟨hs.1,
      hs.2.trans_le ht.2⟩) hineq
  simp only [hx_0, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm t params.maxDeathRate] at hcomp; rwa [← neg_mul] at hcomp
private lemma seirFieldSafe_pop_le {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} {T ε₀ B : ℝ} (hB : 0 ≤ B)
    (hB_init : totalPop x₀ ≤ B) (hB_eq : params.b₁ / params.minDeathRate < B)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx_cont : ContinuousOn x (Icc 0 T)) (hx_0 : x 0 = x₀)
    (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant Compartment)
    (hx_pop_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ totalPop (x s))
      (∑ c : Compartment, seirFieldSafe params ε₀ B hB (x t) c) t) :
    ∀ t ∈ Icc 0 T, totalPop (x t) ≤ B := by
  intro t ht; by_contra hgt; push Not at hgt
  let A : Set ℝ := Icc 0 t ∩ (fun s ↦ totalPop (x s)) ⁻¹' Iic B; have hbdd : BddAbove A :=
    ⟨t, fun _ hr ↦ hr.1.2⟩
  have hs₀_mem : sSup A ∈ A := ((continuous_totalPop.comp_continuousOn (hx_cont.mono
    (Icc_subset_Icc_right ht.2))).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, show totalPop (x 0) ≤ B from hx_0 ▸ hB_init⟩ hbdd
  set s₀ : ℝ := sSup A; have hs₀_le : totalPop (x s₀) ≤ B := hs₀_mem.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
    have : totalPop (x t) ≤ B := heq ▸ hs₀_le; linarith only [hgt, this]
  have hB_mul : params.b₁ < params.minDeathRate * B :=
    (mul_div_cancel₀ params.b₁ hp.minDeathRate_pos.ne').symm ▸
      mul_lt_mul_of_pos_left hB_eq hp.minDeathRate_pos
  have hderiv_nonpos : ∀ s ∈ interior (Icc s₀ t), HasDerivWithinAt (fun r ↦ totalPop (x r))
      (∑ c : Compartment, seirFieldSafe params ε₀ B hB (x s) c) (interior (Icc s₀ t)) s ∧
      (∑ c : Compartment, seirFieldSafe params ε₀ B hB (x s) c) ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hs_icc : s ∈ Icc 0 T := ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩
    have hB_lt : B < totalPop (x s) := by
      by_contra hle; exact (le_csSup hbdd ⟨⟨hs_icc.1, hs.2.le⟩, not_lt.mp hle⟩).not_gt hs.1
    let u := ODE.clampCube hB (x s); have hu := ODE.clampCube_mem_boxCube hB (x s)
    have hu_pop : B ≤ totalPop u := by
      by_cases hall : ∀ c : Compartment, x s c ≤ B
      · have hu_eq : u = x s := ODE.clampCube_eq_self hB fun c ↦ ⟨hx_nn s hs_icc c, hall c⟩
        rw [hu_eq]; exact hB_lt.le
      · push Not at hall; obtain ⟨c, hc⟩ := hall
        have huc : u c = B := by rw [ODE.clampCube_apply, Set.projIcc_of_right_le hB hc.le]
        rw [totalPop_def]
        exact huc ▸ Finset.single_le_sum (fun d _ ↦ (hu d).1) (Finset.mem_univ c)
    have hμ := mul_le_mul_of_nonneg_right params.minDeathRate_le_μc
      (clampCube_sub_Qr_nonneg hB (x s))
    have hd := mul_le_mul_of_nonneg_right params.minDeathRate_le_d₁ (hu .Qr).1
    have hm := mul_le_mul_of_nonneg_right hu_pop hp.minDeathRate_pos.le
    refine ⟨(hx_pop_deriv s ⟨hs₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt, ?_⟩
    change (∑ c, seirFieldFixedN params (max (totalPop u) ε₀) u c) ≤ 0
    rw [sum_seirFieldFixedN]; linarith only [hB_mul, hμ, hd, hm]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t)
    (continuous_totalPop.comp_continuousOn (hx_cont.mono (Icc_subset_Icc hs₀_mem.1.1 ht.2)))
    (fun s hs ↦ (hderiv_nonpos s hs).1) (fun s hs ↦ (hderiv_nonpos s hs).2)
  have hle : totalPop (x t) ≤ totalPop (x s₀) :=
    hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  linarith only [hgt, hle, hs₀_le]
private lemma exists_seirFieldSafe_sol {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {T ε₀ B : ℝ} (hT : 0 ≤ T) (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hε₀_le : ∀ t ∈ Icc 0 T, ε₀ ≤ totalPop x₀ * Real.exp (-params.maxDeathRate * t))
    (hB_init : totalPop x₀ ≤ B) (hB_eq : params.b₁ / params.minDeathRate < B) :
    ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsSEIRSolOn params x₀ T x := by
  obtain ⟨_, hL⟩ := exists_lipschitzWith_seirFieldSafe params hε₀ hB
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, -, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := fun _ ↦ seirFieldSafe params ε₀ B hB) hT (fun _ ↦ continuousOn_const) (fun _ _ ↦ hL) x₀
  have hx_nn := ODE.mem_nonnegOrthant_of_inward hx_cont hx_dIoo (hx_0 ▸ hx₀)
    (fun _ _ ↦ hL.norm_sub_le) (fun _ _ _ _ c hyc ↦ seirFieldSafe_inward_nonneg hp hε₀ hB c hyc)
  have hx_pop_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ totalPop (x s))
      (∑ c : Compartment, seirFieldSafe params ε₀ B hB (x t) c) t := fun t ht ↦ by
    simp only [totalPop_def]; exact HasDerivAt.fun_sum fun c _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp_hasDerivAt t (hx_dIoo t ht)
  have hx_pop_ge : ∀ t ∈ Icc 0 T, ε₀ ≤ totalPop (x t) := fun t ht ↦
    (hε₀_le t ht).trans (seirFieldSafe_pop_ge hp hB hx_cont hx_0 hx_nn hx_pop_deriv t ht)
  have hx_pop_le := seirFieldSafe_pop_le hp hB hB_init hB_eq hx_cont hx_0 hx_nn hx_pop_deriv
  refine ⟨x, hT, hx_0, fun t ht ↦ mem_posPopRegion_iff.mpr (hε₀.trans_le (hx_pop_ge t ht)),
    fun t ht ↦ (seirFieldSafe_eq_seirField hB (fun c ↦ ⟨hx_nn t ht c,
      (coord_le_totalPop_of_nonneg (hx_nn t ht) c).trans (hx_pop_le t ht)⟩)
      (hx_pop_ge t ht)) ▸ hx_dIcc t ht⟩

/-- **Local existence and uniqueness on `[0, T]`** for biologically admissible `params` and
nonnegative `x₀` with `0 < totalPop x₀`. -/
theorem existsUnique_seirSolOn {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    (hx₀_pos : 0 < totalPop x₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsSEIRSolOn params x₀ T x ∧
      ∀ y : ℝ → EuclideanSpace ℝ Compartment, IsSEIRSolOn params x₀ T y → EqOn y x (Icc 0 T) := by
  let ε₀ := totalPop x₀ * Real.exp (-params.maxDeathRate * T)
  let B := max (totalPop x₀) (params.b₁ / params.minDeathRate) + 1
  obtain ⟨x, hx_sol⟩ := exists_seirFieldSafe_sol hp hx₀ (T := T) (ε₀ := ε₀) (B := B) hT
    (mul_pos hx₀_pos (Real.exp_pos _)) (by
      linarith only [div_nonneg hp.1 hp.minDeathRate_pos.le,
        le_max_right (totalPop x₀) (params.b₁ / params.minDeathRate)])
    (fun _ ht ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [ht.2, hp.maxDeathRate_pos])) hx₀_pos.le)
    (by linarith only [le_max_left (totalPop x₀) (params.b₁ / params.minDeathRate)])
    (by linarith only [le_max_right (totalPop x₀) (params.b₁ / params.minDeathRate)])
  exact ⟨x, hx_sol, fun y hy ↦ ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitzOn_seirField params) hy hx_sol⟩

/-- **Global existence and uniqueness on `[0, ∞)`** inside
`ODE.nonnegOrthant Compartment ∩ posPopRegion`. -/
theorem existsUnique_globalSEIRSol {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    (hx₀_pos : 0 < totalPop x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ ODE.nonnegOrthant Compartment) ∧
      ∀ y : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ y → EqOn y x (Ici 0) := by
  classical
  have hex_nat : ∀ n : ℕ, ∃ x, IsSEIRSolOn params x₀ n x := fun n ↦
    let ⟨x, hx, _⟩ := existsUnique_seirSolOn hp hx₀ hx₀_pos (Nat.cast_nonneg n); ⟨x, hx⟩
  choose xN hxN using hex_nat
  have hagree : ∀ {m n : ℕ}, m ≤ n → EqOn (xN m) (xN n) (Icc 0 (m : ℝ)) := fun {m n} hmn ↦
    ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_seirField params) (hxN m)
      ((hxN n).restrict_Icc (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn))
  let x : ℝ → EuclideanSpace ℝ Compartment := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hx_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) : x t = xN n t :=
    (le_total (⌈max t 0⌉₊ + 1) n).elim (fun h ↦ hagree h ⟨ht.1, (le_max_left t 0).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩) fun h ↦ (hagree h ht).symm
  have hlt (t : ℝ) : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  have hx_sol : IsGlobalSEIRSol params x₀ x :=
    ⟨by rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, (hxN 0).apply_zero],
      fun t ht ↦ by rw [hx_eq _ ⟨ht, (hlt t).le⟩]; exact (hxN _).mem_domain ⟨ht, (hlt t).le⟩,
      fun t ht ↦ by
        let n := ⌈t⌉₊ + 1; have hxt : x t = xN n t := hx_eq n ⟨ht, (hlt t).le⟩; rw [hxt]
        exact ((hxN n).hasDerivWithinAt ⟨ht, (hlt t).le⟩ |>.congr (fun _ hs ↦ hx_eq n hs)
          hxt).mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin (Ici 0)
            (Iio_mem_nhds (hlt t))) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)⟩
  exact ⟨x, hx_sol, globalSEIRSol_mem_nonnegOrthant hp hx₀ hx_sol,
    fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_seirField params) hy hx_sol⟩

/-- **Global existence, uniqueness, and invariance in `posFeasibleRegion params`**. -/
theorem existsUnique_globalSEIRSol_in_posFeasibleRegion {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ posFeasibleRegion params) :
    ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ posFeasibleRegion params) ∧
      ∀ y : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hs, _, hu⟩ := existsUnique_globalSEIRSol hp hx₀.1.1 hx₀.2
  exact ⟨x, hs, globalSEIRSol_mem_posFeasibleRegion hp hx₀ hs, hu⟩

/-- **Global existence, uniqueness, and strict positivity** in every compartment when all
initial compartment populations are strictly positive. -/
theorem existsUnique_globalSEIRSol_pos {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : ∀ c : Compartment, 0 < x₀ c) :
    ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ x ∧
      (∀ t ∈ Ici 0, ∀ c : Compartment, 0 < x t c) ∧
      ∀ y : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol params x₀ y → EqOn y x (Ici 0) := by
  have hx₀_pop : 0 < totalPop x₀ := by
    rw [totalPop_def, sum_compartment]
    linarith [hx₀ .Su, hx₀ .Eu, hx₀ .Iu, hx₀ .Ru, hx₀ .Qr, hx₀ .Sr, hx₀ .Er, hx₀ .Ir, hx₀ .Rr]
  obtain ⟨x, hs, _, hu⟩ := existsUnique_globalSEIRSol hp (fun c ↦ (hx₀ c).le) hx₀_pop
  exact ⟨x, hs, globalSEIRSol_pos hp hx₀ hs, hu⟩

end SEIRWellPosedness

/-! ## 4. Intended-Domain Witnesses and Section 2.3 Jacobian Discrepancies -/

section Witnesses

/-- Non-vacuity witness: Section 4.2.1 baseline parameters and initial state admit a unique
global, strictly positive SEIR trajectory in `posFeasibleRegion paperBaselineParams`. -/
theorem paperBaseline_existsUnique_globalSEIRSol :
    ∃ x : ℝ → EuclideanSpace ℝ Compartment,
      IsGlobalSEIRSol paperBaselineParams paperBaselineInitialState x ∧
      (∀ t ∈ Ici 0, x t ∈ posFeasibleRegion paperBaselineParams) ∧
      (∀ t ∈ Ici 0, ∀ c : Compartment, 0 < x t c) ∧
      ∀ y : ℝ → EuclideanSpace ℝ Compartment,
        IsGlobalSEIRSol paperBaselineParams paperBaselineInitialState y → EqOn y x (Ici 0) := by
  obtain ⟨hmem, hpos⟩ := paperBaselineInitialState_mem_posFeasibleRegion
  obtain ⟨x, hs, hp, hu⟩ := existsUnique_globalSEIRSol_pos paperBaselineParams_isBiological hpos
  exact ⟨x, hs, globalSEIRSol_mem_posFeasibleRegion paperBaselineParams_isBiological hmem hs,
    hp, hu⟩

/-- **Source discrepancy witness for Section 2.3 Jacobian entries**: on `posFeasibleRegion params`
(`params.IsBiological`, `0 < params.b₁`, `0 < params.β`), `x ∈ posFeasibleRegion params` witnesses
discrepancies with the printed Section 2.3 entries in `seirJacobianFixedN` and `seirJacobian`. -/
theorem erratum_sec2_jacobian_discrepancies {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hβ : 0 < params.β) :
    ∃ x ∈ posFeasibleRegion params, let N := totalPop x
      (seirJacobianFixedN params N x .Su .Su ≠ -params.β * x .Iu / N ∧
       seirJacobian params x .Su .Su ≠ -params.β * x .Iu / N) ∧
      (seirJacobian params x .Su .Eu ≠ 0) ∧
      (seirJacobianFixedN params N x .Eu .Su ≠ params.β * x .Su / N ∧
       seirJacobian params x .Eu .Su ≠ params.β * x .Su / N) ∧
      (seirJacobianFixedN params N x .Qr .Iu ≠ -params.β * x .Su / N ∧
       seirJacobian params x .Qr .Iu ≠ -params.β * x .Su / N) ∧
      (seirJacobianFixedN params N x .Sr .Iu ≠ -params.β * x .Su / N ∧
       seirJacobian params x .Sr .Iu ≠ -params.β * x .Su / N) ∧
      (|seirJacobianFixedN params N x .Sr .Ir| ≠ -params.β * x .Sr / N ∧
       |seirJacobian params x .Sr .Ir| ≠ -params.β * x .Sr / N) ∧
      (seirJacobianFixedN params N x .Er .Sr ≠ -params.β * x .Ir / N ∧
       seirJacobian params x .Er .Sr ≠ -params.β * x .Ir / N) ∧
      (seirJacobianFixedN params N x .Er .Ir ≠ -params.β * x .Sr / N ∧
       seirJacobian params x .Er .Ir ≠ -params.β * x .Sr / N) := by
  have hμc := hp.2.2.1; have hm := hp.2.2.2.1; let N₀ : ℝ := params.b₁ / params.minDeathRate
  have hN₀ : 0 < N₀ := div_pos hb₁ hp.minDeathRate_pos; have hNe := hN₀.ne'
  let r : ℝ := min (1 / 20 : ℝ) (params.μc / (2 * params.β))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hμc (mul_pos two_pos hβ))
  have hr_20 := min_le_left (1 / 20 : ℝ) (params.μc / (2 * params.β))
  have hr_μc : 2 * params.β * r ≤ params.μc := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  let x := mkState (2 * r * N₀) (r * N₀) (r * N₀) (r * N₀) (r * N₀) (r * N₀) (r * N₀) (r * N₀)
    ((1 - 9 * r) * N₀)
  have hx_pop : totalPop x = N₀ := by simp only [x, totalPop_mkState]; ring
  have hx_mem : x ∈ posFeasibleRegion params := by
    refine ⟨⟨fun c ↦ ?_, hx_pop.le⟩, mem_posPopRegion_iff.mpr (hx_pop ▸ hN₀)⟩
    cases c <;> simp only [x, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru, mkState_Qr,
      mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr] <;> nlinarith
  refine ⟨x, hx_mem, ?_⟩
  have h2βr2 : 2 * params.β * r ^ 2 < params.μc := by
    have hle := (show (2 * params.β * r ^ 2 : ℝ) = (2 * params.β * r) * r by ring).le.trans
      (mul_le_mul hr_μc hr_20 hr_pos.le hμc.le)
    linarith
  let β := params.β; have hβr_pos := mul_pos hβ hr_pos
  have hdivSu : β * (r * N₀ * (N₀ - 2 * r * N₀) / N₀ ^ 2) = β * r * (1 - 2 * r) := by
    field_simp [hNe]
  have hdiv_r2 : β * (2 * r * N₀ * (r * N₀) / N₀ ^ 2) = 2 * β * r ^ 2 := by field_simp [hNe]
  have hdiv_r2' : β * (r * N₀ * (r * N₀) / N₀ ^ 2) = β * r ^ 2 := by field_simp [hNe]
  have hdiv_1r : β * (r * N₀ * (N₀ - r * N₀) / N₀ ^ 2) = β * r * (1 - r) := by field_simp [hNe]
  have hq_r : -β * (r * N₀) / N₀ = -(β * r) := by field_simp [hNe]
  have hq_2r : β * (2 * r * N₀) / N₀ = 2 * (β * r) := by field_simp [hNe]
  have hq_n2r : -β * (2 * r * N₀) / N₀ = -2 * (β * r) := by field_simp [hNe]
  have hq_pr : β * (r * N₀) / N₀ = β * r := by field_simp [hNe]
  simp only [seirJacobianFixedN_apply, seirJacobian_apply, hx_pop, x, mkState_Su, mkState_Iu,
    mkState_Sr, mkState_Ir]
  refine ⟨⟨by rw [hq_r]; linarith, ?_⟩, by rw [hdiv_r2]; positivity,
    ⟨by rw [hq_pr, hq_2r]; linarith, by rw [hdivSu, hq_2r]; nlinarith⟩,
    ⟨by rw [hq_n2r]; linarith, by rw [hq_n2r]; linarith⟩, ⟨by rw [hq_n2r]; linarith, ?_⟩,
    ⟨?_, ?_⟩, ⟨by rw [hq_pr, hq_r]; linarith, by rw [hdiv_1r, hq_r]; nlinarith⟩,
    ⟨by rw [hq_pr, hq_r]; linarith, by rw [hdiv_1r, hq_r]; nlinarith⟩⟩
  · rw [show -β * (r * N₀ * (N₀ - 2 * r * N₀) / N₀ ^ 2) =
        -(β * (r * N₀ * (N₀ - 2 * r * N₀) / N₀ ^ 2)) by ring, hdivSu, hq_r]; intro h; linarith
  · rw [hdiv_r2', hq_n2r]; linarith [mul_pos hβ (sq_pos_of_pos hr_pos)]
  · have hnn := abs_nonneg (-β * (r * N₀) / N₀); rw [hq_r] at hnn ⊢; linarith
  · have hnn := abs_nonneg (-β * (r * N₀ * (N₀ - r * N₀) / N₀ ^ 2)); rw [hq_r]; linarith

/-- Concrete instantiation of `erratum_sec2_jacobian_discrepancies` at `paperBaselineParams`. -/
theorem erratum_sec2_jacobian_discrepancies_baseline :
    ∃ x ∈ posFeasibleRegion paperBaselineParams, let N := totalPop x
      (seirJacobianFixedN paperBaselineParams N x .Su .Su ≠ -paperBaselineParams.β * x .Iu / N ∧
       seirJacobian paperBaselineParams x .Su .Su ≠ -paperBaselineParams.β * x .Iu / N) ∧
      (seirJacobian paperBaselineParams x .Su .Eu ≠ 0) ∧
      (seirJacobianFixedN paperBaselineParams N x .Eu .Su ≠ paperBaselineParams.β * x .Su / N ∧
       seirJacobian paperBaselineParams x .Eu .Su ≠ paperBaselineParams.β * x .Su / N) := by
  obtain ⟨x, hx, h1, h2, h3, _⟩ := erratum_sec2_jacobian_discrepancies
    paperBaselineParams_isBiological paperBaselineParams_isPos.1 paperBaselineParams_isPos.2.1
  exact ⟨x, hx, h1, h2, h3⟩

end Witnesses

end Papers.arxiv_2205_05618
