module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "A globally
   convergent method to accelerate large-scale optimization using on-the-fly model
   hyperreduction: application to shape optimization", arXiv:2206.09942,
   https://arxiv.org/abs/2206.09942, DOI: https://doi.org/10.1016/j.jcp.2023.112082. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09942.HyperreductionDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity Assumptions and Residual-Based State/Output Error Lemmas (Appendix A)

This module formalizes Appendix A of Wen and Zahr (`arXiv:2206.09942`), including:

1. **Mean-value Jacobian operator**: `meanValueJacobian` (`meanValueJacobian_def`),
   `meanValueJacobian_self`, and the integral fundamental theorem identity
   `sub_eq_meanValueJacobian_apply`.
2. **Regularity and boundedness assumptions**: `ModelRegularity` (unified family regularity),
   `HDMAssumptions` (Assumption A.1, `AH1`–`AH9`), `EQPAssumptions` (Assumption A.2,
   `AR1`–`AR9`), and Remark A.1 (`rom_regularity_of_hdm`).
3. **Residual-based state, adjoint, QoI, and gradient error estimates**:
   - Unified estimates `model_state_adjoint_errbnd` and `model_qoi_grad_errbnd`
     (Propositions A.1–A.2 of Zahr & Carlberg 2019).
   - Lemma A.1 (`hdm_diff_state_adjoint`, `hdm_diff_qoi_grad`).
   - Lemma A.2 (`eqp_diff_state_adjoint`, `eqp_diff_qoi_grad`).
-/

public section

namespace Papers.arxiv_2206_09942

open scoped InnerProductSpace Topology

/-! ## 1. Mean-Value Jacobian and Integral Fundamental Theorem -/

section MeanValueJacobian

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral mean-value Jacobian
$D(u_1, u_2, \mu) = \int_0^1 \partial_u r(u_2 + t(u_1 - u_2), \mu)\,dt$. -/
noncomputable def meanValueJacobian (r : E × F → E) (u₁ u₂ : E) (μ : F) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, partDeriv₁ r (u₂ + t • (u₁ - u₂)) μ

/-- Definitional unfolding of `meanValueJacobian`. -/
theorem meanValueJacobian_def (r : E × F → E) (u₁ u₂ : E) (μ : F) :
    meanValueJacobian r u₁ u₂ μ =
      ∫ t in (0 : ℝ)..1, partDeriv₁ r (u₂ + t • (u₁ - u₂)) μ := by
  rfl

/-- On the diagonal $u_1 = u_2$, the mean-value Jacobian equals the state Jacobian
$\partial_u r(u, \mu)$. -/
@[simp]
theorem meanValueJacobian_self [CompleteSpace E] (r : E × F → E) (u : E) (μ : F) :
    meanValueJacobian r u u μ = partDeriv₁ r u μ := by
  rw [meanValueJacobian_def]
  simp

/-- Integral mean-value identity:
$r(u_1, \mu) - r(u_2, \mu) = D(u_1, u_2, \mu)(u_1 - u_2)$ whenever $r(\cdot, \mu)$ is
differentiable with continuous partial Jacobian along the segment $[u_2, u_1]$. -/
theorem sub_eq_meanValueJacobian_apply [CompleteSpace E] {r : E × F → E} {u₁ u₂ : E} {μ : F}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ r (u₂ + t • (u₁ - u₂), μ))
    (hcont : ContinuousOn (fun t : ℝ ↦ partDeriv₁ r (u₂ + t • (u₁ - u₂)) μ) (Set.Icc 0 1)) :
    r (u₁, μ) - r (u₂, μ) = meanValueJacobian r u₁ u₂ μ (u₁ - u₂) := by
  let γ : ℝ → E := fun t ↦ u₂ + t • (u₁ - u₂)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ r (γ s, μ)) (partDeriv₁ r (γ t) μ (u₁ - u₂)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s • (u₁ - u₂)) (u₁ - u₂) t := by
      change HasDerivAt (⇑(ContinuousLinearMap.toSpanSingleton ℝ (u₁ - u₂))) (u₁ - u₂) t
      simpa using
        ((ContinuousLinearMap.toSpanSingleton ℝ (u₁ - u₂)).hasFDerivAt (x := t)).hasDerivAt
    have hγ : HasDerivAt γ (u₁ - u₂) t := by
      simpa [γ] using hlin.const_add u₂
    have hr_u : HasFDerivAt (fun u ↦ r (u, μ)) (partDeriv₁ r (γ t) μ) (γ t) := by
      rw [partDeriv₁_eq_fderiv (hdiff t ht)]
      exact ((hdiff t ht).comp (γ t)
        (hasFDerivAt_prodMk_left (γ t) μ).differentiableAt).hasFDerivAt
    exact hr_u.comp_hasDerivAt t hγ
  have hint_op : IntervalIntegrable (fun t : ℝ ↦ partDeriv₁ r (γ t) μ) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_vec : IntervalIntegrable (fun t : ℝ ↦ partDeriv₁ r (γ t) μ (u₁ - u₂))
      MeasureTheory.volume 0 1 := by
    have hcont_vec : ContinuousOn (fun t : ℝ ↦ partDeriv₁ r (γ t) μ (u₁ - u₂)) (Set.Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ E (u₁ - u₂)).continuous.comp_continuousOn hcont
    exact hcont_vec.intervalIntegrable_of_Icc zero_le_one
  have hftc : (∫ t in (0 : ℝ)..1, partDeriv₁ r (γ t) μ (u₁ - u₂)) =
      r (γ 1, μ) - r (γ 0, μ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_vec
  have hcomm : ContinuousLinearMap.apply ℝ E (u₁ - u₂)
      (∫ t in (0 : ℝ)..1, partDeriv₁ r (γ t) μ) =
      ∫ t in (0 : ℝ)..1, ContinuousLinearMap.apply ℝ E (u₁ - u₂) (partDeriv₁ r (γ t) μ) :=
    ((ContinuousLinearMap.apply ℝ E (u₁ - u₂)).intervalIntegral_comp_comm hint_op).symm
  rw [meanValueJacobian_def]
  change r (u₁, μ) - r (u₂, μ) =
    ContinuousLinearMap.apply ℝ E (u₁ - u₂) (∫ t in (0 : ℝ)..1, partDeriv₁ r (γ t) μ)
  rw [hcomm]
  change r (u₁, μ) - r (u₂, μ) = ∫ t in (0 : ℝ)..1, partDeriv₁ r (γ t) μ (u₁ - u₂)
  rw [hftc]
  simp [γ]

end MeanValueJacobian

/-! ## 2. Regularity and Boundedness Assumptions (Assumptions A.1 and A.2) -/

/-- Unified regularity and boundedness assumptions for a parameterized family of nonlinear
residual and quantity-of-interest models `(r ρ, j ρ)` over `ρ ∈ Rcal`, capturing both
Assumption A.1 (HDM, with `Rcal = Set.univ : Set Unit`) and Assumption A.2 (EQP, with
`Rcal ⊆ (Fin Ne → ℝ)`). -/
structure ModelRegularity {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (r : ι → E × F → E) (j : ι → E × F → ℝ)
    (U : Set E) (D : Set F) (Rcal : Set ι) : Prop where
  /-- State domain is open. -/
  hU_open : IsOpen U
  /-- State domain is convex (ensuring line segments `[u₂, u₁]` stay in `U`). -/
  hU_conv : Convex ℝ U
  /-- State domain is bounded. -/
  hU_bdd : Bornology.IsBounded U
  /-- Parameter domain is bounded. -/
  hD_bdd : Bornology.IsBounded D
  /-- Residual is differentiable on `U × D` for every `ρ ∈ Rcal`. -/
  hr_diff : ∀ ρ ∈ Rcal, ∀ u ∈ U, ∀ μ ∈ D, DifferentiableAt ℝ (r ρ) (u, μ)
  /-- State Jacobian is continuous in the state variable on `U` for every `ρ ∈ Rcal`, `μ ∈ D`. -/
  hr_jac_cont : ∀ ρ ∈ Rcal, ∀ μ ∈ D, ContinuousOn (fun u ↦ partDeriv₁ (r ρ) u μ) U
  /-- QoI is differentiable on `U × D` for every `ρ ∈ Rcal`. -/
  hj_diff : ∀ ρ ∈ Rcal, ∀ u ∈ U, ∀ μ ∈ D, DifferentiableAt ℝ (j ρ) (u, μ)
  /-- Uniform Lipschitz constant for `j` in the state argument. -/
  hj_lip : ∃ L_j ≥ 0, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
    |j ρ (u₁, μ) - j ρ (u₂, μ)| ≤ L_j * ‖u₁ - u₂‖
  /-- Uniform Lipschitz constant for `∂_u r` in the state argument. -/
  hru_lip : ∃ L_ru ≥ 0, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
    ‖partDeriv₁ (r ρ) u₁ μ - partDeriv₁ (r ρ) u₂ μ‖ ≤ L_ru * ‖u₁ - u₂‖
  /-- Uniform Lipschitz constant for `∇_u j` in the state argument. -/
  hju_lip : ∃ L_ju ≥ 0, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
    ‖partGrad₁ (j ρ) u₁ μ - partGrad₁ (j ρ) u₂ μ‖ ≤ L_ju * ‖u₁ - u₂‖
  /-- Uniform Lipschitz constant for `∂_μ r` in the state argument. -/
  hrμ_lip : ∃ L_rμ ≥ 0, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
    ‖partDeriv₂ (r ρ) u₁ μ - partDeriv₂ (r ρ) u₂ μ‖ ≤ L_rμ * ‖u₁ - u₂‖
  /-- Uniform Lipschitz constant for `∇_μ j` in the state argument. -/
  hjμ_lip : ∃ L_jμ ≥ 0, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
    ‖partGrad₂ (j ρ) u₁ μ - partGrad₂ (j ρ) u₂ μ‖ ≤ L_jμ * ‖u₁ - u₂‖
  /-- Uniform boundedness of the parameter Jacobian `∂_μ r` on `U × D × Rcal`. -/
  hrμ_bdd : ∃ M_rμ ≥ 0, ∀ ρ ∈ Rcal, ∀ u ∈ U, ∀ μ ∈ D, ‖partDeriv₂ (r ρ) u μ‖ ≤ M_rμ
  /-- Invertibility and uniform inverse bound for the mean-value Jacobian `D` on `U × U × D`. -/
  hD_inv : ∃ M_D > 0, ∀ ρ ∈ Rcal, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ μ ∈ D,
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = meanValueJacobian (r ρ) u₁ u₂ μ ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ M_D
  /-- Existence and uniqueness of the primal state solution for each `ρ ∈ Rcal`, `μ ∈ D`,
  with all solutions lying in the bounded open domain `U`. -/
  hsol_unique : ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∃! uStar : E, r ρ (uStar, μ) = 0
  /-- Every primal state solution for `ρ ∈ Rcal`, `μ ∈ D` lies in `U`. -/
  hsol_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ uStar : E, r ρ (uStar, μ) = 0 → uStar ∈ U

/-- Assumption A.1 (`assum:hdm`, `AH1`–`AH9`): regularity and boundedness assumptions on the
high-dimensional model `(r, j)` over `U × D`. -/
@[expose] def HDMAssumptions {Nu Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin Nu))) (D : Set (EuclideanSpace ℝ (Fin Nμ))) : Prop :=
  ModelRegularity (fun _ : Unit ↦ r) (fun _ : Unit ↦ j) U D Set.univ

/-- Definitional unfolding of `HDMAssumptions`. -/
theorem hdmAssumptions_def {Nu Nμ : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu))
    (j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin Nu))) (D : Set (EuclideanSpace ℝ (Fin Nμ))) :
    HDMAssumptions r j U D =
      ModelRegularity (fun _ : Unit ↦ r) (fun _ : Unit ↦ j) U D Set.univ := by
  rfl

/-- Assumption A.2 (`assum:eqp`, `AR1`–`AR9`): regularity and boundedness assumptions on the
hyperreduced model family `(rTilde ρ, jTilde ρ)` over `Y × D` for `ρ ∈ Rcal`. -/
@[expose] def EQPAssumptions {Ne n Nμ : ℕ}
    (rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (D : Set (EuclideanSpace ℝ (Fin Nμ)))
    (Rcal : Set (Fin Ne → ℝ)) : Prop :=
  ModelRegularity rTilde jTilde Y D Rcal

/-- Definitional unfolding of `EQPAssumptions`. -/
theorem eqpAssumptions_def {Ne n Nμ : ℕ}
    (rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (D : Set (EuclideanSpace ℝ (Fin Nμ)))
    (Rcal : Set (Fin Ne → ℝ)) :
    EQPAssumptions rTilde jTilde Y D Rcal = ModelRegularity rTilde jTilde Y D Rcal := by
  rfl

/-- For a globally $C^1$ map on finite-dimensional Euclidean spaces, the parameter Jacobian
`partDeriv₂ r` is automatically uniformly bounded on any product of bounded sets `U × D`. -/
theorem exists_bound_partDeriv₂_of_contDiff {Nu Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    (hr : ContDiff ℝ 1 r) (hU : Bornology.IsBounded U) (hD : Bornology.IsBounded D) :
    ∃ M ≥ 0, ∀ u ∈ U, ∀ μ ∈ D, ‖partDeriv₂ r u μ‖ ≤ M := by
  have hcomp : IsCompact (closure U ×ˢ closure D) :=
    (hU.isCompact_closure).prod (hD.isCompact_closure)
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) ↦
      partDeriv₂ r p.1 p.2) := by
    have hf : Continuous (fun p ↦ fderiv ℝ r p) := hr.continuous_fderiv (by decide)
    let postInr : (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) →L[ℝ]
        EuclideanSpace ℝ (Fin Nu)) →L[ℝ]
        (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin Nu)) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin Nμ))
        (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ))
        (EuclideanSpace ℝ (Fin Nu))).flip
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Nu)) (EuclideanSpace ℝ (Fin Nμ)))
    have hfun : (fun p : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) ↦
        partDeriv₂ r p.1 p.2) = postInr ∘ fun p ↦ fderiv ℝ r p :=
      funext fun p ↦ by rw [partDeriv₂_def]; rfl
    rw [hfun]
    exact postInr.continuous.comp hf
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u hu μ hμ ↦ ?_⟩
  exact (hC (u, μ) ⟨subset_closure hu, subset_closure hμ⟩).trans (le_max_left _ _)

/-- Remark A.1 (`appendix.tex:101-104`): When `Φ` maps `Y` into `U`, the differentiability,
Lipschitz continuity, and parameter-Jacobian boundedness conditions `(AR1)`–`(AR8)` for the
ROM (equivalently EQP at `ρ = unitWeights`) follow directly from Assumption A.1. -/
theorem rom_regularity_of_hdm {Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (hΦY : ∀ y ∈ Y, Φ y ∈ U)
    (hHDM : HDMAssumptions r j U D) :
    (∀ y ∈ Y, ∀ μ ∈ D, DifferentiableAt ℝ (romResidual r Φ) (y, μ)) ∧
    (∀ y ∈ Y, ∀ μ ∈ D, DifferentiableAt ℝ (romQoI j Φ) (y, μ)) ∧
    (∃ L_j ≥ 0, ∀ μ ∈ D, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      |romQoI j Φ (y₁, μ) - romQoI j Φ (y₂, μ)| ≤ L_j * ‖y₁ - y₂‖) ∧
    (∃ L_ru ≥ 0, ∀ μ ∈ D, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖partDeriv₁ (romResidual r Φ) y₁ μ - partDeriv₁ (romResidual r Φ) y₂ μ‖ ≤
        L_ru * ‖y₁ - y₂‖) ∧
    (∃ L_ju ≥ 0, ∀ μ ∈ D, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖partGrad₁ (romQoI j Φ) y₁ μ - partGrad₁ (romQoI j Φ) y₂ μ‖ ≤ L_ju * ‖y₁ - y₂‖) ∧
    (∃ L_rμ ≥ 0, ∀ μ ∈ D, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖partDeriv₂ (romResidual r Φ) y₁ μ - partDeriv₂ (romResidual r Φ) y₂ μ‖ ≤
        L_rμ * ‖y₁ - y₂‖) ∧
    (∃ L_jμ ≥ 0, ∀ μ ∈ D, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖partGrad₂ (romQoI j Φ) y₁ μ - partGrad₂ (romQoI j Φ) y₂ μ‖ ≤ L_jμ * ‖y₁ - y₂‖) ∧
    (∃ M_rμ ≥ 0, ∀ y ∈ Y, ∀ μ ∈ D, ‖partDeriv₂ (romResidual r Φ) y μ‖ ≤ M_rμ) := by
  have hinner_diff : ∀ (y : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin Nμ)),
      DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) ↦
        (Φ p.1, p.2)) (y, μ) := fun y μ ↦
    (Φ.differentiableAt.comp (y, μ) differentiableAt_fst).prodMk differentiableAt_snd
  obtain ⟨L_j, hLj0, hLj⟩ := hHDM.hj_lip
  obtain ⟨L_ru, hLru0, hLru⟩ := hHDM.hru_lip
  obtain ⟨L_ju, hLju0, hLju⟩ := hHDM.hju_lip
  obtain ⟨L_rμ, hLrμ0, hLrμ⟩ := hHDM.hrμ_lip
  obtain ⟨L_jμ, hLjμ0, hLjμ⟩ := hHDM.hjμ_lip
  obtain ⟨M_rμ, hMrμ0, hMrμ⟩ := hHDM.hrμ_bdd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy μ hμ
    rw [romResidual_def]
    exact Φ.adjoint.differentiableAt.comp (y, μ)
      ((hHDM.hr_diff () trivial (Φ y) (hΦY y hy) μ hμ).comp (y, μ) (hinner_diff y μ))
  · intro y hy μ hμ
    rw [romQoI_def]
    exact (hHDM.hj_diff () trivial (Φ y) (hΦY y hy) μ hμ).comp (y, μ) (hinner_diff y μ)
  · refine ⟨L_j * ‖Φ‖, mul_nonneg hLj0 (norm_nonneg Φ), fun μ hμ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    calc
      |romQoI j Φ (y₁, μ) - romQoI j Φ (y₂, μ)|
          = |j (Φ y₁, μ) - j (Φ y₂, μ)| := by rw [romQoI_apply, romQoI_apply]
      _ ≤ L_j * ‖Φ y₁ - Φ y₂‖ := hLj () trivial μ hμ (Φ y₁) (hΦY y₁ hy₁) (Φ y₂) (hΦY y₂ hy₂)
      _ = L_j * ‖Φ (y₁ - y₂)‖ := by rw [map_sub]
      _ ≤ L_j * (‖Φ‖ * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (Φ.le_opNorm _) hLj0
      _ = (L_j * ‖Φ‖) * ‖y₁ - y₂‖ := by ring
  · refine ⟨‖Φ.adjoint‖ * L_ru * ‖Φ‖ ^ 2,
      mul_nonneg (mul_nonneg (norm_nonneg _) hLru0) (sq_nonneg _), fun μ hμ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have h1 := partDeriv₁_comp_linear_left Φ Φ.adjoint
      (hHDM.hr_diff () trivial (Φ y₁) (hΦY y₁ hy₁) μ hμ)
    have h2 := partDeriv₁_comp_linear_left Φ Φ.adjoint
      (hHDM.hr_diff () trivial (Φ y₂) (hΦY y₂ hy₂) μ hμ)
    rw [romResidual_def, h1, h2]
    have hsub : Φ.adjoint.comp ((partDeriv₁ r (Φ y₁) μ).comp Φ) -
        Φ.adjoint.comp ((partDeriv₁ r (Φ y₂) μ).comp Φ) =
        Φ.adjoint.comp ((partDeriv₁ r (Φ y₁) μ - partDeriv₁ r (Φ y₂) μ).comp Φ) := by
      ext v; simp
    rw [hsub]
    calc
      ‖Φ.adjoint.comp ((partDeriv₁ r (Φ y₁) μ - partDeriv₁ r (Φ y₂) μ).comp Φ)‖
          ≤ ‖Φ.adjoint‖ * ‖(partDeriv₁ r (Φ y₁) μ - partDeriv₁ r (Φ y₂) μ).comp Φ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Φ.adjoint‖ * (‖partDeriv₁ r (Φ y₁) μ - partDeriv₁ r (Φ y₂) μ‖ * ‖Φ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖Φ.adjoint‖ * ((L_ru * ‖Φ y₁ - Φ y₂‖) * ‖Φ‖) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (hLru () trivial μ hμ (Φ y₁) (hΦY y₁ hy₁) (Φ y₂) (hΦY y₂ hy₂))
                (norm_nonneg Φ)) (norm_nonneg _)
      _ ≤ ‖Φ.adjoint‖ * ((L_ru * (‖Φ‖ * ‖y₁ - y₂‖)) * ‖Φ‖) := by
            rw [← map_sub]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Φ.le_opNorm _) hLru0) (norm_nonneg Φ))
              (norm_nonneg _)
      _ = (‖Φ.adjoint‖ * L_ru * ‖Φ‖ ^ 2) * ‖y₁ - y₂‖ := by ring
  · refine ⟨‖Φ.adjoint‖ * L_ju * ‖Φ‖,
      mul_nonneg (mul_nonneg (norm_nonneg _) hLju0) (norm_nonneg _), fun μ hμ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [romQoI_def,
      partGrad₁_comp_linear_left Φ (hHDM.hj_diff () trivial (Φ y₁) (hΦY y₁ hy₁) μ hμ),
      partGrad₁_comp_linear_left Φ (hHDM.hj_diff () trivial (Φ y₂) (hΦY y₂ hy₂) μ hμ),
      ← map_sub]
    calc
      ‖Φ.adjoint (partGrad₁ j (Φ y₁) μ - partGrad₁ j (Φ y₂) μ)‖
          ≤ ‖Φ.adjoint‖ * ‖partGrad₁ j (Φ y₁) μ - partGrad₁ j (Φ y₂) μ‖ := Φ.adjoint.le_opNorm _
      _ ≤ ‖Φ.adjoint‖ * (L_ju * ‖Φ y₁ - Φ y₂‖) :=
            mul_le_mul_of_nonneg_left
              (hLju () trivial μ hμ (Φ y₁) (hΦY y₁ hy₁) (Φ y₂) (hΦY y₂ hy₂)) (norm_nonneg _)
      _ ≤ ‖Φ.adjoint‖ * (L_ju * (‖Φ‖ * ‖y₁ - y₂‖)) := by
            rw [← map_sub]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Φ.le_opNorm _) hLju0) (norm_nonneg _)
      _ = (‖Φ.adjoint‖ * L_ju * ‖Φ‖) * ‖y₁ - y₂‖ := by ring
  · refine ⟨‖Φ.adjoint‖ * L_rμ * ‖Φ‖,
      mul_nonneg (mul_nonneg (norm_nonneg _) hLrμ0) (norm_nonneg _), fun μ hμ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [romResidual_def,
      partDeriv₂_comp_linear_left Φ Φ.adjoint (hHDM.hr_diff () trivial (Φ y₁) (hΦY y₁ hy₁) μ hμ),
      partDeriv₂_comp_linear_left Φ Φ.adjoint (hHDM.hr_diff () trivial (Φ y₂) (hΦY y₂ hy₂) μ hμ)]
    have hsub : Φ.adjoint.comp (partDeriv₂ r (Φ y₁) μ) -
        Φ.adjoint.comp (partDeriv₂ r (Φ y₂) μ) =
        Φ.adjoint.comp (partDeriv₂ r (Φ y₁) μ - partDeriv₂ r (Φ y₂) μ) := by
      ext w; simp
    rw [hsub]
    calc
      ‖Φ.adjoint.comp (partDeriv₂ r (Φ y₁) μ - partDeriv₂ r (Φ y₂) μ)‖
          ≤ ‖Φ.adjoint‖ * ‖partDeriv₂ r (Φ y₁) μ - partDeriv₂ r (Φ y₂) μ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Φ.adjoint‖ * (L_rμ * ‖Φ y₁ - Φ y₂‖) :=
            mul_le_mul_of_nonneg_left
              (hLrμ () trivial μ hμ (Φ y₁) (hΦY y₁ hy₁) (Φ y₂) (hΦY y₂ hy₂)) (norm_nonneg _)
      _ ≤ ‖Φ.adjoint‖ * (L_rμ * (‖Φ‖ * ‖y₁ - y₂‖)) := by
            rw [← map_sub]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Φ.le_opNorm _) hLrμ0) (norm_nonneg _)
      _ = (‖Φ.adjoint‖ * L_rμ * ‖Φ‖) * ‖y₁ - y₂‖ := by ring
  · refine ⟨L_jμ * ‖Φ‖, mul_nonneg hLjμ0 (norm_nonneg _), fun μ hμ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [romQoI_def, partGrad₂_comp_linear_left, partGrad₂_comp_linear_left]
    calc
      ‖partGrad₂ j (Φ y₁) μ - partGrad₂ j (Φ y₂) μ‖
          ≤ L_jμ * ‖Φ y₁ - Φ y₂‖ :=
            hLjμ () trivial μ hμ (Φ y₁) (hΦY y₁ hy₁) (Φ y₂) (hΦY y₂ hy₂)
      _ ≤ L_jμ * (‖Φ‖ * ‖y₁ - y₂‖) := by
            rw [← map_sub]
            exact mul_le_mul_of_nonneg_left (Φ.le_opNorm _) hLjμ0
      _ = (L_jμ * ‖Φ‖) * ‖y₁ - y₂‖ := by ring
  · refine ⟨‖Φ.adjoint‖ * M_rμ, mul_nonneg (norm_nonneg _) hMrμ0, fun y hy μ hμ ↦ ?_⟩
    rw [romResidual_def,
      partDeriv₂_comp_linear_left Φ Φ.adjoint (hHDM.hr_diff () trivial (Φ y) (hΦY y hy) μ hμ)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hMrμ () trivial (Φ y) (hΦY y hy) μ hμ) (norm_nonneg _))

/-! ## 3. Unified Residual-Based Error Estimates (Propositions A.1–A.2 of Zahr & Carlberg 2019) -/

section UnifiedBounds

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem norm_adjoint_sub_le {A B : E →L[ℝ] E} :
    ‖A.adjoint - B.adjoint‖ = ‖A - B‖ := by
  rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]

private theorem norm_adjoint_sub_le_two {A B : F →L[ℝ] E} :
    ‖A.adjoint - B.adjoint‖ = ‖A - B‖ := by
  rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem exists_norm_bound_of_isBounded {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ B ≥ 0, ∀ z ∈ S, ‖z‖ ≤ B := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)] at hS
  obtain ⟨R, hR⟩ := hS
  refine ⟨max R 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have h1 : dist z 0 ≤ R := hR hz
  rw [dist_zero_right] at h1
  exact h1.trans (le_max_left _ _)

/-- Unified residual-based primal and adjoint state error bounds for any regular model family. -/
theorem model_state_adjoint_errbnd
    {r : ι → E × F → E} {j : ι → E × F → ℝ}
    {U Λ : Set E} {D : Set F} {Rcal : Set ι}
    {uStar lamStar : ι → F → E}
    (hreg : ModelRegularity r j U D Rcal)
    (hΛ_bdd : Bornology.IsBounded Λ)
    (huStar_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, uStar ρ μ ∈ U)
    (huStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, r ρ (uStar ρ μ, μ) = 0)
    (hlamStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (r ρ) (j ρ) (lamStar ρ μ) (uStar ρ μ) μ = 0) :
    ∃ κ τ ω : ℝ, 0 < κ ∧ 0 < τ ∧ 0 < ω ∧
      ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u ∈ U, ∀ z ∈ Λ,
        ‖uStar ρ μ - u‖ ≤ κ * ‖r ρ (u, μ)‖ ∧
        ‖lamStar ρ μ - z‖ ≤
          τ * ‖r ρ (u, μ)‖ + ω * ‖adjointResidual (r ρ) (j ρ) z u μ‖ := by
  obtain ⟨M_D, hMD0, hD_inv⟩ := hreg.hD_inv
  obtain ⟨L_ru, hLru0, hLru⟩ := hreg.hru_lip
  obtain ⟨L_ju, hLju0, hLju⟩ := hreg.hju_lip
  obtain ⟨B_Λ, hBΛ0, hBΛ⟩ := exists_norm_bound_of_isBounded hΛ_bdd
  let κ : ℝ := M_D
  let τ : ℝ := M_D * (L_ru * B_Λ + L_ju) * M_D + 1
  let ω : ℝ := M_D
  have hκ0 : 0 < κ := hMD0
  have hτ0 : 0 < τ := by
    have : 0 ≤ M_D * (L_ru * B_Λ + L_ju) * M_D := by positivity
    linarith
  have hω0 : 0 < ω := hMD0
  refine ⟨κ, τ, ω, hκ0, hτ0, hω0, fun ρ hρ μ hμ u hu z hz ↦ ?_⟩
  have huStar : uStar ρ μ ∈ U := huStar_mem ρ hρ μ hμ
  -- Primal state error bound via integral mean-value theorem
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • (uStar ρ μ - u) ∈ U := by
    intro t ht
    have hEq : u + t • (uStar ρ μ - u) = (1 - t) • u + t • uStar ρ μ := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hEq]
    exact hreg.hU_conv hu huStar (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hmvt : r ρ (uStar ρ μ, μ) - r ρ (u, μ) =
      meanValueJacobian (r ρ) (uStar ρ μ) u μ (uStar ρ μ - u) := by
    refine sub_eq_meanValueJacobian_apply
      (fun t ht ↦ hreg.hr_diff ρ hρ _ (hseg t ht) μ hμ) ?_
    have hγ_cont : Continuous (fun t : ℝ ↦ u + t • (uStar ρ μ - u)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hreg.hr_jac_cont ρ hρ μ hμ).comp hγ_cont.continuousOn fun t ht ↦ hseg t ht
  obtain ⟨eD, heD_eq, heD_norm⟩ := hD_inv ρ hρ (uStar ρ μ) huStar u hu μ hμ
  have hprim : ‖uStar ρ μ - u‖ ≤ κ * ‖r ρ (u, μ)‖ := by
    have hdiff_eq : -r ρ (u, μ) = eD (uStar ρ μ - u) := by
      rw [← zero_sub, ← huStar_sol ρ hρ μ hμ, hmvt, ← heD_eq]
      rfl
    have hinv_eq : uStar ρ μ - u = eD.symm (-r ρ (u, μ)) := by
      rw [hdiff_eq, ContinuousLinearEquiv.symm_apply_apply]
    calc
      ‖uStar ρ μ - u‖ = ‖eD.symm.toContinuousLinearMap (-r ρ (u, μ))‖ := by
        rw [hinv_eq]; rfl
      _ ≤ ‖eD.symm.toContinuousLinearMap‖ * ‖-r ρ (u, μ)‖ :=
        eD.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ M_D * ‖r ρ (u, μ)‖ := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right heD_norm (norm_nonneg _)
  -- Adjoint state error bound via invertibility of (∂_u r(uStar, μ))*
  obtain ⟨eJ, heJ_eq, heJ_norm⟩ := hD_inv ρ hρ (uStar ρ μ) huStar (uStar ρ μ) huStar μ hμ
  rw [meanValueJacobian_self] at heJ_eq
  have hadj_id : (partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (z - lamStar ρ μ) =
      adjointResidual (r ρ) (j ρ) z u μ +
        ((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₁ (r ρ) u μ).adjoint) z +
        (partGrad₁ (j ρ) u μ - partGrad₁ (j ρ) (uStar ρ μ) μ) := by
    have hsol0 : (partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (lamStar ρ μ) =
        partGrad₁ (j ρ) (uStar ρ μ) μ := by
      have h := hlamStar_sol ρ hρ μ hμ
      rw [adjointResidual_def] at h
      exact sub_eq_zero.mp h
    rw [map_sub, hsol0, adjointResidual_def, sub_apply]
    abel
  have hinv_adj : z - lamStar ρ μ =
      eJ.symm.toContinuousLinearMap.adjoint
        ((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (z - lamStar ρ μ)) := by
    have hcomp : eJ.symm.toContinuousLinearMap.adjoint.comp
        (partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint = ContinuousLinearMap.id ℝ E := by
      rw [← ContinuousLinearMap.adjoint_comp, ← heJ_eq]
      have h1 : eJ.toContinuousLinearMap.comp eJ.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ E := by
        ext v; simp
      rw [h1, ContinuousLinearMap.adjoint_id]
    have h2 := congrArg (fun L : E →L[ℝ] E ↦ L (z - lamStar ρ μ)) hcomp
    simpa [ContinuousLinearMap.comp_apply] using h2.symm
  have hadj_rhs : ‖(partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (z - lamStar ρ μ)‖ ≤
      ‖adjointResidual (r ρ) (j ρ) z u μ‖ +
        (L_ru * B_Λ + L_ju) * ‖uStar ρ μ - u‖ := by
    rw [hadj_id]
    have htri1 := norm_add_le
      (adjointResidual (r ρ) (j ρ) z u μ +
        ((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₁ (r ρ) u μ).adjoint) z)
      (partGrad₁ (j ρ) u μ - partGrad₁ (j ρ) (uStar ρ μ) μ)
    have htri2 := norm_add_le (adjointResidual (r ρ) (j ρ) z u μ)
      (((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₁ (r ρ) u μ).adjoint) z)
    have hterm1 : ‖((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint -
        (partDeriv₁ (r ρ) u μ).adjoint) z‖ ≤ L_ru * B_Λ * ‖uStar ρ μ - u‖ := by
      calc
        ‖((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₁ (r ρ) u μ).adjoint) z‖
            ≤ ‖(partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₁ (r ρ) u μ).adjoint‖ * ‖z‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖partDeriv₁ (r ρ) (uStar ρ μ) μ - partDeriv₁ (r ρ) u μ‖ * ‖z‖ := by
              rw [norm_adjoint_sub_le]
        _ ≤ (L_ru * ‖uStar ρ μ - u‖) * B_Λ :=
              mul_le_mul (hLru ρ hρ μ hμ (uStar ρ μ) huStar u hu) (hBΛ z hz)
                (norm_nonneg _) (by positivity)
        _ = L_ru * B_Λ * ‖uStar ρ μ - u‖ := by ring
    have hterm2 : ‖partGrad₁ (j ρ) u μ - partGrad₁ (j ρ) (uStar ρ μ) μ‖ ≤
        L_ju * ‖uStar ρ μ - u‖ := by
      rw [norm_sub_rev, norm_sub_rev (uStar ρ μ) u]
      exact hLju ρ hρ μ hμ (uStar ρ μ) huStar u hu |>.trans_eq (by rw [norm_sub_rev])
    linarith
  have hadj : ‖lamStar ρ μ - z‖ ≤
      τ * ‖r ρ (u, μ)‖ + ω * ‖adjointResidual (r ρ) (j ρ) z u μ‖ := by
    have h1 : ‖lamStar ρ μ - z‖ ≤
        M_D * (‖adjointResidual (r ρ) (j ρ) z u μ‖ +
          (L_ru * B_Λ + L_ju) * ‖uStar ρ μ - u‖) := by
      rw [norm_sub_rev, hinv_adj]
      calc
        ‖eJ.symm.toContinuousLinearMap.adjoint
            ((partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (z - lamStar ρ μ))‖
            ≤ ‖eJ.symm.toContinuousLinearMap.adjoint‖ *
                ‖(partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (z - lamStar ρ μ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖eJ.symm.toContinuousLinearMap‖ *
              ‖(partDeriv₁ (r ρ) (uStar ρ μ) μ).adjoint (z - lamStar ρ μ)‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ M_D * (‖adjointResidual (r ρ) (j ρ) z u μ‖ +
              (L_ru * B_Λ + L_ju) * ‖uStar ρ μ - u‖) :=
              mul_le_mul heJ_norm hadj_rhs (norm_nonneg _) (le_of_lt hMD0)
    have h2 : M_D * ((L_ru * B_Λ + L_ju) * ‖uStar ρ μ - u‖) ≤
        (M_D * (L_ru * B_Λ + L_ju) * M_D) * ‖r ρ (u, μ)‖ := by
      have hnonneg : 0 ≤ M_D * (L_ru * B_Λ + L_ju) := by positivity
      calc
        M_D * ((L_ru * B_Λ + L_ju) * ‖uStar ρ μ - u‖)
            = (M_D * (L_ru * B_Λ + L_ju)) * ‖uStar ρ μ - u‖ := by ring
        _ ≤ (M_D * (L_ru * B_Λ + L_ju)) * (M_D * ‖r ρ (u, μ)‖) :=
            mul_le_mul_of_nonneg_left hprim hnonneg
        _ = (M_D * (L_ru * B_Λ + L_ju) * M_D) * ‖r ρ (u, μ)‖ := by ring
    have hr_nn : 0 ≤ ‖r ρ (u, μ)‖ := norm_nonneg _
    dsimp only [τ, ω]
    nlinarith
  exact ⟨hprim, hadj⟩

/-- Unified residual-based QoI and gradient-reconstruction error bounds for any regular model
family. -/
theorem model_qoi_grad_errbnd
    {r : ι → E × F → E} {j : ι → E × F → ℝ}
    {U Λ : Set E} {D : Set F} {Rcal : Set ι}
    {uStar lamStar : ι → F → E}
    (hreg : ModelRegularity r j U D Rcal)
    (hΛ_bdd : Bornology.IsBounded Λ)
    (huStar_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, uStar ρ μ ∈ U)
    (huStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, r ρ (uStar ρ μ, μ) = 0)
    (hlamStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (r ρ) (j ρ) (lamStar ρ μ) (uStar ρ μ) μ = 0) :
    ∃ κ' τ' ω' : ℝ, 0 < κ' ∧ 0 < τ' ∧ 0 < ω' ∧
      ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ u ∈ U, ∀ z ∈ Λ,
        |j ρ (uStar ρ μ, μ) - j ρ (u, μ)| ≤ κ' * ‖r ρ (u, μ)‖ ∧
        ‖gradReconstruct (r ρ) (j ρ) (lamStar ρ μ) (uStar ρ μ) μ -
          gradReconstruct (r ρ) (j ρ) z u μ‖ ≤
          τ' * ‖r ρ (u, μ)‖ + ω' * ‖adjointResidual (r ρ) (j ρ) z u μ‖ := by
  obtain ⟨κ, τ, ω, hκ0, hτ0, hω0, hstate⟩ :=
    model_state_adjoint_errbnd hreg hΛ_bdd huStar_mem huStar_sol hlamStar_sol
  obtain ⟨L_j, hLj0, hLj⟩ := hreg.hj_lip
  obtain ⟨L_rμ, hLrμ0, hLrμ⟩ := hreg.hrμ_lip
  obtain ⟨L_jμ, hLjμ0, hLjμ⟩ := hreg.hjμ_lip
  obtain ⟨M_rμ, hMrμ0, hMrμ⟩ := hreg.hrμ_bdd
  obtain ⟨B_Λ, hBΛ0, hBΛ⟩ := exists_norm_bound_of_isBounded hΛ_bdd
  let κ' : ℝ := L_j * κ + 1
  let τ' : ℝ := (L_jμ + L_rμ * B_Λ) * κ + M_rμ * τ + 1
  let ω' : ℝ := M_rμ * ω + 1
  have hκ'0 : 0 < κ' := by
    have : 0 ≤ L_j * κ := by positivity
    linarith
  have hτ'0 : 0 < τ' := by
    have : 0 ≤ (L_jμ + L_rμ * B_Λ) * κ + M_rμ * τ := by positivity
    linarith
  have hω'0 : 0 < ω' := by
    have : 0 ≤ M_rμ * ω := by positivity
    linarith
  refine ⟨κ', τ', ω', hκ'0, hτ'0, hω'0, fun ρ hρ μ hμ u hu z hz ↦ ?_⟩
  obtain ⟨hprim, hadj⟩ := hstate ρ hρ μ hμ u hu z hz
  have huStar : uStar ρ μ ∈ U := huStar_mem ρ hρ μ hμ
  have hqoi : |j ρ (uStar ρ μ, μ) - j ρ (u, μ)| ≤ κ' * ‖r ρ (u, μ)‖ := by
    have h1 := hLj ρ hρ μ hμ (uStar ρ μ) huStar u hu
    have h2 : L_j * ‖uStar ρ μ - u‖ ≤ (L_j * κ) * ‖r ρ (u, μ)‖ := by
      calc
        L_j * ‖uStar ρ μ - u‖ ≤ L_j * (κ * ‖r ρ (u, μ)‖) :=
          mul_le_mul_of_nonneg_left hprim hLj0
        _ = (L_j * κ) * ‖r ρ (u, μ)‖ := by ring
    have hr_nn : 0 ≤ ‖r ρ (u, μ)‖ := norm_nonneg _
    dsimp only [κ']
    nlinarith
  have hgrad_split :
      gradReconstruct (r ρ) (j ρ) (lamStar ρ μ) (uStar ρ μ) μ -
        gradReconstruct (r ρ) (j ρ) z u μ =
      (partGrad₂ (j ρ) (uStar ρ μ) μ - partGrad₂ (j ρ) u μ) -
        (partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint (lamStar ρ μ - z) -
        ((partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₂ (r ρ) u μ).adjoint) z := by
    rw [gradReconstruct_def, gradReconstruct_def, map_sub, sub_apply]
    abel
  have hgrad :
      ‖gradReconstruct (r ρ) (j ρ) (lamStar ρ μ) (uStar ρ μ) μ -
        gradReconstruct (r ρ) (j ρ) z u μ‖ ≤
      τ' * ‖r ρ (u, μ)‖ + ω' * ‖adjointResidual (r ρ) (j ρ) z u μ‖ := by
    rw [hgrad_split]
    have htri1 := norm_sub_le
      ((partGrad₂ (j ρ) (uStar ρ μ) μ - partGrad₂ (j ρ) u μ) -
        (partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint (lamStar ρ μ - z))
      (((partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₂ (r ρ) u μ).adjoint) z)
    have htri2 := norm_sub_le
      (partGrad₂ (j ρ) (uStar ρ μ) μ - partGrad₂ (j ρ) u μ)
      ((partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint (lamStar ρ μ - z))
    have ht1 : ‖partGrad₂ (j ρ) (uStar ρ μ) μ - partGrad₂ (j ρ) u μ‖ ≤
        L_jμ * ‖uStar ρ μ - u‖ :=
      hLjμ ρ hρ μ hμ (uStar ρ μ) huStar u hu
    have ht2 : ‖(partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint (lamStar ρ μ - z)‖ ≤
        M_rμ * ‖lamStar ρ μ - z‖ := by
      calc
        ‖(partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint (lamStar ρ μ - z)‖
            ≤ ‖(partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint‖ * ‖lamStar ρ μ - z‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖partDeriv₂ (r ρ) (uStar ρ μ) μ‖ * ‖lamStar ρ μ - z‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ M_rμ * ‖lamStar ρ μ - z‖ :=
              mul_le_mul_of_nonneg_right (hMrμ ρ hρ (uStar ρ μ) huStar μ hμ) (norm_nonneg _)
    have ht3 : ‖((partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint -
        (partDeriv₂ (r ρ) u μ).adjoint) z‖ ≤ L_rμ * B_Λ * ‖uStar ρ μ - u‖ := by
      calc
        ‖((partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₂ (r ρ) u μ).adjoint) z‖
            ≤ ‖(partDeriv₂ (r ρ) (uStar ρ μ) μ).adjoint - (partDeriv₂ (r ρ) u μ).adjoint‖ *
                ‖z‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖partDeriv₂ (r ρ) (uStar ρ μ) μ - partDeriv₂ (r ρ) u μ‖ * ‖z‖ := by
              rw [norm_adjoint_sub_le_two]
        _ ≤ (L_rμ * ‖uStar ρ μ - u‖) * B_Λ :=
              mul_le_mul (hLrμ ρ hρ μ hμ (uStar ρ μ) huStar u hu) (hBΛ z hz)
                (norm_nonneg _) (by positivity)
        _ = L_rμ * B_Λ * ‖uStar ρ μ - u‖ := by ring
    have hu_term : (L_jμ + L_rμ * B_Λ) * ‖uStar ρ μ - u‖ ≤
        (L_jμ + L_rμ * B_Λ) * κ * ‖r ρ (u, μ)‖ := by
      calc
        (L_jμ + L_rμ * B_Λ) * ‖uStar ρ μ - u‖
            ≤ (L_jμ + L_rμ * B_Λ) * (κ * ‖r ρ (u, μ)‖) :=
              mul_le_mul_of_nonneg_left hprim (by positivity)
        _ = (L_jμ + L_rμ * B_Λ) * κ * ‖r ρ (u, μ)‖ := by ring
    have hlam_term : M_rμ * ‖lamStar ρ μ - z‖ ≤
        M_rμ * (τ * ‖r ρ (u, μ)‖ + ω * ‖adjointResidual (r ρ) (j ρ) z u μ‖) :=
      mul_le_mul_of_nonneg_left hadj hMrμ0
    have hr_nn : 0 ≤ ‖r ρ (u, μ)‖ := norm_nonneg _
    have ha_nn : 0 ≤ ‖adjointResidual (r ρ) (j ρ) z u μ‖ := norm_nonneg _
    dsimp only [τ', ω']
    nlinarith
  exact ⟨hqoi, hgrad⟩

end UnifiedBounds

/-! ## 4. Lemma A.1 (`lem:hdm_diff`) and Lemma A.2 (`lem:eqp_diff`) -/

/-- Lemma A.1 (part 1, `lem:hdm_diff`): residual-based bounds on the HDM primal and adjoint
state errors over bounded subsets `U`, `Λ`, and `D`. -/
theorem hdm_diff_state_adjoint {Nu Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {U Λ : Set (EuclideanSpace ℝ (Fin Nu))} {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    (hHDM : HDMAssumptions r j U D)
    (hΛ_bdd : Bornology.IsBounded Λ)
    (huStar_mem : ∀ μ ∈ D, uStar μ ∈ U)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0) :
    ∃ κ τ ω : ℝ, 0 < κ ∧ 0 < τ ∧ 0 < ω ∧
      ∀ μ ∈ D, ∀ u ∈ U, ∀ lam ∈ Λ,
        ‖uStar μ - u‖ ≤ κ * ‖r (u, μ)‖ ∧
        ‖lamStar μ - lam‖ ≤ τ * ‖r (u, μ)‖ + ω * ‖adjointResidual r j lam u μ‖ := by
  obtain ⟨κ, τ, ω, hκ, hτ, hω, h⟩ :=
    model_state_adjoint_errbnd (uStar := fun _ ↦ uStar) (lamStar := fun _ ↦ lamStar)
      hHDM hΛ_bdd (fun _ _ ↦ huStar_mem) (fun _ _ ↦ huStar_sol) (fun _ _ ↦ hlamStar_sol)
  exact ⟨κ, τ, ω, hκ, hτ, hω, fun μ hμ u hu lam hlam ↦ h () trivial μ hμ u hu lam hlam⟩

/-- Lemma A.1 (part 2, `lem:hdm_diff`): residual-based bounds on the HDM quantity of interest
and gradient reconstruction errors over bounded subsets `U`, `Λ`, and `D`. -/
theorem hdm_diff_qoi_grad {Nu Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {U Λ : Set (EuclideanSpace ℝ (Fin Nu))} {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    (hHDM : HDMAssumptions r j U D)
    (hΛ_bdd : Bornology.IsBounded Λ)
    (huStar_mem : ∀ μ ∈ D, uStar μ ∈ U)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0) :
    ∃ κ' τ' ω' : ℝ, 0 < κ' ∧ 0 < τ' ∧ 0 < ω' ∧
      ∀ μ ∈ D, ∀ u ∈ U, ∀ lam ∈ Λ,
        |j (uStar μ, μ) - j (u, μ)| ≤ κ' * ‖r (u, μ)‖ ∧
        ‖gradReconstruct r j (lamStar μ) (uStar μ) μ - gradReconstruct r j lam u μ‖ ≤
          τ' * ‖r (u, μ)‖ + ω' * ‖adjointResidual r j lam u μ‖ := by
  obtain ⟨κ', τ', ω', hκ', hτ', hω', h⟩ :=
    model_qoi_grad_errbnd (uStar := fun _ ↦ uStar) (lamStar := fun _ ↦ lamStar)
      hHDM hΛ_bdd (fun _ _ ↦ huStar_mem) (fun _ _ ↦ huStar_sol) (fun _ _ ↦ hlamStar_sol)
  exact ⟨κ', τ', ω', hκ', hτ', hω', fun μ hμ u hu lam hlam ↦ h () trivial μ hμ u hu lam hlam⟩

/-- Lemma A.2 (part 1, `lem:eqp_diff`): residual-based bounds on the hyperreduced (EQP) primal
and adjoint state errors uniformly over `Y`, `Z`, `Rcal`, and `D`. -/
theorem eqp_diff_state_adjoint {Ne n Nμ : ℕ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Y Z : Set (EuclideanSpace ℝ (Fin n))} {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    {Rcal : Set (Fin Ne → ℝ)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hZ_bdd : Bornology.IsBounded Z)
    (hyStar_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y)
    (hyStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0) :
    ∃ κ τ ω : ℝ, 0 < κ ∧ 0 < τ ∧ 0 < ω ∧
      ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y ∈ Y, ∀ z ∈ Z,
        ‖yTildeStar ρ μ - y‖ ≤ κ * ‖rTilde ρ (y, μ)‖ ∧
        ‖lamTildeStar ρ μ - z‖ ≤
          τ * ‖rTilde ρ (y, μ)‖ + ω * ‖adjointResidual (rTilde ρ) (jTilde ρ) z y μ‖ :=
  model_state_adjoint_errbnd hEQP hZ_bdd hyStar_mem hyStar_sol hlamStar_sol

/-- Lemma A.2 (part 2, `lem:eqp_diff`): residual-based bounds on the hyperreduced (EQP)
quantity of interest and gradient reconstruction errors uniformly over `Y`, `Z`, `Rcal`, and
`D`. -/
theorem eqp_diff_qoi_grad {Ne n Nμ : ℕ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Y Z : Set (EuclideanSpace ℝ (Fin n))} {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    {Rcal : Set (Fin Ne → ℝ)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hZ_bdd : Bornology.IsBounded Z)
    (hyStar_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y)
    (hyStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamStar_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0) :
    ∃ κ' τ' ω' : ℝ, 0 < κ' ∧ 0 < τ' ∧ 0 < ω' ∧
      ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y ∈ Y, ∀ z ∈ Z,
        |jTilde ρ (yTildeStar ρ μ, μ) - jTilde ρ (y, μ)| ≤ κ' * ‖rTilde ρ (y, μ)‖ ∧
        ‖gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ -
          gradReconstruct (rTilde ρ) (jTilde ρ) z y μ‖ ≤
          τ' * ‖rTilde ρ (y, μ)‖ + ω' * ‖adjointResidual (rTilde ρ) (jTilde ρ) z y μ‖ :=
  model_qoi_grad_errbnd hEQP hZ_bdd hyStar_mem hyStar_sol hlamStar_sol

end Papers.arxiv_2206_09942
