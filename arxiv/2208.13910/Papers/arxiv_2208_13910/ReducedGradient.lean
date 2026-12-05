module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13910.PhaseFieldAdjoint

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adjoint Annihilation, Linearized Sensitivity, and Reduced Boundary Gradient

Formalization of the reduced state Fréchet derivative, auxiliary initial/boundary multiplier
assignments, adjoint annihilation `L_{(y, ytilde)} = 0`, linearized state sensitivity along
one-parameter state-control curves, and the reduced boundary cost gradient from Section 3 of
Wodecki et al. (`PF-Adjoint1.tex`,
`arXiv:2208.13910v1`) under standard Lean axioms on smooth bounded domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`2 ≤ n`):

- Reduced Fréchet derivative, auxiliary variables
  `p₂, p₃, q₂, q₃`, and annihilation
  `L_{(y, ytilde)}[(v, vhat)] = 0` for all `IsSpaceTimeC2` variations.
- Linearized state sensitivity along one-parameter state-control solution curves and the reduced
  cost boundary gradient for general, linear,
  and sigmoid-limited reaction terms.

## Main declarations

* `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_reduced_of_backwardAdjoint`,
  `Papers.arxiv_2208_13910.IsAdjointBoundaryInitialVars`,
  `Papers.arxiv_2208_13910.adjointP2`, `Papers.arxiv_2208_13910.adjointP3`,
  `Papers.arxiv_2208_13910.adjointQ2`, `Papers.arxiv_2208_13910.adjointQ3`:
  reduction of `L_{(y, ytilde)}` and canonical initial/boundary multipliers.
* `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_zero_of_linearBackwardAdjoint`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_zero_of_linearForwardAdjoint`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidBackwardAdjoint`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidForwardAdjoint`:
  annihilation of `L_{(y, ytilde)}` for backward and time-reversed forward adjoint solutions.
* `Papers.arxiv_2208_13910.IsLinearizedStateSensitivity`,
  `Papers.arxiv_2208_13910.isLinearizedStateSensitivity_of_solutionCurve`,
  `Papers.arxiv_2208_13910.terminalCostSensitivity_eq_neg_boundary_of_adjoint`,
  `Papers.arxiv_2208_13910.hasDerivAt_reducedPhaseFieldCost_of_generalAdjoint`,
  `Papers.arxiv_2208_13910.hasDerivAt_reducedPhaseFieldCost_of_linearForwardAdjoint`,
  `Papers.arxiv_2208_13910.hasDerivAt_reducedPhaseFieldCost_of_sigmoidForwardAdjoint`:
  linearized state sensitivity and reduced boundary cost gradient.

## Source correspondence

* ,
  :
  `phaseFieldLagrangianStateDeriv_eq_reduced_of_backwardAdjoint`, `IsAdjointBoundaryInitialVars`,
  `adjointP2`..`adjointQ3`, `phaseFieldLagrangianStateDeriv_eq_zero_of_linearForwardAdjoint`,
  `phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidForwardAdjoint`.
* :
  `IsLinearizedStateSensitivity`, `isLinearizedStateSensitivity_of_solutionCurve`,
  `terminalCostSensitivity_eq_neg_boundary_of_adjoint`,
  `hasDerivAt_reducedPhaseFieldCost_of_linearForwardAdjoint`,
  `hasDerivAt_reducedPhaseFieldCost_of_sigmoidForwardAdjoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace Papers.arxiv_2208_13910

section ReducedDerivativeAndAnnihilation

variable {n : ℕ}

private lemma continuousOn_normalDeriv_frontier {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {u u_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsSpaceTimeC2 T Ω u u_t) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪gradient (u p.1) p.2, -gradient ρ p.2⟫_ℝ)
      (Icc 0 T ×ˢ frontier Ω) :=
  hu.continuousOn_grad_frontier.inner
    (((hρ_cd.continuous_gradient (by simp)).comp continuous_snd).neg.continuousOn)

private lemma intervalIntegral_space_eq_zero_of_Ioo {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, f t x = 0) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x) = 0 :=
  intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ setIntegral_eq_zero_of_forall_eq_zero (hf t ht)

private lemma intervalIntegral_surface_eq_zero_of_Ioo_frontier {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, f t x = 0) :
    (∫ t in (0 : ℝ)..T, ∫ x, f t x ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 :=
  intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ integral_eq_zero_of_ae <| by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hf t ht x hx

/-- **Reduced Fréchet derivative**: when `(p₁, q₁)`
solves `IsGeneralBackwardAdjoint`, the interior and terminal integrals in
`phaseFieldLagrangianStateDeriv` vanish, leaving only the initial-time (`t = 0`) and boundary
(`∂Ω`) terms in `p₂, p₃, q₂, q₃`. -/
theorem phaseFieldLagrangianStateDeriv_eq_reduced_of_backwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (H γ ξ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₃ v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ closure Ω))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ closure Ω))
    (hp₁ : IsSpaceTimeC2 T Ω p₁ p₁_t) (hq₁ : IsSpaceTimeC2 T Ω q₁ q₁_t)
    (hp₂ : ContinuousOn p₂ (closure Ω))
    (hp₃ : ContinuousOn (Function.uncurry p₃) (Icc 0 T ×ˢ frontier Ω))
    (hq₂ : ContinuousOn q₂ (closure Ω))
    (hq₃ : ContinuousOn (Function.uncurry q₃) (Icc 0 T ×ˢ frontier Ω))
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hadj : IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t =
      (∫ x in Ω, (p₂ x - p₁ 0 x) * v 0 x) +
        (∫ t in (0 : ℝ)..T, ∫ x,
          v t x * (⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ + p₃ t x)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ x in Ω, (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * vhat 0 x) +
        ∫ t in (0 : ℝ)..T, ∫ x,
          (q₃ t x + ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ) * vhat t x
          ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  obtain ⟨hp_pde, hp_bc, hp_T, hq_pde, hq_bc, hq_T⟩ :=
    (isGeneralBackwardAdjoint_iff T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t).mp hadj
  have h5 : (∫ t in (0 : ℝ)..T, ∫ x,
      p₁ t x * ⟪gradient (v t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 :=
    intervalIntegral_surface_eq_zero_of_Ioo_frontier hT fun t ht x hx ↦ by
      rw [hp_bc t (Ioo_subset_Icc_self ht) x hx, zero_mul]
  have h6 : (∫ x in Ω, p₁ T x * v T x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_T x hx, zero_mul]
  have h9 : (∫ t in (0 : ℝ)..T, ∫ x,
      ξ ^ 2 * q₁ t x * ⟪gradient (vhat t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      0 :=
    intervalIntegral_surface_eq_zero_of_Ioo_frontier hT fun t ht x hx ↦ by
      rw [hq_bc t (Ioo_subset_Icc_self ht) x hx, mul_zero, zero_mul]
  rw [phaseFieldLagrangianStateDeriv_eq_expanded hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t p₂ p₃ q₁ q₁_t q₂ q₃ v v_t vhat vhat_t
      hyt_f hyt hr_y hr_tilde hp₁ hq₁ hp₂ hp₃ hq₂ hq₃ hv hvhat,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_T x hx, hq_T x hx]; ring,
    intervalIntegral_space_eq_zero_of_Ioo hT fun t ht x hx ↦ by
      have := hp_pde t ht x hx
      have hz : -p₁_t t x - Laplacian.laplacian (p₁ t) x + r_y t x * q₁ t x = 0 := by linarith
      rw [hz, zero_mul],
    h5, h6,
    intervalIntegral_space_eq_zero_of_Ioo hT fun t ht x hx ↦ by
      have := hq_pde t ht x hx
      have hz : -γ * ξ ^ 2 * q₁_t t x - ξ ^ 2 * Laplacian.laplacian (q₁ t) x +
          H * p₁_t t x + r_tilde t x * q₁ t x = 0 := by linarith
      rw [hz, zero_mul],
    h9]
  ring

/-- **Additional adjoint variable assignments**:
`p₂ = p₁|_{t=0}`, `p₃ = -∇p₁ · n|_{∂Ω}`, `q₂ = (γ ξ² q₁ - H p₁)|_{t=0}`,
`q₃ = -ξ² ∇q₁ · n|_{∂Ω}` with outward unit normal `n = -gradient ρ`. -/
def IsAdjointBoundaryInitialVars (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (p₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x ∈ Ω, p₂ x = p₁ 0 x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₃ t x = -⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ) ∧
    (∀ x ∈ Ω, q₂ x = γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₃ t x = -ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ)

lemma isAdjointBoundaryInitialVars_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (p₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : EuclideanSpace ℝ (Fin n) → ℝ) (p₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (q₂ : EuclideanSpace ℝ (Fin n) → ℝ) (q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAdjointBoundaryInitialVars T Ω H γ ξ ρ p₁ q₁ p₂ p₃ q₂ q₃ ↔
      (∀ x ∈ Ω, p₂ x = p₁ 0 x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₃ t x = -⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ) ∧
        (∀ x ∈ Ω, q₂ x = γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
          q₃ t x = -ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ) := Iff.rfl

/-- Canonical initial multiplier `p₂(x) = p₁(0, x)`. -/
def adjointP2 (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p₁ 0 x

lemma adjointP2_def (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    adjointP2 p₁ = fun x ↦ p₁ 0 x := by rfl

@[simp, grind =]
lemma adjointP2_apply (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    adjointP2 p₁ x = p₁ 0 x := by rfl

/-- Canonical boundary multiplier `p₃(t, x) = -⟪∇p₁(t, x), -∇ρ(x)⟫`. -/
def adjointP3 (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ

lemma adjointP3_def (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    adjointP3 ρ p₁ = fun t x ↦ -⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ := by rfl

@[simp, grind =]
lemma adjointP3_apply (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    adjointP3 ρ p₁ t x = -⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ := by rfl

/-- Canonical initial multiplier `q₂(x) = γ ξ² q₁(0, x) - H p₁(0, x)`. -/
def adjointQ2 (H γ ξ : ℝ) (p₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x

lemma adjointQ2_def (H γ ξ : ℝ) (p₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    adjointQ2 H γ ξ p₁ q₁ = fun x ↦ γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x := by rfl

@[simp, grind =]
lemma adjointQ2_apply (H γ ξ : ℝ) (p₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    adjointQ2 H γ ξ p₁ q₁ x = γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x := by rfl

/-- Canonical boundary multiplier `q₃(t, x) = -ξ² ⟪∇q₁(t, x), -∇ρ(x)⟫`. -/
def adjointQ3 (ξ : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ

lemma adjointQ3_def (ξ : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    adjointQ3 ξ ρ q₁ = fun t x ↦ -ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ := by rfl

@[simp, grind =]
lemma adjointQ3_apply (ξ : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    adjointQ3 ξ ρ q₁ t x = -ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ := by rfl

/-- The canonical functions `adjointP2`, `adjointP3`, `adjointQ2`, `adjointQ3` satisfy
`IsAdjointBoundaryInitialVars`. -/
theorem isAdjointBoundaryInitialVars_canonical (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAdjointBoundaryInitialVars T Ω H γ ξ ρ p₁ q₁
      (adjointP2 p₁) (adjointP3 ρ p₁) (adjointQ2 H γ ξ p₁ q₁) (adjointQ3 ξ ρ q₁) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- **General backward adjoint annihilation (`L_{(y, ytilde)} = 0`)**: whenever `(p₁, q₁)` solves
`IsGeneralBackwardAdjoint` and `(p₂, p₃, q₂, q₃)` satisfies `IsAdjointBoundaryInitialVars`,
`phaseFieldLagrangianStateDeriv` vanishes for every `IsSpaceTimeC2` variation `(v, vhat)`. -/
theorem phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {H γ ξ : ℝ} {ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde r_y r_tilde p₁ p₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ closure Ω))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ closure Ω))
    (hp₁ : IsSpaceTimeC2 T Ω p₁ p₁_t) (hq₁ : IsSpaceTimeC2 T Ω q₁ q₁_t)
    (hadj : IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ p₁ q₁ p₂ p₃ q₂ q₃)
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde
      p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t = 0 := by
  have h0_m : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  obtain ⟨hp2, hp3, hq2, hq3⟩ := haux
  have hterm_p2 : (∫ x in Ω, v 0 x * p₂ x) = ∫ x in Ω, v 0 x * adjointP2 p₁ x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by rw [hp2 x hx, adjointP2_apply]
  have hterm_p3 : (∫ t in (0 : ℝ)..T, ∫ x, v t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ t in (0 : ℝ)..T, ∫ x, v t x * adjointP3 ρ p₁ t x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae <| by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      rw [hp3 t (Set.uIcc_of_le hT ▸ ht) x hx, adjointP3_apply]
  have hterm_q2 : (∫ x in Ω, vhat 0 x * q₂ x) = ∫ x in Ω, vhat 0 x * adjointQ2 H γ ξ p₁ q₁ x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by rw [hq2 x hx, adjointQ2_apply]
  have hterm_q3 : (∫ t in (0 : ℝ)..T, ∫ x, vhat t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ t in (0 : ℝ)..T, ∫ x, vhat t x * adjointQ3 ξ ρ q₁ t x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae <| by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      rw [hq3 t (Set.uIcc_of_le hT ▸ ht) x hx, adjointQ3_apply]
  rw [phaseFieldLagrangianStateDeriv_apply, hterm_p2, hterm_p3, hterm_q2, hterm_q3,
    ← phaseFieldLagrangianStateDeriv_apply,
    phaseFieldLagrangianStateDeriv_eq_reduced_of_backwardAdjoint hn hT hΩ hρ_cd hρ_pos
      hρ_zero hρ_norm H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t (adjointP2 p₁) (adjointP3 ρ p₁)
      q₁ q₁_t (adjointQ2 H γ ξ p₁ q₁) (adjointQ3 ξ ρ q₁) v v_t vhat vhat_t
      hyt_f hyt hr_y hr_tilde hp₁ hq₁ (continuousOn_fst_slice 0 h0_m hp₁.continuousOn_val)
      (continuousOn_normalDeriv_frontier hρ_cd hp₁).neg
      ((continuousOn_const.mul (continuousOn_fst_slice 0 h0_m hq₁.continuousOn_val)).sub
        (continuousOn_const.mul (continuousOn_fst_slice 0 h0_m hp₁.continuousOn_val)))
      (continuousOn_const.mul (continuousOn_normalDeriv_frontier hρ_cd hq₁)) hv hvhat hadj,
    setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ by simp [adjointP2_apply],
    intervalIntegral_surface_eq_zero_of_Ioo_frontier hT fun _ _ _ _ ↦ by simp [adjointP3_apply],
    setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ by simp [adjointQ2_apply],
    intervalIntegral_surface_eq_zero_of_Ioo_frontier hT fun _ _ _ _ ↦ by simp [adjointQ3_apply] ]
  norm_num

private lemma continuousOn_linear_r_tilde {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω)) :
    ContinuousOn (Function.uncurry fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      (Icc 0 T ×ˢ closure Ω) :=
  ((continuousOn_const.mul (hyt.pow 2)).sub (continuousOn_const.mul hyt)).add continuousOn_const

/-- **Linear backward adjoint annihilation**: specialization of
`phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint` to `IsLinearBackwardAdjoint`. -/
theorem phaseFieldLagrangianStateDeriv_eq_zero_of_linearBackwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {H γ β ξ : ℝ} {ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde p₁ p₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hp₁ : IsSpaceTimeC2 T Ω p₁ p₁_t) (hq₁ : IsSpaceTimeC2 T Ω q₁ q₁_t)
    (hadj : IsLinearBackwardAdjoint T Ω H γ β ξ ytilde_f ytilde p₁ p₁_t q₁ q₁_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ p₁ q₁ p₂ p₃ q₂ q₃)
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde
      (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t = 0 := by
  have hadj' : IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde
      (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      p₁ p₁_t q₁ q₁_t := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      (isLinearBackwardAdjoint_iff T Ω H γ β ξ ytilde_f ytilde p₁ p₁_t q₁ q₁_t).mp hadj
    exact (isGeneralBackwardAdjoint_iff T Ω H γ ξ ytilde_f ytilde
      (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      p₁ p₁_t q₁ q₁_t).mpr ⟨h1, h2, h3, fun t ht x hx ↦ by linarith [h4 t ht x hx], h5, h6⟩
  exact phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint hn hT hΩ hρ_cd hρ_pos
    hρ_zero hρ_norm hyt_f hyt continuousOn_const (continuousOn_linear_r_tilde hyt)
    hp₁ hq₁ hadj' haux hv hvhat

/-- **Linear forward adjoint annihilation**: whenever `(p, q)` solves `IsLinearForwardAdjoint`
and `(p₂, p₃, q₂, q₃)` is assigned from `p₁(t) = p(T - t)`, `q₁(t) = q(T - t)`, the linear
directional state derivative `L_{(y, ytilde)}[(v, vhat)]` vanishes for all `IsSpaceTimeC2`
variations `(v, vhat)`. -/
theorem phaseFieldLagrangianStateDeriv_eq_zero_of_linearForwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {H γ β ξ : ℝ} {ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde p p_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hp : IsSpaceTimeC2 T Ω p p_t) (hq : IsSpaceTimeC2 T Ω q q_t)
    (hadj : IsLinearForwardAdjoint T Ω H γ β ξ ytilde_f ytilde p p_t q q_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ
      (fun t x ↦ p (T - t) x) (fun t x ↦ q (T - t) x) p₂ p₃ q₂ q₃)
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde
      (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      (fun t x ↦ p (T - t) x) p₂ p₃ (fun t x ↦ q (T - t) x) q₂ q₃ v v_t vhat vhat_t = 0 := by
  have hbwd : IsLinearBackwardAdjoint T Ω H γ β ξ ytilde_f ytilde
      (fun t x ↦ p (T - t) x) (fun t x ↦ -p_t (T - t) x)
      (fun t x ↦ q (T - t) x) (fun t x ↦ -q_t (T - t) x) := by
    rw [← isLinearForwardAdjoint_iff_backward]
    simpa only [sub_sub_cancel, neg_neg] using hadj
  exact phaseFieldLagrangianStateDeriv_eq_zero_of_linearBackwardAdjoint hn hT hΩ hρ_cd hρ_pos
    hρ_zero hρ_norm hyt_f hyt hp.timeRev hq.timeRev hbwd haux hv hvhat

private lemma continuousOn_sigmoid_coeffs {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    {y ytilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω)) :
    ContinuousOn (Function.uncurry fun t x ↦
        β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (Icc 0 T ×ˢ closure Ω) ∧
    ContinuousOn (Function.uncurry fun t x ↦
        sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      (Icc 0 T ×ˢ closure Ω) := by
  have hsig : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      sigmoidLimiter ε₀ ε₁ (ytilde p.1 p.2)) (Icc 0 T ×ˢ closure Ω) :=
    (contDiff_one_sigmoidLimiter hε).continuous.comp_continuousOn hyt
  have hdsig : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      sigmoidLimiterDeriv ε₀ ε₁ (ytilde p.1 p.2)) (Icc 0 T ×ˢ closure Ω) :=
    (continuous_sigmoidLimiterDeriv ε₀ ε₁).comp_continuousOn hyt
  refine ⟨(continuousOn_const.mul (hyt.sub (hyt.pow 2))).mul hsig, ?_⟩
  have heq : (Function.uncurry fun t x ↦
      sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x)) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (6 * ytilde p.1 p.2 ^ 2 -
        6 * ytilde p.1 p.2 + 1) + β * ξ * (y p.1 p.2 - y_mt) *
        (sigmoidLimiter ε₀ ε₁ (ytilde p.1 p.2) +
          ytilde p.1 p.2 * sigmoidLimiterDeriv ε₀ ε₁ (ytilde p.1 p.2) -
          2 * ytilde p.1 p.2 * sigmoidLimiter ε₀ ε₁ (ytilde p.1 p.2) -
          ytilde p.1 p.2 ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ (ytilde p.1 p.2)) := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, sigmoidReactionTildeNegDeriv_apply]
  rw [heq]
  exact (((continuousOn_const.mul (hyt.pow 2)).sub (continuousOn_const.mul hyt)).add
    continuousOn_const).add ((continuousOn_const.mul (hy.sub continuousOn_const)).mul
    (((hsig.add (hyt.mul hdsig)).sub ((continuousOn_const.mul hyt).mul hsig)).sub
      ((hyt.pow 2).mul hdsig)))

/-- **Sigmoid backward adjoint annihilation**: specialization of
`phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint` to `IsSigmoidBackwardAdjoint`.
-/
theorem phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidBackwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {H γ β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    {ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y ytilde p₁ p₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hp₁ : IsSpaceTimeC2 T Ω p₁ p₁_t) (hq₁ : IsSpaceTimeC2 T Ω q₁ q₁_t)
    (hadj : IsSigmoidBackwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p₁ p₁_t q₁ q₁_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ p₁ q₁ p₂ p₃ q₂ q₃)
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t = 0 := by
  obtain ⟨hr_y, hr_tilde⟩ := continuousOn_sigmoid_coeffs hε hy hyt
  have hadj' : IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      p₁ p₁_t q₁ q₁_t :=
    (isGeneralBackwardAdjoint_iff T Ω H γ ξ ytilde_f ytilde _ _ p₁ p₁_t q₁ q₁_t).mpr
      ((isSigmoidBackwardAdjoint_iff T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f
        y ytilde p₁ p₁_t q₁ q₁_t).mp hadj)
  exact phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint hn hT hΩ hρ_cd hρ_pos
    hρ_zero hρ_norm hyt_f hyt hr_y hr_tilde hp₁ hq₁ hadj' haux hv hvhat

/-- **Sigmoid forward adjoint annihilation**: whenever `(p, q)` solves `IsSigmoidForwardAdjoint`
and `(p₂, p₃, q₂, q₃)` is assigned from `p₁(t) = p(T - t)`, `q₁(t) = q(T - t)`, the sigmoid
directional state derivative `L_{(y, ytilde)}[(v, vhat)]` vanishes for all `IsSpaceTimeC2`
variations `(v, vhat)`. -/
theorem phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidForwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {H γ β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    {ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y ytilde p p_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ closure Ω))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ closure Ω))
    (hp : IsSpaceTimeC2 T Ω p p_t) (hq : IsSpaceTimeC2 T Ω q q_t)
    (hadj : IsSigmoidForwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p p_t q q_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ
      (fun t x ↦ p (T - t) x) (fun t x ↦ q (T - t) x) p₂ p₃ q₂ q₃)
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      (fun t x ↦ p (T - t) x) p₂ p₃ (fun t x ↦ q (T - t) x) q₂ q₃ v v_t vhat vhat_t = 0 := by
  have hbwd : IsSigmoidBackwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde
      (fun t x ↦ p (T - t) x) (fun t x ↦ -p_t (T - t) x)
      (fun t x ↦ q (T - t) x) (fun t x ↦ -q_t (T - t) x) := by
    rw [← isSigmoidForwardAdjoint_iff_backward]
    simpa only [sub_sub_cancel, neg_neg] using hadj
  exact phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidBackwardAdjoint hn hT hΩ hρ_cd hρ_pos
    hρ_zero hρ_norm hε hyt_f hy hyt hp.timeRev hq.timeRev hbwd haux hv hvhat

end ReducedDerivativeAndAnnihilation

section LinearizedSensitivityAndReducedGradient

variable {n : ℕ}

/-- **Linearized state sensitivity PDE system** for a boundary control variation `s`:
linearization of `IsPhaseFieldStateSolution` around `(y, ytilde)` with negated reaction
derivatives `(r_y, r_tilde)`, zero initial data, homogeneous Dirichlet BC for `vhat`, and
Dirichlet BC `v|_{\partial\Omega} = s`. -/
def IsLinearizedStateSensitivity (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (r_y r_tilde s v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x = 0) ∧
    (∀ x ∈ Ω, v 0 x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, v t x = s t x) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * Laplacian.laplacian (vhat t) x +
        r_tilde t x * vhat t x + r_y t x * v t x = 0) ∧
    (∀ x ∈ Ω, vhat 0 x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, vhat t x = 0)

lemma isLinearizedStateSensitivity_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (r_y r_tilde s v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLinearizedStateSensitivity T Ω H γ ξ r_y r_tilde s v v_t vhat vhat_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x = 0) ∧
        (∀ x ∈ Ω, v 0 x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, v t x = s t x) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * Laplacian.laplacian (vhat t) x +
            r_tilde t x * vhat t x + r_y t x * v t x = 0) ∧
        (∀ x ∈ Ω, vhat 0 x = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, vhat t x = 0) := Iff.rfl

private lemma hasDerivAt_zero_of_eventuallyEq_const {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ τ ∈ Ioo (-δ) δ, f τ = c) : HasDerivAt f 0 0 :=
  (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq <| by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with τ hτ; exact hf τ hτ

/-- **Derivation of `IsLinearizedStateSensitivity` along a 1-parameter solution curve**:
differentiating `IsPhaseFieldStateSolution` for control `u + τ s` at `τ = 0` yields the linearized
sensitivity system for `(v, v_t, vhat, vhat_t)`. -/
theorem isLinearizedStateSensitivity_of_solutionCurve {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {H γ ξ : ℝ} {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ 1 f₀)
    {y_ini ytilde_ini : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc u s r_y r_tilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y_fam y_t_fam ytilde_fam ytilde_t_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hsol : ∀ τ ∈ Ioo (-δ) δ, IsPhaseFieldStateSolution T Ω H γ ξ (fun a b ↦ f₀ (a, b))
      y_ini ytilde_ini ytilde_bc (y_fam τ) (y_t_fam τ) (ytilde_fam τ) (ytilde_t_fam τ)
      (fun t x ↦ u t x + τ * s t x))
    (hv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun τ ↦ y_fam τ t x) (v t x) 0)
    (hv_t : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ y_t_fam τ t x) (v_t t x) 0)
    (hv_lap : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (y_fam τ t) x) (Laplacian.laplacian (v t) x) 0)
    (hvhat : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun τ ↦ ytilde_fam τ t x) (vhat t x) 0)
    (hvhat_t : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ ytilde_t_fam τ t x) (vhat_t t x) 0)
    (hvhat_lap : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (ytilde_fam τ t) x)
        (Laplacian.laplacian (vhat t) x) 0)
    (hr : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      -(fderiv ℝ f₀ (y_fam 0 t x, ytilde_fam 0 t x) (v t x, vhat t x)) =
        r_tilde t x * vhat t x + r_y t x * v t x) :
    IsLinearizedStateSensitivity T Ω H γ ξ r_y r_tilde s v v_t vhat vhat_t := by
  have h0_m : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  simp_rw [isPhaseFieldStateSolution_iff, stateOp1_apply, stateOp2_apply, stateOp3_apply,
    stateOp4_apply, stateOp5_apply, stateOp6_apply, sub_eq_zero] at hsol
  refine (isLinearizedStateSensitivity_iff T Ω H γ ξ r_y r_tilde s v v_t vhat vhat_t).mpr
    ⟨fun t ht x hx ↦ ((hv_t t ht x hx).fun_sub (hv_lap t ht x hx)).fun_sub
        ((hvhat_t t ht x hx).const_mul H) |>.unique <|
      hasDerivAt_zero_of_eventuallyEq_const (c := 0) hδ fun τ hτ ↦
        sub_eq_zero.mpr ((hsol τ hτ).1 t ht x hx),
    fun x hx ↦ (hv 0 h0_m x (subset_closure hx)).unique <|
      hasDerivAt_zero_of_eventuallyEq_const hδ fun τ hτ ↦ (hsol τ hτ).2.1 x hx,
    fun t ht x hx ↦ (hv t ht x (frontier_subset_closure hx)).unique <|
      (by simpa only [one_mul] using
          ((hasDerivAt_id' (0 : ℝ)).mul_const (s t x)).const_add (u t x) :
        HasDerivAt (fun τ : ℝ ↦ u t x + τ * s t x) (s t x) 0).congr_of_eventuallyEq <| by
          filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with τ hτ
          exact (hsol τ hτ).2.2.1 t ht x hx,
    fun t ht x hx ↦ ?_,
    fun x hx ↦ (hvhat 0 h0_m x (subset_closure hx)).unique <|
      hasDerivAt_zero_of_eventuallyEq_const hδ fun τ hτ ↦ (hsol τ hτ).2.2.2.2.1 x hx,
    fun t ht x hx ↦ (hvhat t ht x (frontier_subset_closure hx)).unique <|
      hasDerivAt_zero_of_eventuallyEq_const hδ fun τ hτ ↦ (hsol τ hτ).2.2.2.2.2 t ht x hx⟩
  have hpair : HasDerivAt (fun τ ↦ (y_fam τ t x, ytilde_fam τ t x)) (v t x, vhat t x) 0 :=
    (hv t (Ioo_subset_Icc_self ht) x (subset_closure hx)).prodMk
      (hvhat t (Ioo_subset_Icc_self ht) x (subset_closure hx))
  have hrxn := ((hf₀.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hpair).neg
  have heq := ((((hvhat_t t ht x hx).const_mul (γ * ξ ^ 2)).fun_sub
      ((hvhat_lap t ht x hx).const_mul (ξ ^ 2))).fun_add hrxn).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring) |>.unique <|
    hasDerivAt_zero_of_eventuallyEq_const (c := 0) hδ fun τ hτ ↦
      sub_eq_zero.mpr ((hsol τ hτ).2.2.2.1 t ht x hx)
  rw [hr t ht x hx] at heq; linarith

/-- **Terminal cost sensitivity identity**: whenever the adjoint equations annihilate
`phaseFieldLagrangianStateDeriv` at `(v, v_t, vhat, vhat_t)` and `(v, v_t, vhat, vhat_t)` solves
`IsLinearizedStateSensitivity` for boundary perturbation `s`, the terminal tracking sensitivity
`∫_Ω (ytilde(T) - ytilde_f) vhat(T)` equals `-∫_0^T ∫_{∂Ω} p₃ s dS dt`. -/
theorem terminalCostSensitivity_eq_neg_boundary_of_adjoint {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {H γ ξ : ℝ} {ytilde_f p₂ q₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde r_y r_tilde p₁ p₃ q₁ q₃ s v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hadj_zero : phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde
      p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t = 0)
    (hsens : IsLinearizedStateSensitivity T Ω H γ ξ r_y r_tilde s v v_t vhat vhat_t) :
    (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) =
      -∫ t in (0 : ℝ)..T, ∫ x, p₃ t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsens
  have hi2 : (∫ x in Ω, v 0 x * p₂ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [h2 x hx, zero_mul]
  have hi3 : (∫ t in (0 : ℝ)..T, ∫ x, v t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ t in (0 : ℝ)..T, ∫ x, p₃ t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    intervalIntegral.integral_congr fun t ht ↦ integral_congr_ae <| by
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      rw [h3 t (Set.uIcc_of_le hT ▸ ht) x hx, mul_comm]
  have hi5 : (∫ x in Ω, vhat 0 x * q₂ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [h5 x hx, zero_mul]
  have hi6 : (∫ t in (0 : ℝ)..T, ∫ x, vhat t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 :=
    intervalIntegral_surface_eq_zero_of_Ioo_frontier hT fun t ht x hx ↦ by
      rw [h6 t (Ioo_subset_Icc_self ht) x hx, zero_mul]
  rw [phaseFieldLagrangianStateDeriv_apply,
    intervalIntegral_space_eq_zero_of_Ioo hT fun t ht x hx ↦ by rw [h1 t ht x hx, zero_mul],
    hi2, hi3,
    intervalIntegral_space_eq_zero_of_Ioo hT fun t ht x hx ↦ by rw [h4 t ht x hx, zero_mul],
    hi5, hi6] at hadj_zero
  linarith

private lemma hasDerivAt_terminalTrackingCost {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_T_deriv : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {vhat_T : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hT_val_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ytilde_fam p.1 T p.2)
      (Ioo (-δ) δ ×ˢ closure Ω))
    (hT_deriv : ∀ τ ∈ Ioo (-δ) δ, ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ ytilde_fam s T x) (ytilde_T_deriv τ x) τ)
    (hT_deriv_cont : ContinuousOn (Function.uncurry ytilde_T_deriv) (Ioo (-δ) δ ×ˢ closure Ω))
    (hvhat_T : ∀ x ∈ Ω, HasDerivAt (fun τ ↦ ytilde_fam τ T x) (vhat_T x) 0) :
    HasDerivAt
      (fun τ : ℝ ↦ (1 / 2 : ℝ) * ∫ x in Ω, (ytilde_fam τ T x - ytilde_f x) ^ 2)
      (∫ x in Ω, (ytilde_fam 0 T x - ytilde_f x) * vhat_T x) 0 := by
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ (ytilde_fam τ T x - ytilde_f x) ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun τ x ↦ 2 * (ytilde_fam τ T x - ytilde_f x) * ytilde_T_deriv τ x
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hF_int : ∀ τ ∈ Ioo (-δ) δ, Integrable (F τ) μ := fun τ hτ ↦ by
    have hslice : ContinuousOn (fun x ↦ ytilde_fam τ T x) (closure Ω) :=
      hT_val_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hτ, hx⟩
    exact (((hslice.sub hyt_f).pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure
  have hF_aesm : ∀ᶠ τ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F τ) μ :=
    Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun τ hτ ↦
      (hF_int τ hτ).aestronglyMeasurable
  have hF'_cont : ContinuousOn (Function.uncurry F') (Ioo (-δ) δ ×ˢ closure Ω) :=
    (continuousOn_const.mul
      (hT_val_cont.sub (hyt_f.comp continuousOn_snd fun _ h ↦ h.2))).mul hT_deriv_cont
  have hF'_int0 : Integrable (F' 0) μ :=
    ((hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨h0, hx⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hδ' : 0 < δ / 2 := half_pos hδ
  have hsub : Icc (-(δ / 2)) (δ / 2) ⊆ Ioo (-δ) δ :=
    fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hsub Subset.rfl))
  have h_bound : ∀ᵐ x ∂μ, ∀ τ ∈ Ioo (-(δ / 2)) (δ / 2), ‖F' τ x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx τ hτ
    exact hB (τ, x) ⟨Ioo_subset_Icc_self hτ, subset_closure hx⟩
  have h_diff : ∀ᵐ x ∂μ, ∀ τ ∈ Ioo (-(δ / 2)) (δ / 2), HasDerivAt (fun s ↦ F s x) (F' τ x) τ := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx τ hτ
    have hd := ((hT_deriv τ (hsub (Ioo_subset_Icc_self hτ)) x hx).sub_const (ytilde_f x)).pow 2
    refine hd.congr_deriv ?_; dsimp only [F']; simp only [Nat.cast_ofNat]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (μ := μ)
    (bound := fun _ ↦ B) (Ioo_mem_nhds (neg_lt_zero.mpr hδ') hδ') hF_aesm (hF_int 0 h0)
    hF'_int0.aestronglyMeasurable h_bound (integrable_const B) h_diff).2
  have hd_half := hd.const_mul (1 / 2 : ℝ)
  have hderiv_eq : (1 / 2 : ℝ) * ∫ x, F' 0 x ∂μ =
      ∫ x in Ω, (ytilde_fam 0 T x - ytilde_f x) * vhat_T x := by
    have hpt : ∀ x ∈ Ω, F' 0 x = 2 * ((ytilde_fam 0 T x - ytilde_f x) * vhat_T x) := fun x hx ↦ by
      have huniq := (hT_deriv 0 h0 x hx).unique (hvhat_T x hx)
      dsimp only [F']; rw [huniq]; ring
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, integral_const_mul]; ring
  rw [hderiv_eq] at hd_half
  exact hd_half

private lemma hasDerivAt_affine_var (a b τ : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b τ := by
  simpa only [one_mul] using ((hasDerivAt_id' τ).mul_const b).const_add a

private lemma neg_fderiv_eq_of_hasDerivAt {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ 1 f₀)
    {a b da db d : ℝ} (hd : HasDerivAt (fun τ : ℝ ↦ -f₀ (a + τ * da, b + τ * db)) d 0) :
    -(fderiv ℝ f₀ (a, b) (da, db)) = d := by
  have hline : HasDerivAt (fun τ : ℝ ↦ (a + τ * da, b + τ * db)) (da, db) 0 :=
    (hasDerivAt_affine_var a da 0).prodMk (hasDerivAt_affine_var b db 0)
  have hf : HasFDerivAt f₀ (fderiv ℝ f₀ (a, b)) (a + (0 : ℝ) * da, b + (0 : ℝ) * db) := by
    simpa only [zero_mul, add_zero] using (hf₀.differentiable (by norm_num) (a, b)).hasFDerivAt
  exact (hf.comp_hasDerivAt 0 hline).neg.unique hd

private lemma contDiff_linearReaction_prod (β ξ y_mt : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ linearReaction β ξ y_mt p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ linearReaction β ξ y_mt p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.2 * (1 - p.2) * (p.2 - 1 / 2) - β * ξ * (p.1 - y_mt) := by
    ext ⟨a, b⟩; simp only [linearReaction_apply]
  rw [heq]; exact ((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).mul
    (contDiff_snd.sub contDiff_const)).sub (contDiff_const.mul (contDiff_fst.sub contDiff_const))

private lemma neg_fderiv_linearReaction (β ξ y_mt a b da db : ℝ) :
    -(fderiv ℝ (fun p : ℝ × ℝ ↦ linearReaction β ξ y_mt p.1 p.2) (a, b) (da, db)) =
      (3 * b ^ 2 - 3 * b + 1 / 2) * db + (β * ξ) * da := by
  refine neg_fderiv_eq_of_hasDerivAt (contDiff_linearReaction_prod β ξ y_mt) ?_
  rw [show (fun τ : ℝ ↦ -(linearReaction β ξ y_mt (a + τ * da) (b + τ * db))) =
      fun τ ↦ -(doubleWellCubic (b + τ * db)) + β * ξ * (a + τ * da - y_mt) from
      funext fun _ ↦ by simp only [linearReaction_apply, doubleWellCubic_apply]; ring]
  have hb := (((hasDerivAt_doubleWellCubic (b + (0 : ℝ) * db)).comp (0 : ℝ)
    (hasDerivAt_affine_var b db 0))).neg
  have ha := ((hasDerivAt_affine_var a da 0).sub_const y_mt).const_mul (β * ξ)
  refine (hb.fun_add ha).congr_deriv ?_; simp only [zero_mul, add_zero]; ring

private lemma contDiff_sigmoidReaction_prod {β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ sigmoidReaction β ξ y_mt ε₀ ε₁ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ sigmoidReaction β ξ y_mt ε₀ ε₁ p.1 p.2) =
      fun p : ℝ × ℝ ↦ 2 * p.2 * (1 - p.2) *
        (p.2 - 1 / 2 + ξ * β * (1 / 2) * sigmoidLimiter ε₀ ε₁ p.2 * (y_mt - p.1)) := by
    ext ⟨a, b⟩; simp only [sigmoidReaction_apply]
  rw [heq]; exact (((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd)).mul
    ((contDiff_snd.sub contDiff_const).add ((contDiff_const.mul ((contDiff_one_sigmoidLimiter
    hε).comp contDiff_snd)).mul (contDiff_const.sub contDiff_fst))))

private lemma neg_fderiv_sigmoidReaction {β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    (a b da db : ℝ) :
    -(fderiv ℝ (fun p : ℝ × ℝ ↦ sigmoidReaction β ξ y_mt ε₀ ε₁ p.1 p.2) (a, b) (da, db)) =
      sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ a b * db +
        (β * ξ * (b - b ^ 2) * sigmoidLimiter ε₀ ε₁ b) * da := by
  refine neg_fderiv_eq_of_hasDerivAt (contDiff_sigmoidReaction_prod hε) ?_
  rw [show (fun τ : ℝ ↦ -(sigmoidReaction β ξ y_mt ε₀ ε₁ (a + τ * da) (b + τ * db))) =
      fun τ ↦ -(2 * doubleWellCubic (b + τ * db)) + β * ξ * ((b + τ * db -
        (b + τ * db) ^ 2) * sigmoidLimiter ε₀ ε₁ (b + τ * db)) * (a + τ * da - y_mt) from
      funext fun _ ↦ by simp only [sigmoidReaction_eq_expanded]; ring]
  have hb_lin := hasDerivAt_affine_var b db 0
  have ha_lin := (hasDerivAt_affine_var a da 0).sub_const y_mt
  have hcub := (((hasDerivAt_doubleWellCubic (b + (0 : ℝ) * db)).comp (0 : ℝ)
    hb_lin).const_mul 2).neg
  have hpoly : HasDerivAt (fun τ : ℝ ↦ (b + τ * db) - (b + τ * db) ^ 2)
      (db - 2 * b * db) 0 := by
    simpa [zero_mul, add_zero] using hb_lin.fun_sub
      ((hasDerivAt_pow 2 (b + (0 : ℝ) * db)).comp (0 : ℝ) hb_lin)
  have hsig := (hasDerivAt_sigmoidLimiter hε (b + (0 : ℝ) * db)).comp (0 : ℝ) hb_lin
  refine (hcub.fun_add (((hpoly.mul hsig).const_mul (β * ξ)).mul ha_lin)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, zero_mul, add_zero,
    sigmoidReactionTildeNegDeriv_apply]; ring

/-- **Reduced cost boundary gradient**:
for a general forward adjoint `(p, q)` with `(p₂, p₃, q₂, q₃)` assigned from
`p₁(t) = p(T - t)`, `q₁(t) = q(T - t)` and a 1-parameter `IsPhaseFieldStateSolution` curve
`(y_fam, y_t_fam, ytilde_fam, ytilde_t_fam)` for controls `u + τ s` (`τ ∈ (-δ, δ)`) whose
`τ`-derivative at `τ = 0` is `(v, v_t, vhat, vhat_t)` and whose terminal slice `ytilde_fam · T ·`
is `C¹` in `(τ, x)` on `(-δ, δ) × closure Ω`, the reduced cost functional
`τ ↦ J(ytilde_fam τ, u + τ s)` has derivative `phaseFieldLagrangianControlDeriv T Ω α u p₃ s`
at `τ = 0`. -/
theorem hasDerivAt_reducedPhaseFieldCost_of_generalAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {α H γ ξ : ℝ} {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ 1 f₀)
    {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc r_y r_tilde u s p p_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y_fam y_t_fam ytilde_fam ytilde_t_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_T_deriv : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt : ContinuousOn (Function.uncurry (ytilde_fam 0)) (Icc 0 T ×ˢ closure Ω))
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ closure Ω))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ closure Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hs : ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ frontier Ω))
    (hp : IsSpaceTimeC2 T Ω p p_t) (hq : IsSpaceTimeC2 T Ω q q_t)
    (hadj : IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f (ytilde_fam 0)
      (fun t x ↦ r_y (T - t) x) (fun t x ↦ r_tilde (T - t) x) p p_t q q_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ
      (fun t x ↦ p (T - t) x) (fun t x ↦ q (T - t) x) p₂ p₃ q₂ q₃)
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hsol : ∀ τ ∈ Ioo (-δ) δ, IsPhaseFieldStateSolution T Ω H γ ξ (fun a b ↦ f₀ (a, b))
      y_ini ytilde_ini ytilde_bc (y_fam τ) (y_t_fam τ) (ytilde_fam τ) (ytilde_t_fam τ)
      (fun t x ↦ u t x + τ * s t x))
    (hv_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun τ ↦ y_fam τ t x) (v t x) 0)
    (hv_t_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ y_t_fam τ t x) (v_t t x) 0)
    (hv_lap_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (y_fam τ t) x) (Laplacian.laplacian (v t) x) 0)
    (hvhat_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      HasDerivAt (fun τ ↦ ytilde_fam τ t x) (vhat t x) 0)
    (hvhat_t_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ ytilde_t_fam τ t x) (vhat_t t x) 0)
    (hvhat_lap_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (ytilde_fam τ t) x)
        (Laplacian.laplacian (vhat t) x) 0)
    (hr : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      -(fderiv ℝ f₀ (y_fam 0 t x, ytilde_fam 0 t x) (v t x, vhat t x)) =
        r_tilde t x * vhat t x + r_y t x * v t x)
    (hT_val_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ytilde_fam p.1 T p.2)
      (Ioo (-δ) δ ×ˢ closure Ω))
    (hT_deriv : ∀ τ ∈ Ioo (-δ) δ, ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ ytilde_fam s T x) (ytilde_T_deriv τ x) τ)
    (hT_deriv_cont : ContinuousOn (Function.uncurry ytilde_T_deriv)
      (Ioo (-δ) δ ×ˢ closure Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldCost T Ω α ytilde_f (ytilde_fam τ) (fun t x ↦ u t x + τ * s t x))
      (phaseFieldLagrangianControlDeriv T Ω α u p₃ s) 0 := by
  have hbwd : IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f (ytilde_fam 0) r_y r_tilde
      (fun t x ↦ p (T - t) x) (fun t x ↦ -p_t (T - t) x)
      (fun t x ↦ q (T - t) x) (fun t x ↦ -q_t (T - t) x) := by
    rw [← isGeneralForwardAdjoint_iff_backward]
    simpa only [sub_sub_cancel, neg_neg] using hadj
  have hsens := isLinearizedStateSensitivity_of_solutionCurve hT hf₀ hδ hsol
    hv_deriv hv_t_deriv hv_lap_deriv hvhat_deriv hvhat_t_deriv hvhat_lap_deriv hr
  have hterm_eq := terminalCostSensitivity_eq_neg_boundary_of_adjoint hT
    (phaseFieldLagrangianStateDeriv_eq_zero_of_generalBackwardAdjoint hn hT hΩ hρ_cd
      hρ_pos hρ_zero hρ_norm hyt_f hyt hr_y hr_tilde hp.timeRev hq.timeRev hbwd haux hv hvhat)
    hsens
  have hterm := hasDerivAt_terminalTrackingCost hΩ hδ hyt_f hT_val_cont hT_deriv
    hT_deriv_cont fun x hx ↦ hvhat_deriv T (right_mem_Icc.mpr hT) x (subset_closure hx)
  have hcost_u_raw := hasDerivAt_phaseFieldLagrangian_control hn hT hΩ (α := α) (H := 0)
    (γ := 0) (ξ := 0) (f₀ := fun _ _ ↦ 0) (y_ini := 0) (ytilde_ini := 0) (ytilde_f := 0)
    (ytilde_bc := 0) (y := 0) (y_t := 0) (ytilde := 0) (ytilde_t := 0) (u := u) (s := s)
    (p₁ := 0) (p₂ := 0) (p₃ := 0) (q₁ := 0) (q₂ := 0) (q₃ := 0)
    continuousOn_const hu hs continuousOn_const
  have hcost_u : HasDerivAt (fun τ : ℝ ↦ (α / 2) * ∫ t in (0 : ℝ)..T,
        ∫ x, (u t x + τ * s t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω))
      (α * ∫ t in (0 : ℝ)..T, ∫ x, u t x * s t x ∂(TauCeti.PDE.surfaceMeasure Ω)) 0 := by
    refine (hcost_u_raw.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · dsimp only; rw [phaseFieldLagrangian_apply]; simp
    · rw [phaseFieldLagrangianControlDeriv_apply]; simp
  have heq_cost : (fun τ : ℝ ↦
      phaseFieldCost T Ω α ytilde_f (ytilde_fam τ) (fun t x ↦ u t x + τ * s t x)) =
      fun τ ↦ ((1 / 2 : ℝ) * ∫ x in Ω, (ytilde_fam τ T x - ytilde_f x) ^ 2) +
        (α / 2) * ∫ t in (0 : ℝ)..T,
          ∫ x, (u t x + τ * s t x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    ext τ; simp only [phaseFieldCost_apply]
  rw [heq_cost]
  refine (hterm.fun_add hcost_u).congr_deriv ?_
  rw [hterm_eq, phaseFieldLagrangianControlDeriv_apply]; ring

/-- **Reduced cost boundary gradient for the linear reaction term**. -/
theorem hasDerivAt_reducedPhaseFieldCost_of_linearForwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {α H γ β ξ y_mt : ℝ} {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc u s p p_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y_fam y_t_fam ytilde_fam ytilde_t_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_T_deriv : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hyt : ContinuousOn (Function.uncurry (ytilde_fam 0)) (Icc 0 T ×ˢ closure Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hs : ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ frontier Ω))
    (hp : IsSpaceTimeC2 T Ω p p_t) (hq : IsSpaceTimeC2 T Ω q q_t)
    (hadj : IsLinearForwardAdjoint T Ω H γ β ξ ytilde_f (ytilde_fam 0) p p_t q q_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ
      (fun t x ↦ p (T - t) x) (fun t x ↦ q (T - t) x) p₂ p₃ q₂ q₃)
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hsol : ∀ τ ∈ Ioo (-δ) δ, IsPhaseFieldStateSolution T Ω H γ ξ (linearReaction β ξ y_mt)
      y_ini ytilde_ini ytilde_bc (y_fam τ) (y_t_fam τ) (ytilde_fam τ) (ytilde_t_fam τ)
      (fun t x ↦ u t x + τ * s t x))
    (hv_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun τ ↦ y_fam τ t x) (v t x) 0)
    (hv_t_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ y_t_fam τ t x) (v_t t x) 0)
    (hv_lap_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (y_fam τ t) x) (Laplacian.laplacian (v t) x) 0)
    (hvhat_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      HasDerivAt (fun τ ↦ ytilde_fam τ t x) (vhat t x) 0)
    (hvhat_t_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ ytilde_t_fam τ t x) (vhat_t t x) 0)
    (hvhat_lap_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (ytilde_fam τ t) x)
        (Laplacian.laplacian (vhat t) x) 0)
    (hT_val_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ytilde_fam p.1 T p.2)
      (Ioo (-δ) δ ×ˢ closure Ω))
    (hT_deriv : ∀ τ ∈ Ioo (-δ) δ, ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ ytilde_fam s T x) (ytilde_T_deriv τ x) τ)
    (hT_deriv_cont : ContinuousOn (Function.uncurry ytilde_T_deriv)
      (Ioo (-δ) δ ×ˢ closure Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldCost T Ω α ytilde_f (ytilde_fam τ) (fun t x ↦ u t x + τ * s t x))
      (phaseFieldLagrangianControlDeriv T Ω α u p₃ s) 0 := by
  have hadj' : IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f (ytilde_fam 0)
      (fun t x ↦ (fun _ _ ↦ β * ξ) (T - t) x)
      (fun t x ↦ (fun s x' ↦ 3 * ytilde_fam 0 s x' ^ 2 -
        3 * ytilde_fam 0 s x' + 1 / 2) (T - t) x)
      p p_t q q_t := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      (isLinearForwardAdjoint_iff T Ω H γ β ξ ytilde_f (ytilde_fam 0) p p_t q q_t).mp hadj
    exact (isGeneralForwardAdjoint_iff T Ω H γ ξ ytilde_f (ytilde_fam 0)
      (fun t x ↦ (fun _ _ ↦ β * ξ) (T - t) x)
      (fun t x ↦ (fun s x' ↦ 3 * ytilde_fam 0 s x' ^ 2 -
        3 * ytilde_fam 0 s x' + 1 / 2) (T - t) x)
      p p_t q q_t).mpr ⟨h1, h2, h3, fun t ht x hx ↦ by linarith [h4 t ht x hx], h5, h6⟩
  exact hasDerivAt_reducedPhaseFieldCost_of_generalAdjoint hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    (contDiff_linearReaction_prod β ξ y_mt) hδ hyt_f hyt continuousOn_const
    (continuousOn_linear_r_tilde hyt) hu hs hp hq hadj' haux hv hvhat hsol
    hv_deriv hv_t_deriv hv_lap_deriv hvhat_deriv hvhat_t_deriv hvhat_lap_deriv
    (fun t _ x _ ↦ neg_fderiv_linearReaction β ξ y_mt _ _ _ _)
    hT_val_cont hT_deriv hT_deriv_cont

/-- **Reduced cost boundary gradient for the sigmoid-limited reaction term**. -/
theorem hasDerivAt_reducedPhaseFieldCost_of_sigmoidForwardAdjoint (hn : 2 ≤ n)
    {T : ℝ} (hT : 0 ≤ T) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {α H γ β ξ y_mt ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    {y_ini ytilde_ini ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_bc u s p p_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ : EuclideanSpace ℝ (Fin n) → ℝ} {p₃ q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {q₂ : EuclideanSpace ℝ (Fin n) → ℝ} {q₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v v_t vhat vhat_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y_fam y_t_fam ytilde_fam ytilde_t_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ytilde_T_deriv : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hyt_f : ContinuousOn ytilde_f (closure Ω))
    (hy : ContinuousOn (Function.uncurry (y_fam 0)) (Icc 0 T ×ˢ closure Ω))
    (hyt : ContinuousOn (Function.uncurry (ytilde_fam 0)) (Icc 0 T ×ˢ closure Ω))
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ frontier Ω))
    (hs : ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ frontier Ω))
    (hp : IsSpaceTimeC2 T Ω p p_t) (hq : IsSpaceTimeC2 T Ω q q_t)
    (hadj : IsSigmoidForwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f
      (y_fam 0) (ytilde_fam 0) p p_t q q_t)
    (haux : IsAdjointBoundaryInitialVars T Ω H γ ξ ρ
      (fun t x ↦ p (T - t) x) (fun t x ↦ q (T - t) x) p₂ p₃ q₂ q₃)
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hsol : ∀ τ ∈ Ioo (-δ) δ, IsPhaseFieldStateSolution T Ω H γ ξ
      (sigmoidReaction β ξ y_mt ε₀ ε₁) y_ini ytilde_ini ytilde_bc
      (y_fam τ) (y_t_fam τ) (ytilde_fam τ) (ytilde_t_fam τ)
      (fun t x ↦ u t x + τ * s t x))
    (hv_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun τ ↦ y_fam τ t x) (v t x) 0)
    (hv_t_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ y_t_fam τ t x) (v_t t x) 0)
    (hv_lap_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (y_fam τ t) x) (Laplacian.laplacian (v t) x) 0)
    (hvhat_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      HasDerivAt (fun τ ↦ ytilde_fam τ t x) (vhat t x) 0)
    (hvhat_t_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ ytilde_t_fam τ t x) (vhat_t t x) 0)
    (hvhat_lap_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      HasDerivAt (fun τ ↦ Laplacian.laplacian (ytilde_fam τ t) x)
        (Laplacian.laplacian (vhat t) x) 0)
    (hT_val_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ytilde_fam p.1 T p.2)
      (Ioo (-δ) δ ×ˢ closure Ω))
    (hT_deriv : ∀ τ ∈ Ioo (-δ) δ, ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ ytilde_fam s T x) (ytilde_T_deriv τ x) τ)
    (hT_deriv_cont : ContinuousOn (Function.uncurry ytilde_T_deriv)
      (Ioo (-δ) δ ×ˢ closure Ω)) :
    HasDerivAt
      (fun τ : ℝ ↦ phaseFieldCost T Ω α ytilde_f (ytilde_fam τ) (fun t x ↦ u t x + τ * s t x))
      (phaseFieldLagrangianControlDeriv T Ω α u p₃ s) 0 := by
  obtain ⟨hr_y, hr_tilde⟩ := continuousOn_sigmoid_coeffs hε hy hyt
  have hadj' : IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f (ytilde_fam 0)
      (fun t x ↦ (fun s x' ↦
        β * ξ * (ytilde_fam 0 s x' - ytilde_fam 0 s x' ^ 2) *
          sigmoidLimiter ε₀ ε₁ (ytilde_fam 0 s x')) (T - t) x)
      (fun t x ↦ (fun s x' ↦
        sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y_fam 0 s x') (ytilde_fam 0 s x'))
        (T - t) x)
      p p_t q q_t :=
    (isGeneralForwardAdjoint_iff T Ω H γ ξ ytilde_f (ytilde_fam 0) _ _ p p_t q q_t).mpr
      ((isSigmoidForwardAdjoint_iff T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f
        (y_fam 0) (ytilde_fam 0) p p_t q q_t).mp hadj)
  exact hasDerivAt_reducedPhaseFieldCost_of_generalAdjoint hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    (contDiff_sigmoidReaction_prod hε) hδ hyt_f hyt hr_y hr_tilde hu hs hp hq hadj' haux hv hvhat
    hsol hv_deriv hv_t_deriv hv_lap_deriv hvhat_deriv hvhat_t_deriv hvhat_lap_deriv
    (fun t _ x _ ↦ neg_fderiv_sigmoidReaction hε _ _ _ _)
    hT_val_cont hT_deriv hT_deriv_cont

end LinearizedSensitivityAndReducedGradient

end Papers.arxiv_2208_13910
