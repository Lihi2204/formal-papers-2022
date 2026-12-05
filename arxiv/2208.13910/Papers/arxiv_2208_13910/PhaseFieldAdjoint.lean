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

public import Papers.arxiv_2208_13910.PhaseFieldLagrangian

import Mathlib.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Calculus.Gradient

/-!
# Space-Time Integration by Parts and Phase Field Adjoint PDE Systems

Formalization of the space-time Green's second identity, integrated-by-parts expansion of the
directional state derivative `L_{(y, ytilde)}`, and the backward and time-reversed (`t ↦ T - t`)
adjoint PDE systems from Section 3 of Wodecki et al.
(`PF-Adjoint1.tex`, `arXiv:2208.13910v1`) under standard Lean axioms on smooth bounded domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`2 ≤ n`):

- Space-time Green's second identity (`spaceTimeIBP_laplacian`) and integrated-by-parts expansion of
  `phaseFieldLagrangianStateDeriv`.
- General, linear-reaction (– and
  –),
  and sigmoid-reaction (–
  ) backward and forward adjoint PDE systems and their
  equivalences under time reversal `t ↦ T - t`.

## Main declarations

* `Papers.arxiv_2208_13910.spaceTimeIBP_laplacian`,
  `Papers.arxiv_2208_13910.phaseFieldTermI_eq_ibp`,
  `Papers.arxiv_2208_13910.phaseFieldTermII_eq_ibp`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv_eq_expanded`: space-time integration by
  parts and expansion of `L_{(y, ytilde)}`.
* `Papers.arxiv_2208_13910.IsGeneralBackwardAdjoint`,
  `Papers.arxiv_2208_13910.IsGeneralForwardAdjoint`,
  `Papers.arxiv_2208_13910.isGeneralForwardAdjoint_iff_backward`: general backward and
  time-reversed adjoint PDE systems.
* `Papers.arxiv_2208_13910.IsLinearBackwardAdjoint`,
  `Papers.arxiv_2208_13910.IsLinearForwardAdjoint`,
  `Papers.arxiv_2208_13910.IsSigmoidBackwardAdjoint`,
  `Papers.arxiv_2208_13910.IsSigmoidForwardAdjoint`,
  `Papers.arxiv_2208_13910.IsPaperSigmoidBackwardAdjoint`,
  `Papers.arxiv_2208_13910.IsPaperSigmoidForwardAdjoint`: specialized backward and forward adjoint
  PDE systems for linear and sigmoid-limited reactions.

## Source correspondence

* , , :
  `phaseFieldTermI_eq_ibp`, `phaseFieldTermII_eq_ibp`,
  `phaseFieldLagrangianStateDeriv_eq_expanded`.
* –:
  `IsLinearBackwardAdjoint`, `IsLinearForwardAdjoint`, `isLinearForwardAdjoint_iff_backward`.
* , :
  `IsSigmoidBackwardAdjoint`, `IsSigmoidForwardAdjoint`, `IsPaperSigmoidBackwardAdjoint`,
  `IsPaperSigmoidForwardAdjoint`, `isSigmoidForwardAdjoint_iff_backward`.

## Formalization Notes

In `PF-Adjoint1.tex` (Section 3, eq.  and the definition of
`h(ztilde, z)`), the coefficient of `q` omits a factor of `2` on the cubic derivative and omits `ξ`
inside `h(ztilde, z)`; `IsSigmoidBackwardAdjoint` and `IsSigmoidForwardAdjoint` formalize the exact
repaired adjoint PDEs, while `IsPaperSigmoidBackwardAdjoint` and `IsPaperSigmoidForwardAdjoint`
capture the paper's stated equations verbatim for comparison.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace Papers.arxiv_2208_13910

section SpaceTimeGreenAndFrechetExpansion

variable {n : ℕ}

private lemma integrable_surface_continuous (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (TauCeti.PDE.surfaceMeasure Ω) := by
  have := TauCeti.PDE.isFiniteMeasure_surfaceMeasure hn hΩ
  have hi : IntegrableOn f (frontier Ω) (TauCeti.PDE.surfaceMeasure Ω) := hf.integrableOn_compact
    (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  rwa [IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.PDE.ae_surfaceMeasure_frontier Ω)] at hi

private lemma intervalIntegral_add_space {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2) (Icc 0 T ×ˢ closure Ω))
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ g p.1 p.2) (Icc 0 T ×ˢ closure Ω)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x + g t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, g t x := by
  rw [intervalIntegral.integral_congr fun t ht ↦ integral_add
    (integrableOn_continuous_domain hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hf))
    (integrableOn_continuous_domain hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hg))]
  exact intervalIntegral.integral_add (intervalIntegrable_space_of_continuous hT hΩ hf)
    (intervalIntegrable_space_of_continuous hT hΩ hg)

private lemma intervalIntegral_sub_space {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2) (Icc 0 T ×ˢ closure Ω))
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ g p.1 p.2) (Icc 0 T ×ˢ closure Ω)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x - g t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x) - ∫ t in (0 : ℝ)..T, ∫ x in Ω, g t x := by
  rw [intervalIntegral.integral_congr fun t ht ↦ integral_sub
    (integrableOn_continuous_domain hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hf))
    (integrableOn_continuous_domain hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hg))]
  exact intervalIntegral.integral_sub (intervalIntegrable_space_of_continuous hT hΩ hf)
    (intervalIntegrable_space_of_continuous hT hΩ hg)

private lemma intervalIntegral_add_surface (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2) (Icc 0 T ×ˢ frontier Ω))
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ g p.1 p.2) (Icc 0 T ×ˢ frontier Ω)) :
    (∫ t in (0 : ℝ)..T, ∫ x, f t x + g t x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (∫ t in (0 : ℝ)..T, ∫ x, f t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∫ t in (0 : ℝ)..T, ∫ x, g t x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rw [intervalIntegral.integral_congr fun t ht ↦ integral_add
    (integrable_surface_continuous hn hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hf))
    (integrable_surface_continuous hn hΩ (continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hg))]
  exact intervalIntegral.integral_add (intervalIntegrable_surface_of_continuous hn hT hΩ hf)
    (intervalIntegrable_surface_of_continuous hn hT hΩ hg)

private lemma continuousOn_normalDeriv_frontier {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {u u_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsSpaceTimeC2 T Ω u u_t) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪gradient (u p.1) p.2, -gradient ρ p.2⟫_ℝ)
      (Icc 0 T ×ˢ frontier Ω) :=
  hu.continuousOn_grad_frontier.inner
    (((hρ_cd.continuous_gradient (by simp)).comp continuous_snd).neg.continuousOn)

/-- **Space-time Green's second identity**: integrating `greenSecondIdentity_neg` over
`t ∈ [0, T]` yields `∫_0^T ∫_Ω (-Δv) p₁ = -∫_0^T ∫_Ω (Δp₁) v + ∫_0^T ∫_{∂Ω} v ⟪∇p₁, -∇ρ⟫ dS -
∫_0^T ∫_{∂Ω} p₁ ⟪∇v, -∇ρ⟫ dS`. -/
theorem spaceTimeIBP_laplacian (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {v v_t p₁ p₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hp₁ : IsSpaceTimeC2 T Ω p₁ p₁_t) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, (-Laplacian.laplacian (v t) x) * p₁ t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in Ω, Laplacian.laplacian (p₁ t) x * v t x) +
        (∫ t in (0 : ℝ)..T, ∫ x,
          v t x * ⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        ∫ t in (0 : ℝ)..T, ∫ x,
          p₁ t x * ⟪gradient (v t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hiA : IntervalIntegrable
      (fun t ↦ -∫ x in Ω, Laplacian.laplacian (p₁ t) x * v t x) volume 0 T :=
    (intervalIntegrable_space_of_continuous hT hΩ
      (f := fun t x ↦ Laplacian.laplacian (p₁ t) x * v t x)
      (hp₁.continuousOn_laplacian.mul hv.continuousOn_val)).neg
  have hiB := intervalIntegrable_surface_of_continuous hn hT hΩ
    (f := fun t x ↦ v t x * ⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ)
    (hv.continuousOn_val_frontier.mul (continuousOn_normalDeriv_frontier hρ_cd hp₁))
  have hiC := intervalIntegrable_surface_of_continuous hn hT hΩ
    (f := fun t x ↦ p₁ t x * ⟪gradient (v t) x, -gradient ρ x⟫_ℝ)
    (hp₁.continuousOn_val_frontier.mul (continuousOn_normalDeriv_frontier hρ_cd hv))
  rw [intervalIntegral.integral_congr fun t ht ↦ greenSecondIdentity_neg hn hΩ hρ_cd hρ_pos
    hρ_zero hρ_norm (hv.contDiff_space (Set.uIcc_of_le hT ▸ ht))
    (hp₁.contDiff_space (Set.uIcc_of_le hT ▸ ht)),
    intervalIntegral.integral_sub (hiA.add hiB) hiC, intervalIntegral.integral_add hiA hiB]
  simp only [intervalIntegral.integral_neg]

/-- **Integration by parts of term `I.`**: offloads time and spatial
derivatives from `(v, vhat)` onto `p₁` in `∫_0^T ∫_Ω (v_t - Δv - H vhat_t) p₁`. -/
theorem phaseFieldTermI_eq_ibp (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (H : ℝ) {v v_t vhat vhat_t p₁ p₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hp₁ : IsSpaceTimeC2 T Ω p₁ p₁_t) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (v_t t x - Laplacian.laplacian (v t) x - H * vhat_t t x) * p₁ t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in Ω, p₁_t t x * v t x) +
        (∫ x in Ω, (p₁ T x * v T x - p₁ 0 x * v 0 x)) -
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, Laplacian.laplacian (p₁ t) x * v t x) +
        (∫ t in (0 : ℝ)..T, ∫ x,
          v t x * ⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        (∫ t in (0 : ℝ)..T, ∫ x,
          p₁ t x * ⟪gradient (v t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, H * p₁_t t x * vhat t x) +
        ∫ x in Ω, (-H * (p₁ T x * vhat T x) + H * (p₁ 0 x * vhat 0 x)) := by
  have hc1 := hv.continuousOn_dt.mul hp₁.continuousOn_val
  have hc2 := hv.continuousOn_laplacian.neg.mul hp₁.continuousOn_val
  have hc3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      H * (vhat_t p.1 p.2 * p₁ p.1 p.2)) (Icc 0 T ×ˢ closure Ω) :=
    continuousOn_const.mul (hvhat.continuousOn_dt.mul hp₁.continuousOn_val)
  rw [intervalIntegral.integral_congr fun _ _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
      (fun _ _ ↦ by ring : ∀ x ∈ Ω,
        (v_t _ x - Laplacian.laplacian (v _) x - H * vhat_t _ x) * p₁ _ x =
          (v_t _ x * p₁ _ x + (-Laplacian.laplacian (v _) x) * p₁ _ x) -
            H * (vhat_t _ x * p₁ _ x)),
    intervalIntegral_sub_space hT hΩ (hc1.add hc2) hc3, intervalIntegral_add_space hT hΩ hc1 hc2]
  simp_rw [mul_assoc H]
  simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  rw [spaceTimeIBP_time hT hΩ hv hp₁,
    spaceTimeIBP_laplacian hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm hv hp₁,
    spaceTimeIBP_time hT hΩ hvhat hp₁,
    setIntegral_congr_fun hΩ.isOpen.measurableSet (fun _ _ ↦ by ring : ∀ x ∈ Ω,
      -H * (p₁ T x * vhat T x) + H * (p₁ 0 x * vhat 0 x) =
        (-H) * (p₁ T x * vhat T x - p₁ 0 x * vhat 0 x)),
    integral_const_mul]
  ring

/-- **Integration by parts of term `II.`**: offloads time and spatial
derivatives from `vhat` onto `q₁` in
`∫_0^T ∫_Ω (γ ξ² vhat_t - ξ² Δvhat + r_tilde vhat + r_y v) q₁`. -/
theorem phaseFieldTermII_eq_ibp (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (γ ξ : ℝ) {r_y r_tilde v v_t vhat vhat_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ closure Ω))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ closure Ω))
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t)
    (hq₁ : IsSpaceTimeC2 T Ω q₁ q₁_t) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, (γ * ξ ^ 2 * vhat_t t x -
      ξ ^ 2 * Laplacian.laplacian (vhat t) x + r_tilde t x * vhat t x +
      r_y t x * v t x) * q₁ t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in Ω, γ * ξ ^ 2 * q₁_t t x * vhat t x) +
        (∫ x in Ω, (γ * ξ ^ 2 * (q₁ T x * vhat T x) - γ * ξ ^ 2 * (q₁ 0 x * vhat 0 x))) +
        ξ ^ 2 * (-(∫ t in (0 : ℝ)..T, ∫ x in Ω, Laplacian.laplacian (q₁ t) x * vhat t x) -
          (∫ t in (0 : ℝ)..T, ∫ x,
            q₁ t x * ⟪gradient (vhat t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          ∫ t in (0 : ℝ)..T, ∫ x,
            vhat t x * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, r_tilde t x * q₁ t x * vhat t x) +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, r_y t x * q₁ t x * v t x := by
  have hc1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (γ * ξ ^ 2) * (vhat_t p.1 p.2 * q₁ p.1 p.2)) (Icc 0 T ×ˢ closure Ω) :=
    continuousOn_const.mul (hvhat.continuousOn_dt.mul hq₁.continuousOn_val)
  have hc2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ξ ^ 2 * ((-Laplacian.laplacian (vhat p.1) p.2) * q₁ p.1 p.2)) (Icc 0 T ×ˢ closure Ω) :=
    continuousOn_const.mul (hvhat.continuousOn_laplacian.neg.mul hq₁.continuousOn_val)
  have hc3 := (hr_tilde.mul hq₁.continuousOn_val).mul hvhat.continuousOn_val
  have hc4 := (hr_y.mul hq₁.continuousOn_val).mul hv.continuousOn_val
  rw [intervalIntegral.integral_congr fun _ _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
      (fun _ _ ↦ by ring : ∀ x ∈ Ω,
        (γ * ξ ^ 2 * vhat_t _ x - ξ ^ 2 * Laplacian.laplacian (vhat _) x +
          r_tilde _ x * vhat _ x + r_y _ x * v _ x) * q₁ _ x =
        ((γ * ξ ^ 2) * (vhat_t _ x * q₁ _ x) +
          ξ ^ 2 * ((-Laplacian.laplacian (vhat _) x) * q₁ _ x) +
          r_tilde _ x * q₁ _ x * vhat _ x) + r_y _ x * q₁ _ x * v _ x),
    intervalIntegral_add_space hT hΩ ((hc1.add hc2).add hc3) hc4,
    intervalIntegral_add_space hT hΩ (hc1.add hc2) hc3,
    intervalIntegral_add_space hT hΩ hc1 hc2]
  simp_rw [mul_assoc (γ * ξ ^ 2)]
  simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  rw [spaceTimeIBP_time hT hΩ hvhat hq₁,
    spaceTimeIBP_laplacian hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm hvhat hq₁,
    setIntegral_congr_fun hΩ.isOpen.measurableSet (fun _ _ ↦ by ring : ∀ x ∈ Ω,
      γ * ξ ^ 2 * (q₁ T x * vhat T x) - γ * ξ ^ 2 * (q₁ 0 x * vhat 0 x) =
        (γ * ξ ^ 2) * (q₁ T x * vhat T x - q₁ 0 x * vhat 0 x)),
    integral_const_mul]
  ring

/-- **Expanded directional Fréchet derivative**:
integrating by parts in time and space rewrites `phaseFieldLagrangianStateDeriv` into interior
adjoint PDE pairings, initial-time pairings at `t = 0`, terminal-time pairings at `t = T`, and
surface pairings on `∂Ω`. -/
theorem phaseFieldLagrangianStateDeriv_eq_expanded (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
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
    (hv : IsSpaceTimeC2 T Ω v v_t) (hvhat : IsSpaceTimeC2 T Ω vhat vhat_t) :
    phaseFieldLagrangianStateDeriv T Ω H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃ q₁ q₂ q₃ v v_t vhat vhat_t =
      (∫ x in Ω, (ytilde T x - ytilde_f x - H * p₁ T x + γ * ξ ^ 2 * q₁ T x) * vhat T x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (-p₁_t t x - Laplacian.laplacian (p₁ t) x + r_y t x * q₁ t x) * v t x) +
        (∫ x in Ω, (p₂ x - p₁ 0 x) * v 0 x) +
        (∫ t in (0 : ℝ)..T, ∫ x,
          v t x * (⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ + p₃ t x)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        (∫ t in (0 : ℝ)..T, ∫ x,
          p₁ t x * ⟪gradient (v t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ x in Ω, p₁ T x * v T x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, (-γ * ξ ^ 2 * q₁_t t x -
          ξ ^ 2 * Laplacian.laplacian (q₁ t) x + H * p₁_t t x +
          r_tilde t x * q₁ t x) * vhat t x) +
        (∫ x in Ω, (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * vhat 0 x) -
        (∫ t in (0 : ℝ)..T, ∫ x,
          ξ ^ 2 * q₁ t x * ⟪gradient (vhat t) x, -gradient ρ x⟫_ℝ
          ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∫ t in (0 : ℝ)..T, ∫ x,
          (q₃ t x + ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ) * vhat t x
          ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hT_m : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT
  have h0_m : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  have hp1_T := continuousOn_fst_slice T hT_m hp₁.continuousOn_val
  have hp1_0 := continuousOn_fst_slice 0 h0_m hp₁.continuousOn_val
  have hq1_T := continuousOn_fst_slice T hT_m hq₁.continuousOn_val
  have hq1_0 := continuousOn_fst_slice 0 h0_m hq₁.continuousOn_val
  have hv_T := continuousOn_fst_slice T hT_m hv.continuousOn_val
  have hv_0 := continuousOn_fst_slice 0 h0_m hv.continuousOn_val
  have hvh_T := continuousOn_fst_slice T hT_m hvhat.continuousOn_val
  have hvh_0 := continuousOn_fst_slice 0 h0_m hvhat.continuousOn_val
  have hterm_vhat : (∫ x in Ω, (ytilde T x - ytilde_f x - H * p₁ T x + γ * ξ ^ 2 * q₁ T x) *
      vhat T x) = (∫ x in Ω, (ytilde T x - ytilde_f x) * vhat T x) +
      (∫ x in Ω, (-H * (p₁ T x * vhat T x) + H * (p₁ 0 x * vhat 0 x))) +
      (∫ x in Ω, (γ * ξ ^ 2 * (q₁ T x * vhat T x) - γ * ξ ^ 2 * (q₁ 0 x * vhat 0 x))) +
      (∫ x in Ω, vhat 0 x * q₂ x) -
      ∫ x in Ω, (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * vhat 0 x := by
    let f1 := fun x ↦ (ytilde T x - ytilde_f x) * vhat T x
    let f2 := fun x ↦ -H * (p₁ T x * vhat T x) + H * (p₁ 0 x * vhat 0 x)
    let f3 := fun x ↦ γ * ξ ^ 2 * (q₁ T x * vhat T x) - γ * ξ ^ 2 * (q₁ 0 x * vhat 0 x)
    let f4 := fun x ↦ vhat 0 x * q₂ x
    let f5 := fun x ↦ (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * vhat 0 x
    have hi1 : IntegrableOn f1 Ω :=
      integrableOn_continuous_domain hΩ (((continuousOn_fst_slice T hT_m hyt).sub hyt_f).mul hvh_T)
    have hi2 : IntegrableOn f2 Ω := integrableOn_continuous_domain hΩ
      ((continuousOn_const.mul (hp1_T.mul hvh_T)).add (continuousOn_const.mul (hp1_0.mul hvh_0)))
    have hi3 : IntegrableOn f3 Ω := integrableOn_continuous_domain hΩ
      ((continuousOn_const.mul (hq1_T.mul hvh_T)).sub (continuousOn_const.mul (hq1_0.mul hvh_0)))
    have hi4 : IntegrableOn f4 Ω := integrableOn_continuous_domain hΩ (hvh_0.mul hq₂)
    have hi5 : IntegrableOn f5 Ω := integrableOn_continuous_domain hΩ
      ((((continuousOn_const.mul hp1_0).sub (continuousOn_const.mul hq1_0)).add hq₂).mul hvh_0)
    rw [← integral_add hi1 hi2, ← integral_add (f := fun x ↦ f1 x + f2 x) (hi1.add hi2) hi3,
      ← integral_add (f := fun x ↦ (f1 x + f2 x) + f3 x) ((hi1.add hi2).add hi3) hi4,
      ← integral_sub (f := fun x ↦ ((f1 x + f2 x) + f3 x) + f4 x)
        (((hi1.add hi2).add hi3).add hi4) hi5]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
      dsimp [f1, f2, f3, f4, f5]; ring
  have hvol_v : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (-p₁_t t x - Laplacian.laplacian (p₁ t) x + r_y t x * q₁ t x) * v t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in Ω, p₁_t t x * v t x) -
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, Laplacian.laplacian (p₁ t) x * v t x) +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, r_y t x * q₁ t x * v t x := by
    have hc1 := hp₁.continuousOn_dt.neg.mul hv.continuousOn_val
    have hc2 := hp₁.continuousOn_laplacian.mul hv.continuousOn_val
    have hc3 := (hr_y.mul hq₁.continuousOn_val).mul hv.continuousOn_val
    rw [intervalIntegral.integral_congr fun _ _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
        (fun _ _ ↦ by ring : ∀ x ∈ Ω,
          (-p₁_t _ x - Laplacian.laplacian (p₁ _) x + r_y _ x * q₁ _ x) * v _ x =
            (-p₁_t _ x * v _ x - Laplacian.laplacian (p₁ _) x * v _ x) + r_y _ x * q₁ _ x * v _ x),
      intervalIntegral_add_space hT hΩ (hc1.sub hc2) hc3, intervalIntegral_sub_space hT hΩ hc1 hc2]
    simp_rw [neg_mul, integral_neg, intervalIntegral.integral_neg]
  have hic_v : (∫ x in Ω, (p₂ x - p₁ 0 x) * v 0 x) + (∫ x in Ω, p₁ T x * v T x) =
      (∫ x in Ω, (p₁ T x * v T x - p₁ 0 x * v 0 x)) + ∫ x in Ω, v 0 x * p₂ x := by
    rw [← integral_add
        (integrableOn_continuous_domain hΩ (f := fun x ↦ (p₂ x - p₁ 0 x) * v 0 x)
          ((hp₂.sub hp1_0).mul hv_0))
        (integrableOn_continuous_domain hΩ (f := fun x ↦ p₁ T x * v T x) (hp1_T.mul hv_T)),
      ← integral_add
        (integrableOn_continuous_domain hΩ (f := fun x ↦ p₁ T x * v T x - p₁ 0 x * v 0 x)
          ((hp1_T.mul hv_T).sub (hp1_0.mul hv_0)))
        (integrableOn_continuous_domain hΩ (f := fun x ↦ v 0 x * p₂ x) (hv_0.mul hp₂))]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by ring
  have hsurf_v : (∫ t in (0 : ℝ)..T, ∫ x,
      v t x * (⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ + p₃ t x) ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (∫ t in (0 : ℝ)..T, ∫ x,
        v t x * ⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∫ t in (0 : ℝ)..T, ∫ x, v t x * p₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    rw [intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae <| Eventually.of_forall
        (fun x ↦ mul_add (v t x) ⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ (p₃ t x)),
      intervalIntegral_add_surface hn hT hΩ
        (f := fun t x ↦ v t x * ⟪gradient (p₁ t) x, -gradient ρ x⟫_ℝ)
        (g := fun t x ↦ v t x * p₃ t x)
        (hv.continuousOn_val_frontier.mul (continuousOn_normalDeriv_frontier hρ_cd hp₁))
        (hv.continuousOn_val_frontier.mul hp₃)]
  have hvol_vhat : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (-γ * ξ ^ 2 * q₁_t t x -
      ξ ^ 2 * Laplacian.laplacian (q₁ t) x + H * p₁_t t x +
      r_tilde t x * q₁ t x) * vhat t x) =
      -(∫ t in (0 : ℝ)..T, ∫ x in Ω, γ * ξ ^ 2 * q₁_t t x * vhat t x) -
        ξ ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in Ω, Laplacian.laplacian (q₁ t) x * vhat t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, H * p₁_t t x * vhat t x) +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, r_tilde t x * q₁ t x * vhat t x := by
    have hc1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        -γ * ξ ^ 2 * q₁_t p.1 p.2 * vhat p.1 p.2) (Icc 0 T ×ˢ closure Ω) :=
      (continuousOn_const.mul hq₁.continuousOn_dt).mul hvhat.continuousOn_val
    have hc2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ξ ^ 2 * (Laplacian.laplacian (q₁ p.1) p.2 * vhat p.1 p.2)) (Icc 0 T ×ˢ closure Ω) :=
      continuousOn_const.mul (hq₁.continuousOn_laplacian.mul hvhat.continuousOn_val)
    have hc3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        H * p₁_t p.1 p.2 * vhat p.1 p.2) (Icc 0 T ×ˢ closure Ω) :=
      (continuousOn_const.mul hp₁.continuousOn_dt).mul hvhat.continuousOn_val
    have hc4 := (hr_tilde.mul hq₁.continuousOn_val).mul hvhat.continuousOn_val
    rw [intervalIntegral.integral_congr fun _ _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
        (fun _ _ ↦ by ring : ∀ x ∈ Ω,
          (-γ * ξ ^ 2 * q₁_t _ x - ξ ^ 2 * Laplacian.laplacian (q₁ _) x +
            H * p₁_t _ x + r_tilde _ x * q₁ _ x) * vhat _ x =
          (-γ * ξ ^ 2 * q₁_t _ x * vhat _ x -
            ξ ^ 2 * (Laplacian.laplacian (q₁ _) x * vhat _ x) +
            H * p₁_t _ x * vhat _ x) + r_tilde _ x * q₁ _ x * vhat _ x),
      intervalIntegral_add_space hT hΩ ((hc1.sub hc2).add hc3) hc4,
      intervalIntegral_add_space hT hΩ (hc1.sub hc2) hc3,
      intervalIntegral_sub_space hT hΩ hc1 hc2,
      intervalIntegral.integral_congr fun _ _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet
        (fun _ _ ↦ by ring : ∀ x ∈ Ω,
          -γ * ξ ^ 2 * q₁_t _ x * vhat _ x = -(γ * ξ ^ 2 * q₁_t _ x * vhat _ x))]
    simp only [integral_neg, intervalIntegral.integral_neg, integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hsurf_vhat : (∫ t in (0 : ℝ)..T, ∫ x,
      (q₃ t x + ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ) * vhat t x
      ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (∫ t in (0 : ℝ)..T, ∫ x, vhat t x * q₃ t x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ξ ^ 2 * ∫ t in (0 : ℝ)..T, ∫ x,
          vhat t x * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    have hc2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ξ ^ 2 * (vhat p.1 p.2 * ⟪gradient (q₁ p.1) p.2, -gradient ρ p.2⟫_ℝ))
        (Icc 0 T ×ˢ frontier Ω) :=
      continuousOn_const.mul
        (hvhat.continuousOn_val_frontier.mul (continuousOn_normalDeriv_frontier hρ_cd hq₁))
    rw [intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae <| Eventually.of_forall
        (fun x ↦ by ring : ∀ x,
          (q₃ t x + ξ ^ 2 * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ) * vhat t x =
            vhat t x * q₃ t x + ξ ^ 2 * (vhat t x * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ)),
      intervalIntegral_add_surface hn hT hΩ
        (f := fun t x ↦ vhat t x * q₃ t x)
        (g := fun t x ↦ ξ ^ 2 * (vhat t x * ⟪gradient (q₁ t) x, -gradient ρ x⟫_ℝ))
        (hvhat.continuousOn_val_frontier.mul hq₃) hc2]
    simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  have hsurf_vhat_n : (∫ t in (0 : ℝ)..T, ∫ x,
      ξ ^ 2 * q₁ t x * ⟪gradient (vhat t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ξ ^ 2 * ∫ t in (0 : ℝ)..T, ∫ x,
        q₁ t x * ⟪gradient (vhat t) x, -gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    simp_rw [mul_assoc (ξ ^ 2)]; simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  rw [phaseFieldLagrangianStateDeriv_apply,
    phaseFieldTermI_eq_ibp hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm H hv hvhat hp₁,
    phaseFieldTermII_eq_ibp hn hT hΩ hρ_cd hρ_pos hρ_zero hρ_norm γ ξ hr_y hr_tilde hv hvhat hq₁,
    hterm_vhat, hvol_v, hsurf_v, hvol_vhat, hsurf_vhat, hsurf_vhat_n]
  linarith [hic_v]

end SpaceTimeGreenAndFrechetExpansion

section AdjointPDESystems

variable {n : ℕ}

/-- **General backward adjoint PDE system**: coupled terminal-boundary-value problem for
`(p₁, q₁)` on `(0, T) × Ω` driven by negated reaction derivatives `(r_y, r_tilde)`. -/
def IsGeneralBackwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p₁_t t x + Laplacian.laplacian (p₁ t) x = r_y t x * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₁ t x = 0) ∧
    (∀ x ∈ Ω, p₁ T x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * Laplacian.laplacian (q₁ t) x =
        H * p₁_t t x + r_tilde t x * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₁ t x = 0) ∧
    (∀ x ∈ Ω, γ * ξ ^ 2 * q₁ T x = ytilde_f x - ytilde T x)

lemma isGeneralBackwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p₁_t t x + Laplacian.laplacian (p₁ t) x = r_y t x * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₁ t x = 0) ∧
        (∀ x ∈ Ω, p₁ T x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * Laplacian.laplacian (q₁ t) x =
            H * p₁_t t x + r_tilde t x * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₁ t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q₁ T x = ytilde_f x - ytilde T x) := Iff.rfl

/-- Division-form terminal condition equivalence for `IsGeneralBackwardAdjoint` when
`γ ≠ 0` and `ξ ≠ 0`. -/
theorem isGeneralBackwardAdjoint_iff_div (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H : ℝ) {γ ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p₁_t t x + Laplacian.laplacian (p₁ t) x = r_y t x * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₁ t x = 0) ∧
        (∀ x ∈ Ω, p₁ T x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * Laplacian.laplacian (q₁ t) x =
            H * p₁_t t x + r_tilde t x * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₁ t x = 0) ∧
        (∀ x ∈ Ω, q₁ T x = (ytilde_f x - ytilde T x) / (γ * ξ ^ 2)) := by
  have hne : γ * ξ ^ 2 ≠ 0 := mul_ne_zero hγ (pow_ne_zero 2 hξ)
  simp only [isGeneralBackwardAdjoint_iff, eq_div_iff_mul_eq hne, mul_comm (q₁ T _)]

/-- **General forward (time-reversed) adjoint PDE system**: initial-boundary-value problem for
`p(t) = p₁(T - t)` and `q(t) = q₁(T - t)` on `(0, T) × Ω`. -/
def IsGeneralForwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde s_y s_tilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p_t t x = Laplacian.laplacian (p t) x - s_y t x * q t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p t x = 0) ∧
    (∀ x ∈ Ω, p 0 x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      γ * ξ ^ 2 * q_t t x =
        ξ ^ 2 * Laplacian.laplacian (q t) x + H * p_t t x - s_tilde t x * q t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q t x = 0) ∧
    (∀ x ∈ Ω, γ * ξ ^ 2 * q 0 x = ytilde_f x - ytilde T x)

lemma isGeneralForwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde s_y s_tilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde s_y s_tilde p p_t q q_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p_t t x = Laplacian.laplacian (p t) x - s_y t x * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p t x = 0) ∧
        (∀ x ∈ Ω, p 0 x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q_t t x =
            ξ ^ 2 * Laplacian.laplacian (q t) x + H * p_t t x - s_tilde t x * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q 0 x = ytilde_f x - ytilde T x) := Iff.rfl

/-- Division-form initial condition equivalence for `IsGeneralForwardAdjoint` when
`γ ≠ 0` and `ξ ≠ 0`. -/
theorem isGeneralForwardAdjoint_iff_div (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H : ℝ) {γ ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde s_y s_tilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde s_y s_tilde p p_t q q_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p_t t x = Laplacian.laplacian (p t) x - s_y t x * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p t x = 0) ∧
        (∀ x ∈ Ω, p 0 x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q_t t x =
            ξ ^ 2 * Laplacian.laplacian (q t) x + H * p_t t x - s_tilde t x * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q t x = 0) ∧
        (∀ x ∈ Ω, q 0 x = (ytilde_f x - ytilde T x) / (γ * ξ ^ 2)) := by
  have hne : γ * ξ ^ 2 ≠ 0 := mul_ne_zero hγ (pow_ne_zero 2 hξ)
  simp only [isGeneralForwardAdjoint_iff, eq_div_iff_mul_eq hne, mul_comm (q 0 _)]

/-- **Time-reversal equivalence** (`t ↦ T - t`): `(p, q)` solves the forward adjoint PDE system on
`[0, T]` if and only if `(p₁, q₁)` solves the backward adjoint PDE system on `[0, T]`. -/
theorem isGeneralForwardAdjoint_iff_backward (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ ξ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde
      (fun t x ↦ r_y (T - t) x) (fun t x ↦ r_tilde (T - t) x)
      (fun t x ↦ p₁ (T - t) x) (fun t x ↦ -p₁_t (T - t) x)
      (fun t x ↦ q₁ (T - t) x) (fun t x ↦ -q₁_t (T - t) x) ↔
    IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde r_y r_tilde p₁ p₁_t q₁ q₁_t := by
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo 0 T → T - t ∈ Ioo 0 T := fun ⟨h0, hT⟩ ↦
    ⟨sub_pos.mpr hT, sub_lt_self T h0⟩
  have hIcc : ∀ {t : ℝ}, t ∈ Icc 0 T → T - t ∈ Icc 0 T := fun ⟨h0, hT⟩ ↦
    ⟨sub_nonneg.mpr hT, sub_le_self T h0⟩
  simp only [isGeneralForwardAdjoint_iff, isGeneralBackwardAdjoint_iff, sub_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, h3, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, h6⟩
    · have h := h1 (T - t) (hIoo ht) x hx; simp only [sub_sub_cancel] at h; linarith
    · simpa only [sub_sub_cancel] using h2 (T - t) (hIcc ht) x hx
    · have h := h4 (T - t) (hIoo ht) x hx; simp only [sub_sub_cancel] at h; linarith
    · simpa only [sub_sub_cancel] using h5 (T - t) (hIcc ht) x hx
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ h2 (T - t) (hIcc ht) x hx, h3,
      fun t ht x hx ↦ ?_, fun t ht x hx ↦ h5 (T - t) (hIcc ht) x hx, h6⟩
    · linarith [h1 (T - t) (hIoo ht) x hx]
    · linarith [h4 (T - t) (hIoo ht) x hx]

/-- Backward adjoint PDE system for the linear reaction term `linearReaction`. -/
def IsLinearBackwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ β ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2) p₁ p₁_t q₁ q₁_t

/-- Explicit PDE, boundary, and terminal characterization of `IsLinearBackwardAdjoint`. -/
theorem isLinearBackwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ β ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLinearBackwardAdjoint T Ω H γ β ξ ytilde_f ytilde p₁ p₁_t q₁ q₁_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p₁_t t x + Laplacian.laplacian (p₁ t) x = β * ξ * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₁ t x = 0) ∧
        (∀ x ∈ Ω, p₁ T x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * Laplacian.laplacian (q₁ t) x =
            H * p₁_t t x + 3 * ytilde t x ^ 2 * q₁ t x - 3 * ytilde t x * q₁ t x +
              (1 / 2 : ℝ) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₁ t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q₁ T x = ytilde_f x - ytilde T x) := by
  change IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
    p₁ p₁_t q₁ q₁_t ↔ _
  rw [isGeneralBackwardAdjoint_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨h1, h2, h3, ?_, h5, h6⟩ <;>
    exact fun t ht x hx ↦ by linarith [h4 t ht x hx]

/-- Time-reversed forward adjoint PDE system for the linear reaction term. -/
def IsLinearForwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ β ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde (T - t) x ^ 2 - 3 * ytilde (T - t) x + 1 / 2)
    p p_t q q_t

/-- Explicit PDE, boundary, and initial characterization of `IsLinearForwardAdjoint`. -/
theorem isLinearForwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H γ β ξ : ℝ)
    (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLinearForwardAdjoint T Ω H γ β ξ ytilde_f ytilde p p_t q q_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, p_t t x = Laplacian.laplacian (p t) x - β * ξ * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p t x = 0) ∧
        (∀ x ∈ Ω, p 0 x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q_t t x =
            ξ ^ 2 * Laplacian.laplacian (q t) x + H * p_t t x -
              3 * ytilde (T - t) x ^ 2 * q t x + 3 * ytilde (T - t) x * q t x -
              (1 / 2 : ℝ) * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q 0 x = ytilde_f x - ytilde T x) := by
  change IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde (T - t) x ^ 2 - 3 * ytilde (T - t) x + 1 / 2)
    p p_t q q_t ↔ _
  rw [isGeneralForwardAdjoint_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨h1, h2, h3, ?_, h5, h6⟩ <;>
    exact fun t ht x hx ↦ by linarith [h4 t ht x hx]

/-- Time-reversal equivalence between `IsLinearForwardAdjoint` and `IsLinearBackwardAdjoint`. -/
theorem isLinearForwardAdjoint_iff_backward (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLinearForwardAdjoint T Ω H γ β ξ ytilde_f ytilde
      (fun t x ↦ p₁ (T - t) x) (fun t x ↦ -p₁_t (T - t) x)
      (fun t x ↦ q₁ (T - t) x) (fun t x ↦ -q₁_t (T - t) x) ↔
    IsLinearBackwardAdjoint T Ω H γ β ξ ytilde_f ytilde p₁ p₁_t q₁ q₁_t :=
  isGeneralForwardAdjoint_iff_backward T Ω H γ ξ ytilde_f ytilde
    (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2) p₁ p₁_t q₁ q₁_t

/-- Exact backward adjoint PDE system for the sigmoid-limited reaction term `sigmoidReaction`. -/
def IsSigmoidBackwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
    (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x)) p₁ p₁_t q₁ q₁_t

/-- Explicit PDE, boundary, and terminal characterization of `IsSigmoidBackwardAdjoint`. -/
theorem isSigmoidBackwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSigmoidBackwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p₁ p₁_t q₁ q₁_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        p₁_t t x + Laplacian.laplacian (p₁ t) x =
          β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₁ t x = 0) ∧
        (∀ x ∈ Ω, p₁ T x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * Laplacian.laplacian (q₁ t) x =
            H * p₁_t t x +
              sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₁ t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q₁ T x = ytilde_f x - ytilde T x) := Iff.rfl

/-- Exact time-reversed forward adjoint PDE system (repaired ,
) for `sigmoidReaction`. -/
def IsSigmoidForwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun t x ↦ β * ξ * (ytilde (T - t) x - ytilde (T - t) x ^ 2) *
      sigmoidLimiter ε₀ ε₁ (ytilde (T - t) x))
    (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y (T - t) x) (ytilde (T - t) x))
    p p_t q q_t

/-- Explicit PDE, boundary, and initial characterization of `IsSigmoidForwardAdjoint`. -/
theorem isSigmoidForwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSigmoidForwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p p_t q q_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        p_t t x = Laplacian.laplacian (p t) x -
          β * ξ * (ytilde (T - t) x - ytilde (T - t) x ^ 2) *
            sigmoidLimiter ε₀ ε₁ (ytilde (T - t) x) * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p t x = 0) ∧
        (∀ x ∈ Ω, p 0 x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q_t t x =
            ξ ^ 2 * Laplacian.laplacian (q t) x + H * p_t t x -
              sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y (T - t) x) (ytilde (T - t) x) *
                q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q 0 x = ytilde_f x - ytilde T x) := Iff.rfl

/-- Time-reversal equivalence between `IsSigmoidForwardAdjoint` and `IsSigmoidBackwardAdjoint`. -/
theorem isSigmoidForwardAdjoint_iff_backward (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSigmoidForwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde
      (fun t x ↦ p₁ (T - t) x) (fun t x ↦ -p₁_t (T - t) x)
      (fun t x ↦ q₁ (T - t) x) (fun t x ↦ -q₁_t (T - t) x) ↔
    IsSigmoidBackwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p₁ p₁_t q₁ q₁_t :=
  isGeneralForwardAdjoint_iff_backward T Ω H γ ξ ytilde_f ytilde
    (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
    (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x)) p₁ p₁_t q₁ q₁_t

/-- Paper's stated backward sigmoid adjoint PDE system (using `paperSigmoidReactionTildeNegDeriv`,
which omits a factor of `2` on the cubic derivative and `ξ` inside `h(ztilde, z)`). -/
def IsPaperSigmoidBackwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGeneralBackwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
    (fun t x ↦ paperSigmoidReactionTildeNegDeriv β y_mt ε₀ ε₁ (y t x) (ytilde t x)) p₁ p₁_t q₁ q₁_t

/-- Explicit PDE, boundary, and terminal characterization of `IsPaperSigmoidBackwardAdjoint`. -/
theorem isPaperSigmoidBackwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPaperSigmoidBackwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p₁ p₁_t q₁ q₁_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        p₁_t t x + Laplacian.laplacian (p₁ t) x =
          β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p₁ t x = 0) ∧
        (∀ x ∈ Ω, p₁ T x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * Laplacian.laplacian (q₁ t) x =
            H * p₁_t t x +
              paperSigmoidReactionTildeNegDeriv β y_mt ε₀ ε₁ (y t x) (ytilde t x) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q₁ t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q₁ T x = ytilde_f x - ytilde T x) := Iff.rfl

/-- Paper's stated forward sigmoid adjoint PDE system using `paperSigmoidReactionTildeNegDeriv`. -/
def IsPaperSigmoidForwardAdjoint (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsGeneralForwardAdjoint T Ω H γ ξ ytilde_f ytilde
    (fun t x ↦ β * ξ * (ytilde (T - t) x - ytilde (T - t) x ^ 2) *
      sigmoidLimiter ε₀ ε₁ (ytilde (T - t) x))
    (fun t x ↦ paperSigmoidReactionTildeNegDeriv β y_mt ε₀ ε₁ (y (T - t) x) (ytilde (T - t) x))
    p p_t q q_t

/-- Explicit PDE, boundary, and initial characterization of `IsPaperSigmoidForwardAdjoint`. -/
theorem isPaperSigmoidForwardAdjoint_iff (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p p_t q q_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPaperSigmoidForwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p p_t q q_t ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        p_t t x = Laplacian.laplacian (p t) x -
          β * ξ * (ytilde (T - t) x - ytilde (T - t) x ^ 2) *
            sigmoidLimiter ε₀ ε₁ (ytilde (T - t) x) * q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, p t x = 0) ∧
        (∀ x ∈ Ω, p 0 x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          γ * ξ ^ 2 * q_t t x =
            ξ ^ 2 * Laplacian.laplacian (q t) x + H * p_t t x -
              paperSigmoidReactionTildeNegDeriv β y_mt ε₀ ε₁ (y (T - t) x) (ytilde (T - t) x) *
                q t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, q t x = 0) ∧
        (∀ x ∈ Ω, γ * ξ ^ 2 * q 0 x = ytilde_f x - ytilde T x) := Iff.rfl

/-- Time-reversal equivalence between `IsPaperSigmoidForwardAdjoint` and
`IsPaperSigmoidBackwardAdjoint`. -/
theorem isPaperSigmoidForwardAdjoint_iff_backward (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y ytilde p₁ p₁_t q₁ q₁_t : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPaperSigmoidForwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde
      (fun t x ↦ p₁ (T - t) x) (fun t x ↦ -p₁_t (T - t) x)
      (fun t x ↦ q₁ (T - t) x) (fun t x ↦ -q₁_t (T - t) x) ↔
    IsPaperSigmoidBackwardAdjoint T Ω H γ β ξ y_mt ε₀ ε₁ ytilde_f y ytilde p₁ p₁_t q₁ q₁_t :=
  isGeneralForwardAdjoint_iff_backward T Ω H γ ξ ytilde_f ytilde
    (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
    (fun t x ↦ paperSigmoidReactionTildeNegDeriv β y_mt ε₀ ε₁ (y t x) (ytilde t x))
    p₁ p₁_t q₁ q₁_t

end AdjointPDESystems

end Papers.arxiv_2208_13910
