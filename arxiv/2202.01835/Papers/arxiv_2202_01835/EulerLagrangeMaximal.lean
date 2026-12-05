module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01835.EulerLagrangeFixedPoint
public import Papers.arxiv_2202_01835.EulerLagrangeLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Maximal Fixed-Point Solution and Transformed Euler--Lagrange ODE

This module derives the differential equation for `\zeta_\ast(r) = \mathcal{G}'(4 \pi \kappa
\rho_\ast(r))` and vanishing of the Euler--Lagrange residual `l(r)` for solutions of the Volterra
fixed-point equation, and constructs the canonical maximal positive sub-horizon density profile
`maximalDensity` by gluing all admissible local fixed-point solutions, following Håkan Andréasson
and Markus Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov system: a
particle-number-Casimir approach* (arXiv:2202.01835). All results are proved under standard Lean
axioms.

## Main declarations

- **Interior derivative, `\zeta`-ODE, and Euler--Lagrange equation**:
  `hasDerivAt_of_isFixedPointSol_Ioo`, `hasDerivAt_polytropicZeta_of_isFixedPointSol`,
  `eulerLagrangeResidual_eq_zero_of_isFixedPointSol`.
- **Admissible radii and canonical maximal solution**: `IsAdmissibleRadius`,
  `isAdmissibleRadius_def`, `isAdmissibleRadius_iff`, `exists_isAdmissibleRadius`,
  `isAdmissibleRadius_mono`, `exists_gt_isAdmissibleRadius`, `maximalDensity`,
  `maximalDensity_def`, `maximalDensity_eq_of_isFixedPointSol`, `maximalDensity_continuousOn`,
  `maximalDensity_isFixedPointSol`, `maximalDensity_bounds`, `maximalDensity_compactnessRatio_lt`,
  `maximalDensity_zero`, `maximalDensity_strictAntiOn`, `hasDerivAt_polytropicZeta_maximalDensity`,
  `eulerLagrangeResidual_maximalDensity_eq_zero`.

## Source correspondence

- Section 4 (, , , lines 942--979):
  `hasDerivAt_of_isFixedPointSol_Ioo`, `hasDerivAt_polytropicZeta_of_isFixedPointSol`,
  `eulerLagrangeResidual_eq_zero_of_isFixedPointSol`, `IsAdmissibleRadius`, `maximalDensity`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Interior Derivative, `\zeta`-ODE, and Euler--Lagrange Residual -/

section ZetaODE

/-- Two-sided derivative `\rho'(r) = -(4 \pi \kappa^2)^{-1} I_\rho(r)` at every interior point
`r \in (0, R)` of a continuous positive sub-horizon fixed-point solution. -/
theorem hasDerivAt_of_isFixedPointSol_Ioo {α σ η R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt ρ (-(1 / (4 * Real.pi * casimirKappa σ ^ 2)) * fixedPointIntegrand α σ ρ r) r :=
  (hasDerivWithinAt_of_isFixedPointSol hα hσ hR hρ hρ_pos hcomp hsol ⟨hr.1.le, hr.2.le⟩).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)

/-- Exact first-order radial ODE
`\zeta'(r) = (m(r)/r^2)(1 - 2 m(r)/r)^{-1} \zeta(r) - \kappa^{-1} r (1 - 2 m(r)/r)^{-1}
G(-\zeta(r))` on `(0, R)` for any continuous positive sub-horizon fixed-point solution. -/
theorem hasDerivAt_polytropicZeta_of_isFixedPointSol {α σ η R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
      ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) r := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hc_pos : 0 < 4 * Real.pi * casimirKappa σ := by positivity
  have hd_ρ := hasDerivAt_of_isFixedPointSol_Ioo hα hσ hR hρ hρ_pos hcomp hsol hr
  have hs_pos : 0 < 4 * Real.pi * casimirKappa σ * ρ r :=
    mul_pos hc_pos (hρ_pos r ⟨hr.1.le, hr.2.le⟩)
  have hd_arg : HasDerivAt (fun s ↦ 4 * Real.pi * casimirKappa σ * ρ s)
      (4 * Real.pi * casimirKappa σ *
        (-(1 / (4 * Real.pi * casimirKappa σ ^ 2)) * fixedPointIntegrand α σ ρ r)) r :=
    hd_ρ.const_mul (4 * Real.pi * casimirKappa σ)
  have hd_calG' : HasDerivAt (deriv (polytropicCalG α σ))
      (deriv (deriv (polytropicCalG α σ)) (4 * Real.pi * casimirKappa σ * ρ r))
      (4 * Real.pi * casimirKappa σ * ρ r) := by
    have hc2 : ContDiffOn ℝ 2 (polytropicCalG α σ) (Set.Ioi 0) := by
      rw [polytropicCalG_def]
      exact contDiffOn_cutoffCalG_Ioi hG
    have hc1 : ContDiffOn ℝ 1 (deriv (polytropicCalG α σ)) (Set.Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 hc2).2.2
    exact (hc1.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hs_pos) |>.hasDerivAt
  have hev_ζ : (fun s ↦ polytropicZeta α σ (ρ s)) =ᶠ[𝓝 r]
      (deriv (polytropicCalG α σ) ∘ fun s ↦ 4 * Real.pi * casimirKappa σ * ρ s) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have hsp : 0 < 4 * Real.pi * casimirKappa σ * ρ s :=
      mul_pos hc_pos (hρ_pos s ⟨hs.1.le, hs.2.le⟩)
    rw [Function.comp_apply, polytropicZeta_def, derivWithin_of_mem_nhds (Ici_mem_nhds hsp)]
  have hd_comp := (hd_calG'.comp r hd_arg).congr_of_eventuallyEq hev_ζ
  have hnegζ_eq : -polytropicZeta α σ (ρ r) =
      cutoffDerivInv α (polytropicG α σ) (-(4 * Real.pi * casimirKappa σ * ρ r)) := by
    rw [polytropicZeta_def, polytropicCalG_def,
      derivWithin_cutoffCalG_Ici hG hs_pos.le, neg_neg]
  have hmem_Ioo : -polytropicZeta α σ (ρ r) ∈ Set.Ioo 0 α := by
    rw [hnegζ_eq]
    exact cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs_pos)
  have hG''_pos : 0 < deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) :=
    hG.deriv2_pos_of_mem_Ioo hmem_Ioo
  have hcalG'' : deriv (deriv (polytropicCalG α σ)) (4 * Real.pi * casimirKappa σ * ρ r) =
      (deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)))⁻¹ := by
    rw [polytropicCalG_def, hnegζ_eq]
    exact deriv2_cutoffCalG hG hs_pos
  refine hd_comp.congr_deriv ?_
  rw [hcalG'', fixedPointIntegrand_def]
  simp only [hr.1.ne', ↓reduceIte]
  field_simp [hG''_pos.ne', hk_pos.ne', Real.pi_ne_zero]
  ring

/-- Vanishing of the radial Euler--Lagrange residual `l(r) = 0` on `(0, R)` for any continuous
positive sub-horizon fixed-point solution. -/
theorem eulerLagrangeResidual_eq_zero_of_isFixedPointSol {α σ η R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) (hr : r ∈ Set.Ioo 0 R) :
    eulerLagrangeResidual α σ ρ r = 0 := by
  have hk_ne : casimirKappa σ ≠ 0 := (casimirKappa_pos (by linarith)).ne'
  have hζ := hasDerivAt_polytropicZeta_of_isFixedPointSol hα hσ hR hρ hρ_pos hcomp hsol hr
  rw [eulerLagrangeResidual_eq hα hσ hρ (fun s hs ↦ (hρ_pos s hs).le) hr
    (hcomp r ⟨hr.1.le, hr.2.le⟩) hζ]
  have hzero :
      -casimirKappa σ *
          ((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
              polytropicZeta α σ (ρ r) -
            (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
              polytropicG α σ (-polytropicZeta α σ (ρ r)))) +
        casimirKappa σ * (massFunction ρ r / r ^ 2) *
          (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) -
        r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)) = 0 := by
    field_simp [hk_ne]
    ring
  rw [hzero, mul_zero]

end ZetaODE

/-! ### Part 2: Admissible Radii and Canonical Maximal Fixed-Point Profile -/

section MaximalConstruction

/-- Predicate asserting that `R > 0` supports a continuous positive sub-horizon fixed-point
solution on `[0, R]` with central density `\eta`. -/
def IsAdmissibleRadius (α σ η R : ℝ) : Prop :=
  0 < R ∧ ∃ ρ : ℝ → ℝ,
    ContinuousOn ρ (Set.Icc 0 R) ∧
    IsFixedPointSol α σ η R ρ ∧
    (∀ r ∈ Set.Icc 0 R, 0 < ρ r ∧ ρ r ≤ η) ∧
    (∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1)

theorem isAdmissibleRadius_def (α σ η R : ℝ) :
    IsAdmissibleRadius α σ η R ↔
      0 < R ∧ ∃ ρ : ℝ → ℝ,
        ContinuousOn ρ (Set.Icc 0 R) ∧
        IsFixedPointSol α σ η R ρ ∧
        (∀ r ∈ Set.Icc 0 R, 0 < ρ r ∧ ρ r ≤ η) ∧
        (∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1) := Iff.rfl

@[simp] theorem isAdmissibleRadius_iff (α σ η R : ℝ) :
    IsAdmissibleRadius α σ η R ↔
      0 < R ∧ ∃ ρ : ℝ → ℝ,
        ContinuousOn ρ (Set.Icc 0 R) ∧
        IsFixedPointSol α σ η R ρ ∧
        (∀ r ∈ Set.Icc 0 R, 0 < ρ r ∧ ρ r ≤ η) ∧
        (∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1) := Iff.rfl

/-- Existence of at least one admissible radius from local Banach fixed-point existence. -/
theorem exists_isAdmissibleRadius {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) :
    ∃ R, IsAdmissibleRadius α σ η R := by
  obtain ⟨R, hR⟩ := exists_isLocalRadius hα hσ hη
  obtain ⟨ρ, hρ_cont, hsol, _, hρ_bd, hcomp⟩ :=
    exists_isFixedPointSol_local hα hσ hη hη_le hR
  have hR_pos : 0 < R := ((isLocalRadius_iff α σ η R).1 hR).1.1
  exact ⟨R, hR_pos, ρ, hρ_cont, hsol,
    fun r hr ↦ ⟨lt_of_lt_of_le (half_pos hη) (hρ_bd r hr).1, (hρ_bd r hr).2⟩,
    fun r hr ↦ lt_of_le_of_lt (hcomp r hr) (by norm_num)⟩

/-- Downward closure of admissible radii on `(0, \infty)`. -/
theorem isAdmissibleRadius_mono {α σ η R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂)
    (hR₂ : IsAdmissibleRadius α σ η R₂) :
    IsAdmissibleRadius α σ η R₁ := by
  obtain ⟨_, ρ, hρ_cont, hsol, hρ_bd, hcomp⟩ := (isAdmissibleRadius_iff α σ η R₂).1 hR₂
  have hsub : Set.Icc 0 R₁ ⊆ Set.Icc 0 R₂ := Icc_subset_Icc le_rfl hle
  exact ⟨hR₁, ρ, hρ_cont.mono hsub, isFixedPointSol_mono_radius hle hsol,
    fun r hr ↦ hρ_bd r (hsub hr), fun r hr ↦ hcomp r (hsub hr)⟩

/-- Every admissible radius extends strictly to a larger admissible radius. -/
theorem exists_gt_isAdmissibleRadius {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R) :
    ∃ R' > R, IsAdmissibleRadius α σ η R' := by
  obtain ⟨hR_pos, ρ, hρ_cont, hsol, hρ_bd, hcomp⟩ := (isAdmissibleRadius_iff α σ η R).1 hR
  obtain ⟨ε, hε, ρ', hρ'_cont, _, hsol', hρ'_bd, hcomp'⟩ :=
    exists_extension_of_isFixedPointSol hα hσ hη hη_le hR_pos hρ_cont hsol hρ_bd hcomp
  exact ⟨R + ε, by linarith, by linarith, ρ', hρ'_cont, hsol', hρ'_bd, hcomp'⟩

/-- Canonical maximal density profile `\rho_\ast(r)` obtained by gluing all local admissible
fixed-point solutions (and set to `0` outside the union of admissible intervals). -/
noncomputable def maximalDensity (α σ η : ℝ) (r : ℝ) : ℝ :=
  @dite ℝ (0 ≤ r ∧ ∃ R, IsAdmissibleRadius α σ η R ∧ r ≤ R) (Classical.propDecidable _)
    (fun h ↦
      (Classical.choose ((isAdmissibleRadius_iff α σ η h.2.choose).1 h.2.choose_spec.1).2) r)
    (fun _ ↦ 0)

theorem maximalDensity_def (α σ η : ℝ) (r : ℝ) :
    maximalDensity α σ η r =
      @dite ℝ (0 ≤ r ∧ ∃ R, IsAdmissibleRadius α σ η R ∧ r ≤ R) (Classical.propDecidable _)
        (fun h ↦
          (Classical.choose ((isAdmissibleRadius_iff α σ η h.2.choose).1 h.2.choose_spec.1).2) r)
        (fun _ ↦ 0) := (rfl)

/-- `maximalDensity` vanishes at every radius not covered by any admissible interval. -/
theorem maximalDensity_of_not_exists {α σ η r : ℝ}
    (h : ¬ (0 ≤ r ∧ ∃ R, IsAdmissibleRadius α σ η R ∧ r ≤ R)) :
    maximalDensity α σ η r = 0 := by
  rw [maximalDensity_def, dite_eq_right_of_eq_false (eq_false h)]

/-- On any admissible interval `[0, R]`, `maximalDensity` coincides pointwise with every admissible
fixed-point solution on `[0, R]`. -/
theorem maximalDensity_eq_of_isFixedPointSol {α σ η R : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hR : 0 < R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hsol : IsFixedPointSol α σ η R ρ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 R, 0 < ρ r ∧ ρ r ≤ η)
    (hcomp : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1) :
    Set.EqOn (maximalDensity α σ η) ρ (Set.Icc 0 R) := by
  intro r hr
  have hcond : 0 ≤ r ∧ ∃ R', IsAdmissibleRadius α σ η R' ∧ r ≤ R' :=
    ⟨hr.1, R, ⟨hR, ρ, hρ, hsol, hρ_bd, hcomp⟩, hr.2⟩
  rw [maximalDensity_def, dite_eq_left_of_eq_true (eq_true hcond)]
  set R' : ℝ := hcond.2.choose
  have hR'_adm : IsAdmissibleRadius α σ η R' := hcond.2.choose_spec.1
  have hr_le' : r ≤ R' := hcond.2.choose_spec.2
  have hR'_unfold := (isAdmissibleRadius_iff α σ η R').1 hR'_adm
  set ρ' : ℝ → ℝ := hR'_unfold.2.choose
  have hρ'_spec := hR'_unfold.2.choose_spec
  set Rmin : ℝ := min R R'
  have hRmin_pos : 0 < Rmin := lt_min hR hR'_unfold.1
  have hsub1 : Set.Icc 0 Rmin ⊆ Set.Icc 0 R := Icc_subset_Icc le_rfl (min_le_left R R')
  have hsub2 : Set.Icc 0 Rmin ⊆ Set.Icc 0 R' := Icc_subset_Icc le_rfl (min_le_right R R')
  have heq := eqOn_of_isFixedPointSol hα hσ hη hη_le hRmin_pos
    (hρ'_spec.1.mono hsub2) (hρ.mono hsub1)
    (fun s hs ↦ hρ'_spec.2.2.1 s (hsub2 hs)) (fun s hs ↦ hρ_bd s (hsub1 hs))
    (fun s hs ↦ hρ'_spec.2.2.2 s (hsub2 hs)) (fun s hs ↦ hcomp s (hsub1 hs))
    (isFixedPointSol_mono_radius (min_le_right R R') hρ'_spec.2.1)
    (isFixedPointSol_mono_radius (min_le_left R R') hsol)
  exact heq ⟨hr.1, le_min hr.2 hr_le'⟩

/-- Continuity of `maximalDensity` on every admissible interval `[0, R]`. -/
theorem maximalDensity_continuousOn {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R) :
    ContinuousOn (maximalDensity α σ η) (Set.Icc 0 R) := by
  obtain ⟨hR_pos, ρ, hρ_cont, hsol, hρ_bd, hcomp⟩ := (isAdmissibleRadius_iff α σ η R).1 hR
  exact hρ_cont.congr
    (maximalDensity_eq_of_isFixedPointSol hα hσ hη hη_le hR_pos hρ_cont hsol hρ_bd hcomp)

/-- `maximalDensity` solves the Volterra fixed-point equation on every admissible `[0, R]`. -/
theorem maximalDensity_isFixedPointSol {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R) :
    IsFixedPointSol α σ η R (maximalDensity α σ η) := by
  obtain ⟨hR_pos, ρ, hρ_cont, hsol, hρ_bd, hcomp⟩ := (isAdmissibleRadius_iff α σ η R).1 hR
  exact (isFixedPointSol_congr
    (maximalDensity_eq_of_isFixedPointSol hα hσ hη hη_le hR_pos hρ_cont hsol hρ_bd hcomp)).2 hsol

/-- Positivity and upper bound `0 < \rho_\ast(r) \le \eta` on every admissible `[0, R]`. -/
theorem maximalDensity_bounds {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R)
    {r : ℝ} (hr : r ∈ Set.Icc 0 R) :
    0 < maximalDensity α σ η r ∧ maximalDensity α σ η r ≤ η := by
  obtain ⟨hR_pos, ρ, hρ_cont, hsol, hρ_bd, hcomp⟩ := (isAdmissibleRadius_iff α σ η R).1 hR
  rw [maximalDensity_eq_of_isFixedPointSol hα hσ hη hη_le hR_pos hρ_cont hsol hρ_bd hcomp hr]
  exact hρ_bd r hr

/-- Sub-horizon compactness `2 m_\ast(r)/r < 1` on every admissible `[0, R]`. -/
theorem maximalDensity_compactnessRatio_lt {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R)
    {r : ℝ} (hr : r ∈ Set.Icc 0 R) :
    compactnessRatio (massFunction (maximalDensity α σ η)) r < 1 := by
  obtain ⟨hR_pos, ρ, hρ_cont, hsol, hρ_bd, hcomp⟩ := (isAdmissibleRadius_iff α σ η R).1 hR
  have heq := maximalDensity_eq_of_isFixedPointSol hα hσ hη hη_le hR_pos hρ_cont hsol hρ_bd hcomp
  rw [compactnessRatio_def,
    massFunction_congr hr.1 (heq.mono (Icc_subset_Icc le_rfl hr.2)), ← compactnessRatio_def]
  exact hcomp r hr

/-- Central value `\rho_\ast(0) = \eta`. -/
theorem maximalDensity_zero {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) :
    maximalDensity α σ η 0 = η := by
  obtain ⟨R, hR⟩ := exists_isAdmissibleRadius hα hσ hη hη_le
  exact isFixedPointSol_apply_zero ((isAdmissibleRadius_iff α σ η R).1 hR).1.le
    (maximalDensity_isFixedPointSol hα hσ hη hη_le hR)

/-- Strict decrease of `maximalDensity` on every admissible `[0, R]`. -/
theorem maximalDensity_strictAntiOn {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R) :
    StrictAntiOn (maximalDensity α σ η) (Set.Icc 0 R) :=
  strictAntiOn_of_isFixedPointSol hα hσ ((isAdmissibleRadius_iff α σ η R).1 hR).1
    (maximalDensity_continuousOn hα hσ hη hη_le hR)
    (fun _ hr ↦ (maximalDensity_bounds hα hσ hη hη_le hR hr).1)
    (fun _ hr ↦ maximalDensity_compactnessRatio_lt hα hσ hη hη_le hR hr)
    (maximalDensity_isFixedPointSol hα hσ hη hη_le hR)

/-- Transformed `\zeta`-ODE on `(0, R)` for `maximalDensity`. -/
theorem hasDerivAt_polytropicZeta_maximalDensity {α σ η R r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R)
    (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (fun s ↦ polytropicZeta α σ (maximalDensity α σ η s))
      ((massFunction (maximalDensity α σ η) r / r ^ 2) *
          (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
          polytropicZeta α σ (maximalDensity α σ η r) -
        (casimirKappa σ)⁻¹ * (r *
          (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r)))) r :=
  hasDerivAt_polytropicZeta_of_isFixedPointSol hα hσ ((isAdmissibleRadius_iff α σ η R).1 hR).1
    (maximalDensity_continuousOn hα hσ hη hη_le hR)
    (fun _ hs ↦ (maximalDensity_bounds hα hσ hη hη_le hR hs).1)
    (fun _ hs ↦ maximalDensity_compactnessRatio_lt hα hσ hη hη_le hR hs)
    (maximalDensity_isFixedPointSol hα hσ hη hη_le hR) hr

/-- Vanishing Euler--Lagrange residual `l(r) = 0` on `(0, R)` for `maximalDensity`. -/
theorem eulerLagrangeResidual_maximalDensity_eq_zero {α σ η R r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hR : IsAdmissibleRadius α σ η R)
    (hr : r ∈ Set.Ioo 0 R) :
    eulerLagrangeResidual α σ (maximalDensity α σ η) r = 0 :=
  eulerLagrangeResidual_eq_zero_of_isFixedPointSol hα hσ ((isAdmissibleRadius_iff α σ η R).1 hR).1
    (maximalDensity_continuousOn hα hσ hη hη_le hR)
    (fun _ hs ↦ (maximalDensity_bounds hα hσ hη hη_le hR hs).1)
    (fun _ hs ↦ maximalDensity_compactnessRatio_lt hα hσ hη hη_le hR hs)
    (maximalDensity_isFixedPointSol hα hσ hη hη_le hR) hr

end MaximalConstruction

end Papers.arxiv_2202_01835
