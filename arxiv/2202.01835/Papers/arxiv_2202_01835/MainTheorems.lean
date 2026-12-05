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

public import Papers.arxiv_2202_01835.CasimirFunctional
public import Papers.arxiv_2202_01835.EulerLagrangeExistence
public import Papers.arxiv_2202_01835.StaticSolution

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Theorems: Static Polytropic Einstein--Vlasov Solutions and Casimir Duality

This module assembles the unconditional headline results of Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835):

- Unconditional existence of a compactly supported, horizon-free `C^2([0, R_\ast])` radial
  Euler--Lagrange solution (Theorem , proved in `EulerLagrangeExistence`),
- Unconditional existence of compactly supported static spherically symmetric solutions to the
  Einstein--Vlasov system of polytropic particle-energy form
  `f_\ast(r, w, \beta) = \phi(\alpha - c_\ast e^{\mu_\ast(r)} \sqrt{1 + w^2 + \beta / r^2})`
  satisfying all four Einstein field equations, the Tolman--Oppenheimer--Volkoff pressure balance,
  the stationary Vlasov equation and characteristic invariance, pressure isotropy, dominant-energy
  bounds (`p \ge 0`, `p + 2 p_T \le \rho`), asymptotic flatness, exact spatial support `[0, R_\ast]`
  with positive ADM mass `M = m_\ast(R_\ast) > 0`, and the Euler--Lagrange equation
  (Theorem ),
- Unconditional equality `\mathcal{L}(m_\ast) = \kappa \mathcal{D}(f_\ast)` for the constructed
  static solution in both spherical fiber coordinates and 6D phase space `\mathbb{R}^3 \times
  \mathbb{R}^3` (Lemma (a)), together with the dynamical lower bound
  (Lemma (b)) and stability decomposition,
- Concrete non-degenerate intended-domain instantiations verifying joint satisfiability of all
  hypotheses.

All results are proved under standard Lean axioms.

## Main declarations

- **Maximal static solution properties**: `maximalMass_pos`, `totalMass_maximalDensity`,
  `maximalSolution_staticF_pos_at_zero_momentum`, `maximalSolution_spatialSupport`,
  `maximalSolution_fastform`, `maximalSolution_moments3D`, `maximalSolution_dominantEnergy`.
- **Headline existence theorems**: `exists_static_einsteinVlasov_solution_of_le`,
  `exists_static_einsteinVlasov_solution`.
- **Unconditional Casimir--Lagrangian identity and stability**: `maximalSolution_casimir_eq`,
  `maximalSolution_casimir3D_eq`, `maximalSolution_casimir_stability_decomp`.
- **Non-degenerate intended-domain witnesses**: `exists_concrete_polytropic_static_solution`,
  `exists_concrete_smooth_polytropic_static_solution`.

## Source correspondence

- Section 3 (, lines 556--561): `exists_eulerLagrange_solution` (in
  `EulerLagrangeExistence`).
- Section 3 & Section 5 (, , , lines 566--575,
  1313--1375, 1583--1695): `maximalSolution_fastform`, `maximalSolution_moments3D`,
  `exists_static_einsteinVlasov_solution_of_le`, `exists_static_einsteinVlasov_solution`.
- Section 4 ((c), lines 1216--1218): `maximalSolution_dominantEnergy`.
- Section 6 (, , lines 1707--1784): `maximalSolution_casimir_eq`,
  `maximalSolution_casimir3D_eq`, `maximalSolution_casimir_stability_decomp`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Maximal Profile Bridges -/

section MaximalProfileBridges

private lemma maximalDensity_bounds_Ico' {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hr : r ∈ Set.Ico 0 (maximalRadius α σ η)) :
    0 < maximalDensity α σ η r ∧ maximalDensity α σ η r ≤ η := by
  set R : ℝ := (r + maximalRadius α σ η) / 2
  have hR_mem : R ∈ Set.Ioo 0 (maximalRadius α σ η) := by
    dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
  exact maximalDensity_bounds hα hσ hη hη_le
    (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem) ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩

private lemma maximalDensity_bounds_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ∀ r ∈ Set.Icc 0 (maximalRadius α σ η),
      0 ≤ maximalDensity α σ η r ∧ maximalDensity α σ η r ≤ etaThreshold α σ := by
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · rw [maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl]
    exact ⟨le_rfl, (etaThreshold_pos hα hσ).le⟩
  · have hb := maximalDensity_bounds_Ico' hα hσ hη hη_le ⟨hr.1, hlt⟩
    exact ⟨hb.1.le, hb.2.trans hη_le⟩

private lemma maximalDensity_zeta_ode {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ∀ r ∈ Set.Ioo 0 (maximalRadius α σ η),
      HasDerivAt (fun s ↦ polytropicZeta α σ (maximalDensity α σ η s))
        ((massFunction (maximalDensity α σ η) r / r ^ 2) *
            (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
            polytropicZeta α σ (maximalDensity α σ η r) -
          (casimirKappa σ)⁻¹ * (r *
            (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
            polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r)))) r := by
  intro r hr
  set R : ℝ := (r + maximalRadius α σ η) / 2
  have hR_mem : R ∈ Set.Ioo 0 (maximalRadius α σ η) := by
    dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
  exact hasDerivAt_polytropicZeta_maximalDensity hα hσ hη hη_le
    (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem) ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩

private lemma maximalDensity_comp_lt_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ∀ r ∈ Set.Icc 0 (maximalRadius α σ η),
      compactnessRatio (massFunction (maximalDensity α σ η)) r < 1 :=
  fun _ hr ↦ (maximalDensity_compactnessRatio_lt_one_Icc hα hσ hσ_lt hη hη_le hr).2

private lemma maximalSolution_staticEpsTilde_eq {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Icc 0 (maximalRadius α σ η)) :
    staticEpsTilde α σ (maximalDensity α σ η) r =
      staticConstC α (maximalRadius α σ η) (maximalDensity α σ η) *
        Real.exp (staticMu σ α (maximalDensity α σ η) r) :=
  staticEpsTilde_eq_const_mul_exp_staticMu hα hσ (maximalRadius_pos hα hσ hσ_lt hη hη_le)
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le)
    (maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le)
    (fun _ hs ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hs)
    (maximalDensity_comp_lt_Icc hα hσ hσ_lt hη hη_le)
    (maximalDensity_zeta_ode hα hσ hη hη_le) hr

private lemma maximalSolution_staticF_eq_zero {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : maximalRadius α σ η ≤ r) (w : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    staticF σ α (maximalRadius α σ η) (maximalDensity α σ η) r w β = 0 :=
  staticF_eq_zero_of_ge hα hσ (maximalRadius_pos hα hσ hσ_lt hη hη_le)
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le)
    (maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le)
    (fun _ hs ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hs)
    (maximalDensity_comp_lt_Icc hα hσ hσ_lt hη hη_le _
      ⟨(maximalRadius_pos hα hσ hσ_lt hη hη_le).le, le_rfl⟩)
    hr w hβ

private lemma maximalSolution_coeFn_eq_staticF {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hr : 0 < r) :
    (staticDensityFiber σ α (maximalDensity α σ η) r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      fun p ↦ staticF σ α (maximalRadius α σ η) (maximalDensity α σ η) r p.1 p.2 :=
  coeFn_staticDensityFiber_eq_staticF hα hσ (maximalRadius_pos hα hσ hσ_lt hη hη_le)
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le)
    (maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le)
    (fun _ hs ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hs)
    (maximalDensity_comp_lt_Icc hα hσ hσ_lt hη hη_le)
    (maximalDensity_zeta_ode hα hσ hη hη_le) hr

/-- Strictly positive total ADM mass `M = m_\ast(R_\ast) > 0` for the maximal Euler--Lagrange
solution. -/
theorem maximalMass_pos {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    0 < massFunction (maximalDensity α σ η) (maximalRadius α σ η) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρstar : ℝ → ℝ := maximalDensity α σ η
  have hR : 0 < Rstar := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hρ_cont : ContinuousOn ρstar (Set.Icc 0 Rstar) :=
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le).mono Icc_subset_Ici_self
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ 2 * ρstar s) (Set.Icc 0 Rstar) :=
    (continuousOn_id.pow 2).mul hρ_cont
  have hnn : ∀ s ∈ Set.Ioc 0 Rstar, 0 ≤ s ^ 2 * ρstar s := fun s hs ↦
    mul_nonneg (sq_nonneg s)
      (maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le s ⟨hs.1.le, hs.2⟩).1
  have hmid_mem : Rstar / 2 ∈ Set.Icc 0 Rstar := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (Rstar / 2) ^ 2 * ρstar (Rstar / 2) :=
    mul_pos (sq_pos_of_pos (half_pos hR))
      (maximalDensity_bounds_Ico' hα hσ hη hη_le ⟨by linarith, by linarith⟩).1
  rw [massFunction_def]
  exact mul_pos (by positivity)
    (intervalIntegral.integral_pos hR hcont hnn ⟨Rstar / 2, hmid_mem, hmid_pos⟩)

/-- Agreement of the total radial mass integral `4 \pi \int_0^\infty r^2 \rho_\ast(r) \, dr` with
the ADM mass `m_\ast(R_\ast)`. -/
theorem totalMass_maximalDensity {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * maximalDensity α σ η r =
      massFunction (maximalDensity α σ η) (maximalRadius α σ η) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρstar : ℝ → ℝ := maximalDensity α σ η
  have hR : 0 < Rstar := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ 2 * ρstar s) (Set.Icc 0 Rstar) :=
    (continuousOn_id.pow 2).mul
      ((maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le).mono Icc_subset_Ici_self)
  have hint_Ioc : IntegrableOn (fun s : ℝ ↦ s ^ 2 * ρstar s) (Set.Ioc 0 Rstar) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hzero_Ioi : Set.EqOn (fun s : ℝ ↦ s ^ 2 * ρstar s) 0 (Set.Ioi Rstar) := fun s hs ↦ by
    dsimp only [Pi.zero_apply, ρstar]
    rw [maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le (le_of_lt hs), mul_zero]
  have hint_Ioi : IntegrableOn (fun s : ℝ ↦ s ^ 2 * ρstar s) (Set.Ioi Rstar) :=
    (integrableOn_zero (s := Set.Ioi Rstar)).congr_fun hzero_Ioi.symm measurableSet_Ioi
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 Rstar ∪ Set.Ioi Rstar :=
    (Set.Ioc_union_Ioi_eq_Ioi hR.le).symm
  rw [massFunction_def, intervalIntegral.integral_of_le hR.le, hsplit,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hzero_Ioi]
  simp

/-- Strict positivity of the polytropic particle-energy ansatz `f_\ast(r, 0, 0) > 0` for every
radius `r \in [0, R_\ast)`. -/
theorem maximalSolution_staticF_pos_at_zero_momentum {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Ico 0 (maximalRadius α σ η)) :
    0 < staticF σ α (maximalRadius α σ η) (maximalDensity α σ η) r 0 0 := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hε_eq := maximalSolution_staticEpsTilde_eq hα hσ hσ_lt hη hη_le ⟨hr.1, hr.2.le⟩
  have hρ_pos : 0 < maximalDensity α σ η r := (maximalDensity_bounds_Ico' hα hσ hη hη_le hr).1
  have hu_neg : -(4 * Real.pi * casimirKappa σ * maximalDensity α σ η r) < 0 := by
    have hk : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
    have hpos : 0 < 4 * Real.pi * casimirKappa σ * maximalDensity α σ η r := by positivity
    linarith
  have hε_lt : staticEpsTilde α σ (maximalDensity α σ η) r < α := by
    rw [staticEpsTilde_def, polytropicGDerivInv_def]
    exact (cutoffDerivInv_mem_Ioo hG hu_neg).2
  have hpw : particleWeight r (0, 0) = 1 := by
    rw [particleWeight_def]; norm_num
  rw [staticF_def, staticParticleEnergy_def, hpw, mul_one, ← hε_eq]
  exact (polytropicPhi_pos_iff hσ).2 (sub_pos.2 hε_lt)

/-- Exact spatial support `[0, R_\ast]` of the static polytropic distribution `f_\ast`: the
closure of the radii `r \ge 0` where `f_\ast(r, w, \beta) \ne 0` for some `(w, \beta)` with
`\beta \ge 0` equals `[0, R_\ast]`. -/
theorem maximalSolution_spatialSupport {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    closure {r : ℝ | 0 ≤ r ∧
      ∃ w : ℝ, ∃ β ≥ 0,
        staticF σ α (maximalRadius α σ η) (maximalDensity α σ η) r w β ≠ 0} =
      Set.Icc 0 (maximalRadius α σ η) := by
  have hR : 0 < maximalRadius α σ η := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hsub : {r : ℝ | 0 ≤ r ∧
      ∃ w : ℝ, ∃ β ≥ 0,
        staticF σ α (maximalRadius α σ η) (maximalDensity α σ η) r w β ≠ 0} =
      Set.Ico 0 (maximalRadius α σ η) := by
    ext r
    constructor
    · rintro ⟨hr0, w, β, hβ, hne⟩
      refine ⟨hr0, ?_⟩
      by_contra! hge
      exact hne (maximalSolution_staticF_eq_zero hα hσ hσ_lt hη hη_le hge w hβ)
    · intro hr
      exact ⟨hr.1, 0, 0, le_rfl,
        (maximalSolution_staticF_pos_at_zero_momentum hα hσ hσ_lt hη hη_le hr).ne'⟩
  rw [hsub, closure_Ico (ne_of_lt hR)]

/-- For the maximal static solution, the variational phase-fiber minimizer
`f_\ast(r, \cdot, \cdot) = \chi(\cdot, \cdot; r, \rho_\ast(r))` agrees a.e. with
`\phi(\alpha - \tilde{\varepsilon}(r) \sqrt{1 + w^2 + \beta / r^2})` for every `r > 0`, where
`\tilde{\varepsilon}(r) = (G')^{-1}(-4 \pi \kappa \rho_\ast(r))`. -/
theorem maximalSolution_fastform {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hr : 0 < r) :
    (staticDensityFiber σ α (maximalDensity α σ η) r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      fun p ↦ polytropicPhi σ
        (α - staticEpsTilde α σ (maximalDensity α σ η) r * particleWeight r p) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρstar : ℝ → ℝ := maximalDensity α σ η
  have hρ_mem : ρstar r ∈ Set.Icc 0 (etaThreshold α σ) := by
    rcases le_or_gt r Rstar with hle | hgt
    · exact maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le r ⟨hr.le, hle⟩
    · dsimp only [ρstar]
      rw [maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hgt.le]
      exact ⟨le_rfl, (etaThreshold_pos hα hσ).le⟩
  rw [staticDensityFiber_def]
  refine (coeFn_variationalChi_eq_chiStar hα hσ hr hρ_mem).trans (ae_of_all _ fun p ↦ ?_)
  rw [chiStar_def, staticEpsTilde_def]

/-- Pointwise agreement of the `chiStar` multiplier ansatz with the particle-energy ansatz
`staticF` on all of `\mathbb{R}_{\ge 0} \times \mathbb{R} \times \mathbb{R}_{\ge 0}`. -/
private lemma chiStar_staticEpsTilde_eq_staticF {α σ η r w β : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hr : 0 ≤ r) (hβ : 0 ≤ β) :
    chiStar σ α r (staticEpsTilde α σ (maximalDensity α σ η) r) (w, β) =
      staticF σ α (maximalRadius α σ η) (maximalDensity α σ η) r w β := by
  rcases le_or_gt r (maximalRadius α σ η) with hle | hgt
  · have hε := maximalSolution_staticEpsTilde_eq hα hσ hσ_lt hη hη_le ⟨hr, hle⟩
    rw [chiStar_def, hε, staticF_def, staticParticleEnergy_def, mul_assoc]
  · rw [maximalSolution_staticF_eq_zero hα hσ hσ_lt hη hη_le hgt.le w hβ, chiStar_def,
      staticEpsTilde_def, maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hgt.le, mul_zero,
      neg_zero, polytropicGDerivInv_def, cutoffDerivInv_of_nonneg (G := polytropicG α σ) le_rfl]
    have hpw : 1 ≤ particleWeight r (w, β) := one_le_particleWeight (r := r) (p := (w, β)) hβ
    exact polytropicPhi_of_le_zero (by linarith [le_mul_of_one_le_right hα.le hpw]) hσ

/-- Macroscopic 3D phase-space moments of the polytropic particle-energy distribution
`f_{3\mathrm{D}}(x, v) = f_\ast(\|x\|, w(x, v), \ell^2(x, v))` at every `x \ne 0`: energy density
`\rho_\ast(\|x\|)`, isotropic radial and tangential pressures `p_\ast(\|x\|)`, and vanishing
current `j_\ast = 0`. -/
theorem maximalSolution_moments3D {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    let Rstar := maximalRadius α σ η
    let ρstar := maximalDensity α σ η
    let f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ staticF σ α Rstar ρstar ‖p.1‖ (radialMomentum p.1 p.2) (angMomentumSq p.1 p.2)
    energyDensity3D f3D x = ρstar ‖x‖ ∧
      radialPressure3D f3D x = staticPressure σ α ρstar ‖x‖ ∧
      tangentialPressure3D f3D x = staticPressure σ α ρstar ‖x‖ ∧
      currentDensity3D f3D x = 0 := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρstar : ℝ → ℝ := maximalDensity α σ η
  set f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ staticF σ α Rstar ρstar ‖p.1‖ (radialMomentum p.1 p.2) (angMomentumSq p.1 p.2)
  have hρ_bd := maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le
  have hρ_zero : ∀ s ≥ Rstar, ρstar s = 0 := fun _ hs ↦
    maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hs
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  let χ : ℝ × ℝ → ℝ := fun p ↦ staticF σ α Rstar ρstar ‖x‖ p.1 p.2
  have hχ_meas : AEStronglyMeasurable χ phaseFiberMeasure := by
    have hcont : Continuous χ := by
      have heq : χ = fun p ↦ polytropicPhi σ
          (α - staticConstC α Rstar ρstar *
            (Real.exp (staticMu σ α ρstar ‖x‖) * particleWeight ‖x‖ p)) :=
        funext fun p ↦ by dsimp only [χ]; rw [staticF_def, staticParticleEnergy_def]
      rw [heq]
      exact (continuous_polytropicPhi hσ).comp
        (continuous_const.sub (continuous_const.mul
          (continuous_const.mul (continuous_particleWeight ‖x‖))))
    exact hcont.aestronglyMeasurable
  have hae : (staticDensityFiber σ α ρstar ‖x‖ : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure] χ :=
    maximalSolution_coeFn_eq_staticF hα hσ hσ_lt hη hη_le hnx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [energyDensity3D_eq_energyDensity hx hχ_meas (fun _ ↦ rfl), energyDensity_def]
    have hint : ∫ p, particleWeight ‖x‖ p * χ p ∂phaseFiberMeasure =
        ∫ p, particleWeight ‖x‖ p * (staticDensityFiber σ α ρstar ‖x‖ : ℝ × ℝ → ℝ) p
          ∂phaseFiberMeasure :=
      integral_congr_ae (hae.symm.mono fun p hp ↦ by dsimp only; rw [hp])
    rw [hint, ← energyDensity_def]
    exact energyDensity_staticDensityFiber hσ hρ_bd hρ_zero hnx
  · rw [radialPressure3D_eq_radialPressure hx hχ_meas (fun _ ↦ rfl), radialPressure_def]
    have hint : ∫ p, (p.1 ^ 2 / particleWeight ‖x‖ p) * χ p ∂phaseFiberMeasure =
        ∫ p, (p.1 ^ 2 / particleWeight ‖x‖ p) *
          (staticDensityFiber σ α ρstar ‖x‖ : ℝ × ℝ → ℝ) p ∂phaseFiberMeasure :=
      integral_congr_ae (hae.symm.mono fun p hp ↦ by dsimp only; rw [hp])
    rw [hint, ← radialPressure_def, ← staticPressure_eq_radialPressure σ α ρstar hnx]
  · rw [tangentialPressure3D_eq_tangentialPressure hx hχ_meas (fun _ ↦ rfl),
      tangentialPressure_def]
    have hint : ∫ p, (p.2 / particleWeight ‖x‖ p) * χ p ∂phaseFiberMeasure =
        ∫ p, (p.2 / particleWeight ‖x‖ p) *
          (staticDensityFiber σ α ρstar ‖x‖ : ℝ × ℝ → ℝ) p ∂phaseFiberMeasure :=
      integral_congr_ae (hae.symm.mono fun p hp ↦ by dsimp only; rw [hp])
    rw [hint, ← tangentialPressure_def]
    exact tangentialPressure_staticDensityFiber_eq hα hσ hρ_bd hρ_zero hnx
  · rw [currentDensity3D_eq_currentDensity hx hχ_meas (fun _ ↦ rfl), currentDensity_def]
    have hint : ∫ p, p.1 * χ p ∂phaseFiberMeasure =
        ∫ p, p.1 * (staticDensityFiber σ α ρstar ‖x‖ : ℝ × ℝ → ℝ) p ∂phaseFiberMeasure :=
      integral_congr_ae (hae.symm.mono fun p hp ↦ by dsimp only; rw [hp])
    rw [hint, ← currentDensity_def]
    exact currentDensity_staticDensityFiber_eq_zero hα hσ hρ_bd hρ_zero hnx

/-- Pressure nonnegativity `p_\ast(r) \ge 0` and dominant-energy trace condition
`p_\ast(r) + 2 p_{T,\ast}(r) \le \rho_\ast(r)` for the constructed static solution at every
`r > 0`, verifying the matter hypotheses for Buchdahl--Andréasson compactness bounds. -/
theorem maximalSolution_dominantEnergy {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hr : 0 < r) :
    0 ≤ staticPressure σ α (maximalDensity α σ η) r ∧
      radialPressure r (staticDensityFiber σ α (maximalDensity α σ η) r) +
        2 * tangentialPressure r (staticDensityFiber σ α (maximalDensity α σ η) r) ≤
        maximalDensity α σ η r := by
  set ρstar : ℝ → ℝ := maximalDensity α σ η
  have hρ_bd := maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le
  have hρ_zero : ∀ s ≥ maximalRadius α σ η, ρstar s = 0 := fun _ hs ↦
    maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hs
  have hmem : staticDensityFiber σ α ρstar r ∈ xiSet σ r := by
    rw [staticDensityFiber_def]
    exact variationalChi_mem σ α r (ρstar r)
  have hnn : 0 ≤ᵐ[phaseFiberMeasure] (staticDensityFiber σ α ρstar r : ℝ × ℝ → ℝ) :=
    (mem_xiSet_iff.1 hmem).1
  have hint : Integrable (fun p ↦ particleWeight r p *
      (staticDensityFiber σ α ρstar r : ℝ × ℝ → ℝ) p) phaseFiberMeasure :=
    integrable_particleWeight_mul_of_mem_xiSet hσ hr hmem
  refine ⟨?_, ?_⟩
  · rw [staticPressure_eq_radialPressure σ α ρstar hr]
    exact radialPressure_nonneg r hnn
  · have hle := radialPressure_add_two_tangentialPressure_le_energyDensity hr hnn hint
    rwa [energyDensity_staticDensityFiber hσ hρ_bd hρ_zero hr] at hle

end MaximalProfileBridges

/-! ### Part 2: Unconditional Existence of Static Polytropic Einstein--Vlasov Solutions -/

section MainTheorem1

/-- Quantitative existence of a compactly supported static spherically symmetric solution
`(f_\ast, \lambda_\ast, \mu_\ast)` to the Einstein--Vlasov system of polytropic particle-energy
form `f_\ast(r, w, \beta) = \phi(\alpha - c_\ast e^{\mu_\ast(r)} \sqrt{1 + w^2 + \beta / r^2})`
for every `\alpha > 0`, `\sigma \in (0, 3/2)`, and `0 < \eta \le \mathrm{etaThreshold}(\alpha,
\sigma)`, with exact spatial support `[0, R_\ast]`, positive ADM mass `M = m_\ast(R_\ast) > 0`,
explicit normalization `c_\ast = \alpha / \sqrt{1 - 2 M / R_\ast} > 0`, horizon-free compactness
`0 \le 2 m_\ast(r) / r < 1`, asymptotic flatness `\lambda_\ast(0) = \lambda_\ast(\infty) =
\mu_\ast(\infty) = 0`, all four static Einstein field equations and the TOV pressure balance,
stationary Vlasov PDE and characteristic invariance, and whose energy density `\rho_\ast` solves
the radial Euler--Lagrange equation. -/
theorem exists_static_einsteinVlasov_solution_of_le {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ∃ (Rstar cstar : ℝ) (ρstar pstar lamstar mustar : ℝ → ℝ)
      (fFib : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure) (fstar : ℝ → ℝ → ℝ → ℝ),
      0 < Rstar ∧
      0 < massFunction ρstar Rstar ∧
      0 < cstar ∧
      cstar = α / Real.sqrt (1 - 2 * massFunction ρstar Rstar / Rstar) ∧
      -- Polytropic particle-energy ansatz and exact spatial support `[0, R_\ast]`
      (∀ r w β, fstar r w β =
        polytropicPhi σ (α - cstar * Real.exp (mustar r) * particleWeight r (w, β))) ∧
      (∀ r > 0, (fFib r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure] fun p ↦ fstar r p.1 p.2) ∧
      (∀ r ∈ Set.Ico 0 Rstar, 0 < fstar r 0 0) ∧
      (∀ r ≥ Rstar, ∀ w : ℝ, ∀ β ≥ 0, fstar r w β = 0) ∧
      closure {r : ℝ | 0 ≤ r ∧ ∃ w : ℝ, ∃ β ≥ 0, fstar r w β ≠ 0} = Set.Icc 0 Rstar ∧
      -- Macroscopic moments, isotropy, vanishing current, and dominant energy
      (∀ r > 0, energyDensity r (fFib r) = ρstar r) ∧
      (∀ r > 0, radialPressure r (fFib r) = pstar r) ∧
      (∀ r > 0, tangentialPressure r (fFib r) = pstar r) ∧
      (∀ r > 0, currentDensity r (fFib r) = 0) ∧
      (∀ r > 0, 0 ≤ pstar r ∧ pstar r + 2 * tangentialPressure r (fFib r) ≤ ρstar r) ∧
      -- Regular center, horizon-free metric, Schwarzschild exterior, and asymptotic flatness
      lamstar 0 = 0 ∧
      Tendsto lamstar atTop (𝓝 0) ∧
      Tendsto mustar atTop (𝓝 0) ∧
      (∀ r ≥ 0, 0 ≤ compactnessRatio (massFunction ρstar) r ∧
        compactnessRatio (massFunction ρstar) r < 1) ∧
      (∀ r ≥ Rstar, Real.exp (mustar r) =
        Real.sqrt (1 - 2 * massFunction ρstar Rstar / r)) ∧
      -- All four static Einstein field equations and TOV pressure balance
      (∀ r > 0, Real.exp (-2 * lamstar r) * (2 * r * deriv lamstar r - 1) + 1 =
        8 * Real.pi * r ^ 2 * ρstar r) ∧
      (∀ r > 0, Real.exp (-2 * lamstar r) * (2 * r * deriv mustar r + 1) - 1 =
        8 * Real.pi * r ^ 2 * pstar r) ∧
      (∀ r ∈ Set.Ioo 0 Rstar ∪ Set.Ioi Rstar,
        Real.exp (-2 * lamstar r) *
          (deriv (deriv mustar) r +
            (deriv mustar r - deriv lamstar r) * (deriv mustar r + 1 / r)) =
          8 * Real.pi * tangentialPressure r (fFib r)) ∧
      (∀ r ∈ Set.Ioo 0 Rstar ∪ Set.Ioi Rstar,
        HasDerivAt pstar (-(ρstar r + pstar r) * deriv mustar r) r) ∧
      -- Stationary Vlasov equation away from cutoff (and everywhere for `\sigma > 1`)
      (∀ r > 0, ∀ w : ℝ, ∀ β ≥ 0,
        α - cstar * (Real.exp (mustar r) * particleWeight r (w, β)) ≠ 0 →
        Real.exp (mustar r - lamstar r) * (w / particleWeight r (w, β)) *
            deriv (fun r' ↦ fstar r' w β) r -
          Real.exp (mustar r - lamstar r) *
            (deriv mustar r * particleWeight r (w, β) -
              β / (r ^ 3 * particleWeight r (w, β))) *
            deriv (fun w' ↦ fstar r w' β) w = 0) ∧
      -- Characteristic invariance of `f_\ast` for all `\sigma \in (0, 3/2)`
      (∀ (rc wc : ℝ → ℝ) (β : ℝ) (I : Set ℝ), Convex ℝ I → 0 ≤ β →
        (∀ t ∈ I, 0 < rc t) →
        (∀ t ∈ I,
          HasDerivAt rc (Real.exp (mustar (rc t) - lamstar (rc t)) *
            (wc t / particleWeight (rc t) (wc t, β))) t) →
        (∀ t ∈ I,
          HasDerivAt wc (-(Real.exp (mustar (rc t) - lamstar (rc t)) *
            (deriv mustar (rc t) * particleWeight (rc t) (wc t, β) -
              β / (rc t ^ 3 * particleWeight (rc t) (wc t, β))))) t) →
        ∀ t₁ ∈ I, ∀ t₂ ∈ I, fstar (rc t₁) (wc t₁) β = fstar (rc t₂) (wc t₂) β) ∧
      -- Euler--Lagrange equation and regularity of `\rho_\ast`, `m_\ast`
      ContDiffOn ℝ 2 (massFunction ρstar) (Set.Icc 0 Rstar) ∧
      ContDiffOn ℝ 1 ρstar (Set.Icc 0 Rstar) ∧
      (∀ r ∈ Set.Ioo 0 Rstar, eulerLagrangeResidual α σ ρstar r = 0) ∧
      (∀ r ∈ Set.Ioo 0 Rstar,
        -casimirKappa σ * deriv (eulerLagrangeMomentum α σ (massFunction ρstar)) r =
          r ^ (5 / 2 : ℝ) / (r - 2 * massFunction ρstar r) ^ (3 / 2 : ℝ) *
            polytropicCalG α σ (casimirKappa σ * (deriv (massFunction ρstar) r / r ^ 2))) ∧
      ρstar 0 = η ∧
      ρstar Rstar = 0 ∧
      StrictAntiOn ρstar (Set.Icc 0 Rstar) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρstar : ℝ → ℝ := maximalDensity α σ η
  set pstar : ℝ → ℝ := staticPressure σ α ρstar
  set lamstar : ℝ → ℝ := staticLambda ρstar
  set mustar : ℝ → ℝ := staticMu σ α ρstar
  set cstar : ℝ := staticConstC α Rstar ρstar
  set fFib : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure := staticDensityFiber σ α ρstar
  set fstar : ℝ → ℝ → ℝ → ℝ := staticF σ α Rstar ρstar
  have hR : 0 < Rstar := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hρ_cont := maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le
  have hρ_bd := maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le
  have hρ_zero : ∀ s ≥ Rstar, ρstar s = 0 := fun _ hs ↦
    maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hs
  have hcomp := maximalDensity_comp_lt_Icc hα hσ hσ_lt hη hη_le
  have hζ_ode := maximalDensity_zeta_ode hα hσ hη hη_le
  have hcomp_R : compactnessRatio (massFunction ρstar) Rstar < 1 := hcomp Rstar ⟨hR.le, le_rfl⟩
  refine ⟨Rstar, cstar, ρstar, pstar, lamstar, mustar, fFib, fstar,
    hR,
    maximalMass_pos hα hσ hσ_lt hη hη_le,
    staticConstC_pos hα hcomp_R,
    staticConstC_def α Rstar ρstar,
    fun r w β ↦ by dsimp only [fstar]; rw [staticF_def, staticParticleEnergy_def, mul_assoc],
    fun r hr ↦ maximalSolution_coeFn_eq_staticF hα hσ hσ_lt hη hη_le hr,
    fun r hr ↦ maximalSolution_staticF_pos_at_zero_momentum hα hσ hσ_lt hη hη_le hr,
    fun r hr w β hβ ↦ maximalSolution_staticF_eq_zero hα hσ hσ_lt hη hη_le hr w hβ,
    maximalSolution_spatialSupport hα hσ hσ_lt hη hη_le,
    fun r hr ↦ energyDensity_staticDensityFiber hσ hρ_bd hρ_zero hr,
    fun r hr ↦ (staticPressure_eq_radialPressure σ α ρstar hr).symm,
    fun r hr ↦ tangentialPressure_staticDensityFiber_eq hα hσ hρ_bd hρ_zero hr,
    fun r hr ↦ currentDensity_staticDensityFiber_eq_zero hα hσ hρ_bd hρ_zero hr,
    fun r hr ↦ ?_,
    staticLambda_zero ρstar,
    tendsto_staticLambda_atTop hR hρ_cont hρ_zero,
    tendsto_staticMu_atTop hR hρ_cont hρ_zero hcomp_R,
    fun r hr ↦ ?_,
    fun r hr ↦ exp_staticMu_eq_sqrt_of_ge hR hρ_cont hρ_zero hcomp_R hr,
    fun r hr ↦ static_einsteinField1 hR hρ_cont hρ_zero hcomp hr,
    fun r hr ↦ static_einsteinField2 hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr,
    fun r hr ↦ static_einsteinField4 hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hζ_ode hr,
    fun r hr ↦ ?_,
    fun r hr w β hβ hne ↦ static_vlasov_pde_of_ne hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hr hβ
      (by rwa [staticParticleEnergy_def]),
    fun rc wc β I hI hβ hrc_pos hrc hwc ↦
      staticF_const_along_characteristic hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hI hrc_pos hβ
        hrc hwc,
    contDiffOn_massFunction_maximalDensity_Icc hα hσ hσ_lt hη hη_le,
    contDiffOn_maximalDensity_Icc hα hσ hσ_lt hη hη_le,
    fun r hr ↦ ?_,
    fun r hr ↦ ?_,
    maximalDensity_zero hα hσ hη hη_le,
    maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl,
    maximalDensity_strictAntiOn_Icc hα hσ hσ_lt hη hη_le⟩
  · have hdom := maximalSolution_dominantEnergy hα hσ hσ_lt hη hη_le hr
    refine ⟨hdom.1, ?_⟩
    dsimp only [pstar]
    rw [staticPressure_eq_radialPressure σ α ρstar hr]
    exact hdom.2
  · refine ⟨?_, compactnessRatio_lt_one_Ici hR hρ_cont hρ_zero hcomp hr⟩
    rcases le_or_gt r Rstar with hle | hgt
    · exact (maximalDensity_compactnessRatio_lt_one_Icc hα hσ hσ_lt hη hη_le ⟨hr, hle⟩).1
    · rw [compactnessRatio_eq_div, massFunction_eq_of_ge hR.le hρ_cont hρ_zero hgt.le]
      exact div_nonneg (mul_nonneg zero_le_two (maximalMass_pos hα hσ hσ_lt hη hη_le).le)
        (hR.trans hgt).le
  · rcases hr with hr_in | hr_out
    · exact hasDerivAt_staticPressure_tov hα hσ hR hρ_cont hρ_bd hρ_zero hcomp hζ_ode hr_in
    · exact hasDerivAt_staticPressure_tov_of_gt hR hρ_zero hr_out
  · set R : ℝ := (r + Rstar) / 2
    have hR_mem : R ∈ Set.Ioo 0 Rstar := by dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
    exact eulerLagrangeResidual_maximalDensity_eq_zero hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem)
      ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩
  · set R : ℝ := (r + Rstar) / 2
    have hR_mem : R ∈ Set.Ioo 0 Rstar := by dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
    have hl := eulerLagrangeResidual_maximalDensity_eq_zero hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem)
      ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩
    rw [eulerLagrangeResidual_def] at hl
    linarith

/-- For every polytropic exponent `\sigma \in (0, 3/2)` and every cutoff parameter `\alpha > 0`,
there exists a threshold `\eta_0 > 0` (depending only on `\alpha` and `\sigma`, realized explicitly
by `\mathrm{etaThreshold}(\alpha, \sigma)`) such that for every `0 < \eta \le \eta_0` there is a
compactly supported static spherically symmetric solution to the Einstein--Vlasov system of
polytropic particle-energy form `f_\ast(r, w, \beta) = \phi(\alpha - c_\ast e^{\mu_\ast(r)}
\sqrt{1 + w^2 + \beta / r^2})` whose spatial support is `[0, R_\ast]` and whose energy density
`\rho_\ast` solves the radial Euler--Lagrange equation. -/
theorem exists_static_einsteinVlasov_solution {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) :
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
      ∃ (Rstar cstar : ℝ) (ρstar pstar lamstar mustar : ℝ → ℝ)
        (fFib : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure) (fstar : ℝ → ℝ → ℝ → ℝ),
        0 < Rstar ∧
        0 < massFunction ρstar Rstar ∧
        0 < cstar ∧
        cstar = α / Real.sqrt (1 - 2 * massFunction ρstar Rstar / Rstar) ∧
        (∀ r w β, fstar r w β =
          polytropicPhi σ (α - cstar * Real.exp (mustar r) * particleWeight r (w, β))) ∧
        (∀ r > 0, (fFib r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure] fun p ↦ fstar r p.1 p.2) ∧
        (∀ r ∈ Set.Ico 0 Rstar, 0 < fstar r 0 0) ∧
        (∀ r ≥ Rstar, ∀ w : ℝ, ∀ β ≥ 0, fstar r w β = 0) ∧
        closure {r : ℝ | 0 ≤ r ∧ ∃ w : ℝ, ∃ β ≥ 0, fstar r w β ≠ 0} = Set.Icc 0 Rstar ∧
        (∀ r > 0, energyDensity r (fFib r) = ρstar r) ∧
        (∀ r > 0, radialPressure r (fFib r) = pstar r) ∧
        (∀ r > 0, tangentialPressure r (fFib r) = pstar r) ∧
        (∀ r > 0, currentDensity r (fFib r) = 0) ∧
        (∀ r > 0, 0 ≤ pstar r ∧ pstar r + 2 * tangentialPressure r (fFib r) ≤ ρstar r) ∧
        lamstar 0 = 0 ∧
        Tendsto lamstar atTop (𝓝 0) ∧
        Tendsto mustar atTop (𝓝 0) ∧
        (∀ r ≥ 0, 0 ≤ compactnessRatio (massFunction ρstar) r ∧
          compactnessRatio (massFunction ρstar) r < 1) ∧
        (∀ r ≥ Rstar, Real.exp (mustar r) =
          Real.sqrt (1 - 2 * massFunction ρstar Rstar / r)) ∧
        (∀ r > 0, Real.exp (-2 * lamstar r) * (2 * r * deriv lamstar r - 1) + 1 =
          8 * Real.pi * r ^ 2 * ρstar r) ∧
        (∀ r > 0, Real.exp (-2 * lamstar r) * (2 * r * deriv mustar r + 1) - 1 =
          8 * Real.pi * r ^ 2 * pstar r) ∧
        (∀ r ∈ Set.Ioo 0 Rstar ∪ Set.Ioi Rstar,
          Real.exp (-2 * lamstar r) *
            (deriv (deriv mustar) r +
              (deriv mustar r - deriv lamstar r) * (deriv mustar r + 1 / r)) =
            8 * Real.pi * tangentialPressure r (fFib r)) ∧
        (∀ r ∈ Set.Ioo 0 Rstar ∪ Set.Ioi Rstar,
          HasDerivAt pstar (-(ρstar r + pstar r) * deriv mustar r) r) ∧
        (∀ r > 0, ∀ w : ℝ, ∀ β ≥ 0,
          α - cstar * (Real.exp (mustar r) * particleWeight r (w, β)) ≠ 0 →
          Real.exp (mustar r - lamstar r) * (w / particleWeight r (w, β)) *
              deriv (fun r' ↦ fstar r' w β) r -
            Real.exp (mustar r - lamstar r) *
              (deriv mustar r * particleWeight r (w, β) -
                β / (r ^ 3 * particleWeight r (w, β))) *
              deriv (fun w' ↦ fstar r w' β) w = 0) ∧
        (∀ (rc wc : ℝ → ℝ) (β : ℝ) (I : Set ℝ), Convex ℝ I → 0 ≤ β →
          (∀ t ∈ I, 0 < rc t) →
          (∀ t ∈ I,
            HasDerivAt rc (Real.exp (mustar (rc t) - lamstar (rc t)) *
              (wc t / particleWeight (rc t) (wc t, β))) t) →
          (∀ t ∈ I,
            HasDerivAt wc (-(Real.exp (mustar (rc t) - lamstar (rc t)) *
              (deriv mustar (rc t) * particleWeight (rc t) (wc t, β) -
                β / (rc t ^ 3 * particleWeight (rc t) (wc t, β))))) t) →
          ∀ t₁ ∈ I, ∀ t₂ ∈ I, fstar (rc t₁) (wc t₁) β = fstar (rc t₂) (wc t₂) β) ∧
        ContDiffOn ℝ 2 (massFunction ρstar) (Set.Icc 0 Rstar) ∧
        ContDiffOn ℝ 1 ρstar (Set.Icc 0 Rstar) ∧
        (∀ r ∈ Set.Ioo 0 Rstar, eulerLagrangeResidual α σ ρstar r = 0) ∧
        (∀ r ∈ Set.Ioo 0 Rstar,
          -casimirKappa σ * deriv (eulerLagrangeMomentum α σ (massFunction ρstar)) r =
            r ^ (5 / 2 : ℝ) / (r - 2 * massFunction ρstar r) ^ (3 / 2 : ℝ) *
              polytropicCalG α σ (casimirKappa σ * (deriv (massFunction ρstar) r / r ^ 2))) ∧
        ρstar 0 = η ∧
        ρstar Rstar = 0 ∧
        StrictAntiOn ρstar (Set.Icc 0 Rstar) :=
  ⟨etaThreshold α σ, etaThreshold_pos hα hσ, fun hη hη_le ↦
    exists_static_einsteinVlasov_solution_of_le hα hσ hσ_lt hη hη_le⟩

end MainTheorem1

/-! ### Part 3: Unconditional Casimir--Lagrangian Identity and Stability Decomposition -/

section UnconditionalCasimirDuality

/-- Unconditional equality `\mathcal{L}(m_\ast) = \kappa \mathcal{D}(f_\ast)` in spherical fiber
coordinates for the constructed static Einstein--Vlasov solution
`(f_\ast, \lambda_\ast, m_\ast)`. -/
theorem maximalSolution_casimir_eq {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    reducedFunctionalL α σ (massFunction (maximalDensity α σ η)) =
      casimirKappa σ *
        casimirFunctionalD σ α (staticDensityFiber σ α (maximalDensity α σ η))
          (staticLambda (maximalDensity α σ η)) := by
  have hf : staticDensityFiber σ α (maximalDensity α σ η) =
      fun r ↦ variationalChi σ α r (maximalDensity α σ η r) :=
    funext fun r ↦ staticDensityFiber_def σ α (maximalDensity α σ η) r
  have hl : staticLambda (maximalDensity α σ η) =
      metricLambda (massFunction (maximalDensity α σ η)) :=
    funext fun r ↦ staticLambda_def (maximalDensity α σ η) r
  rw [hf, hl]
  exact reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD_of_compactSupport hα hσ
    (maximalRadius_pos hα hσ hσ_lt hη hη_le)
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le)
    (maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le)
    (fun _ hr ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hr)
    (maximalDensity_comp_lt_Icc hα hσ hσ_lt hη hη_le)

/-- Unconditional equality `\mathcal{L}(m_\ast) = \kappa \mathcal{D}(f_\ast)` in 6D phase-space
coordinates `\mathbb{R}^3 \times \mathbb{R}^3` for the constructed static polytropic
particle-energy distribution `f_\ast(x, v) = \phi(\alpha - c_\ast e^{\mu_\ast(\|x\|)}
\sqrt{1 + \|v\|^2})`. -/
theorem maximalSolution_casimir3D_eq {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    reducedFunctionalL α σ (massFunction (maximalDensity α σ η)) =
      casimirKappa σ *
        casimirFunctionalD3D σ α
          (fun p ↦ staticF σ α (maximalRadius α σ η) (maximalDensity α σ η)
            ‖p.1‖ (radialMomentum p.1 p.2) (angMomentumSq p.1 p.2))
          (staticLambda (maximalDensity α σ η)) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      staticF σ α (maximalRadius α σ η) (maximalDensity α σ η)
        ‖p.1‖ (radialMomentum p.1 p.2) (angMomentumSq p.1 p.2)) =
      (fun p ↦ chiStar σ α ‖p.1‖
        (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ *
          maximalDensity α σ η ‖p.1‖)))
        (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)) := by
    ext p
    have hpt := (chiStar_staticEpsTilde_eq_staticF (w := radialMomentum p.1 p.2)
      hα hσ hσ_lt hη hη_le (norm_nonneg p.1) (angMomentumSq_nonneg p.1 p.2)).symm
    rwa [staticEpsTilde_def] at hpt
  have hl : staticLambda (maximalDensity α σ η) =
      metricLambda (massFunction (maximalDensity α σ η)) :=
    funext fun r ↦ staticLambda_def (maximalDensity α σ η) r
  rw [hfun, hl]
  exact reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD3D_of_compactSupport hα hσ
    (maximalRadius_pos hα hσ hσ_lt hη hη_le)
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le)
    (maximalDensity_bounds_Icc hα hσ hσ_lt hη hη_le)
    (fun _ hr ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hr)
    (maximalDensity_comp_lt_Icc hα hσ hσ_lt hη hη_le)

/-- Combining the unconditional equality `\mathcal{L}(m_\ast) = \kappa \mathcal{D}(f_\ast)` for
the constructed static solution with the dynamical inequality
`\mathcal{L}(m(t)) \le \kappa \mathcal{D}(f(t))` yields the non-negative bracket splitting
`\mathcal{D}(f(t)) - \mathcal{D}(f_\ast) = [\mathcal{D}(f(t)) - \kappa^{-1} \mathcal{L}(m(t))] +
[\kappa^{-1} \mathcal{L}(m(t)) - \kappa^{-1} \mathcal{L}(m_\ast)]` and transfers minimization of
`\mathcal{L}` to minimization of `\mathcal{D}`. -/
theorem maximalSolution_casimir_stability_decomp {α σ η T : ℝ}
    {f : ℝ → ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure} {ρ lam : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hρ_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (ρ t) (Set.Ici 0))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, ∀ r > 0, f t r ∈ xiSet σ r)
    (hρ_mem : ∀ t ∈ Set.Icc 0 T, ∀ r > 0, ρ t r ∈ Set.Ioo 0 η)
    (hcomp : ∀ t ∈ Set.Icc 0 T, ∀ r > 0, compactnessRatio (massFunction (ρ t)) r < 1)
    (hρ_eq : ∀ t ∈ Set.Icc 0 T, ∀ r > 0, energyDensity r (f t r) = ρ t r)
    (hlam_eq : ∀ t ∈ Set.Icc 0 T, ∀ r > 0, lam t r = metricLambda (massFunction (ρ t)) r)
    (hintL : ∀ t ∈ Set.Icc 0 T, IntegrableOn
      (fun r ↦ reducedLagrangian α σ r (massFunction (ρ t) r) (deriv (massFunction (ρ t)) r))
      (Set.Ioi 0))
    (hintD : ∀ t ∈ Set.Icc 0 T, IntegrableOn
      (fun r ↦ Real.exp (lam t r) * functionalH σ α (f t r)) (Set.Ioi 0))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let mStar := massFunction (maximalDensity α σ η)
    let fStar := staticDensityFiber σ α (maximalDensity α σ η)
    let lamStar := staticLambda (maximalDensity α σ η)
    reducedFunctionalL α σ (massFunction (ρ t)) ≤
        casimirKappa σ * casimirFunctionalD σ α (f t) (lam t) ∧
      casimirFunctionalD σ α (f t) (lam t) - casimirFunctionalD σ α fStar lamStar =
        (casimirFunctionalD σ α (f t) (lam t) -
          (casimirKappa σ)⁻¹ * reducedFunctionalL α σ (massFunction (ρ t))) +
        ((casimirKappa σ)⁻¹ * reducedFunctionalL α σ (massFunction (ρ t)) -
          (casimirKappa σ)⁻¹ * reducedFunctionalL α σ mStar) ∧
      0 ≤ casimirFunctionalD σ α (f t) (lam t) -
        (casimirKappa σ)⁻¹ * reducedFunctionalL α σ (massFunction (ρ t)) ∧
      (reducedFunctionalL α σ mStar ≤ reducedFunctionalL α σ (massFunction (ρ t)) →
        casimirFunctionalD σ α fStar lamStar ≤ casimirFunctionalD σ α (f t) (lam t)) := by
  have hEq := maximalSolution_casimir_eq hα hσ hσ_lt hη hη_le
  have hLe := reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD hα hσ hη_le hρ_cont
    hf_mem hρ_mem hcomp hρ_eq hlam_eq hintL hintD ht
  exact ⟨hLe,
    casimirFunctionalD_sub_decomp hσ hEq,
    casimirFunctionalD_sub_inv_kappa_mul_reducedFunctionalL_nonneg hσ hLe,
    fun hMin ↦ casimirFunctionalD_ge_of_reducedFunctionalL_ge hσ hEq hLe hMin⟩

end UnconditionalCasimirDuality

/-! ### Part 4: Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Non-degenerate intended-domain witness at `\alpha = 1`, `\sigma = 1 \in (0, 3/2)`, and
`\eta = \mathrm{etaThreshold}(1, 1)`, confirming that the Euler--Lagrange existence, static
Einstein--Vlasov solution, and Casimir--Lagrangian identity theorems are jointly inhabited by a
compactly supported, positive-mass, horizon-free relativistic polytrope. -/
theorem exists_concrete_polytropic_static_solution :
    ∃ (Rstar M cstar : ℝ),
      0 < Rstar ∧
      0 < M ∧
      2 * M / Rstar < 1 ∧
      0 < cstar ∧
      0 < staticF 1 1 Rstar (maximalDensity 1 1 (etaThreshold 1 1)) (Rstar / 2) 0 0 ∧
      reducedFunctionalL 1 1 (massFunction (maximalDensity 1 1 (etaThreshold 1 1))) =
        casimirKappa 1 *
          casimirFunctionalD 1 1
            (staticDensityFiber 1 1 (maximalDensity 1 1 (etaThreshold 1 1)))
            (staticLambda (maximalDensity 1 1 (etaThreshold 1 1))) := by
  have hα : (0 : ℝ) < 1 := one_pos
  have hσ : (0 : ℝ) < 1 := one_pos
  have hσ_lt : (1 : ℝ) < 3 / 2 := by norm_num
  have hη : 0 < etaThreshold 1 1 := etaThreshold_pos hα hσ
  have hR : 0 < maximalRadius 1 1 (etaThreshold 1 1) :=
    maximalRadius_pos hα hσ hσ_lt hη le_rfl
  have hcomp_R := (maximalDensity_compactnessRatio_lt_one_Icc hα hσ hσ_lt hη le_rfl
    ⟨hR.le, le_rfl⟩).2
  refine ⟨maximalRadius 1 1 (etaThreshold 1 1),
    massFunction (maximalDensity 1 1 (etaThreshold 1 1)) (maximalRadius 1 1 (etaThreshold 1 1)),
    staticConstC 1 (maximalRadius 1 1 (etaThreshold 1 1)) (maximalDensity 1 1 (etaThreshold 1 1)),
    hR,
    maximalMass_pos hα hσ hσ_lt hη le_rfl,
    by rwa [← compactnessRatio_eq_div],
    staticConstC_pos hα hcomp_R,
    maximalSolution_staticF_pos_at_zero_momentum hα hσ hσ_lt hη le_rfl
      ⟨by linarith, by linarith⟩,
    maximalSolution_casimir_eq hα hσ hσ_lt hη le_rfl⟩

/-- Non-degenerate smooth-cutoff witness at `\alpha = 1`, `\sigma = 5/4 \in (1, 3/2)`, where the
classical stationary Vlasov PDE holds everywhere on `(0, \infty) \times \mathbb{R} \times
[0, \infty)`, including across the energy cutoff `\alpha = c_\ast E_\ast`. -/
theorem exists_concrete_smooth_polytropic_static_solution :
    let σ : ℝ := 5 / 4
    let η : ℝ := etaThreshold 1 σ
    let Rstar : ℝ := maximalRadius 1 σ η
    let ρstar : ℝ → ℝ := maximalDensity 1 σ η
    0 < Rstar ∧
      0 < massFunction ρstar Rstar ∧
      (∀ r > 0, ∀ w : ℝ, ∀ β ≥ 0,
        Real.exp (staticMu σ 1 ρstar r - staticLambda ρstar r) *
            (w / particleWeight r (w, β)) *
            deriv (fun r' ↦ staticF σ 1 Rstar ρstar r' w β) r -
          Real.exp (staticMu σ 1 ρstar r - staticLambda ρstar r) *
            (deriv (staticMu σ 1 ρstar) r * particleWeight r (w, β) -
              β / (r ^ 3 * particleWeight r (w, β))) *
            deriv (fun w' ↦ staticF σ 1 Rstar ρstar r w' β) w = 0) := by
  have hα : (0 : ℝ) < 1 := one_pos
  have hσ1 : (1 : ℝ) < 5 / 4 := by norm_num
  have hσ : (0 : ℝ) < 5 / 4 := by norm_num
  have hσ_lt : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  have hη : 0 < etaThreshold 1 (5 / 4) := etaThreshold_pos hα hσ
  have hR : 0 < maximalRadius 1 (5 / 4) (etaThreshold 1 (5 / 4)) :=
    maximalRadius_pos hα hσ hσ_lt hη le_rfl
  exact ⟨hR,
    maximalMass_pos hα hσ hσ_lt hη le_rfl,
    fun r hr w β hβ ↦ static_vlasov_pde_of_one_lt hα hσ1 hR
      (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη le_rfl)
      (maximalDensity_bounds_Icc hα hσ hσ_lt hη le_rfl)
      (fun _ hs ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη le_rfl hs)
      (maximalDensity_comp_lt_Icc hα hσ hσ_lt hη le_rfl) hr hβ⟩

end IntendedDomainWitnesses

end Papers.arxiv_2202_01835
