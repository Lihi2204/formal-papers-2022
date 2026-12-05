/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_06119.ReactionNetworks

import PaperLib.Analysis.ODE.AnalyticFlow
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Boundary Dynamics and Closure Intersection for the Vertical Andronov--Hopf System

Boundary trajectories, rescaled Gaussian density-to-distribution dynamics on the `x = 0` facet,
complete-solution classification on `∂ℝ³_{≥ 0}`, critical product bounds `y z ≤ 2 κ_4 / κ_3`, and
the closure-invariance boundary-intersection engine for Murad Banaji, Balázs Boros, and Josef
Hofbauer, *The smallest bimolecular mass-action system with a vertical Andronov--Hopf bifurcation*
(`arXiv:2210.06119`), formalized under standard Lean axioms.

- **Gaussian boundary curve (`boundaryCurve`)**: parametrizes
  `√(2 κ_4 / κ_3) (0, φ(τ)/Φ(τ), φ(τ)/Φ(τ) + τ)` via `ProbabilityTheory.gaussianPDFReal 0 1` and
  `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`, with explicit integral/exponential
  formula bridge, Gordon positivity `0 < φ(τ)/Φ(τ) + τ`, boundary membership in
  `frontier nonnegOrthant3`, and rescaled complete ODE solution property for `verticalHopfField κ`.
- **Rescaled `yz`-facet ODE (`yzFacetField`, `yzFacetSol`)**: complete analysis of `ẏ = -yz`,
  `ż = -yz + 1` and `y(τ) = φ(τ)/(Φ(τ) + C)`, `z(τ) = y(τ) + τ` across `-1 < C < 0` (unique blowup
  root `Φ(τ_0) + C = 0` and right-hand blowup), `0 < C` (complete `G_1`-solutions escaping `F` as
  `τ → -∞`), `C = ∞` (`z`-axis trajectory), and Bernoulli uniqueness of `C = 0` on `ℝ²_{≥ 0}`.
- **Boundary uniqueness on `∂ℝ³_{≥ 0}`**: invariant sets `xZeroFacet` (`F`), `xZeroHalfSpace`
  (`G_1`), and `yZeroHalfSpace` (`G_2`), backward-time exit from `G_2 ∩ ℝ³_{≥ 0}`, and
  `unique_complete_solution_on_frontier_nonnegOrthant3`.
- **Critical `y z` estimate and closure-intersection engine**: strict negativity of `d/dt (y z)` and
  `d/dt log(y z)` when `y z ≥ 2 κ_4 / κ_3` at `κ_1 = κ_2 + κ_3`, periodic and equilibrium bounds
  `y z < 2 κ_4 / κ_3`, complete-solution invariance of `closure M`
  (`exists_complete_solution_mem_closure`), and
  `closure M ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ)`.

## Main declarations

- `Papers.arxiv_2210_06119.gaussianPDFReal_div_cdf_add_pos`,
  `Papers.arxiv_2210_06119.boundaryCurve`,
  `Papers.arxiv_2210_06119.boundaryCurve_eq_explicit_gaussian_formula`,
  `Papers.arxiv_2210_06119.boundaryCurve_pos_one`,
  `Papers.arxiv_2210_06119.boundaryCurve_pos_two`,
  `Papers.arxiv_2210_06119.boundaryCurve_mem_frontier_nonnegOrthant3`,
  `Papers.arxiv_2210_06119.hasDerivAt_boundaryCurve_rescale`.
- `Papers.arxiv_2210_06119.yzFacetField`, `Papers.arxiv_2210_06119.yzFacetSol`,
  `Papers.arxiv_2210_06119.hasDerivAt_yzFacetSol`,
  `Papers.arxiv_2210_06119.existsUnique_cdf_add_eq_zero`,
  `Papers.arxiv_2210_06119.tendsto_yzFacetSol_zero_nhdsGT_atTop`,
  `Papers.arxiv_2210_06119.tendsto_yzFacetSol_one_atBot`,
  `Papers.arxiv_2210_06119.hasDerivAt_yzFacetField_zAxis`,
  `Papers.arxiv_2210_06119.complete_nonneg_solution_yzFacetField_iff`.
- `Papers.arxiv_2210_06119.xZeroFacet`, `Papers.arxiv_2210_06119.xZeroHalfSpace`,
  `Papers.arxiv_2210_06119.yZeroHalfSpace`,
  `Papers.arxiv_2210_06119.exists_neg_time_coord_two_neg_of_yZeroHalfSpace`,
  `Papers.arxiv_2210_06119.not_forall_mem_yZeroHalfSpace_inter_nonnegOrthant3`,
  `Papers.arxiv_2210_06119.unique_complete_solution_on_frontier_nonnegOrthant3`,
  `Papers.arxiv_2210_06119.range_eq_range_boundaryCurve_of_complete_frontier`.
- `Papers.arxiv_2210_06119.hasDerivAt_mul_coords_one_two`,
  `Papers.arxiv_2210_06119.hasDerivAt_log_mul_coords_one_two`,
  `Papers.arxiv_2210_06119.deriv_mul_coords_one_two_neg`,
  `Papers.arxiv_2210_06119.mul_coords_one_two_lt_of_periodic`,
  `Papers.arxiv_2210_06119.mul_coords_one_two_lt_of_equilibrium`,
  `Papers.arxiv_2210_06119.exists_complete_solution_mem_closure`,
  `Papers.arxiv_2210_06119.closure_inter_frontier_nonnegOrthant3_eq_range_boundaryCurve`,
  `Papers.arxiv_2210_06119.closure_inter_frontier_eq_range_boundaryCurve_of_periodic_surface`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Theorem 2 (`lines 120–127, 156–163`):
    `Papers.arxiv_2210_06119.boundaryCurve`,
    `Papers.arxiv_2210_06119.boundaryCurve_eq_explicit_gaussian_formula`,
    `Papers.arxiv_2210_06119.unique_complete_solution_on_frontier_nonnegOrthant3`,
    `Papers.arxiv_2210_06119.closure_inter_frontier_nonnegOrthant3_eq_range_boundaryCurve`,
    `Papers.arxiv_2210_06119.closure_inter_frontier_eq_range_boundaryCurve_of_periodic_surface`.
  - Critical `y z` estimate and closure invariance (`lines 129–138`):
    `Papers.arxiv_2210_06119.hasDerivAt_mul_coords_one_two`,
    `Papers.arxiv_2210_06119.hasDerivAt_log_mul_coords_one_two`,
    `Papers.arxiv_2210_06119.deriv_mul_coords_one_two_neg`,
    `Papers.arxiv_2210_06119.mul_coords_one_two_lt_of_periodic`,
    `Papers.arxiv_2210_06119.mul_coords_one_two_lt_of_equilibrium`,
    `Papers.arxiv_2210_06119.exists_complete_solution_mem_closure`.
  - Rescaled `yz`-facet ODE and explicit facet solution (`lines 140–155`):
    `Papers.arxiv_2210_06119.yzFacetField`, `Papers.arxiv_2210_06119.yzFacetSol`,
    `Papers.arxiv_2210_06119.hasDerivAt_yzFacetSol`,
    `Papers.arxiv_2210_06119.existsUnique_cdf_add_eq_zero`,
    `Papers.arxiv_2210_06119.tendsto_yzFacetSol_zero_nhdsGT_atTop`,
    `Papers.arxiv_2210_06119.tendsto_yzFacetSol_one_atBot`,
    `Papers.arxiv_2210_06119.hasDerivAt_yzFacetField_zAxis`,
    `Papers.arxiv_2210_06119.complete_nonneg_solution_yzFacetField_iff`.
  - Dynamics on `\mathcal{G}_2` (`lines 156–161`): `Papers.arxiv_2210_06119.yZeroHalfSpace`,
    `Papers.arxiv_2210_06119.sum_coords_zero_two_of_yZeroHalfSpace`,
    `Papers.arxiv_2210_06119.exists_neg_time_coord_two_neg_of_yZeroHalfSpace`,
    `Papers.arxiv_2210_06119.not_forall_mem_yZeroHalfSpace_inter_nonnegOrthant3`.
-/

@[expose] public section

open Filter MeasureTheory Matrix ODE ProbabilityTheory Set
open scoped ContDiff NNReal Topology intervalIntegral

open ODE

namespace Papers.arxiv_2210_06119

/-! ## 1. Standard Gaussian Positivity, Explicit Formula Bridge, and Boundary Curve -/

private lemma gaussianPDFReal_zero_one_formula (s : ℝ) :
    gaussianPDFReal 0 1 s = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(s ^ 2 / 2) = -s ^ 2 / 2 by ring]

private lemma cdf_gaussianReal_zero_one_integral (τ : ℝ) :
    cdf (gaussianReal 0 1) τ = ∫ s in Set.Iic τ, gaussianPDFReal 0 1 s :=
  (TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero τ).trans
    (TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero τ).symm

private lemma hasDerivAt_stdGaussianPDF (s : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-s * gaussianPDFReal 0 1 s) s := by
  simpa only [sub_zero, NNReal.coe_one, div_one] using
    TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 s

private lemma hasDerivAt_stdGaussianCDF (s : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 s) s :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s

/-- Universal strict positivity `0 < φ(τ) / Φ(τ) + τ` for every `τ : ℝ`, deduced from Gordon's
Gaussian tail inequality `(-τ) Q(-τ) < φ(-τ)` with `Q(-τ) = Φ(τ)` and `φ(-τ) = φ(τ)`. -/
theorem gaussianPDFReal_div_cdf_add_pos (τ : ℝ) :
    0 < gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ + τ := by
  have hΦ : 0 < cdf (gaussianReal 0 1) τ :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ
  have hg := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal (-τ)
  rw [ProbabilityTheory.gaussianQ_eq_cdf_neg, neg_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg] at hg
  have hdiv : 0 < (gaussianPDFReal 0 1 τ + τ * cdf (gaussianReal 0 1) τ) /
      cdf (gaussianReal 0 1) τ := div_pos (by linarith) hΦ
  rwa [add_div, mul_div_cancel_right₀ _ hΦ.ne'] at hdiv

/-- The parametric curve `τ ↦ √(2 κ_4 / κ_3) • (0, φ(τ)/Φ(τ), φ(τ)/Φ(τ) + τ)` in `ℝ³` describing
the intersection `closure M ∩ ∂ℝ³_{≥ 0}` and the unique rescaled complete boundary trajectory of
`verticalHopfField κ`. -/
noncomputable def boundaryCurve (κ : Fin 4 → ℝ) (τ : ℝ) : Fin 3 → ℝ :=
  Real.sqrt (2 * κ 3 / κ 2) • ![0, gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ,
    gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ + τ]

theorem boundaryCurve_def (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ = Real.sqrt (2 * κ 3 / κ 2) •
      ![0, gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ,
        gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ + τ] := rfl
@[simp, grind =] theorem boundaryCurve_apply_zero (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ 0 = 0 := by simp [boundaryCurve_def]
@[simp, grind =] theorem boundaryCurve_apply_one (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ 1 =
      Real.sqrt (2 * κ 3 / κ 2) * (gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ) := by
  simp [boundaryCurve_def]
@[simp, grind =] theorem boundaryCurve_apply_two (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ 2 =
      Real.sqrt (2 * κ 3 / κ 2) * (gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ + τ) := by
  simp [boundaryCurve_def]

/-- Explicit Gaussian density and improper-integral representation of `boundaryCurve κ τ`, matching
`φ(τ) = (2π)^{-1/2} e^{-τ²/2}` and `Φ(τ) = ∫_{(-∞, τ]} φ(s) ds`. -/
theorem boundaryCurve_eq_explicit_gaussian_formula (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ = Real.sqrt (2 * κ 3 / κ 2) • ![0,
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2)) /
        (∫ s in Set.Iic τ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2)),
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2)) /
        (∫ s in Set.Iic τ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2)) + τ] := by
  have hint : (∫ s in Set.Iic τ, gaussianPDFReal 0 1 s) =
      ∫ s in Set.Iic τ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
    rw [funext gaussianPDFReal_zero_one_formula]
  rw [boundaryCurve_def, cdf_gaussianReal_zero_one_integral, hint, gaussianPDFReal_zero_one_formula]

/-- When all rate constants are positive, `0 < boundaryCurve κ τ 1` for all `τ : ℝ`. -/
theorem boundaryCurve_pos_one {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (τ : ℝ) :
    0 < boundaryCurve κ τ 1 := by
  rw [boundaryCurve_apply_one]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hκ 3)) (hκ 2)))
    (div_pos (gaussianPDFReal_pos 0 1 τ one_ne_zero)
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ))

/-- When all rate constants are positive, `0 < boundaryCurve κ τ 2` for all `τ : ℝ`. -/
theorem boundaryCurve_pos_two {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (τ : ℝ) :
    0 < boundaryCurve κ τ 2 := by
  rw [boundaryCurve_apply_two]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hκ 3)) (hκ 2)))
    (gaussianPDFReal_div_cdf_add_pos τ)

/-- When all rate constants are positive, `boundaryCurve κ τ ∈ nonnegOrthant3` for all `τ : ℝ`. -/
theorem boundaryCurve_mem_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (τ : ℝ) :
    boundaryCurve κ τ ∈ nonnegOrthant3 :=
  mem_nonnegOrthant3_iff_coords.mpr ⟨(boundaryCurve_apply_zero κ τ).ge,
    (boundaryCurve_pos_one hκ τ).le, (boundaryCurve_pos_two hκ τ).le⟩

/-- When all rate constants are positive, `boundaryCurve κ τ ∈ frontier nonnegOrthant3` for all
`τ : ℝ`. -/
theorem boundaryCurve_mem_frontier_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (τ : ℝ) :
    boundaryCurve κ τ ∈ frontier nonnegOrthant3 := by
  rw [frontier_nonnegOrthant3]
  exact ⟨boundaryCurve_mem_nonnegOrthant3 hκ τ, Or.inl (boundaryCurve_apply_zero κ τ)⟩

/-- Difference `boundaryCurve κ τ 2 - boundaryCurve κ τ 1 = √(2 κ_4 / κ_3) * τ`. -/
theorem boundaryCurve_sub_two_one (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ 2 - boundaryCurve κ τ 1 = Real.sqrt (2 * κ 3 / κ 2) * τ := by
  rw [boundaryCurve_apply_two, boundaryCurve_apply_one]; ring

/-- When all rate constants are positive, `boundaryCurve κ : ℝ → Fin 3 → ℝ` is injective. -/
theorem boundaryCurve_injective {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    Function.Injective (boundaryCurve κ) := fun τ₁ τ₂ h ↦ by
  have hsub := congrArg (fun v : Fin 3 → ℝ ↦ v 2 - v 1) h
  rw [boundaryCurve_sub_two_one, boundaryCurve_sub_two_one] at hsub
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hκ 3)) (hκ 2))).ne' hsub

private lemma rescale_identities {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    0 < Real.sqrt (2 * κ 3 / κ 2) ∧ 0 < Real.sqrt (2 * κ 2 * κ 3) ∧
    Real.sqrt (2 * κ 3 / κ 2) * Real.sqrt (2 * κ 2 * κ 3) = 2 * κ 3 ∧
    κ 2 * Real.sqrt (2 * κ 3 / κ 2) ^ 2 = 2 * κ 3 ∧
    κ 2 * Real.sqrt (2 * κ 3 / κ 2) = Real.sqrt (2 * κ 2 * κ 3) := by
  have hκ2 := hκ 2; have hκ3 := hκ 3
  have ha_pos : 0 < Real.sqrt (2 * κ 3 / κ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < Real.sqrt (2 * κ 2 * κ 3) := Real.sqrt_pos.mpr (by positivity)
  have hab : Real.sqrt (2 * κ 3 / κ 2) * Real.sqrt (2 * κ 2 * κ 3) = 2 * κ 3 := by
    rw [← Real.sqrt_mul (div_nonneg (by positivity) hκ2.le),
      show 2 * κ 3 / κ 2 * (2 * κ 2 * κ 3) = (2 * κ 3) ^ 2 by field_simp [hκ2.ne'],
      Real.sqrt_sq (by positivity)]
  have hsq : κ 2 * Real.sqrt (2 * κ 3 / κ 2) ^ 2 = 2 * κ 3 := by
    rw [Real.sq_sqrt (div_nonneg (by positivity) hκ2.le), mul_div_cancel₀ _ hκ2.ne']
  exact ⟨ha_pos, hb_pos, hab, hsq, mul_right_cancel₀ ha_pos.ne' (by linear_combination hsq - hab)⟩

/-! ## 2. Rescaled `yz`-Facet ODE and Complete Bernoulli Trajectory Classification -/

/-- Rescaled planar drift vector field `(y, z) ↦ (-y z, -y z + 1)` governing the dynamics on the
`x = 0` plane after scaling `y, z` by `√(2 κ_4 / κ_3)` and time by `√(2 κ_3 κ_4)`. -/
def yzFacetField (yz : Fin 2 → ℝ) : Fin 2 → ℝ := ![-yz 0 * yz 1, -yz 0 * yz 1 + 1]

theorem yzFacetField_def (yz : Fin 2 → ℝ) : yzFacetField yz = ![-yz 0 * yz 1, -yz 0 * yz 1 + 1] :=
  rfl
@[simp, grind =] theorem yzFacetField_apply_zero (yz : Fin 2 → ℝ) :
    yzFacetField yz 0 = -yz 0 * yz 1 := rfl
@[simp, grind =] theorem yzFacetField_apply_one (yz : Fin 2 → ℝ) :
    yzFacetField yz 1 = -yz 0 * yz 1 + 1 := rfl

/-- One-parameter family `(φ(τ)/(Φ(τ) + C), φ(τ)/(Φ(τ) + C) + τ)` of explicit solutions to
`yzFacetField`, indexed by `C : ℝ`. -/
noncomputable def yzFacetSol (C : ℝ) (τ : ℝ) : Fin 2 → ℝ :=
  ![gaussianPDFReal 0 1 τ / (cdf (gaussianReal 0 1) τ + C),
    gaussianPDFReal 0 1 τ / (cdf (gaussianReal 0 1) τ + C) + τ]

theorem yzFacetSol_def (C : ℝ) (τ : ℝ) :
    yzFacetSol C τ = ![gaussianPDFReal 0 1 τ / (cdf (gaussianReal 0 1) τ + C),
      gaussianPDFReal 0 1 τ / (cdf (gaussianReal 0 1) τ + C) + τ] := rfl
@[simp, grind =] theorem yzFacetSol_apply_zero (C : ℝ) (τ : ℝ) :
    yzFacetSol C τ 0 = gaussianPDFReal 0 1 τ / (cdf (gaussianReal 0 1) τ + C) := rfl
@[simp, grind =] theorem yzFacetSol_apply_one (C : ℝ) (τ : ℝ) :
    yzFacetSol C τ 1 = gaussianPDFReal 0 1 τ / (cdf (gaussianReal 0 1) τ + C) + τ := rfl

/-- Coordinate difference `z(τ) - y(τ) = τ` for `yzFacetSol C`. -/
theorem yzFacetSol_sub_one_zero (C : ℝ) (τ : ℝ) : yzFacetSol C τ 1 - yzFacetSol C τ 0 = τ := by
  simp

/-- Expressing `boundaryCurve κ τ` directly via `yzFacetSol 0 τ`. -/
theorem boundaryCurve_eq_smul_yzFacetSol_zero (κ : Fin 4 → ℝ) (τ : ℝ) :
    boundaryCurve κ τ = Real.sqrt (2 * κ 3 / κ 2) • ![0, yzFacetSol 0 τ 0, yzFacetSol 0 τ 1] := by
  ext i; fin_cases i <;> simp

/-- At every `τ : ℝ` with `Φ(τ) + C ≠ 0`, `yzFacetSol C` solves the planar system
`HasDerivAt (yzFacetSol C) (yzFacetField (yzFacetSol C τ)) τ`. -/
theorem hasDerivAt_yzFacetSol {C τ : ℝ} (hC : cdf (gaussianReal 0 1) τ + C ≠ 0) :
    HasDerivAt (yzFacetSol C) (yzFacetField (yzFacetSol C τ)) τ := by
  have hd0 : HasDerivAt (fun s ↦ yzFacetSol C s 0) (yzFacetField (yzFacetSol C τ) 0) τ := by
    refine ((hasDerivAt_stdGaussianPDF τ).fun_div
      ((hasDerivAt_stdGaussianCDF τ).add_const C) hC).congr_deriv ?_
    simp only [yzFacetField_apply_zero, yzFacetSol_apply_zero, yzFacetSol_apply_one]
    rw [div_eq_iff (pow_ne_zero 2 hC)]
    set D : ℝ := cdf (gaussianReal 0 1) τ + C
    calc -τ * gaussianPDFReal 0 1 τ * D - gaussianPDFReal 0 1 τ * gaussianPDFReal 0 1 τ
      _ = -(gaussianPDFReal 0 1 τ / D * D) * (gaussianPDFReal 0 1 τ / D * D + τ * D) := by
            rw [div_mul_cancel₀ _ hC]; ring
      _ = -(gaussianPDFReal 0 1 τ / D) * (gaussianPDFReal 0 1 τ / D + τ) * D ^ 2 := by ring
  have hd1 : HasDerivAt (fun s ↦ yzFacetSol C s 1) (yzFacetField (yzFacetSol C τ) 1) τ :=
    ((hd0.fun_add (hasDerivAt_id' τ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (yzFacetSol_apply_one C s).symm)).congr_deriv rfl
  exact hasDerivAt_pi.mpr fun | 0 => hd0 | 1 => hd1

/-- For `C = 0`, `yzFacetSol 0` is a complete solution of `yzFacetField` on all of `ℝ`. -/
theorem hasDerivAt_yzFacetSol_zero (τ : ℝ) :
    HasDerivAt (yzFacetSol 0) (yzFacetField (yzFacetSol 0 τ)) τ :=
  hasDerivAt_yzFacetSol (by rw [add_zero]; exact (TauCeti.Probability.cdf_gaussianReal_pos 0
    one_ne_zero τ).ne')

/-- Under positive rate constants `∀ i, 0 < κ i`, the time-rescaled and shifted boundary curve
`t ↦ boundaryCurve κ (√(2 κ_3 κ_4) * t + τ_0)` is a complete solution of `verticalHopfField κ` on
all of `ℝ`. -/
theorem hasDerivAt_boundaryCurve_rescale {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (τ₀ t : ℝ) :
    HasDerivAt (fun s ↦ boundaryCurve κ (Real.sqrt (2 * κ 2 * κ 3) * s + τ₀))
      (verticalHopfField κ (boundaryCurve κ (Real.sqrt (2 * κ 2 * κ 3) * t + τ₀))) t := by
  obtain ⟨-, -, hab, hκ2_sq, -⟩ := rescale_identities hκ
  set b : ℝ := Real.sqrt (2 * κ 2 * κ 3)
  set a : ℝ := Real.sqrt (2 * κ 3 / κ 2)
  set τ : ℝ := b * t + τ₀
  have hlin : HasDerivAt (fun s ↦ b * s + τ₀) b t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).add_const τ₀
  have hyz := hasDerivAt_pi.mp (hasDerivAt_yzFacetSol_zero τ)
  have hd0 : HasDerivAt (fun s ↦ boundaryCurve κ (b * s + τ₀) 0)
      (verticalHopfField κ (boundaryCurve κ τ) 0) t := by
    simp only [boundaryCurve_apply_zero, verticalHopfField_apply_zero, zero_mul]
    exact hasDerivAt_const t (0 : ℝ)
  have hd1 : HasDerivAt (fun s ↦ boundaryCurve κ (b * s + τ₀) 1)
      (verticalHopfField κ (boundaryCurve κ τ) 1) t := by
    refine (((hyz 0).comp t hlin).const_mul a).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [a]) |>.congr_deriv ?_
    simp only [yzFacetField_apply_zero, verticalHopfField_apply_one, boundaryCurve_apply_zero,
      boundaryCurve_apply_one, boundaryCurve_apply_two, yzFacetSol_apply_zero,
      yzFacetSol_apply_one, add_zero, mul_zero, zero_sub, a]
    linear_combination (-(gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ) *
      (gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ + τ)) * (hab.trans hκ2_sq.symm)
  have hd2 : HasDerivAt (fun s ↦ boundaryCurve κ (b * s + τ₀) 2)
      (verticalHopfField κ (boundaryCurve κ τ) 2) t := by
    refine (((hyz 1).comp t hlin).const_mul a).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [a]) |>.congr_deriv ?_
    simp only [yzFacetField_apply_one, verticalHopfField_apply_two, boundaryCurve_apply_zero,
      boundaryCurve_apply_one, boundaryCurve_apply_two, yzFacetSol_apply_zero,
      yzFacetSol_apply_one, add_zero, mul_zero, sub_zero]
    linear_combination hab + (-(gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ) *
      (gaussianPDFReal 0 1 τ / cdf (gaussianReal 0 1) τ + τ)) * (hab.trans hκ2_sq.symm)
  exact hasDerivAt_pi.mpr fun | 0 => hd0 | 1 => hd1 | 2 => hd2

/-- **Regime `-1 < C < 0` (unique finite blowup time)**: for every `C ∈ (-1, 0)`, there exists a
unique `τ₀ : ℝ` such that `Φ(τ₀) + C = 0`. -/
theorem existsUnique_cdf_add_eq_zero {C : ℝ} (hC_gt : -1 < C) (hC_lt : C < 0) :
    ∃! τ₀ : ℝ, cdf (gaussianReal 0 1) τ₀ + C = 0 := by
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (v := 1) (n := 0) one_ne_zero).continuous
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < -C by linarith))).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (Ioi_mem_nhds (show -C < (1 : ℝ) by linarith))).exists
  obtain ⟨τ₀, -, hτ₀⟩ := intermediate_value_Icc (le_of_not_gt fun hba ↦ by linarith [hmono hba])
    hcont.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨τ₀, by linarith, fun τ₁ hτ₁ ↦ hmono.injective (by dsimp only at hτ₁; linarith)⟩

/-- **Regime `-1 < C < 0` (solution on `(τ₀, ∞)` and right-hand blowup)**: if `Φ(τ₀) + C = 0`, then
`yzFacetSol C` solves `yzFacetField` with strictly positive first coordinate on `(τ₀, ∞)` and blows
up (`yzFacetSol C τ 0 → +∞`) as `τ → τ₀⁺`, admitting no continuous extension across `τ₀`. -/
theorem tendsto_yzFacetSol_zero_nhdsGT_atTop {C τ₀ : ℝ}
    (hroot : cdf (gaussianReal 0 1) τ₀ + C = 0) :
    (∀ τ ∈ Ioi τ₀, 0 < yzFacetSol C τ 0 ∧
      HasDerivAt (yzFacetSol C) (yzFacetField (yzFacetSol C τ)) τ) ∧
    Tendsto (fun τ ↦ yzFacetSol C τ 0) (𝓝[>] τ₀) atTop ∧
    ¬ ∃ g : ℝ → Fin 2 → ℝ, ContinuousAt g τ₀ ∧ EqOn g (yzFacetSol C) (Ioi τ₀) := by
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero
  have hpos_den : ∀ τ ∈ Ioi τ₀, 0 < cdf (gaussianReal 0 1) τ + C := fun τ hτ ↦ by
    linarith [hmono hτ]
  have hden_nhds : Tendsto (fun τ ↦ cdf (gaussianReal 0 1) τ + C) (𝓝[>] τ₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ hpos_den τ hτ⟩
    have hc : Tendsto (fun τ ↦ cdf (gaussianReal 0 1) τ + C) (𝓝 τ₀)
        (𝓝 (cdf (gaussianReal 0 1) τ₀ + C)) :=
      ((hasDerivAt_stdGaussianCDF τ₀).continuousAt.fun_add continuousAt_const).tendsto
    rw [hroot] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun τ ↦ yzFacetSol C τ 0) (𝓝[>] τ₀) atTop :=
    (Filter.Tendsto.pos_mul_atTop (gaussianPDFReal_pos 0 1 τ₀ one_ne_zero)
      ((hasDerivAt_stdGaussianPDF τ₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_inv_nhdsGT_zero.comp hden_nhds)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  refine ⟨fun τ hτ ↦ ⟨div_pos (gaussianPDFReal_pos 0 1 τ one_ne_zero) (hpos_den τ hτ),
    hasDerivAt_yzFacetSol (hpos_den τ hτ).ne'⟩, htop, fun ⟨g, hg_cont, hg_eq⟩ ↦ ?_⟩
  exact not_tendsto_nhds_of_tendsto_atTop htop (g τ₀ 0)
    ((((continuous_apply 0).continuousAt.comp hg_cont).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (EventuallyEq.fun_comp (eventuallyEq_nhdsWithin_iff.mpr
        (Eventually.of_forall fun τ hτ ↦ hg_eq hτ)) (fun v ↦ v 0)))

/-- **Regime `0 < C` (complete in `G_1`, leaves `F` as `τ → -∞`)**: for every `C > 0`,
`Φ(τ) + C > 0` for all `τ : ℝ`, `yzFacetSol C` is a complete solution of `yzFacetField` on `ℝ`
with strictly positive first coordinate, and `yzFacetSol C τ 1 → -∞` as `τ → -∞` (in particular,
`∃ τ : ℝ, yzFacetSol C τ 1 < 0`). -/
theorem tendsto_yzFacetSol_one_atBot {C : ℝ} (hC : 0 < C) :
    (∀ τ : ℝ, 0 < cdf (gaussianReal 0 1) τ + C ∧ 0 < yzFacetSol C τ 0 ∧
      HasDerivAt (yzFacetSol C) (yzFacetField (yzFacetSol C τ)) τ) ∧
    Tendsto (fun τ ↦ yzFacetSol C τ 1) atBot atBot ∧ ∃ τ : ℝ, yzFacetSol C τ 1 < 0 := by
  have hden : ∀ τ : ℝ, 0 < cdf (gaussianReal 0 1) τ + C := fun τ ↦
    add_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ) hC
  have hlim : Tendsto (fun τ ↦ yzFacetSol C τ 1) atBot atBot := by
    refine tendsto_atBot_mono (fun τ ↦ ?_)
      (tendsto_atBot_add_const_left atBot ((Real.sqrt (2 * Real.pi))⁻¹ / C) tendsto_id)
    simp only [yzFacetSol_apply_one, id]; refine add_le_add_left ?_ τ
    have hφ_le : gaussianPDFReal 0 1 τ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_zero_one_formula]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg τ]))
    exact (div_le_div_of_nonneg_right hφ_le (hden τ).le).trans (div_le_div_of_nonneg_left
      (by positivity) hC (le_add_of_nonneg_left
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ).le))
  exact ⟨fun τ ↦ ⟨hden τ, div_pos (gaussianPDFReal_pos 0 1 τ one_ne_zero) (hden τ),
    hasDerivAt_yzFacetSol (hden τ).ne'⟩, hlim, (hlim.eventually (eventually_lt_atBot 0)).exists⟩

/-- **Limit regime `C = ∞` (`z`-axis trajectory)**: the curve `τ ↦ (0, τ)` is a complete solution
of `yzFacetField` on `ℝ` with `0 ≤ 0` and strictly negative second coordinate for all `τ < 0`. -/
theorem hasDerivAt_yzFacetField_zAxis :
    (∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ (![0, s] : Fin 2 → ℝ)) (yzFacetField ![0, τ]) τ) ∧
    ∀ τ < (0 : ℝ), (![0, τ] : Fin 2 → ℝ) 1 < 0 :=
  ⟨fun τ ↦ hasDerivAt_pi.mpr fun
    | 0 => by simp only [Matrix.cons_val_zero, yzFacetField_apply_zero, neg_zero, zero_mul]
              exact hasDerivAt_const τ (0 : ℝ)
    | 1 => by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, yzFacetField_apply_one,
                neg_zero, zero_mul, zero_add]
              exact hasDerivAt_id' τ,
    fun _ hτ ↦ hτ⟩

private lemma eq_const_of_hasDerivAt_zero_all {f : ℝ → ℝ} (hf : ∀ s : ℝ, HasDerivAt f 0 s)
    (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) x y

/-- **Bernoulli uniqueness on the nonnegative quadrant**: a curve `w : ℝ → Fin 2 → ℝ` is a complete
solution of `yzFacetField` on `ℝ` with `0 ≤ w τ 0 ∧ 0 ≤ w τ 1` for all `τ : ℝ` if and only if
there exists a unique phase shift `τ₀ : ℝ` such that `∀ τ : ℝ, w τ = yzFacetSol 0 (τ + τ₀)`. -/
theorem complete_nonneg_solution_yzFacetField_iff {w : ℝ → Fin 2 → ℝ} :
    ((∀ τ : ℝ, HasDerivAt w (yzFacetField (w τ)) τ) ∧ (∀ τ : ℝ, 0 ≤ w τ 0 ∧ 0 ≤ w τ 1)) ↔
      ∃! τ₀ : ℝ, ∀ τ : ℝ, w τ = yzFacetSol 0 (τ + τ₀) := by
  constructor
  · rintro ⟨hw_deriv, hw_nn⟩
    have hwc (i : Fin 2) : ∀ s : ℝ, HasDerivAt (fun u ↦ w u i) (yzFacetField (w s) i) s :=
      fun s ↦ hasDerivAt_pi.mp (hw_deriv s) i
    have hw0_pos : ∀ τ : ℝ, 0 < w τ 0 := fun τ ↦
      lt_of_le_of_ne (hw_nn τ).1 fun hzero ↦ by
        have hw1c : Continuous (fun u ↦ w u 1) :=
          continuous_iff_continuousAt.mpr fun r ↦ (hwc 1 r).continuousAt
        have hw0_all : ∀ s : ℝ, w s 0 = 0 := fun s ↦ by
          have hs := eq_const_of_hasDerivAt_zero_all (fun u ↦ ((hwc 0 u).fun_mul
            (hw1c.integral_hasStrictDerivAt 0 u).hasDerivAt.exp).congr_deriv
              (by simp only [yzFacetField_apply_zero]; ring)) s τ
          rw [← hzero, zero_mul] at hs; exact (mul_eq_zero.mp hs).resolve_right (Real.exp_pos _).ne'
        have hw1_lin := eq_const_of_hasDerivAt_zero_all (fun u ↦ ((hwc 1 u).fun_sub
          (hasDerivAt_id' u)).congr_deriv (by simp only [yzFacetField_apply_one, hw0_all u]; ring))
          (-(w 0 1 + 1)) 0
        linarith [(hw_nn (-(w 0 1 + 1))).2]
    let τ₀ : ℝ := w 0 1 - w 0 0
    have hdiff_eq : ∀ τ : ℝ, w τ 1 = w τ 0 + (τ + τ₀) := fun τ ↦ by
      have hc := eq_const_of_hasDerivAt_zero_all (f := fun u ↦ (w u 1 - w u 0) - u)
        (fun u ↦ (((hwc 1 u).fun_sub (hwc 0 u)).fun_sub (hasDerivAt_id' u)).congr_deriv
          (by simp only [yzFacetField_apply_zero, yzFacetField_apply_one]; ring)) τ 0
      dsimp only [τ₀] at hc ⊢; linarith
    let u : ℝ → ℝ := fun s ↦ w (s - τ₀) 0
    have hu_pos : ∀ s : ℝ, 0 < u s := fun s ↦ hw0_pos (s - τ₀)
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (-u s * (u s + s)) s := fun s ↦ by
      refine ((hwc 0 (s - τ₀)).comp s ((hasDerivAt_id' s).sub_const τ₀)).congr_deriv ?_
      simp only [yzFacetField_apply_zero, mul_one, u]; rw [hdiff_eq (s - τ₀), sub_add_cancel]
    let H : ℝ → ℝ := fun s ↦ gaussianPDFReal 0 1 s / u s - cdf (gaussianReal 0 1) s
    have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
      refine (((hasDerivAt_stdGaussianPDF s).fun_div (hu_deriv s) (hu_pos s).ne').fun_sub
        (hasDerivAt_stdGaussianCDF s)).congr_deriv ?_
      rw [sub_eq_zero, div_eq_iff (pow_ne_zero 2 (hu_pos s).ne')]; ring
    let C : ℝ := H 0
    have hH_eq : ∀ s : ℝ, gaussianPDFReal 0 1 s / u s = cdf (gaussianReal 0 1) s + C := fun s ↦ by
      have hc := eq_const_of_hasDerivAt_zero_all hH_deriv s 0; dsimp only [H, C] at hc ⊢; linarith
    have hden_pos : ∀ s : ℝ, 0 < cdf (gaussianReal 0 1) s + C := fun s ↦ by
      rw [← hH_eq s]; exact div_pos (gaussianPDFReal_pos 0 1 s one_ne_zero) (hu_pos s)
    have hu_formula : ∀ s : ℝ, u s = gaussianPDFReal 0 1 s / (cdf (gaussianReal 0 1) s + C) :=
      fun s ↦ (eq_div_iff (hden_pos s).ne').mpr
        (by rw [mul_comm, ← (div_eq_iff (hu_pos s).ne').mp (hH_eq s)])
    have hC_nonneg : 0 ≤ C := by
      have hlim : Tendsto (fun s ↦ cdf (gaussianReal 0 1) s + C) atBot (𝓝 (0 + C)) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).add tendsto_const_nhds
      rw [zero_add] at hlim
      exact ge_of_tendsto hlim (Eventually.of_forall fun s ↦ (hden_pos s).le)
    have hC_zero : C = 0 := (eq_or_lt_of_le hC_nonneg).elim Eq.symm fun hC_pos ↦ by
      obtain ⟨-, -, ⟨s, hs_lt⟩⟩ := tendsto_yzFacetSol_one_atBot hC_pos
      have hws1 : w (s - τ₀) 1 = yzFacetSol C s 1 := by
        rw [hdiff_eq (s - τ₀), sub_add_cancel]
        change u s + s = yzFacetSol C s 1; rw [hu_formula s, yzFacetSol_apply_one]
      linarith [(hw_nn (s - τ₀)).2]
    refine ⟨τ₀, fun τ ↦ funext fun | 0 => ?_ | 1 => ?_, fun τ₁ hτ₁ ↦ ?_⟩
    · have hf := hu_formula (τ + τ₀); dsimp only [u] at hf
      rw [add_sub_cancel_right, hC_zero, add_zero] at hf; simp [hf]
    · have hf := hu_formula (τ + τ₀); dsimp only [u] at hf
      rw [add_sub_cancel_right, hC_zero, add_zero] at hf; simp [hdiff_eq τ, hf]
    · have h0 := hτ₁ 0; rw [zero_add] at h0
      simpa only [yzFacetSol_sub_one_zero, τ₀] using
        (congrArg (fun v : Fin 2 → ℝ ↦ v 1 - v 0) h0).symm
  · rintro ⟨τ₀, hτ₀, -⟩
    rw [funext hτ₀]
    exact ⟨fun τ ↦ by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_yzFacetSol_zero (τ + τ₀)).scomp τ ((hasDerivAt_id' τ).add_const τ₀),
      fun τ ↦ by
        dsimp only; rw [yzFacetSol_apply_zero, yzFacetSol_apply_one, add_zero]
        exact ⟨(div_pos (gaussianPDFReal_pos 0 1 (τ + τ₀) one_ne_zero)
          (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (τ + τ₀))).le,
          (gaussianPDFReal_div_cdf_add_pos (τ + τ₀)).le⟩⟩

/-! ## 3. Boundary Facets, `G_2` Exit, and Complete Boundary Solution Uniqueness -/

/-- The coordinate facet `F = {x ∈ ℝ³_{≥ 0} | x_0 = 0}` of the nonnegative orthant. -/
def xZeroFacet : Set (Fin 3 → ℝ) := {x ∈ nonnegOrthant3 | x 0 = 0}
theorem xZeroFacet_def : xZeroFacet = {x ∈ nonnegOrthant3 | x 0 = 0} := rfl
@[simp, grind =] theorem mem_xZeroFacet_iff {x : Fin 3 → ℝ} :
    x ∈ xZeroFacet ↔ x ∈ nonnegOrthant3 ∧ x 0 = 0 := Iff.rfl

/-- The invariant half-plane `G_1 = {x ∈ ℝ³ | x_0 = 0 ∧ 0 ≤ x_1}`. -/
def xZeroHalfSpace : Set (Fin 3 → ℝ) := {x | x 0 = 0 ∧ 0 ≤ x 1}
theorem xZeroHalfSpace_def : xZeroHalfSpace = {x | x 0 = 0 ∧ 0 ≤ x 1} := rfl
@[simp, grind =] theorem mem_xZeroHalfSpace_iff {x : Fin 3 → ℝ} :
    x ∈ xZeroHalfSpace ↔ x 0 = 0 ∧ 0 ≤ x 1 := Iff.rfl

/-- The intersection `G_1 ∩ ℝ³_{≥ 0}` coincides with the facet `F = xZeroFacet`. -/
theorem xZeroHalfSpace_inter_nonnegOrthant3 : xZeroHalfSpace ∩ nonnegOrthant3 = xZeroFacet := by
  ext x
  simp only [Set.mem_inter_iff, mem_xZeroHalfSpace_iff, mem_xZeroFacet_iff, mem_nonnegOrthant3_iff]
  exact ⟨fun ⟨⟨hx0, _⟩, hnn⟩ ↦ ⟨hnn, hx0⟩, fun ⟨hnn, hx0⟩ ↦ ⟨⟨hx0, hnn 1⟩, hnn⟩⟩

/-- The invariant half-plane `G_2 = {x ∈ ℝ³ | 0 ≤ x_0 ∧ x_1 = 0}`. -/
def yZeroHalfSpace : Set (Fin 3 → ℝ) := {x | 0 ≤ x 0 ∧ x 1 = 0}
theorem yZeroHalfSpace_def : yZeroHalfSpace = {x | 0 ≤ x 0 ∧ x 1 = 0} := rfl
@[simp, grind =] theorem mem_yZeroHalfSpace_iff {x : Fin 3 → ℝ} :
    x ∈ yZeroHalfSpace ↔ 0 ≤ x 0 ∧ x 1 = 0 := Iff.rfl

/-- Two-sided invariance of `xZeroHalfSpace` (`G_1`) along complete solutions of
`verticalHopfField κ`. -/
theorem mem_xZeroHalfSpace_of_complete_solution {κ : Fin 4 → ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    {t₀ : ℝ} (h₀ : γ t₀ ∈ xZeroHalfSpace) (t : ℝ) : γ t ∈ xZeroHalfSpace := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have ht₀ : t₀ ∈ Icc (min t₀ t) (max t₀ t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc (min t₀ t) (max t₀ t) := ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨(coord_zero_eq_zero_iff_forall_Icc hcont.continuousOn (fun s _ ↦ hγ s) ht₀).mp h₀.1 t ht,
    ?_⟩
  rw [coord_one_eq_mul_exp_integral hcont.continuousOn (fun s _ ↦ hγ s) ht₀ ht]
  exact mul_nonneg h₀.2 (Real.exp_pos _).le

/-- When all rate constants are positive, `boundaryCurve κ τ ∈ xZeroFacet` for all `τ : ℝ`. -/
theorem boundaryCurve_mem_xZeroFacet {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (τ : ℝ) :
    boundaryCurve κ τ ∈ xZeroFacet :=
  ⟨boundaryCurve_mem_nonnegOrthant3 hκ τ, boundaryCurve_apply_zero κ τ⟩

/-- Along any complete solution `γ` of `verticalHopfField κ` with `γ 0 ∈ yZeroHalfSpace`, `γ` stays
in `yZeroHalfSpace` for all `t : ℝ` and satisfies `γ t 0 + γ t 2 = γ 0 0 + γ 0 2 + 2 κ_4 t`. -/
theorem sum_coords_zero_two_of_yZeroHalfSpace {κ : Fin 4 → ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hγ0 : γ 0 ∈ yZeroHalfSpace) (t : ℝ) :
    γ t ∈ yZeroHalfSpace ∧ γ t 0 + γ t 2 = γ 0 0 + γ 0 2 + 2 * κ 3 * t := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hy0_all : ∀ s : ℝ, γ s ∈ yZeroHalfSpace := fun s ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc (min 0 s) (max 0 s) := ⟨min_le_left _ _, le_max_left _ _⟩
    have hs_mem : s ∈ Icc (min 0 s) (max 0 s) := ⟨min_le_right _ _, le_max_right _ _⟩
    refine ⟨?_, (coord_one_eq_zero_iff_forall_Icc hcont.continuousOn (fun u _ ↦ hγ u) h0_mem).mp
      hγ0.2 s hs_mem⟩
    rw [coord_zero_eq_mul_exp_integral hcont.continuousOn (fun u _ ↦ hγ u) h0_mem hs_mem]
    exact mul_nonneg hγ0.1 (Real.exp_pos _).le
  refine ⟨hy0_all t, ?_⟩
  have hconst := eq_const_of_hasDerivAt_zero_all (f := fun s ↦ γ s 0 + γ s 2 - 2 * κ 3 * s)
    (fun s ↦ by
      have hc := hasDerivAt_pi.mp (hγ s)
      have hlin : HasDerivAt (fun u ↦ 2 * κ 3 * u) (2 * κ 3) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * κ 3)
      refine (((hc 0).fun_add (hc 2)).fun_sub hlin).congr_deriv ?_
      simp only [verticalHopfField_apply_zero, verticalHopfField_apply_two, (hy0_all s).2]
      ring) t 0
  linarith

/-- **Backward-time exit from `G_2 ∩ ℝ³_{≥ 0}`**: under `∀ i, 0 < κ i`, for any complete solution
`γ` of `verticalHopfField κ` starting at `γ 0 ∈ yZeroHalfSpace ∩ nonnegOrthant3`, there exists a
strictly negative time `t < 0` with `γ t 2 < 0` (hence `γ t ∉ nonnegOrthant3`). -/
theorem exists_neg_time_coord_two_neg_of_yZeroHalfSpace {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hγ0 : γ 0 ∈ yZeroHalfSpace ∩ nonnegOrthant3) :
    ∃ t < 0, γ t 2 < 0 ∧ γ t ∉ nonnegOrthant3 := by
  have hκ3 := hκ 3
  let tstar : ℝ := -(γ 0 0 + γ 0 2 + 1) / (2 * κ 3)
  obtain ⟨hmem, hsum⟩ := sum_coords_zero_two_of_yZeroHalfSpace hγ hγ0.1 tstar
  have hval : 2 * κ 3 * tstar = -(γ 0 0 + γ 0 2 + 1) := by dsimp only [tstar]; field_simp [hκ3.ne']
  have hz_neg : γ tstar 2 < 0 := by linarith [hmem.1]
  exact ⟨tstar, div_neg_of_neg_of_pos (by linarith [hγ0.2 0, hγ0.2 2]) (by positivity), hz_neg,
    fun hnn ↦ (not_lt_of_ge (hnn 2)) hz_neg⟩

/-- No complete solution of `verticalHopfField κ` can remain in `yZeroHalfSpace ∩ nonnegOrthant3`
for all `t : ℝ` when `∀ i, 0 < κ i`. -/
theorem not_forall_mem_yZeroHalfSpace_inter_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t) :
    ¬ ∀ t : ℝ, γ t ∈ yZeroHalfSpace ∩ nonnegOrthant3 := fun hall ↦ by
  obtain ⟨t, -, -, hnot⟩ := exists_neg_time_coord_two_neg_of_yZeroHalfSpace hκ hγ (hall 0)
  exact hnot (hall t).2

private lemma xZeroFacet_of_complete_nonneg_zero {κ : Fin 4 → ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hnn : ∀ t : ℝ, γ t ∈ nonnegOrthant3) (hx0 : γ 0 0 = 0) (t : ℝ) : γ t ∈ xZeroFacet :=
  ⟨hnn t, (coord_zero_eq_zero_iff_forall_Icc (a := min 0 t) (b := max 0 t)
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt).continuousOn (fun s _ ↦ hγ s)
    ⟨min_le_left _ _, le_max_left _ _⟩).mp hx0 t ⟨min_le_right _ _, le_max_right _ _⟩⟩

private lemma frontier_of_complete_nonneg_zero {κ : Fin 4 → ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hnn : ∀ t : ℝ, γ t ∈ nonnegOrthant3) (hx0 : γ 0 0 = 0) (t : ℝ) :
    γ t ∈ frontier nonnegOrthant3 := by
  have hf := xZeroFacet_of_complete_nonneg_zero hγ hnn hx0 t
  rw [frontier_nonnegOrthant3]; exact ⟨hf.1, Or.inl hf.2⟩

private lemma eq_boundaryCurve_of_complete_xZeroFacet {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hfacet : ∀ t : ℝ, γ t ∈ xZeroFacet) :
    ∃ τ₀ : ℝ, ∀ t : ℝ, γ t = boundaryCurve κ (Real.sqrt (2 * κ 2 * κ 3) * t + τ₀) := by
  obtain ⟨ha_pos, hb_pos, hab, -, hκ2a⟩ := rescale_identities hκ
  have hκ2 : 0 < κ 2 := hκ 2
  set b : ℝ := Real.sqrt (2 * κ 2 * κ 3)
  set a : ℝ := Real.sqrt (2 * κ 3 / κ 2)
  let w : ℝ → Fin 2 → ℝ := fun τ ↦ ![a⁻¹ * γ (τ / b) 1, a⁻¹ * γ (τ / b) 2]
  have hw_nn : ∀ τ : ℝ, 0 ≤ w τ 0 ∧ 0 ≤ w τ 1 := fun τ ↦
    ⟨mul_nonneg (inv_nonneg.mpr ha_pos.le) ((hfacet (τ / b)).1 1),
      mul_nonneg (inv_nonneg.mpr ha_pos.le) ((hfacet (τ / b)).1 2)⟩
  have hw_deriv : ∀ τ : ℝ, HasDerivAt w (yzFacetField (w τ)) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun s ↦ s / b) b⁻¹ τ := by
      simpa only [div_eq_inv_mul, mul_one] using (hasDerivAt_id' τ).const_mul b⁻¹
    have hc := hasDerivAt_pi.mp (hγ (τ / b))
    have hx0 : γ (τ / b) 0 = 0 := (hfacet (τ / b)).2
    have hd0 : HasDerivAt (fun s ↦ w s 0) (yzFacetField (w τ) 0) τ := by
      refine (((hc 1).comp τ hlin).const_mul a⁻¹).congr_deriv ?_
      simp only [verticalHopfField_apply_one, hx0, mul_zero, zero_sub, yzFacetField_apply_zero, w,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hκ2a]; field_simp [ha_pos.ne', hκ2.ne']
    have hd1 : HasDerivAt (fun s ↦ w s 1) (yzFacetField (w τ) 1) τ := by
      refine (((hc 2).comp τ hlin).const_mul a⁻¹).congr_deriv ?_
      simp only [verticalHopfField_apply_two, hx0, mul_zero, sub_zero, yzFacetField_apply_one, w,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hab, ← hκ2a]; field_simp [ha_pos.ne', hκ2.ne']
    exact hasDerivAt_pi.mpr fun | 0 => hd0 | 1 => hd1
  obtain ⟨τ₀, hτ₀, -⟩ := complete_nonneg_solution_yzFacetField_iff.mp ⟨hw_deriv, hw_nn⟩
  refine ⟨τ₀, fun t ↦ funext fun
    | 0 => by simp [(hfacet t).2]
    | 1 => by
        have h0 := congrFun (hτ₀ (b * t)) 0
        simp only [w, mul_div_cancel_left₀ t hb_pos.ne', Matrix.cons_val_zero,
          yzFacetSol_apply_zero, add_zero] at h0
        rw [boundaryCurve_apply_one, ← h0, mul_inv_cancel_left₀ ha_pos.ne']
    | 2 => by
        have h1 := congrFun (hτ₀ (b * t)) 1
        simp only [w, mul_div_cancel_left₀ t hb_pos.ne', Matrix.cons_val_one, Matrix.cons_val_zero,
          yzFacetSol_apply_one, add_zero] at h1
        rw [boundaryCurve_apply_two, ← h1, mul_inv_cancel_left₀ ha_pos.ne']⟩

/-- **Complete boundary solution uniqueness on `∂ℝ³_{≥ 0}`**: under positive rate constants
`∀ i, 0 < κ i`, a curve `γ : ℝ → Fin 3 → ℝ` is a complete solution of `verticalHopfField κ`
lying entirely in `frontier nonnegOrthant3` if and only if there exists a unique phase shift
`τ₀ : ℝ` such that `γ t = boundaryCurve κ (√(2 κ_3 κ_4) * t + τ₀)` for all `t : ℝ`. -/
theorem unique_complete_solution_on_frontier_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {γ : ℝ → Fin 3 → ℝ} :
    ((∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t) ∧
      (∀ t : ℝ, γ t ∈ frontier nonnegOrthant3)) ↔
      ∃! τ₀ : ℝ, ∀ t : ℝ, γ t = boundaryCurve κ (Real.sqrt (2 * κ 2 * κ 3) * t + τ₀) := by
  constructor
  · rintro ⟨hγ_deriv, hγ_front⟩
    have hγ_nn : ∀ t : ℝ, γ t ∈ nonnegOrthant3 := fun t ↦ by
      have hf := hγ_front t; rw [frontier_nonnegOrthant3] at hf; exact hf.1
    have hf0 := hγ_front 0
    rw [frontier_nonnegOrthant3] at hf0
    rcases hf0.2 with hx0 | hy0 | hz0
    · obtain ⟨τ₀, hτ₀⟩ := eq_boundaryCurve_of_complete_xZeroFacet hκ hγ_deriv
        (xZeroFacet_of_complete_nonneg_zero hγ_deriv hγ_nn hx0)
      refine ⟨τ₀, hτ₀, fun τ₁ hτ₁ ↦ boundaryCurve_injective hκ ?_⟩
      simpa only [mul_zero, zero_add] using (hτ₁ 0).symm.trans (hτ₀ 0)
    · exfalso
      obtain ⟨t, -, -, hnot⟩ := exists_neg_time_coord_two_neg_of_yZeroHalfSpace hκ hγ_deriv
        ⟨⟨hγ_nn 0 0, hy0⟩, hγ_nn 0⟩
      exact hnot (hγ_nn t)
    · exfalso
      exact absurd hz0 (coord_two_pos_of_complete_nonnegOrthant3 (hκ 3) hγ_deriv hγ_nn 0).ne'
  · rintro ⟨τ₀, hτ₀, -⟩
    rw [funext hτ₀]
    exact ⟨fun t ↦ hasDerivAt_boundaryCurve_rescale hκ τ₀ t,
      fun _ ↦ boundaryCurve_mem_frontier_nonnegOrthant3 hκ _⟩

/-- Every complete solution `γ` of `verticalHopfField κ` on `frontier nonnegOrthant3` traces out
the exact image `Set.range (boundaryCurve κ)`. -/
theorem range_eq_range_boundaryCurve_of_complete_frontier {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {γ : ℝ → Fin 3 → ℝ} (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hγ_front : ∀ t : ℝ, γ t ∈ frontier nonnegOrthant3) :
    Set.range γ = Set.range (boundaryCurve κ) := by
  obtain ⟨τ₀, hτ₀, -⟩ :=
    (unique_complete_solution_on_frontier_nonnegOrthant3 hκ).mp ⟨hγ_deriv, hγ_front⟩
  have hb : Real.sqrt (2 * κ 2 * κ 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (hκ 2)) (hκ 3))).ne'
  ext p
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨_, (hτ₀ t).symm.trans ht⟩, fun ⟨τ, hτ⟩ ↦
    ⟨(τ - τ₀) / Real.sqrt (2 * κ 2 * κ 3), by rw [hτ₀, mul_div_cancel₀ _ hb, sub_add_cancel, hτ]⟩⟩

/-! ## 4. Critical Product Estimate, Closure Invariance, and Boundary-Intersection Engine -/

/-- Derivative formula for `s ↦ γ s 1 * γ s 2` along any trajectory of `verticalHopfField κ` at the
critical bifurcation parameter `κ 0 = κ 1 + κ 2`. -/
theorem hasDerivAt_mul_coords_one_two {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ (verticalHopfField κ (γ t)) t) :
    HasDerivAt (fun s ↦ γ s 1 * γ s 2)
      (-κ 2 * γ t 1 * γ t 2 * (γ t 0 + γ t 2) + γ t 1 * (2 * κ 3 - κ 2 * (γ t 1 * γ t 2))) t := by
  have hc := hasDerivAt_pi.mp hγ
  refine ((hc 1).fun_mul (hc 2)).congr_deriv ?_
  simp only [verticalHopfField_apply_one, verticalHopfField_apply_two, hcrit]; ring

/-- Logarithmic derivative formula `d/dt log(γ t 1 * γ t 2) = -κ_3 (x + z) + (2 κ_4 - κ_3 y z) / z`
for positive trajectories at criticality `κ 0 = κ 1 + κ 2`. -/
theorem hasDerivAt_log_mul_coords_one_two {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hpos : γ t ∈ posOrthant3) :
    HasDerivAt (fun s ↦ Real.log (γ s 1 * γ s 2))
      (-κ 2 * (γ t 0 + γ t 2) + (2 * κ 3 - κ 2 * (γ t 1 * γ t 2)) / γ t 2) t := by
  have hy := (hpos 1).ne'; have hz := (hpos 2).ne'
  refine ((hasDerivAt_mul_coords_one_two hcrit hγ).log (mul_ne_zero hy hz)).congr_deriv ?_
  field_simp [hy, hz]

/-- Strict negativity `d/dt (γ t 1 * γ t 2) < 0` whenever `γ t ∈ posOrthant3` and
`2 * κ 3 / κ 2 ≤ γ t 1 * γ t 2` at the critical parameter `κ 0 = κ 1 + κ 2`. -/
theorem deriv_mul_coords_one_two_neg {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (verticalHopfField κ (γ t)) t) (hpos : γ t ∈ posOrthant3)
    (hyz : 2 * κ 3 / κ 2 ≤ γ t 1 * γ t 2) :
    ∃ d < 0, HasDerivAt (fun s ↦ γ s 1 * γ s 2) d t := by
  refine ⟨_, ?_, hasDerivAt_mul_coords_one_two hcrit hγ⟩
  have hκ2 := hκ 2; have hx0 := hpos 0; have hx1 := hpos 1; have hx2 := hpos 2
  have hle : 2 * κ 3 ≤ γ t 1 * γ t 2 * κ 2 := (div_le_iff₀ hκ2).mp hyz
  have hpos1 : 0 < κ 2 * γ t 1 * γ t 2 * (γ t 0 + γ t 2) := by positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos hx1.le
    (show 2 * κ 3 - κ 2 * (γ t 1 * γ t 2) ≤ 0 by linarith)]

/-- **Periodic product bound**: at `κ 0 = κ 1 + κ 2` with `∀ i, 0 < κ i`, every `T`-periodic
(`0 < T`) solution `γ` of `verticalHopfField κ` in `posOrthant3` satisfies
`γ t 1 * γ t 2 < 2 * κ 3 / κ 2` for all `t : ℝ`. -/
theorem mul_coords_one_two_lt_of_periodic {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {γ : ℝ → Fin 3 → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T)
    (hγ : ∀ t : ℝ, γ t ∈ posOrthant3 ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t) (t₀ : ℝ) :
    γ t₀ 1 * γ t₀ 2 < 2 * κ 3 / κ 2 := by
  let f : ℝ → ℝ := fun s ↦ γ s 1 * γ s 2
  have hf_per : Function.Periodic f T := fun s ↦ by simp only [f, hper s]
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_mul_coords_one_two hcrit (hγ s).2).continuousAt
  obtain ⟨smax, hsmax_mem, hsmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc t₀ (t₀ + T))
    ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ hf_cont.continuousOn
  by_contra hnot_lt
  have hge_t₀ : 2 * κ 3 / κ 2 ≤ f t₀ := not_lt.mp hnot_lt
  have hge_smax : 2 * κ 3 / κ 2 ≤ f smax := hge_t₀.trans (hsmax ⟨le_rfl, by linarith⟩)
  by_cases hint : smax ∈ Ioo t₀ (t₀ + T)
  · obtain ⟨d, hd_neg, hd⟩ := deriv_mul_coords_one_two_neg hκ hcrit (hγ smax).2 (hγ smax).1 hge_smax
    exact hd_neg.ne ((hsmax.isLocalMax (Icc_mem_nhds hint.1 hint.2)).hasDerivAt_eq_zero hd)
  · have hmax_at_t₀ : f smax ≤ f t₀ := by
      rcases eq_or_lt_of_le hsmax_mem.1 with hleft | hgt
      · rw [← hleft]
      · rw [eq_of_le_of_not_lt hsmax_mem.2 (fun hlt ↦ hint ⟨hgt, hlt⟩), hf_per t₀]
    have hloc_t₀ : IsLocalMax f t₀ := Filter.eventually_of_mem
      (Ioo_mem_nhds (a := t₀ - T) (b := t₀ + T) (by linarith) (by linarith)) fun s hs ↦ by
        rcases le_or_gt t₀ s with hts | hst
        · exact (hsmax ⟨hts, hs.2.le⟩).trans hmax_at_t₀
        · rw [← hf_per s]; exact (hsmax ⟨by linarith [hs.1], by linarith [hst]⟩).trans hmax_at_t₀
    obtain ⟨d, hd_neg, hd⟩ := deriv_mul_coords_one_two_neg hκ hcrit (hγ t₀).2 (hγ t₀).1 hge_t₀
    exact hd_neg.ne (hloc_t₀.hasDerivAt_eq_zero hd)

/-- **Positive equilibrium product bound**: at `κ 0 = κ 1 + κ 2` with `∀ i, 0 < κ i`, every
positive equilibrium `x ∈ posOrthant3` of `verticalHopfField κ` satisfies
`x 1 * x 2 < 2 * κ 3 / κ 2`. -/
theorem mul_coords_one_two_lt_of_equilibrium {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx_pos : x ∈ posOrthant3)
    (hx_eq : verticalHopfField κ x = 0) :
    x 1 * x 2 < 2 * κ 3 / κ 2 :=
  mul_coords_one_two_lt_of_periodic hκ hcrit zero_lt_one (fun _ ↦ rfl)
    (fun t ↦ ⟨hx_pos, by rw [hx_eq]; exact hasDerivAt_const t x⟩) 0

private lemma mem_closure_along_forward_trajectory {v : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hv_an : AnalyticOnNhd ℝ v Set.univ) {S : Set (Fin 3 → ℝ)}
    (hS_inv : ∀ x ∈ S, ∃ σ : ℝ → Fin 3 → ℝ, σ 0 = x ∧ ∀ r : ℝ, σ r ∈ S ∧ HasDerivAt σ (v (σ r)) r)
    {w₀ : Fin 3 → ℝ} (hw₀ : w₀ ∈ closure S) {T : ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ0 : γ 0 = w₀) (hγ : ∀ t ∈ Ico 0 T, HasDerivAt γ (v (γ t)) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) : γ t ∈ closure S := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨V, ε, hε, Φ, hVo, h0V, -, hΦan, -, hγ_eq, -, huniq⟩ :=
    ODE.exists_analyticFlow_tube_of_trajectory_Icc isOpen_univ hv_an ht.1
      (fun s hs ↦ (hγ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun _ _ ↦ trivial) (fun s hs ↦ (hγ s (hsub hs)).hasDerivWithinAt)
  have hΦ_at : Φ (w₀, t) = γ t := hγ0 ▸ hγ_eq ⟨ht.1, le_rfl⟩
  have hf_cont : ContinuousAt (fun x : Fin 3 → ℝ ↦ Φ (x, t)) w₀ :=
    (hΦan (w₀, t) ⟨hγ0 ▸ h0V, ⟨by linarith [ht.1], by linarith⟩⟩).continuousAt.comp_of_eq
      (continuousAt_id.prodMk (continuousAt_const (y := t))) rfl
  rw [mem_closure_iff]
  intro W hW_open hγtW
  obtain ⟨U₀, hU₀_sub, hU₀_open, hw₀U₀⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (hVo.mem_nhds (hγ0 ▸ h0V))
      (hf_cont.preimage_mem_nhds (hW_open.mem_nhds (hΦ_at.symm ▸ hγtW))))
  obtain ⟨x, hxU₀, hxS⟩ := mem_closure_iff.mp hw₀ U₀ hU₀_open hw₀U₀
  obtain ⟨hxV, hxW⟩ := hU₀_sub hxU₀
  obtain ⟨σ, hσ0, hσ⟩ := hS_inv x hxS
  have hσ_eq : σ t = Φ (x, t) :=
    huniq x hxV t ⟨ht.1, by linarith⟩ σ
      (fun r _ ↦ (hσ r).2.continuousAt.continuousWithinAt) (fun _ _ ↦ trivial)
      (fun r _ ↦ (hσ r).2.hasDerivWithinAt) hσ0 ⟨ht.1, le_rfl⟩
  exact ⟨σ t, hσ_eq.symm ▸ hxW, (hσ t).1⟩

private lemma exists_forward_solution_mem_closure_aux {v : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hv_an : AnalyticOnNhd ℝ v Set.univ) (hv_cd : ContDiffOn ℝ 1 v Set.univ)
    {S : Set (Fin 3 → ℝ)} (hS_nn : closure S ⊆ nonnegOrthant3)
    (hS_inv : ∀ x ∈ S, ∃ σ : ℝ → Fin 3 → ℝ, σ 0 = x ∧ ∀ r : ℝ, σ r ∈ S ∧ HasDerivAt σ (v (σ r)) r)
    {B : ℝ} (hB : 0 ≤ B) (hv_sum : ∀ x ∈ closure S, v x 0 + v x 1 + v x 2 ≤ B)
    {w₀ : Fin 3 → ℝ} (hw₀ : w₀ ∈ closure S) :
    ∃ γ : ℝ → Fin 3 → ℝ,
      γ 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), γ t ∈ closure S ∧ HasDerivAt γ (v (γ t)) t := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_cd (Set.mem_univ w₀)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      let T : ℝ := sSup J
      have hT_pos : 0 < T :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 T ⊆ J := fun t ht ↦
        let ⟨s, hs, hts, _⟩ := hlub.exists_between ht.2; hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hγ_Ico : ∀ t ∈ Ico 0 T, HasDerivAt γ (v (γ t)) t := fun t ht ↦ (hγ_sol t (hIco_sub ht)).2
      have hγ_cl : ∀ t ∈ Ico 0 T, γ t ∈ closure S :=
        fun t ht ↦ mem_closure_along_forward_trajectory hv_an hS_inv hw₀ hγ0 hγ_Ico ht
      let R : ℝ := (w₀ 0 + w₀ 1 + w₀ 2) + B * T
      let K : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 ↦ Icc (0 : ℝ) R)
      have hγ_trap : ∀ t ∈ Ico 0 T, γ t ∈ K := fun t ht ↦ by
        have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
        let g : ℝ → ℝ := fun s ↦ (γ s 0 + γ s 1 + γ s 2) - B * s
        have hg_deriv : ∀ s ∈ Icc 0 t,
            HasDerivAt g ((v (γ s) 0 + v (γ s) 1 + v (γ s) 2) - B) s := fun s hs ↦ by
          have hc := hasDerivAt_pi.mp (hγ_Ico s (hsub hs))
          exact (((hc 0).fun_add (hc 1)).fun_add (hc 2)).fun_sub
            (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul B)
        have hgle : g t ≤ g 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs; exact (hg_deriv s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            linarith [hv_sum (γ s) (hγ_cl s (hsub (Ioo_subset_Icc_self hs)))])
          ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
        have hsum_le : γ t 0 + γ t 1 + γ t 2 ≤ R := by
          dsimp only [g, R] at hgle ⊢; rw [hγ0, mul_zero, sub_zero] at hgle
          linarith [mul_le_mul_of_nonneg_left ht.2.le hB]
        have hnn := hS_nn (hγ_cl t ht)
        have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
        exact fun i _ ↦ ⟨hnn i, by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
            linarith⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hescape hbdd K (isCompact_univ_pi fun _ ↦ isCompact_Icc) (subset_univ K))).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    exact fun t ht ↦ let ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t; hJ_ord.out h0J hs ⟨ht, hts.le⟩
  exact ⟨γ, hγ0, fun t ht ↦
    ⟨mem_closure_along_forward_trajectory hv_an hS_inv hw₀ hγ0
      (fun s hs ↦ (hγ_sol s (hIci_sub hs.1)).2) ⟨ht, lt_add_one t⟩,
      (hγ_sol t (hIci_sub ht)).2⟩⟩

private lemma hasDerivAt_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → E} {d : E} {t : ℝ} (h : HasDerivAt σ d (-t)) : HasDerivAt (fun s ↦ σ (-s)) (-d) t := by
  simpa only [Function.comp_def, neg_one_smul] using h.scomp t (hasDerivAt_id' t).neg

/-- **Closure complete-solution invariance**: if `M ⊆ posOrthant3` satisfies
`∀ x ∈ M, x 1 * x 2 ≤ 2 * κ 3 / κ 2` and every `x ∈ M` lies on a complete trajectory of
`verticalHopfField κ` in `M`, then under `∀ i, 0 < κ i`, every `w₀ ∈ closure M` admits a unique
complete trajectory `γ : ℝ → Fin 3 → ℝ` on `ℝ` with `γ 0 = w₀` and `γ t ∈ closure M` for all
`t : ℝ`. -/
theorem exists_complete_solution_mem_closure {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {M : Set (Fin 3 → ℝ)} (hM_pos : M ⊆ posOrthant3)
    (hM_prod : ∀ x ∈ M, x 1 * x 2 ≤ 2 * κ 3 / κ 2)
    (hM_inv : ∀ x ∈ M, ∃ γ : ℝ → Fin 3 → ℝ,
      γ 0 = x ∧ ∀ t : ℝ, γ t ∈ M ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t)
    {w₀ : Fin 3 → ℝ} (hw₀ : w₀ ∈ closure M) :
    ∃! γ : ℝ → Fin 3 → ℝ,
      γ 0 = w₀ ∧ ∀ t : ℝ, γ t ∈ closure M ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t := by
  have hκ2 := hκ 2; have hκ3 := hκ 3
  have hcl_nn : closure M ⊆ nonnegOrthant3 :=
    closure_posOrthant3_eq_nonnegOrthant3 ▸ closure_mono hM_pos
  have hcl_prod : ∀ x ∈ closure M, x 1 * x 2 ≤ 2 * κ 3 / κ 2 :=
    (isClosed_le ((continuous_apply 1).mul (continuous_apply 2))
      continuous_const).closure_subset_iff.mpr hM_prod
  have hv_cd : ContDiffOn ℝ 1 (verticalHopfField κ) Set.univ :=
    ((contDiff_verticalHopfField κ).of_le le_top).contDiffOn
  have hv_neg_an : AnalyticOnNhd ℝ (fun x ↦ -verticalHopfField κ x) Set.univ :=
    fun x hx ↦ (analyticOnNhd_verticalHopfField κ x hx).neg
  have hv_neg_cd : ContDiffOn ℝ 1 (fun x ↦ -verticalHopfField κ x) Set.univ :=
    (((contDiff_verticalHopfField κ).neg).of_le le_top).contDiffOn
  have hB : 0 ≤ 2 * κ 3 := by positivity
  obtain ⟨γPos, hγPos0, hγPos⟩ := exists_forward_solution_mem_closure_aux
    (analyticOnNhd_verticalHopfField κ) hv_cd hcl_nn hM_inv hB
    (fun x hx ↦ by
      rw [sum_verticalHopfField]; have hnn := hcl_nn hx
      linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * κ 2) (hnn 1)) (hnn 2)]) hw₀
  have hM_inv_neg : ∀ x ∈ M, ∃ σ : ℝ → Fin 3 → ℝ,
      σ 0 = x ∧ ∀ r : ℝ, σ r ∈ M ∧ HasDerivAt σ (-verticalHopfField κ (σ r)) r := fun x hx ↦ by
    obtain ⟨σ, hσ0, hσ⟩ := hM_inv x hx
    exact ⟨fun r ↦ σ (-r), by simpa only [neg_zero] using hσ0,
      fun r ↦ ⟨(hσ (-r)).1, hasDerivAt_comp_neg (hσ (-r)).2⟩⟩
  obtain ⟨γNeg, hγNeg0, hγNeg⟩ := exists_forward_solution_mem_closure_aux
    hv_neg_an hv_neg_cd hcl_nn hM_inv_neg hB
    (fun x hx ↦ by
      simp only [Pi.neg_apply, ← neg_add_rev]
      linarith [sum_verticalHopfField κ x, (le_div_iff₀ hκ2).mp (hcl_prod x hx)]) hw₀
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ if 0 ≤ t then γPos t else γNeg (-t)
  have hγ_pos : ∀ s : ℝ, 0 ≤ s → γ s = γPos s := fun s hs ↦ ite_eq_left hs
  have hγ_neg : ∀ s : ℝ, s < 0 → γ s = γNeg (-s) := fun s hs ↦ ite_eq_right (not_le.mpr hs)
  have hγ0 : γ 0 = w₀ := (hγ_pos 0 le_rfl).trans hγPos0
  have hγ_mem : ∀ t : ℝ, γ t ∈ closure M := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [hγ_pos t ht]; exact (hγPos t ht).1
    · rw [hγ_neg t ht]; exact (hγNeg (-t) (show 0 ≤ -t by linarith)).1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t := fun t ↦ by
    rcases lt_trichotomy 0 t with ht_pos | rfl | ht_neg
    · rw [hγ_pos t ht_pos.le]
      exact (hγPos t ht_pos.le).2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun s hs ↦ hγ_pos s hs.le)
    · have hd_pos : HasDerivWithinAt γ (verticalHopfField κ w₀) (Ici 0) 0 := by
        have hd := (hγPos 0 le_rfl).2.hasDerivWithinAt (s := Ici 0)
        rw [hγPos0] at hd; exact hd.congr (fun s hs ↦ hγ_pos s hs) (hγ_pos 0 le_rfl)
      have hd_neg : HasDerivWithinAt γ (verticalHopfField κ w₀) (Iic 0) 0 := by
        have hd0 : HasDerivAt (fun s : ℝ ↦ γNeg (-s)) (verticalHopfField κ w₀) 0 := by
          have hd := hasDerivAt_comp_neg (t := 0)
            (by simpa only [neg_zero] using (hγNeg 0 le_rfl).2)
          simpa only [neg_zero, hγNeg0, neg_neg] using hd
        refine hd0.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [hγ0, hγNeg0])
        rcases eq_or_lt_of_le hs with rfl | hslt
        · simp [hγ0, hγNeg0]
        · exact hγ_neg s hslt
      have hunion : Ici (0 : ℝ) ∪ Iic 0 = Set.univ := by ext s; simp
      have hd_all := hd_pos.union hd_neg
      rw [hunion, hasDerivWithinAt_univ, ← hγ0] at hd_all; exact hd_all
    · rw [hγ_neg t ht_neg]
      have hd : HasDerivAt (fun s : ℝ ↦ γNeg (-s)) (verticalHopfField κ (γNeg (-t))) t := by
        simpa only [neg_neg] using hasDerivAt_comp_neg (hγNeg (-t) (show 0 ≤ -t by linarith)).2
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds ht_neg) fun s hs ↦ hγ_neg s hs)
  refine ⟨γ, ⟨hγ0, fun t ↦ ⟨hγ_mem t, hγ_deriv t⟩⟩, fun δ ⟨hδ0, hδ⟩ ↦ funext fun t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_cd
      (fun s _ ↦ ⟨trivial, (hδ s).2.hasDerivWithinAt⟩)
      (fun s _ ↦ ⟨trivial, (hγ_deriv s).hasDerivWithinAt⟩) (hδ0.trans hγ0.symm) ht
  · simpa only [neg_neg] using ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_neg_cd
      (fun s _ ↦ ⟨trivial, (hasDerivAt_comp_neg (hδ (-s)).2).hasDerivWithinAt⟩)
      (fun s _ ↦ ⟨trivial, (hasDerivAt_comp_neg (hγ_deriv (-s))).hasDerivWithinAt⟩)
      (by simp [hδ0, hγ0]) (show 0 ≤ -t by linarith)

/-- **Boundary-intersection reduction theorem**: if `M ⊆ posOrthant3` satisfies
`∀ x ∈ M, x 1 * x 2 ≤ 2 * κ 3 / κ 2`, every `x ∈ M` lies on a complete trajectory of
`verticalHopfField κ` in `M`, and `(closure M ∩ xZeroFacet).Nonempty`, then under
`∀ i, 0 < κ i`, `closure M ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ)`. -/
theorem closure_inter_frontier_nonnegOrthant3_eq_range_boundaryCurve {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) {M : Set (Fin 3 → ℝ)} (hM_pos : M ⊆ posOrthant3)
    (hM_prod : ∀ x ∈ M, x 1 * x 2 ≤ 2 * κ 3 / κ 2)
    (hM_inv : ∀ x ∈ M, ∃ γ : ℝ → Fin 3 → ℝ,
      γ 0 = x ∧ ∀ t : ℝ, γ t ∈ M ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hM_facet : (closure M ∩ xZeroFacet).Nonempty) :
    closure M ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ) := by
  have hcl_nn : closure M ⊆ nonnegOrthant3 :=
    closure_posOrthant3_eq_nonnegOrthant3 ▸ closure_mono hM_pos
  apply Set.Subset.antisymm
  · rintro w₀ ⟨hw₀_cl, hw₀_front⟩
    obtain ⟨γ, ⟨hγ0, hγ⟩, -⟩ :=
      exists_complete_solution_mem_closure hκ hM_pos hM_prod hM_inv hw₀_cl
    have hγ_nn : ∀ t : ℝ, γ t ∈ nonnegOrthant3 := fun t ↦ hcl_nn (hγ t).1
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t := fun t ↦ (hγ t).2
    rw [frontier_nonnegOrthant3] at hw₀_front
    rcases hw₀_front.2 with hx0 | hy0 | hz0
    · rw [← range_eq_range_boundaryCurve_of_complete_frontier hκ hγ_deriv
        (frontier_of_complete_nonneg_zero hγ_deriv hγ_nn (hγ0 ▸ hx0)), ← hγ0]
      exact ⟨0, rfl⟩
    · obtain ⟨t, -, -, hnot⟩ := exists_neg_time_coord_two_neg_of_yZeroHalfSpace hκ hγ_deriv
        ⟨⟨hγ_nn 0 0, hγ0 ▸ hy0⟩, hγ_nn 0⟩
      exact (hnot (hγ_nn t)).elim
    · exact absurd (hγ0 ▸ hz0)
        (coord_two_pos_of_complete_nonnegOrthant3 (hκ 3) hγ_deriv hγ_nn 0).ne'
  · obtain ⟨w₀, hw₀_cl, hw₀_facet⟩ := hM_facet
    obtain ⟨γ, ⟨hγ0, hγ⟩, -⟩ :=
      exists_complete_solution_mem_closure hκ hM_pos hM_prod hM_inv hw₀_cl
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t := fun t ↦ (hγ t).2
    have hγ_front := frontier_of_complete_nonneg_zero hγ_deriv (fun t ↦ hcl_nn (hγ t).1)
      (hγ0 ▸ hw₀_facet.2)
    rw [← range_eq_range_boundaryCurve_of_complete_frontier hκ hγ_deriv hγ_front]
    rintro p ⟨t, rfl⟩; exact ⟨(hγ t).1, hγ_front t⟩

/-- **Boundary-intersection theorem for periodic-orbit surfaces**: at criticality
`κ 0 = κ 1 + κ 2` under `∀ i, 0 < κ i`, if `M ⊆ posOrthant3` is covered by `T`-periodic (`0 < T`)
trajectories of `verticalHopfField κ` in `M` (including constant equilibria with any `T > 0`) and
`(closure M ∩ xZeroFacet).Nonempty`, then
`closure M ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ)`. -/
theorem closure_inter_frontier_eq_range_boundaryCurve_of_periodic_surface {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2) {M : Set (Fin 3 → ℝ)}
    (hM_pos : M ⊆ posOrthant3)
    (hM_per : ∀ x ∈ M, ∃ γ : ℝ → Fin 3 → ℝ, ∃ T > 0,
      Function.Periodic γ T ∧ γ 0 = x ∧
        ∀ t : ℝ, γ t ∈ M ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t)
    (hM_facet : (closure M ∩ xZeroFacet).Nonempty) :
    closure M ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ) := by
  refine closure_inter_frontier_nonnegOrthant3_eq_range_boundaryCurve hκ hM_pos
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hM_facet
  · obtain ⟨γ, T, hT, hper, hγ0, hγ⟩ := hM_per x hx
    exact hγ0 ▸ (mul_coords_one_two_lt_of_periodic hκ hcrit hT hper
      (fun t ↦ ⟨hM_pos (hγ t).1, (hγ t).2⟩) 0).le
  · obtain ⟨γ, _, _, _, hγ0, hγ⟩ := hM_per x hx; exact ⟨γ, hγ0, hγ⟩

end Papers.arxiv_2210_06119
