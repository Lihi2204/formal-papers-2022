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

public import Papers.arxiv_2202_01835.DualityBridge
public import Papers.arxiv_2202_01835.EulerLagrangeLagrangian
public import Papers.arxiv_2202_01835.SphericalPhaseSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Particle-Number--Casimir Functional, Reduced Radial Action, and Stability Relation

This module formalizes the particle-number--Casimir functional `\mathcal{D}(f)` in both spherical
`(r, w, \beta)` coordinates and full six-dimensional `(x, v)` phase-space coordinates, the reduced
radial Lagrangian functional `\mathcal{L}(m)`, their exact equality on compactly supported
sub-horizon static profiles (with unconditional integrability), the dynamical lower bound
`\mathcal{L}(m(t)) \le \kappa \mathcal{D}(f(t))`, and the stability decomposition connecting
minimization of `\mathcal{L}` to minimization of `\mathcal{D}`, following Håkan Andréasson and
Markus Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov system: a
particle-number-Casimir approach* (arXiv:2202.01835). All results are proved under standard Lean
axioms.

## Main declarations

- **Functionals**: `reducedFunctionalL`, `casimirFunctionalD`, `casimirFunctionalD3D`.
- **3D-to-spherical coordinate identity**: `integrable_casimir3D_integrand_iff`,
  `casimirFunctionalD3D_eq_casimirFunctionalD_of_ae`, `casimirFunctionalD3D_eq_casimirFunctionalD`.
- **Pointwise fiber identity and inequality**: `exp_metricLambda_eq_sqrt_div`,
  `rpow_five_halves_div_sqrt_eq_sq_mul_exp_metricLambda`,
  `reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi`,
  `reducedLagrangian_le_casimirKappa_mul_functionalH`.
- **Compact-support integrability and equality**:
  `integrableOn_reducedLagrangian_of_compactSupport`, `integrableOn_casimirFiber_of_compactSupport`,
  `reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD_of_compactSupport`,
  `integrable_casimir3D_of_compactSupport`,
  `reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD3D_of_compactSupport`.
- **Dynamical lower bound and stability decomposition**:
  `reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD`, `casimirFunctionalD_sub_decomp`,
  `casimirFunctionalD_sub_inv_kappa_mul_reducedFunctionalL_nonneg`,
  `casimirFunctionalD_ge_of_reducedFunctionalL_ge`.
- **Non-vacuity witnesses**: `exists_compactSupport_casimir_equality_witness`,
  `exists_dynamical_casimir_bound_witness`.

## Source correspondence

- Section 1 (, , lines 103--123) and Section 3 (,
  line 386): `reducedFunctionalL`, `casimirFunctionalD`, `casimirFunctionalD3D`,
  `casimirFunctionalD3D_eq_casimirFunctionalD`.
- Section 6 (, Lemma `\ref{rowi}`(a), lines 1699--1744):
  `reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi`,
  `integrableOn_reducedLagrangian_of_compactSupport`, `integrableOn_casimirFiber_of_compactSupport`,
  `reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD_of_compactSupport`,
  `integrable_casimir3D_of_compactSupport`,
  `reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD3D_of_compactSupport`.
- Section 6 (Lemma `\ref{rowi}`(b), lines 1714--1764):
  `reducedLagrangian_le_casimirKappa_mul_functionalH`,
  `reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD`.
- Section 6 (, lines 1766--1785): `casimirFunctionalD_sub_decomp`,
  `casimirFunctionalD_sub_inv_kappa_mul_reducedFunctionalL_nonneg`,
  `casimirFunctionalD_ge_of_reducedFunctionalL_ge`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Reduced Lagrangian and Particle-Number--Casimir Functionals -/

section Functionals

/-- The reduced radial Lagrangian functional `\mathcal{L}(m) = \int_0^\infty L(r, m(r), m'(r))\,dr`.
-/
noncomputable def reducedFunctionalL (α σ : ℝ) (m : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), reducedLagrangian α σ r (m r) (deriv m r)

theorem reducedFunctionalL_def (α σ : ℝ) (m : ℝ → ℝ) :
    reducedFunctionalL α σ m =
      ∫ r in Set.Ioi (0 : ℝ), reducedLagrangian α σ r (m r) (deriv m r) := (rfl)

/-- The spherical-coordinate particle-number--Casimir functional
`\mathcal{D}(f) = 4 \pi^2 \int_0^\infty e^{\lambda(r)} H(f(r))\,dr`. -/
noncomputable def casimirFunctionalD (σ α : ℝ)
    (f : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure) (lam : ℝ → ℝ) : ℝ :=
  4 * Real.pi ^ 2 * ∫ r in Set.Ioi (0 : ℝ), Real.exp (lam r) * functionalH σ α (f r)

theorem casimirFunctionalD_def (σ α : ℝ)
    (f : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure) (lam : ℝ → ℝ) :
    casimirFunctionalD σ α f lam =
      4 * Real.pi ^ 2 * ∫ r in Set.Ioi (0 : ℝ), Real.exp (lam r) * functionalH σ α (f r) := (rfl)

/-- The six-dimensional phase-space particle-number--Casimir functional
`\mathcal{D}(f) = \int_{\mathbb{R}^3 \times \mathbb{R}^3} e^{\lambda(\|x\|)}
(\hat{\Phi}_{\mathbb{R}}(f(x, v)) - \alpha f(x, v))\,dx\,dv`. -/
noncomputable def casimirFunctionalD3D (σ α : ℝ)
    (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (lam : ℝ → ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    Real.exp (lam ‖p.1‖) * (polytropicLegendreReal σ (f3D p) - α * f3D p)

theorem casimirFunctionalD3D_def (σ α : ℝ)
    (f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (lam : ℝ → ℝ) :
    casimirFunctionalD3D σ α f3D lam =
      ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        Real.exp (lam ‖p.1‖) * (polytropicLegendreReal σ (f3D p) - α * f3D p) := (rfl)

/-- The reduced radial Lagrangian functional vanishes on the identically zero mass profile. -/
theorem reducedFunctionalL_zero {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    reducedFunctionalL α σ 0 = 0 := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  rw [reducedFunctionalL_def]
  have hzero : (fun r : ℝ ↦ reducedLagrangian α σ r ((0 : ℝ → ℝ) r) (deriv (0 : ℝ → ℝ) r)) =
      fun _ ↦ 0 := by
    ext r
    rw [reducedLagrangian_def, show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, deriv_const, mul_zero,
      mul_zero, zero_div, polytropicCalG_def, cutoffCalG_zero hG, mul_zero]
  rw [hzero, integral_zero]

/-- The spherical particle-number--Casimir functional vanishes on the zero distribution. -/
theorem casimirFunctionalD_zero {σ : ℝ} (hσ : 0 < σ) (α : ℝ) (lam : ℝ → ℝ) :
    casimirFunctionalD σ α 0 lam = 0 := by
  rw [casimirFunctionalD_def]
  simp [functionalH_zero hσ]

/-- The 3D phase-space particle-number--Casimir functional vanishes on the zero distribution. -/
theorem casimirFunctionalD3D_zero {σ : ℝ} (hσ : 0 < σ) (α : ℝ) (lam : ℝ → ℝ) :
    casimirFunctionalD3D σ α 0 lam = 0 := by
  rw [casimirFunctionalD3D_def]
  simp [polytropicLegendreReal_zero hσ]

end Functionals

/-! ### Part 2: 3D-to-Spherical Coordinate Identity for `\mathcal{D}` -/

section CoordinateIdentity

private lemma ae_fst_ne_zero_phaseSpace :
    ∀ᵐ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), z.1 ≠ 0 := by
  have hx : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, Classical.not_not]
    exact measure_singleton (0 : EuclideanSpace ℝ (Fin 3))
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae hx

/-- Integrability of the 3D phase-space Casimir integrand on `\mathbb{R}^3 \times \mathbb{R}^3` is
equivalent to integrability of the spherical `(r, w, \beta)` integrand on
`(0, \infty) \times \mathbb{R} \times [0, \infty)`. -/
theorem integrable_casimir3D_integrand_iff {σ α : ℝ} {g : ℝ → ℝ × ℝ → ℝ}
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {lam : ℝ → ℝ}
    (hf_symm : ∀ x v, x ≠ 0 → f3D (x, v) = g ‖x‖ (radialMomentum x v, angMomentumSq x v))
    (hmeas : AEStronglyMeasurable
      (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (lam q.1) * (polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (lam ‖p.1‖) * (polytropicLegendreReal σ (f3D p) - α * f3D p)) volume ↔
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (lam q.1) * (polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure) := by
  have hae : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (lam ‖p.1‖) * (polytropicLegendreReal σ (f3D p) - α * f3D p)) =ᵐ[volume]
      fun p ↦ Real.exp (lam ‖p.1‖) *
        (polytropicLegendreReal σ (g ‖p.1‖ (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)) -
          α * g ‖p.1‖ (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)) :=
    ae_fst_ne_zero_phaseSpace.mono fun p hp ↦ by dsimp only; rw [hf_symm p.1 p.2 hp]
  rw [integrable_congr hae]
  exact integrable_phaseSpace_coords_iff
    (K := fun r w β ↦ Real.exp (lam r) * (polytropicLegendreReal σ (g r (w, β)) - α * g r (w, β)))
    hmeas

/-- Equality of the 3D and spherical particle-number--Casimir functionals for any spherically
symmetric 3D distribution whose radial fibers agree almost everywhere with `f r \in \Xi_r`. -/
theorem casimirFunctionalD3D_eq_casimirFunctionalD_of_ae {σ α : ℝ}
    {f : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure} {g : ℝ → ℝ × ℝ → ℝ}
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {lam : ℝ → ℝ}
    (hf_symm : ∀ x v, x ≠ 0 → f3D (x, v) = g ‖x‖ (radialMomentum x v, angMomentumSq x v))
    (hf_mem : ∀ r > 0, f r ∈ xiSet σ r)
    (hfg_ae : ∀ r > 0, (f r : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure] g r)
    (hint : Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (lam q.1) * (polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure)) :
    casimirFunctionalD3D σ α f3D lam = casimirFunctionalD σ α f lam := by
  rw [casimirFunctionalD3D_def, casimirFunctionalD_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (lam ‖p.1‖) * (polytropicLegendreReal σ (f3D p) - α * f3D p)) =ᵐ[volume]
      fun p ↦ Real.exp (lam ‖p.1‖) *
        (polytropicLegendreReal σ (g ‖p.1‖ (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)) -
          α * g ‖p.1‖ (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)) :=
    ae_fst_ne_zero_phaseSpace.mono fun p hp ↦ by dsimp only; rw [hf_symm p.1 p.2 hp]
  rw [integral_congr_ae hae,
    integral_phaseSpace_coords
      (K := fun r w β ↦ Real.exp (lam r) * (polytropicLegendreReal σ (g r (w, β)) - α * g r (w, β)))
      hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [integral_const_mul, functionalH_eq_integral_of_mem_xiSet α (hf_mem r hr)]
  congr 1
  refine integral_congr_ae ((hfg_ae r hr).symm.mono fun p hp ↦ ?_)
  dsimp only; rw [hp]

/-- Equality of the 3D and spherical particle-number--Casimir functionals for a spherically
symmetric distribution `f3D (x, v) = f \|x\| (w, \beta)` with fibers `f r \in \Xi_r`. -/
theorem casimirFunctionalD3D_eq_casimirFunctionalD {σ α : ℝ}
    {f : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure}
    {f3D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {lam : ℝ → ℝ}
    (hf_symm : ∀ x v, x ≠ 0 → f3D (x, v) = f ‖x‖ (radialMomentum x v, angMomentumSq x v))
    (hf_mem : ∀ r > 0, f r ∈ xiSet σ r)
    (hint : Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (lam q.1) * (polytropicLegendreReal σ (f q.1 q.2) - α * f q.1 q.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure)) :
    casimirFunctionalD3D σ α f3D lam = casimirFunctionalD σ α f lam :=
  casimirFunctionalD3D_eq_casimirFunctionalD_of_ae hf_symm hf_mem (fun _ _ ↦ EventuallyEq.rfl) hint

end CoordinateIdentity

/-! ### Part 3: Pointwise Radial Fiber Identity and Inequality -/

section PointwiseFiber

/-- Metric-factor identity `e^{\lambda(r)} = \sqrt{r / (r - 2 m(r))}` for `r > 0` and
`2 m(r) / r < 1`. -/
theorem exp_metricLambda_eq_sqrt_div {m : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hcomp : compactnessRatio m r < 1) :
    Real.exp (metricLambda m r) = Real.sqrt (r / (r - 2 * m r)) := by
  have hsub : 0 < r - 2 * m r := by
    have hlt : 2 * m r / r < 1 := by rwa [compactnessRatio_eq_div] at hcomp
    linarith [(div_lt_one hr).1 hlt]
  have hsq : Real.exp (metricLambda m r) ^ 2 = r / (r - 2 * m r) := by
    rw [sq, ← Real.exp_add, ← two_mul, exp_two_mul_metricLambda hcomp, compactnessRatio_eq_div]
    field_simp [hr.ne', hsub.ne']
  rw [← Real.sqrt_sq (Real.exp_nonneg _), hsq]

/-- Geometric prefactor identity `r^{5/2} / \sqrt{r - 2 m(r)} = r^2 e^{\lambda(r)}` for `r > 0`
and `2 m(r) / r < 1`. -/
theorem rpow_five_halves_div_sqrt_eq_sq_mul_exp_metricLambda {m : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hcomp : compactnessRatio m r < 1) :
    r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * m r) = r ^ 2 * Real.exp (metricLambda m r) := by
  have hr52 : r ^ (5 / 2 : ℝ) = Real.sqrt r * r ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1; norm_num
  rw [exp_metricLambda_eq_sqrt_div hr hcomp, Real.sqrt_div hr.le, hr52]
  ring

private lemma reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG {α σ r : ℝ} {ρ : ℝ → ℝ}
    (hr : 0 < r) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r) =
      r ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
        polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r) := by
  rw [reducedLagrangian_def, rpow_five_halves_div_sqrt_eq_sq_mul_exp_metricLambda hr hcomp,
    (hasDerivAt_massFunction hρ_cont hr).deriv]
  congr 2
  field_simp [hr.ne']

/-- Pointwise radial fiber identity relating the reduced Lagrangian density `L(r, m(r), m'(r))` to
the Casimir fiber energy `H(\chi(\cdot, \cdot; r, \rho(r)))` at any sub-horizon radius `r > 0` with
`\rho(r) \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi {α σ r : ℝ}
    {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_mem : ρ r ∈ Set.Icc 0 (etaThreshold α σ))
    (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r) =
      casimirKappa σ *
        (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
          functionalH σ α (variationalChi σ α r (ρ r))) := by
  rw [reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG hr hρ_cont hcomp,
    ← mul_polytropicCalG_eq_functionalH_variationalChi hα hσ hr hρ_mem]
  have hσ1 : σ + 1 ≠ 0 := by linarith
  have hkap : 16 * Real.pi ^ 2 * casimirKappa σ = σ + 1 := sixteen_pi_sq_mul_casimirKappa σ
  have hfac : casimirKappa σ * (4 * Real.pi ^ 2) * (4 * r ^ 2 / (σ + 1)) = r ^ 2 := by
    calc
      casimirKappa σ * (4 * Real.pi ^ 2) * (4 * r ^ 2 / (σ + 1)) =
        (16 * Real.pi ^ 2 * casimirKappa σ) * r ^ 2 / (σ + 1) := by ring
      _ = (σ + 1) * r ^ 2 / (σ + 1) := by rw [hkap]
      _ = r ^ 2 := mul_div_cancel_left₀ _ hσ1
  calc
    r ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
        polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r) =
      (casimirKappa σ * (4 * Real.pi ^ 2) * (4 * r ^ 2 / (σ + 1))) *
        Real.exp (metricLambda (massFunction ρ) r) *
          polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r) := by rw [hfac]
    _ = casimirKappa σ *
          (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
            ((4 * r ^ 2 / (σ + 1)) * polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r))) := by
      ring

/-- Pointwise radial fiber inequality `L(r, m(r), m'(r)) \le 4 \pi^2 \kappa e^{\lambda(r)} H(\chi)`
for any admissible fiber distribution `\chi \in \Xi_r` realizing energy density `\rho(r)`. -/
theorem reducedLagrangian_le_casimirKappa_mul_functionalH {α σ r : ℝ}
    {ρ : ℝ → ℝ} {χ : Lp ℝ (lpExp σ) phaseFiberMeasure}
    (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_mem : ρ r ∈ Set.Icc 0 (etaThreshold α σ))
    (hcomp : compactnessRatio (massFunction ρ) r < 1)
    (hχ_mem : χ ∈ xiSet σ r) (hχ_rho : energyDensity r χ = ρ r) :
    reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r) ≤
      casimirKappa σ *
        (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r) * functionalH σ α χ) := by
  rw [reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi
    hα hσ hr hρ_cont hρ_mem hcomp]
  have hχ_c : χ ∈ xiConstraintSet σ r (ρ r) :=
    mem_xiConstraintSet_iff.2
      ⟨hχ_mem, (energyDensity_eq_iff_functionalF_eq_zero σ hr (ρ r) χ).1 hχ_rho⟩
  have hH_le : functionalH σ α (variationalChi σ α r (ρ r)) ≤ functionalH σ α χ :=
    isMinOn_iff.1 (isMinOn_variationalChi hσ hr α hρ_mem.1) χ hχ_c
  have hpre : 0 ≤ casimirKappa σ * (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r)) :=
    mul_nonneg (casimirKappa_pos (by linarith)).le (by positivity)
  calc
    casimirKappa σ *
        (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
          functionalH σ α (variationalChi σ α r (ρ r))) =
      (casimirKappa σ * (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r))) *
        functionalH σ α (variationalChi σ α r (ρ r)) := by ring
    _ ≤ (casimirKappa σ * (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r))) *
        functionalH σ α χ := mul_le_mul_of_nonneg_left hH_le hpre
    _ = casimirKappa σ *
          (4 * Real.pi ^ 2 * Real.exp (metricLambda (massFunction ρ) r) * functionalH σ α χ) := by
      ring

end PointwiseFiber

/-! ### Part 4: Unconditional Integrability and Compact-Support Equality -/

section CompactSupportEquality

private lemma rho_mem_Icc_of_compactSupport {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ)
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0) {r : ℝ} (hr : 0 ≤ r) :
    ρ r ∈ Set.Icc 0 (etaThreshold α σ) := by
  rcases le_or_gt r Rstar with hle | hgt
  · exact hρ_bd r ⟨hr, hle⟩
  · rw [hρ_zero r hgt.le]
    exact ⟨le_rfl, (etaThreshold_pos hα hσ).le⟩

private lemma compactnessRatio_lt_one_Ici_of_compactSupport {Rstar : ℝ} {ρ : ℝ → ℝ}
    (hR : 0 < Rstar) (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    ∀ r ∈ Set.Ici (0 : ℝ), compactnessRatio (massFunction ρ) r < 1 := by
  intro r (hr : 0 ≤ r)
  rcases le_or_gt r Rstar with hle | hgt
  · exact hcomp r ⟨hr, hle⟩
  · have hR_lt : 2 * massFunction ρ Rstar < Rstar := by
      have h := hcomp Rstar ⟨hR.le, le_rfl⟩
      rw [compactnessRatio_eq_div] at h
      exact (div_lt_one hR).1 h
    rw [compactnessRatio_eq_div, massFunction_eq_of_ge hR.le hρ_cont hρ_zero hgt.le]
    exact (div_lt_one (hR.trans hgt)).2 (hR_lt.trans hgt)

/-- Unconditional integrability of the reduced radial Lagrangian integrand on `(0, \infty)` for any
compactly supported sub-horizon continuous density profile. -/
theorem integrableOn_reducedLagrangian_of_compactSupport {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    IntegrableOn
      (fun r ↦ reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r))
      (Set.Ioi 0) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hcomp_all := compactnessRatio_lt_one_Ici_of_compactSupport hR hρ_cont hρ_zero hcomp
  let g : ℝ → ℝ := fun r ↦
    r ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
      polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r)
  have hlam_cont : ContinuousOn (fun r ↦ Real.exp (metricLambda (massFunction ρ) r))
      (Set.Icc 0 Rstar) :=
    Real.continuous_exp.comp_continuousOn
      ((contDiffOn_metricLambda hρ_cont hcomp_all).continuousOn.mono Icc_subset_Ici_self)
  have hcalG_cont : ContinuousOn
      (fun r ↦ polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r)) (Set.Icc 0 Rstar) := by
    rw [polytropicCalG_def]
    refine (contDiffOn_cutoffCalG_Ici hG).continuousOn.comp
      (continuousOn_const.mul (hρ_cont.mono Icc_subset_Ici_self)) fun r hr ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) (hρ_bd r hr).1
  have hg_cont : ContinuousOn g (Set.Icc 0 Rstar) :=
    ((continuousOn_pow 2).mul hlam_cont).mul hcalG_cont
  have hint_head : IntegrableOn
      (fun r ↦ reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r))
      (Set.Ioc 0 Rstar) := by
    refine (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro r hr
    exact (reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG hr.1 hρ_cont
      (hcomp_all r hr.1.le)).symm
  have hint_tail : IntegrableOn
      (fun r ↦ reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r))
      (Set.Ioi Rstar) := by
    refine integrableOn_zero.congr_fun (fun r (hr : Rstar < r) ↦ ?_) measurableSet_Ioi
    rw [reducedLagrangian_def, (hasDerivAt_massFunction hρ_cont (hR.trans hr)).deriv,
      hρ_zero r hr.le, mul_zero, mul_zero, zero_div, polytropicCalG_def, cutoffCalG_zero hG,
      mul_zero]
  exact Ioc_union_Ioi_eq_Ioi hR.le ▸ hint_head.union hint_tail

/-- Unconditional integrability of the spherical Casimir radial fiber integrand on `(0, \infty)` for
any compactly supported sub-horizon continuous density profile. -/
theorem integrableOn_casimirFiber_of_compactSupport {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    IntegrableOn
      (fun r ↦ Real.exp (metricLambda (massFunction ρ) r) *
        functionalH σ α (variationalChi σ α r (ρ r)))
      (Set.Ioi 0) := by
  have hcomp_all := compactnessRatio_lt_one_Ici_of_compactSupport hR hρ_cont hρ_zero hcomp
  have hintL := integrableOn_reducedLagrangian_of_compactSupport
    hα hσ hR hρ_cont hρ_bd hρ_zero hcomp
  set c : ℝ := casimirKappa σ * (4 * Real.pi ^ 2)
  have hc : c ≠ 0 := (mul_pos (casimirKappa_pos (by linarith)) (by positivity)).ne'
  refine IntegrableOn.congr_fun (hintL.const_mul c⁻¹) (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  have hpt := reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi hα hσ hr hρ_cont
    (rho_mem_Icc_of_compactSupport hα hσ hρ_bd hρ_zero hr.le) (hcomp_all r hr.le)
  have hrew : reducedLagrangian α σ r (massFunction ρ r) (deriv (massFunction ρ) r) =
      c * (Real.exp (metricLambda (massFunction ρ) r) *
        functionalH σ α (variationalChi σ α r (ρ r))) := by
    rw [hpt]; dsimp only [c]; ring
  rw [hrew, inv_mul_cancel_left₀ hc]

/-- Exact equality `\mathcal{L}(m) = \kappa \mathcal{D}(f)` in spherical fiber form for any
compactly supported sub-horizon continuous density profile realized by `variationalChi`. -/
theorem reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD_of_compactSupport
    {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    reducedFunctionalL α σ (massFunction ρ) =
      casimirKappa σ *
        casimirFunctionalD σ α (fun r ↦ variationalChi σ α r (ρ r))
          (metricLambda (massFunction ρ)) := by
  have hcomp_all := compactnessRatio_lt_one_Ici_of_compactSupport hR hρ_cont hρ_zero hcomp
  rw [reducedFunctionalL_def, casimirFunctionalD_def, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi hα hσ hr hρ_cont
    (rho_mem_Icc_of_compactSupport hα hσ hρ_bd hρ_zero hr.le) (hcomp_all r hr.le)]
  ring

private lemma integrable_casimirProduct_chiStar_of_compactSupport {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (metricLambda (massFunction ρ) q.1) *
          (polytropicLegendreReal σ
            (chiStar σ α q.1
              (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ q.1))) q.2) -
            α * chiStar σ α q.1
              (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ q.1))) q.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure) := by
  let g : ℝ → ℝ × ℝ → ℝ := fun r p ↦
    chiStar σ α r (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ r))) p
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hcomp_all := compactnessRatio_lt_one_Ici_of_compactSupport hR hρ_cont hρ_zero hcomp
  let μ : Measure (ℝ × (ℝ × ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod phaseFiberMeasure
  let K : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    Real.exp (metricLambda (massFunction ρ) q.1) *
      (polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2)
  change Integrable K μ
  have hmeas_K : AEStronglyMeasurable K μ := by
    let ρ0 : ℝ → ℝ := fun r ↦ max (ρ (max r 0)) 0
    have hρ0_cont : Continuous ρ0 :=
      (hρ_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0).max
        continuous_const
    let ε0 : ℝ → ℝ := fun r ↦ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ0 r))
    have hε0_cont : Continuous ε0 := by
      have harg : Continuous (fun r ↦ -(4 * Real.pi * casimirKappa σ * ρ0 r)) :=
        (continuous_const.mul hρ0_cont).neg
      have hmem : ∀ r, -(4 * Real.pi * casimirKappa σ * ρ0 r) ∈ Set.Iic 0 := fun r ↦
        neg_nonpos.2 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
          (casimirKappa_pos (by linarith)).le) (le_max_right _ _))
      have heq : ε0 = fun r ↦
          cutoffDerivInv α (polytropicG α σ) (-(4 * Real.pi * casimirKappa σ * ρ0 r)) :=
        funext fun r ↦ congrFun (polytropicGDerivInv_def α σ) _
      rw [heq]
      exact (continuousOn_cutoffDerivInv hG).comp_continuous harg hmem
    let lam0 : ℝ → ℝ := fun r ↦ metricLambda (massFunction ρ) (max r 0)
    have hlam0_cont : Continuous lam0 :=
      (contDiffOn_metricLambda hρ_cont hcomp_all).continuousOn.comp_continuous
        (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
    have hpw_meas : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ particleWeight q.1 q.2) := by
      have heq : (fun q : ℝ × (ℝ × ℝ) ↦ particleWeight q.1 q.2) =
          fun q ↦ Real.sqrt (1 + q.2.1 ^ 2 + q.2.2 / q.1 ^ 2) :=
        funext fun q ↦ particleWeight_def q.1 q.2
      rw [heq]
      exact Real.continuous_sqrt.measurable.comp
        ((measurable_const.add (measurable_snd.fst.pow_const 2)).add
          (measurable_snd.snd.div (measurable_fst.pow_const 2)))
    let g0 : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ polytropicPhi σ (α - ε0 q.1 * particleWeight q.1 q.2)
    have hg0_meas : Measurable g0 :=
      (continuous_polytropicPhi hσ).measurable.comp
        (measurable_const.sub ((hε0_cont.measurable.comp measurable_fst).mul hpw_meas))
    have hleg_cont : Continuous (fun u : ℝ ↦ polytropicLegendreReal σ (max u 0)) := by
      have heq : (fun u : ℝ ↦ polytropicLegendreReal σ (max u 0)) =
          fun u ↦ (σ / (σ + 1)) * max u 0 ^ (1 + 1 / σ) :=
        funext fun u ↦ polytropicLegendreReal_def σ (max u 0)
      rw [heq]
      exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
        fun _ ↦ Or.inr (by positivity))
    let K0 : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      Real.exp (lam0 q.1) * (polytropicLegendreReal σ (max (g0 q) 0) - α * g0 q)
    have hK0_meas : Measurable K0 :=
      (Real.continuous_exp.comp hlam0_cont).measurable.comp measurable_fst |>.mul
        ((hleg_cont.measurable.comp hg0_meas).sub (measurable_const.mul hg0_meas))
    refine hK0_meas.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with q (hq1 : 0 < q.1)
    have hρ_nn : 0 ≤ ρ q.1 := (rho_mem_Icc_of_compactSupport hα hσ hρ_bd hρ_zero hq1.le).1
    have hρ0_eq : ρ0 q.1 = ρ q.1 := by dsimp only [ρ0]; rw [max_eq_left hq1.le, max_eq_left hρ_nn]
    have hg0_eq : g0 q = g q.1 q.2 := by
      dsimp only [g0, g, ε0]; rw [chiStar_def, hρ0_eq]
    have hg_nn : 0 ≤ g q.1 q.2 := by
      dsimp only [g]; rw [chiStar_def]; exact polytropicPhi_nonneg _ _
    dsimp only [K0, K, lam0]
    rw [max_eq_left hq1.le, hg0_eq, max_eq_left hg_nn]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp_continuousOn
      ((contDiffOn_metricLambda hρ_cont hcomp_all).continuousOn.mono
        (Icc_subset_Ici_self : Set.Icc (0 : ℝ) Rstar ⊆ Set.Ici 0)))
  set B_exp : ℝ := max C 0
  set B_val : ℝ := polytropicLegendreReal σ (polytropicPhi σ α) + α * polytropicPhi σ α
  set M : ℝ := B_exp * B_val
  let S : Set (ℝ × (ℝ × ℝ)) :=
    Set.Ioc 0 Rstar ×ˢ (Set.Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ Set.Icc 0 (3 * Rstar ^ 2))
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hS_lt_top : μ S < ⊤ := by
    dsimp only [μ, S]
    rw [Measure.prod_prod, phaseFiberMeasure_def, Measure.prod_prod]
    exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top)
      (ENNReal.mul_lt_top measure_Icc_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top))
  have hdom : Integrable (S.indicator (fun _ : ℝ × (ℝ × ℝ) ↦ M)) μ :=
    (integrable_indicator_iff hS_meas).2 (integrableOn_const hS_lt_top.ne)
  refine hdom.mono' hmeas_K ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae ae_snd_nonneg_phaseFiberMeasure] with q (hq1 : 0 < q.1)
      (hqβ : 0 ≤ q.2.2)
  have hρ_q := rho_mem_Icc_of_compactSupport hα hσ hρ_bd hρ_zero hq1.le
  have hε_mem := polytropicGDerivInv_neg_density_mem_Icc hα hσ hρ_q
  have hε_pos : 0 < polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ q.1)) :=
    lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) hε_mem.1
  by_cases hqS : q ∈ S
  · rw [Set.indicator_of_mem hqS]
    have hq_Icc : q.1 ∈ Set.Icc 0 Rstar := ⟨hq1.le, hqS.1.2⟩
    have hexp_le : Real.exp (metricLambda (massFunction ρ) q.1) ≤ B_exp := by
      have h1 := hC q.1 hq_Icc
      dsimp only [Function.comp_apply] at h1
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h1
      exact h1.trans (le_max_left C 0)
    have hg_nn : 0 ≤ g q.1 q.2 := by
      dsimp only [g]; rw [chiStar_def]; exact polytropicPhi_nonneg _ _
    have hg_le : g q.1 q.2 ≤ polytropicPhi σ α := by
      dsimp only [g]; rw [chiStar_def]
      exact polytropicPhi_mono hσ.le
        (sub_le_self α (mul_nonneg hε_pos.le (particleWeight_nonneg _ _)))
    have hleg_le : polytropicLegendreReal σ (g q.1 q.2) ≤
        polytropicLegendreReal σ (polytropicPhi σ α) := by
      rw [polytropicLegendreReal_def, polytropicLegendreReal_def]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg_nn hg_le (by positivity))
        (div_nonneg hσ.le (by linarith))
    have hdiff_le : |polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2| ≤ B_val :=
      calc
        |polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2| ≤
            |polytropicLegendreReal σ (g q.1 q.2)| + |α * g q.1 q.2| := abs_sub _ _
        _ = polytropicLegendreReal σ (g q.1 q.2) + α * g q.1 q.2 := by
          rw [abs_of_nonneg (polytropicLegendreReal_nonneg hσ hg_nn),
            abs_of_nonneg (mul_nonneg hα.le hg_nn)]
        _ ≤ B_val := add_le_add hleg_le (mul_le_mul_of_nonneg_left hg_le hα.le)
    dsimp only [K, M]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul hexp_le hdiff_le (abs_nonneg _) (le_max_right C 0)
  · rw [Set.indicator_of_notMem hqS]
    have hg_zero : g q.1 q.2 = 0 := by
      rcases le_or_gt q.1 Rstar with hle | hgt
      · have hpw_ge : 2 ≤ particleWeight q.1 q.2 := by
          by_contra! hlt
          rw [particleWeight_def, Real.sqrt_lt' two_pos] at hlt
          have hq1_sq : 0 < q.1 ^ 2 := sq_pos_of_pos hq1
          have hw2 : q.2.1 ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
            linarith [div_nonneg hqβ hq1_sq.le]
          have hw_abs : |q.2.1| ≤ Real.sqrt 3 :=
            (sq_le_sq.1 hw2).trans_eq (abs_of_nonneg (Real.sqrt_nonneg 3))
          have hβ_le : q.2.2 ≤ 3 * Rstar ^ 2 := by
            have h1 : q.2.2 < 3 * q.1 ^ 2 := (div_lt_iff₀ hq1_sq).1 (by linarith [sq_nonneg q.2.1])
            have h2 : q.1 ^ 2 ≤ Rstar ^ 2 := pow_le_pow_left₀ hq1.le hle 2
            linarith
          exact hqS ⟨⟨hq1, hle⟩, ⟨abs_le.1 hw_abs, ⟨hqβ, hβ_le⟩⟩⟩
        have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hhalf : α / 2 ≤ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ q.1)) :=
          (div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.2 two_pos) hsqrt2_le).trans hε_mem.1
        have hprod : α ≤ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ q.1)) *
            particleWeight q.1 q.2 := by
          calc
            α = (α / 2) * 2 := by ring
            _ ≤ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ q.1)) *
                particleWeight q.1 q.2 := mul_le_mul hhalf hpw_ge zero_le_two hε_pos.le
        dsimp only [g]; rw [chiStar_def]
        exact polytropicPhi_of_le_zero (by linarith) hσ
      · dsimp only [g]; rw [chiStar_def]
        rw [hρ_zero q.1 hgt.le, mul_zero, neg_zero, polytropicGDerivInv_def,
          cutoffDerivInv_of_nonneg (G := polytropicG α σ) le_rfl]
        exact polytropicPhi_of_le_zero
          (by linarith [le_mul_of_one_le_right hα.le (one_le_particleWeight (r := q.1) hqβ)]) hσ
    change ‖Real.exp (metricLambda (massFunction ρ) q.1) *
      (polytropicLegendreReal σ (g q.1 q.2) - α * g q.1 q.2)‖ ≤ 0
    rw [hg_zero, polytropicLegendreReal_zero hσ, mul_zero, sub_zero, mul_zero, norm_zero]

/-- Unconditional integrability on 6D phase space `\mathbb{R}^3 \times \mathbb{R}^3` of the
particle-number--Casimir integrand for the explicit `chiStar` distribution of a compactly supported
sub-horizon continuous density profile. -/
theorem integrable_casimir3D_of_compactSupport {α σ Rstar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (metricLambda (massFunction ρ) ‖p.1‖) *
          (polytropicLegendreReal σ
            (chiStar σ α ‖p.1‖
              (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ ‖p.1‖)))
              (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)) -
            α * chiStar σ α ‖p.1‖
              (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ ‖p.1‖)))
              (radialMomentum p.1 p.2, angMomentumSq p.1 p.2)))
      volume := by
  have hint := integrable_casimirProduct_chiStar_of_compactSupport hα hσ hR hρ_cont hρ_bd hρ_zero
    hcomp
  exact (integrable_casimir3D_integrand_iff
    (g := fun r p ↦
      chiStar σ α r (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ r))) p)
    (fun _ _ _ ↦ rfl) hint.1).2 hint

/-- Exact equality `\mathcal{L}(m) = \kappa \mathcal{D}(f_\ast)` in 6D phase-space form for the
explicit `chiStar` distribution of any compactly supported sub-horizon continuous density profile.
-/
theorem reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD3D_of_compactSupport
    {α σ Rstar : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < Rstar)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0))
    (hρ_bd : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold α σ)
    (hρ_zero : ∀ r ≥ Rstar, ρ r = 0)
    (hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1) :
    reducedFunctionalL α σ (massFunction ρ) =
      casimirKappa σ *
        casimirFunctionalD3D σ α
          (fun p ↦
            chiStar σ α ‖p.1‖
              (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ ‖p.1‖)))
              (radialMomentum p.1 p.2, angMomentumSq p.1 p.2))
          (metricLambda (massFunction ρ)) := by
  have hint := integrable_casimirProduct_chiStar_of_compactSupport hα hσ hR hρ_cont hρ_bd hρ_zero
    hcomp
  have h3D := casimirFunctionalD3D_eq_casimirFunctionalD_of_ae
    (f := fun r ↦ variationalChi σ α r (ρ r))
    (g := fun r p ↦
      chiStar σ α r (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ r))) p)
    (f3D := fun p ↦
      chiStar σ α ‖p.1‖
        (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ ‖p.1‖)))
        (radialMomentum p.1 p.2, angMomentumSq p.1 p.2))
    (lam := metricLambda (massFunction ρ))
    (fun _ _ _ ↦ rfl)
    (fun r _ ↦ variationalChi_mem σ α r (ρ r))
    (fun r hr ↦ coeFn_variationalChi_eq_chiStar hα hσ hr
      (rho_mem_Icc_of_compactSupport hα hσ hρ_bd hρ_zero hr.le))
    hint
  rw [h3D]
  exact reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD_of_compactSupport
    hα hσ hR hρ_cont hρ_bd hρ_zero hcomp

end CompactSupportEquality

/-! ### Part 5: Dynamical Lower Bound and Stability Decomposition -/

section DynamicalBoundAndStability

/-- Dynamical lower bound `\mathcal{L}(m(t)) \le \kappa \mathcal{D}(f(t))` for any family
`(f(t), \rho(t), \lambda(t))` on `t \in [0, T]` with fibers in `\Xi_r`, sub-horizon mass profile
`2 m(t, r) / r < 1`, density `\rho(t, r) \in (0, \eta)` for `\eta \le \mathrm{etaThreshold}`, and
integrable radial densities on `(0, \infty)`. -/
theorem reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD {α σ η T : ℝ}
    {f : ℝ → ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure} {ρ lam : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη_le : η ≤ etaThreshold α σ)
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
    reducedFunctionalL α σ (massFunction (ρ t)) ≤
      casimirKappa σ * casimirFunctionalD σ α (f t) (lam t) := by
  rw [reducedFunctionalL_def, casimirFunctionalD_def, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_mono_on (hintL t ht) ((hintD t ht).const_mul _) measurableSet_Ioi
    fun r (hr : 0 < r) ↦ ?_
  have hρ_r : ρ t r ∈ Set.Icc 0 (etaThreshold α σ) :=
    ⟨(hρ_mem t ht r hr).1.le, (hρ_mem t ht r hr).2.le.trans hη_le⟩
  have hle := reducedLagrangian_le_casimirKappa_mul_functionalH hα hσ hr (hρ_cont t ht) hρ_r
    (hcomp t ht r hr) (hf_mem t ht r hr) (hρ_eq t ht r hr)
  rw [hlam_eq t ht r hr]
  linarith

/-- Algebraic stability decomposition
`\mathcal{D}(f) - \mathcal{D}(f_\ast) = [\mathcal{D}(f) - \kappa^{-1} \mathcal{L}(m)] +
[\kappa^{-1} \mathcal{L}(m) - \kappa^{-1} \mathcal{L}(m_\ast)]` whenever
`\mathcal{L}(m_\ast) = \kappa \mathcal{D}(f_\ast)`. -/
theorem casimirFunctionalD_sub_decomp {α σ : ℝ}
    {f fStar : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure} {lam lamStar m mStar : ℝ → ℝ}
    (hσ : 0 < σ)
    (hEq : reducedFunctionalL α σ mStar = casimirKappa σ * casimirFunctionalD σ α fStar lamStar) :
    casimirFunctionalD σ α f lam - casimirFunctionalD σ α fStar lamStar =
      (casimirFunctionalD σ α f lam - (casimirKappa σ)⁻¹ * reducedFunctionalL α σ m) +
        ((casimirKappa σ)⁻¹ * reducedFunctionalL α σ m -
          (casimirKappa σ)⁻¹ * reducedFunctionalL α σ mStar) := by
  have hk : casimirKappa σ ≠ 0 := (casimirKappa_pos (by linarith)).ne'
  rw [hEq, inv_mul_cancel_left₀ hk]
  ring

/-- Nonnegativity of the first bracket `\mathcal{D}(f) - \kappa^{-1} \mathcal{L}(m) \ge 0` in the
stability decomposition whenever `\mathcal{L}(m) \le \kappa \mathcal{D}(f)`. -/
theorem casimirFunctionalD_sub_inv_kappa_mul_reducedFunctionalL_nonneg {α σ : ℝ}
    {f : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure} {lam m : ℝ → ℝ}
    (hσ : 0 < σ)
    (hLe : reducedFunctionalL α σ m ≤ casimirKappa σ * casimirFunctionalD σ α f lam) :
    0 ≤ casimirFunctionalD σ α f lam - (casimirKappa σ)⁻¹ * reducedFunctionalL α σ m := by
  have hk : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hLe (inv_nonneg.2 hk.le)
  rw [inv_mul_cancel_left₀ hk.ne'] at hmul
  linarith

/-- Conditional minimization transfer from `\mathcal{L}` to `\mathcal{D}`: if
`\mathcal{L}(m_\ast) = \kappa \mathcal{D}(f_\ast)`, `\mathcal{L}(m) \le \kappa \mathcal{D}(f)`, and
`\mathcal{L}(m_\ast) \le \mathcal{L}(m)`, then `\mathcal{D}(f_\ast) \le \mathcal{D}(f)`. -/
theorem casimirFunctionalD_ge_of_reducedFunctionalL_ge {α σ : ℝ}
    {f fStar : ℝ → Lp ℝ (lpExp σ) phaseFiberMeasure} {lam lamStar m mStar : ℝ → ℝ}
    (hσ : 0 < σ)
    (hEq : reducedFunctionalL α σ mStar = casimirKappa σ * casimirFunctionalD σ α fStar lamStar)
    (hLe : reducedFunctionalL α σ m ≤ casimirKappa σ * casimirFunctionalD σ α f lam)
    (hMin : reducedFunctionalL α σ mStar ≤ reducedFunctionalL α σ m) :
    casimirFunctionalD σ α fStar lamStar ≤ casimirFunctionalD σ α f lam := by
  have hk : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have h1 := casimirFunctionalD_sub_inv_kappa_mul_reducedFunctionalL_nonneg hσ hLe
  have h2 : 0 ≤ (casimirKappa σ)⁻¹ * reducedFunctionalL α σ m -
      (casimirKappa σ)⁻¹ * reducedFunctionalL α σ mStar := by
    have := mul_le_mul_of_nonneg_left hMin (inv_nonneg.2 hk.le)
    linarith
  have hdecomp := casimirFunctionalD_sub_decomp (f := f) (lam := lam) (m := m) hσ hEq
  linarith

end DynamicalBoundAndStability

/-! ### Part 6: Non-Vacuity Witnesses -/

section Witnesses

private lemma polytropicCalG_nonpos_of_nonneg {α σ s : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hs : 0 ≤ s) :
    polytropicCalG α σ s ≤ 0 := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  rw [polytropicCalG_def]
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [cutoffCalG_zero hG]
  · exact (cutoffCalG_neg_of_pos hG hpos).le

private lemma neg_mul_le_polytropicCalG_of_nonneg {α σ s : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hs : 0 ≤ s) : -(α * s) ≤ polytropicCalG α σ s := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt (polytropicG α σ))
    α (-s)
  rw [LinearMap.mul_apply', cutoffExt_of_pos hα, hG.eq_zero_of_ge le_rfl, EReal.coe_zero, sub_zero,
    ← cutoffLegendre_def, ← coe_cutoffCalG_of_nonneg hG hs, EReal.coe_le_coe_iff] at hle
  rw [polytropicCalG_def]
  linarith

/-- Non-vacuity witness for the compact-support equality theorems: an explicit positive-mass
sub-horizon density profile on `[0, 1]` with strictly negative reduced Lagrangian and Casimir
energies satisfying both the spherical and 3D phase-space identities. -/
theorem exists_compactSupport_casimir_equality_witness :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Set.Ici 0) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold 1 1) ∧
      (∀ r ≥ (1 : ℝ), ρ r = 0) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, compactnessRatio (massFunction ρ) r < 1) ∧
      0 < massFunction ρ 1 ∧
      reducedFunctionalL 1 1 (massFunction ρ) < 0 ∧
      reducedFunctionalL 1 1 (massFunction ρ) =
        casimirKappa 1 *
          casimirFunctionalD 1 1 (fun r ↦ variationalChi 1 1 r (ρ r))
            (metricLambda (massFunction ρ)) ∧
      reducedFunctionalL 1 1 (massFunction ρ) =
        casimirKappa 1 *
          casimirFunctionalD3D 1 1
            (fun p ↦
              chiStar 1 1 ‖p.1‖
                (polytropicGDerivInv 1 1 (-(4 * Real.pi * casimirKappa 1 * ρ ‖p.1‖)))
                (radialMomentum p.1 p.2, angMomentumSq p.1 p.2))
            (metricLambda (massFunction ρ)) := by
  set c : ℝ := min (1 / (16 * Real.pi)) (etaThreshold 1 1)
  have hc_pos : 0 < c := lt_min (by positivity) (etaThreshold_pos one_pos one_pos)
  let ρ : ℝ → ℝ := fun s ↦ c * max (1 - s) 0
  have hρ_cont : Continuous ρ :=
    continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
  have hρ_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ r ∧ ρ r ≤ etaThreshold 1 1 := fun r ⟨hr0, hr1⟩ ↦ by
    dsimp only [ρ]
    rw [max_eq_left (by linarith)]
    refine ⟨mul_nonneg hc_pos.le (by linarith), ?_⟩
    calc
      c * (1 - r) ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ = c := mul_one c
      _ ≤ etaThreshold 1 1 := min_le_right _ _
  have hρ_zero : ∀ r ≥ (1 : ℝ), ρ r = 0 := fun r hr ↦ by
    dsimp only [ρ]; rw [max_eq_right (by linarith), mul_zero]
  have hm_formula : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      massFunction ρ r = 4 * Real.pi * c * (r ^ 3 / 3 - r ^ 4 / 4) := by
    intro r ⟨hr0, hr1⟩
    let F : ℝ → ℝ := fun s ↦ s ^ 3 / 3 - s ^ 4 / 4
    have hF_deriv : ∀ s, HasDerivAt F (s ^ 2 - s ^ 3) s := fun s ↦
      (((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 4 s).div_const 4)).congr_deriv
        (by ring)
    have hint_eq : (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) = c * ∫ s in (0 : ℝ)..r, (s ^ 2 - s ^ 3) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr0] at hs
      dsimp only [ρ]; rw [max_eq_left (by linarith [hs.2, hr1])]; ring
    rw [massFunction_def, hint_eq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
        (((continuous_pow 2).sub (continuous_pow 3)).intervalIntegrable 0 r)]
    dsimp only [F]; ring
  have hcomp : ∀ r ∈ Set.Icc (0 : ℝ) 1, compactnessRatio (massFunction ρ) r < 1 := by
    intro r ⟨hr0, hr1⟩
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp
    · rw [compactnessRatio_eq_div, div_lt_one hr_pos, hm_formula r ⟨hr0, hr1⟩]
      have h4pic : 4 * Real.pi * c ≤ 1 / 4 := by
        have hle : c ≤ 1 / (16 * Real.pi) := min_le_left _ _
        have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * Real.pi)
        have h2 : 4 * Real.pi * (1 / (16 * Real.pi)) = 1 / 4 := by
          field_simp [Real.pi_pos.ne']; norm_num
        linarith
      have hpoly : r ^ 3 / 3 - r ^ 4 / 4 ≤ r / 3 := by
        have h3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
        have h4 : 0 ≤ r ^ 4 := by positivity
        linarith
      have hpoly_nn : 0 ≤ r ^ 3 / 3 - r ^ 4 / 4 := by
        have h3_nn : 0 ≤ r ^ 3 := pow_nonneg hr0 3
        have : r ^ 4 ≤ r ^ 3 := by nlinarith
        linarith
      nlinarith
  have hm1_pos : 0 < massFunction ρ 1 := by
    rw [hm_formula 1 ⟨zero_le_one, le_rfl⟩]; positivity
  have hL_neg : reducedFunctionalL 1 1 (massFunction ρ) < 0 := by
    have hG : IsCutoffConvexProfile (1 : ℝ) (polytropicG 1 1) :=
      isCutoffConvexProfile_polytropicG one_pos one_pos
    have hcomp_all := compactnessRatio_lt_one_Ici_of_compactSupport one_pos hρ_cont.continuousOn
      hρ_zero hcomp
    have hintL := integrableOn_reducedLagrangian_of_compactSupport one_pos one_pos one_pos
      hρ_cont.continuousOn hρ_bd hρ_zero hcomp
    let Lf : ℝ → ℝ := fun r ↦ reducedLagrangian 1 1 r (massFunction ρ r) (deriv (massFunction ρ) r)
    have hLf_nonpos : ∀ r ∈ Set.Ioi (0 : ℝ), Lf r ≤ 0 := fun r (hr : 0 < r) ↦ by
      dsimp only [Lf]
      rw [reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG hr hρ_cont.continuousOn
        (hcomp_all r hr.le)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (polytropicCalG_nonpos_of_nonneg one_pos one_pos
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
            (casimirKappa_pos (by norm_num)).le)
            (rho_mem_Icc_of_compactSupport one_pos one_pos hρ_bd hρ_zero hr.le).1))
    have hneg_half : Lf (1 / 2) < 0 := by
      dsimp only [Lf]
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      rw [reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG hhalf hρ_cont.continuousOn
        (hcomp_all (1 / 2) hhalf.le)]
      have hρ_half : 0 < ρ (1 / 2) := by
        dsimp only [ρ]; rw [max_eq_left (by norm_num)]; positivity
      exact mul_neg_of_pos_of_neg (by positivity)
        (by
          rw [polytropicCalG_def]
          exact cutoffCalG_neg_of_pos hG
            (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by norm_num)))
              hρ_half))
    have hLf_cont_half : ContinuousAt Lf (1 / 2) := by
      let g : ℝ → ℝ := fun r ↦
        r ^ 2 * Real.exp (metricLambda (massFunction ρ) r) *
          polytropicCalG 1 1 (4 * Real.pi * casimirKappa 1 * ρ r)
      have hg_cont : ContinuousAt g (1 / 2) := by
        have hlam_cont : ContinuousAt (fun r ↦ Real.exp (metricLambda (massFunction ρ) r))
            (1 / 2) :=
          (Real.continuous_exp.comp_continuousOn
            (contDiffOn_metricLambda hρ_cont.continuousOn hcomp_all).continuousOn).continuousAt
            (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        have hcalG_cont : ContinuousAt
            (fun r ↦ polytropicCalG 1 1 (4 * Real.pi * casimirKappa 1 * ρ r)) (1 / 2) := by
          have harg_pos : 0 < 4 * Real.pi * casimirKappa 1 * ρ (1 / 2) := by
            have hρ_half : 0 < ρ (1 / 2) := by
              dsimp only [ρ]; rw [max_eq_left (by norm_num)]; positivity
            exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
              (casimirKappa_pos (by norm_num))) hρ_half
          rw [polytropicCalG_def]
          exact ContinuousAt.comp
            (f := fun r ↦ 4 * Real.pi * casimirKappa 1 * ρ r)
            ((contDiffOn_cutoffCalG_Ici hG).continuousOn.continuousAt
              (Ici_mem_nhds harg_pos))
            (continuous_const.mul hρ_cont).continuousAt
        exact (((continuous_pow 2).continuousAt).mul hlam_cont).mul hcalG_cont
      refine hg_cont.congr ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with r (hr : 0 < r)
      exact (reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG hr hρ_cont.continuousOn
        (hcomp_all r hr.le)).symm
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.1
      (hLf_cont_half.eventually (Iio_mem_nhds (show Lf (1 / 2) < Lf (1 / 2) / 2 by linarith)))
    set ε : ℝ := min (δ / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hsub : Set.Icc (1 / 2 - ε) (1 / 2 + ε) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ by
      have : ε ≤ 1 / 4 := min_le_right _ _
      change 0 < r
      linarith [hr.1]
    have hsub_ball : ∀ r ∈ Set.Icc (1 / 2 - ε) (1 / 2 + ε), Lf r ≤ Lf (1 / 2) / 2 := fun r hr ↦ by
      have hdist : dist r (1 / 2) < δ := by
        rw [Real.dist_eq, abs_lt]
        have : ε ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hr.1, hr.2]
      exact (hδ_lt hdist).le
    have hneg_Icc : (∫ r in Set.Icc (1 / 2 - ε) (1 / 2 + ε), Lf r) < 0 := by
      have hle_int : (∫ r in Set.Icc (1 / 2 - ε) (1 / 2 + ε), Lf r) ≤
          ∫ _ in Set.Icc (1 / 2 - ε) (1 / 2 + ε), Lf (1 / 2) / 2 :=
        setIntegral_mono_on (hintL.mono_set hsub) (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc hsub_ball
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle_int
      have hlen : 0 < (1 / 2 + ε) - (1 / 2 - ε) := by linarith
      nlinarith
    have hmono_set : (∫ r in Set.Ioi (0 : ℝ), Lf r) ≤
        ∫ r in Set.Icc (1 / 2 - ε) (1 / 2 + ε), Lf r := by
      have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ -Lf r := fun r hr ↦ neg_nonneg.2 (hLf_nonpos r hr)
      have h := setIntegral_mono_set (f := fun r ↦ -Lf r) hintL.neg
        (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) hsub.eventuallySubset
      rw [integral_neg, integral_neg] at h
      linarith
    rw [reducedFunctionalL_def]
    exact lt_of_le_of_lt hmono_set hneg_Icc
  exact ⟨ρ, hρ_cont.continuousOn, hρ_bd, hρ_zero, hcomp, hm1_pos, hL_neg,
    reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD_of_compactSupport one_pos one_pos
      one_pos hρ_cont.continuousOn hρ_bd hρ_zero hcomp,
    reducedFunctionalL_eq_casimirKappa_mul_casimirFunctionalD3D_of_compactSupport one_pos one_pos
      one_pos hρ_cont.continuousOn hρ_bd hρ_zero hcomp⟩

/-- Non-vacuity witness for the dynamical lower bound: a globally positive, sub-horizon,
Bochner-integrable family on `t \in [0, 1]` and `r \in (0, \infty)` satisfying all hypotheses of
`reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD`. -/
theorem exists_dynamical_casimir_bound_witness :
    ∃ (f : ℝ → ℝ → Lp ℝ (lpExp 1) phaseFiberMeasure) (ρ lam : ℝ → ℝ → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (ρ t) (Set.Ici 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r > 0, f t r ∈ xiSet 1 r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r > 0, ρ t r ∈ Set.Ioo 0 (etaThreshold 1 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r > 0, compactnessRatio (massFunction (ρ t)) r < 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r > 0, energyDensity r (f t r) = ρ t r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r > 0, lam t r = metricLambda (massFunction (ρ t)) r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IntegrableOn
        (fun r ↦ reducedLagrangian 1 1 r (massFunction (ρ t) r) (deriv (massFunction (ρ t)) r))
        (Set.Ioi 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IntegrableOn
        (fun r ↦ Real.exp (lam t r) * functionalH 1 1 (f t r)) (Set.Ioi 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        reducedFunctionalL 1 1 (massFunction (ρ t)) ≤
          casimirKappa 1 * casimirFunctionalD 1 1 (f t) (lam t)) := by
  set c : ℝ := min (1 / (16 * Real.pi)) (etaThreshold 1 1 / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (half_pos (etaThreshold_pos one_pos one_pos))
  let ρ0 : ℝ → ℝ := fun r ↦ c / (1 + r ^ 4)
  let ρ : ℝ → ℝ → ℝ := fun _ r ↦ ρ0 r
  let f : ℝ → ℝ → Lp ℝ (lpExp 1) phaseFiberMeasure := fun _ r ↦ variationalChi 1 1 r (ρ0 r)
  let lam : ℝ → ℝ → ℝ := fun _ r ↦ metricLambda (massFunction ρ0) r
  have hρ0_cont : Continuous ρ0 :=
    continuous_const.div (continuous_const.add (continuous_pow 4)) fun r ↦ by positivity
  have hρ0_mem : ∀ r > 0, ρ0 r ∈ Set.Ioo 0 (etaThreshold 1 1) := fun r hr ↦ by
    have hden : 1 < 1 + r ^ 4 := by linarith [pow_pos hr 4]
    refine ⟨div_pos hc_pos (by positivity), ?_⟩
    calc
      c / (1 + r ^ 4) < c / 1 := div_lt_div_of_pos_left hc_pos zero_lt_one hden
      _ = c := div_one c
      _ ≤ etaThreshold 1 1 / 2 := min_le_right _ _
      _ < etaThreshold 1 1 := half_lt_self (etaThreshold_pos one_pos one_pos)
  have hcomp_half : ∀ r > 0, compactnessRatio (massFunction ρ0) r ≤ 1 / 4 := fun r hr ↦ by
    rw [compactnessRatio_eq_div, massFunction_def]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) r, ‖s ^ 2 * ρ0 s‖ ≤ c / 2 := fun s _ ↦ by
      dsimp only [ρ0]
      have hnn : 0 ≤ s ^ 2 * (c / (1 + s ^ 4)) := by positivity
      rw [Real.norm_of_nonneg hnn, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg (s ^ 2 - 1), hc_pos]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos hr, Real.norm_eq_abs] at hint_le
    have hm_le : 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ0 s ≤ (1 / 8) * r := by
      have hle_abs : (∫ s in (0 : ℝ)..r, s ^ 2 * ρ0 s) ≤ c / 2 * r :=
        (le_abs_self _).trans hint_le
      have h4pic : 4 * Real.pi * c ≤ 1 / 4 := by
        have hle : c ≤ 1 / (16 * Real.pi) := min_le_left _ _
        have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * Real.pi)
        have h2 : 4 * Real.pi * (1 / (16 * Real.pi)) = 1 / 4 := by
          field_simp [Real.pi_pos.ne']; norm_num
        linarith
      nlinarith [Real.pi_pos]
    rw [div_le_iff₀ hr]
    linarith
  have hcomp : ∀ r > 0, compactnessRatio (massFunction ρ0) r < 1 := fun r hr ↦
    (hcomp_half r hr).trans_lt (by norm_num)
  have hcomp_all : ∀ r ∈ Set.Ici (0 : ℝ), compactnessRatio (massFunction ρ0) r < 1 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · simp
    · exact hcomp r hpos
  have hintL0 : IntegrableOn
      (fun r ↦ reducedLagrangian 1 1 r (massFunction ρ0 r) (deriv (massFunction ρ0) r))
      (Set.Ioi 0) := by
    have hG : IsCutoffConvexProfile (1 : ℝ) (polytropicG 1 1) :=
      isCutoffConvexProfile_polytropicG one_pos one_pos
    let g : ℝ → ℝ := fun r ↦
      r ^ 2 * Real.exp (metricLambda (massFunction ρ0) r) *
        polytropicCalG 1 1 (4 * Real.pi * casimirKappa 1 * ρ0 r)
    have hg_cont : ContinuousOn g (Set.Ici 0) := by
      have hlam_c : ContinuousOn (fun r ↦ Real.exp (metricLambda (massFunction ρ0) r))
          (Set.Ici 0) :=
        Real.continuous_exp.comp_continuousOn
          (contDiffOn_metricLambda hρ0_cont.continuousOn hcomp_all).continuousOn
      have hcalG_c : ContinuousOn
          (fun r ↦ polytropicCalG 1 1 (4 * Real.pi * casimirKappa 1 * ρ0 r)) (Set.Ici 0) := by
        rw [polytropicCalG_def]
        refine (contDiffOn_cutoffCalG_Ici hG).continuousOn.comp
          (continuousOn_const.mul hρ0_cont.continuousOn) fun r _ ↦ ?_
        have hρ0_nn : 0 ≤ ρ0 r := div_nonneg hc_pos.le (by positivity)
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
          (casimirKappa_pos (by norm_num)).le) hρ0_nn
      exact ((continuousOn_pow 2).mul hlam_c).mul hcalG_c
    have hint_head : IntegrableOn g (Set.Ioc 0 1) :=
      (hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_tail : IntegrableOn g (Set.Ioi 1) := by
      have hpow : IntegrableOn (fun r : ℝ ↦ (8 * Real.pi * casimirKappa 1 * c) * r ^ (-2 : ℝ))
          (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul _
      have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 1)) :=
        (hg_cont.mono (Ioi_subset_Ici_self.trans
          (Ici_subset_Ici.2 (zero_le_one : (0 : ℝ) ≤ 1)))).aestronglyMeasurable measurableSet_Ioi
      refine hpow.mono' hg_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hexp_le : Real.exp (metricLambda (massFunction ρ0) r) ≤ 2 := by
        have hsq : Real.exp (metricLambda (massFunction ρ0) r) ^ 2 ≤ 4 := by
          rw [sq, ← Real.exp_add, ← two_mul, exp_two_mul_metricLambda (hcomp r hr0)]
          have h1 : (3 / 4 : ℝ) ≤ 1 - compactnessRatio (massFunction ρ0) r := by
            linarith [hcomp_half r hr0]
          have hinv : (1 - compactnessRatio (massFunction ρ0) r)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) h1
          linarith
        nlinarith [Real.exp_nonneg (metricLambda (massFunction ρ0) r)]
      have hs_nn : 0 ≤ 4 * Real.pi * casimirKappa 1 * ρ0 r :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
          (casimirKappa_pos (by norm_num)).le) (div_nonneg hc_pos.le (by positivity))
      have hcalG_abs : |polytropicCalG 1 1 (4 * Real.pi * casimirKappa 1 * ρ0 r)| ≤
          4 * Real.pi * casimirKappa 1 * ρ0 r := by
        rw [abs_of_nonpos (polytropicCalG_nonpos_of_nonneg one_pos one_pos hs_nn)]
        linarith [neg_mul_le_polytropicCalG_of_nonneg one_pos one_pos hs_nn]
      have hrat : r ^ 2 * ρ0 r ≤ c * r ^ (-2 : ℝ) := by
        dsimp only [ρ0]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast,
          ← div_eq_mul_inv, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (sq_pos_of_pos hr0)]
        nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
      dsimp only [g]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg r),
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      calc
        r ^ 2 * Real.exp (metricLambda (massFunction ρ0) r) *
            |polytropicCalG 1 1 (4 * Real.pi * casimirKappa 1 * ρ0 r)| ≤
          r ^ 2 * 2 * (4 * Real.pi * casimirKappa 1 * ρ0 r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg r)) hcalG_abs (abs_nonneg _)
            (by positivity)
        _ = (8 * Real.pi * casimirKappa 1) * (r ^ 2 * ρ0 r) := by ring
        _ ≤ (8 * Real.pi * casimirKappa 1) * (c * r ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat
            (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
              (casimirKappa_pos (by norm_num)).le)
        _ = (8 * Real.pi * casimirKappa 1 * c) * r ^ (-2 : ℝ) := by ring
    have hint_g : IntegrableOn g (Set.Ioi 0) :=
      Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1) ▸ hint_head.union hint_tail
    refine hint_g.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    exact (reducedLagrangian_eq_sq_mul_exp_metricLambda_mul_calG hr hρ0_cont.continuousOn
      (hcomp r hr)).symm
  have hintD0 : IntegrableOn
      (fun r ↦ Real.exp (metricLambda (massFunction ρ0) r) *
        functionalH 1 1 (variationalChi 1 1 r (ρ0 r))) (Set.Ioi 0) := by
    set k : ℝ := casimirKappa 1 * (4 * Real.pi ^ 2)
    have hk : k ≠ 0 := (mul_pos (casimirKappa_pos (by norm_num)) (by positivity)).ne'
    refine IntegrableOn.congr_fun (hintL0.const_mul k⁻¹) (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    have hpt := reducedLagrangian_eq_casimirKappa_mul_functionalH_variationalChi one_pos one_pos hr
      hρ0_cont.continuousOn ⟨(hρ0_mem r hr).1.le, (hρ0_mem r hr).2.le⟩ (hcomp r hr)
    have hrew : reducedLagrangian 1 1 r (massFunction ρ0 r) (deriv (massFunction ρ0) r) =
        k * (Real.exp (metricLambda (massFunction ρ0) r) *
          functionalH 1 1 (variationalChi 1 1 r (ρ0 r))) := by
      rw [hpt]; dsimp only [k]; ring
    rw [hrew, inv_mul_cancel_left₀ hk]
  refine ⟨f, ρ, lam, fun _ _ ↦ hρ0_cont.continuousOn, fun _ _ r _ ↦ variationalChi_mem 1 1 r (ρ0 r),
    fun _ _ r hr ↦ hρ0_mem r hr, fun _ _ r hr ↦ hcomp r hr,
    fun _ _ r hr ↦ energyDensity_variationalChi one_pos 1 hr (hρ0_mem r hr).1.le,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ hintL0, fun _ _ ↦ hintD0, fun t ht ↦ ?_⟩
  exact reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD one_pos one_pos le_rfl
    (fun _ _ ↦ hρ0_cont.continuousOn) (fun _ _ r _ ↦ variationalChi_mem 1 1 r (ρ0 r))
    (fun _ _ r hr ↦ hρ0_mem r hr) (fun _ _ r hr ↦ hcomp r hr)
    (fun _ _ r hr ↦ energyDensity_variationalChi one_pos 1 hr (hρ0_mem r hr).1.le)
    (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ hintL0) (fun _ _ ↦ hintD0) ht

end Witnesses

end Papers.arxiv_2202_01835
