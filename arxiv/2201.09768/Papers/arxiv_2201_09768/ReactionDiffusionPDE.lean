module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Kovtunenko, L. Karpenko-Jereb, "Study
   of voltage cycling conditions on Pt oxidation and dissolution in polymer electrolyte fuel
   cells", arXiv:2201.09768v1, https://arxiv.org/abs/2201.09768v1, DOI:
   https://doi.org/10.1016/j.jpowsour.2021.229693. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09768.ReactionKinetics
public import Papers.arxiv_2201_09768.VoltageCycles

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Reaction-Diffusion IBVP and Non-Diffusive First Integrals for Pt/C Degradation

Formalization under standard Lean axioms of the coupled platinum dissolution, platinum oxide
formation, and ionomer-phase $\mathrm{Pt}^{2+}$ reaction-diffusion initial-boundary value problem
(Section 3) together with the non-diffusive ODE reduction, exact first integral, two-variable
state reductions, logarithmic oxide ODE, equilibrium oxide coverage, and full-oxide passivation
analysis (Appendix A) from V. A. Kovtunenko and L. Karpenko-Jereb, *Study of voltage cycling
conditions on Pt oxidation and dissolution in polymer electrolyte fuel cells*
(`arXiv:2201.09768v1`).

## Main declarations

All public declarations reside in `namespace Papers.arxiv_2201_09768.PtDegradation`:

- **Section 3 governing reaction-diffusion IBVP**:
  `IsRDSolution`, `IsRDInitialCond`, `IsRDBoundaryCond`, `IsRDPhysicalTrajectory`,
  `IsRDIBVPSolution`, `isPhysicalState_initial_of_isRDInitialCond`.
- **Local and global reaction-diffusion mass balance & surface-oxide laws**:
  `ptInventoryDensity`, `ptInventoryDensity_eq_add_ptMassRatio`,
  `ptInventoryDensity_initial_eq_epsPt_div_eps`, `hasDerivAt_ptInventoryDensity`,
  `hasDerivAt_ptInventoryDensity_of_isRDSolution`, `deriv_ptInventoryDensity_of_isRDSolution`,
  `integral_deriv_ptInventoryDensity`, `integral_deriv_ptInventoryDensity_of_DPt_eq_zero`,
  `integral_deriv_ptInventoryDensity_neg`, `deriv_conc_right_endpoint_nonpos`,
  `integral_deriv_ptInventoryDensity_nonpos_of_isRDIBVPSolution`,
  `hasDerivAt_theta_mul_diam_sq_of_isRDSolution`, `deriv_theta_mul_diam_sq_of_isRDSolution`.
- **Appendix A non-diffusive ODE system & spatially homogeneous bridge**:
  `IsNonDiffusiveConcDiamODE`, `IsNonDiffusiveOxideODE`, `IsNonDiffusiveODESolution`,
  `IsNonDiffusiveInitialCond`, `IsNonDiffusiveCauchySolution`, `isRDSolution_const_space_iff`,
  `isRDInitialCond_const_space_iff`, `isRDPhysicalTrajectory_const_space_iff`,
  `IsRDSolution.toNonDiffusiveODESolution_of_DPt_eq_zero`.
- **First integral & exact two-variable ODE reductions**:
  `hasDerivAt_ptInventoryDensity_zero`, `ptInventoryDensity_eq_initial`, `concFromDiam`,
  `conc_eq_concFromDiam`, `conc_eq_first_integral`, `conc_eq_of_isNonDiffusiveInitialCond`,
  `ptMassRatio_eq_one_sub_conc_of_isNonDiffusiveInitialCond`,
  `conc_le_and_diam_le_dPt_of_isNonDiffusiveInitialCond`, `IsReducedDiamThetaODE`,
  `IsReducedDiamThetaODE.toNonDiffusiveODESolution`,
  `isNonDiffusiveODESolution_iff_isReducedDiamThetaODE`, `diamFromConc`, `IsReducedConcThetaODE`,
  `isNonDiffusiveODESolution_iff_isReducedConcThetaODE`.
- **Logarithmic oxide ODE, oxide equilibrium, full-oxide blockage & Table 1 witnesses**:
  `hasDerivAt_theta_mul_diam_sq`, `deriv_theta_mul_diam_sq`, `hasDerivAt_log_theta_mul_diam_sq`,
  `deriv_log_theta_mul_diam_sq`, `theta_mul_diam_sq_eq_initial_of_rOxide_eq_zero`,
  `theta_eq_of_rOxide_eq_zero`, `theta_eq_zero_of_rOxide_eq_zero`,
  `isNonDiffusiveConcDiamODE_iff_eq_initial_of_theta_eq_one`,
  `conc_eq_zero_and_diam_eq_dPt_of_theta_eq_one`, `isPhysicalState_fullOxide_dPt`,
  `isNonDiffusiveODESolution_fullOxide_equil`, `isRDSolution_fullOxide_equil`,
  `isRDBoundaryCond_zero`, `tableOneCatalyst_fullOxide_isPhysicalState`,
  `tableOneCatalyst_fullOxide_isNonDiffusiveODESolution`,
  `tableOneCatalyst_fullOxide_isRDSolution`, `tableOneCatalyst_fullOxide_isRDBoundaryCond`.

## Source correspondence

- `kjkR1.tex` (`arXiv:2201.09768v1`):
  - Section 3 (`\label{sec3}`, `\eqref{5}`, `\eqref{5a}`–`\eqref{5e}`, lines 777–817):
    `IsRDSolution`, `IsRDInitialCond`, `IsRDBoundaryCond`, `IsRDPhysicalTrajectory`,
    `IsRDIBVPSolution`, `isRDSolution_const_space_iff`, `isRDInitialCond_const_space_iff`.
  - Section 4 (`\label{sec4}`, lines 1111–1117): `ptInventoryDensity`,
    `hasDerivAt_ptInventoryDensity_of_isRDSolution`, `integral_deriv_ptInventoryDensity`,
    `integral_deriv_ptInventoryDensity_of_DPt_eq_zero`, `integral_deriv_ptInventoryDensity_neg`,
    `deriv_conc_right_endpoint_nonpos`,
    `integral_deriv_ptInventoryDensity_nonpos_of_isRDIBVPSolution`,
    `IsRDSolution.toNonDiffusiveODESolution_of_DPt_eq_zero`.
  - Appendix A (`\label{A}`, `\eqref{A1}`, `\eqref{A1a}`–`\eqref{A1d}`, `\eqref{A2}`,
    `\eqref{A3}`, lines 1252–1320): `IsNonDiffusiveODESolution`, `IsNonDiffusiveInitialCond`,
    `IsNonDiffusiveCauchySolution`, `hasDerivAt_ptInventoryDensity_zero`,
    `ptInventoryDensity_eq_initial`, `concFromDiam`, `conc_eq_first_integral`,
    `isNonDiffusiveODESolution_iff_isReducedDiamThetaODE`, `diamFromConc`,
    `isNonDiffusiveODESolution_iff_isReducedConcThetaODE`, `hasDerivAt_log_theta_mul_diam_sq`,
    `theta_eq_of_rOxide_eq_zero`, `theta_eq_zero_of_rOxide_eq_zero`,
    `isNonDiffusiveConcDiamODE_iff_eq_initial_of_theta_eq_one`,
    `tableOneCatalyst_fullOxide_isNonDiffusiveODESolution`,
    `tableOneCatalyst_fullOxide_isRDSolution`, `tableOneCatalyst_fullOxide_isRDBoundaryCond`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_09768.PtDegradation

/-! ### 1. Governing Reaction-Diffusion Initial-Boundary Value Problem -/

/-- Interior classical solution of the coupled platinum dissolution, nanoparticle shrinkage, and
platinum oxide coverage reaction-diffusion system on $(0, t_{\max}) \times (0, L)$. -/
def IsRDSolution (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, ∀ x ∈ Ioo 0 P.L,
    DifferentiableAt ℝ (fun s ↦ c s x) t ∧ DifferentiableAt ℝ (fun s ↦ d s x) t ∧
    DifferentiableAt ℝ (fun s ↦ θ s x) t ∧ DifferentiableAt ℝ (c t) x ∧
    DifferentiableAt ℝ (deriv (c t)) x ∧
    deriv (fun s ↦ c s x) t - Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x =
      P.B3 * (d t x) ^ 2 * P.rDissol T (c t x) (d t x) (θ t x) (V t) ∧
    deriv (fun s ↦ d s x) t = -P.Omega * P.rDissol T (c t x) (d t x) (θ t x) (V t) ∧
    deriv (fun s ↦ θ s x) t + (2 * θ t x / d t x) * deriv (fun s ↦ d s x) t =
      P.rOxide T (θ t x) (V t) / P.Gamma

theorem isRDSolution_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) :
    IsRDSolution P T V tMax c d θ =
      (∀ t ∈ Ioo 0 tMax, ∀ x ∈ Ioo 0 P.L,
        DifferentiableAt ℝ (fun s ↦ c s x) t ∧ DifferentiableAt ℝ (fun s ↦ d s x) t ∧
        DifferentiableAt ℝ (fun s ↦ θ s x) t ∧ DifferentiableAt ℝ (c t) x ∧
        DifferentiableAt ℝ (deriv (c t)) x ∧
        deriv (fun s ↦ c s x) t - Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x =
          P.B3 * (d t x) ^ 2 * P.rDissol T (c t x) (d t x) (θ t x) (V t) ∧
        deriv (fun s ↦ d s x) t = -P.Omega * P.rDissol T (c t x) (d t x) (θ t x) (V t) ∧
        deriv (fun s ↦ θ s x) t + (2 * θ t x / d t x) * deriv (fun s ↦ d s x) t =
          P.rOxide T (θ t x) (V t) / P.Gamma) := by rfl

@[simp, grind =]
theorem isRDSolution_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) :
    IsRDSolution P T V tMax c d θ ↔
      ∀ t ∈ Ioo 0 tMax, ∀ x ∈ Ioo 0 P.L,
        DifferentiableAt ℝ (fun s ↦ c s x) t ∧ DifferentiableAt ℝ (fun s ↦ d s x) t ∧
        DifferentiableAt ℝ (fun s ↦ θ s x) t ∧ DifferentiableAt ℝ (c t) x ∧
        DifferentiableAt ℝ (deriv (c t)) x ∧
        deriv (fun s ↦ c s x) t - Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x =
          P.B3 * (d t x) ^ 2 * P.rDissol T (c t x) (d t x) (θ t x) (V t) ∧
        deriv (fun s ↦ d s x) t = -P.Omega * P.rDissol T (c t x) (d t x) (θ t x) (V t) ∧
        deriv (fun s ↦ θ s x) t + (2 * θ t x / d t x) * deriv (fun s ↦ d s x) t =
          P.rOxide T (θ t x) (V t) / P.Gamma := by rfl

namespace IsRDSolution

/-- Time differentiability of $s \mapsto c(s, x)$ at interior points $(t, x)$. -/
theorem differentiableAt_conc_time {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (h : IsRDSolution P T V tMax c d θ) {t x : ℝ}
    (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) : DifferentiableAt ℝ (fun s ↦ c s x) t :=
  (h t ht x hx).1

/-- Time differentiability of $s \mapsto d(s, x)$ at interior points $(t, x)$. -/
theorem differentiableAt_diam_time {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (h : IsRDSolution P T V tMax c d θ) {t x : ℝ}
    (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) : DifferentiableAt ℝ (fun s ↦ d s x) t :=
  (h t ht x hx).2.1

/-- Time differentiability of $s \mapsto \theta(s, x)$ at interior points $(t, x)$. -/
theorem differentiableAt_theta_time {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (h : IsRDSolution P T V tMax c d θ) {t x : ℝ}
    (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) : DifferentiableAt ℝ (fun s ↦ θ s x) t :=
  (h t ht x hx).2.2.1

/-- Spatial differentiability of $y \mapsto c(t, y)$ at interior points $(t, x)$. -/
theorem differentiableAt_conc_space {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (h : IsRDSolution P T V tMax c d θ) {t x : ℝ}
    (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) : DifferentiableAt ℝ (c t) x :=
  (h t ht x hx).2.2.2.1

/-- Second-order spatial differentiability of $y \mapsto c(t, y)$ at interior points $(t, x)$. -/
theorem differentiableAt_deriv_conc_space {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (h : IsRDSolution P T V tMax c d θ) {t x : ℝ}
    (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) : DifferentiableAt ℝ (deriv (c t)) x :=
  (h t ht x hx).2.2.2.2.1

/-- Governing $\mathrm{Pt}^{2+}$ reaction-diffusion balance at interior points $(t, x)$. -/
theorem conc_pde {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ}
    (h : IsRDSolution P T V tMax c d θ) {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    deriv (fun s ↦ c s x) t - Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x =
      P.B3 * (d t x) ^ 2 * P.rDissol T (c t x) (d t x) (θ t x) (V t) :=
  (h t ht x hx).2.2.2.2.2.1

/-- Governing Pt nanoparticle diameter shrinkage rate at interior points $(t, x)$. -/
theorem diam_pde {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ}
    (h : IsRDSolution P T V tMax c d θ) {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    deriv (fun s ↦ d s x) t = -P.Omega * P.rDissol T (c t x) (d t x) (θ t x) (V t) :=
  (h t ht x hx).2.2.2.2.2.2.1

/-- Governing PtO coverage balance at interior points $(t, x)$. -/
theorem theta_pde {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ}
    (h : IsRDSolution P T V tMax c d θ) {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    deriv (fun s ↦ θ s x) t + (2 * θ t x / d t x) * deriv (fun s ↦ d s x) t =
      P.rOxide T (θ t x) (V t) / P.Gamma :=
  (h t ht x hx).2.2.2.2.2.2.2

/-- `HasDerivAt` form of the $\mathrm{Pt}^{2+}$ concentration time derivative at $(t, x)$. -/
theorem hasDerivAt_conc_time {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ}
    (h : IsRDSolution P T V tMax c d θ) {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (fun s ↦ c s x)
      (Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x +
        P.B3 * (d t x) ^ 2 * P.rDissol T (c t x) (d t x) (θ t x) (V t)) t :=
  (h.differentiableAt_conc_time ht hx).hasDerivAt.congr_deriv (by linarith [h.conc_pde ht hx])

/-- `HasDerivAt` form of the nanoparticle diameter time derivative at $(t, x)$. -/
theorem hasDerivAt_diam_time {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ}
    (h : IsRDSolution P T V tMax c d θ) {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (fun s ↦ d s x) (-P.Omega * P.rDissol T (c t x) (d t x) (θ t x) (V t)) t :=
  (h.differentiableAt_diam_time ht hx).hasDerivAt.congr_deriv (h.diam_pde ht hx)

end IsRDSolution

/-- Uniform initial condition across $[0, L]$: $c(0, x) = 0$, $d(0, x) = d_{\mathrm{Pt}}$, and
$\theta(0, x) = 0$. -/
def IsRDInitialCond (P : PtCatalyst) (c d θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 P.L, c 0 x = 0 ∧ d 0 x = P.dPt ∧ θ 0 x = 0

theorem isRDInitialCond_def (P : PtCatalyst) (c d θ : ℝ → ℝ → ℝ) :
    IsRDInitialCond P c d θ = (∀ x ∈ Icc 0 P.L, c 0 x = 0 ∧ d 0 x = P.dPt ∧ θ 0 x = 0) := by rfl

@[simp, grind =]
theorem isRDInitialCond_iff (P : PtCatalyst) (c d θ : ℝ → ℝ → ℝ) :
    IsRDInitialCond P c d θ ↔ ∀ x ∈ Icc 0 P.L, c 0 x = 0 ∧ d 0 x = P.dPt ∧ θ 0 x = 0 := by rfl

/-- Whenever $d_{\mathrm{Pt}} \ge 0$, the initial data satisfy `IsPhysicalState` across $[0, L]$. -/
theorem isPhysicalState_initial_of_isRDInitialCond {P : PtCatalyst} {c d θ : ℝ → ℝ → ℝ}
    (hinit : IsRDInitialCond P c d θ) (hdPt : 0 ≤ P.dPt) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    IsPhysicalState (c 0 x) (d 0 x) (θ 0 x) := by
  rcases hinit x hx with ⟨hc0, hd0, hθ0⟩
  rw [isPhysicalState_iff, hc0, hd0, hθ0]
  exact ⟨le_rfl, hdPt, le_rfl, zero_le_one⟩

/-- Mixed Neumann–Dirichlet boundary conditions: $\partial_x c(t, 0) = 0$ at $x = 0$ and
$c(t, L) = 0$ at $x = L$ for $t \in (0, t_{\max})$. -/
def IsRDBoundaryCond (P : PtCatalyst) (tMax : ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ (c t) 0 ∧ deriv (c t) 0 = 0 ∧ c t P.L = 0

theorem isRDBoundaryCond_def (P : PtCatalyst) (tMax : ℝ) (c : ℝ → ℝ → ℝ) :
    IsRDBoundaryCond P tMax c =
      (∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ (c t) 0 ∧ deriv (c t) 0 = 0 ∧ c t P.L = 0) := by rfl

@[simp, grind =]
theorem isRDBoundaryCond_iff (P : PtCatalyst) (tMax : ℝ) (c : ℝ → ℝ → ℝ) :
    IsRDBoundaryCond P tMax c ↔
      ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ (c t) 0 ∧ deriv (c t) 0 = 0 ∧ c t P.L = 0 := by rfl

/-- Space-time physical admissibility of $(c, d, \theta)$ on $[0, t_{\max}] \times [0, L]$. -/
def IsRDPhysicalTrajectory (P : PtCatalyst) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 tMax, ∀ x ∈ Icc 0 P.L, IsPhysicalState (c t x) (d t x) (θ t x)

theorem isRDPhysicalTrajectory_def (P : PtCatalyst) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) :
    IsRDPhysicalTrajectory P tMax c d θ =
      (∀ t ∈ Icc 0 tMax, ∀ x ∈ Icc 0 P.L, IsPhysicalState (c t x) (d t x) (θ t x)) := by rfl

@[simp, grind =]
theorem isRDPhysicalTrajectory_iff (P : PtCatalyst) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) :
    IsRDPhysicalTrajectory P tMax c d θ ↔
      ∀ t ∈ Icc 0 tMax, ∀ x ∈ Icc 0 P.L, IsPhysicalState (c t x) (d t x) (θ t x) := by rfl

/-- Physically admissible solution of the governing reaction-diffusion initial-boundary value
problem on $[0, t_{\max}] \times [0, L]$. -/
def IsRDIBVPSolution (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) : Prop :=
  IsRDPhysicalTrajectory P tMax c d θ ∧ IsRDSolution P T V tMax c d θ ∧
    IsRDInitialCond P c d θ ∧ IsRDBoundaryCond P tMax c

theorem isRDIBVPSolution_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) :
    IsRDIBVPSolution P T V tMax c d θ =
      (IsRDPhysicalTrajectory P tMax c d θ ∧ IsRDSolution P T V tMax c d θ ∧
        IsRDInitialCond P c d θ ∧ IsRDBoundaryCond P tMax c) := by rfl

@[simp, grind =]
theorem isRDIBVPSolution_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c d θ : ℝ → ℝ → ℝ) :
    IsRDIBVPSolution P T V tMax c d θ ↔
      IsRDPhysicalTrajectory P tMax c d θ ∧ IsRDSolution P T V tMax c d θ ∧
        IsRDInitialCond P c d θ ∧ IsRDBoundaryCond P tMax c := by rfl

/-! ### 2. Local & Global Reaction-Diffusion Mass Balance and Oxide Surface Law -/

/-- Total platinum volume-inventory proxy density $\Omega c + \frac{B_3}{3} d^3$ per unit ionomer
volume, combining dissolved $\mathrm{Pt}^{2+}$ ions and solid spherical Pt nanoparticles. -/
def ptInventoryDensity (P : PtCatalyst) (c d : ℝ) : ℝ :=
  P.Omega * c + (P.B3 / 3) * d ^ 3

theorem ptInventoryDensity_def (P : PtCatalyst) (c d : ℝ) :
    ptInventoryDensity P c d = P.Omega * c + (P.B3 / 3) * d ^ 3 := by rfl

@[simp, grind =]
theorem ptInventoryDensity_zero_left (P : PtCatalyst) (d : ℝ) :
    ptInventoryDensity P 0 d = (P.B3 / 3) * d ^ 3 := by rw [ptInventoryDensity_def]; ring

@[simp, grind =]
theorem ptInventoryDensity_zero_right (P : PtCatalyst) (c : ℝ) :
    ptInventoryDensity P c 0 = P.Omega * c := by rw [ptInventoryDensity_def]; ring

/-- Representation of `ptInventoryDensity` via dissolved $\mathrm{Pt}^{2+}$ concentration and the
normalized solid nanoparticle mass ratio `ptMassRatio` when $d_{\mathrm{Pt}} \neq 0$. -/
theorem ptInventoryDensity_eq_add_ptMassRatio {P : PtCatalyst} (hdPt : P.dPt ≠ 0) (c d : ℝ) :
    ptInventoryDensity P c d = P.Omega * c + (P.epsPt / P.eps) * ptMassRatio P.dPt d := by
  rw [ptInventoryDensity_def, ptMassRatio_eq_cube_div hdPt]
  have hd3 : P.dPt ^ 3 ≠ 0 := pow_ne_zero 3 hdPt
  have hsolid : (P.B3 / 3) * d ^ 3 = ((P.B3 * P.dPt ^ 3) / 3) * (d / P.dPt) ^ 3 := by
    field_simp [hd3]
  rw [hsolid, P.B3_mul_dPt_cube hdPt]; ring

/-- At the initial state $(c, d) = (0, d_{\mathrm{Pt}})$ with $d_{\mathrm{Pt}} \neq 0$, total
platinum inventory density equals $\varepsilon_{\mathrm{Pt}} / \varepsilon$. -/
theorem ptInventoryDensity_initial_eq_epsPt_div_eps {P : PtCatalyst} (hdPt : P.dPt ≠ 0) :
    ptInventoryDensity P 0 P.dPt = P.epsPt / P.eps := by
  rw [ptInventoryDensity_eq_add_ptMassRatio hdPt, ptMassRatio_self hdPt]; ring

/-- Chain-rule time derivative of $s \mapsto \Omega c(s) + \frac{B_3}{3} d(s)^3$. -/
theorem hasDerivAt_ptInventoryDensity (P : PtCatalyst) {c d : ℝ → ℝ} {c' d' t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ ptInventoryDensity P (c s) (d s))
      (P.Omega * c' + P.B3 * (d t) ^ 2 * d') t :=
  ((hc.const_mul P.Omega).add ((hd.pow 3).const_mul (P.B3 / 3))).congr_deriv (by ring)

/-- Local reaction-diffusion platinum conservation law: at every interior point
$(t, x) \in (0, t_{\max}) \times (0, L)$, the reaction source terms cancel and
$\partial_t (\Omega c + \frac{B_3}{3} d^3) = \Omega \sqrt{\varepsilon} D_{\mathrm{Pt}}
\partial_{xx} c(t, x)$. -/
theorem hasDerivAt_ptInventoryDensity_of_isRDSolution {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ)
    {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (fun s ↦ ptInventoryDensity P (c s x) (d s x))
      (P.Omega * Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x) t :=
  (hasDerivAt_ptInventoryDensity P (hsol.hasDerivAt_conc_time ht hx)
    (hsol.hasDerivAt_diam_time ht hx)).congr_deriv (by ring)

/-- `deriv` form of the local reaction-diffusion platinum conservation law. -/
theorem deriv_ptInventoryDensity_of_isRDSolution {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ)
    {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) :
    deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t =
      P.Omega * Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x :=
  (hasDerivAt_ptInventoryDensity_of_isRDSolution hsol ht hx).deriv

/-- Global catalyst-layer platinum mass balance across $[0, L]$: under the zero-flux Neumann
condition $\partial_x c(t, 0) = 0$, the integrated rate of change of platinum inventory equals
$\Omega \sqrt{\varepsilon} D_{\mathrm{Pt}} \partial_x c(t, L)$. -/
theorem integral_deriv_ptInventoryDensity {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ) (hbc : IsRDBoundaryCond P tMax c)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hL : 0 ≤ P.L) (hcont : ContinuousOn (deriv (c t)) (Icc 0 P.L))
    (hint : IntervalIntegrable (deriv (deriv (c t))) volume 0 P.L) :
    ∫ x in 0..P.L, deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t =
      P.Omega * Real.sqrt P.eps * P.DPt * deriv (c t) P.L := by
  have hcongr : ∫ x in 0..P.L, deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t =
      ∫ x in 0..P.L, P.Omega * Real.sqrt P.eps * P.DPt * deriv (deriv (c t)) x :=
    intervalIntegral.integral_congr_Ioo_of_le hL
      (fun x hx ↦ deriv_ptInventoryDensity_of_isRDSolution hsol ht hx)
  have hftc : ∫ x in 0..P.L, deriv (deriv (c t)) x = deriv (c t) P.L - deriv (c t) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont
      (fun x hx ↦ (hsol.differentiableAt_deriv_conc_space ht hx).hasDerivAt) hint
  rw [hcongr, intervalIntegral.integral_const_mul, hftc, (hbc t ht).2.1, sub_zero]

/-- Without ionomer diffusion ($D_{\mathrm{Pt}} = 0$), the integrated rate of change of total
platinum inventory across $[0, L]$ vanishes identically at every $t \in (0, t_{\max})$. -/
theorem integral_deriv_ptInventoryDensity_of_DPt_eq_zero {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hL : 0 ≤ P.L) (hDPt : P.DPt = 0) :
    ∫ x in 0..P.L, deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t = 0 := by
  have hcongr : ∫ x in 0..P.L, deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t =
      ∫ _ in 0..P.L, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hL (fun x hx ↦ ?_)
    rw [deriv_ptInventoryDensity_of_isRDSolution hsol ht hx, hDPt]; ring
  rw [hcongr, intervalIntegral.integral_zero]

/-- Whenever $\Omega > 0$, $\varepsilon > 0$, $D_{\mathrm{Pt}} > 0$, and $\partial_x c(t, L) < 0$
(outgoing diffusive $\mathrm{Pt}^{2+}$ flux into the membrane at $x = L$), the integrated
catalyst-layer platinum inventory decreases strictly. -/
theorem integral_deriv_ptInventoryDensity_neg {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ) (hbc : IsRDBoundaryCond P tMax c)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hL : 0 < P.L) (hcont : ContinuousOn (deriv (c t)) (Icc 0 P.L))
    (hint : IntervalIntegrable (deriv (deriv (c t))) volume 0 P.L)
    (hOmega : 0 < P.Omega) (heps : 0 < P.eps) (hDPt : 0 < P.DPt) (hflux : deriv (c t) P.L < 0) :
    ∫ x in 0..P.L, deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t < 0 := by
  rw [integral_deriv_ptInventoryDensity hsol hbc ht hL.le hcont hint]
  have hsqrt : 0 < Real.sqrt P.eps := Real.sqrt_pos.mpr heps
  exact mul_neg_of_pos_of_neg (by positivity) hflux

/-- Any concentration profile nonnegative on $[0, L]$ ($L > 0$) with $c(L) = 0$ and differentiable
at $L$ satisfies $\partial_x c(L) \le 0$. -/
theorem deriv_conc_right_endpoint_nonpos {L : ℝ} {c : ℝ → ℝ} (hL : 0 < L)
    (hnonneg : ∀ x ∈ Icc 0 L, 0 ≤ c x) (hcL : c L = 0) (hdiff : DifferentiableAt ℝ c L) :
    deriv c L ≤ 0 := by
  refine le_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hL)] with u hu
  have hcu : 0 ≤ c (L + u) - c L := by
    rw [hcL, sub_zero]; exact hnonneg (L + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simpa only [smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.2.le) hcu

/-- Global catalyst-layer platinum dissipation inequality for physically admissible solutions of
`IsRDIBVPSolution` when $L > 0$, $\Omega \ge 0$, and $D_{\mathrm{Pt}} \ge 0$. -/
theorem integral_deriv_ptInventoryDensity_nonpos_of_isRDIBVPSolution {P : PtCatalyst} {T : ℝ}
    {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hibvp : IsRDIBVPSolution P T V tMax c d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hL : 0 < P.L) (hOmega : 0 ≤ P.Omega) (hDPt : 0 ≤ P.DPt)
    (hdiffL : DifferentiableAt ℝ (c t) P.L) (hcont : ContinuousOn (deriv (c t)) (Icc 0 P.L))
    (hint : IntervalIntegrable (deriv (deriv (c t))) volume 0 P.L) :
    ∫ x in 0..P.L, deriv (fun s ↦ ptInventoryDensity P (c s x) (d s x)) t ≤ 0 := by
  rcases hibvp with ⟨hphys, hsol, _, hbc⟩
  rw [integral_deriv_ptInventoryDensity hsol hbc ht hL.le hcont hint]
  have hderiv_le := deriv_conc_right_endpoint_nonpos hL
    (fun x hx ↦ (hphys t ⟨ht.1.le, ht.2.le⟩ x hx).conc_nonneg) (hbc t ht).2.2 hdiffL
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hOmega (Real.sqrt_nonneg P.eps)) hDPt) hderiv_le

private lemma hasDerivAt_mul_sq_of_oxide_eq {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {d θ : ℝ → ℝ}
    {t : ℝ} (hd : DifferentiableAt ℝ d t) (hθ : DifferentiableAt ℝ θ t) (hd_ne : d t ≠ 0)
    (heq : deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma) :
    HasDerivAt (fun s ↦ θ s * (d s) ^ 2) ((d t) ^ 2 * P.rOxide T (θ t) (V t) / P.Gamma) t := by
  have hprod : HasDerivAt (fun s ↦ θ s * (d s) ^ 2)
      (deriv θ t * (d t) ^ 2 + θ t * (2 * (d t) ^ (2 - 1) * deriv d t)) t :=
    hθ.hasDerivAt.mul (hd.hasDerivAt.pow 2)
  refine hprod.congr_deriv ?_
  have hfac : deriv θ t * (d t) ^ 2 + θ t * (2 * (d t) ^ (2 - 1) * deriv d t) =
      (d t) ^ 2 * (deriv θ t + (2 * θ t / d t) * deriv d t) := by field_simp [hd_ne]; ring
  rw [hfac, heq, mul_div_assoc]

/-- Local surface-area-weighted PtO formation law $\partial_t (\theta d^2) = d^2 r_{\mathrm{oxide}}
/ \Gamma$ at interior points $(t, x)$ with $d(t, x) \neq 0$. -/
theorem hasDerivAt_theta_mul_diam_sq_of_isRDSolution {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ)
    {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) (hd_ne : d t x ≠ 0) :
    HasDerivAt (fun s ↦ θ s x * (d s x) ^ 2)
      ((d t x) ^ 2 * P.rOxide T (θ t x) (V t) / P.Gamma) t :=
  hasDerivAt_mul_sq_of_oxide_eq (hsol.differentiableAt_diam_time ht hx)
    (hsol.differentiableAt_theta_time ht hx) hd_ne (hsol.theta_pde ht hx)

/-- `deriv` form of the interior surface-area-weighted PtO formation law. -/
theorem deriv_theta_mul_diam_sq_of_isRDSolution {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ)
    {t x : ℝ} (ht : t ∈ Ioo 0 tMax) (hx : x ∈ Ioo 0 P.L) (hd_ne : d t x ≠ 0) :
    deriv (fun s ↦ θ s x * (d s x) ^ 2) t = (d t x) ^ 2 * P.rOxide T (θ t x) (V t) / P.Gamma :=
  (hasDerivAt_theta_mul_diam_sq_of_isRDSolution hsol ht hx hd_ne).deriv

/-! ### 3. Non-Diffusive Reaction ODE System and Spatially Homogeneous Bridge -/

/-- Coupled non-diffusive $(c, d)$ dissolution/redeposition subsystem on $(0, t_{\max})$ for a
given oxide coverage trajectory $\theta$. -/
def IsNonDiffusiveConcDiamODE (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧
    deriv c t = P.B3 * (d t) ^ 2 *
      (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
        c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
    deriv d t = -P.Omega *
      (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
        c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t))

theorem isNonDiffusiveConcDiamODE_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveConcDiamODE P T V tMax c d θ =
      (∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧
        deriv c t = P.B3 * (d t) ^ 2 *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv d t = -P.Omega *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t))) := by rfl

@[simp, grind =]
theorem isNonDiffusiveConcDiamODE_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveConcDiamODE P T V tMax c d θ ↔
      ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧
        deriv c t = P.B3 * (d t) ^ 2 *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv d t = -P.Omega *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) := by rfl

/-- Characterization of `IsNonDiffusiveConcDiamODE` in terms of `P.rDissol`. -/
theorem isNonDiffusiveConcDiamODE_iff_rDissol (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveConcDiamODE P T V tMax c d θ ↔
      ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧
        deriv c t = P.B3 * (d t) ^ 2 * P.rDissol T (c t) (d t) (θ t) (V t) ∧
        deriv d t = -P.Omega * P.rDissol T (c t) (d t) (θ t) (V t) := by
  simp only [isNonDiffusiveConcDiamODE_iff, ← P.rDissol_eq_sub]

/-- Non-diffusive PtO surface coverage ODE on $(0, t_{\max})$ coupled to particle diameter $d$. -/
def IsNonDiffusiveOxideODE (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (d θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
    deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma

theorem isNonDiffusiveOxideODE_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (d θ : ℝ → ℝ) :
    IsNonDiffusiveOxideODE P T V tMax d θ =
      (∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma) := by rfl

@[simp, grind =]
theorem isNonDiffusiveOxideODE_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (d θ : ℝ → ℝ) :
    IsNonDiffusiveOxideODE P T V tMax d θ ↔
      ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma := by rfl

/-- Classical solution $(c, d, \theta)$ of the full non-diffusive nonlinear reaction ODE system on
$(0, t_{\max})$. -/
def IsNonDiffusiveODESolution (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax,
    DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
    deriv c t = P.B3 * (d t) ^ 2 *
      (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
        c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
    deriv d t = -P.Omega *
      (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
        c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
    deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma

theorem isNonDiffusiveODESolution_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveODESolution P T V tMax c d θ =
      (∀ t ∈ Ioo 0 tMax,
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv c t = P.B3 * (d t) ^ 2 *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv d t = -P.Omega *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma) := by rfl

@[simp, grind =]
theorem isNonDiffusiveODESolution_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveODESolution P T V tMax c d θ ↔
      ∀ t ∈ Ioo 0 tMax,
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv c t = P.B3 * (d t) ^ 2 *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv d t = -P.Omega *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma := by rfl

/-- Characterization of `IsNonDiffusiveODESolution` in terms of `P.rDissol` and `P.rOxide`. -/
theorem isNonDiffusiveODESolution_iff_rDissol (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveODESolution P T V tMax c d θ ↔
      ∀ t ∈ Ioo 0 tMax,
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv c t = P.B3 * (d t) ^ 2 * P.rDissol T (c t) (d t) (θ t) (V t) ∧
        deriv d t = -P.Omega * P.rDissol T (c t) (d t) (θ t) (V t) ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma := by
  simp only [isNonDiffusiveODESolution_iff, ← P.rDissol_eq_sub]

/-- Decomposition of `IsNonDiffusiveODESolution` into `IsNonDiffusiveConcDiamODE` and
`IsNonDiffusiveOxideODE`. -/
theorem isNonDiffusiveODESolution_iff_concDiam_and_oxide (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ)
    (tMax : ℝ) (c d θ : ℝ → ℝ) :
    IsNonDiffusiveODESolution P T V tMax c d θ ↔
      IsNonDiffusiveConcDiamODE P T V tMax c d θ ∧ IsNonDiffusiveOxideODE P T V tMax d θ :=
  ⟨fun h ↦ ⟨fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.2.1, (h t ht).2.2.2.2.1⟩,
      fun t ht ↦ ⟨(h t ht).2.1, (h t ht).2.2.1, (h t ht).2.2.2.2.2⟩⟩,
    fun ⟨hcd, hox⟩ t ht ↦ ⟨(hcd t ht).1, (hcd t ht).2.1, (hox t ht).2.1,
      (hcd t ht).2.2.1, (hcd t ht).2.2.2, (hox t ht).2.2⟩⟩

namespace IsNonDiffusiveODESolution

/-- Extraction of the $(c, d)$ dissolution/redeposition ODE subsystem. -/
theorem toConcDiamODE {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ}
    (h : IsNonDiffusiveODESolution P T V tMax c d θ) : IsNonDiffusiveConcDiamODE P T V tMax c d θ :=
  ((isNonDiffusiveODESolution_iff_concDiam_and_oxide P T V tMax c d θ).mp h).1

/-- Extraction of the $(d, \theta)$ oxide surface coverage ODE subsystem. -/
theorem toOxideODE {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ}
    (h : IsNonDiffusiveODESolution P T V tMax c d θ) : IsNonDiffusiveOxideODE P T V tMax d θ :=
  ((isNonDiffusiveODESolution_iff_concDiam_and_oxide P T V tMax c d θ).mp h).2

/-- Restriction of a non-diffusive ODE solution from $(0, t_{\max})$ to $(0, t_1)$ ($t_1 \le
t_{\max}$). -/
theorem mono {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t₁ tMax : ℝ} {c d θ : ℝ → ℝ}
    (h : IsNonDiffusiveODESolution P T V tMax c d θ) (hle : t₁ ≤ tMax) :
    IsNonDiffusiveODESolution P T V t₁ c d θ :=
  fun t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩

end IsNonDiffusiveODESolution

/-- Initial condition $c(0) = 0$, $d(0) = d_{\mathrm{Pt}}$, $\theta(0) = 0$ for the non-diffusive
ODE system. -/
def IsNonDiffusiveInitialCond (P : PtCatalyst) (c d θ : ℝ → ℝ) : Prop :=
  c 0 = 0 ∧ d 0 = P.dPt ∧ θ 0 = 0

theorem isNonDiffusiveInitialCond_def (P : PtCatalyst) (c d θ : ℝ → ℝ) :
    IsNonDiffusiveInitialCond P c d θ = (c 0 = 0 ∧ d 0 = P.dPt ∧ θ 0 = 0) := by rfl

@[simp, grind =]
theorem isNonDiffusiveInitialCond_iff (P : PtCatalyst) (c d θ : ℝ → ℝ) :
    IsNonDiffusiveInitialCond P c d θ ↔ c 0 = 0 ∧ d 0 = P.dPt ∧ θ 0 = 0 := by rfl

/-- Whenever $d_{\mathrm{Pt}} \ge 0$, the initial values $(c(0), d(0), \theta(0))$ satisfy
`IsPhysicalState`. -/
theorem isPhysicalState_initial_of_isNonDiffusiveInitialCond {P : PtCatalyst} {c d θ : ℝ → ℝ}
    (hinit : IsNonDiffusiveInitialCond P c d θ) (hdPt : 0 ≤ P.dPt) :
    IsPhysicalState (c 0) (d 0) (θ 0) := by
  rcases hinit with ⟨hc0, hd0, hθ0⟩
  rw [isPhysicalState_iff, hc0, hd0, hθ0]
  exact ⟨le_rfl, hdPt, le_rfl, zero_le_one⟩

/-- Physically admissible solution of the non-diffusive Cauchy problem on $[0, t_{\max}]$. -/
def IsNonDiffusiveCauchySolution (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 tMax, IsPhysicalState (c t) (d t) (θ t)) ∧
    IsNonDiffusiveODESolution P T V tMax c d θ ∧ IsNonDiffusiveInitialCond P c d θ

theorem isNonDiffusiveCauchySolution_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveCauchySolution P T V tMax c d θ =
      ((∀ t ∈ Icc 0 tMax, IsPhysicalState (c t) (d t) (θ t)) ∧
        IsNonDiffusiveODESolution P T V tMax c d θ ∧ IsNonDiffusiveInitialCond P c d θ) := by rfl

@[simp, grind =]
theorem isNonDiffusiveCauchySolution_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsNonDiffusiveCauchySolution P T V tMax c d θ ↔
      (∀ t ∈ Icc 0 tMax, IsPhysicalState (c t) (d t) (θ t)) ∧
        IsNonDiffusiveODESolution P T V tMax c d θ ∧ IsNonDiffusiveInitialCond P c d θ := by rfl

/-- Spatially homogeneous embedding bridge: for $L > 0$, $(t, x) \mapsto (c(t), d(t), \theta(t))$
solves `IsRDSolution` on $(0, t_{\max}) \times (0, L)$ if and only if $(c, d, \theta)$ solves
`IsNonDiffusiveODESolution` on $(0, t_{\max})$. -/
theorem isRDSolution_const_space_iff {P : PtCatalyst} (hL : 0 < P.L) (T : ℝ) (V : ℝ → ℝ)
    (tMax : ℝ) (c d θ : ℝ → ℝ) :
    IsRDSolution P T V tMax (fun t _ ↦ c t) (fun t _ ↦ d t) (fun t _ ↦ θ t) ↔
      IsNonDiffusiveODESolution P T V tMax c d θ := by
  rw [isRDSolution_iff, isNonDiffusiveODESolution_iff_rDissol]
  have hderiv_const : ∀ a : ℝ, deriv (fun _ : ℝ ↦ a) = fun _ ↦ (0 : ℝ) := fun a ↦ by
    ext y; exact deriv_const y a
  constructor
  · intro hRD t ht
    rcases hRD t ht (P.L / 2) ⟨half_pos hL, half_lt_self hL⟩ with
      ⟨hc, hd, hθ, _, _, hc_eq, hd_eq, hθ_eq⟩
    rw [hderiv_const (c t), hderiv_const 0] at hc_eq
    exact ⟨hc, hd, hθ, by linarith, hd_eq, hθ_eq⟩
  · intro hODE t ht _ _
    rcases hODE t ht with ⟨hc, hd, hθ, hc_eq, hd_eq, hθ_eq⟩
    refine ⟨hc, hd, hθ, differentiableAt_const (c t), ?_, ?_, hd_eq, hθ_eq⟩
    · rw [hderiv_const (c t)]; exact differentiableAt_const 0
    · rw [hderiv_const (c t), hderiv_const 0]; linarith

/-- Initial-condition bridge for spatially homogeneous fields when $L \ge 0$. -/
theorem isRDInitialCond_const_space_iff {P : PtCatalyst} (hL : 0 ≤ P.L) (c d θ : ℝ → ℝ) :
    IsRDInitialCond P (fun t _ ↦ c t) (fun t _ ↦ d t) (fun t _ ↦ θ t) ↔
      IsNonDiffusiveInitialCond P c d θ :=
  ⟨fun h ↦ h 0 ⟨le_rfl, hL⟩, fun h _ _ ↦ h⟩

/-- Physical-trajectory bridge for spatially homogeneous fields when $L \ge 0$. -/
theorem isRDPhysicalTrajectory_const_space_iff {P : PtCatalyst} (hL : 0 ≤ P.L) (tMax : ℝ)
    (c d θ : ℝ → ℝ) :
    IsRDPhysicalTrajectory P tMax (fun t _ ↦ c t) (fun t _ ↦ d t) (fun t _ ↦ θ t) ↔
      ∀ t ∈ Icc 0 tMax, IsPhysicalState (c t) (d t) (θ t) :=
  ⟨fun h t ht ↦ h t ht 0 ⟨le_rfl, hL⟩, fun h t ht _ _ ↦ h t ht⟩

/-- When ionomer diffusion is absent ($D_{\mathrm{Pt}} = 0$), every interior spatial fiber
$t \mapsto (c(t, x), d(t, x), \theta(t, x))$ ($x \in (0, L)$) of `IsRDSolution` satisfies
`IsNonDiffusiveODESolution`. -/
theorem IsRDSolution.toNonDiffusiveODESolution_of_DPt_eq_zero {P : PtCatalyst} {T : ℝ}
    {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ → ℝ} (hsol : IsRDSolution P T V tMax c d θ)
    (hDPt : P.DPt = 0) {x : ℝ} (hx : x ∈ Ioo 0 P.L) :
    IsNonDiffusiveODESolution P T V tMax (fun t ↦ c t x) (fun t ↦ d t x) (fun t ↦ θ t x) := by
  rw [isNonDiffusiveODESolution_iff_rDissol]
  intro t ht
  have hpde := hsol.conc_pde ht hx; rw [hDPt] at hpde
  exact ⟨hsol.differentiableAt_conc_time ht hx, hsol.differentiableAt_diam_time ht hx,
    hsol.differentiableAt_theta_time ht hx, by linarith, hsol.diam_pde ht hx,
    hsol.theta_pde ht hx⟩

/-! ### 4. Exact First Integral and Two-Variable ODE Reductions -/

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h; linarith

/-- Along any solution of `IsNonDiffusiveConcDiamODE`, `ptInventoryDensity` has zero time
derivative at every $t \in (0, t_{\max})$. -/
theorem hasDerivAt_ptInventoryDensity_zero {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ} (hode : IsNonDiffusiveConcDiamODE P T V tMax c d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) :
    HasDerivAt (fun s ↦ ptInventoryDensity P (c s) (d s)) 0 t := by
  rcases hode t ht with ⟨hc, hd, hc_eq, hd_eq⟩
  refine (hasDerivAt_ptInventoryDensity P hc.hasDerivAt hd.hasDerivAt).congr_deriv ?_
  rw [hc_eq, hd_eq]; ring

/-- Zero time derivative of `ptInventoryDensity` along any `IsNonDiffusiveODESolution`. -/
theorem IsNonDiffusiveODESolution.hasDerivAt_ptInventoryDensity_zero {P : PtCatalyst} {T : ℝ}
    {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ} (hsol : IsNonDiffusiveODESolution P T V tMax c d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) :
    HasDerivAt (fun s ↦ ptInventoryDensity P (c s) (d s)) 0 t :=
  Papers.arxiv_2201_09768.PtDegradation.hasDerivAt_ptInventoryDensity_zero hsol.toConcDiamODE ht

/-- Conservation of `ptInventoryDensity` on $[0, t]$: if $c$ and $d$ are continuous on $[0, t]$
($t \ge 0$) and solve `IsNonDiffusiveConcDiamODE` on $(0, t)$, then
$\Omega c(t) + \frac{B_3}{3} d(t)^3 = \Omega c(0) + \frac{B_3}{3} d(0)^3$. -/
theorem ptInventoryDensity_eq_initial {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ} {c d θ : ℝ → ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn c (Icc 0 t)) (hd : ContinuousOn d (Icc 0 t))
    (hode : IsNonDiffusiveConcDiamODE P T V t c d θ) :
    ptInventoryDensity P (c t) (d t) = ptInventoryDensity P (c 0) (d 0) :=
  eq_of_continuousOn_Icc_of_hasDerivAt_zero ht
    ((continuousOn_const.mul hc).add (continuousOn_const.mul (hd.pow 3)))
    (fun _ hs ↦ hasDerivAt_ptInventoryDensity_zero hode hs)

/-- Conservation of `ptInventoryDensity` across $[0, t_{\max}]$ for continuous solutions of
`IsNonDiffusiveODESolution`. -/
theorem IsNonDiffusiveODESolution.ptInventoryDensity_eq_initial {P : PtCatalyst} {T : ℝ}
    {V : ℝ → ℝ} {tMax : ℝ} {c d θ : ℝ → ℝ} (hsol : IsNonDiffusiveODESolution P T V tMax c d θ)
    (hc : ContinuousOn c (Icc 0 tMax)) (hd : ContinuousOn d (Icc 0 tMax))
    {t : ℝ} (ht : t ∈ Icc 0 tMax) :
    ptInventoryDensity P (c t) (d t) = ptInventoryDensity P (c 0) (d 0) :=
  Papers.arxiv_2201_09768.PtDegradation.ptInventoryDensity_eq_initial ht.1
    (hc.mono (Icc_subset_Icc_right ht.2))
    (hd.mono (Icc_subset_Icc_right ht.2)) (hsol.mono ht.2).toConcDiamODE

/-- First-integral concentration map $c_0 + \frac{B_3}{3\Omega} d_0^3 - \frac{B_3}{3\Omega} d_t^3$
expressing dissolved $\mathrm{Pt}^{2+}$ concentration as a function of nanoparticle diameter. -/
def concFromDiam (P : PtCatalyst) (c0 d0 dt : ℝ) : ℝ :=
  c0 + P.B3 / (3 * P.Omega) * d0 ^ 3 - P.B3 / (3 * P.Omega) * dt ^ 3

theorem concFromDiam_def (P : PtCatalyst) (c0 d0 dt : ℝ) :
    concFromDiam P c0 d0 dt =
      c0 + P.B3 / (3 * P.Omega) * d0 ^ 3 - P.B3 / (3 * P.Omega) * dt ^ 3 := by rfl

@[simp, grind =]
theorem concFromDiam_self (P : PtCatalyst) (c0 d0 : ℝ) : concFromDiam P c0 d0 d0 = c0 := by
  rw [concFromDiam_def]; ring

/-- First integral of the non-diffusive $(c, d)$ system via `concFromDiam` when $\Omega \neq 0$. -/
theorem conc_eq_concFromDiam {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ} {c d θ : ℝ → ℝ}
    (hOmega : P.Omega ≠ 0) (ht : 0 ≤ t) (hc : ContinuousOn c (Icc 0 t))
    (hd : ContinuousOn d (Icc 0 t)) (hode : IsNonDiffusiveConcDiamODE P T V t c d θ) :
    c t = concFromDiam P (c 0) (d 0) (d t) := by
  have hinv := ptInventoryDensity_eq_initial ht hc hd hode
  rw [ptInventoryDensity_def, ptInventoryDensity_def] at hinv
  rw [concFromDiam_def]
  have h3Omega : 3 * P.Omega ≠ 0 := mul_ne_zero three_ne_zero hOmega
  apply mul_left_cancel₀ hOmega
  calc
    P.Omega * c t = P.Omega * c 0 + P.B3 / 3 * (d 0) ^ 3 - P.B3 / 3 * (d t) ^ 3 := by linarith
    _ = P.Omega * (c 0 + P.B3 / (3 * P.Omega) * (d 0) ^ 3 -
          P.B3 / (3 * P.Omega) * (d t) ^ 3) := by field_simp [hOmega, h3Omega]

/-- Explicit first-integral formula $c(t) = c(0) + \frac{B_3}{3\Omega} d(0)^3 -
\frac{B_3}{3\Omega} d(t)^3$ when $\Omega \neq 0$. -/
theorem conc_eq_first_integral {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ} {c d θ : ℝ → ℝ}
    (hOmega : P.Omega ≠ 0) (ht : 0 ≤ t) (hc : ContinuousOn c (Icc 0 t))
    (hd : ContinuousOn d (Icc 0 t)) (hode : IsNonDiffusiveConcDiamODE P T V t c d θ) :
    c t = c 0 + P.B3 / (3 * P.Omega) * (d 0) ^ 3 - P.B3 / (3 * P.Omega) * (d t) ^ 3 :=
  conc_eq_concFromDiam hOmega ht hc hd hode

/-- Under $c(0) = 0, d(0) = d_{\mathrm{Pt}}$, the non-diffusive first integral simplifies to
$c(t) = \frac{B_3}{3\Omega} (d_{\mathrm{Pt}}^3 - d(t)^3)$. -/
theorem conc_eq_of_isNonDiffusiveInitialCond {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ}
    {c d θ : ℝ → ℝ} (hOmega : P.Omega ≠ 0) (ht : 0 ≤ t) (hc : ContinuousOn c (Icc 0 t))
    (hd : ContinuousOn d (Icc 0 t)) (hode : IsNonDiffusiveConcDiamODE P T V t c d θ)
    (hinit : IsNonDiffusiveInitialCond P c d θ) :
    c t = P.B3 / (3 * P.Omega) * (P.dPt ^ 3 - (d t) ^ 3) := by
  rw [conc_eq_first_integral hOmega ht hc hd hode, hinit.1, hinit.2.1]; ring

/-- Affine conservation law $m_{\mathrm{Pt}}(t) = 1 - \frac{\varepsilon \Omega}
{\varepsilon_{\mathrm{Pt}}} c(t)$ relating `ptMassRatio` to dissolved $\mathrm{Pt}^{2+}$
concentration in the non-diffusive system. -/
theorem ptMassRatio_eq_one_sub_conc_of_isNonDiffusiveInitialCond {P : PtCatalyst} {T : ℝ}
    {V : ℝ → ℝ} {t : ℝ} {c d θ : ℝ → ℝ} (hdPt : P.dPt ≠ 0) (heps : P.eps ≠ 0)
    (hepsPt : P.epsPt ≠ 0) (ht : 0 ≤ t) (hc : ContinuousOn c (Icc 0 t))
    (hd : ContinuousOn d (Icc 0 t)) (hode : IsNonDiffusiveConcDiamODE P T V t c d θ)
    (hinit : IsNonDiffusiveInitialCond P c d θ) :
    ptMassRatio P.dPt (d t) = 1 - (P.eps * P.Omega / P.epsPt) * c t := by
  have hinv := ptInventoryDensity_eq_initial ht hc hd hode
  rw [hinit.1, hinit.2.1, ptInventoryDensity_initial_eq_epsPt_div_eps hdPt,
    ptInventoryDensity_eq_add_ptMassRatio hdPt] at hinv
  apply mul_left_cancel₀ (div_ne_zero hepsPt heps)
  calc
    (P.epsPt / P.eps) * ptMassRatio P.dPt (d t) = P.epsPt / P.eps - P.Omega * c t := by linarith
    _ = (P.epsPt / P.eps) * (1 - (P.eps * P.Omega / P.epsPt) * c t) := by
      field_simp [heps, hepsPt]

/-- A priori upper bounds $c(t) \le \frac{B_3}{3\Omega} d_{\mathrm{Pt}}^3$ and
$d(t) \le d_{\mathrm{Pt}}$ for any nonnegative state $(c(t), d(t))$ starting from
$c(0) = 0, d(0) = d_{\mathrm{Pt}}$ when $\Omega > 0$ and $B_3 > 0$. -/
theorem conc_le_and_diam_le_dPt_of_isNonDiffusiveInitialCond {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {t : ℝ} {c d θ : ℝ → ℝ} (hOmega : 0 < P.Omega) (hB3 : 0 < P.B3) (ht : 0 ≤ t)
    (hc : ContinuousOn c (Icc 0 t)) (hd : ContinuousOn d (Icc 0 t))
    (hode : IsNonDiffusiveConcDiamODE P T V t c d θ) (hinit : IsNonDiffusiveInitialCond P c d θ)
    (hc_nonneg : 0 ≤ c t) (hd_nonneg : 0 ≤ d t) :
    c t ≤ P.B3 / (3 * P.Omega) * P.dPt ^ 3 ∧ d t ≤ P.dPt := by
  have hct := conc_eq_of_isNonDiffusiveInitialCond hOmega.ne' ht hc hd hode hinit
  have hk : 0 < P.B3 / (3 * P.Omega) := by positivity
  have hd3_nonneg : 0 ≤ (d t) ^ 3 := pow_nonneg hd_nonneg 3
  have hc_le : c t ≤ P.B3 / (3 * P.Omega) * P.dPt ^ 3 := by rw [hct]; nlinarith
  rw [hct] at hc_nonneg
  have hd3_le : (d t) ^ 3 ≤ P.dPt ^ 3 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hc_nonneg hk)
  exact ⟨hc_le, (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp hd3_le⟩

/-- Reduced two-variable non-diffusive ODE system in $(d, \theta)$ obtained by eliminating $c$ via
`concFromDiam P c0 d0`. -/
def IsReducedDiamThetaODE (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (d θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
    deriv d t = -P.Omega *
      (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
        concFromDiam P c0 d0 (d t) * P.B2 T (d t) (θ t) *
          Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
    deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma

theorem isReducedDiamThetaODE_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (d θ : ℝ → ℝ) :
    IsReducedDiamThetaODE P T V tMax c0 d0 d θ =
      (∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv d t = -P.Omega *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            concFromDiam P c0 d0 (d t) * P.B2 T (d t) (θ t) *
              Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma) := by rfl

@[simp, grind =]
theorem isReducedDiamThetaODE_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (d θ : ℝ → ℝ) :
    IsReducedDiamThetaODE P T V tMax c0 d0 d θ ↔
      ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv d t = -P.Omega *
          (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
            concFromDiam P c0 d0 (d t) * P.B2 T (d t) (θ t) *
              Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma := by rfl

/-- Characterization of `IsReducedDiamThetaODE` in terms of `P.rDissol`. -/
theorem isReducedDiamThetaODE_iff_rDissol (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (d θ : ℝ → ℝ) :
    IsReducedDiamThetaODE P T V tMax c0 d0 d θ ↔
      ∀ t ∈ Ioo 0 tMax, DifferentiableAt ℝ d t ∧ DifferentiableAt ℝ θ t ∧
        deriv d t = -P.Omega * P.rDissol T (concFromDiam P c0 d0 (d t)) (d t) (θ t) (V t) ∧
        deriv θ t + (2 * θ t / d t) * deriv d t = P.rOxide T (θ t) (V t) / P.Gamma := by
  simp only [isReducedDiamThetaODE_iff, ← P.rDissol_eq_sub]

/-- Lifting any solution $(d, \theta)$ of `IsReducedDiamThetaODE` to `IsNonDiffusiveODESolution`
via $t \mapsto \mathrm{concFromDiam}\;P\;c_0\;d_0\;(d(t))$ when $\Omega \neq 0$. -/
theorem IsReducedDiamThetaODE.toNonDiffusiveODESolution {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax c0 d0 : ℝ} {d θ : ℝ → ℝ} (hred : IsReducedDiamThetaODE P T V tMax c0 d0 d θ)
    (hOmega : P.Omega ≠ 0) :
    IsNonDiffusiveODESolution P T V tMax (fun t ↦ concFromDiam P c0 d0 (d t)) d θ := by
  intro t ht
  rcases hred t ht with ⟨hd, hθ, hd_eq, hθ_eq⟩
  have h3Omega : 3 * P.Omega ≠ 0 := mul_ne_zero three_ne_zero hOmega
  have hpow : HasDerivAt (fun s ↦ (d s) ^ 3) (3 * (d t) ^ (3 - 1) * deriv d t) t :=
    hd.hasDerivAt.pow 3
  have hc_deriv : HasDerivAt (fun s ↦ concFromDiam P c0 d0 (d s))
      (-(P.B3 / (3 * P.Omega) * (3 * (d t) ^ (3 - 1) * deriv d t))) t :=
    (hpow.const_mul (P.B3 / (3 * P.Omega))).const_sub (c0 + P.B3 / (3 * P.Omega) * d0 ^ 3)
  refine ⟨hc_deriv.differentiableAt, hd, hθ, ?_, hd_eq, hθ_eq⟩
  rw [hc_deriv.deriv, hd_eq]; field_simp [hOmega, h3Omega]; ring

/-- Exact two-variable reduction to $(d, \theta)$: for $\Omega \neq 0$ and $c, d$ continuous on
$[0, t_{\max}]$, $(c, d, \theta)$ solves `IsNonDiffusiveODESolution` on $(0, t_{\max})$ if and
only if $(d, \theta)$ solves `IsReducedDiamThetaODE` and $c(t) =
\mathrm{concFromDiam}\;P\;(c(0))\;(d(0))\;(d(t))$ on $[0, t_{\max}]$. -/
theorem isNonDiffusiveODESolution_iff_isReducedDiamThetaODE {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ} (hOmega : P.Omega ≠ 0) (hc : ContinuousOn c (Icc 0 tMax))
    (hd : ContinuousOn d (Icc 0 tMax)) :
    IsNonDiffusiveODESolution P T V tMax c d θ ↔
      IsReducedDiamThetaODE P T V tMax (c 0) (d 0) d θ ∧
        ∀ t ∈ Icc 0 tMax, c t = concFromDiam P (c 0) (d 0) (d t) := by
  constructor
  · intro hsol
    have hc_eq : ∀ t ∈ Icc 0 tMax, c t = concFromDiam P (c 0) (d 0) (d t) := fun t ht ↦
      conc_eq_concFromDiam hOmega ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
        (hd.mono (Icc_subset_Icc_right ht.2)) (hsol.mono ht.2).toConcDiamODE
    refine ⟨fun t ht ↦ ?_, hc_eq⟩
    rcases hsol t ht with ⟨_, hd_diff, hθ_diff, _, hd_ode, hθ_ode⟩
    rw [hc_eq t ⟨ht.1.le, ht.2.le⟩] at hd_ode
    exact ⟨hd_diff, hθ_diff, hd_ode, hθ_ode⟩
  · rintro ⟨hred, hc_eq⟩
    have hlift := hred.toNonDiffusiveODESolution hOmega
    intro t ht
    rcases hlift t ht with ⟨hc_lift, hd_diff, hθ_diff, hc_ode, hd_ode, hθ_ode⟩
    dsimp only at hc_ode hd_ode
    have hev : c =ᶠ[𝓝 t] fun s ↦ concFromDiam P (c 0) (d 0) (d s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hc_eq s ⟨hs.1.le, hs.2.le⟩
    have hc_has := hc_lift.hasDerivAt.congr_of_eventuallyEq hev
    rw [← hc_eq t ⟨ht.1.le, ht.2.le⟩] at hc_ode hd_ode
    exact ⟨hc_has.differentiableAt, hd_diff, hθ_diff, hc_has.deriv.trans hc_ode, hd_ode, hθ_ode⟩

/-- First-integral nanoparticle diameter map
$\bigl(d_0^3 + \frac{3\Omega}{B_3}(c_0 - c_t)\bigr)^{1/3}$ expressing nanoparticle diameter as a
function of dissolved $\mathrm{Pt}^{2+}$ concentration. -/
def diamFromConc (P : PtCatalyst) (c0 d0 ct : ℝ) : ℝ :=
  (d0 ^ 3 + (3 * P.Omega / P.B3) * (c0 - ct)) ^ ((1 : ℝ) / 3)

theorem diamFromConc_def (P : PtCatalyst) (c0 d0 ct : ℝ) :
    diamFromConc P c0 d0 ct = (d0 ^ 3 + (3 * P.Omega / P.B3) * (c0 - ct)) ^ ((1 : ℝ) / 3) := by rfl

private lemma cube_rpow_inv_three {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]; norm_num

private lemma rpow_inv_three_cube {u : ℝ} (hu : 0 ≤ u) : (u ^ ((1 : ℝ) / 3)) ^ 3 = u := by
  rw [← Real.rpow_natCast (u ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hu]; norm_num

@[simp, grind =]
theorem diamFromConc_self (P : PtCatalyst) (c0 : ℝ) {d0 : ℝ} (hd0 : 0 ≤ d0) :
    diamFromConc P c0 d0 c0 = d0 := by
  rw [diamFromConc_def, sub_self, mul_zero, add_zero, cube_rpow_inv_three hd0]

/-- Reduced two-variable non-diffusive ODE system in $(c, \theta)$ obtained by eliminating $d$ via
`diamFromConc P c0 d0`. -/
def IsReducedConcThetaODE (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (c θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax,
    let dt := diamFromConc P c0 d0 (c t)
    DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ θ t ∧
    deriv c t = P.B3 * dt ^ 2 *
      (P.B1 T dt (θ t) * Real.exp ((1 - P.beta1) * P.B4 T dt (θ t) * V t) -
        c t * P.B2 T dt (θ t) * Real.exp (-P.beta1 * P.B4 T dt (θ t) * V t)) ∧
    deriv θ t - (2 * P.Omega * θ t / dt) *
      (P.B1 T dt (θ t) * Real.exp ((1 - P.beta1) * P.B4 T dt (θ t) * V t) -
        c t * P.B2 T dt (θ t) * Real.exp (-P.beta1 * P.B4 T dt (θ t) * V t)) =
      P.rOxide T (θ t) (V t) / P.Gamma

theorem isReducedConcThetaODE_def (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (c θ : ℝ → ℝ) :
    IsReducedConcThetaODE P T V tMax c0 d0 c θ =
      (∀ t ∈ Ioo 0 tMax,
        let dt := diamFromConc P c0 d0 (c t)
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ θ t ∧
        deriv c t = P.B3 * dt ^ 2 *
          (P.B1 T dt (θ t) * Real.exp ((1 - P.beta1) * P.B4 T dt (θ t) * V t) -
            c t * P.B2 T dt (θ t) * Real.exp (-P.beta1 * P.B4 T dt (θ t) * V t)) ∧
        deriv θ t - (2 * P.Omega * θ t / dt) *
          (P.B1 T dt (θ t) * Real.exp ((1 - P.beta1) * P.B4 T dt (θ t) * V t) -
            c t * P.B2 T dt (θ t) * Real.exp (-P.beta1 * P.B4 T dt (θ t) * V t)) =
          P.rOxide T (θ t) (V t) / P.Gamma) := by rfl

@[simp, grind =]
theorem isReducedConcThetaODE_iff (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (c θ : ℝ → ℝ) :
    IsReducedConcThetaODE P T V tMax c0 d0 c θ ↔
      ∀ t ∈ Ioo 0 tMax,
        let dt := diamFromConc P c0 d0 (c t)
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ θ t ∧
        deriv c t = P.B3 * dt ^ 2 *
          (P.B1 T dt (θ t) * Real.exp ((1 - P.beta1) * P.B4 T dt (θ t) * V t) -
            c t * P.B2 T dt (θ t) * Real.exp (-P.beta1 * P.B4 T dt (θ t) * V t)) ∧
        deriv θ t - (2 * P.Omega * θ t / dt) *
          (P.B1 T dt (θ t) * Real.exp ((1 - P.beta1) * P.B4 T dt (θ t) * V t) -
            c t * P.B2 T dt (θ t) * Real.exp (-P.beta1 * P.B4 T dt (θ t) * V t)) =
          P.rOxide T (θ t) (V t) / P.Gamma := by rfl

/-- Characterization of `IsReducedConcThetaODE` in terms of `P.rDissol`. -/
theorem isReducedConcThetaODE_iff_rDissol (P : PtCatalyst) (T : ℝ) (V : ℝ → ℝ) (tMax c0 d0 : ℝ)
    (c θ : ℝ → ℝ) :
    IsReducedConcThetaODE P T V tMax c0 d0 c θ ↔
      ∀ t ∈ Ioo 0 tMax,
        let dt := diamFromConc P c0 d0 (c t)
        DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ θ t ∧
        deriv c t = P.B3 * dt ^ 2 * P.rDissol T (c t) dt (θ t) (V t) ∧
        deriv θ t - (2 * P.Omega * θ t / dt) * P.rDissol T (c t) dt (θ t) (V t) =
          P.rOxide T (θ t) (V t) / P.Gamma := by
  simp only [isReducedConcThetaODE_iff, ← P.rDissol_eq_sub]

private lemma pos_of_continuousOn_of_rpow_inv_three_pos {u : ℝ → ℝ} {tMax : ℝ}
    (hu_cont : ContinuousOn u (Icc 0 tMax)) (hu0 : 0 < u 0)
    (hrpow_pos : ∀ s ∈ Icc 0 tMax, 0 < (u s) ^ ((1 : ℝ) / 3)) :
    ∀ s ∈ Icc 0 tMax, 0 < u s := by
  intro s hs
  by_contra hnot
  rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
  · rcases intermediate_value_Icc' hs.1 (hu_cont.mono (Icc_subset_Icc_right hs.2))
      ⟨hlt.le, hu0.le⟩ with ⟨z, hz, huz⟩
    have hpos := hrpow_pos z ⟨hz.1, hz.2.trans hs.2⟩
    rw [huz] at hpos; norm_num at hpos
  · have hpos := hrpow_pos s hs
    rw [heq] at hpos; norm_num at hpos

/-- Exact two-variable reduction to $(c, \theta)$: when $B_3 \neq 0$, $c$ and $d$ are continuous on
$[0, t_{\max}]$, and $d(t) > 0$ on $[0, t_{\max}]$, $(c, d, \theta)$ solves
`IsNonDiffusiveODESolution` on $(0, t_{\max})$ if and only if $(c, \theta)$ solves
`IsReducedConcThetaODE` and $d(t) = \mathrm{diamFromConc}\;P\;(c(0))\;(d(0))\;(c(t))$ on
$[0, t_{\max}]$. -/
theorem isNonDiffusiveODESolution_iff_isReducedConcThetaODE {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c d θ : ℝ → ℝ} (hB3 : P.B3 ≠ 0) (hc : ContinuousOn c (Icc 0 tMax))
    (hd : ContinuousOn d (Icc 0 tMax)) (hd_pos : ∀ t ∈ Icc 0 tMax, 0 < d t) :
    IsNonDiffusiveODESolution P T V tMax c d θ ↔
      IsReducedConcThetaODE P T V tMax (c 0) (d 0) c θ ∧
        ∀ t ∈ Icc 0 tMax, d t = diamFromConc P (c 0) (d 0) (c t) := by
  constructor
  · intro hsol
    have hd_eq : ∀ t ∈ Icc 0 tMax, d t = diamFromConc P (c 0) (d 0) (c t) := by
      intro t ht
      have hinv := hsol.ptInventoryDensity_eq_initial hc hd ht
      rw [ptInventoryDensity_def, ptInventoryDensity_def] at hinv
      have hcube : (d t) ^ 3 = (d 0) ^ 3 + (3 * P.Omega / P.B3) * (c 0 - c t) := by
        apply mul_left_cancel₀ hB3
        calc
          P.B3 * (d t) ^ 3 = P.B3 * (d 0) ^ 3 + 3 * P.Omega * (c 0 - c t) := by linarith
          _ = P.B3 * ((d 0) ^ 3 + (3 * P.Omega / P.B3) * (c 0 - c t)) := by field_simp [hB3]
      rw [diamFromConc_def, ← hcube, cube_rpow_inv_three (hd_pos t ht).le]
    refine ⟨fun t ht ↦ ?_, hd_eq⟩
    rcases hsol t ht with ⟨hc_diff, _, hθ_diff, hc_ode, hd_ode, hθ_ode⟩
    dsimp only; rw [← hd_eq t ⟨ht.1.le, ht.2.le⟩]
    exact ⟨hc_diff, hθ_diff, hc_ode, by rw [← hθ_ode, hd_ode]; ring⟩
  · rintro ⟨hred, hd_eq⟩
    set u : ℝ → ℝ := fun s ↦ (d 0) ^ 3 + (3 * P.Omega / P.B3) * (c 0 - c s)
    intro t ht
    have ht_icc : t ∈ Icc 0 tMax := ⟨ht.1.le, ht.2.le⟩
    have hd0_pos : 0 < d 0 := hd_pos 0 ⟨le_rfl, ht.1.le.trans ht.2.le⟩
    have hu_pos : ∀ s ∈ Icc 0 tMax, 0 < u s :=
      pos_of_continuousOn_of_rpow_inv_three_pos
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hc)))
        (by dsimp only [u]; rw [sub_self, mul_zero, add_zero]; positivity)
        (fun s hs ↦ by simpa only [hd_eq s hs, diamFromConc_def] using hd_pos s hs)
    rcases hred t ht with ⟨hc_diff, hθ_diff, hc_ode, hθ_ode⟩
    have hdt : d t = diamFromConc P (c 0) (d 0) (c t) := hd_eq t ht_icc
    rw [← hdt] at hc_ode hθ_ode
    have hut_pos : 0 < u t := hu_pos t ht_icc
    have hu_deriv : HasDerivAt u (-(3 * P.Omega / P.B3) * deriv c t) t :=
      (((hc_diff.hasDerivAt.const_sub (c 0)).const_mul (3 * P.Omega / P.B3)).const_add
        ((d 0) ^ 3)).congr_deriv (by ring)
    have hrpow_deriv : HasDerivAt (fun s ↦ diamFromConc P (c 0) (d 0) (c s))
        (-(3 * P.Omega / P.B3) * deriv c t * ((1 : ℝ) / 3) * (u t) ^ ((1 : ℝ) / 3 - 1)) t := by
      simpa only [diamFromConc_def] using
        hu_deriv.rpow_const (p := (1 : ℝ) / 3) (Or.inl hut_pos.ne')
    have hev : d =ᶠ[𝓝 t] fun s ↦ diamFromConc P (c 0) (d 0) (c s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hd_eq s ⟨hs.1.le, hs.2.le⟩
    have hd_has := hrpow_deriv.congr_of_eventuallyEq hev
    have hut_eq : u t = (d t) ^ 3 := by
      have h1 := rpow_inv_three_cube hut_pos.le; rw [← diamFromConc_def, ← hdt] at h1; exact h1.symm
    have hdt_pos : 0 < d t := hd_pos t ht_icc
    have hrpow_simp : (u t) ^ ((1 : ℝ) / 3 - 1) = 1 / (d t) ^ 2 := by
      rw [hut_eq, ← Real.rpow_natCast (d t) 3, ← Real.rpow_mul hdt_pos.le]
      have hexp : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3 - 1) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hdt_pos.le, Real.rpow_natCast, one_div]
    have hd_ode : deriv d t = -P.Omega *
        (P.B1 T (d t) (θ t) * Real.exp ((1 - P.beta1) * P.B4 T (d t) (θ t) * V t) -
          c t * P.B2 T (d t) (θ t) * Real.exp (-P.beta1 * P.B4 T (d t) (θ t) * V t)) := by
      rw [hd_has.deriv, hrpow_simp, hc_ode]
      have hdt2_ne : (d t) ^ 2 ≠ 0 := pow_ne_zero 2 hdt_pos.ne'
      field_simp [hB3, hdt2_ne]
    exact ⟨hc_diff, hd_has.differentiableAt, hθ_diff, hc_ode, hd_ode,
      by rw [← hθ_ode, hd_ode]; ring⟩

/-! ### 5. Logarithmic Oxide ODE, Oxide Equilibrium, and Full Oxide Coverage -/

/-- Surface-area-weighted PtO derivative $\frac{\mathrm{d}}{\mathrm{d}t}(\theta d^2) =
d^2 r_{\mathrm{oxide}}(T, \theta, V) / \Gamma$ along `IsNonDiffusiveOxideODE` when $d(t) \neq 0$. -/
theorem hasDerivAt_theta_mul_diam_sq {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {d θ : ℝ → ℝ} (hox : IsNonDiffusiveOxideODE P T V tMax d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hd_ne : d t ≠ 0) :
    HasDerivAt (fun s ↦ θ s * (d s) ^ 2) ((d t) ^ 2 * P.rOxide T (θ t) (V t) / P.Gamma) t :=
  hasDerivAt_mul_sq_of_oxide_eq (hox t ht).1 (hox t ht).2.1 hd_ne (hox t ht).2.2

/-- `deriv` form of the surface-area-weighted PtO identity for `IsNonDiffusiveOxideODE`. -/
theorem deriv_theta_mul_diam_sq {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {d θ : ℝ → ℝ}
    (hox : IsNonDiffusiveOxideODE P T V tMax d θ) {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hd_ne : d t ≠ 0) :
    deriv (fun s ↦ θ s * (d s) ^ 2) t = (d t) ^ 2 * P.rOxide T (θ t) (V t) / P.Gamma :=
  (hasDerivAt_theta_mul_diam_sq hox ht hd_ne).deriv

/-- Logarithmic PtO ODE $\frac{\mathrm{d}}{\mathrm{d}t}\ln(\theta(t) d(t)^2) =
\frac{r_{\mathrm{oxide}}(T, \theta(t), V(t))}{\Gamma \theta(t)}$ when $\theta(t) > 0$ and
$d(t) > 0$. -/
theorem hasDerivAt_log_theta_mul_diam_sq {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ} (hsol : IsNonDiffusiveODESolution P T V tMax c d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hθ : 0 < θ t) (hd : 0 < d t) :
    HasDerivAt (fun s ↦ Real.log (θ s * (d s) ^ 2))
      (P.rOxide T (θ t) (V t) / (P.Gamma * θ t)) t := by
  have hpos : 0 < θ t * (d t) ^ 2 := mul_pos hθ (sq_pos_of_pos hd)
  refine ((hasDerivAt_theta_mul_diam_sq hsol.toOxideODE ht hd.ne').log hpos.ne').congr_deriv ?_
  rw [div_div, show P.Gamma * (θ t * (d t) ^ 2) = (d t) ^ 2 * (P.Gamma * θ t) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hd.ne')]

/-- `deriv` form of the logarithmic PtO ODE when $\theta(t) > 0$ and $d(t) > 0$. -/
theorem deriv_log_theta_mul_diam_sq {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c d θ : ℝ → ℝ} (hsol : IsNonDiffusiveODESolution P T V tMax c d θ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hθ : 0 < θ t) (hd : 0 < d t) :
    deriv (fun s ↦ Real.log (θ s * (d s) ^ 2)) t = P.rOxide T (θ t) (V t) / (P.Gamma * θ t) :=
  (hasDerivAt_log_theta_mul_diam_sq hsol ht hθ hd).deriv

/-- Singularity-free oxide-area conservation $\theta(t) d(t)^2 = \theta(0) d(0)^2$ under
$r_{\mathrm{oxide}} \equiv 0$ and $d(s) \neq 0$ on $(0, t)$. -/
theorem theta_mul_diam_sq_eq_initial_of_rOxide_eq_zero {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ}
    {t : ℝ} {d θ : ℝ → ℝ} (ht : 0 ≤ t) (hθ_cont : ContinuousOn θ (Icc 0 t))
    (hd_cont : ContinuousOn d (Icc 0 t)) (hox : IsNonDiffusiveOxideODE P T V t d θ)
    (hd_ne : ∀ s ∈ Ioo 0 t, d s ≠ 0) (hr : ∀ s ∈ Ioo 0 t, P.rOxide T (θ s) (V s) = 0) :
    θ t * (d t) ^ 2 = θ 0 * (d 0) ^ 2 := by
  refine eq_of_continuousOn_Icc_of_hasDerivAt_zero ht (hθ_cont.mul (hd_cont.pow 2)) (fun s hs ↦ ?_)
  have hd_s := hasDerivAt_theta_mul_diam_sq hox hs (hd_ne s hs)
  rw [hr s hs, mul_zero, zero_div] at hd_s; exact hd_s

/-- Explicit oxide-equilibrium solution $\theta(t) = \frac{\theta(0)}{d(t)^2} d(0)^2$ under
$r_{\mathrm{oxide}} \equiv 0$ on $(0, t)$, $d(s) \neq 0$ on $(0, t)$, and $d(t) \neq 0$. -/
theorem theta_eq_of_rOxide_eq_zero {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ} {d θ : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ_cont : ContinuousOn θ (Icc 0 t)) (hd_cont : ContinuousOn d (Icc 0 t))
    (hox : IsNonDiffusiveOxideODE P T V t d θ) (hd_ne : ∀ s ∈ Ioo 0 t, d s ≠ 0) (hdt : d t ≠ 0)
    (hr : ∀ s ∈ Ioo 0 t, P.rOxide T (θ s) (V s) = 0) :
    θ t = (θ 0 / (d t) ^ 2) * (d 0) ^ 2 := by
  have hcons := theta_mul_diam_sq_eq_initial_of_rOxide_eq_zero ht hθ_cont hd_cont hox hd_ne hr
  have hdt2 : (d t) ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  apply mul_right_cancel₀ hdt2; rw [hcons]; field_simp [hdt2]

/-- Under clean initial coverage $\theta(0) = 0$ and vanishing oxidation rate $r_{\mathrm{oxide}}
\equiv 0$ on $(0, t)$, the oxide coverage remains $\theta(t) = 0$. -/
theorem theta_eq_zero_of_rOxide_eq_zero {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ} {d θ : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ_cont : ContinuousOn θ (Icc 0 t)) (hd_cont : ContinuousOn d (Icc 0 t))
    (hox : IsNonDiffusiveOxideODE P T V t d θ) (hd_ne : ∀ s ∈ Ioo 0 t, d s ≠ 0) (hdt : d t ≠ 0)
    (hr : ∀ s ∈ Ioo 0 t, P.rOxide T (θ s) (V s) = 0) (hθ0 : θ 0 = 0) :
    θ t = 0 := by
  rw [theta_eq_of_rOxide_eq_zero ht hθ_cont hd_cont hox hd_ne hdt hr, hθ0, zero_div, zero_mul]

/-- Complete PtO surface passivation ($\theta \equiv 1$ on $(0, t)$): for $c$ and $d$ continuous
on $[0, t]$, $(c, d)$ solves `IsNonDiffusiveConcDiamODE` on $(0, t)$ if and only if $c(s) = c(0)$
and $d(s) = d(0)$ for all $s \in [0, t]$. -/
theorem isNonDiffusiveConcDiamODE_iff_eq_initial_of_theta_eq_one {P : PtCatalyst} {T : ℝ}
    {V : ℝ → ℝ} {t : ℝ} {c d θ : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc 0 t))
    (hd_cont : ContinuousOn d (Icc 0 t)) (hθ1 : ∀ s ∈ Ioo 0 t, θ s = 1) :
    IsNonDiffusiveConcDiamODE P T V t c d θ ↔ ∀ s ∈ Icc 0 t, c s = c 0 ∧ d s = d 0 := by
  constructor
  · intro hode s hs
    have hzero : ∀ u ∈ Ioo 0 s, HasDerivAt c 0 u ∧ HasDerivAt d 0 u := by
      intro u hu
      have hu_t : u ∈ Ioo 0 t := ⟨hu.1, hu.2.trans_le hs.2⟩
      rcases hode u hu_t with ⟨hc_u, hd_u, hc_eq, hd_eq⟩
      rw [hθ1 u hu_t, P.B1_theta_one, P.B2_theta_one] at hc_eq hd_eq
      exact ⟨hc_u.hasDerivAt.congr_deriv (by linarith), hd_u.hasDerivAt.congr_deriv (by linarith)⟩
    exact ⟨eq_of_continuousOn_Icc_of_hasDerivAt_zero hs.1
        (hc_cont.mono (Icc_subset_Icc_right hs.2)) (fun u hu ↦ (hzero u hu).1),
      eq_of_continuousOn_Icc_of_hasDerivAt_zero hs.1
        (hd_cont.mono (Icc_subset_Icc_right hs.2)) (fun u hu ↦ (hzero u hu).2)⟩
  · intro hconst u hu
    have hev_c : c =ᶠ[𝓝 u] fun _ ↦ c 0 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs; exact (hconst s ⟨hs.1.le, hs.2.le⟩).1
    have hev_d : d =ᶠ[𝓝 u] fun _ ↦ d 0 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs; exact (hconst s ⟨hs.1.le, hs.2.le⟩).2
    have hc_has : HasDerivAt c 0 u := (hasDerivAt_const u (c 0)).congr_of_eventuallyEq hev_c
    have hd_has : HasDerivAt d 0 u := (hasDerivAt_const u (d 0)).congr_of_eventuallyEq hev_d
    refine ⟨hc_has.differentiableAt, hd_has.differentiableAt, ?_, ?_⟩
    · rw [hc_has.deriv, hθ1 u hu, P.B1_theta_one, P.B2_theta_one]; ring
    · rw [hd_has.deriv, hθ1 u hu, P.B1_theta_one, P.B2_theta_one]; ring

/-- Under $\theta \equiv 1$ on $(0, t)$ and $c(0) = 0, d(0) = d_{\mathrm{Pt}}$, any continuous
solution of `IsNonDiffusiveConcDiamODE` satisfies $c(s) = 0$ and $d(s) = d_{\mathrm{Pt}}$ on
$[0, t]$. -/
theorem conc_eq_zero_and_diam_eq_dPt_of_theta_eq_one {P : PtCatalyst} {T : ℝ} {V : ℝ → ℝ} {t : ℝ}
    {c d θ : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc 0 t)) (hd_cont : ContinuousOn d (Icc 0 t))
    (hθ1 : ∀ s ∈ Ioo 0 t, θ s = 1) (hode : IsNonDiffusiveConcDiamODE P T V t c d θ)
    (hc0 : c 0 = 0) (hd0 : d 0 = P.dPt) :
    ∀ s ∈ Icc 0 t, c s = 0 ∧ d s = P.dPt := fun s hs ↦ by
  rcases (isNonDiffusiveConcDiamODE_iff_eq_initial_of_theta_eq_one hc_cont hd_cont hθ1).mp
    hode s hs with ⟨hcs, hds⟩
  exact ⟨hcs.trans hc0, hds.trans hd0⟩

/-! ### 6. Stationary Full-Oxide Equilibrium & Intended-Domain Witnesses on `tableOneCatalyst` -/

/-- Physical admissibility of the full-oxide passivated state $(0, d_{\mathrm{Pt}}, 1)$ for any
physical catalyst `P`. -/
theorem isPhysicalState_fullOxide_dPt {P : PtCatalyst} (hP : P.IsPhysical) :
    IsPhysicalState 0 P.dPt 1 :=
  (isPhysicalState_iff 0 P.dPt 1).mpr ⟨le_rfl, hP.dPt_pos.le, zero_le_one, le_rfl⟩

/-- Stationary full-oxide equilibrium of the non-diffusive ODE system at constant voltage
`constVoltage (P.oxideEquilVoltage T 1)` for any physical catalyst `P` and $T > 0$. -/
theorem isNonDiffusiveODESolution_fullOxide_equil {P : PtCatalyst} (hP : P.IsPhysical)
    {T : ℝ} (hT : 0 < T) (tMax : ℝ) :
    IsNonDiffusiveODESolution P T (constVoltage (P.oxideEquilVoltage T 1)) tMax
      (fun _ ↦ 0) (fun _ ↦ P.dPt) (fun _ ↦ 1) := by
  intro t _
  refine ⟨differentiableAt_const 0, differentiableAt_const P.dPt, differentiableAt_const 1,
    ?_, ?_, ?_⟩
  · rw [deriv_const, P.B1_theta_one, P.B2_theta_one]; ring
  · rw [deriv_const, P.B1_theta_one, P.B2_theta_one]; ring
  · rw [deriv_const, deriv_const, constVoltage_apply,
      P.rOxide_oxideEquilVoltage hP hT (by norm_num : (1 : ℝ) < 2)]; ring

/-- Stationary full-oxide equilibrium of `IsRDSolution` on $(0, t_{\max}) \times (0, L)$ for any
physical catalyst `P` and $T > 0$. -/
theorem isRDSolution_fullOxide_equil {P : PtCatalyst} (hP : P.IsPhysical) {T : ℝ} (hT : 0 < T)
    (tMax : ℝ) :
    IsRDSolution P T (constVoltage (P.oxideEquilVoltage T 1)) tMax
      (fun _ _ ↦ 0) (fun _ _ ↦ P.dPt) (fun _ _ ↦ 1) :=
  (isRDSolution_const_space_iff hP.L_pos T (constVoltage (P.oxideEquilVoltage T 1)) tMax
    (fun _ ↦ 0) (fun _ ↦ P.dPt) (fun _ ↦ 1)).mpr
    (isNonDiffusiveODESolution_fullOxide_equil hP hT tMax)

/-- The identically zero concentration field satisfies `IsRDBoundaryCond` on $(0, t_{\max})$. -/
theorem isRDBoundaryCond_zero (P : PtCatalyst) (tMax : ℝ) :
    IsRDBoundaryCond P tMax (fun _ _ ↦ 0) :=
  fun _ _ ↦ ⟨differentiableAt_const 0, deriv_const 0 (0 : ℝ), rfl⟩

/-- Concrete physical state witness on `tableOneCatalyst`: $(0, d_{\mathrm{Pt}}, 1)$ satisfies
`IsPhysicalState`. -/
theorem tableOneCatalyst_fullOxide_isPhysicalState :
    IsPhysicalState 0 tableOneCatalyst.dPt 1 :=
  isPhysicalState_fullOxide_dPt tableOneCatalyst_isPhysical

/-- Concrete ODE non-vacuity witness on `tableOneCatalyst` at $T = 353.15\,\mathrm{K}$ (`stdTemp`):
for $t_{\max} > 0$, $(0, t_{\max})$ is nonempty and $(0, d_{\mathrm{Pt}}, 1)$ at constant
equilibrium voltage `constVoltage (tableOneCatalyst.oxideEquilVoltage stdTemp 1)` satisfies
`IsNonDiffusiveODESolution` and `IsPhysicalState` on $[0, t_{\max}]$. -/
theorem tableOneCatalyst_fullOxide_isNonDiffusiveODESolution {tMax : ℝ} (htMax : 0 < tMax) :
    (Ioo 0 tMax).Nonempty ∧
      IsNonDiffusiveODESolution tableOneCatalyst stdTemp
        (constVoltage (tableOneCatalyst.oxideEquilVoltage stdTemp 1)) tMax
        (fun _ ↦ 0) (fun _ ↦ tableOneCatalyst.dPt) (fun _ ↦ 1) ∧
      ∀ t ∈ Icc 0 tMax, IsPhysicalState 0 tableOneCatalyst.dPt 1 :=
  ⟨⟨tMax / 2, half_pos htMax, half_lt_self htMax⟩,
    isNonDiffusiveODESolution_fullOxide_equil tableOneCatalyst_isPhysical stdTemp_pos tMax,
    fun _ _ ↦ tableOneCatalyst_fullOxide_isPhysicalState⟩

/-- Concrete PDE non-vacuity witness on `tableOneCatalyst` at $T = 353.15\,\mathrm{K}$ (`stdTemp`):
for $t_{\max} > 0$, $(0, t_{\max}) \times (0, L)$ is nonempty and $(0, d_{\mathrm{Pt}}, 1)$ at
`constVoltage (tableOneCatalyst.oxideEquilVoltage stdTemp 1)` satisfies `IsRDSolution`. -/
theorem tableOneCatalyst_fullOxide_isRDSolution {tMax : ℝ} (htMax : 0 < tMax) :
    (Ioo 0 tMax ×ˢ Ioo 0 tableOneCatalyst.L).Nonempty ∧
      IsRDSolution tableOneCatalyst stdTemp
        (constVoltage (tableOneCatalyst.oxideEquilVoltage stdTemp 1)) tMax
        (fun _ _ ↦ 0) (fun _ _ ↦ tableOneCatalyst.dPt) (fun _ _ ↦ 1) :=
  ⟨⟨(tMax / 2, tableOneCatalyst.L / 2), ⟨half_pos htMax, half_lt_self htMax⟩,
      ⟨half_pos tableOneCatalyst_isPhysical.L_pos,
        half_lt_self tableOneCatalyst_isPhysical.L_pos⟩⟩,
    isRDSolution_fullOxide_equil tableOneCatalyst_isPhysical stdTemp_pos tMax⟩

/-- Concrete boundary-condition witness on `tableOneCatalyst`: $(t, x) \mapsto 0$ satisfies
`IsRDBoundaryCond` together with `IsRDPhysicalTrajectory` for $(0, d_{\mathrm{Pt}}, 1)$. -/
theorem tableOneCatalyst_fullOxide_isRDBoundaryCond (tMax : ℝ) :
    IsRDBoundaryCond tableOneCatalyst tMax (fun _ _ ↦ 0) ∧
      IsRDPhysicalTrajectory tableOneCatalyst tMax
        (fun _ _ ↦ 0) (fun _ _ ↦ tableOneCatalyst.dPt) (fun _ _ ↦ 1) :=
  ⟨isRDBoundaryCond_zero tableOneCatalyst tMax,
    fun _ _ _ _ ↦ tableOneCatalyst_fullOxide_isPhysicalState⟩

end Papers.arxiv_2201_09768.PtDegradation
