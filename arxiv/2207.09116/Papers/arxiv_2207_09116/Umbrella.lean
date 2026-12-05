module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.BackgroundFlow
public import Papers.arxiv_2207_09116.ClassicalSystems
public import Papers.arxiv_2207_09116.CornerCompatibility
public import Papers.arxiv_2207_09116.EnergyEstimate
public import Papers.arxiv_2207_09116.GalerkinCalculus
public import Papers.arxiv_2207_09116.GalerkinExistence
public import Papers.arxiv_2207_09116.GalerkinODE
public import Papers.arxiv_2207_09116.GalerkinVecField
public import Papers.arxiv_2207_09116.InitialBoundarySolver
public import Papers.arxiv_2207_09116.MainTheorem
public import Papers.arxiv_2207_09116.PeriodicCauchySolver
public import Papers.arxiv_2207_09116.PeriodicEnergyNorms
public import Papers.arxiv_2207_09116.PeriodicExtension
public import Papers.arxiv_2207_09116.PeriodicH2Pairing
public import Papers.arxiv_2207_09116.PeriodicSobolev
public import Papers.arxiv_2207_09116.PeriodicSobolevBridge
public import Papers.arxiv_2207_09116.PeriodicUniqueness
public import Papers.arxiv_2207_09116.PerturbationRhs
public import Papers.arxiv_2207_09116.SpacetimeCalculus
public import Papers.arxiv_2207_09116.SystemEquivalences
public import Papers.arxiv_2207_09116.Thermodynamics

/-!
# Time-Periodic Solution to Nonhomogeneous Isentropic Compressible Euler Equations

Lean 4 formalization of Huimin Yu, Xiaomin Zhang, and Jiawei Sun, *Time-periodic solution to
nonhomogeneous isentropic compressible Euler equations with time-periodic boundary conditions*
(`arXiv:2207.09116v1`, 2022), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope and Architecture

Every definition, intermediate lemma, proposition, and theorem of Sections 1–4 of
`arXiv:2207.09116v1` (`Manuscript1.tex`) is formalized inside
`namespace Papers.arxiv_2207_09116` on shared canonical carriers (`CompressibleEuler`,
`TauCeti.Wkp`, `CircleSobolev`, `ODE.nonautFlow`) under standard Lean axioms, including a
self-contained Spectral Galerkin proof of the periodic spatial-evolution Cauchy theorem (where
Section 4 cites Majda (1984) for local $C^1$ existence) and explicit first-order corner
compatibility repairs at $(t, x) = (0, 0)$ (see `Papers/arxiv_2207_09116/README.md`).

## Main declarations

- **Section 1 — Problem formulation, background flow, and main theorem**:
  `Papers.arxiv_2207_09116.IsAdmissibleForcing`,
  `Papers.arxiv_2207_09116.bgVelocity`,
  `Papers.arxiv_2207_09116.SatisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.satisfiesNonhomogEulerIBVP_bg`,
  `Papers.arxiv_2207_09116.eulerLambda1_bg_pos_on_halfStrip_of_log_lt`,
  `Papers.arxiv_2207_09116.theorem1_1_main`,
  `Papers.arxiv_2207_09116.theorem1_1_nonvacuity_witness`.
- **Section 2 — Eigenstructure, Riemann invariants, and system equivalences**:
  `Papers.arxiv_2207_09116.eulerLambda1`,
  `Papers.arxiv_2207_09116.eulerLambda2`,
  `Papers.arxiv_2207_09116.eulerRightEigenvector1`,
  `Papers.arxiv_2207_09116.eulerRightEigenvector2`,
  `Papers.arxiv_2207_09116.riemannInvariantR`,
  `Papers.arxiv_2207_09116.riemannInvariantS`,
  `Papers.arxiv_2207_09116.riemannInvariantEquiv`,
  `Papers.arxiv_2207_09116.SatisfiesRiemannIBVP`,
  `Papers.arxiv_2207_09116.SatisfiesSwappedRiemannCauchy`,
  `Papers.arxiv_2207_09116.SatisfiesPerturbationPDEOn`,
  `Papers.arxiv_2207_09116.satisfiesRiemannIBVP_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.satisfiesNonhomogEulerIBVP_of_satisfiesRiemannIBVP`,
  `Papers.arxiv_2207_09116.satisfiesPerturbationPDEOn_iff_satisfiesSwappedRiemannCauchy`.
- **Section 3 — Characteristic-cone energy, post-transient periodicity, and uniqueness**:
  `Papers.arxiv_2207_09116.perturbation_eq_on_characteristic_cone`,
  `Papers.arxiv_2207_09116.section3_timePeriodic_of_small_C1`,
  `Papers.arxiv_2207_09116.global_eulerIBVP_unique_of_supersonic_solution`.
- **Section 4 — Periodic $H^2$ energy estimates, Spectral Galerkin Cauchy solver, and IBVP solver**:
  `Papers.arxiv_2207_09116.lemma4_1_lower_bounds`,
  `Papers.arxiv_2207_09116.lemma4_1_lower_bounds_period_one`,
  `Papers.arxiv_2207_09116.proposition4_1_energy_estimate`,
  `Papers.arxiv_2207_09116.proposition4_1_energy_estimate_period_one`,
  `Papers.arxiv_2207_09116.exists_periodic_perturbation_from_slice`,
  `Papers.arxiv_2207_09116.theorem4_1_periodic_cauchy`,
  `Papers.arxiv_2207_09116.theorem4_1_periodic_cauchy_period_one`,
  `Papers.arxiv_2207_09116.theorem4_1_periodic_cauchy_wkp_period_one`,
  `Papers.arxiv_2207_09116.theorem4_2_initial_boundary`,
  `Papers.arxiv_2207_09116.theorem4_2_initial_boundary_bc1`,
  `Papers.arxiv_2207_09116.exists_time_horizon_initial_boundary`.
- **Corner compatibility necessity, Sobolev-to-$C^1$ regularity, and counterexamples**:
  `Papers.arxiv_2207_09116.firstOrderCompat_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.periodic_twoSidedCompat_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.contDiffOn_one_of_wkp_two_and_continuousOn_Icc`,
  `Papers.arxiv_2207_09116.contDiff_one_of_periodic_wkp_two`,
  `Papers.arxiv_2207_09116.counterexample_eulerIBVP_without_firstOrderCompat`,
  `Papers.arxiv_2207_09116.firstOrderCompat_of_satisfiesPerturbationPDEOn_rect`,
  `Papers.arxiv_2207_09116.counterexample_theorem4_2_without_firstOrderCompat`.

## Source correspondence

Corresponds to Sections 1–4 of `Manuscript1.tex` (`arXiv:2207.09116v1`). See
`Papers/arxiv_2207_09116/README.md` for the detailed section-to-module map.

## Formalization notes

First-order corner compatibility at $(t, x) = (0, 0)$ (automatic two-sided differentiability at $0$
for $P$-periodic boundary data via interior smoothness at $(P, 0)$) is required for classical $C^1$
solutions in Theorem 1.1, and zero- and first-order corner compatibility at $(0, 0)$
is required in Theorem 4.2. Both necessities, smooth periodic counterexamples with
arbitrarily small $H^2$ boundary norm, and the repaired theorems are proved in
`CornerCompatibility.lean`, `InitialBoundarySolver.lean`, and `MainTheorem.lean`; see
`Papers/arxiv_2207_09116/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09116

end Papers.arxiv_2207_09116

end
