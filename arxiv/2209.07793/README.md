# Data-Driven Risk-sensitive Model Predictive Control for Safe Navigation in Multi-Robot Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Atharva Navsalkar and Ashish R. Hota,
*Data-Driven Risk-sensitive Model Predictive Control for Safe Navigation in Multi-Robot Systems*
(`arXiv:2209.07793v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Data-Driven Risk-sensitive Model Predictive Control for Safe Navigation in Multi-Robot Systems*
- **Author(s)**: Atharva Navsalkar, Ashish R. Hota
- **Copyright**: Copyright © 2022 Atharva Navsalkar, Ashish R. Hota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07793 (`arXiv:2209.07793v1`); arXiv cs.RO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, Proposition 1 (`sections/system_description.tex:63-70`), conic
duality reformulations, and finite-dimensional distributionally robust Conditional Value-at-Risk
($\mathrm{CVaR}$) collision-avoidance soundness theorems in Sections II-A and II-B of
`arXiv:2209.07793v1`, all verified under standard Lean axioms:

- **Polyhedral obstacle geometry and Euclidean distance duality**:
  - Half-space polyhedral obstacles $\mathcal{O} = \{p \in \mathbb{R}^3 : A p \le b\}$
    (`polyhedralObstacle`), shifted dynamic obstacles
    $\mathcal{O} + z_j + w$ (`shiftedObstacle`), minimum-displacement distance characterization
    (`infDist_polyhedralObstacle_eq_sInf_displacement`), and the collision-avoidance loss
    $F(z_i, z_j, w) = d_{\min} - \mathrm{dist}(z_i, \mathcal{O} + z_j + w)$ (`collisionLoss`).
  - Weak and strong conic duality for Euclidean distance to a nonempty polyhedron
    (`obstacleDualObj_le_infDist`, `exists_obstacleDualFeasible_eq_infDist`,
    `infDist_polyhedralObstacle_eq_sSup_dual`, `infDist_polyhedralObstacle_ge_iff`) and
    Proposition 1 (`prop_obca_dual`).
- **Distributionally robust CVaR reformulations and multi-agent MPC safety**:
  - Equivalence between worst-case $(1 - \alpha)$-CVaR collision-avoidance feasibility over an
    empirical 1-Wasserstein ball and `ProbabilityTheory.rvExpectedShortfall`
    (`isDRCVaRFeasible_collisionLoss_iff_expectedShortfall_le_zero`), minimax threshold
    sufficiency (`isDRCVaRFeasible_collisionLoss_of_exists_uniform_threshold`), and 1-Wasserstein
    Kantorovich weak-duality sufficiency (`isDRCVaRFeasible_collisionLoss_of_wasserstein_sup_slack`).
  - Conic upper bound on `collisionLoss` (`collisionLoss_le_affine_of_obstacleDual`), weak and
    strong duality over polyhedral error supports (`inner_support_weak_duality`,
    `inner_support_strong_duality`), and soundness of the finite-dimensional second-order cone
    reformulations for both polyhedral error support (`IsPolyhedralDRCVaRConstraint`,
    `isDRCVaRFeasible_polyhedral_of_isPolyhedralDRCVaRConstraint`) and unconstrained error support
    $\mathbb{R}^3$ (`IsDRCVaRCollisionConstraint`,
    `isDRCVaRFeasible_univ_of_isDRCVaRCollisionConstraint`).
  - Multi-agent finite-horizon MPC safety (`mpc_horizon_dr_cvar_safe`) and a concrete 3D
    unit-cube witness (`exists_isDRCVaRCollisionConstraint_witness`).

Section III of the preprint reports numerical and Gazebo multi-drone simulation experiments rather
than mathematical theorems and is outside the mathematical theorem inventory.

## Module Structure

- [`Papers/arxiv_2209_07793/PolyhedralObstacle.lean`](Papers/arxiv_2209_07793/PolyhedralObstacle.lean): Polyhedral obstacle
  occupancy sets, shifted dynamic obstacles, Euclidean distance duality, collision-avoidance loss,
  and Proposition 1.
- [`Papers/arxiv_2209_07793/DRCVaRCollisionAvoidance.lean`](Papers/arxiv_2209_07793/DRCVaRCollisionAvoidance.lean):
  $\mathrm{CVaR}$ and 1-Wasserstein ambiguity-set reformulations, support dual bounds,
  finite-dimensional DR-CVaR soundness theorems, multi-agent MPC horizon safety, and a concrete
  3D non-vacuity witness.
