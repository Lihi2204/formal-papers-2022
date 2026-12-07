# Local strict singular characteristics II: existence for stationary equation on $\mathbb{R}^2$ (`arXiv:2202.13629`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Cheng and Jiahui Hong, *Local strict singular characteristics II: existence for stationary equation on $\mathbb{R}^2$* (`arXiv:2202.13629`).

## Source & Attribution

- **Title**: *Local strict singular characteristics II: existence for stationary equation on $\mathbb{R}^2$*
- **Author(s)**: Wei Cheng, Jiahui Hong
- **Copyright**: Copyright © 2022 Wei Cheng, Jiahui Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13629 (`arXiv:2202.13629v1`); arXiv math.AP (2022), submitted 2022-02-28
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, and main existence theorems in `20220226_Cheng.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Main Theorem 1.1 (`exists_strict_singular_characteristic` and `exists_strict_singular_characteristic_univ`) is established for any $C^1$ Hamiltonian $H(x, p, u)$ strictly convex in $p$ and any locally semiconcave viscosity solution $u$ of $H(x, Du(x), u(x)) = 0$ on an open set $\Omega \subseteq \mathbb{R}^2$ (in particular $\Omega = \mathbb{R}^2$).

## Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level exports | [`Papers/arxiv_2202_13629.lean`](Papers/arxiv_2202_13629/) | Re-exports all paper modules |
| Section 2.1–2.3 (Propositions 2.1, 2.2) | [`Basic.lean`](Papers/arxiv_2202_13629/Basic.lean) | `superdifferentialSet`, `reachableGradients`, `singularSet`, `mem_superdifferentialSet_iff_paraboloid`, `basic_facts_of_superdifferential` |
| Section 2.4–2.5 (Lemmas 2.3–2.6) | [`Basic.lean`](Papers/arxiv_2202_13629/Basic.lean) | `IsSemiconcaveViscositySol`, `structure_of_superdifferential`, `exposedFace`, `minimalSupergrad`, `minimalCharVel` |
| Section 3.1 (Lemmas 3.1–3.5) | [`BiLipschitzGraph.lean`](Papers/arxiv_2202_13629/BiLipschitzGraph.lean) | `quadShiftHamiltonian`, `quadShiftSol`, `superdiffProj`, `invSuperdiffProjX`, `singularSupergradLocus`, `isOpen_singularSupergradLocus` |
| Appendix A (Lemmas A.1–A.4) | [`CurveRescaling.lean`](Papers/arxiv_2202_13629/CurveRescaling.lean) | `flatLeftTime`, `flatRightTime`, `curveLengthOn`, `arcLengthReparam`, `hasDerivWithinAt_arcLengthReparam_Ici`, `exists_lipschitz_rightDeriv_eq` |
| Section 3.2 (Lemmas 3.6–3.7) | [`RayAsymptotics.lean`](Papers/arxiv_2202_13629/RayAsymptotics.lean) | `exists_exposedFace_minimalCharVel_eq_segment`, `tendsto_unit_secant_ray`, `eventually_reachableGradients_ray_near_endpoints`, `tendsto_minimalSupergrad_ray`, `tendsto_minimalCharVel_ray` |
| Section 1 & Section 3.2 (Theorem 1.1) | [`Existence.lean`](Papers/arxiv_2202_13629/Existence.lean) | `exists_strict_singular_characteristic_uniformly_concave`, `exists_strict_singular_characteristic`, `exists_strict_singular_characteristic_univ` |
