# Formalization of `arXiv:2212.00413`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *The interior Backus problem: Local resolution in Hölder spaces* by Toru Kan, Rolando Magnanini, and Michiaki Onodera (`arXiv:2212.00413`, DOI: `10.1016/j.jde.2023.10.050`), proving all 17 compiled lemmas, propositions, and theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *The interior Backus problem: Local resolution in Hölder spaces*
- **Author(s)**: Toru Kan, Rolando Magnanini, Michiaki Onodera
- **Copyright**: Copyright © 2024 Toru Kan, Rolando Magnanini, Michiaki Onodera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00413 (`arXiv:2212.00413v2`); DOI: https://doi.org/10.1016/j.jde.2023.10.050; Journal of Differential Equations (Rank #69)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: `Papers.arxiv_2212_00413` (re-exported by `Papers/arxiv_2212_00413.lean`).
- **Standing dimension**: $N \ge 3$ (`3 ≤ N`) as stated in the paper (`main.tex`, line 225); auxiliary Euclidean, multi-index, Poisson-kernel, and Hölder results are stated for `1 ≤ N` or `2 ≤ N` where natural.
- **Non-vacuity**: `Papers.arxiv_2212_00413.nonvacuity_interiorBackus_dim3` verifies all hypotheses of Theorem 1.1 (i) and (ii) jointly in dimension $N = 3$ with $\alpha = 1/2$ on a non-constant symmetric perturbation $g(x) = 1 + \varepsilon x_3^2$ and nonzero equatorial boundary value $h = 1$.

## Theorem Map

| Paper result (`main.tex`) | Lean declaration (`Papers.arxiv_2212_00413.*`) | Module |
|---|---|---|
| **Theorem 1.1** (`thm:existence0`, L275–306, proof L1989–2041) | `exists_interiorBackus_local_solution` | `MainExistence.lean` |
| **Proposition 2.1** (`prop:uniqueness`, L414–424) | `oblique_equator_unique`, `oblique_equator_unique_of_three_le` | `ObliqueUniqueness.lean` |
| **Proposition 2.2** (`lem:estimate-derivative-w`, L452–464) | `exists_multiDeriv_ballDirichlet_le` | `PoissonDirichletGrowth.lean` |
| **Lemma 2.3** (`lem:estimate-Poisson-integral`, L469–477) | `exists_ckHolderNorm_ballDirichlet_le` | `PoissonDirichletGrowth.lean` |
| **Lemma 2.4** (`prop:derivatives-P`, L480–511) | `exists_ballPoissonKernel_multiDeriv_eq`, `exists_abs_multiDeriv_ballPoissonKernel_le` | `PoissonKernelEstimates.lean` |
| **Lemma 2.5** (`lem:integral-P`, L514–554) | `exists_integral_abs_multiDeriv_ballPoissonKernel_le` | `PoissonKernelEstimates.lean` |
| **Proposition 2.6** (`prop:representation0`, L675–717) | `isObliqueEquatorSolution_verticalPrimitive_add_lift`, `existsUnique_isObliqueEquatorSolution` | `AlimovRepresentation.lean` |
| **Proposition 2.7** (`th:representation`, L758–792) | `alimov_integral_representation`, `eq_alimovIntegral_of_isObliqueEquatorSolution` | `AlimovRepresentation.lean` |
| **Theorem 3.1** (`prop:estimate-oblique-interior0`, L934–949) | `exists_obliqueEquator_apriori_estimate`, `exists_obliqueEquatorSol_apriori_estimate` | `LinearizedApriori.lean` |
| **Lemma 3.2** (`lem:estimate-integral0`, L953–976) | `weighted_lastCoord_integral_le`, `exists_weighted_lastCoord_integral_le` | `WeightedHolderBounds.lean` |
| **Lemma 3.3** (`lem:estimate-holder-seminorm`, L981–1035) | `holderSeminorm_closedBall_le_of_fderiv_growth`, `exists_holderSeminorm_closedBall_le_of_fderiv_growth` | `WeightedHolderBounds.lean` |
| **Proposition 4.1** (`lem:T-estimates`, L1386–1398) | `exists_backusNonlinOp_estimates` | `NonlinearOperators.lean` |
| **Lemma 4.2** (`lem:om-estimate0`, L1402–1437) | `memCkHolderClosedBall_divLastCoordC1Last`, `ckHolderNorm_divLastCoordC1Last_le` | `MeridianSlice.lean` |
| **Proposition 4.3** (`lem:tT-estimates`, L1656–1684) | `exists_backusCutNonlinOp_estimates`, `backusCutNonlinOp_axiallySymmetric` | `NonlinearCutOperator.lean` |
| **Lemma 4.4** (`lem:J-S`, L1688–1705) | `meridianCutOp_eq_self_on_sphere` | `MeridianCutoff.lean` |
| **Lemma 4.5** (`lem:J-estimate`, L1707–1792) | `exists_ckHolderNorm_meridianCutOp_le` | `MeridianCutoff.lean` |
| **Lemma 4.6** (`lem:fixed-point`, L1944–1987) | `exists_fixedPt_backusOperators` | `MainExistence.lean` |

## Module Structure

- `EuclideanSplitting.lean` — splitting $\mathbb{R}^N \cong \mathbb{R}^{N-1} \times \mathbb{R}$, laminar potential $f(x) = x_N$, vertical reflection, axial projection, equator $\mathcal{E}$, and lifted equatorial isometries.
- `MultiIndex.lean`, `MultiIndexCalculus.lean`, `TaylorExpansion.lean` — multi-index partial derivatives on open/closed balls, symmetry of mixed partials, Laplacian identity, and integral-remainder Taylor expansion.
- `EquatorialDivision.lean`, `HolderNorms.lean`, `HolderSpaces.lean`, `HolderBanachSpace.lean` — division by $x_N$ for $x_N$-odd functions, $C^{k+\alpha}(\overline{B})$ and real-order $C^s(\overline{D})$ norms, symmetry subspaces ($C^{k+\alpha}_{\mathrm{even}}$, $C^{k+\alpha}_{\mathrm{odd}}$, $C^{k+\alpha}_{\mathrm{ax}}$), BVP predicates, completeness of $C^{1+\alpha}(\overline{B})$, and Banach contraction fixed-point theorem on closed balls.
- `ObliqueUniqueness.lean` — Proposition 2.1 via Hopf's boundary-point lemma and symmetry inheritance (oddness and axial symmetry) for the linearized oblique-derivative problem.
- `PoissonKernelEstimates.lean`, `PoissonDirichletGrowth.lean` — Lemmas 2.4–2.5, Proposition 2.2, and Lemma 2.3 for the Poisson kernel and Dirichlet problem on $B$.
- `EquatorialGreenSolver.lean`, `AlimovRepresentation.lean` — fundamental solution $\Gamma_{N-1}$, Green function $G_D$ of the equatorial ball $D$, and Propositions 2.6–2.7 (Alimov's integral representation).
- `WeightedHolderBounds.lean`, `EquatorialDirichletEstimates.lean`, `EquatorialSchauder.lean`, `VerticalPrimitiveEstimates.lean`, `LinearizedApriori.lean` — Lemmas 3.2–3.3, weighted Schauder/Dirichlet bounds for $Z_1$, $Z_2$, and $W$, and Theorem 3.1.
- `MeridianSlice.lean`, `MeridianCutoff.lean` — Lemma 4.2, smooth cutoff $\eta$, meridian cutoff operator $\mathcal{J}$, and Lemmas 4.4–4.5.
- `NonlinearOperators.lean`, `NonlinearCutOperator.lean` — nonlinear operators $\mathcal{T}$ and $\tilde{\mathcal{T}}_\psi$ and Propositions 4.1 and 4.3.
- `MainExistence.lean` — contraction mappings $\Psi_g$ and $\tilde{\Psi}_{g,h}$, Lemma 4.6, Theorem 1.1, and $N = 3$ non-vacuity witness.

## Formalization Notes

Source: Toru Kan, Rolando Magnanini, and Michiaki Onodera, *The interior Backus problem: Local resolution in Hölder spaces* (`arXiv:2212.00413`, `main.tex`).
