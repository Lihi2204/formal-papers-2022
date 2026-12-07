# Rainbow Differential Privacy (`arXiv:2202.03974v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rainbow Differential Privacy* by Ziqi Zhou, Onur Günlü,
Rafael G. L. D'Oliveira, Muriel Médard, Parastoo Sadeghi, and Rafael F. Schaefer
(`arXiv:2202.03974v2`).

## Formalization Notes

- **Boundary reachability in Theorem 3 (`BoundaryGraph.lean`)**: For disconnected rainbow graphs
  with a monochromatic connected component $C$ having empty boundary $\partial C = \emptyset$, the
  graph distance $\dist(d, \partial C)$ is undefined unless boundary reachability
  (`HasReachableBoundary G f`) holds (which follows automatically whenever $G$ is connected and
  $f$ is non-constant, `HasReachableBoundary.of_connected`). Theorem 2 (`UniqueOptimal.lean`)
  requires no reachability assumption and handles monochromatic components directly.
- **Line vertex indexing (`Defs.lean`, `LineThreeColor.lean`)**: The $(n, c)$-line graph is
  modeled on `SimpleGraph.pathGraph n` with 0-indexed vertices `Fin n` ($\{0, \dots, n - 1\}$),
  matching the boundary index $i = 0$ used throughout Sections 4 and 5 of `arXiv:2202.03974v2`.
- **Closed-form domain guards (`LineThreeColorCases.lean`, `LineThreeColor.lean`)**: Since
  $\tau_B, \tau_R$ divide by $\varepsilon$ and take $\ln(B_0 (e^\varepsilon + 1))$, Theorems 4–5
  and Corollary 1 assume $0 < \varepsilon$ and $0 < B_0$, while the degenerate boundary regimes
  $\varepsilon = 0$ (`optimal_line_zero_eps`) and $B_0 = 0$ (`optimal_line_zeroBlue_posRed`,
  `optimal_line_zeroBlue_zeroRed`) are formalized separately.
- **Section 5 worked examples (`Examples.lean`)**: In Example 1, the
  decimal triple $(0.0545, 0.1636, 0.7818)$ with $\varepsilon = 0.1823$ is the 4-digit rounding of
  the exact simplex point $(B_0, R_0, G_0) = (3/55, 9/55, 43/55)$ at $\varepsilon = \ln(6/5)$
  (and symmetrically $(9/55, 3/55, 43/55)$ in Example 2). `Examples.lean` verifies the exact
  threshold values $\tau_R = 5$, $\tau_B = 12$ (Example 1) and $\tau_R = 5$, $\tau_B = 6$
  (Example 2) for both the exact rational parameters and the decimal parameters $\varepsilon = 0.1823$,
  as well as all color ordering regimes across $i \ge 0$.

## Source & Attribution

- **Title**: *Rainbow Differential Privacy*
- **Author(s)**: Ziqi Zhou, Onur Günlü, Rafael G. L. D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer
- **Copyright**: Copyright © 2022 Ziqi Zhou, Onur Günlü, Rafael G. L. D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03974 (`arXiv:2202.03974v2`); arXiv cs.CR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, intermediate lemmas, worked examples, and main theorems (Theorems 1–5 and
Corollaries 1–2) are proved completely in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

The formalization builds directly on canonical shared definitions:
- `InformationTheory.IsDiscreteMarkovKernel` and `InformationTheory.IsPureDP`
  (`PaperLib.InformationTheory.DifferentialPrivacy.Basic`),
- `ProbabilityTheory.IsProbDist` (`PaperLib.Probability.ProbabilityMassFunction.Basic`),
- `SimpleGraph`, `SimpleGraph.Reachable`, `SimpleGraph.Connected`, and `SimpleGraph.pathGraph`
  (`Mathlib.Combinatorics.SimpleGraph.*`),
- `Pi.Lex` (`Mathlib.Order.PiLex`).

## Module & Section Correspondence

| Source location (`arXiv:2202.03974v2`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2, Rainbows & `Color3` | `Papers/arxiv_2202_03974/Defs.lean` | `Rainbow`, `rainbowEquivPerm`, `Color3`, `rainbowBRG` |
| Section 2, Definition 2 (`def:DPdef`) | `Papers/arxiv_2202_03974/Defs.lean` | `InformationTheory.IsPureDP`, `isPureDP_iff_subset`, `isPureDP_iff_singleton` |
| Section 2, Definition 3 (`def:order_reasonable`) | `Papers/arxiv_2202_03974/Defs.lean` | `prefVec`, `Dominates`, `IsOrderReasonable`, `IsOptimalMechanism`, `IsGreatestMechanism` |
| Section 2, Definition 4 & Theorem 1 (`def:graphmorphism`, `theo:pullbackworks`) | `Papers/arxiv_2202_03974/Defs.lean` | `WeakGraphHom`, `WeakGraphHom.pullback_isDiscreteMarkovKernel`, `WeakGraphHom.pullback_isPureDP` |
| Section 3, Regions & Boundary Homogeneity (`def:boundaryhomogeneity`) | `Papers/arxiv_2202_03974/Defs.lean` | `IsRainbowPreserving`, `region`, `regionInterior`, `regionBoundary`, `IsBoundaryHomogeneous`, `HasBoundaryDist`, `linePref`, `HasLineBoundary` |
| Section 3, Theorem 2 (`teo: unique optimal`) | `Papers/arxiv_2202_03974/UniqueOptimal.lean` | `greedyStep`, `lineCoord`, `lineMechanism`, `boundaryDist`, `HasReachableBoundary`, `exists_shortest_walk_to_boundary`, `optimalMechanism`, `isGreatestMechanism_lineMechanism`, `exists_isGreatestMechanism_of_hasBoundaryDist`, `unique_optimal_boundaryHomogeneous`, `unique_optimal_isBoundaryHomogeneous` |
| Section 3, Definition 6 & Theorem 3 (`def:boundarymorph`, `theo: general to line`) | `Papers/arxiv_2202_03974/BoundaryGraph.lean` | `boundaryMorphismFun`, `BoundaryVertex`, `boundaryGraph`, `boundaryPref`, `boundaryMorphism`, `mem_regionBoundary_boundaryGraph_iff`, `boundaryGraph_same_rainbow_adj_iff`, `pullback_isGreatestMechanism_of_boundaryGraph`, `pullback_optimal_of_boundaryGraph`, `boundaryRegionIsoPathGraph`, `exists_pathGraph_iso_and_optimal_eq_of_finite` |
| Section 4, Thresholds, Closed Forms & Corollary 2 | `Papers/arxiv_2202_03974/LineThreeColorCases.lean` | `boundaryDist3`, `thresholdT`, `tauB`, `tauR`, `bStar`, `rMid`, `rStar`, `gStar`, `tauR_le_tauB`, `bStar_sum_add_rStar_add_gStar`, `bStar_dp`, `rStar_dp`, `gStar_dp`, `twoColor_tauR_eq_zero`, `twoColor_rMid_eq`, `twoColor_gStar_eq_zero`, `twoColor_bStar_add_rStar`, `twoColor_rStar_of_tauB_lt` |
| Section 4, Theorems 4–5, Corollary 1, Degenerate Cases & Transfer | `Papers/arxiv_2202_03974/LineThreeColor.lean` | `lineThreeColorMech`, `isDiscreteMarkovKernel_lineThreeColorMech`, `isPureDP_lineThreeColorMech`, `isGreatestMechanism_lineThreeColorMech`, `optimal_line_blue`, `optimal_line_blue_cases`, `optimal_line_red`, `optimal_line_red_cases`, `optimal_line_green`, `optimal_line_green_cases`, `optimal_line_zero_eps`, `optimal_line_zeroBlue_posRed`, `optimal_line_zeroBlue_zeroRed`, `optimal_line_threeColor_transfer` |
| Section 5, Examples 1–2 & Figure 1 (`ex:Example1`, `ex:Example2`, `fig: rainbow`) | `Papers/arxiv_2202_03974/Examples.lean` | `lineThreeColorMech_eq_lineMechanism`, `ex1Exact_tauR`, `ex1Exact_tauB`, `ex1Exact_orders`, `ex1Decimal_tauR`, `ex1Decimal_tauB`, `ex2Exact_tauR`, `ex2Exact_tauB`, `ex2Decimal_tauR`, `ex2Decimal_tauB`, `ex2Exact_orders`, `fig1Graph`, `fig1Pref`, `fig1Graph_connected`, `fig1_boundaryDist_eq`, `fig1_joint_nonvacuity` |
