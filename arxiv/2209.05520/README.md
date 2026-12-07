# Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> Fabrizio Grandoni, Claire Mathieu, Hang Zhou,
> *Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation Algorithm*,
> [`arXiv:2209.05520v1`](https://arxiv.org/abs/2209.05520).

All declarations live inside `namespace Papers.arxiv_2209_05520` and are exported through the umbrella module [`Papers/arxiv_2209_05520.lean`](Papers/arxiv_2209_05520/). Every theorem, lemma, fact, and cited auxiliary result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Every algorithmic result carries a deterministic polynomial-time computability certificate (`Turing.MultiTapeTM.ComputableInPolyTime` from `CslibFrontier`), evaluated against exact Euclidean distance in `EuclideanSpace ℝ (Fin 2)`.

## Source & Attribution

- **Title**: *Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation Algorithm*
- **Author(s)**: Fabrizio Grandoni, Claire Mathieu, Hang Zhou
- **Copyright**: Copyright © 2022 Fabrizio Grandoni, Claire Mathieu, Hang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05520 (`arXiv:2209.05520v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Statement Mapping

Theorem, lemma, and fact numbers follow the shared `theorem` counter of `main.tex` (`\declaretheorem{theorem}`, `\newtheorem{lemma}[theorem]{Lemma}`, `\newtheorem{fact}[theorem]{Fact}`), with definitions and algorithms on their respective counters. All Lean declarations are rooted in `Papers.arxiv_2209_05520`.

| Source item (`main.tex` lines) | Lean declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Unsplittable Euclidean CVRP (`101–111`) | `Plane`, `CVRPInstance`, `CVRPSolution`, `Feasible`, `tourDemand`, `tourCost`, `solCost`, `opt`, `IsOptimal`, `RatCVRPInput`, `IsPolyTimeApprox` | `Defs.lean` | Exact Euclidean distance in `EuclideanSpace ℝ (Fin 2)`; polytime on rational inputs |
| Theorem 1 (`thm:main`, `117–121`) | `thm_main` | `FewToursAndMain.lean` | Polytime `(2 + ε)`-approx for every `ε > 0` |
| Definition 1 (`124–126`) | `IsBig`, `IsSmall`, `AllBig` | `Defs.lean` | Big (`demand ≥ ε`) vs small (`demand < ε`) terminals |
| Theorem 2 (`thm:big-demands`, `127–130`) | `thm_big_demands` | `BigTerminals.lean` | Polytime `(1 + ε)`-approx (PTAS) when all terminals are big |
| Definition 2 (`def:bounded-dist`, `272–277`) | `boundedDistConst`, `HasBoundedDistance` | `Defs.lean` | `C = (1 / ε) ^ (1 / ε)` and `D_max ≤ C * D_min` |
| Lemma 3 (`lem:bounded-distance`, `279–282`) | `lem_bounded_distance`, `lem_bounded_distance_of_bounded_rho`, `lem_bounded_distance_additive_counterexample` | `BoundedDistance.lean` | Multiplicative `ρ * (1 + ε)` and bounded-`ρ` additive `ρ + ε` (see Formalization Notes) |
| Lemma 4 (`lem:assignment`, `292–297`) | `maxWeight`, `lem_assignment` | `Assignment.lean` | Proved unconditionally via fractional cycle elimination |
| Lemma 5 (`lem:rad`, `301–304`) | `lem_rad` | `Rad.lean` | Proved unconditionally via random-offset tour splitting |
| Definition 3 (`def:center`, `307–314`) | `K1`, `K2`, `KConst`, `polarCenter`, `polarCenters`, `voronoiCell`, `cellBoundaryLen` | `Centers.lean` | Polar grid centers, Voronoi cells, and perimeter |
| Fact 6 (`fact:centers`, `315–318`) | `fact_centers_card_le`, `fact_centers_card_counterexample`, `fact_centers_dist_le`, `fact_centers_bd_le` | `Centers.lean` | Distance `≤ ε² D_min / 2`, boundary `≤ ε² D_min`, repaired cardinality `≤ (9/8) K` (see Formalization Notes) |
| Lemma 7 (`lem:big-demands`, `325–328`) | `lem_big_demands`, `lem_big_demands_general_C` | `BigTerminals.lean` | Polytime `(1 + ε)`-approx for big bounded-distance instances |
| Algorithm 1 (`alg:big-terminals`, `330–352`) | `BigParams.algBigTerminals`, `BigParams.computableInPolyTime_algBigTerminals` | `BigTerminalsAlg.lean` | Polar-grid snapping, adaptive demand rounding, tour-type search |
| Lemma 8 (`lem:big-demands-1`, `356–360`) | `lem_big_demands_1` | `BigTerminals.lean` | `opt I' ≤ (1 + δ / 2) * opt I` |
| Lemma 9 (`lem:big-demands-2`, `385–388`) | `lem_big_demands_2` | `BigTerminals.lean` | Polytime `(1 + η)`-optimal solution to rounded instance `I'` (integer-scaled exact Euclidean costs) |
| Lemma 10 (`lem:big-demands-conversion`, `397–400`) | `lem_big_demands_conversion` | `BigTerminals.lean` | `solCost I S ≤ (1 + δ / 2) * solCost I' S` |
| Theorem 11 (`thm:general-demands`, `411–414`) | `thm_general_demands` | `FewToursAndMain.lean` | Polytime `(2 + 300 * ε)`-approx under `HasBoundedDistance ε` |
| Algorithm 2 (`alg:main`, `416–429`) | `algMain` | `FewToursAndMain.lean` | Dispatches on total demand `Y` between TSP, `algManyTours`, and `algFewTours` |
| Theorem 12 (`thm:manytours`, `445–448`) | `thm_manytours` | `ManyTours.lean` | Polytime `(2 + 300 * ε)`-approx under bounded distance and `OPT.length ≥ Γ` |
| Algorithm 3 (`alg:manytours`, `451–479`) | `algManyTours`, `computableInPolyTime_algManyTours` | `ManyToursAlg.lean` | Per-cell TSP, greedy segment clustering, coarse big-terminal solve, expansion |
| Fact 13 (`fact:manytours`, `490–494`) | `fact_manytours`, `fact_manytours_gamma`, `ratPolar_card_mul_two_Dmax_le` | `ManyToursW.lean` | `K * 2 * D_max ≤ ε * opt I` when `OPT.length ≥ Γ` |
| Lemma 14 (`lem:W`, `502–505`) | `clusteringCost`, `lem_W` | `ManyToursW.lean` | `W ≤ (1 + 11 * ε) * opt I` via Karp cell patching |
| Lemma 15 (`lem:coarse`, `538–542`) | `lem_coarse` | `ManyToursCoarseOpt.lean` | `opt I' ≤ (1 + 187 * ε) * opt I` via `lem_assignment` and `lem_rad` |
| Theorem 16 (`thm:fewtours`, `604–608`) | `thm_fewtours`, `thm_fewtours_general` | `FewToursAndMain.lean` | Polytime `(2 * (1 + ε))`-approx when `OPT.length ≤ 2 * Γ` |
| Algorithm 4 (`alg:fewtours`, `610–631`) | `algFewTours` | `FewToursAndMain.lean` | Demand rounding down to `1 / (2n)` multiples, bounded-tours DP, 2-way tour split |
| Lemma 17 (`lem:Arora-modified`, `633–636`) | `algAroraAsano`, `arora_asano_bounded_tours`, `lem_arora_modified`, `euclidean_tsp_ptas` | `QuadtreeDP.lean` | Full Arora–Asano shifted-quadtree portal-respecting DP proved from scratch |

## Formalization Notes

Two minor constant/quantifier adjustments were needed to make intermediate statements hold verbatim, each accompanied by a public compiling counterexample theorem under standard Lean axioms and a sharp repair used downstream:

1. **Integer rounding in center count (Fact 6 / `fact:centers`, `main.tex:316`, `arXiv:2209.05520v1`)**:
   In Definition 3, $K_1 = 4C/\varepsilon^2$ and $K_2 = 8\pi C/\varepsilon^2$ are real numbers rather than integers (indeed, $K_2$ is irrational for rational $\varepsilon, C$). Counting integer indices $0 \le i < K_1$ and $0 \le j < K_2$ yields $|Z| = \lceil K_1 \rceil \cdot \lceil K_2 \rceil$, which strictly exceeds $K = K_1 K_2 = 32\pi C^2/\varepsilon^4$.
   - Counterexample witness: `Papers.arxiv_2209_05520.fact_centers_card_counterexample` (`Centers.lean`), proving `KConst (1 / 2) 1 < (polarCenters 0 1 (1 / 2) 1).card` using the irrationality of $\pi$.
   - Sharp repair: `Papers.arxiv_2209_05520.fact_centers_card_le` proves `|Z| ≤ (9 / 8) * K` for all `0 < ε ≤ 1 / 2` and `1 ≤ C`, which preserves all asymptotic bounds throughout Sections 4 and 5.1.

2. **Multiplicative vs. additive error in bounded-distance reduction (Lemma 3 / `lem:bounded-distance`, `main.tex:279–282`, `arXiv:2209.05520v1`)**:
   Lemma 3 states that a single partition with ratio bound $C = (1/\varepsilon)^{1/\varepsilon}$ independent of $\rho$ turns $\rho$-approximate subinstance solutions into a $(\rho + \varepsilon)$-approximate global solution for any $\rho \ge 1$. Because the dyadic-shift patching overhead scales with $\rho \cdot \mathrm{opt}$, the bound achieved by a $\rho$-independent partition is multiplicative, $\rho(1 + \varepsilon)$, rather than additive $\rho + \varepsilon$ for arbitrarily large $\rho$.
   - Counterexample witness: `Papers.arxiv_2209_05520.lem_bounded_distance_additive_counterexample` (`BoundedDistance.lean`), proving that for every `0 < ε ≤ 1 / 2` there exist a positive-demand instance `I` and `ρ ≥ 1` such that for every partition of `I` into bounded-distance subinstances, suitable `ρ`-approximate subinstance solutions merge into a feasible global solution of cost strictly exceeding `(ρ + ε) * opt I`.
   - Sharp repairs: `Papers.arxiv_2209_05520.lem_bounded_distance` establishes the multiplicative `(ρ * (1 + ε))`-approximation for all `ρ ≥ 1`, and `Papers.arxiv_2209_05520.lem_bounded_distance_of_bounded_rho` recovers the exact additive `(ρ + ε)`-approximation whenever `1 ≤ ρ ≤ R` (by rescaling `ε' := min (ε / R) (2 ^ (-100 : ℤ))`). Every application in the paper (`ρ = 1 + ε / 2` in Theorem 2 and `ρ = 2 + 300 * ε'` in Theorem 1) lies inside a fixed constant range `ρ ≤ R`, so both main theorems hold with exact approximation factors `1 + ε` and `2 + ε`.

3. **Exact rational inputs, exact real Euclidean objective, and self-contained proofs**:
   - Polynomial-time algorithms operate on exact rational inputs `RatCVRPInput` (`ℚ × ℚ` coordinates and rational demands in `[0, 1]`) with `CslibFrontier` multi-tape Turing machine complexity (`Turing.MultiTapeTM.ComputableInPolyTime`), while tour lengths and `opt I` use exact real Euclidean distance in `EuclideanSpace ℝ (Fin 2)`. Integer-scaled Euclidean distance approximations (`ScaledCost.lean`, `RatPolarGrid.lean`) bridge finite-precision rational computation and exact real Euclidean costs with arbitrarily small relative error (absorbed into the `1 + ε` budget in Lemmas 3, 9, and 17).
   - In Algorithm 4 (`algFewTours`), rounding demands down to multiples of `1 / (2n)` can allow an optimal solution `OPT_H` of the rounded instance `IHat` to use slightly more tours than a specific optimal solution of `I` if unmerged tours exist; `exists_optimal_numTours_bounds` guarantees an optimal solution to `IHat` with at most `max 1 (2 * K)` tours whenever `I` has an optimal solution with at most `K` tours, so calling `arora_asano_bounded_tours` with tour cap `max 1 (2 * K)` establishes `thm_fewtours` unconditionally.
   - Cited auxiliary results — Karp's cell-patching lemma (`KarpPatching.lean`, `CentersPatching.lean`), the Assignment Lemma of Becker–Paul (`Assignment.lean`), the radial tour-splitting lemma of Altinkemer–Gavish / Blauth–Traub–Vygen (`Rad.lean`), the shifted-annulus patching lemma (`AnnulusPatching.lean`, `DyadicShift.lean`), and the Arora–Asano shifted-quadtree dynamic program (`Quadtree*.lean`) — are proved completely in Lean 4 under standard Lean axioms.
   - Joint non-vacuity of the main theorem hypotheses on concrete non-degenerate rational instances is certified by `nonvacuity_cvrp_main_and_big` and `nonvacuity_manytours_regime` (`FewToursAndMain.lean`).

## Module Structure

- **Core definitions & combinatorial primitives**: `Defs.lean`, `ScaledCost.lean`, `PolyListUtils.lean`, `Assignment.lean`, `Rad.lean`.
- **Geometric discretization & patching**: `KarpPatching.lean`, `PolarGrid.lean`, `Centers.lean`, `CentersPatching.lean`, `RatPolarGrid.lean`, `AnnulusPatching.lean`, `DyadicShift.lean`, `BoundedDistance.lean`.
- **Section 4 (Big terminals PTAS)**: `BigTerminalsAlg.lean`, `BigTerminalsRounded.lean`, `BigTerminals.lean`.
- **Section 5.2 (Arora–Asano bounded-tours DP & Euclidean TSP PTAS)**: `QuadtreeGrid.lean`, `QuadtreeDissection.lean`, `QuadtreeGlue.lean`, `QuadtreeWitness.lean`, `QuadtreePatchWalls.lean`, `QuadtreePatchGraph.lean`, `QuadtreeSubdivide.lean`, `QuadtreePatch.lean`, `QuadtreePatchPhases12.lean`, `QuadtreePatchRun.lean`, `QuadtreeSliceGeom.lean`, `QuadtreeSliceBridge.lean`, `QuadtreeSliceRuns.lean`, `QuadtreeSliceLeaf.lean`, `QuadtreeSlice.lean`, `QuadtreeShiftAvg.lean`, `QuadtreeDPPrimitives.lean`, `QuadtreeDPLeafCost.lean`, `QuadtreeDPLeafAlg.lean`, `QuadtreeDPGluePoly.lean`, `QuadtreeDPAlg.lean`, `QuadtreeDPSound.lean`, `QuadtreeDPComplete.lean`, `QuadtreeDP.lean`.
- **Section 5.1 (Many-tours clustering & coarse reduction)**: `ManyToursAlg.lean`, `ManyToursW.lean`, `ManyToursCoarse.lean`, `ManyToursCoarseGeom.lean`, `ManyToursCoarseOpt.lean`, `ManyTours.lean`.
- **Main assembly & non-vacuity**: `FewToursAndMain.lean` and umbrella [`Papers/arxiv_2209_05520.lean`](Papers/arxiv_2209_05520/).
