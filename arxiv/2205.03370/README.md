# Lean 4 Formalization of `arXiv:2205.03370`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Tight and Compact Sample Average Approximation for Joint Chance-constrained Problems with Applications to Optimal Power Flow* (`arXiv:2205.03370`, submitted 2022-05-06) in Lean 4 (`v4.36.0`), verified under the **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized pillars.

## Source & Attribution

- **Title**: *Tight and Compact Sample Average Approximation for Joint Chance-constrained Problems with Applications to Optimal Power Flow*
- **Author(s)**: Álvaro Porras, Concepción Domínguez, Juan M. Morales, Salvador Pineda
- **Copyright**: Copyright © 2022 Álvaro Porras, Concepción Domínguez, Juan M. Morales, Salvador Pineda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03370 (`arXiv:2205.03370v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical coverage**: Every compiled definition, optimization formulation, algorithm, proposition, theorem, and corollary in Sections 1–3 and Appendices A–B of `arXiv.tex` (lines 1–974) is formalized in Lean 4, including the probabilistic expected quadratic cost derivation for DC JCC-OPF, the illustrative three-bus power system (`Figure 2`), and the positive-definite rescaled Gaussian demand covariance matrix construction $\Sigma$ (`Section 3.2`).
- **Source statement discrepancies**: Three mathematical claims in `arXiv:2205.03370` require refined hypotheses (`M^κ < 0` vs `M^κ ≤ 0` screening at `κ ≥ 2`, fiber/box realizability for the reverse inclusion of Theorem 2.6 / Corollary A.12, and `2k ≤ |Π|` for the `k`-belt boundary in Appendix B). Verified compiling counterexamples and exact sharp repairs are documented in [Formalization Notes](#formalization-notes).
- **Numerical benchmark boundary**: Section 3.2 (`Tables 1–8`) reports computational experiments solved with GUROBI 9.1.2 on five PGLib test grids (`IEEE-RTS-24`, `IEEE-57`, `IEEE-RTS-73`, `IEEE-118`, `IEEE-300`); those empirical runtime, memory, and solver-gap measurements are computational benchmarks rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Section / Appendix | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2205_03370.lean`](Papers/arxiv_2205_03370/) | All | Public umbrella re-exporting all 11 paper modules |
| [`Defs.lean`](Papers/arxiv_2205_03370/Defs.lean) | §§1–2, App. A | General JCCP/SCCP `(1)`, SAA MIP `(2)`, rank-one JCCP `(4)`, row relaxations, scalar bounds $z_j^d, z_j^u$, line scores, and geometric/functional $k$-envelopes (Definitions 2.1–2.2) |
| [`TighteningScreening.lean`](Papers/arxiv_2205_03370/TighteningScreening.lean) | §2.1 | LP relaxation `(3)`, Algorithm 1 (`Iterative Coefficient Strengthening`), `T(κ)` exactness, `TS(1)` weak screening, and strict `TS(κ)` & accelerated Algorithm 1 (`κ ≥ 1`) |
| [`WeakScreeningCounterexample.lean`](Papers/arxiv_2205_03370/WeakScreeningCounterexample.lean) | §2.1 | Concrete `κ = 2` counterexample `weakScreeningCounterexample` refuting weak `M^2 ≤ 0` screening |
| [`EnvelopeRider.lean`](Papers/arxiv_2205_03370/EnvelopeRider.lean) | §2.2 | Closure-to-graph equivalence of $k$-envelopes, Proposition 2.3 (`U_j^{p+1}` valid inequality), weighted probability extension, and Algorithm 2 (bounded Rider Algorithm) |
| [`QuantileCuts.lean`](Papers/arxiv_2205_03370/QuantileCuts.lean) | App. A | Definitions A.1, A.4–A.5, A.8–A.9; Propositions A.2–A.3 (`𝓤_j = ℱℛ_j`); Theorems A.6–A.7 and A.10–A.11 (via `QuantileClosure`); `conv(𝓤_j) = X̄_j` |
| [`LowerHullCuts.lean`](Papers/arxiv_2205_03370/LowerHullCuts.lean) | §2.2 | Definition 2.4 (planar upper/lower hulls) and Algorithm 3 (Jarvis March lower-hull convexification) |
| [`RowConvexHull.lean`](Papers/arxiv_2205_03370/RowConvexHull.lean) | §§2.1–2.2, §3.2, App. A | Corollary 2.5 lower-hull valid inequalities `(6)`, `TS+V(κ)` coupling, Theorem 2.6 outer containment & fiber/box realizability + Corollary A.12 limit convergence, `boxEpigraphProblem`, and `thm26Counterexample` |
| [`OptimalPowerFlow.lean`](Papers/arxiv_2205_03370/OptimalPowerFlow.lean) | §3.1 | DC JCC-OPF `(8)`, affine control & power balance, expected quadratic generation cost, Big-$M$ OPF `(9)`, rank-one JCCP embedding, and transfer of `T`/`TS`/`V` results |
| [`OptimalPowerFlowCaseStudy.lean`](Papers/arxiv_2205_03370/OptimalPowerFlowCaseStudy.lean) | §§3.1–3.2 | Illustrative three-bus power system (`Figure 2`) and positive-definite rescaled Gaussian demand covariance matrix $\Sigma$ |
| [`MultidimensionalExtension.lean`](Papers/arxiv_2205_03370/MultidimensionalExtension.lean) | App. B | Rank-$q_j$ model, hyperplane $k$-envelopes (Definition B.1), $k$-belt boundary (`2k ≤ |Π|`, Definition B.2), and odd-$|\Pi|$ counterexample |
| [`KSetsDuality.lean`](Papers/arxiv_2205_03370/KSetsDuality.lean) | App. B | Hyperplane-separable $k$-sets (Definition B.3), binomial upper bound, complement symmetry, and planar point–line duality |
| [`QuantileClosure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntegerProgramming/QuantileClosure.lean) | App. A background | General, paper-independent formalization of Xie & Ahmed (2018) quantile cuts, conjunctive convex hulls, and Hausdorff convergence |

## Formalization Notes

### Source Statement Notes and Discrepancies (`arXiv:2205.03370`)

This section records mathematical statement discrepancies identified while formalizing the compiled source of Álvaro Porras, Concepción Domínguez, Juan M. Morales, and Salvador Pineda, *Tight and Compact Sample Average Approximation for Joint Chance-constrained Problems with Applications to Optimal Power Flow*, `arXiv:2205.03370` (`arXiv.tex`, submitted 2022-05-06). Each item cites the exact compiled location, summarizes the discrepancy under the paper's stated assumptions, provides a verified counterexample in Lean 4 under the standard Lean axioms, and states the sharp repaired theorem proved in the formalization.

---

### 1. Weak constraint screening rule $M^\kappa_{js} \le 0$ for $\kappa \ge 2$ (`§2.1`, `arXiv.tex` lines 228–229)

- **Source statement**: Subsection 2.1 (lines 228–229) states that if Algorithm 1 (`Iterative Coefficient Strengthening`) produces $M^\kappa_{js} \le 0$ after $\kappa$ iterations, constraint $(j, s)$ in `(2c)` is redundant and can be deleted (`TS(κ)`) without altering the feasible region or optimal objective value of problem `(2)`.
- **Discrepancy**: At $\kappa = 1$, this holds unconditionally (`SAAMIPProblem.screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion` in `TighteningScreening.lean`), because at step $k = 0$ every point $(x, 0)$ with $x \in X$ belongs to the initial $M^0 = \infty$ LP relaxation. At $\kappa \ge 2$, however, the step-1 LP constraints can restrict the step-2 LP relaxation so that $\max_{(x,y) \in \mathrm{Rel}_1} (a_{js}^\top x - b_{js}) = 0$ even when constraint $(j, s)$ is active on true MIP points with $y_s = 0$. Deleting rows with $M^2_{js} = 0$ then removes active constraints and enlarges the feasible region.
- **Verified counterexample (`WeakScreeningCounterexample.lean`)**: `weakScreeningCounterexample` constructs a 2D problem with $X = [0, 1]^2$, $|J| = 2$, $|S| = 3$, $p = 1$, linear objective $f(x) = -x_0$, $a_{1,s} = (1, 0)$ and $b_{1,s} = 1/2$ for $s \in \{1, 2\}$, and always-violated row $0$ in scenario $0$ ($a_{0,0} = (0, 0)$, $b_{0,0} = -10$). As proved in `weakScreeningCounterexample_tunedBigM_two`, `weakScreeningCounterexample_screenedMIPProjX_weak_two`, and `weakScreeningCounterexample_discrepancy`:
  - the true feasible region is $[0, 1/2] \times [0, 1]$ with minimum objective $-1/2$;
  - Algorithm 1 delivers $M^2_{1,1} = M^2_{1,2} = 0$;
  - deleting $M^2_{js} \le 0$ constraints admits $(1, 1) \notin \mathcal{FR}$, expands the MIP projection to all of $[0, 1]^2$, and drops the optimal value from $-1/2$ to $-1$.
- **Sharp repair (`TighteningScreening.lean`, `RowConvexHull.lean`)**: Under the strict screening threshold $M^\kappa_{js} < 0$ (retaining `0 ≤ M^κ_{js}` constraints), `TS(κ)` and `TS+V(κ)` preserve the exact MIP feasible region and optimal objective value for all $\kappa \ge 1$ whenever $J$ is finite, $X$ is compact and convex, the cut set $V$ is convex and valid, and the step-$(\kappa - 1)$ LP relaxation is nonempty (`SAAMIPProblem.screenedMIPProjXWithCuts_strict_eq_feasibleRegion`, `RankOneJCCPProblem.screenedMIPProjXWithCuts_validCutIntersection_strict`).

---

### 2. Reverse inclusion in Theorem 2.6 and Corollary A.12 (`§2.2`, `App. A`, `arXiv.tex` lines 351–365, 918–924)

- **Source statement**: Theorem 2.6 (`arXiv.tex`, lines 351–365) states that whenever the deterministic feasible set $X$ is nonempty and compact, the lower-hull linear valid inequalities `(6)` for all $j \in \mathcal{J}$ yield $\bigcap_{j \in \mathcal{J}} \mathrm{conv}(\mathcal{FR}_j)$. Likewise, Corollary A.12 (`arXiv.tex`, lines 918–924) equates the explicit inequalities `(6)` with the limit quantile closure $\widebar{X}_j = \mathrm{conv}(\mathcal{FR}_j)$. (Note that the un-convexified functional identity $\mathcal{U}_j \subseteq \mathrm{conv}(\mathcal{U}_j) = \widebar{X}_j = \mathrm{conv}(\mathcal{FR}_j)$ in line 920 holds unconditionally for compact convex $X$ and is proved as `RankOneJCCPProblem.upperEnvelopeRegion_subset_and_convexHull_eq_limitRowQuantileClosure` in `QuantileCuts.lean`.)
- **Discrepancy**: For compact convex $X$, $p < |S|$, and general-position lines, the outer containment $\mathrm{conv}(\mathcal{FR}_j) \subseteq \mathrm{lowerHullValidRegion}_j$ (and jointly $\bigcap_{j} \mathrm{conv}(\mathcal{FR}_j) \subseteq \mathrm{validCutIntersection}$) holds unconditionally (`RankOneJCCPProblem.convexHull_rowFeasibleRegion_subset_lowerHullValidRegion`, `RankOneJCCPProblem.iInter_convexHull_rowFeasibleRegion_subset_validCutIntersection`). However, the reverse inclusion fails without an additional geometric assumption coupling $X$ to the projection $(\hat{a}_j^\top x, -x^\top a_j^0)$: inequalities `(6)` depend only on the lower hull of $U_j^{p+1}$ over $[z_j^d, z_j^u]$, whereas $X$ can couple $\hat{a}_j^\top x$ and $x^\top a_j^0$ so that $\mathcal{FR}_j$ is strictly smaller than the lower-hull polyhedron intersected with $X$.
- **Verified counterexample (`RowConvexHull.lean`)**: `thm26Counterexample` is a nonempty, compact, convex 2D rank-one JCCP on $X = [0, 2]^2$ with $|J| = 1$, $|S| = 3$, $p = 1$, $f(x) = x_0$, $\hat{a} = (1, 0)$, $a^0 = (-1, 0)$, and general-position lines `tentLineΩ := ![2, -2, 0]`, `tentLineB := ![-1, -5, 4]` (`tentLines_generalPosition`, envelope $U^2(z) = \min(2z + 1, -2z + 5)$ on $[0, 2]$). As proved in `thm26Counterexample_rowFeasibleRegion_eq`, `thm26Counterexample_convexHull_rowFeasibleRegion_eq`, `thm26Counterexample_witness_mem_lowerHullValidRegion`, and `thm26Counterexample_discrepancy`:
  - $\mathcal{FR} = \mathrm{conv}(\mathcal{FR}) = \widebar{X} = [5/3, 2] \times [0, 2]$;
  - $(1, 0) \in \mathrm{lowerHullValidRegion}() \setminus \mathrm{conv}(\mathcal{FR}())$, so $\mathrm{conv}(\mathcal{FR}()) \subset \mathrm{lowerHullValidRegion}()$ and $\widebar{X}() \subset \mathrm{lowerHullValidRegion}()$ strictly;
  - `validCutIntersection ≠ ⋂ j, convexHull ℝ (rowFeasibleRegion j)` and $\inf_{x \in \mathrm{lowerHullValidRegion}()} x_0 = 1 < 5/3 = \inf_{x \in \mathrm{conv}(\mathcal{FR}())} x_0$.
- **Sharp repair (`RowConvexHull.lean`)**: Exact equality $\mathrm{lowerHullValidRegion}_j = \mathrm{conv}(\mathcal{FR}_j) = \widebar{X}_j$ (and jointly across all $j \in \mathcal{J}$) holds whenever $X$ satisfies biorthogonal fiber realizability in the $(\hat{a}_j, -a_j^0)$ plane (`RankOneJCCPProblem.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_fiberRealizable`, `RankOneJCCPProblem.validCutIntersection_eq_iInter_convexHull_of_fiberRealizable`), and in particular when $X$ contains a decoupled $[z_j^d, z_j^u] \times [t_d, t_u]$ coordinate fiber bounding $U_j^{p+1}$ (`RankOneJCCPProblem.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_boxFiber`, instantiated on $[0, 2] \times [0, 10]$ in `boxEpigraphProblem_summary`).

---

### 3. $k$-belt boundary identity for odd $|\Pi|$ at $k = \lceil |\Pi| / 2 \rceil$ (`App. B`, `arXiv.tex` lines 949–951, 962)

- **Source statement**: Definition B.2 (`arXiv.tex`, lines 949–951) defines the $k$-belt of a set of hyperplanes $\Pi$ for $0 \le k \le \lceil |\Pi| / 2 \rceil$ as the closure of the set of points having both lower score and upper score at least $k$, and line 962 states that the boundary of the $k$-belt equals the union of the $k$-upper and $k$-lower envelopes.
- **Discrepancy**: When $|\Pi|$ is odd and $k = \lceil |\Pi| / 2 \rceil$, one has $2k = |\Pi| + 1 > |\Pi|$. Since the sum of the lower score, the number of containing hyperplanes, and the upper score of any point equals $|\Pi|$ (`lowerHyperplaneScore_add_onHyperplane_add_upperHyperplaneScore`), no point can simultaneously have lower score $\ge k$ and upper score $\ge k$. Thus the $k$-belt and its boundary are empty, whereas the $k$-upper and $k$-lower envelopes are nonempty.
- **Verified counterexample (`MultidimensionalExtension.lean`)**: `oddBeltCounterexampleΩ` and `oddBeltCounterexampleB` define three pairwise distinct general-position lines on $\mathbb{R}^1$ ($|\Pi| = 3$, $k = \lceil 3 / 2 \rceil = 2$). Theorems `oddBeltCounterexample_kBeltSet_eq_empty`, `oddBeltCounterexample_zero_mem_upper_and_lower`, and `oddBeltCounterexample_frontier_ne_union` prove that `kBeltSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 = ∅` (so its frontier is `∅`), whereas `(0, 0)` belongs to both `kUpperEnvelopeHyperplaneSet` and `kLowerEnvelopeHyperplaneSet` at $k = 2$.
- **Sharp repair (`MultidimensionalExtension.lean`)**: Restricting to $2k \le |\Pi|$ (equivalently $k \le \lfloor |\Pi| / 2 \rfloor$, which matches the even case $|\Pi| = 8, k = 4$ in Figure 3) restores the unconditional boundary identity `frontier (kBeltSet Ω b k) = kUpperEnvelopeHyperplaneSet Ω b k ∪ kLowerEnvelopeHyperplaneSet Ω b k` for all pairwise distinct hyperplane families and all $0 \le k \le \lfloor |\Pi| / 2 \rfloor$ (`frontier_kBeltSet_eq_union_envelopes_of_two_mul_le`).
