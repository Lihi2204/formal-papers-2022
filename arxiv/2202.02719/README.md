# No Weak $\varepsilon$-Nets for Lines and Convex Sets in Space (`arXiv:2202.02719v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *No weak $\varepsilon$-nets for lines and convex sets in space* by Otfried
Cheong, Xavier Goaoc, and Andreas F. Holmsen (`arXiv:2202.02719v3`, compiled source
`v12_arxiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorems or conditional hypotheses.

## Formalization Notes

Source: Otfried Cheong, Xavier Goaoc, and Andreas F. Holmsen, *No weak $\varepsilon$-nets for lines
and convex sets in space*, `arXiv:2202.02719v3` (`v12_arxiv.tex`).

All numbered theorems, propositions, lemmas, and claims in the compiled paper hold as stated. Two
minor formalization notes were recorded during verification:

### 1. Sign of the Upper Bound `≤ -2` in the Proof of Claim 6 (`v12_arxiv.tex`, lines 531–534 and 552–555)

- **Source location**: Section 6, proof of Claim 6, `v12_arxiv.tex`, lines 531–534 and lines
  552–555.
- **Note**: Claim 6 assumes $|x_i| \ge 2$ for $i \in \{1, 2, 3\}$, splitting each blue
  line into a positive ray $x_i \ge 2$ and a negative ray $x_i \le -2$. In the two displayed ray
  tables inside the proof, the minus sign on the upper bound $-2$ is omitted:
  1. For the main diagonal $(t, t, t)$ (lines 531–534), the negative rays $Q_1, Q_2, Q_3$ are
     printed with $x_1 \le 2$, $x_2 \le 2$, $x_3 \le 2$ instead of $x_1 \le -2$, $x_2 \le -2$,
     $x_3 \le -2$, and line 536 asserts that their orthogonal projections $q_i = \pi_u(Q_i)$ onto
     $u^\perp$ ($u = (1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3})$) form a separated triple. Under the
     literal bound $x_i \le 2$, the points at $(x_1, x_2, x_3) = (-13/4, 2, 2)$ satisfy
     $q_1 - \frac{5}{4} q_2 + \frac{1}{4} q_3 = 0$ in $u^\perp$, so $q_1, q_2, q_3$ have a collinear
     transversal and do not form a separated triple.
  2. Symmetrically, for the main diagonal $(t, -t, t)$ (lines 552–555), the rays $R_2$, $Q_1$, and
     $Q_3$ are printed with $x_2 \le 2$, $x_1 \le 2$, and $x_3 \le 2$ instead of $\le -2$, and line
     557 asserts that $r_1, r_2, r_3$ ($r_i = \pi_u(R_i)$ for
     $u = (1/\sqrt{3}, -1/\sqrt{3}, 1/\sqrt{3})$) form a separated triple. Under the literal bound
     $x_2 \le 2$, the points at $(x_1, x_2, x_3) = (2, 1/4, 2)$ satisfy
     $\frac{1}{4} r_1 + r_2 - \frac{5}{4} r_3 = 0$ in $u^\perp$, giving a counterexample to separation.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2202_02719.printedQRays` and
    `Papers.arxiv_2202_02719.not_separatedTriple_printed_qRays`
    (`Papers/arxiv_2202_02719/CubeDiagonals.lean`).
  - `Papers.arxiv_2202_02719.printedDiag2RRays` and
    `Papers.arxiv_2202_02719.not_separatedTriple_printed_diag2_rRays`
    (`Papers/arxiv_2202_02719/CubeDiagonals.lean`).
- **Resolution**: Using the intended negative-branch bounds $x_i \le -2$ matching the hypothesis
  $|x_i| \ge 2$ of Claim 6 restores separated triples with $0$ in the interior of each joint
  region and proves Claim 6 verbatim
  (`Papers.arxiv_2202_02719.exists_eps_cubeDiag_intersects_intrinsicInterior`).

### 2. Explicit Nonemptiness Hypothesis in the Weak $\varepsilon$-Net Theorem for Points

- **Source location**: Section 1, unnumbered Weak $\varepsilon$-net theorem.
- **Note**: The formalized statements `Papers.arxiv_2202_02719.weak_epsilon_net_points` and
  `Papers.arxiv_2202_02719.weak_epsilon_net_euclidean` include the explicit hypothesis `X.Nonempty`.
  This guard is mathematically necessary under the literal quantifier over all convex sets $K$: when
  $X = \emptyset$, the empty convex set $K = \emptyset$ satisfies
  $\varepsilon |X| = 0 \le |K \cap X|$, yet $K \cap T = \emptyset$ for every finite point set $T$
  (recorded as `Papers.arxiv_2202_02719.not_isPointWeakEpsNet_empty` in
  `Papers/arxiv_2202_02719/WeakEpsilonNetCounterexample.lean`).

## Source & Attribution

- **Title**: *No weak epsilon nets for lines and convex sets in space*
- **Author(s)**: Otfried Cheong, Xavier Goaoc, Andreas F. Holmsen
- **Copyright**: Copyright © 2022 Otfried Cheong, Xavier Goaoc, Andreas F. Holmsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02719 (`arXiv:2202.02719v3`); DOI: https://doi.org/10.1007/s00454-023-00573-2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, construction, claim, lemma, proposition, and theorem in the compiled paper
(`v12_arxiv.tex` up to `\end{document}`) is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction)**:
  - The unnumbered **Weak $\varepsilon$-net theorem** for finite point sets in $\mathbb{R}^d$
    (Alon–Bárány–Füredi–Kleitman) is deduced for unweighted nonempty finite sets
    (`IsPointWeakEpsNet`, `weak_epsilon_net_points`, `weak_epsilon_net_euclidean`) in
    `Papers.arxiv_2202_02719.WeakEpsilonNetCounterexample` from
    `PaperLib.Geometry.Convex.WeakEpsilonNet` (`Convex.barany_first_selection`,
    `Convex.exists_weak_eps_net_points`).
  - **Theorem 1**, refuting Bárány's conjecture on constant-size weak
    $\varepsilon$-nets for lines and convex sets in $\mathbb{R}^d$ for every $d \ge 3$,
    $0 < \varepsilon < 1$, and integer $k$, is proved in
    `Papers.arxiv_2202_02719.WeakEpsilonNetCounterexample` (`no_weak_eps_net_lines`,
    `no_weak_eps_net_lines_nat`, `no_weak_eps_net_lines_three`,
    `not_exists_lineWeakEpsNet_of_three_le`).
- **Section 2 (A construction in special position)**:
  - **Lemma 2**: the $n$-line ruling family `stabConfig n` on the hyperbolic
    paraboloid $\Sigma = \{z = xy\} \subseteq \mathbb{R}^3$ and its compact convex separation
    property (`stabConfig_spec`, `stab_lemma`) are proved in
    `Papers.arxiv_2202_02719.HyperbolicParaboloid`, together with the countable rational-parameter
    polytope refinement noted in **Section 7, Remark (ii)** (`exists_countable_stabFamily`).
- **Section 3 (A compactness argument)**:
  - The unnumbered **Compactness Principle** (De Bruijn–Erdős hypergraph coloring compactness for
    hypergraphs with finite hyperedges) is proved on canonical `Hypergraph.IsKColorable`
    (`PaperLib.Combinatorics.Hypergraph.HighGirthMulticolor`) in
    `PaperLib.Combinatorics.Hypergraph.Compactness`
    (`Hypergraph.isKColorable_of_forall_finite_induce`).
  - **Lemma 3**: finite subfamily extraction for compact convex families
    missed by every $k$-line set in $\mathbb{R}^3$ via compactness of line hitting sets and the
    minimal non-transversal hypergraph is proved in `Papers.arxiv_2202_02719.LineCompactness`
    (`finite_subfamily_misses_k_lines`, `finite_subfamily_misses_k_lines_three`,
    `finite_subfamily_misses_exact_k_lines_three`).
- **Sections 4 & 5 (Proof of Theorem 1 in three and higher dimensions)**:
  - Minkowski closed-ball inflation, compact $k$-tuple margin attainment, general-position line
    perturbation in $\mathbb{R}^3$, and orthogonal-projection lifting to $\mathbb{R}^d$ ($d \ge 4$)
    are formalized in `Papers.arxiv_2202_02719.LineSpace` and
    `Papers.arxiv_2202_02719.WeakEpsilonNetCounterexample`
    (`exists_specialPosition_no_weak_eps_net_three`, `exists_specialPosition_no_weak_eps_net`,
    `exists_compact_no_weak_eps_net_lines_le`).
- **Section 6 (A related question: red and blue lines in $\mathbb{R}^3$)**:
  - The red–blue convex separation predicate (`HasSeparatingConvexSet`), the coplanar parallel
    obstruction (`not_hasSeparatingConvexSet_parallel_between`), and the general-position positive
    cases $r \le 2$ (`hasSeparatingConvexSet_of_red_card_le_two`) and $b \le 3$
    (`hasSeparatingConvexSet_of_blue_card_le_three`) are proved in
    `Papers.arxiv_2202_02719.CubeCenters`.
  - **Claim 5**: separated triples of planar rays, their half-strips and joint
    region, containment in every spanned triangle, and interior stability under ray perturbations
    are proved in `Papers.arxiv_2202_02719.RedBlueRays`
    (`jointRegion_subset_initTriangle`, `mem_spannedTriangle_of_mem_jointRegion`,
    `exists_perturbation_mem_interior_jointRegion`).
  - **Claim 6**: intersection of $\varepsilon$-perturbed main diagonals of
    $[-1, 1]^3$ with the intrinsic interior of $T(x_1, x_2, x_3)$ whenever $|x_i| \ge 2$ is proved
    in `Papers.arxiv_2202_02719.CubeDiagonals`
    (`exists_eps_cubeDiag_intersects_intrinsicInterior`, `exists_eta_perturbed_cube_blue_red`).
    Minor sign-bound typos in two auxiliary ray displays inside the proof of Claim 6 are
    documented in `## Formalization Notes` with counterexamples (`not_separatedTriple_printed_qRays`,
    `not_separatedTriple_printed_diag2_rRays`).
  - **Proposition 4**: existence and open-ball metric stability of $9$
    blue lines and $13$ red lines in general position in $\mathbb{R}^3$ admitting no separating
    convex set are proved in `Papers.arxiv_2202_02719.RedBlueLines`
    (`exists_redBlue_nine_thirteen_stable`, `exists_redBlue_nine_thirteen_stable_finset`,
    `exists_redBlue_nine_thirteen_generalPosition`).
- **Section 7 (Final remarks)**:
  - Remark (i) records an open question on $2$-planes in $\mathbb{R}^4$ (no claim is asserted).
  - Remark (ii) on restricting $\beta^* \in \mathbb{N}$ and $s = 1/(k + 1)$ to obtain a countable
    family of compact convex polytopes in Lemma 2 is formalized as `stabConfig_effective` and
    `exists_countable_stabFamily` in `Papers.arxiv_2202_02719.HyperbolicParaboloid`.

## Module Map

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| `PaperLib.Geometry.Convex.WeakEpsilonNet` | §1 (Weak $\varepsilon$-net theorem) | `Convex.barany_first_selection`, `Convex.exists_weak_eps_net_points` |
| `PaperLib.Combinatorics.Hypergraph.Compactness` | §3 (Compactness Principle) | `Hypergraph.IsKColorable.induce`, `Hypergraph.isKColorable_of_forall_finite_induce`, `SimpleGraph.colorable_of_forall_finite_subset_induce` |
| `Papers.arxiv_2202_02719.LineSpace` | §§1–6 (Line space & general position) | `AffineLine`, `ptLineDist`, `lineDist`, `LinesInGeneralPosition`, `exists_perturbation_linesInGeneralPosition` |
| `Papers.arxiv_2202_02719.HyperbolicParaboloid` | §2 (Lemma 2), §7(ii) | `hyperbolicParaboloid`, `lambdaRuling`, `ellRuling`, `stabConfig`, `stab_lemma`, `exists_countable_stabFamily` |
| `Papers.arxiv_2202_02719.LineCompactness` | §3 (Lemma 3) | `HasLineTransversal`, `transversalHypergraph`, `finite_subfamily_misses_k_lines_three` |
| `Papers.arxiv_2202_02719.WeakEpsilonNetCounterexample` | §§1, 4, 5 (Theorem 1) | `IsPointWeakEpsNet`, `weak_epsilon_net_euclidean`, `IsLineWeakEpsNet`, `no_weak_eps_net_lines`, `not_exists_lineWeakEpsNet_of_three_le` |
| `Papers.arxiv_2202_02719.RedBlueRays` | §6 (Claim 5) | `PlanarRay`, `SeparatedTriple`, `jointRegion`, `mem_spannedTriangle_of_mem_jointRegion`, `exists_perturbation_mem_interior_jointRegion` |
| `Papers.arxiv_2202_02719.CubeDiagonals` | §6 (Claim 6) | `unitCube`, `twoUnitCube`, `cubeBlueLine`, `cubeDiagLine`, `IsEpsPerturbation`, `exists_eps_cubeDiag_intersects_intrinsicInterior` |
| `Papers.arxiv_2202_02719.CubeCenters` | §6 (Red–blue separation & cube centers) | `HasSeparatingConvexSet`, `hasSeparatingConvexSet_of_red_card_le_two`, `hasSeparatingConvexSet_of_blue_card_le_three`, `exists_eta_barycenterNormalLine_intersects_convexHull_twoCube` |
| `Papers.arxiv_2202_02719.RedBlueLines` | §6 (Proposition 4) | `exists_redBlue_nine_thirteen_stable`, `exists_redBlue_nine_thirteen_stable_finset`, `exists_redBlue_nine_thirteen_generalPosition` |
