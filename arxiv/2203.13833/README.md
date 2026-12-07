# When Removing an Independent Set Is Optimal for Reducing the Chromatic Number

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie, John Haslegrave, and Ross J. Kang, *When removing an
independent set is optimal for reducing the chromatic number* (`arXiv:2203.13833v2`,
*European Journal of Combinatorics* **115** (2024), 103781).

## Formalization Notes

Paper: Stijn Cambie, John Haslegrave, and Ross J. Kang, *When removing an independent set is
optimal for reducing the chromatic number*, `arXiv:2203.13833v2` (*European J. Combin.* **115**
(2024), 103781), source `ivs5.tex`.

### 1. Lower bound $\Delta \ge 3$ in Proposition 12 (`ivs5.tex`, lines 385–399)

- **Source statement (`ivs5.tex`, lines 385–387)**:
  > For every integer $\Delta \ge 2$, there exists a graph $G$ with $\Delta(G) = \Delta$ and
  > $\omega(G) = \chi(G) = \bigl\lceil \frac{2}{3}(\Delta + 1) \bigr\rceil - 1$ such that
  > $\mathrm{vs}_\chi(G) = \mathrm{vs}_\omega(G) < \mathrm{ivs}_\omega(G) = \mathrm{ivs}_\chi(G)$.
- **Boundary analysis at $\Delta = 2$**:
  When $\Delta = 2$, the target chromatic number evaluates to
  $\bigl\lceil \frac{2}{3}(2 + 1) \bigr\rceil - 1 = 2 - 1 = 1$. Every simple graph $G$ with
  $\chi(G) = 1$ is edgeless ($G = \bot$), so every vertex subset of $G$ is independent and
  $\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ (moreover, for any finite graph of maximum degree at
  most $2$, $\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ holds unconditionally; in the proof on
  line 389, $k = 1$ and $a = 2k - \Delta = 0$ make each shared core $K_a$ empty). In Section 5
  (`ivs5.tex`, line 540), Proposition 12 is invoked only for $\Delta \in \{3, 4\}$.
- **Lean counterexample and amended theorem (`Papers/arxiv_2203_13833/CliqueStability.lean`)**:
  - Disproofs at $\Delta = 2$:
    `Papers.arxiv_2203_13833.not_exists_constr1_at_two`,
    `Papers.arxiv_2203_13833.not_exists_constr1_fin_at_two`, and
    `Papers.arxiv_2203_13833.not_exists_constr1_maxDegree_two`.
  - Repaired formulation for all $\Delta \ge 3$:
    `Papers.arxiv_2203_13833.exists_graph_constr1_of_three_le` (with explicit exact values
    $\mathrm{vs}_\chi(G) = \mathrm{vs}_\omega(G) = k + 1$ and
    $\mathrm{ivs}_\omega(G) = \mathrm{ivs}_\chi(G) = k + 2$ in
    `Papers.arxiv_2203_13833.chromaticVertexStability_constr1Graph` and
    `Papers.arxiv_2203_13833.indepChromaticVertexStability_constr1Graph`).

### 2. Maximum-degree threshold $\chi \ge 7$ in Remark 10 (`ivs5.tex`, lines 268–272)

- **Source remark (`ivs5.tex`, lines 268–272)**:
  > Note that one can do the same construction with $\lceil \frac{\chi}{a} \rceil - 1$ copies of
  > $K_{\chi - 2} \vee a K_1$. This has the same maximum degree, and now $\mathrm{vs}_\chi(G) = 2$,
  > while $\mathrm{ivs}_\chi(G) = \lceil \frac{\chi}{a} \rceil$. So even for
  > $\chi(G) \ge (1 - o(1))\Delta(G)$, the difference between $\mathrm{ivs}_\chi(G)$ and
  > $\mathrm{vs}_\chi(G)$ can be unbounded.
- **Small-$\chi$ degree check ($4 \le \chi \le 6$ vs. $\chi \ge 7$)**:
  With $a = \lceil \sqrt{\chi} \rceil$ and $m_\chi = \lceil \chi / a \rceil - 1$ copies of
  $K_{\chi - 2} \vee a K_1$, the identities $\mathrm{vs}_\chi(G) = 2$ and
  $\mathrm{ivs}_\chi(G) = \lceil \chi / a \rceil$ (as well as the unboundedness of
  $\mathrm{ivs}_\chi(G) - \mathrm{vs}_\chi(G)$) hold for all $\chi \ge 4$. In the central clique
  $K_\chi$, each vertex has degree $\chi - 1 + m_\chi$: for $\chi \ge 7$ one has
  $\lceil \chi / a \rceil \ge 3$ ($m_\chi \ge 2$), so $\Delta(G) = \chi + \max\{1, \lceil \chi / a
  \rceil - 2\}$ agrees with the $2$-copy construction of Proposition 9; for $\chi \in \{4, 5, 6\}$,
  however, $\lceil \chi / a \rceil = 2$ gives $m_\chi = 1$ copy and maximum degree $\chi$ rather
  than $\chi + 1$.
- **Lean witness and exact theorems (`Papers/arxiv_2203_13833/LowerBoundConstruction.lean`)**:
  - Separation at $\chi = 4$ ($m_4 = 1$ has maximum degree $4$, vs. $5$ for $2$ copies):
    `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_four_ceil_sub_one_lt_two`.
  - Stability identities for all $\chi \ge 4$, equal maximum degree for all $\chi \ge 7$, and
    unbounded additive gap:
    `Papers.arxiv_2203_13833.chromaticVertexStability_sqrtBoundGraph_ceil_sub_one`,
    `Papers.arxiv_2203_13833.indepChromaticVertexStability_sqrtBoundGraph_ceil_sub_one`,
    `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_ceil_sub_one_eq_two`, and
    `Papers.arxiv_2203_13833.exists_unbounded_indep_sub_chromaticVertexStability`.

### 3. Interval parameter $k \ge 2$ in the proof of Theorem 2 (`ivs5.tex`, lines 550–552)

- **Source proof step (`ivs5.tex`, lines 550–552)**:
  In proving that $f(\Delta) \ge \Delta + 2 - k_\Delta$ holds for infinitely many $\Delta$, lines
  550–552 consider $(k + 1)(k + 2) \le \Delta \le k^2 + 4k + 1$ for $k \ge 1$ with
  $\chi = \Delta - k_\Delta + 1$, using $\chi + \lceil \chi / \lceil \sqrt{\chi} \rceil \rceil - 2
  \le \Delta$.
- **Boundary check at $k = 1$ ($\Delta = 6$)**:
  At $k = 1$, the interval consists solely of $\Delta = 6$ ($k_6 = 1$, $\chi = 6$): although
  $6 + \lceil 6 / 3 \rceil - 2 = 6$, Proposition 9's maximum degree has a floor term
  $\chi + \max\{1, \lceil \chi / \lceil \sqrt{\chi} \rceil \rceil - 2\} = 6 + 1 = 7 > 6$, and by
  Akbari et al. $f(6) = 6 < 7 = 6 + 2 - k_6$. For every $k \ge 2$, $\Delta \ge 12$ and
  $\lceil \chi / \lceil \sqrt{\chi} \rceil \rceil \ge 3$, so the $\max\{1, \cdot\}$ floor is
  inactive and $f(\Delta) \ge \Delta + 2 - k_\Delta$ holds across the entire interval; the statement
  of Theorem 2 itself holds unchanged.
- **Lean witness and repaired interval lemma (`Papers/arxiv_2203_13833/ThresholdSummary.lean`)**:
  - Boundary evaluation at $k = 1, \Delta = 6$:
    `Papers.arxiv_2203_13833.chromaticStabilityThreshold_six_lt`.
  - Sharp interval lemma for all $k \ge 2$ and infinitude theorem:
    `Papers.arxiv_2203_13833.sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval`
    and
    `Papers.arxiv_2203_13833.infinite_sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold`.

### 4. Strict upper bound in Proposition 5 (`ivs5.tex`, lines 156–160)

Proposition 5 in `ivs5.tex` states $|\mathcal{C}| \le \Delta + 1 + k_\Delta$ for any connected
union $\mathcal{C}$ of $(c + 1)$-critical subgraphs. The Lean formalization in
`Papers/arxiv_2203_13833/CriticalSubgraphs.lean` proves the strictly stronger bound
$|\mathcal{C}| < \Delta + 1 + k_\Delta$, which directly implies $|\mathcal{C}| \le \Delta + 1 +
k_\Delta$.

## Axioms

This formalization uses the three standard Lean 4 foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) plus one `PaperLib` `@[megatheorem]` dependency:

- `PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin`
  (declared in `PaperLib.Combinatorics.SimpleGraph.BrooksStability.MolloyReed`, backed by the
  megatheorem kernel axiom
  `_private.PaperLib.Combinatorics.SimpleGraph.BrooksStability.MolloyReed.0.PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin.megatheoremAx`):
  Molloy and Reed's stability form of Brooks' theorem (*J. Combin. Theory Ser. B* **109** (2014),
  134–195, Theorem 1; cited as Theorem 4 in `ivs5.tex`).

This megatheorem is used only in `Papers/arxiv_2203_13833/CriticalSubgraphs.lean`,
`Papers/arxiv_2203_13833/UpperBound.lean` (Theorem 3 and its Brooks-boundary witness), and Part 3 /
the combined summary statement in `Papers/arxiv_2203_13833/ThresholdSummary.lean`. All other
modules (`LowerBoundConstruction.lean`, `CycleFiveBlowup.lean`, `CliqueStability.lean`,
`SatIndepGraph.lean`, `SatConstruction.lean`), Haxell's theorem (Theorem 8), Question 1's negative
resolution, and Parts 1–2 of Theorem 2 depend solely on standard Lean axioms.

## Source & Attribution

- **Title**: *When removing an independent set is optimal for reducing the chromatic number*
- **Author(s)**: Stijn Cambie, John Haslegrave, Ross J. Kang
- **Copyright**: Copyright © 2024 Stijn Cambie, John Haslegrave, Ross J. Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13833 (`arXiv:2203.13833v2`); DOI: https://doi.org/10.1016/j.ejc.2023.103781; *European Journal of Combinatorics* **115** (2024), 103781
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, claim, proposition, theorem, figure witness, and remark of
`ivs5.tex` (`arXiv:2203.13833v2`) is formalized inside `namespace Papers.arxiv_2203_13833` across
the eight modules under `Papers/arxiv_2203_13833/` on canonical `SimpleGraph` and
`BooleanFunction.Literal` carriers.

- **Source discrepancies**: Two boundary refinements (Proposition 12 at $\Delta = 2$, repaired to
  $\Delta \ge 3$, and Remark 10's equal-maximum-degree range $\chi \ge 7$ vs. $4 \le \chi \le 6$)
  and the proof-step boundary $k \ge 2$ in Theorem 2 are documented with compiling genuine-carrier
  counterexamples in `## Formalization Notes`.

## Module Map

| Module | Paper Section & Results (`ivs5.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_13833/CriticalSubgraphs.lean` | Section 2 (Theorem 4, Proposition 5, Claim 6, Claim 7) | Molloy–Reed `(c + 1)`-critical subgraph order bound `≤ Δ + 1` (Theorem 4); intersection degree bound `c - k_Δ + 1` (`exists_le_ncard_neighbors_of_isVertexCritical_inter`, Claim 6); pairwise intersection in connected critical unions (`exists_inter_nonempty_iSup_isVertexCritical_of_brooksThresholdK`, Claim 7); connected critical-union order bound `< Δ + 1 + k_Δ` (`exists_natCard_iSup_isVertexCritical_lt_of_brooksThresholdK`, Proposition 5). |
| `Papers/arxiv_2203_13833/UpperBound.lean` | Section 2 (Theorem 3, Theorem 8) | Haxell's independent transversal theorem for clique partitions (`exists_isNIndepSet_of_clique_partition`, Theorem 8); main upper-bound theorem `vs_χ(G) = ivs_χ(G)` for `χ(G) = c + 1`, `c ≥ Δ + 1 - k_Δ` (`exists_chromaticVertexStability_eq_indep_of_brooksThresholdK`, Theorem 3); Brooks-boundary joint non-vacuity witness (`exists_joint_nonvacuity_upper_bound`). |
| `Papers/arxiv_2203_13833/LowerBoundConstruction.lean` | Section 3 (Proposition 9, Remark 10, Figure 1) & Section 5 (Figure 7) | Fibered clique-join graph `sqrtBoundGraph χ m`; lower-bound construction for `χ ≥ 4` (`exists_graph_chi_add_sqrt_bound`, Proposition 9); unbounded additive gap (`exists_unbounded_indep_sub_chromaticVertexStability`, Remark 10); `12`-vertex benchmark `fig5Graph` for Figure 7 (`Δ = 5, χ = ω = 4, vs_χ = 2, ivs_χ = 3`). |
| `Papers/arxiv_2203_13833/CycleFiveBlowup.lean` | Section 4 (Theorem 11: King's theorem & $C_5$ blow-up $G_k$) | Re-export of King's theorem (Theorem 11); clique blow-up `cycleFiveBlowup k` on `Fin 5 × Fin k` with `ω = 2k`, `Δ = 3k - 1`, `χ = ⌈5k/2⌉`, `vs_ω = 3`, `ivs_ω = ⊤`, and `vs_χ = ivs_χ ∈ {1, 2}` (`king_sharp_cycleFiveBlowup`). |
| `Papers/arxiv_2203_13833/CliqueStability.lean` | Section 4 (Proposition 12, Figures 2–3) | Disproof at `Δ = 2` (`not_exists_constr1_at_two`); repaired construction `constr1Graph Δ` for all `Δ ≥ 3` with `Δ(G) = Δ`, `ω = χ = ⌈2(Δ + 1)/3⌉ - 1`, `vs_χ = vs_ω = k + 1 < k + 2 = ivs_ω = ivs_χ` (`exists_graph_constr1_of_three_le`, Proposition 12). |
| `Papers/arxiv_2203_13833/SatIndepGraph.lean` | Section 4 ($p$-LIT $q$-SAT, Tovey, Karp, Figure 4, Lemma 14) | Multiset-clause CNF `IsPLitQSat`; Tovey's theorem (`isSatisfiableCNF_of_isPLitQSat_two_mul`); `satIndepGraph` & `augSatIndepGraph`; Karp equivalence (`isSatisfiableCNF_iff_exists_isNIndepSet_satIndepGraph`); clique-partition deletion (`exists_transversal_colorable_sub_one_of_clique_partition`, Lemma 14). |
| `Papers/arxiv_2203_13833/SatConstruction.lean` | Section 4 (Propositions 13 & 15, Figures 5–6) | Recursive unsatisfiable `m`-LIT `(2m - 1)`-SAT family `unsatPLitInstance m` with `χ(G(I)) = ω(G(I)) = 2m` (`exists_unsat_isPLitQSat_chromaticNumber_eq`, Proposition 13); augmented SAT separation (`exists_augSatIndepGraph_unsatPLitInstance`, Proposition 15); `m = 2` Figure 6 evaluation (`figureFour_augSatIndepGraph_spec`). |
| `Papers/arxiv_2203_13833/ThresholdSummary.lean` | Sections 1 & 5 (Question 1, Theorem 2) | Threshold function `chromaticStabilityThreshold` ($f(\Delta)$); negative resolution of Question 1 (`not_forall_chromaticStabilityThreshold_le_half_add_one`, `exists_graph_half_maxDegree_add_one_le_and_vs_lt_ivs`); Theorem 2 Parts 1–3 (`chromaticStabilityThreshold_summary`). |
