# Formalization of `arXiv:2212.01017`: The Minimum Spectral Radius of Graphs with a Given Domination Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chang Liu and Jianping Li, *The minimum spectral radius of graphs with a
given domination number* (`arXiv:2212.01017v1`, 2022; journal version DOI
`10.1016/j.laa.2023.04.029`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` graph
theory, domination, and spectral graph theory carriers.

## Scope

Every theorem, lemma, fact, definition, and graph construction in the paper — including all cited
preliminary results (spanning-tree domination preservation, Collatz–Sinogowitz, Li–Feng path-sprout
monotonicity, Perron edge rotation, Hoffman–Smith edge subdivision, Lin–Guo leaf transfer, Ore's
bound, and the Payan–Xuong / Fink–Jacobson–Kinch–Roberts characterization of half-order trees) — is
formally proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero megatheorems.

Sharp boundary conditions omitted in the source text are proved together with explicit
counterexamples/disproofs (`## Formalization Notes`), notably the $\gamma = 1$ disproof
of Theorem 2.14 (`not_minPairwiseDist_eq_three_of_gamma_eq_one`, repaired sharply under `2 ≤ γ`) and
the $n = 7$ refutation of Conjecture 5.5 (`not_conjectureFiveFive` via $P_7$, alongside positive
proofs for $n = 3, 5$).

## Formalization Notes

Source: Chang Liu and Jianping Li, *The minimum spectral radius of graphs with a given domination
number*, `arXiv:2212.01017v1` (2022, `Manuscript_radomin_0812.tex`; journal version DOI:
`10.1016/j.laa.2023.04.029`).

All disproofs and adjusted formulations below are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Theorem 2.14 (`Manuscript_radomin_0812.tex:278-281`)

- **Compiled statement**: Let $G$ be the minimizer graph in $\mathbb{G}_{n,\gamma}$
  ($1 \le \gamma < \lceil n/3 \rceil$) and let $D(G)$ be a minimum dominating set of $G$; then
  $\min_{\{u,v\} \subseteq D(G)} d_G(u,v) = 3$.
- **Note**: At $\gamma = 1$ (e.g., $n = 4, \gamma = 1$, which satisfies $1 \le \gamma <
  \lceil 4/3 \rceil = 2$), the unique minimizer in $\mathbb{G}_{4,1}$ is the star $S_4$
  (`starGraph (0 : Fin 4)`), whose minimum dominating set $D = \{0\}$ has $|D| = 1$ and therefore
  contains no pair $\{u, v\} \subseteq D$ of distinct vertices (`minPairwiseDist {0} = 0 ≠ 3`).
- **Formalization**:
  - Disproof of the literal $\gamma = 1$ case:
    `Papers.arxiv_2212_01017.not_minPairwiseDist_eq_three_of_gamma_eq_one`
    (`Papers/arxiv_2212_01017/DistanceMin.lean`).
  - Adjusted formulation under $2 \le \gamma < \lceil n/3 \rceil$ (equivalently `2 ≤ γ` and
    `3 * γ < n`): `Papers.arxiv_2212_01017.minPairwiseDist_eq_three_of_isDominationSpectralMinimizer`
    (`Papers/arxiv_2212_01017/DistanceMin.lean`), together with uniqueness of $D$
    (`Papers.arxiv_2212_01017.eq_and_forall_adj_degree_eq_one_of_isDominationSpectralMinimizer`).
    Note also that line 340 in the proof misprints $1 \le \gamma \le \lceil n/3 \rceil$ for
    $1 \le \gamma < \lceil n/3 \rceil$.

### 2. Conjecture 5.5 (`Manuscript_radomin_0812.tex:944-947`)

- **Compiled statement**: Let $n \ge 3$ be odd. For any graph $G \in \mathbb{G}_{n,\lfloor n/2
  \rfloor}$, $\rho(G) \ge \rho(H)$ (intended: $\rho(H')$) and equality holds if and only if
  $G \cong H'$, where $H'$ (`oddHalfDomCandidate (n / 2)`) is obtained from
  $P_{\lfloor n/2 \rfloor} \circ K_1$ by once subdividing a pendant edge of a diameter.
- **Resolution**:
  - **Refuted at $n = 7$**: `pathGraph 7` lies in $\mathbb{G}_{7, 3}$ (`3 = ⌊7/2⌋`) and satisfies
    $\rho(P_7) < \rho(H'_3)$ because every vertex of $P_7$ has degree $\le 2$ whereas $H'_3$ has a
    vertex of degree $3$. Formalized in
    `Papers.arxiv_2212_01017.adjSpectralRadius_pathGraph_seven_lt_oddHalfDomCandidate_three` and
    `Papers.arxiv_2212_01017.not_conjectureFiveFive` (`Papers/arxiv_2212_01017/HalfOrder.lean`).
  - **Positive cases $n \in \{3, 5\}$**: At $n = 3$ and $n = 5$, $H'_1 \cong P_3$ and $H'_2 \cong
    P_5$ are indeed the unique minimizers (`Papers.arxiv_2212_01017.conjectureFiveFive_of_le_five`).
  - **Typographical note**: Line 946 prints $\rho(G) \ge \rho(H)$ instead of $\rho(G) \ge
    \rho(H')$.

### 3. Fact 2.11 (`Manuscript_radomin_0812.tex:202-204`)

- **Compiled statement**: For a tree $T$, there exists a minimum dominating set $D$ of $T$ such
  that all support vertices of $T$ are in $D$.
- **Note**: On the 2-vertex tree $P_2$ (`pathGraph 2`), both vertices are support vertices
  while $\gamma(P_2) = 1$, so no minimum dominating set contains all support vertices.
- **Formalization**:
  - Counterexample at $|V(T)| = 2$:
    `SimpleGraph.not_exists_minDominatingSet_forall_adj_degree_eq_one_pathGraph_two`
    (`PaperLib/Combinatorics/Domination/TreeDomination.lean`).
  - Adjusted formulation for all trees with `Fintype.card V ≠ 2`:
    `SimpleGraph.IsTree.exists_isDominatingSet_card_eq_and_forall_adj_degree_eq_one`
    (`PaperLib/Combinatorics/Domination/TreeDomination.lean`). (In addition, line 206 of the
    source proof argues as if a single omitted support vertex $u$ exists rather than replacing
    omitted support vertices inductively.)

### 4. Fact 2.12 (`Manuscript_radomin_0812.tex:209-211`)

- **Compiled statement**: Let $D$ be a minimum dominating set of $G$, then
  $\min_{\{u,v\} \subseteq D} d_G(u,v) \le 3$.
- **Note**: Existence of a distinct pair $\{u,v\} \subseteq D$ requires $\gamma(G) = |D|
  \ge 2$; at $\gamma = 1$ (e.g., $S_4$), $D$ has no 2-element subset.
- **Formalization**:
  - Counterexample at $\gamma = 1$ ($S_4$, `D = {0}`):
    `SimpleGraph.not_forall_exists_ne_dist_le_three_of_isDominatingSet`
    (`PaperLib/Combinatorics/Domination/TreeDomination.lean`).
  - Adjusted formulation with `2 ≤ D.card` formalized as
    `SimpleGraph.Connected.exists_ne_dist_le_three_of_isDominatingSet` and
    `SimpleGraph.Connected.minPairwiseDist_le_three`
    (`PaperLib/Combinatorics/Domination/TreeDomination.lean`).

### 5. Cited Preliminary Lemmas Missing Edge-Case Hypotheses

- **Lemma 2.6 (`Manuscript_radomin_0812.tex:156-158`, Li–Feng)**: States
  $\rho(G_{s,t}) > \rho(G_{s-1,t+1})$ for $v \in V(G)$ and $1 \le s \le t$ without assuming
  $|V(G)| \ge 2$. When $G \cong K_1$ (a connected 1-vertex graph), $G_{s,t} \cong P_{s+t+1} \cong
  G_{s-1,t+1}$ and equality holds (`SimpleGraph.attachTwoPaths_bot_unit_adjSpectralRadius_eq` in
  `PaperLib/Combinatorics/SpectralGraph/TreeCharpoly.lean`; generalized theorem proved with
  `[Nontrivial V]` in `SimpleGraph.Connected.adjSpectralRadius_attachTwoPaths_lt`).
- **Lemma 2.10 (`Manuscript_radomin_0812.tex:191-193`, Lin–Guo)**: States
  $\rho(G_{a+1,b-1}) > \rho(G_{a,b})$ for $u, v \in V(G)$ with $G - u \cong G - v$ and
  $a \ge b \ge 1$ without explicitly requiring $u \neq v$. When $u = v$, $G_{a,b} \cong G_{a+1,b-1}$
  (`SimpleGraph.exists_attachTwoLeaves_eq_self_adjSpectralRadius_eq` in
  `PaperLib/Combinatorics/SpectralGraph/TreeCharpoly.lean`; generalized theorem proved with
  `u ≠ v` in `SimpleGraph.Connected.adjSpectralRadius_attachTwoLeaves_lt`).

### 6. Minor Typographical Notes

- `Manuscript_radomin_0812.tex:118`: prints $d_T(G) \ge 3$ for $d_T(v) \ge 3$.
- `Manuscript_radomin_0812.tex:360`: prints $\mathbb{G}_{n,}$ for $\mathbb{G}_{n,\gamma}$ in
  Theorem 3.1.
- `Manuscript_radomin_0812.tex:587`: prints $f_3(a+2, 3a+1) = -(2a+1)^2 n + 12a^3 + 32a^2 + 11a - 1$
  before substituting $n = 3a + 1$ (the resulting bound $\ge 16a^2 + 4a - 2 > 0$ holds).
- `Manuscript_radomin_0812.tex:651`: prints $G_2(a, n-3, a)$ instead of $G_2(a, a-3, a)$ (for
  $n = 3a + 4$).
- `Manuscript_radomin_0812.tex:682, 692, 716`: cite "Theorem 4.2" (meaning Lemma 4.2), print
  $\phi(\mu, n) = 0$ for $\varphi(\mu, n) = 0$, and print $3n - 336 = 16$ at $a = 2, n = 11$.
- `Manuscript_radomin_0812.tex:933-935`: misprint $|\lambda I_{n/2}| = \lambda$ instead of
  $\lambda^{n/2}$ in the Schur-complement determinant for $\Phi(H \circ K_1, \lambda)$ (the true
  factor $\lambda^{|V(H)|}$ is proved in `SimpleGraph.charpoly_adjMatrix_coronaK1` in
  `PaperLib/Combinatorics/SpectralGraph/TreeCharpoly.lean`).

## Source & Attribution

- **Title**: *The minimum spectral radius of graphs with a given domination number*
- **Author(s)**: Chang Liu, Jianping Li
- **Copyright**: Copyright © 2022 Chang Liu, Jianping Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01017 (`arXiv:2212.01017v1`); journal version DOI: https://doi.org/10.1016/j.laa.2023.04.029 (*Linear Algebra and its Applications*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers/arxiv_2212_01017/`)

- `Papers/arxiv_2212_01017.lean`: Root entry point exporting the full formalization in
  `namespace Papers.arxiv_2212_01017`.
- `Papers/arxiv_2212_01017/Families.lean`: $\mathbb{G}_{n,\gamma}$ (`InDominationClass`),
  minimizer predicate (`IsDominationSpectralMinimizer`), $H_{\lfloor n/2 \rfloor, \lceil n/2
  \rceil}$ (`gammaTwoMinimizerGraph`), $G_1(a, b, c)$ (`gammaThreeStarTree`), $G_2(a, b, c)$
  (`gammaThreePathTree`), $H'_m$ (`oddHalfDomCandidate`), and $D_k$ (`dGraph`).
- `Papers/arxiv_2212_01017/TreeAndDistance.lean`: Theorem 2.3
  (`isTree_of_isDominationSpectralMinimizer`), unique distance-$\ge 3$ dominating sets on trees,
  pendant-path enumeration, spectral-domination path reduction
  (`exists_isTree_dominationNumber_eq_and_adjSpectralRadius_le`), and the double-fork spine
  analysis (`wGraph_case_three_le_dist`).
- `Papers/arxiv_2212_01017/DistanceMin.lean`: Complete proof of Theorem 2.14 under `2 ≤ γ` and
  `3 * γ < n` (`minPairwiseDist_eq_three_of_isDominationSpectralMinimizer`,
  `eq_and_forall_adj_degree_eq_one_of_isDominationSpectralMinimizer`), literal `γ = 1` disproof
  (`not_minPairwiseDist_eq_three_of_gamma_eq_one`), and joint non-vacuity witness
  (`exists_witness_minPairwiseDist_eq_three`).
- `Papers/arxiv_2212_01017/SmallGamma.lean`: Section 3, Theorem 3.1 (`theorem_three_one`)
  characterizing the unique spectral minimizers for $\gamma = 1$ ($S_n$), $\gamma = 2$
  ($H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$), and $\gamma = \lceil n/3 \rceil$ ($P_n$).
- `Papers/arxiv_2212_01017/GammaThreeCharpoly.lean`: Section 4 Perron edge-rotation elimination of
  $G_1(a, b, c)$ (`adjSpectralRadius_gammaThreePathTree_lt_gammaThreeStarTree`), Lin–Guo leaf
  balancing on $G_2(a, b, c)$, reduced characteristic polynomials $f_1, f_2, f_3$, and root
  separation.
- `Papers/arxiv_2212_01017/GammaThreeAnalysis.lean`: Section 4 asymmetric elimination
  (`exists_symm_adjSpectralRadius_lt_asymm`), symmetric unimodality comparisons, and global
  minimizer parameter `gammaThreeMinA`.
- `Papers/arxiv_2212_01017/GammaThree.lean`: Section 4 tree classification
  (`isTree_three_dom_iso_gammaThreePathTree_or_gammaThreeStarTree`), Lemma 4.1
  (`exists_iso_gammaThreePathTree_of_isDominationSpectralMinimizer`), Lemma 4.2
  (`exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer`), and Theorem 4.3
  (`(i)–(iii)`) characterizing the unique spectral minimizer in $\mathbb{G}_{n,3}$ for `11 ≤ n`.
- `Papers/arxiv_2212_01017/HalfOrder.lean`: Section 5 Theorem 5.4 ($P_{n/2} \circ K_1$ for even
  `n ≥ 2`), positive edge cases $n = 3, 5$ (`conjectureFiveFive_of_le_five`), and $n = 7$
  refutation of Conjecture 5.5 (`not_conjectureFiveFive`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/Domination/TreeDomination.lean`: spanning-tree domination
  preservation (Lemma 2.1), support-vertex inclusion (Fact 2.11 with $P_2$ counterexample),
  pairwise distance and surplus bounds (Facts 2.12–2.13), Ore's bound, unit-leaf corona domination,
  and Payan–Xuong / Fink–Jacobson–Kinch–Roberts characterization (Lemma 5.3).
- `PaperLib/Combinatorics/SpectralGraph/TreeCharpoly.lean`: tree vertex-expansion
  characteristic polynomial (Lemma 2.5(ii)), multi-leaf attachments and Lin–Guo theorem (Lemma 2.10),
  Chebyshev–Casorati identity and Li–Feng path-sprout theorem (Lemma 2.6), and $H \circ K_1$
  spectral radius monotonicity.
- `PaperLib/Combinatorics/SpectralGraph/Subdivision.lean`: elementary and twice edge
  subdivisions, canonical double-fork trees `wGraph` ($W_{m+6}$) with $\rho(W_{m+6}) = 2$, and the
  Hoffman–Smith theorem (Lemma 2.9) for internal paths and internal cycles.

*(Note: Definition 5.1, the general corona product $H_1 \circ H_2$, is already present in
`PaperLib/Combinatorics/FailedZeroForcing/Products.lean` as `SimpleGraph.corona`; Section 5 of
the paper uses the unit-leaf corona `SimpleGraph.coronaK1` from
`PaperLib/Combinatorics/VertexSpan/Metric.lean`, which cannot be co-imported with
`FailedZeroForcing.Products` due to an existing `SimpleGraph.wheelGraph` collision between those
upstream modules.)*

## Source Correspondence

| Source Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1 (`Manuscript_radomin_0812.tex:125`) | Class $\mathbb{G}_{n,\gamma}$ and minimizers | `InDominationClass`, `IsDominationSpectralMinimizer` |
| Lem. 2.1 (L130–132) | Spanning tree preserving min dominating set | `SimpleGraph.Connected.exists_isTree_le_dominationNumber_eq` |
| Lem. 2.2 (L134–136) | Subgraph monotonicity of $\rho$ | `SimpleGraph.adjSpectralRadius_mono`, `SimpleGraph.Connected.adjSpectralRadius_eq_iff_eq_of_le_right` |
| Thm. 2.3 (L139–141) | Minimizer in $\mathbb{G}_{n,\gamma}$ is a tree | `Papers.arxiv_2212_01017.isTree_of_isDominationSpectralMinimizer` |
| Lem. 2.4 (L143–145) | $P_n$ minimizes $\rho$ among connected graphs | `SimpleGraph.Connected.adjSpectralRadius_pathGraph_le`, `SimpleGraph.adjSpectralRadius_pathGraph` |
| Lem. 2.5 (L147–154) | Tree bridge and vertex charpoly formulas | `SimpleGraph.charpoly_adjMatrix_bridgeJoin`, `SimpleGraph.IsTree.charpoly_adjMatrix_eq_sub_sum_neighbors` |
| Lem. 2.6 (L156–158) | Li–Feng path-sprout monotonicity | `SimpleGraph.Connected.adjSpectralRadius_attachTwoPaths_lt` |
| Lem. 2.7 (L166–168) | Perron-vector edge rotation | `SimpleGraph.Connected.adjSpectralRadius_lt_rotateEdges` |
| Def. 2.8 / Lem. 2.9 (L170–183) | Internal paths, subdivisions, Hoffman–Smith | `SimpleGraph.Walk.IsInternalPath`, `SimpleGraph.twiceSubdivideEdge`, `SimpleGraph.Connected.adjSpectralRadius_subdivideEdge_lt` |
| Lem. 2.10 (L191–193) | Lin–Guo symmetric leaf transfer | `SimpleGraph.Connected.adjSpectralRadius_attachTwoLeaves_lt` |
| Fact 2.11 (L202–204) | Support vertices in a min dominating set | `SimpleGraph.IsTree.exists_isDominatingSet_card_eq_and_forall_adj_degree_eq_one` (sharp for `|V| ≠ 2`) |
| Fact 2.12 (L209–211) | Min distance $\le 3$ in min dominating set | `SimpleGraph.Connected.exists_ne_dist_le_three_of_isDominatingSet`, `SimpleGraph.Connected.minPairwiseDist_le_three` |
| Fact 2.13 (L220–222) | Non-dominating neighbor surplus for $3\gamma < n$ | `SimpleGraph.exists_three_le_card_neighborFinset_sdiff_of_three_mul_lt` |
| Thm. 2.14 (L278–281) | Min distance $= 3$ in minimizer ($2 \le \gamma, 3\gamma < n$) | `Papers.arxiv_2212_01017.minPairwiseDist_eq_three_of_isDominationSpectralMinimizer` (+ `not_minPairwiseDist_eq_three_of_gamma_eq_one`) |
| Sec. 3, Thm. 3.1 (L348–368) | Minimizers for $\gamma \in \{1, 2, \lceil n/3 \rceil\}$ | `Papers.arxiv_2212_01017.theorem_three_one` |
| Sec. 4, Lem. 4.1 (L393–402) | Elimination of $G_1$ for $\gamma = 3, n \ge 11$ | `Papers.arxiv_2212_01017.exists_iso_gammaThreePathTree_of_isDominationSpectralMinimizer` |
| Sec. 4, Lem. 4.2 (L404–671) | Symmetry $G_2(a, n - 2a - 7, a)$ | `Papers.arxiv_2212_01017.exists_iso_gammaThreePathTree_symm_of_isDominationSpectralMinimizer` |
| Sec. 4, Thm. 4.3 `(i)–(iii)` (L673–884) | Minimizer in $\mathbb{G}_{n,3}$ ($n \ge 11$) | `Papers.arxiv_2212_01017.isDominationSpectralMinimizer_gamma_three_iff`, `adjSpectralRadius_gammaThree_mod_{zero,one,two}_*` |
| Sec. 5, Def. 5.1 & Ex. 5.2 (L890–896) | Corona product and $H \circ K_1$ | `SimpleGraph.corona`, `SimpleGraph.coronaK1`, `Papers.arxiv_2212_01017.inDominationClass_pathGraph_coronaK1` |
| Sec. 5, Lem. 5.3 (L904–906) | Half-order tree characterization | `SimpleGraph.IsTree.dominationNumber_eq_half_iff` |
| Sec. 5, Thm. 5.4 (L908–942) | Even $n \ge 2$ half-order minimizer $P_{n/2} \circ K_1$ | `Papers.arxiv_2212_01017.isDominationSpectralMinimizer_iff_iso_pathGraph_coronaK1` |
| Sec. 5, Conj. 5.5 (L945–947) | Odd $n \ge 3$ half-order conjecture ($n = 3, 5$ true; $n = 7$ false) | `Papers.arxiv_2212_01017.ConjectureFiveFive`, `conjectureFiveFive_of_le_five`, `not_conjectureFiveFive` |
