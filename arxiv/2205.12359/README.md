# The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2205.12359v1` (`signless10.tex` and its four compiled figures `X.png`, `ALX.png`, `bnd1.png`, `bnd2.png`), with zero custom axioms or external megatheorems. All sound definitions, observations, displayed equations, theorems, corollaries, and drawn figure witnesses in Sections 1–3 are formalized in full; the final theorem of Section 3 (**Theorem 10**, `signless10.tex:416-426`) does not hold as stated under all standing and local hypotheses and has a counterexample formalized in Lean under standard Lean axioms (see `## Refuted Key Results` and `## Formalization Notes`), alongside sharp repaired Cassels-type bounds.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Omar Alomari, Mohammad Abudayah, and Manal Ghanem, *"The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs"*, `arXiv:2205.12359v1` (`signless10.tex`).

### 1. Section 3, Final Theorem (Theorem 10, `signless10.tex:416-426`)

- **Source location**: `signless10.tex:416-426` (`signless10.tex:418` for the intermediate form, `arXiv:2205.12359v1`), following Equation (46) (`signless10.tex:414`).
- **Source statement**: For a mixed graph $X$ with $n = |V(X)|$, $m = |\vec{E}(X) \cup E(X)|$, and non-singular $\gamma$-signless Laplacian matrix $Q_\gamma$, the displayed inequality states
  $$
  \frac{2m + 2 + \sum_{uv \in \vec{E}(X) \cup E(X)} (\deg(u) + \deg(v))}{(m - 1)^2}
  \le \frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}.
  $$
- **Note**: In lines 412–420, applying Cassels' inequality (Equation (46), `signless10.tex:414`) with $a_i = \lambda_i$, $b_i = 1$, and phase-aligned spectral-projector weights
  $$
  c_i^- = \frac{1 - 2\,\mathrm{Re}\bigl(\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv}\bigr)}{n}
  $$
  across an adjacent pair $u \sim v$ gives $\sum_{i=1}^n c_i^- \lambda_i = \frac{2m - 2}{n}$ in the denominator, whereas $Q_\gamma^2 = \sum_{i=1}^n \lambda_i^2 P_i$ evaluates the numerator $\sum_{i=1}^n c_i^- \lambda_i^2$ to
  $$
  \frac{\mathrm{tr}(Q_\gamma^2) - 2\,\mathrm{Re}\bigl(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv}\bigr)}{n}
  $$
  rather than $\frac{\mathrm{tr}(Q_\gamma^2) + 2}{n}$ (line 418). Because $(Q_\gamma^2)_{uv} = (\deg(u) + \deg(v))(Q_\gamma)_{uv} + \sum_{w \notin \{u,v\}} (Q_\gamma)_{uw}(Q_\gamma)_{wv}$ generally exceeds $(Q_\gamma)_{uv}$ in real correlation, replacing $-2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv})$ by $+2$ makes the stated left-hand side strictly larger than the right-hand side on non-singular mixed graphs.
- **Lean refutations and counterexamples on genuine carriers (`Papers/arxiv_2205_12359/CasselsBound.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2205_12359.not_published_cassels_bound`: universal refutation proving that the displayed inequality fails even under all standing and local hypotheses (`X.underlyingGraph.Connected`, `0 < X.digonCount`, `0 < X.arcCount`, `X.underlyingGraph.edgeFinset.Nonempty`, and `(gammaSignlessLapMatrix X).det ≠ 0`).
  - `Papers.arxiv_2205_12359.not_published_cassels_bound_unrestricted`: universal refutation of the literal unrestricted Theorem 10 statement.
  - On any connected $3$-vertex $\gamma$-monostore triangle ($n = 3$, $m = 3$, $\deg(v) = 2$ for all $v$, $\det Q_\gamma = 4 \ne 0$, sorted $Q_\gamma$-eigenvalues $\lambda_1 = 4$, $\lambda_2 = 1$, $\lambda_3 = 1$), the literal left-hand side equals $\frac{2(3) + 2 + 3(2 + 2)}{(3 - 1)^2} = \frac{20}{4} = 5$, while the right-hand side equals $\frac{(4 + 1)^2}{3 \cdot 4 \cdot 1} = \frac{25}{12}$, giving a counterexample to $5 \le \frac{25}{12}$:
    - `Papers.arxiv_2205_12359.not_published_cassels_bound_monostoreMixedTriangle`: connected genuinely mixed $3$-vertex graph (`digonCount = 1`, `arcCount = 2`, `edgeCount = 3`) with non-singular $Q_\gamma$.
    - `Papers.arxiv_2205_12359.not_published_cassels_bound_ofSimpleGraph_top_fin_three`: unoriented complete graph $K_3$ (`digonCount = 3`, `arcCount = 0`).
    - `Papers.arxiv_2205_12359.not_published_cassels_bound_directedTriangle`: strongly connected directed $3$-cycle $\vec{C}_3$ (`digonCount = 0`, `arcCount = 3`).
  - Joint intended-domain non-vacuity of all standing and mixedness hypotheses is witnessed on $4$-vertex connected graphs with $2$ digons and $2$ arcs in both regimes via `Papers.arxiv_2205_12359.intendedNonSingularMixedFour_nonvacuity` and `Papers.arxiv_2205_12359.intendedSingularMixedFour_nonvacuity`.
- **Sharp amended statements (`Papers/arxiv_2205_12359/CasselsBound.lean`)**:
  - `Papers.arxiv_2205_12359.cassels_signlessLap_bound_of_adj`: for any finite nonempty mixed graph $X$ with $\det Q_\gamma(X) \ne 0$ and any underlying edge or arc $u \sim v$ (note $\det Q_\gamma(X) \ne 0$ on a nonempty vertex set automatically implies $m \ge 3$ via `Papers.arxiv_2205_12359.three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero`),
    $$
    \frac{2m - 2\,\mathrm{Re}\bigl(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv}\bigr) + \sum_{e \in E(\Gamma(X))} (\deg(u_e) + \deg(v_e))}{(m - 1)^2}
    \le \frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n},
    $$
    specializing on digons (`(Q_\gamma)_{uv} = 1`) to `Papers.arxiv_2205_12359.cassels_signlessLap_bound_of_digon`, and yielding the edge-free existential statement `Papers.arxiv_2205_12359.exists_adj_cassels_signlessLap_bound` under $\det Q_\gamma(X) \ne 0$ alone.
  - `Papers.arxiv_2205_12359.cassels_signlessLap_bound_add_of_adj`: the companion $c_i^+$ inequality with $+2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv})$ over $(m + 1)^2$.
  - `Papers.arxiv_2205_12359.cassels_signlessLap_bound_uniform`: the edge-independent uniform-weight ($c_i = 1 / n$) Cassels bound
    $$
    \frac{2m + \sum_{e \in E(\Gamma(X))} (\deg(u_e) + \deg(v_e))}{m^2}
    \le \frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}.
    $$
- **Dependent downstream results**: None (Theorem 10 is the final result of the paper).

## Source & Attribution

- **Title**: The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs
- **Authors**: Omar Alomari, Mohammad Abudayah, Manal Ghanem
- **Copyright**: Copyright © 2022 Omar Alomari, Mohammad Abudayah, Manal Ghanem (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2205.12359](https://arxiv.org/abs/2205.12359) (`arXiv:2205.12359v1`, May 24, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2205_12359/`, the umbrella file `Papers/arxiv_2205_12359.lean`, and the companion documentation files `README.md` constitute an AI-generated formalization adapted from `arXiv:2205.12359v1`, translating and formalizing its mathematical definitions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 10 (`signless10.tex:416-426`, `arXiv:2205.12359v1`)** — disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by `Papers.arxiv_2205_12359.not_published_cassels_bound` and `Papers.arxiv_2205_12359.not_published_cassels_bound_unrestricted` (see `## Formalization Notes`): the literal displayed inequality
  $$
  \frac{2m + 2 + \sum_{uv \in \vec{E}(X) \cup E(X)} (\deg(u) + \deg(v))}{(m - 1)^2}
  \le \frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}
  $$
  (along with its intermediate form $n\frac{\mathrm{tr}(Q_\gamma^2) + 2}{(2m - 2)^2} \le \frac{(\lambda_1 + \lambda_n)^2}{4 \lambda_1 \lambda_n}$ at line 418) fails even under all standing and local paper hypotheses (`X.underlyingGraph.Connected`, `0 < X.digonCount`, `0 < X.arcCount`, `X.underlyingGraph.edgeFinset.Nonempty`, and non-singular $Q_\gamma$). Concrete $3$-vertex counterexamples ($n = m = 3$, $\det Q_\gamma = 4 \ne 0$, $5 > 25 / 12$) are proved in `Papers.arxiv_2205_12359.not_published_cassels_bound_monostoreMixedTriangle` (genuinely mixed triangle with $l = 1$, $k = 2$), `Papers.arxiv_2205_12359.not_published_cassels_bound_ofSimpleGraph_top_fin_three` ($K_3$), and `Papers.arxiv_2205_12359.not_published_cassels_bound_directedTriangle` ($\vec{C}_3$). Joint $4$-vertex standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2205_12359.intendedNonSingularMixedFour_nonvacuity` and `Papers.arxiv_2205_12359.intendedSingularMixedFour_nonvacuity`, and sharp repaired Cassels-type bounds are proved in `Papers.arxiv_2205_12359.cassels_signlessLap_bound_of_adj`, `Papers.arxiv_2205_12359.cassels_signlessLap_bound_of_digon`, `Papers.arxiv_2205_12359.exists_adj_cassels_signlessLap_bound`, `Papers.arxiv_2205_12359.cassels_signlessLap_bound_add_of_adj`, and `Papers.arxiv_2205_12359.cassels_signlessLap_bound_uniform` (`Papers/arxiv_2205_12359/CasselsBound.lean`).

Downstream results not formalized (depend on refuted Theorem 10): none (Theorem 10 is the final result of the paper).

## Mathematical Scope

This formalization proves every sound mathematical definition, observation, displayed equation, theorem, corollary, and drawn figure witness in Sections 1–3 of `arXiv:2205.12359v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems, and provides refutations and amended formulations for Theorem 10:

1. **Mixed graphs and $\alpha$-Hermitian spectra (Section 1)**: mixed graphs $X = (V, E(X), \vec{E}(X))$ as disjoint digon and asymmetric arc relations on an arbitrary vertex type (in canonical bijection with loopless digraphs), underlying simple graph $\Gamma(X)$, Mohar's $\alpha$-Hermitian adjacency matrix $H_\alpha(X)$, walk $\alpha$-weights $h_\alpha(W)$, $\alpha$-monostore mixed graphs, and the Abudayah–Alomari–Sander theorem $\sigma_\alpha(X) = \sigma_\alpha(\Gamma(X))$ (`PaperLib/Combinatorics/MixedGraph/` and `Papers/arxiv_2205_12359/SignlessSpectrum.lean`).
2. **The $\gamma$-incidence matrix, algebraic line mixed graph, and Figure 1 (Section 2)**: the primitive third root of unity $\gamma = e^{2\pi i / 3}$, the $n \times m$ $\gamma$-incidence matrix $B_\gamma(X)$, the algebraic line mixed graph $AL_X$ on $E(\Gamma(X))$, Observation 1 ($B_\gamma(\Gamma(X)) = B(\Gamma(X))$, $B_\gamma B_\gamma^* = D + H_\gamma(X) = Q_\gamma(X)$, $B_\gamma^* B_\gamma = 2I + H_\gamma(AL_X)$), $\Gamma(AL_X) = L_{\Gamma(X)}$ (`Papers/arxiv_2205_12359/AlgebraicLineGraph.lean`, `Papers/arxiv_2205_12359/SignlessSpectrum.lean`), and the exact Figure 1 mixed graphs $X$ (`X.png`) and $AL_X$ (`ALX.png`) with their explicit isomorphism `figure1ALXIso` (`Papers/arxiv_2205_12359/FigureWitnesses.lean`).
3. **Spectral properties, singularity, and degree bounds (Section 3, first half)**: positive semidefiniteness of $Q_\gamma(X)$, the characteristic polynomial relation between $H_\gamma(AL_X)$ and $Q_\gamma(X)$ (in cleared polynomial form for all $n, m$, polynomial form for $m \ge n$, and integer-power evaluation form for $\lambda \ne -2$), $\mathrm{tr}(Q_\gamma) = 2m$, the second-moment identity $\sum_{i=1}^n \lambda_i^2 = 2m + \sum_{uv \in E(\Gamma(X))} (\deg(u) + \deg(v))$ (Theorem 2), the singularity characterization of $Q_\gamma(X)$ via $\gamma$-monostoricity and bipartiteness both on weakly connected mixed graphs and componentwise on arbitrary finite mixed graphs (Theorem 3), and the two-sided degree bounds $\max_u \deg(u) \le \lambda_1(X) \le \max_{uv} (\deg(u) + \deg(v))$ (Theorem 4).
4. **Spectral projectors, extreme eigenvalue bounds, switching, Example 1, and Cassels-type bounds (Section 3, second half)**: rank-one eigenprojector calculus and unit-vector coordinate bounds (Theorem 5 in `Papers/arxiv_2205_12359/SpectralProjectors.lean`), edge-count bounds $\frac{n}{2}\lambda_n + 1 \le m \le \frac{n}{2}\lambda_1 - 1$ (Theorem 6), spread lower bounds $\lambda_1 - \lambda_n \ge \frac{4}{n}$ (Corollary 1) and $\lambda_1 - \lambda_n \ge 2$ (Theorem 7), the digon-arc bound $\lambda_1 \ge \frac{4l + k}{n}$ with equality on regular unoriented graphs (Theorem 8), unitary diagonal $\gamma$-switching cospectrality (`Papers/arxiv_2205_12359/EigenvalueBounds.lean`), the exact $7$-vertex graphs $X$ (`bnd1.png`) and $Y$ (`bnd2.png`) of Example 1 with switching similarity matrix $S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$ and numerical bounds $11/7 > 1.57$ and $29/7 > 4.142$ (`Papers/arxiv_2205_12359/FigureWitnesses.lean`), Cassels' discrete inequality (Theorem 9 in `Papers/arxiv_2205_12359/SpectralProjectors.lean`), and the universal and concrete refutations, $4$-vertex non-vacuity witnesses, and sharp repaired Cassels-type bounds for Theorem 10 (`Papers/arxiv_2205_12359/CasselsBound.lean`; see `## Formalization Notes`).

### Standing Conventions & Figure Provenance

- Routine graph-theoretic domain assumptions used tacitly in the text are made explicit in Lean type signatures: `[Fintype V]` for finite matrices and eigenvalue enumerations, `[Nonempty V]` when indexing extreme eigenvalues $\lambda_1, \lambda_n$ or dividing by $n = |V|$, `X.underlyingGraph.edgeFinset.Nonempty` when taking maxima over edges (Theorem 4) or choosing an edge/arc in the proof (Theorem 6, Corollary 1, Theorem 7), weak connectivity `X.underlyingGraph.Connected` in the single-component form of Theorem 3 (alongside the unrestricted componentwise equivalence), and $\exists i,\, c_i > 0$ in the fractional form of Cassels' inequality (Theorem 9) so that the denominator is strictly positive.
- All four compiled PNG figures in the source archive (`X.png`, `ALX.png`, `bnd1.png`, `bnd2.png`) are formalized verbatim in `Papers/arxiv_2205_12359/FigureWitnesses.lean`:
  - **Figure 1 (`X.png` and `ALX.png`)**: `figure1GraphX` (5 vertices, digon `1--3`, arcs `2→1`, `3→2`, `4→2`, `4→5`, `5→3`) and `figure1GraphALX` (6 vertices `1-2`, `1-3`, `2-3`, `2-4`, `3-5`, `4-5`), together with the canonical edge bijection `figure1EdgeEquiv`, the mixed-graph isomorphism `figure1ALXIso : (algebraicLineGraph figure1GraphX).Iso figure1GraphALX`, and the reindexed Gram identity `figure1_conjTranspose_gammaIncMatrix_mul`.
  - **Example 1 (Figure 2, `bnd1.png` and `bnd2.png`)**: `example1GraphX` (7 vertices, digon `3↔4`, 7 arcs `1→7`, `1→2`, `3→2`, `3→6`, `7→6`, `6→5`, `5→4`), `example1GraphY` (7 vertices, 7 digons `1↔7`, `1↔2`, `2↔3`, `3↔4`, `3↔6`, `5↔6`, `4↔5`, arc `7→6`), their arc-deleted subgraphs `example1GraphXSubArc` and `example1GraphYSubArc`, the diagonal matrix $S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$ (`example1Switch`) satisfying $Q_\gamma(Y') = S Q_\gamma(X') S^*$ and $Q_\gamma(Y) = S Q_\gamma(X) S^*$, equality of spectra (`charpoly_gammaSignlessLapMatrix_example1GraphX_eq`, `signlessLapEigenvalues₀_example1GraphX_eq`), and the bounds $\lambda_1(X) \ge 11/7 > 1.57$ and $\lambda_1(X) = \lambda_1(Y) \ge 29/7 > 4.142$.

## Section-to-Module Mapping

| Paper Section & Items (`arXiv:2205.12359v1`) | Lean Module(s) |
|:--- |:--- |
| Section 1: Mixed graphs, $H_\alpha(X)$, Definition 1 ($\alpha$-spectrum, walk weight, $\alpha$-monostore), Theorem 1 | `PaperLib/Combinatorics/MixedGraph/Basic.lean`, `PaperLib/Combinatorics/MixedGraph/HermitianSpectrum.lean`, `Papers/arxiv_2205_12359/SignlessSpectrum.lean` |
| Section 2: Primitive cube root $\gamma$, $\gamma$-incidence matrix $B_\gamma(X)$, Observation 1, Definition 2 ($AL_X$), Equations (1)–(2), $Q_\gamma(X)$ | `Papers/arxiv_2205_12359/AlgebraicLineGraph.lean`, `Papers/arxiv_2205_12359/SignlessSpectrum.lean` |
| Section 2 (Figure 1, lines 159–176): Exact graphs $X$ (`X.png`) and $AL_X$ (`ALX.png`), isomorphism $AL_X \cong \mathbb{X}$ | `Papers/arxiv_2205_12359/FigureWitnesses.lean` |
| Section 3 (lines 179–235): Equation (3), $\mathrm{tr}(Q_\gamma) = 2m$, Theorem 2, Theorem 3, Equation (11), Theorem 4 | `Papers/arxiv_2205_12359/SignlessSpectrum.lean` |
| Section 3 (lines 237–255, 400–415): Spectral projectors $P_i$, Equations (14)–(16), Theorem 5, Theorem 9 (Cassels' inequality), Equation (46) | `Papers/arxiv_2205_12359/SpectralProjectors.lean` |
| Section 3 (lines 257–398): Theorem 6, Corollary 1, Theorem 7, Theorem 8, regular sharpness remark, general $\gamma$-switching similarity | `Papers/arxiv_2205_12359/EigenvalueBounds.lean` |
| Section 3 (Example 1, Figure 2, lines 366–398): Exact $7$-vertex graphs $X$ (`bnd1.png`) and $Y$ (`bnd2.png`), $X'$, $Y'$, similarity $S$, cospectrality, bounds $11/7 > 1.57$ and $29/7 > 4.142$ | `Papers/arxiv_2205_12359/FigureWitnesses.lean` |
| Section 3 (lines 416–426): Refutations of Theorem 10 (`not_published_cassels_bound`, `not_published_cassels_bound_unrestricted`), $3$-vertex counterexamples, repaired Cassels-type bounds, and $4$-vertex non-vacuity witnesses | `Papers/arxiv_2205_12359/CasselsBound.lean` |
| Paper umbrella re-exporting all modules | `Papers/arxiv_2205_12359.lean` |
