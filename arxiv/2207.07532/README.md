# Local Rainbow Colorings for Various Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the
definitions, preliminary counting lemmas, dense and sparse graph lower bounds, six-edge structural
decomposition, and general polynomial lower bound of Xinbu Cheng and Zixiang Xu, *Local Rainbow
Colorings for Various Graphs* (`arXiv:2207.07532v2`).

## Formalization Notes

All main theorems and propositions of Xinbu Cheng and Zixiang Xu, *Local Rainbow Colorings for
Various Graphs* (`arXiv:2207.07532`, staged source `main.tex`), hold
as stated. Below we record two localized statement/proof-step discrepancies encountered during
formalization, together with machine-checked counterexamples on genuine `TopEdgeLabeling` carriers
satisfying all standing assumptions of the paper and the repaired Lean formulations.

---

### 1. Implicit Relative Growth Bounds on $k$ in Section 2 Counting Lemmas

- **Source location**: `main.tex` (`arXiv:2207.07532`), Section 2, standing assumption on line 219 and Lemmas 2.1–2.4 (,
  , , , lines 221–243).
- **Description**: Line 219 states the standing convention that $n$ is a sufficiently large integer
  and $k \ge 6$ is an integer, without specifying an upper bound on $k$ in terms of $n$. As shown
  by the proof of Lemma 2.1 (line 228,
  $\sum_{i=1}^k \binom{|f_p^{-1}(i)|}{2} \ge k \binom{|S|/k}{2} \ge \frac{n^2}{12 k^3}$) and by
  every downstream application in Sections 3–5 (where pigeonhole immediately selects two distinct
  vertices or edges to build copies of $K_8$, $K_{7,7}$, $S_4$, $S_5$, $I_4$, $I_5$, $I_7$, and
  $C_4$), the counted triples range over distinct pairs (`S.offDiag`, `(Fin n).offDiag`,
  `B.offDiag`, and `E_L.offDiag`). Moreover, in Sections 3–5 the lemmas are invoked with $k = c n^\alpha$
  growing with $n$ rather than fixed. If $k$ is not bounded relative to $n$ (for example, when
  $k = \binom{N}{2} \ge 6$ on the host clique $K_N$, so that an injective edge coloring assigns a
  distinct color to every edge), then zero distinct-pair monochromatic triples exist for arbitrarily
  large $n$, whereas the stated lower bounds $\frac{n^3}{24 k^3}$, $\frac{n^3}{3k}$, and
  $\frac{n^5}{3k}$ are strictly positive.
- **Counterexamples (`Papers/arxiv_2207_07532/Counterexamples.lean`)**:
  - `Papers.arxiv_2207_07532.not_lemma_star_unbounded_k`
  - `Papers.arxiv_2207_07532.not_lemma_matching_unbounded_k`
  - `Papers.arxiv_2207_07532.not_lemma_cliques_unbounded_k`
  - `Papers.arxiv_2207_07532.not_lemma_kst_unbounded_k`
- **Amended statements (`Papers/arxiv_2207_07532/Preliminaries.lean`)**:
  - `Papers.arxiv_2207_07532.lemma_star` (adding `2 * k ^ 2 ≤ n`, with `3 ≤ k` relaxing `6 ≤ k`, and recording
    `(S.card : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1` used on line 317)
  - `Papers.arxiv_2207_07532.lemma_matching` (adding `3 * k ≤ n`, with `1 ≤ k` relaxing `6 ≤ k`)
  - `Papers.arxiv_2207_07532.lemma_cliques` (adding `3 * k ≤ n`, with `1 ≤ k` relaxing `6 ≤ k`)
  - `Papers.arxiv_2207_07532.lemma_kst` (adding `2 * k ≤ n ^ 2` and `2 ≤ n`, with `1 ≤ k` relaxing `6 ≤ k`)

  Every invocation of Lemmas 2.1–2.4 in Sections 3–5 lies strictly inside these parameter regimes,
  so all downstream theorems are unaffected.

---

### 2. Typographical Cross-Coloring Index Swap in Remark 4.1

- **Source location**: `main.tex` (`arXiv:2207.07532`), Section
  4.2.1, Remark 4.1 (, line 328).
- **Description**: Applying the pigeonhole principle on a matching $M$ in $P$ to the $k^2$-coloring
  $e \mapsto (f_s(e), f_{s'}(e))$ produces two distinct edges $e_1, e_2 \in M$ receiving the same
  pair of colors, i.e. $f_s(e_1) = f_s(e_2)$ and $f_{s'}(e_1) = f_{s'}(e_2)$ (which ensures neither
  $s$ nor $s'$ induces a rainbow copy of $P_2 \sqcup K_2 \sqcup K_2$). Line 328 instead prints the
  transposed cross-coloring equalities $f_s(e_1) = f_{s'}(e_1)$ and $f_s(e_2) = f_{s'}(e_2)$, which
  need not hold for any edge (for instance when $f_s$ and $f_{s'}$ take disjoint color values).
- **Counterexample (`Papers/arxiv_2207_07532/Counterexamples.lean`)**:
  - `Papers.arxiv_2207_07532.not_remark_p2k2k2_cross_color_eq` (constructing arbitrarily large $n$ and
    $k = \frac{1}{10} n^{1/3} \ge 6$ satisfying all hypotheses at the start of Remark 4.1 while
    `f s e ≠ f s' e` for every edge `e` of $K_n$).
- **Repaired proof and statement (`Papers/arxiv_2207_07532/PathsAndStars.lean`,
  `Papers/arxiv_2207_07532/SixEdges.lean`)**:
  - `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two` and
    `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_top_fin_two`,
    establishing the claimed lower bound $C(n, P_2 \sqcup K_2 \sqcup K_2) = \Omega(n^{1/3})$ via
    $f_s(e_1) = f_s(e_2)$ and $f_{s'}(e_1) = f_{s'}(e_2)$.

## Source & Attribution

- **Title**: Local Rainbow Colorings for Various Graphs
- **Authors**: Xinbu Cheng and Zixiang Xu
- **Copyright**: Copyright © 2022–2024 Xinbu Cheng and Zixiang Xu (retained under the source
  license)
- **Source**: [https://arxiv.org/abs/2207.07532](https://arxiv.org/abs/2207.07532)
  (`arXiv:2207.07532`, staged e-print `main.tex`; published in *The
  Electronic Journal of Combinatorics*, 2024-06-28,
  [https://doi.org/10.37236/11911](https://doi.org/10.37236/11911))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties or conditions of any kind, per Section 5 of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2207_07532.lean` and
  `Papers/arxiv_2207_07532/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint by translating its mathematical
  definitions, statements, and proofs into Lean 4 over `Mathlib`. No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Mathematical Scope

Given a simple graph $H$, Alon and Ben-Eliezer's local rainbow number $C(n, H)$ is the least number
of colors $k$ for which there exists a family $\{f_v : E(K_n) \to [k]\}_{v \in V(K_n)}$ of $n$ edge
colorings of $K_n$ such that every copy $T$ of $H$ in $K_n$ is rainbow under $f_u$ for at least one
vertex $u \in V(T)$. Asymptotic lower bounds $C(n, H) = \Omega(n^\alpha)$ are formalized via
`Asymptotics.IsBigO` as `(fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop] (fun n : ℕ ↦ (Papers.arxiv_2207_07532.localRainbowNumber n H : ℝ))`
on canonical `Mathlib` simple graphs (`SimpleGraph`, `SimpleGraph.TopEdgeLabeling`,
`SimpleGraph.Copy`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`,
`SimpleGraph.completeBipartiteGraph`, `⊤`, `⊥`, and disjoint sums `⊕g`).

All theorems, propositions, lemmas, and remarks proved in `arXiv:2207.07532` are formalized under standard
Lean axioms only (no external axioms or unproven hypotheses). Section 1's introductory
survey Theorem 1.3, which lists background results from Alon and Ben-Eliezer
(2011) for context and is not used in any proof in the paper, is not formalized separately (note
that items 4–7 of Theorem 1.3 are strictly superseded by Theorems 1.6–1.9 proved here).

## Section-to-Module Mapping

| Paper Section | Module | Contents |
|:--- |:--- |:--- |
| Abstract, Section 1 (defs), Section 2 (monotonicity) | `Papers/arxiv_2207_07532/Defs.lean` | `matchingGraph` ($I_t$), `IsLocalRainbowColoring`, `HasLocalRainbowColoring`, `localRainbowNumber` ($C(n, H)$), subgraph/host monotonicity, asymptotic bridges, $C(n, K_2) = 1$, $C(3, P_2) = 2$ |
| Section 2 | `Papers/arxiv_2207_07532/Preliminaries.lean` | Pigeonhole, bipartite averaging, Cauchy–Schwarz / power-mean tuple bounds, popular-color-class intersection, general copy reduction `HasLocalRainbowColoring.of_copy`, and Lemmas 2.1–2.4 (`lemma_star`, `lemma_matching`, `lemma_cliques`, `lemma_kst`) |
| Section 1 (Theorems 1.4–1.5), Section 3 | `Papers/arxiv_2207_07532/Dense.lean` | $\Omega(n^{2/3})$ lower bounds for $K_r$ ($r \ge 8$), $K_{s, t}$ ($t \ge s \ge 7$), and $P_3 \sqcup K_{5, 5} \sqcup \overline{K_h}$ (Remarks 3.1–3.2) |
| Section 1 (Theorems 1.6.1–2, 1.7), Sections 4.1–4.2 | `Papers/arxiv_2207_07532/PathsAndStars.lean` | $C(n, P_4) = \Omega(n^{1/5})$, $C(n, S_4) = \Omega(n^{1/3})$, Remarks 4.1–4.2 ($P_2 \sqcup K_2 \sqcup K_2$, $P_2 \sqcup P_2$, isolated-vertex extensions), $C(n, P_t) = \Omega(n^{1/3})$ ($t \ge 5$), $C(n, S_t) = \Omega(n^{1/2})$ ($t \ge 5$, Remark 4.3) |
| Section 1 (Theorems 1.6.3, 1.8), Sections 4.3–4.4 | `Papers/arxiv_2207_07532/Matchings.lean` | $C(n, I_4) = \Omega(n^{1/5})$, $C(n, I_t) = \Omega(n^{1/3})$ ($t \in \{5, 6\}$, Remark 4.4), $C(n, I_t) = \Omega(n^{1/2})$ ($t \ge 7$, Remark 4.5), $P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2$, $C(n, P_t) = \Omega(n^{1/2})$ ($t \ge 8$, Remark 4.6) |
| Section 5 (, Lemma 5.1) | `Papers/arxiv_2207_07532/SixEdgesStructural.lean` | Six-edge unavoidable-subgraph family $\mathcal{H}_6$ (`exists_copy_family_six_edges`, `exists_copy_family_six_edges_of_ncard`) and isolated-vertex spanning extensions |
| Section 1 (Theorem 1.9), Section 5 (, Prop. 5.2) | `Papers/arxiv_2207_07532/SixEdges.lean` | $C(n, C_4) = \Omega(n^{1/3})$, polynomial lower bound $C(n, H) = \Omega(n^b)$ ($b > 0$) for every finite graph $H$ with at least $6$ edges, and $C_6$ benchmark |
| Statement-discrepancy witnesses | `Papers/arxiv_2207_07532/Counterexamples.lean` | Machine-checked counterexamples accompanying `## Formalization Notes` (`not_lemma_star_unbounded_k`, `not_lemma_matching_unbounded_k`, `not_lemma_cliques_unbounded_k`, `not_lemma_kst_unbounded_k`, `not_remark_p2k2k2_cross_color_eq`) |

## Main Theorem Traceability

| Paper Result (`main.tex`) | Lean Declaration | Module |
|:--- |:--- |:--- |
| Theorem 1.4 & Remark 3.1 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_top` | `Dense.lean` |
| Theorem 1.5 ($K_{s, t}$, $t \ge s \ge 7$) & Remark 3.2 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_completeBipartiteGraph` | `Dense.lean` |
| Remark 3.2 ($P_3 \sqcup K_{5, 5} \sqcup \overline{K_h}$) | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_four_sum_completeBipartiteGraph_five` | `Dense.lean` |
| Theorem 1.6, item 1 ($P_4$) | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_five` | `PathsAndStars.lean` |
| Theorem 1.6, item 2 ($P_5, P_6, P_7$) | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_of_five_le` | `PathsAndStars.lean` |
| Theorem 1.6, item 3 ($P_t$, $t \ge 8$) | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph` | `Matchings.lean` |
| Theorem 1.7, item 1 ($S_4$) | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_starGraph_four` | `PathsAndStars.lean` |
| Theorem 1.7, item 2 ($S_t$, $t \ge 5$) & Remark 4.3 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_starGraph` | `PathsAndStars.lean` |
| Theorem 1.8, item 1 ($I_4$) | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_four` | `Matchings.lean` |
| Theorem 1.8, item 2 ($I_5, I_6$) & Remark 4.4 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_of_mem_five_six` | `Matchings.lean` |
| Theorem 1.8, item 3 ($I_t$, $t \ge 7$) & Remark 4.5 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph` | `Matchings.lean` |
| Theorem 1.9 | `Papers.arxiv_2207_07532.exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_card_edgeFinset`, `Papers.arxiv_2207_07532.exists_pos_isBigO_rpow_localRainbowNumber_of_six_le_ncard_edgeSet` | `SixEdges.lean` |
| Lemma 2.1 | `Papers.arxiv_2207_07532.lemma_star` | `Preliminaries.lean` |
| Lemma 2.2 | `Papers.arxiv_2207_07532.lemma_matching` | `Preliminaries.lean` |
| Lemma 2.3 | `Papers.arxiv_2207_07532.lemma_cliques` | `Preliminaries.lean` |
| Lemma 2.4 | `Papers.arxiv_2207_07532.lemma_kst` | `Preliminaries.lean` |
| Remark 4.1 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two`, `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_top_fin_two` | `PathsAndStars.lean`, `SixEdges.lean` |
| Remark 4.2 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self`, `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two_sum_bot`, `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self_sum_bot` | `PathsAndStars.lean` |
| Remark 4.6 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree` | `Matchings.lean` |
| Lemma 5.1 | `Papers.arxiv_2207_07532.exists_copy_family_six_edges`, `Papers.arxiv_2207_07532.exists_copy_family_six_edges_of_ncard` | `SixEdgesStructural.lean` |
| Proposition 5.2 | `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_cycleGraph_four` | `SixEdges.lean` |
