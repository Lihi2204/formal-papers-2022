# Mixed Integer Linear Optimization Formulations for Learning Optimal Binary Classification Trees (`arXiv:2206.04857v2`)

## Source & Attribution

- **Title**: *Mixed integer linear optimization formulations for learning optimal binary classification trees*
- **Author(s)**: Brandon Alston, Hamidreza Validi, Illya V. Hicks
- **Copyright**: Copyright © 2022 Brandon Alston, Hamidreza Validi, Illya V. Hicks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04857 (`arXiv:2206.04857v2`); arXiv cs.LG, math.CO (2022; revised 2023-07-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, MILO formulations, implied-constraint
remarks, polyhedral strength comparison, correctness theorems, and total-unimodularity /
polytope-integrality properties of Alston, Validi, and Hicks (`arXiv:2206.04857v2`,
`main.tex`, Sections 3–5, Section 7 integrality remark, and
Appendix A) in Lean 4 inside `namespace Papers.arxiv_2206_04857`.

**Refuted claims notice:** Three compiled claims in `arXiv:2206.04857v2` — **Lemma 2
(, `main.tex:599-601`)**, **Theorem 1 (,
`main.tex:536-542`)**, and the **Section 5 total-unimodularity claim for $\mathrm{BASE+q}$
(, `main.tex:634-729`)** — are mathematically false under the paper's standing
hypotheses. Rather than weakening statements or adding conditional wrappers, this formalization
proves all sound compiled definitions, remarks, lemmas, and theorems (`Remark 1`–`Remark 4`,
`Lemma 1` / `\ref{cut2lemma}`, `Lemma 3` / `\ref{mcf2lemma}`, `Lemma 4` / `\ref{mcf1lemma}`,
`Theorem 2` / `\ref{flowcorrect}`, `Theorem 3` / `\ref{cutcorrect}`), establishes the corrected
polyhedral strength hierarchy (`Papers.arxiv_2206_04857.strengththeorem_corrected`), proves that
the $\mathrm{BASE}$ constraint matrix is totally unimodular (and equitably column-bicolorable via
`Matrix.HasEquitableColBicoloringOn`) and that the $\mathscr{P}_{\mathrm{BASE}}$ and
$\mathscr{P}_{\mathrm{BASE+q}}$ LP relaxation polytopes are integral
(`Papers.arxiv_2206_04857.baseMatrix_isTotallyUnimodular`,
`Papers.arxiv_2206_04857.baseMatrix_hasEquitableColBicoloringOn`,
`Papers.arxiv_2206_04857.basePolytopeVec_eq_convexHull_binary`,
`Papers.arxiv_2206_04857.basePolytopeVec_integerHull_eq`,
`Papers.arxiv_2206_04857.baseQPolytopeVec_extremePoints_isBinary`,
`Papers.arxiv_2206_04857.baseQPolytopeVec_eq_convexHull_binary`,
`Papers.arxiv_2206_04857.baseQPolytopeVec_integerHull_eq`), and provides formal disproofs of all
three false compiled claims under standard Lean axioms (see `## Refuted Key Results` and
`## Formalization Notes`).

Section 6 and the remaining Discussion/Conclusion paragraphs (`main.tex:730-1080`) report empirical
Gurobi and branch-and-bound computational benchmarks, Pareto frontier plots
(`pareto_frontiers.png`), optimality-gap plots (`time_v_gap.png`), and fractional-cut heuristics,
and contain no additional mathematical theorems beyond the $\mathrm{BASE+q}$ integrality remark at
`main.tex:1045`.

## Refuted Key Results

All disproofs below are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with standing hypotheses retained in full. Joint non-vacuity of the standing
hypotheses is certified by `Papers.arxiv_2206_04857.standingHypotheses_nonempty` (`h = 2`,
`Fin 2` datapoints/features/classes, simultaneous binary feasibility in all five MILO
formulations) and `Papers.arxiv_2206_04857.oneHotCounterexample_standingHypotheses_nonempty`
(`h = 1`, `Fin 3` datapoints, one-hot encoded `Fin 3 × Bool` features from `Fin 3` original
features, surjective `Fin 2` class labels, nontrivial binary branching at root `1` on feature
`(2, true)` in $\mathscr{P}_{\mathrm{BASE+q}}$). See `## Formalization Notes` below for full
mathematical analysis.

- Lemma 2 (, `main.tex:599-601`, proof `main.tex:1140-1183`, `arXiv:2206.04857v2`) — refuted by `Papers.arxiv_2206_04857.cut1lemma_disproof` (for every $h \ge 2$ and every nonempty $(I, F)$) and `Papers.arxiv_2206_04857.cut1lemma_literal_disproof` (negation of the universally quantified claim under all standing hypotheses). The compiled lemma claims $\mathscr{P}_{\mathrm{CUT1}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}}$; we also prove the valid $\supseteq$ direction `Papers.arxiv_2206_04857.projCut_mcfTwo_subset_cutOne`, the sharp equality `Papers.arxiv_2206_04857.cutTwo_eq_projCut_mcfTwo` ($\mathscr{P}_{\mathrm{CUT2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}}$), and the $h \le 1$ boundary equality `Papers.arxiv_2206_04857.cutOnePolytope_eq_cutTwoPolytope_of_le_one`.
- Theorem 1 (, `main.tex:536-542`, `arXiv:2206.04857v2`) — refuted by `Papers.arxiv_2206_04857.strengththeorem_disproof` (literal negation under all standing hypotheses) and `Papers.arxiv_2206_04857.cutOne_projBase_not_subset_flowOCT` (concrete $h = 2$ counterexample showing $\mathrm{proj}_{(p,b,w,s)} \mathscr{P}_{\mathrm{CUT1}} \not\subseteq \mathrm{proj}_{(p,b,w,s)} \mathscr{P}_{\mathrm{FlowOCT}}$). The compiled theorem claims $\mathscr{P}_{\mathrm{CUT2}} \subseteq \mathscr{P}_{\mathrm{CUT1}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF1}} \subseteq \mathrm{proj}_X \mathscr{P}_{\mathrm{FlowOCT}}$; the true hierarchy is proved in `Papers.arxiv_2206_04857.strengththeorem_corrected`.
- Section 5 (, `main.tex:634-729`, `arXiv:2206.04857v2`) — the claim that the standard-form constraint matrix of $\mathrm{BASE+q}$ is totally unimodular (equivalently, admits `Matrix.HasEquitableColBicoloringOn` for every column subset) is refuted by `Papers.arxiv_2206_04857.baseQMatrix_not_isTotallyUnimodular_of_cyclic` (for every $h \ge 1$ and every dataset realizing the $3 \times 3$ cyclic-ones pattern), `Papers.arxiv_2206_04857.oneHotCounterexample_not_tu` (concrete `Fin 2`-labeled counterexample for every $h \ge 1$ satisfying the paper's one-hot encoding assumption `IsOneHotEncoded`), and `Papers.arxiv_2206_04857.baseQ_tu_literal_disproof` (literal negation under all standing hypotheses including one-hot encoding and `[Nontrivial K]`). Downstream results not formalized (depend on refuted TU claim): the equitable column-submatrix bicoloring rules of Section 5.1–5.2 (`Table~\ref{tab:bicoloring}`, `main.tex:676-729`) cannot hold universally. However, $\bar{P}$ and the $\mathrm{BASE}$ constraint matrix are proved totally unimodular and equitably column-bicolorable (`Papers.arxiv_2206_04857.pathMatrix_hasEquitableColBicoloringOn`, `Papers.arxiv_2206_04857.pathMatrix_isTotallyUnimodular`, `Papers.arxiv_2206_04857.baseMatrix_isTotallyUnimodular`, `Papers.arxiv_2206_04857.baseMatrix_hasEquitableColBicoloringOn`), and both $\mathscr{P}_{\mathrm{BASE}}$ and $\mathscr{P}_{\mathrm{BASE+q}}$ are proved integral (`Papers.arxiv_2206_04857.basePolytopeVec_extremePoints_isBinary`, `Papers.arxiv_2206_04857.basePolytopeVec_eq_convexHull_binary`, `Papers.arxiv_2206_04857.basePolytopeVec_integerHull_eq`, `Papers.arxiv_2206_04857.baseQPolytopeVec_extremePoints_isBinary`, `Papers.arxiv_2206_04857.baseQPolytopeVec_eq_convexHull_binary`, `Papers.arxiv_2206_04857.baseQPolytopeVec_integerHull_eq`), confirming the Discussion integrality remark (`main.tex:1045`) by a direct non-TU argument.

All remaining compiled results in Sections 3 and 4 (Remarks 1–4, Lemma 1 / `\ref{cut2lemma}`, Lemma 3 / `\ref{mcf2lemma}` proved directly via $\mathscr{P}_{\mathrm{CUT2}}$ in `Papers.arxiv_2206_04857.mcfTwo_eq_mcfOne_projCut` without invoking Lemma 2, Lemma 4 / `\ref{mcf1lemma}`, Theorem 2 / `\ref{flowcorrect}`, and Theorem 3 / `\ref{cutcorrect}`) are proved in full under standard Lean axioms with zero conditional wrappers and zero omitted independent claims.

## Formalization Notes

Joint non-vacuity of the standing hypotheses is certified under standard Lean axioms by
`Papers.arxiv_2206_04857.standingHypotheses_nonempty` (Sections 3–4) and
`Papers.arxiv_2206_04857.oneHotCounterexample_standingHypotheses_nonempty` (Section 5 with
one-hot encoding and `Fin 2` labels).

1. **Lemma 2 (, `main.tex:599-601`, proof `main.tex:1140-1183`):**
   - **Compiled statement (`arXiv:2206.04857v2`):** For $X = (p, b, w, s, q)$, $\mathscr{P}_{\mathrm{CUT1}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}}$.
   - **Mathematical status:** False for every tree height $h \ge 2$ and every nonempty training dataset $(I, F, K, x, y)$, formally refuted by `Papers.arxiv_2206_04857.cut1lemma_disproof` and `Papers.arxiv_2206_04857.cut1lemma_literal_disproof`. The valid $(\supseteq)$ direction $\mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} \subseteq \mathscr{P}_{\mathrm{CUT1}}$ holds via `Papers.arxiv_2206_04857.projCut_mcfTwo_subset_cutOne`, the exact projection of $\mathscr{P}_{\mathrm{MCF2}}$ onto $X$ is $\mathscr{P}_{\mathrm{CUT2}}$ (`Papers.arxiv_2206_04857.cutTwo_eq_projCut_mcfTwo`), and by Lemma 1 (`\ref{cut2lemma}`, `main.tex:550-597`) the inclusion $\mathscr{P}_{\mathrm{CUT2}} \subsetneq \mathscr{P}_{\mathrm{CUT1}}$ is strict for all $h \ge 2$ (including Figure `\ref{fig:badPointOne}`, `main.tex:569-597`), while `Papers.arxiv_2206_04857.cutOnePolytope_eq_cutTwoPolytope_of_le_one` confirms equality at $h \le 1$.
   - **Source of the discrepancy (`main.tex:1154-1183`):** In the $(\subseteq)$ direction, the auxiliary max-flow problem `\eqref{maxflow2}` (`main.tex:1156-1165`) sets intermediate-vertex capacities to $z^{iv}(\delta^-(u)) \le \hat{q}^i_v / (n - 2)$ (`\eqref{maxFlow23}`, `main.tex:1162`), referencing the destination's $\hat{q}^i_v$ rather than $\hat{q}^i_u$. Summing over $u \in V \setminus \{1, v\}$ (`main.tex:1168`) bounds $\sum_{u \in V \setminus \{1, v\}} \bar{z}^{iv}(\delta^-(u))$ (varying $u$ for fixed $v$), whereas `\eqref{mcf23}` (`main.tex:430`) bounds $\sum_{u \in V \setminus \{1\}} \bar{z}^{iu}(\delta^-(v))$ (varying destination $u$ for fixed traversed vertex $v$). Furthermore, the claimed max-flow/min-cut equality $\hat{q}^i_c = \bar{z}^{iv}(\delta^+(1)) - \bar{z}^{iv}(\delta^-(1))$ (`main.tex:1173`) fails when $h \ge 2$ ($n \ge 7$), as capacity constraints across all commodities entering $c$ force the stronger $\mathrm{CUT2}$ inequality $s^i_v + \sum_{u \in \mathrm{CHILD}(v)} s^i_u \le q^i_c$.

2. **Theorem 1 (, `main.tex:536-542`, proof `main.tex:544-546`):**
   - **Compiled statement (`arXiv:2206.04857v2`):** For $X = (p, b, w, s, q)$, $\mathscr{P}_{\mathrm{CUT2}} \subseteq \mathscr{P}_{\mathrm{CUT1}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF1}} \subseteq \mathrm{proj}_X \mathscr{P}_{\mathrm{FlowOCT}}$.
   - **Mathematical status:** Formally refuted under all standing hypotheses by `Papers.arxiv_2206_04857.strengththeorem_disproof` for two distinct reasons when $h \ge 2$:
     1. As shown for Lemma 2 (`Papers.arxiv_2206_04857.cut1lemma_disproof`), $\mathscr{P}_{\mathrm{CUT1}} \neq \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}}$ for all $h \ge 2$ and nonempty $(I, F)$; in fact $\mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF1}} = \mathscr{P}_{\mathrm{CUT2}} \subsetneq \mathscr{P}_{\mathrm{CUT1}}$.
     2. Even after projecting out $q$ onto the shared base space $(p, b, w, s)$, $\mathrm{proj}_{(p,b,w,s)} \mathscr{P}_{\mathrm{CUT1}} \not\subseteq \mathrm{proj}_{(p,b,w,s)} \mathscr{P}_{\mathrm{FlowOCT}}$. At $h = 2$ with one datapoint $x^0 = (0, 1)$, $y^0 = 0$, the fractional point `Papers.arxiv_2206_04857.badFlowPoint` belongs to $\mathscr{P}_{\mathrm{CUT1}}$ with $s^0_2 = s^0_4 = 0.5$ and $b_{1,0} = 0.5$, whereas any feasible $\mathrm{FlowOCT}$ flow must satisfy $z^0_{1,2} = s^0_2 + s^0_4 + s^0_5 = 1 \le b_{1,0} = 0.5$, a contradiction (`Papers.arxiv_2206_04857.cutOne_projBase_not_subset_flowOCT`).
   - **Corrected hierarchy (`Papers.arxiv_2206_04857.strengththeorem_corrected`):**
     $$\mathscr{P}_{\mathrm{CUT2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF1}} \subseteq \mathscr{P}_{\mathrm{CUT1}}, \qquad \mathrm{proj}_{(p,b,w,s)} \mathscr{P}_{\mathrm{MCF1}} \subseteq \mathrm{proj}_{(p,b,w,s)} \mathscr{P}_{\mathrm{FlowOCT}}$$
     (with strict inclusion $\mathscr{P}_{\mathrm{CUT2}} \subsetneq \mathscr{P}_{\mathrm{CUT1}}$ for all $h \ge 2$).

3. **Section 5 (, `main.tex:634-729`, and Discussion `main.tex:1045`):**
   - **Compiled claim (`arXiv:2206.04857v2`):** The standard-form constraint matrix of $\mathrm{BASE+q}$ (`main.tex:637-675`) is totally unimodular (proved via equitable column-submatrix bicoloring rules in Sections 5.1–5.2 and `Table~\ref{tab:bicoloring}`, citing Ghouila-Houri 1962).
   - **Mathematical status:** False for every tree height $h \ge 1$ as soon as the training dataset has at least 3 datapoints and 3 features realizing the $3 \times 3$ cyclic-ones pattern $\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}$ — including datasets produced by the paper's one-hot encoding assumption (`main.tex:689`) from 3 binary original features ($|H| = 3$, $|F| = 6$, $|I| = 3$, $|K| = 2$, surjective labels `Fin 3 → Fin 2`). The lower-right feature-branching block $D = \begin{bmatrix} \hat{\mathcal{T}} - J \\ -\hat{\mathcal{T}} \end{bmatrix}$ (`main.tex:639-643`) embeds $-\hat{\mathcal{T}}$ at root vertex $v = 1$, producing a $3 \times 3$ submatrix $-\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}$ of determinant $+2 \notin \{-1, 0, 1\}$, so the corresponding 3-column submatrix admits no equitable bicoloring (`Papers.arxiv_2206_04857.baseQMatrix_not_isTotallyUnimodular_of_cyclic`, `Papers.arxiv_2206_04857.oneHotCounterexample_not_tu`, `Papers.arxiv_2206_04857.baseQ_tu_literal_disproof`).
   - **Positive counterparts proved in `TotalUnimodularity.lean`:**
     1. The root-to-vertex path matrix $\bar{P}$ and the full $\mathrm{BASE}$ constraint matrix (blocks 1–4 without `mcf14`) **are** totally unimodular and admit equitable column bicolorings (`Matrix.HasEquitableColBicoloringOn`) on every column subset for every $h$ and every dataset (`Papers.arxiv_2206_04857.pathMatrix_hasEquitableColBicoloringOn`, `Papers.arxiv_2206_04857.pathMatrix_isTotallyUnimodular`, `Papers.arxiv_2206_04857.baseMatrix_isTotallyUnimodular`, `Papers.arxiv_2206_04857.baseMatrix_hasEquitableColBicoloringOn`).
     2. Even though the $\mathrm{BASE+q}$ constraint matrix is not totally unimodular, the LP relaxation polytopes $\mathscr{P}_{\mathrm{BASE}}$ and $\mathscr{P}_{\mathrm{BASE+q}}$ **are still integral** (every extreme point is binary in $\{0, 1\}$, and each polytope equals the convex hull of its binary points and its `integerHull`) for every $h$ and every dataset (`Papers.arxiv_2206_04857.basePolytopeVec_extremePoints_isBinary`, `Papers.arxiv_2206_04857.basePolytopeVec_eq_convexHull_binary`, `Papers.arxiv_2206_04857.basePolytopeVec_integerHull_eq`, `Papers.arxiv_2206_04857.baseQPolytopeVec_extremePoints_isBinary`, `Papers.arxiv_2206_04857.baseQPolytopeVec_eq_convexHull_binary`, `Papers.arxiv_2206_04857.baseQPolytopeVec_integerHull_eq`). This validates the integrality consequence noted in the Discussion (`main.tex:1045`) via a direct extreme-point projection argument rather than total unimodularity of $\mathrm{BASE+q}$.

4. **Proof note on Lemma 3 (, `main.tex:1223-1234`):**
   - In `arXiv:2206.04857v2`, the $(\supseteq)$ proof of Lemma 3 still invokes the refuted Lemma 2 (`\ref{cut1lemma}`, `main.tex:1223`) and cites `Remark~\ref{mcf2remark}` instead of `Remark~\ref{mcf1remark}` (`main.tex:1233`). The statement of Lemma 3 ($\mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} = \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF1}}$) is valid and is proved directly in `Papers.arxiv_2206_04857.mcfTwo_eq_mcfOne_projCut` via the three-step cycle $\mathscr{P}_{\mathrm{CUT2}} \subseteq \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF2}} \subseteq \mathrm{proj}_X \mathscr{P}_{\mathrm{MCF1}} \subseteq \mathscr{P}_{\mathrm{CUT2}}$.

## Module Structure

| Module | Summary |
| --- | --- |
| `Papers/arxiv_2206_04857.lean` | Umbrella re-exporting all six modules |
| `Papers/arxiv_2206_04857/Tree.lean` | $1$-indexed tree $G_h$, paths $V(P_{1,v}), P_v$, descendants $\mathrm{CHILD}(v)$, subtrees, `BinaryDecisionTree` bridge, and net-flow telescoping |
| `Papers/arxiv_2206_04857/ClassificationTree.lean` | Inductive `BinaryClassificationTree F K`, evaluation/routing, $1$-indexed `subtreeAt?`, and embedding into `BinaryDecisionTree.QueryDecisionTree` |
| `Papers/arxiv_2206_04857/Formulations.lean` | Polytopes $\mathscr{P}_{\mathrm{BASE}}, \mathscr{P}_{\mathrm{BASE+q}}, \mathscr{P}_{\mathrm{FlowOCT}}, \mathscr{P}_{\mathrm{MCF1}}, \mathscr{P}_{\mathrm{MCF2}}, \mathscr{P}_{\mathrm{CUT1}}, \mathscr{P}_{\mathrm{CUT2}}$, binary MILO predicates, all four Section 3 remarks, and `standingHypotheses_nonempty` |
| `Papers/arxiv_2206_04857/StrengthComparison.lean` | Section 4 strength lemmas (`cut2lemma`, `mcf2lemma`, `mcf1lemma`), Figure `\ref{fig:badPointOne}`, refutations of `cut1lemma` and `strengththeorem`, and `strengththeorem_corrected` |
| `Papers/arxiv_2206_04857/Correctness.lean` | Theorems `\ref{flowcorrect}` and `\ref{cutcorrect}`, tree decoding/encoding, and full binary feasibility and bi-objective equivalence across all five MILOs |
| `Papers/arxiv_2206_04857/TotalUnimodularity.lean` | Section 5 constraint matrices of $\mathrm{BASE}$ and $\mathrm{BASE+q}$, faithfulness bridges, refutation of $\mathrm{BASE+q}$ total unimodularity (even under one-hot encoding), proof that $\bar{P}$ and $\mathrm{BASE}$ are TU, and extreme-point integrality / `integerHull` equality for $\mathscr{P}_{\mathrm{BASE}}$ and $\mathscr{P}_{\mathrm{BASE+q}}$ |

## Claim-to-Declaration Map

| Source item (`main.tex`, `arXiv:2206.04857v2`) | Status | Lean declaration(s) in `Papers.arxiv_2206_04857` |
| --- | --- | --- |
| Base model & $\mathscr{P}_{\mathrm{BASE}}$ (`main.tex:264-281`) | Formalized | `IsBasePoint`, `basePolytope`, `IsBaseBinary` |
| Remark 1 (`main.tex:283-285`): $p \in \{0,1\}^n$ | Proved | `base_p_binary_of_w_binary` |
| $\mathrm{FlowOCT}$ & $\mathscr{P}_{\mathrm{FlowOCT}}$ (`main.tex:294-350`) | Formalized | `IsFlowOCT`, `flowOCTPolytope` |
| Remark 2 / `\ref{flowremark}` (`main.tex:351-356, 1086-1104`) | Proved | `flowOCT_sum_s_le_one` |
| $\mathrm{BASE+q}$ & $\mathscr{P}_{\mathrm{BASE+q}}$ (`main.tex:407-410`) | Formalized | `IsBaseQ`, `baseQPolytope`, `projCut_mcfOne_subset_baseQ`, `projCut_mcfTwo_subset_baseQ`, `cutOne_subset_baseQ`, `cutTwo_subset_baseQ` |
| $\mathrm{MCF1}$ & $\mathscr{P}_{\mathrm{MCF1}}$ (`main.tex:358-414`) | Formalized | `IsMCF1`, `mcfOnePolytope` |
| Remark 3 / `\ref{mcf1remark}` (`main.tex:415-420, 1107-1119`) | Proved | `mcfOne_sum_s_eq_qt` |
| $\mathrm{MCF2}$ & $\mathscr{P}_{\mathrm{MCF2}}$ (`main.tex:422-472`) | Formalized | `IsMCF2`, `mcfTwoPolytope` |
| Remark 4 / `\ref{mcf2remark}` (`main.tex:474-480, 1122-1136`) | Proved | `mcfTwo_netFlow_dest_eq_s`, `mcfTwo_outFlow_dest_eq_zero` |
| $\mathrm{CUT1}$ / $\mathrm{CUT2}$ & polytopes (`main.tex:486-531`) | Formalized | `IsCut1`, `cutOnePolytope`, `IsCut2`, `cutTwoPolytope` |
| Theorem 1 / `\ref{strengththeorem}` (`main.tex:536-546`) | **Refuted** (corrected proved) | `strengththeorem_disproof`, `cutOne_projBase_not_subset_flowOCT`, `strengththeorem_corrected` |
| Lemma 1 / `\ref{cut2lemma}` & Figure `\ref{fig:badPointOne}` (`main.tex:550-597`) | Proved | `cutTwo_subset_cutOne`, `badPointOne_mem_cutOne`, `badPointOne_notMem_cutTwo`, `exists_cutOne_not_mem_cutTwo`, `cutOnePolytope_eq_cutTwoPolytope_of_le_one` |
| Lemma 2 / `\ref{cut1lemma}` (`main.tex:599-601, 1140-1183`) | **Refuted** ($\supseteq$ & repair proved) | `cut1lemma_disproof`, `cut1lemma_literal_disproof`, `projCut_mcfTwo_subset_cutOne`, `cutTwo_eq_projCut_mcfTwo` |
| Lemma 3 / `\ref{mcf2lemma}` (`main.tex:602-604, 1186-1234`) | Proved | `mcfTwo_eq_mcfOne_projCut` |
| Lemma 4 / `\ref{mcf1lemma}` (`main.tex:605-625`) | Proved | `mcfOne_projBase_subset_flowOCT`, `mcfOne_projCut_subset_liftCut_flowOCT` |
| Theorem 2 / `\ref{flowcorrect}` (`main.tex:627-629, 1839-1857`) | Proved | `flowOCT_feasible_correct`, `flowOCT_correct_count_le`, `flowOCT_optimal_tree` |
| Theorem 3 / `\ref{cutcorrect}` (`main.tex:630-632, 1860-1882`) | Proved | `cutTwo_of_tree`, `treeToCutPoint_objective`, `treeToCutPoint_mem_all_formulations`, `binary_feasible_base_equiv`, `milo_binary_optima_equiv` |
| Section 5 / `\ref{tu}`: $\mathrm{BASE+q}$ constraint matrix TU claim (`main.tex:634-729`) | **Refuted** ($\mathrm{BASE}$ TU & $\mathscr{P}_{\mathrm{BASE+q}}$ integrality proved) | `baseMatrix`, `baseQMatrix`, `mem_basePolytopeVec_iff`, `mem_baseQPolytopeVec_iff`, `IsOneHotEncoded`, `baseQMatrix_not_isTotallyUnimodular_of_cyclic`, `oneHotCounterexample_not_tu`, `baseQ_tu_literal_disproof`, `oneHotCounterexample_standingHypotheses_nonempty`, `pathMatrix_hasEquitableColBicoloringOn`, `pathMatrix_isTotallyUnimodular`, `baseMatrix_isTotallyUnimodular`, `baseMatrix_hasEquitableColBicoloringOn` |
| Discussion (`main.tex:1045`): LP relaxation integrality of $\mathscr{P}_{\mathrm{BASE+q}}$ | Proved | `basePolytopeVec_extremePoints_isBinary`, `basePolytopeVec_eq_convexHull_binary`, `basePolytopeVec_integerHull_eq`, `baseQPolytopeVec_extremePoints_isBinary`, `baseQPolytopeVec_eq_convexHull_binary`, `baseQPolytopeVec_integerHull_eq` |
