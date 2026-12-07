# The One-Inclusion Graph Algorithm is not Always Optimal (`arXiv:2212.09270v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of Ishaq Aden-Ali, Yeshwanth Cherapanamjeri,
Abhishek Shetty, and Nikita Zhivotovskiy, *"The One-Inclusion Graph Algorithm is not Always
Optimal"* (`arXiv:2212.09270v1`).

## Formalization Notes

The notes below record two minor typographical discrepancies identified during the Lean 4
formalization of Ishaq Aden-Ali, Yeshwanth Cherapanamjeri, Abhishek Shetty, and Nikita
Zhivotovskiy, *"The One-Inclusion Graph Algorithm is not Always Optimal"* (`arXiv:2212.09270v1`).
In both cases, the intended mathematical statement is clear from the paper's own proofs, and both
the literal formulation (with a counterexample on the paper's canonical domain) and the repaired
formulation are formalized in `Papers/arxiv_2212_09270/Construction.lean`.

---

### 1. Extra Factor of $n$ in the Degree Threshold Display for $W_1^k$ (Lemma 4.8)

* **Source location**: `arXiv:2212.09270v1`, Section 4, Lemma 4.8 (`construction.tex:166`).
* **Source statement**: Prior to Lemma 4.8, the set of high-degree left vertices $W_1^k$ is
  written in display form as
  $$W_1^k = \left\{v \in V_1 : |N(v)| \ge \frac{d}{8 \delta n}\right\},$$
  and Lemma 4.8 states that for any training set $S \in W_1^k$ of cardinality $k$,
  $$\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S,\sigma)}) \ge \frac{1}{16} \frac{d}{\delta n}.$$
* **Note**: In Lemma 4.3 (`construction.tex:63-64`), the
  matching bipartite graph $G = (V_1, V_2, E)$ is constructed so that at least $\frac{3}{4} |V_1|$
  left vertices satisfy $|N(v')| \ge \frac{d}{8 \delta}$ (without a factor of $n$ in the
  denominator). Likewise, the final line of the proof of Lemma 4.8 (`construction.tex:179`)
  computes
  $$\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)}) = \frac{|N(S)|}{2n} \ge \frac{1}{16} \frac{d}{\delta n},$$
  which uses $|N(S)| \ge \frac{d}{8 \delta}$. Under the literal threshold
  $|N(v)| \ge \frac{d}{8 \delta n}$, dividing by $2n$ yields only the lower bound
  $\frac{1}{16} \frac{d}{\delta n^2}$, and a left vertex $v' \in V_1$ with $|N(v')| = 1$ (which
  satisfies $1 \ge \frac{d}{8 \delta n}$ whenever $\delta > \frac{2d}{n}$) has prediction error
  $\frac{1}{2n} < \frac{1}{16} \frac{d}{\delta n}$ for $\delta < c_2 = \frac{1}{600}$.
* **Lean formalization**:
  * **Amended definition and theorem**: `Papers.arxiv_2212_09270.badSetFin` and
    `Papers.arxiv_2212_09270.badTrainingSets` define $W_1^k$ using the threshold
    $|N(v')| \ge \frac{d}{8 \delta}$ from Lemma 4.3, and
    `Papers.arxiv_2212_09270.predError_badGlobalOrientationRule_ge` proves
    $$\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S,\sigma)}) \ge \frac{1}{16} \frac{d}{\delta n}$$
    for all $S \in W_1^k$.
  * **Literal definition, sharp bound, and counterexample**:
    `Papers.arxiv_2212_09270.badSetFinLiteral` and
    `Papers.arxiv_2212_09270.badTrainingSetsLiteral` formalize the literal threshold
    $|N(v')| \ge \frac{d}{8 \delta n}$;
    `Papers.arxiv_2212_09270.predError_badGlobalOrientationRule_ge_of_mem_badTrainingSetsLiteral`
    proves the sharp bound $\frac{1}{16} \frac{d}{\delta n^2}$; and
    `Papers.arxiv_2212_09270.exists_counterexample_badTrainingSetsLiteral_lt` exhibits, for any
    $n \ge 1$ and $\delta \in (c_1 / n, c_2)$ (instantiated on `indicatorClassInt`), a matching
    bipartite graph $G$ satisfying all conclusions of Lemma 4.3 together with a training set
    $S \in W_{1,\mathrm{lit}}^1$ whose prediction error is $\frac{1}{2n} < \frac{1}{16} \frac{1}{\delta n}$.

---

### 2. Tail Probability $\delta$ Written as $1 - \delta$ in the Statement of Theorem 1.1

* **Source location**: `arXiv:2212.09270v1`, Section 1, Theorem 1.1 (`intro.tex:60-67`).
* **Source statement**: Theorem 1.1 states that for any $n \ge 1$ and
  $\delta \in (c_1 \frac{d}{n}, c_2)$, there exist a valid one-inclusion graph orientation rule, a
  distribution $P$, and a target concept $f^\star \in \mathcal{F}$ such that *"with probability at
  least $1 - \delta$"* over $S \sim P^n$,
  $$\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)}) \ge c_3 \frac{d}{n \delta}.$$
* **Note**: Theorem 1.1 is an upper-tail lower bound showing that the Markov inequality tail
  bound of Equation (3) (`intro.tex:31-35`)—which guarantees that
  $\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)}) \le \frac{d}{n \delta}$ with probability at least
  $1 - \delta$, i.e., that the error exceeds $\frac{d}{n \delta}$ with probability at most
  $\delta$—cannot be improved for arbitrary valid orientations. In the proof of Theorem 1.1 in
  Section 4 (`construction.tex:185, 189`), the authors explicitly compute that a random sample
  $S \sim P^n$ lands in $\bigcup_{k=1}^n W_1^k$ *"with probability at least $\delta$"* and conclude
  that *"with probability at least $\delta$ over removing a dataset $S \sim P^n$, we have
  $\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)}) \ge \frac{1}{16} \frac{d}{\delta n}$"*. Moreover,
  by Markov's inequality and the leave-one-out expectation bound
  $\mathbb{E}[\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)})] \le \frac{d + 1}{n + 1}$, any valid
  orientation rule satisfies
  $$\mathbb{P}_{S \sim P^n}\left(\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)}) \ge c_3 \frac{d}{n \delta}\right)
    \le \frac{(d + 1) n \delta}{c_3 d (n + 1)} \le \frac{2 \delta}{c_3} = 32 \delta < 1 - \delta$$
  for all $\delta \in (0, c_2)$ with $c_2 = \frac{1}{600}$ and $c_3 = \frac{1}{16}$.
* **Lean formalization**:
  * **Formalized statement**: `Papers.arxiv_2212_09270.exists_valid_oig_high_prob_lower_bound_const`
    and `Papers.arxiv_2212_09270.exists_valid_oig_high_prob_lower_bound` prove the lower bound
    with tail probability at least $\delta$, matching the proof in Section 4.
  * **Counterexample to the literal $1 - \delta$ tail probability**:
    `Papers.arxiv_2212_09270.markov_tail_valid_oig_lt_one_sub_delta` proves that for any
    hypothesis class $\mathcal{F}$ with $d \ge 1$ (such as `indicatorClassInt` with $d = 1$), any
    valid orientation rule $\sigma$, any target concept $f^\star \in \mathcal{F}$, any nonempty
    finite-support uniform distribution $P$, any $n \ge 1$, and any $\delta \in (0, c_2)$, the
    probability that $\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S,\sigma)}) \ge c_3 \frac{d}{n \delta}$
    is strictly less than $1 - \delta$.

## Source & Attribution

- **Title**: *The One-Inclusion Graph Algorithm is not Always Optimal*
- **Author(s)**: Ishaq Aden-Ali, Yeshwanth Cherapanamjeri, Abhishek Shetty, Nikita Zhivotovskiy
- **Copyright**: Copyright © 2022 Ishaq Aden-Ali, Yeshwanth Cherapanamjeri, Abhishek Shetty, Nikita Zhivotovskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09270 (`arXiv:2212.09270v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, algorithms, lemmas, propositions, and theorems of `arXiv:2212.09270v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported external axioms or conditional hypotheses.

The paper resolves Warmuth's conjecture negatively by proving that the one-inclusion graph (OIG)
prediction algorithm of Haussler, Littlestone, and Warmuth (1994), while achieving the optimal
expected risk $O(d / n)$, is not optimal with high probability across all valid orientation rules.
Specifically, for any hypothesis class $\mathcal{F} \subseteq \{0, 1\}^{\mathcal{X}}$ on a
countable domain $\mathcal{X}$ with finite VC dimension $d$ and star sets of arbitrary finite size,
there exist absolute constants $c_1, c_2, c_3 > 0$ (`c₁Const = 2`, `c₂Const = 1 / 600`,
`c₃Const = 1 / 16`) such that for every sample size $n \ge 1$ and confidence parameter
$\delta \in (c_1 d / n, c_2)$, there exist a valid one-inclusion graph orientation rule $\sigma$
(with maximum out-degree at most $d + 1$ on every finite projected graph), a probability
distribution $P$ over $\mathcal{X}$, and a target hypothesis $f^\star \in \mathcal{F}$ under which
$$\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S,\sigma)}) \ge c_3 \frac{d}{n \delta}$$
with probability at least $\delta$ over an i.i.d. sample $\bar{S} \sim P^n$.

## Module Structure

* [`Papers/arxiv_2212_09270.lean`](Papers/arxiv_2212_09270/): Umbrella module re-exporting all
  three paper modules.
* [`Papers/arxiv_2212_09270/Prelims.lean`](Papers/arxiv_2212_09270/Prelims.lean) (Sections 1 and 3):
  * VC dimension (`Shatters`, `HasVCDimLe`, `HasVCDim`, `vcDim`), star sets (`IsStarSet`,
    `StarSetWitness`, `HasArbitraryStarSets`), and the canonical integer singleton-indicator class
    $\mathcal{F}^{\mathrm{ind}}$ (`indicatorClassInt`, `hasVCDim_indicatorClassInt`,
    `isStarSet_indicatorClassInt`, `hasArbitraryStarSets_indicatorClassInt`).
  * Projected hypothesis classes (`proj`), one-inclusion graphs (`oneInclusionGraph`,
    `oneInclusionGraphOfFamily`), graph orientations (`GraphOrientation`, `OIGOrientation`,
    `OrientationRuleOn`, `OrientationRule`), out-degrees (`outDegree`, `maxOutDegree`,
    `IsValidOrientationRule`, `IsStrictValidOrientationRule`), and the
    Haussler–Littlestone–Warmuth orientation existence theorem
    (`exists_oigOrientation_maxOutDegree_le`, `exists_isStrictValidOrientationRule`) proved via
    coordinate-projection density induction and Hall's Marriage Theorem.
  * The OIG prediction rule (`oigPredict`), prediction error (`predError`,
    `predError_uniformOfFinset`), leave-one-out error bound (`card_looErrors_le_outDegree`), and
    the Figure 1 orientations on $\mathcal{F}^{\mathrm{ind}}$ (`closureOrientationInt`,
    `closureOrientationRuleInt`, `oigPredict_closureOrientationRuleInt_zeroHypInt`,
    `badSingleEdgeOrientationInt`, `badSingleEdgeOrientationRuleInt`,
    `oigPredict_badSingleEdgeOrientationRuleInt_eq_true`).
* [`Papers/arxiv_2212_09270/VTCodes.lean`](Papers/arxiv_2212_09270/VTCodes.lean) (Section 4, first half):
  * Varshamov–Tenengolts syndromes (`finsetEquivBoolVec`, `vtWeight`, `vtSyndrome`, `vtCode`,
    `vtCodeVec`), coverage (`Covers`, `covers_iff_exists_unique_diff`), and the unique
    neighborhood lemma (`unique_covers_mem_vtCode`, `card_filter_covers_vtCode_le_one`).
  * Sorted VT syndrome slices (`fixedSizeSubsets`, `vtSlice`, `vtSliceSortPerm`, `sortedVtSlice`),
    their prefix-sum lower bound (`nat_mul_sum_card_sortedVtSlice_ge`,
    `sum_card_sortedVtSlice_ge`), the bipartite vertex sets $V_1$ (`leftVertices`) and $V_2$
    (`rightVertices`) with `card_leftVertices_ge`, and the probabilistic existence theorem for the
    bounded-degree matching bipartite graph (`MatchingBipartiteGraph`,
    `exists_matchingBipartiteGraph`).
* [`Papers/arxiv_2212_09270/Construction.lean`](Papers/arxiv_2212_09270/Construction.lean) (Section 4, second half, and
  Theorem 1.1):
  * Star-set index transport (`preimageStar`, `centerVertex`, `leafVertex`) and Algorithm 2
    (`badOIGOrientation`, `badGlobalOrientationRule`).
  * Out-degree validity of Algorithm 2 (`outDegree_badOIGOrientation_centerVertex_le`,
    `maxOutDegree_badOIGOrientation_le`, `isValidOrientationRule_badGlobalOrientationRule`).
  * Leave-one-out expected risk bound (`expected_predError_oigPredict_uniformOfFinset_le`) and
    Markov tail bound (`markov_tail_predError_oigPredict_uniformOfFinset_le`, Equation (3) and
    Remark 4.7).
  * High-degree training sets and prediction error lower bound (`badSetFin`, `badTrainingSets`,
    `predError_badGlobalOrientationRule_eq`, `predError_badGlobalOrientationRule_ge`).
  * Main high-probability lower bound (`exists_valid_oig_high_prob_lower_bound_const`,
    `exists_valid_oig_high_prob_lower_bound`, Theorem 1.1), formalization notes formalizations
    (`badSetFinLiteral`, `exists_counterexample_badTrainingSetsLiteral_lt`,
    `markov_tail_valid_oig_lt_one_sub_delta`), and concrete joint non-vacuity on
    $\mathcal{F}^{\mathrm{ind}}$ (`indicatorClassInt_joint_nonvacuity`).
* `## Formalization Notes`: Documentation of the two minor formalization notes
  and their formal counterexamples and amended statements.

## Statement Fidelity Table

| Source Item | Module | Lean Declaration | Status | Carrier Fidelity | Hypothesis Fidelity | Conclusion Fidelity |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 1 & Section 3, Prediction error $\mathrm{err}_P(h) = P(h(X) \ne f^\star(X))$ (`intro.tex:4`, `prelims.tex:6`) | `Prelims.lean` | `predError`, `predError_uniformOfFinset` | Proved | Exact (`MeasureTheory.Measure X`, `X → Bool`) | Exact | Exact |
| Section 3, Shattering and VC dimension $d$ (`prelims.tex:16-20`) | `Prelims.lean` | `proj`, `Shatters`, `HasVCDimLe`, `HasVCDim`, `vcDim` | Proved | Exact (`Set (X → Bool)`, `Finset X`) | Exact | Exact |
| Section 3, Definition 3.1: Star sets & arbitrary star sets (`prelims.tex:27-33`) | `Prelims.lean` | `IsStarSet`, `StarSetWitness`, `HasArbitraryStarSets` | Proved | Exact (`Set (X → Bool)`, `Fin m ↪ X`) | Exact | Exact |
| Section 3, Definition 3.2: One-inclusion graph $\mathcal{G}(\mathcal{F}|_S)$ (`prelims.tex:36-43`) | `Prelims.lean` | `oneInclusionGraph`, `oneInclusionGraphOfFamily` | Proved | Exact (`SimpleGraph (proj F S)`) | Exact | Exact |
| Section 3, Definitions 3.3 & 3.4: Orientations, out-degree, and valid orientation rules (`prelims.tex:46-74`) | `Prelims.lean` | `GraphOrientation`, `OIGOrientation`, `OrientationRuleOn`, `OrientationRule`, `outDegree`, `maxOutDegree`, `IsValidOrientationRule`, `IsStrictValidOrientationRule` | Proved | Exact (`OIGOrientation F S'`) | Exact | Exact |
| Section 3, Theorem 3.5: Haussler–Littlestone–Warmuth orientation theorem (`prelims.tex:77-83`) | `Prelims.lean` | `exists_oigOrientation_maxOutDegree_le`, `exists_isStrictValidOrientationRule` | Proved | Exact (`SimpleGraph (proj F S)`, `OrientationRule F`) | Exact (`HasVCDimLe F d`) | Exact ($\mathrm{out}(\sigma_S) \le d$) |
| Section 3, Algorithm 1: One-inclusion graph prediction rule $\widehat{f}_{\sigma, S}$ (`prelims.tex:84-100`) | `Prelims.lean` | `oigPredict`, `oigPredict_of_mem`, `oigPredict_ne_iff_head_eq_alt` | Proved | Exact (`OrientationRule F`, `Finset X`, `X → Bool`) | Exact | Exact |
| Section 1.1 & Figure 1: Integer indicator class $\mathcal{F}^{\mathrm{ind}}$ and orientations (`intro.tex:71-86, 119-136`, `figures/valid.tikz`, `figures/closure.tikz`) | `Prelims.lean` | `indicatorClassInt`, `hasVCDim_indicatorClassInt`, `isStarSet_indicatorClassInt`, `hasArbitraryStarSets_indicatorClassInt`, `closureOrientationInt`, `badSingleEdgeOrientationInt`, `oigPredict_closureOrientationRuleInt_zeroHypInt`, `oigPredict_badSingleEdgeOrientationRuleInt_eq_true` | Proved | Exact (`Set (ℤ → Bool)`) | Exact | Exact |
| Section 1 & Remark 4.7, Equation (3): Expected risk & Markov tail bound (`intro.tex:30-35`, `construction.tex:148-153`) | `Prelims.lean`, `Construction.lean` | `card_looErrors_le_outDegree`, `expected_predError_oigPredict_uniformOfFinset_le`, `markov_tail_predError_oigPredict_uniformOfFinset_le` | Proved | Exact (`Measure.uniformOfFinset A`, `Measure.pi`) | Exact ($\mathrm{out}(\sigma_{S'}) \le B$, $f^\star \in \mathcal{F}$) | Exact ($\mathbb{E}[\mathrm{err}_P] \le \frac{B}{n + 1}$ and tail $\le \frac{B}{(n + 1)\varepsilon}$) |
| Section 4, VT codes, Definition 4.1 (Coverage), and Lemma 4.2 (Unique neighborhoods) (`construction.tex:8-29`) | `VTCodes.lean` | `vtWeight`, `vtSyndrome`, `vtCode`, `vtCodeVec`, `Covers`, `unique_covers_mem_vtCode`, `card_filter_covers_vtCode_le_one` | Proved | Exact (`Finset (Fin m)`, `Fin m → Bool`) | Exact (`Covers S' S`, `S' ∈ vtCode m a`) | Exact ($S' = S''$, at most one covering codeword) |
| Section 4, Vertex sets $V_1, V_2$ (`VERT-SETS`) and Equation (5) (`construction.tex:42-52`) | `VTCodes.lean` | `fixedSizeSubsets`, `vtSlice`, `sortedVtSlice`, `sum_card_sortedVtSlice_ge`, `numTopSlices`, `leftVertices`, `rightVertices`, `card_leftVertices_ge` | Proved | Exact (`Finset (Finset (Fin (2 * n)))`) | Exact ($1 \le n$, $\ell \le 2n$) | Exact ($\sum_{i=0}^\ell |T_{(i)}| \ge \frac{\ell + 1}{2n + 1}|\mathcal{S}_k| \ge \frac{\ell + 1}{3n}|\mathcal{S}_k|$) |
| Section 4, Lemma 4.3: Existence of the matching bipartite graph (`construction.tex:58-103`) | `VTCodes.lean` | `MatchingBipartiteGraph`, `exists_matchingBipartiteGraph` | Proved | Exact (`MatchingBipartiteGraph n k δ`) | Exact ($1 \le d$, $1 \le k \le n$, $c_1 d / n < \delta < c_2$) | Exact (right degrees $\le d$ and $\ge \frac{3}{4} |V_1|$ left vertices with degree $\ge \frac{d}{8 \delta}$) |
| Section 4, Algorithm 2 (`construction.tex:109-133`) | `Construction.lean` | `preimageStar`, `centerVertex`, `leafVertex`, `badOIGOrientation`, `badGlobalOrientationRule` | Proved | Exact (`StarSetWitness F (2 * n)`, `MatchingBipartiteGraph n k δ`, `OIGOrientation F S'`) | Exact | Exact |
| Section 4, Lemma 4.5: Out-degree validity (`construction.tex:136-162`) | `Construction.lean` | `outDegree_badOIGOrientation_centerVertex_le`, `outDegree_badOIGOrientation_le_succ_of_ne`, `maxOutDegree_badOIGOrientation_le`, `isValidOrientationRule_badGlobalOrientationRule` | Proved | Exact (`OIGOrientation F S'`, `OrientationRule F`) | Exact ($\mathrm{out}(\sigma_0) \le d$, right degrees $\le d$) | Exact ($\mathrm{out}(\sigma_{S'}) \le d + 1$) |
| Section 4, Lemma 4.8: Bad dataset error lower bound (`construction.tex:164-181`) | `Construction.lean` | `badSetFin`, `badTrainingSets`, `predError_badGlobalOrientationRule_eq`, `predError_badGlobalOrientationRule_ge`, `badSetFinLiteral`, `predError_badGlobalOrientationRule_ge_of_mem_badTrainingSetsLiteral`, `exists_counterexample_badTrainingSetsLiteral_lt` | Proved (with Note 1 documented) | Exact (`Finset (Finset X)`, `Measure.uniformOfFinset (starFinset W)`) | Exact ($1 \le k \le n$, $\delta > 0$, $S \in W_1^k$) | Exact ($\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S)}) = \frac{|N(S)|}{2n} \ge \frac{1}{16} \frac{d}{\delta n}$, plus sharp $\frac{1}{16} \frac{d}{\delta n^2}$ and counterexample for literal threshold) |
| Section 1, Theorem 1.1: Main lower bound (`intro.tex:60-67`, `construction.tex:182-191`) | `Construction.lean` | `exists_valid_oig_high_prob_lower_bound`, `exists_valid_oig_high_prob_lower_bound_const`, `markov_tail_valid_oig_lt_one_sub_delta` | Proved (with Note 2 documented) | Exact (`OrientationRule F`, `Measure X`, `Measure.pi`) | Exact (`[Countable X]`, `HasVCDim F d`, `HasArbitraryStarSets F`, $n \ge 1$, $\delta \in (c_1 d / n, c_2)$) | Exact ($\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}}) \ge c_3 \frac{d}{n \delta}$ with probability $\ge \delta$, plus proof that tail $< 1 - \delta$) |
| Joint Intended-Domain Non-Vacuity | `Construction.lean` | `indicatorClassInt_joint_nonvacuity` | Proved | Exact (`indicatorClassInt` on `ℤ`) | Exact ($d = 1$, $n = 2000$, $\delta = 1 / 800$) | Exact (all hypotheses and conclusions jointly inhabited) |
