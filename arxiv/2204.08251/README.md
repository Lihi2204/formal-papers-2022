# Extremal Entropy for Graphs with Given Size (`arXiv:2204.08251`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie and Matteo Mazzamurro, *"Extremal entropy for graphs with given size"* (`arXiv:2204.08251`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source file inspected: `EntropyPaper1_update.tex` (`arXiv:2204.08251`; all theorem-like environments share the `defi` counter).

### 1. Integer rounding in Lemma 6 (`lem:max_with_balanced`, lines 126–135)

- **Compiled source statement**: Lemma 6 states that for fixed $t, \ell > 0$ and nonnegative $z_1, \dots, z_n \ge 0$ summing to $\sum_{j=1}^n z_j = t$, the sum $\sum_{j=1}^n (f(z_j + \ell) - f(z_j))$ is maximized when $z_1 = z_2 = \dots = z_n = \lfloor t/n \rceil$, and the proof treats $z_1, \dots, z_n$ as integers.
- **Note**: When $t$ is a positive integer not divisible by $n$, no constant integer tuple $(c, \dots, c)$ sums to $t$ (in particular, $\lfloor t/n \rceil \cdot n \neq t$), so the stated constant tuple is infeasible for the integer problem. For real $z_j \ge 0$, the exact maximizer is the constant real sequence $z_j = t/n$ (with no rounding); for nonnegative integers $z_j \in \mathbb{N}$ summing to $t$, the maximizers are the permutations of the balanced integer sequence with $t \bmod n$ entries equal to $\lfloor t/n \rfloor + 1$ and $n - (t \bmod n)$ entries equal to $\lfloor t/n \rfloor$ (matching how Lemma 6 is subsequently applied in the proof of Theorem 12 at line 232, where equality holds iff all $d_i$ differ by at most $1$).
- **Compiling Lean counterexample**: `Papers.arxiv_2204_08251.not_exists_const_nat_maximizer_witness` in `Papers/arxiv_2204_08251/EntropyAndMajorization.lean` verifies at $n = 2$, $t = 1$, $\ell = 1$ that every constant integer sequence $(c, c)$ violates $c + c = 1$ and fails to reach the feasible integer maximum $2 \log 2 > 0$ attained by $(1, 0)$.
- **Amended formalized statements**: `sum_entropyDiff_le_uniform` / `sum_entropyDiff_eq_uniform_iff` (real constant $t/n$ maximizer) and `sum_entropyDiff_le_balanced_nat` / `sum_entropyDiff_eq_balanced_nat_iff` (integer balanced sequence `balancedNatSeq n t`) in `Papers/arxiv_2204_08251/EntropyAndMajorization.lean`.

### 2. Upper endpoint of the Claim 14 step reduction (Section 4.3, lines 337–340)

- **Compiled source statement**: Claim 14 states that it suffices to prove Lemma 11 (`lem:largeclique`, $k \ge 3$) for $2 \le a' \le k - 1$ and $b' = 0$ in the decomposition $m = \binom{k-2}{2} + a'(k-2) + b'$. (By contrast, both the proof summary at lines 290–291 and Claim 15 at line 378 write $2 \le a' \le k$.)
- **Note**: In the proof of Claim 14 (lines 342–345), reducing $m \ge \binom{k}{2} - 1 = \binom{k-2}{2} + 2(k-2)$ by steps of $(k - 1)(k - 2)$ lowers $a'$ by $k - 1$ while preserving $b' = 0$ and $a' \ge 2$, which spans the $k - 1$ residue classes $a' \in \{2, 3, \dots, k\}$. Stopping the base range at $a' = k - 1$ omits $a' = k$ (i.e., $m = \binom{k-2}{2} + k(k - 2)$): subtracting $(k - 1)(k - 2)$ drops $a'$ to $1$, which lies strictly below $\binom{k}{2} - 1$.
- **Compiling Lean counterexamples**: `Papers.arxiv_2204_08251.not_claim2_upper_bound_k_sub_one_witness` and `Papers.arxiv_2204_08251.not_sufficient_upper_bound_pred_witness` in `Papers/arxiv_2204_08251/LargeCliqueComparison.lean` verify at $k = 4$, $m = 9 = \binom{2}{2} + 4 \cdot 2 + 0$ (`adaptedColexQuot 9 3 = 4`, `adaptedColexRem 9 3 = 0`) that $9 < (4 - 1)(4 - 2) + (\binom{4}{2} - 1) = 11$, exhibit a sequence $\Delta : \mathbb{N} \to \mathbb{R}$ satisfying the Claim 14 step monotonicity on $m \ge \binom{4}{2} - 1$ (strict at $m = \binom{4}{2} - 1 = 5$) and $\Delta(m) > 0$ on $2 < a' \le 4 - 1$ while having $\Delta(9) = -1 < 0$, and confirm `h(\mathcal{C}(9, 3)) < h(\mathcal{C}(9, 4))` directly via Claim 15.
- **Amended formalized statements**: `adaptedColex_step_multiple_mono` and `adaptedColex_base_range` (covering $2 \le a' \le k$, $b' = 0$) prove `degreeEntropySum_adaptedColex_lt` in `Papers/arxiv_2204_08251/LargeCliqueComparison.lean`.

## Source & Attribution

- **Title**: *Extremal entropy for graphs with given size*
- **Author(s)**: Stijn Cambie, Matteo Mazzamurro
- **Copyright**: Copyright © 2022 Stijn Cambie, Matteo Mazzamurro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08251 (`arXiv:2204.08251v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every definition, lemma, proposition, theorem, corollary, claim, remark, figure witness, and concluding bounded-degree result in the compiled source (`EntropyPaper1_update.tex`), including two minor source statement discrepancies documented and repaired with compiling counterexamples in `## Formalization Notes`. Note that all theorem-like environments in `EntropyPaper1_update.tex` share a single `defi` counter (`Definition 1` through `Claim 15`).

## Section-to-Module Mapping

| Source item | Description | Lean file | Key declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, Def. 1 & $h(G)$ | First degree-based entropy $I(G)$, help sum $h(G)$, identity $I(G) = \log(2m) - h(G)/(2m)$ | `EntropyAndMajorization.lean` | `entropyTerm`, `degreeEntropySum`, `degreeEntropy`, `degreeEntropy_eq_log_sub_div` |
| Sec. 1 ($m K_2$ maximum) | Maximum entropy $I(m K_2) = \log(2m)$ and uniqueness | `EntropyAndMajorization.lean` | `matchingGraph`, `degreeEntropy_le_matchingGraph`, `degreeEntropy_eq_matchingGraph_iff` |
| Sec. 1 & Fig. 1 ($\mathcal{C}(m)$) | Colex graph $\mathcal{C}(m)$ and $\mathcal{C}(31)$ witness | `ColexAndCalculus.lean` | `colexGraph`, `degree_colexGraph`, `card_edgeFinset_colexGraph`, `colexGraph_31_witness` |
| Sec. 1, Theorem 2 (`thr:main`) | $\mathcal{C}(m)$ maximizes $h(G)$ and minimizes $I(G)$ (with uniqueness) | `MainTheorem.lean` | `degreeEntropySum_le_colexGraph`, `degreeEntropy_colexGraph_le`, `degreeEntropy_eq_colexGraph_iff` |
| Sec. 2, Def. 3, Thm. 4 (`thr:Kar`), Cor. 5 (`cor:majdeg_kar`) | Majorization & Karamata's inequality for degree sequences (reusing `TauCeti.MajorizedBy`) | `EntropyAndMajorization.lean` | `paddedDegreeTuple`, `degreeEntropySum_le_of_majorizedBy`, `degreeEntropy_le_of_majorizedBy` |
| Sec. 2, Lemma 6 (`lem:max_with_balanced`) | Maximizers of $\sum (f(z_j + \ell) - f(z_j))$ (real uniform & integer balanced repair + counterexample) | `EntropyAndMajorization.lean` | `sum_entropyDiff_le_uniform`, `balancedNatSeq`, `sum_entropyDiff_le_balanced_nat`, `not_exists_const_nat_maximizer_witness` |
| Sec. 2, Prop. 7 (`prop:basiccases_trees`) & convex $h_g(G)$ | Star maximizes, path minimizes, and 3-leaf trees attain second-smallest $h(G)$ and general convex $h_g(G)$ among trees | `TreesExtremal.lean`, `ThreeLeafTrees.lean` | `degreeEntropySum_le_starGraph`, `pathGraph_le_degreeEntropySum`, `degreeEntropySum_three_leaves_le_of_isEmpty_iso_pathGraph`, `generalDegreeSum`, `generalDegreeSum_le_starGraph`, `pathGraph_le_generalDegreeSum`, `generalDegreeSum_three_leaves_le_of_isEmpty_iso_pathGraph`, `exists_isTree_leafCount_eq_three` |
| Sec. 2, Lemma 8 (`lem:extr_is_threshold_graph`) | Size-extremal graphs maximizing $h(G)$ are connected threshold graphs with clique/stable-set nested neighborhoods | `ThresholdReduction.lean` | `isThresholdGraph_of_maximizes_degreeEntropySum`, `exists_clique_indepSet_nested_of_maximizes_degreeEntropySum`, `connected_of_maximizes_degreeEntropySum`, `connected_induce_pos_degree_of_maximizes_degreeEntropySum` |
| Sec. 3, Def. 9, Fig. 2, Rem. 10 (`remark:colex`) | Adapted colex graph $\mathcal{C}(m, k)$, $\mathcal{C}(31, 7)$ witness, and coincidence $\mathcal{C}(m, k) \simeq \mathcal{C}(m)$ | `ColexAndCalculus.lean` | `adaptedColexGraph`, `adaptedColex`, `adaptedColex_iso_colexGraph`, `adaptedColexGraph_31_7_witness` |
| Sec. 3, Lemma 11 (`lem:largeclique`) & Sec. 4, Claims 13–15 | Monotonicity $h(\mathcal{C}(m, k-1)) < h(\mathcal{C}(m, k))$ via Claims 13–15 (plus Claim 14 counterexamples) | `LargeCliqueComparison.lean` | `degreeEntropySum_adaptedColex_lt`, `adaptedColex_step_diff_le_of_rem_le`, `adaptedColex_step_diff_gt_of_rem_gt`, `adaptedColex_step_multiple_mono`, `adaptedColex_base_range`, `not_claim2_upper_bound_k_sub_one_witness`, `not_sufficient_upper_bound_pred_witness` |
| Sec. 3, Theorem 12 (`thr:extremalthresholdgraph_givencliquenr`) | $\mathcal{C}(m, k)$ uniquely maximizes $h(G)$ among threshold graphs with clique number $k$ and size $m$ | `ThresholdStructure.lean`, `ThresholdApexCases.lean`, `ThresholdExtremal.lean` | `degreeEntropySum_le_adaptedColex_of_isThresholdGraph`, `degreeEntropySum_le_adaptedColex_of_decomp`, `degreeEntropySum_eq_adaptedColex_iff_of_isThresholdGraph` |
| Sec. 5 (Concluding remarks) | Bounded maximum degree $\Delta(G) \le r$: colex extremality for $m \le \binom{r+1}{2}$ and almost-$r$-regularity for $m > \binom{r+1}{2}$ | `MainTheorem.lean`, `ThresholdReduction.lean` | `degreeEntropy_colexGraph_le_of_maxDegree_le`, `degreeEntropySum_le_almostRegular_of_maxDegree_le`, `exists_almostRegular_graph_witness` |
