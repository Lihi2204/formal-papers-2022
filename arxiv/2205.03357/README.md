# Resolution of Yan's Conjecture on Entropy of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Stijn Cambie** and **Matteo Mazzamurro**, *Resolution of Yan's conjecture on entropy of graphs* (`arXiv:2205.03357v1`, staged preprint dated 2022-05-06). All declarations live strictly inside `namespace Papers.arxiv_2205_03357`.

## Formalization Notes

This document records statement discrepancies identified during the formalization of `ResolutionYanArxiv.tex` (`arXiv:2205.03357v1`, staged source dated 2022-05-06).

### 1. Exception set in the $c = 1$ characterization (`m ∉ {3, 4, 6}` vs. `m ∉ {3, 5, 6}`)

- **Source location**: `ResolutionYanArxiv.tex` (`arXiv:2205.03357v1`), Section 2, Lemma 5 (line 285) and Section 3, Theorem 7 (line 350).
- **Note**: In both the small-size base lemma and the main theorem for $h_1(G)$, the first branch of the piecewise characterization for graphs with $m$ edges maximizing $h_1(G)$ is printed as:
  - $K_{1,m} = S_{m+1}$ if $m \notin \{3, 4, 6\}$,
  - $K_3$ if $m = 3$,
  - $K_4^- = \mathcal{C}(5,3)$ and $S_6$ if $m = 5$,
  - $K_4$ if $m = 6$.

  Because $\{3, 4, 6\}$ excludes $4$ rather than $5$:
  1. At $m = 4$, none of the four listed conditions applies ($4 \in \{3, 4, 6\}$ and $4 \notin \{3, 5, 6\}$), even though $K_{1,4} = S_5$ uniquely maximizes $h_1(G)$ among all $4$-edge graphs.
  2. At $m = 5$, both the first condition ($5 \notin \{3, 4, 6\}$, which lists only $K_{1,5} = S_6$) and the third condition ($m = 5$, which lists both $K_4^-$ and $S_6$) hold simultaneously, whereas $K_4^-$ achieves the exact same $h_1$ value as $K_{1,5}$ and is not isomorphic to $K_{1,5}$ (even after deleting isolated vertices).

  Comparison with Table 1 (line 90, $a \notin \{3, 5, 6\}$) and Subsection 3.1 (lines 413–416, where $m = n + 3$, corresponding to $m' = 4$, is in the star family while $m = n + 4$, $m' = 5$, is exceptional) confirms that $\{3, 4, 6\}$ is a typographical slip for $\{3, 5, 6\}$.
- **Compiling Lean witnesses** (`Papers/arxiv_2205_03357/SmallSizeC1.lean`):
  - `Papers.arxiv_2205_03357.erratum_four_edges_starGraph_maximizes`: proves that `starGraph (0 : Fin 5)` has `4` edges (`4 ∈ {3, 4, 6}`) and uniquely maximizes `shiftedDegreeLogSum 1` among all finite simple graphs with `4` edges.
  - `Papers.arxiv_2205_03357.erratum_five_edges_diamondGraph_ties_starGraph`: proves that `diamondGraph` ($K_4^-$) and `starGraph (0 : Fin 6)` both have `5` edges (`5 ∉ {3, 4, 6}`) and equal `shiftedDegreeLogSum 1`, while `¬ Nonempty (diamondGraph.induce diamondGraph.support ≃g starGraph (0 : Fin 6))`.
- **Repaired formalization** (`Papers/arxiv_2205_03357/Defs.lean`, `GraphEntropy.lean`, `SmallSizeC1.lean`, `ShiftedExtremals.lean`):
  - `Papers.arxiv_2205_03357.IsExtremalC1` and `Papers.arxiv_2205_03357.extremalH1Val` use the corrected exception set $\{3, 5, 6\}$, and `Papers.arxiv_2205_03357.shiftedDegreeLogSum_one_le_extremalH1Val`, `Papers.arxiv_2205_03357.shiftedDegreeLogSum_one_eq_extremalH1Val_iff`, and `Papers.arxiv_2205_03357.maximizes_shiftedDegreeLogSum_one_iff_isExtremalC1` establish the sharp characterization for all $m \ge 0$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Resolution of Yan's conjecture on entropy of graphs*
- **Authors**: Stijn Cambie, Matteo Mazzamurro
- **Source**: [https://arxiv.org/abs/2205.03357](https://arxiv.org/abs/2205.03357) (`arXiv:2205.03357v1`, staged source dated 2022-05-06; `ResolutionYanArxiv.tex`)
- **Copyright**: Copyright © 2022 Stijn Cambie, Matteo Mazzamurro (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([Legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Adaptation / Modification Notice**: This directory (`Papers/arxiv_2205_03357/` and `Papers/arxiv_2205_03357.lean`) is an AI-generated Lean 4 formalization adapted from the source preprint.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Non-Endorsement**: Neither the authors of the source paper nor arXiv endorse this formalization.

## Mathematical Scope

All compiled definitions, observations, computational claims, small-size base cases, and main extremal theorems from `ResolutionYanArxiv.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Direct proof of universal-vertex and threshold-graph properties**: In Section 1 and Subsection 3.1, the paper cites Yan (*MATCH Commun. Math. Comput. Chem.* 85(2), 2021, Theorem 4) to deduce that an entropy-minimizing connected $(n, m)$-graph is a threshold graph and has a universal vertex of degree $n - 1$. Here both the universal-vertex property (`exists_isUniversal_of_maximizes_connected_degreeLogSum`) and the threshold-graph property (`isThresholdGraph_of_minimizes_firstDegreeEntropy`, reusing `SimpleGraph.IsThresholdGraph` from `PaperLib`) are proved directly in Lean from strict convexity via a connected single-edge swap (`edgeSwap`).
- **Deductive proof of base cases and numerical claims**: Rather than relying on the R scripts in Appendix A or numerical root approximations, the small-size characterizations ($m \le 10$ for $c = 1$, $m \le 6$ for $c \ge 2$) and Section 4 / Appendix B inequalities are proved completely via minimum-degree induction, interval integrals, derivative monotonicity, and exact logarithmic integer-power comparisons.
- **Natural generality**: The $c \ge 2$ characterization (`shiftedDegreeLogSum_le_extremalHCVal`, `shiftedDegreeLogSum_eq_extremalHCVal_iff`) and Appendix B monotonicity hold uniformly for all real $c \ge 2$. The main connected $(n, m)$-graph theorem covers the full range $n - 1 \le m \le 2n - 3$ (`n - 1 ≤ m` and `m + 3 ≤ 2 * n`), matching Table 1 and the $m = n - 1$ case alongside the $n \le m$ specialization, degree-list equivalence, and Table 1 graph-isomorphism characterization (`IsYanExtremalTable1Graph n m G`).
- **Repaired classification condition**: In Lemma 5 (line 285) and Theorem 7 (line 350), the non-exceptional $K_{1,m}$ condition is printed as $m \notin \{3, 4, 6\}$ instead of $m \notin \{3, 5, 6\}$; the formalization uses the amended condition $m \notin \{3, 5, 6\}$ and documents the discrepancy in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2205_03357/Defs.lean) | Core definitions (`shiftedMulLog`, `deltaShiftedMulLog`, `mergeCompVertices`, `edgeSwap`, `degreeList`, `firstDegreeEntropy`, `shiftedDegreeLogSum`, `degreeLogSum`, `extremalH1Val`, `extremalHCVal`, `IsExtremalC1`, `IsExtremalCGe2`, `lhsBound`, `rhsBound`, `llBound`, `rlBound`, `extremalEntropyVal`, `IsExtremalEntropyDegreeList`, `IsYanExtremalTable1Graph`, Table 1 `Fin n` constructors) |
| [`Potential.lean`](Papers/arxiv_2205_03357/Potential.lean) | Analytic properties of $f_c(x) = (x+c)\log(x+c)$ and unit difference $\Delta_c$: integral formulas, strict convexity, strict monotonicity, and strict concavity |
| [`GraphSurgery.lean`](Papers/arxiv_2205_03357/GraphSurgery.lean) | Component-vertex merging (`mergeCompVertices`), connected single-edge swap (`edgeSwap`) and universal-vertex existence, and incident-edge deletion (`G.deleteIncidenceSet v`) degree bounds |
| [`UniversalAndDegreeList.lean`](Papers/arxiv_2205_03357/UniversalAndDegreeList.lean) | Universal-vertex join via `SimpleGraph.join`, threshold-graph closure, descending degree lists (`degreeList`), and support/pendant-leaf graph isomorphisms |
| [`GraphEntropy.lean`](Papers/arxiv_2205_03357/GraphEntropy.lean) | First degree-based entropy $I(G)$, $h_c(G)$, $h(G)$, maximizer connectedness, edge-deletion concavity bound, canonical graphs ($K_3$, $K_4$, $K_4^-$, $K_{1,m}$), and extremal predicates |
| [`ComputationalBounds.lean`](Papers/arxiv_2205_03357/ComputationalBounds.lean) | Bounds `lhsBound`, `rhsBound`, `llBound`, `rlBound`; Section 4 Claim 9, Claim 10 / Appendix B Claim 12 monotonicity, and Claim 11 small cases; and unified `lhsBound_lt_rhsBound` |
| [`SmallSizeAnalytic.lean`](Papers/arxiv_2205_03357/SmallSizeAnalytic.lean) | Section 4 Claim 11 analytic helpers, $2 \le c$ small-$m$ integral inequalities, and exact $c = 1$ ($m \le 10$) logarithmic comparisons |
| [`SmallSizeHelpers.lean`](Papers/arxiv_2205_03357/SmallSizeHelpers.lean) | Shared minimum-degree and pendant-leaf induction lemmas and small-support identifications |
| [`SmallSizeC1.lean`](Papers/arxiv_2205_03357/SmallSizeC1.lean) | $c = 1$ base cases ($m \le 10$), runner-up bounds, and compiling discrepancy witnesses at $m = 4$ and $m = 5$ |
| [`SmallSizeCGe2.lean`](Papers/arxiv_2205_03357/SmallSizeCGe2.lean) | $c \ge 2$ base cases ($m \le 6$, $m < n$) and $m = 3$ runner-up bound |
| [`ShiftedExtremals.lean`](Papers/arxiv_2205_03357/ShiftedExtremals.lean) | General extremal characterizations ($c = 1$ and $c \ge 2$) and Table 1 `Fin n` graph properties |
| [`ExtremalTheorem.lean`](Papers/arxiv_2205_03357/ExtremalTheorem.lean) | Resolution of Yan's conjecture for $n - 1 \le m \le 2n - 3$ (universal vertex, threshold graph, degree list, Table 1 isomorphism) and concrete witnesses |
| [`../arxiv_2205_03357.lean`](Papers/arxiv_2205_03357/) | Top-level re-export umbrella for the paper |

## Source-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2205_03357`:

| Source location (`ResolutionYanArxiv.tex`) | Lean declarations |
|:--- |:--- |
| Section 1, Definition 1 (lines 223–231) | `firstDegreeEntropy`, `firstDegreeEntropy_eq_log_sub`, `firstDegreeEntropy_le_iff_degreeLogSum_ge` |
| Section 1.1, Definition 2 (lines 254–258) | `shiftedMulLog`, `shiftedDegreeLogSum`, `degreeLogSum` |
| Section 1.1, Observation 3 (lines 266–268) | `mergeCompVertices`, `connected_induce_support_of_maximizes_shiftedDegreeLogSum`, `connected_induce_support_of_maximizes_shiftedDegreeLogSum_all` |
| Section 1.1, Definition 4 (lines 272–275) | `deltaShiftedMulLog`, `deltaShiftedMulLog_eq_one_add_integral`, `strictMonoOn_deltaShiftedMulLog`, `strictConcaveOn_deltaShiftedMulLog` |
| Section 2, Lemma 5 (lines 282–294) | `shiftedDegreeLogSum_one_le_extremalH1Val_of_le_ten`, `shiftedDegreeLogSum_one_eq_extremalH1Val_iff_of_le_ten`, `maximizes_shiftedDegreeLogSum_one_iff_isExtremalC1_of_le_ten` |
| Section 2, Lemma 6 (lines 296–340) | `shiftedDegreeLogSum_le_extremalHCVal_of_le_six`, `shiftedDegreeLogSum_eq_extremalHCVal_iff_of_le_six`, `maximizes_shiftedDegreeLogSum_iff_isExtremalCGe2_of_le_six` |
| Section 3, Theorem 7 (lines 347–403) | `shiftedDegreeLogSum_one_le_extremalH1Val`, `shiftedDegreeLogSum_one_eq_extremalH1Val_iff`, `maximizes_shiftedDegreeLogSum_one_iff_isExtremalC1`, `shiftedDegreeLogSum_le_extremalHCVal`, `shiftedDegreeLogSum_eq_extremalHCVal_iff`, `maximizes_shiftedDegreeLogSum_iff_isExtremalCGe2` |
| Subsection 3.1, Theorem 8 (lines 409–428) & Table 1 | `exists_isUniversal_of_maximizes_connected_degreeLogSum`, `isThresholdGraph_of_minimizes_firstDegreeEntropy`, `extremalEntropyVal_le_firstDegreeEntropy`, `isExtremalC1_induce_compl_of_firstDegreeEntropy_eq`, `isExtremalC1_induce_compl_of_minimizes_firstDegreeEntropy`, `minimizes_firstDegreeEntropy_iff_universal`, `minimizes_firstDegreeEntropy_iff_degreeList`, `minimizes_firstDegreeEntropy_iff_iso_table1`, `yanExtremalStarGraph`, `yanExtremalK3Graph`, `yanExtremalDiamondGraph`, `yanExtremalK4Graph` |
| Section 4, Claim 9 (lines 449–460) | `strictMonoOn_rhsBound_sub_lhsBound`, `strictMonoOn_rhsBound_sub_lhsBound_Ici` |
| Section 4 & Appendix B, Claim 10 / Claim 12 (lines 463–504, 571–660) | `strictMonoOn_rlBound_sub_llBound_one`, `strictMonoOn_rlBound_sub_llBound`, `llBound_four_one_lt_rlBound`, `llBound_three_lt_rlBound`, `llBound_lt_rlBound_of_four_le_c`, `llBound_lt_rlBound` |
| Section 4, Claim 11 (lines 506–522) | `lhsBound_seven_three_one_lt`, `lhsBound_seven_two_one_lt`, `lhsBound_four_two_lt`, `lhsBound_lt_rhsBound` |
