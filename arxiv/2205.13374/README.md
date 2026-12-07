# Counting Edges According to Edge-Type in $t$-Ary Trees (`arXiv:2205.13374v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"Counting edges according to edge-type in $t$-ary trees"* (`arXiv:2205.13374v1`).

## Source & Attribution

- **Title**: *Counting edges according to edge-type in $t$-ary trees*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2022 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13374 (`arXiv:2205.13374v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None. (The compiled source `main.tex` of `arXiv:2205.13374v1` has no mathematical discrepancies; Lean uses 0-based `Fin t` edge-type indexing $0, \dots, t - 1$ alongside both exact `ℕ` divisibility/quotient identities and rational/$\mathbb{Q}$-algebra division forms.)

## Formalized Content

Every compiled definition, identity, construction, and argument in `main.tex` (`arXiv:2205.13374v1`) is formalized completely with zero `sorry`s under standard Lean axioms:

1. **Shared Definitions (`Papers/arxiv_2205_13374/Defs.lean`)**:
   - Ternary child slots (`leftSlot`, `middleSlot`, `rightSlot`), edge counts (`leftEdges`, `middleEdges`, `rightEdges`), 3-Dyck lattice paths (`TernaryLatticePath`), Figure 1 red steps (`redStepLeft`, `redStepMiddle`, `redStepRight`), recursive path encoding (`ternaryPathSteps`), residue counts (`downStepResCount`), level-shift permutations (`figure1PathPerm`), and Section 3 giant-root sequences (`GiantRootSequence`, `giantRootSequenceSeries`).
2. **Section 1 (`Papers/arxiv_2205_13374/Basic.lean`)**:
   - Ordered $t$-ary trees (`Combinatorics.TAryTree t`) and ternary trees ($t = 3$), edge counts $a_0, \dots, a_{t-1}$, and the edge-balance identities $a_1 + a_2 + a_3 = n - 1$ (`ternary_edge_sum_eq`) and $\sum_{i=0}^{t-1} a_i = n - 1$ (`tAry_edge_sum_eq`).
   - Multivariate edge-type generating series `PowerSeries.tAryTreeEdgeSeries t R` over $(\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R)\llbracket X \rrbracket$, functional equations $G = X(1 + y_1 G)(1 + y_2 G)(1 + y_3 G)$ (`ternaryEdgeSeries_eq`) and $G = X \prod_{i=0}^{t-1} (1 + y_i G)$ (`tAryEdgeSeries_eq`), and formal Lagrange–Bürmann inversion (`nsmul_coeff_tAryEdgeSeries`, `coeff_tAryEdgeSeries_eq_div`, `mvCoeff_coeff_tAryEdgeSeries_eq_div`).
   - Exact binomial-product counts $\bigl(\prod_{i=0}^{t-1} \binom{n}{a_i}\bigr) / n$ (`card_tAryTrees_edgeProfile`, `card_ternaryTrees_edgeProfile`) and the marginal middle-edge count $T(n, k) = \frac{1}{n}\binom{n}{k}\binom{2n}{n - 1 - k}$ (`card_ternaryTrees_middleEdges`, `mul_card_ternaryTrees_middleEdges_eq_choose`, `card_ternaryTrees_middleEdges_eq_div`, `cast_card_ternaryTrees_middleEdges_eq`, OEIS A120986).
   - Global and node-dependent permutation invariance (`card_ternaryTrees_global_perm_invariant`, `card_tAryTrees_nodewise_perm_invariant`, `card_ternaryTrees_nodewise_middleEdges_invariant`), showing that applying arbitrary distinct permutations $\sigma(p) \in \mathfrak{S}_t$ at different internal nodes $p$ preserves exact edge-profile counts.
3. **Section 2 & Figure 1 (`Papers/arxiv_2205_13374/LatticePath.lean`, `ResidueClass.lean`, `TernaryResidue.lean`)**:
   - Recursive Figure 1 encoding `ternaryToPath` mapping ternary trees with $n$ internal nodes to 3-Dyck lattice paths (`TernaryLatticePath (3 * n)`) with step alphabet $\{-2, 1\}$ (plus time-reversal `TernaryLatticePath.toReversedLukasiewicz` onto `LukasiewiczPath (3 * n)`), exact subtree boundary height shifts `(1, 2, 0)` (`ternaryToPath_heights_of_figure1`), injectivity (`ternaryToPath_injective`), surjectivity (`ternaryToPath_surjective`), and full bijection `ternaryTreeEquivTernaryPath`.
   - General $t$-ary ($t \ge 2$) lattice-path encoding (`tAryPathSteps`), down-step residue counts modulo $t$ (`tAryDownStepResCount`), cyclic level-shift permutations (`tAryLevelPathPerm`), and exact residue-class enumeration (`tAryDownStepResCount_eq_permEdgeCounts`, `card_tAryTrees_downStepRes_eq_edgeCount`, `card_tAryTrees_downStepResProfile`).
   - Ternary ($t = 3$) specialization: prefix height congruence $h(k) \equiv k \pmod 3$ (`ternaryPathSteps_prefixHeight_mod_three`), the $n = 3$ non-separation witness (`middle_edge_residue_class_nonseparation`) showing `ternaryThreeLeftLeft` (`middleEdges = 0`) and `ternaryThreeMiddleMiddle` (`middleEdges = 2`) share identical `-2` down-step residue counts `(1, 1, 1)`, and the Section 2 feasibility theorems (`downStepResCount_eq_permEdgeCounts`, `card_ternaryTrees_downStepResOne_eq_middleEdges`, `card_ternaryTrees_downStepResProfile`).
4. **Section 3 (`Papers/arxiv_2205_13374/OrderedSequence.lean`)**:
   - Giant-root ordered sequences `GiantRootSequence t m` of $m$ nonempty $t$-ary trees ($1 \le m < t$) joined to an uncounted giant root by edges labeled $y_0, \dots, y_{m-1}$, total edge balance $\sum_{i=0}^{t-1} a_i = n$ (`GiantRootSequence.sum_edgeCount_eq_numNodes`), generating series identity $y_0 \cdots y_{m-1} G^m$ (`giantRootSequenceSeries_eq_monomial_mul_pow`), and the Lagrange inversion enumeration formula
     $$
       \frac{m}{n} \binom{n}{a_1 - 1} \cdots \binom{n}{a_m - 1} \binom{n}{a_{m+1}} \cdots \binom{n}{a_t}
     $$
     (`mul_card_giantRootSequence_edgeProfile`, `card_giantRootSequence_edgeProfile_eq_div`, `cast_card_giantRootSequence_edgeProfile_eq`, `mvCoeff_coeff_giantRootSequenceSeries_eq_div`, `card_giantRootSequence_edgeProfile_eq_zero_of_lt`, and non-vacuity witness `giantRootSequence_ternary_witness`).

## Reusable Foundations

- [`PaperLib/Combinatorics/Enumerative/TAryTree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/TAryTree.lean): general ordered $t$-ary trees (`Combinatorics.TAryTree`), node/leaf/edge counting API, binary-tree equivalence `TAryTree 2 ≃ BinaryTree Unit`, global and node-dependent child-slot permutations, multivariate edge-type generating series `PowerSeries.tAryTreeEdgeSeries`, Lagrange–Bürmann power and binomial-product formulas, and Raney Fuss–Catalan enumeration `Nat.raneyCatalan t n`.
- [`PaperLib/Combinatorics/Enumerative/Lukasiewicz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/Lukasiewicz.lean): canonical Łukasiewicz lattice paths (`LukasiewiczPath`).

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2205_13374'
```
