# Topologies, Posets and Finite Quandles (`arXiv:2209.14518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records verified mathematical statement discrepancies encountered when formalizing the compiled source of Mohamed Elhamdadi, Tushar Gona, and Hitakshi Lahrani, *Topologies, Posets and Finite Quandles* (`main.tex`, `arXiv:2209.14518v1`). All counterexamples and amended statements below are formally verified in Lean 4 under standard Lean axioms.

---

### 1. Two-Orbit Quandles with a Singleton Orbit (Proposition 4.6)

- **Source location**: `main.tex`, lines 388–403 (Proposition 4.6, Section 4).
- **Note**: The source states that on a finite quandle with orbit decomposition $X = X_1 \cup \{a\}$, there exists a *unique* nontrivial right-continuous $T_0$-topology, namely $x < a$ for all $x \in X_1$.
- **Explanation**: Inverting the order relation yields the dual partial order $a < x$ for all $x \in X_1$ (`botSingletonPoset a`), which is equally preserved by every inner automorphism (since every $g \in \mathrm{Inn}(X)$ fixes $a$ and acts bijectively on $X_1$). Whenever $\lvert X_1 \rvert \ge 2$, the two resulting $T_0$-topologies are distinct, non-order-isomorphic (one has a unique maximum and $\lvert X_1 \rvert$ minimal elements, the other a unique minimum and $\lvert X_1 \rvert$ maximal elements), and non-homeomorphic.
- **Lean counterexample**:
  - General non-uniqueness, non-isomorphism, and non-homeomorphism for any `[Nontrivial {x : Q // x ≠ a}]`: `not_unique_nontrivial_rightTopological_of_twoOrbit_singleton`, `isEmpty_orderIso_top_bot_singletonPoset`, `isEmpty_homeomorph_upperSet_top_bot_singleton`, and `upperSet_topSingletonPoset_ne_botSingletonPoset` (`Papers/arxiv-2209.14518/NonConnected.lean`).
  - Concrete 3-element witness `t2Row1` ($X = \{0, 1\} \cup \{2\}$): `t2Row1_rc_top_bot_refutes_uniqueness` (`Papers/arxiv-2209.14518/Computations34.lean`).
- **Formalized statement**: On a finite quandle with orbit decomposition $X = X_1 \sqcup \{a\}$, every nontrivial right-continuous poset is either `topSingletonPoset a` ($x < a$) or `botSingletonPoset a` ($a < x$), and every non-discrete right-topological $T_0$-topology is the upper-set topology of one of these two orders (`eq_top_or_bot_of_twoOrbit_singleton`, `topologicalSpace_eq_upperSet_top_or_bot_of_twoOrbit_singleton` in `Papers/arxiv-2209.14518/NonConnected.lean`).

---

### 2. Classification, Count, and Isomorphisms on Even Dihedral Quandles (Theorem 4.10 & Corollary 4.11)

- **Source location**: `main.tex`, lines 511–533 (Section 4).
- **Statement discrepancies**:
  1. **Counting and omitted posets ($R_6$)**: The theorem asserts that $R_{2n}$ has $s + 1$ right-continuous posets, where $s$ is the number of odd integers $d < n$ not coprime to $n$. This omits $d = n$ when $n$ is odd, multi-generator posets $S \subseteq \mathrm{oddGenerators}(n)$ with $\lvert S \rvert \ge 2$ (including the complete bipartite poset $K_{n,n}$), and dual orientations $X_2 < X_1$. For $R_6$ ($n = 3$), $s = 0$ so $s + 1 = 1$, whereas $R_6$ admits $3$ pairwise non-isomorphic right-continuous posets (`dihedralGenPoset 3 1`, `dihedralGenPoset 3 3`, and $K_{3,3}$) and $6$ nontrivial right-continuous posets in total.
  2. **Isomorphism criterion for single-generator posets ($R_{30}$)**: The proof compares only $<_1$ against $<_m$ for $\gcd(m, n) > 1$ and treats distinct non-coprime odd $d < n$ as yielding distinct isomorphism classes. In fact, $<_{d_1}$ and $<_{d_2}$ are order-isomorphic if and only if $\gcd(d_1, n) = \gcd(d_2, n)$. For $R_{30}$ ($n = 15$), both $d_1 = 3$ and $d_2 = 9$ are odd integers $< 15$ not coprime to $15$, yet $f(k) = 13k - 12$ is an explicit order isomorphism between $<_3$ and $<_9$.
  3. **Uniqueness on $R_{2^n}$ ($R_8$)**: The corollary asserts that $R_{2^n}$ has a unique right-continuous poset. Although every single-generator poset $<_d$ on $R_{2^n}$ is isomorphic to $<_1$, the complete bipartite poset $K_{2^{n-1}, 2^{n-1}}$ is not isomorphic to $<_1$ for $n \ge 3$. On $R_8$ ($n = 4$), $<_1$ has $8$ strict comparabilities while $K_{4,4}$ has $16$, and there are $6$ nontrivial right-continuous posets in total.
- **Lean counterexamples**:
  - `r6_errata_disproof`: verifies $s = 0$ for $R_6$ while proving pairwise non-isomorphism of `dihedralGenPoset 3 1`, `dihedralGenPoset 3 3`, and `dihedralCompleteBipartitePoset 3`, and computing total cardinality $6$ (`Papers/arxiv-2209.14518/DihedralPosets.lean`).
  - `r30_orderIso_13kSub12` and `r30_errata_disproof`: constructs the isomorphism $f(k) = 13k - 12$ from `dihedralGenPoset 15 3` to `dihedralGenPoset 15 9` (`Papers/arxiv-2209.14518/DihedralPosets.lean`).
  - `r8_errata_disproof`: separates `dihedralGenPoset 4 1` ($8$ strict pairs) from `dihedralCompleteBipartitePoset 4` ($16$ strict pairs) on $R_8$ and computes total cardinality $6$ (`Papers/arxiv-2209.14518/DihedralPosets.lean`).
- **Amended statements** (`Papers/arxiv-2209.14518/DihedralPosets.lean`):
  - Complete classification: every nontrivial right-continuous poset on $R_{2n}$ ($n \ge 1$) is either `dihedralSubsetPoset n S` or `dihedralDualSubsetPoset n S` for a unique nonempty $S \subseteq \mathrm{oddGenerators}(n)$ (`dihedral_rightContinuous_classification`), giving exact nontrivial count $2(2^{\lfloor (n+1)/2 \rfloor} - 1)$ (`card_nontrivialDihedralRCPoset`) and total count $2 \cdot 2^{\lfloor (n+1)/2 \rfloor} - 1$ including the discrete poset (`card_dihedralRCPoset`).
  - Single-generator classification: `dihedralGenPoset n d` has $\gcd(d, n)$ connected components (`dihedralGenPoset_connectedComponentEquiv`), is connected iff $\gcd(d, n) = 1$ (`isConnectedPoset_dihedralGenPoset_iff`), and satisfies `<_{d_1} \simeq_o <_{d_2} \iff \gcd(d_1, n) = \gcd(d_2, n)$ (`nonempty_orderIso_dihedralGenPoset_iff`).

---

### 3. Order 3 Quandle Classification (Table 2 and Line 567)

- **Source location**: `main.tex`, lines 541–568 (Table 2, Section 5).
- **Note**: Table 2 lists only `((0, 2), (1, 2))` as a right-continuous poset on the unique nontrivial non-connected quandle of order $3$, and line 567 concludes that there exists a unique right-continuous poset for $n = 3$.
- **Explanation**: As in Proposition 4.6, the dual poset `((2, 0), (2, 1))` (`botSingletonPoset 2`) is also right-continuous on `t2Row1` and is neither order-isomorphic nor homeomorphic to `((0, 2), (1, 2))`. (For left-continuous posets, `((0, 1))` and `((1, 0))` are both left-continuous and are order-isomorphic via `t2Row1LC01OrderIso`.)
- **Counterexample and formalization**: `t2Row1_rc_top_bot_refutes_uniqueness` and `t2Row1_rc_classification` (`Papers/arxiv-2209.14518/Computations34.lean`).

---

### 4. Poset Entries in Tables 3 and 4 (Orders 4 and 5)

- **Source location**: `main.tex`, lines 591, 763–765, 801–804, 835–837, 910, 1005, and 1024 (Section 5, Tables 3 and 4 Parts I–III).
- **Note**: Twelve candidate posets listed in Tables 3 and 4 fail right- or left-continuity for the corresponding quandle multiplication table. Every other entry in Tables 2, 3, and 4 is verified valid (with `None` rows in Table 3 Row 4, Table 4 Part II Row 7, and Table 4 Part III Row 3 formally proved to admit no nontrivial left-continuous poset).
- **Explicit counterexamples in Lean**:

| Table & Row (`main.tex` line) | Listed entry | Failure witness (`x \le y` and multiplier `z`) | Lean disproof theorem |
|:--- |:--- |:--- |:--- |
| Table 3, Row 1, RC #3 (L591) | `((0, 1), (0, 3), (1, 2))` | $1 \le 2$, $z = 3 \implies 1*3 = 2 \not\le 2*3 = 1$ | `t3Row1_rc3_not_rightContinuous` |
| Table 4 Pt I, Row 5, LC #1 (L763) | `((0, 1), (0, 2), (0, 3))` | $0 \le 2$, $z = 3 \implies 3*0 = 3 \not\le 3*2 = 4$ | `t4Part1Row5_lc1_not_leftContinuous` |
| Table 4 Pt I, Row 5, LC #2 (L764) | `((0, 1), (0, 2))` | $0 \le 2$, $z = 3 \implies 3*0 = 3 \not\le 3*2 = 4$ | `t4Part1Row5_lc2_not_leftContinuous` |
| Table 4 Pt I, Row 7, LC #1–#4 (L801–804) | All four listed LC entries | $0 \le 1$, $z = 4 \implies 4*0 = 4 \not\le 4*1 = 3$ ($z = 3, 4$ force $3 \le 4$ and $4 \le 3$) | `t4Part1Row7_lc_invalid` |
| Table 4 Pt II, Row 1, LC #1 (L835) | `((0, 1), (1, 2), (3, 4))` | $0 \le 2$, $z = 4 \implies 4*0 = 4 \not\le 4*2 = 3$ | `t4Part2Row1_lc1_not_leftContinuous` |
| Table 4 Pt II, Row 1, LC #3 (L837) | `((0, 1), (1, 2))` | $0 \le 2$, $z = 3 \implies 3*0 = 3 \not\le 3*2 = 4$ | `t4Part2Row1_lc3_not_leftContinuous` |
| Table 4 Pt II, Row 5, RC #2 (L910) | `((0, 1), (1, 3), (1, 4))` | $0 \le 1$, $z = 3 \implies 0*3 = 0 \not\le 1*3 = 2$ | `t4Part2Row5_rc2_not_rightContinuous` |
| Table 4 Pt III, Row 1, LC #1 (L1005) | `((0, 1), (2, 3))` | $2 \le 3$, $z = 3 \implies 3*2 = 4 \not\le 3*3 = 3$ | `t4Part3Row1_lc1_not_leftContinuous` |
| Table 4 Pt III, Row 2, LC #1 (L1024) | `((0, 1), (2, 3))` | $2 \le 3$, $z = 3 \implies 3*2 = 4 \not\le 3*3 = 3$ | `t4Part3Row2_lc1_not_leftContinuous` |

- **Amended valid lists**:
  - In `Computations34.lean`: `t3Row1_valid_posets` (5 valid RC, 2 valid LC), `t4Part1Row5_valid_posets` (4 valid RC, 1 valid LC `[(0, 1)]`), `t4Part1Row7_rc_valid` (4 valid RC) with `t4Part1Row7_not_le_zero_one` explaining the obstruction on all four listed LC candidates.
  - In `Computations5.lean`: `t4Part2Row1_valid_posets` (4 valid RC, 1 valid LC `[(3, 4)]`), `t4Part2Row5_valid_posets` (2 valid RC, 4 valid LC), `t4Part3Row1_valid_posets` (1 valid RC, 1 valid LC `[(0, 1)]`), and `t4Part3Row2_valid_posets` (4 valid RC, 1 valid LC `[(0, 1)]`).

## Source & Attribution

- **Title**: *Topologies, Posets and Finite Quandles*
- **Author(s)**: Mohamed Elhamdadi, Tushar Gona, Hitakshi Lahrani
- **Copyright**: Copyright © 2022 Mohamed Elhamdadi, Tushar Gona, Hitakshi Lahrani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14518 (`arXiv:2209.14518`, formalized from `arXiv:2209.14518v1`, 2022-09-28); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, examples, structural theorems, dihedral classifications, diagrams, and order 3–5 table computations in the compiled body of `main.tex` (up to `\end{document}`), formalized inside `namespace Papers.arxiv_2209_14518` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Every formalizable statement is proved faithfully, with adjusted formulations and compiling counterexamples documented in `## Formalization Notes` for the source statements where uniqueness or counting claims omit dual posets, subset generators, or counterexamples in the finite tables.

## Module Map

| Source section / content | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2209.14518.lean` | Re-exports all six submodules under `Papers.arxiv_2209_14518` |
| Sections 2–3, Def 4.3 (Foundations) | `Papers/arxiv-2209.14518/Defs.lean` | `qMul`, `IsTopologicalQuandle`, `IsRightTopologicalQuandle`, `IsLeftTopologicalQuandle`, `continuous_qMul_of_right_left_alexandrov`, `isTopologicalQuandle_of_right_left_finite`, `digraphOfPartialOrder`, `Digraph.IsIndepSet`, `Digraph.IsBipartiteWith`, `Digraph.IsCompleteBipartiteWith`, `IsConnectedPoset`, `finiteT0TopologyEquivPartialOrder`, `orderIsoEquivHomeomorphUpperSet`, `IsRightContinuousPoset`, `IsLeftContinuousPoset`, `isRightTopologicalQuandle_iff_isRightContinuousPoset`, `acyclic_reflTransGen_partialOrder` |
| Sections 2–3 (Examples) | `Papers/arxiv-2209.14518/Examples.lean` | `conjOp_qMul`, `core_qMul`, `isTopologicalQuandle_addAlexander`, `isTopologicalQuandle_alexander`, `isTopologicalQuandle_real_alexander_of_ne_zero`, `SphereQuandle`, `isTopologicalQuandle_sphereQuandle`, `RPQuandle`, `isOpenQuotientMap_rpMk`, `isTopologicalQuandle_rpQuandle`, `Ex32Vertex`, `ex32PartialOrder`, `isBipartite_ex32Digraph`, `isConnectedPoset_ex32`, `ex35Digraph`, `isCompleteBipartite_ex35Digraph`, `ex35IsoCompleteBipartite`, `isConnectedPoset_set`, `zmod8Map`, `zmod8OrderIso` |
| Section 4 & Abstract (General theorems) | `Papers/arxiv-2209.14518/NonConnected.lean` | `eq_of_le_of_isLeftContinuousPoset`, `qLeftMul_eq_of_le_of_isLeftTopological`, `qLeftMul_const_on_chain_of_isLeftTopological`, `discreteTopology_of_finite_isConnected_isRightTopological`, `discreteTopology_of_finite_isLatin_isRightTopological`, `discreteTopology_dihedral_of_odd_isRightTopological`, `topSingletonPoset`, `botSingletonPoset`, `eq_top_or_bot_of_twoOrbit_singleton`, `isEmpty_homeomorph_upperSet_top_bot_singleton`, `not_unique_nontrivial_rightTopological_of_twoOrbit_singleton`, `isBipartiteWith_digraphOfPartialOrder_of_two_orbits`, `colorable_comparabilityGraph_of_card_orbits_le`, `bipartiteOrbitPoset`, `isRightContinuousPoset_and_completeBipartite_of_two_orbits`, `exists_completeMultipartite_isRightContinuousPoset`, `exists_nondiscrete_t0_rightTopological_iff_not_isConnected` |
| Section 4 (Dihedral quandles, Table 1, $R_6$ diagrams) | `Papers/arxiv-2209.14518/DihedralPosets.lean` | `dihedralEvenOrbit`, `dihedralOddOrbit`, `orbitRel_dihedral_even_iff`, `dihedralCompleteBipartitePoset`, `oddGenerators`, `dihedralSubsetPoset`, `dihedralGenPoset`, `dihedralDualSubsetPoset`, `dihedralShiftOrderIso`, `dihedral_rightContinuous_classification`, `card_nontrivialDihedralRCPoset`, `card_dihedralRCPoset`, `dihedralGenPoset_connectedComponentEquiv`, `isConnectedPoset_dihedralGenPoset_iff`, `nonempty_orderIso_dihedralGenPoset_iff`, `table1_R4_lt_iff`–`table1_R10_third_lt_iff`, `tikz_R6_left_adj_iff`, `tikz_R6_right_adj_iff`, `r8_threeMulSubTwo_orderIso`, `r10_threeMulSubTwo_orderIso`, `r6_errata_disproof`, `r30_orderIso_13kSub12`, `r30_errata_disproof`, `r8_errata_disproof` |
| Section 5 (Engine, Tables 2–3, Table 4 Part I) | `Papers/arxiv-2209.14518/Computations34.lean` | `quandleOfTable`, `quandleOfMul`, `certPoset`, `AllRightContinuous`, `AllLeftContinuous`, `not_isRightContinuousPoset_of_witness`, `not_isLeftContinuousPoset_of_witness`, `no_nontrivial_isLeftContinuousPoset_of_leftMul_separating`, `t2Row1`, `t2Row1_valid_posets`, `t2Row1_rc_classification`, `t2Row1_rc_top_bot_refutes_uniqueness`, `t2Row1_lc_classification`, `t2Row1LC01OrderIso`, `t3Row1`–`t3Row5`, `t3Row1_rc3_not_rightContinuous`, `t3Row4_no_nontrivial_lc`, `t4Part1Row1`–`t4Part1Row7`, `t4Part1Row5_lc1_not_leftContinuous`, `t4Part1Row5_lc2_not_leftContinuous`, `t4Part1Row7_lc_invalid` |
| Section 5 (Table 4 Parts II & III) | `Papers/arxiv-2209.14518/Computations5.lean` | `t4Part2Row1`–`t4Part2Row8`, `t4Part2Row1_lc1_not_leftContinuous`, `t4Part2Row1_lc3_not_leftContinuous`, `t4Part2Row5_rc2_not_rightContinuous`, `t4Part2Row7_no_nontrivial_lc`, `t4Part3Row1`–`t4Part3Row3`, `t4Part3Row1_lc1_not_leftContinuous`, `t4Part3Row2_lc1_not_leftContinuous`, `t4Part3Row3_no_nontrivial_lc` |

## Mathematical Conventions & Summary of Findings

- **Right-distributive convention**: Mathlib's `Shelf` / `Rack` / `Quandle` typeclasses use left-distributive action notation `y ◃ x`. Throughout this formalization we define `qMul x y := y ◃ x`, so `qRightMul y x = qMul x y = y ◃ x` and `qLeftMul y x = qMul y x = x ◃ y`, matching the paper's convention `x * y` without introducing orphan typeclasses on upstream types.
- **Diagrams and external PNG references**: All three inline TikZ Hasse/digraph diagrams in `main.tex` (Example 3.2 and the two $R_6$ poset diagrams in Section 4) are formalized directly (`ex32Digraph`, `tikz_R6_left_adj_iff`, `tikz_R6_right_adj_iff`). The three raster filenames (`biparatite.png`, `example1.png`, `example2.png`) are not packaged in the `arXiv:2209.14518v1` source archive, and their exact vertex sets, bipartition, and poset isomorphism $f(x) = 3x - 2$ on $\mathbb{Z}_8$ are explicitly stated in Examples 3.5 and 3.7 (`Examples.lean`).
- **Discrepancies and repairs**: Dual posets on $X = X_1 \sqcup \{a\}$ (`botSingletonPoset`), omitted subset/dual posets and isomorphism classes on even dihedral quandles $R_{2n}$ (including $R_6$, $R_8$, and $R_{30}$), the omitted dual right-continuous poset for order $3$, and $12$ invalid poset entries across Tables 3 and 4 are repaired and formally refuted with Lean witnesses in `## Formalization Notes`.
