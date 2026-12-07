# On the Number of Squares in a Finite Word (`arXiv:2204.10204v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Srečko Brlek and Shuo Li**, *"On the number of squares in a finite word"* (`arXiv:2204.10204v2`, 2022; published in *Combinatorial Theory*, 2025, DOI: `10.5070/c65165014`).

## Formalization Notes

The notes below record minor statement, typographical, and diagram discrepancies encountered while formalizing **Srečko Brlek and Shuo Li**, *"On the number of squares in a finite word"* (`arXiv:2204.10204v2`, compiled from `Squareconf.tex`). Note that `Squareconf.tex` uses the `llncs` class with `envcountsame`, under which lemmas and examples share a single counter (so the four worked examples compile as Examples 6, 9, 12, and 16, while Theorem 1 uses its own `thm` counter). None of these items affects the validity of the main theorem $S(w) \le |w| - |\mathrm{Alph}(w)| + 1$ (Theorem 1, `Papers.arxiv_2204_10204.wordSquareCount_le`). Each item below is accompanied by a machine-checked counterexample on canonical carriers together with the corresponding sharp amended statement.

---

### 1. Section 2, Lemma 3 (`Introduction.tex:97-101`): Three-Word Lyndon–Schützenberger Hypotheses and Exponent Range

- **Source statement** (`Introduction.tex:97-101`):
  > Let $x, y, z$ be three words such that $xy = yz$ and $|y| \ne 0$. Then there exist two words $u, v$ with $|u| \ne 0$ and some positive integer $i$ such that $x = uv$, $y = (uv)^i u$, $z = vu$.
- **Note**:
  1. Without $x \ne \varepsilon$, taking $x = \varepsilon$, $y = a$, and $z = \varepsilon$ satisfies $xy = a = yz$ and $|y| = 1 \ne 0$, while $|uv| \ge |u| \ge 1$ precludes $x = uv$.
  2. Even for nonempty words $x, y, z$ over a binary alphabet $\{a, b\}$ (e.g., $x = ab$, $y = a$, $z = ba$), one has $xy = aba = yz$ with $|y| = 1 < 2 = |x|$, where the unique decomposition $u = a$, $v = b$, $y = (uv)^0 u$ requires exponent $i = 0$ rather than a positive integer $i \ge 1$. Notice that the paper's own application of Lemma 3 inside the proof of Lemma 5 (`number-of-squares-2.tex:14`) already uses the nonnegative condition ("a nonnegative integer $j$").
- **Counterexamples in Lean**:
  - `Papers.arxiv_2204_10204.three_words_nil_x_counterexample` (`Preliminaries.lean`)
  - `Papers.arxiv_2204_10204.three_words_pos_exp_counterexample` (`Preliminaries.lean`)
- **Amended statements**:
  - `Papers.arxiv_2204_10204.lyndon_schutzenberger_three` (`Preliminaries.lean`): assuming $x \ne \varepsilon$ and $y \ne \varepsilon$ with $xy = yz$, there exist $u, v$ with $u \ne \varepsilon$ and a nonnegative integer $i \in \mathbb{N}$ such that $x = uv$, $y = (uv)^i u$, and $z = vu$.
  - `Papers.arxiv_2204_10204.lyndon_schutzenberger_three_pos_of_length_lt` (`Preliminaries.lean`): when additionally $|x| < |y|$, the exponent satisfies $i \ge 1$.

---

### 2. Section 2, Lemma 4 (`Introduction.tex:113-118`): Unsigned Edge-Visit Vectors vs. Signed Cycle Chains

- **Source statement** (`Introduction.tex:113-118`):
  > Let $C$ be a cycle in $G$. A vector $\mu(C) = (c_1, c_2 \cdots c_l)$ in the $l$-dimensional space $\mathbb{R}^l$ is called the *vector-cycle corresponding to $C$* if $c_i$ is the number of visits of the edge $e_i$ in the cycle $C$ for all $i$ satisfying $1 \le i \le l$. The cycle $C_1, C_2, \cdots, C_k, \dots$ are said to be *independent* if their corresponding vectors are linearly independent.
  > **Lemma 4** (citing Berge Ch. 4, Thm. 2): the cyclomatic number of a graph is the maximum number of independent cycles in this graph.
- **Note**: Berge (Chapter 4, Theorem 2) defines the vector of a cycle relative to a fixed edge orientation with **signed** entries ($\pm 1$ according to traversal direction), so that cycle vectors lie in the kernel of the signed incidence matrix (of dimension $\chi(G) = l - s + 1$ on a connected graph). Using **unsigned** visit counts over $\mathbb{R}$ allows strictly more than $\chi(G)$ $\mathbb{R}$-linearly independent elementary cycles both on multigraphs and on connected simple graphs:
  1. On the connected loopless $2$-vertex, $3$-edge multigraph ($\chi(G) = 3 - 2 + 1 = 2$), the three $2$-edge cycles have unsigned indicator vectors $(1, 1, 0), (1, 0, 1), (0, 1, 1) \in \mathbb{R}^3$, which have determinant $-2 \ne 0$ and hence span $\mathbb{R}^3$.
  2. On the connected simple complete graph $K_4$ ($4$ vertices, $6$ edges, $\chi(K_4) = 6 - 4 + 1 = 3$), the four facial $3$-cycles $(0,1,2)$, $(0,1,3)$, $(0,2,3)$, and $(1,2,3)$ have unsigned indicator vectors in $\mathbb{R}^6$ that are $\mathbb{R}$-linearly independent ($4 > 3 = \chi(K_4)$).
- **Why Section 3 remains valid**: Every small circuit in $\Gamma_r(w)$ is a **directed** elementary circuit following the canonical sliding-window orientation `List.rauzyOrientation w r`. Along any walk following the fixed orientation $o$, every traversed edge has positive sign $+1$, so the unsigned visit vector `unsignedCycleVector` coincides identically with the signed cycle chain `o.walkChain ℝ` (`walkChain_eq_unsignedCycleVector`). Consequently, $\mathbb{R}$-linearly independent families of directed circuits in $\Gamma_r(w)$ have cardinality bounded by $\chi(\Gamma_r(w))$, and Lemma 10 holds unconditionally.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2204_10204.unsigned_cycle_vector_exceeds_cyclomaticNumber` (`Preliminaries.lean`, connected $3$-edge multigraph)
  - `Papers.arxiv_2204_10204.unsigned_cycle_vector_exceeds_cyclomaticNumber_simple` (`Preliminaries.lean`, connected simple graph $K_4$)
- **Amended statements**:
  - `Papers.arxiv_2204_10204.fintype_card_le_cyclomaticNumber_of_closedWalk` (`Preliminaries.lean`, signed `o.walkChain ℝ` bound)
  - `Papers.arxiv_2204_10204.fintype_card_le_cyclomaticNumber_of_followsOrientation` (`Preliminaries.lean`, unsigned visit-vector bound for orientation-following closed walks)
  - `Papers.arxiv_2204_10204.exists_isCycle_basis_eq_cyclomaticNumber` (`Preliminaries.lean`, attainment of $\chi(G)$ by elementary cycles)

---

### 3. Section 3, Example 9 (`number-of-squares-2.tex:116-171`, second worked example): Missing Letter `a` in the Printed Word

- **Source text** (`number-of-squares-2.tex:117, 170`):
  > Let us consider the word $v = abaaabaabaaaba$, the $\Gamma_5(v)$ is drown as follows: [...] In this graph, there exist three small circuits: $C(aaaab, 5), C(aaab, 5), C(aab, 5)$.
- **Note**: The printed $14$-letter string $v = abaaabaabaaaba$ contains runs of at most three consecutive $a$'s, so $aaaaba$ is not a factor of $v$, $C(aaaab, 5)$ is not a subgraph of $\Gamma_5(v)$, and $\Gamma_5(v)$ has only $2$ small circuits ($C(aaab, 5)$ and $C(aab, 5)$). Restoring the omitted $a$ in the first run gives the $15$-letter word $v_{\mathrm{corr}} = abaaaabaabaaaba$, whose Rauzy graph $\Gamma_5(v_{\mathrm{corr}})$ matches every vertex ($8$ vertices) and arrow ($10$ edges, $\chi = 3$) of the TikZ diagram in `number-of-squares-2.tex:118-166` and has the three stated small circuits $C(aab, 5) \prec_{\mathrm{CAO}} C(aaab, 5) \prec_{\mathrm{CAO}} C(aaaab, 5)$ under $b \prec a$.
- **Disproof and repaired example in Lean**:
  - `Papers.arxiv_2204_10204.ex2PrintedWord_erratum` (`RauzyExamples.lean`)
  - `Papers.arxiv_2204_10204.ex2Word_rauzyGraph_five`, `ex2Word_smallCircuits`, `ex2Word_maxEdges_and_cao`, `ex2Word_linearIndependent` (`RauzyExamples.lean`)

---

### 4. Section 4 (`number-of-squares-2.tex:208`): Empty Square Classes and Conjugacy

- **Source statement** (`number-of-squares-2.tex:208`):
  > Let $v \in \mathrm{Prim}(w)$, a square $u^2 \in \mathrm{Fac}(w)$ is called *in the class of $v$* if there is a primitive word $t \in [v]$ and a positive integer $n$ such that $u^2 = t^{2n}$. Let $\mathrm{Class}(v)$ be the set of all squares in the class of $v$. Two classes $\mathrm{Class}(u)$ and $\mathrm{Class}(v)$ are equal only if $u$ and $v$ are conjugate.
- **Note**: When neither $[u]$ nor $[v]$ generates a square factor in $w$, both $\mathrm{Class}(u)$ and $\mathrm{Class}(v)$ are empty even for non-conjugate primitive factors $u, v \in \mathrm{Prim}(w)$. For instance, in $w = aababa$, both $u = b$ and $v = aab$ belong to $\mathrm{Prim}(w)$ with $\mathrm{Class}(b) = \mathrm{Class}(aab) = \emptyset$, while $b \not\sim_r aab$. In Section 4, all classes arising from nonempty square factors of $w$ are nonempty (`number-of-squares-2.tex:217`).
- **Counterexample and amended statement in Lean**:
  - `Papers.arxiv_2204_10204.wordSquareClass_empty_counterexample` (`SquareBound.lean`)
  - `Papers.arxiv_2204_10204.isRotated_of_wordSquareClass_eq` (`SquareBound.lean`: assuming $(\mathrm{Class}(u))$ is nonempty, $\mathrm{Class}(u) = \mathrm{Class}(v)$ implies $u \sim_r v$)

---

### 5. Section 4, Example 12 (`number-of-squares-2.tex:212-214`, third worked example): Class Index Value ($2$ vs. $4$)

- **Source text** (`number-of-squares-2.tex:212-214`):
  > Let $r = abcabcabcabca$. The squares $(abc)^2, (bca)^2, (cab)^2, (abc)^4, (bca)^4$ are in the same class. The index of this class is $4$ and this class can be denoted by $\mathrm{Class}(abc)$ or $\mathrm{Class}(bca)$. However, it cannot be denoted by $\mathrm{Class}(cab)$, because $(cab)^4 \notin \mathrm{Fac}(r)$.
- **Note**: By `number-of-squares-2.tex:210`, $\mathrm{Index}(v) = \max\{n \in \mathbb{N}^+ : \exists u \in [v],\, u^{2n} \in \mathrm{Fac}(r)\}$ is the maximum half-exponent $n$ (so that $v^{2\,\mathrm{Index}(v)} \in \mathrm{Class}(v)$). Since $|r| = 13$ and $|abc| = 3$, the largest even power of a conjugate of $abc$ occurring in $r$ is $(abc)^4 = (abc)^{2 \cdot 2}$ of length $12$, giving $\mathrm{Index}(abc) = 2$ (whereas $n = 4$ would require length $2 \cdot 4 \cdot 3 = 24 > 13$). The rest of Example 12 (`(abc)^4, (bca)^4 ∈ Fac(r)` and `(cab)^4 ∉ Fac(r)`) matches $\mathrm{Index}(abc) = 2$.
- **Disproof and verified example in Lean**:
  - `Papers.arxiv_2204_10204.ex3Word_erratum` (`Examples.lean`)
  - `Papers.arxiv_2204_10204.ex3Word_wordSquareClass`, `ex3Word_lemma1_witness` (`Examples.lean`)

---

### 6. Appendix (`app.tex:5-393`): Minor Omissions and Edge-Label Typo in TikZ Drawings of $\Gamma_1(w) \dots \Gamma_6(w)$

- **Source text** (`app.tex:1-393`): Draws the Rauzy graphs $\Gamma_1(w)$ through $\Gamma_7(w)$ of the $22$-letter word $w = baababaababbbabbabbbab$ and states (`app.tex:3`) that $\Gamma_1(w)$ through $\Gamma_7(w)$ are all the Rauzy graphs of $w$ containing small circuits.
- **Diagram notes**: While the prose claim in `app.tex:3` holds accurately (orders $1$ through $7$ have $(2, 2, 3, 2, 3, 1, 1)$ small circuits respectively, summing to $14$ with $C(b, 2)$ in $\Gamma_2(w)$ in addition to the $13$ image circuits of Example 16, and $\Gamma_r(w)$ has $0$ small circuits for all $r \ge 8$), four TikZ figures contain minor drawing omissions or label typos relative to the definition $\Gamma_r(w) = (L_w(r), L_w(r+1))$:
  1. $\Gamma_1(w)$ (`app.tex:6-21`) omits the self-loop $bb$ at vertex $b$ (needed for $C(b, 1)$ in `number-of-squares-2.tex:273`).
  2. $\Gamma_2(w)$ (`app.tex:25-53`) omits the edge $bba$ from $bb$ to $ba$ ($6$ edges drawn vs. $C_w(3) = 7$).
  3. $\Gamma_5(w)$ (`app.tex:209`) labels the length-$6$ edge $baabab$ from $baaba$ to $aabab$ as $aabab$ (length $5$).
  4. $\Gamma_6(w)$ (`app.tex:241-311`) omits the vertex $bbabbb$ and outgoing edge $bbabbba$, routing the arrow labeled $abbabbb$ directly from $abbabb$ to $ababbb$ instead of $bbabbb$ ($13$ vertices and $14$ edges drawn vs. $C_w(6) = 14$ and $C_w(7) = 15$).
- **Verification in Lean**:
  - `Papers.arxiv_2204_10204.ex4Word_rauzyGraph_cardinalities`, `ex4Word_appendix_diagram_discrepancies`, `ex4Word_rauzySmallCircuitSet_orders`, `ex4Word_appendix` (`Appendix.lean`)

## Source & Attribution

- **Title**: *On the number of squares in a finite word*
- **Author(s)**: Srečko Brlek, Shuo Li
- **Copyright**: Copyright © 2022–2025 Srečko Brlek, Shuo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10204 (`arXiv:2204.10204v2`, 2022); published in *Combinatorial Theory* (2025), DOI: https://doi.org/10.5070/c65165014
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, example, and appendix claim compiled from `Squareconf.tex` (`Introduction.tex`, `number-of-squares-2.tex`, and `app.tex`) is formalized inside `namespace Papers.arxiv_2204_10204` on canonical `List α` and `Graph α β` carriers, without restricting the alphabet `α` to be finite or linearly ordered in the main results.

All declarations verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** external megatheorem axioms and **zero** unproved conjecture or preprint hypotheses. Minor statement and diagram discrepancies in the source text are documented with concrete counterexamples and adjusted formulations in `## Formalization Notes`.

## Mathematical Overview

For any finite word $w \in \Sigma^*$, let $S(w)$ denote the number of distinct contiguous square factors $u u$ of $w$ (counting the empty square $\varepsilon$), $|w|$ denote the length of $w$, and $|\mathrm{Alph}(w)|$ denote the number of distinct letters occurring in $w$.

1. **Rauzy graphs and small circuits (Section 3)**: In the order-$r$ Rauzy multigraph $\Gamma_r(w)$ oriented by sliding length-$(r+1)$ factors from their length-$r$ prefix to their length-$r$ suffix, every small directed elementary circuit (size $\le r$) has the canonical form $C(q, r)$ generated by periodic prefixes of cyclic conjugates of a unique conjugacy class $[q]$ of primitive words of length $|q| \le r$ (Lemma 5). Under any linear order on $\Sigma$, each small circuit has a unique lexicographically greatest edge, distinct small circuits in $\Gamma_r(w)$ have distinct maximal edges (Lemma 7), and ordering small circuits by their maximal edges (the Circuit Arrangement Order $\prec_{\mathrm{CAO}}$) makes their cycle vectors upper-triangular and hence $\mathbb{R}$-linearly independent (Lemma 8). Since directed circuits follow the canonical orientation of $\Gamma_r(w)$, their unsigned visit vectors coincide with signed $1$-chains in the oriented cycle space of $\Gamma_r(w)$, yielding $\mathrm{sc}_r(w) \le C_w(r+1) - C_w(r) + 1$ (Lemma 10) and telescoping across $1 \le r \le |w|$ to $\mathrm{sc}(w) \le |w| - |\mathrm{Alph}(w)|$ (Lemma 11).
2. **Injection from nonempty squares to small circuits (Section 4 & Theorem 1)**: Partitioning nonempty square factors of $w$ into primitive conjugacy classes $\mathrm{Class}(v)$ with maximum half-exponent $\mathrm{Index}(v)$, classes with $\mathrm{Index}(v) \ge 2$ inject into $\{C(v, j|v| + i - 1)\}$ via factor inclusion in $v^{j+2}$ (Lemma 13), while classes with $\mathrm{Index}(v) = 1$ of cardinality $t \le |v|$ biject onto $\{C(v, |v| + i - 1) : 1 \le i \le t\}$ by counting missing circular intervals (Lemma 14). Combining these classwise maps across pairwise disjoint primitive classes yields a global injection from nonempty squares of $w$ into the small circuits of $\Gamma(w)$ (Lemma 15), proving Theorem 1:
   $$S(w) \le |w| - |\mathrm{Alph}(w)| + 1.$$
   In particular, a nonempty word $w$ has at most $|w| - |\mathrm{Alph}(w)| \le |w| - 1$ distinct nonempty square factors, resolving and strengthening the Fraenkel–Simpson conjecture (`wordSquareCount_le`, `wordNonemptySquares_ncard_le_sub`, `wordNonemptySquares_ncard_le_length`, `wordSquareCount_le_length_add_one`).

## Module Map

### Paper Modules (`Papers/arxiv_2204_10204/`)

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2204_10204.*`) |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2 (`Introduction.tex:72-83, 113`) | `wordAlphabet`, `wordFactors`, `wordFactorsOfLength`, `wordComplexity`, `wordConjPrefix`, `wordConjSuffix`, `wordConj`, `IsSquareWord`, `wordSquares`, `wordNonemptySquares`, `wordSquareCount`, `wordPrimitiveFactors`, `IsRationalPeriod`, `unsignedCycleVector`, `walkChain_eq_unsignedCycleVector` |
| `Preliminaries.lean` | Section 2 (`Introduction.tex:87-118`, Lemmas 1–4) | `fine_wilf_period`, `fine_wilf_period_sharp`, `lyndon_schutzenberger_two`, `lyndon_schutzenberger_three`, `three_words_nil_x_counterexample`, `three_words_pos_exp_counterexample`, `cyclomaticNumber_eq_ncard`, `unsigned_cycle_vector_exceeds_cyclomaticNumber`, `unsigned_cycle_vector_exceeds_cyclomaticNumber_simple`, `fintype_card_le_cyclomaticNumber_of_closedWalk`, `fintype_card_le_cyclomaticNumber_of_followsOrientation`, `exists_isCycle_basis_eq_cyclomaticNumber` |
| `SmallCircuits.lean` | Section 3 (`number-of-squares-2.tex:1-20`, Lemma 5) | `rauzyTotalGraph`, `IsRauzyDirectedCircuit`, `IsRauzySmallCircuit`, `rauzySmallCircuit`, `isRauzySmallCircuit_rauzySmallCircuit_iff`, `existsUnique_isRauzySmallCircuit_param`, `small_circuit_classification` |
| `CircuitBound.lean` | Section 3 (`number-of-squares-2.tex:89-196`, Lemmas 7, 8, 10, 11) | `rauzyCircuitChain`, `IsMaxLexEdge`, `rauzyMaxEdge`, `small_circuit_existsUnique_max_edge`, `small_circuit_max_edge_injective`, `RauzyCircuitOrder`, `isWellOrder_rauzyCircuitOrder`, `linearIndependent_rauzyCircuitChain`, `small_circuits_independent`, `rauzySmallCircuitCount_le_wordComplexity_int`, `rauzyTotalSmallCircuits`, `rauzyTotalSmallCircuits_ncard_le` |
| `SquareBound.lean` | Section 1 (Theorem 1, `Introduction.tex:43-46`) & Section 4 (`number-of-squares-2.tex:206-249`, Lemmas 13–15) | `wordSquareClass`, `wordSquareClass_empty_counterexample`, `isRotated_of_wordSquareClass_eq`, `wordClassIndex`, `wordClassElem`, `smallCircuit_of_le_wordClassIndex`, `exists_injOn_wordSquareClass_of_two_le_wordClassIndex`, `smallCircuit_of_wordClassIndex_eq_one`, `exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one`, `exists_injOn_wordNonemptySquares_rauzyTotalSmallCircuits`, `wordSquareCount_le`, `wordSquareCount_le_int`, `wordNonemptySquares_ncard_le_length`, `wordSquareCount_le_length_add_one` |
| `RauzyExamples.lean` | Section 3 Examples 6 & 9 (first & second examples, `number-of-squares-2.tex:23-87, 116-171`) | `ex1Word_rauzyGraph_sets`, `ex1Word_smallCircuits`, `ex1Word_rauzyTotalSmallCircuits`, `ex1Word_nonSmall_directedCircuit`, `ex2PrintedWord_erratum`, `ex2Word_rauzyGraph_five`, `ex2Word_smallCircuits`, `ex2Word_maxEdges_and_cao`, `ex2Word_linearIndependent` |
| `Appendix.lean` | Appendix (`app.tex:1-394`) & Example 16 circuits (`number-of-squares-2.tex:273-277`) | `ex4Word`, `ex4Word_rauzyGraph_cardinalities`, `ex4Word_appendix_diagram_discrepancies`, `ex4Word_thirteen_smallCircuits`, `ex4Word_rauzySmallCircuitSet_orders`, `ex4Word_appendix` |
| `Examples.lean` | Section 4 Examples 12 & 16 (third & fourth examples, `number-of-squares-2.tex:212-214, 254-280`) & sharpness | `ex3Word_erratum`, `ex3Word_wordSquareClass`, `ex3Word_lemma1_witness`, `ex4Word_squares`, `ex4Word_squareClasses`, `ex4Word_lemma2_witnesses`, `ex4Word_injection_image`, `wordSquareCount_tight_witness` |

### Reusable Upstream Foundations (`PaperLib/`)

* `PaperLib.Combinatorics.Words.Primitivity`: integer word powers `List.wordPow`, periodic prefixes `List.periodicPrefix`, rational powers `List.ratPow`, the periodic-prefix characterization `List.hasPeriod_iff_periodicPrefix` of `List.HasPeriod`, conjugacy/primitivity laws and unique primitive roots `List.primitiveRoot`, Lyndon–Schützenberger equational theorems, and lexicographic preservation laws.
* `PaperLib.Combinatorics.Graph.CycleSpace`: oriented cellular boundary/coboundary maps, signed cycle space `Graph.Orientation.cycleSpace`, walk chains `Graph.Orientation.walkChain`, fundamental cycle bases for spanning forests, exact dimension formula $\dim Z_1(G, o; K) = \nu(G)$, and Berge's bound on linearly independent signed cycle chains.
* `PaperLib.Combinatorics.Words.RauzyGraph`: Rauzy factor multigraphs `List.rauzyGraph`, canonical sliding-window orientations `List.rauzyOrientation`, directed reachability and weak connectivity for $r \le |w|$, and subword-complexity / cyclomatic-number identities.
