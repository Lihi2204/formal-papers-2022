# Odd Prime Graph Labelings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of **Holly Carter and N. Bradley Fox**, *"Odd Prime Graph Labelings"* (`arXiv:2208.08488v1`).

## Source & Attribution

- **Title**: *Odd Prime Graph Labelings*
- **Author(s)**: Holly Carter, N. Bradley Fox
- **Copyright**: Copyright © 2022 Holly Carter, N. Bradley Fox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08488 (`arXiv:2208.08488v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  Open conjectures from the paper (`SimpleGraph.StackedPrismOddPrimeConjecture`, `SimpleGraph.AllTreesOddPrimeConjecture`, `SimpleGraph.AllTreesPrimeConjecture`, `SimpleGraph.PrimeImpliesOddPrimeConjecture`, `SimpleGraph.GeneralizedPetersenOddPrimeConjecture`) are defined as `Prop` in `PaperLib.Combinatorics.SimpleGraph.PrimeLabeling` and bridged/instantiated cleanly (`generalizedPetersenOddPrimeConjecture_one`, `stackedPrismOddPrimeConjecture_iff`, `primeImpliesOddPrimeConjecture_iff_forall_maxPrimeGraph`). None are asserted as axioms.

## Scope & Modules

Every definition, lemma, proposition, theorem, corollary, observation, and conjecture statement in `OddPrimeGraphLabelings.tex` is formalized in `Papers.arxiv_2208_08488` over canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (reusing `PaperLib.Combinatorics.SimpleGraph.PrimeLabeling`, `PaperLib.NumberTheory.Sieve.CoprimeMatching.RobertsonSmall`, `PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph`, `PaperLib.Combinatorics.Grid.RectGrid`, `PaperLib.Combinatorics.ErdosHajnal.Closures`, `PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`, `PaperLib.Combinatorics.GrundyDomination.Forest`, `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic`, `PaperLib.Combinatorics.SimpleGraph.DistancePower`, and `PaperLib.Combinatorics.SimpleGraph.GraphBurning`), with `PaperLib.NumberTheory.Sieve.CoprimeMatching.*` proving Robertson–Small Theorem 3 unconditionally under standard Lean axioms.

### `Papers/arxiv_2208_08488/`

- `Papers/arxiv_2208_08488.lean` — Top-level umbrella module re-exporting all formalization submodules.
- `Papers/arxiv_2208_08488/Defs.lean` — Section 2:
  - Lemma 1: `isOddPrime_of_le`, `isOddPrime_of_spanningSubgraph`, `isOddPrime_spanningCoe`
  - Lemma 2: `le_indepNum_of_isOddPrime`, `not_isOddPrime_of_indepNum_lt`, plus concrete witnesses `isOddPrime_top_fin_four` ($K_4$) and `not_isOddPrime_top_fin_five` ($K_5$)
  - Observation 3: `int_gcd_add_two_pow_of_odd`, `int_gcd_sub_left`, `int_gcd_add_mul_right`, and `ℕ` specializations `nat_coprime_add_two_pow_of_odd`, `nat_coprime_of_odd_of_sub_eq_two_pow`, `nat_coprime_of_odd_of_dist_eq_two_pow`, `nat_coprime_of_odd_of_dist_eq_{two,four,eight,sixteen}`, `isOddPrime_of_index`
- `Papers/arxiv_2208_08488/CycleUnionsAndChains.lean` — Section 3:
  - Disjoint unions of cycles: `disjointUnionCycles`, `isOddPrime_cycleGraph`, `isOddPrime_disjointUnionCycles`
  - Snake graphs $S_{k, n}$: `SnakeGraphVert`, `snakeGraph`, `card_snakeGraphVert`, `isOddPrime_snakeGraph`
  - Cycle chains $\mathcal{C}_k^n$: `CycleChainVert`, `cycleChain`, `card_cycleChainVert`, `isOddPrime_cycleChain`
- `Papers/arxiv_2208_08488/BooksAndPrisms.lean` — Section 3:
  - Book graphs $B_{n, k}$: `CycleBookVert`, `cycleBookGraph`, `card_cycleBookVert`, `isOddPrime_cycleBookGraph`, `cycleBookGraphThreeIso`, `isOddPrime_bookGraph`, plus single-page shift counterexample `cycleBookSinglePageShift` and `not_isOddPrimeLabeling_cycleBookSinglePageShift_three_seven`
  - Prism graphs $\mathrm{GP}(n, 1)$: `prismGraphIsoBoxProd`, `isOddPrime_generalizedPetersenGraph_one`, `generalizedPetersenOddPrimeConjecture_one`
- `Papers/arxiv_2208_08488/StackedPrisms.lean` — Section 3:
  - Stacked prisms $Y_{k, n} = C_k \mathbin{\square} P_n$: `stackedPrismGraph`, `isOddPrime_stackedPrismGraph_three`, `isOddPrime_stackedPrismGraph_five`, `isOddPrime_stackedPrismGraph_six`, `isOddPrime_stackedPrismGraph_two_pow`, and conjecture bridge `stackedPrismOddPrimeConjecture_iff`
  - Grid graphs corollary $P_m \mathbin{\square} P_n$: `isOddPrime_gridGraph`, `isOddPrime_rectGridGraph`
- `Papers/arxiv_2208_08488/SpidersAndBinaryTrees.lean` — Section 4:
  - Spider graphs (and arbitrary finite trees with at most one vertex of degree $\ge 3$): `spiderGraphIsoOfEquiv`, `isOddPrime_spiderGraph`, `isOddPrime_of_isTree_of_subsingleton_three_le_degree`
  - Perfect binary trees: `perfectBinaryTreeRank`, `isOddPrimeLabeling_perfectBinaryTree`, `isOddPrime_perfectBinaryTree`, `isOddPrime_perfectBinaryTree_of_iso`
- `Papers/arxiv_2208_08488/BoundedCaterpillars.lean` — Section 4:
  - Caterpillars of maximum degree at most `5`: `isOddPrime_of_isCaterpillar_of_degree_le_five`, `isOddPrime_of_isCaterpillar_of_maxDegree_le_five`
- `Papers/arxiv_2208_08488/CoprimeMatchedTrees.lean` — Section 4:
  - Power-of-two reordering lemma: `exists_perm_fin_natDist_eq_two_pow`, `exists_perm_odd_natDist_eq_two_pow`
  - $t$-Toed caterpillars: `tToedSeq`, `tToedCaterpillarGraph`, `card_tToedCaterpillarGraph`, `isTree_tToedCaterpillarGraph`, `isCaterpillar_tToedCaterpillarGraph`, `degree_tToedCaterpillarGraph_interior`, `isOddPrime_tToedCaterpillarGraph`, `isOddPrime_of_isCaterpillar_of_interior_degree_eq`
- `Papers/arxiv_2208_08488/Firecrackers.lean` — Section 4:
  - Firecracker graphs $F_{n, k}$: `FirecrackerVert`, `firecrackerGraph`, `card_firecrackerVert`, `isTree_firecrackerGraph`, `isOddPrime_firecrackerGraph`
- `Papers/arxiv_2208_08488/GraphPowers.lean` — Section 5:
  - Distance and exact independence numbers: `edist_pathGraph_eq_natDist`, `graphPower_pathGraph_adj_natDist`, `edist_cycleGraph_eq_natDist`, `graphPower_cycleGraph_adj_natDist`, `indepNum_graphPower_pathGraph`, `indepNum_graphPower_cycleGraph`
  - Path & cycle squares: `isOddPrimeLabeling_graphPower_pathGraph_two`, `isOddPrime_graphPower_pathGraph_two`, `isOddPrime_graphPower_cycleGraph_two_iff`
  - Higher powers ($k \ge 3$): explicit labelings `isOddPrimeLabeling_graphPower_pathGraph_{five_three,...,seven_five}` and full characterizations `isOddPrime_graphPower_pathGraph_three_iff`, `isOddPrime_graphPower_pathGraph_four_iff`, `isOddPrime_graphPower_pathGraph_five_iff`, `not_isOddPrime_graphPower_pathGraph_of_six_le`, `not_isOddPrime_graphPower_cycleGraph_of_three_le`
- `Papers/arxiv_2208_08488/MaxPrimeGraph.lean` — Section 6:
  - Maximal prime graph $R_n$: `maxPrimeGraph`, `isPrimeLabeling_maxPrimeGraph`, `isPrimeLabeled_maxPrimeGraph`, `isPrimeLabeled_iff_exists_iso_le_maxPrimeGraph`, `isOddPrime_of_isPrimeLabeled_of_isOddPrime_maxPrimeGraph`, `primeImpliesOddPrimeConjecture_iff_forall_maxPrimeGraph`
  - Order $n \le 50$ classification: `isValidMaxPrimePrefix`, `maxPrimeTableRow`, `maxPrimeLabelingTable`, `isOddPrimeLabeling_maxPrimeLabelingTable`, `isOddPrime_maxPrimeGraph_of_le_fifty`, `isOddPrime_of_isPrimeLabeled_of_card_le_fifty`

### Supporting `PaperLib/` Leaves (paired 1-to-1 with `.tex`)

- `PaperLib/Combinatorics/SimpleGraph/PrimeLabeling.lean`: canonical `SimpleGraph.oddLabelSet`, `IsOddPrimeLabeling`, `IsOddPrime`, and conjecture `Prop` definitions (`AllTreesPrimeConjecture`, `AllTreesOddPrimeConjecture`, `PrimeImpliesOddPrimeConjecture`, `GeneralizedPetersenOddPrimeConjecture`, `StackedPrismOddPrimeConjecture`).
- `PaperLib/NumberTheory/Sieve/CoprimeMatching/{Basic,PrimeInterval,SmallSieve,HighThreshold,MediumThreshold,RobertsonSmall}.lean`: full proof of Robertson–Small Theorem 3 (`Nat.exists_perm_coprime_odd_block`, `Nat.exists_perm_coprime_odd_add_mul`) from sieve and Hall-matching bounds.

## Formalization Notes

All theorem, lemma, corollary, observation, and conjecture statements in Holly Carter and N. Bradley Fox, *"Odd Prime Graph Labelings"* (`arXiv:2208.08488v1`, 2022-08-17) hold as stated. Two minor presentation points in the compiled proof text are documented below:

1. **Book graph proof step (`OddPrimeGraphLabelings.tex:231-236`, `arXiv:2208.08488v1`):**
   - **Observation:** Starting from the initial odd labeling $\ell_0(u) = 1$, $\ell_0(w_{i, j}) = 2((k - 2)(i - 1) + j) + 1$, and $\ell_0(v) = 2(k - 2)n + 3$, Bertrand's postulate yields a prime $p$ with $(k - 2)n + 2 < p < 2(k - 2)n + 4$. When $p = \ell_0(w_{a, b}) < 2(k - 2)n + 3$, lines 233–235 describe reassigning $\ell(v) = p$, shifting only page $a$ ($\ell(w_{a, j}) = \ell_0(w_{a, j + 1})$ for $b \le j \le k - 3$), and setting $\ell(w_{a, k - 2}) = 2(k - 2)n + 3$. When $a < n$ and $b \le k - 3$, however, the adjacent vertices $w_{a, k - 3}$ and $w_{a, k - 2}$ receive $\ell_0(w_{a, k - 2}) = 2(k - 2)a + 1$ and $2(k - 2)n + 3$, whose difference is $2(k - 2)(n - a) + 2$ rather than $2$. On $B_{3, 7}$ ($17$ vertices) with Bertrand prime $p = 19 \in (17, 34)$ at $w_{2, 4}$, this single-page shift places $21$ and $33$ on adjacent vertices ($\gcd(21, 33) = 3$).
   - **Formalization & resolution:** `Papers.arxiv_2208_08488.cycleBookSinglePageShift` and `Papers.arxiv_2208_08488.not_isOddPrimeLabeling_cycleBookSinglePageShift_three_seven` record the $B_{3, 7}$ single-page shift counterexample, and `Papers.arxiv_2208_08488.isOddPrime_cycleBookGraph` repairs the proof by shifting the ordered label sequence $\{3, 5, \dots, 2(k - 2)n + 3\} \setminus \{p\}$ globally across all pages $1, \dots, n$, keeping every adjacent pair within each page at difference $2$ or $4$.
2. **Typographical slip in the $P_n^4$ independence bound (`OddPrimeGraphLabelings.tex:684`, `arXiv:2208.08488v1`):**
   - Line 684 prints $\lceil n/4 \rceil$ instead of $\lceil n/5 \rceil$ for $\beta(P_n^4)$ inside the proof; the theorem statement itself (`isOddPrime_graphPower_pathGraph_four_iff`) holds verbatim and uses the exact formula `indepNum_graphPower_pathGraph n 4` (`(n + 4) / 5`).
3. **Additional small-case coverage:**
   - The statement of the firecracker theorem (`OddPrimeGraphLabelings.tex:603`) assumes $n > 1$ and $k \ge 3$; `isOddPrime_firecrackerGraph` proves the full range $n \ge 1$ and $k \ge 3$, directly implying the $n > 1$ statement.

## Verification

Verified on Lean `v4.36.0` (`module` system) via `lake build` together with all 7 added `PaperLib` leaves, `runLinter`, and `module-system`.
