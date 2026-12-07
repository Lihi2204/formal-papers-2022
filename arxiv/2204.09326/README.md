# Formalization of `arxiv-2204.09326`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Zsuzsanna Jankó and Attila Joó, *On generalisations of the Aharoni–Pouzet base exchange theorem*
> (`arXiv:2204.09326`, staged at `Base_exchange.tex`).

Entry module: `Papers/arxiv_2204_09326.lean` (`Papers.arxiv_2204_09326`).

## Formalization Notes

* **Proof-detail adjustments**: In `\label{thm: Greene fails}`, the formalization uses the exact
  cut-set formula $V_n$ from `Base_exchange.tex:358` (avoiding the typographical mismatch in the
  illustrative list on line 359); in `\label{lem: elementarySubmodel}`, the successor seed
  adjoins $\aleph_0$ disjoint unused blocks (handling finite $X_i$ uniformly) and takes
  $C(e, B_1) \cap B_1$ (handling overlapping bases uniformly); in `\label{thm: ExchangeAllFin}`,
  $F_0$ is the identity equivalence on $[B_0]^0 = \{\emptyset\}$ and the inductive step handles
  $(k + 1)$-subsets. The closing `Question` (`Base_exchange.tex:616–620`) is an open problem posed
  without assumption by any result in the paper.

Source: `Base_exchange.tex` (`arXiv:2204.09326`; Zsuzsanna Jankó
and Attila Joó, *On generalisations of the Aharoni–Pouzet base exchange theorem*).

---

### 1. Mixed-indexing typo in Theorem `\label{thm: GreeneMagnanti}` (Statement discrepancy repaired)

1. **Exact source location**: `Base_exchange.tex`, lines 491–492
   (`\begin{thm}\label{thm: GreeneMagnanti}` in `arXiv:2204.09326`).
2. **Counterexample explanation**: The theorem statement prints the single-piece exchange set as
   $(B_0 \setminus X_i) \cup Y_i$ alongside the permuted tail condition
   $(B_0 \setminus \bigcup_{i \le j < \kappa} X_{\sigma(j)}) \cup \bigcup_{i \le j < \kappa} Y_j$,
   omitting $\sigma$ on $X_i$ in the first expression. Let $\kappa = \aleph_1$ and form the direct
   sum $M = \mathrm{greeneGraph}.\mathrm{cycleMatroid} \oplus N$ with $\aleph_1$ disjoint copies of
   $U_{1,2}$ indexed by $\omega \cdot 2 \le i < \omega_1$, giving a finitary matroid with disjoint
   bases $B_0, B_1$ of cardinality $|B_0| = \kappa = \aleph_1$. Partition $B_0$ into nonempty finite
   pieces $X_i$: singletons $\{f_{2n+1}\}$ on the cycle-matroid summand for $n < \omega$, pairs
   $\{f_{4n}, f_{4n+2}\}$ on the cycle-matroid summand for $\omega + n$ ($n < \omega$), and the
   singleton $U_{1,2}$-base elements on $N$ for $\omega \cdot 2 \le i < \omega_1$. Restricting any
   putative witness $(Y, \sigma)$ to the `greeneGraph.cycleMatroid` summand gives induced pieces
   $X'_i = X_i \cap E(T_0)$ and $Y'_i = Y_i \cap E(T_1)$ satisfying $|Y'_i| = |X'_i|$ (from the
   single-piece condition) and $|X'_{\sigma(i)}| = |Y'_i|$ (from consecutive tail bases), whence
   $\sigma(j) \ge \omega \iff j \ge \omega$ and $\bigcup_{j \ge \omega} X'_{\sigma(j)} = X_0$, while
   single-edge cuts in $(E(T_0) \setminus \{f_{2n+1}\}) \cup Y'_n$ prevent
   $\bigcup_{j \ge \omega} Y'_j$ from containing both $e_n$ and $h_n$, contradicting that
   $X_1 \cup \bigcup_{j \ge \omega} Y'_j$ is a spanning tree. In the paper's proof at lines 562–574,
   the authors define $Y_{\omega\alpha+n} := Y_{\alpha,n}$ corresponding to
   $X_{\sigma(\omega\alpha+n)}$ and establish $(B_0 \setminus X_{\sigma(i)}) \cup Y_i$ alongside
   $(B_0 \setminus \bigcup_{i \le j < \kappa} X_{\sigma(j)}) \cup \bigcup_{i \le j < \kappa} Y_j$
   (lines 568–574).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2204_09326.not_greeneMagnanti_unpermuted_single` in
   `Papers/arxiv_2204_09326/Counterexample.lean` (lines 725–864), which constructs a finitary
   matroid $M$ with disjoint bases $B_0, B_1$ of cardinality $|B_0| = \kappa = \aleph_1$ and a
   partition $B_0 = \bigcup_{i < \kappa} X_i$ into nonempty finite pieces, and refutes the existence
   of any partition $Y$ and permutation $\sigma$ satisfying the literal mixed-indexing pair of
   conditions (with sharpness corollary `not_greeneMagnanti_id_aleph1` at lines 870–885 showing
   $\sigma = \mathrm{id}$ cannot always be chosen for $\kappa = \aleph_1$).
4. **Sharp amended theorems**: `Papers.arxiv_2204_09326.exists_partition_exchange_ordinal`
   (`(B₀ \ X (σ i)) ∪ Y i` and `(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j`) and its
   $\sigma^{-1}$-reindexed equivalent
   `Papers.arxiv_2204_09326.exists_partition_exchange_ordinal_reindexed`
   (`(B₀ \ X i) ∪ Y i` and `(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y (σ j)`) in
   `Papers/arxiv_2204_09326/PartitionExchange.lean` (lines 588–684), both with
   $\sigma = \mathrm{id}$ when $\kappa \le \aleph_0$.

---

### 2. Strict inequality typo in Corollary `\label{cor: finManyPieces}` (Statement discrepancy repaired)

1. **Exact source location**: `Base_exchange.tex`, line 583
   (`\begin{cor}\label{cor: finManyPieces}` in `arXiv:2204.09326`).
2. **Counterexample explanation**: The second base-exchange condition is printed as
   $(\bigcup_{j < i} X_j) \cup \bigcup_{i < j \le n} Y_j$ with strict inequality $i < j$, omitting
   index $i$ from both unions. On the rank-$2$ free matroid $M = \mathrm{freeOn}(\{0, 1\})$ with
   $B_0 = B_1 = \{0, 1\}$, $n = 1$, $X_0 = \{0\}$, and $X_1 = \{1\}$, evaluating the printed
   formula at $i = 1$ gives $(\bigcup_{j < 1} X_j) \cup (\bigcup_{1 < j \le 1} Y_j) = X_0 = \{0\}$,
   which is independent of $Y$ and is not a base of $M$. Comparing with Theorem
   `\label{thm: GreeneMagnanti}` at line 492 shows the intended index range is non-strict
   $i \le j \le n$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2204_09326.not_finManyPieces_strict_lt` in
   `Papers/arxiv_2204_09326/SymmetricExchange.lean` (lines 645–676), which verifies all original
   hypotheses on `freeOn ({0, 1} : Set (Fin 2))` and refutes the existence of any partition `Y`
   satisfying the printed strict-inequality statement.
4. **Sharp amended theorem**: `Papers.arxiv_2204_09326.exists_partition_exchange_fin` in
   `Papers/arxiv_2204_09326/SymmetricExchange.lean` (lines 632–640) proves the full theorem with
   the non-strict tail union $(\bigcup_{j < i} X_j) \cup (\bigcup_{j \ge i} Y_j)$ for arbitrary
   matroids, arbitrary bases $B_0, B_1$, and arbitrary finite partitions with at most one infinite
   piece.

## Source & Attribution

- **Title**: *On generalisations of the Aharoni–Pouzet base exchange theorem*
- **Author(s)**: Zsuzsanna Jankó, Attila Joó
- **Copyright**: Copyright © 2023 Zsuzsanna Jankó, Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09326 (`arXiv:2204.09326v1`); DOI: https://doi.org/10.1112/blms.12808; Bulletin of the London Mathematical Society (Rank #55)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2204_09326`.

| Module | LOC | Content |
|:--- | ---: |:--- |
| `Papers/arxiv_2204_09326/CounterexampleGraph.lean` | 572 | Countably infinite graph `G` on `ℕ`, spanning trees `T₀, T₁`, and even/odd bipartition `X₀, X₁` |
| `Papers/arxiv_2204_09326/Counterexample.lean` | 889 | Failure of Greene's theorem in graph, cycle-matroid, and abstract finitary-matroid forms, plus uncountable (`κ = ℵ₁`) nonempty-block formalization note counterexample and sharpness |
| `Papers/arxiv_2204_09326/EdmondsFulkerson.lean` | 406 | Edmonds–Fulkerson augmenting path lemma for arbitrary families of arbitrary matroids |
| `Papers/arxiv_2204_09326/SymmetricExchange.lean` | 680 | Spanning-barrier claim, symmetric finite/cofinite subset base exchange, finite-partition exchange with at most one infinite piece, and formalization note counterexample |
| `Papers/arxiv_2204_09326/SubmodelChain.lean` | 796 | Contraction-gluing lemmas for mutually spanning subsets of bases and continuous transfinite submodel chain lemma |
| `Papers/arxiv_2204_09326/CountablePartitionExchange.lean` | 324 | Countable (`ℕ`-indexed and `κ ≤ ℵ₀`) sequential finite-piece partition base exchange |
| `Papers/arxiv_2204_09326/PartitionExchange.lean` | 720 | Uncountable sequential finite-piece partition base exchange and arbitrary-index Greene–Magnanti theorem |
| `Papers/arxiv_2204_09326/FiniteSubsetExchange.lean` | 583 | Simultaneous well-ordering corollary and bijective finite-subset base exchange |
| `Papers/arxiv_2204_09326.lean` | 122 | Entry module re-exporting all submodules |

## Source Correspondence

All declarations below are inside `namespace Papers.arxiv_2204_09326` unless marked `Mathlib`:

| Source Label (`Base_exchange.tex`) | Lean Declaration(s) |
|:--- |:--- |
| `\label{def: finitary matroid}` (line 152) | Mathlib `Matroid` with `[M.Finitary]` |
| `\label{thm: Greene fails}` (lines 196, 281) | `greene_base_exchange_fails_graph`, `greene_base_exchange_fails_cycleMatroid`, `greene_base_exchange_fails_finitary_matroid` |
| `\label{thm: GreeneMagnantiIntro}` (line 203) | `exists_partition_exchange` |
| `\label{thm: ExchangeAllFin}` (lines 211, 588) | `exists_card_subset_exchange_equiv`, `exists_finite_subset_exchange_equiv` |
| `\label{lem: eqbase weak}` (line 394) | Mathlib `Matroid.IsBase.encard_sdiff_comm`, `Matroid.IsBase.ncard_sdiff_comm`, `Matroid.IsBase.sdiff_finite_comm` |
| `\label{prop: InfFinBipartition}` & `Claim` (lines 398, 446) | `exists_exchange_barrier_of_min_uncovered`, `exists_symmetric_exchange_of_finite`, `exists_symmetric_exchange_of_finite_or_cofinite` |
| `\label{lem: augpath}` (line 453) | `exists_augment_or_spanning_of_pairwiseDisjoint_indep` |
| `\label{thm: GreeneMagnanti}` (line 487) | `exists_partition_exchange_nat`, `exists_partition_exchange_le_aleph0`, `exists_partition_exchange_ordinal`, `exists_partition_exchange_ordinal_reindexed`, `not_greeneMagnanti_unpermuted_single`, `not_greeneMagnanti_id_aleph1` (see `## Formalization Notes`) |
| `\label{lem: elementarySubmodel}` (line 516) | `exists_submodel_chain` |
| `\label{cor: finManyPieces}` (line 579) | `exists_partition_exchange_fin`, `not_finManyPieces_strict_lt` (see `## Formalization Notes`) |
| `\label{cor: WellOrder}` (line 591) | `exists_wellOrder_exchange` |

## Verification

All modules compile cleanly under Lean `v4.36.0` (`warningAsError = true`), rely solely on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and pass all scoped
module-system, linter, and static hygiene checks.
