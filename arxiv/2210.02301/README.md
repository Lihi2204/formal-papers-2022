# Formalization of `arXiv:2210.02301`: *A note on non-isomorphic edge-color classes in random graphs*

Lean 4 formalization of Patrick Bennett, Ryan Cushman, Andrzej Dudek, and Elizabeth Sprangel,
*A note on non-isomorphic edge-color classes in random graphs* (`arXiv:2210.02301`, *Graphs and
Combinatorics*, 2024, DOI `10.1007/s00373-024-02861-x`).

All declarations live in `namespace Papers.arxiv_2210_02301`, are exported through
`Papers/arxiv_2210_02301.lean`, and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

> **Scope note (Refuted Key Result):** Every sound definition, lemma, proposition, theorem, and
> corollary of the paper is formalized and proved under standard Lean axioms, including
> Theorems 1.1 and 1.2, Corollary 1.3, Lemma 1.5, Propositions 2.1, 2.2, and 3.1, the Section 4.3
> Claim, the lower bound of Theorem 1.4 for all $k \ge 2$, and the full two-sided Theorem 1.4 for
> $2 \le k \le 6$. However, the universal upper bound asserted in Theorem 1.4
> (`thm:main_very_sparse`, `main.tex:295-301`) is **false for every $k \ge 7$** due to an error in
> Section 4.3 (`main.tex:774`); a formal disproof and standing-hypothesis non-vacuity witness are
> provided in `Papers/arxiv_2210_02301/VerySparseRefutation.lean` and documented in `## Formalization Notes` and
> in [Refuted Key Results](#refuted-key-results) below.

## Formalization Notes

**Source**: Patrick Bennett, Ryan Cushman, Andrzej Dudek, and Elizabeth Sprangel,
*A note on non-isomorphic edge-color classes in random graphs*,
`arXiv:2210.02301` (*Graphs and Combinatorics*, 2024, DOI `10.1007/s00373-024-02861-x`).

### 1. Theorem 1.4 (`thm:main_very_sparse`, `main.tex:295-301`, `arXiv:2210.02301`): Upper Bound Fails for $k \ge 7$

### Compiled Statement

In `main.tex` (lines 295–301), Theorem 1.4 asserts that for every
integer $k \ge 2$ and every edge probability $p = p(n)$ satisfying
$n^{-\frac{k}{k-1}} \ll p \ll n^{-\frac{k+1}{k}}$, setting
$\ell = \ell(k) = \lfloor (\sqrt{8k - 7} + 1)/2 \rfloor$, asymptotically almost surely
$$
\tau(G(n, p)) = \Theta\!\left(n^{\frac{(\ell + 2)(\ell - 1)}{2\ell}} p^{\frac{\ell - 1}{2}}\right).
$$

### Note

The stated order of magnitude holds for $2 \le k \le 6$ (where $\ell(k) \in \{2, 3\}$) and is
proved in `Papers.arxiv_2210_02301.thm_main_very_sparse_le_six`, and the stated lower bound holds
for all $k \ge 2$ (`Papers.arxiv_2210_02301.tendsto_verySparse_lower_bound`).

However, the stated upper bound fails by a polynomial factor in $n$ for every integer $k \ge 7$
(where $\ell(k) \ge 4$) and every probability sequence $p(n)$ in the regime
$n^{-\frac{k}{k-1}} \ll p(n) \ll n^{-\frac{k+1}{k}}$.

The discrepancy originates in Section 4.3 (`main.tex`, line 774),
where color classes are encoded by the vector $(t_1, \dots, t_{k-1})$ counting isolated trees of
order $i + 1$ and the text states:

> "But since the number of non-isomorphic trees of order $i$ is at most $i^{i-2}$, we get that one
> vector can represent at most $O_k(1)$ color classes."

When there are $a_r \ge 2$ non-isomorphic trees of order $r$ (first occurring at $r = 4$, with the
path $P_4$ and the star $K_{1,3}$), choosing $t_{r-1}$ trees of order $r$ distributes those trees
across $a_r$ distinct isomorphism types, yielding $\binom{t_{r-1} + a_r - 1}{a_r - 1}$ distinct
non-isomorphic color classes for a single count $t_{r-1}$ rather than $O_k(1)$.

### Formal Refutation and Non-Vacuity Witness

All refutation and non-vacuity theorems are proved in
`Papers/arxiv_2210_02301/VerySparseRefutation.lean` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2210_02301.verySparse_standing_hypotheses_nonvacuous`
  (and explicitly at $k = 7$ via `Papers.arxiv_2210_02301.verySparse_counterexample_p_seven_valid`
  with $p_0(n) = \min(1, n^{-23/20})$) shows that the standing hypotheses
  $n^{-\frac{k}{k-1}} \ll p(n) \ll n^{-\frac{k+1}{k}}$ are jointly inhabited for every $k \ge 2$.
- **Pointwise refutation for all $k \ge 7$**:
  `Papers.arxiv_2210_02301.thm_main_very_sparse_upper_false_for_ge_seven` proves that for every
  integer $k \ge 7$, every admissible $p : \mathbb{N} \to [0, 1]$, and every constant $K \in \mathbb{R}$,
  $$
  \Pr\!\left(\tau(G(n, p(n))) > K \cdot n^{\frac{(\ell + 2)(\ell - 1)}{2\ell}} p(n)^{\frac{\ell - 1}{2}}\right) \to 1
  $$
  (and hence the probability of the claimed upper bound tends to $0$).
  Specifically:
  - When $\ell(k) = 4$ ($k \in \{7, 8, 9, 10\}$), packing isolated copies of the four pairwise
    non-isomorphic trees $P_2, P_3, P_4, K_{1,3}$ achieves
    $\tau(G) = \Omega(n^{13/5} p^{9/5}) \gg n^{9/4} p^{3/2}$ a.a.s. (ratio
    $n^{7/20} p^{3/10} = (n^{7/6} p)^{3/10} \to \infty$; for example, at $k = 7$ and
    $p_0(n) = n^{-23/20}$, $n^{13/5} p_0^{9/5} = n^{53/100} \gg n^{21/40} = n^{9/4} p_0^{3/2}$).
  - When $\ell(k) \ge 5$ ($k \ge 11$), replacing $P_\ell$ by $K_{1,3}$ in the packing family
    $\{P_2, \dots, P_{\ell-1}, K_{1,3}\}$ achieves
    $\tau(G) = \Omega\!\left(n^{\frac{(\ell + 2)(\ell - 1)}{2\ell}} p^{\frac{\ell - 1}{2}} \cdot (np)^{-\frac{\ell - 4}{\ell}}\right)$,
    exceeding the claimed scale by $(np)^{-(\ell - 4)/\ell} \to \infty$.
- **Negation of the universal Theorem 1.4 statement**:
  `Papers.arxiv_2210_02301.thm_main_very_sparse_false` establishes the literal negation of the
  universal statement of Theorem 1.4 over all $k \ge 2$.

## Source & Attribution

- **Title**: *A note on non-isomorphic edge-color classes in random graphs*
- **Author(s)**: Patrick Bennett, Ryan Cushman, Andrzej Dudek, Elizabeth Sprangel
- **Copyright**: Copyright © 2024 Patrick Bennett, Ryan Cushman, Andrzej Dudek, Elizabeth Sprangel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02301 (`arXiv:2210.02301`); DOI: https://doi.org/10.1007/s00373-024-02861-x; Graphs and Combinatorics (Rank #209)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1.4** (`thm:main_very_sparse`, `main.tex:295-301`, `arXiv:2210.02301`) — refuted for
  all $k \ge 7$ by `Papers.arxiv_2210_02301.thm_main_very_sparse_false` and
  `Papers.arxiv_2210_02301.thm_main_very_sparse_upper_false_for_ge_seven`, with standing-hypothesis
  non-vacuity witness `Papers.arxiv_2210_02301.verySparse_standing_hypotheses_nonvacuous` (and
  explicit $k = 7$ witness `Papers.arxiv_2210_02301.verySparse_counterexample_p_seven_valid`), all
  proved under standard Lean axioms. See `## Formalization Notes` for full details of the discrepancy at
  `main.tex:774`.

Valid parts of Section 4 proved under standard Lean axioms: the Section 4.3 Claim
(`Papers.arxiv_2210_02301.claim_verySparseEll_quadratic`), the general lower bound for all
$k \ge 2$ (`Papers.arxiv_2210_02301.tendsto_verySparse_lower_bound`), and the full two-sided
Theorem 1.4 for $2 \le k \le 6$ (`Papers.arxiv_2210_02301.thm_main_very_sparse_le_six`).

Downstream results not formalized (depend on refuted Theorem 1.4 for $k \ge 7$): None (no
subsequent theorem or corollary in `arXiv:2210.02301` depends on the universal $k \ge 7$ upper
bound of Theorem 1.4).

## Module Map

| Module | Source correspondence (`main.tex`) | Key declarations (`Papers.arxiv_2210_02301.*`) |
| --- | --- | --- |
| `Defs.lean` | §1 definitions (`H`-factor, non-isomorphic edge colorings, $\tau(G)$), Lemma 1.5 (Chernoff bounds, lines 307–320) | `IsHFactor`, `IsNonIsoEdgeColoring`, `maxNonIsoColors`, `chernoff_binomial_bounds` |
| `UpperBound.lean` | §2.1 & §3.1 upper bound (lines 326–356, 639–640) | `card_small_color_classes_le`, `tendsto_upper_bound_binomialRandom`, `tendsto_upper_bound_asymptotic_binomialRandom` |
| `BoundedDegreeTrees.lean` | §2.2 Proposition 2.1 (`prop:tree`, lines 364–391) and prefix-connected tree orderings | `exists_nonIso_trees_degree_le_three`, `eventually_exists_nonIso_trees_card_ge_sq`, `exists_prefix_connected_equiv_of_isTree` |
| `GreedyEmbedProcess.lean` | §2.2 `GREEDY_EMBED` state machine & deterministic invariants (lines 393–428) | `GreedyEmbedConfig`, `greedyEmbedRun`, `greedyEmbedRun_embeddings_pack` |
| `GreedyEmbedProb.lean` | §2.2 deferred-decisions probability space & root/edge laws (lines 414–430) | `greedyEmbedMeasure`, `hasLaw_fst_greedyEmbedMeasure`, `hasLaw_found_edges_adaptive_binomial` |
| `GreedyEmbedBounds.lean` | §2.2 stopped counters & exponential tail bounds (lines 431–461) | `goodStep`, `measureReal_not_forall_goodStep_le` |
| `DenseRegime.lean` | §1 Theorem 1.1 (`thm:main`, lines 269–274) & §2.2 Proposition 2.2 (`prop1`, `prop2`, lines 403–461) | `tendsto_greedyEmbed_prop_two_two`, `tendsto_greedyEmbed_found_edges_prop1`, `tendsto_greedyEmbed_revealed_degree_prop2`, `exists_const_dense_regime_bounds` |
| `DFSPathPacking.lean` | §3.2 Proposition 3.1 (DFS edge-disjoint linear-length path packing, lines 652–685) | `prop_edgeDisjoint_paths` |
| `SparseRegime.lean` | §1 Theorem 1.2 (`thm:main_sparse`, lines 280–285), Corollary 1.3 (`cor:kn`, lines 288–292), §3.2 linear-forest packing (lines 642–691) | `eventually_sq_le_card_partition_ceil_log_sq`, `thm_main_sparse`, `cor_completeGraph` |
| `VerySparseMoment.lean` | §4.1 subcritical component bounds & §4.4 isolated tree copy moments/Chebyshev concentration | `tendsto_forall_connectedComponent_ncard_le_binomialRandom`, `tendsto_isAcyclic_binomialRandom`, `isolatedCopyCount`, `tendsto_chebyshev_isolatedCopyCount` |
| `VerySparsePacking.lean` | §4.3 parameter $\ell(k)$, Claim (`-ℓ² - ℓ + 2k ≤ 0`, lines 791–828), completing-the-square optimization (lines 846–885), §4.4 general lower bound (lines 1031–1071) | `verySparseEll`, `claim_verySparseEll_quadratic`, `section43_optimization_bound`, `le_maxNonIsoColors_of_isolatedCopyCount_box`, `tendsto_verySparse_lower_bound` |
| `VerySparseUpper.lean` | §4.1–4.3 valid upper bound and two-sided Theorem 1.4 for $2 \le k \le 6$ | `tendsto_verySparse_upper_bound_le_six`, `thm_main_very_sparse_le_six` |
| `VerySparseRefutation.lean` | Refutation of universal Theorem 1.4 for $k \ge 7$ and standing-hypothesis non-vacuity witness | `verySparse_standing_hypotheses_nonvacuous`, `thm_main_very_sparse_upper_false_for_ge_seven`, `thm_main_very_sparse_false` |
| `Papers/arxiv_2210_02301.lean` | Root umbrella importing all 13 modules above | Exports `Papers.arxiv_2210_02301` |
