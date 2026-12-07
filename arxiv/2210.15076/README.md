# Formalization of *Turán graphs with bounded matching number* (`arXiv:2210.15076`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: Noga Alon and Péter Frankl
**Umbrella module**: `Papers.arxiv_2210_15076` (`Papers/arxiv_2210_15076.lean`)
**Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`s, and zero conditional conjecture hypotheses.

## Formalization Notes

Paper: Noga Alon and Péter Frankl, *Turán graphs with bounded matching number*, `arXiv:2210.15076`
(Journal of Combinatorial Theory, Series B, 2024; DOI `10.1016/j.jctb.2023.12.002`).

### Statement Discrepancy 1: Boundary Parameter $k = 0$ in Theorem 1.1

1. **Source location**: `main.tex`, Section 1, lines 100–107
   (`Theorem 1.1`):
   > *"For all $n \geq 2s+1$ and every $k$, the maximum possible number of edges of a graph on $n$
   > vertices with clique number at most $k$ and matching number at most $s$ is the maximum between
   > the Turán number $t(2s+1,k)$ and the number $g(n,k,s)$ defined above."*
2. **Mathematical analysis**: On any nonempty finite simple graph $G$ with $n \ge 2s + 1 \ge 1$
   vertices, any singleton $\{v\}$ is a complete subgraph on $1$ vertex, so the clique number
   satisfies $\omega(G) \ge 1$ (matching lines 74–75, *"the maximum number of vertices in a
   complete subgraph of it"*). Consequently, at $k = 0$ and $n \ge 2s + 1$, the admissible family
   $\{G \mid \omega(G) \le 0 \wedge \nu(G) \le s\}$ is empty and has no maximum edge count. Note
   that the abstract (lines 64–66) restricts to *"all admissible values of the parameters"*.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2210_15076.alonFrankl_errata_empty_at_k_zero` in
   `Papers/arxiv_2210_15076/BoundaryRegimes.lean`:
   ```lean
   theorem alonFrankl_errata_empty_at_k_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
       {G : SimpleGraph (Fin n) | G.cliqueNum ≤ 0 ∧ G.maxMatchingSize ≤ s} = ∅
   ```
4. **Amended theorems**:
   - `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le`
     (`Papers/arxiv_2210_15076/MainTheorem.lean`) proves Theorem 1.1 in `IsGreatest` form for all
     $k \ge 2$ and $n \ge 2s + 1$.
   - `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_of_one_le`
     (`Papers/arxiv_2210_15076/MainTheorem.lean`) and
     `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_of_card_le`
     (`Papers/arxiv_2210_15076/BoundaryRegimes.lean`) prove the `IsGreatest` theorems across all
     admissible $k \ge 1$ for $n \ge 2s + 1$ and $n \le 2s + 1$, respectively.

### Statement Discrepancy 2: Boundary Parameter $k = 1, s \ge 1$ in $G(n, k, s)$ and Theorem 1.1

1. **Source location**: `main.tex`, Section 1, lines 93–107
   (construction of $G(n, k, s)$ and `Theorem 1.1`):
   > *"Let $G(n,k,s)$ denote the complete $k$-partite graph on $n$ vertices consisting of $k-1$
   > vertex classes of sizes as equal as possible whose total size is $s$, and one additional vertex
   > class of size $n-s$. Let $g(n,k,s)$ denote the number of its edges. ... For all $n \geq 2s+1$
   > and every $k$, the maximum possible number of edges ... is $\max(t(2s+1,k), g(n,k,s))$."*
2. **Mathematical analysis**: When $k = 1$ and $s \ge 1$ (with $n \ge 2s + 1 \ge 3$), there are
   $k - 1 = 0$ vertex classes in the first group, whose sizes sum to $0 \ne s$, so no such
   $(k - 1)$-class partition of $s$ vertices exists; meanwhile, the cross-edge count $s(n - s)$
   between sets of sizes $s$ and $n - s$ is strictly positive, whereas every graph $G$ with
   $\omega(G) \le 1$ is edgeless ($0$ edges).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2210_15076.alonFrankl_errata_no_split_classes_at_k_one` in
   `Papers/arxiv_2210_15076/BoundaryRegimes.lean`:
   ```lean
   theorem alonFrankl_errata_no_split_classes_at_k_one {n s : ℕ} (hs : 1 ≤ s)
       (hn : 2 * s + 1 ≤ n) :
       (¬ ∃ c : Fin (1 - 1) → ℕ, ∑ i, c i = s) ∧
         0 < s * (n - s) ∧
         ∀ G : SimpleGraph (Fin n), G.cliqueNum ≤ 1 → G.edgeSet.ncard = 0
   ```
4. **Amended theorems**:
   - `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_cliqueNum_le_one`
     (`Papers/arxiv_2210_15076/BoundaryRegimes.lean`) proves directly that at $k = 1$, the maximum
     number of edges among graphs on `V` with `G.cliqueNum ≤ 1` and `G.maxMatchingSize ≤ s` is `0`.
   - Guarding `Papers.arxiv_2210_15076.alonFranklGraph` by `2 ≤ k` (defaulting to `⊥` for
     `k < 2`, so `alonFranklEdgeCount n 1 s = 0 = #(turanGraph (2 * s + 1) 1).edgeFinset`) allows
     `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_of_one_le` and
     `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_fin`
     (`Papers/arxiv_2210_15076/MainTheorem.lean`) to cover every $k \ge 1$ uniformly, while
     `Papers.arxiv_2210_15076.isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le` states
     the unmodified $k \ge 2$ regime directly.

## Source & Attribution

- **Title**: *Turán graphs with bounded matching number*
- **Author(s)**: Noga Alon, Péter Frankl
- **Copyright**: Copyright © 2024 Noga Alon, Péter Frankl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15076 (`arXiv:2210.15076v1`); DOI: https://doi.org/10.1016/j.jctb.2023.12.002; Journal of Combinatorial Theory, Series B
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`main.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes every definition, construction, lemma, claim, theorem, and proposition in Noga Alon and Péter Frankl's *Turán graphs with bounded matching number* (`arXiv:2210.15076`) under standard Lean axioms inside `namespace Papers.arxiv_2210_15076`:

1. **Exact clique-and-matching extremal edge count**: For every finite vertex type `V` with $n = |V| \ge 2s + 1$ and $k \ge 2$, the maximum number of edges among simple graphs on `V` with clique number $\omega(G) \le k$ and matching number $\nu(G) \le s$ is $\max\bigl(t(2s + 1, k),\, g(n, k, s)\bigr)$, attained either by $T(2s + 1, k) \sqcup \overline{K_{n - (2s + 1)}}$ or by the split-Turán graph $G(n, k, s)$, together with the $n \le 2s + 1$ and $k = 1$ boundary regimes and compiling boundary counterexamples at $k = 0$ and $k = 1, s \ge 1$ (`## Formalization Notes`).
2. **Zykov barrier symmetrization and odd-component reduction**: On a Tutte–Berge odd decomposition $(B; A_1, \dots, A_m)$ maximizing $\sum_{i=1}^m |A_i|^2$ among edge-maximal graphs, non-adjacent vertices in $B$ have identical neighborhoods in $G$, $G[B]$ is complete multipartite, swapping barrier classes arranges a vertex in each $A_i$ non-adjacent to the smallest barrier class $B_k$, and two-vertex component-merging surgery forces $|A_i| = 1$ for all $2 \le i \le m$.
3. **Discrete convexity of the Case 4 barrier objective**: Exact integer first-difference identity and strict discrete convexity of $f(b) = t(2s - b + 1, k) + b(n - 2s + b - 1)$, yielding the endpoint maximum principle across Cases 1–4 and exact matching saturation $\nu(G) = s$ for every edge-maximizer when $k \ge 2$ and $n \ge 2s + 1$.
4. **Color-critical Turán–matching extension**: For every finite color-critical graph $H$ of chromatic number $\chi(H) = k + 1 > 2$, there exist $s_0(H)$ and $n_0(s) = 3s^2 + s$ such that for all $s > s_0$ and $n > n_0(s)$, the maximum number of edges among $n$-vertex $H$-free graphs with $\nu(G) \le s$ is $g(n, k, s)$, proved under standard Lean axioms via greedy high-degree matching, Vizing's edge-coloring theorem, and Simonovits's color-critical Turán theorem.

## Shared `PaperLib` Foundations

External graph-theoretic theorems cited by the paper are formalized under standard Lean axioms in `PaperLib/`:

- `PaperLib.Combinatorics.SimpleGraph.TutteBerge`: finite odd-component count $o(G - B)$, the Tutte–Berge minimax formula (`SimpleGraph.tutte_berge`), and existence of maximal Tutte–Berge odd decompositions with zero even components (`SimpleGraph.exists_isTutteBergeOddDecomposition`).
- `PaperLib.Combinatorics.ExtremalGraphTheory.ColorCriticalStability`: color-critical graphs (`SimpleGraph.IsColorCritical`), odd-cycle color-criticality (`SimpleGraph.isColorCritical_cycleGraph_odd`), and the Erdős–Simonovits stability theorem (`SimpleGraph.erdos_simonovits_stability_of_chromaticNumber`).
- `PaperLib.Combinatorics.ExtremalGraphTheory.ColorCriticalTuran`: Turán step-difference identity $t(n + 1, r) - t(n, r) = n - \lfloor n / r \rfloor$ (`SimpleGraph.card_edgeFinset_turanGraph_succ_eq_add`) and Simonovits's exact color-critical Turán theorem (`SimpleGraph.IsColorCritical.exists_card_edgeFinset_le_turanGraph`, `SimpleGraph.IsColorCritical.eventually_extremalNumber_eq_turanGraph`).
- `PaperLib.Combinatorics.EdgeColoring.Vizing`: Vizing's edge-coloring theorem (`SimpleGraph.colorable_lineGraph_add_one_of_forall_degree_le`).

## Source-to-Lean Correspondence

All declarations below are in `namespace Papers.arxiv_2210_15076`.

| Source item (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1 constructions $G(n, k, s)$, $g(n, k, s)$, balanced $k$-partite classes, and $G(s + \lfloor s/(k-1)\rfloor, k, s) \cong T(s + \lfloor s/(k-1)\rfloor, k)$ (lines 73–98, 255–272, 383–391) | `Defs.lean` | `alonFranklGraph`, `alonFranklEdgeCount`, `alonFranklPart`, `isCompleteMultipartite_alonFranklGraph`, `alonFranklEdgeCount_eq_turan_add`, `alonFranklGraphIsoTuran`, `alonFranklEdgeCount_eq_turan_add_sub` |
| Case 1 construction $T(2s+1, k) \sqcup \overline{K_{n-(2s+1)}}$, $n \le 2s + 1$ and $k = 1$ boundary regimes, boundary counterexamples, and `Fin 6` witnesses (lines 100–107, 249–251) | `BoundaryRegimes.lean` | `turanPlusIsolatesGraph`, `turanPlusIsolatesComponents`, `isTutteBergeOddDecomposition_turanPlusIsolatesGraph`, `isGreatest_ncard_edgeSet_of_card_le`, `isGreatest_ncard_edgeSet_cliqueNum_le_one`, `alonFrankl_errata_empty_at_k_zero`, `alonFrankl_errata_no_split_classes_at_k_one` |
| Lemma 2.1 (`\label{l20}`, lines 144–167) and Claim 2.3 (`\label{c22}`, lines 182–213): Zykov barrier symmetrization and antitone barrier $k$-partition swap | `ZykovSymmetrization.lean`, `MainTheorem.lean` | `cliqueNum_replaceVertex_le`, `card_edgeFinset_lt_replaceVertex_replaceVertex`, `degree_eq_of_not_adj_of_edge_maximal`, `not_adj_trans_of_edge_maximal`, `isCompleteMultipartite_induce_of_edge_maximal`, `exists_homogenized_barrier_of_edge_maximal`, `exists_antitone_k_partition_disjoint_last_part`, `neighborSet_eq_of_not_adj_of_max_sum_sq` |
| Lemma 2.2 (`\label{l21}`, lines 169–242): two-vertex component-merging surgery and sum-of-squares singleton reduction | `ZykovReduction.lean`, `MainTheorem.lean` | `exists_larger_sum_sq_of_three_le_second`, `card_eq_one_of_one_le_of_max_odd_decomp`, `exists_max_sum_sq_odd_decomp`, `card_component_eq_one_of_max_sum_sq`, `exists_max_sum_sq_isTutteBergeOddDecomposition_of_two_le` |
| Section 2 Cases 1–4 discrete convexity proof and Theorem 1.1 (`\label{t11}`, lines 100–107, 244–310) | `MainTheorem.lean` | `IsOddComponentDecomposition.card_zero_eq_of_forall_one`, `IsOddComponentDecomposition.card_edgeFinset_le_turan_add_mul`, `alonFranklBarrierBound`, `alonFranklBarrierBound_sub_lt_sub`, `alonFranklBarrierBound_le_max_turan_alonFrankl`, `ncard_edgeSet_le_max_turan_alonFrankl`, `isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le`, `isGreatest_ncard_edgeSet_of_one_le`, `isGreatest_ncard_edgeSet_fin` |
| Proposition 3.1 (`\label{p31}`, lines 326–392): color-critical extension via greedy high-degree matching, Vizing's theorem, and Simonovits's theorem | `ColorCriticalExtension.lean` | `card_filter_two_mul_lt_degree_le`, `card_edgeFinset_le_add_one_mul_of_forall_degree_le`, `isIndepSet_compl_of_card_eq_of_two_mul_lt_degree`, `exists_card_edgeFinset_le_alonFranklEdgeCount`, `exists_isGreatest_ncard_edgeSet_of_three_mul_sq_add_lt`, `exists_isGreatest_ncard_edgeSet_free_and_maxMatchingSize_le` |

## Module Layout

| File | Role |
|:--- |:--- |
| `Papers/arxiv_2210_15076/Defs.lean` | Bridges, $G(n, k, s)$ (`alonFranklGraph`), balanced $k$-partite classes (`alonFranklPart`), $g(n, k, s)$, and Turán isomorphism |
| `Papers/arxiv_2210_15076/BoundaryRegimes.lean` | $T(2s+1, k) \sqcup \overline{K_{n-(2s+1)}}$, small-$n$ and $k = 1$ cases, boundary counterexamples, `Fin 6` witnesses |
| `Papers/arxiv_2210_15076/ZykovSymmetrization.lean` | `SimpleGraph.replaceVertex` lemmas, `IsOddComponentDecomposition`, barrier homogenization, antitone $k$-partition swap |
| `Papers/arxiv_2210_15076/ZykovReduction.lean` | Two-vertex component-merging surgery and sum-of-squares singleton reduction |
| `Papers/arxiv_2210_15076/MainTheorem.lean` | Leading component $a_1 = 2s - 2b + 1$, Case 4 discrete convexity, matching saturation, unconditional `\label{l20}`/`\label{l21}`, Theorem 1.1 |
| `Papers/arxiv_2210_15076/ColorCriticalExtension.lean` | Greedy high-degree matching bound, Vizing matching bound, Proposition 3.1, odd-cycle specializations |
| `Papers/arxiv_2210_15076.lean` | Root umbrella module |
| `## Formalization Notes` | Boundary parameter discrepancies in Theorem 1.1 and compiling counterexample references |
