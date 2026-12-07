# Alternative Polynomial-Time Algorithm for Bipartite Matching (`arXiv:2211.00711`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sylvain Guillemot, *"Alternative polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Alternative polynomial-time algorithm for Bipartite Matching*
- **Author(s)**: Sylvain Guillemot
- **Copyright**: Copyright © 2022 Sylvain Guillemot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00711 (`arXiv:2211.00711v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every theorem, proposition, lemma, and algorithm in Sections 2 and 3 of `arXiv:2211.00711` is formalized and proved under standard Lean axioms (`namespace Papers.arxiv_2211_00711`), including:

- **Section 2 (Bipartite Matching Game & $O(n^3)$ Algorithm)**: the augmented graph $(G', v_0)$, two-player path game $\mathcal{G}(G', v_0)$, graph assignments $(R, \sigma)$, Propositions 1–4 (including the explicit $n^2 + 1$-iteration tightness construction $G'_n$), Lemmas 1–2, Hall's Marriage Theorem (Theorem 1), and a timed `Cslib.Algorithms.Lean.TimeM ℕ` array implementation proving the $O(n^3)$ time bound (Theorem 2, bounded explicitly by $7n^3$ ticks).
- **Section 3 (Balanced Hypergraphs & Hypergraph Game)**: hypergraph incidence graphs, strong paths and cycles, balanced hypergraphs, Berge's Bicoloring Theorem, Berge's strong edge-coloring theorem, vertex duplication, LP duality via `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`, Theorem 3 (Berge–Las Vergnas characterization of balanced hypergraphs), the hypergraph game $\mathcal{G}(H', v_0)$, hypergraph assignments $(R, \sigma)$, sharply repaired Lemma 3 (with counterexample to the literal wording omitting $v_{k+1} \in R$), Propositions 5–6, and Theorem 4.
- **Open Question 1 (`q1`, `main.tex:328-329`)**: asks whether there is a combinatorial algorithm to compute an assignment for $(H', v_0)$; this is an open research question rather than a claimed theorem.

Upstream declarations reused directly:
- `Mathlib.Combinatorics.SimpleGraph.Bipartite` (`SimpleGraph.IsBipartiteWith`) and `Mathlib.Combinatorics.SimpleGraph.Matching` (`SimpleGraph.Subgraph.IsMatching`).
- `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ` cost monad for the $O(n^3)$ algorithm in `RunningTime.lean`).
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` (`exists_isGreatest_isLeast_dotProduct_of_nonneg` for rational LP strong duality in the proof of Theorem 3 in `BergeLasVergnas.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2211.00711/Defs.lean` | Neighborhoods `graphNeighborSet`, augmented graph `augGraph`, path game `𝒢(G', v₀)`, and `GraphAssignment`. |
| `Papers/arxiv-2211.00711/GraphGame.lean` | Propositions 1 and 2 (`prop1`, `prop2`). |
| `Papers/arxiv-2211.00711/Algorithm.lean` | Algorithm 1 (`algoTrace`), invariant `AlgoInv`, Lemma 1 (`lem1`), and Proposition 3 (`prop3`). |
| `Papers/arxiv-2211.00711/RunningTime.lean` | Lemma 2 (`lem2`), Proposition 4 upper bound (`prop4_upper`), `TimeM ℕ` array implementation (`computeAssignmentTimed`), Theorem 2 (`thm2`), Theorem 1 (`thm1`), and `player1Winning_iff_exists_matching`. |
| `Papers/arxiv-2211.00711/Tightness.lean` | Tightness family `G'_n` (`prop4_tight`) and combined Proposition 4 (`prop4`). |
| `Papers/arxiv-2211.00711/BalancedHypergraph.lean` | Strong paths/cycles, `IsBalanced`, `Covers`/`Splits`, matchings/transversals, weak duality, `complementary_slackness`, and Berge's Bicoloring Theorem (`exists_bicoloring_of_isBalanced`). |
| `Papers/arxiv-2211.00711/BergeLasVergnas.lean` | Strong edge coloring, vertex duplication, LP duality (`matchingNum_eq_transversalNum_of_isBalanced`), and Theorem 3 (`thm3`). |
| `Papers/arxiv-2211.00711/HypergraphGame.lean` | Augmented hypergraph `augHyperGraph`, strong-path game `𝒢(H', v₀)`, `HyperAssignment`, and Lemma 3 (`lem3`, `lem3_dual`). |
| `Papers/arxiv-2211.00711/HypergraphMatching.lean` | Propositions 5 and 6 (`prop5`, `prop6`) and Theorem 4 (`thm4`). |
| `Papers/arxiv-2211.00711/Witnesses.lean` | Literal Lemma 3 counterexample (`lem3_literal_counterexample`) and non-degenerate joint-hypothesis non-vacuity witnesses for Sections 2 and 3 (`section2_matching_nonvacuity`, `section3_both_regimes_nonvacuity`). |
| `Papers/arxiv-2211.00711.lean` | Package re-export umbrella. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2211_00711.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`thm1`, L55–56) | `thm1`, `player1Winning_iff_exists_matching` | Hall's Marriage Theorem via Algorithm 1 and Proposition 2 |
| Proposition 1 (`prop1`, L74–79) | `prop1_player1`, `prop1_player2`, `prop1` | Winning strategies from `GraphAssignment` |
| Proposition 2 (`prop2`, L91–96) | `prop2_matching`, `prop2_obstruction`, `prop2` | Matching or Hall obstruction from `GraphAssignment` |
| Theorem 2 (`thm2`, L111–112) | `computeAssignmentTimed`, `thm2` | Certified `TimeM ℕ` array implementation (`≤ 7n³` ticks) |
| Algorithm 1 (`algo1`, L135–157) | `AlgoState`, `algoStepWithEvent`, `algoTrace` | Exact operational trace parameterized by `ChoiceRule` |
| Lemma 1 (`lem1`, L171–178) | `lem1` | Loop invariants (1)–(3) at step `s` |
| Proposition 3 (`prop3`, L202–203) | `prop3` | Returned `(R, σ)` is a `GraphAssignment` |
| Lemma 2 (`lem2`, L219–220) | `lem2` | Per-vertex event bound `|S_v| ≤ 2n` |
| Proposition 4 (`prop4`, L230–236) | `prop4_upper`, `prop4_tight`, `prop4` | `≤ 2n²` iterations upper bound and `n² + 1` tightness family |
| Theorem 3 (`thm3`, L256–257) | `matchingNum_eq_transversalNum_of_isBalanced`, `thm3` | Berge–Las Vergnas characterization (nonempty-hyperedge partial subhypergraphs, where `τ` is well-defined) |
| Lemma 3 (`lem3`, L278–279) | `lem3`, `lem3_dual`, `lem3_literal_counterexample` | Repaired with `v_{k+1} ∈ A.R` and `N_{H'}(e_k)`; see Formalization Notes |
| Proposition 5 (`prop5`, L291–296) | `prop5_player1`, `prop5_player2`, `prop5` | Winning strategies from `HyperAssignment` |
| Theorem 4 (`thm4`, L308–309) | `thm4` | Balanced hypergraph matching covering `U` iff Player 2 wins `𝒢(H', v₀)` |
| Proposition 6 (`prop6`, L313–318) | `prop6_matching`, `prop6_no_matching`, `prop6` | Construction of `HyperAssignment` via Theorem 3 and complementary slackness |
| Question 1 (`q1`, L328–329) | — | Open problem (not a theorem) |

## Formalization Notes

- **Lemma 3 (`main.tex:278-279`, `arXiv:2211.00711`)**: The literal statement of Lemma 3 assumes `v_{k+1} ∈ N_H(e_k) - {v_k}` and `σ(v_{k+1}) ≠ ⊥`, without stating `v_{k+1} ∈ R` (and writing `N_H(e_k)` in place of `N_{H'}(e_k)`, which is needed for the `k = 0` step where `e_0 ∈ E' \ E`). Without `v_{k+1} ∈ R`, condition `(C₁)` does not constrain `σ(v_{k+1})`, and the conclusion fails: `Papers.arxiv_2211_00711.lem3_literal_counterexample` constructs a 7-vertex, 4-hyperedge balanced tree hypergraph `H` with independent transversal `U`, a valid assignment `A = (R, σ)` with `σ(v₀) = ⊥` (which even satisfies `H'.Adj v e` whenever `σ(v) = some e` for all `v ∈ V'`), a compatible play `P` with `k = 4`, and a vertex `v₅ ∈ N_H(e₄) \ {v₄}` (`v₅ ∉ R`) with `σ(v₅) = some f_x` such that `P v₅ f_x` is not a strong path in `H'` (the hyperedge `f_x` creates a chord to `v₁`). In the proof of Proposition 5 (`main.tex:302`), the author explicitly obtains `v ∈ R` from `(C₂)` before applying Lemma 3. Adding the hypotheses `v_{k+1} ∈ A.R` and `H'.Adj e_k v_{k+1}` yields the sharply repaired `Papers.arxiv_2211_00711.lem3` (together with its odd-parity companion `Papers.arxiv_2211_00711.lem3_dual`), from which Propositions 5 and 6 and Theorem 4 follow unconditionally with no additional hypotheses.
