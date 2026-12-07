# Connecting Arrow's Theorem, Voting Theory, and the Traveling Salesperson Problem (`arXiv:2204.13230`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Donald Saari's *Connecting Arrow's Theorem, Voting Theory, and the Traveling Salesperson Problem* (`arXiv:2204.13230`), covering every compiled definition, construction, example, proposition, theorem, corollary, and proof in `main.tex` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Connecting Arrow's Theorem, voting theory, and the traveling salesperson problem*
- **Author(s)**: Donald Saari
- **Copyright**: Copyright © 2022 Donald Saari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13230 (`arXiv:2204.13230v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly over Mathlib `EuclideanSpace ℝ (OrderedPair n)`, `EuclideanSpace ℝ (SymEdge n)`, `Submodule.starProjection`, `Module.Basis`, `Equiv.Perm (Fin n)`, and `SimpleGraph.Walk.IsHamiltonianCycle` on `(⊤ : SimpleGraph (Fin n))`, with all declarations strictly inside `namespace Papers.arxiv_2204_13230`.
- **Errata & scope clarifications**: During formalization, the converse claims of Theorem  (`main.tex`, lines 242–244) and the Section 5 (`main.tex`, lines 813–819) proof theme were shown to hold sharply for $n \in \{3, 4\}$ (with a uniqueness condition at $n = 4$ under Kemeny ties) and to fail for all $n \ge 5$, with explicit verified voter-profile counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes). In Section 3.2 (`main.tex`, line 723), the negative-arc property for $\mathcal{G}^n_{S, \mathrm{cyclic}}$ holds unconditionally as `≤ 0` (`exists_symEntry_symCyclicProj_nonpos`) and strictly `< 0` whenever the vertex has a nonzero incident cyclic edge (`exists_symEntry_symCyclicProj_neg`).

## Module Map

| Module | Lines | Mathematical Scope |
| :--- | :---: | :--- |
| [`Papers/arxiv_2204_13230.lean`](Papers/arxiv_2204_13230/) | 69 | Top-level umbrella importing all 11 paper modules |
| [`CommonSpace.lean`](Papers/arxiv_2204_13230/CommonSpace.lean) | 1,419 | Space $\mathbb{R}_A^{\binom{n}{2}}$, $\mathbb{ST}_A^n \oplus \mathbb{C}_A^n$, three-cycle basis, vertex-sum projection formula, and Section 5 ranking theorems ($n = 3, 4$) |
| [`VotingBorda.lean`](Papers/arxiv_2204_13230/VotingBorda.lean) | 756 | Voter profiles, pairwise tallies, McGarvey realizability, Borda–$\mathbb{ST}_A^n$ equivalence, and 70-voter introductory example |
| [`AsymmetricTSP.lean`](Papers/arxiv_2204_13230/AsymmetricTSP.lean) | 939 | Asymmetric TSP closed-path independence, cyclic projection reduction, subcycle exclusion, and $\mathcal{G}^6_A$ global optimality ($[-10, 10]$) |
| [`SymmetricTSP.lean`](Papers/arxiv_2204_13230/SymmetricTSP.lean) | 1,486 | Symmetric space $\mathbb{R}_S^{\binom{n}{2}}$, $T(\mathcal{G}^n_S)$ cycle average, $\mathbb{V}_S^n \oplus \mathbb{C}_S^n$, $n$-arc lower bound, and $\mathcal{G}^6_S$ global optimality ($13$) |
| [`KemenyBorda.lean`](Papers/arxiv_2204_13230/KemenyBorda.lean) | 907 | Kemeny sign vectors, closest-point equivalence, unconditional Kemeny/Condorcet vs Borda inequalities, and sharp $n = 3, 4$ converses |
| [`KemenyCounterexamples.lean`](Papers/arxiv_2204_13230/KemenyCounterexamples.lean) | 709 | Concrete $n = 5$ and general $n \ge 5$ counterexamples to  and Section 5 (`L813–819`), plus $n = 4$ tie witness |
| [`Dodgson.lean`](Papers/arxiv_2204_13230/Dodgson.lean) | 579 | Dodgson single-winner & committee Euclidean projections and 6-dimensional / 8-orthant structure of the $n = 4$ Condorcet cone |
| [`RatliffWinner.lean`](Papers/arxiv_2204_13230/RatliffWinner.lean) | 823 | Ratliff's paradox Part 1: unique Dodgson winner at any prescribed Kemeny rank $r \in \mathrm{Fin}\ n$ ($n \ge 4$) |
| [`RatliffCommittee.lean`](Papers/arxiv_2204_13230/RatliffCommittee.lean) | 658 | Ratliff's paradox Part 2: disjoint unique Dodgson committees of sizes $s$ and $k$ ($2 \le k$, $1 \le s < n - k$, $k \ne s$) |
| [`Arrow.lean`](Papers/arxiv_2204_13230/Arrow.lean) | 903 | Footnote 1 pairwise rule & plurality counterexample, Arrow's Impossibility Theorem ($3 \le n$, $1 \le N$), positive theorem on $\mathbb{ST}_A^n$, and Section 4 IIIA |
| [`PositionalBorda.lean`](Papers/arxiv_2204_13230/PositionalBorda.lean) | 1,257 | Second-difference criterion and Theorem 8 uniqueness of the Borda Count among positional voting methods on $\mathbb{ST}_A^n$ ($3 \le n$) |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Item | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 1.1, Footnote 1 (`L46–47`) | IIA iff independent pairwise rule; plurality fails IIA | `satisfiesIIA_iff_exists_pairRule`, `plurality_not_satisfiesIIA` |
| Sec. 1.1 (`L47–57`, , ) | 70-voter example, $d_{i, j}$, Arrow's Theorem ($n \ge 3$, $N \ge 1$) | `introProfile70`, `pairTally_introProfile70`, `arrow_impossibility` |
| Sec. 1.2 (`L58–121`, Fig. 1) | Asymmetric graph $\mathcal{G}^6_A$, illustrative tour `-2` / `+2` | `fig1AsymGraph`, `asymWalkLength_fig1IllustrativeTour` |
| Sec. 1.3 (`L123–141`, , ) | Space $\mathbb{R}_A^{\binom{n}{2}}$, $\mathbb{ST}_A^n$, $\dim = n - 1$ | `AsymPairSpace`, `IsStronglyTransitive`, `stronglyTransitiveSubspace`, `finrank_stronglyTransitiveSubspace` |
| Sec. 1.3 (`L143–165`, , , ) | Three-cycle basis of $\mathbb{C}_A^n$, $\dim = \binom{n - 1}{2}$, hybrid decomposition, non-subspace sum | `threeCycleBasis`, `finrank_cyclicSubspace`, `existsUnique_stronglyTransitive_add_cyclic`, `stProj_ne_zero_and_cyclicProj_ne_zero_of_transitive`, `not_isTransitivePairVec_nonSubspaceSum` |
| Sec. 1.3 (`L167`, ), Sec. 5 (`L800–852`) | Condorcet winner over loser in `stProj`; $n = 3, 4$ transitive converse | `asymEntry_stProj_pos_of_condorcet`, `asymEntry_pos_of_stProj_top_bot_fin3`, `asymEntry_pos_of_stProj_top_bot_fin4` |
| Sec. 2 (`L181–186`) | Dodgson projection, $n = 4$ 6D Condorcet cone & 8 orthants with cycles | `IsDodgsonWinner`, `ball_subset_condorcetWinner4`, `condorcetOrthant4_injective`, `condorcetCyclicWitness4_spec` |
| Sec. 2 (`L198–204`, ) | Ratliff paradoxes (Dodgson winner vs Kemeny rank; disjoint committees) | `ratliff_winner_paradox_part1`, `ratliff_committee_paradox`, `ratliff_winner_not_mem_committee` |
| Sec. 2.1 (`L214–236`, , , ) | Vertex sum $\mathcal{S}_A$, projection formula, Borda–$\mathbb{ST}_A^n$ equivalence | `asymVertexSum`, `asymEntry_stProj`, `bordaScore_eq_avg_add_asymVertexSum`, `bordaScore_sub_eq_mul_stProj` |
| Sec. 2.1 (`L242–244`, ), Sec. 5 (`L813–819`) | Kemeny–Borda–Condorcet relations, sharp $n = 3, 4$ converses, $n \ge 5$ counterexamples | `bordaScore_kemenyBot_le_kemenyTop`, `bordaScore_condorcetLoser_lt_condorcetWinner`, `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin{3,4}`, `exists_counterexample_kemtoborda_ge_five`, `exists_counterexample_kemeny_tie_fin4` |
| Sec. 2.1 (`L250–253`) | Positive Arrow on $\mathbb{ST}_A^n$; Borda uniqueness among positional methods | `pairWeakOrder_satisfies_arrow_positive_on_st`, `bordaWeakOrder_satisfies_arrow_positive_on_st`, `positionalWeakOrder_arrow_iff_isPosBordaAffineWeights`, `positionalWeakOrder_iia_and_wp_iff_isPosBordaAffineWeights` |
| Sec. 3.1 (`L255–555`, Figs. 2–3, ) | Asymmetric TSP decomposition, open/closed walks, $\mathcal{G}^6_A$ tour bounds $[-10, 10]$ | `isStronglyTransitive_iff_forall_closed_asymWalkLength_eq_zero`, `asymWalkLength_eq_cyclicProj_add_stProj`, `cyclicProj_fig1AsymGraph_eq`, `isMaxAsymHamiltonianCycle_fig3LongestTour` |
| Sec. 3.2 (`L557–748`, Figs. 4–5, , ) | Symmetric TSP decomposition, $T(\mathcal{G}^n_S)$, negative arcs, $n$-arc lower bound, $\mathcal{G}^6_S$ min tour `13` | `mean_cycle_tour_eq_avgHamiltonianLength`, `symWalkLength_hamiltonianCycle_eq`, `exists_symEntry_symCyclicProj_nonpos`, `exists_symEntry_symCyclicProj_neg`, `avgHamiltonianLength_add_min_n_edges_le_symWalkLength`, `thirteen_le_symWalkLength_fig4SymGraph` |
| Sec. 4 (`L786–791`) | Intensity of IIA (IIIA) vectors, `introProfile70` values `(1, 5, 4)`, positive Arrow under IIIA | `iiiaBallotVec`, `iiiaProfileVec_eq_nsmul_stProj`, `asymEntry_iiiaProfileVec_introProfile70_values`, `bordaWeakOrder_satisfies_iiia_arrow_positive` |

## Verification

Verified with zero warnings under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2204_13230'
lake exe axioms --module 'Papers.arxiv_2204_13230'
```

## Formalization Notes

Recorded against Donald Saari, *Connecting Arrow's Theorem, Voting Theory, and the Traveling Salesperson Problem*, `arXiv:2204.13230` (`main.tex`). All counterexamples and sharp repairs cited below are formalized and verified under standard Lean axioms.

### 1. Converse Assertions in Theorem  and Section 5 (`L813–819`)

**Source location**: Section 2, Theorem  (`main.tex`, lines 242–244), and Section 5  (`main.tex`, lines 813–819).

**Compiled claims**:
1. Theorem  states for $n \ge 3$ that:
   - Kemeny's method ranks a Borda winner over the Borda loser (and conversely Borda Count ranks a Kemeny winner over the Kemeny bottom-ranked candidate); and
   - if pairwise majority comparisons define a transitive ranking, the Borda winner is ranked over the Borda loser.
2. Section 5 (`main.tex`, lines 813–819) outlines a five-step proof theme for $n \ge 4$ purporting to show that whenever $A_1$ and $A_n$ are top and bottom ranked in $\mathbf{d}^n_{A, \mathrm{st}}$ and $\mathbf{d}_A^n$ is transitive, $\mathbf{d}_A^n$ must satisfy $A_1 \succ A_n$.

**Mathematical discrepancies**:
1. **Failure of both converse claims for $n \ge 5$ (and of Section 5 `L813–819` for $n \ge 5$)**: Both converse claims in  (Kemeny ranking Borda winner over Borda loser, and transitive pairwise majorities ranking Borda winner over Borda loser) and the Section 5 top-over-bottom `stProj` claim fail for every $n \ge 5$, even when all Borda winners, Borda losers, pairwise comparisons, and Kemeny-optimal rankings are strict and unique. Specifically, Steps 2–4 of the Section 5 argument (`L815–818`) fail when $n \ge 5$ because an intermediate candidate $A_0$ can achieve large positive `stProj`-margin against $A_1$ ($d_{0,1} = 18n$) while $A_2$ beats $A_3, A_4$ strongly ($d_{2,3} = 13n$, $d_{2,4} = 11n$) and all remaining upper-triangular margins are $+1$, making $A_2$ the unique Borda winner and $A_1$ the unique Borda loser despite $0 < d_{1, 2}$ and unique Kemeny ranking $0 \succ 1 \succ \dots \succ n - 1$.
2. **Sharpness at $n = 4$ under Kemeny and Borda ties**: Even for $n = 4$ with non-constant Borda scores, if neither the Kemeny-optimal ranking is unique nor both the Borda winner and Borda loser are unique, a Kemeny-optimal ranking can still place a Borda loser strictly above a Borda winner (e.g., $d_{0, 2} = d_{1, 3} = 2$ and $0$ elsewhere gives Borda vertex sums $(2, 2, -2, -2)$ and optimal ranking `0 ≻ 2 ≻ 1 ≻ 3` ranking Borda loser `2` strictly above Borda winner `1`). Similarly, the converse statement *"the Borda Count ranks a Kemeny winner over the Kemeny bottom ranked candidate"* holds unconditionally as a weak inequality (`≤`), and strictly (`<`) when the Kemeny-optimal ranking is unique (or when Borda scores are non-constant with $n \ge 2$ on the extremal candidate comparisons; see `not_isBordaLoser_kemenyTop`, `not_isBordaWinner_kemenyBot`).

**Verified counterexamples (`Papers/arxiv_2204_13230/KemenyCounterexamples.lean`)**:
- `counterexampleProfile5`, `counterexampleProfile5_spec`, `exists_counterexample_kemtoborda_fin5`: concrete 5-candidate McGarvey-realized voter profile ($d_{0,1}=18$, $d_{2,3}=13$, $d_{2,4}=11$, and $d_{i,j}=1$ on all remaining $i < j$) with Borda vertex sums `(21, -15, 22, -14, -14)`, unique Borda winner `2`, unique Borda loser `1`, strictly transitive pairwise majorities (`0 < d_{i,j}` for all $i < j$), and unique Kemeny-optimal ranking `Equiv.refl (Fin 5)`, yet `0 < asymEntry (profilePairVec P) 1 2` and `ballotPrefers (Equiv.refl (Fin 5)) 1 2`.
- `counterexampleVecGeFive`, `exists_counterexample_kemtoborda_ge_five`, `exists_counterexample_stProj_top_bot_ge_five`: general family for every $n \ge 5$ ($d_{0,1}=18n$, $d_{2,3}=13n$, $d_{2,4}=11n$, and $d_{i,j}=1$ on remaining $i < j$) realizing finite voter profiles refuting both converse claims of  and the Section 5 (`L813–819`) claim for all $n \ge 5$.
- `counterexampleVecTie4`, `counterexampleTieBallot4`, `exists_counterexample_kemeny_tie_fin4`: concrete 4-candidate voter-profile witness with non-constant Borda scores (`[2, 2, -2, -2]`) where Kemeny-optimal `0 ≻ 2 ≻ 1 ≻ 3` places Borda loser `2` above Borda winner `1`.

**Verified sharp repairs (`Papers/arxiv_2204_13230/KemenyBorda.lean`)**:
- `bordaScore_kemenyBot_le_kemenyTop` (unconditional `≤` for all $n \ge 2$) and `bordaScore_kemenyBot_lt_kemenyTop_of_unique` (strict `<` when the Kemeny ranking is unique).
- `bordaScore_condorcetLoser_lt_condorcetWinner` (unconditional strict `<` for all $n \ge 2$).
- `asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin3`, `asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin4` (sharp $n = 3, 4$ transitive converses under non-constant Borda scores).
- `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin3` (sharp $n = 3$ Kemeny converse under non-constant Borda scores) and `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4` (sharp $n = 4$ Kemeny converse under non-constant Borda scores and either unique Kemeny optimality or unique Borda winner and loser).
