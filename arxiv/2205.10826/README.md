# Two Disjoint Cycles in Digraphs (`arXiv:2205.10826`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikołaj Lewandowski, Joanna Polcyn, and Christian Reiher,
*Two disjoint cycles in digraphs* (`arXiv:2205.10826`, *Journal of Graph Theory*, 2023).

## Formalization Notes

Every numbered definition, lemma, fact, claim, and theorem in `arXiv:2205.10826` (Definitions 1.2
and 1.3, Lemma 2.1, Fact 2.2, Claims 3.1–3.9, and Theorem 1.4) holds as stated and is formalized
without modification under standard Lean axioms.

### 1. Introductory Motivating Example (Section 1, `main.tex`, lines 242–244)

- **Source text (`arXiv:2205.10826`, `main.tex:242-244`)**:
  In the informal motivating sentence preceding Definition 1.2, the paper remarks:
  *"For instance, our main result shows that degree sequences of the form
  $(1, 3, 3, 3, 4, 4, \dots)$ do not force $2$ disjoint cycles, but sequences of the form
  $(1, 3, 3, 3, 5, \dots)$ do."*
- **Formalization note**:
  For $(r, s) = (1, 2)$, the critical index in Definition 1.3(b) is $2s - r + 2 = 5$, and the
  extremal construction in Figure 3.2 (`main.tex:399-400`) has $s - r + 3 = 4$ entries equal to
  $s + 1 = 3$ rather than $3$ entries equal to $3$. Consequently, any nondecreasing sequence of
  the form $(1, 3, 3, 3, 4, \dots, 4)$ ($n \ge 5$, with three $3$s) satisfies $d_1 = 1 \ge 1$,
  $d_2 = 3 \ge 3$, and $d_5 = 4 \ne 3$, so it is $(1, 2)$-large and *does* force two
  vertex-disjoint directed cycles by Theorem 1.4
  (`Papers.arxiv_2205_10826.isRSLarge_introThreeThrees`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introThreeThrees`, and the concrete
  length-$6$ witness
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introThreeThrees_witness`).
- **Amended family**:
  With four entries equal to $3$, every nondecreasing sequence $(1, 3, 3, 3, 3, 4, \dots, 4)$
  ($n \ge 5$) has $d_5 = 3 = s + 1$ and $d_j = 4 < j$ for all $j \in [6, n]$, so it is not large and
  does *not* force two vertex-disjoint directed cycles
  (`Papers.arxiv_2205_10826.not_forcesDisjointCycles_two_introFourThrees` and
  `Papers.arxiv_2205_10826.not_forcesDisjointCycles_two_introFourThrees_witness`), whereas
  $(1, 3, 3, 3, 5, \dots)$ ($n \ge 5$, nondecreasing;
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introFive`) and $(1, 3, 3, 3, 3, 6, \dots)$
  ($n \ge 6$, nondecreasing;
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introFourThreesSix`) are $(1, 2)$-large and
  force two vertex-disjoint directed cycles.

## Source & Attribution

- **Title**: *Two disjoint cycles in digraphs*
- **Author(s)**: Mikołaj Lewandowski, Joanna Polcyn, Christian Reiher
- **Copyright**: Copyright © 2023 Mikołaj Lewandowski, Joanna Polcyn, Christian Reiher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10826 (`arXiv:2205.10826v2`); DOI: https://doi.org/10.1002/jgt.22972; *Journal of Graph Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2205_10826/` live in `namespace Papers.arxiv_2205_10826`, use
canonical `Digraph` carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or
megatheorems:

- **Bermond–Thomassen conjecture (Conjecture 1.1)**: represented via the canonical open-conjecture
  predicates `Digraph.BermondThomassenConjecture` and `Digraph.BermondThomassenConjectureAt` from
  `PaperLib.Combinatorics.Digraph.BermondThomassen`, proved equivalent to the paper's
  outdegree-sequence formulation across all finite digraphs (including digraphs with self-loops).
- **Definitions 1.2 and 1.3**: the cycle-forcing relation `ForcesDisjointCycles d k`
  (`(d₁, …, dₙ) → k`) on sorted outdegree sequences and the `(r, s)`-largeness / largeness
  predicates `IsRSLarge` and `IsLarge`.
- **Section 2 preliminaries**: Lemma 2.1 (`forcesDisjointCycles_one_iff`, characterizing
  `(d₁, …, dₙ) → 1`) and Fact 2.2 (`IsRSLarge.deleteTerm`, preservation of `(r, s)`-largeness
  under single-term deletion when `dₙ < n`).
- **Section 3 extremal constructions and minimal-counterexample proof of Theorem 1.4**:
  explicit digraph constructions for Figures 3.1 and 3.2 proving necessity of largeness, the
  arc-contraction reduction (Figure 3.3) and structural Claims 3.1–3.9 on minimal counterexamples
  (Figures 3.4–3.6) proving sufficiency, Theorem 1.4 (`forcesDisjointCycles_two_iff_isLarge`), and
  the `k = 2` Bermond–Thomassen corollaries (`bermondThomassenConjectureAt_two`,
  `hasCyclePacking_two_of_three_le_minOutDegree`, and `cyclePackingThreshold_two`).

## Module Map

- `Papers/arxiv_2205_10826/Defs.lean`: domination, 2-cycles, `ForcesDisjointCycles`, equivalence
  with `Digraph.BermondThomassenConjecture`, `IsRSLarge`/`IsLarge`, `transitiveTournament`,
  Lemma 2.1, and Fact 2.2.
- `Papers/arxiv_2205_10826/ExtremalConstructions.lean`: Figure 3.1 (`loopedStarTournament`),
  Figure 3.2 (`thresholdExtremalDigraph`), necessity of largeness
  (`isLarge_of_forcesDisjointCycles_two`), and introductory degree-sequence benchmarks.
- `Papers/arxiv_2205_10826/ArcContraction.lean`: minimal-counterexample setup, Claim 3.1 and
  degree-equality properties `(i)`–`(iv)`, Claims 3.2–3.3, Figure 3.3 (`contractArc`) and
  Claim 3.4, Claim 3.5, and Claim 3.6.
- `Papers/arxiv_2205_10826/MainTheorem.lean`: Figures 3.4–3.6, Claims 3.7–3.9, induced-cycle
  chordlessness, final contradiction, Theorem 1.4 (`forcesDisjointCycles_two_iff_isLarge`), and
  the `k = 2` Bermond–Thomassen corollaries.
- `Papers/arxiv_2205_10826.lean`: top-level umbrella module re-exporting the formalization.
