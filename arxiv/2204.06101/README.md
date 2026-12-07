# Formalization of *The Dirac–Goodman–Pollack Conjecture* (`arXiv:2204.06101`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Adrian Dumitrescu's paper *"The Dirac–Goodman–Pollack Conjecture"* (`arXiv:2204.06101v3`, 2022; *Discrete & Computational Geometry*, 2023), isolated inside `namespace Papers.arxiv_2204_06101` and built on canonical `Mathlib` and `PaperLib` carriers.

## Formalization Notes

1. **Triple-point count in the regular $n$-gon deltoid arrangement (`a.tex`, Section 4, line 774; `arXiv:2204.06101v3`)**:
   - **Note**: In Section 4 (*Upper bound questions and concluding remarks*, discussion of Theorem 10), the number of triple points in the regular $n$-gon deltoid arrangement ($n \ge 4$ even) is written as $1 + \lceil n(n - 3) / 6 \rceil$, alongside $t_2 = n - 3 + \delta(n)$ double points where $\delta(n) = 0$ if $3 \mid n$ and $\delta(n) = 2$ otherwise. Because every pair of the $n$ non-parallel lines intersects uniquely and every vertex has multiplicity $2$ or $3$, double counting line pairs gives $t_2 + 3 t_3 = \binom{n}{2}$. When $3 \nmid n$ (i.e., $n \equiv 2, 4 \pmod 6$), $\frac{n(n-3)}{6}$ leaves remainder $\frac{4}{6}$, so replacing $\lfloor n(n-3)/6 \rfloor$ with $\lceil n(n-3)/6 \rceil$ overcounts $t_3$ by $1$ and violates $t_2 + 3 t_3 = \binom{n}{2}$.
   - **Counterexample**: For $n = 4$ (even, $3 \nmid 4$), $\binom{4}{2} = 6$ and $t_2 = 4 - 3 + 2 = 3$, forcing $t_3 = 1$, whereas $1 + \lceil 4(4 - 3) / 6 \rceil = 2$. This is proved directly on `deltoidArrangement 4` in `Papers.arxiv_2204_06101.deltoidArrangement_four_triple_count_ne_ceil` ([DeltoidConstruction.lean](Papers/arxiv_2204_06101/DeltoidConstruction.lean)).
   - **Formalized statement**: For every even $n \ge 4$, the exact number of triple points is $1 + \lfloor n(n - 3) / 6 \rfloor$, proved in `Papers.arxiv_2204_06101.deltoidArrangement_theorem` ([DeltoidConstruction.lean](Papers/arxiv_2204_06101/DeltoidConstruction.lean)).

## Source & Attribution

- **Title**: *The Dirac–Goodman–Pollack Conjecture*
- **Author(s)**: Adrian Dumitrescu
- **Copyright**: Copyright © 2022 Adrian Dumitrescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06101v3 (`arXiv:2204.06101v3`, 2022); published in *Discrete & Computational Geometry* (2023), DOI: https://doi.org/10.1007/s00454-023-00487-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Dual Szemerédi–Trotter bound (`dual_szemeredi_trotter`, Lemma 2)**: For every Euclidean arrangement of $n$ pseudolines and every $5 \le k \le n - 1$, the number of $k$-rich crossing points is at most $5 \frac{n}{k} + \frac{125}{2} \frac{n^2}{k^3}$, derived via Székely's auxiliary graph and the $1/64$ Crossing Lemma (`SimpleGraph.div_le_topologicalCrossingNumber`).
- **Dirac–Goodman–Pollack conjecture (`dirac_goodman_pollack_bound`, `dirac_goodman_pollack_sequence_bound`, Theorem 8 / Conjecture 2 / Statement $\mathrm{B}'$)**: Every nontrivial Euclidean arrangement of $n$ pseudolines has a pseudoline incident to at least $\frac{1}{4092} n$ crossing points, and every nontrivial allowable $n$-sequence has a local sequence of half-period at least $\frac{1}{4092} n$.
- **Headline sharp constant ($c = 1/845$) and $k \ge 8$ dual Szemerédi–Trotter bound (`ackerman_crossing_lemma`, `dual_szemeredi_trotter_sharp`, `dirac_goodman_pollack_sharp_845`, `dirac_goodman_pollack_sequence_sharp_845`, Lemma 1, Lemma 2, Theorem 8, & Statement $\mathrm{B}'$)**: Derived via greedy $5$-crossing edge deletion and Bernoulli vertex sampling (`PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber`) from the linear crossing and $4$-planar edge bounds of Pach–Radoičić–Tardos–Tóth (*Discrete & Computational Geometry* **36**(4), 2006, 527–552, Corollary 1.2) and Ackerman (*Computational Geometry: Theory and Applications* **85**, 2019, article 101574, Theorem 1) in `PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean`.
- **Bounded-multiplicity extension (`dirac_goodman_pollack_extension`, `dirac_goodman_pollack_sequence_extension`, Theorem 9)**: For every $0 < \delta < 1$, there exist constants $c_1, c_2 > 0$ and $N_0 \in \mathbb{N}$ such that for every arrangement of $n \ge N_0$ pseudolines in which every crossing involves at most $\delta n$ pseudolines (and similarly for allowable $n$-sequences), at least $c_1 n$ pseudolines each have at least $c_2 n$ crossing points.
- **Deltoid upper-bound construction (`deltoidLine_concurrent_iff`, `deltoidArrangement_theorem`, Lemma 3 & Theorem 10)**: Characterization of concurrency for unit-circle deltoid envelope lines $\ell(\theta)$ ($\alpha + \beta + \gamma \equiv 0 \pmod{2\pi}$ for pairwise distinct angles), and construction for every even $n \ge 4$ of an $n$-line arrangement with maximum vertex multiplicity at most $3$ and at most $\frac{1}{2} n + 1$ vertices on each line, together with exact double- and triple-point counts.
- **Background literature citations**: The classical theorems cited without proof in Sections 1 and 3 for historical context (Theorems 1–7 and 11: Sylvester–Gallai, Erdős, Kelly–Moser, de Bruijn–Erdős, Beck, and Szemerédi–Trotter) are outside the scope of this formalization, except for the dual incidence de Bruijn–Erdős bound imported from `PaperLib`.

## Axioms

All results in `AllowableSequences.lean`, `PseudolineArrangements.lean`, `SweepEquivalence.lean`, and `DeltoidConstruction.lean`, together with `dual_szemeredi_trotter`, `dirac_goodman_pollack_bound`, `dirac_goodman_pollack_sequence_bound`, `dirac_goodman_pollack_extension`, and `dirac_goodman_pollack_sequence_extension`, depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The sharp $1/29$ Crossing Lemma and $c = 1/845$ headline theorems (`ackerman_crossing_lemma`, `dual_szemeredi_trotter_sharp`, `dirac_goodman_pollack_sharp_845`, `dirac_goodman_pollack_sequence_sharp_845`) additionally depend on two peer-reviewed published `@[megatheorem]` declarations in `PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean`:

- `PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_crossing_le` (Pach–Radoičić–Tardos–Tóth 2006, Corollary 1.2)
- `PaperLib.SimpleGraph.IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le` (Ackerman 2019, Theorem 1)

## Module Map

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [AllowableSequences.lean](Papers/arxiv_2204_06101/AllowableSequences.lean) | Sections 2–3 | `IsAllowableStep`, `IsAllowableSequence`, `halfPeriod`, `localSequence`, `localHalfPeriod`, `exists_unique_switch`, `workedFiveSequence`, `singleHeavyLineSequence` |
| [PseudolineArrangements.lean](Papers/arxiv_2204_06101/PseudolineArrangements.lean) | Sections 2–3 | `pseudolineGraph`, `pseudolineFamily`, `IsEuclideanPseudolineArrangement`, `IsNontrivialEuclideanArrangement`, `multiplicity_le_ncard_vertices_inter` (Observation 1) |
| [SweepEquivalence.lean](Papers/arxiv_2204_06101/SweepEquivalence.lean) | Section 2 | `wiringDiagram`, `isEuclideanPseudolineArrangement_wiringDiagram`, `ncard_vertices_inter_wiringDiagram`, `dirac_goodman_pollack_sequence_of_pseudoline` |
| [DualSzemerediTrotter.lean](Papers/arxiv_2204_06101/DualSzemerediTrotter.lean) | Section 3 | `richVertices`, `richVertexCount`, `richnessGraph`, `richnessGraph_topologicalCrossingNumber_le`, `dual_szemeredi_trotter`, `ackerman_crossing_lemma`, `dual_szemeredi_trotter_sharp` |
| [DiracGoodmanPollack.lean](Papers/arxiv_2204_06101/DiracGoodmanPollack.lean) | Sections 1–3 | `dyadic_high_multiplicity_switches_le`, `dirac_goodman_pollack_bound`, `dirac_goodman_pollack_sequence_bound`, `dirac_goodman_pollack_sharp_845`, `dirac_goodman_pollack_extension`, `dirac_goodman_pollack_sequence_extension` |
| [DeltoidConstruction.lean](Papers/arxiv_2204_06101/DeltoidConstruction.lean) | Section 4 | `deltoidLine`, `deltoidLine_concurrent_iff` (Lemma 3), `deltoidArrangement`, `deltoidArrangement_theorem` (Theorem 10), `deltoidArrangement_four_triple_count_ne_ceil` |
