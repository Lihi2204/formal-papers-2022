# A Note on Hamiltonian Cycles in $4$-Tough $(P_2 \cup kP_1)$-Free Graphs (`arXiv:2202.06192v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lingjuan Shi and Songling Shan, *"A note on hamiltonian cycles in $4$-tough
$(P_2\cup kP_1)$-free graphs"* (`arXiv:2202.06192v1`, 2022).

## Formalization Notes

Source paper: Lingjuan Shi and Songling Shan, *"A note on hamiltonian cycles in $4$-tough
$(P_2\cup kP_1)$-free graphs"*, `arXiv:2202.06192v1` (2022),
`Hamiltonian_cycles_P2kP1_021122.tex`.

### 1. Introductory Connectivity Remark for Non-Integer Toughness (`Section 1, L107 & L136`)

- **Compiled source statement** (`Hamiltonian_cycles_P2kP1_021122.tex`, Section 1, L107, repeated at
  L136, under the standing convention that $t$ is a nonnegative real number at L91–92):
  > *"It is not difficult to see that a non-complete $t$-tough graph is $2\lceil t\rceil$-connected."*
- **Note**: For non-integer thresholds $t > 0$, a non-complete $t$-tough graph need
  not be $2\lceil t\rceil$-connected; the sharp connectivity bound places the ceiling outside the
  factor of $2$, namely $\lceil 2t \rceil$-connected (Chvátal, *Discrete Math.* 5, 1973, 215–228).
  For example, at $t = 1/2 \ge 0$, the three-vertex path $P_3$ (`SimpleGraph.pathGraph 3`) is
  non-complete and $(1/2)$-tough (its sole disconnecting cutset removes the midpoint, leaving two
  components with $|S| / c(P_3 - S) = 1 / 2$), yet $P_3$ is $1$-connected and not
  $2\lceil 1/2 \rceil = 2$-connected.
- **Formalized counterexample and adjusted formulation**:
  - Counterexample on `SimpleGraph (Fin 3)`:
    `Papers.arxiv_2202_06192.not_isVertexConnected_two_mul_ceil_pathGraph_three` in
    `Papers/arxiv_2202_06192/Defs.lean`.
  - Sharp general bound (`⌈2 * t⌉₊`-connectedness):
    `Papers.arxiv_2202_06192.isVertexConnected_ceil_two_mul_of_isTough` in
    `Papers/arxiv_2202_06192/Defs.lean` (from `SimpleGraph.IsTough.isVertexConnected_ceil_two_mul`).
  - Integer-toughness specialization (`2 * k`-connectedness for $t = k \in \mathbb{N}$):
    `Papers.arxiv_2202_06192.isVertexConnected_two_mul_of_isTough_nat` in
    `Papers/arxiv_2202_06192/Defs.lean`. Because $\lceil 2k \rceil = 2\lceil k \rceil = 2k$ for
    every integer $k$, the deduction of Corollary 2 from Theorem 1
    at L136–141 and all numbered theorems, lemmas, corollaries, and claims of `arXiv:2202.06192v1`
    hold without modification.

## Source & Attribution

- **Title**: *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free graphs*
- **Author(s)**: Lingjuan Shi, Songling Shan
- **Copyright**: Copyright © 2022 Lingjuan Shi, Songling Shan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06192 (`arXiv:2202.06192v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary results, sharpness families, intermediate
longest-cycle claims (Claims 1–4), Lemma 4, Theorem 1, Corollary 2, and Conjecture 3 of
`arXiv:2202.06192v1` on canonical `SimpleGraph` carriers inside
`namespace Papers.arxiv_2202_06192`:

- **Main results**:
  - **Theorem 1** (,
    `Papers.arxiv_2202_06192.isHamiltonian_of_isTough_four_of_isVertexConnected_of_p2UnionKP1_free`):
    for every integer $k \ge 4$, every $4$-tough and $2k$-vertex-connected $(P_2 \cup kP_1)$-free
    finite simple graph is Hamiltonian.
  - **Corollary 2** (,
    `Papers.arxiv_2202_06192.isHamiltonian_of_isTough_of_p2UnionKP1_free`):
    for every integer $k \ge 4$, every $k$-tough $(P_2 \cup kP_1)$-free finite simple graph on at
    least three vertices is Hamiltonian.
- **Open conjectures**: Open conjectures discussed or proposed in Section 1 are formalized as `Prop`
  definitions rather than axioms: Chvátal's toughness conjecture
  (`SimpleGraph.ChvatalToughnessConjecture`) and Conjecture 3
  (`Papers.arxiv_2202_06192.ShiShanConjecture`).
- **Source discrepancies**: see `## Formalization Notes` for the fractional-$t$ connectivity
  threshold note in Section 1 prose ($\lceil 2t \rceil$-connectedness vs. $2\lceil t\rceil$ at
  $t = 1/2$ on $P_3$).

## Module Map

- `Papers/arxiv_2202_06192.lean`: top-level umbrella module re-exporting the formalization.
- `Papers/arxiv_2202_06192/Defs.lean`: Section 1 subgraph neighborhoods, induced $H$-freeness,
  $aP_b$ and $P_2 \cup kP_1$, toughness-connectivity preliminaries, the $k = 1$ Dirac case, the
  $(k + 1)P_1$-free Chvátal–Erdős formulation, the $K_{n-1, n}$ non-Hamiltonian sharpness family,
  Conjecture 3 (`ShiShanConjecture`), and Lemma 4 (`isHamiltonian_of_bauer_lemma`).
- `Papers/arxiv_2202_06192/CycleSegments.lean`: Section 2 oriented cycle segments ($x^+$, $x^-$,
  $u \overset{\rightharpoonup}{C} v$, $u \overset{\leftharpoonup}{C} v$), path concatenation across
  an edge, cycle-segment partition identities, and chord-detour cycle-extension surgeries.
- `Papers/arxiv_2202_06192/LongestCycleClaims.lean`: longest-cycle existence, connectivity
  attachment lower bound $t \ge 2k$, Claim 1 (`claim1_neighbors_nonconsecutive_and_succ_indep`),
  Claim 2 (`claim2_trivial_components`), and Claim 3 (`claim3_cycle_length_ge_four_fifths`).
- `Papers/arxiv_2202_06192/ClockwiseAttachment.lean`: clockwise enumeration $x_1, \dots, x_t$ of
  $N_C(x)$, WLOG arc-length normalization $|V(x_1 \overset{\rightharpoonup}{C} x_{k+1})| \le
  |V(x_{k+1} \overset{\rightharpoonup}{C} x_1)|$, and the cycle subsets $X$ and $Y$.
- `Papers/arxiv_2202_06192/MainTheorem.lean`: Claim 4
  (`claim4_no_edges_evenSetY_succSetX_and_isIndepSet`), Theorem 1, Corollary 2, Conjecture 3
  implications, and the non-complete split-graph witness family $K_{k(k+1)} \vee \overline{K_{k+1}}$.

Reusable graph-toughness foundations developed in `PaperLib`:

- `PaperLib/Combinatorics/SimpleGraph/Toughness/Basic.lean`: `SimpleGraph.IsTough`,
  `SimpleGraph.toughness`, `SimpleGraph.ChvatalToughnessConjecture`, modular cycle arcs, cyclic
  successors, `1`-toughness of Hamiltonian graphs, Chvátal's $\lceil 2t \rceil$-connectivity bound,
  and independent-set order bounds.
- `PaperLib/Combinatorics/SimpleGraph/Toughness/ChvatalErdos.lean`: longest-cycle attachment
  successor independence, the Chvátal–Erdős theorem (1972), and toughness evaluations on canonical
  witnesses (`cycleGraph`, $K_{m, m+1}$, `pathGraph 3`, and `chvatalSevenGraph`).
- `PaperLib/Combinatorics/SimpleGraph/Toughness/MinDegreeHamiltonian.lean`: unconditional
  structural/base-case theorems, sharpness counterexamples, and the Bauer–Broersma–van den
  Heuvel–Veldman minimum-degree Hamiltonicity pillar (1995).
