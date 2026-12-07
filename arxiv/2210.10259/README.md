# Hamilton Powers of Eulerian Digraphs (`arXiv:2210.10259`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, proofs, and
lower-bound construction in Enrico Celestino Colón and John Urschel, *"Hamilton Powers of Eulerian
Digraphs"* (`arXiv:2210.10259`).

## Formalization Notes

Source: Enrico Celestino Colón and John Urschel, *"Hamilton Powers of Eulerian Digraphs"*,
`arXiv:2210.10259` (`main.tex`). All formalizations and
counterexamples below are verified under standard Lean axioms.

### 1. Boundary Condition $n > 1$ in Theorem 1.1

- **Source location**: `main.tex`, lines 99–100, together with the definitions on lines 96 and 107 and the small-$n$ remark
  on line 153 (*"as $G^{n-1}$ is always Hamiltonian and $\lceil \tfrac{1}{2} \sqrt{n} \log_2^2 n
  \rceil \ge n - 1$ for $n = 1, \dots, 6387$"*).
- **Note**: Theorem 2.1 (, `main.tex` line 148) explicitly assumes
  $|V| = n > 1$, whereas Theorem 1.1 (, `main.tex` lines 99–100) states that the
  $\lceil \tfrac{1}{2} \sqrt{n} \log_2^2 n \rceil$-th power of any $n$-vertex connected Eulerian
  digraph is Hamiltonian without stating $n > 1$. Under the definitions in Section 1.1 (`main.tex`
  lines 96 and 107), digraphs and their powers are simple (loopless) and a Hamiltonian digraph must
  contain a spanning directed cycle. On $n = 1$ vertex, the unique simple digraph
  $D = (\{0\}, \emptyset)$ (`(⊥ : Digraph (Fin 1))`) is loopless, weakly connected, balanced
  ($d^-(0) = d^+(0) = 0$), minimally Eulerian, and admits a closed Eulerian trail, while
  $\lceil \tfrac{1}{2} \sqrt{1} \log_2^2 1 \rceil = 0$ and every loopless power $D^k$ ($k \in
  \mathbb{N}$) has zero arcs and therefore admits no spanning directed cycle.
- **Counterexample and repair in Lean**:
  - Counterexample: `Papers.arxiv_2210_10259.not_hasDirectedHamiltonCycle_powerGraph_fin1`
    (`Papers/arxiv_2210_10259/MainTheorem.lean`).
  - Amended statements:
    `Papers.arxiv_2210_10259.hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`,
    `Papers.arxiv_2210_10259.hasDirectedHamiltonCycle_powerGraph_of_exists_isEulerianTrail`, and
    `Papers.arxiv_2210_10259.hasDirectedHamiltonCycle_powerGraph_colonUrschel`
    (`Papers/arxiv_2210_10259/MainTheorem.lean`), adding the hypothesis `1 < Fintype.card V`
    matching Theorem 2.1.

## Source & Attribution

- **Title**: *Hamilton Powers of Eulerian Digraphs*
- **Author(s)**: Enrico Celestino Colón, John Urschel
- **Copyright**: Copyright © 2024 Enrico Celestino Colón, John Urschel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10259 (`arXiv:2210.10259v4`); DOI: https://doi.org/10.37236/11905; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical result in `main.tex` (`arXiv:2210.10259`) is
proved in `namespace Papers.arxiv_2210_10259` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses. As noted
in `## Formalization Notes`, Theorem 1.1 includes the explicit non-triviality condition
`1 < Fintype.card V` (`n > 1`) already stated by the authors in Theorem 2.1, accompanied by the `Fin 1` counterexample
`not_hasDirectedHamiltonCycle_powerGraph_fin1`.

## Module Map

### Shared Digraph Prerequisites (`PaperLib`)

- `PaperLib.Combinatorics.Digraph.Power`: directed distance powers `Digraph.powerGraph`,
  monotonicity, loop-truncation invariance, converse symmetry, isomorphism transport, and diameter
  Hamiltonicity of `(n - 1)`-st powers of strongly connected finite digraphs on `n ≥ 2` vertices.
- `PaperLib.Combinatorics.Digraph.MinimallyEulerian`: minimally Eulerian digraphs
  `Digraph.IsMinimallyEulerian`, equivalence with disconnection under simple cycle deletion,
  looplessness, strong connectivity, existence of minimally Eulerian spanning subdigraphs inside
  connected balanced digraphs, and hereditary minimal Eulerianity on connected balanced induced
  subdigraphs.

### Paper Formalization (`Papers/arxiv_2210_10259/`)

- `Papers/arxiv_2210_10259/NumericBounds.lean`: concavity proof of `n - 1 ≤ ⌈(1/2) √n (log_2 n)^2⌉`
  for `2 ≤ n ≤ 6387`, explicit definition and `(log_2 n)^(log_{3/2} 2 + o(1)) ≤ (1/2) (log_2 n)^2`
  bounds for `colonUrschelFactor`, the quadratic coefficient estimate `acyclic_coeff_le_sqrt_two`,
  and recursive lower-bound unrolling for `n ≥ 6388`.
- `Papers/arxiv_2210_10259/PathImbalance.lean`: path imbalance `imbalanceCount` (`p_#(G)`),
  existence and optimality of arc-disjoint decompositions into dipaths and dicycles, the acyclic
  size bound `acyclic_arcCount_le_sqrt_imbalance`, and the minimally
  Eulerian size bound `isMinimallyEulerian_arcCount_le`.
- `Papers/arxiv_2210_10259/CyclicDecomposition.lean`: cyclic `n`-dipath decompositions
  `CyclicDipathDecomposition`, sorted length profiles `sortedLengths`, `IsLexMinimal`, and
  `CyclicDipathDecomposition.hasDirectedHamiltonCycle_powerGraph`.
- `Papers/arxiv_2210_10259/LexDecomposition.lean`: path-simplicity of arc-partitioning cyclic trail
  covers on minimally Eulerian digraphs, existence of lexicographically minimal cyclic dipath
  decompositions `exists_isLexMinimal_cyclicDipathDecomposition`, and local rerouting bounds
  `length_le_add_incident_of_isLexMinimal` and `exists_incident_ge_half_of_isLexMinimal`.
- `Papers/arxiv_2210_10259/SubgraphExpansion.lean`: union subdigraphs `subdigraphOfIndices`,
  induced acyclic-plus-Eulerian component bounds `subdigraphOfIndices_arcCount_le`, and the dyadic
  expansion sequence `levelIndices`.
- `Papers/arxiv_2210_10259/LowerBoundExample.lean`: the family `exampleDigraph k` (`k ≥ 4`,
  ) on `n = k^2 + k - 1` vertices with `k(k^2 + 2k - 1) / 2` arcs, proving
  minimal Eulerianity, pairwise `v`-vertex distance `≥ ⌈k / 2⌉ + 1 ≥ ⌊√n / 2⌋ + 1`, and
  non-Hamiltonicity of `(exampleDigraph k).powerGraph ⌊√n / 2⌋`
  (`exists_infinite_minimallyEulerian_powerGraph_not_hamiltonian`).
- `Papers/arxiv_2210_10259/MainTheorem.lean`: Theorem 2.1
  (`exists_cyclicDipathDecomposition_colonUrschel`,
  `exists_cyclicDipathDecomposition_half_sqrt_logb_sq`), Theorem 1.1
  (`hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`,
  `hasDirectedHamiltonCycle_powerGraph_of_exists_isEulerianTrail`,
  `hasDirectedHamiltonCycle_powerGraph_colonUrschel`), the `Fin 1` counterexample, and finite
  witnesses on `exampleDigraph 4` and `(⊤ : Digraph (Fin 4)).loopless`.
