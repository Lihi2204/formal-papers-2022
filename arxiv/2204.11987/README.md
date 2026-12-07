# Inherent Symmetries of Graphs, Paths, and Traveling Salesperson Problems (`arXiv:2204.11987v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Donald G. Saari, *"Inherent Symmetries of graphs, paths, and Traveling
Salesperson Problems"*, `arXiv:2204.11987v1` (submitted 2022-04-25). Every compiled definition,
proposition, theorem, and corollary of `arXiv:2204.11987v1` is formalized inside
`namespace Papers.arxiv_2204_11987` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with two localized statement discrepancies documented and paired
with machine-checked counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record two localized statement discrepancies encountered while formalizing Donald G.
Saari, *Inherent Symmetries of graphs, paths, and Traveling Salesperson Problems*,
`arXiv:2204.11987v1` (2022-04-25), under standard Lean axioms. All remaining definitions,
propositions, theorems, and corollaries in the preprint formalize directly as stated.

---

### 1. Definition 3 (, `main.tex` line 820, `arXiv:2204.11987v1`)

- **Compiled statement**: Two skew-symmetric graphs $\mathcal{G}^n_{A,1}, \mathcal{G}^n_{A,2} \in
  \mathbb{G}^n_A$ are defined to be *closed path equivalent* when
  $\mathcal{G}^n_{A,1,\mathrm{cpi}} = \mathcal{G}^n_{A,2,\mathrm{cpi}}$.
- **Context and discrepancy**: Immediately afterward, Corollary 5 (, `main.tex`
  lines 822–823) states that two graphs are closed-path equivalent if and only if they differ by a
  strongly transitive graph in $\mathbb{ST}^n_A$, so that the equivalence class of $\mathcal{G}^n_A$
  is $\mathcal{G}^n_{A,\mathrm{cyclic}} + \mathbb{ST}^n_A$. The author's proof of Corollary 5
  (`main.tex` line 2580) explicitly uses equality of the *cyclic* components
  ($\mathcal{G}^n_{A,1,\mathrm{cyclic}} = \mathcal{G}^n_{A,2,\mathrm{cyclic}}$), confirming that
  the subscript `cpi` in Definition 3 is a typographical slip for `cyclic`.
- **Lean formalization and counterexample**:
  - `Papers.arxiv_2204_11987.ClosedPathEquivA` (`AsymmetricDecomposition.lean`) defines closed-path
    equivalence via `cyclicPartA V p = cyclicPartA V q`, from which Corollary 5 follows as
    `equivalence_closedPathEquivA`, `closedPathEquivA_iff_sub_mem`, and `closedPathEquivA_class_eq`.
  - `Papers.arxiv_2204_11987.literal_defAEquivalence_counterexample_fin3`
    (`AsymmetricDecomposition.lean`) exhibits two skew-symmetric graphs on `Fin 3` (`0` and the
    oriented 3-cycle `threeCycleVecA 0 1 2`) with `cpiPartA (Fin 3) p₁ = cpiPartA (Fin 3) p₂` whose
    difference does not lie in `stronglyTransitiveSubmodule (Fin 3)` and whose `cyclicPartA`
    projections differ.

---

### 2. Theorem 6 (, `main.tex` lines 864–865, `arXiv:2204.11987v1`)

- **Compiled statement**: The first sentence of Theorem 6 asserts that for
  $\mathcal{G}^n_{A,\mathrm{cyclic}} \in \mathbb{C}^n_A$ with $n = 4, 5$, its longest and shortest
  Hamiltonian paths have, respectively, all non-negative arc costs and all non-positive arc costs.
- **Context and discrepancy**:
  - For $n = 4$, the assertion holds unconditionally for every element of $\mathbb{C}^4_A$.
  - The second and third sentences of Theorem 6 (impossibility of sources and sinks in
    $\mathbb{C}^n_A$, existence in $\mathbb{G}^n_A$, and unique sources and sinks in
    $\mathbb{ST}^n_A$ when off-diagonal arc weights are nonzero) also hold as stated for all
    $n \ge 4$ (and more generally for $n \ge 2$).
  - For $n = 5$, the proof in Section 6 (`main.tex` line 2586) rules out obstructing configurations
    that prevent *any* all-positive Hamiltonian cycle from existing, without ruling out the case in
    which an all-positive Hamiltonian cycle exists yet a strictly longer Hamiltonian cycle trades
    three small positive arcs for two larger positive arcs and one negative arc.
- **Lean formalization and counterexample**:
  - The $n = 4$ case is proved in full generality as
    `Papers.arxiv_2204_11987.nonneg_darts_of_longest_hamiltonian_cyclicSubmoduleA_card_four` and
    `Papers.arxiv_2204_11987.nonpos_darts_of_shortest_hamiltonian_cyclicSubmoduleA_card_four`
    (`AsymmetricCycles.lean`), alongside all source/sink parts of Theorem 6.
  - `Papers.arxiv_2204_11987.thm4IsGood_n5_counterexample` (`AsymmetricCycles.lean`) constructs
    `counterexampleCyclicA5 ∈ cyclicSubmoduleA (Fin 5)` with skew-symmetric matrix
    $$W = \begin{pmatrix} 0 & -5 & 3 & 4 & -2 \\ 5 & 0 & -3 & -1 & -1 \\ -3 & 3 & 0 & -1 & 1 \\ -4 & 1 & 1 & 0 & 2 \\ 2 & 1 & -1 & -2 & 0 \end{pmatrix},$$
    having all off-diagonal entries nonzero and all row sums equal to $0$. While the all-positive
    Hamiltonian cycle $0 \to 3 \to 2 \to 4 \to 1 \to 0$ has length $12$, the maximum Hamiltonian
    cycle length on `Fin 5` is $13$ (attained by $0 \to 3 \to 4 \to 2 \to 1 \to 0$), and every
    Hamiltonian cycle of length $13$ traverses the negative-weight arc $4 \to 2$ ($W_{4,2} = -1$);
    dually, every Hamiltonian cycle attaining the minimum length $-13$ traverses a strictly positive
    arc.

## Source & Attribution

- **Title**: *Inherent Symmetries of graphs, paths, and Traveling Salesperson Problems*
- **Author(s)**: Donald G. Saari
- **Copyright**: Copyright © 2022 Donald G. Saari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11987 (`arXiv:2204.11987v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

Weighted $n$-vertex graphs without self-loops are represented as elements of the finite-dimensional
Euclidean edge space `EuclideanSpace ℝ (V × V)` (`zeroDiagEdgeSubmodule V`), reusing the canonical
skew-symmetric edge subspace `WeightedGraph.skewEdgeSubmodule V` and normalized edge inner product
`WeightedGraph.edgeInnerE` from `PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus`,
together with `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsCycle`, and
`SimpleGraph.Walk.IsHamiltonianCycle` from `Mathlib`.

The formalization establishes the complete orthogonal decomposition of weighted graphs:
$$\mathbb{G}^n = \underbrace{\mathbb{CPI}_S^n \oplus \mathbb{C}_S^n}_{\mathbb{G}_S^n} \oplus \underbrace{\mathbb{ST}_A^n \oplus \mathbb{C}_A^n}_{\mathbb{G}_A^n}$$
of dimensions $n + \frac{n(n-3)}{2} + (n-1) + \binom{n-1}{2} = n(n-1)$ (for $n \ge 3$), together
with explicit cycle and star bases, closed-form vertex-potential and Borda-score projections,
Hamiltonian tour and open-walk splitting formulas, tour length bounds, incomplete-graph extensions,
triangle-inequality and non-crossing characterizations on $\mathbb{G}_S^4$, and the worked five-city
asymmetric TSP reduction from Section 4 (Figure 14).

## Module Layout

| Module | Contents |
|:--- |:--- |
| `EdgeSpaces.lean` | Zero-diagonal edge space $\mathbb{G}^n$, symmetric subspace $\mathbb{G}_S^n$, skew-symmetric subspace $\mathbb{G}_A^n$, and orthogonal projections `symPartCLM`, `skewPartCLM` |
| `EdgeBases.lean` | Standard unordered-pair edge bases `skewEdgeBasis`, `symEdgeBasis`, and dimension formulas for $\mathbb{G}_A^n$, $\mathbb{G}_S^n$, and $\mathbb{G}^n$ |
| `WeightedWalks.lean` | Weighted walk length `walkLength`, rotation and reversal identities, canonical 3-cycles, 4-cycles, and `cycleOfEquiv` Hamiltonian tours |
| `AsymmetricExcess.lean` | Section 2.0–2.3: `IsClosedPathIndependentA`, `IsStronglyTransitive`, $\mathbb{ST}_A^n$, $\mathbb{C}_A^n$, 3-cycle bases `threeCycleBasisA` / `threeCycleFamilyBasis`, and unique-arc coordinate extraction |
| `AsymmetricDecomposition.lean` | Section 2.1–2.2: Orthogonal projections `cpiPartA`, `cyclicPartA`, walk splitting, `bordaScoreA` closed forms, and `ClosedPathEquivA` |
| `AsymmetricCycles.lean` | Section 2.3–2.4: Source/sink obstructions in $\mathbb{C}_A^n$, unique sources/sinks in $\mathbb{ST}_A^n$, $n = 4$ extremal Hamiltonian cycles and $n = 5$ counterexample, and incomplete skew-symmetric graphs |
| `SymmetricPotentials.lean` | Section 3.0: `IsClosedPathIndependentS`, vertex-weight characterization, four-tuple exchange identity, $\mathbb{CPI}_S^n$, and star basis `starBasisS` |
| `SymmetricDecomposition.lean` | Section 3.0–3.2: Symmetric cyclic subspace $\mathbb{C}_S^n$, 4-cycle basis `fourCycleBasisS`, orthogonal splitting of $\mathbb{G}_S^n$, `vertexSumS`, `avgHamiltonianS`, `cpiVertexWeight`, and Hamiltonian tour formula |
| `SymmetricCycles.lean` | Section 3.2–3.4: Tour bounds via `cyclicAdjustmentS`, negative-edge bounds, 4-cycle basis coordinate peeling, open walks, incomplete symmetric graphs, and triangle-inequality / non-crossing regions (, $\mathbb{G}_S^4$) |
| `GeneralAsymmetric.lean` | Section 4: Four-way orthogonal decomposition of $\mathbb{G}^n$, `reducedGraphPart`, general walk and Hamiltonian tour formulas, incomplete asymmetric graphs, and worked Figure 14 `Fin 5` example (`fig14_decomposition_and_shortest_tour`) |
