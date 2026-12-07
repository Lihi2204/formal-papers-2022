# Bounding the Multiplicities of Eigenvalues of Graph Matrices in Terms of Circuit Rank (`arXiv:2212.11643`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmet Batal, *Bounding the multiplicities of eigenvalues of graph matrices
in terms of circuit rank using a new approach* (`arXiv:2212.11643v1`).

## Formalization Notes

Source inspected: Ahmet Batal, *Bounding the multiplicities of eigenvalues of graph matrices in
terms of circuit rank using a new approach*, `arXiv:2212.11643v1` (source `main.tex`, dated
`2022-12-22`).

All main theorems of the paper (`Theorem 0.1`, `Proposition 1.2`, `Lemma 1.3`, `Theorem 1.4`,
`Theorem 1.8`, `Theorem 1.9`, `Theorem 2.1`, and the Section 3 extremal graph claims) hold as
stated. Below we record two localized discrepancies in Section 1 together with their verified
counterexamples and amended formulations in `Papers/arxiv_2212_11643/MainBounds.lean`.

---

### 1. Principal-Submatrix Condition on Binary Graph Matrices in Lemma 1.7(i) and (v)

- **Source location**: `main.tex`, Section 1, `Lemma 1.7` (lines 215–223) and its proof (line 227),
  in light of the definition of a graph matrix in the Introduction (line 52) and the parity
  Laplacian $P(G):= \overline{L}(G) = \overline{D}(G) + A(G)$ (lines 147 and 192). Also note
  that line 213 casually writes that $i(G)$ takes the value $1$ "if $G$ is odd", whereas
  `Theorem 0.1` (line 103) and the proof of `Lemma 1.7` (line 227) define $i(G) = 0$ if $G$ is
  even and $i(G) = 1$ otherwise (formalized as `Papers.arxiv_2212_11643.notEvenIndicator`).
- **Note**: `Lemma 1.7` states for an arbitrary binary-valued graph matrix $M$ of $G$ that
  $$\text{2-}\eta_M(G_{\mathrm{even}}) \ge (\text{2-}\eta_M - i)(G) \quad\text{and}\quad
    \text{2-}\eta_M(G_{\mathrm{odd}}) \ge (\text{2-}\eta_M - \mathrm{v}_\mathrm{e})(G).$$
  The proof on line 227 argues that for an induced vertex-deleted subgraph $H - v$, $M(H - v)$ is
  the principal submatrix of $M(H)$ obtained by deleting the row and column of $v$. When the
  diagonal of $M(H)$ depends on the ambient graph — such as vertex-degree parities in $P(H) =
  \overline{D}(H) + A(H)$ or global graph predicates — $M(H - v)$ need not agree with the
  corresponding principal submatrix of $M(H)$, and inequalities `(i)` and `(v)` can fail.
- **Counterexamples on finite simple graphs**:
  - *Failure of `(i)` for $P(G)$*: Let $G = K_2 \sqcup K_2 \sqcup K_2$ be the disjoint union of
    three edges on $6$ vertices (`Papers.arxiv_2212_11643.threeDisjointEdges: SimpleGraph
    (Fin 3 × Fin 2)`), and take $M = P$ (`Papers.arxiv_2212_11643.parityLapMatrix`). Every vertex
    of $G$ has odd degree $1$, so $G$ is not even (`i(G) = 1`), $\mathrm{c}(G) = 3$, $\beta(G) = 0$,
    and $\text{2-}\eta_P(G) = 3$. Its even extension $G_{\mathrm{even}}$ is the connected
    $7$-vertex windmill graph of three triangles sharing the external vertex, which has
    $\mathrm{c}(G_{\mathrm{even}}) = 1$ and $\theta(G_{\mathrm{even}}) = \tau(G_{\mathrm{even}})
    = 3$, giving $\beta(G_{\mathrm{even}}) = 0$ and $\text{2-}\eta_P(G_{\mathrm{even}}) = 1 < 2 =
    \text{2-}\eta_P(G) - i(G)$
    (`Papers.arxiv_2212_11643.not_lem8_item_i_parityLapMatrix_threeDisjointEdges`).
  - *Failure of `(v)` for an ambient-graph-dependent diagonal*: Let $G = K_2 \sqcup K_1$ on $3$
    vertices (`Papers.arxiv_2212_11643.edgePlusIsolated: SimpleGraph (Fin 3)`), and take the
    binary graph matrix `oddGraphIndicatorMatrix H = (if IsOddGraph H then 1 else 0) • I`
    ($\mathcal{D}(H) + 0 \cdot A(H)$ over $\mathbb{F}_2$). Then $G$ is not odd ($\mathrm{v}_\mathrm{e}(G)
    = 1$, $M(G) = 0$, $\text{2-}\eta_M(G) = 3$), whereas $G_{\mathrm{odd}}$ is odd
    ($M(G_{\mathrm{odd}}) = I$, $\text{2-}\eta_M(G_{\mathrm{odd}}) = 0$), giving $3 - 1 = 2 > 0$
    (`Papers.arxiv_2212_11643.not_lem8_item_v_oddGraphIndicatorMatrix_edgePlusIsolated`).
- **Sharp amended statement**: For any binary graph matrix $M(G) = \mathrm{diag}(d) + t A(G)$ over
  $\mathbb{F}_2$ (`Papers.arxiv_2212_11643.binGraphMatrix`) and extending binary graph matrix
  $M(G_{\mathrm{ext}}) = \mathrm{diag}(d') + t A(G_{\mathrm{ext}})$ whose diagonal preserves $d$
  on `Sum.inl` (`∀ v, d' (Sum.inl v) = d v`, making $M(G)$ the $V(G) \times V(G)$ principal
  submatrix of $M(G_{\mathrm{ext}})$), both `(i)` and `(v)` hold unconditionally for arbitrary
  vertex-dependent diagonals (`Papers.arxiv_2212_11643.twoNullity_binGraphMatrix_le_evenExtension`
  and `Papers.arxiv_2212_11643.twoNullity_binGraphMatrix_le_oddExtension`). These specialize
  immediately to every constant-diagonal binary graph matrix $d I + t A(H)$
  (`Papers.arxiv_2212_11643.constDiagBinGraphMatrix`, including $A$ and $A + I$, the sole cases
  invoked in the paper: `Papers.arxiv_2212_11643.twoNullity_constDiagBinGraphMatrix_le_evenExtension`
  and `Papers.arxiv_2212_11643.twoNullity_constDiagBinGraphMatrix_le_oddExtension`). All six
  graph-parameter relations `(ii)`–`(iv)` and `(vi)`–`(viii)` hold unconditionally as stated.

---

### 2. Subscript Typo in the Proof of Theorem 1.8 (Line 251)

- **Source location**: `main.tex`, Section 1, proof of `Theorem 1.8` (line 251).
- **Note**: In proving $\text{2-}\eta_{A+I}(G) \le (\theta - \tau + \mathrm{v}_\mathrm{e} +
  \mathrm{c})(G)$ (the second inequality of `Theorem 1.8`), line 251 writes the intermediate step
  $$\text{2-}\eta_{A+I}(G) \le \text{2-}\eta_A(G_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(G)
    \le (\theta - \tau + \mathrm{c})(G_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(G).$$
  Here the subscript $A$ on $\text{2-}\eta_A(G_{\mathrm{odd}})$ is a typographical slip for $A + I$:
  for the odd graph $G_{\mathrm{odd}}$, the odd-graph inequality of `Theorem 1.4` (line 195) bounds
  $\text{2-}\eta_{A+I}(G_{\mathrm{odd}})$, and `Lemma 1.7(v)` applies to $M = A + I$.
- **Counterexample to the literal intermediate step**: On the $2$-vertex complete graph $G = K_2$
  (`⊤ : SimpleGraph (Fin 2)`), every vertex has odd degree $1$, so $\mathrm{v}_\mathrm{e}(K_2) = 0$
  and $(K_2)_{\mathrm{odd}} \cong K_2$. Over $\mathbb{F}_2$, $A(K_2) + I = \begin{psmallmatrix} 1 & 1
  \\ 1 & 1 \end{psmallmatrix}$ has $2$-nullity $1$, whereas $A(K_2) = \begin{psmallmatrix} 0 & 1 \\
  1 & 0 \end{psmallmatrix}$ has $2$-nullity $0$, so $\text{2-}\eta_{A+I}(K_2) = 1 > 0 =
  \text{2-}\eta_A((K_2)_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(K_2)$. This is verified in
  `Papers.arxiv_2212_11643.not_proof_line251_adjMatrix_oddExtension_fin2`.
- **Resolution**: Replacing $\text{2-}\eta_A(G_{\mathrm{odd}})$ by
  $\text{2-}\eta_{A+I}(G_{\mathrm{odd}})$ via
  `Papers.arxiv_2212_11643.twoNullity_adjMatrix_add_one_le_oddExtension` and the odd-graph
  inequality of `Theorem 1.4`
  (`Papers.arxiv_2212_11643.twoNullity_adjMatrix_add_one_le_of_isOddGraph`) proves the stated
  $A + I$ bound of `Theorem 1.8` unconditionally for all finite simple graphs
  (`Papers.arxiv_2212_11643.twoNullity_adjMatrix_add_one_le`).

## Source & Attribution

- **Title**: *Bounding the multiplicities of eigenvalues of graph matrices in terms of circuit rank using a new approach*
- **Author(s)**: Ahmet Batal
- **Copyright**: Copyright © 2022 Ahmet Batal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11643 (`arXiv:2212.11643v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2212.11643v1` (`main.tex`, dated `2022-12-22`).
- **Mathematical coverage**: Formalizes all compiled definitions, lemmas, propositions, theorems,
  remarks, and Section 3 extremal graph constructions across the Introduction and Sections 1–3 of
  `main.tex`, inside `namespace Papers.arxiv_2212_11643` under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Carriers and conventions**: Finite simple undirected graphs are modeled directly by Mathlib's
  `SimpleGraph V` (`[Fintype V]`, with no nonemptiness restriction except on standard cycle graphs
  $C_k$ with $k \ge 3$, $C_{4k}$ with $k \ge 1$, and connected trees). Graph matrices are built on
  `SimpleGraph.adjMatrix`, `SimpleGraph.degMatrix`, `SimpleGraph.lapMatrix`,
  `SimpleGraph.signlessLapMatrix`, `SimpleGraph.neighborhoodMatrix`, and Nikiforov's
  `SimpleGraph.convexAdjMatrix`, while circuit rank and the binary cycle space reuse
  `SimpleGraph.cyclomaticNumber`, `SimpleGraph.cycleSpace`, and `SimpleGraph.SimpleCycle`. Both
  natural-number and exact integer-cast (`ℤ`) bounds are proved so that no bound relies on
  truncated subtraction.

## Module Overview and Source Correspondence

Modules under [`Papers/arxiv_2212_11643/`](Papers/arxiv_2212_11643/). Companion source notes:
`## Formalization Notes`.

| Source section & label | Mathematical content | Module & key declarations (`Papers.arxiv_2212_11643`) |
|:--- |:--- |:--- |
| Introduction (lines 50–81, even-graph bounds) | Graph degree/component counts, graph matrices, eigenvalue multiplicity $m_M(G, \lambda)$, cut and bicycle spaces, even-graph bounds | [`Defs.lean`](Papers/arxiv_2212_11643/Defs.lean): `IsEvenGraph`, `IsOddGraph`, `evenDegCount`, `oddDegCount`, `evenCompCount`, `notEvenIndicator`, `IsGraphMatrix`, `eigMultiplicity`, `cutSpace`, `bicycleSpace`, `bicycleDim`, `twoNullity_adjMatrix_eq_of_isEvenGraph`, `realNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph` |
| Introduction (`Theorem 0.1`) | Integer eigenvalue multiplicity bounds for $A(G)$, $L(G)$, and $Q(G)$ (even and odd $\lambda$) | [`MainBounds.lean`](Papers/arxiv_2212_11643/MainBounds.lean): `eigMultiplicity_adjMatrix_le_of_even`, `eigMultiplicity_adjMatrix_le_of_odd`, `eigMultiplicity_lapMatrix_le_of_even`, `eigMultiplicity_signlessLapMatrix_le_of_even`, `eigMultiplicity_lapMatrix_le_of_odd`, `eigMultiplicity_signlessLapMatrix_le_of_odd` (+ `_int` forms) |
| Section 1 (`Lemma 1.1`) | Modulo-$2$ rank/nullity domination $r_M \ge \text{2-}r_{\overline{M}}$, $\eta_M \le \text{2-}\eta_{\overline{M}}$, and integer eigenvalue bounds | [`Defs.lean`](Papers/arxiv_2212_11643/Defs.lean): `twoRank_modTwoMatrix_le_realRank`, `realNullity_le_twoNullity_modTwoMatrix`, `eigMultiplicity_le_twoNullity_of_even`, `eigMultiplicity_le_twoNullity_add_one_of_odd`, `IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even`, `IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd` |
| Section 1 (`Proposition 1.2`) | Parity Laplacian $P(G)$ and $\text{2-}\eta_P(G) = \beta(G) + \mathrm{c}(G) \le \theta(G) + \mathrm{c}(G)$ | [`Defs.lean`](Papers/arxiv_2212_11643/Defs.lean): `parityLapMatrix`, `twoNullity_parityLapMatrix`, `twoNullity_parityLapMatrix_le_cyclomaticNumber_add_comp` |
| Section 1 (`Lemma 1.3`) | Edge-disjoint odd cycle packing $\tau(G)$ and $\beta(G) + \tau(G) \le \theta(G)$ | [`Defs.lean`](Papers/arxiv_2212_11643/Defs.lean): `IsDisjointOddCycleSet`, `maxDisjointOddCycles`, `bicycleDim_add_maxDisjointOddCycles_le_cyclomaticNumber`, `bicycleDim_le_cyclomaticNumber_sub_maxDisjointOddCycles` |
| Section 1 (`Theorem 1.4`, `Remark 1.5`) | Bound $\text{2-}\eta_P(G) \le \theta(G) - \tau(G) + \mathrm{c}(G)$, even/odd specializations, and connected even-graph corollaries | [`Defs.lean`](Papers/arxiv_2212_11643/Defs.lean): `twoNullity_parityLapMatrix_le`, `twoNullity_adjMatrix_le_of_isEvenGraph`, `twoNullity_adjMatrix_add_one_le_of_isOddGraph`, `realNullity_adjMatrix_le_cyclomaticNumber_add_one_of_connected_isEvenGraph`, `realNullity_adjMatrix_le_one_of_connected_isEvenGraph_cyclomaticNumber_eq` |
| Section 1 (`Definition 1.6`, `Lemma 1.7`) | Even and odd extensions $G_{\mathrm{even}}$, $G_{\mathrm{odd}}$, parameter laws, principal-submatrix $2$-nullity bounds, and ambient-diagonal counterexamples | [`MainBounds.lean`](Papers/arxiv_2212_11643/MainBounds.lean): `evenExtension`, `oddExtension`, `cyclomaticNumber_evenExtension`, `card_connectedComponent_evenExtension`, `maxDisjointOddCycles_le_evenExtension`, `cyclomaticNumber_oddExtension`, `card_connectedComponent_oddExtension`, `maxDisjointOddCycles_oddExtension`, `binGraphMatrix`, `twoNullity_binGraphMatrix_le_evenExtension`, `twoNullity_binGraphMatrix_le_oddExtension`, `twoNullity_constDiagBinGraphMatrix_le_evenExtension`, `twoNullity_constDiagBinGraphMatrix_le_oddExtension`, `not_lem8_item_i_parityLapMatrix_threeDisjointEdges`, `oddGraphIndicatorMatrix`, `edgePlusIsolated`, `not_lem8_item_v_oddGraphIndicatorMatrix_edgePlusIsolated` |
| Section 1 (`Theorem 1.8`, `Theorem 1.9`) | General $2$-nullity bounds for $A(G)$, $A(G) + I$, and $P(G) + I$ | [`MainBounds.lean`](Papers/arxiv_2212_11643/MainBounds.lean): `twoNullity_adjMatrix_le`, `twoNullity_adjMatrix_add_one_le`, `twoNullity_neighborhoodMatrix_le`, `not_proof_line251_adjMatrix_oddExtension_fin2`, `twoNullity_parityLapMatrix_add_one_le` |
| Section 2 (`Theorem 2.1`, `Table 1`, `Remark 2.2`) | Rational eigenvalue multiplicity bounds for $A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ across all lowest-terms parity cases | [`GeneralizedAdjacency.lean`](Papers/arxiv_2212_11643/GeneralizedAdjacency.lean): `scaledConvexMatrix`, `eigMultiplicity_convexAdjMatrix_rat_le_twoNullity`, `eigMultiplicity_convexAdjMatrix_le_of_odd_odd_odd_odd`, `eigMultiplicity_convexAdjMatrix_le_of_even_odd_odd_odd`, `eigMultiplicity_convexAdjMatrix_le_of_odd_odd_even_odd`, `eigMultiplicity_convexAdjMatrix_le_of_even_odd_even_odd`, `eigMultiplicity_convexAdjMatrix_le_of_odd_even_odd`, `eigMultiplicity_convexAdjMatrix_eq_zero_of_odd_odd_even`, `lowestTerms_parity_cases`, `twoNullity_scaledConvexMatrix_of_even_even` |
| Section 3 (lines 343–352) | Extremal graph families attaining equality: $C_k$ ($k \ge 3$), $C_{4k}$ ($k \ge 1$), odd trees, letter-$H$ tree, and $K_{2k+1}$ | [`ExtremalGraphs.lean`](Papers/arxiv_2212_11643/ExtremalGraphs.lean): `twoNullity_parityLapMatrix_cycleGraph_eq_bound`, `twoNullity_adjMatrix_cycleGraph_eq_bound`, `eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero_eq_bound`, `eigMultiplicity_lapMatrix_cycleGraph_four_mul_two_eq_bound`, `eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two_eq_bound`, `twoNullity_adjMatrix_add_one_eq_bound_of_isTree_of_isOddGraph`, `letterHGraph`, `eigMultiplicity_adjMatrix_letterHGraph_one_eq_bound`, `twoNullity_parityLapMatrix_add_one_complete_odd_eq_bound`, `eigMultiplicity_lapMatrix_complete_odd_eq_bound`, `eigMultiplicity_signlessLapMatrix_complete_odd_eq_bound` |
