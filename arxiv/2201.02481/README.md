# Neighborly Partitions and the Numerators of Rogers-Ramanujan Identities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zahraa Mohsen and Hussein Mourtada, *Neighborly partitions and the numerators of Rogers-Ramanujan identities* (`arXiv:2201.02481v1`).

## Formalization Notes

### 1. Degree-$0$ Constant Term in the Neighborly Partition Generating Series

- **Compiled source locations (`arXiv:2201.02481v1`, `main.tex`)**:
  - Section 1, line 200 and Corollary 6 (, lines 202–205);
  - Section 2.1, Lemma 8 (, lines 271–277);
  - Section 2.3, Proposition 12 (, lines 358–360) and Equation (5) (, lines 388–390).
- **Note**:
  Line 200 defines $\mathcal{N}_i = \bigcup_{n \in \mathbf{N}_{>0}} \mathcal{N}_i(n)$ over strictly positive integers $n > 0$ (matching Definition 2 on line 77, which defines $\mathcal{N}_i(n)$ for positive $n$). Under that index range, every term $\delta(\lambda) q^{|\lambda|}$ in $\sum_{\lambda \in \mathcal{N}_i} \delta(\lambda) q^{|\lambda|}$ has degree $|\lambda| \ge 1$, so the constant term ($q^0$ coefficient) of the left-hand side is $0$. By contrast:
  1. In Corollary 6, the infinite product $\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - q^j)$ has constant term $1$.
  2. In Lemma 8, the multivariable subgraph enumerating series $S_G(\mathbf{v}, z)$ (Definition 7, line 263, and the proof of Lemma 10 on lines 322–328, where $S_G(\mathbf{v}, -1) = 1 - \sum_{m \in M} m + \cdots$) includes the empty subgraph $H = \emptyset$ ($k = 0$ edges, vacuously without isolated vertices), so $S_i^w(q, -1)$ has constant term $1$.
  3. In Proposition 12 and Equation (5), both $\mathcal{HP}_{\mathcal{P}_i}(q)$ and $\mathcal{HP}_{R_i}(q) / \prod_{j \ge 3-i} (1 - q^j)$ have constant term $\dim_{\mathbf{K}} \mathcal{P}_{i, 0} = \dim_{\mathbf{K}} (R_i)_0 = 1$.
  Note that Theorem 4 (, lines 132–136) is stated at each positive integer $n \ge 1$ and is unaffected.
- **Formal counterexamples on canonical carriers**:
  - `Papers.arxiv_2201_02481.posNeighborlySeries_ne_numeratorProd` and `Papers.arxiv_2201_02481.tsum_pos_neighborlySignature_ne_numeratorProd` (`DualIdentities.lean`): over $\mathbb{Z}\llbracket X \rrbracket$, summing strictly over $n > 0$ does not equal $\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - X^j)$ for $i \in \{1, 2\}$.
  - `Papers.arxiv_2201_02481.posNeighborlySeries_ne_weightedSubgraphEvalNegOne` (`NeighborlyPartitions.lean`): over $\mathbb{Z}\llbracket X \rrbracket$, summing strictly over $n > 0$ does not equal $S_i^w(X, -1)$ for $i \in \{1, 2\}$.
  - `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarized_ne_posNeighborly_mul_invOfUnit` and `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarized_ne_tsum_pos_neighborly_mul_invOfUnit` (`WeightedEdgeHilbert.lean`): over $\mathbf{K} = \mathbb{Q}$, $\mathcal{HP}_{\mathcal{P}_i}(X)$ does not equal the positive-$n$ neighborly series divided by $\prod_{j \ge 3-i} (1 - X^j)^2$.
  - `Papers.arxiv_2201_02481.posNeighborly_mul_invOfUnit_sq_ne_unpolarized_mul_invOfUnit` (`MainTheorem.lean`): over $\mathbf{K} = \mathbb{Q}$, omitting $n = 0$ causes Equation (5) to differ at degree $0$.
- **Adjusted formulations proved**:
  Including the empty partition of $n = 0$ in $\mathcal{N}_i(0)$ (whose empty graph has unique spanning subgraph $\emptyset$ and signature $\delta(\emptyset) = (-1)^0 = 1$), or equivalently writing $1 + \sum_{n \in \mathbf{N}_{>0}} \sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda) q^n$, makes all four generating-series identities hold identically at every degree $n \ge 0$:
  - Corollary 6: `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_tprod`, `Papers.arxiv_2201_02481.tsum_neighborlySignature_eq_tprod`, and `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborlySignature_eq_tprod` (`MainTheorem.lean`).
  - Lemma 8: `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne` and `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne` (`NeighborlyPartitions.lean`).
  - Proposition 12: `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit` and `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarized_eq_one_add_tsum_pos_neighborly_mul_invOfUnit` (`WeightedEdgeHilbert.lean`).
  - Equation (5): `Papers.arxiv_2201_02481.neighborly_mul_invOfUnit_sq_eq_unpolarized_mul_invOfUnit` and `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborly_mul_invOfUnit_sq_eq_unpolarized` (`MainTheorem.lean`).

## Source & Attribution

- **Title**: *Neighborly partitions and the numerators of Rogers-Ramanujan identities*
- **Author(s)**: Zahraa Mohsen, Hussein Mourtada
- **Copyright**: Copyright © 2022 Zahraa Mohsen, Hussein Mourtada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02481 (`arXiv:2201.02481v1`); arXiv math.CO (2022-01-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, worked example, graph construction, lemma, proposition, theorem, corollary, and bidirectional equivalence in `arXiv:2201.02481v1` is formalized inside `namespace Papers.arxiv_2201_02481` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems. Both the classical Rogers-Ramanujan $q$-series and partition identities (`PaperLib.NumberTheory.QSeries.RogersRamanujan` and `PaperLib.NumberTheory.QSeries.RogersRamanujanPartitions`) and the infinite monomial-ideal polarization Hilbert-Poincaré identity are proved from scratch under standard Lean axioms.

One degree-$0$ constant-term convention note concerning $\mathcal{N}_i = \bigcup_{n > 0} \mathcal{N}_i(n)$ in the generating-series identities is documented in `## Formalization Notes` alongside both the positive-integer `1 + ∑'` forms and the `n ≥ 0` power-series forms.

## Module Map

| Module | Contents (`arXiv:2201.02481v1`) |
|:--- |:--- |
| `Papers/arxiv_2201_02481/Defs.lean` | Partition size $\mathrm{size}(\lambda)$ and partition families $\mathcal{T}_i(n)$, $\mathcal{E}_i(n)$, $\mathcal{N}_i(n)$ (Definition 2), and $\mathcal{R}_i(n)$ |
| `Papers/arxiv_2201_02481/NeighborlyGraphs.lean` | Finite partition graphs $G_\lambda$, infinite graph $G_i^\infty$, induced-subgraph bijection, and signature $\delta(\lambda)$ (Definition 3, Section 2.1) |
| `Papers/arxiv_2201_02481/SubgraphSeries.lean` | Multivariable subgraph enumerating series $S_G(\mathbf{v}, z)$ and evaluation $S_G(\mathbf{v}, -1)$ (Definition 7) |
| `Papers/arxiv_2201_02481/NeighborlyPartitions.lean` | Worked examples at $n = 4$ and $n = 6$ (including $G_{2+1+1}$, $G_{3+3}$, and the two spanning subgraphs of $G_{2+2+1+1}$ in Example 5) and Lemma 8 |
| `Papers/arxiv_2201_02481/DualIdentities.lean` | Equations (1)–(2), Theorem 1, $\mathcal{R}_i$ Euler product, and Rogers-Ramanujan-free Euler-product cancellation |
| `Papers/arxiv_2201_02481/EdgeIdealSeries.lean` | Multigraded Hilbert series $\mathcal{H}_G(\mathbf{v})$ (Definition 9 ), multivariate Euler product, and LCM inclusion-exclusion (Equation (3) ) |
| `Papers/arxiv_2201_02481/EdgeIdealHilbert.lean` | Finite edge-subset / subgraph bijection, bridge to $S_G(\mathbf{v}, -1)$, and Lemma 10 |
| `Papers/arxiv_2201_02481/WeightedMonomialQuotient.lean` | Weighted monomial-ideal quotient bases, `Module.finrank` formula, and one-step square polarization regular-element theorem |
| `Papers/arxiv_2201_02481/MonomialPolarization.lean` | Weighted graded algebras $\mathcal{P}_i$ and $R_i$, finite truncations $R_{i, n}$, colimit universal property, modulo-$q^n$ stabilization, and Equation (4) |
| `Papers/arxiv_2201_02481/WeightedEdgeHilbert.lean` | Specialization $\mathcal{HP}_{\mathcal{P}_i}(q) = \mathcal{H}^w_{\mathcal{P}_i}(q)$ and Proposition 12 |
| `Papers/arxiv_2201_02481/UnpolarizedMonomialBasis.lean` | Standard monomial basis of $R_i$ indexed by $\mathcal{T}_i(h)$ and $\mathcal{HP}_{R_i}(q) = \sum_{h \ge 0} |\mathcal{T}_i(h)| q^h$ |
| `Papers/arxiv_2201_02481/MainTheorem.lean` | Equation (5), Corollary 6, Theorem 4, and Rogers-Ramanujan-free bidirectional equivalences (Section 1, lines 208–210) |
