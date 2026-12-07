# Ryser's Theorem for $\rho$-Latin Rectangles (`arXiv:2201.04793`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amin Bahmanian, *Ryser's Theorem for $\rho$-latin Rectangles*
(`arXiv:2201.04793v1`, submitted 2022-01-13).

Every compiled definition, lemma, theorem, remark, and corollary in the paper is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms. All cited graph-theoretic tools—Bahmanian–Rodger equitable
one- and two-vertex multigraph detachments, Ore's bipartite $f$-factor theorem, and the
Cymer–Kano / Heinrich–Hell–Kirkpatrick–Liu bipartite $(g, f)$-factor criteria—are proved in full
under standard Lean axioms in reusable `PaperLib` modules.

One local indexing typo in the third column inequality of Theorem 1.3
(`Ryser_s_Theorem_and_Latinized_Rectangles.tex:151`, summing over $\ell \in [k]$ instead of
$\ell \in P_s$) is formally refuted on a completable $1 \times 1$ rectangle
(`Papers.arxiv_2201_04793.not_ryserColCond3Literal_witnessRectFinFour`) and repaired
(`Papers.arxiv_2201_04793.RyserColCond3`) to establish the full equivalence; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Ryser's Theorem for $\rho$-latin Rectangles*
- **Author(s)**: Amin Bahmanian
- **Copyright**: Copyright © 2022 Amin Bahmanian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04793 (`arXiv:2201.04793v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers/arxiv_2201_04793/`)

- `Papers/arxiv_2201_04793.lean` — Umbrella module exporting all paper declarations in
  `namespace Papers.arxiv_2201_04793`.
- `Papers/arxiv_2201_04793/Defs.lean` — Multiplicity vectors (`IsRhoMultiplicity`), symbol
  occurrence counts (`symbolOcc`), $\rho$-latin squares and rectangles (`IsRhoLatinSquare`,
  `IsRhoLatinRect`), completion predicates (`CanCompleteRhoLatin`, `CanCompleteRhoLatinFin`),
  Ryser necessity (`ryser_ineq`), overflow sets $P_t$ (`overflowSet`), fitting sequences
  (`IsFitting`), and non-vacuity witnesses.
- `Papers/arxiv_2201_04793/MissingCounts.lean` — Missing-count operators $\mu_K(i)$, $\mu_K(j)$,
  $\mu_I(\ell)$, $\mu_J(\ell)$, double-counting and complement identities, Remark 2.4
  min/truncated-difference identities, and $P_r, P_s$-free fitting-sequence equivalences
  (`isFitting_iff_posPart`, `isFitting_iff_nat`).
- `Papers/arxiv_2201_04793/AuxGraphs.lean` — Auxiliary bipartite graphs $\Gamma_1$, $\Gamma_2$,
  and $\Gamma$ (`auxRowGraph`, `auxColGraph`, `auxGraph`), their degree and cross-multiplicity
  formulas, Eq. (10) (`HasAuxSubgraph`), and matrix / split-subgraph characterizations.
- `Papers/arxiv_2201_04793/DetachmentReduction.lean` — Theorem 2.2 (`exists_rhoLatinSquare`) and
  the Section 4 detachment reduction (`canCompleteRhoLatinFin_iff_hasAuxSubgraph`).
- `Papers/arxiv_2201_04793/HallTheorem.lean` — Theorems 1.1 and 3.1
  (`goldwasser_hilton_hoffman_ozkan`, `tfae_canCompleteRhoLatinFin_fullCols`) via one-vertex
  detachment and Ore's theorem.
- `Papers/arxiv_2201_04793/RyserTheorem.lean` — Theorem 1.3 (`canCompleteRhoLatinFin_iff_ryser`,
  `tfae_ryserRowCond_of_isFitting`, `tfae_ryserColCond_of_isFitting`), the line-151 erratum
  disproof (`not_ryserColCond3Literal_witnessRectFinFour`), and positive/negative witnesses.
- `Papers/arxiv_2201_04793/Remarks.lean` — Remark 4.1(a) ($s = n$ recovers Theorem 3.1),
  Remark 4.1(b) (classical Ryser's theorem via $\Theta = \Gamma$), and Remark 4.2 ($P_r, P_s$-free
  restatement of Theorem 1.3).
- `Papers/arxiv_2201_04793/Corollaries.lean` — Section 5 symbol-count bounds
  (`max_lt_of_large_occ`, `card_symbols_mul_ge_of_large_occ`, `card_symbols_rat_ge_of_large_occ`,
  `card_symbols_mul_le_of_small_rho`, `card_symbols_rat_le_of_small_rho`), Corollary 5.2
  (`tfae_canCompleteRhoLatinFin_of_large_occ`), Corollary 5.3
  (`tfae_canCompleteRhoLatinFin_of_small_rho`), and Corollary 5.4
  (`canCompleteRhoLatinFin_of_two_sided_bound`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/GraphFactor/OreEquivalences.lean` — Six-way Ore bipartite $f$-factor
  equivalences (`Graph.IsBipartition.tfae_hasFFactor_ore`, cut/min/truncated-difference forms) and
  the Remark 2.4 identity (`Graph.sum_min_add_sum_sub_betweenEdgeCount_eq`), extending the canonical
  `PaperLib.Combinatorics.GraphFactor.{Multigraph,BipartiteFactor}` carriers (`Graph.HasFFactor`,
  `Graph.HasGFFactor`, `Graph.betweenEdgeCount`, `Graph.IsBipartition.hasFFactor_iff_ore`,
  `Graph.IsBipartition.hasGFFactor_iff_cymer_kano`,
  `Graph.IsBipartition.hasGFFactor_of_zero_right_iff_sdiff`,
  `Graph.IsBipartition.hasGFFactor_iff_heinrich_subset`).
- `PaperLib/Combinatorics/MultigraphDetachment/Basic.lean` — Equitable one-vertex detachment of
  edge-colored loopless multigraphs (`Graph.exists_oneVertex_detachment`).
- `PaperLib/Combinatorics/MultigraphDetachment/EquitableSplit.lean` — Bahmanian–Rodger
  equitable two-vertex detachment of edge-colored loopless multigraphs
  (`Graph.exists_twoVertex_detachment`).

## Statement Correspondence

| Source Item (`Ryser_s_Theorem_and_Latinized_Rectangles.tex`) | Lean Declaration |
| --- | --- |
| Theorem 1.1 (Eqs. (1)–(2)) | `Papers.arxiv_2201_04793.goldwasser_hilton_hoffman_ozkan` |
| Ryser necessity (Eq. (3)) | `Papers.arxiv_2201_04793.CanCompleteRhoLatinFin.ryser_ineq` |
| Definition 1.2 | `Papers.arxiv_2201_04793.IsFitting` |
| Theorem 1.3 (third column condition repaired) | `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_iff_ryser` |
| Theorem 1.3 third column condition literal erratum disproof | `Papers.arxiv_2201_04793.not_ryserColCond3Literal_witnessRectFinFour` |
| Lemma 2.1 | `Graph.exists_twoVertex_detachment` |
| Theorem 2.2 | `Papers.arxiv_2201_04793.exists_rhoLatinSquare` |
| Theorem 2.3 | `Graph.IsBipartition.tfae_hasFFactor_ore` |
| Remark 2.4 | `Graph.sum_min_add_sum_sub_betweenEdgeCount_eq`, `Papers.arxiv_2201_04793.sum_le_sum_min_iff_sum_sub_le_sdiff` |
| Theorem 3.1 | `Papers.arxiv_2201_04793.tfae_canCompleteRhoLatinFin_fullCols` |
| Section 4 detachment reduction (Eq. (10)) | `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_iff_hasAuxSubgraph` |
| Remark 4.1(a) ($s = n$ recovers Theorem 3.1) | `Papers.arxiv_2201_04793.tfae_hall_of_ryser` |
| Remark 4.1(b) (classical Ryser via $\Theta = \Gamma$) | `Papers.arxiv_2201_04793.classical_ryser_latinSquare_iff` |
| Remark 4.2 ($P_r, P_s$-free restatement) | `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_iff_ryserPos` |
| Theorem 5.1 & Eq. (14) | `Graph.IsBipartition.hasGFFactor_iff_cymer_kano`, `Graph.IsBipartition.hasGFFactor_iff_heinrich_subset`, `Graph.IsBipartition.hasGFFactor_of_zero_right_iff_sdiff` |
| Section 5 symbol-count bounds | `Papers.arxiv_2201_04793.card_symbols_rat_ge_of_large_occ`, `Papers.arxiv_2201_04793.card_symbols_rat_le_of_small_rho` |
| Corollary 5.2 | `Papers.arxiv_2201_04793.tfae_canCompleteRhoLatinFin_of_large_occ` |
| Corollary 5.3 | `Papers.arxiv_2201_04793.tfae_canCompleteRhoLatinFin_of_small_rho` |
| Corollary 5.4 | `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_of_two_sided_bound` |

## Formalization Notes

Source: Amin Bahmanian, *Ryser's Theorem for $\rho$-latin Rectangles*, `arXiv:2201.04793v1`
(`Ryser_s_Theorem_and_Latinized_Rectangles.tex`, submitted 2022-01-13).

### 1. Indexing range in the third column inequality of Theorem 1.3

- **Location**: `Ryser_s_Theorem_and_Latinized_Rectangles.tex:151` (`arXiv:2201.04793v1`).
- **Compiled statement**: In Theorem 1.3, the third column condition reads
  $$
  |J|(n-r) \geq \sum_{\ell \in [k]} \Big(b_\ell + \rho_\ell + \mu_J(\ell) \mathbin{\dotdiv} n\Big)
    + \sum_{\ell \in \bar P_s} \Big(b_\ell \mathbin{\dotdiv} \mu_{\bar J}(\ell)\Big)
    \qquad \forall J \subseteq [s],
  $$
  with the first sum indexed over all symbols $\ell \in [k]$ rather than $\ell \in P_s$ (compare
  the corresponding row condition at line 142, where the first sum is indexed over $\ell \in P_r$,
  and the derivation from Ore's theorem at line 514).
- **Counterexample and formal disproof**: Take $r = s = 1$, $n = 2$, $k = 4$,
  $\boldsymbol{\rho} = (1, 1, 1, 1)$, and the $1 \times 1$ $\boldsymbol{\rho}$-latin rectangle
  $L = (0)$ (`Papers.arxiv_2201_04793.witnessRectFinFour`). Then $L$ extends to the $2 \times 2$
  $\boldsymbol{\rho}$-latin square `witnessSquareFinFour` (`![![0, 1], ![2, 3]]`), and
  $P_s = P_1 = \emptyset$, so $\bar P_s = [4]$. Every fitting sequence $(a, b)$ has $b_0 = 0$ and
  $\sum_{\ell=1}^3 b_\ell = 1$, so some $\ell_0 \in \{1, 2, 3\}$ satisfies $b_{\ell_0} = 1$. For
  $J = \{0\}$, symbol $\ell_0$ is missing in column $0$ ($\mu_J(\ell_0) = 1$,
  $\mu_{\bar J}(\ell_0) = 0$) and contributes both
  $(b_{\ell_0} + \rho_{\ell_0} + \mu_J(\ell_0) \mathbin{\dotdiv} n) = (1 + 1 + 1) \mathbin{\dotdiv} 2 = 1$
  to the unfiltered first sum and $(b_{\ell_0} \mathbin{\dotdiv} \mu_{\bar J}(\ell_0)) = 1$ to the
  second sum, making the right-hand side at least $2 > 1 = |J|(n-r)$.
  - Formalized under standard Lean axioms in
    `Papers.arxiv_2201_04793.not_ryserColCond3Literal_witnessRectFinFour` (refuting
    `Papers.arxiv_2201_04793.RyserColCond3Literal`).
- **Repair**: Restricting the first sum to $\ell \in P_s$,
  $$
  |J|(n-r) \geq \sum_{\ell \in P_s} \Big(b_\ell + \rho_\ell + \mu_J(\ell) \mathbin{\dotdiv} n\Big)
    + \sum_{\ell \in \bar P_s} \Big(b_\ell \mathbin{\dotdiv} \mu_{\bar J}(\ell)\Big)
    \qquad \forall J \subseteq [s],
  $$
  matches line 514 and the row counterpart at line 142. This repaired condition is formalized as
  `Papers.arxiv_2201_04793.RyserColCond3`, and all downstream equivalences (Theorem 1.3
  `canCompleteRhoLatinFin_iff_ryser`, `tfae_ryserColCond_of_isFitting`, and Remarks 4.1(a) and 4.2)
  are proved with it.
