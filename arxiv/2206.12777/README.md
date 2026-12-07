# Hermitian Adjacency Matrices of Mixed Multigraphs (`arXiv:2206.12777v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bo-Jun Yuan, Shaowei Sun, and Dijian Wang,
*Hermitian adjacency matrices of mixed multigraphs* (`arXiv:2206.12777v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no extra axioms or `sorry`.

## Source & Attribution

- **Title**: *Hermitian adjacency matrices of mixed multigraphs*
- **Author(s)**: Bo-Jun Yuan, Shaowei Sun, Dijian Wang
- **Copyright**: Copyright © 2022 Bo-Jun Yuan, Shaowei Sun, Dijian Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12777 (`arXiv:2206.12777v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Coverage**: All definitions, observations, figures, lemmas, propositions, theorems,
  corollaries, remarks, and structural examples compiled in `main.tex`
  (Sections 1–4) are formalized inside `namespace Papers.arxiv_2206_12777` on canonical
  `Graph α β` and `Matrix` types, under standard Lean axioms.
- **Definition 3.1 note**: For simple mixed graphs, matrix conjugation
  $N(M'') = D^{-1} N(M') D$ ($D_{vv} \in \mathfrak{W}$) and edge-wise switching
  $N_{e''_{uv}} = D_{uu}^{-1} N_{e'_{uv}} D_{vv}$ are equivalent
  (`MixedMultigraph.IsSimple.areMatrixThreeWaySwitching_iff`). For multigraphs with parallel
  edges, edge-wise switching implies matrix conjugation, while the converse fails as shown by
  `areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching`. Using edge-wise switching
  (`MixedMultigraph.AreThreeWaySwitching`) as the primary notion, all downstream structural
  results in Sections 3 and 4 hold for general mixed multigraphs; see [Formalization Notes](#formalization-notes).
- **Natural generalizations**: Theorem 3.3, Lemma 3.4, Corollary 3.5, Theorem 3.10, Theorem 3.12,
  Theorem 4.1, Lemma 4.2, and Remark 4.3 are proved without unnecessary vertex-finiteness
  hypotheses (and Theorem 3.3 and Theorem 3.12 are also proved without connectedness via spanning
  forests, alongside their connected formulations). Theorem 4.4 holds for finite connected
  multigraphs of cyclomatic number $k \ge 1$.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2206_12777.lean`](Papers/arxiv_2206_12777/) | Root export importing all twelve modules |
| [`SixthRoot.lean`](Papers/arxiv_2206_12777/SixthRoot.lean) | Primitive sixth root $\omega$, cyclic group $\mathfrak{W}$, sector uniqueness, six-case rotations |
| [`Defs.lean`](Papers/arxiv_2206_12777/Defs.lean) | `DirectedMultigraph`, Mohar's $N^\alpha$, `MixedMultigraph`, $N(M)$, characteristic polynomial, cospectrality, antispectrality |
| [`CycleValue.lean`](Papers/arxiv_2206_12777/CycleValue.lean) | Mixed walk weight `walkWeight`, cycle value $\nu(C)$, rotation/reversal invariance, Observation 2.2 |
| [`Sachs.lean`](Papers/arxiv_2206_12777/Sachs.lean) | `IsIsolatedEdgeGraph`, `IsCycleGraph`, `cycleGraphValue`, `IsSachsSubgraph`, parity laws |
| [`SachsPermWalks.lean`](Papers/arxiv_2206_12777/SachsPermWalks.lean) | Cycle-walk subgraphs, support-permutation expansion of $c_i$, iterated cycle walks |
| [`SachsLocalPairs.lean`](Papers/arxiv_2206_12777/SachsLocalPairs.lean) | Valid `(σ, φ)` permutation-edge pairs and local component sums on $K_2$ and $C_k$ |
| [`SachsTheorem.lean`](Papers/arxiv_2206_12777/SachsTheorem.lean) | Theorem 2.1: Sachs Coefficient Theorem |
| [`SachsApplications.lean`](Papers/arxiv_2206_12777/SachsApplications.lean) | Theorem 2.3, Remark 2.4, Corollary 2.5, Proposition 2.6, non-bipartite $C_3$ antispectral witness |
| [`Switching.lean`](Papers/arxiv_2206_12777/Switching.lean) | Definition 3.1 (`AreThreeWaySwitching` & `AreMatrixThreeWaySwitching`), simple equivalence, Proposition 3.2 |
| [`SwitchingCharacterization.lean`](Papers/arxiv_2206_12777/SwitchingCharacterization.lean) | Definition 3.1 multigraph counterexample, Lemma 3.4, fundamental cycles, Lemma 4.2, Theorem 3.3, Corollary 3.5 |
| [`AdmissiblePartition.lean`](Papers/arxiv_2206_12777/AdmissiblePartition.lean) | `SixPartition`, `IsAdmissiblePartition`, graphic switching, Figure 1, Theorem 3.6 |
| [`CospectralClasses.lean`](Papers/arxiv_2206_12777/CospectralClasses.lean) | Converse (Definition 3.7, Proposition 3.8), switching equivalence (Definition 3.9, Theorem 3.10, Remark 3.11), Theorems 3.12 & 4.1, Remark 4.3, Theorem 4.4 & $C_3$ sharpness |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2206_12777` |
| :--- | :--- |
| §1 (lines 148–162): Mohar's $N^\alpha(D)$, $\alpha = \mathrm{i}$ vs $\omega$ on digon | `DirectedMultigraph`, `DirectedMultigraph.moharAdjMatrix`, `DirectedMultigraph.moharAdjMatrix_I_digonFinTwo_eq_isolatedFinTwo`, `DirectedMultigraph.moharAdjMatrix_sixthRootOmega_digonFinTwo_offdiag` |
| §1 (lines 127–192), §2.1 (line 203): $M=(V,E,A)$, simple, $N(M)$, $\Phi(M,\lambda)$, cospectral, antispectral | `MixedMultigraph`, `MixedMultigraph.IsSimple`, `MixedMultigraph.edgeWeight`, `MixedMultigraph.hermitianAdjMatrix`, `MixedMultigraph.hermitianAdjMatrix_apply_piecewise`, `MixedMultigraph.charpoly`, `MixedMultigraph.spectrumMultiset`, `MixedMultigraph.AreCospectral`, `MixedMultigraph.AreAntispectral` |
| §2.1 Eq. (2.1) & $\nu(C)$ (lines 208–232) | `MixedMultigraph.walkWeight`, `MixedMultigraph.forwardArcCount`, `MixedMultigraph.backwardArcCount`, `MixedMultigraph.cycleValue`, `MixedMultigraph.cycleValue_eq_two_mul_cos`, `MixedMultigraph.cycleValue_reverse`, `MixedMultigraph.walkWeight_rotate` |
| §2.1 Theorem 2.1 (lines 237–242) | `MixedMultigraph.charpolyCoeff_eq_sum_sachsWeight`, `MixedMultigraph.charpoly_eq_sum_sachsWeight` |
| §2.2 Observation 2.2 (lines 250–262) | `MixedMultigraph.cycleValue_eq_two_iff_mod_six`, `MixedMultigraph.cycleValue_eq_neg_two_iff_mod_six`, `MixedMultigraph.cycleValue_eq_one_iff_mod_six`, `MixedMultigraph.cycleValue_eq_neg_one_iff_mod_six`, `MixedMultigraph.cycleValue_ne_zero` |
| §2.2 Theorem 2.3 (lines 266–291) | `MixedMultigraph.areAntispectral_ofGraph_iff`, `MixedMultigraph.ofGraph_areAntispectral_iff` |
| §2.2 Remark 2.4 (lines 294–296) | `MixedMultigraph.areCospectral_ofGraph_iff` |
| §2.2 Corollary 2.5 (lines 298–302) | `MixedMultigraph.areCospectral_of_isBridge_edgeWeight_eq`, `MixedMultigraph.areCospectral_of_isBridge_change` |
| §2.2 Proposition 2.6 (lines 304–306) | `MixedMultigraph.IsForest.areCospectral_of_underlyingGraph_eq` |
| §3 Definition 3.1 (lines 315–320) | `MixedMultigraph.AreThreeWaySwitching`, `MixedMultigraph.AreMatrixThreeWaySwitching`, `MixedMultigraph.IsSimple.areMatrixThreeWaySwitching_iff`, `areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching` |
| §3 Proposition 3.2 (lines 326–328) | `MixedMultigraph.AreMatrixThreeWaySwitching.areCospectral`, `MixedMultigraph.AreThreeWaySwitching.areCospectral` |
| §3 Theorem 3.3 (lines 340–343) | `MixedMultigraph.areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq_of_connected`, `MixedMultigraph.areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq` |
| §3 Lemma 3.4 (lines 376–386) | `MixedMultigraph.IsTree.areThreeWaySwitching`, `MixedMultigraph.IsForest.areThreeWaySwitching` |
| §3 Corollary 3.5 (lines 422–427) | `MixedMultigraph.IsPositive`, `MixedMultigraph.areThreeWaySwitching_ofGraph_iff_isPositive` |
| §3 Admissible partition & Figure 1 (lines 431–576) | `SixPartition`, `MixedMultigraph.IsAdmissiblePartition`, `MixedMultigraph.partitionSwitch`, `fig1MixedGraph`, `fig1Partition_isAdmissible`, `fig1MixedGraph_partitionSwitch_edges` |
| §3 Theorem 3.6 (lines 578–585) | `MixedMultigraph.areCospectral_partitionSwitch` |
| §3 Definition 3.7 (lines 587–589) | `MixedMultigraph.converse`, `MixedMultigraph.converse_hermitianAdjMatrix`, `MixedMultigraph.converse_areCospectral` |
| §3 Proposition 3.8 (lines 594–596) | `MixedMultigraph.converse_cycle_walkWeight` |
| §3 Definition 3.9 (lines 601–604) | `MixedMultigraph.AreSwitchingEquiv` |
| §3 Theorem 3.10 (lines 611–621) | `equivalence_areSwitchingEquiv` |
| §3 Remark 3.11 (lines 623–625) | `MixedMultigraph.areSwitchingEquiv_iff_threeWay_or_converse_threeWay` |
| §3 Theorem 3.12 (lines 630–632) | `MixedMultigraph.areSwitchingEquiv_iff_forall_isCycle_walkWeight_eq_or_star_of_connected`, `MixedMultigraph.areSwitchingEquiv_iff_forall_isCycle_walkWeight_eq_or_star` |
| §4 Fundamental cycle basis (line 683) | `fundamentalCycle`, `fundamentalCycleBasis`, `fundamentalCycle_injective` |
| §4 Theorem 4.1 (lines 686–688) | `MixedMultigraph.areSwitchingEquiv_iff_forall_fundamentalCycle` |
| §4 Lemma 4.2 (lines 692–705) | `MixedMultigraph.areThreeWaySwitching_iff_forall_fundamentalCycle` |
| §4 Remark 4.3 (lines 716–720) | `MixedMultigraph.forall_isCycle_walkWeight_eq_iff_forall_fundamentalCycle`, `MixedMultigraph.forall_isCycle_walkWeight_eq_star_iff_forall_fundamentalCycle` |
| §4 Essential vectors & Theorem 4.4 (lines 724–741) | `essentialVector`, `essentialVectorSet`, `AreConjugateEquiv`, `cospectralClassCount`, `switchingClassCount`, `cospectralClassCount_le_switchingClassCount`, `switchingClassCount_le_bound`, `cospectralClassCount_le_bound`, `cospectralClassCount_le_switchingClassCount_le_bound`, `cycleThreeGraph_cospectralClassCount_and_switchingClassCount` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2206_12777
lake exe axioms --module Papers.arxiv_2206_12777
```

## Formalization Notes

This section records discrepancies between the compiled LaTeX text of
Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency matrices of
mixed multigraphs* (`arXiv:2206.12777v1`), and the formal statements proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Definition 3.1 (`main.tex:315–320`) — Matrix Conjugation vs. Edge-Wise Three-Way Switching on Multigraphs

* **Compiled source text (`main.tex:315–320`, `arXiv:2206.12777v1`)**:
  Definition 3.1 introduces three-way switching between two mixed multigraphs
  $M'$ and $M''$ with the same underlying graph by requiring a diagonal matrix
  $D$ with diagonal entries $D_{vv} \in \mathfrak{W} = \{\omega^i \mid 0 \le i \le 5\}$
  such that $N(M'') = D^{-1} N(M') D$, and writes:
  *"or equivalently, $N_{e''_{uv}} = D^{-1}_{uu} N_{e'_{uv}} D_{vv}$ for any
  corresponding edges $e'_{uv}$ and $e''_{uv}$."*
* **Formal status**:
  * **Edge-wise implies matrix conjugation (all mixed multigraphs)**:
    `Papers.arxiv_2206_12777.MixedMultigraph.AreThreeWaySwitching.areMatrixThreeWaySwitching`
    (in [Switching.lean](Papers/arxiv_2206_12777/Switching.lean)) proves that edge-wise switching
    $N_{e''_{uv}} = D^{-1}_{uu} N_{e'_{uv}} D_{vv}$ always implies matrix
    conjugation $N(M'') = D^{-1} N(M') D$.
  * **Equivalence holds on simple mixed graphs**:
    `Papers.arxiv_2206_12777.MixedMultigraph.IsSimple.areMatrixThreeWaySwitching_iff`
    (in [Switching.lean](Papers/arxiv_2206_12777/Switching.lean)) proves the claimed equivalence under
    the additional hypothesis that the underlying graph is simple (at most one
    edge between any pair of vertices).
  * **Converse fails on general mixed multigraphs with parallel edges**:
    Between two vertices $u$ and $v$, the matrix entry $N(M)_{uv}$ sums the
    edge weights of all edges joining $u$ and $v$. Swapping the orientation types
    of two parallel edges between $u$ and $v$ leaves the summed entry $N_{uv}$
    unchanged while altering individual edge weights and mixed-cycle weights.
* **Verified counterexample**:
  `Papers.arxiv_2206_12777.areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching`
  (in [SwitchingCharacterization.lean](Papers/arxiv_2206_12777/SwitchingCharacterization.lean)) builds
  a 3-vertex connected loopless multigraph
  `parallelSwitchCounterexampleGraph` (`Fin 3` vertices, `Fin 4` edges, with
  two parallel edges `0` and `1` between `0` and `1`) together with two mixed
  multigraphs `parallelSwitchCounterexampleLeft` (`0` undirected, `1` directed
  $0 \to 1$) and `parallelSwitchCounterexampleRight` (`0` directed $0 \to 1$,
  `1` undirected). Both satisfy `AreMatrixThreeWaySwitching` (their Hermitian
  adjacency matrices are equal, witnessed by $D = I$), whereas
  `¬ parallelSwitchCounterexampleLeft.AreThreeWaySwitching parallelSwitchCounterexampleRight`
  because edge-wise switching cannot preserve both parallel edges simultaneously
  (and the 3-cycle using the directed parallel edge changes cycle weight).
* **Repair and downstream impact**:
  Defining three-way switching for general mixed multigraphs by the edge-wise
  condition `MixedMultigraph.AreThreeWaySwitching` (keeping
  `MixedMultigraph.AreMatrixThreeWaySwitching` as the matrix-conjugation
  relation) preserves every downstream theorem in Sections 3 and 4:
  Proposition 3.2 holds for both relations, and Theorem 3.3,
  Lemma 3.4, Corollary 3.5, Theorem 3.6, Theorem 3.10, Remark 3.11, Theorem 3.12,
  Theorem 4.1, Lemma 4.2, Remark 4.3, and Theorem 4.4 hold in full generality
  for all mixed multigraphs under `AreThreeWaySwitching`.
