# Some realcompact spaces

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alan Dow, Klaas Pieter Hart, Jan van Mill, and Hans Vermeer,
*"Some realcompact spaces"* ([`arXiv:2211.16545`](https://arxiv.org/abs/2211.16545);
*Topology Proceedings* 62 (2023), 205–216), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some realcompact spaces*
- **Author(s)**: Alan Dow, Klaas Pieter Hart, Jan van Mill, Hans Vermeer
- **Copyright**: Copyright © 2022 Alan Dow, Jan van Mill, Klaas Pieter Hart, Hans Vermeer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16545 (`arXiv:2211.16545v3`); Topology Proceedings 62 (2023), 205-216 (e-published on 25-08-2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Primary TeX source**: `main.tex`

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Cardinal.ContinuumHypothesis` (`PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`), passed as an explicit `Prop` hypothesis to `Papers.arxiv_2211_16545.minKappaCStarNotCNat_eq_aleph_one_of_continuumHypothesis`.

## Scope and Main Results

All formalizable compiled mathematical definitions, constructions, propositions, examples, and
proofs in `arXiv:2211.16545` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Open Question 1 (`minKappaCStarNotCNat`, the minimum cardinal
$\kappa$ such that $\mathbb{R}^\kappa$ contains a closed $C^*$-embedded non-$C$-embedded copy of
$\mathbb{N}$) is defined explicitly together with the paper's bounds $\aleph_0 < \kappa \le
\mathfrak{c}$ and its resolution $\kappa = \aleph_1$ under the explicit hypothesis
`Cardinal.ContinuumHypothesis`:

- **Closed Copies of $\mathbb{N}$ in Realcompact Spaces and Powers of $\mathbb{R}$ (`Katetov.lean`, `RealPowers.lean`)**:
  - `realcompact_exists_closed_discrete_cEmbedded_countable_infinite`: every subset $A$ of a
    realcompact space $X$ with non-compact closure contains a countably infinite closed discrete
    $C$-embedded subset (Proposition 2.1).
  - `union_isCEmbedded_of_isClosedCopyOfNat` and
    `union_isCStarEmbedded_of_isCEmbedded_isCStarEmbedded`: binary unions of closed copies of
    $\mathbb{N}$ in Tychonoff spaces preserve $C$-embedding when both are $C$-embedded, and
    $C^*$-embedding when one is $C$-embedded and the other is $C^*$-embedded (Questions (1) and (3)).
  - `exists_t35Space_isPseudocompact_closedCopyOfNat_cStar_not_union_cStar`: Katětov's space
    $\mathbb{K} = \beta\mathbb{R} \setminus \mathbb{N}^*$ and its double quotient along
    $\mathbb{K} \setminus \mathbb{R}$ give two closed $C^*$-embedded copies of $\mathbb{N}$ in a
    pseudocompact Tychonoff space whose union is a closed copy of $\mathbb{N}$ that is not
    $C^*$-embedded (Question (2) in Tychonoff spaces).
  - `exists_realcompact_closedCopyOfNat_cStar_not_c_iff_exists_pi_real`,
    `exists_uniform_countable_factor_of_isCEmbedded_pi_real`,
    `countable_factor_varies_of_isCStarEmbedded_of_not_isCEmbedded_pi_real`: equivalence between
    realcompact examples and closed copies of $\mathbb{N}$ in powers $\mathbb{R}^\kappa$, and
    uniform vs. function-dependent countable-coordinate factorization.
- **Classical Planks, $\mathbb{J}$, and $P$ (`Helpers.lean`, `PlankJ.lean`, `PlankP.lean`)**:
  - `isRealcompactSpace_iff_zeroSetUltrafilter`: zero-set ultrafilter characterization of
    realcompactness.
  - `TychonoffPlank`, `DieudonnePlank`, `PlankJ`, and `PlankP`: non-normality, failure of
    $C^*$-embedding of $T$ and $R$ in $\mathbb{J}$, $C^*$-embedding without $C$-embedding of $R$
    in $P = ((\omega_1 + 1) \times \beta\omega_0) \setminus (\{\omega_1\} \times \omega_0^*)$,
    and failure of realcompactness and pseudocompactness for both $\mathbb{J}$ and $P$.
- **The Plank $\mathbb{V}$ and the Absolute of $\mathbb{J}$ (`PlankV.lean`, `PlankVMaps.lean`)**:
  - `isCStarEmbedded_plankVRight`, `not_isCEmbedded_plankVRight`, `isRealcompactSpace_plankV`:
    the plank $\mathbb{V} = (\beta\omega_1 \times \beta\omega_0) \setminus
    (\omega_1^* \times \omega_0^*)$ is realcompact, and its closed right-hand edge
    $R = \omega_1^* \times \omega_0$ is $C^*$-embedded but not $C$-embedded.
  - `isProperMap_plankVToPlankJ`, `instExtremallyDisconnectedPlankV`,
    `isIliadisAbsolute_plankVToPlankJ`: the canonical projection $\mathbb{V} \to \mathbb{J}$ is
    proper and irreducible onto the non-realcompact space $\mathbb{J}$, and $\mathbb{V}$ is
    extremally disconnected and realizes the Iliadis absolute of $\mathbb{J}$.
- **The Realcompact Plank $\mathbb{A}$ and Consequences (`TreeCompactification.lean`, `CantorSplitting.lean`, `PlankA.lean`, `PlankASubsets.lean`, `QuotientPlank.lean`, `CompactTreePlank.lean`)**:
  - `isClosedCopyOfNat_plankARight`, `isCStarEmbedded_plankARight`,
    `not_isCEmbedded_plankARight`, `isRealcompactSpace_plankA`: in
    $\mathbb{A} = (\mathfrak{C} \times D) \cup \bigcup_{x \in 2^\omega} \{x\} \times K_x$, the
    right-hand side $R = \{\infty\} \times D$ is a closed copy of $\mathbb{N}$ that is
    $C^*$-embedded but not $C$-embedded, while $\mathbb{A}$ is realcompact.
  - `isCEmbedded_plankABranchSet`, `exists_infinite_antichain_not_isCEmbedded`,
    `mk_continuousMap_plankA_eq_continuum`, `exists_closedCopyOfNat_cStar_not_c_in_pi_real_continuum`,
    `aleph0_lt_minKappaCStarNotCNat`, `minKappaCStarNotCNat_le_continuum`,
    `minKappaCStarNotCNat_eq_aleph_one_of_continuumHypothesis`: explicit $C$-embedded branch sets $N_x$, infinite
    antichains, $|C(\mathbb{A}, \mathbb{R})| = \mathfrak{c}$, embedding into
    $\mathbb{R}^{\mathfrak{c}}$, and Question 1 cardinal bounds.
  - `exists_realcompact_two_isClosedCopyOfNat_isCStarEmbedded_not_union`,
    `exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_continuum`: doubling $\mathbb{A}$ along
    its top line $T$ gives a realcompact space with two closed $C^*$-embedded copies of $\mathbb{N}$
    whose union is a closed copy of $\mathbb{N}$ that is not $C^*$-embedded, and hence such a copy
    in $\mathbb{R}^{\mathfrak{c}}$.
  - `isRealcompactSpace_compactTreePlank`, `isClosedCopyOfNat_compactTreePlankRight`,
    `not_isCStarEmbedded_compactTreePlankRight`: replacing $\beta D$ by $cD$ yields a realcompact
    plank $(\mathfrak{C} \times D) \cup \{\langle x, x\rangle : x \in 2^\omega\}$ whose right-hand
    edge $R$ is a closed copy of $\mathbb{N}$ that is not $C^*$-embedded.

## Formalization Notes

Three minor statement discrepancies in the compiled source `main.tex`
(`arXiv:2211.16545`) were identified and resolved during formalization:

1. **Introduction (`main.tex:112`) vs. Section 3 (`main.tex:371–372`): Pseudocompactness of $\mathbb{J}$**
   In the informal overview in the Introduction (`main.tex:112`), the text remarks of $\mathbb{J}$
   that *"The latter is pseudocompact"*, whereas Section 3 (`\label{sec.J-variation}`,
   `main.tex:371–372`) states and proves: *"The space $\mathbb{J}$ is not pseudocompact either: the
   diagonal $\{\langle n, n\rangle : n \in \omega_0\}$ is a clopen discrete subset."* The Section 3
   statement holds: in `Papers/arxiv_2211_16545/PlankJ.lean`, `isClopen_plankJDiag` and
   `isClosedCopyOfNat_plankJDiag` verify that `plankJDiag` is clopen and infinite discrete, and
   `not_isPseudocompact_plankJ` proves `¬ IsPseudocompact PlankJ`.

2. **Section 5 (`main.tex:570`): Fiber identity $K_x = \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$**
   In Section 5 (`\label{sec:another.plank}`, subsection *"$R$ is not $C$-embedded"*,
   `main.tex:570`), the proof writes $K_x = \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$ for
   the fiber $K_x = \{u \in D^* : e(u) = x\}$. While the nonempty inclusion
   $\emptyset \neq \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\} \subseteq K_x$ holds
   (`iInter_closure_branchTail_subset_treeFiber` and `nonempty_iInter_closure_branchTail` in
   `Papers/arxiv_2211_16545/TreeCompactification.lean`), equality fails for every $x \in 2^\omega$:
   the off-branch sequence $s_n = (x|_n)^\frown \neg x(n)$ enters every wedge $U(x, m)$ for
   $n \ge m$ while remaining disjoint from $\{x|_i : i \in \omega\}$, so any accumulation point
   $u \in \bigcap_n \mathrm{cl}_{\beta D}\{s_i : i \ge n\}$ belongs to
   $K_x \setminus \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$
   (`exists_mem_treeFiber_notMem_iInter_closure_branchTail` and
   `treeFiber_ne_iInter_closure_branchTail`). The exact fiber characterization is
   $K_x = \bigcap_n \mathrm{cl}_{\beta D}\{s \in D : x|_n \subseteq s\}$
   (`treeFiber_eq_iInter_closure_wedge`), and the downstream theorem that $R$ is not $C$-embedded
   in $\mathbb{A}$ holds as stated via the nonempty inclusion (`not_isCEmbedded_plankARight` in
   `Papers/arxiv_2211_16545/PlankA.lean`).

3. **Section 5 (`main.tex:658–659`): Infinite antichains in $2^{<\omega}$**
   After showing that each branch set $N_x = \{\langle \infty, \eta_D(x|_n)\rangle : n \in \omega\}$
   is $C$-embedded in $\mathbb{A}$, `main.tex:658–659` remarks: *"In a similar fashion every
   infinite antichain in $2^{<\omega}$ yields an infinite $C$-embedded subset as well."* Under the
   existential reading—that every infinite antichain (in fact every infinite subset)
   $A \subseteq 2^{<\omega}$ contains an infinite subset $S \subseteq A$ whose copy in $R$ is
   $C$-embedded—this holds (`exists_infinite_subset_isCEmbedded` in
   `Papers/arxiv_2211_16545/PlankASubsets.lean`), and the full copy of $A$ is $C$-embedded
   whenever $A$ has at most countably many branch accumulation points in $2^\omega$
   (`isCEmbedded_plankARightSubset_of_countable_branch_closure`). Under the literal full-antichain
   reading, however, an infinite antichain accumulating on the uncountable Cantor boundary
   `cantorSplitFrontier` yields a closed copy of $\mathbb{N}$ in $R$ that is not $C$-embedded in
   $\mathbb{A}$ (`exists_infinite_antichain_not_isCEmbedded` in
   `Papers/arxiv_2211_16545/PlankASubsets.lean`).

## Module Map

| Source section (`main.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Background on $C$-/$C^*$-embedding & countable-factor factorization | `PaperLib/Topology/ContinuousMap/CEmbedded.lean` | `IsCEmbedded`, `IsClosedCopyOfNat`, `exists_countable_factor_pi_real`, `exists_isClosedCopyOfNat_isCEmbedded_subset_of_not_isCompact_closure`, `isCStarEmbedded_union_of_isCEmbedded_isCStarEmbedded` |
| Core carriers (`lines 146–160, 327–336, 378–381, 420–428, 512–545`) | `Papers/arxiv_2211_16545/Defs.lean` | `DiscreteOmega1`, `TychonoffPlank`, `DieudonnePlank`, `PlankJ`, `PlankP`, `PlankV`, `BinarySeq`, `TreeCompactification`, `CantorLindelof` |
| Shared ultrafilter, ordinal, and plank helpers (`lines 132–136, 146–160`) | `Papers/arxiv_2211_16545/Helpers.lean` | `isRealcompactSpace_iff_zeroSetUltrafilter`, `not_separatedNhds_of_plank`, `DiscreteOmega1.modTwo`, `not_isRealcompactSpace_of_closedCopyOfNat` |
| Section 2: Context (`lines 165–243`) | `Papers/arxiv_2211_16545/Katetov.lean` | `realcompact_exists_closed_discrete_cEmbedded_countable_infinite`, `union_isCEmbedded_of_isClosedCopyOfNat`, `union_isCStarEmbedded_of_isCEmbedded_isCStarEmbedded`, `KatetovSpace`, `KatetovDouble`, `exists_t35Space_isPseudocompact_closedCopyOfNat_cStar_not_union_cStar` |
| Section 2: Closed copies of $\mathbb{N}$ in powers of $\mathbb{R}$ (`lines 245–323`) | `Papers/arxiv_2211_16545/RealPowers.lean` | `exists_realcompact_closedCopyOfNat_cStar_not_c_iff_exists_pi_real`, `exists_uniform_countable_factor_of_isCEmbedded_pi_real`, `countable_factor_varies_of_isCStarEmbedded_of_not_isCEmbedded_pi_real` |
| Section 1 & Section 3: Planks and $\mathbb{J}$ (`lines 139–163, 325–373`) | `Papers/arxiv_2211_16545/PlankJ.lean` | `not_normalSpace_tychonoffPlank`, `not_normalSpace_dieudonnePlank`, `not_isCStarEmbedded_plankJTop`, `not_isCStarEmbedded_plankJRight`, `not_isRealcompactSpace_plankJ`, `not_isPseudocompact_plankJ` |
| Section 3: The intermediate plank $P$ (`lines 374–411`) | `Papers/arxiv_2211_16545/PlankP.lean` | `isCStarEmbedded_plankPRight`, `not_isCEmbedded_plankPRight`, `plankPZeroSetFilter`, `not_isRealcompactSpace_plankP`, `not_isPseudocompact_plankP` |
| Section 4: The plank $\mathbb{V}$ (`lines 414–489`) | `Papers/arxiv_2211_16545/PlankV.lean` | `isCStarEmbedded_plankVRight`, `not_isCEmbedded_plankVRight`, `isRealcompactSpace_plankV` |
| Section 4: Proper irreducible map and Iliadis absolute (`lines 490–506`) | `Papers/arxiv_2211_16545/PlankVMaps.lean` | `plankVToPlankJ`, `isProperMap_plankVToPlankJ`, `isIrreducibleMap_plankVToPlankJ`, `instExtremallyDisconnectedPlankV`, `isIliadisAbsolute_plankVToPlankJ`, `plankVGleasonAbsoluteHomeomorph` |
| Section 5: Binary tree compactification $cD$ and fibers $K_x$ (`lines 512–524, 570`) | `Papers/arxiv_2211_16545/TreeCompactification.lean` | `treeStoneCechMap`, `treeFiber`, `treeFiber_eq_iInter_closure_wedge`, `exists_mem_treeFiber_notMem_iInter_closure_branchTail`, `treeFiber_ne_iInter_closure_branchTail` |
| Section 5: Cantor splitting and horizontal $P$-space $\mathfrak{C}$ (`lines 525–536, 705–711`) | `Papers/arxiv_2211_16545/CantorSplitting.lean` | `exists_disjoint_open_common_frontier_cantor`, `countable_some_ne_infty_of_continuous_cantorLindelof`, `mk_continuousMap_cantorLindelof_eq_continuum` |
| Section 5: The plank $\mathbb{A}$ (`lines 538–643`) | `Papers/arxiv_2211_16545/PlankA.lean` | `plankASet`, `isClosedCopyOfNat_plankARight`, `isCStarEmbedded_plankARight`, `not_isCEmbedded_plankARight`, `isRealcompactSpace_plankA` |
| Section 5: Branch sets, antichains, $|C(\mathbb{A})| = \mathfrak{c}$, Question 1 (`lines 644–673, 295–313`) | `Papers/arxiv_2211_16545/PlankASubsets.lean` | `isCEmbedded_plankABranchSet`, `exists_infinite_subset_isCEmbedded`, `exists_infinite_antichain_not_isCEmbedded`, `mk_continuousMap_plankA_eq_continuum`, `minKappaCStarNotCNat`, `minKappaCStarNotCNat_eq_aleph_one_of_continuumHypothesis` |
| Section 5: Union of two closed $C^*$-embedded copies of $\mathbb{N}$ (`lines 674–691`) | `Papers/arxiv_2211_16545/QuotientPlank.lean` | `PlankADouble`, `isCStarEmbedded_plankADoubleRight`, `not_isCStarEmbedded_plankADoubleRight_union`, `isRealcompactSpace_plankADouble`, `exists_realcompact_two_isClosedCopyOfNat_isCStarEmbedded_not_union`, `exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_continuum` |
| Section 5: Compact-tree plank (`lines 694–719`) | `Papers/arxiv_2211_16545/CompactTreePlank.lean` | `CompactTreePlank`, `isClosedCopyOfNat_compactTreePlankRight`, `isRealcompactSpace_compactTreePlank`, `not_isCStarEmbedded_compactTreePlankRight`, `exists_realcompact_plank_closedCopyOfNat_not_isCStarEmbedded` |
| Umbrella export | `Papers/arxiv_2211_16545.lean` | Exports all 14 paper modules |
