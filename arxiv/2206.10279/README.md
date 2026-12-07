# A Complete Metric Space Without Non-Trivial Separable Lipschitz Retracts (`arXiv:2206.10279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petr Hájek and Andrés Quilis, *A complete metric space without non-trivial
separable Lipschitz retracts* (`arXiv:2206.10279v1`, submitted 2022-06-21; published in *Journal of
Functional Analysis*, 2023, DOI `10.1016/j.jfa.2023.109941`).

## Formalization Notes

The following three minor discrepancies were encountered in the source preprint of
Petr Hájek and Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz
retracts* (`arXiv:2206.10279v1`). None affects the validity of Theorem A or the overall proof
structure; the first two are accompanied below by Lean counterexamples and the amended statements
used in the formalization, and the third is a minor Lipschitz-constant slip repaired directly.

### 1. Proposition 2.10, item (4), second clause (Section 2.3)

- **Source statement**: After establishing that $T_\gamma$ contains no nontrivial interval, item (4)
  states: *"Consequently, if $(x, x + \delta) \cap T_\gamma \neq \emptyset$ for some
  $x \in [0, 1]$ and $\delta > 0$, then $(x, x + \delta)$ contains infinitely many of gaps of
  $T_\gamma$."*
- **Note**: Two removed open gap intervals $G^\gamma_i$ and $G^\gamma_j$ can share an
  endpoint $p \in T_\gamma$, making $p$ an isolated point of $T_\gamma$ (which occurs whenever the
  length $\gamma_0$ equals $q_m - q_0$ for some rational $q_m > q_0$ and the subsequent gap
  lengths are sufficiently small that a later gap opens at $q_m$). Choosing $(x, x + \delta)$ small
  enough around $p$ yields $(x, x + \delta) \cap T_\gamma = \{p\} \neq \emptyset$, while
  $(x, x + \delta)$ contains no gap of $T_\gamma$ at all.
- **Lean counterexample**: `Papers.arxiv_2206_10279.exists_deltaSeq_Ioo_nonempty_no_gaps` in
  `Papers/arxiv_2206_10279/Threads/FatCantor.lean` constructs an explicit $\gamma \in \Delta$,
  $x \in [0, 1]$, and $\delta > 0$ with $(x, x + \delta) \cap T_\gamma \neq \emptyset$ and no gap
  interval $G^\gamma_i \subseteq (x, x + \delta)$.
- **Formalized statement**: Replacing nonemptiness of $(x, y) \cap T_\gamma$ by positive Lebesgue
  measure $0 < \lambda((x, y) \cap T_\gamma)$ implies that $(x, y)$ contains infinitely many gap
  intervals of $T_\gamma$, proved as `Papers.arxiv_2206_10279.infinite_gaps_in_Ioo_of_pos_volume`
  in `Papers/arxiv_2206_10279/Threads/FatCantor.lean`. Note also that Proposition 2.11 requires
  only that $T_\gamma$ has empty interior (proved directly via `interior_fatThreadSet_eq_empty`),
  not the faulty second clause.

### 2. Proposition 3.3 (Section 3)

- **Source statement**: For a Lipschitz map $F \colon T \to M$, a maximal extended interval $I$
  with respect to $F$ and a closed subset $N \subseteq M$, and $s \in N$ to which both extremes of
  $I$ are bound in $N$, the replacement map $\widehat{F}$ equal to $s$ on $I$ and $F$ on
  $T \setminus I$ is stated to satisfy $\|\widehat{F}\|_{\mathrm{Lip}} = \|F\|_{\mathrm{Lip}}$.
- **Note**: Collapsing $F$ to the constant $s$ on $I$ can strictly decrease the optimal
  Lipschitz constant (for instance, when $I = T$, $\widehat{F}$ is constant with
  $\|\widehat{F}\|_{\mathrm{Lip}} = 0 < \|F\|_{\mathrm{Lip}}$). The proof in Section 3
  in fact concludes $\|\widehat{F}\|_{\mathrm{Lip}} \le \|F\|_{\mathrm{Lip}}$.
- **Lean counterexample**: `Papers.arxiv_2206_10279.exists_replaceMaximal_strict_lt_lip` in
  `Papers/arxiv_2206_10279/ThreadingSpace.lean` constructs on `ThreadingSpace (1 / 2)` a fat
  Cantor thread $T$, a non-constant Lipschitz map $F$ ($\neg \mathrm{LipschitzWith}\ 0\ F$), and a
  maximal extended interval $I$ with both extremes bound to `anchorA` such that
  `replaceMaximal F I anchorA` is $0$-Lipschitz.
- **Formalized statement**: Every Lipschitz constant $K$ of $F$ is preserved as an upper bound for
  $\widehat{F}$ ($\mathrm{LipschitzWith}\ K\ F \Rightarrow
  \mathrm{LipschitzWith}\ K\ (\mathrm{replaceMaximal}\ F\ I\ s)$), proved as
  `Papers.arxiv_2206_10279.lipschitzWith_replaceMaximal` in
  `Papers/arxiv_2206_10279/ThreadingSpace.lean`.

### 3. Claim 1, part (A) (Section 4.4)

- **Source statement**: In the limit-ordinal case of Claim 1, for a Lipschitz map
  $F \colon T \to \operatorname{Sk}(\beta)$ with $\|F\|_{\mathrm{Lip}} < 2K$ whose image stays
  within distance $1/8$ of $\operatorname{Sk}(\widehat{\beta})$ for some $\widehat{\beta} < \beta$,
  composing $F$ with the $1$-Lipschitz retraction $P_{\widehat{\beta}}$ onto
  $\operatorname{Sk}(\widehat{\beta})$ (Proposition 4.3) is stated to yield a $K$-Lipschitz map
  $P_{\widehat{\beta}} \circ F$.
- **Note**: Since $P_{\widehat{\beta}}$ is $1$-Lipschitz and $F$ is only assumed to satisfy
  $\|F\|_{\mathrm{Lip}} < 2K$, the composition $P_{\widehat{\beta}} \circ F$ preserves the
  Lipschitz constant of $F$ ($\|P_{\widehat{\beta}} \circ F\|_{\mathrm{Lip}} \le \|F\|_{\mathrm{Lip}} < 2K$)
  rather than reducing it to $K$.
- **Formalized statement**: `Papers.arxiv_2206_10279.ConflictData.reduceOrder_limit` in
  `Papers/arxiv_2206_10279/Skein/ReductionClaim.lean` preserves the input Lipschitz constant
  $L \le 2K$ (and hence $L < 2K$), which suffices for the transfinite descent in
  `Papers/arxiv_2206_10279/Skein/MainTheorem.lean`.

## Source & Attribution

- **Title**: *A complete metric space without non-trivial separable Lipschitz retracts*
- **Author(s)**: Petr Hájek, Andrés Quilis
- **Copyright**: Copyright © 2022 Petr Hájek, Andrés Quilis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10279 (`arXiv:2206.10279v1`, submitted 2022-06-21); published in *Journal of Functional Analysis* (2023), DOI: https://doi.org/10.1016/j.jfa.2023.109941
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, facts,
and claims in Sections 1–4 of the source preprint (`arXiv:2206.10279v1`), culminating in
**Theorem A**: there exists a complete metric space $M$ of cardinality continuum such that every
non-singleton closed separable subset of $M$ fails to be a Lipschitz retract of $M$.

All declarations reside in `namespace Papers.arxiv_2206_10279` and are re-exported by
`Papers/arxiv_2206_10279.lean`.

Three minor discrepancies in auxiliary statements (Proposition 2.10(4), Proposition 3.3, and
Claim 1(A)) are documented with amended statements (and Lean counterexamples where applicable) in
`## Formalization Notes`.

## Module & Source Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2206_10279/Threads/Basic.lean` | Sections 2.1–2.3 | `RThread`, `ExtendedInterval`, `RThread.IsGap`, `lipschitzWith_iff_of_thread` (Proposition 2.1), `abs_sub_le_of_no_large_gap` (Lemma 2.2), `exists_monotone_lipschitzWith_of_endpoints` (Proposition 2.3), `lipschitzWith_clampSubthread` (Proposition 2.4), `exists_gap_jumpsOver` (Lemma 2.5), `abs_sub_le_mul_gapLength_of_jumpsOver` (Lemma 2.6), `sweeping`, `volume_sweeping_lt`, `lt_mul_gapLength_of_not_subset_sweeping` (Proposition 2.7), `not_exists_lipschitzWith_separated` (Remark 2.9), `exists_subthread_lipschitzWith_dense_endpoints` (Proposition 2.12) |
| `Papers/arxiv_2206_10279/Threads/NoLipschitz.lean` | Section 2.2 | `HasSmallGaps`, `exists_seq_no_lipschitzWith_of_no_interval`, `exists_seq_no_lipschitzWith` (Theorem 2.8) |
| `Papers/arxiv_2206_10279/Threads/FatCantor.lean` | Section 2.3 | `DeltaSeq`, `fatThreadSet`, `fatThread`, `one_half_lt_volume_fatThreadSet`, `isGap_fatThread_iff`, `interior_fatThreadSet_eq_empty`, `infinite_gaps_in_Ioo_of_pos_volume`, `exists_deltaSeq_Ioo_nonempty_no_gaps` (Proposition 2.10 + formalization note), `exists_isClopen_mem_diam_lt` (Proposition 2.11) |
| `Papers/arxiv_2206_10279/Threads/Reverse.lean` | Sections 2.1–2.3 & 4.1 | `RThread.reverse`, `RThread.reverseIso`, `isGap_reverse_iff`, `hasSmallGaps_reverse`, `hasSmallGaps_fatThread` |
| `Papers/arxiv_2206_10279/Attachment.lean` | Sections 3 & 4.1 | `Attachment` (amalgamation of complete metric spaces along isometric anchor sets), `Attachment.completeSpace`, `IsBoundTo`, `MetricChainLimit` |
| `Papers/arxiv_2206_10279/ThreadingSpace.lean` | Section 3 | `AnchorPair`, `ThreadingSpace`, `ThreadingSpace.card_eq_continuum`, `IsMaximalExtendedInterval`, `replaceMaximal`, `lipschitzWith_replaceMaximal`, `exists_replaceMaximal_strict_lt_lip` (Proposition 3.3 + formalization note) |
| `Papers/arxiv_2206_10279/Skein/Construction.lean` | Section 4.1 | Transfinite construction of `SkeinSpace β` for all `β : Ordinal.{0}`, `SkOmega1`, `card_skOmega1` (`#SkOmega1 = 𝔠`), `skSub`, `skGen`, `skOrd`, `skOrdSet`, `skSuccEquiv` |
| `Papers/arxiv_2206_10279/Skein/Threads.lean` | Section 4.1 | Pair-thread inclusions `inclPairThread`, open thread interiors `pairThreadInterior`, anchor-distance identities, oriented skein threads `skeinThread` / `inclSkeinThread` |
| `Papers/arxiv_2206_10279/Skein/FirstReduction.lean` | Section 4.2 | `exists_chain_dist_le_half` (Lemma 4.1), `not_exists_lipschitz_retraction_of_isolated` (Proposition 4.2), `exists_ne_mem_ball_of_lipschitz_retraction` |
| `Papers/arxiv_2206_10279/Skein/SecondReduction.lean` | Section 4.3 | `openBallSet`, `ancestors`, `ancestor`, `IsBetaStable`, `existsUnique_ancestor_of_mem_openBallSet`, `dist_eq_dist_ancestor_add`, `dist_eq_of_ancestor_ne`, `ancestor_ancestor_eq`, `isBetaStable_openBallSet` (Proposition 4.4), `exists_oneLipschitz_retraction_openBallSet` (Proposition 4.3), `exists_separable_ancestor_closed` (Lemma 4.5), `exists_countable_threads_covering_succ_gen` (Lemma 4.6) |
| `Papers/arxiv_2206_10279/Skein/ConflictThread.lean` | Section 4.4 (Part 1) | `exists_anchor_pair_and_succ_ord` (Fact 1), `exists_clopen_sep_skSub`, `not_exists_lipschitz_into_skSub_of_small_gaps` (Fact 2), `ConflictData` and `exists_conflictData` (Facts 1–5), `ConflictData.exists_large_gap_of_crossing` |
| `Papers/arxiv_2206_10279/Skein/ReductionClaim.lean` | Section 4.4 (Part 2) | `ConflictData.reduceOrder_limit` (Claim 1(A) + formalization note), `ConflictData.reduceOrder_succ_unified`, `ConflictData.reduceOrder_succ_lt` (Claim 1(B)), `ConflictData.reduceOrder_succ_eq` (Claim 1(C)) |
| `Papers/arxiv_2206_10279/Skein/MainTheorem.lean` | Section 1 & Section 4.4 | `not_exists_lipschitz_retraction_skOmega1`, `not_exists_lipschitz_retraction_subtype_skOmega1`, `exists_complete_metric_space_no_nontrivial_separable_lipschitz_retract` (**Theorem A**), `exists_nontrivial_closed_separable_skOmega1` |
| `Papers/arxiv_2206_10279.lean` | — | Umbrella module re-exporting all 13 modules |

## Main Headline Statements

- `Papers.arxiv_2206_10279.exists_complete_metric_space_no_nontrivial_separable_lipschitz_retract`:
  there exists a complete metric space `M` of cardinality continuum (`#M = Cardinal.continuum`)
  such that for every closed, separable, non-singleton subset `S : Set M`, there is no
  `K : ℝ≥0` and `R : M → S` with `LipschitzWith K R` and `∀ x : S, R x = x`.
- `Papers.arxiv_2206_10279.not_exists_lipschitz_retraction_skOmega1`:
  directly establishes the non-existence of Lipschitz retractions onto any non-singleton separable
  subset of `SkOmega1` (deducing closedness of `S` automatically from continuity of the
  retraction).
