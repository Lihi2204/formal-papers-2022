# Pure Braid Group Presentations via Longest Elements (`arXiv:2208.02120v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records two minor discrepancies identified in the compiled LaTeX source of Caroline Namanya, *Pure braid group presentations via longest elements* (`arXiv:2208.02120v3`, `main.tex`), together with verified counterexamples and adjusted formulations formalized under standard Lean axioms in `Papers/arxiv-2208.02120/`.

### 1. Commutator index inequalities in Corollary 3.11 (`main.tex:1079`)

- **Compiled source (`main.tex:1076-1083`, `arXiv:2208.02120v3`)**:
  Under the bijection $z_{ij} \leftrightarrow [i, j - 1]$ ($1 \le i < j \le n + 1$), relation (1) of Corollary 3.11 states:
  > $z_{ij} z_{kl} = z_{kl} z_{ij}$ if $k \ge j + 2$, or $k \le i \le j \le l$, or $l \le k \le l \le j$.
- **Note**:
  1. For intervals $[i, j - 1]$ and $[k, l - 1]$, graph distance $\ge 2$ in $A_n$ means $(j - 1) + 2 \le k$, i.e., $k \ge j + 1$, rather than $k \ge j + 2$. Omitting $k = j + 1$ drops all distance-$2$ commuting pairs (such as $z_{12} = [1, 1]$ and $z_{34} = [3, 3]$).
  2. The reverse inclusion $[k, l - 1] \subseteq [i, j - 1]$ is $i \le k \le l \le j$, whereas $l \le k \le l \le j$ is vacuous because $k < l$. (Up to swapping $(i, j)$ and $(k, l)$, the condition $k \le i \le j \le l$ already encodes symmetric inclusion commutativity, so the omission of $k = j + 1$ is the operative obstruction.)
- **Formalized counterexample and non-isomorphism (`Papers/arxiv-2208.02120/DoubleIndex.lean`)**:
  For the literal presentation `Papers.arxiv_2208_02120.LiteralDoubleIndexGroup n` encoding the exact inequalities of `main.tex:1079-1081`, at $n = 3$ ($\mathrm{PB}_{A_3} = \mathrm{pureSubgroup}\ 4$):
  - `Papers.arxiv_2208_02120.literalDoubleIndex_not_comm_12_34` proves `literalDoubleIndexGen 3 1 2 * literalDoubleIndexGen 3 3 4 ≠ literalDoubleIndexGen 3 3 4 * literalDoubleIndexGen 3 1 2` via an explicit homomorphism into `Equiv.Perm (Fin 3)` sending $z_{12}, z_{13} \mapsto (0\ 1)$, $z_{34}, z_{24} \mapsto (1\ 2)$, and $z_{23}, z_{14} \mapsto 1$.
  - `Papers.arxiv_2208_02120.literalDoubleIndexGroup_three_not_iso` proves the stronger abstract non-isomorphism `IsEmpty (LiteralDoubleIndexGroup 3 ≃* pureSubgroup 4)` via a finite $2$-step nilpotent $2$-group on $(\mathbb{F}_2^6 \times \mathbb{F}_2^5)$ in which the commutator subgroup image has order $32$ for `LiteralDoubleIndexGroup 3` and order $\le 16$ for every homomorphism out of `pureSubgroup 4`.
- **Adjusted formulation (`Papers/arxiv-2208.02120/DoubleIndex.lean`)**:
  Replacing relation (1) with $k \ge j + 1 \lor (k \le i \land j \le l) \lor (i \le k \land l \le j)$ defines `Papers.arxiv_2208_02120.DoubleIndexGroup n`, and `Papers.arxiv_2208_02120.doubleIndexEquiv` proves `DoubleIndexGroup n ≃* pureSubgroup (n + 1)` for every $n \in \mathbb{N}$ (matching relation (2) of `main.tex:1080-1081` verbatim).

### 2. Commutator count in the `PB_{A_4}` Example (`main.tex:1181`)

- **Compiled source (`main.tex:1142-1190`, `arXiv:2208.02120v3`)**:
  In the explicit example for $\mathrm{PB}_{A_4}$ on $10$ generators $\{a, b, c, d, e, f, g, h, i, j\}$, line 1181 states:
  > There are $29$ commutator relations, together with the 6 box relations.
- **Note**:
  Among the $\binom{10}{2} = 45$ unordered pairs of distinct connected subgraphs of $A_4$, exactly $10$ pairs have graph distance $1$ and $5$ pairs properly overlap without inclusion, leaving $45 - 15 = 30$ unordered commuting pairs rather than $29$. The $6$ explicit box relations (`main.tex:1183-1188`) are exact.
- **Formalized verification (`Papers/arxiv-2208.02120/Presentation.lean`)**:
  - `Papers.arxiv_2208_02120.a4_commutator_count` proves that the cardinality of unordered commuting pairs of distinct generators in `ConnSubgraph 4` is `30`, and `Papers.arxiv_2208_02120.a4_commutator_count_ne_29` proves it is `≠ 29`.
  - `Papers.arxiv_2208_02120.a4_box_count` confirms there are `6` box relations, and `Papers.arxiv_2208_02120.a4PresEquiv` establishes `A4PresGroup ≃* pureSubgroup 5` using the $30$ commuting pairs and the exact $6$ box relations from `main.tex:1183-1188`.

## Source & Attribution

- **Title**: *Pure braid group presentations via longest elements*
- **Author(s)**: Caroline Namanya
- **Copyright**: Copyright © 2023 Caroline Namanya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02120 (`arXiv:2208.02120v3`); DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033; *Journal of Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Caroline Namanya, *Pure braid group presentations via longest elements* (`arXiv:2208.02120v3`). The paper establishes a new presentation of the type-$A_n$ pure braid group $\mathrm{PB}_{A_n}$ generated by the squared longest elements $\ell_{\mathscr{A}}^2$ indexed by connected subgraphs $\mathscr{A} \subseteq A_n$, subject to far-away and inclusion commutativity together with length-five palindromic box relations, and shows that for dihedral Artin groups of type $I_n$ ($n \ge 4$) the analogous squared longest elements of parabolic subgroups fail to generate $\mathrm{PB}_{I_n}$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. Two minor discrepancies in the compiled source (the commutator index inequalities in Corollary 3.11 and the commutator count `29` vs. `30` in Example 3.13 for $\mathrm{PB}_{A_4}$) are documented with verified counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv-2208.02120.lean](Papers/arxiv_2208_02120/): umbrella export module re-exporting all seven submodules.
- [Defs.lean](Papers/arxiv_2208_02120/Defs.lean): canonical `TauCeti.BraidGroup` notation (`genS`, `ascProd`, `descProd`, `braidRev`), sub-interval half/full twists (`subHalfTwist`, `subFullTwist`), Artin pure braid generators (`artinSigma`, `artinPureGen`), and connected subgraphs (`ConnSubgraph n`, `intervalDist`, `ConnSubgraph.Sub`, `ConnSubgraph.Compatible`, `ConnSubgraph.span`, `ConnSubgraph.fullTwist`).
- [ClassicalPresentation.lean](Papers/arxiv_2208_02120/ClassicalPresentation.lean): the classical Artin–Fadell–Van Buskirk presentation `ClassicalGroup n` on generators $A_{i,j}$ and conjugation relations $R_1$, together with the isomorphism `classicalEquiv n : ClassicalGroup n ≃* pureSubgroup (n + 1)` proved by induction via Artin combing.
- [LongestRelations.lean](Papers/arxiv_2208_02120/LongestRelations.lean): Section 2.2 and Section 3.1 identities for $\ell_{i,j}$ and $\ell_{i,j}^2$, generation of $\mathrm{PB}_{A_n}$ by $\{\ell_{\mathscr{A}}^2\}$, sweep-commutation and power identities, $\mathfrak{C}/\mathfrak{D}$ decompositions, and Proposition 3.8 (commutator and box relations in `BraidGroup (n + 1)`).
- [WellDefinedHom.lean](Papers/arxiv_2208_02120/WellDefinedHom.lean): the connected-subgraph presentation `NewPresGroup n` and Lemma 3.9 constructing `phiHom n : ClassicalGroup n →* NewPresGroup n`.
- [Presentation.lean](Papers/arxiv_2208_02120/Presentation.lean): the main presentation theorem `newPresEquiv n : NewPresGroup n ≃* pureSubgroup (n + 1)` (Theorem 1.2 / Theorem 3.10), the $\binom{n+2}{5}$ box-relation count (`card_boxTuple`), Remark 3.12 for $A_8$, and the explicit $10$-generator presentation `a4PresEquiv : A4PresGroup ≃* pureSubgroup 5` for $\mathrm{PB}_{A_4}$ (including `a4_commutator_count` $= 30$ and `a4_box_count` $= 6$).
- [DoubleIndex.lean](Papers/arxiv_2208_02120/DoubleIndex.lean): Corollary 3.11, providing the sharp repaired double-index presentation `doubleIndexEquiv n : DoubleIndexGroup n ≃* pureSubgroup (n + 1)` together with the $n = 3$ literal-statement counterexample `literalDoubleIndex_not_comm_12_34` and abstract non-isomorphism `literalDoubleIndexGroup_three_not_iso`.
- [DihedralType.lean](Papers/arxiv_2208_02120/DihedralType.lean): Section 3.3 on dihedral Artin groups of type $I_n$, constructing `DihedralArtinGroup n`, `DihedralWeylGroup n ≃* DihedralGroup n`, and `DihedralPureBraidGroup n`, proving the abelianization rank lower bound `≥ n` (`abelianization_dihedralPureBraid_card_ge`, `dihedralPureBraid_encard_ge`), and proving non-generation by parabolic squared longest elements for `n ≥ 4` (`wallMonodromySubgroup_ne_top`, `cor_not_gen`).

## Main Results Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2208_02120`) | Module |
|---|---|---|
| §2.1 Classical presentation of $\mathrm{PB}_{A_n}$ | `ClassicalGroup`, `classicalEquiv` | `ClassicalPresentation.lean` |
| Lemma 2.2 | `subHalfTwist_eq_mul_descProd`, `subHalfTwist_eq_ascProd_mul`, `subHalfTwist_mul_subHalfTwist` | `LongestRelations.lean` |
| Corollary 2.3 | `subFullTwist_eq_desc_asc_mul`, `subFullTwist_eq_conjDescAscProd_mul`, `subFullTwist_eq_conjAscDescProd_mul` | `LongestRelations.lean` |
| Proposition 2.4 | `artinPureGen_eq_subFullTwist` | `LongestRelations.lean` |
| Corollary 2.5 | `pureSubgroup_eq_closure_subFullTwist` | `LongestRelations.lean` |
| Lemma 3.1 | `commute_descProd_ascProd_subHalfTwist`, `commute_ascProd_descProd_subHalfTwist` | `LongestRelations.lean` |
| Lemma 3.2 | `subFullTwist_eq_descProd_pow`, `subFullTwist_eq_ascProd_pow` | `LongestRelations.lean` |
| Notation 3.5, Lemma 3.6, Corollary 3.7, Lemma 3.3 | `frakC`, `frakD`, `frakC_eq_frakD`, `conjDescAscProd_eq_frakC`, `conjAscDescProd_eq_frakD`, `frakC_eq_frakD_box` | `LongestRelations.lean` |
| Proposition 3.8 | `ConnSubgraph.fullTwist_comm_of_dist`, `ConnSubgraph.fullTwist_comm_of_sub`, `ConnSubgraph.fullTwist_box_rel` | `LongestRelations.lean` |
| Lemma 3.9 | `NewPresGroup`, `phiHom`, `phiHom_classicalGen` | `WellDefinedHom.lean` |
| Theorem 1.2 / Theorem 3.10 | `newPresEquiv`, `card_boxTuple` | `Presentation.lean` |
| Corollary 3.11 (repaired + literal disproof; see `## Formalization Notes`) | `doubleIndexEquiv`, `literalDoubleIndex_not_comm_12_34`, `literalDoubleIndexGroup_three_not_iso` | `DoubleIndex.lean` |
| Remark 3.12 | `remarkA8_dist_two_iff`, `remarkA8_compatible_iff`, `remarkA8_compatible_card` | `Presentation.lean` |
| Example 3.13 ($\mathrm{PB}_{A_4}$; see `## Formalization Notes` for count `30` vs. `29`) | `A4PresGroup`, `a4_commutator_count`, `a4_box_count`, `a4PresEquiv` | `Presentation.lean` |
| Section 3.3 dihedral abelianization rank lower bound (`main.tex:1217,1229`) | `abelianization_dihedralPureBraid_card_ge`, `dihedralPureBraid_card_ge`, `dihedralPureBraid_encard_ge` | `DihedralType.lean` |
| Corollary 3.15 (Section 3.3) | `wallMonodromySubgroup_ne_top`, `cor_not_gen` | `DihedralType.lean` |
