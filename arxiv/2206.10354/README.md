# Remark on a paper by Wu (`arXiv:2206.10354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All statements formalized from Elchin Hasanalizade, *Remark on a paper by Wu*
(`arXiv:2206.10354v1`, `2022-06-14`, `main.tex`) compile faithfully in
Lean 4 without statement discrepancies.

## Source & Attribution

- **Title**: Remark on a paper by Wu
- **Author**: Elchin Hasanalizade
- **Copyright**: Copyright © 2022 Elchin Hasanalizade
- **Source**: <https://arxiv.org/abs/2206.10354> (`arXiv:2206.10354v1`, 2022-06-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>; legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source preprint is provided
  as-is and without warranties of any kind.
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2206_10354/` and the
  umbrella module `Papers/arxiv_2206_10354.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating and formalizing its mathematical definitions, statements,
  and arguments in Lean 4. No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope & Methodology

This formalization proves Wu's conjecture unconditionally
(`Papers.arxiv_2206_10354.wu_conjecture`, `Papers.arxiv_2206_10354.wu_conjecture_int`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or custom
axioms. All paper declarations live strictly in `namespace Papers.arxiv_2206_10354`.

In `main.tex`, Hasanalizade's prose proof invokes Weingartner's
short-interval estimate (`arXiv:2105.13568v2`, Corollary 5) for the prefix-bounded practical
subset $\mathcal{A}$ (`Papers.arxiv_2206_10354.IsPrefixBoundedPractical`). To avoid relying on
an unformalized analytic number theory estimate, this Lean formalization establishes Wu's
conjecture unconditionally under standard Lean axioms using Stewart's characterization of practical
numbers (`Nat.IsPractical.mul_of_le_one_add_sigma` in
`PaperLib.NumberTheory.PracticalNumbers.Stewart`), Bertrand's postulate, and the divergence of
the sum of prime reciprocals (`Nat.exists_isPractical_sigma_one_div_gt`). At the same time,
Hasanalizade's auxiliary set $\mathcal{A}$ (`HasanalizadeSet.lean`), Weingartner short-interval
comparison and asymptotic growth lemmas, real-to-integer half-interval correspondence, endpoint
parity obstruction, and half-interval stitching lemma with a joint-hypothesis non-vacuity witness
at `n = 8, k = 1` (`WuConjecture.lean`) are all formalized completely.

Historical background citations appearing in the introduction of `main.tex` (Saias 1997,
Margenstern 1991, Weingartner 2020's asymptotic constant $1.336073 < c < 1.336077$, Melfi 1996, and
Wu 2020's earlier bound for $n \ge 4$) are not included as separate Lean theorems, whereas Stewart's
1954 characterization and basic properties of practical numbers are provided in
`PaperLib.NumberTheory.PracticalNumbers.Basic` and
`PaperLib.NumberTheory.PracticalNumbers.Stewart`.

## Modules & Main Declarations

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2206_10354.lean` | Umbrella module re-exporting `HasanalizadeSet` and `WuConjecture` |
| `Papers/arxiv_2206_10354/HasanalizadeSet.lean` | Auxiliary set $\mathcal{A}$ (`Papers.arxiv_2206_10354.IsPrefixBoundedPractical`), prime-product characterization (`isPrefixBoundedPractical_iff_prod`), inclusion $\mathcal{A} \subseteq \mathrm{Practical}$ (`IsPrefixBoundedPractical.isPractical`), power/squaring/`2^a` closure (`pow`, `sq`, `two_pow`, `mul_two_pow`), and strict-inclusion witness `6` (`isPractical_and_not_isPrefixBoundedPractical_six`) |
| `Papers/arxiv_2206_10354/WuConjecture.lean` | Interval endpoint identities (`half_step_sq_sub_eq`, `succ_sq_sub_succ_eq`, `ceil_sq_sub_quarter_eq`, `floor_sq_add_self_add_quarter_eq`), real-to-integer half-interval correspondence (`mem_Icc_half_step_sq_iff`, `mem_Icc_succ_sq_sub_iff`), Weingartner interval comparison and divergence (`rpow_weingartner_le_sqrt`, `tendsto_weingartner_lower_bound`), endpoint parity bound and sharpness (`card_filter_isPractical_endpoints_le_two`, `card_filter_isPractical_endpoints_one`), half-interval stitching and non-vacuity witness (`card_filter_isPractical_Ioo_sq_ge_of_half_intervals`, `card_filter_isPractical_Ioo_sq_ge_of_half_intervals_witness`), unconditional proofs of Wu's conjecture (`wu_conjecture`, `wu_conjecture_int` with `IsPracticalInt`), and concrete witness for `n = 4` (`three_le_card_filter_isPractical_Ioo_sq_four`) |

## Source Correspondence

- **Introduction — Stewart's characterization (`main.tex:100–104`)**:
  `PaperLib.NumberTheory.PracticalNumbers.Stewart` (`Nat.isPractical_iff_stewart`,
  `Nat.isPractical_iff_stewart_prod`).
- **Conjecture (`main.tex:119–121`)**: `Papers.arxiv_2206_10354.wu_conjecture`,
  `Papers.arxiv_2206_10354.wu_conjecture_int`.
- **Definition of $\mathcal{A}$, $\mathcal{A} \subseteq \mathrm{Practical}$, and squaring closure
  (`main.tex:124–133`)**: `Papers.arxiv_2206_10354.IsPrefixBoundedPractical`,
  `Papers.arxiv_2206_10354.isPrefixBoundedPractical_iff_prod`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.isPractical`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.sq`.
- **Weingartner interval comparison & divergence (`main.tex:128`)**:
  `Papers.arxiv_2206_10354.rpow_weingartner_le_sqrt`,
  `Papers.arxiv_2206_10354.tendsto_weingartner_lower_bound`.
- **Interval arithmetic, real-to-integer transfer, endpoint obstruction, and interval stitching
  (`main.tex:129–133`)**: `Papers.arxiv_2206_10354.half_step_sq_sub_eq`,
  `Papers.arxiv_2206_10354.succ_sq_sub_succ_eq`,
  `Papers.arxiv_2206_10354.ceil_sq_sub_quarter_eq`,
  `Papers.arxiv_2206_10354.floor_sq_add_self_add_quarter_eq`,
  `Papers.arxiv_2206_10354.mem_Icc_half_step_sq_iff`,
  `Papers.arxiv_2206_10354.mem_Icc_succ_sq_sub_iff`,
  `Papers.arxiv_2206_10354.card_filter_isPractical_endpoints_le_two`,
  `Papers.arxiv_2206_10354.card_filter_isPractical_Ioo_sq_ge_of_half_intervals`.
