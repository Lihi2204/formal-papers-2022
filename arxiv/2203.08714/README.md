# Formalization of *Procesi's Conjecture on the Formanek-Weingarten Function is False* (`arXiv:2203.08714`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Procesi's Conjecture on the Formanek-Weingarten Function is False*
- **Author(s)**: Maciej Dołęga, Jonathan Novak
- **Copyright**: Copyright © 2022 Maciej Dołęga, Jonathan Novak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08714 (`arXiv:2203.08714v3`); DOI: https://doi.org/10.5802/crmath.391; C. R. Math. Acad. Sci. Paris, 360, 1169-1172, 2022 (Rank #126)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

Note on version pinning: `NOTICE` records `arXiv:2203.08714`
(publication date `2022-03-16`, `DOI: 10.5802/crmath.391`, *C. R. Math. Acad. Sci. Paris* 360,
1169--1172, 2022) without a separate `vN` version suffix; all module citations follow that pin.

## Scope

All definitions, theorems, rational evaluations, kernel join--cut certificates, and counterexamples
in `Papers.arxiv_2203_08714` are proved completely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
Every claim in `main.tex` is formalized on shared symmetric-group
monotone-walk, Jucys--Murphy character, join--cut recurrence, and Catalan leading-asymptotic
carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 1**: Matsumoto--Novak character--hook--content formula on $(0, 1/(d - 1))$, continuity
  and positive rational values of $M_\alpha(x)$ on $(0, 1/(d - 1))$ and at $x = 1/d$, and
  Procesi's monotonicity conjecture (`ProcesiConjecture`).
- **Section 2**: Exact dictionary monotonicity for $d = 6$ along `partitionsSix`, genus expansion
  $r = d - \ell(\alpha) + 2k$, length characterization of $M_\beta(x)/M_\alpha(x) \to 0$ as
  $x \to 0$, $d = 6$ length-inversion witness `((1, 5), (2, 2, 2))` and minimality of $d = 6$,
  Catalan product formula $m_0(\alpha) = \prod_i \mathrm{Cat}_{\alpha_i - 1}$, equal-length
  ratio limits, and the family `((1, 3^n), (2^n, n + 1))` exhibiting $\mathrm{Cat}_n / 2^n \sim
  \frac{1}{\sqrt{\pi} n^{3/2}} 2^n \to +\infty$, agreement for $1 \le n \le 4$, and reversal for
  all $n \ge 5$.
- **Section 3**: Kernel-verified join--cut certificates for all $1 \le d \le 20$, monotonicity for
  all $d \le 12$ (including Procesi's $d \le 8$ table), refutation of `ProcesiConjecture` at
  $d = 13$ (`not_procesiConjecture`), minimality of $d = 13$ (`isLeast_thirteen_not_procesiMonotoneAt`),
  exact rational values at $(1^6, 7)$ and $(1^5, 2^4)$, global uniqueness of that violating pair at
  $d = 13$ (`unique_pair_not_procesiGT_thirteen`), counterexamples for all $13 \le d \le 20$, exact
  sets $G_{13}, G_{14}, G_{15}, G_{16}$, exact cardinalities $|G_d| = 0, \dots, 0, 1, 3, 6, 11, 18,
  23, 34, 45$ for $0 \le d \le 20$ (strictly increasing on $12 \le d \le 20$), the $151$-element
  $d = 20$ monotone interval $((1, 2^2, 4, 11), (2, 5, 13)]$ intersecting $G_{20}$ solely at
  $(2, 5, 13)$ and exceeding $10 \times$ the expected relative length $1/45$ out of $p(20) = 627$,
  and the open question `ProcesiBisQuestion` (explicitly scoped to $d \ge 2$ since $|\mathcal{P}_1| = 1$
  admits no dictionary pair $\alpha > \beta$, proved in `not_exists_procesiGT_one`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2203_08714.lean` | Root export module for `Papers.arxiv_2203_08714` |
| `Papers/arxiv_2203_08714/LexOrder.lean` | Nondecreasing part representation (`ascParts`), `ProcesiGT`, `IsDictSucc`, and computable `dictSucc?` |
| `Papers/arxiv_2203_08714/PartitionTree.lean` | Bounded-depth binary partition enumeration trees (`BTree`, `ascPartsTree`), `partitionsSix`, and `d = 6, 13, 20` partition tables |
| `Papers/arxiv_2203_08714/JoinCutCert.lean` | Integer prefix tries (`PartTrie`), cleared-denominator join--cut verification (`joinCutLevel_sound`, `joinCutTower_sound`) |
| `Papers/arxiv_2203_08714/TreeAdjCert.lean` | Bounded-depth `BTree` adjacent-pair combinators (`adjAll`, `adjCount`, `adjKeys`) and partition bridges |
| `Papers/arxiv_2203_08714/SmallX.lean` | Section 1 rational positivity on $(0, 1/(d - 1))$ and all Section 2 small-$x$ asymptotic results |
| `Papers/arxiv_2203_08714/Cert1To10.lean` | Kernel join--cut certificates and Procesi monotonicity for `1 ≤ d ≤ 10` |
| `Papers/arxiv_2203_08714/Cert11To12.lean` | Kernel join--cut certificates and Procesi monotonicity for `d = 11, 12` |
| `Papers/arxiv_2203_08714/Cert13.lean` | `d = 13` join--cut certificate, exact Section 3 fractions, `G_13`, and global uniqueness |
| `Papers/arxiv_2203_08714/Cert14.lean` | `d = 14` join--cut certificate and exact failure set `G_14` (`3` partitions) |
| `Papers/arxiv_2203_08714/Cert15.lean` | `d = 15` join--cut certificate and exact failure set `G_15` (`6` partitions) |
| `Papers/arxiv_2203_08714/Cert16.lean` | `d = 16` join--cut certificate and exact failure set `G_16` (`11` partitions) |
| `Papers/arxiv_2203_08714/Cert17A.lean`–`Cert17B.lean` | Split `d = 17` join--cut certificates and `|G_17| = 18` |
| `Papers/arxiv_2203_08714/Cert18A.lean`–`Cert18B.lean` | Split `d = 18` join--cut certificates and `|G_18| = 23` |
| `Papers/arxiv_2203_08714/Cert19A.lean`–`Cert19D.lean` | Split `d = 19` join--cut certificates and `|G_19| = 34` |
| `Papers/arxiv_2203_08714/Cert20A.lean`–`Cert20D.lean` | Split `d = 20` join--cut certificates, `|G_20| = 45`, and `((1, 2^2, 4, 11), (2, 5, 13)]` interval |
| `Papers/arxiv_2203_08714/Counterexamples.lean` | `ProcesiConjecture`, refutation, `d = 13` minimality/uniqueness, `G_d` for `d ≤ 20`, `d = 20` interval, `ProcesiBisQuestion` |
| `README.md#formalization-notes` | Source discrepancy log (`None.`) |

## Upstream Reusable Infrastructure

- `PaperLib.RepresentationTheory.Weingarten.MonotoneWalk`: transposition Cayley graph $\Gamma_d$,
  Stanley--Biane labeling, monotone walks, and cycle grading.
- `PaperLib.RepresentationTheory.Weingarten.SeriesInvariance`: Jucys--Murphy conjugacy
  invariance and partition-indexed generating series $M_\alpha(x)$.
- `PaperLib.RepresentationTheory.Weingarten.CharacterFormula`: Matsumoto--Novak character--hook--content
  expansion, rationality, continuity, and positivity on $(0, 1/(d - 1))$.
- `PaperLib.RepresentationTheory.Weingarten.JoinCut`: recursive join--cut linear system and
  uniqueness at rational specializations `|q| (d - 1) < 1`.
- `PaperLib.RepresentationTheory.Weingarten.CatalanLeading`: genus expansion, length dominance,
  and Catalan product leading coefficients $m_0(\alpha)$.

## Key Formalized Results

| Source Section / Label | Lean Declaration(s) |
| :--- | :--- |
| Section 1, eq. (1.2) | `monotoneWalkSeries_eq_sum_spechtCharValue_of_mem_Ioo`, `continuousOn_and_pos_rat_monotoneWalkSeries_Ioo`, `exists_pos_rat_monotoneWalkSeries_inv_natCast` |
| Section 1,  | `ProcesiMonotoneAt`, `ProcesiConjecture` |
| Section 2, `d = 6` dictionary list | `partitionsSix`, `procesiMonotoneAt_six`, `pairwise_gt_series_partitionsSix` |
| Section 2, eqs. (2.1)--(2.2) | `exists_eq_sub_card_parts_add_two_mul_of_monotoneWalkCount_ne_zero`, `tendsto_monotoneWalkSeries_div_eq_zero_iff`, `small_x_reversal_of_procesiGT_of_card_parts_lt`, `isLeast_six_exists_procesiGT_and_card_parts_lt` |
| Section 2, eqs. (2.3)--(2.6) | `alphaThreeFamily`, `betaTwoFamily`, `catalanPartProd`, `monotoneWalkGenusCount_zero_eq_prod_ascParts`, `tendsto_monotoneWalkSeries_div_eq_prod_ascParts`, `isEquivalent_limUnder_series_div_betaTwoFamily_alphaThreeFamily`, `eventually_series_betaTwoFamily_lt_alphaThreeFamily_of_le_four`, `small_x_reversal_alphaThreeFamily_betaTwoFamily` |
| Section 3, `d ≤ 12` and `d = 13` refutation | `procesiMonotoneAt_of_le_twelve`, `not_procesiConjecture`, `isLeast_thirteen_not_procesiMonotoneAt`, `thirteen_exact_counterexample`, `failureSet_thirteen`, `unique_pair_not_procesiGT_thirteen` |
| Section 3, `13 ≤ d ≤ 20` and `G_d` | `not_procesiMonotoneAt_of_thirteen_le_twenty`, `failureSet_fourteen`, `failureSet_fifteen`, `failureSet_sixteen`, `card_failureSet_thirteen`--`card_failureSet_twenty`, `strictMonoOn_card_failureSet_Icc_12_20`, `monotoneOn_card_failureSet_Iic_20` |
| Section 3, `d = 20` monotone interval | `part20IntervalLo_mem_failureSet`, `part20IntervalHi_mem_failureSet`, `part20_interval_monotone`, `part20_interval_inter_failureSet`, `part20_interval_proportion_gt_ten_mul_expected`, `exists_monotone_interval_twenty_gt_ten_mul_expected` |
| Section 3,  | `not_exists_procesiGT_one`, `ProcesiBisQuestion` |

## Formalization Notes

Source paper: Maciej Dołęga and Jonathan Novak, *Procesi's Conjecture on the Formanek-Weingarten
Function is False*, `arXiv:2203.08714` (C. R. Math. Acad. Sci. Paris 360, 1169–1172, 2022;
DOI `10.5802/crmath.391`). Note: `NOTICE` records `arXiv:2203.08714`
(publication date `2022-03-16`) without a separate `vN` version suffix.
