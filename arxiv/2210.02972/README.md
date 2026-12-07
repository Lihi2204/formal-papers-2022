# An Explicit Upper Bound on the Number of Subgroups of a Finite Group (`arXiv:2210.02972`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Pablo Spiga, *An explicit upper bound on the number of subgroups of a finite group*,
`arXiv:2210.02972` (`main.tex`; published in *Journal of Pure and
Applied Algebra*, DOI: https://doi.org/10.1016/j.jpaa.2022.107312).

### 1. Exponent in Equation (3.2) (`main.tex` line 139)

- **Source location**: Section 3, Equation (3.2) (`main.tex` line 139), affecting Lemma 3.2
  (lines 176–177) and Lemma 3.8 (lines 267–273).
- **Note**: Equation (3.2) prints the $a \ge 6$ branch of $S(p, a)$ as
  $$S(p, a) := c(p)\, p^{\frac{a^2}{2}} \qquad \text{when } a \ge 6,$$
  whereas Remark 3.1 (`main.tex` lines 162–171) and the proof of Lemma 3.2 (`main.tex` line 181)
  derive and use $S(p, a) = c(p)\, p^{\frac{a^2}{4}}$.
  Under the literally printed exponent $a^2 / 2$ (formalized as
  `Papers.arxiv_2210_02972.literalSubgroupBoundS`):
  1. Lemma 3.2 fails at $(p, a, r) = (2, 6, 64)$, where $2$ is prime, $a \ge 1$,
     $r > 0$, and $2^6 \mid 64$, yet
     $$\mathrm{literalSubgroupBoundS}(2, 6) = c(2) \cdot 2^{18} > 2.129 \cdot 2^{18}
       > 7.3722 \cdot 2^9 = 7.3722 \cdot 2^{6 \log_2(64) / 4}.$$
  2. Lemma 3.8 fails at $(p, a, r) = (5, 6, 5^6)$, where $5$ is prime,
     $a \ge 6$, $r > 0$, $5^6 \mid r$, $\gcd(5, r / 5^6) = 1$, and $p \notin \{2, 3\}$, yet
     $$5^6 \cdot \mathrm{literalSubgroupBoundS}(5, 6) = c(5) \cdot 5^{24} > 5^{24}
       > 5^{9 \log_2 5} = 5^{6 \log_2(5^6) / 4}.$$
- **Formal counterexamples**:
  - `Papers.arxiv_2210_02972.not_literalSubgroupBoundS_le_mul_rpow` in
    `Papers/arxiv_2210_02972/GaussianSumBounds.lean`.
  - `Papers.arxiv_2210_02972.not_mul_literalSubgroupBoundS_of_six_le_or` in
    `Papers/arxiv_2210_02972/PrimePowerBounds.lean`.
- **Formalization**: `Papers.arxiv_2210_02972.subgroupBoundS` defines $S(p, a) =
  c(p)\, p^{a^2 / 4}$ for $a \ge 6$, matching Remark 3.1 and the proof of Lemma 3.2. With this
  definition, Remark 3.1 (`sum_natCast_qBinom_le_subgroupBoundS`,
  `natCard_subgroup_le_subgroupBoundS`), Lemma 3.2 (`subgroupBoundS_le_mul_rpow`), Lemma 3.8
  (`mul_subgroupBoundS_of_six_le_or`), Corollary 3.9 (`subgroupBoundS_le_or_main_or`), and
  Theorem 1.1 (`natCard_subgroup_le`) all hold under standard Lean axioms.

### 2. Minor typographical notes in Remark 3.1 and Section 4

- **Remark 3.1**: In the Gaussian binomial upper bound citing Shalev, the displayed exponent is
  printed as $C(p)\,p^{a(n-k)}$ rather than $C(p)\,p^{k(a-k)}$; the subsequent sums in Remark 3.1
  immediately use $C(p)\sum_{k=0}^a p^{k(a-k)}$, which the formalization proves directly.
- **Section 4**: In the Burnside $p$-complement step, "$R_i$ contains a normal subgroup $N$" is a
  minor typographical slip for "$R$ contains a normal subgroup $N$" (and near the end of Section 4,
  "$N$ has order relatively prime to $N$" means relatively prime to $3$). In the $a_2 = 1$,
  $\mathbf{N}_R(P_2) > P_2$ case, the factorization printed as
  $r = r^{1 - \log_2(3)} \cdot 3^{a_i \log_2(r)/4}$ has exponent $1 - \log_2(3)/4$ on the first
  factor (with $a_2 = 1$). The formalization uses the exact algebraic identities throughout.

## Source & Attribution

- **Title**: *An explicit upper bound on the number of subgroups of a finite group*
- **Author(s)**: Pablo Spiga
- **Copyright**: Copyright © 2022 Pablo Spiga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02972 (`arXiv:2210.02972v1`); DOI: https://doi.org/10.1016/j.jpaa.2022.107312; *Journal of Pure and Applied Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Pablo Spiga's paper *An explicit upper bound on the number of subgroups of
a finite group* (`arXiv:2210.02972`) in Lean 4 inside `namespace Papers.arxiv_2210_02972` on
Mathlib's canonical finite-group carriers (`Group`, `Subgroup`, `Sylow`, `IsPGroup`, and
`Nat.card`).

All definitions, remarks, intermediate lemmas, corollaries, and the main theorem are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms,
external megatheorems, or unproved hypotheses. Where the paper invokes computer-assisted finite
verifications (in Subsection 3.1, Corollary 3.9, and small-order cases of Section 4), the
formalization provides complete analytic and rational-interval proofs inside Lean 4.

The Hall–Shalev Gaussian $q$-binomial upper bound on subgroup counts of finite $p$-groups (cited in
Remark 3.1 as Corollary 4.2 of Shalev, *J. London Math. Soc.* (2) **46** (1992), 111–122) is proved
from first principles in `PaperLib.GroupTheory.PGroup.SubgroupCount` under standard Lean axioms.

## Module Map

- `Papers/arxiv_2210_02972.lean`: top-level umbrella module re-exporting the formalization.
- `Papers/arxiv_2210_02972/GaussianSumBounds.lean`: Spiga's constant $c(p) = 2.129 \, C(p)$
  (`subgroupBoundConst`), auxiliary function $S(p, a)$ (`subgroupBoundS`), Gaussian $q$-binomial
  sum bound (`sum_natCast_qBinom_le_subgroupBoundS`), Lemma 3.2 (`subgroupBoundS_le_mul_rpow`),
  refined $p = 2$ bounds, and the counterexample `not_literalSubgroupBoundS_le_mul_rpow` for the
  literal $a^2 / 2$ exponent in Equation (3.2).
- `Papers/arxiv_2210_02972/GroupReductions.lean`: Remark 3.1 $p$-group subgroup bound
  (`natCard_subgroup_le_subgroupBoundS`), Section 2 Sylow-tuple product bound
  (`natCard_subgroup_le_inv_mul_prod_subgroupBoundS`), Section 4 refined normalizer-halving product
  bound (`natCard_subgroup_le_improved_prod`), and Burnside normal $p$-complement subgroup counting
  bounds (`exists_normal_complement_natCard_subgroup_le`,
  `exists_normal_complement_natCard_subgroup_le_of_prime`,
  `exists_normal_complement_natCard_subgroup_le_of_card_eq_nine`).
- `Papers/arxiv_2210_02972/PrimePowerBounds.lean`: rational Artanh/Padé bounds for $\log_2 p$
  (`logb_two_prime_bounds`), Lemmas 3.3–3.8 (`mul_subgroupBoundS_one_le_or` through
  `mul_subgroupBoundS_of_six_le_or`), counterexample `not_mul_literalSubgroupBoundS_of_six_le_or`,
  and Section 4 prime-sum and Burnside inductive step bounds.
- `Papers/arxiv_2210_02972/ProductBounds.lean`: Spiga's product bound $f(r)$ (`subgroupProdBound`),
  Section 2 large-prime bound (`natCard_subgroup_le_of_primeFactors_gt_23`), and weighted analytic
  bounds over `oddBadPrimes`.
- `Papers/arxiv_2210_02972/CorollaryBounds.lean`: Corollary 3.9 (`subgroupBoundS_le_or_main_or`)
  and its $3$-free strengthening (`subgroupBoundS_le_or_three_free_or`).
- `Papers/arxiv_2210_02972/MainTheorem.lean`: sharper $3$-free bound
  (`natCard_subgroup_le_of_not_three_dvd`), Theorem 1.1 (`natCard_subgroup_le`), Section 1 naive
  generating-set subgroup bounds (`exists_finset_closure_eq_and_card_le_floor_logb`,
  `natCard_subgroup_le_pow_floor_logb`, `natCard_subgroup_le_rpow_logb`), elementary abelian
  $2$-group lower bound (`rpow_le_natCard_subgroup_elemAbelian_two`), Equation (2.2)
  (`mul_subgroupBoundS_le_or_le_23`), and Remark 3.1 exact $a \le 5$ polynomial identity
  (`sum_natCast_qBinom_eq_subgroupBoundS_of_le_five`).

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2210_02972`:

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, chain-length generating-set & naive subgroup bound (lines 65–66) | `exists_finset_closure_eq_and_card_le_floor_logb`, `natCard_subgroup_le_pow_floor_logb`, `natCard_subgroup_le_rpow_logb` |
| Section 1, elementary abelian $2$-group lower bound (lines 68–74) | `rpow_le_natCard_subgroup_elemAbelian_two` |
| Theorem 1.1 (lines 85–87) | `natCard_subgroup_le` |
| Section 2, Equation (2.1) (lines 98–112) | `natCard_subgroup_le_prod_isPGroup`, `natCard_subgroup_le_inv_mul_prod_subgroupBoundS`, `subgroupProdBound_eq_pow_mul_prod`, `natCard_subgroup_le_subgroupProdBound` |
| Section 2, Equation (2.2) & large-prime bound $p_1 > 23$ (lines 114–118) | `mul_subgroupBoundS_le_or_le_23`, `natCard_subgroup_le_of_primeFactors_gt_23` |
| Section 3, Equations (3.1)–(3.2) (lines 125–141) | `subgroupBoundConst`, `subgroupBoundS` |
| Remark 3.1 (lines 143–173) | `sum_natCast_qBinom_eq_subgroupBoundS_of_le_five`, `sum_natCast_qBinom_le_subgroupBoundS`, `sum_qBinom_le_subgroupBoundS`, `natCard_subgroup_le_subgroupBoundS` (with `IsPGroup.natCard_subgroup_index_eq_le_qBinom`, `IsPGroup.natCard_subgroup_le_sum_qBinom` in `PaperLib.GroupTheory.PGroup.SubgroupCount`) |
| Lemma 3.2 (lines 176–182) | `subgroupBoundS_le_mul_rpow` |
| Lemma 3.3 (lines 187–204) | `mul_subgroupBoundS_one_le_or` |
| Lemma 3.4 (lines 207–223) | `mul_subgroupBoundS_two_le_or` |
| Lemma 3.5 (lines 227–236) | `mul_subgroupBoundS_three_le_or` |
| Lemma 3.6 (lines 239–248) | `mul_subgroupBoundS_four_le_or` |
| Lemma 3.7 (lines 251–260) | `mul_subgroupBoundS_five_le_or` |
| Lemma 3.8 (lines 267–276) | `mul_subgroupBoundS_of_six_le_or` |
| Corollary 3.9 (lines 280–303) | `subgroupBoundS_le_or_main_or`, `subgroupBoundS_le_or_three_free_or` |
| Section 4 (lines 305–395) | `exists_normal_complement_natCard_subgroup_le`, `natCard_subgroup_le_improved_prod`, `natCard_subgroup_le_of_not_three_dvd`, `natCard_subgroup_le` |
