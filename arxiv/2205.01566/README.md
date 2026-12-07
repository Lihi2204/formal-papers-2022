# The Exact Order of Discrepancy for Levin's Normal Number in Base 2

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Roswitha Hofer and Gerhard Larcher
- **Title**: *The exact order of discrepancy for Levin's normal number in base 2*
- **Publication**: *Journal de Théorie des Nombres de Bordeaux*, DOI `10.5802/jtnb.1271` (2024)
- **arXiv**: [`arXiv:2205.01566v3`](https://arxiv.org/abs/2205.01566v3) (submitted 2022-05-03, updated 2022-08-25)
- **Umbrella module**: `Papers/arxiv_2205_01566.lean` (`Papers.arxiv_2205_01566`)

## Source & Attribution

- **Title**: *The exact order of discrepancy for Levin's normal number in base 2*
- **Author(s)**: Roswitha Hofer, Gerhard Larcher
- **Copyright**: Copyright © 2022 Roswitha Hofer, Gerhard Larcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01566v3 (`arXiv:2205.01566v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, unconditional formalization of `arXiv:2205.01566v3` in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported
megatheorems and zero open-conjecture hypotheses. All declarations are placed inside
`namespace Papers.arxiv_2205_01566` and reuse canonical shared `PaperLib` carriers
(`Fin.radixBlockToNat`, `Fin.radixBlockEquiv`, `Real.IsNormalInBase`, `Matrix.symmPascalInf`,
`Real.IsEquidistributedModOne`, `NumberTheory.Discrepancy.seqExtremeDiscrepancy`, and
`NumberTheory.Discrepancy.seqStarDiscrepancy`).

In addition to every definition, lemma, proposition, corollary, remark, and theorem of Hofer and
Larcher (Sections 1–4), all cited results from M. B. Levin (*Acta Arithmetica* **88**(2), 99–111,
1999) invoked in the paper—namely the unimodularity of contiguous initial-column submatrices
$A_{k, t}$ of the Pascal matrix (Levin's Lemma 4), the single-block discrepancy formula
$\gamma \cdot 2^m \cdot 2^{2^m} + \varepsilon \cdot 2^m$ with $|\varepsilon| < 5$ (Levin's
Corollary 2, Eq. (55), stated as Lemma 1), and Levin's upper bound
$D_N(\{2^n \alpha\}) = O((\log N)^2 / N)$ together with the base-$2$ normality of $\alpha$
(Levin's Theorem 2)—are proved from scratch under standard Lean axioms.

## Section-to-Module Mapping

| Paper section | Module(s) | Main Lean declarations (`Papers.arxiv_2205_01566`) |
| :--- | :--- | :--- |
| Section 1: Introduction, normality in base $2$, discrepancy $D_N$, block-interval bounds (Equations (1)–(2)), elementary $\Omega((\log N) / N)$ lower bound, and statement of Theorem 1 | `NormalDiscrepancy.lean`, `LowerBound.lean` | `blockNat`, `blockNatEquiv`, `blockValue`, `BlockLt`, `BlockLe`, `digitBlock`, `IsNormalBase2`, `IsUniformlyDistributedIco`, `seqDiscrepancy`, `isNormalInBase_two_imp_isNormalBase2`, `isNormalBase2_iff_block_interval`, `isUniformlyDistributedIco_iff_tendsto_seqDiscrepancy`, `isNormalBase2_iff_isUniformlyDistributedIco`, `abs_block_freq_sub_le_seqDiscrepancy`, `abs_Ico_freq_sub_le_of_block_bound`, `seqDiscrepancy_le_of_block_bound`, `frequently_log_div_le_seqDiscrepancy_fract_two_pow`, `exists_pos_frequently_seqDiscrepancy_levinNumber_ge`, `exists_pos_infinite_seqDiscrepancy_levinNumber_ge` |
| Section 2: Construction of Levin's normal number $\alpha$, Lemma 1, Lemma 2, and Levin's upper bound | `LevinNumber.lean`, `LevinDiscrepancy.lean` | `levinBlockLen`, `levinBlockStart`, `levinSubblockDigit`, `levinDigits`, `isProperDigits_levinDigits`, `levinNumber`, `digits_levinNumber`, `fract_two_pow_mul_levinNumber`, `exists_block_count_Ico_zero_eq`, `card_exceptional_dyadic_le_two_pow_succ`, `exists_const_seqDiscrepancy_levinNumber_le`, `isNormalBase2_levinNumber`, `isNormalInBase_two_levinNumber` |
| Section 3: Properties of the modulo-$2$ Pascal matrix $P$, Lemmas 3–7, Corollary 1, Remark 1, and Proposition 1 | `PascalMatrix.lean` | `pascalEntry`, `pascalBlockA`, `det_pascalBlockInt`, `det_pascalBlockA`, `isUnit_pascalBlockA`, `pascalBlockB`, `pascalRowC`, `pascalRowD`, `xiVec`, `barZero`, `barOne`, `stackedBarVec`, `sum_Icc_choose_modEq_two`, `pascalMatrixDm`, `relOnes_pascalMatrixDm`, `dotProduct_pascalRowC_stackedBarVec`, `sum_choose_mul_choose_modEq_two`, `sum_range_succ_choose_mul_choose_modEq_zero`, `sum_range_choose_mul_choose_modEq_of_lt`, `sum_range_choose_mul_choose_modEq`, `pascalRowC_eq_xiVec_vecMul_pascalBlockA`, `pascalRowD_eq_xiVec_vecMul_pascalBlockB_add`, `xiVec_last_of_odd`, `pascalRowC_vecMul_inv_pascalBlockA`, `schur_pascalRowD_dotProduct_stackedBarVec` |
| Section 4: Proof of Theorem 1 via block widths $w_l$, exceptional-free dyadic cell $Z$, recursive interval $J = J_M \cup \dots \cup J_0$, excess sum over $D_m$ (Equations (5)–(7)), and exact order $\Theta((\log N)^2 / N)$ | `ExcessParameters.lean`, `LowerBound.lean` | `levinM`, `levinWidth`, `levinBlockOffset`, `levinHighMultiplier`, `levinHighMultiplier_bit_eq_stackedBarVec`, `exists_dyadic_subinterval_disjoint_exceptional`, `levinGammaBit`, `levinMaxCount`, `sum_levinMaxCount_ge_of_twenty_le`, `levinSampleSize`, `levinInterval`, `levinInterval_length_lt`, `card_block_levinSubinterval_ge`, `card_block_prefixUnion_levinSubinterval_ge`, `levinTailUnion_length_le`, `exists_pos_interval_excess_levinSampleSize`, `exists_pos_frequently_seqExtremeDiscrepancy_levinNumber_ge`, `exists_pos_frequently_seqStarDiscrepancy_levinNumber_ge`, `exact_order_seqDiscrepancy_levinNumber`, `exact_order_levinNumber` |

## Formalization Notes

None.
