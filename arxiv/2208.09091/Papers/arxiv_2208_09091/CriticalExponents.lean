module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.CriticalExponents.Limits

/-!
# Thermodynamic Potentials, Stage Sums, and Critical Exponents (`arXiv:2208.09091v1`)

Umbrella module re-exporting the thermodynamic potentials, continuant stage partition sums, and
stage, subsystem, full-system, and truncated critical dimensional exponents for
`arXiv:2208.09091v1` (Sections 1, 2.3, 3, and 4):

- `Papers.arxiv_2208_09091.CriticalExponents.Defs`: potentials `singlePotential`,
  `prodPotential`, and `mixedPotential`, cylinder-variation bounds, stage sums `singleStageSum`,
  `prodStageSum`, and `mixedStageSum`, continuant bridges, submultiplicativity and Khintchine
  supermultiplicativity, critical exponent definitions, finite-alphabet root equations, and
  Section 3 comparison bridges.
- `Papers.arxiv_2208_09091.CriticalExponents.Limits`: geometric stage-sum decay above critical
  exponents, truncation convergence as $n \to \infty$ and $M \to \infty$, strict $(1 / 2, 1)$
  interior bounds, the fixed-point law $s_{B^{s_0(B)}} = s_0(B)$, comparison identities for
  $g_{B_1, B_2}$, continuity on $(1, \infty)$ and $(1, \infty)^2$, and boundary limits at $1^+$
  and $+\infty$.

## Main declarations

- `singlePotential`, `prodPotential`, `mixedPotential`
- `singleStageSum`, `prodStageSum`, `mixedStageSum`
- `singleStageExp`, `mixedStageExp`, `singleSubExp`,
  `mixedSubExp`, `singleCritExp`, `prodCritExp`,
  `mixedCritExp`, `singleTruncStageExp`, `singleTruncExp`,
  `mixedTruncStageExp`, `mixedTruncExp`
- `singleStageSum_singleTruncStageExp_eq_one`,
  `mixedStageSum_mixedTruncStageExp_eq_one`, `mixedStageSum_mul_self_eq`,
  `mixedStageSum_at_singleTruncStageExp`,
  `singleTruncStageExp_le_mixedTruncStageExp_iff`,
  `le_rpow_mixedTruncStageExp_of_le`
- `exists_lt_one_singleStageSum_le_pow_of_gt`,
  `exists_lt_one_prodStageSum_le_pow_of_gt`,
  `exists_lt_one_mixedStageSum_le_pow_of_gt`
- `half_lt_singleCritExp_and_lt_one`, `half_lt_prodCritExp_and_lt_one`,
  `singleCritExp_rpow_prodCritExp`, `mixedCritExp_rpow_prodCritExp`,
  `prodCritExp_le_mixedCritExp_of_le`,
  `mixedCritExp_le_singleCritExp_of_le`
- `tendsto_singleTruncStageExp`, `tendsto_singleTruncExp`,
  `tendsto_mixedTruncStageExp`, `tendsto_mixedTruncExp`,
  `continuousOn_singleCritExp`, `continuousOn_prodCritExp`,
  `continuousOn_mixedCritExp`, `tendsto_singleCritExp_nhdsGT_one`,
  `tendsto_singleCritExp_atTop`, `tendsto_prodCritExp_nhdsGT_one`,
  `tendsto_prodCritExp_atTop`

## Source correspondence

- `arXiv:2208.09091v1`, `\label{WaWu}`, `\label{HWXthm}`, `\label{general}`, Section 2.3
  (`\label{cor2.1}`), Section 3, and Section 4.

## Formalization Notes

None.
-/
