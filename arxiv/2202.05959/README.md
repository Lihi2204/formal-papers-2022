# Formalization of a Stochastic Approximation Theorem (`arXiv:2202.05959`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalization of a Stochastic Approximation Theorem*
- **Author(s)**: Koundinya Vajjha, Barry Trager, Avraham Shinnar, Vasily Pestun
- **Copyright**: Copyright © 2022 Koundinya Vajjha, Barry Trager, Avraham Shinnar, and Vasily Pestun
- **Source**: https://arxiv.org/abs/2202.05959 (`arXiv:2202.05959v2`); DOI: https://doi.org/10.4230/LIPIcs.ITP.2022.31 (13th International Conference on Interactive Theorem Proving, ITP 2022)
- **Companion Coq Formalization**: https://github.com/IBM/FormalML
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves the main theorems, intermediate analytic and probabilistic lemmas, variants, and stochastic approximation applications of Vajjha, Trager, Shinnar, and Pestun (`arXiv:2202.05959`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2202_05959` and are built on canonical `Mathlib` and `PaperLib` probability, filtration, conditional expectation, and martingale-difference definitions.

## Module Map

- `Papers/arxiv_2202_05959.lean`: Root module re-exporting the entire development.
- `Papers/arxiv_2202_05959/ClassicalSeries.lean`: Classical real-analysis series theorems from Section 4.1:
  - Du Bois-Reymond's theorem (Theorem 6: `summable_iff_exists_pos_tendsto_atTop_summable_mul`, `exists_pos_tendsto_atTop_summable_mul_of_summable`, and square-root scaling `exists_pos_tendsto_zero_summable_div_sq_of_summable`).
  - Abel's theorem on divergent series (`not_summable_iff_exists_pos_tendsto_zero_not_summable_mul`).
  - Abel's descending convergence criterion (`tendsto_sum_mul_of_antitone_bddBelow`).
- `Papers/arxiv_2202_05959/DermanSacksSequence.lean`: Deterministic analytic core of the Derman–Sacks proof (Sections 4.1–4.2):
  - Partial products `prodOneAdd` and exponential/monotonicity bounds.
  - Backward-iteration inequality (`dermanSacks_backward_bound`) and Derman–Sacks Lemma 1 (Lemma 8: `dermanSacks_sequence_tendsto_zero`).
  - Sign modulation `dsSign`, step inequality (`abs_step_le_max_two_mul_of_dsSign`), and multiplicative-to-additive contraction bound (`max_mul_sub_le_max_sub_of_nonneg`).
- `Papers/arxiv_2202_05959/ProbabilityTools.lean`: Probability prerequisites (Section 3.7 and Section 4.1):
  - Chebyshev's $L^2$ tail inequality (`measure_abs_ge_le_ofReal_integral_sq_div_sq`).
  - Borel–Cantelli eventual bound (`ae_eventually_abs_le_of_summable_integral_sq_div_sq`).
  - Loève's $L^2$ martingale-difference series convergence theorem (Theorem 7: `loeve_ae_exists_tendsto_sum_range` and `loeve_ae_exists_tendsto_sum_range_succ`).
  - Bounded adapted sign-modulation (`isMartingaleDifference_adapted_mul_of_abs_le_one`, `loeve_ae_exists_tendsto_sum_range_adapted_mul`).
- `Papers/arxiv_2202_05959/Dvoretzky.lean`: Main convergence theorems and variants (Section 2 and Sections 4.1–4.2):
  - Extended Dvoretzky's theorem (Theorem 5: `extended_dvoretzky_ae_tendsto`, `extended_dvoretzky_measure_tendsto_eq_one`, and full-history adapted operator forms `extended_dvoretzky_adapted_operator_ae_tendsto`, `extended_dvoretzky_adapted_operator_measure_tendsto_eq_one`).
  - Regular Dvoretzky's theorem (Theorem 4: `regular_dvoretzky_ae_tendsto`, `regular_dvoretzky_measure_tendsto_eq_one`).
  - Multiplicative-contraction variants (`extended_dvoretzky_mul_contraction_ae_tendsto`, `regular_dvoretzky_mul_contraction_ae_tendsto`).
- `Papers/arxiv_2202_05959/Applications.lean`: Examples and applications (Section 1):
  - Sample-mean / Kolmogorov Strong Law of Large Numbers recurrence (`sampleMeanIter_eq_div_sum`, `sampleMeanIter_ae_tendsto`).
  - Damped Banach contraction fixed-point iteration (`contractionIter_tendsto_fixedPoint`).
  - Blum's generalization of the Robbins–Monro stochastic approximation theorem (`exists_dvoretzky_bounds_of_blum_growth`, `robbinsMonro_ae_tendsto_of_blum`).
  - Joint satisfiability witness (`exists_nondegenerate_regular_dvoretzky_witness`).

## Formalization Notes

- **Indexing convention**: Following standard Lean 4 / Mathlib conventions, discrete-time sequences and filtrations are 0-indexed (`ℕ`, with history vectors in `Fin (n + 1) → ℝ`), whereas the paper uses 1-based indexing (`n = 1, 2, ...`).
- **Square-integrability under Bochner integration**: Because Lean's Bochner integral assigns `0` to non-integrable functions, the formal statements explicitly assume `MemLp (W n) 2 P` alongside `Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P)` so that the $L^2$ moment condition carries its intended mathematical meaning.
- **Measure generality**: Loève's $L^2$ martingale-difference series convergence theorem (Theorem 7) is proved for arbitrary finite measures (`[IsFiniteMeasure P]`), generalizing the probability-measure setting of the paper.
