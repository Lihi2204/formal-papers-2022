# Formalization of *Reduced relative quantum entropy* (`arXiv:2209.06118v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Frank Hansen's *Reduced relative quantum entropy*
(`arXiv:2209.06118v1`, 2022), proving all definitions, theorems, corollaries, trace inequalities,
and remark counterexamples in `main.tex` strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
megatheorem axioms.

## Formalization Notes

Formalization notes for Frank Hansen, *Reduced relative quantum entropy* (`arXiv:2209.06118v1`,
`main.tex`).

None.

## Source & Attribution

- **Title**: *Reduced relative quantum entropy*
- **Author(s)**: Frank Hansen
- **Copyright**: Copyright © 2022 Frank Hansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06118 (`arXiv:2209.06118v1`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv-2209.06118.lean`: root umbrella importing and re-exporting all submodules.
- `Papers/arxiv-2209.06118/Defs.lean`: definition of `reducedRelativeEntropy`, `H = 1`
  specialization to unnormalized relative quantum entropy, contraction equivalences (`‖H‖ ≤ 1` vs.
  `Hᴴ * H ≤ 1` and `H * Hᴴ ≤ 1`), `fromBlocks` identities, rectangular Lieb power concavity, and
  operator convexity of `A ↦ A * cfc Real.log A`.
- `Papers/arxiv-2209.06118/ReducedEntropy.lean`: derivative at `p = 0` of Lieb's trace functional,
  concavity of `(A, B) ↦ Re Tr(Hᴴ A H log B - H Hᴴ A log A)`, joint convexity of
  `reducedRelativeEntropy` (Theorem 1), Tropp's variational formula, Carlen–Lieb partial
  maximization, and concavity of `A ↦ Re Tr exp(L + Hᴴ log(A) H)` (Theorem 2).
- `Papers/arxiv-2209.06118/BlockStructure.lean`: `k × k` block-diagonal positivity and matrix
  logarithm, block embeddings `blockTopLeft` and `blockCol`, positive homogeneity under
  `∑ i, (H i)ᴴ * H i = 1`, and `2 × 2` remark counterexamples (`not_convexOn_exp_fin_two` and
  `not_re_trace_exp_mul_exp_sum_le`).
- `Papers/arxiv-2209.06118/Interpolation.lean`: Lieb–Seiringer multivariate trace concavity
  (Corollary 1), superadditivity, the Golden–Thompson / Jensen interpolation inequality and its
  specializations, and non-commuting `2 × 2` non-vacuity witnesses.

## Formalized Results

- **Reduced relative quantum entropy (`main.tex:80-87`)**:
  `Papers.arxiv_2209_06118.reducedRelativeEntropy` (generalized to rectangular contractions
  `H : Matrix m n 𝕜`, recovering the single-trace expression at `m = n` in
  `reducedRelativeEntropy_eq_re_trace` and Umegaki relative entropy at `H = 1` in
  `reducedRelativeEntropy_one_eq` and `reducedRelativeEntropy_one_eq_relativeEntropy`).
- **Joint convexity of reduced relative quantum entropy (Theorem 1, `main.tex:89-128`)**:
  `Papers.arxiv_2209_06118.jointConvex_reducedRelativeEntropy` and
  `Papers.arxiv_2209_06118.convexOn_reducedRelativeEntropy`, proved via rectangular Lieb power
  concavity (`concaveOn_re_trace_mul_rpow_rect`), the `p = 0` derivative
  (`concaveOn_re_trace_conj_cfc_log_sub_mul_cfc_log`), and operator convexity of
  `A ↦ A * cfc Real.log A` (`mul_cfc_log_one_sub_smul_add_smul_le`, `convexOn_mul_cfc_log`).
- **Variational formula and trace-exponential concavity (Theorem 2, `main.tex:130-159`)**:
  `Papers.arxiv_2209_06118.isGreatest_re_trace_legendre`,
  `Papers.arxiv_2209_06118.isGreatest_re_trace_exp_add_conj_cfc_log`,
  `Papers.arxiv_2209_06118.concaveOn_partialMax_of_isGreatest`,
  `Papers.arxiv_2209_06118.concaveOn_re_trace_exp_add_conj_cfc_log`, and
  `Papers.arxiv_2209_06118.concave_re_trace_exp_add_conj_cfc_log`.
- **Multivariate concavity (Corollary 1, `main.tex:163-211`)**:
  `Papers.arxiv_2209_06118.concave_re_trace_exp_add_sum_conj_cfc_log` and
  `Papers.arxiv_2209_06118.concaveOn_re_trace_exp_add_sum_conj_cfc_log`.
- **Golden–Thompson / Jensen interpolation and specializations (`main.tex:215-229`)**:
  `Papers.arxiv_2209_06118.superadditive_re_trace_exp_add_sum_conj_cfc_log`,
  `Papers.arxiv_2209_06118.re_trace_exp_add_sum_conj_le`,
  `Papers.arxiv_2209_06118.trace_exp_add_sum_conj_le_real`,
  `Papers.arxiv_2209_06118.goldenThompson_re_trace_exp_add_le`,
  `Papers.arxiv_2209_06118.jensen_re_trace_exp_sum_conj_le`,
  `Papers.arxiv_2209_06118.jensen_re_trace_exp_weighted_le`,
  `Papers.arxiv_2209_06118.not_convexOn_exp_fin_two`, and
  `Papers.arxiv_2209_06118.not_re_trace_exp_mul_exp_sum_le`.
- **Formalization notes**: None (`## Formalization Notes`).
