# Rates of Asymptotic Regularity for the Alternating Halpern--Mann Iteration

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurențiu Leuștean and Pedro Pinto,
*Rates of asymptotic regularity for the alternating Halpern-Mann iteration*,
`arXiv:2206.02226` (2022).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Rates of asymptotic regularity for the alternating Halpern-Mann iteration*
- **Author(s)**: Laurentiu Leustean, Pedro Pinto
- **Copyright**: Copyright © 2022 Laurentiu Leustean, Pedro Pinto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02226 (`arXiv:2206.02226v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, lemmas, propositions, and corollaries of
`arXiv:2206.02226` (`main.tex`), proved in full under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems or conjecture
axioms.

All geometric and quantitative carriers reuse canonical upstream structures:
`Metric.WHyperbolicSpace` (`PaperLib.Geometry.Metric.ConicalBicombing.Hyperbolic`),
`Metric.ConicalBicombing.IsModulusOfUniformConvexity` / `IsMonotoneModulus`
(`PaperLib.Geometry.Metric.HadamardProximal.UniformConvexBicombing`),
`Metric.IsMapAsymptoticallyRegular` (`PaperLib.Geometry.Metric.FirmlyNonexpansive`),
`TauCeti.IsCATZeroSpace`, `LipschitzWith 1`, and the quantitative rate predicates and recurrence
theorems from `PaperLib.Analysis.QuantitativeRates.{Basic,XuLemma,SabachShtern}` and
`PaperLib.Analysis.FormalizedPaper.XuRecurrence`.

## Module Map

- `Papers/arxiv_2206_02226.lean`: top-level re-export of all paper modules.
- `Papers/arxiv_2206_02226/Defs.lean`: interleaved `(1)` and paired `(2)` alternating
  Halpern--Mann iterations (`altHM_interleaved`, `altHM_x`, `altHM_y`), their equivalence,
  `IsRateOfMapAsymptoticRegularity`, `IsUCWModulus`, `boundMp`, and all explicit Section 3 rate
  formulas.
- `Papers/arxiv_2206_02226/IterationBounds.lean`: Section 2 preliminaries — Lemma 2.1
  (`ucw_dist_combo_le`), Remark 2.2 (Halpern, Tikhonov--Mann, modified Halpern, and Mann
  specializations), Lemmas 2.3--2.5 (stepwise and $M_p$-bounds `(3)`--`(7)`), Lemma 2.6
  (`xu_lemma_qualitative`), Proposition 2.7 (`xu_lemma_quantitative`), and Lemma 2.8
  (`sabachShtern_lemma`).
- `Papers/arxiv_2206_02226/WHyperbolicRates.lean`: Section 3.1 — Proposition 3.1
  (`rate_asymptotic_regularity_x`, `rate_asymptotic_regularity_y`), Remark 3.2 (diameter bound on
  bounded convex sets), Remark 3.3 (monotone $\sigma_3$ simplification `(12)`), and Proposition 3.4
  (linear rates $\Sigma_1$, $\Sigma_2$ for $\alpha_n = 2/(n+2)$ and constant $\beta_n = \beta$).
- `Papers/arxiv_2206_02226/UCWRates.lean`: Section 3.2 — Proposition 3.5 ($U$- and
  $T$-asymptotic regularity rates $\Gamma_3, \Omega, \Gamma_4, \Gamma_5, \Gamma_6$ in
  $UCW$-hyperbolic spaces), Corollary 3.6 (`cor_ucw_rates`, where the source text writes
  `(Q1)-(Q6)` for `(Q1)-(Q5)`), and Remark 3.7 (sharpened rate $\widetilde{\Gamma}_3$).
- `Papers/arxiv_2206_02226/CAT0Rates.lean`: Section 3.2.1 — Proposition 3.8 ($\mathrm{CAT}(0)$
  rate $\Gamma_0$ and derived rates), Proposition 3.9 (quadratic rates
  $\Sigma_3, \Theta, \Sigma_4, \Sigma_5$), and nontrivial non-vacuity witness
  (`nonvacuity_euclidean_two`) on the closed unit ball of `EuclideanSpace ℝ (Fin 2)`.
