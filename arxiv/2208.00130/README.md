# Formalization of `arXiv:2208.00130`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On weak laws of large numbers for maximal partial sums of pairwise independent random variables*
- **Author(s)**: Lê Văn Thành
- **Copyright**: Copyright © 2023 Lê Văn Thành (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00130 (`arXiv:2208.00130v1`); DOI: https://doi.org/10.5802/crmath.387; *Comptes Rendus. Mathématique*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every theorem, lemma, corollary, example, and cited auxiliary result in Lê Văn Thành, *On weak laws of large numbers for maximal partial sums of pairwise independent random variables* (`2022.07.30.wlln.pairwise.tex`, `arXiv:2208.00130`).

- **Axioms**: Every declaration in `Papers.arxiv_2208_00130` uses strictly **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no external megatheorems, and no conjecture axioms.
- **Canonical carriers**: Built directly on `Asymptotics.IsSlowlyVarying` (`PaperLib.Analysis.Asymptotics.RegularVariation`), `Asymptotics.IsDeBruijnConjugate` (`PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Basic`), `MeasureTheory.TendstoInMeasure`, `MeasureTheory.UniformIntegrable`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`, `ProbabilityTheory.variance`, `StieltjesFunction.measure`, and `Measure.infinitePi`.
- **Boundary-case formalization note (Theorem 4 at `p = 1`)**: At the boundary exponent `p = 1`, Theorem 4 as stated for an arbitrary slowly varying function `L` requires `L` to be nondecreasing on `(0, ∞)` (equivalently `x ↦ x^(p-1) L(x^p)` nondecreasing, which holds automatically for `1 < p < 2` under the paper's regularity convention). We prove a concrete counterexample on `(ℕ → ℝ, thm4CEMeasure)` with `L(x) = (paperLog x)⁻¹` (`thm_sufficiency_for_stochastic_domination_5_counterexample_p_eq_one`), prove the full theorem unconditionally for `1 < p < 2` (`thm_sufficiency_for_stochastic_domination_5_of_one_lt`) and with the sharp `MonotoneOn L (Set.Ioi 0)` hypothesis at `p = 1` (`thm_sufficiency_for_stochastic_domination_5_of_p_eq_one`), and verify non-vacuity (`thm_sufficiency_for_stochastic_domination_5_nonvacuous`). See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2208_00130.lean` | Export umbrella | Re-exports all 10 submodules |
| `Papers/arxiv_2208_00130/Defs.lean` | Section 1 & 2 definitions; Karamata (2.12) & Toeplitz | `IsRegularSlowlyVarying`, `IsStochasticallyDominated`, `IsWeaklyStochasticallyDominated`, `normalizer`, `truncInd`, `truncClamp`, `maximalCenteredTruncPartialSum`, `maximalCenteredMeanPartialSum`, `exists_geom_sum_bound_of_isSlowlyVarying`, `tendsto_weighted_sum_div_of_tendsto_zero` |
| `Papers/arxiv_2208_00130/DyadicReduction.lean` | Section 2: Lemma 6, Eq. (2.5), Eq. (2.8) | `lem_eq08`, `lem_eq11`, `lem_general` |
| `Papers/arxiv_2208_00130/RioMaximalWLLN.lean` | Section 1 & 2: Rio dyadic bound (2.10) & Theorem 2 | `rio_dyadic_max_bound`, `sum_rioLambda_le`, `tendsto_dyadic_bias_sum_div`, `tendsto_rio_variance_sum_first`, `tendsto_rio_variance_sum_second`, `thm_main_dyadic`, `thm_main` |
| `Papers/arxiv_2208_00130/PairwiseIIDAndGut.lean` | Section 1: Boukhari Thm 3.2 (1.8), Boukhari Thm 1.2 (1.3), Theorem 1 sufficiency, Corollary 3 necessity | `boukhari_max_wlln_iff`, `boukhari_sublinear_max_wlln`, `thm_gut_sufficiency`, `thm_main3_necessity` |
| `Papers/arxiv_2208_00130/GutAndCorollary.lean` | Section 1 & 3: Lévy maximal inequality, Theorem 1 (Gut), Corollary 3, Kruglov remark | `levy_maximal_inequality_symmetric`, `thm_gut_necessity`, `thm_gut_lt_two`, `thm_gut`, `thm_main3`, `tendstoInMeasure_centeredTruncPartialSum_of_maximal`, `kruglov_iid_maximal_iff_partialSum` |
| `Papers/arxiv_2208_00130/StochasticDomination.lean` | Section 1: Rosalsky–Thành Thm 2.5(i), (1.4) ↔ (1.5), moment bounds | `exists_stochasticDomination_of_tendsto_tail`, `isWeaklyStochasticallyDominated_iff_exists_isStochasticallyDominated`, `integral_rpow_trunc_le_of_isStochasticallyDominated`, `integral_rpow_tail_le_of_isStochasticallyDominated` |
| `Papers/arxiv_2208_00130/UniformIntegrability.lean` | Section 1: Theorem 4, Eq. (1.11)–(1.16), `UniformIntegrable` equivalence | `uniformIntegrable_iff_isTailUniformIntegrable`, `ui_eq07`, `ui_tail_prob_tendsto`, `ui_eq06`, `thm_sufficiency_for_stochastic_domination_5`, `thm_sufficiency_for_stochastic_domination_5_of_uniformIntegrable`, `thm_sufficiency_for_stochastic_domination_5_of_one_lt`, `thm_sufficiency_for_stochastic_domination_5_of_p_eq_one` |
| `Papers/arxiv_2208_00130/Counterexamples.lean` | Section 1: logarithmic de Bruijn conjugates & Example 5 (Eq. 1.17–1.18) | `isDeBruijnConjugate_paperLog_rpow`, `isDeBruijnConjugate_paperLog_paperLog_rpow`, `example5_sum_tail_ge_half`, `example_moment_bounded_not_wlln` |
| `Papers/arxiv_2208_00130/Theorem4Counterexample.lean` | Section 1 Theorem 4 (`p = 1`) counterexample & non-vacuity witness | `thm_sufficiency_for_stochastic_domination_5_counterexample_p_eq_one`, `thm_sufficiency_for_stochastic_domination_5_nonvacuous` |
| `Papers/arxiv_2208_00130/DependentExtension.lean` | Section 3: Equation (3.1) & Theorem 7 | `HasMonotoneVarianceBound`, `hasMonotoneVarianceBound_of_pairwise_indepFun`, `thm_extension_nonneg`, `thm_extension` |

## Formalization Notes

Source file: `2022.07.30.wlln.pairwise.tex` (`arXiv:2208.00130`, DOI `10.5802/crmath.387`).

### 1. Theorem 4 (`\label{thm.sufficiency.for.stochastic.domination.5}`, lines 249–309) at the boundary `p = 1`

- **Location**: `2022.07.30.wlln.pairwise.tex:249-309` (`\label{thm.sufficiency.for.stochastic.domination.5}`, Equation `(1.16)` / `\label{ui.eq06}`).
- **Issue**: Theorem 4 is stated for all `1 ≤ p < 2` and any slowly varying function `L` satisfying the paper's standing regularity assumptions (`x^r L(x)` strictly increasing on `[0, ∞)` for `r > 0`, lines 102–110), asserting that uniform integrability of `{|X_n|^p L(|X_n|^p), n ≥ 1}` implies
  $$\frac{\max_{1 \le j \le n} \left|\sum_{i=1}^j (X_i - \mathbb{E} X_i)\right|}{n^{1/p} \tilde{L}^{1/p}(n)} \xrightarrow{\mathbb{P}} 0.$$
  In the final step (Equation `\label{ui.eq06}`, lines 302–307, citing Thành 2022 Equation (4.45)), bounding `|X_i| 1(|X_i| > b_n)` by `(2 b_n / n) |X_i|^p L(|X_i|^p) 1(|X_i|^p L(|X_i|^p) > n/2)` uses monotonicity of `x ↦ x^(p-1) L(x^p)` on `(0, ∞)`.
  - For `1 < p < 2`, the exponent `(p - 1) / p` is strictly positive, so `x ↦ x^(p-1) L(x^p)` is automatically nondecreasing under the paper's standing regularity convention `IsRegularSlowlyVarying L ((p - 1) / p)` (and Theorem 4 holds as stated; see `Papers.arxiv_2208_00130.thm_sufficiency_for_stochastic_domination_5_of_one_lt`).
  - At `p = 1`, however, `x^(p-1) L(x^p) = L(x)`. If `L` decreases to `0` at infinity—for instance `L(x) = 1 / paperLog(x)` with de Bruijn conjugate `\tilde{L}(x) = paperLog(x)`, both satisfying all standing regularity assumptions (`x L(x)` and `x \tilde{L}(x)` strictly increasing on `[0, ∞)`, continuous on `[0, ∞)`, smooth and positive on `[e, ∞)`)—then uniform integrability of `{|X_n| L(|X_n|)}` neither implies uniform integrability of `{X_n}` nor forces the tail expectations `(1.16)` to vanish, and the conclusion fails.
- **Formalized counterexample**: `Papers.arxiv_2208_00130.thm_sufficiency_for_stochastic_domination_5_counterexample_p_eq_one` in `Papers/arxiv_2208_00130/Theorem4Counterexample.lean` (proved under standard Lean axioms only). On the product probability space `(ℕ → ℝ, thm4CEMeasure)`, the mutually independent sequence `X_n` (`n ≥ 2`) taking value `exp(n²)` with probability `n / exp(n²)` and `0` otherwise satisfies `𝔼[|X_n| / paperLog(|X_n|)] = 1/n → 0` (so `{|X_n| L(|X_n|), n ≥ 1}` is uniformly integrable), yet `𝔼[X_n] = n`, and on the event `{X_1 = ⋯ = X_n = 0}` of probability at least `1/2`, the centered partial sum satisfies `|S_n - 𝔼 S_n| / (n paperLog n) ≥ n / (4 paperLog n) → ∞`.
- **Sharp repair**: Assuming `MonotoneOn (fun x ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0)`—which is automatic for `1 < p < 2` (`thm_sufficiency_for_stochastic_domination_5_of_one_lt`) and reduces to `MonotoneOn L (Set.Ioi 0)` at `p = 1` (`thm_sufficiency_for_stochastic_domination_5_of_p_eq_one`)—recovers integrability of `X_n`, Equation `(1.16)` (`ui_eq06`), and the full maximal WLLN (`thm_sufficiency_for_stochastic_domination_5`). Non-vacuity of the repaired `p = 1` statement is witnessed by `Papers.arxiv_2208_00130.thm_sufficiency_for_stochastic_domination_5_nonvacuous`.
