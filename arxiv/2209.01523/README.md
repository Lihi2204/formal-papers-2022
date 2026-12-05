# On the Perturbed Second Painlevé Equation (`arXiv:2209.01523v1`)

## Source & Attribution

- **Title**: *On the Perturbed Second Painlev\'{e} Equation*
- **Author(s)**: Joshua Holroyd, Nalini Joshi
- **Copyright**: Copyright © 2022 Joshua Holroyd, Nalini Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01523 (`arXiv:2209.01523v1`); DOI: https://doi.org/10.1088/1751-8121/acb115; IOP Mathematics (Nonlinearity / Inverse Problems)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Joshua Holroyd and Nalini Joshi, *On the Perturbed Second Painlevé Equation* (`arXiv:2209.01523v1`), studying the perturbed second Painlevé equation

$$\mathrm{P}_{\mathrm{II}}(\mu) : \quad y''(x) = 2 y(x)^3 + x^\mu y(x), \qquad \mu \in \mathbb{Z}^+.$$

Every theorem, proposition, lemma, corollary, and supporting asymptotic ODE result (including Wasow's Theorem 12.1 sectorial existence, Wasow's Theorem 8.8 termwise differentiation of Poincaré expansions, and Olver's oscillatory and exponential Liouville–Green / WKB theorems) is proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

## Scope & Mathematical Notes

- **Tritronquée sector (Proposition 3.7)**: Matching the paper's proof construction (gluing tronquée solutions on overlapping sectors of angular width $< 2\pi / (\mu + 2)$ for arbitrary $\epsilon > 0$), `IsTritronqueeSolution` states the all-orders Poincaré expansion uniformly on every interior closed subsector $|\arg x| \le \delta < 2\pi / (\mu + 2)$, and uniqueness is proved both on open preconnected domains containing a positive ray (`tritronquee_eqOn`) and as a unique germ along the supremum filter `tritronqueeFilter μ` (`existsUnique_tritronquee_germ`).
- **All odd $\mu \ge 1$ in Theorem 4.2 and Lemmas 4.6–4.11**: Whereas the paper states Theorem 4.2 for odd $\mu > 1$, the formalization proves existence, uniqueness, positivity, strict monotonicity, and holomorphic extension to an open connected complex neighborhood of $\mathbb{R}$ for **all** odd $\mu \in \mathbb{N}$ (including the classical $\mu = 1$ Painlevé II equation), and non-existence for all even $\mu \in \mathbb{N}$. In Lemma 4.11, the proof retains the dominant derivative contribution $(y_{k_1}' + y_{k_2}')(y_{k_1} - y_{k_2})' \sim -\mu(-x)^{\mu - 1}(y_{k_1} - y_{k_2})$ (`lemma_411_energy_diff_sharp_asymptotic`), which dominates the subleading $-2 y_f''(x) p(x)$ term and has negative sign for every odd $\mu \ge 1$.
- **Remark 4.12**: The shooting trichotomy around the unique critical parameter $k^* > 0$ (`hmNegSet μ = Set.Ioo 0 kStar`, `hmBlowUpSet μ = Set.Ioi kStar`) is proved for all odd $\mu$ in `hm_parameter_trichotomy`. See [Formalization Notes](#formalization-notes) for the statement discrepancy regarding global convexity of supercritical solutions ($k > k^*$) at $\mu = 1$.

## Source-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2209_01523` and are re-exported by [`Papers/arxiv_2209_01523.lean`](Papers/arxiv_2209_01523/).

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| $\mathrm{P}_{\mathrm{II}}(\mu)$ ODE (`eq:p2gen`) | `IsComplexPainleveIIMuOn`, `IsRealPainleveIIMuOn`, `IsRealPainleveIIMu`, `IsComplexLinePainleveIIMu` | `Defs.lean` |
| Generalized Airy functions `f, g` (`eq:genAi`, `eq:expDecay`) | `genAiryF`, `genAiryG`, `deriv_deriv_genAiryF`, `deriv_deriv_genAiryG`, `wronskian_genAiryF_genAiryG`, `genAiryF_one_eq_airyAi`, `tendsto_genAiryF_div_atTop`, `tendsto_genAiryG_div_atTop` | `Defs.lean` |
| Oscillatory decay as $x \to -\infty$ (`eq:expOscillatory`) | `exists_oscillatory_asymptotics_atBot_of_integrable`, `exists_oscillatory_asymptotics_atBot_of_bounded`, `eq_zero_of_decaying_nonneg_atBot_of_odd` | `Tritronquee.lean` |
| Definition 3.1 & Eq. (3.1) (`def:boutrouxvars`, `eq:boutrouxODE`) | `boutrouxZ`, `boutrouxYFromU`, `boutrouxUFromY`, `IsBoutrouxSolOn`, `isComplexPainleveIIMuOn_boutrouxYFromU`, `isBoutrouxSolOn_boutrouxUFromY` | `Defs.lean`, `BoutrouxSeries.lean` |
| Proposition 3.2 (`thrm:formalseries`) & Eq. (3.3) (`eq:yf`) | `boutrouxSigma`, `boutrouxCoeff`, `painleveFormalCoeff`, `boutrouxPartialSum`, `prop_formal_boutroux_series`, `isFormalIrregularSol_boutrouxShiftedSeq` | `Defs.lean`, `BoutrouxSeries.lean` |
| Remark 3.3 (`rem:reality`) | `boutrouxCoeff_re`, `painleveFormalCoeff_mul_negAxisScale_im_of_odd`, `painleveFormalCoeff_zero_mul_negAxisScale_zero_of_even` | `Defs.lean` |
| Proposition 3.4 & Definition 3.5 (`prop:tronquee`) | `IsTronqueeSolution`, `exists_tronquee_solution_open`, `prop_tronquee_existence` | `Defs.lean`, `Tritronquee.lean` |
| Corollary 3.6 (termwise $k$-th derivatives) | `IsTronqueeSolution.iteratedDeriv_poincareExpansion`, `IsTronqueeSolution.iteratedDeriv_termwise_isBigO` | `Tritronquee.lean` |
| Proposition 3.7, Definition 3.8 & Remark 3.9 (`prop:tritronquee`) | `IsTritronqueeSolution`, `IsTritronqueeGerm`, `exists_tritronquee_solution`, `tritronquee_eqOn`, `tritronquee_eventuallyEq`, `existsUnique_tritronquee_germ` | `Defs.lean`, `Tritronquee.lean` |
| Discrete symmetry `Y_n` (`eq:symmetry`) | `painleveSymmetryFactor`, `rotatedPainleveSol`, `IsComplexPainleveIIMuOn.rotated`, `IsTronqueeSolution.rotated`, `IsTritronqueeSolution.rotated` | `Defs.lean`, `Tritronquee.lean` |
| Definition 4.1 (`def:HM`) & Remark 4.3 | `IsHastingsMcLeodType`, `IsRealHastingsMcLeodType`, `not_hasAllOrdersPoincareExpansion_ofReal_atBot_of_even` | `Defs.lean`, `EvenMuBlowUp.lean` |
| Theorem 4.2 (`thrm:HM`) & holomorphic extension on $\mathbb{R}$ | `theorem_hm_main`, `theorem_hm_main_complex`, `exists_holomorphic_extension_of_isRealHastingsMcLeodType` | `HastingsMcLeodUniqueness.lean`, `RealAnalyticExtension.lean` |
| Lemma 4.4 (`lem:inteq`, `eq:integral`) | `decayingSol`, `decayingDomain`, `decayingSingPoint`, `isRealPainleveIIMuOn_decayingSol`, `exists_integral_eq_decayingSol`, `tendsto_decayingSol_div_genAiryF`, `eq_decayingSol_of_isRealPainleveIIMu`, `continuousAt_decayingSol`, `continuousAt_deriv_decayingSol`, `continuousAt_deriv_deriv_decayingSol` | `VolterraTail.lean`, `IntegralEquation.lean` |
| Lemma 4.5 (`lem:evenmu`, `eq:theinequality`) | `supercubic_deriv_sq_gt`, `not_exists_pos_supercubic_Iic`, `even_mu_decayingSol_pos_and_singular`, `not_exists_isHastingsMcLeodType_of_even` | `EvenMuBlowUp.lean` |
| Lemmas 4.6–4.9 (`lem:oddmublowupopen`, `lem:oddmunegopen`, non-emptiness) | `hmBlowUpSet`, `hmNegSet`, `isOpen_hmBlowUpSet`, `isOpen_hmNegSet`, `nonempty_hmBlowUpSet`, `nonempty_hmNegSet_of_odd`, `exists_global_pos_decayingSol_of_odd`, `strictAnti_decayingSol_of_nonneg_global` | `HastingsMcLeodExistence.lean` |
| Negative-axis expansion & odd-$\mu$ existence | `negBoutrouxSol`, `hasAllOrdersPoincareExpansion_atBot_of_global_pos_odd`, `exists_isRealHastingsMcLeodType_of_odd`, `exists_isHastingsMcLeodType_of_odd` | `HastingsMcLeodAsymptotics.lean` |
| Lemma 4.10 (`lemma:k1bigk2`, `eqn:V`, `eqn:VPrime`) | `painleveEnergy`, `hasDerivAt_painleveEnergy`, `lemma_hm_order_of_k_on_Ioi`, `lemma_hm_order_of_k` | `Defs.lean`, `HastingsMcLeodUniqueness.lean` |
| Lemma 4.11 (`k_1 = k_2`) | `lemma_411_energy_diff_sharp_asymptotic`, `wkb_contradiction_of_two_global_hm_ordered`, `lemma_hm_param_eq`, `lemma_hm_param_eq_complex` | `HastingsMcLeodUniqueness.lean`, `ShootingTrichotomy.lean` |
| Remark 4.12 (parameter trichotomy around $k^*$) | `existsUnique_hmCriticalParam`, `hmNegSet_eq_Ioo`, `hmBlowUpSet_eq_Ioi`, `hm_parameter_trichotomy`, `exists_supercritical_not_convex_mu_one` | `ShootingTrichotomy.lean` |
| Appendix A (`section:app`, `eqn:ED1`–`eqn:EDFinal`) | `IsElectroDiffusionSystem`, `electroDiffusion_sum_deriv`, `electroDiffusion_sum_integrated`, `electroDiffusion_deriv_deriv`, `electroDiffusion_second_order_ode`, `electroDiffusion_second_order_ode_zero_const`, `nonvacuity_electroDiffusion` | `Defs.lean`, `BoutrouxSeries.lean`, `ShootingTrichotomy.lean` |

## Reusable Library Modules

Paper-independent analytic ODE and asymptotic results proved under standard Lean axioms in `PaperLib/`:

- `PaperLib.Analysis.Asymptotics.SectorDerivative`: Rotated sectors, proportional Cauchy bounds, fractional complex-power scales, and Wasow's Theorem 8.8 on termwise differentiation of sectorial Poincaré expansions.
- `PaperLib.Analysis.ODE.IrregularSingularSector`, `IrregularSingularContraction`, `IrregularSingularExistence`, `IrregularSingularSharpness`: Formal series, Stokes cones, sectorial Volterra contraction, Wasow's Theorem 12.1 existence of holomorphic solutions asymptotic to formal series at irregular singular points, and sharpness examples.
- `PaperLib.Analysis.ODE.LiouvilleGreen`, `LiouvilleGreenPower`, `PowerPotentialWKB`: Oscillatory and exponential Liouville–Green / WKB theorems (Olver's Theorems 2.1 and 2.2) and power-potential pullbacks.

## Formalization Notes

Source paper: Joshua Holroyd and Nalini Joshi, *On the Perturbed Second Painlevé Equation*, `arXiv:2209.01523v1` (DOI `10.1088/1751-8121/acb115`).

### 1. Remark 4.12 (`main.tex`, line 458): Global convexity for $k > k^*$ at $\mu = 1$

- **Compiled statement**: Remark 4.12 states that for odd $\mu$ and $k > k^*$ (where $k^*$ is the unique Hastings–McLeod parameter), the solutions $y_k(x)$ are "positive and convex for all $x$, becoming singular at some finite point as $x$ decreases."
- **Discrepancy**: At the odd positive integer $\mu = 1$ (the classical second Painlevé equation $y'' = 2 y^3 + x y$), the formal series $y_f(x) = (-x)^{1/2}/\sqrt{2} - (-x)^{-5/2}/(8\sqrt{2}) + \cdots$ gives $2 y_{k^*}(x)^2 + x = -\frac{1}{4}(-x)^{-2} + O((-x)^{-5}) < 0$ for sufficiently negative $x$, so $y_{k^*}''(x) < 0$ for all sufficiently negative $x$. By continuous dependence of $y_k$ on $k$, every supercritical solution $y_k$ with $k > k^*$ sufficiently close to $k^*$ also satisfies $y_k''(x_0) < 0$ at some point $x_0$ of its maximal domain, and therefore is not convex on its entire domain.
- **Counterexample in Lean**: `Papers.arxiv_2209_01523.exists_supercritical_not_convex_mu_one` in `Papers/arxiv_2209_01523/ShootingTrichotomy.lean` proves that for $\mu = 1$ and the unique Hastings–McLeod parameter $k^*$, there exists $\delta > 0$ such that for every $k \in (k^*, k^* + \delta)$ there is $x_0 \in \mathrm{decayingDomain}\ 1\ k$ with $y_k''(x_0) < 0$.
- **Repaired statement**: For every odd $\mu \ge 1$ and every $k > k^*$, the solution $y_k$ is strictly positive ($y_{k^*}(x) < y_k(x)$) and strictly decreasing ($y_k'(x) < 0$) on its entire maximal existence domain $(x_{\mathrm{sing}}, \infty)$, and blows up at a finite singularity $x_{\mathrm{sing}} \in \mathbb{R}$ (`Papers.arxiv_2209_01523.hm_parameter_trichotomy` and `Papers.arxiv_2209_01523.hmBlowUpSet_eq_Ioi`).
