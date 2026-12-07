# On the Perturbed Second Painlevé Equation (`arXiv:2209.01523v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Perturbed Second Painlev\'{e} Equation*
- **Author(s)**: Joshua Holroyd, Nalini Joshi
- **Copyright**: Copyright © 2022 Joshua Holroyd, Nalini Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01523 (`arXiv:2209.01523v1`); DOI: https://doi.org/10.1088/1751-8121/acb115; Journal of Physics A: Mathematical and Theoretical (IOP Publishing)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Joshua Holroyd and Nalini Joshi, *On the Perturbed Second Painlevé Equation* (`arXiv:2209.01523v1`), studying the perturbed second Painlevé equation

$$\mathrm{P}_{\mathrm{II}}(\mu) : \quad y''(x) = 2 y(x)^3 + x^\mu y(x), \qquad \mu \in \mathbb{Z}^+.$$

Every theorem, proposition, lemma, corollary, and supporting asymptotic ODE result (including Wasow's Theorem 12.1 sectorial existence, Wasow's Theorem 8.8 termwise differentiation of Poincaré expansions, and Olver's oscillatory and exponential Liouville–Green / WKB theorems) is proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

## Scope & Mathematical Notes

- **Tritronquée sector (Proposition 3.7)**: Matching the paper's proof construction (`main.tex:258-261`, gluing tronquée solutions on overlapping sectors of angular width $< 2\pi / (\mu + 2)$ for arbitrary $\epsilon > 0$), `IsTritronqueeSolution` states the all-orders Poincaré expansion uniformly on every interior closed subsector $|\arg x| \le \delta < 2\pi / (\mu + 2)$, and uniqueness is proved both on open preconnected domains containing a positive ray (`tritronquee_eqOn`) and as a unique germ along the supremum filter `tritronqueeFilter μ` (`existsUnique_tritronquee_germ`). See [Formalization Notes](#formalization-notes).
- **All odd $\mu \ge 1$ in Theorem 4.2 and Lemmas 4.6–4.11**: Whereas the paper states Theorem 4.2 for odd $\mu > 1$, the formalization proves existence, uniqueness, positivity, strict monotonicity, and holomorphic extension to an open connected complex neighborhood of $\mathbb{R}$ for **all** odd $\mu \in \mathbb{N}$ (including the classical $\mu = 1$ Painlevé II equation), and non-existence for all even $\mu \in \mathbb{N}$ (including $\mu = 0$). In Lemma 4.11, the proof retains the dominant derivative contribution $(y_{k_1}' + y_{k_2}')(y_{k_1} - y_{k_2})' \sim -\mu(-x)^{\mu - 1}(y_{k_1} - y_{k_2})$ (`lemma_411_energy_diff_sharp_asymptotic`), which dominates the subleading $-2 y_f''(x) p(x)$ term and has negative sign for every odd $\mu \ge 1$. See [Formalization Notes](#formalization-notes).
- **Remark 4.12**: The shooting trichotomy around the unique critical parameter $k^* > 0$ (`hmNegSet μ = Set.Ioo 0 kStar`, `hmBlowUpSet μ = Set.Ioi kStar`) is proved for all odd $\mu$ in `hm_parameter_trichotomy`. See [Formalization Notes](#formalization-notes) for the statement discrepancies regarding global convexity of supercritical solutions ($k > k^*$) at $\mu = 1$ and the unproved subcritical ($0 < k < k^*$) boundedness/oscillation claim.

## Source-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2209_01523` across the modules under [`Papers/arxiv_2209_01523/`](Papers/arxiv_2209_01523/).

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| $\mathrm{P}_{\mathrm{II}}(\mu)$ ODE (`eq:p2gen`) | `IsComplexPainleveIIMuOn`, `IsRealPainleveIIMuOn`, `IsRealPainleveIIMu`, `IsComplexLinePainleveIIMu` | `Defs.lean` |
| Generalized Airy functions `f, g` (`eq:genAi`, `eq:expDecay`) | `genAiryF`, `genAiryG`, `deriv_deriv_genAiryF`, `deriv_deriv_genAiryG`, `wronskian_genAiryF_genAiryG`, `genAiryF_one_eq_airyAi`, `tendsto_genAiryF_div_atTop`, `tendsto_genAiryG_div_atTop` | `Defs.lean` |
| Oscillatory decay as $x \to -\infty$ (`eq:expOscillatory`) | `exists_oscillatory_asymptotics_atBot_of_integrable`, `exists_oscillatory_asymptotics_atBot_of_bounded`, `eq_zero_of_decaying_nonneg_atBot_of_odd` | `Tritronquee.lean` |
| Definition 3.1 & Eq. (3.1) (`def:boutrouxvars`, `eq:boutrouxODE`) | `boutrouxZ`, `boutrouxYFromU`, `boutrouxUFromY`, `IsBoutrouxSolOn`, `isComplexPainleveIIMuOn_boutrouxYFromU`, `isBoutrouxSolOn_boutrouxUFromY` | `Defs.lean`, `BoutrouxSeries.lean` |
| Proposition 3.2 (`thrm:formalseries`) & Eq. (3.2) (`eq:yf`) | `boutrouxSigma`, `boutrouxCoeff`, `painleveFormalCoeff`, `boutrouxPartialSum`, `prop_formal_boutroux_series`, `isFormalIrregularSol_boutrouxShiftedSeq` | `Defs.lean`, `BoutrouxSeries.lean` |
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

### 1. Proposition 3.7 (`main.tex:254-261`): Interior closed subsectors for the tritronquée solution

- **Compiled statement vs. proof**: The statement of Proposition 3.7 (`main.tex:254-256`; also `main.tex:105, 164, 252`) writes the closed sector $|\arg(x)| \le 2\pi / (\mu + 2)$, whereas the paper's own proof (`main.tex:258-261`) glues tronquée solutions on overlapping sectors $S_1 : -\epsilon/2 < \arg x < \theta - \epsilon$ and $S_2 : -\theta + \epsilon < \arg x < \epsilon/2$ (where $\theta = 2\pi / (\mu + 2)$) for arbitrary $\epsilon > 0$, avoiding the anti-Stokes boundary rays $\arg x = \pm 2\pi / (\mu + 2)$ along which movable poles accumulate (`main.tex:125, 166-168`).
- **Formalization**: `IsTritronqueeSolution` (`Defs.lean:855-860`), `tritronqueeFilter` (`Defs.lean:840-841`), `exists_tritronquee_solution`, `tritronquee_eqOn`, `tritronquee_eventuallyEq`, and `existsUnique_tritronquee_germ` (`Tritronquee.lean:824-947`) formalize the uniform all-orders Poincaré expansion on every proper closed subsector $|\arg x| \le \delta < 2\pi / (\mu + 2)$, matching the paper's proof.

### 2. Theorem 4.2 (`main.tex:308-310`) and Lemma 4.11 (`main.tex:435-454`): Full $\mu \in \mathbb{N}$ scope and dominant derivative term

- **Generalization to all $\mu \in \mathbb{N}$**: Theorem 4.2 (`main.tex:308-310`) is stated for odd and even integers $\mu > 1$. The formalization proves existence, uniqueness, positivity, strict monotonicity, and holomorphic extension on $\mathbb{R}$ for **all** odd $\mu \in \mathbb{N}$ (including $\mu = 1$), and non-existence for **all** even $\mu \in \mathbb{N}$ (including $\mu = 0$) in `Papers.arxiv_2209_01523.theorem_hm_main` and `Papers.arxiv_2209_01523.theorem_hm_main_complex` (`HastingsMcLeodUniqueness.lean:1172, 1185`).
- **Dominant derivative term in Lemma 4.11**: In expanding $V_{k_1}(x) - V_{k_2}(x)$ for $x \to -\infty$, `main.tex:448-450` omits the derivative difference contribution $(y_{k_1}'(x) + y_{k_2}'(x))(y_{k_1}'(x) - y_{k_2}'(x))$ and writes $-2 y_f''(x) p(x)(1 + o(1))$. Because $y_{k_j}'(x) \sim -\frac{\mu}{2\sqrt{2}}(-x)^{\mu/2 - 1}$ and $p'(x) \sim \sqrt{2}(-x)^{\mu/2} p(x)$, the omitted derivative term has leading asymptotic $-\mu (-x)^{\mu - 1} p(x)$, which strictly dominates $-2 y_f''(x) p(x) = O((-x)^{\mu/2 - 2} p(x))$ and has the required negative sign for every odd $\mu \ge 1$ (whereas $-2 y_f''(x) p(x) > 0$ at $\mu = 1$). `Papers.arxiv_2209_01523.lemma_411_energy_diff_sharp_asymptotic` (`HastingsMcLeodUniqueness.lean:813`) retains the complete identity and proves $(V_1(x) - V_2(x)) / ((-x)^{\mu - 1}(y_1(x) - y_2(x))) \to -\mu$ as $x \to -\infty$.

### 3. Remark 4.12 (`main.tex:458-459`): Supercritical non-convexity at $\mu = 1$ and subcritical asymptotics

- **Supercritical convexity (`k > k*`)**: Remark 4.12 states that for odd $\mu$ and $k > k^*$ (where $k^*$ is the unique Hastings–McLeod parameter), the solutions $y_k(x)$ are "positive and convex for all $x$, becoming singular at some finite point as $x$ decreases." At $\mu = 1$ (the classical second Painlevé equation $y'' = 2 y^3 + x y$), the formal series $y_f(x) = (-x)^{1/2}/\sqrt{2} - (-x)^{-5/2}/(8\sqrt{2}) + \cdots$ gives $2 y_{k^*}(x)^2 + x = -\frac{1}{4}(-x)^{-2} + O((-x)^{-5}) < 0$ for sufficiently negative $x$, so $y_{k^*}''(x) < 0$ for all sufficiently negative $x$. By continuous dependence of $y_k$ on $k$, every supercritical solution $y_k$ with $k > k^*$ sufficiently close to $k^*$ also satisfies $y_k''(x_0) < 0$ at some point $x_0$ of its maximal domain, and therefore is not convex on its entire domain.
  - **Counterexample in Lean**: `Papers.arxiv_2209_01523.exists_supercritical_not_convex_mu_one` (`ShootingTrichotomy.lean:259`) proves that for $\mu = 1$ and the unique Hastings–McLeod parameter $k^*$, there exists $\delta > 0$ such that for every $k \in (k^*, k^* + \delta)$ there is $x_0 \in \mathrm{decayingDomain}\ 1\ k$ with $y_k''(x_0) < 0$.
  - **Repaired supercritical statement**: For every odd $\mu \ge 1$ and every $k > k^*$, the solution $y_k$ is strictly positive ($y_{k^*}(x) < y_k(x)$) and strictly decreasing ($y_k'(x) < 0$) on its entire maximal existence domain $(x_{\mathrm{sing}}, \infty)$, and blows up at a finite singularity $x_{\mathrm{sing}} \in \mathbb{R}$ (`Papers.arxiv_2209_01523.hm_parameter_trichotomy` and `Papers.arxiv_2209_01523.hmBlowUpSet_eq_Ioi`).
- **Subcritical boundedness and oscillation (`0 < k < k*`)**: For $0 < k < k^*$ and every odd $\mu \ge 1$, `Papers.arxiv_2209_01523.hm_parameter_trichotomy` (`ShootingTrichotomy.lean:207`) and `hmNegSet_eq_Ioo` prove global existence on $\mathbb{R}$ (`decayingSingPoint μ k = ⊥`), the comparison bound $|y_k(x)| < y_{k^*}(x)$ for all $x \in \mathbb{R}$, and negative crossing ($\exists x \in \mathbb{R},\ y_k(x) < 0$). Remark 4.12's further unproved claim that $0 < k < k^*$ solutions are globally bounded and satisfy Eq. (2.3) (`main.tex:154-158`) is omitted: boundedness on $\mathbb{R}$ does not follow from $|y_k(x)| < y_{k^*}(x)$ because $y_{k^*}(x) \to +\infty$ as $x \to -\infty$, and for $\mu = 1$ the oscillatory asymptotics require the logarithmic phase shift noted in `main.tex:158`.
