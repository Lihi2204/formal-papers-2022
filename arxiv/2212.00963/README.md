# Yang-Baxter Maps and Independence Preserving Property (`arXiv:2212.00963`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Makiko Sasada and Ryosuke Uozumi, *"Yang-Baxter maps and independence preserving property"* (`Yang-Baxter_submit_ver2.tex`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Source: Makiko Sasada and Ryosuke Uozumi, *"Yang-Baxter maps and independence preserving property"*, `Yang-Baxter_submit_ver2.tex` (`arXiv:2212.00963`, DOI `https://doi.org/10.1214/24-ejp1107`).

Formal verification revealed two minor typographical statement discrepancies in Corollary 1 of the compiled source. Both are formally disproved on genuine probability carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2212_00963/ErrataCounterexamples.lean` and proved in their sharp amended forms in `Papers/arxiv_2212_00963/Reductions.lean`.

### 1. `cor:ip (i)` Parameter Range for $F_{\mathrm{Be}}^{+,\delta}$ (`Yang-Baxter_submit_ver2.tex:549-554`)

- **Compiled statement**: Corollary 1(i) states that for $F = F_{\mathrm{Be}}^{+,\delta}$, the random variables
  $$X \sim \mathrm{Be}'(\lambda, a, b; \delta, 1) = \mathrm{Be}'_\delta\left(b + \frac{\lambda}{2}, a - \frac{\lambda}{2}, -a - \frac{\lambda}{2}\right), \qquad Y \sim \mathrm{Be}'(-\lambda, a, b; 0, 1) = \mathrm{Be}'\left(b - \frac{\lambda}{2}, \lambda\right),$$
  map to independent variables
  $$U \sim \mathrm{Be}'(\lambda, b, a; \delta, 1) = \mathrm{Be}'_\delta\left(a + \frac{\lambda}{2}, b - \frac{\lambda}{2}, -b - \frac{\lambda}{2}\right), \qquad V \sim \mathrm{Be}'(-\lambda, b, a; 0, 1) = \mathrm{Be}'\left(a - \frac{\lambda}{2}, \lambda\right)$$
  for all $\lambda \in \mathbb{R}$, $a, b > 0$ satisfying $-\min\{a, b\} < \lambda / 2 < \min\{a, b\}$.
- **Note**: In the singular limit $\beta \downarrow 0$ (`subsec:notation`, line 179), $\mathrm{Be}'(-\lambda, a, b; 0, 1) = \mathrm{Be}'(b - \lambda/2, \lambda)$ has density proportional to $x^{b - \lambda/2 - 1} (1 + x)^{-b - \lambda/2}$ on $(0, \infty)$, which is integrable on $(0, \infty)$ if and only if $\lambda > 0$ and $\lambda / 2 < b$ (matching the paper's convention for $\mathrm{Be}'(\lambda', a, b; 0, 1)$ requiring $\lambda' < 0$, here $\lambda' = -\lambda$). As noted immediately before Corollary 1 (`Yang-Baxter_submit_ver2.tex:540`), singular boundary values $p, q \in \{0, \infty\}$ can narrow the admissible parameter range; here $-\min\{a, b\} < \lambda / 2 < \min\{a, b\}$ was inherited verbatim from $\tilde{H}_I^{\alpha,\beta}$, leaving $\lambda \le 0$ unexcluded. Whenever $\lambda \le 0$, the claimed distributions for $Y$ and $V$ have non-integrable kernels and fail to define probability measures.
- **Formal disproof (`ErrataCounterexamples.lean`)**:
  - Standing non-vacuity witnesses: `Papers.arxiv_2212_00963.cor_ip_i_sharp_params_nonempty`, `Papers.arxiv_2212_00963.cor_ip_i_literal_range_inhabited_neg`, `Papers.arxiv_2212_00963.cor_ip_i_literal_range_inhabited_zero`.
  - Non-integrability for all $\lambda \le 0$ and at $\lambda \in \{-1, 0\}$: `Papers.arxiv_2212_00963.not_integrableOn_genBetaPrimeKernel_zero_one_of_nonpos`, `Papers.arxiv_2212_00963.cor_ip_i_counterexample_not_integrable`, `Papers.arxiv_2212_00963.cor_ip_i_counterexample_zero_not_integrable`.
  - Failure of `IsProbabilityMeasure` and `IsDetailedBalanceSolution`: `Papers.arxiv_2212_00963.not_isDetailedBalanceSolution_FBeDeltaPlus_of_nonpos`, `Papers.arxiv_2212_00963.cor_ip_i_counterexample_not_probMeasure`, `Papers.arxiv_2212_00963.cor_ip_i_counterexample_zero_not_probMeasure`, together with `Papers.arxiv_2212_00963.cor_ip_i_counterexample_X_isProb` isolating the failure to the $(0, 1)$ boundary components $Y, V$.
- **Adjusted formulation (`Reductions.lean`)**: Tightening the range to $0 < \lambda / 2 < \min\{a, b\}$ makes all four marginals valid non-Dirac probability measures and yields `Papers.arxiv_2212_00963.cor_ip_i_FBeDeltaPlus_map`, `Papers.arxiv_2212_00963.cor_ip_i_FBeDeltaPlus_betaPrimeDelta_map`, and `Papers.arxiv_2212_00963.cor_ip_i_FBeDeltaPlus_indepFun` (as well as the downstream historical corollaries `cor_ip_FBeDelta_*` and `cor_ip_FBe_*` in `ClassicalCorollaries.lean`).

### 2. `cor:ip (v)` Misprinted Parameter for $F_{\mathrm{GIG}}^{\alpha,\beta}$ (`Yang-Baxter_submit_ver2.tex:592`)

- **Compiled statement**: Corollary 1(v) states that for $F = F_{\mathrm{GIG}}^{\alpha,\beta}$, starting from $X \sim \mathrm{GIG}(\lambda, a, b; \alpha, 1) = \mathrm{GIG}(\lambda, a\alpha, b)$ and $Y \sim \mathrm{GIG}(\lambda, b, a; \beta, 1) = \mathrm{GIG}(\lambda, b\beta, a)$, the output variables satisfy
  $$U \sim \mathrm{GIG}(\lambda, b, a; \alpha, 1) = \mathrm{GIG}(\lambda, b\alpha, b), \qquad V \sim \mathrm{GIG}(\lambda, a, b; \beta, 1) = \mathrm{GIG}(\lambda, a\beta, b).$$
- **Note**: By definition (`subsec:notation`, line 188), $\mathrm{GIG}(\lambda, b, a; \alpha, 1) = \mathrm{GIG}(\lambda, b\alpha, a)$ rather than $\mathrm{GIG}(\lambda, b\alpha, b)$. The third parameter of the right-hand side for $U$ is misprinted as $b$ instead of $a$. Whenever $a \ne b$, the misprinted measure $\mathrm{GIG}(\lambda, b\alpha, b)$ differs from the true marginal $\mathrm{GIG}(\lambda, b\alpha, a)$, and the printed product law fails (for instance at $\alpha = \beta = 1$, where $F_{\mathrm{GIG}}^{1,1}(x, y) = (y, x)$ on $\mathbb{R}_+^2$).
- **Formal disproof (`ErrataCounterexamples.lean`)**:
  - Standing non-vacuity witness: `Papers.arxiv_2212_00963.cor_ip_v_params_nonempty`.
  - Distinctness of GIG measures with distinct third parameters (via `ProbabilityTheory.rnDeriv_gigMeasure`): `Papers.arxiv_2212_00963.gigMeasure_ne_of_right_ne`, `Papers.arxiv_2212_00963.gigPaperMeasure_ne_of_right_ne`, and `Papers.arxiv_2212_00963.cor_ip_v_printed_RHS_ne`.
  - Concrete marginal, pushforward, and detailed-balance counterexamples for all $\lambda \in \mathbb{R}$ and $a \ne b$ (and specifically $\alpha = \beta = 1, \lambda = 0, a = 1, b = 2$): `Papers.arxiv_2212_00963.cor_ip_v_counterexample_marginal`, `Papers.arxiv_2212_00963.cor_ip_v_counterexample_map_of_ne`, `Papers.arxiv_2212_00963.cor_ip_v_counterexample_map`.
- **Adjusted formulation (`Reductions.lean`)**: Replacing the misprinted right-hand side of $U$ with $\mathrm{GIG}(\lambda, b, a; \alpha, 1) = \mathrm{GIG}(\lambda, b\alpha, a)$ yields `Papers.arxiv_2212_00963.cor_ip_v_FGIG_map`, `Papers.arxiv_2212_00963.cor_ip_v_FGIG_gigPaper_map`, `Papers.arxiv_2212_00963.cor_ip_v_FGIG_gigMeasure_map`, and `Papers.arxiv_2212_00963.cor_ip_v_FGIG_indepFun`.

## Source & Attribution

- **Title**: *Yang-Baxter maps and independence preserving property*
- **Author(s)**: Makiko Sasada, Ryosuke Uozumi
- **Copyright**: Copyright © 2024 Makiko Sasada, Ryosuke Uozumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00963 (`arXiv:2212.00963v2`); DOI: https://doi.org/10.1214/24-ejp1107; Electronic Journal of Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules build cleanly inside `namespace Papers.arxiv_2212_00963` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Main results (`Theorem 1`, `Theorem 2`, `Corollary 1`)**: Formalized on canonical probability carriers (`ProbabilityTheory.gammaMeasure`, `ProbabilityTheory.betaMeasure`, `ProbabilityTheory.gigMeasure` from `PaperLib.Probability.Distributions.GeneralizedInverseGaussian`, `TauCeti.Probability.betaPrimeMeasure`, `TauCeti.Probability.inverseGammaMeasure`), `Real.IsOpenInterval` (`PaperLib.Analysis.Real.OpenInterval`), `OnePoint ℂ` / `Complex.mobiusEquiv` (`PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization`), and weak convergence via Scheffé's theorem (`TauCeti.MeasureTheory.Integral.Scheffe`).
- **Formalization notes handled (`## Formalization Notes`)**: Two typographical statement discrepancies in `cor:ip (i)` (`Yang-Baxter_submit_ver2.tex:549-554`) and `cor:ip (v)` (`Yang-Baxter_submit_ver2.tex:592`) are formally disproved on genuine carriers in `ErrataCounterexamples.lean` and proved in their sharp amended forms in `Reductions.lean` (`0 < λ / 2 < min{a, b}` for $F_{\mathrm{Be}}^{+,\delta}$ and $U \sim \mathrm{GIG}(\lambda, b\alpha, a)$ for $F_{\mathrm{GIG}}^{\alpha,\beta}$).
- **Historical background maps (`sec:IP`, Remark at `sec:special`)**: The historical Kac–Bernstein ($F_{\mathrm{N}}$), Ferguson ($F_{\mathrm{Exp}}$), and Arnold Cauchy ($F_{\mathrm{C}}$) maps are formalized with their domains, inverses, and measurability (`ClassicalMaps.lean`), and the tropical limit $F_{\mathrm{Ga}}^+ \to F_{\mathrm{Exp}}$ is proved (`ClassicalCorollaries.lean`), while all positive-quadrant classical IP laws derived in Section 5 ($F_{\mathrm{Be}}^\delta$, $F_{\mathrm{Be}}$, $F_{\mathrm{K-Ga},A}$, $F_{\mathrm{K-Ga},B}$, $F_{\mathrm{Ga}}$, $F_{\mathrm{GIG-Ga}}^+$, $F_{\mathrm{GIG-Ga}}$, $F_{\mathrm{GIG}}^{\alpha,\beta}$) are proved in full. Theorem 2(v) (`FKGaBTilde_eq`, `tendsto_FKGaBTilde_nhdsGT_FGaPlus`) is likewise proved; as noted in the final Remark of `sec:special`, Corollary 1 uses Theorem 2(iv) rather than (v) to derive the IP law for $F_{\mathrm{Ga}}^+$.

## Module Inventory

- `Papers/arxiv_2212_00963.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2212_00963/Maps.lean` — basic bijections ($I$, $\theta_\alpha$, $\pi$, odds maps), auxiliary polynomials $\sigma_1,\dots,\sigma_4$, and the `[2:2]` quadrirational Yang-Baxter maps $H_I^+$, $H_{II}^+$, $H_{III,A}$, $F_{\mathrm{GIG}} = H_{III,B}$.
- `Papers/arxiv_2212_00963/ClassicalMaps.lean` — classical, normalized ($F_*^+$), and zero-temperature tropical maps ($F_{\mathrm{N}}$, $F_{\mathrm{Ga}}$, $F_{\mathrm{Exp}}$, $F_{\mathrm{C}}$, $F_{\mathrm{Be}}$, $F_{\mathrm{GIG-Ga}}$, $F_{\mathrm{K-Ga},A}$, $F_{\mathrm{Be}}^\delta$, $F_{\mathrm{K-Ga},B}$, $F_{\mathrm{GIG,zero}}^{\alpha,\beta}$, $F_{\mathrm{Be,zero}}$, $F_{\mathrm{GIG,zero}}^{0,\infty}$) with conjugations, domains, inverses, and measurability.
- `Papers/arxiv_2212_00963/YangBaxter.lean` — set-theoretic and parameter-dependent Yang-Baxter equations, `liftParamMap`, Möbius and YB equivalences on $\mathbb{CP}^1 = \mathrm{OnePoint}\,\mathbb{C}$, PSTV Proposition 1 (`isParamYangBaxterMap_iff_of_isYBEquiv`), Yang-Baxter proofs for all four maps on $\mathbb{R}_+$, conjugation $H_{III,B} \leftrightarrow H_{III,A}$, and scaling limits `lem:scale (i)–(ii)`.
- `Papers/arxiv_2212_00963/Distributions.lean` — generalized Beta prime (`Be'`), Kummer Type 2 (`K`), 5-parameter/3-parameter `GIG`, `Be'_\delta`, and `K^{(2)}` densities and measures, exact `IntegrableOn` iff and `IsProbabilityMeasure` criteria (including $p, q = 0$), `subsec:notation` identifications with canonical Mathlib/TauCeti measures, and `lem:trans (i)–(iii)`.
- `Papers/arxiv_2212_00963/DistributionsLimits.lean` — large-$q$ Kummer $L^1$/weak limit to Gamma, singular scaling limits `lem:scale2 (i)–(ii)` ($\mathrm{Be}' \to \mathrm{K}$ and $\mathrm{K} \to \mathrm{GIG}$), and singular boundary limits $\beta \downarrow 0$.
- `Papers/arxiv_2212_00963/IndependencePreserving.lean` — `OpenInterval`, `IntervalBijection`, `IsNonDirac`, detailed balance solutions, `HasIPProperty`, IP-equivalence `df:IPeq` and IP preservation (`hasIPProperty_iff_of_ipEquiv`), 2D Jacobian detailed-balance criterion, and Scheffé weak-limit detailed-balance transfer theorems.
- `Papers/arxiv_2212_00963/ErrataCounterexamples.lean` — standing-hypothesis non-vacuity checks and standard-Lean-axioms disproofs of the literal parameter range of `cor:ip (i)` and the misprinted parameter of `cor:ip (v)`.
- `Papers/arxiv_2212_00963/MainTheorems.lean` — Theorem 1 (`thm:ip (i)–(iii)`): direct Jacobian proof for $H_I^+$ (`sec:proof` §4.1) and singular scaling limit proofs for $H_{II}^+$ and $H_{III,A}$ (`sec:proof` §4.2), in measure-pushforward, `HasIPProperty`, and `IndepFun`/`HasLaw` forms.
- `Papers/arxiv_2212_00963/Reductions.lean` — Theorem 2 (`thm:relation (i)–(vi)`), `IPEquiv` transfers from the Introduction diagram, and Corollary 1 (`cor:ip (i)–(v)`) including the sharpened `0 < λ / 2 < min{a, b}` repair for $F_{\mathrm{Be}}^{+,\delta}$ and corrected parameter for $F_{\mathrm{GIG}}^{\alpha,\beta}$.
- `Papers/arxiv_2212_00963/ClassicalCorollaries.lean` — classical Beta-delta distribution (`Be_\delta`), historical IP corollaries for $F_{\mathrm{Be}}^\delta$, $F_{\mathrm{Be}}$, $F_{\mathrm{K-Ga},A}$, $F_{\mathrm{Ga}}$, $F_{\mathrm{GIG-Ga}}^+$, $F_{\mathrm{GIG-Ga}}$, `HasIPProperty` instances for all classical `IntervalBijection`s, and zero-temperature tropical limits (`tendsto_FGaPlus_tropical_FExp`, `tendsto_FBePlus_tropical_FBeZero`, `tendsto_FGIG_tropical_FGIGZero`, `tendsto_FGIGGaPlus_tropical_FGIGZero0Inf`).

## Source-to-Lean Correspondence

| Source Reference (`Yang-Baxter_submit_ver2.tex`) | Primary Lean Declarations (`Papers.arxiv_2212_00963.*`) |
|:--- |:--- |
| `thm:ip (i)` (`L104-112`) | `thm_ip_i_map`, `thm_ip_i_detailedBalance`, `HIPlus_hasIPProperty`, `thm_ip_i_indepFun` |
| `thm:ip (ii)` (`L114-119`) | `thm_ip_ii_map`, `thm_ip_ii_detailedBalance`, `HIIPlus_hasIPProperty`, `thm_ip_ii_indepFun` |
| `thm:ip (iii)` (`L121-126`) | `thm_ip_iii_map`, `thm_ip_iii_map_gigPaperMeasure`, `thm_ip_iii_map_gigMeasure`, `HIIIA_hasIPProperty`, `thm_ip_iii_indepFun` |
| Intro `\xymatrix` diagram (`L131-135`) | `ipEquiv_HIPlus_HtildeI`, `ipEquiv_HIIPlus_HtildeII`, `ipEquiv_HIIPlus_HhatII`, `ipEquiv_HIIIA_FGIG`, `tendsto_*` |
| `subsec:notation` (`L145-189`) | `invMap`, `scaleMap`, `swapMap`, `genBetaPrimeMeasure`, `kummerMeasure`, `gig5Measure`, `betaPrimeDeltaMeasure`, `kummerTypeTwoMeasure` |
| `sec:YB-map` Möbius & YB equiv, PSTV Prop 1 (`L206-259`) | `IsYangBaxterMap`, `IsParamYangBaxterMap`, `IsMobEquiv`, `IsYBEquiv`, `isParamYangBaxterMap_iff_of_isYBEquiv`, `*Pos_isParamYangBaxterMap`, `HIIIB_eq_conj_HIIIA` |
| `lem:scale (i)–(ii)` (`L263-269`) | `tendsto_HIPlus_scale`, `tendsto_HIIPlus_scale` |
| `subsec:setting` & `df:IPeq` (`L275-297`) | `OpenInterval`, `IntervalBijection`, `IsNonDirac`, `IsDetailedBalanceIntervalSolution`, `HasIPProperty`, `IPEquiv`, `hasIPProperty_iff_of_ipEquiv` |
| `sec:IP` classical/tropical/normalized maps (`L306-396`) | `FN`, `FGa`, `FExp`, `FC`, `FBe`, `FGIGGa`, `FKGaA`, `FBeDelta`, `FKGaB`, `F*_hasIPProperty`, `tendsto_*_tropical_*` |
| `sec:proof` §4.1 Jacobian proof (`L402-443`) | `hasFDerivWithinAt_HIPlus`, `abs_det_fderiv_HIPlus`, `genBetaPrimeKernel_prod_HIPlus`, `integral_genBetaPrimeKernel_prod_HIPlus` |
| `lem:trans (i)–(iii)` (`L448-463`) | `map_invMap_genBetaPrimeMeasure`, `map_scaleMap_genBetaPrimeMeasure`, `map_scaleMap_kummerMeasure`, `map_invMap_gig5Measure`, `map_scaleMap_gig5Measure` |
| `lem:scale2 (i)–(ii)` (`L467-478`) | `tendsto_*_genBetaPrimeMeasure_nhdsGT_kummerMeasure`, `tendsto_*_kummerMeasure_nhdsGT_gig5Measure` |
| `thm:relation (i)–(vi)` (`L515-538`) | `HtildeIRat_zero_eq_FBeDeltaPlus`, `tendsto_HtildeI_nhdsGT_FBeDeltaPlus`, `tendsto_HtildeII_nhdsGT_FKGaAPlus`, `tendsto_HhatII_nhdsGT_FKGaBPlus`, `tendsto_FKGaATilde_nhdsGT_FGaPlus`, `tendsto_FKGaBTilde_nhdsGT_FGaPlus`, `thm_relation_vi` |
| `cor:ip (i)` (`L544-554`) | `cor_ip_i_HtildeI_map`, `cor_ip_i_FBeDeltaPlus_map` (adjusted formulation); `cor_ip_i_counterexample_*` (`## Formalization Notes`) |
| `cor:ip (ii)–(iv)` (`L555-588`) | `cor_ip_ii_*`, `cor_ip_iii_*`, `cor_ip_iv_*`, `cor_ip_FBeDelta_*`, `cor_ip_FBe_*`, `cor_ip_FKGaA_*`, `cor_ip_FGa_*` |
| `cor:ip (v)` (`L589-594`) | `cor_ip_v_FGIG_*` (corrected parameter); `cor_ip_v_counterexample_*` (`## Formalization Notes`), `cor_ip_FGIGGa*` |
