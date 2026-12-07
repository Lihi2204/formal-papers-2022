# Elements of Random Analysis about the Gamma Generalized Hyperbolic Distribution Lévy Stochastic Process

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2212.06268v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_2212_06268`.

## Formalization Notes

The notes below record six mathematical statement discrepancies encountered while formalizing
`arXiv:2212.06268v1` (Nafy Ngom, Aladji Babacar Niang, Soumaila Dembelé, and Gane Samb Lo,
*Elements of Randoms Analysis about the Gamma Generalized Hyperbolic Distribution Levy Stochastic
Process*, compiled source file
`2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`).
For each item, the codebase provides both a Lean counterexample on genuine positive parameters
satisfying the paper's standing assumptions and the amended statement proved in Lean with standard
axioms. None of Items 1–5 affects Equation (1.2) or the downstream results in Sections 2–4,
and Item 6 strengthens Theorem 1 for right-continuous (càdlàg) realizations.

---

### 1. Reciprocal GIG Normalizing Constant in Terms of $K_a$ (`arXiv:2212.06268v1`, Subsection 1.2, line 202)

- **Source location**: Subsection 1.2, unnumbered display on line 202.
- **Note**: For $C(a, b, c) = \int_0^{+\infty} x^{a - 1} e^{-(b x + c / x) / 2}\,dx$ ($b > 0$,
  $c > 0$), line 202 writes
  $$\frac{1}{C(a, b, c)} = \frac{b^{-a} (b c)^{a / 2}}{2 K_a\bigl((b c)^{1 / 2}\bigr)}.$$
  Substituting $x = \sqrt{c / b}\,t$ in the defining integral gives
  $C(a, b, c) = 2 (c / b)^{a / 2} K_a(\sqrt{b c})$, so the reciprocal carries the opposite sign on
  $a$:
  $$\frac{1}{C(a, b, c)} = \frac{(b / c)^{a / 2}}{2 K_a\bigl((b c)^{1 / 2}\bigr)}
    = \frac{b^a (b c)^{-a / 2}}{2 K_a\bigl((b c)^{1 / 2}\bigr)}.$$
  Since $b^{-a} (b c)^{a / 2} = (c / b)^{a / 2}$, the displayed expression disagrees with
  $1 / C(a, b, c)$ whenever $a \neq 0$ and $b \neq c$.
- **Counterexamples**:
  `Papers.arxiv_2212_06268.inv_gigIntegral_ne_paper_line202` (for all $a \neq 0$, $b > 0$, $c > 0$
  with $b \neq c$) and `Papers.arxiv_2212_06268.inv_gigIntegral_ne_paper_line202_witness`
  ($a = 1 / 2$, $b = 1$, $c = 4$) in `Papers/arxiv_2212_06268/Distributions.lean`.
- **Amended statements**: `Papers.arxiv_2212_06268.inv_gigIntegral_eq_besselK` and
  `Papers.arxiv_2212_06268.inv_gigIntegral_eq_div_besselK` in
  `Papers/arxiv_2212_06268/Distributions.lean`.

---

### 2. Exponent $a / b$ in the Integral Representation of $K_a\bigl((b c)^{1 / 2}\bigr)$ (`arXiv:2212.06268v1`, Subsection 1.2, lines 209–210)

- **Source location**: Subsection 1.2, unnumbered display on lines 209–210.
- **Note**: Lines 209–210 write
  $$K_a\bigl((b c)^{1 / 2}\bigr)
    = \frac{c^{-a} (b c)^{a / b}}{2} \int_0^{+\infty} x^{a - 1} e^{-(b x + c / x) / 2}\,dx,$$
  with exponent $a / b$ on $(b c)$ in place of $a / 2$. With $a / 2$, the prefactor simplifies to
  $\frac{1}{2} c^{-a} (b c)^{a / 2} = \frac{1}{2} (b / c)^{a / 2}$, matching
  $C(a, b, c) = 2 (c / b)^{a / 2} K_a(\sqrt{b c})$.
- **Counterexample**: `Papers.arxiv_2212_06268.besselK_ne_paper_line209` ($a = 1 / 2$, $b = 1$,
  $c = 4$, where $(b c)^{a / b} = 4^{1 / 2} = 2 \neq 4^{1 / 4} = (b c)^{a / 2}$) in
  `Papers/arxiv_2212_06268/Distributions.lean`.
- **Formalized statement**: `Papers.arxiv_2212_06268.besselK_eq_mul_gigIntegral` in
  `Papers/arxiv_2212_06268/Distributions.lean`.

---

### 3. Unscaled Exponential Factor in $\Gamma^-(a)$ for $D(a, c)$ (`arXiv:2212.06268v1`, Subsection 1.2, lines 250–252)

- **Source location**: Subsection 1.2, unnumbered display on lines 250–252.
- **Note**: For $a > 0$ and $c > 0$, lines 243 and 250–252 define
  $D(a, c) = \int_0^{+\infty} x^{-(a + 1)} e^{-c / (2 x)}\,dx$ and write
  $$D(a, c) = \left(\frac{c}{2}\right)^{-a} \Gamma^-(a), \qquad
    \Gamma^-(a) = \int_0^{+\infty} x^{-(a + 1)} e^{-c / (2 x)}\,dx.$$
  The integral written for $\Gamma^-(a)$ repeats $e^{-c / (2 x)}$ (so it equals $D(a, c)$ itself)
  rather than the unit-scale integrand $e^{-1 / x}$ (which evaluates via $u = 1 / x$ to
  $\Gamma(a)$). Under the displayed integral for $\Gamma^-(a)$, $(c / 2)^{-a} \Gamma^-(a)$ equals
  $D(a, c)$ only when $c = 2$.
- **Counterexamples**:
  `Papers.arxiv_2212_06268.invGammaIntegral_ne_paper_line250_of_ne_two` (for all $a > 0$, $c > 0$
  with $c \neq 2$) and `Papers.arxiv_2212_06268.invGammaIntegral_ne_paper_line250` ($a = 1$,
  $c = 4$) in `Papers/arxiv_2212_06268/Distributions.lean`.
- **Amended statements**: `Papers.arxiv_2212_06268.invGammaIntegral_eq`
  ($D(a, c) = (c / 2)^{-a} \Gamma(a)$) and
  `Papers.arxiv_2212_06268.integral_rpow_neg_add_one_exp_neg_inv`
  ($\int_0^{+\infty} x^{-(a + 1)} e^{-1 / x}\,dx = \Gamma(a)$) in
  `Papers/arxiv_2212_06268/Distributions.lean`.

---

### 4. Exponent $u^{-2}$ in Unit-Scale Inverse-Gamma Mixture Density $f_{\mathrm{ig}, Z W^{1 / 2}}$ (`arXiv:2212.06268v1`, Subsection 1.2, lines 292–293)

- **Source location**: Subsection 1.2, unnumbered display on lines 292–293.
- **Note**: For $Z \sim \mathcal{N}(0, 1)$ independent of $W \sim \mathrm{Ig}(a, \beta)$
  ($a > 0$, $\beta > 0$), lines 292–293 write
  $$f_{\mathrm{ig}, Z W^{1 / 2}}(u)
    = \frac{2^{a + 1 / 2} \beta^a \Gamma(a + 1 / 2)}{\Gamma(a)\sqrt{2\pi}}
      \bigl(u^{-2} + 2\beta\bigr)^{-(a + 1 / 2)}, \quad u \in \mathbb{R},$$
  with $u^{-2}$ in place of $u^2$ (note that the general location-scale formula $f_{\mathrm{ig}, X}$
  on line 311 uses $\sigma^{-2}(u - \mu)^2 + 2\beta$). With $u^{-2}$, the function approaches the
  strictly positive limit $C (2\beta)^{-(a + 1 / 2)}$ as $|u| \to +\infty$ and is therefore not
  Lebesgue integrable over $\mathbb{R}$.
- **Counterexamples**: `Papers.arxiv_2212_06268.not_integrable_paper_line293` (non-integrability
  over $\mathbb{R}$ for all $a > 0$, $\beta > 0$) and
  `Papers.arxiv_2212_06268.igZSqrtW_density_ne_paper_line293` ($a = 1$, $\beta = 1 / 2$, $u = 2$)
  in `Papers/arxiv_2212_06268/Distributions.lean`.
- **Formalized statement**:
  `Papers.arxiv_2212_06268.nvmMeasure_zero_one_inverseGammaMeasure_eq_withDensity` in
  `Papers/arxiv_2212_06268/Distributions.lean`.

---

### 5. Stray Scale Factor $\sigma$ in Unit-Scale GIG Mixture Density $f_{\mathrm{gig}, Z W^{1 / 2}}$ (`arXiv:2212.06268v1`, Subsection 1.2, line 297)

- **Source location**: Subsection 1.2, unnumbered display on line 297.
- **Note**: For the unscaled product $Z W^{1 / 2}$ ($\mu = 0$, $\sigma = 1$) with
  $W \sim \mathrm{GIG}(a, b, c)$ ($b > 0$, $c > 0$), line 297 writes
  $$f_{\mathrm{gig}, Z W^{1 / 2}}(u)
    = \frac{1}{\sigma C(a, b, c)\sqrt{2\pi}}\,C\bigl(a - 1 / 2, b, c + u^2\bigr), \quad u \in \mathbb{R},$$
  retaining $\sigma$ in the denominator (anticipating the general $X = \mu + \sigma Z \sqrt{W}$
  density on line 317). Including $1 / \sigma$ makes the total integral over $\mathbb{R}$ equal
  $\sigma^{-1}$ rather than $1$ whenever $\sigma \neq 1$.
- **Counterexamples**: `Papers.arxiv_2212_06268.integral_paper_line297_eq_inv_sigma` and
  `Papers.arxiv_2212_06268.integral_paper_line297_witness_ne_one` ($\sigma = 2$, $a = b = c = 1$,
  giving integral $1 / 2 \neq 1$) in `Papers/arxiv_2212_06268/Distributions.lean`.
- **Formalized statement**:
  `Papers.arxiv_2212_06268.nvmMeasure_zero_one_gigMeasure_eq_withDensity` in
  `Papers/arxiv_2212_06268/Distributions.lean`.

---

### 6. Classical Total Variation $\mathbb{P}(V_T < \infty)$ of Càdlàg `gamma-gh` Lévy Processes (`arXiv:2212.06268v1`, Subsection 1.4, line 401 and Section 2, lines 427–433)

- **Source location**: Subsection 1.4, item `(a)` on line 401, and Section 2, introductory
  paragraph on lines 427–433.
- **Note**: Before introducing asymptotic bounded variation and proving Theorem 1,
  line 401 lists *"The non-where Totally Bounded variation"* and lines 427–433
  state that $\mathbb{P}(V_T < \infty) = 0$ (*"The last described situation actually happens"*), as
  is classical for Brownian motion. However, by Equation (1.2), the marginal law
  $\mathrm{gamma\text{-}gh}(a t, b, 0, \mu t, \sigma)$ ($a > 0$, $b > 0$, $\sigma > 0$,
  $\mu \in \mathbb{R}$) has characteristic function
  $$\psi_{Y^*(t)}(u) = e^{i \mu t u}\left(1 + \frac{\sigma^2 u^2}{2 b}\right)^{-a t}
    = e^{i \mu t u}\left(1 - \frac{i \sigma u}{\sqrt{2 b}}\right)^{-a t}
      \left(1 + \frac{i \sigma u}{\sqrt{2 b}}\right)^{-a t},$$
  which is the law of a drifted symmetric Variance Gamma (bilateral Gamma) process—a pure-jump
  finite-variation Lévy process plus linear drift $\mu t$. Consistently with Section 2's own
  increment moment computation, $\mathbb{E}[V_T(\pi)] \le (\sigma \sqrt{2 / b}\,a + |\mu|) T$ holds
  uniformly across **all** finite partitions $\pi$ of $[0, T]$. By monotone convergence along dyadic
  partitions (`boundedVariationOn_of_rightContinuous_dyadic`), every right-continuous (in
  particular, every càdlàg) realization of the $\mathrm{gamma\text{-}gh}(a, b, 0, \mu, \sigma)$ Lévy
  process on $[0, T]$ ($T > 0$) has finite classical supremum total variation almost surely:
  $$\mathbb{P}(V_T < \infty) = 1 \neq 0.$$
  By contrast, standard Brownian motion satisfies $\mathbb{P}(V_T < \infty) = 0$ and also fails
  asymptotic bounded variation almost surely. (In addition, the concluding display on line 718 writes
  $\mathbb{P}(\limsup_{n \to +\infty} V_k) = 0$ as shorthand for
  $\mathbb{P}(\limsup_{k \to +\infty} V_k = +\infty) = 0$.)
- **Counterexamples**:
  `Papers.arxiv_2212_06268.measure_totalVariationSup_lt_top_canonicalGammaGHProcess_eq_one` (for
  all $a > 0$, $b > 0$, $\sigma > 0$, $T > 0$, and $\mu \in \mathbb{R}$ on the càdlàg realization
  `canonicalGammaGHProcess`) and
  `Papers.arxiv_2212_06268.measure_totalVariationSup_lt_top_canonicalGammaGHProcess_unit`
  ($a = b = \sigma = T = 1$, $\mu = 0$) in `Papers/arxiv_2212_06268/Variation.lean`.
- **Amended and companion statements**:
  - Sequence-wise asymptotic bounded variation requiring no path regularity (matching the
    superposition proof of Theorem 1):
    `Papers.arxiv_2212_06268.IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariationOnSeq` in
    `Papers/arxiv_2212_06268/Variation.lean`.
  - Almost-sure classical bounded variation ($\mathbb{P}(V_T < \infty) = 1$) and uniform asymptotic
    bounded variation for every right-continuous / càdlàg realization:
    `Papers.arxiv_2212_06268.IsGammaGHLevyProcess.ae_boundedVariationOn_of_isLevyProcess`,
    `Papers.arxiv_2212_06268.IsGammaGHLevyProcess.measure_totalVariationSup_lt_top_eq_one_of_isLevyProcess`,
    and `Papers.arxiv_2212_06268.IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariation_of_isLevyProcess`
    in `Papers/arxiv_2212_06268/Variation.lean`.
  - Brownian motion contrast ($\mathbb{P}(V_T < \infty) = 0$ and almost-sure failure of asymptotic
    bounded variation):
    `Papers.arxiv_2212_06268.measure_totalVariationSup_lt_top_stdBrownianProcess_eq_zero`,
    `Papers.arxiv_2212_06268.ae_not_hasAsymptoticBoundedVariation_stdBrownianProcess`, and
    `Papers.arxiv_2212_06268.gammaGH_vs_brownian_dichotomy` in
    `Papers/arxiv_2212_06268/QuadraticVariation.lean`.

## Source & Attribution

- **Title**: *Elements of Randoms Analysis about the Gamma Generalized Hyperbolic Distribution Levy Stochastic Process*
- **Author(s)**: Nafy Ngom, Aladji Babacar Niang, Soumaila Dembele, Gane Samb Lo
- **Copyright**: Copyright © 2022 Nafy Ngom, Aladji Babacar Niang, Soumaila Dembele, Gane Samb Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06268 (`arXiv:2212.06268v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, criterion, example, proposition, and theorem in Sections 1–4 of
`arXiv:2212.06268v1` (including the parameter specializations and empirical Brownian construction
accompanying Figures 1–5) is formalized under standard Lean axioms, with zero external
megatheorems or unproven conjectures:

1. **Infinite divisibility criteria and classical examples (Subsection 1.1)**: equivalence between
   decomposability into i.i.d. sums (`IsInfDivIIDSum`), convolution roots
   (`ProbabilityTheory.IsInfinitelyDivisible`), characteristic-function integer powers and
   continuous-logarithm $1 / n$-roots, and Laplace-transform powers and $1 / n$-powers for
   nonnegative laws, together with explicit $n$-th convolution roots for Gaussian, shifted Poisson,
   and shifted Gamma distributions.
2. **Normal variance mixtures and generalized hyperbolic laws (Subsection 1.2)**: normal variance
   mixtures $X = \mu + \sigma Z \sqrt{W}$ (`nvmMeasure`), the half-plane diffeomorphism
   `nvmTransform` with joint and marginal Lebesgue densities, GIG / inverse-Gamma / Gamma
   normalizing integrals (`gigIntegral`, `invGammaIntegral`), three-branch GIG integrability
   characterization, modified Bessel-$K_a$ identities, densities and characteristic functions of
   `gammaGHMeasure`, `igGHMeasure`, and `gigGHMeasure`, infinite divisibility transfer from $W$ to
   $X$, convolution additivity and infinite divisibility of `gammaGHMeasure`, and exact absolute,
   quadratic, and fourth moments.
3. **Lévy processes, bilateral-Gamma realization, and path variation (Subsections 1.3–1.4 &
   Section 2)**: the four-condition marginal-law Lévy process predicate `HasLevyMarginalLaws` and
   its equivalence with `ProbabilityTheory.IsLevyProcessInProb`, infinite divisibility of Lévy
   marginals, concrete Brownian (`stdBrownianProcess`), Poisson (`unitPoissonProcess`), and Gamma
   (`gammaLevyProcess`) realizations, `IsGammaGHLevyProcess` and its unconditional càdlàg
   realization `canonicalGammaGHProcess` as a drifted difference of independent Gamma subordinators,
   split Euler-Gamma ratio bounds and vanishing-mesh limits, superposition Markov tail bounds,
   sequence-wise almost-sure asymptotic bounded variation for general `IsGammaGHLevyProcess`
   realizations, and almost-sure classical bounded variation ($\mathbb{P}(V_T < \infty) = 1$) and
   uniform asymptotic bounded variation for right-continuous / càdlàg realizations.
4. **Quadratic variation and comparison with Brownian motion (Section 3)**: exact finite-partition
   mean $a \sigma^2 T / b$ and variance $2 \sigma^4 a^2 b^{-2} \sum_j \delta_j^2 + 3 a \sigma^4 T / b^2$
   of centered quadratic variation, $L^2$ drift invariance across arbitrary $\mu \in \mathbb{R}$,
   non-convergence of `partitionQuadVar` in $L^2$ to any deterministic constant $c \in \mathbb{R}$
   as the mesh tends to zero (`IsGammaGHLevyProcess.not_tendsto_L2_const_partitionQuadVar`), and a
   side-by-side dichotomy (`gammaGH_vs_brownian_dichotomy`) against standard Brownian motion, whose
   quadratic variation converges in $L^2$ to $T$ while its paths almost surely fail both classical
   and asymptotic bounded variation.
5. **Empirical step-process construction and finite-dimensional weak convergence (Section 4 &
   Figures 1–5)**: row-independent triangular arrays (`IsEmpiricalGammaGHRow`), full-row sum laws,
   the càdlàg step process `empiricalGammaGHProcess` and its centered counterpart, increment
   independence, exact finite-$n$ characteristic functions and pointwise convergence, univariate and
   joint finite-dimensional weak convergence to any `IsGammaGHLevyProcess`
   (`IsGammaGHLevyProcess.tendsto_empiricalFDDProbMeasure`), canonical infinite-product realizations
   covering the Figure 1–4 parameter family ($n = 500$, $b = \mu = 1$, $\sigma = 1 / 2$,
   $a \in \{1 / 2, 1, 3, 10\}$), and the companion empirical Brownian process
   `empiricalBrownianProcess` converging in finite-dimensional distributions to
   `stdBrownianProcess`.

## Section-to-Module Mapping

| Paper section (`arXiv:2212.06268v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1.1 Infinite divisibility criteria & examples | `Papers/arxiv_2212_06268/InfinitelyDivisible.lean` | `IsInfDivIIDSum`, `isInfDivIIDSum_iff_isInfinitelyDivisible`, `isInfinitelyDivisible_iff_forall_charFun_pow`, `isInfinitelyDivisible_iff_forall_laplaceTransform_rpow`, `isInfinitelyDivisible_iff_exists_continuous_log_charFun_div`, `shiftedPoissonMeasure`, `shiftedGammaMeasure` |
| §1.2 Normal variance mixtures & GHD laws | `Papers/arxiv_2212_06268/Distributions.lean` | `nvmMeasure`, `nvmTransform`, `map_nvmTransform_prod_eq_withDensity`, `nvmMeasure_zero_one_eq_withDensity`, `gigIntegral`, `integrableOn_gigIntegrand_Ioi_iff`, `inv_gigIntegral_eq_besselK`, `besselK_eq_mul_gigIntegral`, `gammaGHMeasure`, `igGHMeasure`, `gigGHMeasure`, `charFun_gammaGHMeasure`, `isInfinitelyDivisible_gammaGHMeasure` |
| §§2–3 Deterministic partitions, variation & Gamma ratios | `Papers/arxiv_2212_06268/Partitions.lean` | `IntervalPartition`, `partitionVariation`, `totalVariationSup_eq_eVariationOn`, `partitionQuadVar`, `IsVanishingPartitionSeq`, `HasAsymptoticBoundedVariationOnSeq`, `HasAsymptoticBoundedVariation`, `superposePartitions`, `boundedVariationOn_of_rightContinuous_dyadic`, `gamma_add_half_div_gamma_le_sqrt_pi_mul`, `tendsto_sum_gamma_ratio_of_vanishing` |
| §§1.3–1.4 & §2 Lévy processes & Theorem 1 | `Papers/arxiv_2212_06268/Variation.lean` | `HasLevyMarginalLaws`, `hasLevyMarginalLaws_iff_isLevyProcessInProb`, `IsGammaGHLevyProcess`, `canonicalGammaGHProcess`, `IsGammaGHLevyProcess.integral_partitionVariation_zero`, `IsGammaGHLevyProcess.tendsto_variance_partitionVariation_zero`, `IsGammaGHLevyProcess.measureReal_iSup_partitionVariation_ge_le`, `IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariationOnSeq`, `IsGammaGHLevyProcess.ae_boundedVariationOn_of_isLevyProcess`, `IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariation_of_isLevyProcess` |
| §3 Quadratic variation (Theorem 2), Brownian contrast & FDD bridges | `Papers/arxiv_2212_06268/QuadraticVariation.lean` | `IsGammaGHLevyProcess.integral_partitionQuadVar_zero`, `IsGammaGHLevyProcess.variance_partitionQuadVar_zero`, `IsGammaGHLevyProcess.tendsto_integral_sq_partitionQuadVar_sub_const`, `IsGammaGHLevyProcess.not_tendsto_L2_const_partitionQuadVar`, `gammaGH_vs_brownian_dichotomy`, `IsGammaGHLevyProcess.tendsto_empiricalFDDProbMeasure`, `gammaGH_main_results_benchmark` |
| §4 Empirical construction (Equation (4.1)) & Figures 1–5 | `Papers/arxiv_2212_06268/Empirical.lean` | `IsEmpiricalGammaGHRow`, `IsEmpiricalGammaGHRow.hasLaw_sum`, `empiricalGammaGHProcess`, `empiricalCenteredGammaGHProcess`, `IsEmpiricalGammaGHRow.iIndepFun_increments`, `IsEmpiricalGammaGHRow.charFun_increment`, `tendsto_empiricalIncrementProbMeasure`, `tendsto_empiricalFDDProbMeasure`, `isEmpiricalGammaGHRow_simulation_params`, `empiricalBrownianProcess`, `tendsto_empiricalBrownianFDDProbMeasure` |
| Paper umbrella | `Papers/arxiv_2212_06268.lean` | Re-exports all six modules above |
