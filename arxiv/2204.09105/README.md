# An Improved Central Limit Theorem and Fast Convergence Rates for Entropic Transportation Costs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2204.09105v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records five minor, repairable statement discrepancies encountered when formalizing
*An improved central limit theorem and fast convergence rates for entropic transportation costs*
by Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, and Jonathan Niles-Weed
(`arXiv:2204.09105v2`, `sinkhornFINAL.tex`). None of these affect the
paper's main qualitative or asymptotic conclusions; in every case, both an explicit counterexample
to the literal printed inequality (proved under standard Lean axioms in
`Papers/arxiv_2204_09105/Counterexamples.lean`) and the sharp repaired statement (together with the
verbatim statement on its natural parameter regime $\sigma \ge 1$ or $D_\Omega \ge 1$) are proved in
`namespace Papers.arxiv_2204_09105`.

---

### 1. Small-$\sigma$ Prefactors in Shifted Potential Derivative Bounds (Eqs. (13)–(14))

- **Location**: `sinkhornFINAL.tex:250–262` (`arXiv:2204.09105v2`).
- **Printed statement**: For $\sigma^2$-subgaussian $P, Q \in \mathcal{P}(\mathbb{R}^d)$ and
  normalized optimal potentials $(f^*, g^*)$ at $\varepsilon = 1$, for $k = |\alpha| \ge 1$,
  $$|D^\alpha(f^* - \tfrac{1}{2}\|\cdot\|^2)(x)| \le C_{k,d}\sigma^k(\sigma + \sigma^2)^k
    \quad (\|x\| \le \sqrt{d}\sigma),$$
  $$|D^\alpha(f^* - \tfrac{1}{2}\|\cdot\|^2)(x)| \le C_{k,d}\sigma^k(\sqrt{\sigma\|x\|} + \sigma\|x\|)^k
    \quad (\|x\| \ge \sqrt{d}\sigma).$$
- **Formalization note**: In Proposition 1 of Mena and Niles-Weed (2019), the inner factors carry an
  additive $+1$, namely $(1 + \sigma + \sigma^2)^k$ and $(1 + \sqrt{\sigma\|x\|} + \sigma\|x\|)^k$
  (giving $O(\sigma^k)$ rather than $O(\sigma^{2k})$ as $\sigma \to 0^+$). For $d = 1, k = 1$,
  $P = \delta_0$, and $Q = \delta_{(\sigma/2) e_0}$ (both $\sigma^2$-subgaussian),
  $f^*(z) - \frac{1}{2}\|z\|^2 = -\frac{\sigma}{2} z_0 + \frac{\sigma^2}{16}$ has constant first
  derivative $|\partial_0(f^* - \frac{1}{2}\|\cdot\|^2)(x)| = \frac{\sigma}{2}$, which exceeds
  $C_{1,1}\sigma(\sigma + \sigma^2)$ (and $C_{1,1}\sigma(\sqrt{\sigma\|x\|} + \sigma\|x\|)$ at
  $\|x\| = \sigma$) as $\sigma \to 0^+$.
- **Lean declarations**:
  - Counterexample & non-vacuity witness:
    `Papers.arxiv_2204_09105.not_uniform_small_sigma_bound1_bound2`,
    `Papers.arxiv_2204_09105.exists_normalizedOptimalPotentialPair_subgaussian_witness`
    (`Counterexamples.lean`).
  - Verbatim $\sigma \ge 1$ theorem & all-$\sigma > 0$ repairs:
    `Papers.arxiv_2204_09105.shifted_potential_bounds_sigma_ge_one`,
    `Papers.arxiv_2204_09105.shifted_potential_bounds_all_sigma`,
    `Papers.arxiv_2204_09105.global_potential_bounds_subgaussian` (`Basic.lean`).

---

### 2. Empirical Covering-Number Exponent, Radius Scaling, and $s \ge 1$ in Lemma 3.1 (Eq. (16))

- **Location**: `sinkhornFINAL.tex:281, 288–292` (`arXiv:2204.09105v2`).
- **Printed statement**: For nonnegative integer $s$ and
  $L = \frac{1}{n}\sum_{i=1}^n e^{-\|X_i\|^2 / (4 d \sigma^2)}$,
  $$\log \mathcal{N}(\epsilon, \mathcal{G}^s(C), L_2(P_n)) \le
    C_{s,d} L^{\frac{d}{2s}} \epsilon^{-\frac{d}{s}} (1 + \sigma^d)(1 + \sigma^s)^{\frac{d}{s}}.$$
- **Formalization note**: Three minor typographical omissions occur relative to Proposition 3 of
  Mena and Niles-Weed (2019):
  1. $L$ requires the positive exponent $L = \frac{1}{n}\sum_{i=1}^n e^{+\|X_i\|^2 / (4 d \sigma^2)}$
     (used in the paper's subsequent moment bound via Lemma 2.1); with a minus sign,
     $L(R e_0) = e^{-R^2 / 4} \to 0$ as $R \to \infty$ while $\mathcal{G}^1(1)$ has covering number
     at least $3$ at radius $\epsilon = 1/4$.
  2. By scale homogeneity $\mathcal{G}^s(C) = C \cdot \mathcal{G}^s(1)$, $\epsilon^{-d/s}$ scales as
     $(C / \epsilon)^{d/s}$ (used at $C = 1$ on the unit ball of $\mathcal{G}^s$ in line 346), and
     matching the $(1 + \|x\|^3)$ zeroth-order weight requires $(1 + \sigma^{\max(3, s+1)})^{d/s}$.
  3. Positive smoothness $s \ge 1$ is required (the paper invokes Eq. (16) only at
     $s = \lfloor d / 2 \rfloor + 1 \ge 1$ on line 342); at $s = 0$, $\mathcal{G}^0(1)$ has
     arbitrarily large finite-sample covering numbers as $\epsilon \to 0^+$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2204_09105.donsker_covering_bound_counterexamples`
    (`Counterexamples.lean`).
  - Repaired theorem: `Papers.arxiv_2204_09105.donsker_covering_bound` (`EmpiricalPotentials.lean`).

---

### 3. Multi-Index $\beta$-Dependence in Lemma 4.3

- **Location**: `sinkhornFINAL.tex:538–554` (`arXiv:2204.09105v2`).
- **Printed statement**: For any multi-index $\beta$, $x \mapsto x^\beta e^{h^*(x, y) - \frac{1}{2}\|x - y\|^2}$
  has $\mathcal{C}^s(\Omega)$ norm at most $c_{d, s} e^{D_\Omega^2}(1 + D_\Omega^{s + |\beta|})$ for a
  constant $c_{d, s}$ depending only on $d$ and $s$.
- **Formalization note**: Differentiating $x^\beta$ brings down polynomial factors in $|\beta|$: for
  $d = 1, s = 1$, $\Omega = [0, 1] e_0$ ($D_\Omega = 1$), $P = Q = \delta_0$,
  $f^*(z) = g^*(z) = \frac{1}{2}\|z\|^2$, and $y = 0$, the function equals $x_0^m$ ($\beta = m e_0$)
  with first derivative $m$ at $x = e_0$, which grows unboundedly with $m$ while
  $e^{D_\Omega^2}(1 + D_\Omega^{1 + m}) = 2 e$ is fixed. In the paper, Lemma 4.3 is applied solely
  inside Lemma 4.8 (`sinkhornFINAL.tex:733–740`) to multi-indices $\beta_j$ satisfying
  $|\beta_j| \le |\alpha| \le s$, a finite set on which taking the maximum yields a $\beta$-uniform
  constant $c_{d, s}$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2204_09105.not_beta_uniform_gibbsMonomial_smoothNorm`
    (`Counterexamples.lean`).
  - Repaired theorems: `Papers.arxiv_2204_09105.gibbsMonomial_smoothNormOn_le` (general $\beta$ with
    $c_{d, s, \beta}$) and `Papers.arxiv_2204_09105.gibbsMonomial_smoothNormOn_le_of_le`
    ($\beta$-uniform $c_{d, s}$ for $|\beta| \le s$, `PotentialRegularity.lean`).

---

### 4. Small-Diameter $(1 + D_\Omega)^p$ Factors in Sections 4 and 5

- **Location**: Theorem 4.5 (`sinkhornFINAL.tex:596–606`), Lemma 4.8
  (`sinkhornFINAL.tex:674–681, 739–745`), Lemma 4.9
  (`sinkhornFINAL.tex:767–774, 808–813`), and Theorem 5.1
  (`sinkhornFINAL.tex:975–986`) (`arXiv:2204.09105v2`).
- **Printed statements**: On lines 735 and 808 of `sinkhornFINAL.tex`, the proofs obtain factors of
  $(1 + D_\Omega^{s + |\beta_j|})$ and $(1 + D_\Omega^{2s})$, which are then simplified on lines 739
  and 812 to pure powers $D_\Omega^{|\beta_j| + s}$ and $D_\Omega^{2s}$ (valid for $D_\Omega \ge 1$),
  propagating pure powers $D_\Omega^{5(d+1)}$ in Theorem 4.5 and $D_\Omega^{\frac{3d}{2}+1}$ in
  Theorem 5.1.
- **Formalization note**: When $D_\Omega = \delta \in (0, 1]$ tends to $0^+$, the two-point interval
  family $\Omega_\delta = [0, \delta] e_0$, $P_\delta = \frac{1}{2}(\delta_0 + \delta_{\delta e_0})$,
  $Q = \delta_0$ satisfies $\|D^{e_0}(g^* - g_0)\|_{\infty, \Omega_\delta}^2 \ge \delta^2 / 4$,
  $\mathbb{E}[\|g_0 - g^*\|_{\mathcal{C}^s(\Omega_\delta)}^2] \ge \delta^2 / 8$, and
  $\mathbb{E}[D_1(P_0, P_\delta)] \ge \delta^2 / 16$ in every dimension $d \ge 1$, whereas the pure
  powers $\delta^6$, $\delta^{5(d+1)}$, and $\delta^{\frac{3d}{2}+1}$ are $o(\delta^2)$ (and in
  Lemma 4.9 the marginal $L^2$ sum vanishes while the pure-$D_\Omega^{2s}$ lower bound is strictly
  positive for $s \ge 2$). Retaining $(1 + D_\Omega)^p$ yields bounds valid across all compact
  supports $\Omega \subset \mathbb{R}^d$, and recovers the verbatim pure-$D_\Omega$ formulas whenever
  $D_\Omega \ge 1$.
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2204_09105.not_pure_diam_power_technical1`,
    `Papers.arxiv_2204_09105.not_pure_diam_power_uniform_poten`,
    `Papers.arxiv_2204_09105.not_pure_diam_power_potential_rate`,
    `Papers.arxiv_2204_09105.not_pure_diam_power_sinkhornDiv_rate` (`Counterexamples.lean`).
  - Repaired all-$D_\Omega$ and verbatim $D_\Omega \ge 1$ theorems:
    `potential_partialDeriv_diff_sq_le` / `potential_partialDeriv_diff_sq_le_diam_ge_one`
    (`TechnicalLemmas.lean`), `marginal_L2_sum_ge_sup_sq` / `marginal_L2_sum_ge_sup_sq_diam_ge_one`
    (`PotentialStability.lean`), `empirical_potential_smoothNorm_rate` /
    `empirical_potential_smoothNorm_rate_diam_ge_one` (`PotentialRates.lean`), and
    `empirical_sinkhornDiv_rate` / `empirical_sinkhornDiv_rate_diam_ge_one`
    (`SinkhornDivergence.lean`).

---

### 5. Cost-Normalization Factor of $2$ in Section 6 Gaussian Benchmark Formula

- **Location**: `sinkhornFINAL.tex:1108–1112` (`arXiv:2204.09105v2`).
- **Printed statement**: For $P = \mathcal{N}(0, \frac{1}{2} I_d)$ and
  $Q = \mathcal{N}((1, \dots, 1)^\top, \frac{1}{2} I_d)$,
  $$S_\varepsilon(P, Q) = 2 d - \frac{\varepsilon}{2}\left(d\sqrt{1 + \frac{4}{\varepsilon^2}} -
    d\log\left(1 + \sqrt{1 + \frac{4}{\varepsilon^2}}\right) + d\log 2 - d\right).$$
- **Formalization note**: The cited Gaussian closed-form references use the unhalved squared
  Euclidean cost $c_{\mathrm{unhalved}}(x, y) = \|x - y\|^2$, whereas Eq. (1) defines
  $S_\varepsilon(P, Q)$ with the halved cost $c(x, y) = \frac{1}{2}\|x - y\|^2$, related by
  $S_\varepsilon^{\|\cdot\|^2}(P, Q) = 2 S_{\varepsilon / 2}^{\frac{1}{2}\|\cdot\|^2}(P, Q)$. Under
  Eq. (1), the exact value is
  $$S_\varepsilon(P, Q) = d - \frac{\varepsilon}{2}\left(d\sqrt{1 + \frac{1}{\varepsilon^2}} -
    d\log\left(1 + \sqrt{1 + \frac{1}{\varepsilon^2}}\right) + d\log 2 - d\right)$$
  (approaching $W_2^2(P, Q) / 2 = d / 2$ rather than $d$ as $\varepsilon \to 0^+$, and strictly
  smaller by more than $1 / 2$ at $d = 1, \varepsilon = 2$).
- **Lean declarations**:
  - Exact closed form: `Papers.arxiv_2204_09105.entropicCost_isotropicHalfGaussian`
    (`GaussianCost.lean`).
  - Relation to printed formula & strict separation at $(d, \varepsilon) = (1, 2)$:
    `Papers.arxiv_2204_09105.gaussian_closed_form_cost_discrepancy` (`Counterexamples.lean`).

## Source & Attribution

- **Title**: An improved central limit theorem and fast convergence rates for entropic transportation costs
- **Author(s)**: Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed
- **Copyright**: Copyright © 2022–2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2204.09105 (`arXiv:2204.09105v2`; published in *SIAM Journal on Mathematics of Data Science*, 2023, DOI: `10.1137/22m149260x`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind; see Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2204_09105/` (together with `Papers/arxiv_2204_09105.lean` and `README.md`) are an AI-generated formalization adapted from the preprint `arXiv:2204.09105v2`, translating its mathematical definitions, statements, and proofs into Lean 4 (including repaired formulations and explicit counterexamples for five minor statement discrepancies noted in `## Formalization Notes` above). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations exported by `Papers/arxiv_2204_09105.lean` depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). No open-conjecture hypotheses or unproved
assumptions are used.

Every mathematical definition, lemma, proposition, remark, corollary, and theorem in Sections 1–6
of `sinkhornFINAL.tex` (`arXiv:2204.09105v2`) is formalized in `namespace Papers.arxiv_2204_09105`:

- **Sections 1–2 (`Basic.lean`)**: Quadratic entropic transportation cost $S_\varepsilon(P, Q)$
  (Eq. (1)), unit-temperature cost $S(P, Q) = S_1(P, Q)$, dilation pushforward
  $P^\varepsilon$ and temperature rescaling $S_\varepsilon(P, Q) = \varepsilon S_1(P^\varepsilon,
  Q^\varepsilon)$, weak and strong duality (Eq. (9)), Schrödinger optimality
  equations (Eqs. (10), (12)), symmetric normalization (Eq. (11)),
  optimal Gibbs coupling, shifted potential and derivative bounds (Eqs. (13)–(14)),
  and the uniform empirical subgaussian proxy (Lemma 2.1).
- **Section 3 (`EmpiricalPotentials.lean`, `WeightedConvergence.lean`, `BiasConvergence.lean`,
  `CentralLimitTheorem.lean`, `StatisticalInference.lean`)**: Weighted smooth function classes
  $\mathcal{G}^s(C)$ and Banach space $(\mathcal{G}^s, \|\cdot\|_s)$ (Eq. (15)),
  empirical $L_2(P_n)$ covering numbers (Lemma 3.1, Eq. (16)), empirical-process dual
  norm $\|\mathbb{G}_n\|'_s$, convergence of empirical Schrödinger potentials in $\mathcal{G}^s$
  (Lemma 3.3), $o(n^{-1/2})$ bias decay at unit and general
  regularization (Lemma 3.2, Corollary 3.4),
  fast $O(n^{-1})$ compact-support bias bound (Remark 3.5, Eq. (21)),
  one- and two-sample population-centered and mean-centered central limit
  theorems (Theorem 3.6, Eq. (22)), and one-sample plug-in variance
  consistency, Studentized CLT, and asymptotic $1 - \alpha$ confidence interval
  (Eqs. (23)–(24)).
- **Section 4 & Appendix (`PotentialRegularity.lean`, `DualNormBounds.lean`, `TechnicalLemmas.lean`,
  `PotentialStability.lean`, `PotentialRates.lean`)**: Zero-$Q$-mean normalization
  (Eq. (25)), compact-support potential and Gibbs-monomial regularity
  (Lemma 4.1, Remark 4.2, Lemma 4.3, Lemma 4.4, Eq. (27)), $\mathcal{C}^s_1(\Omega)$ dual
  norm and empirical mean-square bound (Eqs. (30), (37)), quadratic
  concavity (Lemma 4.6), Lipschitz dual difference
  (Lemma 4.7), derivative-to-supremum comparison
  (Lemma 4.8), marginal $L^2$-to-$L^\infty$ comparison
  (Eq. (33), Lemma 4.9), and $O(n^{-1})$ mean-squared
  $\mathcal{C}^s(\Omega)$ convergence rates for one- and two-sample empirical potentials
  (Theorem 4.5).
- **Section 5 (`SinkhornDivergence.lean`)**: Quadratic Sinkhorn divergence $D_\varepsilon(P, Q)$,
  symmetry, diagonal vanishing, nonnegativity, strict definiteness and weak-convergence
  characterization on compact supports, sample-space measurability/continuity, almost-sure empirical
  convergence, empirical Sinkhorn divergence decomposition (Section 5), and $O(n^{-1})$ one- and two-sample expected
  convergence rates (Theorem 5.1).
- **Section 6 (`StatisticalInference.lean`, `GaussianCost.lean`)**: Two-sample population- and
  plug-in-standardized CLTs (Section 6), two-sample empirical variance consistency
  (Section 6), asymptotic $1 - \alpha$ coverage of $CI^{n,m}_\alpha$, and the
  exact closed-form entropic cost between $P = \mathcal{N}(0, \frac{1}{2} I_d)$ and
  $Q = \mathcal{N}((1, \dots, 1)^\top, \frac{1}{2} I_d)$ (`sinkhornFINAL.tex:1108–1112`). The
  Monte Carlo simulation table (`Table 1`) and empirical coverage plots (`Figure 1`) in Section 6
  are numerical illustrations computed via Python POT rather than mathematical claims.
- **Statement Discrepancies (`Counterexamples.lean`, `## Formalization Notes`)**: Five minor, repairable
  statement discrepancies (small-$\sigma$ prefactors in Eqs. (13)–(14),
  covering-number exponent/scaling in Lemma 3.1 (Eq. (16)), $\beta$-dependence in
  Lemma 4.3, small-diameter $(1 + D_\Omega)^p$ factors in Sections 4–5 when
  $D_\Omega < 1$, and a factor-of-$2$ cost-convention difference in the Section 6 Gaussian benchmark
  formula) are accompanied by both repaired theorems (plus verbatim $D_\Omega \ge 1$ / $\sigma \ge 1$
  forms) and explicit counterexamples under standard Lean axioms; see `## Formalization Notes` above.

## Module Map & Source Cross-Reference

| Submodule | TeX Reference (`sinkhornFINAL.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Basic.lean` | Eqs. (1), (9)–(14), Lemma 2.1 (`L106–274`) | `entropicCost`, `unitEntropicCost`, `rescaledMeasure`, `entropicCost_eq_mul_unitEntropicCost_rescaled`, `weak_duality_unitEntropicCost`, `strong_duality_unitEntropicCost`, `IsOptimalPotentialPair`, `IsNormalizedOptimalPotentialPair`, `exists_unique_normalizedOptimalPotentials`, `shifted_potential_bounds_all_sigma`, `shifted_potential_bounds_sigma_ge_one`, `empirical_subgaussian_proxy` |
| `EmpiricalPotentials.lean` | Eq. (15), Lemma 3.1 (Eq. (16)), $\|\cdot\|_s$, $\|\cdot\|'_s$ (`L281–296`, `L340–360`) | `normalizedPotentialLeft`, `normalizedPotentialRight`, `weightedClassGs`, `weightedSpaceGs`, `normGs`, `dualNormGs`, `empiricalProcessGn`, `donsker_covering_bound`, `integral_dualNormGs_empiricalProcessGn_sq_le` |
| `WeightedConvergence.lean` | Lemma 3.3 (`L367–373`, Appendix `L1168–1293`) | `tendsto_normGs_of_weak_subgaussian`, `tendsto_normGs_empiricalPotentials_ae`, `tendsto_integral_normGs_empiricalPotentials_sq` |
| `BiasConvergence.lean` | Lemma 3.2 (`L298–425`), Corollary 3.4 (`L427–434`) | `unitEntropicCost_sub_linear_bounds`, `entropicCost_linearization_L1_tendsto_zero`, `unitEntropicCost_bias_tendsto_zero`, `entropicCost_bias_tendsto_zero` |
| `CentralLimitTheorem.lean` | Remark 3.5, Eqs. (21)–(22), Theorem 3.6 (`L435–468`) | `compact_entropicCost_fast_bias_rate`, `variance_optimalPotential_eq`, `entropicCost_natural_clt`, `entropicCost_meanCentered_clt` |
| `PotentialRegularity.lean` | Eq. (25), Lemma 4.1, Remark 4.2, Lemma 4.3, Lemma 4.4, Eq. (27) (`L490–594`) | `holderSmoothNorm`, `IsZeroMeanOptimalPotentialPair`, `compact_potential_regularity`, `empirical_compact_potential_regularity`, `gibbsMonomial_smoothNormOn_le`, `gibbsMonomial_smoothNormOn_le_of_le`, `zeroMean_potential_sup_le`, `zeroMean_sum_sup_le` |
| `DualNormBounds.lean` | Eqs. (30), (37), Lemma 4.6, Lemma 4.7, Eq. (33) (`L610–670`, `L752–763`, `L878`) | `holderDualNorm`, `integral_holderDualNorm_empirical_convex_sq_le`, `potential_dual_quadratic_upper`, `potential_dual_diff_lipschitz`, `gibbs_L2_ge_marginal_L2_sum` |
| `TechnicalLemmas.lean` | Lemma 4.8 (`L674–746`) | `potential_partialDeriv_diff_sq_le`, `potential_partialDeriv_diff_sq_le_diam_ge_one` |
| `PotentialStability.lean` | Lemma 4.9, Eqs. (36), (38) (`L767–962`) | `marginal_L2_sum_ge_sup_sq`, `marginal_L2_sum_ge_sup_sq_diam_ge_one`, `zeroMean_holderSmoothNorm_diff_le`, `zeroMean_holderSmoothNorm_diff_twoSample_le` |
| `PotentialRates.lean` | Theorem 4.5 (`L596–606`, `L822–962`) | `empirical_potential_smoothNorm_rate_of_lt`, `empirical_potential_smoothNorm_rate`, `empirical_potential_smoothNorm_rate_diam_ge_one` |
| `SinkhornDivergence.lean` | Theorem 5.1, Section 5 empirical decomposition (`L964–1087`) | `sinkhornDiv`, `unitSinkhornDiv`, `sinkhornDiv_nonneg_of_compact`, `sinkhornDiv_eq_zero_iff_of_compact`, `tendsto_sinkhornDiv_iff_tendsto_of_compact`, `empirical_sinkhornDiv_rate`, `empirical_sinkhornDiv_rate_diam_ge_one` |
| `StatisticalInference.lean` | Eqs. (23)–(24), Section 6 two-sample CLT & variance, $CI^{n,m}_\alpha$ (`L469–486`, `L1088–1107`) | `empiricalVarianceOneSample`, `empiricalVarianceTwoSample`, `tendsto_empiricalVarianceOneSample`, `tendsto_empiricalVarianceTwoSample`, `studentized_clt_oneSample`, `studentized_population_clt_twoSample`, `studentized_clt_twoSample`, `confidenceIntervalOneSample`, `confidenceIntervalTwoSample`, `asymptotic_coverage_confidenceIntervalOneSample`, `asymptotic_coverage_confidenceIntervalTwoSample` |
| `GaussianCost.lean` | Section 6 Gaussian benchmark (`L1108–1112`) | `isotropicHalfGaussian`, `entropicCost_isotropicHalfGaussian` |
| `Counterexamples.lean` | Discrepancy counterexamples (see `## Formalization Notes`) | `not_uniform_small_sigma_bound1_bound2`, `donsker_covering_bound_counterexamples`, `not_beta_uniform_gibbsMonomial_smoothNorm`, `not_pure_diam_power_technical1`, `not_pure_diam_power_uniform_poten`, `not_pure_diam_power_potential_rate`, `not_pure_diam_power_sinkhornDiv_rate`, `gaussian_closed_form_cost_discrepancy` |
