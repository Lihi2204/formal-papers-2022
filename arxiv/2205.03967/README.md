# The Saturated Pairwise Interaction Gibbs Point Process as a Joint Species Distribution Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2205.03967v2**:

- **Authors**: Ian Flint, Nick Golding, Peter Vesk, Yan Wang, and Aihua Xia
- **Title**: *The saturated pairwise interaction Gibbs point process as a joint species distribution model*
- **Source version**: `arXiv:2205.03967v2` (published in *Journal of the Royal Statistical Society Series C: Applied Statistics*, 71(5), 2022, pp. 1721–1752, DOI: `10.1111/rssc.12596`)
- **Axiom foundation**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms or imported megatheorems.

## Overview and Scope

This directory formalizes the mathematical definitions, potential families, Gibbs point process densities, Papangelou conditional intensities, concatenated exponential-family logistic regression representations, stochastic conditional Poisson and conditional two-species independence propositions on `PointConfig (Plane × ℝ)`, planar kissing-number and $5N$ local-stability bounds (with the explicit $5N$-point rational five-cluster unit-circle sharpness construction), Coupling From The Past (CFTP) decompositions and monotonicity/sandwich bounds, and average inhomogeneous cross $L$-function identities from both the main manuscript (`main.tex`) and the supplementary material (`supplementary_material.tex`) of `arXiv:2205.03967v2`.

All mathematical results from `main.tex` §2–§4, §6.3 (`eq:AverageLFunction`), and `supplementary_material.tex` §1–§4 are formalized in Lean 4 under standard Lean axioms, together with explicit non-degenerate joint non-vacuity witnesses (`exists_prop_conditionalIntensity_witness` and `exists_prop_conditionalIntensityTwoSpecies_witness`, with non-zero finite measures `0 < Λ i Set.univ`, non-constant covariates, and non-zero regression slopes). Empirical numerical simulation studies and ecological case studies in `main.tex` §5, §6.1–§6.3 (excluding `eq:AverageLFunction`: Saxonia Norway spruces, South Carolina Savannah River site, and Barro Colorado Island), and `supplementary_material.tex` §5–§6 (seven-species simulation study and R package notes) contain no mathematical theorems.

Four sign, boundary, and notation discrepancies in `main.tex` §2.4 (pulling `max_η` outside `exp` under negative interaction weights), `main.tex` §4.1 (`prop:LocallyStable` almost-everywhere bound on $W$), and `supplementary_material.tex` §3 (`piIncreasing`/`piDecreasing` monotonicity under finite saturation and swapped `cftpAlphaMin`/`cftpAlphaMax` rate labels) are documented with compiling counterexamples and sharp amended theorems in [`ModelAndInference.lean`](Papers/arxiv_2205_03967/ModelAndInference.lean), [`Simulation.lean`](Papers/arxiv_2205_03967/Simulation.lean), [`CFTP.lean`](Papers/arxiv_2205_03967/CFTP.lean), and `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / item | Lean 4 module | Main declarations |
|:--- |:--- |:--- |
| `main.tex` §2.1 (State space $W \subset \mathbb{R}^2$, marked individuals $\mathbb{S}$, sub-configurations) | [`Potentials.lean`](Papers/arxiv_2205_03967/Potentials.lean) | `Plane`, `Individual`, `indLoc`, `indSpecies`, `indMark`, `IsAdmissibleConfig`, `speciesSubconfig`, `otherSpeciesSubconfig`, `exceptTwoSpeciesSubconfig`, `sum_speciesSubconfig` |
| `main.tex` §2.2 & Table 1 (`tab:potentials`, short- and medium-range potentials) | [`Potentials.lean`](Papers/arxiv_2205_03967/Potentials.lean) | `IsShortRangePotential`, `IsMediumRangePotential`, `expPotential`, `squareBumpPotential`, `stepPotential`, `normalPotential`, `geyerPotential`, `isShortRangePotential_*`, `isMediumRangePotential_*` |
| `main.tex` §2.3, eqs. (`eq:unMarkedU`–`eq:markedV`, saturated interaction sums $u, v$ on `N : ℕ∞`) | [`Potentials.lean`](Papers/arxiv_2205_03967/Potentials.lean) | `saturatedSubconfigs`, `saturatedSum`, `saturatedSum_boole_eq_min`, `unmarkedU`, `markedU`, `unmarkedV`, `markedV`, `unmarkedU_stepPotential_eq_min`, `unmarkedU_top_eq_sum`, `markedU_top_eq_sum` |
| `main.tex` §2.3–§2.5 (`eq:ModelJanossy`, `eq:PairwiseInteractionFunctions`, $\max_\eta/\min_\eta$ product expansion, Poisson & Geyer specializations) | [`ModelAndInference.lean`](Papers/arxiv_2205_03967/ModelAndInference.lean) | `IsSymmetricMatrix`, `HasBoundedCovariates`, `covariateLogIntensity`, `modelLogWeight`, `modelDensity`, `papangelouIntensity`, `distinctPairs`, `markedPairwiseInteractionFun`, `unmarkedPairwiseInteractionFun`, `modelDensity_product_eq`, `modelDensity_product_max_marked_eq_of_nonneg`, `modelDensity_product_min_marked_eq_of_nonpos`, `exists_counterexample_product_max_rewrite`, `modelDensity_marked_unsaturated_eq_pairwise`, `modelDensity_unmarked_unsaturated_eq_pairwise`, `modelDensity_of_zero_interactions`, `papangelouIntensity_of_zero_interactions`, `modelDensity_multivariateGeyer` |
| `main.tex` §3.1 (`subsec:logistic`, `eq:ExponentialFamilyJanossy`, `eq:ExponentialFamilyPapangelou`, logistic link) | [`ModelAndInference.lean`](Papers/arxiv_2205_03967/ModelAndInference.lean) | `expFamilyDim`, `statT0`, `statS`, `statShort`, `statMed`, `expFamilyTheta`, `expFamilyStat`, `expFamilyDeltaStat`, `modelDensity_eq_exponentialFamily`, `modelDensity_eq_expFamilyIntegrand`, `papangelouIntensity_eq_exponentialFamily`, `logisticLink_papangelouIntensity`, `log_odds_papangelouIntensity` |
| `supplementary_material.tex` §1 (`eq:ModelPapangelou`, explicit Papangelou conditional intensity) | [`ModelAndInference.lean`](Papers/arxiv_2205_03967/ModelAndInference.lean) | `modelLogWeight_insert_sub`, `papangelouIntensity_explicit` |
| `main.tex` §6.3 (`eq:AverageLFunction`, average cross inhomogeneous $L$-function) | [`ModelAndInference.lean`](Papers/arxiv_2205_03967/ModelAndInference.lean) | `averageLFunction`, `averageLFunction_eq`, `averageLFunction_id_eq_zero` |
| `supplementary_material.tex` §4 (`lem:AihuaLemma`, `eq:BoundToProve`, `fig:ConfigurationAttainingBound`) | [`LocalStability.lean`](Papers/arxiv_2205_03967/LocalStability.lean) | `not_exists_six_unit_circle_dot_lt_half`, `not_exists_six_plane_vectors_dist_gt`, `activeInsertionSet`, `aihua_local_stability_card_le`, `aihua_local_stability_bounds`, `pentagonClusterConfig`, `card_pentagonClusterConfig`, `aihua_local_stability_bound_attained` |
| `main.tex` §4.1 (`prop:LocallyStable`, repaired local stability bounds & positive-measure a.e. counterexamples) | [`Simulation.lean`](Papers/arxiv_2205_03967/Simulation.lean) | `posPart`, `localStabilityBound`, `NonPositiveMediumInteractions`, `papangelouIntensity_le_generalMultiSpeciesBound`, `papangelouIntensity_le_localStabilityBound`, `papangelouIntensity_le_localStabilityBound_singleSpecies`, `exists_counterexample_prop_locallyStable_multiSpecies`, `exists_arbitrarily_large_papangelouIntensity_multiSpecies`, `exists_counterexample_prop_locallyStable_marked` |
| `supplementary_material.tex` §3 (CFTP decomposition, $N = \infty$ monotonicity/sandwich, finite-$N$ & label-swap formalization notes) | [`CFTP.lean`](Papers/arxiv_2205_03967/CFTP.lean) | `cftpTermA`, `cftpTermG`, `piIncreasing`, `piDecreasing`, `cftpAlphaMin`, `cftpAlphaMax`, `cftpLowerRate`, `cftpUpperRate`, `papangelouIntensity_eq_piIncreasing_mul_piDecreasing`, `piDecreasing_le_one`, `piIncreasing_le_localStabilityBound`, `mono_piIncreasing_unsat_*`, `antitone_piDecreasing_unsat_*`, `cftp_sandwich_unsat_*`, `exists_not_mono_piIncreasing_saturated`, `exists_not_antitone_piDecreasing_saturated`, `exists_cftpAlphaMax_lt_cftpAlphaMin` |
| `supplementary_material.tex` §2 (Gibbs measure on `PointConfig`, measurability, finite Poisson exponential tilting) | [`PointProcessMeasures.lean`](Papers/arxiv_2205_03967/PointProcessMeasures.lean) | `configFinset`, `jointFinset`, `refMeasure`, `gibbsDensity`, `gibbsMeasure`, `ae_finite_pts_poissonConfigMeasure`, `ae_finite_jointFinset_refMeasure`, `measurable_jointModelDensity_unmarked`, `measurable_jointModelDensity_marked`, `tiltedDensity`, `measurable_tiltedDensity`, `lintegral_exp_tilted_poissonConfigMeasure`, `lintegral_exp_lt_top_of_lintegral_tiltedDensity_lt_top`, `withDensity_tiltedDensity_poissonConfigMeasure` |
| `supplementary_material.tex` §2 (`prop:ConditionalIntensity` & `prop:ConditionalIntensityTwoSpecies` finite-configuration factorizations) | [`ConditionalFactorization.lean`](Papers/arxiv_2205_03967/ConditionalFactorization.lean) | `papangelouIntensity_eq_exp_otherSpecies_*`, `papangelouIntensity_union_sameSpecies_eq_*`, `modelDensity_conditional_singleSpecies_*`, `papangelouIntensity_indep_of_zero_interaction`, `condWeightRest`, `condWeightBranch`, `modelLogWeight_conditional_twoSpecies_add_eq`, `modelDensity_conditional_twoSpecies_factor` |
| `supplementary_material.tex` §2 (Measure-preserving coordinate splits $\xi_{-i_0}, \xi_{-\{i_0, i_1\}}$ and factor measurability) | [`SpeciesCoordinates.lean`](Papers/arxiv_2205_03967/SpeciesCoordinates.lean) | `otherConfigs`, `joinConfigs`, `splitSpeciesEquiv`, `refOtherMeasure`, `measurePreserving_splitSpeciesEquiv`, `restConfigs`, `joinTwoConfigs`, `splitTwoSpeciesEquiv`, `refRestMeasure`, `measurePreserving_splitTwoSpeciesEquiv`, `ae_posMark_otherFinset_refOtherMeasure`, `measurable_papangelou_otherFinset_*`, `measurable_condWeightRest_*`, `measurable_condWeightBranch_*` |
| `supplementary_material.tex` §2, Proposition 1 (`prop:ConditionalIntensity`: stochastic conditional Poisson law + witness) | [`ConditionalPoissonLaw.lean`](Papers/arxiv_2205_03967/ConditionalPoissonLaw.lean) | `gibbsPartitionZ_pos`, `gibbsPartitionZ_lt_top_of_nonpos`, `condDistrib_of_prod_withDensity`, `condDistrib_species_unmarked`, `isPoissonRandomMeasure_condDistrib_species_unmarked`, `condDistrib_species_marked`, `isPoissonRandomMeasure_condDistrib_species_marked`, `unitBoxMarkMeasure`, `unitBoxMarkMeasure_univ`, `exists_prop_conditionalIntensity_witness` |
| `supplementary_material.tex` §2, Proposition 2 (`prop:ConditionalIntensityTwoSpecies`: stochastic `CondIndepFun` + witness) | [`ConditionalIndependence.lean`](Papers/arxiv_2205_03967/ConditionalIndependence.lean) | `condIndepFun_twoSpecies_unmarked`, `condIndepFun_twoSpecies_marked`, `exists_prop_conditionalIntensityTwoSpecies_witness` |

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of **arXiv:2205.03967v2** (*"The saturated pairwise interaction Gibbs point process as a joint species distribution model"* by Ian Flint, Nick Golding, Peter Vesk, Yan Wang, and Aihua Xia), together with their compiling standard-Lean-axioms counterexamples and sharp amended statements in [`ModelAndInference.lean`](Papers/arxiv_2205_03967/ModelAndInference.lean), [`Simulation.lean`](Papers/arxiv_2205_03967/Simulation.lean), and [`CFTP.lean`](Papers/arxiv_2205_03967/CFTP.lean).

---

### 1. Proposition 1 (`prop:LocallyStable`, `main.tex` §4.1, lines 569–584): Inter-Species and Marked Short-Range Terms in the Local Stability Bound

#### Source statement (`arXiv:2205.03967v2`, `main.tex` lines 569–584)

Under the assumption that the covariates $X_k$ are bounded on $W$ and none of the medium-range interactions are attractive ($\gamma_{i_1, i_2} \le 0$ for all $1 \le i_1, i_2 \le p$, Hypothesis **(H)** on `main.tex` line 588), Proposition 1 states that the Papangelou conditional intensity satisfies
$$\pi((x, i, m), \omega) \le h_1(x, i) := \exp\Biggl[\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x)
  + 6N \sum_{j=1}^p \alpha_{i, j}^+\Biggr]$$
for all $(x, i, m) \notin \omega$, where $x^+ := \max(x, 0)$. The proof in `main.tex` (lines 582–584) obtains the factor $6N \sum_{j=1}^p \alpha_{i, j}^+$ by bounding $u((x, i, m), \omega_{i_2}) \le N$ and applying Lemma 1 of `supplementary_material.tex` (`lem:AihuaLemma`) to bound
$$\sum_{z \in \omega_{i_2}} \bigl[u(z, ((\omega \setminus \{z\}) \cup \{(x, i, m)\})_i)
  - u(z, (\omega \setminus \{z\})_i)\bigr] \le 5N$$
for each species index $1 \le i_2 \le p$.

#### Mathematical analysis

1. **Inter-species short-range terms ($\alpha_{i, i_2} > 0, i_2 \ne i$)**: In the explicit Papangelou conditional intensity (`eq:ModelPapangelou`, `supplementary_material.tex` §1, lines 80–90), the second short-range sum is
   $$\sum_{i_2=1}^p \alpha_{i, i_2} \sum_{z \in \omega_{i_2}}
     \bigl[u(z, ((\omega \setminus \{z\}) \cup \{(x, i, m)\})_i)
     - u(z, (\omega \setminus \{z\})_i)\bigr].$$
   - When $i_2 = i$, both $z \in \omega_i$ and $(\omega \setminus \{z\})_i = \omega_i \setminus \{z\}$ lie in the same single-species configuration, so Lemma 1 (`lem:AihuaLemma`) applies and gives the upper bound $5N$.
   - When $i_2 \ne i$, the outer sum ranges over $z \in \omega_{i_2}$ while $u(z, \cdot)$ evaluates on $\omega_i$. Points $z \in \omega_{i_2}$ do not compete with each other for the $N$ nearest species-$i$ neighbours of $z$. If $\omega_i = \emptyset$, then every $z \in \omega_{i_2}$ satisfies $u(z, \omega_i) = 0$ and $u(z, \omega_i \cup \{(x, i, m)\}) = \varphi_{R^{\mathrm{S}}_{i_2, i}}(\|x_z - x\|)$, so the sum grows linearly with $|\omega_{i_2}|$ and makes $\pi((x, i, m), \omega)$ unbounded above whenever $\alpha_{i, i_2} > 0$.
2. **Marked short-range interactions (`eq:markedU`, `main.tex` §2.3, lines 380–384)**: Even when $p = 1$, $\gamma = 0$, and $N = 1$, mark-rescaled distance $2\|x_1 - x_2\| / (m_1 + m_2)$ breaks the planar $60^\circ$ kissing-number lemma: individuals with small positive marks $m \ll m_0$ clustered near $z_0 = (x_0, 0, m_0)$ all interact with $z_0$ without interacting with each other.

#### Lean 4 counterexamples and amended theorems (`Papers/arxiv-2205.03967/Simulation.lean`)

- **Two-species §5.1 counterexamples (`exists_counterexample_prop_locallyStable_multiSpecies`, `exists_arbitrarily_large_papangelouIntensity_multiSpecies`)**: Instantiates the exact two-species simulation parameters of `main.tex` §5.1 (`subsec:FirstSimulation`, lines 616–629: $p = 2, K = 2, N = 2, R^{\mathrm{S}} = 0.05, R^{\mathrm{M}} = 0.07, R^{\mathrm{L}} = 0.12, \beta_0 = (2.5, 2), \beta_1 = (2, 2.5), \beta_2 = (1, 1.5), \alpha_{1, 1} = -0.2, \alpha_{1, 2} = \alpha_{2, 1} = 0.1 > 0, \alpha_{2, 2} = -0.6, \gamma_{1, 1} = -0.6, \gamma_{1, 2} = \gamma_{2, 1} = -0.3, \gamma_{2, 2} = 0$, square-bump short-range potential, normal medium-range potential on $W = [-1, 1]^2$), proves all standing hypotheses, constructs for every $x$ in the positive-measure disk $B(0, 1/2) \subseteq W$ (`0 < volume (Metric.ball 0 (1 / 2))`) and every $m \in \mathbb{R}$ a translated $20$-point admissible configuration satisfying $h_1(x, 0) < \pi((x, 0, m), \omega)$ and configurations with $e^B < \pi((x, 0, m), \omega)$ for every $B \in \mathbb{R}$, and explicitly proves both `¬ (∀ᵐ x ∂(volume.restrict W), ... ≤ localStabilityBound ...)` and `¬ (∃ h : Plane → ℝ, ∀ᵐ x ∂(volume.restrict W), ... ≤ h x)`.
- **Marked single-species counterexample (`exists_counterexample_prop_locallyStable_marked`)**: With $p = 1$, $N = 1$, $\alpha = 1$, $\gamma = 0$, step potential $\mathbf{1}_{[0, 1]}$, marks $0 < m \le 1$, and $W = [-1, 1]^2$, proves for every $x \in B(0, 1/2) \subseteq W$ and $m \in [1/2, 1]$ an admissible $7$-point configuration of mark $1/40$ attaining $h_1(x, 0) = e^6 < e^7 \le \pi((x, 0, m), \omega)$, plus `¬ (∀ᵐ x ∂(volume.restrict W), ... ≤ localStabilityBound ...)` and `¬ (∃ h : Plane → ℝ, ∀ᵐ x ∂(volume.restrict W), ... ≤ h x)`.
- **Amended theorems (`papangelouIntensity_le_generalMultiSpeciesBound`, `papangelouIntensity_le_localStabilityBound`, `papangelouIntensity_le_localStabilityBound_singleSpecies`)**:
  - `papangelouIntensity_le_generalMultiSpeciesBound` proves the unconditional multi-species bound
    $$\pi((x, i, m), \omega) \le \exp\Biggl[\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x)
      + 6N \alpha_{i, i}^+ + \sum_{j \ne i} \alpha_{i, j}^+ (N + |\omega_j|)\Biggr]$$
    for unmarked potentials under Hypothesis **(H)**.
  - `papangelouIntensity_le_localStabilityBound` proves $\pi((x, i, m), \omega) \le h_1(x, i)$ whenever every $j \ne i$ satisfies $\alpha_{i, j} \le 0$ or $|\omega_j| \le 5N$ (which holds unconditionally for all single-species unmarked models $p = 1$, formalized in `papangelouIntensity_le_localStabilityBound_singleSpecies`).

---

### 2. Supplementary §3 (`supplementary_material.tex`, line 219): Monotonicity of $\pi_{\mathrm{increasing}}$ and Antitonicity of $\pi_{\mathrm{decreasing}}$ under Finite Saturation $N < \infty$

#### Source statement (`arXiv:2205.03967v2`, `supplementary_material.tex` lines 203–220)

In §3 of `supplementary_material.tex`, the Papangelou conditional intensity is factored as $\pi(z_0, \omega) = \pi_{\mathrm{increasing}}(z_0, \omega) \cdot \pi_{\mathrm{decreasing}}(z_0, \omega)$. Line 219 states unconditionally that $\pi_{\mathrm{increasing}}$ is increasing in $\omega$ and $\pi_{\mathrm{decreasing}}$ is decreasing in $\omega$ whenever $u, v$ are increasing.

#### Mathematical analysis

While $u(z_0, \omega_{i_2})$ is increasing in $\omega$, the exponents of both $\pi_{\mathrm{increasing}}$ and $\pi_{\mathrm{decreasing}}$ include marginal gains
$$\Delta_{z_0} u(z, \omega) := u(z, ((\omega \setminus \{z\}) \cup \{z_0\})_i) - u(z, (\omega \setminus \{z\})_i).$$
In the unsaturated pairwise limit $N = \infty$, $\Delta_{z_0} u(z, \omega) = \varphi(\|x_z - x_0\|)$ is independent of $\omega$, so $\pi_{\mathrm{increasing}}$ is monotone increasing and $\pi_{\mathrm{decreasing}}$ is antitone. For finite saturation $N < \infty$, however, $u(z, \cdot)$ is submodular: adding a point $z_2$ closer to $z_1 \in \omega$ than $z_0$ (and outside interaction range of $z_0$) saturates $z_1$'s $N$-nearest-neighbour set and drops $\Delta_{z_0} u(z_1, \cdot)$ from $\varphi(\|x_{z_1} - x_0\|)$ to $0$, which strictly decreases $\pi_{\mathrm{increasing}}(z_0, \cdot)$ when $\alpha > 0$ and strictly increases $\pi_{\mathrm{decreasing}}(z_0, \cdot)$ when $\alpha < 0$.

#### Lean 4 counterexamples and amended theorems (`Papers/arxiv-2205.03967/CFTP.lean`)

- **Finite-$N$ counterexamples (`exists_not_mono_piIncreasing_saturated`, `exists_not_antitone_piDecreasing_saturated`)**: For $p = 1$, $N = 1$, $\gamma = 0$, $\varphi = \mathbf{1}_{[0, 1]}$ (`stepPotential 1`), $z_0 = (0, 0)$, $z_1 = (4/5, 0)$, and $z_2 = (7/5, 0)$ in $W = [-2, 2]^2$, passing from $\omega = \{z_1\}$ to $\eta = \{z_1, z_2\} \supseteq \omega$ yields $\pi_{\mathrm{increasing}}(z_0, \eta) = e^1 < e^2 = \pi_{\mathrm{increasing}}(z_0, \omega)$ for $\alpha = 1$, and $\pi_{\mathrm{decreasing}}(z_0, \omega) = e^{-2} < e^{-1} = \pi_{\mathrm{decreasing}}(z_0, \eta)$ for $\alpha = -1$.
- **Verified $N = \infty$ monotonicity (`mono_piIncreasing_unsat_unmarked`, `antitone_piDecreasing_unsat_unmarked`, `mono_piIncreasing_unsat_marked`, `antitone_piDecreasing_unsat_marked`)**: Full monotonicity of $\pi_{\mathrm{increasing}}$ and antitonicity of $\pi_{\mathrm{decreasing}}$ in the unsaturated pairwise limit $N = \infty$ (`⊤ : ℕ∞`) for both unmarked and marked non-negative potentials, alongside the global factorization and upper bounds `papangelouIntensity_eq_piIncreasing_mul_piDecreasing`, `piDecreasing_le_one`, and `piIncreasing_le_localStabilityBound`.

---

### 3. Supplementary §3 (`supplementary_material.tex`, line 222): Swapped CFTP Bounding Rate Labels $\alpha_{\min}$ and $\alpha_{\max}$

#### Source statement (`arXiv:2205.03967v2`, `supplementary_material.tex` line 222)

Line 222 of `supplementary_material.tex` defines the lower and upper CFTP bounding acceptance rates as
$$\alpha_{\min}(z, l, u) = \pi_{\mathrm{increasing}}(z, u) \cdot \pi_{\mathrm{decreasing}}(z, l), \qquad
  \alpha_{\max}(z, l, u) = \pi_{\mathrm{increasing}}(z, l) \cdot \pi_{\mathrm{decreasing}}(z, u)$$
for ordered configurations $l \subseteq u$.

#### Mathematical analysis

Because $\pi_{\mathrm{increasing}}$ is non-decreasing and $\pi_{\mathrm{decreasing}}$ is non-increasing in the $N = \infty$ regime, for $l \subseteq \omega \subseteq u$ the lower bound is $\pi_{\mathrm{increasing}}(z, l) \pi_{\mathrm{decreasing}}(z, u)$ and the upper bound is $\pi_{\mathrm{increasing}}(z, u) \pi_{\mathrm{decreasing}}(z, l)$. Line 222 interchanges the $\alpha_{\min}$ and $\alpha_{\max}$ labels.

#### Lean 4 disproof and amended theorems (`Papers/arxiv-2205.03967/CFTP.lean`)

- **Disproof (`exists_cftpAlphaMax_lt_cftpAlphaMin`)**: For $p = 1$, $N = \infty$, $\alpha = 1$, $\gamma = 0$, $\varphi = \mathbf{1}_{[0, 1]}$, $l = \emptyset$, and $u = \{z_1\}$ in $W = [-1, 1]^2$, the literal line-222 formulas satisfy `cftpAlphaMax ... = 1 < Real.exp 2 = cftpAlphaMin ...`.
- **Amended sandwich bounds (`cftpLowerRate`, `cftpUpperRate`, `cftp_sandwich_unsat_unmarked`, `cftp_sandwich_unsat_marked`)**: Proves `cftpLowerRate ... ≤ π(z₀, ω) ≤ cftpUpperRate ...` for all $l \subseteq \omega \subseteq u$ in the unsaturated $N = \infty$ regime under Hypothesis **(H)** for both unmarked and marked non-negative potentials.

---

### 4. Main Text §2.4 (`main.tex`, lines 414–421): Sign Requirement when Pulling $\max_\eta$ Outside $\exp$

#### Source statement (`arXiv:2205.03967v2`, `main.tex` lines 414–421)

When rewriting `eq:ModelJanossy` in product form (exemplified in the marked case), `main.tex` lines 419–420 write factors of the form
$$\max_{\eta \in S((\omega \setminus \{z\})_{i_2}, N)} \prod_{(x_2, i_2, m_2) \in \eta}
  \exp\Biggl[\alpha_{i_1, i_2} \varphi_{R^{\mathrm{S}}_{i_1, i_2}}\biggl(\frac{2\|x_1 - x_2\|}{m_1 + m_2}\biggr)\Biggr]$$
(and analogously with $\gamma_{i_1, i_2}$ and $\psi$) without sign hypotheses on $\alpha_{i_1, i_2}$ or $\gamma_{i_1, i_2}$.

#### Mathematical analysis

Because $t \mapsto \exp(\alpha t)$ is strictly increasing when $\alpha > 0$ and strictly decreasing when $\alpha < 0$,
$$\exp\bigl(\alpha \max_{\eta \in S} \Sigma(\eta)\bigr) = \max_{\eta \in S} \prod_{w \in \eta} \exp(\alpha \varphi_w) \quad (\alpha \ge 0), \qquad
  \exp\bigl(\alpha \max_{\eta \in S} \Sigma(\eta)\bigr) = \min_{\eta \in S} \prod_{w \in \eta} \exp(\alpha \varphi_w) \quad (\alpha \le 0).$$
Whenever any interaction weight $\alpha_{i_1, i_2}$ or $\gamma_{i_1, i_2}$ is negative (repulsive interactions), pulling $\max_\eta$ outside $\exp$ produces a strictly larger quantity (typically $\ge 1$, attained at $\eta = \emptyset$) than $\exp(\alpha_{i_1, i_2} u_{i_2}) \le 1$.

#### Lean 4 disproof and amended identities (`Papers/arxiv-2205.03967/ModelAndInference.lean`)

- **Disproof (`exists_counterexample_product_max_rewrite`)**: With $p = 1$, $N = 1$, $\beta_0 = 0$, $\alpha = -1$, $\gamma = 0$, $\varphi = \mathbf{1}_{[0, 1]}$, $C = 1$, and two unit-mark individuals at $(0, 0)$ and $(1/2, 0)$ in $W = [-1, 1]^2$, proves `modelDensity ... ω = Real.exp (-2) < 1`, strictly smaller than the literal $\max_\eta \prod \exp$ product expression (`main.tex` lines 417–420).
- **Verified identities (`modelDensity_product_eq`, `modelDensity_product_max_marked_eq_of_nonneg`, `modelDensity_product_min_marked_eq_of_nonpos`)**: Proves the unconditional product expansion `modelDensity_product_eq` (with $\max_\eta$ kept inside $\exp$), the $\max_\eta \prod \exp$ rewrite under $\alpha_{i_1, i_2} \ge 0, \gamma_{i_1, i_2} \ge 0$, and the $\min_\eta \prod \exp$ rewrite under $\alpha_{i_1, i_2} \le 0, \gamma_{i_1, i_2} \le 0$.

## Source & Attribution

- **Title**: *The saturated pairwise interaction Gibbs point process as a joint species distribution model*
- **Authors**: Ian Flint, Nick Golding, Peter Vesk, Yan Wang, and Aihua Xia
- **Source**: [https://arxiv.org/abs/2205.03967](https://arxiv.org/abs/2205.03967) (`arXiv:2205.03967v2`, submitted 8 May 2022), DOI: [https://doi.org/10.1111/rssc.12596](https://doi.org/10.1111/rssc.12596), *Journal of the Royal Statistical Society Series C: Applied Statistics*, 71(5), 2022, 1721–1752.
- **Copyright**: Copyright © 2022 Ian Flint, Nick Golding, Peter Vesk, Yan Wang, and Aihua Xia, retained under the license below.
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work and this adapted work are provided "as-is" and "as-available", without representations or warranties of any kind (express, implied, statutory, or otherwise).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2205.03967/`, `Papers/arxiv-2205.03967.lean`, and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint `arXiv:2205.03967v2`, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies any endorsement, sponsorship, or approval by the original authors or copyright holders.
