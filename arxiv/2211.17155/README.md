# Exponential Concentration for Geometric-Median-of-Means in Non-Positive Curvature Spaces (`arXiv:2211.17155`)

Lean 4 formalization of Ho Yun and Byeong U. Park, *Exponential concentration for geometric-median-of-means in non-positive curvature spaces* (`arXiv:2211.17155`, DOI `https://doi.org/10.3150/22-bej1569`, *Bernoulli* 2023), verified against `Med-Mean-arXiv.tex` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exponential concentration for geometric-median-of-means in non-positive curvature spaces*
- **Author(s)**: Ho Yun, Byeong U. Park
- **Copyright**: Copyright © 2023 Ho Yun, Byeong U. Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17155 (`arXiv:2211.17155`); DOI: https://doi.org/10.3150/22-bej1569; Bernoulli
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all standing definitions and assumptions (Sections 1–2), empirical Fréchet mean polynomial concentration (Section 3, Theorems 1–2 and $\beta \in (0, 2)$ generalizations), NPC / power-metric / Wasserstein / metric-entropy considerations (Section 4, Examples 1–3, Propositions 1–4, Remark 2 (`eta-choice`), $\mathcal{P}_2(\mathbb{R})$ compactness), geometric-median-of-means concentration and breakdown point (Section 5.1, Theorems 3–5, Corollaries 1–2), power-transform $\rho$-geometric-median-of-means theorems (Section 5.2, Theorems 6–7 across all $\zeta > 0$, Figure 1 and Figure 3 qualitative monotonicity), and Supplementary Material (Proposition S.1, Lemmas S.1–S.3) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 (`Concluding remarks`) contains only qualitative discussion.

**Refutations and repairs**: Corollaries 3 and 4 (`cor_fin_power_mom`, `cor_inf_power_mom`) for $\alpha \in (1, 2)$ and $\rho \in (0, 1)$ do not hold in general and are formally disproved and omitted for $\alpha \in (1, 2), \rho \in (0, 1)$ (while their $\alpha = 2, \rho = 1$ specialization reduces to Corollaries 1–2). Several additional statement discrepancies (`prop_hilb_cover`, `mom_breakdown`, `prop_power_mean_polygon`, Koltchinskii peeling, unclipped $\log n$ at $n = 1$, ceiling/$\Delta$ constants, uncentered Lemma S.3, and $1 \le p < 2$ Lemma S.1) are formally refuted and given sharp repairs under `## Formalization Notes` below.

## Refuted Key Results

- **Corollary 3 (`cor_fin_power_mom`, `Med-Mean-arXiv.tex:1124-1129`, `arXiv:2211.17155`)** for $\alpha \in (1, 2)$ and $\rho \in (0, 1)$: formally disproved under standard Lean axioms by `Papers.arxiv_2211_17155.not_cor_fin_power_mom` and `Papers.arxiv_2211_17155.cor_fin_power_mom_counterexample` (joint standing-hypothesis witness `Papers.arxiv_2211_17155.powerCounterexample_standing_witness`); see `## Formalization Notes` below. (The $\alpha = 2, \rho = 1$ case reduces to `Papers.arxiv_2211_17155.cor_fin_mom`.)
- **Corollary 4 (`cor_inf_power_mom`, `Med-Mean-arXiv.tex:1166-1171`, `arXiv:2211.17155`)** for $\alpha \in (1, 2)$ and $\rho \in (0, 1)$: formally disproved under standard Lean axioms by `Papers.arxiv_2211_17155.not_cor_inf_power_mom` and `Papers.arxiv_2211_17155.cor_inf_power_mom_counterexample`; see `## Formalization Notes` below. (The $\alpha = 2, \rho = 1$ case reduces to `Papers.arxiv_2211_17155.cor_inf_mom`.)
Downstream results not formalized (depend on refuted `cor_fin_power_mom` and `cor_inf_power_mom`): Corollaries 3 and 4 themselves for $\alpha \in (1, 2), \rho \in (0, 1)$ are omitted (no further numbered results in the paper depend on them).

## Formalization Notes

Every counterexample and refutation below is verified in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Irreparable Corollaries (Disproved and Omitted)

#### 1.1 Corollaries 3 and 4 (`cor_fin_power_mom`, `cor_inf_power_mom`, `Med-Mean-arXiv.tex:1124-1129, 1166-1171`)

- **Statement in source**: For $\alpha \in (1, 2)$ and $\rho \in (0, 1)$, Corollaries 3 (`cor_fin_power_mom`) and 4 (`cor_inf_power_mom`) assert that every $\rho$-geometric-median-of-means estimator $x_{\rho,MM} \in \arg\min_{x \in \mathcal{M}} r_{\rho,x}$ satisfies $d(x_{\rho,MM}, x^*) \le R_{q,\alpha,\rho}$ (respectively $R_{q,\alpha,\rho,\zeta}$) with probability at least $1 - \Delta$ whenever $k = \lceil \log(1/\Delta) / (2q^2) \rceil$, deriving this from Theorems 6 and 7 (`thm_fin_power_mom`, `thm_inf_power_mom`) by analogy with the quadratic ($\alpha = 2, \rho = 1$) argument (`Med-Mean-arXiv.tex:1121, 1138-1140`).
- **Source discrepancy**: Unlike the $\rho = 1$ tournament (`dist_le_of_defeats_and_not_defeats`), Theorems 6 and 7 only show that for $d(x, x^*) > R$, $x^*$ defeats $x$ by fraction $1/\rho > 1$ (giving $x^* \in S_{1/\rho, x_{\rho,MM}}$) and $x$ does not defeat $x^*$ by fraction $\rho$ (giving $S_{\rho, x^*} \subseteq \bar{B}(x^*, R)$). However, $x_{\rho,MM}$ minimizes the $\rho$-defeating radius $r_{\rho, x} = \mathrm{circumradius}(S_{\rho, x}, x)$, not $r_{1/\rho, x}$, so $x^* \in S_{1/\rho, x_{\rho,MM}}$ does not place $x^*$ inside $S_{\rho, x_{\rho,MM}}$. When $k = 1$ (satisfied at $\Delta = e^{-2q^2}$), a block objective $a \mapsto F_{n,0}(a)$ bounded away from zero has $S_{\rho, x} = \emptyset$ and hence $r_{\rho, x} = 0$ on a whole neighborhood of points at positive distance from $x^*$.
- **Lean refutation (`Papers/arxiv_2211_17155/Counterexamples.lean`)**:
  - Joint standing-hypothesis witness `Papers.arxiv_2211_17155.powerCounterexample_standing_witness` on $M = \mathbb{R}$ with $P = \frac{1}{2}\delta_0 + \frac{1}{4}\delta_{-1} + \frac{1}{4}\delta_1$, $\alpha = 3/2$, $\rho = 1/64$, $B_\alpha = 1/2$, $q = 1/4$, $\Delta = e^{-1/8}$, $k = 1 = \lceil 1/(2q^2)\log(1/\Delta) \rceil = 1/(2q^2)\log(1/\Delta)$, $n = 2^{60}$, $x^* = 0$, verifying all standing hypotheses of Theorems 6–7 jointly.
  - Valid estimator `Papers.arxiv_2211_17155.powerCounterexampleMM` (`isRhoGeometricMoM_powerCounterexampleMM`), which equals $1/4$ whenever $r_{\rho, 1/4} = 0$ (an event of probability $\ge 99/100 > 1 - e^{-1/8}$), while both $R_{q,\alpha,\rho}$ and $R_{q,\alpha,\rho,1}$ (with either $\log n$ or $\max(1, \log n)$ and with or without $\sqrt{2}$) are strictly smaller than $1/4$.
  - Universal refutations: `Papers.arxiv_2211_17155.not_cor_fin_power_mom`, `Papers.arxiv_2211_17155.cor_fin_power_mom_counterexample`, `Papers.arxiv_2211_17155.not_cor_inf_power_mom`, and `Papers.arxiv_2211_17155.cor_inf_power_mom_counterexample`.
- **Disposition**: For $\alpha = 2, \rho = 1$, Corollaries 3 and 4 reduce to Corollaries 1 and 2 (`cor_fin_mom`, `cor_inf_mom`), which are proved in `GeometricMoM.lean` and `GeometricMoMInf.lean`. For $\alpha \in (1, 2)$ and $\rho \in (0, 1)$, Corollaries 3 and 4 are omitted (no downstream results depend on them).

### 2. Repairable Statement Discrepancies

#### 2.1 Sudakov constant in Hilbert metric entropy (`prop_hilb_cover`, `Med-Mean-arXiv.tex:753-762, 1863-1879`)

- **Statement in source**: Proposition 4 (`prop_hilb_cover`) states $\log N(\tau \|H_\delta\|_{2,P}, \mathcal{F}(\delta), \|\cdot\|_{2,P}) \le 1/(32 \tau^2)$ (and similarly for $P_n$).
- **Source discrepancy**: On $H = \mathbb{R}$ with Rademacher measure $P = \frac{1}{2}(\delta_{-1} + \delta_1)$, $\delta = 1$, and $\tau = 1/2$, the functions corresponding to $x = \pm 1$ lie at distance $4 > 2 \cdot (\frac{1}{2} \cdot 2) = 2$, forcing covering number at least $2$ and $\log N \ge \log 2 > 1/2 > 1/8 = 1/(32 (1/2)^2)$ in both the population class and empirical $P_1$ class (`Papers.arxiv_2211_17155.not_prop_hilb_cover_literal_const`).
- **Repair**: Constructive finite Sudakov minoration proves the valid bound $A / \tau^2$ with $A = \mathrm{sudakovConst}^{-2}$ (`Papers.arxiv_2211_17155.prop_hilb_cover_empirical` and `Papers.arxiv_2211_17155.prop_hilb_cover_population` in `MetricEntropy.lean`).

#### 2.2 Breakdown point for even block counts (`mom_breakdown`, `Med-Mean-arXiv.tex:1019-1024, 1422-1556`)

- **Statement in source**: Theorem 5 (`mom_breakdown`) states $\varepsilon_n^* = n^{-1} \lceil (k + 1) / 2 \rceil$.
- **Source discrepancy**: The literal formula strictly exceeds the true breakdown point $n^{-1} \lceil k / 2 \rceil$ whenever $k \ge 2$ is even; e.g. for $M = \mathbb{R}$, $k = n = 2$, corrupting $1 = \lceil 2/2 \rceil$ block breaks the estimator, giving $\varepsilon_2^* = 1/2 \ne \lceil 3/2 \rceil / 2 = 1$ (`Papers.arxiv_2211_17155.not_mom_breakdown_literal_even`). In addition, `Med-Mean-arXiv.tex:1488-1489` writes an asymptotic block-distance coefficient $\sqrt{2}/m$ in the uniform-block calculation.
- **Repair**: `Papers.arxiv_2211_17155.mom_breakdown` and `Papers.arxiv_2211_17155.mom_breakdown_eq_ceil_half` (`Breakdown.lean`) prove $\varepsilon_n^* = n^{-1} \lceil k / 2 \rceil = (((k + 1) / 2 : \mathbb{N}) : \mathbb{R}) / n$ for every $k \ge 1$ and every `BlockPartition n k` via a direct CN-inequality construction.

#### 2.3 Uniqueness hypothesis in symmetric-polygon Fréchet means (`prop_power_mean_polygon`, `Med-Mean-arXiv.tex:1665-1705`)

- **Statement in source**: Supplementary Proposition S.1 asserts that $z$ is the *unique* Fréchet mean for $\eta(x, y) = \psi(|x - y|)$ assuming only that $\psi : [0, \infty) \to \mathbb{R}$ is strictly increasing and convex and $P$ is invariant under an orthogonal matrix $Q$ satisfying $I + Q + \dots + Q^{m-1} = 0$ ($m \ge 2$).
- **Source discrepancy**: When $m$ is even and $\psi$ is linear (not strictly convex), uniqueness fails: at $D = 1$, $m = 2$, $Q = -1$, $\psi = \mathrm{id}$, $P = \frac{1}{2}(\delta_{-1} + \delta_1)$, every $x \in [-1, 1]$ is a Fréchet mean (`Papers.arxiv_2211_17155.not_prop_power_mean_polygon_unique`).
- **Repair**: `SymmetricPolygon.lean` proves existence in full generality (`isGeneralFrechetMean_of_rotationInvariant`) and sharp uniqueness under either strict convexity (`eq_of_isGeneralFrechetMean_of_rotationInvariant_strictConvex`, `m ≥ 1`) or odd order (`eq_of_isGeneralFrechetMean_of_rotationInvariant_odd`, `Odd m`).

#### 2.4 Koltchinskii dyadic peeling supremum and $\beta \in (0, 1]$ vs. $\beta \in (0, 2)$ (`Med-Mean-arXiv.tex:456-493, 1304-1317`)

- **Statement in source**: Theorems 1 and 2 (`thm_fin_conv`, `thm_inf_conv`) state $\beta$-independent leading constants over all $\beta \in (0, 2)$, and their proof (`Med-Mean-arXiv.tex:1308-1311`) writes $\sup_{\delta \ge \tau} \delta^{-1} b_n(\delta, \Delta^{\delta/\tau}) = \tau^{-1} b_n(\tau, \Delta)$ (ignoring $\beta \in (0, 1]$ vs. $\beta \in (1, 2)$ and inverting $\Delta^{\delta/\tau}$).
- **Source discrepancy**: First, the literal expression $\delta^{-1} b_n(\delta, \Delta^{\delta/\tau})$ grows exponentially in $\delta$ because $\Delta < 1$, so it is unbounded above on $[\tau, \infty)$ for all $n \ge 1, \beta \in (0, 2), \Delta \in (0, 1)$ (`Papers.arxiv_2211_17155.not_peeling_sup_eq_div`). Second, no $\beta$-independent constant holds uniformly over $\beta \in (0, 2)$ in either Theorem 1 or Theorem 2 as $\beta \uparrow 2$: the finite discrete Polish family `PeelingSpace N` (`BetaPeelingCounterexample.lean`) formally refutes both the literal constant of Theorem 1 (`Papers.arxiv_2211_17155.not_thm_fin_conv_literal`) and any $\beta$-independent constant in Theorems 1 and 2 (`Papers.arxiv_2211_17155.not_thm_fin_conv_beta_indep_const`, `Papers.arxiv_2211_17155.not_thm_inf_conv_beta_indep_const`).
- **Repair**: `EmpiricalMeans.lean` proves the geometric dyadic shell union bound, preserving the exact constant $C_\Delta$ of Theorem 1 for $\beta \in (0, 1]$ (`thm_fin_conv`, `thm_inf_conv`) and establishing general bounds with the sharp geometric factor $(1 - 2^{-(2-\beta)})^{-1/2}$ for all $\beta \in (0, 2)$ (`thm_fin_conv_general`, `thm_inf_conv_general`).

#### 2.5 Unclipped $\log n$ at $n = 1$ for $\zeta = 1$ (`thm_inf_conv`, `thm_inf_mom`, `thm_inf_power_mom`, `Med-Mean-arXiv.tex:487, 968, 1156`)

- **Statement in source**: At $\zeta = 1$, Theorems 2, 4, and 7 state the rate factor $\log n / \sqrt{n}$ (Theorem 2) and $\log n \cdot \sqrt{\log(1/\Delta) / n}$ (Theorems 4 and 7) without clipping at $1$ or requiring $n \ge 3$.
- **Source discrepancy**: Since $\log 1 = 0$, the literal radius vanishes at $n = 1$, falsifying concentration for any positive-variance distribution (`not_thm_inf_conv_unclipped_log_n_one`, `not_thm_inf_mom_unclipped_log_n_one`, `not_thm_inf_power_mom_unclipped_log_n_one`).
- **Repair**: All general theorems use $\max(1, \log n)$ (`curvatureRate 1 n`), with explicit `Real.log n` specializations (`thm_inf_conv_log`, `thm_inf_mom_log`, `cor_inf_mom_log`, `thm_inf_power_mom_log`) proved for $n \ge 3$.

#### 2.6 Block-count ceiling slack and threshold $\Delta \le e^{-2 q^2}$ (`Med-Mean-arXiv.tex:920-926, 959-975, 1107-1115, 1149-1164, 1372-1373, 1418`)

- **Statement in source**: Theorems 3, 4, 6, 7 and Corollaries 1, 2 assume $k = \lceil \frac{1}{2q^2} \log(1/\Delta) \rceil$ for all $\Delta \in (0, 1)$, and the proof (`Med-Mean-arXiv.tex:1372-1373, 1418`) asserts $2 \varepsilon_q \le R_q$ using $k \approx \frac{1}{2q^2} \log(1/\Delta)$.
- **Source discrepancy**: Whenever $\frac{1}{2q^2} \log(1/\Delta)$ is not an integer, $\lceil x \rceil > x$ strictly (e.g. at $q = 1/4, \Delta = e^{-3/16}$, $k = 2 > 3/2$ gives $R_q < 2 \varepsilon_q$, `not_two_eps_le_mom_radius_of_ceil`). Moreover, when $\Delta > e^{-2 q^2}$ (where $\lceil x \rceil = 1$ while $\frac{1}{2q^2}\log(1/\Delta)$ can be arbitrarily small), the radius $R_q$ fails at $n = k = 1, \Delta = e^{-10^{-10}}$ (`not_thm_fin_mom_without_delta_upper`).
- **Repair**: Each geometric-MoM theorem is proved in three sharp forms: general block-count (`_of_blockCount`), integer ceiling $k = \lceil \frac{1}{2q^2}\log(1/\Delta) \rceil$ under $\Delta \le e^{-2q^2}$ (`thm_fin_mom`, `cor_fin_mom`, `thm_inf_mom`, `cor_inf_mom`, `thm_fin_power_mom`, `thm_inf_power_mom`) — which already recover the exact un-inflated constants `momFinConst` ($C_q$), `momInfConst` ($c_{q,\zeta}$), `powerMomFinConst` ($C_{q,\alpha,\rho}$), and `powerMomInfConst` ($c_{q,\alpha,\rho,\zeta}$) via the sharper single-block empirical-mean bounds (`thm_fin_conv_event_half`, `thm_inf_conv_event_div_sqrt_two`) — and exact divisibility `(k : ℝ) = (1/(2q^2)) log(1/Δ)` (`_of_eq`) recovering the same exact constants without $\Delta \le e^{-2q^2}$.

#### 2.7 Missing centering assumption in truncated sub-Gaussian chaining (`Lemma3`, `Med-Mean-arXiv.tex:1768-1783`)

- **Statement in source**: Supplementary Lemma S.3 (`Lemma3`) bounds $\mathbb{E}[\sup_{t \in S} X_t] \le 2\varepsilon \mathbb{E}[L] + 12 \int_\varepsilon^\infty \sqrt{\log N(u, \mathcal{F}, d)}\,\mathrm{d}u$ assuming only separability, sub-Gaussian increments, and $L$-Lipschitzness, without centering the process.
- **Source discrepancy**: Without a zero-mean anchor (or subtracting $X_{t_0}$), the non-trivial process $X_t(\omega) = 5 + t\omega$ on $\mathcal{F} = S = [0, 1] \subseteq \mathbb{R}$ under the symmetric Rademacher law satisfies $1$-sub-Gaussian increments, separability, total boundedness, and $1$-Lipschitzness at $\varepsilon = 1$ (with vanishing entropy integral on $(1, \infty)$), yet $\mathbb{E}[\sup_{t \in S} X_t] = 11/2 > 2 = 2\varepsilon \mathbb{E}[L]$ (`Papers.arxiv_2211_17155.not_lemma3_without_centering`).
- **Repair**: `SubgaussianChaining.lean` proves both the anchor-difference bound (`lemma3_subgaussian_chaining_sub`) and the centered supremum bound (`lemma3_subgaussian_chaining`, `lemma3_subgaussian_chaining_of_mgf`, and the empirical Rademacher specialization `lemma3_rademacher_empirical_bound`).

#### 2.8 Population-$L^p$ vs. empirical-$L^2$ envelope moment condition in Lemma S.1 (`Lemma1`, `Med-Mean-arXiv.tex:1714-1727`)

- **Statement in source**: Supplementary Lemma S.1 (`Lemma1`) states the Lederer--van de Geer polynomial tail bound for all $p \ge 1$ and $1 \le l \le p$ assuming the population moment condition $\mathbb{E}[H^p] \le M^p$ rather than the empirical-$L^2$ moment condition $\mathbb{E}[\|H\|_{2,P_n}^p] \le M^p$.
- **Source discrepancy**: While $\mathbb{E}[\|H\|_{2,P_n}^p] \le \mathbb{E}[H^p]$ holds for all $p \ge 2$ (and yields the bound for every $1 \le l \le p$ when $p \ge 2$), the population condition $\mathbb{E}[H^p] \le M^p$ is insufficient when $1 \le p < 2$ even for centered classes with $Z = \sup_{f \in \mathcal{F}} (P - P_n) f$. At $p = l = 1$, $M = 2$, $\varepsilon = 1$, $n = 100000$ on `Bool` with $P(\mathrm{true}) = 10^{-6}$, $P(\mathrm{false}) = 1 - 10^{-6}$, $\mathcal{F} = \{0, g\}$, $g(\mathrm{true}) = -999999$, $g(\mathrm{false}) = 1$ ($\mathbb{E}[g] = 0$), and $H = |g|$ ($\mathbb{E}[H] = 1999998 / 1000000 \le 2$), we have $\mathbb{E}[Z] \le 1$ and $Z \ge 9 \ge 4\mathbb{E}[Z] + 1$ whenever $\mathrm{true}$ appears in the sample (probability $\ge 1 - (1 - 10^{-6})^{10^5} \ge 1/11$), whereas $\Gamma(1/2)\sqrt{32/100000} \cdot 2 < 2/25 < 1/11$ (`Papers.arxiv_2211_17155.not_lemma1_memLp_p_lt_two`).
- **Repair**: `PaperLib/Probability/EmpiricalProcess/EnvelopeTail.lean` proves both the full $1 \le l \le p$ empirical-$L^2$ theorem (`ProbabilityTheory.measureReal_empiricalSupExcess_ge_four_mul_add_le_of_empiricalL2`) and the sharp population-$L^p$ theorem for all $1 \le l \le p$ with $p \ge 2$ (`ProbabilityTheory.measureReal_empiricalSupExcess_ge_four_mul_add_le_of_memLp`).

## Module Map

### Reusable `PaperLib` Modules

- `PaperLib/Geometry/Metric/PowerMetric.lean` (`PaperLib.Geometry.Metric.PowerMetric`): midpoint NPC characterization of CAT(0) spaces (`Metric.IsMidpointNPCSpace`), snowflaked triangle inequalities, Schötz power quadruple inequality, power-transform CN inequality along geodesics (`Metric.dist_rpow_geodesic_le`), and unique quadratic Fréchet barycenters.
- `PaperLib/Probability/EmpiricalProcess/EnvelopeTail.lean` (`PaperLib.Probability.EmpiricalProcess.EnvelopeTail`): empirical process Rademacher symmetrization, Efron–Stein concentration, envelope polynomial tail inequalities (`ProbabilityTheory.measureReal_empiricalSupExcess_le_add_ge_of_envelope`, `measureReal_empiricalSupExcess_ge_add_le_of_envelope`, Lemma S.1), and bounded empirical sup-excess helpers.

### Paper Modules (`Papers.arxiv_2211_17155`)

- `Papers/arxiv_2211_17155.lean`: root export module importing all sixteen paper modules below.
- `Papers/arxiv_2211_17155/Defs.lean`: distance moments, population/empirical Fréchet objectives and means (`IsGeneralFrechetMean` $\leftrightarrow$ `TauCeti.IsFrechetBarycenter`), quadruple/variance inequalities `(A1)`/`(A2)`, weak VC and curvature entropy `(B1)`/`(B2)`/`(B1')`, block partitions, defeat-by-fraction tournaments, `IsRhoGeometricMoM`/`IsGeometricMoM`, `powerMomFactor` ($M_{\alpha,\rho}$), Huber loss, and `breakdownPoint`.
- `Papers/arxiv_2211_17155/Considerations.lean`: Section 4.1 ($\eta = d^2$ CAT(0) CN/quadruple/variance), Section 4.2 (`thm_gen_CN`, `prop_gen_var_ineq`, $K_\alpha, \beta$ derivation, Remark 2 (`eta-choice`) Huber loss), and Section 4.4 (`TauCeti.WassersteinSpace 2 ℝ` CAT(0)/(A1)/(A2), non-compactness of $\mathcal{P}_2(\mathbb{R})$, and compactness of $\mathcal{P}_2([-B, B])$).
- `Papers/arxiv_2211_17155/HilbertExamples.lean`: Hilbert-space Examples 1–3, Bochner mean equivalence, midpoint NPC identity, covariance operator, and class variance proxy norm/eigenvalue identities.
- `Papers/arxiv_2211_17155/HilbertMoM.lean`: Hilbert-space block-mean decomposition (Equation (12), `equiv-dist`) and 1D median-of-means equivalence.
- `Papers/arxiv_2211_17155/SymmetricPolygon.lean`: Figure 1 (`Fermatfigure`) equilateral triangle witness (`fermatTriangle_isGeneralFrechetMean_and_unique`) and Supplementary Proposition S.1 with sharp uniqueness repairs (`StrictConvexOn` and `Odd m`).
- `Papers/arxiv_2211_17155/SubgaussianChaining.lean`: Supplementary Lemma S.3 (`Lemma3`) truncated Dudley-type sub-Gaussian chaining with Lipschitz remainder (`lemma3_subgaussian_chaining_sub`, `lemma3_subgaussian_chaining`, `lemma3_subgaussian_chaining_of_mgf`), empirical Rademacher specialization (`lemma3_rademacher_empirical_bound`), and centering necessity witness (`not_lemma3_without_centering`).
- `Papers/arxiv_2211_17155/EmpiricalChaining.lean`: Lemma S.2 envelope moments, separable dense reduction, and Rademacher chaining bounds under `(B1)` and `(B2)` across $0 < \zeta < 1$, $\zeta = 1$, and $\zeta > 1$.
- `Papers/arxiv_2211_17155/EmpiricalMeans.lean`: dyadic peeling machinery, Theorems 1–2 (`thm_fin_conv`, `thm_inf_conv`, `thm_inf_conv_log`), $\beta \in (0, 2)$ generalizations (`thm_fin_conv_general`, `thm_inf_conv_general`), and power-metric rates (`concent_mean_power_fin`, `concent_mean_power_inf`).
- `Papers/arxiv_2211_17155/MetricEntropy.lean`: Section 4.3 Proposition 3 (`prop_npc_cover`) and repaired Proposition 4 (`prop_hilb_cover_empirical`, `prop_hilb_cover_population`) via constructive finite Sudakov minoration.
- `Papers/arxiv_2211_17155/Breakdown.lean`: Theorem 5 sharp finite-sample breakdown point $\varepsilon_n^* = n^{-1}\lceil k/2\rceil$ (`mom_breakdown`, `mom_breakdown_eq_ceil_half`).
- `Papers/arxiv_2211_17155/BlockTournament.lean`: independent block projections, Hoeffding majority aggregation (`block_hoeffding`, `block_hoeffding_delta`), defeating-region closedness/lower semicontinuity, and existence of $x_{MM}$ on proper CAT(0) spaces (`exists_isGeometricMoM_of_properSpace`).
- `Papers/arxiv_2211_17155/GeometricMoM.lean`: Theorem 3 and Corollary 1 (`thm_fin_mom`, `cor_fin_mom`, block-count, uniform, and exact-divisibility variants).
- `Papers/arxiv_2211_17155/GeometricMoMInf.lean`: Theorem 4 and Corollary 2 (`thm_inf_mom`, `cor_inf_mom`, `thm_inf_mom_log`, `cor_inf_mom_log`), latent sample-size equivalence (`blockCount_le_n_iff_exp_le`), and joint non-vacuity (`geometricMoM_joint_nonvacuity`).
- `Papers/arxiv_2211_17155/PowerGeometricMoM.lean`: Section 5.2 defeat-by-fraction monotonicity, $M_{\alpha,\rho}$ positivity/boundedness/antitonicity (Figure 3 behavior), Theorems 6–7 (`thm_fin_power_mom`, `thm_inf_power_mom`, including $0 < \zeta < 1$ remark `thm_inf_power_mom_lt_one`, $\zeta = 1$ `thm_inf_power_mom_log`, block-count and exact-divisibility variants), and joint non-vacuity (`powerGeometricMoM_joint_nonvacuity`).
- `Papers/arxiv_2211_17155/Counterexamples.lean`: formal standard-Lean-axiom refutations and joint non-vacuity witnesses for Corollaries 3–4 and the repairable statement discrepancies in `## Formalization Notes`.
- `Papers/arxiv_2211_17155/BetaPeelingCounterexample.lean`: finite discrete Polish counterexample family `PeelingSpace N` refuting any $\beta$-independent constant in Theorems 1–2 (`not_thm_fin_conv_literal`, `not_thm_fin_conv_beta_indep_const`, `not_thm_inf_conv_beta_indep_const`) over $\beta \in (0, 2)$.
